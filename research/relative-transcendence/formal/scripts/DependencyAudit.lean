import RRT
import Lean
import Lean.Util.FoldConsts
import Lean.Util.ForEachExpr

set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000

open Lean Elab Command

private def moduleOrigin (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some idx => env.allImportedModuleNames[idx.toNat]!.toString
  | none => "<kernel-or-current>"

private def projectModule (m : String) : Bool :=
  m == "RRT" || m.startsWith "RRT."

private def emit (out : IO.FS.Handle) (fields : Array String) : IO Unit :=
  out.putStrLn (Json.compress (Json.arr (fields.map Json.str)))

private def enqueue (queue : IO.Ref (Array Name)) (queued : IO.Ref NameHashSet)
    (n : Name) : IO Unit := do
  let old ← queued.get
  unless old.contains n do
    queued.set (old.insert n)
    queue.modify (·.push n)

private def edge (out : IO.FS.Handle) (queue : IO.Ref (Array Name))
    (queued : IO.Ref NameHashSet) (src : Name) (label : String) (dst : Name) : IO Unit := do
  emit out #["edge", src.toString, label, dst.toString]
  enqueue queue queued dst

private def expressionEdges (out : IO.FS.Handle) (queue : IO.Ref (Array Name))
    (queued : IO.Ref NameHashSet) (src : Name) (label : String) (expr : Expr) : IO Unit := do
  for n in expr.getUsedConstants do
    edge out queue queued src label n
  -- Expr.getUsedConstants records .const nodes but not the structure name of .proj.
  let projections ← IO.mkRef ({} : NameHashSet)
  expr.forEach fun e => do
    match e with
    | .proj n _ _ =>
      let old ← projections.get
      unless old.contains n do
        projections.set (old.insert n)
        edge out queue queued src (label ++ ".projection") n
    | _ => pure ()

private def declKind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

private def extractDependencies (env : Environment) (out : IO.FS.Handle) : IO Unit := do
  let queue ← IO.mkRef (#[] : Array Name)
  let queued ← IO.mkRef ({} : NameHashSet)
  for (n, _) in env.constants.toList do
    if projectModule (moduleOrigin env n) then
      emit out #["root", n.toString]
      enqueue queue queued n
  let rootCount := (← queue.get).size
  if rootCount == 0 then
    throw (IO.userError "No project roots found")
  IO.println s!"DEPENDENCY ROOTS: {rootCount}"
  let mut i := 0
  while i < (← queue.get).size do
    let n := (← queue.get)[i]!
    i := i + 1
    match env.checked.get.find? n with
    | none =>
      let availability := if (env.find? n).isSome then "elaborator-only" else "absent"
      emit out #["unresolved", n.toString, availability]
      IO.println s!"UNRESOLVED KERNEL REFERENCE: {n} ({availability})"
    | some info =>
      let value := info.value? (allowOpaque := true)
      emit out #["node", n.toString, declKind info, moduleOrigin env n,
        if value.isSome then "value" else "no-value"]
      expressionEdges out queue queued n "type" info.type
      if let some v := value then
        expressionEdges out queue queued n "value" v
      match info with
      | .inductInfo v =>
        for ctor in v.ctors do
          edge out queue queued n "inductive.constructor" ctor
        for member in v.all do
          edge out queue queued n "inductive.mutual" member
      | .ctorInfo v =>
        edge out queue queued n "constructor.inductive" v.induct
      | .recInfo v =>
        for member in v.all do
          edge out queue queued n "recursor.inductive" member
        for rule in v.rules do
          edge out queue queued n "recursor.constructor" rule.ctor
          expressionEdges out queue queued n "recursor.rule" rule.rhs
      | _ => pure ()
  emit out #["complete", toString rootCount, toString i]
  IO.println s!"DEPENDENCY TRAVERSAL FINISHED (validation required): {rootCount} project roots; {i} reachable declarations"

run_cmd do
  let env ← getEnv
  liftIO <| IO.FS.withFile ".lake/rrt-dependency-graph.jsonl" .write fun out =>
    extractDependencies env out
