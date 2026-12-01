"""Validate a Lean kernel-expression dependency graph in linear time."""
from __future__ import annotations

import collections
import json
import pathlib
import re
import subprocess
from collections import deque

root = pathlib.Path(__file__).resolve().parents[1]
lake = root / ".lake"
graph = lake / "rrt-dependency-graph.jsonl"
workflow = (root.parents[2] / ".github/workflows/rrt-lean.yml").read_text()
match = re.search(r"expected\s*=\s*\{([\s\S]*?)\}", workflow)
if not match:
    raise SystemExit("Cannot read the authoritative verification list")
expected = set(re.findall(r'"([^"]+)"', match.group(1)))
if not expected or any(not n.startswith("RRT.") for n in expected):
    raise SystemExit("Invalid authoritative root list")
if len(expected) != len(re.findall(r'"([^"]+)"', match.group(1))):
    raise SystemExit("Duplicate authoritative roots")
allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}

# Intern names once. Adjacency stores integer IDs, not repeated strings/tuples.
name_to_id: dict[str, int] = {}
names: list[str] = []
adj: list[list[int]] = []
metadata: list[tuple[str, str, str] | None] = []
root_ids: set[int] = set()
unresolved: dict[int, str] = {}
edge_labels = collections.Counter()
edge_occurrences = 0
edge_source_ids: set[int] = set()
direct_edges: dict[str, list[tuple[str, str]]] = collections.defaultdict(list)
footer = None


def intern(name: str) -> int:
    idx = name_to_id.get(name)
    if idx is None:
        idx = len(names)
        name_to_id[name] = idx
        names.append(name)
        adj.append([])
        metadata.append(None)
    return idx


with graph.open("r", encoding="utf-8") as stream:
    for line_no, line in enumerate(stream, 1):
        record = json.loads(line)
        kind, *fields = record
        if footer is not None:
            raise SystemExit(f"Unexpected record after completion footer at line {line_no}")
        if kind == "root":
            (name,) = fields
            idx = intern(name)
            if idx in root_ids:
                raise SystemExit(f"Duplicate root: {name}")
            root_ids.add(idx)
        elif kind == "node":
            if len(fields) != 4:
                raise SystemExit(f"Unexpected node schema at line {line_no}: {len(fields)} fields")
            name, decl_kind, module, availability = fields[:4]
            idx = intern(name)
            if metadata[idx] is not None or idx in unresolved:
                raise SystemExit(f"Duplicate node/unresolved record: {name}")
            metadata[idx] = (decl_kind, module, availability)
        elif kind == "unresolved":
            name, availability = fields
            idx = intern(name)
            if idx in unresolved or metadata[idx] is not None:
                raise SystemExit(f"Duplicate unresolved/node record: {name}")
            unresolved[idx] = availability
        elif kind == "edge":
            src, label, dst = fields
            src_id, dst_id = intern(src), intern(dst)
            adj[src_id].append(dst_id)
            edge_source_ids.add(src_id)
            if src in expected:
                direct_edges[src].append((label, dst))
            edge_labels[label] += 1
            edge_occurrences += 1
        elif kind == "complete":
            footer = tuple(map(int, fields))
        else:
            raise SystemExit(f"Unknown record kind at line {line_no}: {kind}")

node_ids = {i for i, info in enumerate(metadata) if info is not None}
root_names = {names[i] for i in root_ids}
missing_expected = expected - root_names
if missing_expected:
    raise SystemExit(f"Missing audited roots: {sorted(missing_expected)}")
if footer != (len(root_ids), len(node_ids) + len(unresolved)):
    raise SystemExit(
        f"Inconsistent footer: {footer}; roots={len(root_ids)}, "
        f"nodes={len(node_ids)}, unresolved={len(unresolved)}"
    )

unrecorded = [names[i] for i, info in enumerate(metadata)
              if info is None and i not in unresolved]
if unrecorded:
    raise SystemExit(f"Edges reference names without node/unresolved records: {unrecorded[:20]}")
for i in root_ids:
    if metadata[i] is None:
        raise SystemExit(f"Root has no kernel node: {names[i]}")
invalid_edge_sources = [names[i] for i in edge_source_ids if metadata[i] is None]
if invalid_edge_sources:
    raise SystemExit(f"Edges originate from non-kernel nodes: {invalid_edge_sources[:20]}")


# Compute two closures once: the full module roots (coverage check) and the
# exact audited proof roots (soundness/axiom scope). Never recompute a
# transitive closure independently for every declaration.
def traverse(start_ids: set[int]) -> tuple[bytearray, int]:
    seen = bytearray(len(names))
    queue = deque(start_ids)
    count = 0
    while queue:
        src = queue.popleft()
        if seen[src]:
            continue
        seen[src] = 1
        count += 1
        queue.extend(dst for dst in adj[src] if not seen[dst])
    return seen, count


all_seen, all_reached = traverse(root_ids)
if all_reached != len(node_ids) + len(unresolved):
    unreachable = [names[i] for i in range(len(names))
                   if (metadata[i] is not None or i in unresolved) and not all_seen[i]]
    raise SystemExit(
        f"Unreachable records in module graph: {len(unreachable)}; examples={unreachable[:20]}"
    )

audited_ids = {name_to_id[n] for n in expected}
for i in audited_ids:
    if metadata[i][0] != "theorem":
        raise SystemExit(f"Audited root is not a theorem: {names[i]}")
central_name = "RRT.exists_explicit_algebraic_base_separator"
if central_name not in expected:
    raise SystemExit("Missing central theorem in authoritative root list")
central_seen, central_reached = traverse({name_to_id[central_name]})
central_inputs = {"RRT.SixExponentials", "RRT.GelfondSchneider"}
missing_inputs = central_inputs - {names[i] for i in range(len(names)) if central_seen[i]}
if missing_inputs:
    raise SystemExit(f"Missing explicit classical inputs in central theorem closure: {sorted(missing_inputs)}")
for n in central_inputs:
    if metadata[name_to_id[n]][0] != "definition":
        raise SystemExit(f"Classical input is not a proposition definition: {n}")
audited_seen, audited_reached = traverse(audited_ids)
audited_unresolved = {names[i]: unresolved[i] for i in unresolved if audited_seen[i]}

# Preserve module-wide unresolved diagnostics, but distinguish them from the
# audited proof closure. Never silently discard unresolved module references.
incoming: dict[int, list[dict[str, str]]] = {i: [] for i in unresolved}
if unresolved:
    with graph.open("r", encoding="utf-8") as stream:
        for line in stream:
            record = json.loads(line)
            if record[0] == "edge":
                _, src, label, dst = record
                dst_id = name_to_id.get(dst)
                if dst_id in incoming:
                    src_id = name_to_id[src]
                    src_meta = metadata[src_id]
                    incoming[dst_id].append({
                        "source": src,
                        "label": label,
                        "source_kind": src_meta[0] if src_meta else "missing",
                        "source_module": src_meta[1] if src_meta else "missing",
                        "reachable_from_audited_roots": bool(audited_seen[src_id]),
                    })

module_unresolved_report = {
    names[i]: {
        "availability": availability,
        "is_root": i in root_ids,
        "reachable_from_any_project_root": bool(all_seen[i]),
        "reachable_from_audited_proof_roots": bool(audited_seen[i]),
        "incoming_count": len(incoming[i]),
        "incoming_edges": incoming[i],
    }
    for i, availability in unresolved.items()
}
(lake / "rrt-dependency-diagnostic.json").write_text(
    json.dumps({
        "status": "MODULE-WIDE UNRESOLVED REFERENCES — separately scoped",
        "audited_proof_closure_unresolved": audited_unresolved,
        "module_wide_unresolved": module_unresolved_report,
    }, indent=2) + "\n", encoding="utf-8"
)
if audited_unresolved:
    print(json.dumps({
        "audited_proof_closure_unresolved": audited_unresolved,
        "module_wide_unresolved": module_unresolved_report,
    }, indent=2))
    raise SystemExit(
        "Unresolved references are reachable from audited proof roots; graph NOT validated"
    )

# Check bodies and axioms only inside the exact audited proof closure.
for i, info in enumerate(metadata):
    if audited_seen[i] and info is not None:
        kind, module, availability = info
        if kind in {"definition", "theorem", "opaque"} and availability != "value":
            raise SystemExit(f"Missing body in audited closure: {names[i]}")

audit_axioms = {
    names[i] for i, info in enumerate(metadata)
    if audited_seen[i] and info is not None and info[0] == "axiom"
}
unexpected_axioms = audit_axioms - allowed_axioms
if unexpected_axioms:
    raise SystemExit(
        f"Unexpected axiom nodes in audited proof closure: {sorted(unexpected_axioms)}"
    )

# The exact per-declaration axiom allowlist is independently checked by the
# Lean verification workflow. Summarize direct edges; retain the JSONL graph
# as the complete transitive record for the audited roots.
root_name_set = root_names
direct_project_edges: dict[str, list[tuple[str, str]]] = collections.defaultdict(list)
direct_axiom_edges: dict[str, list[tuple[str, str]]] = collections.defaultdict(list)
for src_name in expected:
    for label, dst_name in direct_edges[src_name]:
        if dst_name in root_name_set:
            direct_project_edges[src_name].append((label, dst_name))
        if dst_name in audit_axioms:
            direct_axiom_edges[src_name].append((label, dst_name))

summary = {
    "commit": subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
    "status": "AUDITED PROOF DEPENDENCY GRAPH VALIDATED",
    "audited_roots": len(expected),
    "central_theorem": central_name,
    "central_theorem_reachable_records": central_reached,
    "central_theorem_explicit_input_definitions": sorted(central_inputs),
    "project_roots": len(root_ids),
    "project_module_reachable_records": all_reached,
    "audited_proof_reachable_kernel_declarations": audited_reached - len(audited_unresolved),
    "audited_proof_reachable_unresolved": len(audited_unresolved),
    "edge_occurrences": edge_occurrences,
    "edge_source_declarations": len(edge_source_ids),
    "edge_kinds": dict(edge_labels),
    "axiom_nodes_in_audited_proof_closure": sorted(audit_axioms),
    "module_wide_unresolved_references_outside_audited_closure": sorted(module_unresolved_report),
    "missing_audited_roots": [],
    "unresolved_references_in_audited_closure": 0,
    "per_audited_declaration_direct_edges": {
        n: {
            "direct_project_declarations": sorted(set(direct_project_edges[n])),
            "direct_axiom_dependencies": sorted(set(direct_axiom_edges[n])),
            "direct_dependency_occurrences": len(direct_edges[n]),
        }
        for n in sorted(expected)
    },
    "note": (
        "The module-wide graph includes non-audited project declarations. "
        "The audited closure is computed once from all exact verification roots; "
        "the exact per-declaration axiom audit remains in the Lean gate. "
        "Module-wide unresolved references are retained separately and are not hidden."
    ),
}
(lake / "rrt-dependency-summary.json").write_text(
    json.dumps(summary, indent=2) + "\n", encoding="utf-8"
)
print(json.dumps({k: v for k, v in summary.items()
                  if k != "per_audited_declaration_direct_edges"}, indent=2))
print("DEPENDENCY GRAPH VALIDATED")
