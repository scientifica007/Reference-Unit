import Mathlib

set_option warningAsError true

namespace RRT

open Module

section LinearCore

variable {P W B : Type*}
  [AddCommGroup P] [Module ℚ P]
  [AddCommGroup W] [Module ℚ W]
  [AddCommGroup B] [Module ℚ B]

/-- Rank-nullity supplies the row bound from the effective parameter bound. -/
theorem row_bound_of_kernel_bound [FiniteDimensional ℚ P]
    (T : P →ₗ[ℚ] W →ₗ[ℚ] B) (k : ℕ)
    (hdim : finrank ℚ W + k ≤ finrank ℚ P)
    (hker : ∀ w : W, w ≠ 0 → finrank ℚ (LinearMap.ker (T.flip w)) ≤ k) :
    ∀ w : W, w ≠ 0 → finrank ℚ W ≤ finrank ℚ (LinearMap.range (T.flip w)) := by
  intro w hw
  have hnull := LinearMap.finrank_range_add_finrank_ker (T.flip w)
  have hk := hker w hw
  omega

variable [FiniteDimensional ℚ W]

/-- The rank argument after the kernel-to-image compression lemma.
The compression hypothesis is explicit; its derivation from maximal rank is a separate target. -/
theorem injective_of_compression
    (T : P →ₗ[ℚ] W →ₗ[ℚ] B) (u : P)
    (hrow : ∀ w : W, w ≠ 0 → finrank ℚ W ≤ finrank ℚ (LinearMap.range (T.flip w)))
    (hcomp : ∀ w : W, w ∈ LinearMap.ker (T u) →
      ∀ v : P, T v w ∈ LinearMap.range (T u)) :
    Function.Injective (T u) := by
  rw [← LinearMap.ker_eq_bot]
  by_contra hn
  have hwex : ∃ w : W, w ∈ LinearMap.ker (T u) ∧ w ≠ 0 := by
    by_contra h
    apply hn
    apply le_antisymm ?_ bot_le
    intro w hw
    rw [Submodule.mem_bot]
    by_contra hw0
    exact h ⟨w, hw, hw0⟩
  obtain ⟨w, hw, hw0⟩ := hwex
  have hle : LinearMap.range (T.flip w) ≤ LinearMap.range (T u) := by
    rintro z ⟨v, rfl⟩
    exact hcomp w hw v
  have hdim := Submodule.finrank_mono hle
  have hr := hrow w hw0
  have hnull := LinearMap.finrank_range_add_finrank_ker (T u)
  have hpos : finrank ℚ (LinearMap.ker (T u)) ≠ 0 := by
    intro hz
    exact hn (Submodule.finrank_eq_zero.mp hz)
  omega

/-- RRT-08/11 dimension step, conditional on the compression hypothesis. -/
theorem injective_of_effective_bound_and_compression [FiniteDimensional ℚ P]
    (T : P →ₗ[ℚ] W →ₗ[ℚ] B) (u : P) (k : ℕ)
    (hdim : finrank ℚ W + k ≤ finrank ℚ P)
    (hker : ∀ w : W, w ≠ 0 → finrank ℚ (LinearMap.ker (T.flip w)) ≤ k)
    (hcomp : ∀ w : W, w ∈ LinearMap.ker (T u) →
      ∀ v : P, T v w ∈ LinearMap.range (T u)) :
    Function.Injective (T u) := by
  exact injective_of_compression T u (row_bound_of_kernel_bound T k hdim hker) hcomp

end LinearCore

section PolynomialCore

/-- A nonzero minor polynomial of degree at most d-1 with root zero
cannot vanish at every integer 1,...,d-1. -/
theorem nonzero_on_candidate_line (d : ℕ) (hd : 1 ≤ d)
    (p : Polynomial ℚ) (hp : p ≠ 0)
    (hdeg : p.natDegree ≤ d - 1) (hzero : p.eval 0 = 0) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ d - 1 ∧ p.eval (q : ℚ) ≠ 0 := by
  classical
  by_contra h
  let e : ℕ ↪ ℚ := ⟨fun n => (n : ℚ), by
    intro a b hab
    change (a : ℚ) = (b : ℚ) at hab
    exact_mod_cast hab⟩
  let S := (Finset.range d).map e
  have hs : S ⊆ p.roots.toFinset := by
    intro x hx
    change x ∈ (Finset.range d).map e at hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hx
    have hnd : n < d := Finset.mem_range.mp hn
    have hnz : p.eval (n : ℚ) = 0 := by
      by_cases hn0 : n = 0
      · simpa [hn0] using hzero
      · by_cases he : p.eval (n : ℚ) = 0
        · exact he
        · exact False.elim (h ⟨n, by omega, by omega, he⟩)
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hp).mpr
    exact hnz
  have hc : S.card = d := by simp [S]
  have hcard := Finset.card_le_card hs
  have hmulti : p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le _
  have hr := Polynomial.card_roots' p
  omega

theorem candidate_count (d : ℕ) (hd : 1 ≤ d) :
    (d + 1) + d * (d - 1) = d ^ 2 + 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  ring

end PolynomialCore

/-- The exact classical six-exponentials proposition, as a parameter,
not an assumed global declaration. -/
def SixExponentials : Prop :=
  ∀ (x : Fin 2 → ℂ) (y : Fin 3 → ℂ),
    LinearIndependent ℚ x → LinearIndependent ℚ y →
    ∃ i j, Transcendental ℚ (Complex.exp (x i * y j))

def LogAlg : Set ℂ := {z | IsAlgebraic ℚ (Complex.exp z)}

/-- Normalized form of the six-exponentials obstruction. -/
theorem no_three_compatible (hSix : SixExponentials)
    (s a b c : ℂ)
    (hs : LinearIndependent ℚ ![(1 : ℂ), s])
    (hi : LinearIndependent ℚ ![a, b, c])
    (ha : a ∈ LogAlg) (hb : b ∈ LogAlg) (hc : c ∈ LogAlg)
    (hsa : s * a ∈ LogAlg) (hsb : s * b ∈ LogAlg) (hsc : s * c ∈ LogAlg) :
    False := by
  obtain ⟨i, j, hij⟩ := hSix ![(1 : ℂ), s] ![a, b, c] hs hi
  have hall : ∀ i : Fin 2, ∀ j : Fin 3,
      IsAlgebraic ℚ (Complex.exp ((![(1 : ℂ), s] : Fin 2 → ℂ) i *
        (![a, b, c] : Fin 3 → ℂ) j)) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp_all [LogAlg]
  exact hij (hall i j)

/-- The two-candidate separation theorem for one test direction (RRT-11-B, d=1).
The theorem assumes the exact six-exponentials proposition and independence of
the normalized pair and the three logarithms. -/
theorem two_candidates_one_direction (hSix : SixExponentials)
    (lam w mu nu : ℂ) (hlam0 : lam ≠ 0)
    (hlam : lam ∈ LogAlg) (hw : w ∈ LogAlg)
    (hmu : mu ∈ LogAlg) (hnu : nu ∈ LogAlg)
    (hs : LinearIndependent ℚ ![(1 : ℂ), w / lam])
    (hi : LinearIndependent ℚ ![lam, mu, nu]) :
    (mu / lam) * w ∉ LogAlg ∨ (nu / lam) * w ∉ LogAlg := by
  by_cases hm : (mu / lam) * w ∈ LogAlg
  · right
    intro hn
    have ha : (w / lam) * lam ∈ LogAlg := by
      rw [div_mul_cancel₀ _ hlam0]
      exact hw
    have hmuEq : (w / lam) * mu = (mu / lam) * w := by
      simp only [div_eq_mul_inv]
      ring
    have hnuEq : (w / lam) * nu = (nu / lam) * w := by
      simp only [div_eq_mul_inv]
      ring
    have hsmu : (w / lam) * mu ∈ LogAlg := by
      rw [hmuEq]
      exact hm
    have hsnu : (w / lam) * nu ∈ LogAlg := by
      rw [hnuEq]
      exact hn
    exact no_three_compatible hSix (w / lam) lam mu nu hs hi hlam hmu hnu ha hsmu hsnu
  · exact Or.inl hm

section MatrixPencil

/-- A nonzero rational polynomial has a nonzero rational evaluation
at a nonzero input. -/
theorem polynomial_nonzero_away_from_zero
    (p : Polynomial ℚ) (hp : p ≠ 0) :
    ∃ q : ℚ, q ≠ 0 ∧ p.eval q ≠ 0 := by
  classical
  let f : Fin (p.natDegree + 1) → ℚ := fun i => ((i.val + 1 : ℕ) : ℚ)
  have hf : Function.Injective f := by
    intro i j h
    apply Fin.ext
    change ((i.val + 1 : ℕ) : ℚ) = ((j.val + 1 : ℕ) : ℚ) at h
    have hh : i.val + 1 = j.val + 1 := by exact_mod_cast h
    omega
  have hn : ∀ i, f i ≠ 0 := by
    intro i
    dsimp [f]
    positivity
  by_cases h : ∃ q : ℚ, q ≠ 0 ∧ p.eval q ≠ 0
  · exact h
  · exfalso
    apply hp
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hf ?_ ?_
    · intro i
      by_cases he : p.eval (f i) = 0
      · exact he
      · exact False.elim (h ⟨f i, hn i, he⟩)
    · simp

/-- A matrix pencil with an invertible constant term has a nonsingular
specialization at some nonzero rational parameter. -/
theorem pencil_nonsingular_specialization {n : Type*}
    [Fintype n] [DecidableEq n] (A B : Matrix n n ℚ)
    (hA : A.det ≠ 0) :
    ∃ q : ℚ, q ≠ 0 ∧ (A + q • B).det ≠ 0 := by
  let M : Matrix n n (Polynomial ℚ) :=
    Matrix.of fun i j => Polynomial.C (A i j) +
      Polynomial.X * Polynomial.C (B i j)
  let p := M.det
  have he (q : ℚ) : p.eval q = (A + q • B).det := by
    change (Polynomial.evalRingHom q) M.det = _
    rw [RingHom.map_det]
    apply congrArg Matrix.det
    ext i j
    change Polynomial.eval q (Polynomial.C (A i j) +
      Polynomial.X * Polynomial.C (B i j)) = _
    simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact mul_comm (B i j) q
  have hp : p ≠ 0 := by
    intro hz
    have hh := he 0
    rw [hz] at hh
    exact hA (by simpa using hh.symm)
  obtain ⟨q, hq, hpq⟩ := polynomial_nonzero_away_from_zero p hp
  exact ⟨q, hq, by rwa [← he q]⟩

/-- Core of the rank-raising minor argument: if A has a zero column,
but replacing it by the corresponding column of B makes a nonsingular
matrix, then a nonzero rational specialization of A + q B is nonsingular. -/
theorem zero_column_pencil_rank_step {n : Type*}
    [Fintype n] [DecidableEq n] (A B : Matrix n n ℚ) (j : n)
    (hz : ∀ i, A i j = 0)
    (hreplace : (Matrix.of fun i k => if k = j then B i k else A i k).det ≠ 0) :
    ∃ q : ℚ, q ≠ 0 ∧ (A + q • B).det ≠ 0 := by
  let C : Matrix n n ℚ := Matrix.of fun i k => if k = j then B i k else A i k
  let D : Matrix n n ℚ := Matrix.of fun i k => if k = j then 0 else B i k
  have hC : C.det ≠ 0 := hreplace
  obtain ⟨q, hq, hdet⟩ := pencil_nonsingular_specialization C D hC
  let v : n → ℚ := fun k => if k = j then q else 1
  have hscaled : (Matrix.of fun i k => v k * (C + q • D) i k) =
      A + q • B := by
    ext i k
    by_cases hk : k = j
    · subst k
      simp [C, D, v, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hz]
    · simp [C, D, v, hk, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hv : (∏ k, v k) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro k _
    by_cases hk : k = j <;> simp [v, hk, hq]
  refine ⟨q, hq, ?_⟩
  rw [← hscaled, Matrix.det_mul_row]
  exact mul_ne_zero hv hdet

end MatrixPencil

section AbstractRank

variable {W B : Type*}
  [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
  [AddCommGroup B] [Module ℚ B]

/-- Transfer the square-minor rank step to linear maps into an arbitrary vector space. -/
theorem rank_step_of_independent_replacement {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (F G : W →ₗ[ℚ] B) (x : ι → W) (j : ι)
    (hz : F (x j) = 0)
    (hi : LinearIndependent ℚ (fun k => if k = j then G (x k) else F (x k))) :
    ∃ q : ℚ, q ≠ 0 ∧ Fintype.card ι ≤
      finrank ℚ (LinearMap.range (F + q • G)) := by
  classical
  let y : ι → B := fun k => if k = j then G (x k) else F (x k)
  let L := Fintype.linearCombination ℚ y
  have hinj : Function.Injective L :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp hi
  obtain ⟨coord, hleft⟩ := L.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  have hcoord (k : ι) : coord (y k) = Pi.single k (1 : ℚ) := by
    have h := DFunLike.congr_fun hleft (Pi.single k (1 : ℚ))
    simpa only [L, LinearMap.comp_apply, Fintype.linearCombination_apply_single,
      one_smul, LinearMap.id_apply] using h
  let A : Matrix ι ι ℚ := Matrix.of fun i k => coord (F (x k)) i
  let C : Matrix ι ι ℚ := Matrix.of fun i k => coord (G (x k)) i
  have hA0 (i : ι) : A i j = 0 := by
    change coord (F (x j)) i = 0
    rw [hz, map_zero]
    rfl
  have hreplace : (Matrix.of fun i k => if k = j then C i k else A i k) =
      (1 : Matrix ι ι ℚ) := by
    ext i k
    change (if k = j then coord (G (x k)) i else coord (F (x k)) i) = _
    have hh := congrFun (hcoord k) i
    by_cases hk : k = j
    · simp only [y, if_pos hk] at hh ⊢
      rw [hh]
      by_cases hki : i = k <;> simp [Pi.single_apply, Matrix.one_apply, hki]
    · simp only [y, if_neg hk] at hh ⊢
      rw [hh]
      by_cases hki : i = k <;> simp [Pi.single_apply, Matrix.one_apply, hki]
  have hdet : (Matrix.of fun i k => if k = j then C i k else A i k).det ≠ 0 := by
    rw [hreplace, Matrix.det_one]
    exact one_ne_zero
  obtain ⟨q, hq, hqdet⟩ := zero_column_pencil_rank_step A C j hA0 hdet
  have hcols : LinearIndependent ℚ (A + q • C).col :=
    Matrix.linearIndependent_cols_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det (A + q • C)).mpr (isUnit_iff_ne_zero.mpr hqdet))
  have heq : (A + q • C).col = coord ∘ (fun k => (F + q • G) (x k)) := by
    funext k i
    change (A + q • C) i k = coord ((F + q • G) (x k)) i
    simp [A, C, Matrix.add_apply, Matrix.smul_apply, LinearMap.add_apply,
      LinearMap.smul_apply, map_add, map_smul, Pi.add_apply, Pi.smul_apply]
  rw [heq] at hcols
  have hli : LinearIndependent ℚ (fun k => (F + q • G) (x k)) :=
    LinearIndependent.of_comp coord hcols
  have hspan : Submodule.span ℚ (Set.range (fun k => (F + q • G) (x k))) ≤
      LinearMap.range (F + q • G) := by
    apply Submodule.span_le.mpr
    rintro z ⟨k, rfl⟩
    exact ⟨x k, rfl⟩
  have hb := Submodule.finrank_mono hspan
  rw [finrank_span_eq_card hli] at hb
  exact ⟨q, hq, hb⟩

/-- If G sends a vector in the kernel of F outside the range of F,
some rational pencil member has strictly larger range dimension. -/
theorem rank_increases_of_kernel_escape
    (F G : W →ₗ[ℚ] B) (w : W) (hw : w ∈ LinearMap.ker F)
    (he : G w ∉ LinearMap.range F) :
    ∃ q : ℚ, q ≠ 0 ∧ finrank ℚ (LinearMap.range F) <
      finrank ℚ (LinearMap.range (F + q • G)) := by
  classical
  let r := finrank ℚ (LinearMap.range F)
  let b := Module.finBasis ℚ (LinearMap.range F)
  have hex (i : Fin r) : ∃ u : W, F u = (b i : B) := (b i).property
  choose pre hpre using hex
  let x : Fin r ⊕ Unit → W := Sum.elim pre (fun _ => w)
  let j : Fin r ⊕ Unit := Sum.inr ()
  have hquot : LinearIndependent ℚ
      (Submodule.Quotient.mk (p := LinearMap.range F) ∘ (fun _ : Unit => G w)) := by
    apply (linearIndependent_unique_iff _).mpr
    change Submodule.Quotient.mk (p := LinearMap.range F) (G w) ≠ 0
    intro h
    exact he ((Submodule.Quotient.mk_eq_zero (LinearMap.range F)).mp h)
  have hb := b.linearIndependent.sumElim_of_quotient (fun _ : Unit => G w) hquot
  have hy : (fun k => if k = j then G (x k) else F (x k)) =
      Sum.elim (fun i : Fin r => (b i : B)) (fun _ : Unit => G w) := by
    funext k
    cases k with
    | inl i => simp [x, j, hpre]
    | inr u =>
      cases u
      simp [x, j]
  have hli : LinearIndependent ℚ (fun k => if k = j then G (x k) else F (x k)) := by
    rw [hy]
    exact hb
  have hz : F (x j) = 0 := by
    change F w = 0
    exact hw
  obtain ⟨q, hq, hr⟩ := rank_step_of_independent_replacement F G x j hz hli
  have hc : Fintype.card (Fin r ⊕ Unit) = r + 1 := by simp
  rw [hc] at hr
  exact ⟨q, hq, by change r < _; omega⟩

variable {P : Type*} [AddCommGroup P] [Module ℚ P]

/-- Maximal rank implies the compression property, with no finiteness
assumption on the ambient output space. -/
theorem compression_of_maximal_rank
    (T : P →ₗ[ℚ] W →ₗ[ℚ] B) (u : P)
    (hmax : ∀ v : P, finrank ℚ (LinearMap.range (T v)) ≤
      finrank ℚ (LinearMap.range (T u))) :
    ∀ w : W, w ∈ LinearMap.ker (T u) →
      ∀ v : P, T v w ∈ LinearMap.range (T u) := by
  intro w hw v
  by_contra he
  obtain ⟨q, _, hraise⟩ := rank_increases_of_kernel_escape (T u) (T v) w hw he
  have h := hmax (u + q • v)
  rw [map_add, map_smul] at h
  omega

/-- Finite dimension of the domain bounds ranks and guarantees an attained maximum. -/
theorem exists_maximal_rank (T : P →ₗ[ℚ] W →ₗ[ℚ] B) :
    ∃ u : P, ∀ v : P, finrank ℚ (LinearMap.range (T v)) ≤
      finrank ℚ (LinearMap.range (T u)) := by
  classical
  let pred : ℕ → Prop := fun k => ∃ u : P, finrank ℚ (LinearMap.range (T u)) = k
  have hbound (v : P) : finrank ℚ (LinearMap.range (T v)) ≤ finrank ℚ W := by
    have h := LinearMap.finrank_range_add_finrank_ker (T v)
    omega
  have hpred : pred (finrank ℚ (LinearMap.range (T (0 : P)))) := ⟨0, rfl⟩
  obtain ⟨u, hu⟩ := Nat.findGreatest_spec (P := pred) (hbound 0) hpred
  refine ⟨u, fun v => ?_⟩
  rw [hu]
  exact Nat.le_findGreatest (P := pred) (hbound v) ⟨v, rfl⟩

/-- Full abstract separation theorem under the evaluation-kernel bound.
Compression is derived, not assumed. -/
theorem exists_injective_of_effective_bound [FiniteDimensional ℚ P]
    (T : P →ₗ[ℚ] W →ₗ[ℚ] B) (k : ℕ)
    (hdim : finrank ℚ W + k ≤ finrank ℚ P)
    (hker : ∀ w : W, w ≠ 0 → finrank ℚ (LinearMap.ker (T.flip w)) ≤ k) :
    ∃ u : P, Function.Injective (T u) := by
  obtain ⟨u, hu⟩ := exists_maximal_rank T
  exact ⟨u, injective_of_effective_bound_and_compression T u k hdim hker
    (compression_of_maximal_rank T u hu)⟩

end AbstractRank

section LogarithmicBridge

/-- Algebraicity is closed under integral powers in the complex field. -/
theorem algebraic_integer_power {z : ℂ} (hz : IsAlgebraic ℚ z) (n : ℤ) :
    IsAlgebraic ℚ (z ^ n) := by
  cases n with
  | ofNat n => simpa only [zpow_natCast] using hz.pow n
  | negSucc n =>
    rw [zpow_negSucc]
    exact (hz.pow (n + 1)).inv

/-- LogAlg is closed under rational scaling, by clearing the denominator
in the exponential and using algebraicity of a positive integral power. -/
theorem logAlg_rat_smul (q : ℚ) (z : ℂ) (hz : z ∈ LogAlg) :
    q • z ∈ LogAlg := by
  change IsAlgebraic ℚ (Complex.exp z) at hz
  change IsAlgebraic ℚ (Complex.exp (q • z))
  have hd : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have he : (q.den : ℂ) * (q • z) = (q.num : ℂ) * z := by
    change (q.den : ℂ) * ((q : ℂ) * z) = (q.num : ℂ) * z
    rw [← mul_assoc, Rat.cast_def]
    rw [mul_comm (q.den : ℂ) ((q.num : ℂ) / (q.den : ℂ)), div_mul_cancel₀ _ hd]
  apply IsAlgebraic.of_pow q.den_pos
  rw [← Complex.exp_nat_mul, he, Complex.exp_int_mul]
  exact algebraic_integer_power hz q.num

/-- The rational vector space of logarithms of nonzero algebraic numbers. -/
noncomputable def logAlgSubmodule : Submodule ℚ ℂ where
  carrier := LogAlg
  zero_mem' := by
    change IsAlgebraic ℚ (Complex.exp 0)
    rw [Complex.exp_zero]
    exact isAlgebraic_one
  add_mem' := by
    intro x y hx hy
    change IsAlgebraic ℚ (Complex.exp x) at hx
    change IsAlgebraic ℚ (Complex.exp y) at hy
    change IsAlgebraic ℚ (Complex.exp (x + y))
    rw [Complex.exp_add]
    exact hx.mul hy
  smul_mem' := by
    intro q z hz
    exact logAlg_rat_smul q z hz

theorem logAlg_nonzero_smul_iff (q : ℚ) (hq : q ≠ 0) (z : ℂ) :
    q • z ∈ LogAlg ↔ z ∈ LogAlg := by
  constructor
  · intro h
    have h' := logAlg_rat_smul q⁻¹ (q • z) h
    rw [smul_smul, inv_mul_cancel₀ hq, one_smul] at h'
    exact h'
  · exact logAlg_rat_smul q z

/-- The logarithmic compatibility space V_s. -/
noncomputable def compatibilitySubmodule (s : ℂ) : Submodule ℚ ℂ :=
  logAlgSubmodule ⊓ logAlgSubmodule.comap (LinearMap.mulLeft ℚ s)

theorem mem_compatibilitySubmodule (s z : ℂ) :
    z ∈ compatibilitySubmodule s ↔ z ∈ LogAlg ∧ s * z ∈ LogAlg := by
  rfl

/-- The six-exponentials hypothesis bounds every finite-dimensional
subspace of V_s by two. No finiteness assumption on V_s is needed. -/
theorem compatible_finite_subspace_rank_le_two (hSix : SixExponentials)
    (s : ℂ) (hs : LinearIndependent ℚ ![(1 : ℂ), s])
    (S : Submodule ℚ ℂ) [FiniteDimensional ℚ S]
    (hS : S ≤ compatibilitySubmodule s) :
    finrank ℚ S ≤ 2 := by
  classical
  by_contra h
  have h3 : 3 ≤ finrank ℚ S := by omega
  let b := Module.finBasis ℚ S
  let e := Fin.castLE h3
  let a : Fin 3 → ℂ := fun i => (b (e i) : ℂ)
  have hli : LinearIndependent ℚ a :=
    (b.linearIndependent.comp e (Fin.castLE_injective h3)).map' S.subtype S.ker_subtype
  have hm (i : Fin 3) : a i ∈ LogAlg ∧ s * a i ∈ LogAlg :=
    (mem_compatibilitySubmodule s (a i)).mp (hS (b (e i)).property)
  obtain ⟨i, j, hij⟩ := hSix ![(1 : ℂ), s] a hs hli
  have hbad : IsAlgebraic ℚ (Complex.exp ((![(1 : ℂ), s] : Fin 2 → ℂ) i * a j)) := by
    fin_cases i
    · simpa using (hm j).1
    · simpa using (hm j).2
  exact hij hbad

/-- The bilinear evaluation map, with the quotient by algebraic logarithms.
P and W need not themselves be spaces of logarithms for its definition. -/
noncomputable def referentialEvaluation (lam : ℂ) (P W : Submodule ℚ ℂ) :
    P →ₗ[ℚ] W →ₗ[ℚ] (ℂ ⧸ logAlgSubmodule) :=
  LinearMap.mk₂ ℚ (fun u w => logAlgSubmodule.mkQ (((u : ℂ) / lam) * (w : ℂ)))
    (by
      intro u v w
      change logAlgSubmodule.mkQ (((u : ℂ) + (v : ℂ)) / lam * (w : ℂ)) = _
      rw [add_div, add_mul, map_add])
    (by
      intro c u w
      change logAlgSubmodule.mkQ (((c : ℂ) * (u : ℂ)) / lam * (w : ℂ)) = _
      rw [mul_div_assoc, mul_assoc]
      exact logAlgSubmodule.mkQ.map_smul c (((u : ℂ) / lam) * (w : ℂ)))
    (by
      intro u w v
      change logAlgSubmodule.mkQ (((u : ℂ) / lam) * ((w : ℂ) + (v : ℂ))) = _
      rw [mul_add, map_add])
    (by
      intro c u w
      change logAlgSubmodule.mkQ (((u : ℂ) / lam) * ((c : ℂ) * (w : ℂ))) = _
      rw [← mul_assoc, mul_comm ((u : ℂ) / lam) (c : ℂ), mul_assoc]
      exact logAlgSubmodule.mkQ.map_smul c (((u : ℂ) / lam) * (w : ℂ)))

theorem referentialEvaluation_eq_zero_iff (lam : ℂ) (P W : Submodule ℚ ℂ)
    (u : P) (w : W) :
    referentialEvaluation lam P W u w = 0 ↔ ((u : ℂ) / lam) * (w : ℂ) ∈ LogAlg := by
  change Submodule.Quotient.mk (p := logAlgSubmodule) (((u : ℂ) / lam) * (w : ℂ)) = 0 ↔ _
  exact Submodule.Quotient.mk_eq_zero logAlgSubmodule

end LogarithmicBridge

section ReferentialSeparation

/-- Independence of the normalized pair follows from exclusion of the
external bridge from the testing space. -/
theorem normalized_pair_independent (lam : ℂ) (hlam0 : lam ≠ 0)
    (W : Submodule ℚ ℂ) (hW : lam ∉ W) (w : W) (hw : w ≠ 0) :
    LinearIndependent ℚ ![(1 : ℂ), (w : ℂ) / lam] := by
  rw [Fintype.linearIndependent_iff]
  intro g h i
  rw [Fin.sum_univ_two] at h
  change (g 0 : ℂ) * 1 + (g 1 : ℂ) * ((w : ℂ) / lam) = 0 at h
  have hrel : g 0 • lam + g 1 • (w : ℂ) = 0 := by
    change (g 0 : ℂ) * lam + (g 1 : ℂ) * (w : ℂ) = 0
    calc
      _ = ((g 0 : ℂ) * 1 + (g 1 : ℂ) * ((w : ℂ) / lam)) * lam := by
        rw [add_mul, mul_one, mul_assoc (g 1 : ℂ), div_mul_cancel₀ _ hlam0]
      _ = 0 := by rw [h, zero_mul]
  have he : g 0 • lam = -(g 1 • (w : ℂ)) := by
    calc
      _ = (g 0 • lam + g 1 • (w : ℂ)) - g 1 • (w : ℂ) := by abel
      _ = _ := by rw [hrel, zero_sub]
  have hm : g 0 • lam ∈ W := by
    rw [he]
    exact W.neg_mem (W.smul_mem _ w.property)
  have h0 : g 0 = 0 := by
    by_contra hn
    have hh := W.smul_mem (g 0)⁻¹ hm
    rw [smul_smul, inv_mul_cancel₀ hn, one_smul] at hh
    exact hW hh
  have h1 : g 1 = 0 := by
    rw [h0, zero_smul, zero_add] at hrel
    exact (smul_eq_zero.mp hrel).resolve_right (fun hz => hw (Subtype.ext hz))
  fin_cases i
  · exact h0
  · exact h1

/-- An external nonzero compatible direction consumes one of the two
dimensions allowed by six exponentials. -/
theorem compatible_finite_subspace_rank_le_one (hSix : SixExponentials)
    (s : ℂ) (hs : LinearIndependent ℚ ![(1 : ℂ), s])
    (S : Submodule ℚ ℂ) [FiniteDimensional ℚ S]
    (hS : S ≤ compatibilitySubmodule s) (lam : ℂ)
    (hlam0 : lam ≠ 0) (hlam : lam ∈ compatibilitySubmodule s)
    (hnot : lam ∉ S) :
    finrank ℚ S ≤ 1 := by
  let A : Submodule ℚ ℂ := ℚ ∙ lam
  have hA : A ≤ compatibilitySubmodule s :=
    (Submodule.span_singleton_le_iff_mem lam (compatibilitySubmodule s)).mpr hlam
  have hbound := compatible_finite_subspace_rank_le_two hSix s hs (S ⊔ A)
    (sup_le hS hA)
  have hdis : Disjoint S A := Submodule.disjoint_span_singleton_of_not_mem hnot
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq S A
  rw [hdis.eq_bot, finrank_bot, add_zero] at hdim
  have h1 : finrank ℚ A = 1 := finrank_span_singleton hlam0
  omega

/-- The evaluation kernel has dimension at most two in general and at
most one when the parameter space excludes the external bridge. -/
theorem referentialEvaluation_kernel_bounds (hSix : SixExponentials)
    (lam : ℂ) (hlam0 : lam ≠ 0) (hlam : lam ∈ LogAlg)
    (P W : Submodule ℚ ℂ) [FiniteDimensional ℚ P]
    (hP : P ≤ logAlgSubmodule) (hW : W ≤ logAlgSubmodule)
    (hWnot : lam ∉ W) (w : W) (hw : w ≠ 0) :
    finrank ℚ (LinearMap.ker ((referentialEvaluation lam P W).flip w)) ≤ 2 ∧
    (lam ∉ P →
      finrank ℚ (LinearMap.ker ((referentialEvaluation lam P W).flip w)) ≤ 1) := by
  let K := LinearMap.ker ((referentialEvaluation lam P W).flip w)
  let f : K →ₗ[ℚ] ℂ := P.subtype.comp K.subtype
  let S := LinearMap.range f
  let s : ℂ := (w : ℂ) / lam
  have hs : LinearIndependent ℚ ![(1 : ℂ), s] :=
    normalized_pair_independent lam hlam0 W hWnot w hw
  have hSP : S ≤ P := by
    rintro z ⟨v, rfl⟩
    exact (v : P).property
  have hS : S ≤ compatibilitySubmodule s := by
    rintro z ⟨v, rfl⟩
    apply (mem_compatibilitySubmodule s (f v)).mpr
    constructor
    · exact hP (v : P).property
    · have hv : referentialEvaluation lam P W (v : P) w = 0 := v.property
      have h := (referentialEvaluation_eq_zero_iff lam P W (v : P) w).mp hv
      have he : s * f v = (((v : P) : ℂ) / lam) * (w : ℂ) := by
        change ((w : ℂ) / lam) * ((v : P) : ℂ) =
          (((v : P) : ℂ) / lam) * (w : ℂ)
        simp only [div_eq_mul_inv]
        ring
      rw [he]
      exact h
  have hlamV : lam ∈ compatibilitySubmodule s := by
    apply (mem_compatibilitySubmodule s lam).mpr
    refine ⟨hlam, ?_⟩
    change ((w : ℂ) / lam) * lam ∈ LogAlg
    rw [div_mul_cancel₀ _ hlam0]
    exact hW w.property
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    exact hab
  have hnull := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.ker_eq_bot.mpr hf, finrank_bot, add_zero] at hnull
  change finrank ℚ S = finrank ℚ K at hnull
  constructor
  · have h := compatible_finite_subspace_rank_le_two hSix s hs S hS
    change finrank ℚ K ≤ 2
    omega
  · intro hPnot
    have hn : lam ∉ S := fun hm => hPnot (hSP hm)
    have h := compatible_finite_subspace_rank_le_one hSix s hs S hS lam hlam0 hlamV hn
    change finrank ℚ K ≤ 1
    omega

/-- RRT-08 and RRT-11-A: a finite separating parameter exists under
either the general bound or the improved bound excluding the bridge. -/
theorem exists_referential_separator (hSix : SixExponentials)
    (lam : ℂ) (hlam0 : lam ≠ 0) (hlam : lam ∈ LogAlg)
    (P W : Submodule ℚ ℂ) [FiniteDimensional ℚ P] [FiniteDimensional ℚ W]
    (hP : P ≤ logAlgSubmodule) (hW : W ≤ logAlgSubmodule)
    (hWnot : lam ∉ W)
    (hdim : finrank ℚ W + 2 ≤ finrank ℚ P ∨
      (lam ∉ P ∧ finrank ℚ W + 1 ≤ finrank ℚ P)) :
    ∃ u : P, ((u : ℂ) / lam) * lam ∈ LogAlg ∧
      ∀ w : W, w ≠ 0 → ((u : ℂ) / lam) * (w : ℂ) ∉ LogAlg := by
  let T := referentialEvaluation lam P W
  have hex : ∃ u : P, Function.Injective (T u) := by
    rcases hdim with hd | ⟨hn, hd⟩
    · exact exists_injective_of_effective_bound T 2 hd
        (fun w hw => (referentialEvaluation_kernel_bounds hSix lam hlam0 hlam
          P W hP hW hWnot w hw).1)
    · exact exists_injective_of_effective_bound T 1 hd
        (fun w hw => (referentialEvaluation_kernel_bounds hSix lam hlam0 hlam
          P W hP hW hWnot w hw).2 hn)
  obtain ⟨u, hu⟩ := hex
  refine ⟨u, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ hlam0]
    exact hP u.property
  · intro w hw hm
    have he : T u w = 0 := (referentialEvaluation_eq_zero_iff lam P W u w).mpr hm
    exact hw (hu (by rw [he, map_zero]))

/-- Real separating multiplier, with nonrationality if the testing
space is nonzero. The real-line constraint is explicit. -/
theorem exists_real_referential_separator (hSix : SixExponentials)
    (lam : ℂ) (hlam0 : lam ≠ 0) (hlam : lam ∈ LogAlg)
    (P W : Submodule ℚ ℂ) [FiniteDimensional ℚ P] [FiniteDimensional ℚ W]
    (hP : P ≤ logAlgSubmodule) (hW : W ≤ logAlgSubmodule)
    (hWnot : lam ∉ W)
    (hdim : finrank ℚ W + 2 ≤ finrank ℚ P ∨
      (lam ∉ P ∧ finrank ℚ W + 1 ≤ finrank ℚ P))
    (hreal : ∀ u : P, ∃ t : ℝ, (u : ℂ) / lam = (t : ℂ))
    (hne : ∃ w : W, w ≠ 0) :
    ∃ t : ℝ, (t : ℂ) * lam ∈ LogAlg ∧
      (∀ w : W, w ≠ 0 → (t : ℂ) * (w : ℂ) ∉ LogAlg) ∧
      ∀ q : ℚ, (t : ℂ) ≠ (q : ℂ) := by
  obtain ⟨u, ha, hr⟩ := exists_referential_separator hSix lam hlam0 hlam
    P W hP hW hWnot hdim
  obtain ⟨t, ht⟩ := hreal u
  rw [ht] at ha hr
  refine ⟨t, ha, hr, ?_⟩
  intro q hq
  obtain ⟨w, hw⟩ := hne
  apply hr w hw
  rw [hq]
  exact logAlg_rat_smul q (w : ℂ) (hW w.property)

end ReferentialSeparation

section QuantitativePencil

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Polynomial matrix pencil over the rationals. -/
noncomputable def pencilPolynomial (A B : Matrix ι ι ℚ) : Matrix ι ι (Polynomial ℚ) :=
  Matrix.of fun i j => Polynomial.C (A i j) + Polynomial.X * Polynomial.C (B i j)

theorem pencilPolynomial_eval_det (A B : Matrix ι ι ℚ) (q : ℚ) :
    (pencilPolynomial A B).det.eval q = (A + q • B).det := by
  change (Polynomial.evalRingHom q) (pencilPolynomial A B).det = _
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  change Polynomial.eval q (Polynomial.C (A i j) +
    Polynomial.X * Polynomial.C (B i j)) = _
  simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact mul_comm (B i j) q

omit [Fintype ι] [DecidableEq ι] in
theorem pencilPolynomial_entry_degree (A B : Matrix ι ι ℚ) (i j : ι) :
    ((pencilPolynomial A B) i j).natDegree ≤ 1 := by
  change (Polynomial.C (A i j) + Polynomial.X * Polynomial.C (B i j)).natDegree ≤ 1
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · simp
  · exact Polynomial.natDegree_mul_le.trans (by simp)

theorem pencilPolynomial_det_degree (A B : Matrix ι ι ℚ) :
    (pencilPolynomial A B).det.natDegree ≤ Fintype.card ι := by
  classical
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s _
  have h : (∏ i : ι, pencilPolynomial A B (s i) i).natDegree ≤ Fintype.card ι := by
    refine (Polynomial.natDegree_prod_le Finset.univ _).trans ?_
    calc
      _ ≤ ∑ _i : ι, (1 : ℕ) :=
        Finset.sum_le_sum (fun i _ => pencilPolynomial_entry_degree A B (s i) i)
      _ = _ := by simp
  rw [Units.smul_def]
  change (((Equiv.Perm.sign s : ℤˣ) : ℤ) •
    ∏ i : ι, pencilPolynomial A B (s i) i).natDegree ≤ Fintype.card ι
  have he : (((Equiv.Perm.sign s : ℤˣ) : ℤ) •
      ∏ i : ι, pencilPolynomial A B (s i) i) =
      (Polynomial.C (((Equiv.Perm.sign s : ℤˣ) : ℤ) : ℚ)) *
        ∏ i : ι, pencilPolynomial A B (s i) i := by
    simp [zsmul_eq_mul]
  rw [he]
  exact (Polynomial.natDegree_C_mul_le _ _).trans h

/-- The highest potentially nonzero coefficient is the determinant of B. -/
theorem pencilPolynomial_det_top_coeff (A B : Matrix ι ι ℚ) :
    (pencilPolynomial A B).det.coeff (Fintype.card ι) = B.det := by
  classical
  rw [Matrix.det_apply, Matrix.det_apply B, Polynomial.finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro s _
  have h := Polynomial.coeff_prod_of_natDegree_le Finset.univ
    (fun i : ι => pencilPolynomial A B (s i) i) 1
    (fun i _ => pencilPolynomial_entry_degree A B (s i) i)
  have hentry (i : ι) : (pencilPolynomial A B (s i) i).coeff 1 = B (s i) i := by
    change (Polynomial.C (A (s i) i) + Polynomial.X * Polynomial.C (B (s i) i)).coeff 1 = _
    simp [mul_comm (Polynomial.X : Polynomial ℚ) (Polynomial.C (B (s i) i)),
      Polynomial.coeff_C_mul_X]
  simp only [Finset.card_univ, mul_one, hentry] at h
  rw [Units.smul_def, Units.smul_def, Polynomial.coeff_smul, h]

/-- The determinant degree drops when the leading matrix is singular. -/
theorem pencilPolynomial_singular_degree (A B : Matrix ι ι ℚ)
    (hd : 1 ≤ Fintype.card ι) (hB : B.det = 0) :
    (pencilPolynomial A B).det.natDegree ≤ Fintype.card ι - 1 := by
  have hdeg := pencilPolynomial_det_degree A B
  have hc := pencilPolynomial_det_top_coeff A B
  rw [hB] at hc
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_cases he : n = Fintype.card ι
  · rwa [he]
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- A zero-column replacement yields an admissible *integer* pencil
parameter in 1,...,d-1, provided the leading matrix is singular. -/
theorem zero_column_pencil_finite_rank_step
    (A B : Matrix ι ι ℚ) (j : ι) (hd : 1 ≤ Fintype.card ι)
    (hz : ∀ i, A i j = 0) (hB : B.det = 0)
    (hreplace : (Matrix.of fun i k => if k = j then B i k else A i k).det ≠ 0) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ Fintype.card ι - 1 ∧ (A + (q : ℚ) • B).det ≠ 0 := by
  let p := (pencilPolynomial A B).det
  obtain ⟨q, _, hq⟩ := zero_column_pencil_rank_step A B j hz hreplace
  have hp : p ≠ 0 := by
    intro hh
    have he := pencilPolynomial_eval_det A B q
    change p.eval q = _ at he
    rw [hh, Polynomial.eval_zero] at he
    exact hq he.symm
  have hdg : p.natDegree ≤ Fintype.card ι - 1 :=
    pencilPolynomial_singular_degree A B hd hB
  have hz0 : p.eval 0 = 0 := by
    change (pencilPolynomial A B).det.eval 0 = 0
    rw [pencilPolynomial_eval_det, zero_smul, add_zero]
    exact Matrix.det_eq_zero_of_column_eq_zero j hz
  obtain ⟨n, hn, hn', hne⟩ := nonzero_on_candidate_line (Fintype.card ι) hd p hp hdg hz0
  refine ⟨n, hn, hn', ?_⟩
  rw [← pencilPolynomial_eval_det]
  exact hne

end QuantitativePencil

section QuantitativeLinear

variable {W B : Type*}
  [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
  [AddCommGroup B] [Module ℚ B]

theorem finite_rank_step_of_independent_replacement {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (F G : W →ₗ[ℚ] B) (x : ι → W) (j : ι)
    (hz : F (x j) = 0)
    (hi : LinearIndependent ℚ (fun k => if k = j then G (x k) else F (x k)))
    (hd : 1 ≤ Fintype.card ι) (hG : finrank ℚ (LinearMap.range G) < Fintype.card ι) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ Fintype.card ι - 1 ∧ Fintype.card ι ≤
      finrank ℚ (LinearMap.range (F + (q : ℚ) • G)) := by
  classical
  let y : ι → B := fun k => if k = j then G (x k) else F (x k)
  let L := Fintype.linearCombination ℚ y
  have hinj : Function.Injective L :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp hi
  obtain ⟨coord, hleft⟩ := L.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  have hcoord (k : ι) : coord (y k) = Pi.single k (1 : ℚ) := by
    have h := DFunLike.congr_fun hleft (Pi.single k (1 : ℚ))
    simpa only [L, LinearMap.comp_apply, Fintype.linearCombination_apply_single,
      one_smul, LinearMap.id_apply] using h
  let A : Matrix ι ι ℚ := Matrix.of fun i k => coord (F (x k)) i
  let C : Matrix ι ι ℚ := Matrix.of fun i k => coord (G (x k)) i
  have hA0 (i : ι) : A i j = 0 := by
    change coord (F (x j)) i = 0
    rw [hz, map_zero]
    rfl
  have hreplace : (Matrix.of fun i k => if k = j then C i k else A i k) =
      (1 : Matrix ι ι ℚ) := by
    ext i k
    change (if k = j then coord (G (x k)) i else coord (F (x k)) i) = _
    have hh := congrFun (hcoord k) i
    by_cases hk : k = j
    · simp only [y, if_pos hk] at hh ⊢
      rw [hh]
      by_cases hki : i = k <;> simp [Pi.single_apply, Matrix.one_apply, hki]
    · simp only [y, if_neg hk] at hh ⊢
      rw [hh]
      by_cases hki : i = k <;> simp [Pi.single_apply, Matrix.one_apply, hki]
  have hdet : (Matrix.of fun i k => if k = j then C i k else A i k).det ≠ 0 := by
    rw [hreplace, Matrix.det_one]
    exact one_ne_zero
  have hsing : C.det = 0 := by
    by_contra hn
    have hc : LinearIndependent ℚ C.col :=
      Matrix.linearIndependent_cols_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det C).mpr (isUnit_iff_ne_zero.mpr hn))
    have he : C.col = coord ∘ (fun k => G (x k)) := by
      rfl
    rw [he] at hc
    have hli : LinearIndependent ℚ (fun k => G (x k)) :=
      LinearIndependent.of_comp coord hc
    have hspan : Submodule.span ℚ (Set.range (fun k => G (x k))) ≤
        LinearMap.range G := by
      apply Submodule.span_le.mpr
      rintro z ⟨k, rfl⟩
      exact ⟨x k, rfl⟩
    have hb := Submodule.finrank_mono hspan
    rw [finrank_span_eq_card hli] at hb
    omega
  obtain ⟨q, hq, hq', hqdet⟩ := zero_column_pencil_finite_rank_step A C j hd hA0 hsing hdet
  have hcols : LinearIndependent ℚ (A + (q : ℚ) • C).col :=
    Matrix.linearIndependent_cols_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det (A + (q : ℚ) • C)).mpr (isUnit_iff_ne_zero.mpr hqdet))
  have heq : (A + (q : ℚ) • C).col = coord ∘ (fun k => (F + (q : ℚ) • G) (x k)) := by
    funext k i
    change (A + (q : ℚ) • C) i k = coord ((F + (q : ℚ) • G) (x k)) i
    simp [A, C, Matrix.add_apply, Matrix.smul_apply, LinearMap.add_apply,
      LinearMap.smul_apply, map_add, map_smul, Pi.add_apply, Pi.smul_apply]
  rw [heq] at hcols
  have hli : LinearIndependent ℚ (fun k => (F + (q : ℚ) • G) (x k)) :=
    LinearIndependent.of_comp coord hcols
  have hspan : Submodule.span ℚ (Set.range (fun k => (F + (q : ℚ) • G) (x k))) ≤
      LinearMap.range (F + (q : ℚ) • G) := by
    apply Submodule.span_le.mpr
    rintro z ⟨k, rfl⟩
    exact ⟨x k, rfl⟩
  have hb := Submodule.finrank_mono hspan
  rw [finrank_span_eq_card hli] at hb
  exact ⟨q, hq, hq', hb⟩

theorem finite_rank_increases_of_kernel_escape
    (F G : W →ₗ[ℚ] B) (w : W) (hw : w ∈ LinearMap.ker F)
    (he : G w ∉ LinearMap.range F)
    (hG : finrank ℚ (LinearMap.range G) ≤ finrank ℚ (LinearMap.range F)) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ finrank ℚ (LinearMap.range F) ∧
      finrank ℚ (LinearMap.range F) <
        finrank ℚ (LinearMap.range (F + (q : ℚ) • G)) := by
  classical
  let r := finrank ℚ (LinearMap.range F)
  let b := Module.finBasis ℚ (LinearMap.range F)
  have hex (i : Fin r) : ∃ u : W, F u = (b i : B) := (b i).property
  choose pre hpre using hex
  let x : Fin r ⊕ Unit → W := Sum.elim pre (fun _ => w)
  let j : Fin r ⊕ Unit := Sum.inr ()
  have hquot : LinearIndependent ℚ
      (Submodule.Quotient.mk (p := LinearMap.range F) ∘ (fun _ : Unit => G w)) := by
    apply (linearIndependent_unique_iff _).mpr
    change Submodule.Quotient.mk (p := LinearMap.range F) (G w) ≠ 0
    intro h
    exact he ((Submodule.Quotient.mk_eq_zero (LinearMap.range F)).mp h)
  have hb := b.linearIndependent.sumElim_of_quotient (fun _ : Unit => G w) hquot
  have hy : (fun k => if k = j then G (x k) else F (x k)) =
      Sum.elim (fun i : Fin r => (b i : B)) (fun _ : Unit => G w) := by
    funext k
    cases k with
    | inl i => simp [x, j, hpre]
    | inr u =>
      cases u
      simp [x, j]
  have hli : LinearIndependent ℚ (fun k => if k = j then G (x k) else F (x k)) := by
    rw [hy]
    exact hb
  have hz : F (x j) = 0 := by
    change F w = 0
    exact hw
  have hc : Fintype.card (Fin r ⊕ Unit) = r + 1 := by simp
  have hd : 1 ≤ Fintype.card (Fin r ⊕ Unit) := by omega
  have hg : finrank ℚ (LinearMap.range G) < Fintype.card (Fin r ⊕ Unit) := by
    change finrank ℚ (LinearMap.range G) ≤ r at hG
    omega
  obtain ⟨q, hq, hq', hr⟩ := finite_rank_step_of_independent_replacement F G x j hz hli hd hg
  rw [hc] at hq' hr
  exact ⟨q, hq, by change q ≤ r; omega, by change r < _; omega⟩


variable {P : Type*} [AddCommGroup P] [Module ℚ P]

/-- A fixed star of basis directions and short integer pencils suffices
under row bounds and nullity at most one for each basis member. -/
theorem exists_quadratic_basis_candidate {ι : Type*} [Fintype ι]
    (T : P →ₗ[ℚ] W →ₗ[ℚ] B) (b : Basis ι ℚ P) (i0 : ι)
    (hrow : ∀ w : W, w ≠ 0 → finrank ℚ W ≤ finrank ℚ (LinearMap.range (T.flip w)))
    (hcol : ∀ i : ι, finrank ℚ (LinearMap.ker (T (b i))) ≤ 1) :
    (∃ i : ι, Function.Injective (T (b i))) ∨
    ∃ j : ι, j ≠ i0 ∧ ∃ q : ℕ, 1 ≤ q ∧ q ≤ finrank ℚ W - 1 ∧
      Function.Injective (T (b i0 + (q : ℚ) • b j)) := by
  classical
  by_cases h : ∃ i : ι, Function.Injective (T (b i))
  · exact Or.inl h
  right
  have hnot (i : ι) : ¬ Function.Injective (T (b i)) := fun hi => h ⟨i, hi⟩
  have hker (i : ι) : LinearMap.ker (T (b i)) ≠ ⊥ :=
    fun hi => hnot i (LinearMap.ker_eq_bot.mp hi)
  have hdim (i : ι) : finrank ℚ (LinearMap.range (T (b i))) = finrank ℚ W - 1 := by
    have hn := LinearMap.finrank_range_add_finrank_ker (T (b i))
    have hc := hcol i
    have hp : finrank ℚ (LinearMap.ker (T (b i))) ≠ 0 :=
      fun hz => hker i (Submodule.finrank_eq_zero.mp hz)
    omega
  let F := T (b i0)
  have hwex : ∃ w : W, w ∈ LinearMap.ker F ∧ w ≠ 0 := by
    by_contra hn
    apply hker i0
    apply le_antisymm ?_ bot_le
    intro w hw
    rw [Submodule.mem_bot]
    by_contra hw0
    exact hn ⟨w, hw, hw0⟩
  obtain ⟨w, hw, hw0⟩ := hwex
  have hj : ∃ j : ι, T (b j) w ∉ LinearMap.range F := by
    by_contra hn
    have hb (i : ι) : T (b i) w ∈ LinearMap.range F := by
      by_contra hi
      exact hn ⟨i, hi⟩
    have hle : LinearMap.range (T.flip w) ≤ LinearMap.range F := by
      rintro z ⟨v, rfl⟩
      have hm : (T.flip w) (∑ i, b.repr v i • b i) ∈ LinearMap.range F := by
        rw [map_sum]
        apply Submodule.sum_mem
        intro i _
        rw [map_smul]
        exact (LinearMap.range F).smul_mem _ (hb i)
      rwa [b.sum_repr] at hm
    have hr := Submodule.finrank_mono hle
    have hh := hrow w hw0
    have he := hdim i0
    change finrank ℚ (LinearMap.range F) = finrank ℚ W - 1 at he
    have hp := LinearMap.finrank_range_add_finrank_ker F
    have hk : finrank ℚ (LinearMap.ker F) ≠ 0 :=
      fun hz => hker i0 (Submodule.finrank_eq_zero.mp hz)
    omega
  obtain ⟨j, hj⟩ := hj
  have hj0 : j ≠ i0 := by
    intro he
    subst j
    exact hj ⟨w, rfl⟩
  have hg : finrank ℚ (LinearMap.range (T (b j))) ≤ finrank ℚ (LinearMap.range F) := by
    change _ ≤ finrank ℚ (LinearMap.range (T (b i0)))
    rw [hdim j, hdim i0]
  obtain ⟨q, hq, hq', hr⟩ := finite_rank_increases_of_kernel_escape F (T (b j)) w hw hj hg
  have he := hdim i0
  change finrank ℚ (LinearMap.range F) = finrank ℚ W - 1 at he
  have hfull : Function.Injective (T (b i0 + (q : ℚ) • b j)) := by
    rw [map_add, map_smul]
    change Function.Injective (F + (q : ℚ) • T (b j))
    rw [← LinearMap.ker_eq_bot]
    apply Submodule.finrank_eq_zero.mp
    have hnull := LinearMap.finrank_range_add_finrank_ker (F + (q : ℚ) • T (b j))
    omega
  exact ⟨j, hj0, q, hq, by omega, hfull⟩

end QuantitativeLinear

section QuantitativeReferential

/-- The evaluation is symmetric when the parameter and testing spaces
are exchanged. -/
theorem referentialEvaluation_flip (lam : ℂ) (P W : Submodule ℚ ℂ) :
    (referentialEvaluation lam W P).flip = referentialEvaluation lam P W := by
  ext u w
  change logAlgSubmodule.mkQ (((w : ℂ) / lam) * (u : ℂ)) =
    logAlgSubmodule.mkQ (((u : ℂ) / lam) * (w : ℂ))
  congr 1
  simp only [div_eq_mul_inv]
  ring

/-- Column nullity bound for every nonzero parameter in an effective space. -/
theorem referentialEvaluation_column_bound (hSix : SixExponentials)
    (lam : ℂ) (hlam0 : lam ≠ 0) (hlam : lam ∈ LogAlg)
    (P W : Submodule ℚ ℂ) [FiniteDimensional ℚ W]
    (hP : P ≤ logAlgSubmodule) (hW : W ≤ logAlgSubmodule)
    (hPnot : lam ∉ P) (hWnot : lam ∉ W)
    (u : P) (hu : u ≠ 0) :
    finrank ℚ (LinearMap.ker (referentialEvaluation lam P W u)) ≤ 1 := by
  have h := (referentialEvaluation_kernel_bounds hSix lam hlam0 hlam W P
    hW hP hPnot u hu).2 hWnot
  rw [referentialEvaluation_flip] at h
  exact h

/-- A fixed indexed list: the basis and the short pencils based at its
first member. The second index represents the positive integer q+1. -/
noncomputable def quadraticCandidate {P : Type*} [AddCommGroup P] [Module ℚ P]
    (d : ℕ) (b : Basis (Fin (d + 1)) ℚ P) :
    (Fin (d + 1) ⊕ (Fin d × Fin (d - 1))) → P
  | Sum.inl i => b i
  | Sum.inr (j, q) => b 0 + ((q.val + 1 : ℕ) : ℚ) • b j.succ

theorem quadraticCandidate_index_card (d : ℕ) (hd : 1 ≤ d) :
    Fintype.card (Fin (d + 1) ⊕ (Fin d × Fin (d - 1))) = d ^ 2 + 1 := by
  rw [Fintype.card_sum, Fintype.card_prod]
  simp only [Fintype.card_fin]
  exact candidate_count d hd

/-- The indexed candidate family has no repeated parameter. -/
theorem quadraticCandidate_injective {P : Type*} [AddCommGroup P] [Module ℚ P]
    (d : ℕ) (b : Basis (Fin (d + 1)) ℚ P) :
    Function.Injective (quadraticCandidate d b) := by
  classical
  have hcoord (j : Fin d) (q : Fin (d - 1)) (k : Fin (d + 1)) :
      b.repr (quadraticCandidate d b (Sum.inr (j, q))) k =
        (if (0 : Fin (d + 1)) = k then 1 else 0) +
        ((q.val + 1 : ℕ) : ℚ) * (if j.succ = k then 1 else 0) := by
    simp only [quadraticCandidate, map_add, map_smul, Finsupp.add_apply,
      Finsupp.smul_apply, Basis.repr_self_apply, smul_eq_mul]
  have hpositive (q : Fin (d - 1)) : (0 : ℚ) < ((q.val + 1 : ℕ) : ℚ) := by
    positivity
  have hmixed (i : Fin (d + 1)) (j : Fin d) (q : Fin (d - 1)) :
      quadraticCandidate d b (Sum.inl i) ≠ quadraticCandidate d b (Sum.inr (j, q)) := by
    intro h
    have h0 := congrArg (fun x : P => b.repr x 0) h
    change b.repr (b i) 0 = b.repr (quadraticCandidate d b (Sum.inr (j, q))) 0 at h0
    rw [Basis.repr_self_apply, hcoord j q 0] at h0
    have hi : i = 0 := by
      by_contra hn
      have hz : (0 : ℚ) = 1 := by
        simpa only [hn, if_false, if_pos rfl, Fin.succ_ne_zero, mul_zero, add_zero] using h0
      exact zero_ne_one hz
    subst i
    have hj := congrArg (fun x : P => b.repr x j.succ) h
    change b.repr (b 0) j.succ =
      b.repr (quadraticCandidate d b (Sum.inr (j, q))) j.succ at hj
    rw [Basis.repr_self_apply, hcoord j q j.succ] at hj
    have hj0 : (0 : Fin (d + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    have hz : (0 : ℚ) = ((q.val + 1 : ℕ) : ℚ) := by
      simpa only [hj0, if_false, if_pos rfl, if_true, zero_add, mul_one] using hj
    exact (ne_of_gt (hpositive q)) hz.symm
  intro x y h
  rcases x with i | ⟨j, q⟩ <;> rcases y with k | ⟨l, r⟩
  · exact congrArg Sum.inl (b.injective h)
  · exact False.elim (hmixed i l r h)
  · exact False.elim (hmixed k j q h.symm)
  · have hh := congrArg (fun x : P => b.repr x j.succ) h
    change b.repr (quadraticCandidate d b (Sum.inr (j, q))) j.succ =
      b.repr (quadraticCandidate d b (Sum.inr (l, r))) j.succ at hh
    rw [hcoord j q j.succ, hcoord l r j.succ] at hh
    have hj0 : (0 : Fin (d + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    have hlj : l = j := by
      by_cases heq : l = j
      · exact heq
      · have hs : l.succ ≠ j.succ := fun he => heq (Fin.succ_injective d he)
        have hz : ((q.val + 1 : ℕ) : ℚ) = 0 := by
          simpa only [hj0, hs, if_false, if_pos rfl, if_true, zero_add, mul_one, mul_zero] using hh
        exact False.elim ((ne_of_gt (hpositive q)) hz)
    subst l
    have he : ((q.val + 1 : ℕ) : ℚ) = ((r.val + 1 : ℕ) : ℚ) := by
      simpa only [hj0, if_false, if_pos rfl, if_true, zero_add, mul_one] using hh
    have hv : q.val + 1 = r.val + 1 := by exact_mod_cast he
    have hqr : q = r := by
      apply Fin.ext
      omega
    subst r
    rfl

/-- The actual finite set of candidates contains precisely d^2+1 elements. -/
theorem quadraticCandidate_finset_card {P : Type*} [AddCommGroup P] [Module ℚ P]
    [DecidableEq P] (d : ℕ) (hd : 1 ≤ d) (b : Basis (Fin (d + 1)) ℚ P) :
    (Finset.univ.image (quadraticCandidate d b)).card = d ^ 2 + 1 := by
  rw [Finset.card_image_of_injective _ (quadraticCandidate_injective d b),
    Finset.card_univ, quadraticCandidate_index_card d hd]

/-- RRT-11-B for a chosen effective parameter space and its basis.
No decision procedure for logarithmic membership is assumed. -/
theorem exists_quadratic_referential_candidate (hSix : SixExponentials)
    (lam : ℂ) (hlam0 : lam ≠ 0) (hlam : lam ∈ LogAlg)
    (P W : Submodule ℚ ℂ) [FiniteDimensional ℚ P] [FiniteDimensional ℚ W]
    (hP : P ≤ logAlgSubmodule) (hW : W ≤ logAlgSubmodule)
    (hPnot : lam ∉ P) (hWnot : lam ∉ W)
    (b : Basis (Fin (finrank ℚ W + 1)) ℚ P) :
    ∃ a : Fin (finrank ℚ W + 1) ⊕
        (Fin (finrank ℚ W) × Fin (finrank ℚ W - 1)),
      let u := quadraticCandidate (finrank ℚ W) b a
      ((u : ℂ) / lam) * lam ∈ LogAlg ∧
      ∀ w : W, w ≠ 0 → ((u : ℂ) / lam) * (w : ℂ) ∉ LogAlg := by
  let d := finrank ℚ W
  let T := referentialEvaluation lam P W
  have hdim : finrank ℚ W + 1 ≤ finrank ℚ P := by
    rw [finrank_eq_card_basis b, Fintype.card_fin]
  have hrow := row_bound_of_kernel_bound T 1 hdim
    (fun w hw => (referentialEvaluation_kernel_bounds hSix lam hlam0 hlam
      P W hP hW hWnot w hw).2 hPnot)
  have hcol (i : Fin (d + 1)) : finrank ℚ (LinearMap.ker (T (b i))) ≤ 1 :=
    referentialEvaluation_column_bound hSix lam hlam0 hlam P W hP hW
      hPnot hWnot (b i) (b.ne_zero i)
  have hgood (a : Fin (d + 1) ⊕ (Fin d × Fin (d - 1)))
      (hi : Function.Injective (T (quadraticCandidate d b a))) :
      let u := quadraticCandidate d b a
      ((u : ℂ) / lam) * lam ∈ LogAlg ∧
      ∀ w : W, w ≠ 0 → ((u : ℂ) / lam) * (w : ℂ) ∉ LogAlg := by
    dsimp only
    constructor
    · rw [div_mul_cancel₀ _ hlam0]
      exact hP (quadraticCandidate d b a).property
    · intro w hw hm
      have he : T (quadraticCandidate d b a) w = 0 :=
        (referentialEvaluation_eq_zero_iff lam P W (quadraticCandidate d b a) w).mpr hm
      exact hw (hi (by rw [he, map_zero]))
  rcases exists_quadratic_basis_candidate T b 0 hrow hcol with ⟨i, hi⟩ | ⟨j, hj, q, hq, hq', hi⟩
  · exact ⟨Sum.inl i, hgood (Sum.inl i) hi⟩
  · obtain ⟨k, hk⟩ := Fin.exists_succ_eq_of_ne_zero hj
    let n : Fin (d - 1) := ⟨q - 1, by change q ≤ d - 1 at hq'; omega⟩
    have hn : n.val + 1 = q := by dsimp [n]; omega
    have hcan : quadraticCandidate d b (Sum.inr (k, n)) =
        b 0 + (q : ℚ) • b j := by
      change b 0 + ((n.val + 1 : ℕ) : ℚ) • b k.succ = _
      rw [hn, hk]
    apply Exists.intro (Sum.inr (k, n))
    apply hgood
    rw [hcan]
    exact hi

end QuantitativeReferential

section EffectiveParameterSpace

/-- Shrink a finite-dimensional parameter space to any prescribed
dimension not exceeding its own. -/
theorem exists_subspace_exact_finrank (S : Submodule ℚ ℂ)
    [FiniteDimensional ℚ S] (n : ℕ) (hn : n ≤ finrank ℚ S) :
    ∃ Q : Submodule ℚ ℂ, Q ≤ S ∧ finrank ℚ Q = n := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hn
  let a : Fin n → ℂ := fun i => (v i : ℂ)
  have ha : LinearIndependent ℚ a := hv.map' S.subtype S.ker_subtype
  let Q := Submodule.span ℚ (Set.range a)
  have hQ : Q ≤ S := by
    apply Submodule.span_le.mpr
    rintro z ⟨i, rfl⟩
    exact (v i).property
  refine ⟨Q, hQ, ?_⟩
  change finrank ℚ (Submodule.span ℚ (Set.range a)) = n
  rw [finrank_span_eq_card ha, Fintype.card_fin]

/-- Remove the bridge direction from the original parameter space.
The loss of dimension is precisely one when the bridge belongs to it,
and zero otherwise. -/
theorem exists_effective_parameter_space (lam : ℂ) (hlam0 : lam ≠ 0)
    (P : Submodule ℚ ℂ) [FiniteDimensional ℚ P] (n : ℕ)
    (hdim : n + 1 ≤ finrank ℚ ↥(P ⊔ (ℚ ∙ lam) : Submodule ℚ ℂ)) :
    ∃ S : Submodule ℚ ℂ, S ≤ P ∧ lam ∉ S ∧ n ≤ finrank ℚ S := by
  classical
  let A : Submodule ℚ ℂ := ℚ ∙ lam
  have hA : finrank ℚ A = 1 := finrank_span_singleton hlam0
  change n + 1 ≤ finrank ℚ ↥(P ⊔ A : Submodule ℚ ℂ) at hdim
  by_cases hm : lam ∈ P
  · have hle : A ≤ P := (Submodule.span_singleton_le_iff_mem lam P).mpr hm
    rw [sup_of_le_left hle] at hdim
    let x : P := ⟨lam, hm⟩
    have hx : x ≠ 0 := by
      intro h
      exact hlam0 (congrArg Subtype.val h)
    let U : Submodule ℚ P := ℚ ∙ x
    obtain ⟨V, hcompl⟩ := U.exists_isCompl
    have hV := Submodule.finrank_sup_add_finrank_inf_eq U V
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hV
    have hU : finrank ℚ U = 1 := finrank_span_singleton hx
    let f : V →ₗ[ℚ] ℂ := P.subtype.comp V.subtype
    let S := LinearMap.range f
    have hf : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      exact hab
    have hr := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.ker_eq_bot.mpr hf, finrank_bot, add_zero] at hr
    change finrank ℚ S = finrank ℚ V at hr
    refine ⟨S, ?_, ?_, by omega⟩
    · rintro z ⟨v, rfl⟩
      exact (v : P).property
    · rintro ⟨v, hv⟩
      have he : (v : P) = x := by
        apply Subtype.ext
        exact hv
      have hmem : x ∈ V := by
        rw [← he]
        exact v.property
      have hmemU : x ∈ U := Submodule.mem_span_singleton_self x
      have hh : x ∈ U ⊓ V := ⟨hmemU, hmem⟩
      rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hh
      exact hx hh
  · have hdis : Disjoint P A := Submodule.disjoint_span_singleton_of_not_mem hm
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq P A
    rw [hdis.eq_bot, finrank_bot, add_zero] at hsum
    exact ⟨P, le_rfl, hm, by omega⟩

/-- The effective dimension criterion yields a subspace of exactly n
directions independent of the bridge. -/
theorem exists_exact_effective_parameter_space (lam : ℂ) (hlam0 : lam ≠ 0)
    (P : Submodule ℚ ℂ) [FiniteDimensional ℚ P] (n : ℕ)
    (hdim : n + 1 ≤ finrank ℚ ↥(P ⊔ (ℚ ∙ lam) : Submodule ℚ ℂ)) :
    ∃ S : Submodule ℚ ℂ, S ≤ P ∧ lam ∉ S ∧ finrank ℚ S = n := by
  obtain ⟨Q, hQP, hnot, hQ⟩ := exists_effective_parameter_space lam hlam0 P n hdim
  letI : FiniteDimensional ℚ Q := FiniteDimensional.of_injective
    (Submodule.inclusion hQP) (Submodule.inclusion_injective hQP)
  obtain ⟨S, hSQ, hS⟩ := exists_subspace_exact_finrank Q n hQ
  exact ⟨S, hSQ.trans hQP, fun h => hnot (hSQ h), hS⟩

/-- Distinct parameters in a space excluding the bridge cannot differ
by a rational multiple of that bridge. -/
theorem effective_parameters_distinct_mod_bridge (lam : ℂ)
    (S : Submodule ℚ ℂ) (hnot : lam ∉ S)
    (u v : S) (hne : u ≠ v) :
    ∀ q : ℚ, (u : ℂ) - (v : ℂ) ≠ q • lam := by
  intro q he
  have hm : q • lam ∈ S := by
    rw [← he]
    exact S.sub_mem u.property v.property
  by_cases hq : q = 0
  · rw [hq, zero_smul, sub_eq_zero] at he
    exact hne (Subtype.ext he)
  · have hh := S.smul_mem q⁻¹ hm
    rw [smul_smul, inv_mul_cancel₀ hq, one_smul] at hh
    exact hnot hh

/-- The full effective-dimension form of RRT-11-B: a finite subset of
the original parameter space, with exactly d²+1 distinct elements,
contains a separator. The six-exponentials input remains explicit. -/
theorem exists_quadratic_candidate_finset (hSix : SixExponentials)
    (lam : ℂ) (hlam0 : lam ≠ 0) (hlam : lam ∈ LogAlg)
    (P W : Submodule ℚ ℂ) [FiniteDimensional ℚ P] [FiniteDimensional ℚ W]
    (hP : P ≤ logAlgSubmodule) (hW : W ≤ logAlgSubmodule)
    (hWnot : lam ∉ W) (hd : 1 ≤ finrank ℚ W)
    (hdim : finrank ℚ W + 2 ≤ finrank ℚ ↥(P ⊔ (ℚ ∙ lam) : Submodule ℚ ℂ)) :
    ∃ C : Finset ℂ, C.card = (finrank ℚ W) ^ 2 + 1 ∧
      (∀ u ∈ C, u ∈ P) ∧
      (∀ u ∈ C, ∀ v ∈ C, u ≠ v → ∀ q : ℚ, u - v ≠ q • lam) ∧
      ∃ u ∈ C, (u / lam) * lam ∈ LogAlg ∧
        ∀ w : W, w ≠ 0 → (u / lam) * (w : ℂ) ∉ LogAlg := by
  classical
  let d := finrank ℚ W
  obtain ⟨S, hSP, hnot, hS⟩ := exists_exact_effective_parameter_space lam hlam0 P (d + 1) hdim
  letI : FiniteDimensional ℚ S := FiniteDimensional.of_finrank_eq_succ hS
  let b : Basis (Fin (d + 1)) ℚ S := (Module.finBasis ℚ S).reindex (finCongr hS)
  let a : (Fin (d + 1) ⊕ (Fin d × Fin (d - 1))) → ℂ :=
    fun i => ((quadraticCandidate (P := ↥S) d b i : ↥S) : ℂ)
  have ha : Function.Injective a := by
    intro i j hij
    apply quadraticCandidate_injective d b
    exact Subtype.ext hij
  let C := Finset.univ.image a
  have hC : C.card = d ^ 2 + 1 := by
    change (Finset.univ.image a).card = _
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ, quadraticCandidate_index_card d hd]
  have hmem (u : ℂ) (hu : u ∈ C) : u ∈ S := by
    change u ∈ Finset.univ.image a at hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact (quadraticCandidate d b i).property
  obtain ⟨i, hi⟩ := exists_quadratic_referential_candidate hSix lam hlam0 hlam S W
    (hSP.trans hP) hW hnot hWnot b
  refine ⟨C, hC, fun u hu => hSP (hmem u hu), ?_, ?_⟩
  · intro u hu v hv hne q
    exact effective_parameters_distinct_mod_bridge lam S hnot
      ⟨u, hmem u hu⟩ ⟨v, hmem v hv⟩
      (fun he => hne (congrArg Subtype.val he)) q
  · refine ⟨a i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
    exact hi

end EffectiveParameterSpace

section RealTranscendentalCandidates

/-- Gelfond--Schneider in its all-logarithms formulation: the base
exp z is nonzero automatically and must differ from one.
This proposition is supplied explicitly as a theorem argument. -/
def GelfondSchneider : Prop :=
  ∀ z t : ℂ, z ∈ LogAlg → Complex.exp z ≠ 1 →
    IsAlgebraic ℚ t → (∀ q : ℚ, t ≠ (q : ℂ)) → t * z ∉ LogAlg

/-- If a nonzero algebraic logarithm and its irrational multiple are
both algebraic logarithms, Gelfond--Schneider excludes algebraicity
of the multiplier. The exp z = 1 case uses the logarithm π i of -1. -/
theorem logAlg_irrational_multiplier_transcendental (hGS : GelfondSchneider)
    (lam t : ℂ) (hlam0 : lam ≠ 0) (hlam : lam ∈ LogAlg)
    (htlam : t * lam ∈ LogAlg) (hirr : ∀ q : ℚ, t ≠ (q : ℂ)) :
    Transcendental ℚ t := by
  intro htalg
  by_cases he : Complex.exp lam = 1
  · obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp he
    have hn0 : n ≠ 0 := by
      intro h
      apply hlam0
      rw [hn, h]
      simp
    let z : ℂ := (Real.pi : ℂ) * Complex.I
    have hzexp : Complex.exp z = -1 := Complex.exp_pi_mul_I
    have hz : z ∈ LogAlg := by
      change IsAlgebraic ℚ (Complex.exp z)
      rw [hzexp]
      have hone : IsAlgebraic ℚ (1 : ℂ) := isAlgebraic_one
      exact hone.neg
    have hz1 : Complex.exp z ≠ 1 := by
      rw [hzexp]
      norm_num
    let q : ℚ := 2 * (n : ℚ)
    have hq : q ≠ 0 := by
      dsimp [q]
      exact mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hn0)
    have hmul : q • (t * z) = t * lam := by
      change (q : ℂ) * (t * z) = t * lam
      rw [hn]
      dsimp [q, z]
      push_cast
      ring
    have htz : t * z ∈ LogAlg := by
      apply (logAlg_nonzero_smul_iff q hq (t * z)).mp
      rw [hmul]
      exact htlam
    exact hGS z t hz hz1 htalg hirr htz
  · exact hGS lam t hlam he htalg hirr htlam

/-- Rejecting every nonzero vector of a nontrivial logarithmic testing
space excludes rational multipliers. -/
theorem separator_nonrational (W : Submodule ℚ ℂ)
    (hW : W ≤ logAlgSubmodule) (hne : ∃ w : W, w ≠ 0)
    (t : ℂ) (hr : ∀ w : W, w ≠ 0 → t * (w : ℂ) ∉ LogAlg) :
    ∀ q : ℚ, t ≠ (q : ℂ) := by
  intro q hq
  obtain ⟨w, hw⟩ := hne
  apply hr w hw
  rw [hq]
  exact logAlg_rat_smul q (w : ℂ) (hW w.property)

/-- The general finite family transported to the real multiplier line.
It retains its exact cardinality and distinctness modulo the rationals.
All its members are accepted at the bridge, and at least one separates. -/
theorem exists_real_quadratic_candidate_finset (hSix : SixExponentials)
    (lam : ℂ) (hlam0 : lam ≠ 0) (hlam : lam ∈ LogAlg)
    (P W : Submodule ℚ ℂ) [FiniteDimensional ℚ P] [FiniteDimensional ℚ W]
    (hP : P ≤ logAlgSubmodule) (hW : W ≤ logAlgSubmodule)
    (hWnot : lam ∉ W) (hd : 1 ≤ finrank ℚ W)
    (hdim : finrank ℚ W + 2 ≤ finrank ℚ ↥(P ⊔ (ℚ ∙ lam) : Submodule ℚ ℂ))
    (hreal : ∀ u : P, ∃ t : ℝ, (u : ℂ) / lam = (t : ℂ)) :
    ∃ R : Finset ℝ, R.card = (finrank ℚ W) ^ 2 + 1 ∧
      (∀ t ∈ R, (t : ℂ) * lam ∈ P ∧ (t : ℂ) * lam ∈ LogAlg) ∧
      (∀ t ∈ R, ∀ s ∈ R, t ≠ s → ∀ q : ℚ, (t : ℂ) - (s : ℂ) ≠ (q : ℂ)) ∧
      ∃ t ∈ R, (∀ w : W, w ≠ 0 → (t : ℂ) * (w : ℂ) ∉ LogAlg) ∧
        ∀ q : ℚ, (t : ℂ) ≠ (q : ℂ) := by
  classical
  obtain ⟨C, hC, hmem, hdist, u, hu, _, hr⟩ :=
    exists_quadratic_candidate_finset hSix lam hlam0 hlam P W hP hW hWnot hd hdim
  let g : ℂ → ℝ := fun v => (v / lam).re
  have hg (v : ℂ) (hv : v ∈ C) : (g v : ℂ) * lam = v := by
    obtain ⟨t, ht⟩ := hreal ⟨v, hmem v hv⟩
    change v / lam = (t : ℂ) at ht
    change ((v / lam).re : ℂ) * lam = v
    rw [ht, Complex.ofReal_re, ← ht, div_mul_cancel₀ _ hlam0]
  have hgi : Set.InjOn g (↑C : Set ℂ) := by
    intro v hv x hx he
    calc
      v = (g v : ℂ) * lam := (hg v hv).symm
      _ = (g x : ℂ) * lam := by rw [he]
      _ = x := hg x hx
  let R := C.image g
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · change (C.image g).card = _
    rw [Finset.card_image_of_injOn hgi, hC]
  · intro t ht
    change t ∈ C.image g at ht
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
    rw [hg v hv]
    exact ⟨hmem v hv, hP (hmem v hv)⟩
  · intro t ht s hs hne q he
    change t ∈ C.image g at ht
    change s ∈ C.image g at hs
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
    have hne' : v ≠ x := fun h => hne (congrArg g h)
    apply hdist v hv x hx hne' q
    calc
      v - x = (g v : ℂ) * lam - (g x : ℂ) * lam := by rw [hg v hv, hg x hx]
      _ = ((g v : ℂ) - (g x : ℂ)) * lam := by rw [sub_mul]
      _ = q • lam := by rw [he]; rfl
  · refine ⟨g u, Finset.mem_image.mpr ⟨u, hu, rfl⟩, ?_, ?_⟩
    · have he : (g u : ℂ) = u / lam := (eq_div_iff hlam0).mpr (hg u hu)
      rw [he]
      exact hr
    · have hneW : ∃ w : W, w ≠ 0 := by
        let i : Fin (finrank ℚ W) := ⟨0, by omega⟩
        exact ⟨(Module.finBasis ℚ W) i, (Module.finBasis ℚ W).ne_zero i⟩
      have hreject : ∀ w : W, w ≠ 0 → (g u : ℂ) * (w : ℂ) ∉ LogAlg := by
        have he : (g u : ℂ) = u / lam := (eq_div_iff hlam0).mpr (hg u hu)
        rw [he]
        exact hr
      exact separator_nonrational W hW hneW (g u : ℂ) hreject

/-- The real quadratic list contains a transcendental separating
multiplier, under the two classical transcendence-theory inputs. -/
theorem exists_transcendental_quadratic_candidate_finset
    (hSix : SixExponentials) (hGS : GelfondSchneider)
    (lam : ℂ) (hlam0 : lam ≠ 0) (hlam : lam ∈ LogAlg)
    (P W : Submodule ℚ ℂ) [FiniteDimensional ℚ P] [FiniteDimensional ℚ W]
    (hP : P ≤ logAlgSubmodule) (hW : W ≤ logAlgSubmodule)
    (hWnot : lam ∉ W) (hd : 1 ≤ finrank ℚ W)
    (hdim : finrank ℚ W + 2 ≤ finrank ℚ ↥(P ⊔ (ℚ ∙ lam) : Submodule ℚ ℂ))
    (hreal : ∀ u : P, ∃ t : ℝ, (u : ℂ) / lam = (t : ℂ)) :
    ∃ R : Finset ℝ, R.card = (finrank ℚ W) ^ 2 + 1 ∧
      (∀ t ∈ R, (t : ℂ) * lam ∈ P ∧ (t : ℂ) * lam ∈ LogAlg) ∧
      (∀ t ∈ R, ∀ s ∈ R, t ≠ s → ∀ q : ℚ, (t : ℂ) - (s : ℂ) ≠ (q : ℂ)) ∧
      ∃ t ∈ R, Transcendental ℚ (t : ℂ) ∧
        ∀ w : W, w ≠ 0 → (t : ℂ) * (w : ℂ) ∉ LogAlg := by
  obtain ⟨R, hR, hm, hdist, t, ht, hr, hirr⟩ :=
    exists_real_quadratic_candidate_finset hSix lam hlam0 hlam P W hP hW hWnot hd hdim hreal
  exact ⟨R, hR, hm, hdist, t, ht,
    logAlg_irrational_multiplier_transcendental hGS lam (t : ℂ) hlam0 hlam (hm t ht).2 hirr, hr⟩

end RealTranscendentalCandidates

section ExplicitLogarithmCandidates

theorem positive_algebraic_real_log_mem (a : ℝ) (ha : 0 < a)
    (halg : IsAlgebraic ℚ (a : ℂ)) :
    (Real.log a : ℂ) ∈ LogAlg := by
  change IsAlgebraic ℚ (Complex.exp (Real.log a : ℂ))
  rw [← Complex.ofReal_exp, Real.exp_log ha]
  exact halg

theorem positive_nat_log_mem (n : ℕ) (hn : 0 < n) :
    (Real.log (n : ℝ) : ℂ) ∈ LogAlg := by
  apply positive_algebraic_real_log_mem
  · exact_mod_cast hn
  · simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (n : ℚ))

/-- The explicit integer bases behind the quadratic logarithmic family.
Primality is not needed for this definition. -/
def integerCandidateBase (d : ℕ) (p : Fin (d + 1) → ℕ) :
    (Fin (d + 1) ⊕ (Fin d × Fin (d - 1))) → ℕ
  | Sum.inl i => p i
  | Sum.inr (j, q) => p 0 * p j.succ ^ (q.val + 1)

theorem integerCandidateBase_gt_one (d : ℕ) (p : Fin (d + 1) → ℕ)
    (hp : ∀ i, 1 < p i) (i : Fin (d + 1) ⊕ (Fin d × Fin (d - 1))) :
    1 < integerCandidateBase d p i := by
  rcases i with i | ⟨j, q⟩
  · exact hp i
  · change 1 < p 0 * p j.succ ^ (q.val + 1)
    have hpow : 0 < p j.succ ^ (q.val + 1) := pow_pos (by have := hp j.succ; omega) _
    calc
      1 < p 0 := hp 0
      _ ≤ p 0 * p j.succ ^ (q.val + 1) := by
        simpa only [mul_one] using Nat.mul_le_mul_left (p 0) (show 1 ≤ p j.succ ^ (q.val + 1) by omega)

/-- Identify the abstract basis family with logarithms of explicit
positive integer products. -/
theorem quadraticCandidate_log_formula (d : ℕ) (p : Fin (d + 1) → ℕ)
    (hp : ∀ i, 1 < p i) (P : Submodule ℚ ℂ)
    (b : Basis (Fin (d + 1)) ℚ P)
    (hb : ∀ i, (b i : ℂ) = (Real.log (p i : ℝ) : ℂ))
    (i : Fin (d + 1) ⊕ (Fin d × Fin (d - 1))) :
    ((quadraticCandidate (P := ↥P) d b i : ↥P) : ℂ) =
      (Real.log (integerCandidateBase d p i : ℝ) : ℂ) := by
  rcases i with i | ⟨j, q⟩
  · exact hb i
  · change (b 0 : ℂ) + (((q.val + 1 : ℕ) : ℚ) • (b j.succ : ℂ)) =
      (Real.log ((p 0 * p j.succ ^ (q.val + 1) : ℕ) : ℝ) : ℂ)
    rw [hb 0, hb j.succ, Nat.cast_mul, Nat.cast_pow]
    have h0 : (p 0 : ℝ) ≠ 0 := by
      exact_mod_cast (show p 0 ≠ 0 by have := hp 0; omega)
    have hj : (p j.succ : ℝ) ≠ 0 := by
      exact_mod_cast (show p j.succ ≠ 0 by have := hp j.succ; omega)
    rw [Real.log_mul h0 (pow_ne_zero _ hj), Real.log_pow,
      Complex.ofReal_add, Complex.ofReal_mul]
    change ((Real.log (p 0 : ℝ) : ℂ) + ((q.val + 1 : ℕ) : ℂ) * (Real.log (p j.succ : ℝ) : ℂ)) = _
    push_cast
    rfl

/-- Explicit log_a(p_i) and log_a(p_0 p_j^q) candidates from independent
integer logarithms outside the bridge line. The arithmetic independence
and bridge exclusion are explicit premises. -/
theorem exists_explicit_integer_log_candidate
    (hSix : SixExponentials) (hGS : GelfondSchneider)
    (a : ℝ) (ha : 0 < a) (ha1 : a ≠ 1)
    (halg : IsAlgebraic ℚ (a : ℂ))
    (W : Submodule ℚ ℂ) [FiniteDimensional ℚ W]
    (hW : W ≤ logAlgSubmodule)
    (hWnot : (Real.log a : ℂ) ∉ W)
    (p : Fin (finrank ℚ W + 1) → ℕ)
    (hp : ∀ i, 1 < p i)
    (hli : LinearIndependent ℚ (fun i => (Real.log (p i : ℝ) : ℂ)))
    (hnot : (Real.log a : ℂ) ∉
      Submodule.span ℚ (Set.range (fun i => (Real.log (p i : ℝ) : ℂ)))) :
    let d := finrank ℚ W
    let t := fun i : Fin (d + 1) ⊕ (Fin d × Fin (d - 1)) =>
      Real.log (integerCandidateBase d p i : ℝ) / Real.log a
    Function.Injective t ∧
      (∀ i, (t i : ℂ) * (Real.log a : ℂ) ∈ LogAlg ∧
        Transcendental ℚ (t i : ℂ)) ∧
      ∃ i, ∀ w : W, w ≠ 0 → (t i : ℂ) * (w : ℂ) ∉ LogAlg := by
  classical
  dsimp only
  let d := finrank ℚ W
  let lam : ℂ := Real.log a
  let v : Fin (d + 1) → ℂ := fun i => Real.log (p i : ℝ)
  let P := Submodule.span ℚ (Set.range v)
  let b : Basis (Fin (d + 1)) ℚ P := Basis.span hli
  have hdim : finrank ℚ P = d + 1 := by
    change finrank ℚ (Submodule.span ℚ (Set.range v)) = d + 1
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  letI : FiniteDimensional ℚ P := FiniteDimensional.of_finrank_eq_succ hdim
  have hlam0 : lam ≠ 0 := by
    change (Real.log a : ℂ) ≠ 0
    exact_mod_cast (Real.log_ne_zero_of_pos_of_ne_one ha ha1)
  have hlam : lam ∈ LogAlg := positive_algebraic_real_log_mem a ha halg
  have hP : P ≤ logAlgSubmodule := by
    apply Submodule.span_le.mpr
    rintro z ⟨i, rfl⟩
    exact positive_nat_log_mem (p i) (by have := hp i; omega)
  let t : (Fin (d + 1) ⊕ (Fin d × Fin (d - 1))) → ℝ :=
    fun i => Real.log (integerCandidateBase d p i : ℝ) / Real.log a
  have hformula (i : Fin (d + 1) ⊕ (Fin d × Fin (d - 1))) :
      ((quadraticCandidate (P := ↥P) d b i : ↥P) : ℂ) = (Real.log (integerCandidateBase d p i : ℝ) : ℂ) :=
    quadraticCandidate_log_formula d p hp P b (fun j => Basis.span_apply hli j) i
  have ht (i : Fin (d + 1) ⊕ (Fin d × Fin (d - 1))) :
      (t i : ℂ) * lam = ((quadraticCandidate (P := ↥P) d b i : ↥P) : ℂ) := by
    change ((Real.log (integerCandidateBase d p i : ℝ) / Real.log a : ℝ) : ℂ) * lam = _
    rw [Complex.ofReal_div]
    change ((Real.log (integerCandidateBase d p i : ℝ) : ℂ) / lam) * lam = _
    rw [div_mul_cancel₀ _ hlam0, hformula]
  have hnonzero (i : Fin (d + 1) ⊕ (Fin d × Fin (d - 1))) :
      ((quadraticCandidate (P := ↥P) d b i : ↥P) : ℂ) ≠ 0 := by
    rw [hformula]
    have hpos : (1 : ℝ) < (integerCandidateBase d p i : ℝ) := by
      exact_mod_cast integerCandidateBase_gt_one d p hp i
    exact_mod_cast (Real.log_pos hpos).ne'
  change Function.Injective t ∧
    (∀ i, (t i : ℂ) * lam ∈ LogAlg ∧ Transcendental ℚ (t i : ℂ)) ∧
    ∃ i, ∀ w : W, w ≠ 0 → (t i : ℂ) * (w : ℂ) ∉ LogAlg
  refine ⟨?_, ?_, ?_⟩
  · intro i j he
    apply quadraticCandidate_injective d b
    apply Subtype.ext
    rw [← ht i, ← ht j, he]
  · intro i
    have hacc : (t i : ℂ) * lam ∈ LogAlg := by
      rw [ht]
      exact hP (quadraticCandidate d b i).property
    refine ⟨hacc, logAlg_irrational_multiplier_transcendental hGS lam
      (t i : ℂ) hlam0 hlam hacc ?_⟩
    intro q hq
    have he : q • lam = ((quadraticCandidate (P := ↥P) d b i : ↥P) : ℂ) := by
      have hh := ht i
      rw [hq] at hh
      exact hh
    have hm : q • lam ∈ P := by
      rw [he]
      exact (quadraticCandidate d b i).property
    by_cases hq0 : q = 0
    · rw [hq0, zero_smul] at he
      exact hnonzero i he.symm
    · have hh := P.smul_mem q⁻¹ hm
      rw [smul_smul, inv_mul_cancel₀ hq0, one_smul] at hh
      exact hnot hh
  · obtain ⟨i, hi⟩ := exists_quadratic_referential_candidate hSix lam hlam0 hlam
      P W hP hW hnot hWnot b
    have he : (t i : ℂ) = ((quadraticCandidate (P := ↥P) d b i : ↥P) : ℂ) / lam :=
      (eq_div_iff hlam0).mpr (ht i)
    refine ⟨i, ?_⟩
    rw [he]
    exact hi.2

end ExplicitLogarithmCandidates

section PrimeLogarithmIndependence

/-- Integer powers multiply the rational p-adic valuation, including
negative exponents. -/
theorem rational_valuation_zpow (p : ℕ) [Fact p.Prime]
    (x : ℚ) (hx : x ≠ 0) (z : ℤ) :
    padicValRat p (x ^ z) = z * padicValRat p x := by
  cases z with
  | ofNat n =>
    change padicValRat p (x ^ (n : ℤ)) = (n : ℤ) * padicValRat p x
    rw [zpow_natCast, padicValRat.pow hx]
  | negSucc n =>
    rw [zpow_negSucc, padicValRat.inv, padicValRat.pow hx]
    simp only [Int.negSucc_eq, Int.natCast_succ]
    ring

/-- A finite nonzero rational product has additive valuation. -/
theorem rational_valuation_prod {ι : Type*} (p : ℕ) [Fact p.Prime]
    (s : Finset ι) (x : ι → ℚ) (hx : ∀ i ∈ s, x i ≠ 0) :
    padicValRat p (∏ i ∈ s, x i) = ∑ i ∈ s, padicValRat p (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [padicValRat.one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      padicValRat.mul (hx i (Finset.mem_insert_self i s))
        (Finset.prod_ne_zero_iff.mpr (fun j hj => hx j (Finset.mem_insert_of_mem hj))),
      ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))]

/-- An integer relation among positive rational logarithms gives the
corresponding integer relation among their prime valuations. -/
theorem integer_log_relation_valuation {ι : Type*} [Fintype ι]
    (p : ℕ) [Fact p.Prime] (x : ι → ℚ) (hx : ∀ i, 0 < x i)
    (c : ι → ℤ)
    (h : ∑ i, (c i : ℝ) * Real.log (x i : ℝ) = 0) :
    ∑ i, c i * padicValRat p (x i) = 0 := by
  let y : ℚ := ∏ i, x i ^ c i
  have hy : 0 < y := by
    apply Finset.prod_pos
    intro i _
    exact zpow_pos (hx i) _
  have hcast : (y : ℝ) = ∏ i, (x i : ℝ) ^ c i := by
    dsimp [y]
    push_cast
    rfl
  have hlog : Real.log (y : ℝ) = 0 := by
    rw [hcast, Real.log_prod]
    · simpa only [Real.log_zpow] using h
    · intro i _
      exact zpow_ne_zero _ (by exact_mod_cast (hx i).ne')
  have hy1 : y = 1 := by
    have he := Real.eq_one_of_pos_of_log_eq_zero (show (0 : ℝ) < (y : ℝ) by exact_mod_cast hy) hlog
    exact_mod_cast he
  have hval : padicValRat p y = ∑ i, c i * padicValRat p (x i) := by
    dsimp [y]
    rw [rational_valuation_prod p Finset.univ (fun i => x i ^ c i)
      (fun i _ => zpow_ne_zero _ (hx i).ne')]
    apply Finset.sum_congr rfl
    intro i _
    exact rational_valuation_zpow p (x i) (hx i).ne' (c i)
  rw [hy1, padicValRat.one] at hval
  exact hval.symm

/-- Clear all denominators in a rational logarithmic relation, apply
integer valuations, and divide by the common nonzero denominator. -/
theorem rational_log_relation_valuation {ι : Type*} [Fintype ι]
    (p : ℕ) [Fact p.Prime] (x : ι → ℚ) (hx : ∀ i, 0 < x i)
    (c : ι → ℚ)
    (h : ∑ i, (c i : ℝ) * Real.log (x i : ℝ) = 0) :
    ∑ i, c i * (padicValRat p (x i) : ℚ) = 0 := by
  classical
  let D : ℕ := ∏ i, (c i).den
  let E : ι → ℕ := fun i => ∏ j ∈ Finset.univ.erase i, (c j).den
  let z : ι → ℤ := fun i => (E i : ℤ) * (c i).num
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (c i).den_nz)
  have hD (i : ι) : E i * (c i).den = D :=
    Finset.prod_erase_mul Finset.univ (fun j => (c j).den) (Finset.mem_univ i)
  have hz (i : ι) : (z i : ℚ) = (D : ℚ) * c i := by
    change (((E i : ℤ) * (c i).num : ℤ) : ℚ) = (D : ℚ) * c i
    have hc : c i = ((c i).num : ℚ) / ((c i).den : ℚ) := by
      simpa only [Rat.cast_id] using (Rat.cast_def (K := ℚ) (c i))
    have hd : ((c i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c i).den_nz
    have hcancel : ((c i).den : ℚ) * c i = ((c i).num : ℚ) := by
      calc
        ((c i).den : ℚ) * c i =
            ((c i).den : ℚ) * (((c i).num : ℚ) / ((c i).den : ℚ)) :=
          congrArg (fun v : ℚ => ((c i).den : ℚ) * v) hc
        _ = ((c i).num : ℚ) := by
          rw [mul_comm, div_mul_cancel₀ _ hd]
    rw [← hD i]
    push_cast
    rw [mul_assoc, hcancel]
  have hzR (i : ι) : (z i : ℝ) = (D : ℝ) * (c i : ℝ) := by
    exact_mod_cast hz i
  have hrel : ∑ i, (z i : ℝ) * Real.log (x i : ℝ) = 0 := by
    simp only [hzR, mul_assoc, ← Finset.mul_sum, h, mul_zero]
  have hval := integer_log_relation_valuation p x hx z hrel
  have hvalQ : ∑ i, (z i : ℚ) * (padicValRat p (x i) : ℚ) = 0 := by
    exact_mod_cast hval
  simp only [hz, mul_assoc, ← Finset.mul_sum] at hvalQ
  exact (mul_eq_zero.mp hvalQ).resolve_left (Nat.cast_ne_zero.mpr hD0)

/-- Distinct prime logarithms are rationally independent. -/
theorem distinct_prime_logs_independent {ι : Type*} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    LinearIndependent ℚ (fun i => (Real.log (p i : ℝ) : ℂ)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c h i
  change ∑ j, (c j : ℂ) * (Real.log (p j : ℝ) : ℂ) = 0 at h
  have hR : ∑ j, (c j : ℝ) * Real.log (p j : ℝ) = 0 := by
    exact_mod_cast h
  letI : Fact (p i).Prime := ⟨hp i⟩
  let x : ι → ℚ := fun j => p j
  have hx (j : ι) : 0 < x j := by
    change (0 : ℚ) < (p j : ℚ)
    exact_mod_cast (hp j).pos
  have hlog : ∑ j, (c j : ℝ) * Real.log (x j : ℝ) = 0 := by
    simpa [x] using hR
  have hv := rational_log_relation_valuation (p i) x hx c hlog
  have hdiag (j : ι) : padicValRat (p i) (x j) = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst j
      simpa only [x, if_pos rfl] using padicValRat.self (hp i).one_lt
    · have hne : p i ≠ p j := fun he => hij (hinj he)
      have hcop : Nat.Coprime (p i) (p j) := (Nat.coprime_primes (hp i) (hp j)).mpr hne
      have hnd : ¬ p i ∣ p j := (hp i).coprime_iff_not_dvd.mp hcop
      rw [if_neg hij]
      change padicValRat (p i) (p j : ℚ) = 0
      rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hnd]
      rfl
  have hs : ∑ j, c j * (padicValRat (p i) (x j) : ℚ) = c i := by
    rw [Finset.sum_eq_single i]
    · rw [hdiag i, if_pos rfl]
      simp
    · intro j _ hj
      rw [hdiag j, if_neg (Ne.symm hj)]
      simp
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  exact hs.symm.trans hv

end PrimeLogarithmIndependence

section NumberFieldNormRelations

/-- A common positive denominator for a finite rational family. -/
theorem exists_integer_scaled_coefficients {ι : Type*} [Fintype ι]
    (c : ι → ℚ) : ∃ D : ℕ, D ≠ 0 ∧ ∃ z : ι → ℤ,
      ∀ i, (z i : ℚ) = (D : ℚ) * c i := by
  classical
  let D : ℕ := ∏ i, (c i).den
  let E : ι → ℕ := fun i => ∏ j ∈ Finset.univ.erase i, (c j).den
  let z : ι → ℤ := fun i => (E i : ℤ) * (c i).num
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (c i).den_nz)
  have hD (i : ι) : E i * (c i).den = D :=
    Finset.prod_erase_mul Finset.univ (fun j => (c j).den) (Finset.mem_univ i)
  have hz (i : ι) : (z i : ℚ) = (D : ℚ) * c i := by
    change (((E i : ℤ) * (c i).num : ℤ) : ℚ) = (D : ℚ) * c i
    have hc : c i = ((c i).num : ℚ) / ((c i).den : ℚ) := by
      simpa only [Rat.cast_id] using (Rat.cast_def (K := ℚ) (c i))
    have hd : ((c i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c i).den_nz
    have hcancel : ((c i).den : ℚ) * c i = ((c i).num : ℚ) := by
      calc
        ((c i).den : ℚ) * c i =
            ((c i).den : ℚ) * (((c i).num : ℚ) / ((c i).den : ℚ)) :=
          congrArg (fun v : ℚ => ((c i).den : ℚ) * v) hc
        _ = ((c i).num : ℚ) := by
          rw [mul_comm, div_mul_cancel₀ _ hd]
    rw [← hD i]
    push_cast
    rw [mul_assoc, hcancel]
  exact ⟨D, hD0, z, hz⟩

/-- An integral logarithmic relation in a field embedded in the reals
is a multiplicative identity in that field. -/
theorem integer_log_relation_field_product {ι K : Type*} [Fintype ι] [Field K]
    (e : K →+* ℝ) (x : ι → K) (hx : ∀ i, 0 < e (x i))
    (c : ι → ℤ)
    (h : ∑ i, (c i : ℝ) * Real.log (e (x i)) = 0) :
    ∏ i, x i ^ c i = 1 := by
  have hpos : 0 < ∏ i, (e (x i)) ^ c i := by
    apply Finset.prod_pos
    intro i _
    exact zpow_pos (hx i) _
  have hlog : Real.log (∏ i, (e (x i)) ^ c i) = 0 := by
    rw [Real.log_prod]
    · simpa only [Real.log_zpow] using h
    · intro i _
      exact zpow_ne_zero _ (hx i).ne'
  apply e.injective
  rw [map_prod, map_one]
  simp only [map_zpow₀]
  exact Real.eq_one_of_pos_of_log_eq_zero hpos hlog

/-- Integer logarithmic relations induce relations between the
prime valuations of the field norms. No sign restriction on a norm
is required. -/
theorem integer_log_relation_norm_valuation {ι K : Type*}
    [Fintype ι] [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (p : ℕ) [Fact p.Prime]
    (e : K →+* ℝ) (x : ι → K) (hx : ∀ i, 0 < e (x i))
    (c : ι → ℤ)
    (h : ∑ i, (c i : ℝ) * Real.log (e (x i)) = 0) :
    ∑ i, c i * padicValRat p (Algebra.norm ℚ (x i)) = 0 := by
  let N : K →*₀ ℚ :=
    { toFun := Algebra.norm ℚ
      map_one' := map_one (Algebra.norm ℚ)
      map_mul' := map_mul (Algebra.norm ℚ)
      map_zero' := Algebra.norm_zero }
  have hprod := integer_log_relation_field_product e x hx c h
  have hnorm : ∏ i, N (x i) ^ c i = 1 := by
    have he := congrArg N hprod
    rw [map_prod, map_one] at he
    simpa only [map_zpow₀] using he
  have hn (i : ι) : N (x i) ≠ 0 := by
    change Algebra.norm ℚ (x i) ≠ 0
    apply Algebra.norm_ne_zero_iff.mpr
    intro he
    have hp := hx i
    rw [he, map_zero] at hp
    exact (lt_irrefl 0) hp
  have hval := congrArg (padicValRat p) hnorm
  rw [rational_valuation_prod p Finset.univ (fun i => N (x i) ^ c i)
    (fun i _ => zpow_ne_zero _ (hn i)), padicValRat.one] at hval
  calc
    (∑ i, c i * padicValRat p (Algebra.norm ℚ (x i))) =
        ∑ i, padicValRat p (N (x i) ^ c i) := by
          apply Finset.sum_congr rfl
          intro i _
          exact (rational_valuation_zpow p (N (x i)) (hn i) (c i)).symm
    _ = 0 := hval

/-- Rational logarithmic relations descend to rational linear
relations in the prime valuations of field norms. -/
theorem rational_log_relation_norm_valuation {ι K : Type*}
    [Fintype ι] [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (p : ℕ) [Fact p.Prime]
    (e : K →+* ℝ) (x : ι → K) (hx : ∀ i, 0 < e (x i))
    (c : ι → ℚ)
    (h : ∑ i, (c i : ℝ) * Real.log (e (x i)) = 0) :
    ∑ i, c i * (padicValRat p (Algebra.norm ℚ (x i)) : ℚ) = 0 := by
  obtain ⟨D, hD, z, hz⟩ := exists_integer_scaled_coefficients c
  have hzR (i : ι) : (z i : ℝ) = (D : ℝ) * (c i : ℝ) := by
    exact_mod_cast hz i
  have hrel : ∑ i, (z i : ℝ) * Real.log (e (x i)) = 0 := by
    simp only [hzR, mul_assoc, ← Finset.mul_sum, h, mul_zero]
  have hval := integer_log_relation_norm_valuation p e x hx z hrel
  have hvalQ : ∑ i, (z i : ℚ) * (padicValRat p (Algebra.norm ℚ (x i)) : ℚ) = 0 := by
    exact_mod_cast hval
  simp only [hz, mul_assoc, ← Finset.mul_sum] at hvalQ
  exact (mul_eq_zero.mp hvalQ).resolve_left (Nat.cast_ne_zero.mpr hD)

/-- Rational scalar primes have the expected diagonal valuations
after taking the norm from a finite extension. -/
theorem prime_scalar_norm_valuation {K : Type*} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] (p q : ℕ) [Fact p.Prime]
    (hq : q.Prime) :
    padicValRat p (Algebra.norm ℚ (algebraMap ℚ K (q : ℚ))) =
      if p = q then (finrank ℚ K : ℤ) else 0 := by
  rw [Algebra.norm_algebraMap, padicValRat.pow (Nat.cast_ne_zero.mpr hq.ne_zero)]
  by_cases he : p = q
  · subst q
    rw [if_pos rfl, padicValRat.self hq.one_lt, mul_one]
  · have hp : p.Prime := Fact.out
    have hnd : ¬ p ∣ q := hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp hq).mpr he)
    rw [if_neg he, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hnd]
    simp

end NumberFieldNormRelations

section BridgeExclusion

/-- A rational number has zero valuation at every prime larger than
both the absolute numerator and the denominator. -/
theorem valuation_zero_above_rational_support (x : ℚ) (hx : x ≠ 0)
    (p : ℕ) (hn : x.num.natAbs < p) (hd : x.den < p) :
    padicValRat p x = 0 := by
  have hnum : x.num.natAbs ≠ 0 := by
    simp [Rat.num_ne_zero.mpr hx]
  have hnd : ¬ p ∣ x.num.natAbs := fun h => (not_le_of_gt hn) (Nat.le_of_dvd (Nat.pos_of_ne_zero hnum) h)
  have hdd : ¬ p ∣ x.den := fun h => (not_le_of_gt hd) (Nat.le_of_dvd x.den_pos h)
  change (padicValNat p x.num.natAbs : ℤ) - (padicValNat p x.den : ℤ) = 0
  rw [padicValNat.eq_zero_of_not_dvd hnd, padicValNat.eq_zero_of_not_dvd hdd]
  simp

/-- There are arbitrarily many distinct primes above any given bound. -/
theorem exists_distinct_primes_above (n B : ℕ) :
    ∃ p : Fin n → ℕ, Function.Injective p ∧ ∀ i, (p i).Prime ∧ B < p i := by
  induction n generalizing B with
  | zero =>
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨q, hqB, hq⟩ := Nat.exists_infinite_primes (B + 1)
    obtain ⟨p, hpinj, hp⟩ := ih q
    refine ⟨Fin.cons q p, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · intro _
          rfl
        · intro h
          have he : q = p j := by simpa only [Fin.cons_zero, Fin.cons_succ] using h
          have hlt := (hp j).2
          omega
      · intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · intro h
          have he : p i = q := by simpa only [Fin.cons_zero, Fin.cons_succ] using h
          have hlt := (hp i).2
          omega
        · intro h
          have he : p i = p j := by simpa only [Fin.cons_succ] using h
          exact congrArg Fin.succ (hpinj he)
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa only [Fin.cons_zero] using And.intro hq (show B < q by omega)
      · simpa only [Fin.cons_succ] using And.intro (hp i).1 (show B < p i by have := (hp i).2; omega)

/-- A positive nonunit bridge is independent from prime logarithms
whose valuations on its field norm vanish. -/
theorem norm_avoiding_prime_logs_bridge_independent {K : Type*}
    [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (e : K →+* ℝ) (a : K) (ha : 0 < e a) (ha1 : e a ≠ 1)
    (n : ℕ) (p : Fin n → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p)
    (havoid : ∀ i, padicValRat (p i) (Algebra.norm ℚ a) = 0) :
    LinearIndependent ℚ
      (Fin.cons (Real.log (e a) : ℂ) (fun i => (Real.log (p i : ℝ) : ℂ))) := by
  classical
  let x : Fin (n + 1) → K := Fin.cons a (fun i => algebraMap ℚ K (p i : ℚ))
  have hcast (i : Fin n) : e (x i.succ) = (p i : ℝ) := by
    change e (algebraMap ℚ K (p i : ℚ)) = (p i : ℝ)
    simp
  have hx0 : x 0 = a := by simp [x]
  have hx (i : Fin (n + 1)) : 0 < e (x i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [hx0]
      exact ha
    · rw [hcast]
      exact_mod_cast (hp j).pos
  let v : Fin (n + 1) → ℂ :=
    Fin.cons (Real.log (e a) : ℂ) (fun j => (Real.log (p j : ℝ) : ℂ))
  have hlog (i : Fin (n + 1)) :
      (Real.log (e (x i)) : ℂ) = v i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [hx0]
      simp [v]
    · rw [hcast]
      simp [v]
  change LinearIndependent ℚ v
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  change ∑ j, (c j : ℂ) * v j = 0 at hc
  have hC : ∑ j, (c j : ℂ) * (Real.log (e (x j)) : ℂ) = 0 := by
    simpa only [hlog] using hc
  have hR : ∑ j, (c j : ℝ) * Real.log (e (x j)) = 0 := by
    exact_mod_cast hC
  have htail (j : Fin n) : c j.succ = 0 := by
    letI : Fact (p j).Prime := ⟨hp j⟩
    have hv := rational_log_relation_norm_valuation (p j) e x hx c hR
    rw [Fin.sum_univ_succ, hx0, havoid j] at hv
    simp only [Int.cast_zero, mul_zero, zero_add] at hv
    have hdiag (k : Fin n) :
        padicValRat (p j) (Algebra.norm ℚ (x k.succ)) =
          if j = k then (finrank ℚ K : ℤ) else 0 := by
      change padicValRat (p j) (Algebra.norm ℚ
        (algebraMap ℚ K (p k : ℚ))) = _
      rw [prime_scalar_norm_valuation (p j) (p k) (hp k)]
      by_cases he : j = k
      · subst k
        simp
      · have hne : p j ≠ p k := fun h => he (hinj h)
        simp [he, hne]
    rw [Finset.sum_eq_single j] at hv
    · rw [hdiag j, if_pos rfl, Int.cast_natCast] at hv
      have hdegree : (finrank ℚ K : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (ne_of_gt (Module.finrank_pos (R := ℚ) (M := K)))
      exact (mul_eq_zero.mp hv).resolve_right hdegree
    · intro k _ hk
      rw [hdiag k, if_neg (Ne.symm hk)]
      simp
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  have hhead : c 0 = 0 := by
    rw [Fin.sum_univ_succ, hx0] at hR
    simp only [htail, Rat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero] at hR
    have hne := Real.log_ne_zero_of_pos_of_ne_one ha ha1
    have hc0 : (c 0 : ℝ) = 0 := (mul_eq_zero.mp hR).resolve_right hne
    exact_mod_cast hc0
  exact Fin.cases hhead htail i

/-- Norm avoidance supplies the bridge-exclusion premise of D8. -/
theorem norm_avoiding_prime_logs_bridge_exclusion {K : Type*}
    [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (e : K →+* ℝ) (a : K) (ha : 0 < e a) (ha1 : e a ≠ 1)
    (n : ℕ) (p : Fin n → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p)
    (havoid : ∀ i, padicValRat (p i) (Algebra.norm ℚ a) = 0) :
    (Real.log (e a) : ℂ) ∉
      Submodule.span ℚ (Set.range (fun i => (Real.log (p i : ℝ) : ℂ))) :=
  (linearIndependent_fin_cons.mp
    (norm_avoiding_prime_logs_bridge_independent e a ha ha1 n p hp hinj havoid)).2

end BridgeExclusion

section AlgebraicBaseSeparation

/-- Any nonzero element of a finite rational extension admits
arbitrarily many distinct primes avoiding its norm. -/
theorem exists_norm_avoiding_prime_family {K : Type*}
    [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (a : K) (ha : a ≠ 0) (n : ℕ) :
    ∃ p : Fin n → ℕ, Function.Injective p ∧
      (∀ i, (p i).Prime) ∧
      (∀ i, max (Algebra.norm ℚ a).num.natAbs (Algebra.norm ℚ a).den < p i) ∧
      ∀ i, padicValRat (p i) (Algebra.norm ℚ a) = 0 := by
  let N := Algebra.norm ℚ a
  obtain ⟨p, hinj, hp⟩ := exists_distinct_primes_above n (max N.num.natAbs N.den)
  have hN : N ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
  refine ⟨p, hinj, fun i => (hp i).1, fun i => (hp i).2, ?_⟩
  intro i
  exact valuation_zero_above_rational_support N hN (p i)
    (lt_of_le_of_lt (le_max_left _ _) (hp i).2)
    (lt_of_le_of_lt (le_max_right _ _) (hp i).2)

/-- The finite field generated by a positive algebraic real number
supplies a prime family independent from its logarithm. -/
theorem exists_prime_log_family_real_algebraic
    (a : ℝ) (ha : 0 < a) (ha1 : a ≠ 1) (halg : IsAlgebraic ℚ a)
    (n : ℕ) :
    ∃ p : Fin n → ℕ, Function.Injective p ∧ (∀ i, (p i).Prime) ∧
      LinearIndependent ℚ (fun i => (Real.log (p i : ℝ) : ℂ)) ∧
      (Real.log a : ℂ) ∉
        Submodule.span ℚ (Set.range (fun i => (Real.log (p i : ℝ) : ℂ))) := by
  classical
  let K := IntermediateField.adjoin ℚ ({a} : Set ℝ)
  letI : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional halg.isIntegral
  let aK : K := ⟨a, IntermediateField.mem_adjoin_simple_self ℚ a⟩
  let e : K →+* ℝ := K.val.toRingHom
  have he : e aK = a := rfl
  have haK : aK ≠ 0 := by
    intro h
    have hzero : e aK = 0 := by rw [h, map_zero]
    exact ha.ne' (he.symm.trans hzero)
  obtain ⟨p, hinj, hp, _, havoid⟩ := exists_norm_avoiding_prime_family aK haK n
  refine ⟨p, hinj, hp, distinct_prime_logs_independent p hp hinj, ?_⟩
  have hepos : 0 < e aK := by rw [he]; exact ha
  have he1 : e aK ≠ 1 := by rw [he]; exact ha1
  have h := norm_avoiding_prime_logs_bridge_exclusion e aK
    hepos he1 n p hp hinj havoid
  rw [he] at h
  exact h

/-- Main explicit separation statement for every positive algebraic
real base other than one. The prime family is supplied by arithmetic,
rather than by additional logarithmic independence premises.
The two transcendence-theory inputs remain explicit. -/
theorem exists_explicit_algebraic_base_separator
    (hSix : SixExponentials) (hGS : GelfondSchneider)
    (a : ℝ) (ha : 0 < a) (ha1 : a ≠ 1) (halg : IsAlgebraic ℚ a)
    (W : Submodule ℚ ℂ) [FiniteDimensional ℚ W]
    (hW : W ≤ logAlgSubmodule)
    (hWnot : (Real.log a : ℂ) ∉ W)
    (hd : 1 ≤ finrank ℚ W) :
    ∃ p : Fin (finrank ℚ W + 1) → ℕ,
      Function.Injective p ∧ (∀ i, (p i).Prime) ∧
      let d := finrank ℚ W
      let t := fun i : Fin (d + 1) ⊕ (Fin d × Fin (d - 1)) =>
        Real.log (integerCandidateBase d p i : ℝ) / Real.log a
      Fintype.card (Fin (d + 1) ⊕ (Fin d × Fin (d - 1))) = d ^ 2 + 1 ∧
      Function.Injective t ∧
      (∀ i, (t i : ℂ) * (Real.log a : ℂ) ∈ LogAlg ∧
        Transcendental ℚ (t i : ℂ)) ∧
      ∃ i, ∀ w : W, w ≠ 0 → (t i : ℂ) * (w : ℂ) ∉ LogAlg := by
  obtain ⟨p, hinj, hp, hli, hnot⟩ :=
    exists_prime_log_family_real_algebraic a ha ha1 halg (finrank ℚ W + 1)
  have halgC : IsAlgebraic ℚ (a : ℂ) :=
    halg.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ)
  refine ⟨p, hinj, hp, ?_⟩
  dsimp only
  refine ⟨quadraticCandidate_index_card (finrank ℚ W) hd, ?_⟩
  exact exists_explicit_integer_log_candidate hSix hGS a ha ha1 halgC
    W hW hWnot p (fun i => (hp i).one_lt) hli hnot

end AlgebraicBaseSeparation

end RRT

#print axioms RRT.row_bound_of_kernel_bound
#print axioms RRT.injective_of_compression
#print axioms RRT.injective_of_effective_bound_and_compression
#print axioms RRT.nonzero_on_candidate_line
#print axioms RRT.candidate_count
#print axioms RRT.no_three_compatible
#print axioms RRT.two_candidates_one_direction
#print axioms RRT.polynomial_nonzero_away_from_zero
#print axioms RRT.pencil_nonsingular_specialization
#print axioms RRT.zero_column_pencil_rank_step
#print axioms RRT.rank_step_of_independent_replacement
#print axioms RRT.rank_increases_of_kernel_escape
#print axioms RRT.compression_of_maximal_rank
#print axioms RRT.exists_maximal_rank
#print axioms RRT.exists_injective_of_effective_bound
#print axioms RRT.algebraic_integer_power
#print axioms RRT.logAlg_rat_smul
#print axioms RRT.logAlg_nonzero_smul_iff
#print axioms RRT.mem_compatibilitySubmodule
#print axioms RRT.compatible_finite_subspace_rank_le_two
#print axioms RRT.referentialEvaluation_eq_zero_iff
#print axioms RRT.normalized_pair_independent
#print axioms RRT.compatible_finite_subspace_rank_le_one
#print axioms RRT.referentialEvaluation_kernel_bounds
#print axioms RRT.exists_referential_separator
#print axioms RRT.exists_real_referential_separator
#print axioms RRT.pencilPolynomial_eval_det
#print axioms RRT.pencilPolynomial_entry_degree
#print axioms RRT.pencilPolynomial_det_degree
#print axioms RRT.pencilPolynomial_det_top_coeff
#print axioms RRT.pencilPolynomial_singular_degree
#print axioms RRT.zero_column_pencil_finite_rank_step
#print axioms RRT.finite_rank_step_of_independent_replacement
#print axioms RRT.finite_rank_increases_of_kernel_escape
#print axioms RRT.exists_quadratic_basis_candidate
#print axioms RRT.referentialEvaluation_flip
#print axioms RRT.referentialEvaluation_column_bound
#print axioms RRT.quadraticCandidate_index_card
#print axioms RRT.quadraticCandidate_injective
#print axioms RRT.quadraticCandidate_finset_card
#print axioms RRT.exists_quadratic_referential_candidate
#print axioms RRT.exists_subspace_exact_finrank
#print axioms RRT.exists_effective_parameter_space
#print axioms RRT.exists_exact_effective_parameter_space
#print axioms RRT.effective_parameters_distinct_mod_bridge
#print axioms RRT.exists_quadratic_candidate_finset
#print axioms RRT.logAlg_irrational_multiplier_transcendental
#print axioms RRT.separator_nonrational
#print axioms RRT.exists_real_quadratic_candidate_finset
#print axioms RRT.exists_transcendental_quadratic_candidate_finset
#print axioms RRT.positive_algebraic_real_log_mem
#print axioms RRT.positive_nat_log_mem
#print axioms RRT.integerCandidateBase_gt_one
#print axioms RRT.quadraticCandidate_log_formula
#print axioms RRT.exists_explicit_integer_log_candidate
#print axioms RRT.rational_valuation_zpow
#print axioms RRT.rational_valuation_prod
#print axioms RRT.integer_log_relation_valuation
#print axioms RRT.rational_log_relation_valuation
#print axioms RRT.distinct_prime_logs_independent
#print axioms RRT.exists_integer_scaled_coefficients
#print axioms RRT.integer_log_relation_field_product
#print axioms RRT.integer_log_relation_norm_valuation
#print axioms RRT.rational_log_relation_norm_valuation
#print axioms RRT.prime_scalar_norm_valuation
#print axioms RRT.valuation_zero_above_rational_support
#print axioms RRT.exists_distinct_primes_above
#print axioms RRT.norm_avoiding_prime_logs_bridge_independent
#print axioms RRT.norm_avoiding_prime_logs_bridge_exclusion
#print axioms RRT.exists_norm_avoiding_prime_family
#print axioms RRT.exists_prime_log_family_real_algebraic
#print axioms RRT.exists_explicit_algebraic_base_separator
