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

end RRT

#print axioms RRT.row_bound_of_kernel_bound
#print axioms RRT.injective_of_compression
#print axioms RRT.injective_of_effective_bound_and_compression
#print axioms RRT.nonzero_on_candidate_line
#print axioms RRT.candidate_count
#print axioms RRT.no_three_compatible
#print axioms RRT.two_candidates_one_direction
