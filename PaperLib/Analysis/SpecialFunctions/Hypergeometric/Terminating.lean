module

public import PaperLib.Analysis.SpecialFunctions.ConfluentHypergeometric
public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Terminating Hypergeometric Series and Leibniz–Hypergeometric Identities

This module develops a reusable API for terminating generalized hypergeometric polynomials,
rising/falling Pochhammer and complex Gamma ratio identities, and Leibniz-rule iterated
derivatives at the origin that evaluate directly to terminating `₂F₁` and `₁F₁` polynomials:

1. **Terminating finite-sum evaluations**:
   - `Hypergeometric.ordinaryHypergeometric_neg_nat` and
     `Hypergeometric.ordinaryHypergeometric_neg_nat_second`: unconditional finite-sum formulas
     for `₂F₁(-n, b; c; z)` and `₂F₁(a, -n; c; z)` in any topological algebra over a field.
   - `Hypergeometric.confluentHypergeometric_neg_nat`: unconditional finite-sum formula for
     `₁F₁(-n; c; z)`.
   - `Hypergeometric.generalized_eq_terminatingGeneralized_of_neg_nat`,
     `Hypergeometric.ordinaryHypergeometric_neg_nat_eq_terminatingGeneralized`,
     `Hypergeometric.confluentHypergeometric_neg_nat_eq_terminatingGeneralized`,
     `Hypergeometric.generalized_one_one_eq_confluentHypergeometric`, and explicit coefficient and
     series expansions for `₃F₂`, `₂F₂`, and `₁F₂`.
2. **Pochhammer and complex Gamma ratio identities**:
   - `Hypergeometric.ascPochhammer_eval_neg_nat`,
     `Hypergeometric.ascPochhammer_eval_neg_nat_eq_descFactorial`,
     `Hypergeometric.ascPochhammer_eval_neg_nat_of_le`,
     `Hypergeometric.ascPochhammer_eval_neg_nat_of_lt`, and
     `Hypergeometric.descPochhammer_eval_eq_neg_one_pow_ascPochhammer`.
   - `Hypergeometric.Gamma_add_nat_eq_ascPochhammer_mul_Gamma`,
     `Hypergeometric.Gamma_add_nat_div_Gamma`,
     `Hypergeometric.Gamma_add_one_eq_descPochhammer_mul_Gamma`, and
     `Hypergeometric.Gamma_add_one_div_Gamma_sub_add_one`.
3. **Iterated derivatives at zero and Leibniz–hypergeometric master identities**:
   - `Hypergeometric.iteratedDeriv_one_add_mul_cpow`,
     `Hypergeometric.iteratedDeriv_one_add_mul_cpow_at_zero`,
     `Hypergeometric.iteratedDeriv_exp_mul_at_zero`,
     `Hypergeometric.iteratedDeriv_pow_mul_at_zero`, and
     `Hypergeometric.iteratedDeriv_pow_mul_at_zero_of_lt`.
   - `Hypergeometric.iteratedDeriv_one_add_cpow_mul_one_add_mul_cpow_at_zero` and
     `Hypergeometric.iteratedDeriv_one_add_cpow_mul_exp_at_zero`.
4. **Concrete witnesses**: `Hypergeometric.ordinaryHypergeometric_neg_two_witness` and
   `Hypergeometric.iteratedDeriv_mul_cpow_cpow_witness`.
-/

public section

namespace Hypergeometric

open Finset Polynomial
open scoped Nat Topology

/-! ### 1. Terminating Finite-Sum Evaluations and Specialization Bridges -/

section TerminatingSums

/-- Unconditional finite-sum evaluation of a terminating ordinary hypergeometric series
`₂F₁(-n, b; c; z)` in a topological algebra `𝔸` over a field `𝕂`. -/
theorem ordinaryHypergeometric_neg_nat {𝕂 : Type*} {𝔸 : Type*} [Field 𝕂] [Ring 𝔸]
    [Algebra 𝕂 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸] (n : ℕ) (b c : 𝕂) (z : 𝔸) :
    ordinaryHypergeometric (-(n : 𝕂)) b c z =
      ∑ k ∈ Finset.range (n + 1),
        ordinaryHypergeometricCoefficient (-(n : 𝕂)) b c k • z ^ k := by
  rw [ordinaryHypergeometric_eq_tsum]
  dsimp only
  refine tsum_eq_sum fun k hk ↦ ?_
  have hlt : n < k := by
    rw [Finset.mem_range, not_lt] at hk
    exact hk
  simp [ascPochhammer_eval_neg_natCast_of_lt hlt]

/-- Unconditional finite-sum evaluation of `₂F₁(a, -n; c; z)` in a topological algebra `𝔸`
over a field `𝕂`. -/
theorem ordinaryHypergeometric_neg_nat_second {𝕂 : Type*} {𝔸 : Type*} [Field 𝕂] [Ring 𝔸]
    [Algebra 𝕂 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸] (a : 𝕂) (n : ℕ) (c : 𝕂) (z : 𝔸) :
    ordinaryHypergeometric a (-(n : 𝕂)) c z =
      ∑ k ∈ Finset.range (n + 1),
        ordinaryHypergeometricCoefficient a (-(n : 𝕂)) c k • z ^ k := by
  rw [ordinaryHypergeometric_eq_tsum]
  dsimp only
  refine tsum_eq_sum fun k hk ↦ ?_
  have hlt : n < k := by
    rw [Finset.mem_range, not_lt] at hk
    exact hk
  simp [ascPochhammer_eval_neg_natCast_of_lt hlt]

private theorem confluentHypergeometricCoefficient_eq {𝕂 : Type*} [Field 𝕂]
    (a b : 𝕂) (n : ℕ) :
    SpecialFunctions.confluentHypergeometricCoefficient a b n =
      (n.factorial : 𝕂)⁻¹ * (ascPochhammer 𝕂 n).eval a * ((ascPochhammer 𝕂 n).eval b)⁻¹ := rfl

/-- Unconditional finite-sum evaluation of a terminating confluent hypergeometric series
`₁F₁(-n; c; z)` in a topological algebra `𝔸` over a field `𝕂`. -/
theorem confluentHypergeometric_neg_nat {𝕂 : Type*} {𝔸 : Type*} [Field 𝕂] [Ring 𝔸]
    [Algebra 𝕂 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸] (n : ℕ) (c : 𝕂) (z : 𝔸) :
    SpecialFunctions.confluentHypergeometric (-(n : 𝕂)) c z =
      ∑ k ∈ Finset.range (n + 1),
        SpecialFunctions.confluentHypergeometricCoefficient (-(n : 𝕂)) c k • z ^ k := by
  rw [SpecialFunctions.confluentHypergeometric_eq_tsum]
  dsimp only
  refine tsum_eq_sum fun k hk ↦ ?_
  have hlt : n < k := by
    rw [Finset.mem_range, not_lt] at hk
    exact hk
  simp [confluentHypergeometricCoefficient_eq,
    ascPochhammer_eval_neg_natCast_of_lt hlt]

/-- If an upper parameter `a i₀` equals `-(n : K)`, then `Hypergeometric.generalized a b z`
reduces to `Hypergeometric.terminatingGeneralized n a b z` for all `z`. -/
theorem generalized_eq_terminatingGeneralized_of_neg_nat {K : Type*} [Field K]
    [TopologicalSpace K] {p q : ℕ} {n : ℕ} {a : Fin p → K} (b : Fin q → K) (z : K)
    {i₀ : Fin p} (ha : a i₀ = -(n : K)) :
    generalized a b z = terminatingGeneralized n a b z :=
  (terminatingGeneralized_eq_generalized b z ha).symm

/-- Over a topological field, `generalized ![a] ![b] z` coincides with Kummer's confluent
hypergeometric series `₁F₁ a b z`. -/
theorem generalized_one_one_eq_confluentHypergeometric {K : Type*} [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] (a b z : K) :
    generalized ![a] ![b] z = SpecialFunctions.confluentHypergeometric a b z := by
  rw [generalized_def, SpecialFunctions.confluentHypergeometric_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [generalizedCoeff_def, Fin.prod_univ_one, Fin.prod_univ_one,
    confluentHypergeometricCoefficient_eq, smul_eq_mul]
  simp only [Matrix.cons_val_zero, div_eq_mul_inv, mul_inv]
  ring

/-- Bridge from terminating `₂F₁(-n, b; c; z)` to `Hypergeometric.terminatingGeneralized`. -/
theorem ordinaryHypergeometric_neg_nat_eq_terminatingGeneralized {K : Type*} [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] (n : ℕ) (b c z : K) :
    ordinaryHypergeometric (-(n : K)) b c z =
      terminatingGeneralized n ![-(n : K), b] ![c] z := by
  rw [← generalized_two_one_eq_ordinaryHypergeometric,
    generalized_eq_terminatingGeneralized_of_neg_nat ![c] z (i₀ := 0) rfl]

/-- Bridge from terminating `₁F₁(-n; c; z)` to `Hypergeometric.terminatingGeneralized`. -/
theorem confluentHypergeometric_neg_nat_eq_terminatingGeneralized {K : Type*} [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] (n : ℕ) (c z : K) :
    SpecialFunctions.confluentHypergeometric (-(n : K)) c z =
      terminatingGeneralized n ![-(n : K)] ![c] z := by
  rw [← generalized_one_one_eq_confluentHypergeometric,
    generalized_eq_terminatingGeneralized_of_neg_nat ![c] z (i₀ := 0) rfl]

/-- Explicit coefficient formula for `₃F₂(a₀, a₁, a₂; b₀, b₁; z)`. -/
theorem generalizedCoeff_three_two_apply {K : Type*} [Field K]
    (a₀ a₁ a₂ b₀ b₁ z : K) (k : ℕ) :
    generalizedCoeff ![a₀, a₁, a₂] ![b₀, b₁] z k =
      ((ascPochhammer K k).eval a₀ * (ascPochhammer K k).eval a₁ *
          (ascPochhammer K k).eval a₂ * z ^ k) /
        ((k.factorial : K) * (ascPochhammer K k).eval b₀ *
          (ascPochhammer K k).eval b₁) := by
  rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Explicit series expansion for `₃F₂(a₀, a₁, a₂; b₀, b₁; z)`. -/
theorem generalized_three_two_apply {K : Type*} [Field K] [TopologicalSpace K]
    (a₀ a₁ a₂ b₀ b₁ z : K) :
    generalized ![a₀, a₁, a₂] ![b₀, b₁] z =
      ∑' k : ℕ,
        ((ascPochhammer K k).eval a₀ * (ascPochhammer K k).eval a₁ *
            (ascPochhammer K k).eval a₂ * z ^ k) /
          ((k.factorial : K) * (ascPochhammer K k).eval b₀ *
            (ascPochhammer K k).eval b₁) := by
  rw [generalized_def]
  exact tsum_congr (generalizedCoeff_three_two_apply a₀ a₁ a₂ b₀ b₁ z)

/-- Explicit coefficient formula for `₂F₂(a₀, a₁; b₀, b₁; z)`. -/
theorem generalizedCoeff_two_two_apply {K : Type*} [Field K]
    (a₀ a₁ b₀ b₁ z : K) (k : ℕ) :
    generalizedCoeff ![a₀, a₁] ![b₀, b₁] z k =
      ((ascPochhammer K k).eval a₀ * (ascPochhammer K k).eval a₁ * z ^ k) /
        ((k.factorial : K) * (ascPochhammer K k).eval b₀ *
          (ascPochhammer K k).eval b₁) := by
  rw [generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Explicit series expansion for `₂F₂(a₀, a₁; b₀, b₁; z)`. -/
theorem generalized_two_two_apply {K : Type*} [Field K] [TopologicalSpace K]
    (a₀ a₁ b₀ b₁ z : K) :
    generalized ![a₀, a₁] ![b₀, b₁] z =
      ∑' k : ℕ,
        ((ascPochhammer K k).eval a₀ * (ascPochhammer K k).eval a₁ * z ^ k) /
          ((k.factorial : K) * (ascPochhammer K k).eval b₀ *
            (ascPochhammer K k).eval b₁) := by
  rw [generalized_def]
  exact tsum_congr (generalizedCoeff_two_two_apply a₀ a₁ b₀ b₁ z)

/-- Explicit coefficient formula for `₁F₂(a₀; b₀, b₁; z)`. -/
theorem generalizedCoeff_one_two_apply {K : Type*} [Field K]
    (a₀ b₀ b₁ z : K) (k : ℕ) :
    generalizedCoeff ![a₀] ![b₀, b₁] z k =
      ((ascPochhammer K k).eval a₀ * z ^ k) /
        ((k.factorial : K) * (ascPochhammer K k).eval b₀ *
          (ascPochhammer K k).eval b₁) := by
  rw [generalizedCoeff_def, Fin.prod_univ_one, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Explicit series expansion for `₁F₂(a₀; b₀, b₁; z)`. -/
theorem generalized_one_two_apply {K : Type*} [Field K] [TopologicalSpace K]
    (a₀ b₀ b₁ z : K) :
    generalized ![a₀] ![b₀, b₁] z =
      ∑' k : ℕ,
        ((ascPochhammer K k).eval a₀ * z ^ k) /
          ((k.factorial : K) * (ascPochhammer K k).eval b₀ *
            (ascPochhammer K k).eval b₁) := by
  rw [generalized_def]
  exact tsum_congr (generalizedCoeff_one_two_apply a₀ b₀ b₁ z)

end TerminatingSums

/-! ### 2. Pochhammer and Complex Gamma Ratio Identities -/

section PochhammerAndGamma

/-- Evaluation of the rising Pochhammer polynomial at a negative integer via the falling
Pochhammer polynomial. -/
theorem ascPochhammer_eval_neg_nat {R : Type*} [Ring R] (n k : ℕ) :
    (ascPochhammer R k).eval (-(n : R)) =
      (-1 : R) ^ k * (descPochhammer R k).eval (n : R) :=
  ascPochhammer_eval_neg_eq_descPochhammer R (n : R) k

/-- Evaluation of `(ascPochhammer R k).eval (-n)` in terms of `Nat.descFactorial`. -/
theorem ascPochhammer_eval_neg_nat_eq_descFactorial {R : Type*} [Ring R] (n k : ℕ) :
    (ascPochhammer R k).eval (-(n : R)) = (-1 : R) ^ k * (n.descFactorial k : R) := by
  rw [ascPochhammer_eval_neg_nat, descPochhammer_eval_eq_descFactorial]

/-- Evaluation of `(ascPochhammer R k).eval (-n)` as a ratio of factorials when `k ≤ n`. -/
theorem ascPochhammer_eval_neg_nat_of_le {R : Type*} [Ring R] {k n : ℕ} (hkn : k ≤ n) :
    (ascPochhammer R k).eval (-(n : R)) =
      (-1 : R) ^ k * ((n.factorial / (n - k).factorial : ℕ) : R) := by
  rw [ascPochhammer_eval_neg_nat_eq_descFactorial, Nat.descFactorial_eq_div hkn]

/-- Vanishing of `(ascPochhammer R k).eval (-n)` when `n < k`. -/
theorem ascPochhammer_eval_neg_nat_of_lt {R : Type*} [Ring R] {n k : ℕ} (hnk : n < k) :
    (ascPochhammer R k).eval (-(n : R)) = 0 :=
  ascPochhammer_eval_neg_natCast_of_lt hnk

/-- Falling Pochhammer evaluation in terms of the rising Pochhammer symbol at `-α`. -/
theorem descPochhammer_eval_eq_neg_one_pow_ascPochhammer {R : Type*} [Ring R]
    (k : ℕ) (α : R) :
    (descPochhammer R k).eval α = (-1 : R) ^ k * (ascPochhammer R k).eval (-α) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer R α k, ← mul_assoc,
    ← (Commute.neg_one_left (-1 : R)).mul_pow]
  simp

/-- Complex Gamma shift identity `Complex.Gamma (a + n) = (a)_n * Complex.Gamma a`, valid whenever
`a + k ≠ 0` for all `k < n`. -/
theorem Gamma_add_nat_eq_ascPochhammer_mul_Gamma (a : ℂ) (n : ℕ)
    (ha : ∀ k < n, a + (k : ℂ) ≠ 0) :
    Complex.Gamma (a + (n : ℂ)) = (ascPochhammer ℂ n).eval a * Complex.Gamma a := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm : a + (m : ℂ) ≠ 0 := ha m (Nat.lt_succ_self m)
    have hadd : a + ((m + 1 : ℕ) : ℂ) = (a + (m : ℂ)) + 1 := by
      push_cast
      ring
    rw [hadd, Complex.Gamma_add_one (a + (m : ℂ)) hm,
      ih (fun k hk ↦ ha k (Nat.lt_succ_of_lt hk)), ascPochhammer_succ_eval]
    ring

/-- Complex Gamma quotient formula for the rising Pochhammer symbol when `a ∉ -ℕ`. -/
theorem Gamma_add_nat_div_Gamma (a : ℂ) (n : ℕ) (ha : ∀ k : ℕ, a ≠ -(k : ℂ)) :
    Complex.Gamma (a + (n : ℂ)) / Complex.Gamma a = (ascPochhammer ℂ n).eval a :=
  Complex.Gamma_add_nat_div_Gamma_eq a ha

/-- Complex Gamma shift identity for the falling Pochhammer symbol:
`Complex.Gamma (α + 1) = (α)_{n,↓} * Complex.Gamma (α - n + 1)`. -/
theorem Gamma_add_one_eq_descPochhammer_mul_Gamma (α : ℂ) (n : ℕ)
    (hα : ∀ k < n, α - (n : ℂ) + 1 + (k : ℂ) ≠ 0) :
    Complex.Gamma (α + 1) =
      (descPochhammer ℂ n).eval α * Complex.Gamma (α - (n : ℂ) + 1) := by
  have hshift := Gamma_add_nat_eq_ascPochhammer_mul_Gamma (α - (n : ℂ) + 1) n hα
  have hadd : α - (n : ℂ) + 1 + (n : ℂ) = α + 1 := by ring
  rw [hadd, ← descPochhammer_eval_eq_ascPochhammer] at hshift
  exact hshift

/-- Complex Gamma quotient formula for the falling Pochhammer symbol when `α - n + 1 ∉ -ℕ`. -/
theorem Gamma_add_one_div_Gamma_sub_add_one (α : ℂ) (n : ℕ)
    (hα : ∀ k : ℕ, α - (n : ℂ) + 1 ≠ -(k : ℂ)) :
    Complex.Gamma (α + 1) / Complex.Gamma (α - (n : ℂ) + 1) = (descPochhammer ℂ n).eval α := by
  have hdiv := Gamma_add_nat_div_Gamma (α - (n : ℂ) + 1) n hα
  have hadd : α - (n : ℂ) + 1 + (n : ℂ) = α + 1 := by ring
  rw [hadd, ← descPochhammer_eval_eq_ascPochhammer] at hdiv
  exact hdiv

end PochhammerAndGamma

/-! ### 3. Iterated Derivatives at Zero and Leibniz–Hypergeometric Master Identities -/

section IteratedDerivatives

private lemma ascPochhammer_eval_add_self {R : Type*} [CommSemiring R] (m n : ℕ) (a : R) :
    (ascPochhammer R (m + n)).eval a =
      (ascPochhammer R m).eval a * (ascPochhammer R n).eval (a + m) := by
  have hcomp : (X + (m : R[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ R) := by simp
  rw [← ascPochhammer_mul, eval_mul, hcomp, ascPochhammer_eval_comp]
  simp

private lemma ascPochhammer_eval_neg_nat_div_factorial {K : Type*} [Field K] [CharZero K]
    (n k : ℕ) :
    (ascPochhammer K k).eval (-(n : K)) / (k.factorial : K) = (-1 : K) ^ k * (n.choose k : K) := by
  rw [ascPochhammer_eval_neg_nat_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  have hk : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  push_cast
  field_simp [hk]

private lemma ascPochhammer_eval_sub_add_one_ne_zero {α : ℂ} {n k : ℕ} (hkn : k ≤ n)
    (hα : ∀ j < n, α - (n : ℂ) + 1 + (j : ℂ) ≠ 0) :
    (ascPochhammer ℂ k).eval (α - (n : ℂ) + 1) ≠ 0 := by
  rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
  push Not
  intro j hj heq
  apply hα j (lt_of_lt_of_le hj hkn)
  linear_combination heq

private lemma descPochhammer_eval_split_sub {α : ℂ} {n k : ℕ} (hkn : k ≤ n) :
    (descPochhammer ℂ n).eval α =
      (ascPochhammer ℂ k).eval (α - (n : ℂ) + 1) * (descPochhammer ℂ (n - k)).eval α := by
  rw [descPochhammer_eval_eq_ascPochhammer, descPochhammer_eval_eq_ascPochhammer]
  have hsplit : (ascPochhammer ℂ n).eval (α - (n : ℂ) + 1) =
      (ascPochhammer ℂ (k + (n - k))).eval (α - (n : ℂ) + 1) := by
    rw [Nat.add_sub_of_le hkn]
  rw [hsplit, ascPochhammer_eval_add_self]
  have harg : α - (n : ℂ) + 1 + (k : ℂ) = α - ((n - k : ℕ) : ℂ) + 1 := by
    rw [Nat.cast_sub hkn]
    ring
  rw [harg]

private lemma analyticAt_one_add_mul_cpow (c α : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ (1 + c * z) ^ α) 0 := by
  refine AnalyticAt.cpow ?_ analyticAt_const ?_
  · exact analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  · simp [Complex.one_mem_slitPlane]

/-- Iterated derivative of `w ↦ (1 + c * w) ^ α` at any `z` with `1 + c * z ∈ Complex.slitPlane`.
-/
theorem iteratedDeriv_one_add_mul_cpow (c α : ℂ) (n : ℕ) {z : ℂ}
    (hz : 1 + c * z ∈ Complex.slitPlane) :
    iteratedDeriv n (fun w : ℂ ↦ (1 + c * w) ^ α) z =
      c ^ n * (descPochhammer ℂ n).eval α * (1 + c * z) ^ (α - (n : ℂ)) := by
  induction n generalizing α with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ']
    have hcont : Continuous (fun w : ℂ ↦ 1 + c * w) :=
      continuous_const.add (continuous_const.mul continuous_id)
    have hev : ∀ᶠ w in 𝓝 z, 1 + c * w ∈ Complex.slitPlane :=
      (Complex.isOpen_slitPlane.preimage hcont).mem_nhds hz
    have hderiv : deriv (fun w : ℂ ↦ (1 + c * w) ^ α) =ᶠ[𝓝 z]
        fun w : ℂ ↦ (c * α) * (1 + c * w) ^ (α - 1) := by
      filter_upwards [hev] with w hw
      have hd : HasDerivAt (fun t : ℂ ↦ (1 + c * t) ^ α)
          (α * (1 + c * w) ^ (α - 1) * (0 + c * 1)) w := by
        refine HasDerivAt.cpow_const ?_ hw
        exact (hasDerivAt_const w (1 : ℂ)).add ((hasDerivAt_id w).const_mul c)
      rw [hd.deriv]
      ring
    rw [hderiv.iteratedDeriv_eq m, iteratedDeriv_const_mul_field, ih (α - 1),
      descPochhammer_succ_left]
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_sub, Polynomial.eval_one]
    have hexp : (α - 1) - (m : ℂ) = α - ((m + 1 : ℕ) : ℂ) := by
      push_cast
      ring
    rw [hexp, pow_succ']
    ring

/-- Iterated derivative at zero of `z ↦ (1 + c * z) ^ α`. -/
theorem iteratedDeriv_one_add_mul_cpow_at_zero (c α : ℂ) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ (1 + c * z) ^ α) 0 = c ^ n * (descPochhammer ℂ n).eval α := by
  have hz : 1 + c * (0 : ℂ) ∈ Complex.slitPlane := by simp [Complex.one_mem_slitPlane]
  have h := iteratedDeriv_one_add_mul_cpow c α n hz
  simpa using h

/-- Iterated derivative at zero of `z ↦ Complex.exp (c * z)`. -/
theorem iteratedDeriv_exp_mul_at_zero (c : ℂ) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ Complex.exp (c * z)) 0 = c ^ n := by
  rw [congrFun (iteratedDeriv_cexp_const_mul n c) 0]
  simp

/-- Shift formula for the `(m + n)`-th iterated derivative at zero of `z ↦ z ^ m * g z`. -/
theorem iteratedDeriv_pow_mul_at_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {g : 𝕜 → 𝕜} (m n : ℕ) (hg : ContDiffAt 𝕜 (m + n : ℕ) g 0) :
    iteratedDeriv (m + n) (fun z : 𝕜 ↦ z ^ m * g z) 0 =
      (((m + n).factorial : 𝕜) / (n.factorial : 𝕜)) * iteratedDeriv n g 0 := by
  have hp : ContDiffAt 𝕜 (m + n : ℕ) (fun z : 𝕜 ↦ z ^ m) 0 :=
    (contDiff_id.pow m).contDiffAt.of_le le_top
  change iteratedDeriv (m + n) ((fun z : 𝕜 ↦ z ^ m) * g) 0 = _
  rw [iteratedDeriv_mul hp hg]
  have hsum :
      ∑ i ∈ Finset.range (m + n + 1),
        ((m + n).choose i : 𝕜) * iteratedDeriv i (fun z : 𝕜 ↦ z ^ m) 0 *
          iteratedDeriv (m + n - i) g 0 =
      ((m + n).choose m : 𝕜) * (m.factorial : 𝕜) * iteratedDeriv n g 0 := by
    rw [Finset.sum_eq_single m]
    · simp [Nat.descFactorial_self]
    · intro i _ him
      rcases lt_or_gt_of_ne him with hlt | hgt
      · simp [Nat.sub_ne_zero_of_lt hlt]
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hgt]
    · intro hm
      exfalso
      exact hm (Finset.mem_range.mpr (by omega))
  rw [hsum]
  congr 1
  have hn : (n.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hnat : (m + n).choose m * m.factorial * n.factorial = (m + n).factorial := by
    have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m n)
    simpa [Nat.add_sub_cancel_left] using hch
  rw [eq_div_iff hn]
  exact_mod_cast hnat

/-- Vanishing of the `k`-th iterated derivative at zero of `z ↦ z ^ m * g z` for `k < m`. -/
theorem iteratedDeriv_pow_mul_at_zero_of_lt {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {g : 𝕜 → 𝕜} {k m : ℕ} (hkm : k < m) (hg : ContDiffAt 𝕜 k g 0) :
    iteratedDeriv k (fun z : 𝕜 ↦ z ^ m * g z) 0 = 0 := by
  have hp : ContDiffAt 𝕜 k (fun z : 𝕜 ↦ z ^ m) 0 :=
    (contDiff_id.pow m).contDiffAt.of_le le_top
  change iteratedDeriv k ((fun z : 𝕜 ↦ z ^ m) * g) 0 = 0
  rw [iteratedDeriv_mul hp hg]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have him : i ≠ m := by
    rw [Finset.mem_range] at hi
    omega
  rcases lt_or_gt_of_ne him with hlt | hgt
  · simp [Nat.sub_ne_zero_of_lt hlt]
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hgt]

/-- **Leibniz–`₂F₁` Master Identity**: the `n`-th iterated derivative at zero of
`(1 + z) ^ α * (1 + u * z) ^ β` equals `(α)_{n,↓} * ₂F₁(-n, -β; α - n + 1; u)`. -/
theorem iteratedDeriv_one_add_cpow_mul_one_add_mul_cpow_at_zero (α β u : ℂ) (n : ℕ)
    (hα : ∀ k < n, α - (n : ℂ) + 1 + (k : ℂ) ≠ 0) :
    iteratedDeriv n (fun z : ℂ ↦ (1 + z) ^ α * (1 + u * z) ^ β) 0 =
      (descPochhammer ℂ n).eval α *
        ordinaryHypergeometric (-(n : ℂ)) (-β) (α - (n : ℂ) + 1) u := by
  have hf : ContDiffAt ℂ n (fun z : ℂ ↦ (1 + u * z) ^ β) 0 :=
    (analyticAt_one_add_mul_cpow u β).contDiffAt.of_le le_top
  have hg : ContDiffAt ℂ n (fun z : ℂ ↦ (1 + 1 * z) ^ α) 0 :=
    (analyticAt_one_add_mul_cpow 1 α).contDiffAt.of_le le_top
  have hfun : (fun z : ℂ ↦ (1 + z) ^ α * (1 + u * z) ^ β) =
      (fun z : ℂ ↦ (1 + u * z) ^ β) * (fun z : ℂ ↦ (1 + 1 * z) ^ α) := by
    ext z
    simp [mul_comm]
  rw [hfun, iteratedDeriv_mul hf hg, ordinaryHypergeometric_neg_nat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : iteratedDeriv k (fun z : ℂ ↦ (1 + u * z) ^ β) 0 =
      u ^ k * (descPochhammer ℂ k).eval β :=
    iteratedDeriv_one_add_mul_cpow_at_zero u β k
  have h2 : iteratedDeriv (n - k) (fun z : ℂ ↦ (1 + 1 * z) ^ α) 0 =
      (descPochhammer ℂ (n - k)).eval α := by
    simpa using iteratedDeriv_one_add_mul_cpow_at_zero 1 α (n - k)
  have hsplit := descPochhammer_eval_split_sub hkn (α := α)
  have hne := ascPochhammer_eval_sub_add_one_ne_zero hkn hα
  have hch := ascPochhammer_eval_neg_nat_div_factorial (K := ℂ) n k
  have href : (ascPochhammer ℂ k).eval (-β) = (-1 : ℂ) ^ k * (descPochhammer ℂ k).eval β :=
    ascPochhammer_eval_neg_eq_descPochhammer ℂ β k
  rw [h1, h2]
  simp only [smul_eq_mul, ordinaryHypergeometricCoefficient]
  rw [hsplit, href]
  have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (n.choose k : ℂ) * (u ^ k * (descPochhammer ℂ k).eval β) * (descPochhammer ℂ (n - k)).eval α
      = ((-1 : ℂ) ^ k * (n.choose k : ℂ)) * ((-1 : ℂ) ^ k * (descPochhammer ℂ k).eval β) *
          (descPochhammer ℂ (n - k)).eval α * u ^ k := by
          calc
            (n.choose k : ℂ) * (u ^ k * (descPochhammer ℂ k).eval β) *
                (descPochhammer ℂ (n - k)).eval α
              = (n.choose k : ℂ) * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) *
                  (descPochhammer ℂ k).eval β * (descPochhammer ℂ (n - k)).eval α * u ^ k := by
                  rw [hsign]
                  ring
            _ = _ := by ring
    _ = ((ascPochhammer ℂ k).eval (-(n : ℂ)) / (k.factorial : ℂ)) *
          ((-1 : ℂ) ^ k * (descPochhammer ℂ k).eval β) *
          (descPochhammer ℂ (n - k)).eval α * u ^ k := by
          rw [← hch]
    _ = ((ascPochhammer ℂ k).eval (α - (n : ℂ) + 1) * (descPochhammer ℂ (n - k)).eval α) *
          (((k.factorial : ℂ)⁻¹ * (ascPochhammer ℂ k).eval (-(n : ℂ)) *
              ((-1 : ℂ) ^ k * (descPochhammer ℂ k).eval β) *
              ((ascPochhammer ℂ k).eval (α - (n : ℂ) + 1))⁻¹) * u ^ k) := by
          field_simp [hne]

/-- **Leibniz–`₁F₁` Master Identity**: the `n`-th iterated derivative at zero of
`(1 + z) ^ α * Complex.exp (u * z)` equals `(α)_{n,↓} * ₁F₁(-n; α - n + 1; -u)`. -/
theorem iteratedDeriv_one_add_cpow_mul_exp_at_zero (α u : ℂ) (n : ℕ)
    (hα : ∀ k < n, α - (n : ℂ) + 1 + (k : ℂ) ≠ 0) :
    iteratedDeriv n (fun z : ℂ ↦ (1 + z) ^ α * Complex.exp (u * z)) 0 =
      (descPochhammer ℂ n).eval α *
        SpecialFunctions.confluentHypergeometric (-(n : ℂ)) (α - (n : ℂ) + 1) (-u) := by
  have hf : ContDiffAt ℂ n (fun z : ℂ ↦ Complex.exp (u * z)) 0 :=
    (analyticAt_const.mul analyticAt_id).cexp.contDiffAt.of_le le_top
  have hg : ContDiffAt ℂ n (fun z : ℂ ↦ (1 + 1 * z) ^ α) 0 :=
    (analyticAt_one_add_mul_cpow 1 α).contDiffAt.of_le le_top
  have hfun : (fun z : ℂ ↦ (1 + z) ^ α * Complex.exp (u * z)) =
      (fun z : ℂ ↦ Complex.exp (u * z)) * (fun z : ℂ ↦ (1 + 1 * z) ^ α) := by
    ext z
    simp [mul_comm]
  rw [hfun, iteratedDeriv_mul hf hg, confluentHypergeometric_neg_nat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : iteratedDeriv k (fun z : ℂ ↦ Complex.exp (u * z)) 0 = u ^ k :=
    iteratedDeriv_exp_mul_at_zero u k
  have h2 : iteratedDeriv (n - k) (fun z : ℂ ↦ (1 + 1 * z) ^ α) 0 =
      (descPochhammer ℂ (n - k)).eval α := by
    simpa using iteratedDeriv_one_add_mul_cpow_at_zero 1 α (n - k)
  have hsplit := descPochhammer_eval_split_sub hkn (α := α)
  have hne := ascPochhammer_eval_sub_add_one_ne_zero hkn hα
  have hch := ascPochhammer_eval_neg_nat_div_factorial (K := ℂ) n k
  rw [h1, h2]
  simp only [smul_eq_mul, confluentHypergeometricCoefficient_eq]
  rw [hsplit]
  have hsign : (-1 : ℂ) ^ k * (-u) ^ k = u ^ k := by
    rw [← mul_pow]
    simp
  calc
    (n.choose k : ℂ) * u ^ k * (descPochhammer ℂ (n - k)).eval α
      = ((-1 : ℂ) ^ k * (n.choose k : ℂ)) * (descPochhammer ℂ (n - k)).eval α * (-u) ^ k := by
          rw [← hsign]
          ring
    _ = ((ascPochhammer ℂ k).eval (-(n : ℂ)) / (k.factorial : ℂ)) *
          (descPochhammer ℂ (n - k)).eval α * (-u) ^ k := by
          rw [← hch]
    _ = ((ascPochhammer ℂ k).eval (α - (n : ℂ) + 1) * (descPochhammer ℂ (n - k)).eval α) *
          (((k.factorial : ℂ)⁻¹ * (ascPochhammer ℂ k).eval (-(n : ℂ)) *
              ((ascPochhammer ℂ k).eval (α - (n : ℂ) + 1))⁻¹) * (-u) ^ k) := by
          field_simp [hne]

end IteratedDerivatives

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- Concrete evaluation of `₂F₁(-2, 3; 5; 1/2) = 1/2` over `ℚ`. -/
theorem ordinaryHypergeometric_neg_two_witness :
    ordinaryHypergeometric (-(2 : ℚ)) 3 5 ((1 : ℚ) / 2) = 1 / 2 := by
  rw [show (-(2 : ℚ)) = -((2 : ℕ) : ℚ) by norm_num, ordinaryHypergeometric_neg_nat]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    ordinaryHypergeometricCoefficient, smul_eq_mul]
  norm_num [ascPochhammer_succ_eval]

/-- Concrete verification of the Leibniz–`₂F₁` identity at `n = 1, α = 2, β = 1, u = 3`. -/
theorem iteratedDeriv_mul_cpow_cpow_witness :
    iteratedDeriv 1 (fun z : ℂ ↦ (1 + z) ^ (2 : ℂ) * (1 + (3 : ℂ) * z) ^ (1 : ℂ)) 0 = 5 := by
  rw [iteratedDeriv_one_add_cpow_mul_one_add_mul_cpow_at_zero 2 1 3 1 (by
    intro k hk
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    norm_num)]
  rw [ordinaryHypergeometric_neg_nat]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    ordinaryHypergeometricCoefficient, smul_eq_mul]
  norm_num [ascPochhammer_succ_eval, descPochhammer_succ_eval]

end Witnesses

end Hypergeometric
