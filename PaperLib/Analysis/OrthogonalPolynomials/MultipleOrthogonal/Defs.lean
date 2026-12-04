module

public import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal
public import PaperLib.Analysis.OrthogonalPolynomials.SturmLiouvilleDarboux
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Multiple Orthogonal Polynomials, Moment Matrices, and Stepline Biorthogonality

General real measure-theoretic and algebraic theory of Type I and Type II multiple orthogonal
polynomials for an `r`-tuple of Borel measures `μ : Fin r → Measure ℝ`:

1. **Multi-indices and stepline ordering (`Polynomial.multiIndexNorm`,
   `Polynomial.steplineIndex`)**:
   total multi-index size `|n| = ∑ j, n j`, almost-diagonal stepline multi-indices
   `steplineIndex r n` satisfying `|steplineIndex r n| = n` for `1 ≤ r`, and componentwise step
   monotonicity.
2. **Type II and Type I orthogonality predicates (`Polynomial.IsTypeIIMOP`,
   `Polynomial.IsTypeIMOP`, `Polynomial.IsNormalizedTypeIMOP`, `Polynomial.typeIPairing`,
   `Polynomial.typeIFunction`)**: exact orthogonality and normalization conditions avoiding `ℕ`
   subtraction underflow (`k + 1 < multiIndexNorm n` and `1 ≤ multiIndexNorm n`), polynomial test
   space lifts via `Polynomial.degreeLT`, and equivalence between `typeIPairing` and integrals
   against `typeIFunction` for absolutely continuous measures.
3. **Moment matrix, normality, and canonical construction (`Polynomial.mopMomentMatrix`,
   `Polynomial.IsNormalMultiIndex`, `Polynomial.IsPerfectMOP`, `Polynomial.typeIIMOP`,
   `Polynomial.typeIMOP`)**: `List.TFAE` characterizations linking `(mopMomentMatrix μ n).det ≠ 0`
   to uniqueness of the monic Type II polynomial and (for `1 ≤ |n|`) of the normalized Type I
   vector, canonical matrix-inversion constructions requiring zero arbitrary choices across levels,
   and exact stepline biorthogonality.
4. **Non-vacuity witnesses**: positive witness on distinct Gamma/exponential laws
   `(gammaMeasure 1 1, gammaMeasure 1 2)` at multi-index `![1, 1]` with explicit
   `P_{1,1}(X) = X^2 - 3X + 1` and `(A_{1,1}, B_{1,1}) = (2, -2)`, and negative witnesses for
   repeated measures, zero components, and Lebesgue measure without finite moments.

## Main declarations

* `Polynomial.multiIndexNorm_add`, `Polynomial.multiIndexNorm_single`,
  `Polynomial.multiIndexNorm_pos_of_lt`, `Polynomial.steplineIndex`,
  `Polynomial.steplineIndex_def`, `Polynomial.multiIndexNorm_steplineIndex`,
  `Polynomial.steplineIndex_mono`.
* `Polynomial.IsTypeIIMOP`, `Polynomial.isTypeIIMOP_iff`, `Polynomial.IsTypeIMOP`,
  `Polynomial.isTypeIMOP_iff`, `Polynomial.typeIPairing`, `Polynomial.typeIPairing_def`,
  `Polynomial.typeIFunction`, `Polynomial.typeIFunction_def`, `Polynomial.IsNormalizedTypeIMOP`,
  `Polynomial.isNormalizedTypeIMOP_iff`, `Polynomial.integral_mul_typeIFunction_eq_typeIPairing`.
* `Polynomial.mopMomentMatrix`, `Polynomial.mopMomentMatrix_def`, `Polynomial.multiIndexEquiv`,
  `Polynomial.multiIndexEquiv_def`, `Polynomial.IsNormalMultiIndex`,
  `Polynomial.isNormalMultiIndex_iff`, `Polynomial.IsPerfectMOP`, `Polynomial.isPerfectMOP_iff`.
* `Polynomial.typeIIMOP`, `Polynomial.typeIMOP`, `Polynomial.isNormalMultiIndex_tfae`,
  `Polynomial.isNormalMultiIndex_tfae_of_one_le`, `Polynomial.monic_typeIIMOP`,
  `Polynomial.natDegree_typeIIMOP`, `Polynomial.isTypeIIMOP_typeIIMOP`,
  `Polynomial.eq_typeIIMOP_of_isTypeIIMOP`, `Polynomial.isNormalizedTypeIMOP_typeIMOP`,
  `Polynomial.eq_typeIMOP_of_isNormalizedTypeIMOP`, `Polynomial.typeIPairing_stepline`.
* `Polynomial.isNormalMultiIndex_gamma_one_two`, `Polynomial.typeIIMOP_gamma_one_two`,
  `Polynomial.typeIMOP_gamma_one_two`, `Polynomial.not_isNormalMultiIndex_replicate_one_one`,
  `Polynomial.not_isNormalMultiIndex_zero_single`, `Polynomial.not_isNormalMultiIndex_volume`.
-/

public section
noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped Matrix Topology

namespace Polynomial

/-! ### Section 1: Multi-indices and the stepline path -/

@[simp, grind =]
lemma multiIndexNorm_add {r : ℕ} (m n : Fin r → ℕ) :
    multiIndexNorm (m + n) = multiIndexNorm m + multiIndexNorm n := by
  simp [multiIndexNorm_def, Finset.sum_add_distrib]

@[simp, grind =]
lemma multiIndexNorm_single {r : ℕ} (j : Fin r) (k : ℕ) :
    multiIndexNorm (Pi.single j k) = k := by
  simp [multiIndexNorm_def]

lemma multiIndexNorm_pos_of_lt {r : ℕ} {n : Fin r → ℕ} {j : Fin r} {k : ℕ} (hk : k < n j) :
    0 < multiIndexNorm n :=
  lt_of_lt_of_le (Nat.zero_lt_of_lt hk)
    (Finset.single_le_sum (f := n) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))

/-- The `n`-th multi-index along the `r`-component stepline path: for `n = k * r + ℓ`, its first
`ℓ` coordinates equal `k + 1` and its remaining coordinates equal `k`. -/
def steplineIndex (r n : ℕ) : Fin r → ℕ :=
  fun j ↦ n / r + if (j : ℕ) < n % r then 1 else 0

/-- Definitional unfolding of `Polynomial.steplineIndex`. -/
lemma steplineIndex_def (r n : ℕ) (j : Fin r) :
    steplineIndex r n j = n / r + if (j : ℕ) < n % r then 1 else 0 := by
  rfl

@[simp, grind =]
lemma steplineIndex_zero (r : ℕ) : steplineIndex r 0 = 0 := by
  ext j
  simp [steplineIndex_def]

lemma multiIndexNorm_steplineIndex {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    multiIndexNorm (steplineIndex r n) = n := by
  have hr_pos : 0 < r := hr
  have hmod : n % r ≤ r := (Nat.mod_lt n hr_pos).le
  have hsum_ite :
      (∑ j : Fin r, if (j : ℕ) < n % r then 1 else 0) = n % r := by
    rw [← Finset.card_filter]
    have hcard :
        (Finset.univ.filter fun j : Fin r ↦ (j : ℕ) < n % r).card =
          (Finset.range (n % r)).card := by
      refine Finset.card_bij (fun j _ ↦ (j : ℕ)) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ h
        exact Fin.ext h
      · intro k hk
        have hklt : k < n % r := Finset.mem_range.mp hk
        exact ⟨⟨k, lt_of_lt_of_le hklt hmod⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hklt⟩, rfl⟩
    simpa only [Finset.card_range] using hcard
  rw [multiIndexNorm_def]
  simp_rw [steplineIndex_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, hsum_ite]
  exact Nat.div_add_mod n r

lemma steplineIndex_succ {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    steplineIndex r (n + 1) =
      steplineIndex r n + Pi.single ⟨n % r, Nat.mod_lt n hr⟩ 1 := by
  ext j
  have hr_pos : 0 < r := hr
  by_cases hwrap : n % r + 1 = r
  · have hn1 : n + 1 = (n / r + 1) * r := by
      calc
        n + 1 = n / r * r + n % r + 1 := by rw [Nat.div_add_mod' n r]
        _ = n / r * r + r := by rw [add_assoc, hwrap]
        _ = (n / r + 1) * r := by rw [add_mul, one_mul]
    have hm : (n + 1) % r = 0 := by rw [hn1, Nat.mul_mod_left]
    have hq : (n + 1) / r = n / r + 1 := by rw [hn1, Nat.mul_div_left _ hr_pos]
    rw [steplineIndex_def, hq, hm]
    have hlt : (j : ℕ) < n % r ↔ (j : ℕ) ≠ n % r := by
      have hj : (j : ℕ) < r := j.isLt
      omega
    by_cases hjeq : j = ⟨n % r, Nat.mod_lt n hr_pos⟩
    · subst hjeq
      simp [steplineIndex_def]
    · have hne : (j : ℕ) ≠ n % r := fun h ↦ hjeq (Fin.ext h)
      have hjlt : (j : ℕ) < n % r := hlt.mpr hne
      simp [steplineIndex_def, hjlt, hjeq]
  · have hlt_mod : n % r + 1 < r := lt_of_le_of_ne (Nat.mod_lt n hr_pos) hwrap
    have hn1 : n + 1 = n % r + 1 + r * (n / r) := by
      calc
        n + 1 = r * (n / r) + n % r + 1 := by rw [Nat.div_add_mod n r]
        _ = n % r + 1 + r * (n / r) := by ring
    have hm : (n + 1) % r = n % r + 1 := by
      rw [hn1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_mod]
    have hq : (n + 1) / r = n / r := by
      rw [hn1, Nat.add_mul_div_left _ _ hr_pos, Nat.div_eq_of_lt hlt_mod, zero_add]
    rw [steplineIndex_def, hq, hm]
    by_cases hjeq : j = ⟨n % r, Nat.mod_lt n hr_pos⟩
    · subst hjeq
      simp [steplineIndex_def]
    · have hne : (j : ℕ) ≠ n % r := fun h ↦ hjeq (Fin.ext h)
      have hiff : (j : ℕ) < n % r + 1 ↔ (j : ℕ) < n % r := by omega
      simp [steplineIndex_def, hiff, hjeq]

lemma steplineIndex_mono {r : ℕ} (hr : 1 ≤ r) {m n : ℕ} (hmn : m ≤ n) (j : Fin r) :
    steplineIndex r m j ≤ steplineIndex r n j := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    exact ih.trans (by rw [steplineIndex_succ hr k]; exact Nat.le_add_right _ _)

@[simp, grind =]
lemma steplineIndex_two_even (k : ℕ) : steplineIndex 2 (2 * k) = ![k, k] := by
  ext j
  fin_cases j <;> simp [steplineIndex_def]

@[simp, grind =]
lemma steplineIndex_two_odd (k : ℕ) : steplineIndex 2 (2 * k + 1) = ![k + 1, k] := by
  ext j
  fin_cases j
  · simp [steplineIndex_def, Nat.mul_add_div (zero_lt_two)]
  · simp [steplineIndex_def, Nat.mul_add_div (zero_lt_two)]

/-! ### Section 2: Type I and Type II multiple orthogonality -/

/-- A polynomial `P : ℝ[X]` is a Type II multiple orthogonal polynomial for measures
`μ : Fin r → Measure ℝ` and multi-index `n : Fin r → ℕ` when `deg P ≤ |n|` and `P` is integrable
and orthogonal to `x^k` under `μ j` for every `j` and every `0 ≤ k < n j`. -/
def IsTypeIIMOP {r : ℕ} (μ : Fin r → Measure ℝ) (n : Fin r → ℕ) (P : ℝ[X]) : Prop :=
  P ∈ Polynomial.degreeLE ℝ (multiIndexNorm n) ∧
    ∀ (j : Fin r) (k : ℕ), k < n j →
      Integrable (fun x : ℝ ↦ P.eval x * x ^ k) (μ j) ∧ ∫ x, P.eval x * x ^ k ∂μ j = 0

/-- Characterization of `Polynomial.IsTypeIIMOP`. -/
@[simp, grind =]
lemma isTypeIIMOP_iff {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ} {P : ℝ[X]} :
    IsTypeIIMOP μ n P ↔
      P ∈ Polynomial.degreeLE ℝ (multiIndexNorm n) ∧
        ∀ (j : Fin r) (k : ℕ), k < n j →
          Integrable (fun x : ℝ ↦ P.eval x * x ^ k) (μ j) ∧ ∫ x, P.eval x * x ^ k ∂μ j = 0 := by
  rfl

lemma isTypeIIMOP_iff_of_hasFiniteMoments {r : ℕ} {μ : Fin r → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) {n : Fin r → ℕ} {P : ℝ[X]} :
    IsTypeIIMOP μ n P ↔
      P ∈ Polynomial.degreeLE ℝ (multiIndexNorm n) ∧
        ∀ (j : Fin r) (k : ℕ), k < n j → ∫ x, P.eval x * x ^ k ∂μ j = 0 := by
  rw [isTypeIIMOP_iff]
  refine and_congr_right fun _ ↦ forall₃_congr fun j k _ ↦ ?_
  have hint : Integrable (fun x : ℝ ↦ P.eval x * x ^ k) (μ j) := by
    simpa only [eval_X_pow] using integrable_mul_eval_of_hasFiniteMoments (hμ j) P (X ^ k)
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hint, h⟩⟩

namespace IsTypeIIMOP

lemma mem_degreeLE {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ} {P : ℝ[X]}
    (hP : IsTypeIIMOP μ n P) : P ∈ Polynomial.degreeLE ℝ (multiIndexNorm n) :=
  hP.1

lemma integrable_mul_pow {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ} {P : ℝ[X]}
    (hP : IsTypeIIMOP μ n P) {j : Fin r} {k : ℕ} (hk : k < n j) :
    Integrable (fun x : ℝ ↦ P.eval x * x ^ k) (μ j) :=
  (hP.2 j k hk).1

lemma integral_mul_pow {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ} {P : ℝ[X]}
    (hP : IsTypeIIMOP μ n P) {j : Fin r} {k : ℕ} (hk : k < n j) :
    ∫ x, P.eval x * x ^ k ∂μ j = 0 :=
  (hP.2 j k hk).2

lemma add {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ} {P Q : ℝ[X]}
    (hP : IsTypeIIMOP μ n P) (hQ : IsTypeIIMOP μ n Q) : IsTypeIIMOP μ n (P + Q) := by
  refine ⟨add_mem hP.mem_degreeLE hQ.mem_degreeLE, fun j k hk ↦ ?_⟩
  have h1 := hP.integrable_mul_pow hk
  have h2 := hQ.integrable_mul_pow hk
  have hfun : (fun x : ℝ ↦ (P + Q).eval x * x ^ k) =
      fun x : ℝ ↦ P.eval x * x ^ k + Q.eval x * x ^ k := by
    ext x
    simp [add_mul]
  rw [hfun]
  exact ⟨h1.add h2, by rw [integral_add h1 h2, hP.integral_mul_pow hk,
    hQ.integral_mul_pow hk, add_zero]⟩

lemma smul {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ} (c : ℝ) {P : ℝ[X]}
    (hP : IsTypeIIMOP μ n P) : IsTypeIIMOP μ n (c • P) := by
  refine ⟨Submodule.smul_mem _ c hP.mem_degreeLE, fun j k hk ↦ ?_⟩
  have hfun : (fun x : ℝ ↦ (c • P).eval x * x ^ k) =
      fun x : ℝ ↦ c * (P.eval x * x ^ k) := by
    ext x
    rw [Polynomial.eval_smul, smul_eq_mul, mul_assoc]
  rw [hfun]
  exact ⟨(hP.integrable_mul_pow hk).const_mul c,
    by rw [integral_const_mul, hP.integral_mul_pow hk, mul_zero]⟩

lemma sub {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ} {P Q : ℝ[X]}
    (hP : IsTypeIIMOP μ n P) (hQ : IsTypeIIMOP μ n Q) : IsTypeIIMOP μ n (P - Q) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ Q]
  exact hP.add (hQ.smul (-1))

lemma integral_eval_mul_eq_zero_of_mem_degreeLT {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ}
    {P : ℝ[X]} (hP : IsTypeIIMOP μ n P) {j : Fin r} {q : ℝ[X]}
    (hq : q ∈ Polynomial.degreeLT ℝ (n j)) :
    Integrable (fun x : ℝ ↦ P.eval x * q.eval x) (μ j) ∧
      ∫ x, P.eval x * q.eval x ∂(μ j) = 0 := by
  have hfun : (fun x : ℝ ↦ P.eval x * q.eval x) =
      fun x : ℝ ↦ ∑ k : Fin (n j), q.coeff k * (P.eval x * x ^ (k : ℕ)) := by
    ext x
    rw [Polynomial.eval_eq_sum_degreeLTEquiv hq x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by dsimp [Polynomial.degreeLTEquiv]; ring
  have hint : ∀ k : Fin (n j),
      Integrable (fun x : ℝ ↦ q.coeff k * (P.eval x * x ^ (k : ℕ))) (μ j) := fun k ↦
    (hP.integrable_mul_pow k.isLt).const_mul _
  rw [hfun]
  refine ⟨integrable_finsetSum _ fun k _ ↦ hint k, ?_⟩
  rw [integral_finsetSum _ fun k _ ↦ hint k]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [integral_const_mul, hP.integral_mul_pow k.isLt, mul_zero]

end IsTypeIIMOP

lemma isTypeIIMOP_zero {r : ℕ} (μ : Fin r → Measure ℝ) (n : Fin r → ℕ) :
    IsTypeIIMOP μ n 0 :=
  ⟨zero_mem _, fun _ _ _ ↦ ⟨by simp, by simp⟩⟩

/-- The Type I measure pairing `∑ j, ∫ f(x) A_j(x) dμ_j(x)`. -/
def typeIPairing {r : ℕ} (μ : Fin r → Measure ℝ) (A : Fin r → ℝ[X]) (f : ℝ → ℝ) : ℝ :=
  ∑ j : Fin r, ∫ x, f x * (A j).eval x ∂(μ j)

/-- Definitional unfolding of `Polynomial.typeIPairing`. -/
lemma typeIPairing_def {r : ℕ} (μ : Fin r → Measure ℝ) (A : Fin r → ℝ[X]) (f : ℝ → ℝ) :
    typeIPairing μ A f = ∑ j : Fin r, ∫ x, f x * (A j).eval x ∂(μ j) := by
  rfl

@[simp, grind =]
lemma typeIPairing_zero_left {r : ℕ} (μ : Fin r → Measure ℝ) (f : ℝ → ℝ) :
    typeIPairing μ 0 f = 0 := by
  simp [typeIPairing_def]

@[simp, grind =]
lemma typeIPairing_zero_right {r : ℕ} (μ : Fin r → Measure ℝ) (A : Fin r → ℝ[X]) :
    typeIPairing μ A 0 = 0 := by
  simp [typeIPairing_def]

@[simp, grind =]
lemma typeIPairing_smul_left {r : ℕ} (μ : Fin r → Measure ℝ) (c : ℝ) (A : Fin r → ℝ[X])
    (f : ℝ → ℝ) : typeIPairing μ (c • A) f = c * typeIPairing μ A f := by
  simp_rw [typeIPairing_def, Pi.smul_apply, Polynomial.eval_smul, smul_eq_mul, mul_left_comm (f _),
    integral_const_mul, ← Finset.mul_sum]

/-- Pointwise Type I function `Q(x) = ∑ j, A_j(x) w_j(x)` for a family of weights
`w : Fin r → ℝ → ℝ`. -/
def typeIFunction {r : ℕ} (w : Fin r → ℝ → ℝ) (A : Fin r → ℝ[X]) (x : ℝ) : ℝ :=
  ∑ j : Fin r, (A j).eval x * w j x

/-- Definitional unfolding of `Polynomial.typeIFunction`. -/
lemma typeIFunction_def {r : ℕ} (w : Fin r → ℝ → ℝ) (A : Fin r → ℝ[X]) (x : ℝ) :
    typeIFunction w A x = ∑ j : Fin r, (A j).eval x * w j x := by
  rfl

@[simp, grind =]
lemma typeIFunction_zero {r : ℕ} (w : Fin r → ℝ → ℝ) (x : ℝ) :
    typeIFunction w 0 x = 0 := by
  simp [typeIFunction_def]

lemma integral_mul_typeIFunction_eq_typeIPairing {r : ℕ} {μ₀ : Measure ℝ}
    {μ : Fin r → Measure ℝ} {w : Fin r → ℝ → ℝ}
    (hμ : ∀ j, μ j = μ₀.withDensity fun x ↦ ENNReal.ofReal (w j x))
    (hwm : ∀ j, AEMeasurable (w j) μ₀) (hw0 : ∀ j, ∀ᵐ x ∂μ₀, 0 ≤ w j x)
    (A : Fin r → ℝ[X]) {f : ℝ → ℝ}
    (hf : ∀ j, Integrable (fun x : ℝ ↦ f x * (A j).eval x) (μ j)) :
    ∫ x, f x * typeIFunction w A x ∂μ₀ = typeIPairing μ A f := by
  have htop : ∀ j : Fin r, ∀ᵐ x ∂μ₀, ENNReal.ofReal (w j x) < ⊤ := fun _ ↦
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hint : ∀ j : Fin r, Integrable (fun x : ℝ ↦ f x * ((A j).eval x * w j x)) μ₀ := by
    intro j
    have hj := hf j
    rw [hμ j, integrable_withDensity_iff_integrable_smul₀' (hwm j).ennreal_ofReal (htop j)] at hj
    refine hj.congr (by
      filter_upwards [hw0 j] with x hx
      rw [smul_eq_mul, ENNReal.toReal_ofReal hx]
      ring)
  have hsum : (fun x : ℝ ↦ f x * typeIFunction w A x) =
      fun x : ℝ ↦ ∑ j : Fin r, f x * ((A j).eval x * w j x) := by
    ext x
    rw [typeIFunction_def, Finset.mul_sum]
  rw [hsum, integral_finsetSum _ fun j _ ↦ hint j, typeIPairing_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hμ j, integral_withDensity_eq_integral_toReal_smul₀ (hwm j).ennreal_ofReal (htop j)]
  refine integral_congr_ae ?_
  filter_upwards [hw0 j] with x hx
  rw [smul_eq_mul, ENNReal.toReal_ofReal hx]
  ring

/-- A polynomial vector `A : Fin r → ℝ[X]` is a Type I multiple orthogonal polynomial vector for
`μ : Fin r → Measure ℝ` and multi-index `n : Fin r → ℕ` when `A j ∈ degreeLT ℝ (n j)` for each
`j` and `∑ j, ∫ A_j(x) x^k dμ_j = 0` for all `k + 1 < |n|`. -/
def IsTypeIMOP {r : ℕ} (μ : Fin r → Measure ℝ) (n : Fin r → ℕ) (A : Fin r → ℝ[X]) : Prop :=
  (∀ j : Fin r, A j ∈ Polynomial.degreeLT ℝ (n j)) ∧
    ∀ k : ℕ, k + 1 < multiIndexNorm n →
      (∀ j : Fin r, Integrable (fun x : ℝ ↦ (A j).eval x * x ^ k) (μ j)) ∧
        ∑ j : Fin r, ∫ x, (A j).eval x * x ^ k ∂(μ j) = 0

/-- Characterization of `Polynomial.IsTypeIMOP`. -/
@[simp, grind =]
lemma isTypeIMOP_iff {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ} {A : Fin r → ℝ[X]} :
    IsTypeIMOP μ n A ↔
      (∀ j : Fin r, A j ∈ Polynomial.degreeLT ℝ (n j)) ∧
        ∀ k : ℕ, k + 1 < multiIndexNorm n →
          (∀ j : Fin r, Integrable (fun x : ℝ ↦ (A j).eval x * x ^ k) (μ j)) ∧
            ∑ j : Fin r, ∫ x, (A j).eval x * x ^ k ∂(μ j) = 0 := by
  rfl

lemma isTypeIMOP_iff_of_hasFiniteMoments {r : ℕ} {μ : Fin r → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) {n : Fin r → ℕ} {A : Fin r → ℝ[X]} :
    IsTypeIMOP μ n A ↔
      (∀ j : Fin r, A j ∈ Polynomial.degreeLT ℝ (n j)) ∧
        ∀ k : ℕ, k + 1 < multiIndexNorm n →
          ∑ j : Fin r, ∫ x, (A j).eval x * x ^ k ∂(μ j) = 0 := by
  rw [isTypeIMOP_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun k _ ↦ ?_
  have hint : ∀ j : Fin r, Integrable (fun x : ℝ ↦ (A j).eval x * x ^ k) (μ j) := fun j ↦ by
    simpa only [eval_X_pow] using integrable_mul_eval_of_hasFiniteMoments (hμ j) (A j) (X ^ k)
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hint, h⟩⟩

namespace IsTypeIMOP

lemma mem_degreeLT {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ} {A : Fin r → ℝ[X]}
    (hA : IsTypeIMOP μ n A) (j : Fin r) : A j ∈ Polynomial.degreeLT ℝ (n j) :=
  hA.1 j

lemma integrable_mul_pow {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ} {A : Fin r → ℝ[X]}
    (hA : IsTypeIMOP μ n A) {k : ℕ} (hk : k + 1 < multiIndexNorm n) (j : Fin r) :
    Integrable (fun x : ℝ ↦ (A j).eval x * x ^ k) (μ j) :=
  (hA.2 k hk).1 j

lemma sum_integral_mul_pow {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ} {A : Fin r → ℝ[X]}
    (hA : IsTypeIMOP μ n A) {k : ℕ} (hk : k + 1 < multiIndexNorm n) :
    ∑ j : Fin r, ∫ x, (A j).eval x * x ^ k ∂(μ j) = 0 :=
  (hA.2 k hk).2

lemma add {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ} {A B : Fin r → ℝ[X]}
    (hA : IsTypeIMOP μ n A) (hB : IsTypeIMOP μ n B) : IsTypeIMOP μ n (A + B) := by
  refine ⟨fun j ↦ add_mem (hA.mem_degreeLT j) (hB.mem_degreeLT j), fun k hk ↦ ?_⟩
  have h1 : ∀ j : Fin r, Integrable (fun x : ℝ ↦ (A j).eval x * x ^ k) (μ j) :=
    hA.integrable_mul_pow hk
  have h2 : ∀ j : Fin r, Integrable (fun x : ℝ ↦ (B j).eval x * x ^ k) (μ j) :=
    hB.integrable_mul_pow hk
  have hfun (j : Fin r) : (fun x : ℝ ↦ ((A + B) j).eval x * x ^ k) =
      fun x : ℝ ↦ (A j).eval x * x ^ k + (B j).eval x * x ^ k := by
    ext x
    simp [add_mul]
  refine ⟨fun j ↦ by rw [hfun j]; exact (h1 j).add (h2 j), ?_⟩
  simp_rw [hfun]
  have hadd : ∀ j : Fin r,
      ∫ x, (A j).eval x * x ^ k + (B j).eval x * x ^ k ∂(μ j) =
        ∫ x, (A j).eval x * x ^ k ∂(μ j) + ∫ x, (B j).eval x * x ^ k ∂(μ j) := fun j ↦
    integral_add (h1 j) (h2 j)
  rw [Finset.sum_congr rfl fun j _ ↦ hadd j, Finset.sum_add_distrib,
    hA.sum_integral_mul_pow hk, hB.sum_integral_mul_pow hk, add_zero]

lemma smul {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ} (c : ℝ) {A : Fin r → ℝ[X]}
    (hA : IsTypeIMOP μ n A) : IsTypeIMOP μ n (c • A) := by
  refine ⟨fun j ↦ Submodule.smul_mem _ c (hA.mem_degreeLT j), fun k hk ↦ ?_⟩
  have hfun (j : Fin r) : (fun x : ℝ ↦ ((c • A) j).eval x * x ^ k) =
      fun x : ℝ ↦ c * ((A j).eval x * x ^ k) := by
    ext x
    rw [Pi.smul_apply, Polynomial.eval_smul, smul_eq_mul]
    ring
  refine ⟨fun j ↦ by rw [hfun j]; exact (hA.integrable_mul_pow hk j).const_mul c, ?_⟩
  simp_rw [hfun, integral_const_mul, ← Finset.mul_sum, hA.sum_integral_mul_pow hk, mul_zero]

lemma sub {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ} {A B : Fin r → ℝ[X]}
    (hA : IsTypeIMOP μ n A) (hB : IsTypeIMOP μ n B) : IsTypeIMOP μ n (A - B) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ B]
  exact hA.add (hB.smul (-1))

lemma typeIPairing_eval_eq_zero_of_mem_degreeLT {r : ℕ} {μ : Fin r → Measure ℝ}
    {n : Fin r → ℕ} {A : Fin r → ℝ[X]} (hA : IsTypeIMOP μ n A) {q : ℝ[X]}
    (hq : q ∈ Polynomial.degreeLT ℝ (multiIndexNorm n - 1)) :
    typeIPairing μ A q.eval = 0 := by
  rcases Nat.eq_zero_or_pos (multiIndexNorm n) with h0 | hpos
  · have hq0 : q = 0 := by
      simpa [h0, Polynomial.mem_degreeLT] using hq
    simp [hq0, typeIPairing_def]
  · rw [typeIPairing_def]
    have hswap : ∀ j : Fin r,
        ∫ x, q.eval x * (A j).eval x ∂(μ j) =
          ∑ k : Fin (multiIndexNorm n - 1), q.coeff k * ∫ x, (A j).eval x * x ^ (k : ℕ) ∂(μ j) := by
      intro j
      have hfun : (fun x : ℝ ↦ q.eval x * (A j).eval x) =
          fun x : ℝ ↦ ∑ k : Fin (multiIndexNorm n - 1),
            q.coeff k * ((A j).eval x * x ^ (k : ℕ)) := by
        ext x
        rw [Polynomial.eval_eq_sum_degreeLTEquiv hq x, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by dsimp [Polynomial.degreeLTEquiv]; ring
      have hint : ∀ k : Fin (multiIndexNorm n - 1),
          Integrable (fun x : ℝ ↦ q.coeff k * ((A j).eval x * x ^ (k : ℕ))) (μ j) := fun k ↦
        (hA.integrable_mul_pow (by omega) j).const_mul _
      rw [hfun, integral_finsetSum _ fun k _ ↦ hint k]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul]
    rw [Finset.sum_congr rfl fun j _ ↦ hswap j, Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← Finset.mul_sum, hA.sum_integral_mul_pow (by omega), mul_zero]

end IsTypeIMOP

/-- A Type I multiple orthogonal polynomial vector `A` is normalized when `1 ≤ |n|` and
`∑ j, ∫ x^{|n|-1} A_j(x) dμ_j = 1`. -/
def IsNormalizedTypeIMOP {r : ℕ} (μ : Fin r → Measure ℝ) (n : Fin r → ℕ)
    (A : Fin r → ℝ[X]) : Prop :=
  1 ≤ multiIndexNorm n ∧ IsTypeIMOP μ n A ∧
    (∀ j : Fin r, Integrable (fun x : ℝ ↦ (A j).eval x * x ^ (multiIndexNorm n - 1)) (μ j)) ∧
    ∑ j : Fin r, ∫ x, (A j).eval x * x ^ (multiIndexNorm n - 1) ∂(μ j) = 1

/-- Characterization of `Polynomial.IsNormalizedTypeIMOP`. -/
@[simp, grind =]
lemma isNormalizedTypeIMOP_iff {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ}
    {A : Fin r → ℝ[X]} :
    IsNormalizedTypeIMOP μ n A ↔
      1 ≤ multiIndexNorm n ∧ IsTypeIMOP μ n A ∧
        (∀ j : Fin r,
          Integrable (fun x : ℝ ↦ (A j).eval x * x ^ (multiIndexNorm n - 1)) (μ j)) ∧
        ∑ j : Fin r, ∫ x, (A j).eval x * x ^ (multiIndexNorm n - 1) ∂(μ j) = 1 := by
  rfl

lemma isNormalizedTypeIMOP_iff_of_hasFiniteMoments {r : ℕ} {μ : Fin r → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) {n : Fin r → ℕ} (hn : 1 ≤ multiIndexNorm n)
    {A : Fin r → ℝ[X]} :
    IsNormalizedTypeIMOP μ n A ↔
      IsTypeIMOP μ n A ∧
        ∑ j : Fin r, ∫ x, (A j).eval x * x ^ (multiIndexNorm n - 1) ∂(μ j) = 1 := by
  rw [isNormalizedTypeIMOP_iff]
  have hint : ∀ j : Fin r,
      Integrable (fun x : ℝ ↦ (A j).eval x * x ^ (multiIndexNorm n - 1)) (μ j) := fun j ↦ by
    simpa only [eval_X_pow] using
      integrable_mul_eval_of_hasFiniteMoments (hμ j) (A j) (X ^ (multiIndexNorm n - 1))
  exact ⟨fun h ↦ ⟨h.2.1, h.2.2.2⟩, fun h ↦ ⟨hn, h.1, hint, h.2⟩⟩

namespace IsNormalizedTypeIMOP

lemma one_le_norm {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ} {A : Fin r → ℝ[X]}
    (hA : IsNormalizedTypeIMOP μ n A) : 1 ≤ multiIndexNorm n :=
  hA.1

lemma isTypeIMOP {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ} {A : Fin r → ℝ[X]}
    (hA : IsNormalizedTypeIMOP μ n A) : IsTypeIMOP μ n A :=
  hA.2.1

lemma integrable_mul_top {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ} {A : Fin r → ℝ[X]}
    (hA : IsNormalizedTypeIMOP μ n A) (j : Fin r) :
    Integrable (fun x : ℝ ↦ (A j).eval x * x ^ (multiIndexNorm n - 1)) (μ j) :=
  hA.2.2.1 j

lemma sum_integral_mul_top {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ} {A : Fin r → ℝ[X]}
    (hA : IsNormalizedTypeIMOP μ n A) :
    ∑ j : Fin r, ∫ x, (A j).eval x * x ^ (multiIndexNorm n - 1) ∂(μ j) = 1 :=
  hA.2.2.2

lemma typeIPairing_eval_eq_one_of_monic_natDegree {r : ℕ} {μ : Fin r → Measure ℝ}
    {n : Fin r → ℕ} {A : Fin r → ℝ[X]} (hA : IsNormalizedTypeIMOP μ n A) {q : ℝ[X]}
    (hq_monic : q.Monic) (hq_deg : q.natDegree = multiIndexNorm n - 1) :
    typeIPairing μ A q.eval = 1 := by
  let p := Polynomial.monicEquivDegreeLT (multiIndexNorm n - 1) ⟨q, hq_monic, hq_deg⟩
  have hq_eq : q = X ^ (multiIndexNorm n - 1) + p.1 := by
    have hinv := (Polynomial.monicEquivDegreeLT (multiIndexNorm n - 1)).left_inv
      ⟨q, hq_monic, hq_deg⟩
    exact (congrArg Subtype.val hinv).symm
  have hint_top : ∀ j : Fin r,
      Integrable (fun x : ℝ ↦ x ^ (multiIndexNorm n - 1) * (A j).eval x) (μ j) := fun j ↦ by
    simpa only [mul_comm] using hA.integrable_mul_top j
  have hint_rem : ∀ j : Fin r,
      Integrable (fun x : ℝ ↦ p.1.eval x * (A j).eval x) (μ j) := by
    intro j
    have hfun : (fun x : ℝ ↦ p.1.eval x * (A j).eval x) =
        fun x : ℝ ↦ ∑ k : Fin (multiIndexNorm n - 1),
          p.1.coeff k * ((A j).eval x * x ^ (k : ℕ)) := by
      ext x
      rw [Polynomial.eval_eq_sum_degreeLTEquiv p.2 x, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by dsimp [Polynomial.degreeLTEquiv]; ring
    rw [hfun]
    exact integrable_finsetSum _ fun k _ ↦
      (hA.isTypeIMOP.integrable_mul_pow (by have := hA.one_le_norm; omega) j).const_mul _
  rw [typeIPairing_def]
  have hterm : ∀ j : Fin r,
      ∫ x, q.eval x * (A j).eval x ∂(μ j) =
        ∫ x, (A j).eval x * x ^ (multiIndexNorm n - 1) ∂(μ j) +
          ∫ x, p.1.eval x * (A j).eval x ∂(μ j) := by
    intro j
    have hfun : (fun x : ℝ ↦ q.eval x * (A j).eval x) =
        fun x : ℝ ↦ x ^ (multiIndexNorm n - 1) * (A j).eval x + p.1.eval x * (A j).eval x := by
      ext x
      rw [hq_eq, eval_add, eval_X_pow, add_mul]
    rw [hfun, integral_add (hint_top j) (hint_rem j)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib,
    hA.sum_integral_mul_top, ← typeIPairing_def,
    hA.isTypeIMOP.typeIPairing_eval_eq_zero_of_mem_degreeLT p.2, add_zero]

end IsNormalizedTypeIMOP

/-! ### Section 3: Moment matrix, normality, canonical MOPs, and biorthogonality -/

/-- Equivalence between dependent index pairs `(j, m)` with `m < n j` and `Fin (multiIndexNorm n)`.
-/
def multiIndexEquiv {r : ℕ} (n : Fin r → ℕ) :
    (j : Fin r) × Fin (n j) ≃ Fin (multiIndexNorm n) :=
  finSigmaFinEquiv.trans (finCongr (multiIndexNorm_def n).symm)

/-- Definitional unfolding of `Polynomial.multiIndexEquiv`. -/
lemma multiIndexEquiv_def {r : ℕ} (n : Fin r → ℕ) :
    multiIndexEquiv n = finSigmaFinEquiv.trans (finCongr (multiIndexNorm_def n).symm) := by
  rfl

/-- The `|n| × |n|` block moment matrix `mopMomentMatrix μ n` whose `(multiIndexEquiv n ⟨j, m⟩, k)`
entry is the `(m + k)`-th moment `∫ x, x^(m + k) dμ_j`. -/
def mopMomentMatrix {r : ℕ} (μ : Fin r → Measure ℝ) (n : Fin r → ℕ) :
    Matrix (Fin (multiIndexNorm n)) (Fin (multiIndexNorm n)) ℝ :=
  Matrix.of fun i k ↦
    let jm := (multiIndexEquiv n).symm i
    ∫ x : ℝ, x ^ ((jm.2 : ℕ) + (k : ℕ)) ∂(μ jm.1)

/-- Entrywise unfolding of `Polynomial.mopMomentMatrix`. -/
lemma mopMomentMatrix_def {r : ℕ} (μ : Fin r → Measure ℝ) (n : Fin r → ℕ)
    (j : Fin r) (m : Fin (n j)) (k : Fin (multiIndexNorm n)) :
    mopMomentMatrix μ n (multiIndexEquiv n ⟨j, m⟩) k =
      ∫ x : ℝ, x ^ ((m : ℕ) + (k : ℕ)) ∂(μ j) := by
  rw [mopMomentMatrix, Matrix.of_apply, Equiv.symm_apply_apply]

/-- A multi-index `n : Fin r → ℕ` is normal for `μ : Fin r → Measure ℝ` when every measure
`μ j` has finite moments and the block moment matrix `mopMomentMatrix μ n` has nonzero
determinant. -/
def IsNormalMultiIndex {r : ℕ} (μ : Fin r → Measure ℝ) (n : Fin r → ℕ) : Prop :=
  (∀ j : Fin r, HasFiniteMoments (μ j)) ∧ (mopMomentMatrix μ n).det ≠ 0

/-- Characterization of `Polynomial.IsNormalMultiIndex`. -/
@[simp, grind =]
lemma isNormalMultiIndex_iff {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ} :
    IsNormalMultiIndex μ n ↔
      (∀ j : Fin r, HasFiniteMoments (μ j)) ∧ (mopMomentMatrix μ n).det ≠ 0 := by
  rfl

/-- An `r`-tuple of measures `μ : Fin r → Measure ℝ` is a perfect multiple orthogonal system if
every multi-index `n : Fin r → ℕ` is normal. -/
def IsPerfectMOP {r : ℕ} (μ : Fin r → Measure ℝ) : Prop :=
  ∀ n : Fin r → ℕ, IsNormalMultiIndex μ n

/-- Characterization of `Polynomial.IsPerfectMOP`. -/
@[simp, grind =]
lemma isPerfectMOP_iff {r : ℕ} {μ : Fin r → Measure ℝ} :
    IsPerfectMOP μ ↔ ∀ n : Fin r → ℕ, IsNormalMultiIndex μ n := by
  rfl

private def polyOfCoeffVec (m : ℕ) (c : Fin m → ℝ) : ℝ[X] :=
  ((Polynomial.degreeLTEquiv ℝ m).symm c).1

private lemma polyOfCoeffVec_mem_degreeLT (m : ℕ) (c : Fin m → ℝ) :
    polyOfCoeffVec m c ∈ Polynomial.degreeLT ℝ m :=
  ((Polynomial.degreeLTEquiv ℝ m).symm c).2

private lemma polyOfCoeffVec_coeff (m : ℕ) (c : Fin m → ℝ) (k : Fin m) :
    (polyOfCoeffVec m c).coeff (k : ℕ) = c k :=
  congrFun ((Polynomial.degreeLTEquiv ℝ m).apply_symm_apply c) k

private lemma polyOfCoeffVec_coeffs {m : ℕ} {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLT ℝ m) :
    polyOfCoeffVec m (fun k : Fin m ↦ p.coeff (k : ℕ)) = p :=
  congrArg Subtype.val ((Polynomial.degreeLTEquiv ℝ m).symm_apply_apply ⟨p, hp⟩)

private lemma polyOfCoeffVec_zero (m : ℕ) : polyOfCoeffVec m 0 = 0 := by
  rw [polyOfCoeffVec, map_zero]
  rfl

private lemma eval_polyOfCoeffVec (m : ℕ) (c : Fin m → ℝ) (x : ℝ) :
    (polyOfCoeffVec m c).eval x = ∑ k : Fin m, c k * x ^ (k : ℕ) := by
  rw [Polynomial.eval_eq_sum_degreeLTEquiv (polyOfCoeffVec_mem_degreeLT m c) x]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp [Polynomial.degreeLTEquiv]
  rw [polyOfCoeffVec_coeff m c k]

private def typeICoeffs {r : ℕ} (n : Fin r → ℕ) (A : Fin r → ℝ[X]) :
    Fin (multiIndexNorm n) → ℝ :=
  fun i ↦
    let jm := (multiIndexEquiv n).symm i
    (A jm.1).coeff (jm.2 : ℕ)

private def typeIPolysOfCoeffs {r : ℕ} (n : Fin r → ℕ)
    (v : Fin (multiIndexNorm n) → ℝ) : Fin r → ℝ[X] :=
  fun j ↦ polyOfCoeffVec (n j) fun m ↦ v (multiIndexEquiv n ⟨j, m⟩)

private lemma typeIPolysOfCoeffs_mem_degreeLT {r : ℕ} (n : Fin r → ℕ)
    (v : Fin (multiIndexNorm n) → ℝ) (j : Fin r) :
    typeIPolysOfCoeffs n v j ∈ Polynomial.degreeLT ℝ (n j) :=
  polyOfCoeffVec_mem_degreeLT _ _

private lemma typeICoeffs_typeIPolysOfCoeffs {r : ℕ} (n : Fin r → ℕ)
    (v : Fin (multiIndexNorm n) → ℝ) :
    typeICoeffs n (typeIPolysOfCoeffs n v) = v := by
  ext i
  obtain ⟨⟨j, m⟩, rfl⟩ := (multiIndexEquiv n).surjective i
  rw [typeICoeffs, Equiv.symm_apply_apply]
  exact polyOfCoeffVec_coeff (n j) (fun k ↦ v (multiIndexEquiv n ⟨j, k⟩)) m

private lemma typeIPolysOfCoeffs_typeICoeffs {r : ℕ} {n : Fin r → ℕ} {A : Fin r → ℝ[X]}
    (hA : ∀ j : Fin r, A j ∈ Polynomial.degreeLT ℝ (n j)) :
    typeIPolysOfCoeffs n (typeICoeffs n A) = A := by
  ext j
  have hsub : (fun m : Fin (n j) ↦ typeICoeffs n A (multiIndexEquiv n ⟨j, m⟩)) =
      fun m : Fin (n j) ↦ (A j).coeff (m : ℕ) := by
    ext m
    rw [typeICoeffs, Equiv.symm_apply_apply]
  rw [typeIPolysOfCoeffs, hsub, polyOfCoeffVec_coeffs (hA j)]

private lemma typeIPolysOfCoeffs_zero {r : ℕ} (n : Fin r → ℕ) :
    typeIPolysOfCoeffs n 0 = 0 := by
  funext j
  change polyOfCoeffVec (n j) 0 = 0
  rw [polyOfCoeffVec_zero]

private lemma typeIPolysOfCoeffs_ne_zero {r : ℕ} {n : Fin r → ℕ}
    {v : Fin (multiIndexNorm n) → ℝ} (hv : v ≠ 0) : typeIPolysOfCoeffs n v ≠ 0 := by
  intro h0
  apply hv
  rw [← typeICoeffs_typeIPolysOfCoeffs n v, h0]
  ext i
  simp [typeICoeffs]

private def mopMomentRHS {r : ℕ} (μ : Fin r → Measure ℝ) (n : Fin r → ℕ) :
    Fin (multiIndexNorm n) → ℝ :=
  fun i ↦
    let jm := (multiIndexEquiv n).symm i
    (-(∫ x : ℝ, x ^ ((jm.2 : ℕ) + multiIndexNorm n) ∂(μ jm.1)))

/-- Canonical monic Type II multiple orthogonal polynomial `P_n` constructed directly from
`(mopMomentMatrix μ n)⁻¹` (no arbitrary choices across multi-indices). -/
def typeIIMOP {r : ℕ} (μ : Fin r → Measure ℝ) (n : Fin r → ℕ) : ℝ[X] :=
  X ^ multiIndexNorm n +
    polyOfCoeffVec (multiIndexNorm n) ((mopMomentMatrix μ n)⁻¹ *ᵥ mopMomentRHS μ n)

/-- Definitional unfolding of `Polynomial.typeIIMOP`. -/
lemma typeIIMOP_def {r : ℕ} (μ : Fin r → Measure ℝ) (n : Fin r → ℕ) :
    typeIIMOP μ n =
      X ^ multiIndexNorm n +
        ((Polynomial.degreeLTEquiv ℝ (multiIndexNorm n)).symm
          ((mopMomentMatrix μ n)⁻¹ *ᵥ fun i ↦
            let jm := (multiIndexEquiv n).symm i
            (-(∫ x : ℝ, x ^ ((jm.2 : ℕ) + multiIndexNorm n) ∂(μ jm.1))))).1 := by
  rfl

/-- Canonical normalized Type I multiple orthogonal polynomial vector `A_n` constructed directly
from `((mopMomentMatrix μ n)ᵀ)⁻¹` when `1 ≤ |n|`, and `0` when `|n| = 0`. -/
def typeIMOP {r : ℕ} (μ : Fin r → Measure ℝ) (n : Fin r → ℕ) : Fin r → ℝ[X] :=
  if h : 1 ≤ multiIndexNorm n then
    let a : Fin (multiIndexNorm n) → ℝ :=
      (mopMomentMatrix μ n)ᵀ⁻¹ *ᵥ Pi.single ⟨multiIndexNorm n - 1, Nat.sub_lt h zero_lt_one⟩ 1
    fun j ↦ polyOfCoeffVec (n j) fun m ↦ a (multiIndexEquiv n ⟨j, m⟩)
  else 0

/-- Definitional unfolding of `Polynomial.typeIMOP` when `1 ≤ multiIndexNorm n`. -/
lemma typeIMOP_def {r : ℕ} (μ : Fin r → Measure ℝ) {n : Fin r → ℕ}
    (hn : 1 ≤ multiIndexNorm n) :
    typeIMOP μ n =
      let a : Fin (multiIndexNorm n) → ℝ :=
        (mopMomentMatrix μ n)ᵀ⁻¹ *ᵥ Pi.single ⟨multiIndexNorm n - 1, Nat.sub_lt hn zero_lt_one⟩ 1
      fun j ↦ ((Polynomial.degreeLTEquiv ℝ (n j)).symm
        (fun m ↦ a (multiIndexEquiv n ⟨j, m⟩))).1 := by
  simp [typeIMOP, polyOfCoeffVec, hn]

@[simp, grind =]
lemma typeIMOP_zero (r : ℕ) (μ : Fin r → Measure ℝ) : typeIMOP μ 0 = 0 := by
  simp [typeIMOP]

lemma typeIMOP_mem_degreeLT {r : ℕ} (μ : Fin r → Measure ℝ) (n : Fin r → ℕ) (j : Fin r) :
    typeIMOP μ n j ∈ Polynomial.degreeLT ℝ (n j) := by
  by_cases hn : 1 ≤ multiIndexNorm n
  · rw [typeIMOP_def μ hn]
    exact Submodule.coe_mem _
  · simp [typeIMOP, hn]

private lemma integrable_pow_of_hasFiniteMoments {μ : Measure ℝ} (hμ : HasFiniteMoments μ)
    (m : ℕ) : Integrable (fun x : ℝ ↦ x ^ m) μ :=
  (hasFiniteMoments_iff.mp hμ) m

private lemma integral_polyOfCoeffVec_mul_pow {r : ℕ} {μ : Fin r → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) (n : Fin r → ℕ) (c : Fin (multiIndexNorm n) → ℝ)
    (j : Fin r) (m : Fin (n j)) :
    ∫ x : ℝ, (polyOfCoeffVec (multiIndexNorm n) c).eval x * x ^ (m : ℕ) ∂(μ j) =
      (mopMomentMatrix μ n *ᵥ c) (multiIndexEquiv n ⟨j, m⟩) := by
  have hfun :
      (fun x : ℝ ↦ (polyOfCoeffVec (multiIndexNorm n) c).eval x * x ^ (m : ℕ)) =
        fun x : ℝ ↦ ∑ k : Fin (multiIndexNorm n), c k * x ^ ((m : ℕ) + (k : ℕ)) := by
    ext x
    rw [eval_polyOfCoeffVec, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_add]; ring
  have hint : ∀ k : Fin (multiIndexNorm n),
      Integrable (fun x : ℝ ↦ c k * x ^ ((m : ℕ) + (k : ℕ))) (μ j) := fun k ↦
    (integrable_pow_of_hasFiniteMoments (hμ j) ((m : ℕ) + (k : ℕ))).const_mul (c k)
  rw [hfun, integral_finsetSum Finset.univ fun k _ ↦ hint k]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, mopMomentMatrix_def, mul_comm (c k)]

private lemma monic_X_pow_add_polyOfCoeffVec (m : ℕ) (c : Fin m → ℝ) :
    (X ^ m + polyOfCoeffVec m c).Monic ∧ (X ^ m + polyOfCoeffVec m c).natDegree = m := by
  let p := (Polynomial.monicEquivDegreeLT m).symm
    ⟨polyOfCoeffVec m c, polyOfCoeffVec_mem_degreeLT m c⟩
  exact ⟨p.2.1, p.2.2⟩

private lemma transpose_mulVec_typeICoeffs {r : ℕ} {μ : Fin r → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) {n : Fin r → ℕ}
    (A : Fin r → ℝ[X]) (hA : ∀ j : Fin r, A j ∈ Polynomial.degreeLT ℝ (n j))
    (k : Fin (multiIndexNorm n)) :
    ((mopMomentMatrix μ n)ᵀ *ᵥ typeICoeffs n A) k =
      ∑ j : Fin r, ∫ x : ℝ, (A j).eval x * x ^ (k : ℕ) ∂(μ j) := by
  have hsum_j (j : Fin r) :
      ∫ x : ℝ, (A j).eval x * x ^ (k : ℕ) ∂(μ j) =
        ∑ m : Fin (n j),
          mopMomentMatrix μ n (multiIndexEquiv n ⟨j, m⟩) k * (A j).coeff (m : ℕ) := by
    have hfun : (fun x : ℝ ↦ (A j).eval x * x ^ (k : ℕ)) =
        fun x : ℝ ↦ ∑ m : Fin (n j), (A j).coeff (m : ℕ) * x ^ ((m : ℕ) + (k : ℕ)) := by
      ext x
      rw [Polynomial.eval_eq_sum_degreeLTEquiv (hA j) x, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ by
        dsimp [Polynomial.degreeLTEquiv]
        rw [pow_add]
        ring
    have hint : ∀ m : Fin (n j),
        Integrable (fun x : ℝ ↦ (A j).coeff (m : ℕ) * x ^ ((m : ℕ) + (k : ℕ))) (μ j) := fun m ↦
      (integrable_pow_of_hasFiniteMoments (hμ j) ((m : ℕ) + (k : ℕ))).const_mul _
    rw [hfun, integral_finsetSum Finset.univ fun m _ ↦ hint m]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_const_mul, mopMomentMatrix_def, mul_comm ((A j).coeff _)]
  simp only [Matrix.mulVec, dotProduct]
  calc
    ∑ i : Fin (multiIndexNorm n), (mopMomentMatrix μ n)ᵀ k i * typeICoeffs n A i
        = ∑ jm : (j : Fin r) × Fin (n j),
            mopMomentMatrix μ n (multiIndexEquiv n jm) k * (A jm.1).coeff (jm.2 : ℕ) := by
          refine Fintype.sum_equiv (multiIndexEquiv n).symm _ _ fun i ↦ ?_
          rw [Matrix.transpose_apply, typeICoeffs, Equiv.apply_symm_apply]
    _ = ∑ j : Fin r, ∑ m : Fin (n j),
          mopMomentMatrix μ n (multiIndexEquiv n ⟨j, m⟩) k * (A j).coeff (m : ℕ) :=
          Fintype.sum_sigma (f := fun jm : (j : Fin r) × Fin (n j) ↦
            mopMomentMatrix μ n (multiIndexEquiv n jm) k * (A jm.1).coeff (jm.2 : ℕ))
    _ = ∑ j : Fin r, ∫ x : ℝ, (A j).eval x * x ^ (k : ℕ) ∂(μ j) := by
          refine Finset.sum_congr rfl fun j _ ↦ (hsum_j j).symm

private lemma sum_integral_typeIPolysOfCoeffs_of_mulVec_zero {r : ℕ} {μ : Fin r → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) {n : Fin r → ℕ} {v : Fin (multiIndexNorm n) → ℝ}
    (hv : (mopMomentMatrix μ n)ᵀ *ᵥ v = 0) (k : Fin (multiIndexNorm n)) :
    ∑ j : Fin r, ∫ x : ℝ, (typeIPolysOfCoeffs n v j).eval x * x ^ (k : ℕ) ∂(μ j) = 0 := by
  rw [← transpose_mulVec_typeICoeffs hμ (typeIPolysOfCoeffs n v)
      (typeIPolysOfCoeffs_mem_degreeLT n v) k,
    typeICoeffs_typeIPolysOfCoeffs n v, hv, Pi.zero_apply]

private lemma isTypeIIMOP_typeIIMOP_of_det {r : ℕ} {μ : Fin r → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) {n : Fin r → ℕ}
    (hdet : (mopMomentMatrix μ n).det ≠ 0) :
    IsTypeIIMOP μ n (typeIIMOP μ n) := by
  let M := mopMomentMatrix μ n
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let c : Fin (multiIndexNorm n) → ℝ := M⁻¹ *ᵥ mopMomentRHS μ n
  have hP₀_monic := monic_X_pow_add_polyOfCoeffVec (multiIndexNorm n) c
  have hMc : M *ᵥ c = mopMomentRHS μ n := by
    dsimp [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hu, Matrix.one_mulVec]
  rw [isTypeIIMOP_iff_of_hasFiniteMoments hμ]
  refine ⟨Polynomial.mem_degreeLE.mpr (by
    change (X ^ multiIndexNorm n + polyOfCoeffVec (multiIndexNorm n) c).degree ≤
      (multiIndexNorm n : WithBot ℕ)
    rw [Polynomial.degree_eq_natDegree hP₀_monic.1.ne_zero, hP₀_monic.2]),
    fun j k hk ↦ ?_⟩
  have hfun : (fun x : ℝ ↦ (typeIIMOP μ n).eval x * x ^ k) =
      fun x : ℝ ↦ x ^ (k + multiIndexNorm n) +
        (polyOfCoeffVec (multiIndexNorm n) c).eval x * x ^ k := by
    ext x
    rw [show typeIIMOP μ n = X ^ multiIndexNorm n + polyOfCoeffVec (multiIndexNorm n) c from rfl,
      eval_add, eval_X_pow, add_mul, pow_add]
    ring
  rw [hfun, integral_add (integrable_pow_of_hasFiniteMoments (hμ j) _) (by
    simpa only [eval_X_pow] using integrable_mul_eval_of_hasFiniteMoments (hμ j) _ (X ^ k))]
  have hrow := congrFun hMc (multiIndexEquiv n ⟨j, ⟨k, hk⟩⟩)
  rw [← integral_polyOfCoeffVec_mul_pow hμ n c j ⟨k, hk⟩] at hrow
  dsimp [mopMomentRHS] at hrow
  rw [Equiv.symm_apply_apply] at hrow
  linarith

private lemma eq_typeIIMOP_of_monic_natDegree_of_det {r : ℕ} {μ : Fin r → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) {n : Fin r → ℕ}
    (hdet : (mopMomentMatrix μ n).det ≠ 0) {P : ℝ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = multiIndexNorm n) (hPo : IsTypeIIMOP μ n P) :
    P = typeIIMOP μ n := by
  let M := mopMomentMatrix μ n
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let q : Polynomial.degreeLT ℝ (multiIndexNorm n) :=
    (Polynomial.monicEquivDegreeLT (multiIndexNorm n)) ⟨P, hPm, hPd⟩
  have hP_eq : P = X ^ multiIndexNorm n + q.1 :=
    (congrArg Subtype.val
      ((Polynomial.monicEquivDegreeLT (multiIndexNorm n)).left_inv ⟨P, hPm, hPd⟩)).symm
  let c' : Fin (multiIndexNorm n) → ℝ := Polynomial.degreeLTEquiv ℝ (multiIndexNorm n) q
  have hq_eq : q.1 = polyOfCoeffVec (multiIndexNorm n) c' := by
    change q.1 = ((Polynomial.degreeLTEquiv ℝ (multiIndexNorm n)).symm c').1
    exact (congrArg Subtype.val
      ((Polynomial.degreeLTEquiv ℝ (multiIndexNorm n)).left_inv q)).symm
  have hMc' : M *ᵥ c' = mopMomentRHS μ n := by
    ext i
    obtain ⟨⟨j, m⟩, rfl⟩ := (multiIndexEquiv n).surjective i
    rw [← integral_polyOfCoeffVec_mul_pow hμ n c' j m]
    have hPo_row := ((isTypeIIMOP_iff_of_hasFiniteMoments hμ).mp hPo).2 j m.1 m.isLt
    have hfun : (fun x : ℝ ↦ P.eval x * x ^ (m : ℕ)) =
        fun x : ℝ ↦ x ^ ((m : ℕ) + multiIndexNorm n) +
          (polyOfCoeffVec (multiIndexNorm n) c').eval x * x ^ (m : ℕ) := by
      ext x
      rw [hP_eq, hq_eq, eval_add, eval_X_pow, add_mul, pow_add]
      ring
    rw [hfun, integral_add (integrable_pow_of_hasFiniteMoments (hμ j) _) (by
      simpa only [eval_X_pow] using
        integrable_mul_eval_of_hasFiniteMoments (hμ j) _ (X ^ (m : ℕ)))] at hPo_row
    dsimp [mopMomentRHS]
    rw [Equiv.symm_apply_apply]
    linarith
  have hc_eq : c' = M⁻¹ *ᵥ mopMomentRHS μ n := by
    have h1 := congrArg (M⁻¹ *ᵥ ·) hMc'
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hu] using h1
  rw [hP_eq, hq_eq, hc_eq]
  rfl

private lemma isNormalizedTypeIMOP_typeIMOP_of_det {r : ℕ} {μ : Fin r → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) {n : Fin r → ℕ}
    (hpos : 1 ≤ multiIndexNorm n) (hdet : (mopMomentMatrix μ n).det ≠ 0) :
    IsNormalizedTypeIMOP μ n (typeIMOP μ n) := by
  let M := mopMomentMatrix μ n
  let e_top : Fin (multiIndexNorm n) → ℝ :=
    Pi.single ⟨multiIndexNorm n - 1, Nat.sub_lt hpos zero_lt_one⟩ 1
  have huT : IsUnit Mᵀ.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hdet
  have hMa : Mᵀ *ᵥ (Mᵀ⁻¹ *ᵥ e_top) = e_top := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Mᵀ huT, Matrix.one_mulVec]
  have hcoeff : typeICoeffs n (typeIMOP μ n) = Mᵀ⁻¹ *ᵥ e_top := by
    ext i
    obtain ⟨⟨j, m⟩, rfl⟩ := (multiIndexEquiv n).surjective i
    rw [typeICoeffs, Equiv.symm_apply_apply, typeIMOP_def μ hpos]
    exact polyOfCoeffVec_coeff (n j) _ m
  rw [isNormalizedTypeIMOP_iff_of_hasFiniteMoments hμ hpos,
    isTypeIMOP_iff_of_hasFiniteMoments hμ]
  refine ⟨⟨fun j ↦ typeIMOP_mem_degreeLT μ n j, fun k hk ↦ ?_⟩, ?_⟩
  · have hrow := congrFun hMa ⟨k, by omega⟩
    rw [← hcoeff, transpose_mulVec_typeICoeffs hμ (typeIMOP μ n) (typeIMOP_mem_degreeLT μ n)]
      at hrow
    simpa [e_top, Pi.single_apply, Fin.ext_iff, (show k ≠ multiIndexNorm n - 1 by omega)]
      using hrow
  · have hrow := congrFun hMa ⟨multiIndexNorm n - 1, Nat.sub_lt hpos zero_lt_one⟩
    rw [← hcoeff, transpose_mulVec_typeICoeffs hμ (typeIMOP μ n) (typeIMOP_mem_degreeLT μ n)]
      at hrow
    simpa [e_top] using hrow

private lemma eq_typeIMOP_of_isNormalizedTypeIMOP_of_det {r : ℕ} {μ : Fin r → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) {n : Fin r → ℕ}
    (hdet : (mopMomentMatrix μ n).det ≠ 0) {A : Fin r → ℝ[X]}
    (hA : IsNormalizedTypeIMOP μ n A) : A = typeIMOP μ n := by
  let M := mopMomentMatrix μ n
  have hn := hA.one_le_norm
  let e_top : Fin (multiIndexNorm n) → ℝ :=
    Pi.single ⟨multiIndexNorm n - 1, Nat.sub_lt hn zero_lt_one⟩ 1
  have huT : IsUnit Mᵀ.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hdet
  have hMc : Mᵀ *ᵥ typeICoeffs n A = e_top := by
    ext k
    rw [transpose_mulVec_typeICoeffs hμ A hA.isTypeIMOP.mem_degreeLT]
    by_cases hk : (k : ℕ) = multiIndexNorm n - 1
    · simp only [hk, e_top, Pi.single_apply, Fin.ext_iff]
      simpa [hk] using hA.sum_integral_mul_top
    · have hk1 : (k : ℕ) + 1 < multiIndexNorm n := by omega
      have hne : k ≠ ⟨multiIndexNorm n - 1, Nat.sub_lt hn zero_lt_one⟩ := fun h ↦
        hk (congrArg Fin.val h)
      simpa [e_top, hne] using hA.isTypeIMOP.sum_integral_mul_pow hk1
  have hc_eq : typeICoeffs n A = Mᵀ⁻¹ *ᵥ e_top := by
    have h1 := congrArg (Mᵀ⁻¹ *ᵥ ·) hMc
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Mᵀ huT] using h1
  have hcanon : typeIMOP μ n = typeIPolysOfCoeffs n (Mᵀ⁻¹ *ᵥ e_top) := by
    ext j
    rw [typeIMOP_def μ hn]
    rfl
  rw [← typeIPolysOfCoeffs_typeICoeffs hA.isTypeIMOP.mem_degreeLT, hc_eq, hcanon]

/-- **Normality TFAE**: when all measures have finite moments, nonsingularity of
`mopMomentMatrix μ n` is equivalent to unique existence of a monic degree-`|n|` Type II polynomial
and to vanishing of all Type II polynomials of degree strictly less than `|n|`. -/
theorem isNormalMultiIndex_tfae {r : ℕ} {μ : Fin r → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) (n : Fin r → ℕ) :
    [ (mopMomentMatrix μ n).det ≠ 0,
      ∃! P : ℝ[X], P.Monic ∧ P.natDegree = multiIndexNorm n ∧ IsTypeIIMOP μ n P,
      ∀ P : ℝ[X], IsTypeIIMOP μ n P → P ∈ Polynomial.degreeLT ℝ (multiIndexNorm n) → P = 0
    ].TFAE := by
  let M := mopMomentMatrix μ n
  tfae_have 1 → 2 := fun hdet ↦
    ⟨typeIIMOP μ n,
      ⟨(monic_X_pow_add_polyOfCoeffVec (multiIndexNorm n) _).1,
        (monic_X_pow_add_polyOfCoeffVec (multiIndexNorm n) _).2,
        isTypeIIMOP_typeIIMOP_of_det hμ hdet⟩,
      fun _ ⟨hPm, hPd, hPo⟩ ↦ eq_typeIIMOP_of_monic_natDegree_of_det hμ hdet hPm hPd hPo⟩
  tfae_have 2 → 1 := by
    rintro ⟨P, ⟨hPm, hPd, hPo⟩, huniq⟩
    by_contra hdet
    obtain ⟨u, hu_ne, hu_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let Q := polyOfCoeffVec (multiIndexNorm n) u
    have hQ_ne : Q ≠ 0 := by
      intro h0
      apply hu_ne
      ext k
      rw [← polyOfCoeffVec_coeff (multiIndexNorm n) u k]
      change Q.coeff (k : ℕ) = 0
      rw [h0, coeff_zero]
    have hQ_orth : IsTypeIIMOP μ n Q := by
      rw [isTypeIIMOP_iff_of_hasFiniteMoments hμ]
      refine ⟨Polynomial.mem_degreeLE.mpr (Polynomial.mem_degreeLT.mp
        (polyOfCoeffVec_mem_degreeLT _ u)).le, fun j k hk ↦ ?_⟩
      rw [integral_polyOfCoeffVec_mul_pow hμ n u j ⟨k, hk⟩, hu_mul, Pi.zero_apply]
    have hQ_deg : Q.degree < (multiIndexNorm n : WithBot ℕ) :=
      Polynomial.mem_degreeLT.mp (polyOfCoeffVec_mem_degreeLT _ u)
    have hPQ_deg : (P + Q).natDegree = multiIndexNorm n := by
      rw [← hPd]
      exact Polynomial.natDegree_add_eq_left_of_degree_lt (by
        rw [Polynomial.degree_eq_natDegree hPm.ne_zero, hPd]; exact hQ_deg)
    have hPQ_monic : (P + Q).Monic :=
      hPm.add_of_left (by rw [Polynomial.degree_eq_natDegree hPm.ne_zero, hPd]; exact hQ_deg)
    exact hQ_ne (add_eq_left.mp (huniq (P + Q) ⟨hPQ_monic, hPQ_deg, hPo.add hQ_orth⟩))
  tfae_have 1 → 3 := by
    intro hdet P hPo hPlt
    have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
    let c : Fin (multiIndexNorm n) → ℝ := Polynomial.degreeLTEquiv ℝ (multiIndexNorm n) ⟨P, hPlt⟩
    have hP_eq : P = polyOfCoeffVec (multiIndexNorm n) c := by
      change P = ((Polynomial.degreeLTEquiv ℝ (multiIndexNorm n)).symm c).1
      exact (congrArg Subtype.val
        ((Polynomial.degreeLTEquiv ℝ (multiIndexNorm n)).left_inv ⟨P, hPlt⟩)).symm
    have hMc : M *ᵥ c = 0 := by
      ext i
      obtain ⟨⟨j, m⟩, rfl⟩ := (multiIndexEquiv n).surjective i
      rw [← integral_polyOfCoeffVec_mul_pow hμ n c j m, ← hP_eq]
      exact hPo.integral_mul_pow m.isLt
    have hc0 : c = 0 := by
      have := congrArg (M⁻¹ *ᵥ ·) hMc
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hu] using this
    rw [hP_eq, hc0, polyOfCoeffVec_zero]
  tfae_have 3 → 1 := by
    intro hvan
    by_contra hdet
    obtain ⟨u, hu_ne, hu_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let P := polyOfCoeffVec (multiIndexNorm n) u
    have hP_ne : P ≠ 0 := by
      intro h0
      apply hu_ne
      ext k
      rw [← polyOfCoeffVec_coeff (multiIndexNorm n) u k]
      change P.coeff (k : ℕ) = 0
      rw [h0, coeff_zero]
    have hP_lt := polyOfCoeffVec_mem_degreeLT (multiIndexNorm n) u
    have hP_orth : IsTypeIIMOP μ n P := by
      rw [isTypeIIMOP_iff_of_hasFiniteMoments hμ]
      refine ⟨Polynomial.mem_degreeLE.mpr (Polynomial.mem_degreeLT.mp hP_lt).le, fun j k hk ↦ ?_⟩
      rw [integral_polyOfCoeffVec_mul_pow hμ n u j ⟨k, hk⟩, hu_mul, Pi.zero_apply]
    exact hP_ne (hvan P hP_orth hP_lt)
  tfae_finish

/-- **Type I normality TFAE**: when `1 ≤ |n|` and all measures have finite moments, nonsingularity
of `mopMomentMatrix μ n` is equivalent to unique existence of a normalized Type I polynomial vector
and to triviality of the homogeneous Type I + leading-moment system. -/
theorem isNormalMultiIndex_tfae_of_one_le {r : ℕ} {μ : Fin r → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) {n : Fin r → ℕ} (hn : 1 ≤ multiIndexNorm n) :
    [ (mopMomentMatrix μ n).det ≠ 0,
      ∃! A : Fin r → ℝ[X], IsNormalizedTypeIMOP μ n A,
      ∀ A : Fin r → ℝ[X], IsTypeIMOP μ n A →
        typeIPairing μ A (fun x ↦ x ^ (multiIndexNorm n - 1)) = 0 → A = 0
    ].TFAE := by
  let M := mopMomentMatrix μ n
  tfae_have 1 → 2 := fun hdet ↦
    ⟨typeIMOP μ n, isNormalizedTypeIMOP_typeIMOP_of_det hμ hn hdet,
      fun _ hA ↦ eq_typeIMOP_of_isNormalizedTypeIMOP_of_det hμ hdet hA⟩
  tfae_have 2 → 1 := by
    rintro ⟨A, hA, huniq⟩
    by_contra hdet
    have hdetT : Mᵀ.det = 0 := by rwa [Matrix.det_transpose]
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
    let B : Fin r → ℝ[X] := typeIPolysOfCoeffs n v
    have hB_deg := typeIPolysOfCoeffs_mem_degreeLT n v
    have hB_ne : B ≠ 0 := typeIPolysOfCoeffs_ne_zero hv_ne
    have hB_rows := sum_integral_typeIPolysOfCoeffs_of_mulVec_zero hμ hv_mul
    have hAB_norm : IsNormalizedTypeIMOP μ n (A + B) := by
      rw [isNormalizedTypeIMOP_iff_of_hasFiniteMoments hμ hn]
      have hB_typeI : IsTypeIMOP μ n B := by
        rw [isTypeIMOP_iff_of_hasFiniteMoments hμ]
        exact ⟨hB_deg, fun k hk ↦ hB_rows ⟨k, by omega⟩⟩
      refine ⟨hA.isTypeIMOP.add hB_typeI, ?_⟩
      have hadd (j : Fin r) :
          ∫ x, ((A + B) j).eval x * x ^ (multiIndexNorm n - 1) ∂(μ j) =
            ∫ x, (A j).eval x * x ^ (multiIndexNorm n - 1) ∂(μ j) +
              ∫ x, (B j).eval x * x ^ (multiIndexNorm n - 1) ∂(μ j) := by
        have hfun : (fun x : ℝ ↦ ((A + B) j).eval x * x ^ (multiIndexNorm n - 1)) =
            fun x : ℝ ↦ (A j).eval x * x ^ (multiIndexNorm n - 1) +
              (B j).eval x * x ^ (multiIndexNorm n - 1) := by
          ext x
          simp [add_mul]
        rw [hfun, integral_add (by
          simpa only [eval_X_pow] using
            integrable_mul_eval_of_hasFiniteMoments (hμ j) (A j) (X ^ (multiIndexNorm n - 1))) (by
          simpa only [eval_X_pow] using
            integrable_mul_eval_of_hasFiniteMoments (hμ j) (B j) (X ^ (multiIndexNorm n - 1)))]
      rw [Finset.sum_congr rfl fun j _ ↦ hadd j, Finset.sum_add_distrib,
        hA.sum_integral_mul_top, hB_rows ⟨multiIndexNorm n - 1, Nat.sub_lt hn zero_lt_one⟩,
        add_zero]
    exact hB_ne (add_eq_left.mp (huniq (A + B) hAB_norm))
  tfae_have 1 → 3 := by
    intro hdet A hA htop
    have huT : IsUnit Mᵀ.det := by
      rw [Matrix.det_transpose]
      exact isUnit_iff_ne_zero.mpr hdet
    have hMc : Mᵀ *ᵥ typeICoeffs n A = 0 := by
      ext k
      rw [transpose_mulVec_typeICoeffs hμ A hA.mem_degreeLT]
      by_cases hk : (k : ℕ) = multiIndexNorm n - 1
      · simpa [hk, typeIPairing_def, mul_comm] using htop
      · exact hA.sum_integral_mul_pow (by omega)
    have hc0 : typeICoeffs n A = 0 := by
      have := congrArg (Mᵀ⁻¹ *ᵥ ·) hMc
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Mᵀ huT] using this
    rw [← typeIPolysOfCoeffs_typeICoeffs hA.mem_degreeLT, hc0, typeIPolysOfCoeffs_zero]
  tfae_have 3 → 1 := by
    intro hvan
    by_contra hdet
    have hdetT : Mᵀ.det = 0 := by rwa [Matrix.det_transpose]
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
    let B : Fin r → ℝ[X] := typeIPolysOfCoeffs n v
    have hB_deg := typeIPolysOfCoeffs_mem_degreeLT n v
    have hB_rows := sum_integral_typeIPolysOfCoeffs_of_mulVec_zero hμ hv_mul
    have hB_typeI : IsTypeIMOP μ n B := by
      rw [isTypeIMOP_iff_of_hasFiniteMoments hμ]
      exact ⟨hB_deg, fun k hk ↦ hB_rows ⟨k, by omega⟩⟩
    have hB_top : typeIPairing μ B (fun x ↦ x ^ (multiIndexNorm n - 1)) = 0 := by
      simpa [typeIPairing_def, mul_comm] using
        hB_rows ⟨multiIndexNorm n - 1, Nat.sub_lt hn zero_lt_one⟩
    exact typeIPolysOfCoeffs_ne_zero hv_ne (hvan B hB_typeI hB_top)
  tfae_finish

lemma isNormalMultiIndex_zero {r : ℕ} {μ : Fin r → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) : IsNormalMultiIndex μ 0 := by
  refine ⟨hμ, ?_⟩
  have hempty : Fintype.card (Fin (multiIndexNorm (0 : Fin r → ℕ))) = 0 := by simp
  rw [Matrix.det_eq_one_of_card_eq_zero hempty]
  exact one_ne_zero

section CanonicalMOP

lemma monic_typeIIMOP {r : ℕ} (μ : Fin r → Measure ℝ) (n : Fin r → ℕ) :
    (typeIIMOP μ n).Monic :=
  (monic_X_pow_add_polyOfCoeffVec (multiIndexNorm n) _).1

lemma natDegree_typeIIMOP {r : ℕ} (μ : Fin r → Measure ℝ) (n : Fin r → ℕ) :
    (typeIIMOP μ n).natDegree = multiIndexNorm n :=
  (monic_X_pow_add_polyOfCoeffVec (multiIndexNorm n) _).2

lemma ne_zero_typeIIMOP {r : ℕ} (μ : Fin r → Measure ℝ) (n : Fin r → ℕ) :
    typeIIMOP μ n ≠ 0 :=
  (monic_typeIIMOP μ n).ne_zero

@[simp, grind =]
lemma typeIIMOP_zero {r : ℕ} (μ : Fin r → Measure ℝ) : typeIIMOP μ 0 = 1 := by
  have h0 : multiIndexNorm (0 : Fin r → ℕ) = 0 := multiIndexNorm_zero
  have hlt : ((Polynomial.degreeLTEquiv ℝ (multiIndexNorm (0 : Fin r → ℕ))).symm
      ((mopMomentMatrix μ 0)⁻¹ *ᵥ mopMomentRHS μ 0)).1 = 0 := by
    have hmem : (((Polynomial.degreeLTEquiv ℝ (multiIndexNorm (0 : Fin r → ℕ))).symm
        ((mopMomentMatrix μ 0)⁻¹ *ᵥ mopMomentRHS μ 0)).1).degree < (0 : WithBot ℕ) :=
      calc
        (((Polynomial.degreeLTEquiv ℝ (multiIndexNorm (0 : Fin r → ℕ))).symm
            ((mopMomentMatrix μ 0)⁻¹ *ᵥ mopMomentRHS μ 0)).1).degree
          < ((multiIndexNorm (0 : Fin r → ℕ) : ℕ) : WithBot ℕ) :=
            Polynomial.mem_degreeLT.mp ((Polynomial.degreeLTEquiv ℝ _).symm _).2
        _ = (0 : WithBot ℕ) := by rw [h0, Nat.cast_zero]
    by_contra hne
    rw [Polynomial.degree_eq_natDegree hne] at hmem
    exact absurd hmem (not_lt.mpr (by exact_mod_cast Nat.zero_le _))
  calc
    typeIIMOP μ 0 = X ^ multiIndexNorm (0 : Fin r → ℕ) +
        ((Polynomial.degreeLTEquiv ℝ (multiIndexNorm (0 : Fin r → ℕ))).symm
          ((mopMomentMatrix μ 0)⁻¹ *ᵥ mopMomentRHS μ 0)).1 := rfl
    _ = X ^ multiIndexNorm (0 : Fin r → ℕ) + 0 := by rw [hlt]
    _ = X ^ 0 + 0 := by rw [h0]
    _ = 1 := by simp

lemma isTypeIIMOP_typeIIMOP {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ}
    (hn : IsNormalMultiIndex μ n) : IsTypeIIMOP μ n (typeIIMOP μ n) :=
  isTypeIIMOP_typeIIMOP_of_det hn.1 hn.2

lemma eq_typeIIMOP_of_isTypeIIMOP {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ}
    (hn : IsNormalMultiIndex μ n) {P : ℝ[X]} (hP_monic : P.Monic)
    (hP_orth : IsTypeIIMOP μ n P) : P = typeIIMOP μ n := by
  have hP_deg : P.natDegree = multiIndexNorm n := by
    by_contra hne
    have hle : P.natDegree ≤ multiIndexNorm n := by
      have hd := Polynomial.mem_degreeLE.mp hP_orth.mem_degreeLE
      rwa [Polynomial.degree_eq_natDegree hP_monic.ne_zero, Nat.cast_le] at hd
    have hlt : P ∈ Polynomial.degreeLT ℝ (multiIndexNorm n) := by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hP_monic.ne_zero, Nat.cast_lt]
      exact lt_of_le_of_ne hle hne
    have h13 := (isNormalMultiIndex_tfae hn.1 n).out 1 3
    exact hP_monic.ne_zero (h13.mp hn.2 P hP_orth hlt)
  exact eq_typeIIMOP_of_monic_natDegree_of_det hn.1 hn.2 hP_monic hP_deg hP_orth

lemma isNormalizedTypeIMOP_typeIMOP {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ}
    (hn : IsNormalMultiIndex μ n) (hpos : 1 ≤ multiIndexNorm n) :
    IsNormalizedTypeIMOP μ n (typeIMOP μ n) :=
  isNormalizedTypeIMOP_typeIMOP_of_det hn.1 hpos hn.2

lemma isTypeIMOP_typeIMOP {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ}
    (hn : IsNormalMultiIndex μ n) (hpos : 1 ≤ multiIndexNorm n) :
    IsTypeIMOP μ n (typeIMOP μ n) :=
  (isNormalizedTypeIMOP_typeIMOP hn hpos).isTypeIMOP

lemma eq_typeIMOP_of_isNormalizedTypeIMOP {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ}
    (hn : IsNormalMultiIndex μ n) {A : Fin r → ℝ[X]} (hA : IsNormalizedTypeIMOP μ n A) :
    A = typeIMOP μ n :=
  eq_typeIMOP_of_isNormalizedTypeIMOP_of_det hn.1 hn.2 hA

end CanonicalMOP

section Biorthogonality

/-- When `|m| + 1 < |n|`, `typeIPairing μ (typeIMOP μ n) (typeIIMOP μ m).eval = 0`. -/
theorem typeIPairing_typeIMOP_typeIIMOP_of_add_one_lt {r : ℕ} {μ : Fin r → Measure ℝ}
    {m n : Fin r → ℕ} (hn : IsNormalMultiIndex μ n)
    (hmn : multiIndexNorm m + 1 < multiIndexNorm n) :
    typeIPairing μ (typeIMOP μ n) (typeIIMOP μ m).eval = 0 := by
  have hpos : 1 ≤ multiIndexNorm n := by omega
  have hdeg : typeIIMOP μ m ∈ Polynomial.degreeLT ℝ (multiIndexNorm n - 1) := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree (ne_zero_typeIIMOP μ m),
      natDegree_typeIIMOP, Nat.cast_lt]
    omega
  exact (isTypeIMOP_typeIMOP hn hpos).typeIPairing_eval_eq_zero_of_mem_degreeLT hdeg

/-- When `|m| + 1 = |n|`, `typeIPairing μ (typeIMOP μ n) (typeIIMOP μ m).eval = 1`. -/
theorem typeIPairing_typeIMOP_typeIIMOP_of_add_one_eq {r : ℕ} {μ : Fin r → Measure ℝ}
    {m n : Fin r → ℕ} (hn : IsNormalMultiIndex μ n)
    (hmn : multiIndexNorm m + 1 = multiIndexNorm n) :
    typeIPairing μ (typeIMOP μ n) (typeIIMOP μ m).eval = 1 := by
  have hpos : 1 ≤ multiIndexNorm n := by omega
  have hnorm := isNormalizedTypeIMOP_typeIMOP hn hpos
  exact hnorm.typeIPairing_eval_eq_one_of_monic_natDegree (monic_typeIIMOP μ m)
    (by rw [natDegree_typeIIMOP]; omega)

/-- When `n ≤ m` componentwise, `typeIPairing μ (typeIMOP μ n) (typeIIMOP μ m).eval = 0`. -/
theorem typeIPairing_typeIMOP_typeIIMOP_of_le {r : ℕ} {μ : Fin r → Measure ℝ}
    {m n : Fin r → ℕ} (hm : IsNormalMultiIndex μ m) (hle : ∀ j : Fin r, n j ≤ m j) :
    typeIPairing μ (typeIMOP μ n) (typeIIMOP μ m).eval = 0 := by
  rw [typeIPairing_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hA_deg : typeIMOP μ n j ∈ Polynomial.degreeLT ℝ (m j) :=
    Polynomial.degreeLT_mono (hle j) (typeIMOP_mem_degreeLT μ n j)
  simpa only [mul_comm] using
    ((isTypeIIMOP_typeIIMOP hm).integral_eval_mul_eq_zero_of_mem_degreeLT hA_deg).2

/-- **Stepline biorthogonality**: along the stepline path `steplineIndex r`,
`typeIPairing μ (typeIMOP μ (steplineIndex r ℓ)) (typeIIMOP μ (steplineIndex r k)).eval` equals
`if ℓ = k + 1 then 1 else 0` whenever `1 ≤ ℓ` and both indices are normal. -/
theorem typeIPairing_stepline {r : ℕ} (hr : 1 ≤ r) {μ : Fin r → Measure ℝ} {k ℓ : ℕ}
    (_hℓ_pos : 1 ≤ ℓ) (hk : IsNormalMultiIndex μ (steplineIndex r k))
    (hℓ : IsNormalMultiIndex μ (steplineIndex r ℓ)) :
    typeIPairing μ (typeIMOP μ (steplineIndex r ℓ))
        (typeIIMOP μ (steplineIndex r k)).eval =
      if ℓ = k + 1 then 1 else 0 := by
  rcases lt_trichotomy ℓ (k + 1) with hlt | rfl | hgt
  · simp only [hlt.ne, ↓reduceIte]
    exact typeIPairing_typeIMOP_typeIIMOP_of_le hk (fun j ↦ steplineIndex_mono hr (by omega) j)
  · simp only [↓reduceIte]
    exact typeIPairing_typeIMOP_typeIIMOP_of_add_one_eq hℓ
      (by simp [multiIndexNorm_steplineIndex hr])
  · simp only [hgt.ne', ↓reduceIte]
    exact typeIPairing_typeIMOP_typeIIMOP_of_add_one_lt hℓ
      (by simp [multiIndexNorm_steplineIndex hr, hgt])

end Biorthogonality

/-! ### Section 4: Positive and negative non-vacuity witnesses -/

private lemma hasFiniteMoments_gammaMeasure {a rate : ℝ} (ha : 0 < a) (hrate : 0 < rate) :
    HasFiniteMoments (gammaMeasure a rate) :=
  hasFiniteMoments_iff.mpr fun k ↦ TauCeti.Probability.integrable_pow_gammaMeasure ha hrate k

private lemma integral_pow_gammaMeasure_one {rate : ℝ} (hrate : 0 < rate) (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂(gammaMeasure 1 rate) = (Nat.factorial k : ℝ) / rate ^ k := by
  rw [TauCeti.Probability.integral_pow_gammaMeasure one_pos hrate k, Real.Gamma_one, one_mul,
    add_comm, Real.Gamma_nat_eq_factorial]

private lemma mopMomentMatrix_gamma_one_two_entry (j k : Fin 2)
    (hn : multiIndexNorm ![1, 1] = 2) :
    Matrix.reindex (finCongr hn) (finCongr hn)
        (mopMomentMatrix ![gammaMeasure 1 1, gammaMeasure 1 2] ![1, 1]) j k =
      ∫ x : ℝ, x ^ (k : ℕ) ∂(![gammaMeasure 1 1, gammaMeasure 1 2] j) := by
  have hs : multiIndexEquiv ![1, 1] ⟨j, ⟨0, by fin_cases j <;> simp⟩⟩ = (finCongr hn).symm j := by
    fin_cases j <;> ext <;> simp [multiIndexEquiv_def, finSigmaFinEquiv_apply]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← hs, mopMomentMatrix_def]
  simp

/-- Positive non-vacuity witness: `(gammaMeasure 1 1, gammaMeasure 1 2)` is normal at multi-index
`![1, 1]`. -/
theorem isNormalMultiIndex_gamma_one_two :
    IsNormalMultiIndex ![gammaMeasure 1 1, gammaMeasure 1 2] ![1, 1] := by
  let μ : Fin 2 → Measure ℝ := ![gammaMeasure 1 1, gammaMeasure 1 2]
  have hμ : ∀ j : Fin 2, HasFiniteMoments (μ j) := by
    intro j
    fin_cases j
    · exact hasFiniteMoments_gammaMeasure one_pos one_pos
    · exact hasFiniteMoments_gammaMeasure one_pos two_pos
  refine ⟨hμ, ?_⟩
  have hn : multiIndexNorm ![1, 1] = 2 := by simp
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.reindex (finCongr hn) (finCongr hn) (mopMomentMatrix μ ![1, 1])
  have hM_det : M.det = (mopMomentMatrix μ ![1, 1]).det :=
    Matrix.det_reindex_self _ (mopMomentMatrix μ ![1, 1])
  have h00 : M 0 0 = 1 := by
    rw [show M 0 0 = ∫ x : ℝ, x ^ 0 ∂(gammaMeasure 1 1) from
      mopMomentMatrix_gamma_one_two_entry 0 0 hn,
      integral_pow_gammaMeasure_one one_pos 0]
    norm_num
  have h01 : M 0 1 = 1 := by
    rw [show M 0 1 = ∫ x : ℝ, x ^ 1 ∂(gammaMeasure 1 1) from
      mopMomentMatrix_gamma_one_two_entry 0 1 hn,
      integral_pow_gammaMeasure_one one_pos 1]
    norm_num
  have h10 : M 1 0 = 1 := by
    rw [show M 1 0 = ∫ x : ℝ, x ^ 0 ∂(gammaMeasure 1 2) from
      mopMomentMatrix_gamma_one_two_entry 1 0 hn,
      integral_pow_gammaMeasure_one two_pos 0]
    norm_num
  have h11 : M 1 1 = 1 / 2 := by
    rw [show M 1 1 = ∫ x : ℝ, x ^ 1 ∂(gammaMeasure 1 2) from
      mopMomentMatrix_gamma_one_two_entry 1 1 hn,
      integral_pow_gammaMeasure_one two_pos 1]
    norm_num
  rw [← hM_det, Matrix.det_fin_two, h00, h01, h10, h11]
  norm_num

/-- Explicit Type II multiple orthogonal polynomial for `(gammaMeasure 1 1, gammaMeasure 1 2)` at
multi-index `![1, 1]`: `P_{1,1}(X) = X^2 - 3X + 1`. -/
theorem typeIIMOP_gamma_one_two :
    typeIIMOP ![gammaMeasure 1 1, gammaMeasure 1 2] ![1, 1] = X ^ 2 - C 3 * X + 1 := by
  let μ : Fin 2 → Measure ℝ := ![gammaMeasure 1 1, gammaMeasure 1 2]
  have hn := isNormalMultiIndex_gamma_one_two
  let P : ℝ[X] := X ^ 2 - C 3 * X + 1
  have hmonic : P.Monic := by
    have hdeg : (-C 3 * X + 1 : ℝ[X]).degree < (2 : WithBot ℕ) := by
      compute_degree!
    simpa [P, add_assoc, sub_eq_add_neg, neg_mul] using Polynomial.monic_X_pow_add hdeg
  have horth : IsTypeIIMOP μ ![1, 1] P := by
    rw [isTypeIIMOP_iff_of_hasFiniteMoments hn.1]
    refine ⟨Polynomial.mem_degreeLE.mpr (by
      rw [show multiIndexNorm ![1, 1] = 2 by simp]
      dsimp only [P]
      compute_degree!),
      fun j k hk ↦ ?_⟩
    have hk0 : k = 0 := by fin_cases j <;> simp at hk <;> omega
    subst hk0
    have hint_P {rate : ℝ} (hr : 0 < rate) :
        ∫ x : ℝ, P.eval x ∂(gammaMeasure 1 rate) = (2 : ℝ) / rate ^ 2 - 3 / rate + 1 := by
      have hint (m : ℕ) :=
        integrable_pow_of_hasFiniteMoments (hasFiniteMoments_gammaMeasure one_pos hr) m
      have hfun : (fun x : ℝ ↦ P.eval x) = fun x : ℝ ↦ x ^ 2 + (-3 * x ^ 1 + x ^ 0) := by
        ext x
        simp [P]
        ring
      rw [hfun, integral_add (hint 2), integral_add ((hint 1).const_mul (-3)) (hint 0),
        integral_const_mul, integral_pow_gammaMeasure_one hr 2,
        integral_pow_gammaMeasure_one hr 1, integral_pow_gammaMeasure_one hr 0]
      · simp
        ring
      · exact ((hint 1).const_mul (-3)).add (hint 0)
    fin_cases j
    · dsimp [μ]
      simpa using (show ∫ x : ℝ, P.eval x ∂(gammaMeasure 1 1) = 0 by rw [hint_P one_pos]; norm_num)
    · dsimp [μ]
      simpa using (show ∫ x : ℝ, P.eval x ∂(gammaMeasure 1 2) = 0 by rw [hint_P two_pos]; norm_num)
  exact (eq_typeIIMOP_of_isTypeIIMOP hn hmonic horth).symm

/-- Explicit normalized Type I multiple orthogonal polynomial vector for
`(gammaMeasure 1 1, gammaMeasure 1 2)` at `![1, 1]`: `(2, -2)`. -/
theorem typeIMOP_gamma_one_two :
    typeIMOP ![gammaMeasure 1 1, gammaMeasure 1 2] ![1, 1] = ![C 2, C (-2)] := by
  let μ : Fin 2 → Measure ℝ := ![gammaMeasure 1 1, gammaMeasure 1 2]
  have hn := isNormalMultiIndex_gamma_one_two
  have hpos : 1 ≤ multiIndexNorm ![1, 1] := by simp
  let A : Fin 2 → ℝ[X] := ![C 2, C (-2)]
  have hnorm : IsNormalizedTypeIMOP μ ![1, 1] A := by
    rw [isNormalizedTypeIMOP_iff_of_hasFiniteMoments hn.1 hpos,
      isTypeIMOP_iff_of_hasFiniteMoments hn.1]
    refine ⟨⟨fun j ↦ ?_, fun k hk ↦ ?_⟩, ?_⟩
    · fin_cases j <;> simp [A, Polynomial.mem_degreeLT]
    · have hk0 : k = 0 := by
        simp at hk
        omega
      subst hk0
      let _ := isProbabilityMeasure_gammaMeasure one_pos one_pos
      let _ := isProbabilityMeasure_gammaMeasure one_pos two_pos
      simp [A, Fin.sum_univ_two]
    · simp only [multiIndexNorm_fin_two, Nat.add_sub_cancel, pow_one, Fin.sum_univ_two,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, A, eval_C]
      have h1 : ∫ x : ℝ, (2 : ℝ) * x ∂(gammaMeasure 1 1) = 2 := by
        rw [integral_const_mul, TauCeti.Probability.integral_id_gammaMeasure one_pos one_pos]
        norm_num
      have h2 : ∫ x : ℝ, (-2 : ℝ) * x ∂(gammaMeasure 1 2) = -1 := by
        rw [integral_const_mul, TauCeti.Probability.integral_id_gammaMeasure one_pos two_pos]
        norm_num
      rw [h1, h2]
      norm_num
  exact (eq_typeIMOP_of_isNormalizedTypeIMOP hn hnorm).symm

/-- Negative witness: two identical measures `![ν, ν]` are never normal at `![1, 1]`, since the
`2 × 2` moment matrix has two equal rows. -/
theorem not_isNormalMultiIndex_replicate_one_one (ν : Measure ℝ) :
    ¬ IsNormalMultiIndex ![ν, ν] ![1, 1] := by
  intro ⟨_, hdet⟩
  have h2 : multiIndexNorm ![1, 1] = 2 := by simp
  let M := Matrix.reindex (finCongr h2) (finCongr h2) (mopMomentMatrix ![ν, ν] ![1, 1])
  have hM_det : M.det = (mopMomentMatrix ![ν, ν] ![1, 1]).det :=
    Matrix.det_reindex_self _ (mopMomentMatrix ![ν, ν] ![1, 1])
  have hs0 : multiIndexEquiv ![1, 1] ⟨0, ⟨0, by simp⟩⟩ = (finCongr h2).symm 0 := by
    ext
    simp [multiIndexEquiv_def, finSigmaFinEquiv_apply]
  have hs1 : multiIndexEquiv ![1, 1] ⟨1, ⟨0, by simp⟩⟩ = (finCongr h2).symm 1 := by
    ext
    simp [multiIndexEquiv_def, finSigmaFinEquiv_apply]
  have hrow (k : Fin 2) : M 0 k = M 1 k := by
    simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← hs0, ← hs1, mopMomentMatrix_def, mopMomentMatrix_def]
    simp
  have hdet0 : M.det = 0 := by
    rw [Matrix.det_fin_two, hrow 0, hrow 1]
    ring
  rw [← hM_det] at hdet
  exact hdet hdet0

/-- Negative witness: a measure tuple with `μ 0 = 0` is not normal at `![1, 0]`. -/
theorem not_isNormalMultiIndex_zero_single (ν : Measure ℝ) :
    ¬ IsNormalMultiIndex ![0, ν] ![1, 0] := by
  intro ⟨_, hdet⟩
  have h1 : multiIndexNorm ![1, 0] = 1 := by simp
  let M := Matrix.reindex (finCongr h1) (finCongr h1) (mopMomentMatrix ![0, ν] ![1, 0])
  have hM_det : M.det = (mopMomentMatrix ![0, ν] ![1, 0]).det :=
    Matrix.det_reindex_self _ (mopMomentMatrix ![0, ν] ![1, 0])
  have hs0 : multiIndexEquiv ![1, 0] ⟨0, ⟨0, by simp⟩⟩ = (finCongr h1).symm 0 := by
    ext; simp [multiIndexEquiv_def, finSigmaFinEquiv_apply]
  have h00 : M 0 0 = 0 := by
    simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← hs0, mopMomentMatrix_def]
    simp
  have hdet0 : M.det = 0 := by
    simp [Matrix.det_unique, h00]
  rw [← hM_det] at hdet
  exact hdet hdet0

/-- Negative witness: Lebesgue measure fails finite moments, hence cannot be normal at any
multi-index `n : Fin 1 → ℕ`. -/
theorem not_isNormalMultiIndex_volume (n : Fin 1 → ℕ) :
    ¬ IsNormalMultiIndex ![volume] n := fun h ↦
  not_hasFiniteMoments_volume (h.1 0)

end Polynomial
