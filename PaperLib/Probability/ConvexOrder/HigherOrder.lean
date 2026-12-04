module

public import PaperLib.Probability.ConvexOrder.IntegratedSurvival

import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Higher-Degree Convex Orders and Separation Conjectures

Higher-degree convex orders (`IsWeakNConvexOrder`, `IsNConvexOrder`, and `(n, m)-CX` order
`IsNMConvexOrder`) on `Measure ℝ`, call-power and specialization equivalences (`n = 2`), positive
and negative `[Nontrivial]` witnesses, and the open separation conjectures for general weak
`n`-convex and `(n, m)-CX` orders.

## Main declarations

* `ProbabilityTheory.IsWeakNConvexOrder`: weak `n`-convex order (`2 ≤ n`, probability measures
  with finite `(n - 1)`-th absolute moment, matching raw moments `1 ≤ k ≤ n - 2`, and pointwise
  integrated survival dominance `integratedSurvival μ n ≤ integratedSurvival ν n`).
* `ProbabilityTheory.isWeakNConvexOrder_iff_callPayoff`,
  `ProbabilityTheory.isWeakNConvexOrder_two_iff_isIncreasingConvexOrder`: call-power expectation
  equivalence and reduction at `n = 2` to `IsIncreasingConvexOrder`.
* `ProbabilityTheory.IsNConvexOrder`: `n`-convex order (`IsWeakNConvexOrder n μ ν` together with
  matching `(n - 1)`-th raw moment), and `isNConvexOrder_two_iff_convexOrder`.
* `ProbabilityTheory.IsNMConvexOrder`: `(n, m)`-convex order (`m < n`, matching raw moments
  `1 ≤ k ≤ m`, and `integratedSurvival μ n ≤ integratedSurvival ν n`).
* `ProbabilityTheory.WeakNConvexSeparationConjectureAt`,
  `ProbabilityTheory.WeakNConvexSeparationConjecture`,
  `ProbabilityTheory.NMConvexChainSeparationConjectureAt`,
  `ProbabilityTheory.NMConvexChainSeparationConjecture`,
  `ProbabilityTheory.NMConvexBinarySeparationConjectureAt`,
  `ProbabilityTheory.NMConvexBinarySeparationConjecture`: canonical open separation conjectures,
  unconditional reverse implications, and (under standard Lean axioms) conditional implications.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Higher-degree convex orders (`IsWeakNConvexOrder`, `IsNConvexOrder`, `IsNMConvexOrder`) -/

section DefinitionsAndBasic

/-- Two Borel measures `μ` and `ν` on `ℝ` stand in the **weak `n`-convex order** (`2 ≤ n`) if
both are probability measures integrating `y ↦ |y| ^ (n - 1)`, their raw moments of orders
`1 ≤ k ≤ n - 2` coincide, and `integratedSurvival μ n x ≤ integratedSurvival ν n x` for every
`x : ℝ`. -/
def IsWeakNConvexOrder (n : ℕ) (μ ν : Measure ℝ) : Prop :=
  2 ≤ n ∧ IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ ∧ Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ν ∧
    (∀ k ∈ Finset.Icc 1 (n - 2), ∫ y, y ^ k ∂μ = ∫ y, y ^ k ∂ν) ∧
    ∀ x : ℝ, integratedSurvival μ n x ≤ integratedSurvival ν n x

/-- Definitional unfolding of `ProbabilityTheory.IsWeakNConvexOrder`. -/
lemma isWeakNConvexOrder_def (n : ℕ) (μ ν : Measure ℝ) :
    IsWeakNConvexOrder n μ ν =
      (2 ≤ n ∧ IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ ∧ Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ν ∧
        (∀ k ∈ Finset.Icc 1 (n - 2), ∫ y, y ^ k ∂μ = ∫ y, y ^ k ∂ν) ∧
        ∀ x : ℝ, integratedSurvival μ n x ≤ integratedSurvival ν n x) := by rfl

/-- Characterization of `ProbabilityTheory.IsWeakNConvexOrder` as a conjunction. -/
@[simp, grind =]
lemma isWeakNConvexOrder_iff {n : ℕ} {μ ν : Measure ℝ} :
    IsWeakNConvexOrder n μ ν ↔
      2 ≤ n ∧ IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ ∧ Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ν ∧
        (∀ k ∈ Finset.Icc 1 (n - 2), ∫ y, y ^ k ∂μ = ∫ y, y ^ k ∂ν) ∧
        ∀ x : ℝ, integratedSurvival μ n x ≤ integratedSurvival ν n x := by rfl

/-- Degree bound `2 ≤ n` from `IsWeakNConvexOrder n μ ν`. -/
lemma IsWeakNConvexOrder.two_le {n : ℕ} {μ ν : Measure ℝ} (h : IsWeakNConvexOrder n μ ν) :
    2 ≤ n := h.1

/-- Left marginal probability-measure instance from `IsWeakNConvexOrder n μ ν`. -/
lemma IsWeakNConvexOrder.isProbabilityMeasure_left {n : ℕ} {μ ν : Measure ℝ}
    (h : IsWeakNConvexOrder n μ ν) : IsProbabilityMeasure μ := h.2.1

/-- Right marginal probability-measure instance from `IsWeakNConvexOrder n μ ν`. -/
lemma IsWeakNConvexOrder.isProbabilityMeasure_right {n : ℕ} {μ ν : Measure ℝ}
    (h : IsWeakNConvexOrder n μ ν) : IsProbabilityMeasure ν := h.2.2.1

/-- Finite `(n - 1)`-th absolute moment of `μ` from `IsWeakNConvexOrder n μ ν`. -/
lemma IsWeakNConvexOrder.integrable_abs_pow_left {n : ℕ} {μ ν : Measure ℝ}
    (h : IsWeakNConvexOrder n μ ν) : Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ := h.2.2.2.1

/-- Finite `(n - 1)`-th absolute moment of `ν` from `IsWeakNConvexOrder n μ ν`. -/
lemma IsWeakNConvexOrder.integrable_abs_pow_right {n : ℕ} {μ ν : Measure ℝ}
    (h : IsWeakNConvexOrder n μ ν) : Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ν := h.2.2.2.2.1

/-- Equality of raw moments of order `k` (`1 ≤ k ≤ n - 2`) under `IsWeakNConvexOrder n μ ν`. -/
lemma IsWeakNConvexOrder.integral_pow_eq {n : ℕ} {μ ν : Measure ℝ} (h : IsWeakNConvexOrder n μ ν)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2) : ∫ y, y ^ k ∂μ = ∫ y, y ^ k ∂ν :=
  h.2.2.2.2.2.1 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)

/-- Pointwise `n`-th integrated survival dominance under `IsWeakNConvexOrder n μ ν`. -/
lemma IsWeakNConvexOrder.integratedSurvival_le {n : ℕ} {μ ν : Measure ℝ}
    (h : IsWeakNConvexOrder n μ ν) (x : ℝ) :
    integratedSurvival μ n x ≤ integratedSurvival ν n x :=
  h.2.2.2.2.2.2 x

/-- Call-power equivalence for `IsWeakNConvexOrder`: `IsWeakNConvexOrder n μ ν` holds iff `2 ≤ n`,
both `μ` and `ν` are probability measures integrating `y ↦ |y| ^ (n - 1)`, their raw moments of
orders `1 ≤ k ≤ n - 2` coincide, and `∫ y, (callPayoff x y) ^ (n - 1) ∂μ ≤
∫ y, (callPayoff x y) ^ (n - 1) ∂ν` for every `x : ℝ`. -/
theorem isWeakNConvexOrder_iff_callPayoff {n : ℕ} {μ ν : Measure ℝ} :
    IsWeakNConvexOrder n μ ν ↔
      2 ≤ n ∧ IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ ∧ Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ν ∧
        (∀ k ∈ Finset.Icc 1 (n - 2), ∫ y, y ^ k ∂μ = ∫ y, y ^ k ∂ν) ∧
        ∀ x : ℝ, ∫ y, (callPayoff x y) ^ (n - 1) ∂μ ≤ ∫ y, (callPayoff x y) ^ (n - 1) ∂ν := by
  rw [isWeakNConvexOrder_iff]
  refine ⟨fun ⟨hn, hμp, hνp, hμ, hν, hmom, hF⟩ ↦ ⟨hn, hμp, hνp, hμ, hν, hmom, fun x ↦ ?_⟩,
    fun ⟨hn, hμp, hνp, hμ, hν, hmom, hC⟩ ↦ ⟨hn, hμp, hνp, hμ, hν, hmom, fun x ↦ ?_⟩⟩
  · have hF' := hF x
    rw [integratedSurvival_eq_integral_callPayoff_pow hn hμ x,
      integratedSurvival_eq_integral_callPayoff_pow hn hν x] at hF'
    have hpos : (0 : ℝ) < ((n - 1).factorial : ℝ)⁻¹ := by positivity
    exact (mul_le_mul_iff_right₀ hpos).mp hF'
  · rw [integratedSurvival_eq_integral_callPayoff_pow hn hμ x,
      integratedSurvival_eq_integral_callPayoff_pow hn hν x]
    exact mul_le_mul_of_nonneg_left (hC x) (by positivity)

/-- Reflexivity of `ProbabilityTheory.IsWeakNConvexOrder`. -/
lemma IsWeakNConvexOrder.refl {n : ℕ} (hn : 2 ≤ n) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ) : IsWeakNConvexOrder n μ μ :=
  ⟨hn, inferInstance, inferInstance, hμ, hμ, fun _ _ ↦ rfl, fun _ ↦ le_rfl⟩

/-- Transitivity of `ProbabilityTheory.IsWeakNConvexOrder`. -/
theorem IsWeakNConvexOrder.trans {n : ℕ} {μ ν η : Measure ℝ}
    (h₁ : IsWeakNConvexOrder n μ ν) (h₂ : IsWeakNConvexOrder n ν η) :
    IsWeakNConvexOrder n μ η :=
  ⟨h₁.two_le, h₁.isProbabilityMeasure_left, h₂.isProbabilityMeasure_right,
    h₁.integrable_abs_pow_left, h₂.integrable_abs_pow_right,
    fun k hk ↦ (h₁.2.2.2.2.2.1 k hk).trans (h₂.2.2.2.2.2.1 k hk),
    fun x ↦ (h₁.integratedSurvival_le x).trans (h₂.integratedSurvival_le x)⟩

/-- At `n = 2`, `IsWeakNConvexOrder 2 μ ν` is equivalent to `IsIncreasingConvexOrder μ ν`. -/
theorem isWeakNConvexOrder_two_iff_isIncreasingConvexOrder {μ ν : Measure ℝ} :
    IsWeakNConvexOrder 2 μ ν ↔ IsIncreasingConvexOrder μ ν := by
  constructor
  · intro h
    have hμp : IsProbabilityMeasure μ := h.isProbabilityMeasure_left
    have hνp : IsProbabilityMeasure ν := h.isProbabilityMeasure_right
    have hμid : Integrable id μ :=
      integrable_id_of_integrable_abs_pow le_rfl h.integrable_abs_pow_left
    have hνid : Integrable id ν :=
      integrable_id_of_integrable_abs_pow le_rfl h.integrable_abs_pow_right
    refine ((tfae_isIncreasingConvexOrder_real hμid hνid).out 3 1).mp fun x ↦ ?_
    have hle := h.integratedSurvival_le x
    rwa [integratedSurvival_two_eq_callPriceMeasure hμid x,
      integratedSurvival_two_eq_callPriceMeasure hνid x] at hle
  · intro h
    have hμp : IsProbabilityMeasure μ := h.hasFiniteFirstMoment_left.isProbabilityMeasure
    have hνp : IsProbabilityMeasure ν := h.hasFiniteFirstMoment_right.isProbabilityMeasure
    have hμid : Integrable id μ := h.hasFiniteFirstMoment_left.integrable_id
    have hνid : Integrable id ν := h.hasFiniteFirstMoment_right.integrable_id
    have hcall := ((tfae_isIncreasingConvexOrder_real hμid hνid).out 1 3).mp h
    refine ⟨le_rfl, hμp, hνp, by simpa using hμid.norm, by simpa using hνid.norm,
      fun k hk ↦ by simp at hk, fun x ↦ ?_⟩
    rw [integratedSurvival_two_eq_callPriceMeasure hμid x,
      integratedSurvival_two_eq_callPriceMeasure hνid x]
    exact hcall x

/-- Two Borel measures `μ` and `ν` on `ℝ` stand in the **`n`-convex order** (`2 ≤ n`) if
`IsWeakNConvexOrder n μ ν` holds and their `(n - 1)`-th raw moments coincide. -/
def IsNConvexOrder (n : ℕ) (μ ν : Measure ℝ) : Prop :=
  IsWeakNConvexOrder n μ ν ∧ ∫ y, y ^ (n - 1) ∂μ = ∫ y, y ^ (n - 1) ∂ν

/-- Definitional unfolding of `ProbabilityTheory.IsNConvexOrder`. -/
lemma isNConvexOrder_def (n : ℕ) (μ ν : Measure ℝ) :
    IsNConvexOrder n μ ν =
      (IsWeakNConvexOrder n μ ν ∧ ∫ y, y ^ (n - 1) ∂μ = ∫ y, y ^ (n - 1) ∂ν) := by rfl

/-- Characterization of `ProbabilityTheory.IsNConvexOrder` via `IsWeakNConvexOrder` and equal
`(n - 1)`-th raw moments. -/
@[simp, grind =]
lemma isNConvexOrder_iff {n : ℕ} {μ ν : Measure ℝ} :
    IsNConvexOrder n μ ν ↔
      IsWeakNConvexOrder n μ ν ∧ ∫ y, y ^ (n - 1) ∂μ = ∫ y, y ^ (n - 1) ∂ν := by rfl

/-- `IsNConvexOrder n μ ν` implies `IsWeakNConvexOrder n μ ν`. -/
lemma IsNConvexOrder.isWeakNConvexOrder {n : ℕ} {μ ν : Measure ℝ} (h : IsNConvexOrder n μ ν) :
    IsWeakNConvexOrder n μ ν := h.1

/-- Equality of `(n - 1)`-th raw moments from `IsNConvexOrder n μ ν`. -/
lemma IsNConvexOrder.integral_pow_pred_eq {n : ℕ} {μ ν : Measure ℝ} (h : IsNConvexOrder n μ ν) :
    ∫ y, y ^ (n - 1) ∂μ = ∫ y, y ^ (n - 1) ∂ν := h.2

/-- Degree bound `2 ≤ n` from `IsNConvexOrder n μ ν`. -/
lemma IsNConvexOrder.two_le {n : ℕ} {μ ν : Measure ℝ} (h : IsNConvexOrder n μ ν) : 2 ≤ n :=
  h.isWeakNConvexOrder.two_le

/-- Left marginal probability-measure instance from `IsNConvexOrder n μ ν`. -/
lemma IsNConvexOrder.isProbabilityMeasure_left {n : ℕ} {μ ν : Measure ℝ}
    (h : IsNConvexOrder n μ ν) : IsProbabilityMeasure μ :=
  h.isWeakNConvexOrder.isProbabilityMeasure_left

/-- Right marginal probability-measure instance from `IsNConvexOrder n μ ν`. -/
lemma IsNConvexOrder.isProbabilityMeasure_right {n : ℕ} {μ ν : Measure ℝ}
    (h : IsNConvexOrder n μ ν) : IsProbabilityMeasure ν :=
  h.isWeakNConvexOrder.isProbabilityMeasure_right

/-- Finite `(n - 1)`-th absolute moment of `μ` from `IsNConvexOrder n μ ν`. -/
lemma IsNConvexOrder.integrable_abs_pow_left {n : ℕ} {μ ν : Measure ℝ}
    (h : IsNConvexOrder n μ ν) : Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ :=
  h.isWeakNConvexOrder.integrable_abs_pow_left

/-- Finite `(n - 1)`-th absolute moment of `ν` from `IsNConvexOrder n μ ν`. -/
lemma IsNConvexOrder.integrable_abs_pow_right {n : ℕ} {μ ν : Measure ℝ}
    (h : IsNConvexOrder n μ ν) : Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ν :=
  h.isWeakNConvexOrder.integrable_abs_pow_right

/-- Equality of raw moments of order `k` (`1 ≤ k ≤ n - 1`) under `IsNConvexOrder n μ ν`. -/
lemma IsNConvexOrder.integral_pow_eq {n : ℕ} {μ ν : Measure ℝ} (h : IsNConvexOrder n μ ν)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) : ∫ y, y ^ k ∂μ = ∫ y, y ^ k ∂ν := by
  have hn := h.two_le
  rcases eq_or_lt_of_le hk2 with rfl | hlt
  · exact h.integral_pow_pred_eq
  · exact h.isWeakNConvexOrder.integral_pow_eq hk1 (by omega)

/-- Reflexivity of `ProbabilityTheory.IsNConvexOrder`. -/
lemma IsNConvexOrder.refl {n : ℕ} (hn : 2 ≤ n) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ) : IsNConvexOrder n μ μ :=
  ⟨IsWeakNConvexOrder.refl hn hμ, rfl⟩

/-- Transitivity of `ProbabilityTheory.IsNConvexOrder`. -/
theorem IsNConvexOrder.trans {n : ℕ} {μ ν η : Measure ℝ}
    (h₁ : IsNConvexOrder n μ ν) (h₂ : IsNConvexOrder n ν η) : IsNConvexOrder n μ η :=
  ⟨h₁.isWeakNConvexOrder.trans h₂.isWeakNConvexOrder,
    h₁.integral_pow_pred_eq.trans h₂.integral_pow_pred_eq⟩

/-- Under `IsWeakNConvexOrder n μ ν`, the `(n - 1)`-th raw moment is monotone:
`∫ y, y ^ (n - 1) ∂μ ≤ ∫ y, y ^ (n - 1) ∂ν`. -/
theorem IsWeakNConvexOrder.integral_pow_pred_le {n : ℕ} {μ ν : Measure ℝ}
    (h : IsWeakNConvexOrder n μ ν) :
    ∫ y, y ^ (n - 1) ∂μ ≤ ∫ y, y ^ (n - 1) ∂ν := by
  have hμp := h.isProbabilityMeasure_left
  have hνp := h.isProbabilityMeasure_right
  have hn := h.two_le
  rcases eq_or_lt_of_le hn with rfl | hn3
  · simpa using (isWeakNConvexOrder_two_iff_isIncreasingConvexOrder.mp h).integral_id_le
  · have hlim_μ := tendsto_integratedSurvival_sub_asymptote_atBot (μ := μ) (n := n + 1)
      (by omega) h.integrable_abs_pow_left
    have hlim_ν := tendsto_integratedSurvival_sub_asymptote_atBot (μ := ν) (n := n + 1)
      (by omega) h.integrable_abs_pow_right
    have hdiff_lim := hlim_ν.sub hlim_μ
    rw [sub_zero] at hdiff_lim
    have hpoly : ∀ x : ℝ, ∫ y, (y - x) ^ (n - 1) ∂ν - ∫ y, (y - x) ^ (n - 1) ∂μ =
        ∫ y, y ^ (n - 1) ∂ν - ∫ y, y ^ (n - 1) ∂μ := by
      intro x
      have hexp : ∀ (ξ : Measure ℝ) [IsProbabilityMeasure ξ],
          Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ξ →
          ∫ y, (y - x) ^ (n - 1) ∂ξ =
            (∑ k ∈ Finset.range (n - 1),
              ((-x) ^ (n - 1 - k) * ((n - 1).choose k : ℝ)) * ∫ y, y ^ k ∂ξ) +
              ∫ y, y ^ (n - 1) ∂ξ := by
        intro ξ _ hξ
        rw [show (fun y : ℝ ↦ (y - x) ^ (n - 1)) = fun y ↦
            ∑ k ∈ Finset.range (n - 1 + 1),
              ((-x) ^ (n - 1 - k) * ((n - 1).choose k : ℝ)) * y ^ k by
          ext y; rw [sub_eq_add_neg, add_pow]; exact Finset.sum_congr rfl fun k _ ↦ by ring,
          integral_finsetSum _ fun k hk ↦ (integrable_pow_of_integrable_abs_pow
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hξ).const_mul _,
          Finset.sum_range_succ]
        simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one,
          integral_const_mul, one_mul]
      rw [hexp ν h.integrable_abs_pow_right, hexp μ h.integrable_abs_pow_left]
      have hsum_eq : (∑ k ∈ Finset.range (n - 1),
            ((-x) ^ (n - 1 - k) * ((n - 1).choose k : ℝ)) * ∫ y, y ^ k ∂ν) =
          ∑ k ∈ Finset.range (n - 1),
            ((-x) ^ (n - 1 - k) * ((n - 1).choose k : ℝ)) * ∫ y, y ^ k ∂μ := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rcases eq_or_ne k 0 with rfl | hk0
        · simp
        · rw [h.integral_pow_eq (Nat.pos_of_ne_zero hk0)
            (by have := Finset.mem_range.mp hk; omega)]
      rw [hsum_eq]; ring
    have htend : Tendsto (fun x : ℝ ↦ (integratedSurvival ν n x - integratedSurvival μ n x) -
        ((n - 1).factorial : ℝ)⁻¹ * (∫ y, y ^ (n - 1) ∂ν - ∫ y, y ^ (n - 1) ∂μ))
        atBot (𝓝 0) := by
      refine hdiff_lim.congr fun x ↦ ?_
      have hp := hpoly x
      have hn1 : n + 1 - 1 = n := rfl
      have hn2 : n + 1 - 2 = n - 1 := rfl
      rw [hn1, hn2]
      linarith [mul_sub (((n - 1).factorial : ℝ)⁻¹)
        (∫ y, (y - x) ^ (n - 1) ∂ν) (∫ y, (y - x) ^ (n - 1) ∂μ),
        congrArg (((n - 1).factorial : ℝ)⁻¹ * ·) hp]
    have hge : 0 ≤ ((n - 1).factorial : ℝ)⁻¹ * (∫ y, y ^ (n - 1) ∂ν - ∫ y, y ^ (n - 1) ∂μ) := by
      have htend2 := (tendsto_const_nhds (x := ((n - 1).factorial : ℝ)⁻¹ *
        (∫ y, y ^ (n - 1) ∂ν - ∫ y, y ^ (n - 1) ∂μ))).add htend
      rw [add_zero] at htend2
      have htend3 : Tendsto (fun x : ℝ ↦ integratedSurvival ν n x - integratedSurvival μ n x)
          atBot (𝓝 (((n - 1).factorial : ℝ)⁻¹ *
            (∫ y, y ^ (n - 1) ∂ν - ∫ y, y ^ (n - 1) ∂μ))) :=
        htend2.congr fun x ↦ by ring
      refine ge_of_tendsto htend3 (Eventually.of_forall fun x ↦ ?_)
      linarith [h.integratedSurvival_le x]
    have hpos : (0 : ℝ) < ((n - 1).factorial : ℝ)⁻¹ := by positivity
    linarith [(mul_nonneg_iff_of_pos_left hpos).mp hge]

/-- At `n = 2`, `IsNConvexOrder 2 μ ν` is equivalent to `ConvexOrder μ ν`. -/
theorem isNConvexOrder_two_iff_convexOrder {μ ν : Measure ℝ} :
    IsNConvexOrder 2 μ ν ↔ ConvexOrder μ ν := by
  rw [isNConvexOrder_iff, isWeakNConvexOrder_two_iff_isIncreasingConvexOrder,
    ← isIncreasingConvexOrder_and_integral_eq_iff_convexOrder]
  simp

/-- Two Borel measures `μ` and `ν` on `ℝ` stand in the **`(n, m)`-convex order**
(`IsNMConvexOrder n m μ ν`) for `m < n` if both are probability measures integrating
`y ↦ |y| ^ (n - 1)`, their raw moments of orders `1 ≤ k ≤ m` coincide, and
`integratedSurvival μ n x ≤ integratedSurvival ν n x` for every `x : ℝ`. -/
def IsNMConvexOrder (n m : ℕ) (μ ν : Measure ℝ) : Prop :=
  m < n ∧ IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ ∧ Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ν ∧
    (∀ k ∈ Finset.Icc 1 m, ∫ y, y ^ k ∂μ = ∫ y, y ^ k ∂ν) ∧
    ∀ x : ℝ, integratedSurvival μ n x ≤ integratedSurvival ν n x

/-- Definitional unfolding of `ProbabilityTheory.IsNMConvexOrder`. -/
lemma isNMConvexOrder_def (n m : ℕ) (μ ν : Measure ℝ) :
    IsNMConvexOrder n m μ ν =
      (m < n ∧ IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ ∧ Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ν ∧
        (∀ k ∈ Finset.Icc 1 m, ∫ y, y ^ k ∂μ = ∫ y, y ^ k ∂ν) ∧
        ∀ x : ℝ, integratedSurvival μ n x ≤ integratedSurvival ν n x) := by rfl

/-- Characterization of `ProbabilityTheory.IsNMConvexOrder` as a conjunction. -/
@[simp, grind =]
lemma isNMConvexOrder_iff {n m : ℕ} {μ ν : Measure ℝ} :
    IsNMConvexOrder n m μ ν ↔
      m < n ∧ IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ ∧ Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ν ∧
        (∀ k ∈ Finset.Icc 1 m, ∫ y, y ^ k ∂μ = ∫ y, y ^ k ∂ν) ∧
        ∀ x : ℝ, integratedSurvival μ n x ≤ integratedSurvival ν n x := by rfl

/-- Parameter inequality `m < n` from `IsNMConvexOrder n m μ ν`. -/
lemma IsNMConvexOrder.lt {n m : ℕ} {μ ν : Measure ℝ} (h : IsNMConvexOrder n m μ ν) : m < n :=
  h.1

/-- Left marginal probability-measure instance from `IsNMConvexOrder n m μ ν`. -/
lemma IsNMConvexOrder.isProbabilityMeasure_left {n m : ℕ} {μ ν : Measure ℝ}
    (h : IsNMConvexOrder n m μ ν) : IsProbabilityMeasure μ := h.2.1

/-- Right marginal probability-measure instance from `IsNMConvexOrder n m μ ν`. -/
lemma IsNMConvexOrder.isProbabilityMeasure_right {n m : ℕ} {μ ν : Measure ℝ}
    (h : IsNMConvexOrder n m μ ν) : IsProbabilityMeasure ν := h.2.2.1

/-- Finite `(n - 1)`-th absolute moment of `μ` from `IsNMConvexOrder n m μ ν`. -/
lemma IsNMConvexOrder.integrable_abs_pow_left {n m : ℕ} {μ ν : Measure ℝ}
    (h : IsNMConvexOrder n m μ ν) : Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ := h.2.2.2.1

/-- Finite `(n - 1)`-th absolute moment of `ν` from `IsNMConvexOrder n m μ ν`. -/
lemma IsNMConvexOrder.integrable_abs_pow_right {n m : ℕ} {μ ν : Measure ℝ}
    (h : IsNMConvexOrder n m μ ν) : Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ν := h.2.2.2.2.1

/-- Equality of raw moments of order `k` (`1 ≤ k ≤ m`) under `IsNMConvexOrder n m μ ν`. -/
lemma IsNMConvexOrder.integral_pow_eq {n m : ℕ} {μ ν : Measure ℝ} (h : IsNMConvexOrder n m μ ν)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ m) : ∫ y, y ^ k ∂μ = ∫ y, y ^ k ∂ν :=
  h.2.2.2.2.2.1 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)

/-- Pointwise `n`-th integrated survival dominance under `IsNMConvexOrder n m μ ν`. -/
lemma IsNMConvexOrder.integratedSurvival_le {n m : ℕ} {μ ν : Measure ℝ}
    (h : IsNMConvexOrder n m μ ν) (x : ℝ) :
    integratedSurvival μ n x ≤ integratedSurvival ν n x := h.2.2.2.2.2.2 x

/-- Reflexivity of `ProbabilityTheory.IsNMConvexOrder`. -/
lemma IsNMConvexOrder.refl {n m : ℕ} (hmn : m < n) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ) : IsNMConvexOrder n m μ μ :=
  ⟨hmn, inferInstance, inferInstance, hμ, hμ, fun _ _ ↦ rfl, fun _ ↦ le_rfl⟩

/-- Transitivity of `ProbabilityTheory.IsNMConvexOrder`. -/
theorem IsNMConvexOrder.trans {n m : ℕ} {μ ν η : Measure ℝ}
    (h₁ : IsNMConvexOrder n m μ ν) (h₂ : IsNMConvexOrder n m ν η) :
    IsNMConvexOrder n m μ η :=
  ⟨h₁.lt, h₁.isProbabilityMeasure_left, h₂.isProbabilityMeasure_right,
    h₁.integrable_abs_pow_left, h₂.integrable_abs_pow_right,
    fun _ hk ↦ (h₁.2.2.2.2.2.1 _ hk).trans (h₂.2.2.2.2.2.1 _ hk),
    fun x ↦ (h₁.integratedSurvival_le x).trans (h₂.integratedSurvival_le x)⟩

/-- Monotonicity of `IsNMConvexOrder` when relaxing the number of matched moments `m' ≤ m`. -/
theorem IsNMConvexOrder.mono_moments {n m m' : ℕ} {μ ν : Measure ℝ} (hm : m' ≤ m)
    (h : IsNMConvexOrder n m μ ν) : IsNMConvexOrder n m' μ ν :=
  ⟨hm.trans_lt h.lt, h.isProbabilityMeasure_left, h.isProbabilityMeasure_right,
    h.integrable_abs_pow_left, h.integrable_abs_pow_right,
    fun _ hk ↦ h.integral_pow_eq (Finset.mem_Icc.mp hk).1 ((Finset.mem_Icc.mp hk).2.trans hm),
    h.integratedSurvival_le⟩

/-- Upward degree transfer for `IsNMConvexOrder`: if `1 ≤ n` and `IsNMConvexOrder n m μ ν` holds
between laws with finite `n`-th absolute moments, then `IsNMConvexOrder (n + 1) m μ ν` holds. -/
theorem IsNMConvexOrder.succ_degree {n m : ℕ} {μ ν : Measure ℝ} (hn : 1 ≤ n)
    (h : IsNMConvexOrder n m μ ν) (hμ : Integrable (fun y : ℝ ↦ |y| ^ n) μ)
    (hν : Integrable (fun y : ℝ ↦ |y| ^ n) ν) : IsNMConvexOrder (n + 1) m μ ν := by
  have := h.isProbabilityMeasure_left
  have := h.isProbabilityMeasure_right
  refine ⟨Nat.lt_succ_of_lt h.lt, inferInstance, inferInstance, hμ, hν, h.2.2.2.2.2.1, fun x ↦ ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = d + 1 := Nat.exists_eq_add_of_le' hn
  rw [integratedSurvival_add_two μ d x, integratedSurvival_add_two ν d x]
  exact integral_mono (integrableOn_integratedSurvival_Ioi (by omega) hμ x)
    (integrableOn_integratedSurvival_Ioi (by omega) hν x) h.integratedSurvival_le

/-- For `2 ≤ n`, `IsNMConvexOrder n (n - 2) μ ν` coincides with `IsWeakNConvexOrder n μ ν`. -/
theorem isNMConvexOrder_pred_two_iff_isWeakNConvexOrder {n : ℕ} (hn : 2 ≤ n) {μ ν : Measure ℝ} :
    IsNMConvexOrder n (n - 2) μ ν ↔ IsWeakNConvexOrder n μ ν := by
  rw [isNMConvexOrder_iff, isWeakNConvexOrder_iff]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨hn, h⟩, fun ⟨_, h⟩ ↦ ⟨by omega, h⟩⟩

/-- For `2 ≤ n`, `IsNMConvexOrder n (n - 1) μ ν` coincides with `IsNConvexOrder n μ ν`. -/
theorem isNMConvexOrder_pred_one_iff_isNConvexOrder {n : ℕ} (hn : 2 ≤ n) {μ ν : Measure ℝ} :
    IsNMConvexOrder n (n - 1) μ ν ↔ IsNConvexOrder n μ ν := by
  rw [isNMConvexOrder_iff, isNConvexOrder_iff, isWeakNConvexOrder_iff]
  refine ⟨fun ⟨_, hμp, hνp, hμ, hν, hmom, hF⟩ ↦ ?_,
    fun ⟨⟨_, hμp, hνp, hμ, hν, hmom, hF⟩, hn1⟩ ↦ ?_⟩
  · refine ⟨⟨hn, hμp, hνp, hμ, hν, fun k hk ↦ hmom k ?_, hF⟩,
      hmom (n - 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)⟩
    simp only [Finset.mem_Icc] at hk ⊢; exact ⟨hk.1, by omega⟩
  · refine ⟨by omega, hμp, hνp, hμ, hν, fun k hk ↦ ?_, hF⟩
    simp only [Finset.mem_Icc] at hk
    rcases eq_or_lt_of_le hk.2 with rfl | hlt
    · exact hn1
    · exact hmom k (Finset.mem_Icc.mpr ⟨hk.1, by omega⟩)

end DefinitionsAndBasic

/-! ### Non-vacuity and separation witnesses -/

section NonVacuityWitnesses

private lemma dirac_zero_ne_rademacherMeasure :
    Measure.dirac (0 : ℝ) ≠ TauCeti.Probability.rademacherMeasure := by
  intro heq
  have h0 : (Measure.dirac (0 : ℝ)) {(0 : ℝ)} =
      TauCeti.Probability.rademacherMeasure {(0 : ℝ)} := congrArg (fun m ↦ m {(0 : ℝ)}) heq
  rw [Measure.dirac_apply' 0 (measurableSet_singleton (0 : ℝ)),
    TauCeti.Probability.rademacherMeasure_eq] at h0
  simp [Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ))] at h0

private lemma isNConvexOrder_two_dirac_zero_rademacher :
    IsNConvexOrder 2 (Measure.dirac (0 : ℝ)) TauCeti.Probability.rademacherMeasure := by
  rw [isNConvexOrder_two_iff_convexOrder]
  refine convexOrder_dirac_of_integral_id_eq
    (hasFiniteFirstMoment_iff.mpr
      ⟨inferInstance, TauCeti.Probability.integrable_rademacherMeasure id⟩) ?_
  simp [TauCeti.Probability.integral_rademacherMeasure]

private lemma isWeakNConvexOrder_three_dirac_zero_rademacher :
    IsWeakNConvexOrder 3 (Measure.dirac (0 : ℝ)) TauCeti.Probability.rademacherMeasure := by
  have hμ_int : Integrable (fun y : ℝ ↦ |y| ^ (3 - 1)) (Measure.dirac (0 : ℝ)) :=
    integrable_dirac (by simp)
  have hν_int : Integrable (fun y : ℝ ↦ |y| ^ (3 - 1)) TauCeti.Probability.rademacherMeasure :=
    TauCeti.Probability.integrable_rademacherMeasure _
  refine (isWeakNConvexOrder_iff_callPayoff).mpr ⟨by omega, inferInstance, inferInstance,
    hμ_int, hν_int, fun k hk ↦ ?_, fun x ↦ ?_⟩
  · have hk1 : k = 1 := by have := Finset.mem_Icc.mp hk; omega
    subst hk1
    simp [integral_dirac, TauCeti.Probability.integral_rademacherMeasure]
  · have hcx := isNConvexOrder_two_iff_convexOrder.mp isNConvexOrder_two_dirac_zero_rademacher
    have hconv : ConvexOn ℝ Set.univ (fun y : ℝ ↦ (callPayoff x y) ^ (3 - 1)) :=
      (convexOn_callPayoff_right x).pow (fun _ _ ↦ callPayoff_nonneg _ _) 2
    exact hcx.integral_le hconv ((continuous_pow 2).comp
      (lipschitzWith_one_callPayoff_right x).continuous) (integrable_dirac (by simp))
      (TauCeti.Probability.integrable_rademacherMeasure _)

/-- Strict non-vacuity witness for `ProbabilityTheory.IsWeakNConvexOrder`:
`Measure.dirac 0 ≠ TauCeti.Probability.rademacherMeasure` and `IsWeakNConvexOrder 3` holds
between them. -/
theorem exists_ne_isWeakNConvexOrder :
    ∃ (n : ℕ) (μ ν : Measure ℝ), 3 ≤ n ∧ μ ≠ ν ∧ IsWeakNConvexOrder n μ ν :=
  ⟨3, Measure.dirac 0, TauCeti.Probability.rademacherMeasure, le_rfl,
    dirac_zero_ne_rademacherMeasure, isWeakNConvexOrder_three_dirac_zero_rademacher⟩

/-- Non-tautology witness for `ProbabilityTheory.IsWeakNConvexOrder`: `Measure.dirac 1` and
`Measure.dirac 0` are not in `IsWeakNConvexOrder n` for any `n`. -/
theorem exists_not_isWeakNConvexOrder (n : ℕ) :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      ¬ IsWeakNConvexOrder n μ ν := by
  refine ⟨Measure.dirac 1, Measure.dirac 0, inferInstance, inferInstance, fun h ↦ ?_⟩
  have hn := h.two_le
  rcases eq_or_lt_of_le hn with rfl | hgt
  · have hle := h.integral_pow_pred_le
    simp only [integral_dirac] at hle
    norm_num at hle
  · have heq := h.integral_pow_eq (k := 1) le_rfl (by omega)
    simp only [integral_dirac, pow_one] at heq
    exact one_ne_zero heq

/-- Strict non-vacuity witness for `ProbabilityTheory.IsNConvexOrder`: `Measure.dirac 0` and
`TauCeti.Probability.rademacherMeasure` are distinct probability measures in `IsNConvexOrder 2`. -/
theorem exists_ne_isNConvexOrder :
    ∃ μ ν : Measure ℝ, μ ≠ ν ∧ IsNConvexOrder 2 μ ν :=
  ⟨Measure.dirac 0, TauCeti.Probability.rademacherMeasure, dirac_zero_ne_rademacherMeasure,
    isNConvexOrder_two_dirac_zero_rademacher⟩

/-- Non-tautology witness separating `IsWeakNConvexOrder 3` from `IsNConvexOrder 3`:
`Measure.dirac 0` and `TauCeti.Probability.rademacherMeasure` satisfy `IsWeakNConvexOrder 3`
but not `IsNConvexOrder 3`. -/
theorem exists_isWeakNConvexOrder_not_isNConvexOrder :
    ∃ μ ν : Measure ℝ, IsWeakNConvexOrder 3 μ ν ∧ ¬ IsNConvexOrder 3 μ ν := by
  refine ⟨Measure.dirac 0, TauCeti.Probability.rademacherMeasure,
    isWeakNConvexOrder_three_dirac_zero_rademacher, fun h ↦ ?_⟩
  have heq := h.integral_pow_pred_eq
  rw [integral_dirac, TauCeti.Probability.integral_rademacherMeasure] at heq
  norm_num at heq

end NonVacuityWitnesses

/-! ### Open separation conjectures -/

section SeparationConjectures

/-- Unconditional (under standard Lean axioms) reverse implication for weak `n`-convex separation:
  if
`3 ≤ n`, `μ`
and `ζ` integrate `|y| ^ (n - 1)`, `IsNConvexOrder (n - 1) μ ζ`, and `IsNConvexOrder n ζ ν`, then
`IsWeakNConvexOrder n μ ν`. -/
theorem isWeakNConvexOrder_of_exists_isNConvexOrder {n : ℕ} (hn : 3 ≤ n) {μ ν : Measure ℝ}
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ)
    (h : ∃ ζ : Measure ℝ, IsProbabilityMeasure ζ ∧ Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ζ ∧
      IsNConvexOrder (n - 1) μ ζ ∧ IsNConvexOrder n ζ ν) :
    IsWeakNConvexOrder n μ ν := by
  rcases h with ⟨ζ, hζp, hζ, h1, h2⟩
  have := h1.isProbabilityMeasure_left
  have := h2.isProbabilityMeasure_right
  refine ⟨by omega, inferInstance, inferInstance, hμ, h2.integrable_abs_pow_right,
    fun k hk ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    exact (h1.integral_pow_eq hk1 (by omega)).trans (h2.integral_pow_eq hk1 (by omega))
  · have h1_nm : IsNMConvexOrder (n - 1) (n - 2) μ ζ :=
      (isNMConvexOrder_pred_one_iff_isNConvexOrder (by omega)).mpr h1
    have h1_succ : IsNMConvexOrder n (n - 2) μ ζ := by
      obtain ⟨d, rfl⟩ : ∃ d, n = d + 3 := Nat.exists_eq_add_of_le' hn
      exact h1_nm.succ_degree (by omega) hμ hζ
    exact (h1_succ.integratedSurvival_le x).trans (h2.isWeakNConvexOrder.integratedSurvival_le x)

/-- Unconditional (under standard Lean axioms) reverse implication for binary `(n, m)`-CX
  separation:
if
`m < k < n`, `μ` and `ζ` integrate `|y| ^ (n - 1)`, `IsNMConvexOrder k m μ ζ`, and
`IsNMConvexOrder n k ζ ν`, then `IsNMConvexOrder n m μ ν`. -/
theorem isNMConvexOrder_of_exists_isNMConvexOrder_binary {n k m : ℕ} (hmk : m < k) (hkn : k < n)
    {μ ν : Measure ℝ} (hμ : Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ)
    (h : ∃ ζ : Measure ℝ, IsProbabilityMeasure ζ ∧ Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ζ ∧
      IsNMConvexOrder k m μ ζ ∧ IsNMConvexOrder n k ζ ν) :
    IsNMConvexOrder n m μ ν := by
  rcases h with ⟨ζ, _, hζ, h1, h2⟩
  have := h1.isProbabilityMeasure_left
  have := h2.isProbabilityMeasure_right
  have hlift : ∀ d : ℕ, k < d → Integrable (fun y : ℝ ↦ |y| ^ (d - 1)) μ →
      Integrable (fun y : ℝ ↦ |y| ^ (d - 1)) ζ → IsNMConvexOrder d m μ ζ := by
    intro d hkd
    induction d, hkd using Nat.le_induction with
    | base => intro hμ0 hζ0; exact h1.succ_degree (by omega) hμ0 hζ0
    | succ d hd ih =>
      intro hμ1 hζ1
      exact (ih (integrable_abs_pow_of_le (by omega) hμ1)
        (integrable_abs_pow_of_le (by omega) hζ1)).succ_degree (by omega) hμ1 hζ1
  exact (hlift n hkn hμ hζ).trans (h2.mono_moments hmk.le)

/-- Unconditional (under standard Lean axioms) reverse implication for `(n, m)`-CX chain separation:
a finite
one-step `(n, m)` chain `ζ 0 = μ`, `ζ (n - m) = ν` with
`IsNMConvexOrder (m + 1 + i) (m + i) (ζ i) (ζ (i + 1))` and `|y| ^ (n - 1)` integrable along the
chain implies `IsNMConvexOrder n m μ ν`. -/
theorem isNMConvexOrder_of_chain {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {μ ν : Measure ℝ}
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ)
    (h : ∃ ζ : ℕ → Measure ℝ, ζ 0 = μ ∧ ζ (n - m) = ν ∧
      (∀ j ∈ Finset.Icc 1 (n - m - 1),
        IsProbabilityMeasure (ζ j) ∧ Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) (ζ j)) ∧
      ∀ i < n - m, IsNMConvexOrder (m + 1 + i) (m + i) (ζ i) (ζ (i + 1))) :
    IsNMConvexOrder n m μ ν := by
  rcases h with ⟨ζ, hζ0, hζlast, hζ_reg, hζ_step⟩
  have hμp : IsProbabilityMeasure μ := by
    have h0 := hζ_step 0 (by omega)
    rw [hζ0] at h0
    exact h0.isProbabilityMeasure_left
  have hrec : ∀ d : ℕ, m + d + 1 ≤ n → IsNMConvexOrder (m + d + 1) m μ (ζ (d + 1)) := by
    intro d
    induction d with
    | zero =>
      intro _
      have h0 := hζ_step 0 (by omega)
      rwa [show m + 1 + 0 = m + 0 + 1 by omega, show m + 0 = m by omega, hζ0] at h0
    | succ d ih =>
      intro hd_le
      have hprefix : IsNMConvexOrder (m + d + 1) m μ (ζ (d + 1)) := ih (by omega)
      have hd_mem : d + 1 ∈ Finset.Icc 1 (n - m - 1) := by rw [Finset.mem_Icc]; omega
      obtain ⟨hζ_p, hζ_int⟩ := hζ_reg (d + 1) hd_mem
      have hμ_sub : Integrable (fun y : ℝ ↦ |y| ^ (m + (d + 1) + 1 - 1)) μ :=
        integrable_abs_pow_of_le (by omega) hμ
      have hζ_sub : Integrable (fun y : ℝ ↦ |y| ^ (m + (d + 1) + 1 - 1)) (ζ (d + 1)) := by
        have := hζ_p; exact integrable_abs_pow_of_le (by omega) hζ_int
      have hstep : IsNMConvexOrder (m + (d + 1) + 1) (m + d + 1) (ζ (d + 1)) (ζ (d + 2)) := by
        have hraw := hζ_step (d + 1) (by omega)
        rwa [show m + 1 + (d + 1) = m + (d + 1) + 1 by omega,
          show m + (d + 1) = m + d + 1 by omega] at hraw
      exact isNMConvexOrder_of_exists_isNMConvexOrder_binary (k := m + d + 1)
        (by omega) (by omega) hμ_sub ⟨ζ (d + 1), hζ_p, hζ_sub, hprefix, hstep⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  have hlast : ζ (d + 1) = ν := by simpa [show m + d + 1 - m = d + 1 by omega] using hζlast
  simpa [hlast] using hrec d le_rfl

/-- **Weak `n`-convex separation conjecture at degree `n`**: for `3 ≤ n` and probability measures
`μ, ν` integrating `|y| ^ (n - 1)`, `IsWeakNConvexOrder n μ ν` holds iff there exists a
probability measure `ζ` integrating `|y| ^ (n - 1)` with
`IsNConvexOrder (n - 1) μ ζ ∧ IsNConvexOrder n ζ ν`. -/
def WeakNConvexSeparationConjectureAt (n : ℕ) : Prop :=
  3 ≤ n → ∀ μ ν : Measure ℝ, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ → Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ν →
    (IsWeakNConvexOrder n μ ν ↔
      ∃ ζ : Measure ℝ, IsProbabilityMeasure ζ ∧ Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ζ ∧
        IsNConvexOrder (n - 1) μ ζ ∧ IsNConvexOrder n ζ ν)

/-- Definitional unfolding of `ProbabilityTheory.WeakNConvexSeparationConjectureAt`. -/
lemma weakNConvexSeparationConjectureAt_def (n : ℕ) :
    WeakNConvexSeparationConjectureAt n =
      (3 ≤ n → ∀ μ ν : Measure ℝ, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ → Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ν →
        (IsWeakNConvexOrder n μ ν ↔
          ∃ ζ : Measure ℝ, IsProbabilityMeasure ζ ∧ Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ζ ∧
            IsNConvexOrder (n - 1) μ ζ ∧ IsNConvexOrder n ζ ν)) := by rfl

/-- Logical unfolding of `ProbabilityTheory.WeakNConvexSeparationConjectureAt`. -/
@[simp, grind =]
lemma weakNConvexSeparationConjectureAt_iff {n : ℕ} :
    WeakNConvexSeparationConjectureAt n ↔
      (3 ≤ n → ∀ μ ν : Measure ℝ, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ → Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ν →
        (IsWeakNConvexOrder n μ ν ↔
          ∃ ζ : Measure ℝ, IsProbabilityMeasure ζ ∧ Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ζ ∧
            IsNConvexOrder (n - 1) μ ζ ∧ IsNConvexOrder n ζ ν)) := .rfl

/-- **Weak `n`-convex separation conjecture**: `WeakNConvexSeparationConjectureAt n` holds for
every `n : ℕ`. -/
def WeakNConvexSeparationConjecture : Prop :=
  ∀ n : ℕ, WeakNConvexSeparationConjectureAt n

/-- Definitional unfolding of `ProbabilityTheory.WeakNConvexSeparationConjecture`. -/
lemma weakNConvexSeparationConjecture_def :
    WeakNConvexSeparationConjecture = ∀ n : ℕ, WeakNConvexSeparationConjectureAt n := by rfl

/-- Logical unfolding of `ProbabilityTheory.WeakNConvexSeparationConjecture`. -/
@[simp, grind =]
lemma weakNConvexSeparationConjecture_iff :
    WeakNConvexSeparationConjecture ↔ ∀ n : ℕ, WeakNConvexSeparationConjectureAt n := .rfl

/-- **`(n, m)`-CX chain separation conjecture at `(n, m)`**: for `1 ≤ m < n` and probability
measures `μ, ν` integrating `|y| ^ (n - 1)`, `IsNMConvexOrder n m μ ν` holds iff there exists a
finite one-step chain `ζ` of probability measures integrating `|y| ^ (n - 1)` with
`IsNMConvexOrder (m + 1 + i) (m + i) (ζ i) (ζ (i + 1))`. -/
def NMConvexChainSeparationConjectureAt (n m : ℕ) : Prop :=
  1 ≤ m → m < n → ∀ μ ν : Measure ℝ, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ → Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ν →
    (IsNMConvexOrder n m μ ν ↔
      ∃ ζ : ℕ → Measure ℝ, ζ 0 = μ ∧ ζ (n - m) = ν ∧
        (∀ j ∈ Finset.Icc 1 (n - m - 1),
          IsProbabilityMeasure (ζ j) ∧ Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) (ζ j)) ∧
        ∀ i < n - m, IsNMConvexOrder (m + 1 + i) (m + i) (ζ i) (ζ (i + 1)))

/-- Definitional unfolding of `ProbabilityTheory.NMConvexChainSeparationConjectureAt`. -/
lemma nmConvexChainSeparationConjectureAt_def (n m : ℕ) :
    NMConvexChainSeparationConjectureAt n m =
      (1 ≤ m → m < n → ∀ μ ν : Measure ℝ, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ → Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ν →
        (IsNMConvexOrder n m μ ν ↔
          ∃ ζ : ℕ → Measure ℝ, ζ 0 = μ ∧ ζ (n - m) = ν ∧
            (∀ j ∈ Finset.Icc 1 (n - m - 1),
              IsProbabilityMeasure (ζ j) ∧ Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) (ζ j)) ∧
            ∀ i < n - m, IsNMConvexOrder (m + 1 + i) (m + i) (ζ i) (ζ (i + 1)))) := by rfl

/-- Logical unfolding of `ProbabilityTheory.NMConvexChainSeparationConjectureAt`. -/
@[simp, grind =]
lemma nmConvexChainSeparationConjectureAt_iff {n m : ℕ} :
    NMConvexChainSeparationConjectureAt n m ↔
      (1 ≤ m → m < n → ∀ μ ν : Measure ℝ, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ → Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ν →
        (IsNMConvexOrder n m μ ν ↔
          ∃ ζ : ℕ → Measure ℝ, ζ 0 = μ ∧ ζ (n - m) = ν ∧
            (∀ j ∈ Finset.Icc 1 (n - m - 1),
              IsProbabilityMeasure (ζ j) ∧ Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) (ζ j)) ∧
            ∀ i < n - m, IsNMConvexOrder (m + 1 + i) (m + i) (ζ i) (ζ (i + 1)))) := .rfl

/-- **`(n, m)`-CX chain separation conjecture**: `NMConvexChainSeparationConjectureAt n m` holds
for all `n, m : ℕ`. -/
def NMConvexChainSeparationConjecture : Prop :=
  ∀ n m : ℕ, NMConvexChainSeparationConjectureAt n m

/-- Definitional unfolding of `ProbabilityTheory.NMConvexChainSeparationConjecture`. -/
lemma nmConvexChainSeparationConjecture_def :
    NMConvexChainSeparationConjecture = ∀ n m : ℕ, NMConvexChainSeparationConjectureAt n m := by rfl

/-- Logical unfolding of `ProbabilityTheory.NMConvexChainSeparationConjecture`. -/
@[simp, grind =]
lemma nmConvexChainSeparationConjecture_iff :
    NMConvexChainSeparationConjecture ↔ ∀ n m : ℕ, NMConvexChainSeparationConjectureAt n m := .rfl

/-- **`(n, m)`-CX binary separation conjecture at `(n, k, m)`**: for `1 ≤ m < k < n` and
probability measures `μ, ν` integrating `|y| ^ (n - 1)`, `IsNMConvexOrder n m μ ν` holds iff
there exists a probability measure `ζ` integrating `|y| ^ (n - 1)` with
`IsNMConvexOrder k m μ ζ ∧ IsNMConvexOrder n k ζ ν`. -/
def NMConvexBinarySeparationConjectureAt (n k m : ℕ) : Prop :=
  1 ≤ m → m < k → k < n → ∀ μ ν : Measure ℝ, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ → Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ν →
    (IsNMConvexOrder n m μ ν ↔
      ∃ ζ : Measure ℝ, IsProbabilityMeasure ζ ∧ Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ζ ∧
        IsNMConvexOrder k m μ ζ ∧ IsNMConvexOrder n k ζ ν)

/-- Definitional unfolding of `ProbabilityTheory.NMConvexBinarySeparationConjectureAt`. -/
lemma nmConvexBinarySeparationConjectureAt_def (n k m : ℕ) :
    NMConvexBinarySeparationConjectureAt n k m =
      (1 ≤ m → m < k → k < n → ∀ μ ν : Measure ℝ, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ → Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ν →
        (IsNMConvexOrder n m μ ν ↔
          ∃ ζ : Measure ℝ, IsProbabilityMeasure ζ ∧ Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ζ ∧
            IsNMConvexOrder k m μ ζ ∧ IsNMConvexOrder n k ζ ν)) := by rfl

/-- Logical unfolding of `ProbabilityTheory.NMConvexBinarySeparationConjectureAt`. -/
@[simp, grind =]
lemma nmConvexBinarySeparationConjectureAt_iff {n k m : ℕ} :
    NMConvexBinarySeparationConjectureAt n k m ↔
      (1 ≤ m → m < k → k < n → ∀ μ ν : Measure ℝ, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ → Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ν →
        (IsNMConvexOrder n m μ ν ↔
          ∃ ζ : Measure ℝ, IsProbabilityMeasure ζ ∧ Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ζ ∧
            IsNMConvexOrder k m μ ζ ∧ IsNMConvexOrder n k ζ ν)) := .rfl

/-- **`(n, m)`-CX binary separation conjecture**: `NMConvexBinarySeparationConjectureAt n k m`
holds for all `n, k, m : ℕ`. -/
def NMConvexBinarySeparationConjecture : Prop :=
  ∀ n k m : ℕ, NMConvexBinarySeparationConjectureAt n k m

/-- Definitional unfolding of `ProbabilityTheory.NMConvexBinarySeparationConjecture`. -/
lemma nmConvexBinarySeparationConjecture_def :
    NMConvexBinarySeparationConjecture =
      ∀ n k m : ℕ, NMConvexBinarySeparationConjectureAt n k m := by rfl

/-- Logical unfolding of `ProbabilityTheory.NMConvexBinarySeparationConjecture`. -/
@[simp, grind =]
lemma nmConvexBinarySeparationConjecture_iff :
    NMConvexBinarySeparationConjecture ↔
      ∀ n k m : ℕ, NMConvexBinarySeparationConjectureAt n k m := .rfl

/-- Under standard Lean axioms, equivalence between `NMConvexBinarySeparationConjectureAt n (n -
1) (n - 2)` and
`WeakNConvexSeparationConjectureAt n` for `3 ≤ n`. -/
theorem nmConvexBinarySeparationConjectureAt_iff_weakNConvexSeparationConjectureAt
    {n : ℕ} (hn : 3 ≤ n) :
    NMConvexBinarySeparationConjectureAt n (n - 1) (n - 2) ↔
      WeakNConvexSeparationConjectureAt n := by
  have h1 : 1 ≤ n - 2 := by omega
  have h2 : n - 2 < n - 1 := by omega
  have h3 : n - 1 < n := by omega
  have hex_iff : ∀ μ ν : Measure ℝ,
      (∃ ζ : Measure ℝ, IsProbabilityMeasure ζ ∧ Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ζ ∧
        IsNMConvexOrder (n - 1) (n - 2) μ ζ ∧ IsNMConvexOrder n (n - 1) ζ ν) ↔
      (∃ ζ : Measure ℝ, IsProbabilityMeasure ζ ∧ Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ζ ∧
        IsNConvexOrder (n - 1) μ ζ ∧ IsNConvexOrder n ζ ν) := fun μ ν ↦ by
    constructor <;> rintro ⟨ζ, hζp, hζ, hm1, hm2⟩ <;> refine ⟨ζ, hζp, hζ, ?_, ?_⟩
    · exact (isNMConvexOrder_pred_one_iff_isNConvexOrder (by omega)).mp hm1
    · exact (isNMConvexOrder_pred_one_iff_isNConvexOrder (by omega)).mp hm2
    · exact (isNMConvexOrder_pred_one_iff_isNConvexOrder (by omega)).mpr hm1
    · exact (isNMConvexOrder_pred_one_iff_isNConvexOrder (by omega)).mpr hm2
  constructor
  · intro h _ μ ν hμp hνp hμ hν
    exact (isNMConvexOrder_pred_two_iff_isWeakNConvexOrder (by omega)).symm.trans
      ((h h1 h2 h3 μ ν hμp hνp hμ hν).trans (hex_iff μ ν))
  · intro h _ _ _ μ ν hμp hνp hμ hν
    exact (isNMConvexOrder_pred_two_iff_isWeakNConvexOrder (by omega)).trans
      ((h hn μ ν hμp hνp hμ hν).trans (hex_iff μ ν).symm)

/-- Under standard Lean axioms, conditional implication: `NMConvexChainSeparationConjectureAt n (n
- 2)` implies
`WeakNConvexSeparationConjectureAt n` for `3 ≤ n`. -/
theorem weakNConvexSeparationConjectureAt_of_nmConvexChainSeparationConjectureAt
    {n : ℕ} (hn : 3 ≤ n) (h : NMConvexChainSeparationConjectureAt n (n - 2)) :
    WeakNConvexSeparationConjectureAt n := by
  intro _ μ ν hμp hνp hμ hν
  refine ⟨fun hw ↦ ?_, isWeakNConvexOrder_of_exists_isNConvexOrder hn hμ⟩
  have hnm : IsNMConvexOrder n (n - 2) μ ν :=
    (isNMConvexOrder_pred_two_iff_isWeakNConvexOrder (by omega)).mpr hw
  obtain ⟨ζ, hζ0, hζlast, hζ_reg, hζ_step⟩ :=
    (h (by omega) (by omega) μ ν hμp hνp hμ hν).mp hnm
  have h1_mem : 1 ∈ Finset.Icc 1 (n - (n - 2) - 1) := by rw [Finset.mem_Icc]; omega
  obtain ⟨hζ1p, hζ1_int⟩ := hζ_reg 1 h1_mem
  have h0 := hζ_step 0 (by omega)
  have h1 := hζ_step 1 (by omega)
  rw [hζ0] at h0
  rw [show n - (n - 2) = 2 by omega] at hζlast
  rw [show (1 : ℕ) + 1 = 2 by rfl, hζlast] at h1
  refine ⟨ζ 1, hζ1p, hζ1_int, ?_, ?_⟩
  · refine (isNMConvexOrder_pred_one_iff_isNConvexOrder (by omega)).mp ?_
    rwa [show n - 2 + 1 + 0 = n - 1 by omega, show n - 2 + 0 = n - 2 by omega] at h0
  · refine (isNMConvexOrder_pred_one_iff_isNConvexOrder (by omega)).mp ?_
    rwa [show n - 2 + 1 + 1 = n by omega, show n - 2 + 1 = n - 1 by omega] at h1

/-- Under standard Lean axioms, conditional implication: `NMConvexBinarySeparationConjecture`
implies
`WeakNConvexSeparationConjecture`. -/
theorem weakNConvexSeparationConjecture_of_nmConvexBinarySeparationConjecture
    (h : NMConvexBinarySeparationConjecture) : WeakNConvexSeparationConjecture := fun n hn ↦
  (nmConvexBinarySeparationConjectureAt_iff_weakNConvexSeparationConjectureAt hn).mp
    (h n (n - 1) (n - 2)) hn

end SeparationConjectures

end ProbabilityTheory
