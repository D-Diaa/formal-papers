module

public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.Concentration.PoincareExponential
import TauCeti.Analysis.SpecialFunctions.Exp.Half

/-!
# Abstract Dyadic Poincaré Concentration, Upper Truncation, and Triple-Bar Norms

This module develops a domain-agnostic Bobkov–Ledoux / Aida–Stroock dyadic iteration framework
for exponential concentration from abstract Poincaré / carré-du-champ inequalities on general
measurable probability spaces `(E, μ)`, together with its supporting analytic primitives:

1. **Upper truncation and 4-region exponential difference bounds**:
   `ProbabilityTheory.upperTrunc` (`min (F x) r`) with a complete pointwise, measurability,
   shift, and monotone-limit API, together with the mean-value exponential difference bound
   `ProbabilityTheory.exp_half_sub_exp_half_sq_le` and a 4-region decomposition of
   `(exp (l * upperTrunc F r x / 2) - exp (l * upperTrunc F r y / 2)) ^ 2`.
2. **Triple-bar supremum norm (`ProbabilityTheory.tripleBarTestSet`,
   `ProbabilityTheory.tripleBarNorm`)**: the dual $L^\infty$-type supremum
   `sSup {∫ h * g ∂μ | g ≥ 0, g ∈ L¹(μ), ∫ g ∂μ ≤ 1}` governing carré-du-champ domination,
   with nonnegativity, guarded pairing bound `integral_mul_le_tripleBarNorm_mul_integral`
   (handling `∫ g ∂μ = 0` cleanly via `ae_eq_zero`), and `a.e.` upper-bound domination.
3. **Bobkov–Ledoux / Aida–Stroock dyadic iteration & abstract Poincaré concentration**:
   finite dyadic product `ProbabilityTheory.dyadicFactor` and infinite-product supremum
   `ProbabilityTheory.dyadicConst` bounded by `exp (2 * c / (1 - c))` via
   `MeasureTheory.Measure.prod_inv_one_sub_div_four_pow_le_exp`, the one-sided small-scale
   exponential-moment limit `tendsto_integral_exp_div_two_pow_pow_two_pow` requiring only an
   upper bound `g ≤ r` (no lower bound), the abstract dyadic Laplace bound
   `integral_exp_le_dyadicConst_mul_exp_of_poincare`, upper-truncated tail concentration
   `measureReal_gt_le_dyadicConst_mul_exp`, untruncated monotone-convergence exponential
   integrability `integrable_exp_and_integral_exp_le_of_poincare_dyadic`, and integral-preserving
   Jensen operator tail concentration `measureReal_op_gt_le_dyadicConst_mul_exp`.
4. **Non-vacuity and sharpness witnesses on `Bool`**: positive and negative `[Nontrivial]`
   witnesses for `tripleBarNorm`, `dyadicConst`, and the abstract dyadic Poincaré concentration
   bound under the fair Bernoulli probability measure on `Bool`.

## Main declarations

* `ProbabilityTheory.upperTrunc`, `ProbabilityTheory.upperTrunc_def`,
  `ProbabilityTheory.upperTrunc_apply`, `ProbabilityTheory.upperTrunc_le_left`,
  `ProbabilityTheory.upperTrunc_le_right`, `ProbabilityTheory.upperTrunc_eq_left`,
  `ProbabilityTheory.upperTrunc_eq_right`, `ProbabilityTheory.upperTrunc_lt_iff`,
  `ProbabilityTheory.abs_upperTrunc_sub_le`, `ProbabilityTheory.measurable_upperTrunc`,
  `ProbabilityTheory.aemeasurable_upperTrunc`, `ProbabilityTheory.upperTrunc_sub_const`,
  `ProbabilityTheory.tendsto_upperTrunc_nat`
* `ProbabilityTheory.exp_half_sub_exp_half_sq_le`,
  `ProbabilityTheory.exp_half_sub_exp_half_sq_le_sq`,
  `ProbabilityTheory.exp_half_upperTrunc_sub_sq_eq_zero`,
  `ProbabilityTheory.exp_half_upperTrunc_sub_sq_le_of_ge_of_le`,
  `ProbabilityTheory.exp_half_upperTrunc_sub_sq_le_of_le_of_lt`,
  `ProbabilityTheory.exp_half_upperTrunc_sub_sq_le_of_lt_of_lt`,
  `ProbabilityTheory.exp_half_upperTrunc_sub_sq_le_four_regions`
* `ProbabilityTheory.tripleBarTestSet`, `ProbabilityTheory.tripleBarTestSet_def`,
  `ProbabilityTheory.mem_tripleBarTestSet`, `ProbabilityTheory.zero_mem_tripleBarTestSet`,
  `ProbabilityTheory.const_one_mem_tripleBarTestSet`,
  `ProbabilityTheory.div_integral_mem_tripleBarTestSet`,
  `ProbabilityTheory.tripleBarNorm`, `ProbabilityTheory.tripleBarNorm_def`,
  `ProbabilityTheory.tripleBarNorm_nonneg`,
  `ProbabilityTheory.integral_mul_le_tripleBarNorm_mul_integral`,
  `ProbabilityTheory.bddAbove_tripleBarNorm_image_of_ae_le`,
  `ProbabilityTheory.tripleBarNorm_le_of_ae_le`
* `ProbabilityTheory.dyadicFactor`, `ProbabilityTheory.dyadicFactor_def`,
  `ProbabilityTheory.dyadicFactor_zero`, `ProbabilityTheory.dyadicFactor_succ`,
  `ProbabilityTheory.dyadicFactor_pos`, `ProbabilityTheory.monotone_dyadicFactor`,
  `ProbabilityTheory.dyadicFactor_le_exp`, `ProbabilityTheory.bddAbove_range_dyadicFactor`,
  `ProbabilityTheory.dyadicConst`, `ProbabilityTheory.dyadicConst_def`,
  `ProbabilityTheory.dyadicFactor_le_dyadicConst`, `ProbabilityTheory.dyadicConst_le_exp`,
  `ProbabilityTheory.dyadicConst_pos`, `ProbabilityTheory.one_le_dyadicConst`
* `ProbabilityTheory.tendsto_integral_exp_div_two_pow_pow_two_pow`,
  `ProbabilityTheory.integral_exp_le_dyadicConst_mul_exp_of_poincare`,
  `ProbabilityTheory.measureReal_gt_le_dyadicConst_mul_exp`,
  `ProbabilityTheory.integrable_exp_and_integral_exp_le_of_poincare_dyadic`,
  `ProbabilityTheory.measureReal_op_gt_le_dyadicConst_mul_exp`
* `ProbabilityTheory.exists_nontrivial_tripleBarNorm_witness`,
  `ProbabilityTheory.exists_nontrivial_dyadicConst_witness`,
  `ProbabilityTheory.exists_nontrivial_abstract_poincare_dyadic_witness`
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped Topology ENNReal unitInterval

namespace ProbabilityTheory

/-! ### 1. Upper Truncation and 4-Region Exponential Difference Bounds -/

section UpperTruncation

/-- Pointwise upper truncation of a real-valued function `F` at threshold `r`: `min (F x) r`. -/
def upperTrunc {E : Type*} (F : E → ℝ) (r : ℝ) (x : E) : ℝ := min (F x) r

/-- Definitional unfolding of `upperTrunc`. -/
lemma upperTrunc_def {E : Type*} (F : E → ℝ) (r : ℝ) (x : E) :
    upperTrunc F r x = min (F x) r := rfl

@[simp, grind =]
lemma upperTrunc_apply {E : Type*} (F : E → ℝ) (r : ℝ) (x : E) :
    upperTrunc F r x = min (F x) r := rfl

/-- The upper truncation `upperTrunc F r x` never exceeds `F x`. -/
lemma upperTrunc_le_left {E : Type*} (F : E → ℝ) (r : ℝ) (x : E) :
    upperTrunc F r x ≤ F x := min_le_left _ _

/-- The upper truncation `upperTrunc F r x` never exceeds the threshold `r`. -/
lemma upperTrunc_le_right {E : Type*} (F : E → ℝ) (r : ℝ) (x : E) :
    upperTrunc F r x ≤ r := min_le_right _ _

/-- When `F x ≤ r`, the upper truncation equals `F x`. -/
lemma upperTrunc_eq_left {E : Type*} {F : E → ℝ} {r : ℝ} {x : E} (h : F x ≤ r) :
    upperTrunc F r x = F x := min_eq_left h

/-- When `r ≤ F x`, the upper truncation equals `r`. -/
lemma upperTrunc_eq_right {E : Type*} {F : E → ℝ} {r : ℝ} {x : E} (h : r ≤ F x) :
    upperTrunc F r x = r := min_eq_right h

/-- Characterization of `upperTrunc F r x < r`: it holds iff `F x < r`. -/
@[grind =]
lemma upperTrunc_lt_iff {E : Type*} (F : E → ℝ) (r : ℝ) (x : E) :
    upperTrunc F r x < r ↔ F x < r := by
  simp [upperTrunc]

/-- Upper truncation is `1`-Lipschitz: `|upperTrunc F r x - upperTrunc F r y| ≤ |F x - F y|`. -/
lemma abs_upperTrunc_sub_le {E : Type*} (F : E → ℝ) (r : ℝ) (x y : E) :
    |upperTrunc F r x - upperTrunc F r y| ≤ |F x - F y| := by
  have h := abs_min_sub_min_le_max (F x) r (F y) r
  simpa [upperTrunc] using h

/-- Upper truncation preserves measurability. -/
lemma measurable_upperTrunc {E : Type*} [MeasurableSpace E] {F : E → ℝ}
    (hF : Measurable F) (r : ℝ) : Measurable (upperTrunc F r) :=
  hF.min measurable_const

/-- Upper truncation preserves a.e.-measurability. -/
lemma aemeasurable_upperTrunc {E : Type*} [MeasurableSpace E] {μ : Measure E} {F : E → ℝ}
    (hF : AEMeasurable F μ) (r : ℝ) : AEMeasurable (upperTrunc F r) μ :=
  hF.min aemeasurable_const

/-- Shifting `F` by a constant commutes with upper truncation:
`upperTrunc (fun x ↦ F x - c) (r - c) x = upperTrunc F r x - c`. -/
lemma upperTrunc_sub_const {E : Type*} (F : E → ℝ) (r c : ℝ) (x : E) :
    upperTrunc (fun y ↦ F y - c) (r - c) x = upperTrunc F r x - c := by
  simp [upperTrunc, min_sub_sub_right]

/-- As `n → ∞`, the integer-threshold upper truncations `upperTrunc F n x` converge to `F x`. -/
lemma tendsto_upperTrunc_nat {E : Type*} (F : E → ℝ) (x : E) :
    Tendsto (fun n : ℕ ↦ upperTrunc F (n : ℝ) x) atTop (𝓝 (F x)) := by
  refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (max (F x) 0)) fun n hn ↦ ?_
  exact upperTrunc_eq_left <| (le_max_left (F x) 0).trans <|
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)

/-- **Mean-value bound for squared differences of half-scaled exponentials.**
For `0 ≤ l` and any `a, b : ℝ`,
`(exp (l * a / 2) - exp (l * b / 2)) ^ 2 ≤ (l ^ 2 / 4) * exp (l * max a b) * (a - b) ^ 2`. -/
theorem exp_half_sub_exp_half_sq_le {l : ℝ} (hl : 0 ≤ l) (a b : ℝ) :
    (exp (l * a / 2) - exp (l * b / 2)) ^ 2 ≤
      (l ^ 2 / 4) * exp (l * max a b) * (a - b) ^ 2 := by
  have haux : ∀ u v : ℝ, u ≤ v →
      (exp (l * v / 2) - exp (l * u / 2)) ^ 2 ≤
        (l ^ 2 / 4) * exp (l * v) * (v - u) ^ 2 := by
    intro u v huv
    have hdiff : 0 ≤ l * (v - u) / 2 := by positivity
    have h1 : exp (l * v / 2) - exp (l * u / 2) ≤
        exp (l * v / 2) * (l * (v - u) / 2) := by
      have hexp : 1 - l * (v - u) / 2 ≤ exp (-(l * (v - u) / 2)) := by
        linarith [add_one_le_exp (-(l * (v - u) / 2))]
      have hmul := mul_le_mul_of_nonneg_left hexp (exp_pos (l * v / 2)).le
      rw [← exp_add, show l * v / 2 + -(l * (v - u) / 2) = l * u / 2 by ring] at hmul
      linarith
    have hnonneg : 0 ≤ exp (l * v / 2) - exp (l * u / 2) :=
      sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith))
    calc (exp (l * v / 2) - exp (l * u / 2)) ^ 2
        ≤ (exp (l * v / 2) * (l * (v - u) / 2)) ^ 2 :=
          pow_le_pow_left₀ hnonneg h1 2
      _ = (l ^ 2 / 4) * (exp (l * v / 2) * exp (l * v / 2)) * (v - u) ^ 2 := by ring
      _ = (l ^ 2 / 4) * exp (l * v) * (v - u) ^ 2 := by rw [Real.exp_half_mul_exp_half]
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, ← neg_sub (exp (l * b / 2)), neg_sq, ← neg_sub b a, neg_sq]
    exact haux a b hab
  · rw [max_eq_left hba]
    exact haux b a hba

/-- Coarser unit-coefficient version of `exp_half_sub_exp_half_sq_le`:
`(exp (l * a / 2) - exp (l * b / 2)) ^ 2 ≤ l ^ 2 * exp (l * max a b) * (a - b) ^ 2`. -/
theorem exp_half_sub_exp_half_sq_le_sq {l : ℝ} (hl : 0 ≤ l) (a b : ℝ) :
    (exp (l * a / 2) - exp (l * b / 2)) ^ 2 ≤
      l ^ 2 * exp (l * max a b) * (a - b) ^ 2 := by
  refine (exp_half_sub_exp_half_sq_le hl a b).trans ?_
  have h1 : l ^ 2 / 4 ≤ l ^ 2 := by nlinarith [sq_nonneg l]
  have h2 : 0 ≤ exp (l * max a b) * (a - b) ^ 2 := by positivity
  nlinarith

/-- **4-region bound (Region 1: both above threshold).** If `r ≤ F x` and `r ≤ F y`, then
`(exp (l * upperTrunc F r x / 2) - exp (l * upperTrunc F r y / 2)) ^ 2 = 0`. -/
theorem exp_half_upperTrunc_sub_sq_eq_zero {E : Type*} {F : E → ℝ} {r l : ℝ} {x y : E}
    (hx : r ≤ F x) (hy : r ≤ F y) :
    (exp (l * upperTrunc F r x / 2) - exp (l * upperTrunc F r y / 2)) ^ 2 = 0 := by
  rw [upperTrunc_eq_right hx, upperTrunc_eq_right hy, sub_self, zero_pow two_ne_zero]

/-- **4-region bound (Region 2: `x` above threshold, `y` at or below threshold).** If `0 ≤ l`,
`r ≤ F x`, and `F y ≤ r`, then
`(exp (l * upperTrunc F r x / 2) - exp (l * upperTrunc F r y / 2)) ^ 2 ≤
  (l ^ 2 / 4) * exp (l * r) * (F x - F y) ^ 2`. -/
theorem exp_half_upperTrunc_sub_sq_le_of_ge_of_le {E : Type*} {F : E → ℝ} {r l : ℝ} {x y : E}
    (hl : 0 ≤ l) (hx : r ≤ F x) (hy : F y ≤ r) :
    (exp (l * upperTrunc F r x / 2) - exp (l * upperTrunc F r y / 2)) ^ 2 ≤
      (l ^ 2 / 4) * exp (l * r) * (F x - F y) ^ 2 := by
  rw [upperTrunc_eq_right hx, upperTrunc_eq_left hy]
  refine (exp_half_sub_exp_half_sq_le hl r (F y)).trans ?_
  rw [max_eq_left hy]
  have hsq : (r - F y) ^ 2 ≤ (F x - F y) ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

/-- **4-region bound (Region 3: both below threshold, `F y ≤ F x < r`).** For `0 ≤ l`,
`(exp (l * upperTrunc F r x / 2) - exp (l * upperTrunc F r y / 2)) ^ 2 ≤
  (l ^ 2 / 4) * exp (l * F x) * (F x - F y) ^ 2`. -/
theorem exp_half_upperTrunc_sub_sq_le_of_le_of_lt {E : Type*} {F : E → ℝ} {r l : ℝ} {x y : E}
    (hl : 0 ≤ l) (hyx : F y ≤ F x) (hxr : F x < r) :
    (exp (l * upperTrunc F r x / 2) - exp (l * upperTrunc F r y / 2)) ^ 2 ≤
      (l ^ 2 / 4) * exp (l * F x) * (F x - F y) ^ 2 := by
  rw [upperTrunc_eq_left hxr.le, upperTrunc_eq_left (hyx.trans hxr.le)]
  simpa [max_eq_left hyx] using exp_half_sub_exp_half_sq_le hl (F x) (F y)

/-- **4-region bound (Region 4: `F x < r` and `F x < F y`).** For `0 ≤ l`,
`(exp (l * upperTrunc F r x / 2) - exp (l * upperTrunc F r y / 2)) ^ 2 ≤
  (l ^ 2 / 4) * exp (l * upperTrunc F r y) * (F x - F y) ^ 2`. -/
theorem exp_half_upperTrunc_sub_sq_le_of_lt_of_lt {E : Type*} {F : E → ℝ} {r l : ℝ} {x y : E}
    (hl : 0 ≤ l) (hxr : F x < r) (hxy : F x < F y) :
    (exp (l * upperTrunc F r x / 2) - exp (l * upperTrunc F r y / 2)) ^ 2 ≤
      (l ^ 2 / 4) * exp (l * upperTrunc F r y) * (F x - F y) ^ 2 := by
  have hle : upperTrunc F r x ≤ upperTrunc F r y := by
    rw [upperTrunc_eq_left hxr.le]
    exact le_min hxy.le hxr.le
  refine (exp_half_sub_exp_half_sq_le hl (upperTrunc F r x) (upperTrunc F r y)).trans ?_
  rw [max_eq_right hle]
  have hsq : (upperTrunc F r x - upperTrunc F r y) ^ 2 ≤ (F x - F y) ^ 2 := by
    have habs := abs_upperTrunc_sub_le F r x y
    rw [← sq_abs (upperTrunc F r x - upperTrunc F r y), ← sq_abs (F x - F y)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

/-- **Unified 4-region exponential difference bound for `upperTrunc F r`.** For `0 ≤ l` and all
`x, y : E`,
`(exp (l * upperTrunc F r x / 2) - exp (l * upperTrunc F r y / 2)) ^ 2 ≤
  (l ^ 2 / 4) * exp (l * max (upperTrunc F r x) (upperTrunc F r y)) * (F x - F y) ^ 2`. -/
theorem exp_half_upperTrunc_sub_sq_le_four_regions {E : Type*} (F : E → ℝ) (r : ℝ)
    {l : ℝ} (hl : 0 ≤ l) (x y : E) :
    (exp (l * upperTrunc F r x / 2) - exp (l * upperTrunc F r y / 2)) ^ 2 ≤
      (l ^ 2 / 4) * exp (l * max (upperTrunc F r x) (upperTrunc F r y)) * (F x - F y) ^ 2 := by
  rcases le_or_gt r (F x) with hx | hx
  · rcases le_or_gt r (F y) with hy | hy
    · rw [exp_half_upperTrunc_sub_sq_eq_zero hx hy]; positivity
    · have hmax : max (upperTrunc F r x) (upperTrunc F r y) = r := by
        rw [upperTrunc_eq_right hx, upperTrunc_eq_left hy.le, max_eq_left hy.le]
      rw [hmax]
      exact exp_half_upperTrunc_sub_sq_le_of_ge_of_le hl hx hy.le
  · rcases le_or_gt (F y) (F x) with hyx | hxy
    · have hmax : max (upperTrunc F r x) (upperTrunc F r y) = F x := by
        rw [upperTrunc_eq_left hx.le, upperTrunc_eq_left (hyx.trans hx.le), max_eq_left hyx]
      rw [hmax]
      exact exp_half_upperTrunc_sub_sq_le_of_le_of_lt hl hyx hx
    · have hmax : max (upperTrunc F r x) (upperTrunc F r y) = upperTrunc F r y := by
        rw [upperTrunc_eq_left hx.le, max_eq_right]
        exact le_min hxy.le hx.le
      rw [hmax]
      exact exp_half_upperTrunc_sub_sq_le_of_lt_of_lt hl hx hxy

end UpperTruncation

/-! ### 2. Triple-Bar Supremum Norm -/

section TripleBarNorm

/-- The test set of nonnegative `μ`-integrable density functions with integral at most `1`. -/
def tripleBarTestSet {E : Type*} [MeasurableSpace E] (μ : Measure E) : Set (E → ℝ) :=
  {g : E → ℝ | (∀ x, 0 ≤ g x) ∧ Integrable g μ ∧ ∫ x, g x ∂μ ≤ 1}

/-- Definitional unfolding of `tripleBarTestSet`. -/
lemma tripleBarTestSet_def {E : Type*} [MeasurableSpace E] (μ : Measure E) :
    tripleBarTestSet μ = {g : E → ℝ | (∀ x, 0 ≤ g x) ∧ Integrable g μ ∧ ∫ x, g x ∂μ ≤ 1} := rfl

@[simp, grind =]
lemma mem_tripleBarTestSet {E : Type*} [MeasurableSpace E] (μ : Measure E) (g : E → ℝ) :
    g ∈ tripleBarTestSet μ ↔ (∀ x, 0 ≤ g x) ∧ Integrable g μ ∧ ∫ x, g x ∂μ ≤ 1 := Iff.rfl

/-- The identically zero function belongs to `tripleBarTestSet μ`. -/
lemma zero_mem_tripleBarTestSet {E : Type*} [MeasurableSpace E] (μ : Measure E) :
    (fun _ : E ↦ (0 : ℝ)) ∈ tripleBarTestSet μ := by
  refine ⟨fun _ ↦ le_rfl, integrable_zero _ _ _, ?_⟩
  simp

/-- On a probability space, the constant function `1` belongs to `tripleBarTestSet μ`. -/
lemma const_one_mem_tripleBarTestSet {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] :
    (fun _ : E ↦ (1 : ℝ)) ∈ tripleBarTestSet μ := by
  refine ⟨fun _ ↦ zero_le_one, integrable_const 1, ?_⟩
  simp

/-- Normalizing a nonnegative integrable function `g` with `0 < ∫ g ∂μ` by its integral places it
in `tripleBarTestSet μ`. -/
lemma div_integral_mem_tripleBarTestSet {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {g : E → ℝ} (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g μ)
    (hpos : 0 < ∫ x, g x ∂μ) :
    (fun x ↦ g x / ∫ y, g y ∂μ) ∈ tripleBarTestSet μ := by
  refine ⟨fun x ↦ div_nonneg (hg_nn x) hpos.le, hg_int.div_const _, ?_⟩
  rw [integral_div, div_self hpos.ne']

/-- The triple-bar supremum norm of `h : E → ℝ` with respect to `μ`:
`sSup ((fun g ↦ ∫ x, h x * g x ∂μ) '' tripleBarTestSet μ)`. -/
noncomputable def tripleBarNorm {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (h : E → ℝ) : ℝ :=
  sSup ((fun g : E → ℝ ↦ ∫ x, h x * g x ∂μ) '' tripleBarTestSet μ)

/-- Definitional unfolding of `tripleBarNorm`. -/
lemma tripleBarNorm_def {E : Type*} [MeasurableSpace E] (μ : Measure E) (h : E → ℝ) :
    tripleBarNorm μ h = sSup ((fun g : E → ℝ ↦ ∫ x, h x * g x ∂μ) '' tripleBarTestSet μ) := rfl

/-- When the pairing values over `tripleBarTestSet μ` are bounded above, `tripleBarNorm μ h ≥ 0`.
(Without `BddAbove`, `Real.sSup` defaults to `0`, so `0 ≤ tripleBarNorm μ h` in fact holds
unconditionally.) -/
theorem tripleBarNorm_nonneg {E : Type*} [MeasurableSpace E] (μ : Measure E) (h : E → ℝ) :
    0 ≤ tripleBarNorm μ h := by
  rw [tripleBarNorm_def]
  by_cases hbdd : BddAbove ((fun g : E → ℝ ↦ ∫ x, h x * g x ∂μ) '' tripleBarTestSet μ)
  · have hmem : (0 : ℝ) ∈ (fun g : E → ℝ ↦ ∫ x, h x * g x ∂μ) '' tripleBarTestSet μ :=
      ⟨fun _ ↦ 0, zero_mem_tripleBarTestSet μ, by simp⟩
    exact le_csSup hbdd hmem
  · simp [Real.sSup_of_not_bddAbove hbdd]

/-- **Triple-bar pairing inequality.** Under explicit nonnegativity, integrability, and `BddAbove`
guards, `∫ x, h x * g x ∂μ ≤ tripleBarNorm μ h * ∫ x, g x ∂μ`. The zero-integral case
`∫ x, g x ∂μ = 0` is discharged via `g =ᵐ[μ] 0` without dividing by zero. -/
theorem integral_mul_le_tripleBarNorm_mul_integral {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {h g : E → ℝ}
    (hh_nn : ∀ x, 0 ≤ h x) (hg_nn : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g μ) (hhg_int : Integrable (fun x ↦ h x * g x) μ)
    (hbdd : BddAbove ((fun f : E → ℝ ↦ ∫ x, h x * f x ∂μ) '' tripleBarTestSet μ)) :
    ∫ x, h x * g x ∂μ ≤ tripleBarNorm μ h * ∫ x, g x ∂μ := by
  have hint_nn : 0 ≤ ∫ x, g x ∂μ := integral_nonneg hg_nn
  rcases hint_nn.eq_or_lt with hzero | hpos
  · have hae : g =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg hg_nn hg_int).mp hzero.symm
    have hmul_zero : (fun x ↦ h x * g x) =ᵐ[μ] 0 :=
      hae.mono fun x hx ↦ by simp only [Pi.zero_apply] at hx ⊢; rw [hx, mul_zero]
    have hhg_nn : ∀ x, 0 ≤ h x * g x := fun x ↦ mul_nonneg (hh_nn x) (hg_nn x)
    have h0 : ∫ x, h x * g x ∂μ = 0 :=
      (integral_eq_zero_iff_of_nonneg hhg_nn hhg_int).mpr hmul_zero
    rw [h0, ← hzero, mul_zero]
  · set m : ℝ := ∫ x, g x ∂μ
    have hmem : (fun x ↦ g x / m) ∈ tripleBarTestSet μ :=
      div_integral_mem_tripleBarTestSet hg_nn hg_int hpos
    have hsup : ∫ x, h x * (g x / m) ∂μ ≤ tripleBarNorm μ h :=
      le_csSup hbdd ⟨fun x ↦ g x / m, hmem, rfl⟩
    have hdiv : ∫ x, h x * (g x / m) ∂μ = (∫ x, h x * g x ∂μ) / m := by
      rw [← integral_div]
      congr 1 with x
      ring
    rw [hdiv, div_le_iff₀ hpos] at hsup
    exact hsup

private lemma integral_mul_le_of_mem_tripleBarTestSet {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {h g : E → ℝ} {M : ℝ} (hM : 0 ≤ M) (hh_le : ∀ᵐ x ∂μ, h x ≤ M)
    (hg : g ∈ tripleBarTestSet μ) : ∫ x, h x * g x ∂μ ≤ M := by
  rcases hg with ⟨hg_nn, hg_int, hg_le⟩
  by_cases hhg : Integrable (fun x ↦ h x * g x) μ
  · calc ∫ x, h x * g x ∂μ
        ≤ ∫ x, M * g x ∂μ := integral_mono_ae hhg (hg_int.const_mul M) <|
          hh_le.mono fun x hx ↦ mul_le_mul_of_nonneg_right hx (hg_nn x)
      _ = M * ∫ x, g x ∂μ := integral_const_mul M g
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left hg_le hM
      _ = M := mul_one M
  · rw [integral_undef hhg]
    exact hM

/-- **Pointwise / `a.e.` domination bound for `tripleBarNorm`.** If `h ≤ M` `μ`-a.e. with `0 ≤ M`,
then the pairing image over `tripleBarTestSet μ` is bounded above by `M`. -/
theorem bddAbove_tripleBarNorm_image_of_ae_le {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {h : E → ℝ} {M : ℝ} (hM : 0 ≤ M) (hh_le : ∀ᵐ x ∂μ, h x ≤ M) :
    BddAbove ((fun g : E → ℝ ↦ ∫ x, h x * g x ∂μ) '' tripleBarTestSet μ) :=
  ⟨M, by rintro _ ⟨g, hg, rfl⟩; exact integral_mul_le_of_mem_tripleBarTestSet hM hh_le hg⟩

/-- If `h ≤ M` `μ`-a.e. with `0 ≤ M`, then `tripleBarNorm μ h ≤ M`. -/
theorem tripleBarNorm_le_of_ae_le {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {h : E → ℝ} {M : ℝ} (hM : 0 ≤ M) (hh_le : ∀ᵐ x ∂μ, h x ≤ M) :
    tripleBarNorm μ h ≤ M := by
  rw [tripleBarNorm_def]
  have hne : ((fun g : E → ℝ ↦ ∫ x, h x * g x ∂μ) '' tripleBarTestSet μ).Nonempty :=
    ⟨0, fun _ ↦ 0, zero_mem_tripleBarTestSet μ, by simp⟩
  refine csSup_le hne ?_
  rintro _ ⟨g, hg, rfl⟩
  exact integral_mul_le_of_mem_tripleBarTestSet hM hh_le hg

end TripleBarNorm

/-! ### 3. Bobkov–Ledoux / Aida–Stroock Dyadic Iteration and Abstract Poincaré Concentration -/

section DyadicConstants

/-- Finite Bobkov–Ledoux / Aida–Stroock dyadic product factor at parameter `c` and depth `n`:
`∏ k ∈ Finset.range n, ((1 - c / 4 ^ k)⁻¹) ^ (2 ^ k)`. -/
noncomputable def dyadicFactor (c : ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, ((1 - c / 4 ^ k)⁻¹) ^ (2 ^ k)

/-- Definitional unfolding of `dyadicFactor`. -/
lemma dyadicFactor_def (c : ℝ) (n : ℕ) :
    dyadicFactor c n = ∏ k ∈ Finset.range n, ((1 - c / 4 ^ k)⁻¹) ^ (2 ^ k) := rfl

@[simp, grind =]
lemma dyadicFactor_zero (c : ℝ) : dyadicFactor c 0 = 1 := by
  simp [dyadicFactor]

@[simp, grind =]
lemma dyadicFactor_succ (c : ℝ) (n : ℕ) :
    dyadicFactor c (n + 1) = dyadicFactor c n * ((1 - c / 4 ^ n)⁻¹) ^ (2 ^ n) := by
  simp only [dyadicFactor, Finset.prod_range_succ]

private lemma one_sub_div_four_pow_pos {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (k : ℕ) :
    0 < 1 - c / 4 ^ k := by
  linarith [div_le_self hc0 (one_le_pow₀ (n := k) (by norm_num : (1 : ℝ) ≤ 4))]

/-- For `0 ≤ c < 1`, every finite dyadic product `dyadicFactor c n` is strictly positive. -/
theorem dyadicFactor_pos {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (n : ℕ) :
    0 < dyadicFactor c n := by
  rw [dyadicFactor_def]
  exact Finset.prod_pos fun k _ ↦
    pow_pos (inv_pos.mpr (one_sub_div_four_pow_pos hc0 hc1 k)) _

/-- For `0 ≤ c < 1`, `n ↦ dyadicFactor c n` is monotone nondecreasing. -/
theorem monotone_dyadicFactor {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Monotone (dyadicFactor c) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [dyadicFactor_succ]
  have h1 : 1 ≤ ((1 - c / 4 ^ n)⁻¹) ^ (2 ^ n) := by
    refine one_le_pow₀ ?_
    rw [one_le_inv₀ (one_sub_div_four_pow_pos hc0 hc1 n)]
    linarith [div_nonneg hc0 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) n)]
  exact le_mul_of_one_le_right (dyadicFactor_pos hc0 hc1 n).le h1

/-- Uniform exponential upper bound on `dyadicFactor c n`, reusing
`MeasureTheory.Measure.prod_inv_one_sub_div_four_pow_le_exp`. -/
theorem dyadicFactor_le_exp {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (n : ℕ) :
    dyadicFactor c n ≤ exp (2 * c / (1 - c)) :=
  MeasureTheory.Measure.prod_inv_one_sub_div_four_pow_le_exp hc0 hc1 n

/-- For `0 ≤ c < 1`, the range of `dyadicFactor c` is bounded above by `exp (2 * c / (1 - c))`. -/
theorem bddAbove_range_dyadicFactor {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    BddAbove (Set.range (dyadicFactor c)) :=
  ⟨exp (2 * c / (1 - c)), by rintro _ ⟨n, rfl⟩; exact dyadicFactor_le_exp hc0 hc1 n⟩

/-- The infinite-product Bobkov–Ledoux / Aida–Stroock dyadic constant:
`⨆ n : ℕ, dyadicFactor c n`. -/
noncomputable def dyadicConst (c : ℝ) : ℝ := ⨆ n : ℕ, dyadicFactor c n

/-- Definitional unfolding of `dyadicConst`. -/
lemma dyadicConst_def (c : ℝ) : dyadicConst c = ⨆ n : ℕ, dyadicFactor c n := rfl

/-- Each finite product `dyadicFactor c n` is bounded above by `dyadicConst c` for `0 ≤ c < 1`. -/
theorem dyadicFactor_le_dyadicConst {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (n : ℕ) :
    dyadicFactor c n ≤ dyadicConst c :=
  le_ciSup (bddAbove_range_dyadicFactor hc0 hc1) n

/-- Closed exponential upper bound on `dyadicConst c` for `0 ≤ c < 1`:
`dyadicConst c ≤ exp (2 * c / (1 - c))`. -/
theorem dyadicConst_le_exp {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    dyadicConst c ≤ exp (2 * c / (1 - c)) :=
  ciSup_le (dyadicFactor_le_exp hc0 hc1)

/-- For `0 ≤ c < 1`, `1 ≤ dyadicConst c`. -/
theorem one_le_dyadicConst {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    1 ≤ dyadicConst c := by
  simpa using dyadicFactor_le_dyadicConst hc0 hc1 0

/-- For `0 ≤ c < 1`, `0 < dyadicConst c`. -/
theorem dyadicConst_pos {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    0 < dyadicConst c :=
  zero_lt_one.trans_le (one_le_dyadicConst hc0 hc1)

end DyadicConstants

section SmallScaleLimit

private lemma abs_exp_mul_sub_one_div_le {l r s u : ℝ} (hl : 0 ≤ l) (hs0 : 0 < s)
    (hsl : s ≤ l) (hur : u ≤ r) :
    |(exp (s * u) - 1) / s| ≤ max 1 (exp (l * max r 0)) * |u| := by
  have hM : 1 ≤ max 1 (exp (l * max r 0)) := le_max_left _ _
  have hE : exp (l * max r 0) ≤ max 1 (exp (l * max r 0)) := le_max_right _ _
  rcases le_total u 0 with hu | hu
  · have hsu : s * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0.le hu
    have hle1 : exp (s * u) ≤ 1 := exp_le_one_iff.mpr hsu
    have hge : s * u + 1 ≤ exp (s * u) := add_one_le_exp (s * u)
    rw [abs_div, abs_of_pos hs0, abs_of_nonpos (sub_nonpos.mpr hle1), abs_of_nonpos hu,
      div_le_iff₀ hs0]
    have h1 : -(exp (s * u) - 1) ≤ s * (-u) := by linarith
    have h2 : s * (-u) ≤ max 1 (exp (l * max r 0)) * (-u) * s := by
      have : 0 ≤ -u * s := mul_nonneg (neg_nonneg.mpr hu) hs0.le
      nlinarith
    exact h1.trans h2
  · have hsu : 0 ≤ s * u := mul_nonneg hs0.le hu
    have h1 : 1 ≤ exp (s * u) := one_le_exp hsu
    have hup : s * u ≤ l * max r 0 := by
      have hr0 : 0 ≤ max r 0 := le_max_right r 0
      calc s * u ≤ l * u := mul_le_mul_of_nonneg_right hsl hu
        _ ≤ l * max r 0 := mul_le_mul_of_nonneg_left (hur.trans (le_max_left r 0)) hl
    have hexp_le : exp (s * u) ≤ exp (l * max r 0) := exp_le_exp.mpr hup
    have hmv : exp (s * u) - 1 ≤ exp (s * u) * (s * u) := by
      have hneg := add_one_le_exp (-(s * u))
      have hmul := mul_le_mul_of_nonneg_left hneg (exp_pos (s * u)).le
      rw [← exp_add, add_neg_cancel, exp_zero] at hmul
      linarith
    rw [abs_div, abs_of_pos hs0, abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg hu,
      div_le_iff₀ hs0]
    calc exp (s * u) - 1
        ≤ exp (s * u) * (s * u) := hmv
      _ ≤ exp (l * max r 0) * (s * u) :=
          mul_le_mul_of_nonneg_right hexp_le hsu
      _ ≤ max 1 (exp (l * max r 0)) * (s * u) :=
          mul_le_mul_of_nonneg_right hE hsu
      _ = max 1 (exp (l * max r 0)) * u * s := by ring

private lemma integrable_exp_mul_of_le_const {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsFiniteMeasure μ] {g : E → ℝ} (hg : Integrable g μ) {s r : ℝ} (hs : 0 ≤ s)
    (hr : ∀ x, g x ≤ r) :
    Integrable (fun x ↦ exp (s * g x)) μ := by
  refine (integrable_const (exp (s * r))).mono'
    (continuous_exp.comp_aestronglyMeasurable (hg.aestronglyMeasurable.const_mul s))
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hr x) hs)

/-- **One-sided small-scale exponential-moment limit.** For any probability measure `μ`, any
integrable `g : E → ℝ` bounded *above* by `r` (`∀ x, g x ≤ r`, with no lower bound required),
and any `0 ≤ l`,
`(∫ x, exp ((l / 2 ^ n) * g x) ∂μ) ^ (2 ^ n) → exp (l * ∫ x, g x ∂μ)` as `n → ∞`. -/
theorem tendsto_integral_exp_div_two_pow_pow_two_pow {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {g : E → ℝ} (hg : Integrable g μ)
    {r l : ℝ} (hr : ∀ x, g x ≤ r) (hl : 0 ≤ l) :
    Tendsto (fun n : ℕ ↦ (∫ x, exp ((l / 2 ^ n) * g x) ∂μ) ^ (2 ^ n))
      atTop (𝓝 (exp (l * ∫ x, g x ∂μ))) := by
  rcases hl.eq_or_lt with rfl | hl_pos
  · simp
  · let s : ℕ → ℝ := fun n ↦ l / 2 ^ n
    have hs_pos (n : ℕ) : 0 < s n := div_pos hl_pos (pow_pos zero_lt_two n)
    have hs_le (n : ℕ) : s n ≤ l :=
      div_le_self hl_pos.le (one_le_pow₀ (n := n) one_le_two)
    have hs_tend : Tendsto s atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    have hZ_int (n : ℕ) : Integrable (fun x ↦ exp (s n * g x)) μ :=
      integrable_exp_mul_of_le_const hg (hs_pos n).le hr
    have hZ_pos (n : ℕ) : 0 < ∫ x, exp (s n * g x) ∂μ :=
      integral_pos_iff_support_of_nonneg (fun _ ↦ (exp_pos _).le) (hZ_int n) |>.mpr <| by
        have hsupp : Function.support (fun x ↦ exp (s n * g x)) = Set.univ :=
          Set.eq_univ_of_forall fun x ↦ (exp_pos _).ne'
        rw [hsupp, measure_univ]; exact zero_lt_one
    let M : ℝ := max 1 (exp (l * max r 0))
    have hquot_tend :
        Tendsto (fun n : ℕ ↦ ∫ x, (exp (s n * g x) - 1) / s n ∂μ)
          atTop (𝓝 (∫ x, g x ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ M * |g x|) ?_ ?_ ?_ ?_
      · intro n
        exact (((hZ_int n).sub (integrable_const 1)).div_const (s n)).aestronglyMeasurable
      · exact hg.abs.const_mul M
      · intro n
        exact .of_forall fun x ↦ by
          rw [Real.norm_eq_abs]
          exact abs_exp_mul_sub_one_div_le hl_pos.le (hs_pos n) (hs_le n) (hr x)
      · refine .of_forall fun x ↦ ?_
        have hderiv : HasDerivAt (fun t : ℝ ↦ exp (t * g x)) (g x) 0 := by
          have h1 := (hasDerivAt_id (0 : ℝ)).mul_const (g x)
          simpa using h1.exp
        have hslope := (hasDerivAt_iff_tendsto_slope.mp hderiv).comp <|
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_tend
            (.of_forall fun n ↦ (hs_pos n).ne')
        refine hslope.congr fun n ↦ ?_
        simp [slope_def_field]
    have hquot_eq (n : ℕ) :
        ∫ x, (exp (s n * g x) - 1) / s n ∂μ =
          ((∫ x, exp (s n * g x) ∂μ) - 1) / s n := by
      rw [integral_div, integral_sub (hZ_int n) (integrable_const 1), integral_const,
        probReal_univ, one_smul]
    have hZ_sub_div :
        Tendsto (fun n : ℕ ↦ ((∫ x, exp (s n * g x) ∂μ) - 1) / s n)
          atTop (𝓝 (∫ x, g x ∂μ)) :=
      hquot_tend.congr hquot_eq
    have hZ_tend_one : Tendsto (fun n : ℕ ↦ ∫ x, exp (s n * g x) ∂μ) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ s n * (((∫ x, exp (s n * g x) ∂μ) - 1) / s n))
          atTop (𝓝 (0 * ∫ x, g x ∂μ)) := hs_tend.mul hZ_sub_div
      rw [zero_mul] at h0
      have h1 : Tendsto (fun n : ℕ ↦ (∫ x, exp (s n * g x) ∂μ) - 1) atTop (𝓝 0) :=
        h0.congr fun n ↦ mul_div_cancel₀ _ (hs_pos n).ne'
      have h2 := h1.add (tendsto_const_nhds (x := (1 : ℝ)))
      rw [zero_add] at h2
      exact h2.congr fun n ↦ sub_add_cancel _ _
    have hlog_div :
        Tendsto (fun n : ℕ ↦ Real.log (∫ x, exp (s n * g x) ∂μ) / s n)
          atTop (𝓝 (∫ x, g x ∂μ)) := by
      have hslope_log : Tendsto (fun u : ℝ ↦ dslope Real.log 1 u) (𝓝 1) (𝓝 1) := by
        have hcont : ContinuousAt (dslope Real.log 1) 1 :=
          continuousAt_dslope_same.mpr (hasDerivAt_log one_ne_zero).differentiableAt
        simpa [dslope_same, (hasDerivAt_log one_ne_zero).deriv] using hcont.tendsto
      have hdslope_comp :
          Tendsto (fun n : ℕ ↦ dslope Real.log 1 (∫ x, exp (s n * g x) ∂μ))
            atTop (𝓝 1) := hslope_log.comp hZ_tend_one
      have hprod := hdslope_comp.mul hZ_sub_div
      rw [one_mul] at hprod
      refine hprod.congr fun n ↦ ?_
      set y := ∫ x, exp (s n * g x) ∂μ
      by_cases hy : y = 1
      · simp [hy]
      · rw [dslope_of_ne Real.log hy, slope_def_field, Real.log_one, sub_zero]
        have hyn : y - 1 ≠ 0 := sub_ne_zero.mpr hy
        field_simp
    have hlog_pow :
        Tendsto (fun n : ℕ ↦ ((2 ^ n : ℕ) : ℝ) * Real.log (∫ x, exp (s n * g x) ∂μ))
          atTop (𝓝 (l * ∫ x, g x ∂μ)) := by
      refine (tendsto_const_nhds (x := l).mul hlog_div).congr fun n ↦ ?_
      have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
      dsimp [s]
      rw [Nat.cast_pow, Nat.cast_ofNat]
      field_simp
    refine (continuous_exp.tendsto _).comp hlog_pow |>.congr fun n ↦ ?_
    simp only [Function.comp_apply, exp_nat_mul, exp_log (hZ_pos n), s]

end SmallScaleLimit

section AbstractPoincareConcentration

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

private lemma integrable_upperTrunc_of_integrable [IsFiniteMeasure μ] {F : E → ℝ}
    (hF : Integrable F μ) (r : ℝ) : Integrable (upperTrunc F r) μ := by
  refine (hF.norm.add (integrable_const |r|)).mono'
    (aemeasurable_upperTrunc hF.aemeasurable r).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, upperTrunc_apply]
  rcases le_total (F x) r with h | h
  · rw [min_eq_left h, ← Real.norm_eq_abs (F x)]
    exact le_add_of_nonneg_right (abs_nonneg r)
  · rw [min_eq_right h]
    exact le_add_of_nonneg_left (norm_nonneg (F x))

/-- **Abstract dyadic Laplace bound from Poincaré and carré-du-champ inequalities.**
Given an abstract gradient/carré-du-champ functional `Γ : (E → ℝ) → E → ℝ`, a probability measure
`μ`, nonnegative constants `C₀, C₃`, a bounded-above integrable observable `g` (`∀ x, g x ≤ r`),
and `0 ≤ l` with `l ^ 2 * C₀ * C₃ < 1`: if at every dyadic scale `s = l / 2 ^ k` the test function
`h_s(x) = exp (s * g x / 2)` satisfies the Poincaré inequality `Var_μ(h_s) ≤ C₀ * ∫ Γ h_s ∂μ` and
the carré-du-champ domination `∫ Γ h_s ∂μ ≤ s ^ 2 * C₃ * ∫ exp (s * g) ∂μ`, then
`∫ x, exp (l * g x) ∂μ ≤ dyadicConst (l ^ 2 * C₀ * C₃) * exp (l * ∫ x, g x ∂μ)`. -/
theorem integral_exp_le_dyadicConst_mul_exp_of_poincare [IsProbabilityMeasure μ]
    (Γ : (E → ℝ) → E → ℝ) {C₀ C₃ l r : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₃ : 0 ≤ C₃) (hl : 0 ≤ l) (hc : l ^ 2 * C₀ * C₃ < 1)
    {g : E → ℝ} (hg : Integrable g μ) (hr : ∀ x, g x ≤ r)
    (hpoincare : ∀ k : ℕ,
      variance (fun x ↦ exp ((l / 2 ^ k) * g x / 2)) μ ≤
        C₀ * ∫ x, Γ (fun y ↦ exp ((l / 2 ^ k) * g y / 2)) x ∂μ)
    (hgamma : ∀ k : ℕ,
      ∫ x, Γ (fun y ↦ exp ((l / 2 ^ k) * g y / 2)) x ∂μ ≤
        (l / 2 ^ k) ^ 2 * C₃ * ∫ x, exp ((l / 2 ^ k) * g x) ∂μ) :
    ∫ x, exp (l * g x) ∂μ ≤
      dyadicConst (l ^ 2 * C₀ * C₃) * exp (l * ∫ x, g x ∂μ) := by
  set c : ℝ := l ^ 2 * C₀ * C₃
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hmem (k : ℕ) : MemLp (fun x ↦ exp ((l / 2 ^ k) * g x / 2)) 2 μ := by
    have haesm : AEStronglyMeasurable (fun x ↦ exp ((l / 2 ^ k) * g x / 2)) μ :=
      (continuous_exp.comp (continuous_id.div_const 2)).comp_aestronglyMeasurable
        (hg.aestronglyMeasurable.const_mul (l / 2 ^ k))
    refine MemLp.of_bound haesm (exp ((l / 2 ^ k) * r / 2)) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr <| div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hr x) (by positivity)) zero_le_two
  have hstep (k : ℕ) :
      ∫ x, exp ((l / 2 ^ k) * g x) ∂μ ≤
        (1 - c / 4 ^ k)⁻¹ * (∫ x, exp ((l / 2 ^ (k + 1)) * g x) ∂μ) ^ 2 := by
    have hvar :
        variance (fun x ↦ exp ((l / 2 ^ k) * g x / 2)) μ =
          (∫ x, exp ((l / 2 ^ k) * g x) ∂μ) -
            (∫ x, exp ((l / 2 ^ (k + 1)) * g x) ∂μ) ^ 2 := by
      rw [variance_eq_sub (hmem k)]
      congr 1
      · refine integral_congr_ae (.of_forall fun x ↦ ?_)
        change exp ((l / 2 ^ k) * g x / 2) ^ 2 = exp ((l / 2 ^ k) * g x)
        rw [pow_two, Real.exp_half_mul_exp_half]
      · refine congrArg (· ^ 2) <| integral_congr_ae (.of_forall fun x ↦ ?_)
        change exp ((l / 2 ^ k) * g x / 2) = exp ((l / 2 ^ (k + 1)) * g x)
        congr 1
        rw [pow_succ]
        ring
    have hp := (hpoincare k).trans (mul_le_mul_of_nonneg_left (hgamma k) hC₀)
    rw [hvar] at hp
    have hcoeff : C₀ * ((l / 2 ^ k) ^ 2 * C₃ * ∫ x, exp ((l / 2 ^ k) * g x) ∂μ) =
        (c / 4 ^ k) * ∫ x, exp ((l / 2 ^ k) * g x) ∂μ := by
      dsimp [c]
      rw [div_pow, show ((2 : ℝ) ^ k) ^ 2 = 4 ^ k by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      ring
    rw [hcoeff] at hp
    have hpos : 0 < 1 - c / 4 ^ k := one_sub_div_four_pow_pos hc0 hc k
    rw [← div_eq_inv_mul, le_div_iff₀' hpos]
    linarith
  have hiter (n : ℕ) :
      ∫ x, exp (l * g x) ∂μ ≤
        dyadicFactor c n * (∫ x, exp ((l / 2 ^ n) * g x) ∂μ) ^ (2 ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hpow :
          (∫ x, exp ((l / 2 ^ n) * g x) ∂μ) ^ (2 ^ n) ≤
            ((1 - c / 4 ^ n)⁻¹) ^ (2 ^ n) *
              (∫ x, exp ((l / 2 ^ (n + 1)) * g x) ∂μ) ^ (2 ^ (n + 1)) := by
        have hnn : 0 ≤ ∫ x, exp ((l / 2 ^ n) * g x) ∂μ :=
          integral_nonneg fun _ ↦ (exp_pos _).le
        exact (pow_le_pow_left₀ hnn (hstep n) (2 ^ n)).trans_eq
          (by rw [mul_pow, ← pow_mul, ← pow_succ'])
      calc ∫ x, exp (l * g x) ∂μ
          ≤ dyadicFactor c n * (∫ x, exp ((l / 2 ^ n) * g x) ∂μ) ^ (2 ^ n) := ih
        _ ≤ dyadicFactor c n *
              (((1 - c / 4 ^ n)⁻¹) ^ (2 ^ n) *
                (∫ x, exp ((l / 2 ^ (n + 1)) * g x) ∂μ) ^ (2 ^ (n + 1))) :=
            mul_le_mul_of_nonneg_left hpow (dyadicFactor_pos hc0 hc n).le
        _ = dyadicFactor c (n + 1) *
              (∫ x, exp ((l / 2 ^ (n + 1)) * g x) ∂μ) ^ (2 ^ (n + 1)) := by
            rw [dyadicFactor_succ]; ring
  have hseq (n : ℕ) :
      ∫ x, exp (l * g x) ∂μ ≤
        dyadicConst c * (∫ x, exp ((l / 2 ^ n) * g x) ∂μ) ^ (2 ^ n) :=
    (hiter n).trans <| mul_le_mul_of_nonneg_right
      (dyadicFactor_le_dyadicConst hc0 hc n)
      (pow_nonneg (integral_nonneg fun _ ↦ (exp_pos _).le) _)
  exact ge_of_tendsto
    (tendsto_const_nhds.mul (tendsto_integral_exp_div_two_pow_pow_two_pow hg hr hl))
    (.of_forall hseq)

/-- **Upper-tail concentration via upper truncation and dyadic Poincaré iteration.**
For a probability measure `μ`, integrable `F : E → ℝ`, threshold `r`, and `0 < l` with
`l ^ 2 * C₀ * C₃ < 1`, if `g = upperTrunc F r` satisfies the dyadic Poincaré and carré-du-champ
hypotheses at scales `l / 2 ^ k`, then
`μ.real {x | r < F x} ≤ dyadicConst (l ^ 2 * C₀ * C₃) * exp (l * ∫ x, F x ∂μ) * exp (-l * r)`. -/
theorem measureReal_gt_le_dyadicConst_mul_exp [IsProbabilityMeasure μ]
    (Γ : (E → ℝ) → E → ℝ) {C₀ C₃ l r : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₃ : 0 ≤ C₃) (hl : 0 < l) (hc : l ^ 2 * C₀ * C₃ < 1)
    {F : E → ℝ} (hF : Integrable F μ)
    (hpoincare : ∀ k : ℕ,
      variance (fun x ↦ exp ((l / 2 ^ k) * upperTrunc F r x / 2)) μ ≤
        C₀ * ∫ x, Γ (fun y ↦ exp ((l / 2 ^ k) * upperTrunc F r y / 2)) x ∂μ)
    (hgamma : ∀ k : ℕ,
      ∫ x, Γ (fun y ↦ exp ((l / 2 ^ k) * upperTrunc F r y / 2)) x ∂μ ≤
        (l / 2 ^ k) ^ 2 * C₃ * ∫ x, exp ((l / 2 ^ k) * upperTrunc F r x) ∂μ) :
    μ.real {x | r < F x} ≤
      dyadicConst (l ^ 2 * C₀ * C₃) * exp (l * ∫ x, F x ∂μ) * exp (-l * r) := by
  have hg_int : Integrable (upperTrunc F r) μ := integrable_upperTrunc_of_integrable hF r
  have hlap :
      ∫ x, exp (l * upperTrunc F r x) ∂μ ≤
        dyadicConst (l ^ 2 * C₀ * C₃) * exp (l * ∫ x, upperTrunc F r x ∂μ) :=
    integral_exp_le_dyadicConst_mul_exp_of_poincare Γ hC₀ hC₃ hl.le hc hg_int
      (upperTrunc_le_right F r) hpoincare hgamma
  have hint_le : ∫ x, upperTrunc F r x ∂μ ≤ ∫ x, F x ∂μ :=
    integral_mono hg_int hF (upperTrunc_le_left F r)
  have hexp_int : Integrable (fun x ↦ exp (l * upperTrunc F r x)) μ :=
    integrable_exp_mul_of_le_const hg_int hl.le (upperTrunc_le_right F r)
  have hsub : {x : E | r < F x} ⊆ {x : E | exp (l * r) ≤ exp (l * upperTrunc F r x)} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    rw [upperTrunc_eq_right hx.le]
  have hmarkov :
      exp (l * r) * μ.real {x | exp (l * r) ≤ exp (l * upperTrunc F r x)} ≤
        ∫ x, exp (l * upperTrunc F r x) ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ (exp_pos _).le) hexp_int (exp (l * r))
  have htail :
      μ.real {x | r < F x} ≤ (∫ x, exp (l * upperTrunc F r x) ∂μ) * exp (-l * r) := by
    have hmono : μ.real {x | r < F x} ≤
        μ.real {x | exp (l * r) ≤ exp (l * upperTrunc F r x)} :=
      measureReal_mono hsub (measure_ne_top μ _)
    have hmul :
        exp (l * r) * μ.real {x | r < F x} ≤ ∫ x, exp (l * upperTrunc F r x) ∂μ :=
      (mul_le_mul_of_nonneg_left hmono (exp_pos _).le).trans hmarkov
    have hneg : exp (-l * r) = (exp (l * r))⁻¹ := by rw [← exp_neg]; congr 1; ring
    rw [hneg, ← div_eq_mul_inv, le_div_iff₀' (exp_pos (l * r))]
    exact hmul
  have hc0 : 0 ≤ l ^ 2 * C₀ * C₃ := by positivity
  calc μ.real {x | r < F x}
      ≤ (∫ x, exp (l * upperTrunc F r x) ∂μ) * exp (-l * r) := htail
    _ ≤ (dyadicConst (l ^ 2 * C₀ * C₃) * exp (l * ∫ x, upperTrunc F r x ∂μ)) * exp (-l * r) :=
        mul_le_mul_of_nonneg_right hlap (exp_pos _).le
    _ ≤ (dyadicConst (l ^ 2 * C₀ * C₃) * exp (l * ∫ x, F x ∂μ)) * exp (-l * r) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hint_le hl.le))
            (dyadicConst_pos hc0 hc).le)
          (exp_pos _).le

/-- **Untruncated exponential integrability and Laplace bound via monotone convergence.**
If `upperTrunc F (n : ℝ)` satisfies the dyadic Poincaré and carré-du-champ hypotheses at every
integer truncation level `n : ℕ` and dyadic scale `l / 2 ^ k`, then `exp (l * F)` is `μ`-integrable
and satisfies `∫ x, exp (l * F x) ∂μ ≤ dyadicConst (l ^ 2 * C₀ * C₃) * exp (l * ∫ x, F x ∂μ)`. -/
theorem integrable_exp_and_integral_exp_le_of_poincare_dyadic [IsProbabilityMeasure μ]
    (Γ : (E → ℝ) → E → ℝ) {C₀ C₃ l : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₃ : 0 ≤ C₃) (hl : 0 ≤ l) (hc : l ^ 2 * C₀ * C₃ < 1)
    {F : E → ℝ} (hF : Integrable F μ)
    (hpoincare : ∀ n k : ℕ,
      variance (fun x ↦ exp ((l / 2 ^ k) * upperTrunc F (n : ℝ) x / 2)) μ ≤
        C₀ * ∫ x, Γ (fun y ↦ exp ((l / 2 ^ k) * upperTrunc F (n : ℝ) y / 2)) x ∂μ)
    (hgamma : ∀ n k : ℕ,
      ∫ x, Γ (fun y ↦ exp ((l / 2 ^ k) * upperTrunc F (n : ℝ) y / 2)) x ∂μ ≤
        (l / 2 ^ k) ^ 2 * C₃ * ∫ x, exp ((l / 2 ^ k) * upperTrunc F (n : ℝ) x) ∂μ) :
    Integrable (fun x ↦ exp (l * F x)) μ ∧
      ∫ x, exp (l * F x) ∂μ ≤
        dyadicConst (l ^ 2 * C₀ * C₃) * exp (l * ∫ x, F x ∂μ) := by
  have hc0 : 0 ≤ l ^ 2 * C₀ * C₃ := by positivity
  set B : ℝ := dyadicConst (l ^ 2 * C₀ * C₃) * exp (l * ∫ x, F x ∂μ)
  have hB_pos : 0 < B := mul_pos (dyadicConst_pos hc0 hc) (exp_pos _)
  have hgn_int (n : ℕ) : Integrable (upperTrunc F (n : ℝ)) μ :=
    integrable_upperTrunc_of_integrable hF (n : ℝ)
  have hlap_n (n : ℕ) : ∫ x, exp (l * upperTrunc F (n : ℝ) x) ∂μ ≤ B := by
    have h1 := integral_exp_le_dyadicConst_mul_exp_of_poincare Γ hC₀ hC₃ hl hc (hgn_int n)
      (upperTrunc_le_right F (n : ℝ)) (hpoincare n) (hgamma n)
    have h2 : ∫ x, upperTrunc F (n : ℝ) x ∂μ ≤ ∫ x, F x ∂μ :=
      integral_mono (hgn_int n) hF (upperTrunc_le_left F (n : ℝ))
    exact h1.trans <| mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h2 hl))
      (dyadicConst_pos hc0 hc).le
  have hexp_n_int (n : ℕ) : Integrable (fun x ↦ exp (l * upperTrunc F (n : ℝ) x)) μ :=
    integrable_exp_mul_of_le_const (hgn_int n) hl (upperTrunc_le_right F (n : ℝ))
  have hmono_fn :
      Monotone (fun n : ℕ ↦ fun x : E ↦ ENNReal.ofReal (exp (l * upperTrunc F (n : ℝ) x))) := by
    intro m n hmn x
    exact ENNReal.ofReal_le_ofReal <| exp_le_exp.mpr <|
      mul_le_mul_of_nonneg_left (min_le_min_left (F x) (Nat.cast_le.mpr hmn)) hl
  have hsup_eq :
      (fun x : E ↦ ENNReal.ofReal (exp (l * F x))) =
        fun x : E ↦ ⨆ n : ℕ, ENNReal.ofReal (exp (l * upperTrunc F (n : ℝ) x)) := by
    funext x
    have htend :
        Tendsto (fun n : ℕ ↦ ENNReal.ofReal (exp (l * upperTrunc F (n : ℝ) x)))
          atTop (𝓝 (ENNReal.ofReal (exp (l * F x)))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((continuous_exp.tendsto _).comp (tendsto_const_nhds.mul (tendsto_upperTrunc_nat F x)))
    exact (tendsto_nhds_unique htend (tendsto_atTop_iSup fun m n hmn ↦ hmono_fn hmn x))
  have hae_meas (n : ℕ) :
      AEMeasurable (fun x : E ↦ ENNReal.ofReal (exp (l * upperTrunc F (n : ℝ) x))) μ :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable <|
      continuous_exp.measurable.comp_aemeasurable <|
        (aemeasurable_upperTrunc hF.aemeasurable (n : ℝ)).const_mul l
  have hlint_le : ∫⁻ x, ENNReal.ofReal (exp (l * F x)) ∂μ ≤ ENNReal.ofReal B := by
    rw [hsup_eq, lintegral_iSup' hae_meas (.of_forall fun x m n hmn ↦ hmono_fn hmn x)]
    refine iSup_le fun n ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hexp_n_int n) (.of_forall fun _ ↦ (exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (hlap_n n)
  have hint_F : Integrable (fun x ↦ exp (l * F x)) μ :=
    (integrable_toReal_of_lintegral_ne_top
      (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        (continuous_exp.measurable.comp_aemeasurable (hF.aemeasurable.const_mul l)))
      (hlint_le.trans_lt ENNReal.ofReal_lt_top).ne).congr
      (.of_forall fun _ ↦ ENNReal.toReal_ofReal (exp_pos _).le)
  refine ⟨hint_F, (ENNReal.ofReal_le_ofReal_iff hB_pos.le).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hint_F (.of_forall fun _ ↦ (exp_pos _).le)]

/-- **Abstract integral-preserving / Jensen operator concentration.**
Suppose `P : (E → ℝ) → E → ℝ` preserves `μ`-integrals on `exp (l * F)` and satisfies the pointwise
Jensen inequality `exp (l * P F x) ≤ P (fun y ↦ exp (l * F y)) x`. Combining this with the
untruncated dyadic Poincaré Laplace bound for `F` yields
`μ.real {x | r < P F x} ≤ dyadicConst (l ^ 2 * C₀ * C₃) * exp (l * ∫ x, F x ∂μ) * exp (-l * r)`. -/
theorem measureReal_op_gt_le_dyadicConst_mul_exp [IsProbabilityMeasure μ]
    (Γ : (E → ℝ) → E → ℝ) (P : (E → ℝ) → E → ℝ) {C₀ C₃ l r : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₃ : 0 ≤ C₃) (hl : 0 < l) (hc : l ^ 2 * C₀ * C₃ < 1)
    {F : E → ℝ} (hF : Integrable F μ)
    (hpoincare : ∀ n k : ℕ,
      variance (fun x ↦ exp ((l / 2 ^ k) * upperTrunc F (n : ℝ) x / 2)) μ ≤
        C₀ * ∫ x, Γ (fun y ↦ exp ((l / 2 ^ k) * upperTrunc F (n : ℝ) y / 2)) x ∂μ)
    (hgamma : ∀ n k : ℕ,
      ∫ x, Γ (fun y ↦ exp ((l / 2 ^ k) * upperTrunc F (n : ℝ) y / 2)) x ∂μ ≤
        (l / 2 ^ k) ^ 2 * C₃ * ∫ x, exp ((l / 2 ^ k) * upperTrunc F (n : ℝ) x) ∂μ)
    (hP_int : Integrable (P (fun y ↦ exp (l * F y))) μ)
    (hP_pres : ∫ x, P (fun y ↦ exp (l * F y)) x ∂μ = ∫ x, exp (l * F x) ∂μ)
    (hP_jensen : ∀ x, exp (l * P F x) ≤ P (fun y ↦ exp (l * F y)) x) :
    μ.real {x | r < P F x} ≤
      dyadicConst (l ^ 2 * C₀ * C₃) * exp (l * ∫ x, F x ∂μ) * exp (-l * r) := by
  obtain ⟨_, hlap⟩ :=
    integrable_exp_and_integral_exp_le_of_poincare_dyadic Γ hC₀ hC₃ hl.le hc hF hpoincare hgamma
  have hP_nn : ∀ x, 0 ≤ P (fun y ↦ exp (l * F y)) x :=
    fun x ↦ (exp_pos _).le.trans (hP_jensen x)
  have hsub : {x : E | r < P F x} ⊆ {x : E | exp (l * r) ≤ P (fun y ↦ exp (l * F y)) x} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.le hl.le)).trans (hP_jensen x)
  have hmarkov :
      exp (l * r) * μ.real {x | exp (l * r) ≤ P (fun y ↦ exp (l * F y)) x} ≤
        ∫ x, P (fun y ↦ exp (l * F y)) x ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (.of_forall hP_nn) hP_int (exp (l * r))
  have hmono : μ.real {x | r < P F x} ≤
      μ.real {x | exp (l * r) ≤ P (fun y ↦ exp (l * F y)) x} :=
    measureReal_mono hsub (measure_ne_top μ _)
  have hmul : exp (l * r) * μ.real {x | r < P F x} ≤ ∫ x, exp (l * F x) ∂μ := by
    rw [← hP_pres]
    exact (mul_le_mul_of_nonneg_left hmono (exp_pos _).le).trans hmarkov
  have hneg : exp (-l * r) = (exp (l * r))⁻¹ := by rw [← exp_neg]; congr 1; ring
  rw [hneg, ← div_eq_mul_inv, le_div_iff₀' (exp_pos (l * r))]
  exact hmul.trans hlap

end AbstractPoincareConcentration

/-! ### 4. Non-Vacuity and Sharpness Witnesses on `Bool` -/

section Witnesses

private noncomputable def fairBoolMeasure : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private lemma integral_fairBoolMeasure (f : Bool → ℝ) :
    ∫ x, f x ∂fairBoolMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have h := integral_bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩ f
  change ∫ x, f x ∂bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩ = _
  rw [h]
  norm_num

private lemma isProbabilityMeasure_fairBoolMeasure :
    IsProbabilityMeasure fairBoolMeasure := by
  dsimp [fairBoolMeasure]; infer_instance

/-- **Non-vacuity and separation witness for `tripleBarNorm` on `Bool`.**
Under the fair Bernoulli measure `μ` on the nontrivial carrier `Bool`, the indicator `1_{true}`
has exact `tripleBarNorm μ (fun b ↦ if b then 1 else 0) = 1` (witnessing `> 0`), while the zero
function has `tripleBarNorm μ 0 = 0` (witnessing `¬ (1 ≤ tripleBarNorm μ 0)`). -/
theorem exists_nontrivial_tripleBarNorm_witness :
    ∃ (E : Type) (_ : MeasurableSpace E) (_ : Nontrivial E) (μ : Measure E)
      (h₁ h₂ : E → ℝ),
      IsProbabilityMeasure μ ∧
      tripleBarNorm μ h₁ = 1 ∧
      tripleBarNorm μ h₂ = 0 ∧
      tripleBarNorm μ h₁ ≠ tripleBarNorm μ h₂ := by
  have h1 : tripleBarNorm fairBoolMeasure (fun b ↦ if b then 1 else 0) = 1 := by
    apply le_antisymm
    · exact tripleBarNorm_le_of_ae_le zero_le_one
        (.of_forall fun b ↦ by cases b <;> norm_num)
    · have hbdd : BddAbove
          ((fun g : Bool → ℝ ↦ ∫ x, (if x then (1 : ℝ) else 0) * g x ∂fairBoolMeasure) ''
            tripleBarTestSet fairBoolMeasure) :=
        bddAbove_tripleBarNorm_image_of_ae_le zero_le_one
          (.of_forall fun b ↦ by cases b <;> norm_num)
      let g₀ : Bool → ℝ := fun b ↦ if b then 2 else 0
      have hg₀_mem : g₀ ∈ tripleBarTestSet fairBoolMeasure := by
        refine ⟨fun b ↦ by cases b <;> norm_num [g₀],
          integrable_bernoulliMeasure true false _ g₀, ?_⟩
        rw [integral_fairBoolMeasure]; norm_num [g₀]
      have hg₀_val :
          ∫ x, (if x then (1 : ℝ) else 0) * g₀ x ∂fairBoolMeasure = 1 := by
        rw [integral_fairBoolMeasure]; norm_num [g₀]
      rw [tripleBarNorm_def]
      exact le_csSup hbdd ⟨g₀, hg₀_mem, hg₀_val⟩
  have h2 : tripleBarNorm fairBoolMeasure (fun _ ↦ 0) = 0 := by
    apply le_antisymm
    · exact tripleBarNorm_le_of_ae_le le_rfl (.of_forall fun _ ↦ le_rfl)
    · exact tripleBarNorm_nonneg _ _
  exact ⟨Bool, inferInstance, inferInstance, fairBoolMeasure,
    (fun b ↦ if b then 1 else 0), (fun _ ↦ 0), isProbabilityMeasure_fairBoolMeasure,
    h1, h2, by rw [h1, h2]; norm_num⟩

/-- **Positive and strict-separation witness for `dyadicConst`.**
At `c = 0`, `dyadicConst 0 = 1`; at `c = 1 / 2`, `2 ≤ dyadicConst (1 / 2) ≤ exp 2`
(strictly exceeding `1`). -/
theorem exists_nontrivial_dyadicConst_witness :
    dyadicConst 0 = 1 ∧ 2 ≤ dyadicConst (1 / 2) ∧ dyadicConst (1 / 2) ≤ exp 2 := by
  refine ⟨?_, ?_, ?_⟩
  · apply le_antisymm
    · simpa using dyadicConst_le_exp (c := 0) le_rfl zero_lt_one
    · exact one_le_dyadicConst le_rfl zero_lt_one
  · have h1 := dyadicFactor_le_dyadicConst (c := 1 / 2) (by norm_num) (by norm_num) 1
    have hval : dyadicFactor (1 / 2) 1 = 2 := by
      rw [dyadicFactor_succ, dyadicFactor_zero]; norm_num
    linarith
  · have h := dyadicConst_le_exp (c := 1 / 2) (by norm_num) (by norm_num)
    have harg : 2 * (1 / 2 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
    rwa [harg] at h

/-- **Nontrivial witness for abstract dyadic Poincaré concentration on `Bool`.**
On `Bool` equipped with the fair Bernoulli probability measure `μ`, the discrete carré-du-champ
`Γ h x = (h true - h false) ^ 2 / 4` satisfies the exact Poincaré identity `Var_μ(h) = ∫ Γ h ∂μ`
(`C₀ = 1`) and `∫ Γ (exp (s * g / 2)) ∂μ ≤ (s ^ 2 / 4) * ∫ exp (s * g) ∂μ` for the indicator
observable `g(true) = 1, g(false) = 0` (`C₃ = 1 / 4`), yielding an active nontrivial instance of
`integral_exp_le_dyadicConst_mul_exp_of_poincare` at `l = 1` (`c = 1 / 4 < 1`), while the zero
carré-du-champ fails Poincaré for `g` at every `C₀ : ℝ`. -/
theorem exists_nontrivial_abstract_poincare_dyadic_witness :
    ∃ (E : Type) (_ : MeasurableSpace E) (_ : Nontrivial E) (μ : Measure E)
      (Γ : (E → ℝ) → E → ℝ) (g : E → ℝ),
      IsProbabilityMeasure μ ∧
      Integrable g μ ∧
      (∀ x, g x ≤ 1) ∧
      (∀ k : ℕ,
        variance (fun x ↦ exp ((1 / 2 ^ k) * g x / 2)) μ ≤
          1 * ∫ x, Γ (fun y ↦ exp ((1 / 2 ^ k) * g y / 2)) x ∂μ) ∧
      (∀ k : ℕ,
        ∫ x, Γ (fun y ↦ exp ((1 / 2 ^ k) * g y / 2)) x ∂μ ≤
          (1 / 2 ^ k) ^ 2 * (1 / 4) * ∫ x, exp ((1 / 2 ^ k) * g x) ∂μ) ∧
      ∫ x, exp (1 * g x) ∂μ ≤ dyadicConst (1 ^ 2 * 1 * (1 / 4)) * exp (1 * ∫ x, g x ∂μ) ∧
      (∀ C₀ : ℝ, ¬ (variance g μ ≤ C₀ * ∫ _ : E, (0 : ℝ) ∂μ)) := by
  let μ := fairBoolMeasure
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_fairBoolMeasure
  let Γ : (Bool → ℝ) → Bool → ℝ := fun h _ ↦ (h true - h false) ^ 2 / 4
  let g : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hg_int : Integrable g μ := integrable_bernoulliMeasure true false _ g
  have hvar_eq (h : Bool → ℝ) : variance h μ = (h true - h false) ^ 2 / 4 := by
    have hL2 : MemLp h 2 μ :=
      MemLp.of_bound (Measurable.aestronglyMeasurable (by fun_prop))
        (max |h true| |h false|) (.of_forall fun b ↦ by rw [Real.norm_eq_abs]; cases b <;> simp)
    rw [variance_eq_sub hL2]
    change (∫ x, h x ^ 2 ∂μ) - (∫ x, h x ∂μ) ^ 2 = (h true - h false) ^ 2 / 4
    rw [integral_fairBoolMeasure, integral_fairBoolMeasure]; ring
  have hpoinc (k : ℕ) :
      variance (fun x ↦ exp ((1 / 2 ^ k) * g x / 2)) μ ≤
        1 * ∫ x, Γ (fun y ↦ exp ((1 / 2 ^ k) * g y / 2)) x ∂μ := by
    rw [hvar_eq, integral_fairBoolMeasure]; dsimp [Γ]; linarith
  have hgam (k : ℕ) :
      ∫ x, Γ (fun y ↦ exp ((1 / 2 ^ k) * g y / 2)) x ∂μ ≤
        (1 / 2 ^ k) ^ 2 * (1 / 4) * ∫ x, exp ((1 / 2 ^ k) * g x) ∂μ := by
    set s : ℝ := 1 / 2 ^ k
    have hs : 0 ≤ s := by dsimp [s]; positivity
    rw [integral_fairBoolMeasure, integral_fairBoolMeasure]; dsimp [Γ, g]
    have hdiff := exp_half_sub_exp_half_sq_le hs 1 0
    simp only [max_eq_left zero_le_one, mul_one, mul_zero, sub_zero, one_pow, mul_one] at hdiff
    have hcomb : (1 / 2 : ℝ) * ((exp (s / 2) - exp 0) ^ 2 / 4) +
        (1 / 2 : ℝ) * ((exp (s / 2) - exp 0) ^ 2 / 4) = (exp (s / 2) - exp 0) ^ 2 / 4 := by ring
    rw [show s * (0 : ℝ) / 2 = 0 by ring, show s * (1 : ℝ) = s by ring,
      show s * (0 : ℝ) = 0 by ring, hcomb]
    have hRHS : (exp (s / 2) - exp 0) ^ 2 / 4 ≤ (s ^ 2 / 16) * exp s := by linarith
    have hgoal : (s ^ 2 / 16) * exp s ≤ s ^ 2 * (1 / 4) * ((1 / 2) * exp s + (1 / 2) * exp 0) := by
      have : s ^ 2 * (1 / 4) * ((1 / 2) * exp s + (1 / 2) * exp 0) =
          (s ^ 2 / 8) * (exp s + exp 0) := by ring
      rw [this]; nlinarith [sq_nonneg s, exp_pos s, exp_pos (0 : ℝ)]
    exact hRHS.trans hgoal
  have hneg : ∀ C₀ : ℝ, ¬ (variance g μ ≤ C₀ * ∫ _ : Bool, (0 : ℝ) ∂μ) := by
    intro C₀ hfail
    rw [hvar_eq] at hfail; simp [g] at hfail; norm_num at hfail
  have hconc := integral_exp_le_dyadicConst_mul_exp_of_poincare (μ := μ) (r := 1) Γ
    zero_le_one (by norm_num) zero_le_one (by norm_num) hg_int
    (fun b ↦ by cases b <;> norm_num [g]) hpoinc hgam
  exact ⟨Bool, inferInstance, inferInstance, μ, Γ, g, hprob, hg_int,
    (fun b ↦ by cases b <;> norm_num [g]), hpoinc, hgam, hconc, hneg⟩

end Witnesses

end ProbabilityTheory
