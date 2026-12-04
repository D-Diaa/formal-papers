module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Stretched-Exponential Integrability, Product Hölder, and Weighted `L^q`-Average Stability

Stretched-exponential (Orlicz `ψ_γ` / sub-Weibull) stochastic integrability
`∫ exp(C⁻¹ * |X| ^ γ) ∂P ≤ 2`, rescaling from finite stretched-exponential moments, elementary
closure properties, polynomial and `L²` moment bounds, the stretched-exponential product Hölder
inequality, and uniform weighted `L^q`-average stability independent of index-set cardinality.

All results are proved under standard Lean axioms.

## Main declarations

* `HasFiniteStretchedExpMoment`, `hasFiniteStretchedExpMoment_def`,
  `hasFiniteStretchedExpMoment_iff`, `.hasStretchedExpMoment_of_integral_le`,
  `.exists_hasStretchedExpMoment`.
* `HasStretchedExpMoment`, `hasStretchedExpMoment_def`, `hasStretchedExpMoment_iff`,
  `hasStretchedExpMoment_iff_div_rpow`, `IsStretchedExpBounded`, `isStretchedExpBounded_def`,
  `isStretchedExpBounded_iff`.
* `HasStretchedExpMoment.mono_scale`, `.mono_gamma`, `.mono_abs`, `.congr_ae`,
  `hasStretchedExpMoment_zero`, `hasStretchedExpMoment_const`, `isStretchedExpBounded_const`,
  `.neg`, `.const_mul_exact`, `.const_mul`, `.integrable_abs_rpow`, `.integral_abs_rpow_le`,
  `.integral_sq_le`, `.memLp_two`, `.add`, `IsStretchedExpBounded.add`.
* `HasStretchedExpMoment.mul`, `.mul_one`, `stretchedExp_holder`, `IsStretchedExpBounded.mul`.
* `hasStretchedExpMoment_weighted_lp_avg_of_le`, `hasStretchedExpMoment_weighted_lp_avg`,
  `hasStretchedExpMoment_weighted_lp_avg_of_sum_le`.
* `hasStretchedExpMoment_bool_witness`, `not_isStretchedExpBounded_nat_exp_witness`.
-/

public section
noncomputable section

open Filter MeasureTheory Set Real
open scoped ENNReal NNReal Nat Topology BigOperators

namespace ProbabilityTheory

/-! ### 1. Stretched-exponential moment predicates -/

section Predicates

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Finite stretched-exponential moment of exponent `γ > 0` and scale `C > 0`:
`exp (C⁻¹ * |X| ^ γ)` is `P`-integrable. -/
def HasFiniteStretchedExpMoment (P : Measure Ω) (γ C : ℝ) (X : Ω → ℝ) : Prop :=
  0 < γ ∧ 0 < C ∧ Integrable (fun ω ↦ Real.exp (C⁻¹ * |X ω| ^ γ)) P

/-- Unfolding identity for `HasFiniteStretchedExpMoment`. -/
theorem hasFiniteStretchedExpMoment_def (P : Measure Ω) (γ C : ℝ) (X : Ω → ℝ) :
    HasFiniteStretchedExpMoment P γ C X =
      (0 < γ ∧ 0 < C ∧ Integrable (fun ω ↦ Real.exp (C⁻¹ * |X ω| ^ γ)) P) := by rfl

/-- Characterization of `HasFiniteStretchedExpMoment`. -/
theorem hasFiniteStretchedExpMoment_iff (P : Measure Ω) (γ C : ℝ) (X : Ω → ℝ) :
    HasFiniteStretchedExpMoment P γ C X ↔
      0 < γ ∧ 0 < C ∧ Integrable (fun ω ↦ Real.exp (C⁻¹ * |X ω| ^ γ)) P := by rfl

/-- Stretched-exponential stochastic integrability of exponent `γ > 0` and scale `C > 0`:
`exp (C⁻¹ * |X| ^ γ)` is `P`-integrable with integral at most `2`. -/
def HasStretchedExpMoment (P : Measure Ω) (γ C : ℝ) (X : Ω → ℝ) : Prop :=
  0 < γ ∧ 0 < C ∧ Integrable (fun ω ↦ Real.exp (C⁻¹ * |X ω| ^ γ)) P ∧
    ∫ ω, Real.exp (C⁻¹ * |X ω| ^ γ) ∂P ≤ 2

/-- Unfolding identity for `HasStretchedExpMoment`. -/
theorem hasStretchedExpMoment_def (P : Measure Ω) (γ C : ℝ) (X : Ω → ℝ) :
    HasStretchedExpMoment P γ C X =
      (0 < γ ∧ 0 < C ∧ Integrable (fun ω ↦ Real.exp (C⁻¹ * |X ω| ^ γ)) P ∧
        ∫ ω, Real.exp (C⁻¹ * |X ω| ^ γ) ∂P ≤ 2) := by rfl

/-- Characterization of `HasStretchedExpMoment`. -/
theorem hasStretchedExpMoment_iff (P : Measure Ω) (γ C : ℝ) (X : Ω → ℝ) :
    HasStretchedExpMoment P γ C X ↔
      0 < γ ∧ 0 < C ∧ Integrable (fun ω ↦ Real.exp (C⁻¹ * |X ω| ^ γ)) P ∧
        ∫ ω, Real.exp (C⁻¹ * |X ω| ^ γ) ∂P ≤ 2 := by rfl

/-- `X` is stretched-exponentially bounded of exponent `γ` under `P` if it satisfies
`HasStretchedExpMoment P γ C X` for some scale `C`. -/
def IsStretchedExpBounded (P : Measure Ω) (γ : ℝ) (X : Ω → ℝ) : Prop :=
  ∃ C : ℝ, HasStretchedExpMoment P γ C X

/-- Unfolding identity for `IsStretchedExpBounded`. -/
theorem isStretchedExpBounded_def (P : Measure Ω) (γ : ℝ) (X : Ω → ℝ) :
    IsStretchedExpBounded P γ X = (∃ C : ℝ, HasStretchedExpMoment P γ C X) := by rfl

/-- Characterization of `IsStretchedExpBounded`. -/
theorem isStretchedExpBounded_iff (P : Measure Ω) (γ : ℝ) (X : Ω → ℝ) :
    IsStretchedExpBounded P γ X ↔ ∃ C : ℝ, HasStretchedExpMoment P γ C X := by rfl

lemma HasFiniteStretchedExpMoment.gamma_pos {P : Measure Ω} {γ C : ℝ} {X : Ω → ℝ}
    (h : HasFiniteStretchedExpMoment P γ C X) : 0 < γ := h.1

lemma HasFiniteStretchedExpMoment.scale_pos {P : Measure Ω} {γ C : ℝ} {X : Ω → ℝ}
    (h : HasFiniteStretchedExpMoment P γ C X) : 0 < C := h.2.1

lemma HasFiniteStretchedExpMoment.integrable_exp {P : Measure Ω} {γ C : ℝ} {X : Ω → ℝ}
    (h : HasFiniteStretchedExpMoment P γ C X) :
    Integrable (fun ω ↦ Real.exp (C⁻¹ * |X ω| ^ γ)) P := h.2.2

lemma HasFiniteStretchedExpMoment.aemeasurable_abs {P : Measure Ω} {γ C : ℝ} {X : Ω → ℝ}
    (h : HasFiniteStretchedExpMoment P γ C X) : AEMeasurable (fun ω ↦ |X ω|) P := by
  have hlog : AEMeasurable (fun ω ↦ C⁻¹ * |X ω| ^ γ) P := by
    refine (Real.measurable_log.comp_aemeasurable h.integrable_exp.aemeasurable).congr
      (Filter.Eventually.of_forall fun ω ↦ by simp)
  have hpow : AEMeasurable (fun ω ↦ |X ω| ^ γ) P := by
    refine (hlog.const_mul C).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    field_simp [h.scale_pos.ne']
  refine ((measurable_id.pow_const γ⁻¹).comp_aemeasurable hpow).congr
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Function.comp_apply, id_eq]
  rw [← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ h.gamma_pos.ne', Real.rpow_one]

lemma HasStretchedExpMoment.gamma_pos {P : Measure Ω} {γ C : ℝ} {X : Ω → ℝ}
    (h : HasStretchedExpMoment P γ C X) : 0 < γ := h.1

lemma HasStretchedExpMoment.scale_pos {P : Measure Ω} {γ C : ℝ} {X : Ω → ℝ}
    (h : HasStretchedExpMoment P γ C X) : 0 < C := h.2.1

lemma HasStretchedExpMoment.integrable_exp {P : Measure Ω} {γ C : ℝ} {X : Ω → ℝ}
    (h : HasStretchedExpMoment P γ C X) :
    Integrable (fun ω ↦ Real.exp (C⁻¹ * |X ω| ^ γ)) P := h.2.2.1

lemma HasStretchedExpMoment.integral_exp_le {P : Measure Ω} {γ C : ℝ} {X : Ω → ℝ}
    (h : HasStretchedExpMoment P γ C X) :
    ∫ ω, Real.exp (C⁻¹ * |X ω| ^ γ) ∂P ≤ 2 := h.2.2.2

lemma HasStretchedExpMoment.hasFiniteStretchedExpMoment {P : Measure Ω} {γ C : ℝ} {X : Ω → ℝ}
    (h : HasStretchedExpMoment P γ C X) : HasFiniteStretchedExpMoment P γ C X :=
  ⟨h.gamma_pos, h.scale_pos, h.integrable_exp⟩

lemma HasStretchedExpMoment.aemeasurable_abs {P : Measure Ω} {γ C : ℝ} {X : Ω → ℝ}
    (h : HasStretchedExpMoment P γ C X) : AEMeasurable (fun ω ↦ |X ω|) P :=
  h.hasFiniteStretchedExpMoment.aemeasurable_abs

private lemma aestronglyMeasurable_exp_rpow {P : Measure Ω} {X : Ω → ℝ} (γ c : ℝ)
    (hX : AEMeasurable (fun ω ↦ |X ω|) P) :
    AEStronglyMeasurable (fun ω ↦ Real.exp (c * |X ω| ^ γ)) P :=
  ((Real.measurable_exp.comp ((measurable_id.pow_const γ).const_mul c)).comp_aemeasurable hX)
    |>.aestronglyMeasurable

/-- Equivalence between `C⁻¹ * |X| ^ γ` and `(|X| / K) ^ γ` via `C = K ^ γ`. -/
theorem hasStretchedExpMoment_iff_div_rpow {P : Measure Ω} {γ K : ℝ} {X : Ω → ℝ}
    (hγ : 0 < γ) (hK : 0 < K) :
    HasStretchedExpMoment P γ (K ^ γ) X ↔
      Integrable (fun ω ↦ Real.exp ((|X ω| / K) ^ γ)) P ∧
        ∫ ω, Real.exp ((|X ω| / K) ^ γ) ∂P ≤ 2 := by
  have heq : (fun ω ↦ Real.exp ((K ^ γ)⁻¹ * |X ω| ^ γ)) =
      (fun ω ↦ Real.exp ((|X ω| / K) ^ γ)) := by
    ext ω
    congr 1
    rw [Real.div_rpow (abs_nonneg _) hK.le, div_eq_inv_mul]
  rw [hasStretchedExpMoment_iff, heq]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hγ, Real.rpow_pos_of_pos hK γ, h.1, h.2⟩⟩

end Predicates

/-! ### 2. Elementary inequalities and rescaling -/

section Rescaling

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma exp_mul_le_linear {t u : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (t * u) ≤ t * Real.exp u + (1 - t) := by
  have h := Real.geom_mean_le_arith_mean2_weighted ht0 (sub_nonneg.mpr ht1)
    (Real.exp_pos u).le zero_le_one (by linarith)
  rw [Real.one_rpow, mul_one, mul_one, ← Real.exp_mul, mul_comm u t] at h
  exact h

private lemma exp_weighted_sum_le {θ₁ θ₂ u v : ℝ} (h1 : 0 ≤ θ₁) (h2 : 0 ≤ θ₂)
    (hsum : θ₁ + θ₂ = 1) :
    Real.exp (θ₁ * u + θ₂ * v) ≤ θ₁ * Real.exp u + θ₂ * Real.exp v := by
  have h := Real.geom_mean_le_arith_mean2_weighted h1 h2 (Real.exp_pos u).le
    (Real.exp_pos v).le hsum
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, mul_comm u θ₁, mul_comm v θ₂] at h
  exact h

/-- Explicit rescaling from a finite stretched-exponential moment: if `P` is a probability measure
and `∫ exp(C⁻¹ * |X| ^ γ) ∂P ≤ B` with `1 ≤ B`, then `X` satisfies `HasStretchedExpMoment` at
scale `B * C`. -/
theorem HasFiniteStretchedExpMoment.hasStretchedExpMoment_of_integral_le
    {P : Measure Ω} [IsProbabilityMeasure P] {γ C B : ℝ} {X : Ω → ℝ}
    (h : HasFiniteStretchedExpMoment P γ C X) (hB : 1 ≤ B)
    (hM : ∫ ω, Real.exp (C⁻¹ * |X ω| ^ γ) ∂P ≤ B) :
    HasStretchedExpMoment P γ (B * C) X := by
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have ht0 : 0 ≤ B⁻¹ := inv_nonneg.mpr hBpos.le
  have ht1 : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB
  have hmeas := aestronglyMeasurable_exp_rpow γ (B * C)⁻¹ h.aemeasurable_abs
  have hpt : ∀ ω, Real.exp ((B * C)⁻¹ * |X ω| ^ γ) ≤
      B⁻¹ * Real.exp (C⁻¹ * |X ω| ^ γ) + (1 - B⁻¹) := by
    intro ω
    rw [mul_inv, mul_assoc]
    exact exp_mul_le_linear ht0 ht1
  have hint_dom : Integrable (fun ω ↦ B⁻¹ * Real.exp (C⁻¹ * |X ω| ^ γ) + (1 - B⁻¹)) P :=
    (h.integrable_exp.const_mul B⁻¹).add (integrable_const _)
  have hint : Integrable (fun ω ↦ Real.exp ((B * C)⁻¹ * |X ω| ^ γ)) P :=
    hint_dom.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpt ω)
  refine ⟨h.gamma_pos, mul_pos hBpos h.scale_pos, hint, ?_⟩
  calc ∫ ω, Real.exp ((B * C)⁻¹ * |X ω| ^ γ) ∂P
      ≤ ∫ ω, (B⁻¹ * Real.exp (C⁻¹ * |X ω| ^ γ) + (1 - B⁻¹)) ∂P :=
        integral_mono hint hint_dom hpt
    _ = B⁻¹ * ∫ ω, Real.exp (C⁻¹ * |X ω| ^ γ) ∂P + (1 - B⁻¹) := by
        rw [integral_add (h.integrable_exp.const_mul B⁻¹) (integrable_const _),
          integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
    _ ≤ B⁻¹ * B + (1 - B⁻¹) := by gcongr
    _ = 2 - B⁻¹ := by rw [inv_mul_cancel₀ hBpos.ne']; ring
    _ ≤ 2 := by linarith

/-- Any random variable with a finite stretched-exponential moment on a probability space
satisfies `HasStretchedExpMoment` at a sufficiently large scale. -/
theorem HasFiniteStretchedExpMoment.exists_hasStretchedExpMoment
    {P : Measure Ω} [IsProbabilityMeasure P] {γ C : ℝ} {X : Ω → ℝ}
    (h : HasFiniteStretchedExpMoment P γ C X) :
    ∃ C' > 0, HasStretchedExpMoment P γ C' X := by
  let B := max 1 (∫ ω, Real.exp (C⁻¹ * |X ω| ^ γ) ∂P)
  have h1 := h.hasStretchedExpMoment_of_integral_le (le_max_left _ _) (le_max_right _ _)
  exact ⟨B * C, h1.scale_pos, h1⟩

/-- A finite stretched-exponential moment implies `IsStretchedExpBounded`. -/
theorem HasFiniteStretchedExpMoment.isStretchedExpBounded
    {P : Measure Ω} [IsProbabilityMeasure P] {γ C : ℝ} {X : Ω → ℝ}
    (h : HasFiniteStretchedExpMoment P γ C X) : IsStretchedExpBounded P γ X :=
  let ⟨C', _, h'⟩ := h.exists_hasStretchedExpMoment
  ⟨C', h'⟩

/-- On a probability space, `IsStretchedExpBounded` is equivalent to having a finite
stretched-exponential moment at some scale. -/
theorem isStretchedExpBounded_iff_exists_finite {P : Measure Ω} [IsProbabilityMeasure P]
    {γ : ℝ} {X : Ω → ℝ} :
    IsStretchedExpBounded P γ X ↔ ∃ C : ℝ, HasFiniteStretchedExpMoment P γ C X :=
  ⟨fun ⟨C, h⟩ ↦ ⟨C, h.hasFiniteStretchedExpMoment⟩,
    fun ⟨_, h⟩ ↦ h.isStretchedExpBounded⟩

end Rescaling

/-! ### 3. Elementary closure properties and polynomial moment bounds -/

section Elementary

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Monotonicity in the scale parameter `C`. -/
theorem HasStretchedExpMoment.mono_scale {P : Measure Ω} {γ C C' : ℝ} {X : Ω → ℝ}
    (h : HasStretchedExpMoment P γ C X) (hCC' : C ≤ C') :
    HasStretchedExpMoment P γ C' X := by
  have hC : 0 < C := h.scale_pos
  have hC' : 0 < C' := lt_of_lt_of_le hC hCC'
  have hmeas := aestronglyMeasurable_exp_rpow γ C'⁻¹ h.aemeasurable_abs
  have hle : ∀ ω, Real.exp (C'⁻¹ * |X ω| ^ γ) ≤ Real.exp (C⁻¹ * |X ω| ^ γ) := fun ω ↦ by
    apply Real.exp_le_exp.mpr
    gcongr
  have hint : Integrable (fun ω ↦ Real.exp (C'⁻¹ * |X ω| ^ γ)) P :=
    h.integrable_exp.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hle ω)
  refine ⟨h.gamma_pos, hC', hint, ?_⟩
  exact (integral_mono hint h.integrable_exp hle).trans h.integral_exp_le

/-- Monotonicity in the exponent `γ`: a larger stretched-exponential exponent implies a smaller
exponent with an explicit rescaled constant. -/
theorem HasStretchedExpMoment.mono_gamma {P : Measure Ω} [IsProbabilityMeasure P]
    {γ₁ γ₂ C : ℝ} {X : Ω → ℝ}
    (h : HasStretchedExpMoment P γ₂ C X) (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ γ₂) :
    HasStretchedExpMoment P γ₁ (2 * Real.exp 1 * C ^ (γ₁ / γ₂)) X := by
  have hKpos : 0 < C ^ (γ₁ / γ₂) := Real.rpow_pos_of_pos h.scale_pos _
  have hmeas := aestronglyMeasurable_exp_rpow γ₁ (C ^ (γ₁ / γ₂))⁻¹ h.aemeasurable_abs
  have hpt : ∀ ω, Real.exp ((C ^ (γ₁ / γ₂))⁻¹ * |X ω| ^ γ₁) ≤
      Real.exp 1 * Real.exp (C⁻¹ * |X ω| ^ γ₂) := by
    intro ω
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    set u := C⁻¹ * |X ω| ^ γ₂
    have hu : 0 ≤ u :=
      mul_nonneg (inv_nonneg.mpr h.scale_pos.le) (Real.rpow_nonneg (abs_nonneg _) _)
    have hpow_eq : (C ^ (γ₁ / γ₂))⁻¹ * |X ω| ^ γ₁ = u ^ (γ₁ / γ₂) := by
      dsimp only [u]
      rw [Real.mul_rpow (inv_nonneg.mpr h.scale_pos.le) (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _), Real.inv_rpow h.scale_pos.le,
        mul_div_cancel₀ _ h.gamma_pos.ne']
    rw [hpow_eq]
    by_cases hu1 : u ≤ 1
    · linarith [Real.rpow_le_one hu hu1 (div_nonneg hγ₁.le h.gamma_pos.le)]
    · push Not at hu1
      have hdiv : γ₁ / γ₂ ≤ 1 := (div_le_one h.gamma_pos).mpr hγ
      have hle := Real.rpow_le_rpow_of_exponent_le hu1.le hdiv
      rw [Real.rpow_one] at hle
      linarith
  have hint : Integrable (fun ω ↦ Real.exp ((C ^ (γ₁ / γ₂))⁻¹ * |X ω| ^ γ₁)) P :=
    (h.integrable_exp.const_mul (Real.exp 1)).mono' hmeas (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpt ω)
  have hfin : HasFiniteStretchedExpMoment P γ₁ (C ^ (γ₁ / γ₂)) X := ⟨hγ₁, hKpos, hint⟩
  have hB : 1 ≤ 2 * Real.exp 1 := by linarith [Real.one_le_exp zero_le_one]
  have hM : ∫ ω, Real.exp ((C ^ (γ₁ / γ₂))⁻¹ * |X ω| ^ γ₁) ∂P ≤ 2 * Real.exp 1 := by
    calc ∫ ω, Real.exp ((C ^ (γ₁ / γ₂))⁻¹ * |X ω| ^ γ₁) ∂P
        ≤ ∫ ω, Real.exp 1 * Real.exp (C⁻¹ * |X ω| ^ γ₂) ∂P :=
          integral_mono hint (h.integrable_exp.const_mul _) hpt
      _ = Real.exp 1 * ∫ ω, Real.exp (C⁻¹ * |X ω| ^ γ₂) ∂P := integral_const_mul _ _
      _ ≤ Real.exp 1 * 2 := by gcongr; exact h.integral_exp_le
      _ = 2 * Real.exp 1 := mul_comm _ _
  exact hfin.hasStretchedExpMoment_of_integral_le hB hM

/-- Pointwise domination: if `|Y| ≤ |X|` a.e. and `Y` is `AEStronglyMeasurable`, then `Y` inherits
`HasStretchedExpMoment` with the same parameters. -/
theorem HasStretchedExpMoment.mono_abs {P : Measure Ω} {γ C : ℝ} {X Y : Ω → ℝ}
    (h : HasStretchedExpMoment P γ C X) (hY : AEStronglyMeasurable Y P)
    (hle : ∀ᵐ ω ∂P, |Y ω| ≤ |X ω|) :
    HasStretchedExpMoment P γ C Y := by
  have hC : 0 ≤ C⁻¹ := inv_nonneg.mpr h.scale_pos.le
  have hγ : 0 ≤ γ := h.gamma_pos.le
  have hmeas := aestronglyMeasurable_exp_rpow γ C⁻¹
    (continuous_abs.measurable.comp_aemeasurable hY.aemeasurable)
  have hae : ∀ᵐ ω ∂P, Real.exp (C⁻¹ * |Y ω| ^ γ) ≤ Real.exp (C⁻¹ * |X ω| ^ γ) := by
    filter_upwards [hle] with ω hω
    apply Real.exp_le_exp.mpr
    gcongr
  have hint : Integrable (fun ω ↦ Real.exp (C⁻¹ * |Y ω| ^ γ)) P :=
    h.integrable_exp.mono' hmeas (by
      filter_upwards [hae] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hω)
  refine ⟨h.gamma_pos, h.scale_pos, hint, ?_⟩
  exact (integral_mono_ae hint h.integrable_exp hae).trans h.integral_exp_le

/-- Congruence almost everywhere for `HasStretchedExpMoment`. -/
theorem HasStretchedExpMoment.congr_ae {P : Measure Ω} {γ C : ℝ} {X Y : Ω → ℝ}
    (h : HasStretchedExpMoment P γ C X) (heq : X =ᵐ[P] Y) :
    HasStretchedExpMoment P γ C Y := by
  have heq_exp : (fun ω ↦ Real.exp (C⁻¹ * |X ω| ^ γ)) =ᵐ[P]
      (fun ω ↦ Real.exp (C⁻¹ * |Y ω| ^ γ)) := by
    filter_upwards [heq] with ω hω; simp [hω]
  refine ⟨h.gamma_pos, h.scale_pos, h.integrable_exp.congr heq_exp, ?_⟩
  rw [← integral_congr_ae heq_exp]
  exact h.integral_exp_le

/-- The zero random variable satisfies `HasStretchedExpMoment` for any positive `γ, C`. -/
theorem hasStretchedExpMoment_zero {P : Measure Ω} [IsProbabilityMeasure P] {γ C : ℝ}
    (hγ : 0 < γ) (hC : 0 < C) : HasStretchedExpMoment P γ C (0 : Ω → ℝ) := by
  refine ⟨hγ, hC, ?_, ?_⟩
  · simp [Real.zero_rpow hγ.ne']
  · simp [Real.zero_rpow hγ.ne']

/-- Every constant random variable satisfies `HasStretchedExpMoment` with an explicit scale. -/
theorem hasStretchedExpMoment_const {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ}
    (hγ : 0 < γ) (a : ℝ) :
    HasStretchedExpMoment P γ ((|a| ^ γ + 1) / Real.log 2) (fun _ ↦ a) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hnum : 0 < |a| ^ γ + 1 := by positivity
  refine ⟨hγ, div_pos hnum hlog2, integrable_const _, ?_⟩
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  calc Real.exp (((|a| ^ γ + 1) / Real.log 2)⁻¹ * |a| ^ γ)
      ≤ Real.exp (Real.log 2) := by
        apply Real.exp_le_exp.mpr
        rw [inv_div, div_mul_eq_mul_div, div_le_iff₀ hnum]
        nlinarith [Real.rpow_nonneg (abs_nonneg a) γ]
    _ = 2 := Real.exp_log two_pos

/-- Every constant random variable is stretched-exponentially bounded for every `γ > 0`. -/
theorem isStretchedExpBounded_const {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ}
    (hγ : 0 < γ) (a : ℝ) : IsStretchedExpBounded P γ (fun _ ↦ a) :=
  ⟨_, hasStretchedExpMoment_const hγ a⟩

/-- Negation preserves `HasStretchedExpMoment` with the exact same parameters. -/
theorem HasStretchedExpMoment.neg {P : Measure Ω} {γ C : ℝ} {X : Ω → ℝ}
    (h : HasStretchedExpMoment P γ C X) : HasStretchedExpMoment P γ C (-X) := by
  simpa [HasStretchedExpMoment, abs_neg] using h

/-- Nonzero scalar multiplication rescales `C` by `|a| ^ γ`. -/
theorem HasStretchedExpMoment.const_mul_exact {P : Measure Ω} {γ C : ℝ} {X : Ω → ℝ}
    (h : HasStretchedExpMoment P γ C X) {a : ℝ} (ha : a ≠ 0) :
    HasStretchedExpMoment P γ (|a| ^ γ * C) (fun ω ↦ a * X ω) := by
  have ha_pos : 0 < |a| ^ γ := Real.rpow_pos_of_pos (abs_pos.mpr ha) γ
  have hfun : (fun ω ↦ Real.exp ((|a| ^ γ * C)⁻¹ * |a * X ω| ^ γ)) =
      (fun ω ↦ Real.exp (C⁻¹ * |X ω| ^ γ)) := by
    ext ω
    congr 1
    rw [abs_mul, Real.mul_rpow (abs_nonneg a) (abs_nonneg (X ω)), mul_inv]
    field_simp [ha_pos.ne', h.scale_pos.ne']
  refine ⟨h.gamma_pos, mul_pos ha_pos h.scale_pos, ?_, ?_⟩
  · rw [hfun]; exact h.integrable_exp
  · rw [hfun]; exact h.integral_exp_le

/-- Arbitrary scalar multiplication rescales `C` by `max 1 (|a| ^ γ)`. -/
theorem HasStretchedExpMoment.const_mul {P : Measure Ω} [IsProbabilityMeasure P]
    {γ C : ℝ} {X : Ω → ℝ} (h : HasStretchedExpMoment P γ C X) (a : ℝ) :
    HasStretchedExpMoment P γ (max 1 (|a| ^ γ) * C) (fun ω ↦ a * X ω) := by
  by_cases ha : a = 0
  · subst ha
    have hzero : (fun ω : Ω ↦ (0 : ℝ) * X ω) = 0 := by ext; simp
    rw [hzero]
    exact hasStretchedExpMoment_zero h.gamma_pos
      (mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) h.scale_pos)
  · exact (h.const_mul_exact ha).mono_scale (mul_le_mul_of_nonneg_right (le_max_right _ _)
      h.scale_pos.le)

private lemma rpow_le_one_add_factorial_mul_exp {y r : ℝ} (hy : 0 ≤ y) (hr : 0 ≤ r) :
    y ^ r ≤ 1 + ((Nat.ceil r).factorial : ℝ) * Real.exp y := by
  set k := Nat.ceil r
  have hpow : y ^ r ≤ 1 + y ^ k := by
    by_cases hy1 : y ≤ 1
    · linarith [Real.rpow_le_one hy hy1 hr, pow_nonneg hy k]
    · push Not at hy1
      have hle := Real.rpow_le_rpow_of_exponent_le hy1.le (Nat.le_ceil r)
      rw [Real.rpow_natCast] at hle
      linarith
  have hexp : y ^ k / (k.factorial : ℝ) ≤ Real.exp y := by
    have hsum := Real.sum_le_exp_of_nonneg hy (k + 1)
    have hterm : y ^ k / (k.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), y ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg hy i) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self k))
    exact hterm.trans hsum
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hyk : y ^ k ≤ (k.factorial : ℝ) * Real.exp y := by
    rwa [div_le_iff₀ hfac, mul_comm] at hexp
  linarith

private lemma abs_rpow_le_exp_dom {γ C p x : ℝ} (hγ : 0 < γ) (hC : 0 < C) (hp : 0 ≤ p) :
    |x| ^ p ≤ C ^ (p / γ) * (1 + ((Nat.ceil (p / γ)).factorial : ℝ) *
      Real.exp (C⁻¹ * |x| ^ γ)) := by
  set y := C⁻¹ * |x| ^ γ
  have hy : 0 ≤ y := mul_nonneg (inv_nonneg.mpr hC.le) (Real.rpow_nonneg (abs_nonneg _) _)
  have hXeq : |x| ^ p = C ^ (p / γ) * y ^ (p / γ) := by
    dsimp only [y]
    rw [Real.mul_rpow (inv_nonneg.mpr hC.le) (Real.rpow_nonneg (abs_nonneg _) _),
      Real.inv_rpow hC.le, ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hγ.ne', ← mul_assoc,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hC _).ne', one_mul]
  rw [hXeq]
  exact mul_le_mul_of_nonneg_left (rpow_le_one_add_factorial_mul_exp hy
    (div_nonneg hp hγ.le)) (Real.rpow_nonneg hC.le _)

/-- Any stretched-exponential random variable on a probability space has finite `p`-th absolute
moment for every `p ≥ 0`. -/
theorem HasStretchedExpMoment.integrable_abs_rpow {P : Measure Ω} [IsProbabilityMeasure P]
    {γ C p : ℝ} {X : Ω → ℝ} (h : HasStretchedExpMoment P γ C X) (hp : 0 ≤ p) :
    Integrable (fun ω ↦ |X ω| ^ p) P := by
  set k := Nat.ceil (p / γ)
  have hmeas : AEStronglyMeasurable (fun ω ↦ |X ω| ^ p) P :=
    ((measurable_id.pow_const p).comp_aemeasurable h.aemeasurable_abs).aestronglyMeasurable
  have hdom : Integrable
      (fun ω ↦ C ^ (p / γ) * (1 + (k.factorial : ℝ) * Real.exp (C⁻¹ * |X ω| ^ γ))) P :=
    ((integrable_const (1 : ℝ)).add (h.integrable_exp.const_mul _)).const_mul _
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact abs_rpow_le_exp_dom h.gamma_pos h.scale_pos hp

/-- Explicit bound on the `p`-th absolute moment of a stretched-exponential random variable. -/
theorem HasStretchedExpMoment.integral_abs_rpow_le {P : Measure Ω} [IsProbabilityMeasure P]
    {γ C p : ℝ} {X : Ω → ℝ} (h : HasStretchedExpMoment P γ C X) (hp : 0 ≤ p) :
    ∫ ω, |X ω| ^ p ∂P ≤ C ^ (p / γ) * (1 + 2 * ((Nat.ceil (p / γ)).factorial : ℝ)) := by
  set k := Nat.ceil (p / γ)
  have hdom : Integrable
      (fun ω ↦ C ^ (p / γ) * (1 + (k.factorial : ℝ) * Real.exp (C⁻¹ * |X ω| ^ γ))) P :=
    ((integrable_const (1 : ℝ)).add (h.integrable_exp.const_mul _)).const_mul _
  calc ∫ ω, |X ω| ^ p ∂P
      ≤ ∫ ω, C ^ (p / γ) * (1 + (k.factorial : ℝ) * Real.exp (C⁻¹ * |X ω| ^ γ)) ∂P :=
        integral_mono (h.integrable_abs_rpow hp) hdom
          (fun _ ↦ abs_rpow_le_exp_dom h.gamma_pos h.scale_pos hp)
    _ = C ^ (p / γ) * (1 + (k.factorial : ℝ) * ∫ ω, Real.exp (C⁻¹ * |X ω| ^ γ) ∂P) := by
        rw [integral_const_mul, integral_add (integrable_const _) (h.integrable_exp.const_mul _),
          integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
    _ ≤ C ^ (p / γ) * (1 + (k.factorial : ℝ) * 2) := by
        gcongr
        · exact Real.rpow_nonneg h.scale_pos.le _
        · exact h.integral_exp_le
    _ = C ^ (p / γ) * (1 + 2 * (k.factorial : ℝ)) := by ring

/-- Explicit second-moment bound for a stretched-exponential random variable. -/
theorem HasStretchedExpMoment.integral_sq_le {P : Measure Ω} [IsProbabilityMeasure P]
    {γ C : ℝ} {X : Ω → ℝ} (h : HasStretchedExpMoment P γ C X) :
    ∫ ω, |X ω| ^ 2 ∂P ≤ C ^ (2 / γ) * (1 + 2 * ((Nat.ceil (2 / γ)).factorial : ℝ)) := by
  have h1 := h.integral_abs_rpow_le (p := 2) zero_le_two
  simpa [Real.rpow_two] using h1

/-- Any `AEStronglyMeasurable` stretched-exponential random variable belongs to `L²(P)`. -/
theorem HasStretchedExpMoment.memLp_two {P : Measure Ω} [IsProbabilityMeasure P]
    {γ C : ℝ} {X : Ω → ℝ} (h : HasStretchedExpMoment P γ C X)
    (hX : AEStronglyMeasurable X P) : MemLp X 2 P := by
  rw [memLp_two_iff_integrable_sq hX]
  have h2 := h.integrable_abs_rpow (p := 2) zero_le_two
  simpa [Real.rpow_two, sq_abs] using h2

private lemma add_rpow_le_max_mul {a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hγ : 0 < γ) :
    (a + b) ^ γ ≤ max 1 (2 ^ (γ - 1)) * (a ^ γ + b ^ γ) := by
  have hsum_nn : 0 ≤ a ^ γ + b ^ γ :=
    add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)
  by_cases hγ1 : γ ≤ 1
  · calc (a + b) ^ γ ≤ a ^ γ + b ^ γ := Real.rpow_add_le_add_rpow ha hb hγ.le hγ1
      _ = 1 * (a ^ γ + b ^ γ) := (one_mul _).symm
      _ ≤ max 1 (2 ^ (γ - 1)) * (a ^ γ + b ^ γ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hsum_nn
  · push Not at hγ1
    have hmid := (convexOn_rpow hγ1.le).2 ha hb (by positivity : (0 : ℝ) ≤ 1 / 2)
      (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hmid
    have hmul : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 := by ring
    rw [hmul, Real.div_rpow (add_nonneg ha hb) zero_le_two] at hmid
    have h2pos : (0 : ℝ) < 2 ^ γ := Real.rpow_pos_of_pos two_pos γ
    have h2eq : (2 : ℝ) ^ γ * (1 / 2 : ℝ) = 2 ^ (γ - 1) := by
      rw [Real.rpow_sub two_pos, Real.rpow_one]; ring
    have h1 := (div_le_iff₀ h2pos).mp hmid
    have hstep : (a + b) ^ γ ≤ 2 ^ (γ - 1) * (a ^ γ + b ^ γ) := by
      linarith [show ((1 / 2 : ℝ) * a ^ γ + (1 / 2 : ℝ) * b ^ γ) * 2 ^ γ =
        2 ^ (γ - 1) * (a ^ γ + b ^ γ) by rw [← h2eq]; ring]
    exact hstep.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hsum_nn)

/-- Sum closure for `HasStretchedExpMoment` with sharp constant
`max 1 (2 ^ (γ - 1)) * (C₁ + C₂)`. -/
theorem HasStretchedExpMoment.add {P : Measure Ω} {γ C₁ C₂ : ℝ} {X Y : Ω → ℝ}
    (hX : HasStretchedExpMoment P γ C₁ X) (hY : HasStretchedExpMoment P γ C₂ Y)
    (hmX : AEStronglyMeasurable X P) (hmY : AEStronglyMeasurable Y P) :
    HasStretchedExpMoment P γ (max 1 (2 ^ (γ - 1)) * (C₁ + C₂)) (X + Y) := by
  set K : ℝ := max 1 (2 ^ (γ - 1))
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCsum : 0 < C₁ + C₂ := add_pos hX.scale_pos hY.scale_pos
  have hCpos : 0 < K * (C₁ + C₂) := mul_pos hKpos hCsum
  set θ₁ := C₁ / (C₁ + C₂)
  set θ₂ := C₂ / (C₁ + C₂)
  have hθ₁ : 0 ≤ θ₁ := div_nonneg hX.scale_pos.le hCsum.le
  have hθ₂ : 0 ≤ θ₂ := div_nonneg hY.scale_pos.le hCsum.le
  have hθsum : θ₁ + θ₂ = 1 := by dsimp [θ₁, θ₂]; field_simp [hCsum.ne']
  have hmeas := aestronglyMeasurable_exp_rpow γ (K * (C₁ + C₂))⁻¹
    (continuous_abs.measurable.comp_aemeasurable (hmX.add hmY).aemeasurable)
  have hpt : ∀ ω, Real.exp ((K * (C₁ + C₂))⁻¹ * |(X + Y) ω| ^ γ) ≤
      θ₁ * Real.exp (C₁⁻¹ * |X ω| ^ γ) + θ₂ * Real.exp (C₂⁻¹ * |Y ω| ^ γ) := by
    intro ω
    have htri : |(X + Y) ω| ^ γ ≤ K * (|X ω| ^ γ + |Y ω| ^ γ) :=
      (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le (X ω) (Y ω)) hX.gamma_pos.le).trans
        (add_rpow_le_max_mul (abs_nonneg _) (abs_nonneg _) hX.gamma_pos)
    have hlin : (K * (C₁ + C₂))⁻¹ * |(X + Y) ω| ^ γ ≤
        θ₁ * (C₁⁻¹ * |X ω| ^ γ) + θ₂ * (C₂⁻¹ * |Y ω| ^ γ) := by
      have h1 : (K * (C₁ + C₂))⁻¹ * |(X + Y) ω| ^ γ ≤
          (K * (C₁ + C₂))⁻¹ * (K * (|X ω| ^ γ + |Y ω| ^ γ)) :=
        mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hCpos.le)
      have h2 : (K * (C₁ + C₂))⁻¹ * (K * (|X ω| ^ γ + |Y ω| ^ γ)) =
          θ₁ * (C₁⁻¹ * |X ω| ^ γ) + θ₂ * (C₂⁻¹ * |Y ω| ^ γ) := by
        dsimp [θ₁, θ₂]
        field_simp [hKpos.ne', hCsum.ne', hX.scale_pos.ne', hY.scale_pos.ne']
      linarith
    exact (Real.exp_le_exp.mpr hlin).trans (exp_weighted_sum_le hθ₁ hθ₂ hθsum)
  have hdom : Integrable
      (fun ω ↦ θ₁ * Real.exp (C₁⁻¹ * |X ω| ^ γ) + θ₂ * Real.exp (C₂⁻¹ * |Y ω| ^ γ)) P :=
    (hX.integrable_exp.const_mul θ₁).add (hY.integrable_exp.const_mul θ₂)
  have hint : Integrable (fun ω ↦ Real.exp ((K * (C₁ + C₂))⁻¹ * |(X + Y) ω| ^ γ)) P :=
    hdom.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpt ω)
  refine ⟨hX.gamma_pos, hCpos, hint, ?_⟩
  calc ∫ ω, Real.exp ((K * (C₁ + C₂))⁻¹ * |(X + Y) ω| ^ γ) ∂P
      ≤ ∫ ω, (θ₁ * Real.exp (C₁⁻¹ * |X ω| ^ γ) + θ₂ * Real.exp (C₂⁻¹ * |Y ω| ^ γ)) ∂P :=
        integral_mono hint hdom hpt
    _ = θ₁ * ∫ ω, Real.exp (C₁⁻¹ * |X ω| ^ γ) ∂P +
          θ₂ * ∫ ω, Real.exp (C₂⁻¹ * |Y ω| ^ γ) ∂P := by
        rw [integral_add (hX.integrable_exp.const_mul θ₁) (hY.integrable_exp.const_mul θ₂),
          integral_const_mul, integral_const_mul]
    _ ≤ θ₁ * 2 + θ₂ * 2 := by
        gcongr
        · exact hX.integral_exp_le
        · exact hY.integral_exp_le
    _ = 2 := by rw [← add_mul, hθsum, one_mul]

/-- Sum closure for `IsStretchedExpBounded`. -/
theorem IsStretchedExpBounded.add {P : Measure Ω} {γ : ℝ} {X Y : Ω → ℝ}
    (hX : IsStretchedExpBounded P γ X) (hY : IsStretchedExpBounded P γ Y)
    (hmX : AEStronglyMeasurable X P) (hmY : AEStronglyMeasurable Y P) :
    IsStretchedExpBounded P γ (X + Y) :=
  let ⟨_, hX'⟩ := hX
  let ⟨_, hY'⟩ := hY
  ⟨_, hX'.add hY' hmX hmY⟩

end Elementary

/-! ### 4. Stretched-exponential product Hölder inequality -/

section Holder

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Stretched-exponential product Hölder inequality: if `Y₁` and `Y₂` have stretched-exponential
moments of exponents `κ₁, κ₂ > 0` and scales `C₁, C₂ > 0`, then `Y₁ * Y₂` has a
stretched-exponential moment of harmonic exponent `κ₁ * κ₂ / (κ₁ + κ₂)` and geometric-mean scale
`C₁ ^ (κ₂ / (κ₁ + κ₂)) * C₂ ^ (κ₁ / (κ₁ + κ₂))`. -/
theorem HasStretchedExpMoment.mul {P : Measure Ω} {κ₁ κ₂ C₁ C₂ : ℝ} {Y₁ Y₂ : Ω → ℝ}
    (h₁ : HasStretchedExpMoment P κ₁ C₁ Y₁) (h₂ : HasStretchedExpMoment P κ₂ C₂ Y₂) :
    HasStretchedExpMoment P (κ₁ * κ₂ / (κ₁ + κ₂))
      (C₁ ^ (κ₂ / (κ₁ + κ₂)) * C₂ ^ (κ₁ / (κ₁ + κ₂))) (fun ω ↦ Y₁ ω * Y₂ ω) := by
  have hκsum : 0 < κ₁ + κ₂ := add_pos h₁.gamma_pos h₂.gamma_pos
  have hκ : 0 < κ₁ * κ₂ / (κ₁ + κ₂) := div_pos (mul_pos h₁.gamma_pos h₂.gamma_pos) hκsum
  set κ := κ₁ * κ₂ / (κ₁ + κ₂)
  set θ₁ := κ₂ / (κ₁ + κ₂)
  set θ₂ := κ₁ / (κ₁ + κ₂)
  set C := C₁ ^ θ₁ * C₂ ^ θ₂
  have hθ₁ : 0 ≤ θ₁ := div_nonneg h₂.gamma_pos.le hκsum.le
  have hθ₂ : 0 ≤ θ₂ := div_nonneg h₁.gamma_pos.le hκsum.le
  have hθsum : θ₁ + θ₂ = 1 := by dsimp [θ₁, θ₂]; field_simp [hκsum.ne']; ring
  have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos h₁.scale_pos _)
    (Real.rpow_pos_of_pos h₂.scale_pos _)
  have hmeas_prod : AEMeasurable (fun ω ↦ |Y₁ ω * Y₂ ω|) P :=
    (h₁.aemeasurable_abs.mul h₂.aemeasurable_abs).congr
      (Filter.Eventually.of_forall fun ω ↦ (abs_mul _ _).symm)
  have hmeas := aestronglyMeasurable_exp_rpow κ C⁻¹ hmeas_prod
  have hpt : ∀ ω, Real.exp (C⁻¹ * |Y₁ ω * Y₂ ω| ^ κ) ≤
      θ₁ * Real.exp (C₁⁻¹ * |Y₁ ω| ^ κ₁) + θ₂ * Real.exp (C₂⁻¹ * |Y₂ ω| ^ κ₂) := by
    intro ω
    set u := C₁⁻¹ * |Y₁ ω| ^ κ₁
    set v := C₂⁻¹ * |Y₂ ω| ^ κ₂
    have hu : 0 ≤ u := mul_nonneg (inv_nonneg.mpr h₁.scale_pos.le)
      (Real.rpow_nonneg (abs_nonneg _) _)
    have hv : 0 ≤ v := mul_nonneg (inv_nonneg.mpr h₂.scale_pos.le)
      (Real.rpow_nonneg (abs_nonneg _) _)
    have hident : C⁻¹ * |Y₁ ω * Y₂ ω| ^ κ = u ^ θ₁ * v ^ θ₂ := by
      dsimp only [C, u, v]
      rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_inv,
        Real.mul_rpow (inv_nonneg.mpr h₁.scale_pos.le) (Real.rpow_nonneg (abs_nonneg _) _),
        Real.mul_rpow (inv_nonneg.mpr h₂.scale_pos.le) (Real.rpow_nonneg (abs_nonneg _) _),
        Real.inv_rpow h₁.scale_pos.le, Real.inv_rpow h₂.scale_pos.le,
        ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]
      have hk1 : κ₁ * θ₁ = κ := by dsimp [κ, θ₁]; ring
      have hk2 : κ₂ * θ₂ = κ := by dsimp [κ, θ₂]; ring
      rw [hk1, hk2]
      ring
    rw [hident]
    exact (Real.exp_le_exp.mpr
      (Real.geom_mean_le_arith_mean2_weighted hθ₁ hθ₂ hu hv hθsum)).trans
      (exp_weighted_sum_le hθ₁ hθ₂ hθsum)
  have hdom : Integrable
      (fun ω ↦ θ₁ * Real.exp (C₁⁻¹ * |Y₁ ω| ^ κ₁) + θ₂ * Real.exp (C₂⁻¹ * |Y₂ ω| ^ κ₂)) P :=
    (h₁.integrable_exp.const_mul θ₁).add (h₂.integrable_exp.const_mul θ₂)
  have hint : Integrable (fun ω ↦ Real.exp (C⁻¹ * |Y₁ ω * Y₂ ω| ^ κ)) P :=
    hdom.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpt ω)
  refine ⟨hκ, hC, hint, ?_⟩
  calc ∫ ω, Real.exp (C⁻¹ * |Y₁ ω * Y₂ ω| ^ κ) ∂P
      ≤ ∫ ω, (θ₁ * Real.exp (C₁⁻¹ * |Y₁ ω| ^ κ₁) + θ₂ * Real.exp (C₂⁻¹ * |Y₂ ω| ^ κ₂)) ∂P :=
        integral_mono hint hdom hpt
    _ = θ₁ * ∫ ω, Real.exp (C₁⁻¹ * |Y₁ ω| ^ κ₁) ∂P +
          θ₂ * ∫ ω, Real.exp (C₂⁻¹ * |Y₂ ω| ^ κ₂) ∂P := by
        rw [integral_add (h₁.integrable_exp.const_mul θ₁) (h₂.integrable_exp.const_mul θ₂),
          integral_const_mul, integral_const_mul]
    _ ≤ θ₁ * 2 + θ₂ * 2 := by
        gcongr
        · exact h₁.integral_exp_le
        · exact h₂.integral_exp_le
    _ = 2 := by rw [← add_mul, hθsum, one_mul]

/-- Unit-scale specialization of the stretched-exponential product Hölder inequality. -/
theorem HasStretchedExpMoment.mul_one {P : Measure Ω} {κ₁ κ₂ : ℝ} {Y₁ Y₂ : Ω → ℝ}
    (h₁ : HasStretchedExpMoment P κ₁ 1 Y₁) (h₂ : HasStretchedExpMoment P κ₂ 1 Y₂) :
    HasStretchedExpMoment P (κ₁ * κ₂ / (κ₁ + κ₂)) 1 (fun ω ↦ Y₁ ω * Y₂ ω) := by
  have h := h₁.mul h₂
  simpa [Real.one_rpow] using h

/-- Existential form of the stretched-exponential product Hölder inequality. -/
theorem stretchedExp_holder {P : Measure Ω} {κ₁ κ₂ C₁ C₂ : ℝ} {Y₁ Y₂ : Ω → ℝ}
    (h₁ : HasStretchedExpMoment P κ₁ C₁ Y₁) (h₂ : HasStretchedExpMoment P κ₂ C₂ Y₂) :
    ∃ C > 0, HasStretchedExpMoment P (κ₁ * κ₂ / (κ₁ + κ₂)) C (fun ω ↦ Y₁ ω * Y₂ ω) :=
  let h := h₁.mul h₂
  ⟨_, h.scale_pos, h⟩

/-- Product closure for `IsStretchedExpBounded`. -/
theorem IsStretchedExpBounded.mul {P : Measure Ω} {κ₁ κ₂ : ℝ} {Y₁ Y₂ : Ω → ℝ}
    (h₁ : IsStretchedExpBounded P κ₁ Y₁) (h₂ : IsStretchedExpBounded P κ₂ Y₂) :
    IsStretchedExpBounded P (κ₁ * κ₂ / (κ₁ + κ₂)) (fun ω ↦ Y₁ ω * Y₂ ω) :=
  let ⟨_, h₁'⟩ := h₁
  let ⟨_, h₂'⟩ := h₂
  ⟨_, h₁'.mul h₂'⟩

end Holder

/-! ### 5. Weighted `L^q`-average stability -/

section WeightedLpAverage

variable {Ω ι : Type*} [MeasurableSpace Ω]

private lemma integrable_finset_sum_fun {P : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf' : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hf']
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {P : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf' : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hf', integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma convexOn_sub_sum_le {g : ℝ → ℝ} (hg : ConvexOn ℝ (Ici (0 : ℝ)) g)
    {s : Finset ι} {w t : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i ≤ 1)
    (ht : ∀ i ∈ s, 0 ≤ t i) :
    g (∑ i ∈ s, w i * t i) ≤ (1 - ∑ i ∈ s, w i) * g 0 + ∑ i ∈ s, w i * g (t i) := by
  by_cases hsum0 : ∑ i ∈ s, w i = 0
  · have hw0 : ∀ i ∈ s, w i = 0 :=
      fun i hi ↦ (Finset.sum_eq_zero_iff_of_nonneg hw).mp hsum0 i hi
    have hS0 : ∑ i ∈ s, w i * t i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hw0 i hi, zero_mul]
    have hR0 : ∑ i ∈ s, w i * g (t i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hw0 i hi, zero_mul]
    rw [hS0, hR0, hsum0, sub_zero, one_mul, add_zero]
  · set W := ∑ i ∈ s, w i
    have hWpos : 0 < W := lt_of_le_of_ne (Finset.sum_nonneg hw) (Ne.symm hsum0)
    have havg_mem : ∑ i ∈ s, (w i / W) * t i ∈ Ici (0 : ℝ) :=
      Finset.sum_nonneg fun i hi ↦ mul_nonneg (div_nonneg (hw i hi) hWpos.le) (ht i hi)
    have hS_conv : ∑ i ∈ s, w i * t i =
        (1 - W) • (0 : ℝ) + W • (∑ i ∈ s, (w i / W) * t i) := by
      simp only [smul_eq_mul, mul_zero, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp [hWpos.ne']
    rw [hS_conv]
    have h1 := hg.2 (by simp : (0 : ℝ) ∈ Ici 0) havg_mem (sub_nonneg.mpr hw_sum) hWpos.le (by ring)
    have h2 := hg.map_sum_le (t := s) (w := fun i ↦ w i / W) (p := t)
      (fun i hi ↦ div_nonneg (hw i hi) hWpos.le)
      (by rw [← Finset.sum_div, div_self hWpos.ne'])
      (fun i hi ↦ ht i hi)
    simp only [smul_eq_mul] at h1 h2
    calc g ((1 - W) * 0 + W * ∑ i ∈ s, w i / W * t i)
        ≤ (1 - W) * g 0 + W * g (∑ i ∈ s, w i / W * t i) := h1
      _ ≤ (1 - W) * g 0 + W * ∑ i ∈ s, w i / W * g (t i) := by gcongr
      _ = (1 - W) * g 0 + ∑ i ∈ s, w i * g (t i) := by
          rw [Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          field_simp [hWpos.ne']

private lemma convexOn_exp_rpow_of_one_le {α : ℝ} (hα : 1 ≤ α) :
    ConvexOn ℝ (Ici (0 : ℝ)) (fun t ↦ Real.exp (t ^ α)) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  exact (Real.exp_le_exp.mpr ((convexOn_rpow hα).2 hx hy ha hb hab)).trans
    (convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab)

private lemma convexOn_exp_add_rpow {α : ℝ} (hα : 0 < α) :
    ConvexOn ℝ (Ici (0 : ℝ)) (fun t ↦ Real.exp ((t + (1 / α) ^ (1 / α)) ^ α)) := by
  set a := (1 / α) ^ (1 / α)
  have ha : 0 < a := Real.rpow_pos_of_pos (one_div_pos.mpr hα) _
  have ha_pow : a ^ α = 1 / α := by
    dsimp only [a]
    rw [← Real.rpow_mul (one_div_pos.mpr hα).le, one_div_mul_cancel hα.ne', Real.rpow_one]
  let f : ℝ → ℝ := fun t ↦ Real.exp ((t + a) ^ α)
  let f' : ℝ → ℝ := fun t ↦ α * (t + a) ^ (α - 1) * Real.exp ((t + a) ^ α)
  have hf_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt f (f' t) t := by
    intro t ht
    have hpos : 0 < t + a := add_pos_of_nonneg_of_pos ht ha
    have h1 : HasDerivAt (fun x ↦ x + a) 1 t := (hasDerivAt_id t).add_const a
    have h2 : HasDerivAt (fun x ↦ (x + a) ^ α) (α * (t + a) ^ (α - 1)) t := by
      have hr := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hpos.ne')).comp t h1
      change HasDerivAt (fun x ↦ (x + a) ^ α) _ t at hr
      simpa [mul_one] using hr
    simpa [f, f', mul_comm] using h2.exp
  have hf'_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt f'
      (α * (t + a) ^ (α - 2) * (α * (t + a) ^ α + (α - 1)) * Real.exp ((t + a) ^ α)) t := by
    intro t ht
    have hpos : 0 < t + a := add_pos_of_nonneg_of_pos ht ha
    have h1 : HasDerivAt (fun x ↦ x + a) 1 t := (hasDerivAt_id t).add_const a
    have hpow : HasDerivAt (fun x ↦ (x + a) ^ (α - 1)) ((α - 1) * (t + a) ^ (α - 1 - 1)) t := by
      have hr := (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hpos.ne')).comp t h1
      change HasDerivAt (fun x ↦ (x + a) ^ (α - 1)) _ t at hr
      simpa [mul_one] using hr
    have hprod := (hpow.const_mul α).mul (hf_deriv t ht)
    convert hprod using 1
    have hexp1 : (t + a) ^ (α - 1) * (t + a) ^ (α - 1) =
        (t + a) ^ (α - 2) * (t + a) ^ α := by
      rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
      congr 1; ring
    have hsub2 : α - 1 - 1 = α - 2 := by ring
    rw [hsub2]
    dsimp only [f']
    calc α * (t + a) ^ (α - 2) * (α * (t + a) ^ α + (α - 1)) * Real.exp ((t + a) ^ α)
        = α * ((α - 1) * (t + a) ^ (α - 2)) * Real.exp ((t + a) ^ α) +
            α * α * ((t + a) ^ (α - 2) * (t + a) ^ α) * Real.exp ((t + a) ^ α) := by ring
      _ = α * ((α - 1) * (t + a) ^ (α - 2)) * Real.exp ((t + a) ^ α) +
            α * α * ((t + a) ^ (α - 1) * (t + a) ^ (α - 1)) * Real.exp ((t + a) ^ α) := by
            rw [hexp1]
      _ = α * ((α - 1) * (t + a) ^ (α - 2)) * Real.exp ((t + a) ^ α) +
            α * (t + a) ^ (α - 1) * (α * (t + a) ^ (α - 1) * Real.exp ((t + a) ^ α)) := by ring
  have hderiv_eq : ∀ x ∈ interior (Ici (0 : ℝ)), deriv f =ᶠ[𝓝 x] f' := by
    intro x hx
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact (hf_deriv y (interior_subset hy)).deriv
  refine convexOn_of_deriv2_nonneg (convex_Ici 0)
    (fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · exact ((hf'_deriv t (interior_subset ht)).congr_of_eventuallyEq
      (hderiv_eq t ht)).differentiableAt.differentiableWithinAt
  · change 0 ≤ deriv (deriv f) t
    have hdt : HasDerivAt (deriv f) _ t :=
      (hf'_deriv t (interior_subset ht)).congr_of_eventuallyEq (hderiv_eq t ht)
    rw [hdt.deriv]
    have ht0 : 0 ≤ t := interior_subset ht
    have hpos : 0 < t + a := add_pos_of_nonneg_of_pos ht0 ha
    have hta : 1 / α ≤ (t + a) ^ α := by
      rw [← ha_pow]
      exact Real.rpow_le_rpow ha.le (by linarith) hα.le
    have hterm : 0 ≤ α * (t + a) ^ α + (α - 1) := by
      have hmul : 1 ≤ α * (t + a) ^ α := by
        have := mul_le_mul_of_nonneg_left hta hα.le
        rwa [mul_one_div_cancel hα.ne'] at this
      linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg hα.le (Real.rpow_nonneg hpos.le _)) hterm)
      (Real.exp_pos _).le

private lemma weighted_lp_avg_rpow_eq {γ q C : ℝ} {s : Finset ι} {w x : ι → ℝ}
    (hγ : 0 < γ) (hq : 0 < q) (hC : 0 < C) (hw : ∀ i ∈ s, 0 ≤ w i) :
    C⁻¹ * |((∑ i ∈ s, w i * |x i| ^ q) ^ (1 / q))| ^ γ =
      (∑ i ∈ s, w i * ((C⁻¹) ^ (q / γ) * |x i| ^ q)) ^ (γ / q) := by
  have hsum_nn : 0 ≤ ∑ i ∈ s, w i * |x i| ^ q :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (Real.rpow_nonneg (abs_nonneg _) _)
  rw [abs_of_nonneg (Real.rpow_nonneg hsum_nn _), ← Real.rpow_mul hsum_nn, one_div_mul_eq_div]
  have hfactor : ∑ i ∈ s, w i * ((C⁻¹) ^ (q / γ) * |x i| ^ q) =
      (C⁻¹) ^ (q / γ) * ∑ i ∈ s, w i * |x i| ^ q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hfactor, Real.mul_rpow (Real.rpow_nonneg (inv_nonneg.mpr hC.le) _) hsum_nn,
    ← Real.rpow_mul (inv_nonneg.mpr hC.le), div_mul_div_cancel₀ hγ.ne', div_self hq.ne',
    Real.rpow_one]

/-- Sharp weighted `L^q`-average stability when `q ≤ γ`: the scale `C` is preserved without loss. -/
theorem hasStretchedExpMoment_weighted_lp_avg_of_le
    {P : Measure Ω} [IsProbabilityMeasure P] {γ q C : ℝ}
    {s : Finset ι} {w : ι → ℝ} {X : ι → Ω → ℝ}
    (hγ : 0 < γ) (hq : 0 < q) (hqγ : q ≤ γ) (hC : 0 < C)
    (hw_nonneg : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i ≤ 1)
    (hX : ∀ i ∈ s, HasStretchedExpMoment P γ C (X i)) :
    HasStretchedExpMoment P γ C (fun ω ↦ (∑ i ∈ s, w i * |X i ω| ^ q) ^ (1 / q)) := by
  set α := γ / q
  have hα : 1 ≤ α := (one_le_div hq).mpr hqγ
  have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  let Z : Ω → ℝ := fun ω ↦ (∑ i ∈ s, w i * |X i ω| ^ q) ^ (1 / q)
  have hmeas_sum : AEMeasurable (fun ω ↦ ∑ i ∈ s, w i * |X i ω| ^ q) P :=
    Finset.aemeasurable_fun_sum s fun i hi ↦
      ((measurable_id.pow_const q).comp_aemeasurable (hX i hi).aemeasurable_abs).const_mul (w i)
  have hmeas := aestronglyMeasurable_exp_rpow γ C⁻¹
    (continuous_abs.measurable.comp_aemeasurable
      ((measurable_id.pow_const (1 / q)).comp_aemeasurable hmeas_sum))
  set w0 := 1 - ∑ i ∈ s, w i
  have hpt : ∀ ω, Real.exp (C⁻¹ * |Z ω| ^ γ) ≤
      w0 + ∑ i ∈ s, w i * Real.exp (C⁻¹ * |X i ω| ^ γ) := by
    intro ω
    let t : ι → ℝ := fun i ↦ (C⁻¹) ^ (q / γ) * |X i ω| ^ q
    have ht_nn : ∀ i ∈ s, 0 ≤ t i := fun i _ ↦
      mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr hC.le) _) (Real.rpow_nonneg (abs_nonneg _) _)
    have ht_pow : ∀ i, (t i) ^ α = C⁻¹ * |X i ω| ^ γ := fun i ↦ by
      dsimp only [t, α]
      rw [Real.mul_rpow (Real.rpow_nonneg (inv_nonneg.mpr hC.le) _)
            (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (inv_nonneg.mpr hC.le), div_mul_div_cancel₀ hγ.ne', div_self hq.ne',
        Real.rpow_one, ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hq.ne']
    rw [weighted_lp_avg_rpow_eq hγ hq hC hw_nonneg]
    have hcv := convexOn_sub_sum_le (convexOn_exp_rpow_of_one_le hα) hw_nonneg hw_sum ht_nn
    simpa [w0, Real.zero_rpow hαpos.ne', ht_pow] using hcv
  have hdom : Integrable (fun ω ↦ w0 + ∑ i ∈ s, w i * Real.exp (C⁻¹ * |X i ω| ^ γ)) P :=
    (integrable_const w0).add (integrable_finset_sum_fun s fun i hi ↦
      (hX i hi).integrable_exp.const_mul (w i))
  have hint : Integrable (fun ω ↦ Real.exp (C⁻¹ * |Z ω| ^ γ)) P :=
    hdom.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpt ω)
  refine ⟨hγ, hC, hint, ?_⟩
  calc ∫ ω, Real.exp (C⁻¹ * |Z ω| ^ γ) ∂P
      ≤ ∫ ω, (w0 + ∑ i ∈ s, w i * Real.exp (C⁻¹ * |X i ω| ^ γ)) ∂P :=
        integral_mono hint hdom hpt
    _ = w0 + ∑ i ∈ s, w i * ∫ ω, Real.exp (C⁻¹ * |X i ω| ^ γ) ∂P := by
        rw [integral_add (integrable_const w0)
            (integrable_finset_sum_fun s fun i hi ↦ (hX i hi).integrable_exp.const_mul (w i)),
          integral_const, probReal_univ, smul_eq_mul, one_mul,
          integral_finset_sum_fun s fun i hi ↦ (hX i hi).integrable_exp.const_mul (w i)]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
    _ ≤ w0 + ∑ i ∈ s, w i * 2 := by
        gcongr with i hi
        · exact hw_nonneg i hi
        · exact (hX i hi).integral_exp_le
    _ = w0 + (∑ i ∈ s, w i) * 2 := by rw [Finset.sum_mul]
    _ ≤ 2 := by dsimp [w0]; linarith

/-- Uniform weighted `L^q`-average stability: if `(X_i)_{i ∈ s}` have uniform stretched-exponential
moments of exponent `γ` and scale `C`, and nonnegative weights `w_i` satisfy `∑_{i ∈ s} w_i ≤ 1`,
then `(∑_{i ∈ s} w_i |X_i| ^ q) ^ (1 / q)` satisfies `HasStretchedExpMoment` at scale
`2 * exp (q / γ) * C`, independent of the index set `s` and weights `w`. -/
theorem hasStretchedExpMoment_weighted_lp_avg
    {P : Measure Ω} [IsProbabilityMeasure P] {γ q C : ℝ}
    {s : Finset ι} {w : ι → ℝ} {X : ι → Ω → ℝ}
    (hγ : 0 < γ) (hq : 0 < q) (hC : 0 < C)
    (hw_nonneg : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i ≤ 1)
    (hX : ∀ i ∈ s, HasStretchedExpMoment P γ C (X i)) :
    HasStretchedExpMoment P γ (2 * Real.exp (q / γ) * C)
      (fun ω ↦ (∑ i ∈ s, w i * |X i ω| ^ q) ^ (1 / q)) := by
  by_cases hqγ : q ≤ γ
  · have hsharp := hasStretchedExpMoment_weighted_lp_avg_of_le hγ hq hqγ hC hw_nonneg hw_sum hX
    have hexp : 1 ≤ Real.exp (q / γ) := Real.one_le_exp (div_nonneg hq.le hγ.le)
    exact hsharp.mono_scale (by nlinarith)
  · push Not at hqγ
    set α := γ / q
    have hαpos : 0 < α := div_pos hγ hq
    have hαle1 : α ≤ 1 := (div_le_one hq).mpr hqγ.le
    set a := (1 / α) ^ (1 / α)
    have ha : 0 < a := Real.rpow_pos_of_pos (one_div_pos.mpr hαpos) _
    have ha_pow : a ^ α = q / γ := by
      dsimp only [a, α]
      rw [← Real.rpow_mul (one_div_pos.mpr (div_pos hγ hq)).le,
        one_div_mul_cancel (div_pos hγ hq).ne', Real.rpow_one, one_div_div]
    let Z : Ω → ℝ := fun ω ↦ (∑ i ∈ s, w i * |X i ω| ^ q) ^ (1 / q)
    have hmeas_sum : AEMeasurable (fun ω ↦ ∑ i ∈ s, w i * |X i ω| ^ q) P :=
      Finset.aemeasurable_fun_sum s fun i hi ↦
        ((measurable_id.pow_const q).comp_aemeasurable (hX i hi).aemeasurable_abs).const_mul (w i)
    have hmeas := aestronglyMeasurable_exp_rpow γ C⁻¹
      (continuous_abs.measurable.comp_aemeasurable
        ((measurable_id.pow_const (1 / q)).comp_aemeasurable hmeas_sum))
    set w0 := 1 - ∑ i ∈ s, w i
    have hpt : ∀ ω, Real.exp (C⁻¹ * |Z ω| ^ γ) ≤
        Real.exp (q / γ) * (w0 + ∑ i ∈ s, w i * Real.exp (C⁻¹ * |X i ω| ^ γ)) := by
      intro ω
      let t : ι → ℝ := fun i ↦ (C⁻¹) ^ (q / γ) * |X i ω| ^ q
      have ht_nn : ∀ i ∈ s, 0 ≤ t i := fun i _ ↦
        mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr hC.le) _) (Real.rpow_nonneg (abs_nonneg _) _)
      have ht_pow : ∀ i, (t i) ^ α = C⁻¹ * |X i ω| ^ γ := fun i ↦ by
        dsimp only [t, α]
        rw [Real.mul_rpow (Real.rpow_nonneg (inv_nonneg.mpr hC.le) _)
              (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul (inv_nonneg.mpr hC.le), div_mul_div_cancel₀ hγ.ne', div_self hq.ne',
          Real.rpow_one, ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hq.ne']
      have hS_nn : 0 ≤ ∑ i ∈ s, w i * t i :=
        Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw_nonneg i hi) (ht_nn i hi)
      have hphi_le : ∀ x : ℝ, 0 ≤ x →
          Real.exp ((x + a) ^ α) ≤ Real.exp (q / γ) * Real.exp (x ^ α) := fun x hx ↦ by
        rw [← Real.exp_add, ← ha_pow, add_comm (a ^ α)]
        exact Real.exp_le_exp.mpr (Real.rpow_add_le_add_rpow hx ha.le hαpos.le hαle1)
      rw [weighted_lp_avg_rpow_eq hγ hq hC hw_nonneg]
      calc Real.exp ((∑ i ∈ s, w i * t i) ^ α)
          ≤ Real.exp ((∑ i ∈ s, w i * t i + a) ^ α) :=
            Real.exp_le_exp.mpr (Real.rpow_le_rpow hS_nn (by linarith) hαpos.le)
        _ ≤ w0 * Real.exp ((0 + a) ^ α) + ∑ i ∈ s, w i * Real.exp ((t i + a) ^ α) :=
            convexOn_sub_sum_le (convexOn_exp_add_rpow hαpos) hw_nonneg hw_sum ht_nn
        _ ≤ w0 * Real.exp (q / γ) +
              ∑ i ∈ s, w i * (Real.exp (q / γ) * Real.exp ((t i) ^ α)) := by
            rw [zero_add, ha_pow]
            gcongr with i hi
            · exact hw_nonneg i hi
            · exact hphi_le (t i) (ht_nn i hi)
        _ = Real.exp (q / γ) * (w0 + ∑ i ∈ s, w i * Real.exp (C⁻¹ * |X i ω| ^ γ)) := by
            rw [mul_add, Finset.mul_sum]
            congr 1
            · ring
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [ht_pow i]; ring
    have hdom : Integrable
        (fun ω ↦ Real.exp (q / γ) * (w0 + ∑ i ∈ s, w i * Real.exp (C⁻¹ * |X i ω| ^ γ))) P :=
      ((integrable_const w0).add (integrable_finset_sum_fun s fun i hi ↦
        (hX i hi).integrable_exp.const_mul (w i))).const_mul _
    have hint : Integrable (fun ω ↦ Real.exp (C⁻¹ * |Z ω| ^ γ)) P :=
      hdom.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpt ω)
    have hfin : HasFiniteStretchedExpMoment P γ C Z := ⟨hγ, hC, hint⟩
    have hB : 1 ≤ 2 * Real.exp (q / γ) := by
      linarith [Real.one_le_exp (div_nonneg hq.le hγ.le)]
    have hM : ∫ ω, Real.exp (C⁻¹ * |Z ω| ^ γ) ∂P ≤ 2 * Real.exp (q / γ) := by
      calc ∫ ω, Real.exp (C⁻¹ * |Z ω| ^ γ) ∂P
          ≤ ∫ ω, Real.exp (q / γ) * (w0 + ∑ i ∈ s, w i * Real.exp (C⁻¹ * |X i ω| ^ γ)) ∂P :=
            integral_mono hint hdom hpt
        _ = Real.exp (q / γ) * (w0 + ∑ i ∈ s, w i * ∫ ω, Real.exp (C⁻¹ * |X i ω| ^ γ) ∂P) := by
            rw [integral_const_mul, integral_add (integrable_const w0)
                (integrable_finset_sum_fun s fun i hi ↦ (hX i hi).integrable_exp.const_mul (w i)),
              integral_const, probReal_univ, smul_eq_mul, one_mul,
              integral_finset_sum_fun s fun i hi ↦ (hX i hi).integrable_exp.const_mul (w i)]
            congr 2
            refine Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
        _ ≤ Real.exp (q / γ) * (w0 + ∑ i ∈ s, w i * 2) := by
            gcongr with i hi
            · exact hw_nonneg i hi
            · exact (hX i hi).integral_exp_le
        _ = Real.exp (q / γ) * (w0 + (∑ i ∈ s, w i) * 2) := by rw [Finset.sum_mul]
        _ ≤ Real.exp (q / γ) * 2 := by gcongr; dsimp [w0]; linarith
        _ = 2 * Real.exp (q / γ) := mul_comm _ _
    exact hfin.hasStretchedExpMoment_of_integral_le hB hM

/-- Weighted `L^q`-average stability for weights summing to at most `W > 0`. -/
theorem hasStretchedExpMoment_weighted_lp_avg_of_sum_le
    {P : Measure Ω} [IsProbabilityMeasure P] {γ q C W : ℝ}
    {s : Finset ι} {w : ι → ℝ} {X : ι → Ω → ℝ}
    (hγ : 0 < γ) (hq : 0 < q) (hC : 0 < C) (hW : 0 < W)
    (hw_nonneg : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i ≤ W)
    (hX : ∀ i ∈ s, HasStretchedExpMoment P γ C (X i)) :
    HasStretchedExpMoment P γ (W ^ (γ / q) * (2 * Real.exp (q / γ) * C))
      (fun ω ↦ (∑ i ∈ s, w i * |X i ω| ^ q) ^ (1 / q)) := by
  have hnorm := hasStretchedExpMoment_weighted_lp_avg hγ hq hC
    (w := fun i ↦ w i / W)
    (fun i hi ↦ div_nonneg (hw_nonneg i hi) hW.le)
    (by rw [← Finset.sum_div]; exact (div_le_one hW).mpr hw_sum)
    hX
  have ha_pos : 0 < W ^ (1 / q) := Real.rpow_pos_of_pos hW _
  have hscaled := hnorm.const_mul_exact ha_pos.ne'
  have hscale_eq : |W ^ (1 / q)| ^ γ = W ^ (γ / q) := by
    rw [abs_of_pos ha_pos, ← Real.rpow_mul hW.le, one_div_mul_eq_div]
  have hfun_eq : (fun ω ↦ W ^ (1 / q) * (∑ i ∈ s, w i / W * |X i ω| ^ q) ^ (1 / q)) =
      (fun ω ↦ (∑ i ∈ s, w i * |X i ω| ^ q) ^ (1 / q)) := by
    ext ω
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, w i / W * |X i ω| ^ q :=
      Finset.sum_nonneg fun i hi ↦
        mul_nonneg (div_nonneg (hw_nonneg i hi) hW.le) (Real.rpow_nonneg (abs_nonneg _) _)
    rw [← Real.mul_rpow hW.le hsum_nonneg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hW.ne']
  rw [hscale_eq, hfun_eq] at hscaled
  exact hscaled

end WeightedLpAverage

/-! ### 6. Concrete positive and negative witnesses -/

section Witnesses

/-- Positive witness: a non-constant Bernoulli random variable on `Bool` with uniform probability
measure satisfies `HasStretchedExpMoment` at `γ = 1, C = 2`. -/
theorem hasStretchedExpMoment_bool_witness :
    let P : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    IsProbabilityMeasure P ∧ HasStretchedExpMoment P 1 2 (fun b ↦ if b then (1 : ℝ) else 0) := by
  intro P
  have hP : IsProbabilityMeasure P := by
    constructor
    simp only [P, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (mem_univ _), mul_one]
    exact ENNReal.inv_two_add_inv_two
  refine ⟨hP, zero_lt_one, zero_lt_two, Integrable.of_finite, ?_⟩
  have hexp_half : Real.exp (2⁻¹ : ℝ) ≤ 2 := by
    have hsq : Real.exp (2⁻¹ : ℝ) ^ 2 ≤ 2 ^ 2 := by
      rw [sq, ← Real.exp_add]
      have hhalf : (2⁻¹ : ℝ) + 2⁻¹ = 1 := by norm_num
      rw [hhalf]
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (2⁻¹ : ℝ)]
  have hfin1 : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  have hfin2 : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
  have hint : ∫ b, Real.exp (2⁻¹ * |if b then (1 : ℝ) else 0| ^ (1 : ℝ)) ∂P =
      2⁻¹ * Real.exp (2⁻¹ : ℝ) + 2⁻¹ * 1 := by
    have h1 : Integrable (fun b : Bool ↦ Real.exp (2⁻¹ * |if b then (1 : ℝ) else 0| ^ (1 : ℝ)))
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) := Integrable.of_finite
    have h2 : Integrable (fun b : Bool ↦ Real.exp (2⁻¹ * |if b then (1 : ℝ) else 0| ^ (1 : ℝ)))
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) := Integrable.of_finite
    dsimp only [P]
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp [ENNReal.toReal_inv]
  rw [hint]
  linarith

/-- Negative witness: on `ℕ` equipped with the geometric probability measure `P({n}) = 2^{-(n+1)}`,
the random variable `n ↦ exp n` fails `IsStretchedExpBounded` for every exponent `γ > 0`. -/
theorem not_isStretchedExpBounded_nat_exp_witness :
    let P : Measure ℕ := Measure.sum (fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1) • Measure.dirac n)
    IsProbabilityMeasure P ∧
      ∀ γ : ℝ, 0 < γ → ¬ IsStretchedExpBounded P γ (fun n ↦ Real.exp n) := by
  intro P
  have hP : IsProbabilityMeasure P := by
    constructor
    simp only [P, Measure.sum_apply _ MeasurableSet.univ, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _), mul_one]
    have hgeom : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) = (2⁻¹ : ℝ≥0∞) * ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n := by
      rw [← ENNReal.tsum_mul_left]
      congr 1; ext n; rw [pow_succ']
    rw [hgeom, ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ :=
      ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr (by norm_num))
        ENNReal.inv_two_add_inv_two.symm
    rw [hsub, ENNReal.mul_inv_cancel (by simp) (by simp)]
  refine ⟨hP, fun γ hγ ⟨C, hC⟩ ↦ ?_⟩
  have hint := hC.integrable_exp
  have hCpos := hC.scale_pos
  have hM := hC.integral_exp_le
  have hbound : ∀ n : ℕ,
      (2⁻¹ : ℝ) ^ (n + 1) * Real.exp (C⁻¹ * Real.exp (γ * n)) ≤ 2 := by
    intro n
    have hpt_le : ∫ k in ({n} : Set ℕ), Real.exp (C⁻¹ * |Real.exp k| ^ γ) ∂P ≤
        ∫ k, Real.exp (C⁻¹ * |Real.exp k| ^ γ) ∂P :=
      setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    have hsingle : ∫ k in ({n} : Set ℕ), Real.exp (C⁻¹ * |Real.exp k| ^ γ) ∂P =
        (P {n}).toReal * Real.exp (C⁻¹ * |Real.exp n| ^ γ) := by
      rw [integral_singleton, smul_eq_mul, measureReal_def]
    have hPn : P {n} = (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
      dsimp only [P]
      rw [Measure.sum_apply _ (measurableSet_singleton n), tsum_eq_single n]
      · simp
      · intro k hk
        simp [Measure.dirac_apply' _ (measurableSet_singleton n), Ne.symm hk]
    have habs : |Real.exp n| ^ γ = Real.exp (γ * n) := by
      rw [abs_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm (n : ℝ) γ]
    rw [hsingle, hPn, habs, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hpt_le
    exact hpt_le.trans hM
  have hquad : ∀ n : ℕ, (γ * n) ^ 2 / 2 ≤ Real.exp (γ * n) := by
    intro n
    have hnonneg : 0 ≤ γ * n := mul_nonneg hγ.le (Nat.cast_nonneg n)
    have hterm : (γ * n) ^ 2 / ((2 : ℕ).factorial : ℝ) ≤
        ∑ i ∈ Finset.range 3, (γ * n) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg hnonneg i) (Nat.cast_nonneg _))
        (by decide)
    simpa [Nat.factorial] using hterm.trans (Real.sum_le_exp_of_nonneg hnonneg 3)
  have hcoeff : 0 < C⁻¹ * γ ^ 2 / 2 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * Real.log 2 + Real.log 2 + 1) / (C⁻¹ * γ ^ 2 / 2))
  set n := max N 1
  have hn_pos : (1 : ℝ) ≤ n := by exact_mod_cast le_max_right N 1
  have hn_gt : (2 * Real.log 2 + Real.log 2 + 1) / (C⁻¹ * γ ^ 2 / 2) < n :=
    lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
  have h1 : (2 * Real.log 2 + Real.log 2 + 1) < (C⁻¹ * γ ^ 2 / 2) * n := by
    linarith [(div_lt_iff₀ hcoeff).mp hn_gt]
  have h2 : (n + 1 : ℝ) * Real.log 2 + Real.log 2 < (C⁻¹ * γ ^ 2 / 2) * (n : ℝ) ^ 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    nlinarith
  have h3 : (n + 1 : ℝ) * Real.log 2 + Real.log 2 < C⁻¹ * Real.exp (γ * n) := by
    have hmul : (C⁻¹ * γ ^ 2 / 2) * (n : ℝ) ^ 2 = C⁻¹ * ((γ * n) ^ 2 / 2) := by ring
    have h4 : C⁻¹ * ((γ * n) ^ 2 / 2) ≤ C⁻¹ * Real.exp (γ * n) :=
      mul_le_mul_of_nonneg_left (hquad n) (inv_nonneg.mpr hCpos.le)
    linarith
  have h4 := hbound n
  have h2pow : Real.exp ((n + 1 : ℝ) * Real.log 2) = (2 : ℝ) ^ (n + 1) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log two_pos, Real.rpow_add two_pos,
      Real.rpow_natCast, Real.rpow_one, ← pow_succ]
  have h5 : (2⁻¹ : ℝ) ^ (n + 1) * Real.exp (C⁻¹ * Real.exp (γ * n)) =
      Real.exp (C⁻¹ * Real.exp (γ * n) - (n + 1 : ℝ) * Real.log 2) := by
    rw [Real.exp_sub, h2pow, div_eq_inv_mul, inv_pow]
  rw [h5] at h4
  have h6 : Real.exp (Real.log 2) <
      Real.exp (C⁻¹ * Real.exp (γ * n) - (n + 1 : ℝ) * Real.log 2) :=
    Real.exp_lt_exp.mpr (by linarith)
  rw [Real.exp_log two_pos] at h6
  linarith

end Witnesses

end ProbabilityTheory
