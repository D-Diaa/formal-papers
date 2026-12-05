module

public import PaperLib.Probability.ExtremeValue.TailClass
public import TauCeti.Probability.Distributions.Logistic.Basic

import TauCeti.Probability.Distributions.Exponential.Quantile
import TauCeti.Probability.Distributions.Weibull.Quantile

/-!
# Weibull-Type Tail Second-Order Condition and Reciprocal Right-Tail Quantiles

Reciprocal right-tail quantile function (RTQF) $U(t) = F^{\leftarrow}(1 - 1/t)$ and the first-
and second-order Weibull-type tail quantile conditions (Gardes–Girard 2008;
Dierckx–Goegebeur–Guillou 2009; Caeiro–Gomes–Henriques-Rodrigues 2022), together with their
Karamata/Von Mises integral formulation, uniform-increment bounds, and canonical distribution
instances.

## Main declarations

* `ProbabilityTheory.reciprocalRightTailQuantile`: RTQF $t \mapsto F^{\leftarrow}(1 - 1/t)$,
  `_def`, `_apply`, `_cdf` bridge to `MeasureTheory.Measure.quantile`, monotonicity, measurability,
  and exact closed forms for `expMeasure 1`, `weibullMeasure k lam`, `gumbelMeasure μ 1`,
  `logisticMeasure 0 1`, and `ProbabilityTheory.halfLogisticCdf`.
* `ProbabilityTheory.halfLogisticCdf`: half-logistic CDF $1 - 2/(1 + \mathrm{e}^x)$ ($x > 0$),
  continuity, `IsCdf`, infinite right endpoint, and RTQF closed form.
* `ProbabilityTheory.weibullSlowlyVarying`, `ProbabilityTheory.HasWeibullTailQuantile`,
  `ProbabilityTheory.secondOrderAux`, `ProbabilityTheory.HasWeibullSecondOrder`,
  `ProbabilityTheory.HasWeibullSecondOrderVonMises`: Weibull slowly varying factor
  $L(t) = U(\mathrm{e}^t)/t^\theta$, first-order condition, $H_\beta$, pointwise SOC, and
  Karamata-integral Von Mises SOC with implication to pointwise SOC, uniform-increment bounds,
  and local rate-function stability.
* `ProbabilityTheory.hasWeibullSecondOrderVonMises_cdf_expMeasure`,
  `ProbabilityTheory.hasWeibullSecondOrderVonMises_cdf_weibullMeasure`,
  `ProbabilityTheory.hasWeibullSecondOrderVonMises_cdf_gumbelMeasure`,
  `ProbabilityTheory.hasWeibullSecondOrderVonMises_halfLogisticCdf`,
  `ProbabilityTheory.tendsto_weibullSlowlyVarying_logisticMeasure_div`,
  `ProbabilityTheory.not_hasWeibullSecondOrder_cdf_logisticMeasure_neg_log_two`,
  `ProbabilityTheory.exists_pointwise_secondOrder_not_uniform_increment`.
-/

@[expose] public section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped Asymptotics

namespace ProbabilityTheory

/-! ### 1. Reciprocal Right-Tail Quantile Function and Canonical Distributions -/

section ReciprocalRightTailQuantile

/-- Reciprocal right-tail quantile function (RTQF) `t ↦ genInvCdf F (1 - 1 / t)`. -/
noncomputable def reciprocalRightTailQuantile (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  genInvCdf F (1 - 1 / t)

/-- Function-level unfolding of `ProbabilityTheory.reciprocalRightTailQuantile`. -/
theorem reciprocalRightTailQuantile_def (F : ℝ → ℝ) :
    reciprocalRightTailQuantile F = fun t ↦ genInvCdf F (1 - 1 / t) := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.reciprocalRightTailQuantile`. -/
@[simp, grind =] theorem reciprocalRightTailQuantile_apply (F : ℝ → ℝ) (t : ℝ) :
    reciprocalRightTailQuantile F t = genInvCdf F (1 - 1 / t) := (rfl)

/-- Bridge between `reciprocalRightTailQuantile (cdf μ)` and `Measure.quantile μ`. -/
theorem reciprocalRightTailQuantile_cdf (μ : Measure ℝ) (t : ℝ) :
    reciprocalRightTailQuantile (cdf μ) t = μ.quantile (1 - 1 / t) := by
  rw [reciprocalRightTailQuantile_apply, genInvCdf_cdf]

private lemma one_sub_one_div_mem_Ioo {t : ℝ} (ht : 1 < t) : 1 - 1 / t ∈ Ioo (0 : ℝ) 1 :=
  ⟨sub_pos.mpr ((div_lt_one (zero_lt_one.trans ht)).mpr ht),
    sub_lt_self 1 (one_div_pos.mpr (zero_lt_one.trans ht))⟩

/-- For any `IsCdf F`, `reciprocalRightTailQuantile F` is monotone on `(1, ∞)`. -/
theorem IsCdf.monotoneOn_reciprocalRightTailQuantile {F : ℝ → ℝ} (hF : IsCdf F) :
    MonotoneOn (reciprocalRightTailQuantile F) (Ioi 1) := fun _ ht₁ _ ht₂ hle ↦
  hF.genInvCdf_mono (one_sub_one_div_mem_Ioo ht₁).1
    (sub_le_sub_left (one_div_le_one_div_of_le (zero_lt_one.trans ht₁) hle) 1)
    (one_sub_one_div_mem_Ioo ht₂).2

/-- Monotonicity of `reciprocalRightTailQuantile F` for `1 < t₁ ≤ t₂` under `IsCdf F`. -/
theorem IsCdf.reciprocalRightTailQuantile_mono {F : ℝ → ℝ} (hF : IsCdf F) {t₁ t₂ : ℝ}
    (ht₁ : 1 < t₁) (hle : t₁ ≤ t₂) :
    reciprocalRightTailQuantile F t₁ ≤ reciprocalRightTailQuantile F t₂ :=
  hF.monotoneOn_reciprocalRightTailQuantile ht₁ (ht₁.trans_le hle) hle

/-- Galois characterization of `reciprocalRightTailQuantile F` for `1 < t` under `IsCdf F`. -/
theorem IsCdf.reciprocalRightTailQuantile_le_iff {F : ℝ → ℝ} (hF : IsCdf F) {t x : ℝ}
    (ht : 1 < t) : reciprocalRightTailQuantile F t ≤ x ↔ 1 - 1 / t ≤ F x := by
  have hu := one_sub_one_div_mem_Ioo ht
  rw [reciprocalRightTailQuantile_apply, hF.genInvCdf_le_iff hu.1 hu.2]

/-- For any `IsCdf F`, `reciprocalRightTailQuantile F` is Borel measurable. -/
theorem IsCdf.measurable_reciprocalRightTailQuantile {F : ℝ → ℝ} (hF : IsCdf F) :
    Measurable (reciprocalRightTailQuantile F) := by
  have hq : Measurable (genInvCdf F) := by
    simpa only [funext hF.quantile_measure] using hF.toStieltjesFunction.measure.measurable_quantile
  exact hq.comp (measurable_const.sub (measurable_const.div measurable_id))

/-- Exact RTQF for `expMeasure 1`: `Real.log t` for `1 < t`. -/
theorem reciprocalRightTailQuantile_cdf_expMeasure {t : ℝ} (ht : 1 < t) :
    reciprocalRightTailQuantile (cdf (expMeasure 1)) t = Real.log t := by
  rw [reciprocalRightTailQuantile_cdf, quantile_expMeasure one_pos (one_sub_one_div_mem_Ioo ht),
    div_one, sub_sub_cancel, one_div, Real.log_inv, neg_neg]

/-- Exact RTQF for `weibullMeasure k lam` (`k > 0, lam > 0`): `lam * (Real.log t) ^ (1 / k)`. -/
theorem reciprocalRightTailQuantile_cdf_weibullMeasure {k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam)
    {t : ℝ} (ht : 1 < t) :
    reciprocalRightTailQuantile (cdf (weibullMeasure k lam)) t = lam * (Real.log t) ^ (1 / k) := by
  rw [reciprocalRightTailQuantile_cdf, quantile_weibullMeasure hk hlam (one_sub_one_div_mem_Ioo ht),
    sub_sub_cancel, one_div, Real.log_inv, neg_neg]

/-- Exact RTQF for `gumbelMeasure μ 1`: `μ - Real.log (-Real.log (1 - 1 / t))` for `1 < t`. -/
theorem reciprocalRightTailQuantile_cdf_gumbelMeasure (μ : ℝ) {t : ℝ} (ht : 1 < t) :
    reciprocalRightTailQuantile (cdf (gumbelMeasure μ 1)) t =
      μ - Real.log (-Real.log (1 - 1 / t)) := by
  rw [reciprocalRightTailQuantile_cdf,
    quantile_gumbelMeasure one_pos μ (one_sub_one_div_mem_Ioo ht), one_mul]

/-- Exact RTQF for `logisticMeasure 0 1`: `Real.log (t - 1)` for `1 < t`. -/
theorem reciprocalRightTailQuantile_cdf_logisticMeasure {t : ℝ} (ht : 1 < t) :
    reciprocalRightTailQuantile (cdf (logisticMeasure 0 1)) t = Real.log (t - 1) := by
  rw [reciprocalRightTailQuantile_cdf,
    quantile_logisticMeasure one_pos 0 (one_sub_one_div_mem_Ioo ht), zero_add, one_mul,
    show (1 - 1 / t) / (1 - (1 - 1 / t)) = t - 1 by
      field_simp [(zero_lt_one.trans ht).ne']; ring]

/-- Half-logistic CDF: `0` for `x ≤ 0`, and `1 - 2 / (1 + Real.exp x)` for `x > 0`. -/
noncomputable def halfLogisticCdf (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else 1 - 2 / (1 + Real.exp x)

/-- Unfolding of `ProbabilityTheory.halfLogisticCdf`. -/
theorem halfLogisticCdf_def (x : ℝ) :
    halfLogisticCdf x = if x ≤ 0 then 0 else 1 - 2 / (1 + Real.exp x) := (rfl)

/-- On `x ≤ 0`, `halfLogisticCdf x = 0`. -/
@[simp, grind =] theorem halfLogisticCdf_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    halfLogisticCdf x = 0 := ite_eq_left hx

/-- On `0 < x`, `halfLogisticCdf x = 1 - 2 / (1 + Real.exp x)`. -/
@[simp, grind =] theorem halfLogisticCdf_of_pos {x : ℝ} (hx : 0 < x) :
    halfLogisticCdf x = 1 - 2 / (1 + Real.exp x) := ite_eq_right hx.not_ge

/-- The half-logistic CDF `halfLogisticCdf` is continuous on `ℝ`. -/
theorem continuous_halfLogisticCdf : Continuous halfLogisticCdf := by
  have hcont_pos : Continuous (fun y : ℝ ↦ 1 - 2 / (1 + Real.exp y)) :=
    continuous_const.sub (continuous_const.div (continuous_const.add Real.continuous_exp)
      fun y ↦ (add_pos one_pos (Real.exp_pos y)).ne')
  rw [continuous_iff_continuousAt]; intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      ((eventually_lt_nhds hx).mono fun _ hy ↦ (halfLogisticCdf_of_nonpos hy.le).symm)
  · have hleft : ContinuousWithinAt halfLogisticCdf (Iic 0) 0 :=
      (continuousOn_const (c := (0 : ℝ)) 0 le_rfl).congr
        (fun _ hy ↦ halfLogisticCdf_of_nonpos hy) (halfLogisticCdf_of_nonpos le_rfl)
    have hval0 : (1 : ℝ) - 2 / (1 + Real.exp 0) = 0 := by norm_num
    have hright : ContinuousWithinAt halfLogisticCdf (Ici 0) 0 :=
      hcont_pos.continuousWithinAt.congr (fun y hy ↦ (eq_or_lt_of_le hy).elim
        (fun h ↦ by rw [← h, halfLogisticCdf_of_nonpos le_rfl, hval0])
        (fun h ↦ halfLogisticCdf_of_pos h)) (by rw [halfLogisticCdf_of_nonpos le_rfl, hval0])
    exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩
  · exact hcont_pos.continuousAt.congr
      ((eventually_gt_nhds hx).mono fun _ hy ↦ (halfLogisticCdf_of_pos hy).symm)

/-- The half-logistic CDF `halfLogisticCdf` satisfies `ProbabilityTheory.IsCdf`. -/
theorem isCdf_halfLogisticCdf : IsCdf halfLogisticCdf := by
  refine isCdf_iff.mpr ⟨?_, fun x ↦ continuous_halfLogisticCdf.continuousAt.continuousWithinAt,
    tendsto_const_nhds.congr' ((eventually_le_atBot 0).mono fun _ hx ↦
      (halfLogisticCdf_of_nonpos hx).symm), ?_⟩
  · intro x y hxy
    by_cases hx : x ≤ 0
    · rw [halfLogisticCdf_of_nonpos hx]
      by_cases hy : y ≤ 0
      · rw [halfLogisticCdf_of_nonpos hy]
      · have hy0 : 0 < y := not_le.mp hy
        rw [halfLogisticCdf_of_pos hy0, sub_nonneg, div_le_one (by positivity)]
        linarith [Real.one_le_exp hy0.le]
    · have hx0 : 0 < x := not_le.mp hx
      rw [halfLogisticCdf_of_pos hx0, halfLogisticCdf_of_pos (hx0.trans_le hxy)]; gcongr
  · have hlim : Tendsto (fun x : ℝ ↦ 1 - 2 / (1 + Real.exp x)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_left _ 1 Real.tendsto_exp_atTop))
    exact hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦
      (halfLogisticCdf_of_pos hx).symm)

/-- `halfLogisticCdf` has an infinite right endpoint. -/
theorem hasInfiniteRightEndpoint_halfLogisticCdf : HasInfiniteRightEndpoint halfLogisticCdf := by
  rw [hasInfiniteRightEndpoint_iff]; intro x
  by_cases hx : x ≤ 0
  · rw [halfLogisticCdf_of_nonpos hx]; exact zero_lt_one
  · rw [halfLogisticCdf_of_pos (not_le.mp hx)]
    linarith [show 0 < 2 / (1 + Real.exp x) by positivity]

/-- Exact RTQF for `halfLogisticCdf`: `Real.log (2 * t - 1)` for `1 < t`. -/
theorem reciprocalRightTailQuantile_halfLogisticCdf {t : ℝ} (ht : 1 < t) :
    reciprocalRightTailQuantile halfLogisticCdf t = Real.log (2 * t - 1) := by
  have ht0 : 0 < t := zero_lt_one.trans ht; have h2t : 1 < 2 * t - 1 := by linarith
  refine eq_of_forall_ge_iff fun x ↦ ?_
  rw [isCdf_halfLogisticCdf.reciprocalRightTailQuantile_le_iff ht]
  by_cases hx : x ≤ 0
  · rw [halfLogisticCdf_of_nonpos hx]
    exact ⟨fun h ↦ absurd ((one_sub_one_div_mem_Ioo ht).1.trans_le h) (lt_irrefl 0),
      fun h ↦ absurd ((Real.log_pos h2t).trans_le (h.trans hx)) (lt_irrefl 0)⟩
  · rw [halfLogisticCdf_of_pos (not_le.mp hx)]
    calc 1 - 1 / t ≤ 1 - 2 / (1 + Real.exp x)
        ↔ 2 / (1 + Real.exp x) ≤ 1 / t := sub_le_sub_iff_left 1
      _ ↔ 2 * t ≤ 1 + Real.exp x := by rw [div_le_div_iff₀ (by positivity) ht0, one_mul]
      _ ↔ 2 * t - 1 ≤ Real.exp x := by constructor <;> intro h <;> linarith
      _ ↔ Real.log (2 * t - 1) ≤ x := (Real.log_le_iff_le_exp (zero_lt_one.trans h2t)).symm

end ReciprocalRightTailQuantile

/-! ### 2. Weibull-Type First-Order and Second-Order Tail Quantile Conditions -/

section WeibullSecondOrderDefs

/-- Slowly varying Weibull tail factor `t ↦ reciprocalRightTailQuantile F (Real.exp t) / t ^ θ`. -/
noncomputable def weibullSlowlyVarying (F : ℝ → ℝ) (θ t : ℝ) : ℝ :=
  reciprocalRightTailQuantile F (Real.exp t) / t ^ θ

/-- Function-level unfolding of `ProbabilityTheory.weibullSlowlyVarying`. -/
theorem weibullSlowlyVarying_def (F : ℝ → ℝ) (θ : ℝ) :
    weibullSlowlyVarying F θ = fun t ↦ reciprocalRightTailQuantile F (Real.exp t) / t ^ θ := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.weibullSlowlyVarying`. -/
@[simp, grind =] theorem weibullSlowlyVarying_apply (F : ℝ → ℝ) (θ t : ℝ) :
    weibullSlowlyVarying F θ t = reciprocalRightTailQuantile F (Real.exp t) / t ^ θ := (rfl)

/-- First-order Weibull-type tail quantile condition: `0 < θ`, `HasInfiniteRightEndpoint F`, and
`t ↦ reciprocalRightTailQuantile F (Real.exp t)` is regularly varying of index `θ`. -/
def HasWeibullTailQuantile (F : ℝ → ℝ) (θ : ℝ) : Prop :=
  0 < θ ∧ HasInfiniteRightEndpoint F ∧
    Asymptotics.IsRegularlyVarying (fun t ↦ reciprocalRightTailQuantile F (Real.exp t)) θ

/-- Equivalence characterization of `ProbabilityTheory.HasWeibullTailQuantile`. -/
@[simp, grind =] theorem hasWeibullTailQuantile_iff {F : ℝ → ℝ} {θ : ℝ} :
    HasWeibullTailQuantile F θ ↔ 0 < θ ∧ HasInfiniteRightEndpoint F ∧
      Asymptotics.IsRegularlyVarying (fun t ↦ reciprocalRightTailQuantile F (Real.exp t)) θ :=
  Iff.rfl

/-- Definitional unfolding of `ProbabilityTheory.HasWeibullTailQuantile`. -/
theorem hasWeibullTailQuantile_def (F : ℝ → ℝ) (θ : ℝ) :
    HasWeibullTailQuantile F θ = (0 < θ ∧ HasInfiniteRightEndpoint F ∧
      Asymptotics.IsRegularlyVarying (fun t ↦ reciprocalRightTailQuantile F (Real.exp t)) θ) :=
  rfl

/-- Positivity of `θ` under `HasWeibullTailQuantile`. -/
theorem HasWeibullTailQuantile.pos_theta {F : ℝ → ℝ} {θ : ℝ} (hF : HasWeibullTailQuantile F θ) :
    0 < θ := hF.1

/-- Infinite right endpoint under `HasWeibullTailQuantile`. -/
theorem HasWeibullTailQuantile.hasInfiniteRightEndpoint {F : ℝ → ℝ} {θ : ℝ}
    (hF : HasWeibullTailQuantile F θ) : HasInfiniteRightEndpoint F := hF.2.1

/-- Regular variation of `t ↦ reciprocalRightTailQuantile F (Real.exp t)`. -/
theorem HasWeibullTailQuantile.isRegularlyVarying {F : ℝ → ℝ} {θ : ℝ}
    (hF : HasWeibullTailQuantile F θ) :
    Asymptotics.IsRegularlyVarying (fun t ↦ reciprocalRightTailQuantile F (Real.exp t)) θ := hF.2.2

/-- Slow variation of `weibullSlowlyVarying F θ` under `HasWeibullTailQuantile F θ`. -/
theorem HasWeibullTailQuantile.isSlowlyVarying {F : ℝ → ℝ} {θ : ℝ}
    (hF : HasWeibullTailQuantile F θ) : Asymptotics.IsSlowlyVarying (weibullSlowlyVarying F θ) := by
  refine (Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hF.2.2).congr
    ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  dsimp only; rw [weibullSlowlyVarying_apply, Real.rpow_neg ht.le, div_eq_mul_inv, mul_comm]

/-- Uniqueness of the Weibull tail index `θ` in `HasWeibullTailQuantile`. -/
theorem HasWeibullTailQuantile.theta_unique {F : ℝ → ℝ} {θ₁ θ₂ : ℝ}
    (h₁ : HasWeibullTailQuantile F θ₁) (h₂ : HasWeibullTailQuantile F θ₂) : θ₁ = θ₂ :=
  h₁.2.2.index_unique h₂.2.2

/-- Second-order auxiliary function `H_β(x) = log x` if `β = 0`, else `(x ^ β - 1) / β`. -/
noncomputable def secondOrderAux (β x : ℝ) : ℝ :=
  if β = 0 then Real.log x else (x ^ β - 1) / β

/-- Function-level unfolding of `ProbabilityTheory.secondOrderAux`. -/
theorem secondOrderAux_def (β : ℝ) :
    secondOrderAux β = fun x ↦ if β = 0 then Real.log x else (x ^ β - 1) / β := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.secondOrderAux`. -/
@[simp, grind =] theorem secondOrderAux_apply (β x : ℝ) :
    secondOrderAux β x = if β = 0 then Real.log x else (x ^ β - 1) / β := (rfl)

/-- Value of `secondOrderAux 0 x`. -/
theorem secondOrderAux_zero (x : ℝ) : secondOrderAux 0 x = Real.log x := by simp

/-- Value of `secondOrderAux β x` when `β ≠ 0`. -/
theorem secondOrderAux_of_ne_zero {β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    secondOrderAux β x = (x ^ β - 1) / β := ite_eq_right hβ

/-- `secondOrderAux β 1 = 0` for every `β : ℝ`. -/
theorem secondOrderAux_one (β : ℝ) : secondOrderAux β 1 = 0 := by
  by_cases hβ : β = 0 <;> simp [hβ]

/-- Integral representation `∫ u in 1..x, u ^ (β - 1) = secondOrderAux β x` for `x > 0`. -/
theorem integral_rpow_sub_one_eq_secondOrderAux {β x : ℝ} (hx : 0 < x) :
    (∫ u in (1 : ℝ)..x, u ^ (β - 1)) = secondOrderAux β x := by
  by_cases hβ : β = 0
  · subst hβ; rw [secondOrderAux_zero]
    have heq : (fun u : ℝ ↦ u ^ ((0 : ℝ) - 1)) = fun u ↦ u⁻¹ := by ext u; simp [Real.rpow_neg_one]
    rw [heq, integral_inv_of_pos one_pos hx, div_one]
  · rw [secondOrderAux_of_ne_zero hβ,
      integral_rpow (Or.inr ⟨fun h ↦ hβ (by linarith), notMem_uIcc_of_lt one_pos hx⟩),
      show β - 1 + 1 = β by ring, Real.one_rpow]

/-- Pointwise Weibull-type second-order tail quantile condition with tail index `θ > 0`,
second-order parameter `β ≤ 0`, and rate function `B : ℝ → ℝ` satisfying `B t → 0`. -/
def HasWeibullSecondOrder (F : ℝ → ℝ) (θ β : ℝ) (B : ℝ → ℝ) : Prop :=
  0 < θ ∧ β ≤ 0 ∧ HasWeibullTailQuantile F θ ∧ Tendsto B atTop (𝓝 0) ∧
    ((∃ c > 0, (∀ t, B t = 0) ∧ ∀ᶠ t in atTop, weibullSlowlyVarying F θ t = c) ∨
      (Asymptotics.IsRegularlyVarying (fun t ↦ |B t|) β ∧
        ∀ x > 0, Tendsto (fun t ↦ (Real.log (weibullSlowlyVarying F θ (t * x)) -
          Real.log (weibullSlowlyVarying F θ t)) / B t) atTop (𝓝 (secondOrderAux β x))))

/-- Characterization of `ProbabilityTheory.HasWeibullSecondOrder`. -/
@[simp, grind =] theorem hasWeibullSecondOrder_iff {F : ℝ → ℝ} {θ β : ℝ} {B : ℝ → ℝ} :
    HasWeibullSecondOrder F θ β B ↔ 0 < θ ∧ β ≤ 0 ∧ HasWeibullTailQuantile F θ ∧
      Tendsto B atTop (𝓝 0) ∧ ((∃ c > 0, (∀ t, B t = 0) ∧
        ∀ᶠ t in atTop, weibullSlowlyVarying F θ t = c) ∨
        (Asymptotics.IsRegularlyVarying (fun t ↦ |B t|) β ∧
          ∀ x > 0, Tendsto (fun t ↦ (Real.log (weibullSlowlyVarying F θ (t * x)) -
            Real.log (weibullSlowlyVarying F θ t)) / B t) atTop (𝓝 (secondOrderAux β x)))) :=
  Iff.rfl

/-- Definitional unfolding of `ProbabilityTheory.HasWeibullSecondOrder`. -/
theorem hasWeibullSecondOrder_def (F : ℝ → ℝ) (θ β : ℝ) (B : ℝ → ℝ) :
    HasWeibullSecondOrder F θ β B = (0 < θ ∧ β ≤ 0 ∧ HasWeibullTailQuantile F θ ∧
      Tendsto B atTop (𝓝 0) ∧ ((∃ c > 0, (∀ t, B t = 0) ∧
        ∀ᶠ t in atTop, weibullSlowlyVarying F θ t = c) ∨
        (Asymptotics.IsRegularlyVarying (fun t ↦ |B t|) β ∧
          ∀ x > 0, Tendsto (fun t ↦ (Real.log (weibullSlowlyVarying F θ (t * x)) -
            Real.log (weibullSlowlyVarying F θ t)) / B t) atTop (𝓝 (secondOrderAux β x))))) := rfl

/-- Von Mises / Karamata-integral Weibull-type second-order condition, providing uniform
increment regularity for `log (weibullSlowlyVarying F θ t)`. -/
def HasWeibullSecondOrderVonMises (F : ℝ → ℝ) (θ β : ℝ) (B : ℝ → ℝ) : Prop :=
  0 < θ ∧ β ≤ 0 ∧ HasWeibullTailQuantile F θ ∧ Tendsto B atTop (𝓝 0) ∧
    (∀ᶠ t in atTop, 0 < weibullSlowlyVarying F θ t) ∧
    ∃ (t₀ : ℝ) (b : ℝ → ℝ), 0 < t₀ ∧ ContinuousOn b (Ici t₀) ∧
      (∀ t ≥ t₀, 0 < weibullSlowlyVarying F θ t) ∧
      (∀ t ≥ t₀, Real.log (weibullSlowlyVarying F θ t) -
        Real.log (weibullSlowlyVarying F θ t₀) = ∫ u in t₀..t, b u / u) ∧
      (((∀ t, B t = 0) ∧ (∀ t ≥ t₀, b t = 0)) ∨
        (Asymptotics.IsRegularlyVarying (fun t ↦ |B t|) β ∧
          (∀ᶠ t in atTop, B t ≠ 0) ∧ Tendsto (fun t ↦ b t / B t) atTop (𝓝 1)))

/-- Characterization of `ProbabilityTheory.HasWeibullSecondOrderVonMises`. -/
@[simp, grind =] theorem hasWeibullSecondOrderVonMises_iff {F : ℝ → ℝ} {θ β : ℝ} {B : ℝ → ℝ} :
    HasWeibullSecondOrderVonMises F θ β B ↔
      0 < θ ∧ β ≤ 0 ∧ HasWeibullTailQuantile F θ ∧ Tendsto B atTop (𝓝 0) ∧
        (∀ᶠ t in atTop, 0 < weibullSlowlyVarying F θ t) ∧
        ∃ (t₀ : ℝ) (b : ℝ → ℝ), 0 < t₀ ∧ ContinuousOn b (Ici t₀) ∧
          (∀ t ≥ t₀, 0 < weibullSlowlyVarying F θ t) ∧
          (∀ t ≥ t₀, Real.log (weibullSlowlyVarying F θ t) -
            Real.log (weibullSlowlyVarying F θ t₀) = ∫ u in t₀..t, b u / u) ∧
          (((∀ t, B t = 0) ∧ (∀ t ≥ t₀, b t = 0)) ∨
            (Asymptotics.IsRegularlyVarying (fun t ↦ |B t|) β ∧
              (∀ᶠ t in atTop, B t ≠ 0) ∧ Tendsto (fun t ↦ b t / B t) atTop (𝓝 1))) := Iff.rfl

/-- Definitional unfolding of `ProbabilityTheory.HasWeibullSecondOrderVonMises`. -/
theorem hasWeibullSecondOrderVonMises_def (F : ℝ → ℝ) (θ β : ℝ) (B : ℝ → ℝ) :
    HasWeibullSecondOrderVonMises F θ β B =
      (0 < θ ∧ β ≤ 0 ∧ HasWeibullTailQuantile F θ ∧ Tendsto B atTop (𝓝 0) ∧
        (∀ᶠ t in atTop, 0 < weibullSlowlyVarying F θ t) ∧
        ∃ (t₀ : ℝ) (b : ℝ → ℝ), 0 < t₀ ∧ ContinuousOn b (Ici t₀) ∧
          (∀ t ≥ t₀, 0 < weibullSlowlyVarying F θ t) ∧
          (∀ t ≥ t₀, Real.log (weibullSlowlyVarying F θ t) -
            Real.log (weibullSlowlyVarying F θ t₀) = ∫ u in t₀..t, b u / u) ∧
          (((∀ t, B t = 0) ∧ (∀ t ≥ t₀, b t = 0)) ∨
            (Asymptotics.IsRegularlyVarying (fun t ↦ |B t|) β ∧
              (∀ᶠ t in atTop, B t ≠ 0) ∧ Tendsto (fun t ↦ b t / B t) atTop (𝓝 1)))) := rfl

/-- Positivity of `θ` under `HasWeibullSecondOrder`. -/
theorem HasWeibullSecondOrder.pos_theta {F : ℝ → ℝ} {θ β : ℝ} {B : ℝ → ℝ}
    (h : HasWeibullSecondOrder F θ β B) : 0 < θ := h.1

/-- Nonpositivity of `β` under `HasWeibullSecondOrder`. -/
theorem HasWeibullSecondOrder.nonpos_beta {F : ℝ → ℝ} {θ β : ℝ} {B : ℝ → ℝ}
    (h : HasWeibullSecondOrder F θ β B) : β ≤ 0 := h.2.1

/-- First-order Weibull tail quantile condition from `HasWeibullSecondOrder`. -/
theorem HasWeibullSecondOrder.hasWeibullTailQuantile {F : ℝ → ℝ} {θ β : ℝ} {B : ℝ → ℝ}
    (h : HasWeibullSecondOrder F θ β B) : HasWeibullTailQuantile F θ := h.2.2.1

/-- Rate convergence `B t → 0` under `HasWeibullSecondOrder`. -/
theorem HasWeibullSecondOrder.tendsto_rate_zero {F : ℝ → ℝ} {θ β : ℝ} {B : ℝ → ℝ}
    (h : HasWeibullSecondOrder F θ β B) : Tendsto B atTop (𝓝 0) := h.2.2.2.1

/-- Positivity of `θ` under `HasWeibullSecondOrderVonMises`. -/
theorem HasWeibullSecondOrderVonMises.pos_theta {F : ℝ → ℝ} {θ β : ℝ} {B : ℝ → ℝ}
    (h : HasWeibullSecondOrderVonMises F θ β B) : 0 < θ := h.1

/-- Nonpositivity of `β` under `HasWeibullSecondOrderVonMises`. -/
theorem HasWeibullSecondOrderVonMises.nonpos_beta {F : ℝ → ℝ} {θ β : ℝ} {B : ℝ → ℝ}
    (h : HasWeibullSecondOrderVonMises F θ β B) : β ≤ 0 := h.2.1

/-- First-order Weibull tail quantile condition from `HasWeibullSecondOrderVonMises`. -/
theorem HasWeibullSecondOrderVonMises.hasWeibullTailQuantile {F : ℝ → ℝ} {θ β : ℝ} {B : ℝ → ℝ}
    (h : HasWeibullSecondOrderVonMises F θ β B) : HasWeibullTailQuantile F θ := h.2.2.1

/-- Rate convergence `B t → 0` under `HasWeibullSecondOrderVonMises`. -/
theorem HasWeibullSecondOrderVonMises.tendsto_rate_zero {F : ℝ → ℝ} {θ β : ℝ} {B : ℝ → ℝ}
    (h : HasWeibullSecondOrderVonMises F θ β B) : Tendsto B atTop (𝓝 0) := h.2.2.2.1

/-- Slow variation of `weibullSlowlyVarying F θ` under `HasWeibullSecondOrderVonMises`. -/
theorem HasWeibullSecondOrderVonMises.isSlowlyVarying {F : ℝ → ℝ} {θ β : ℝ} {B : ℝ → ℝ}
    (h : HasWeibullSecondOrderVonMises F θ β B) :
    Asymptotics.IsSlowlyVarying (weibullSlowlyVarying F θ) :=
  h.hasWeibullTailQuantile.isSlowlyVarying

end WeibullSecondOrderDefs

/-! ### 3. Karamata-Integral Consequences: Pointwise SOC, Uniform Bounds, and Rate Stability -/

section VonMisesTheory

private lemma intervalIntegrable_div_id_of_continuousOn {t₀ a c : ℝ} (ht₀ : 0 < t₀)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Ici t₀)) (ha : t₀ ≤ a) (hc : t₀ ≤ c) :
    IntervalIntegrable (fun u ↦ b u / u) volume a c :=
  ((hb.div continuousOn_id fun _ (hu : _ ∈ Ici t₀) ↦ (ht₀.trans_le hu).ne').mono fun _ hx ↦
    mem_uIcc.mp hx |>.elim (fun h ↦ ha.trans h.1) (fun h ↦ hc.trans h.1)).intervalIntegrable
      (μ := volume)

private lemma abs_integral_le_const_mul {a b C : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hC : ∀ s ∈ Icc a b, |f s| ≤ C) :
    |∫ s in a..b, f s| ≤ C * (b - a) := by
  have hle := intervalIntegral.integral_mono_on hab hf.abs intervalIntegrable_const hC
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hle
  exact (intervalIntegral.abs_integral_le_integral_abs hab).trans hle

private lemma continuous_bExt_and_rv {t₀ β : ℝ} (ht₀ : 0 < t₀) {b B : ℝ → ℝ}
    (hb_cont : ContinuousOn b (Ici t₀))
    (hB_rv : Asymptotics.IsRegularlyVarying (fun t ↦ |B t|) β)
    (hbB_lim : Tendsto (fun t ↦ b t / B t) atTop (𝓝 1)) :
    Measurable (fun u ↦ |b (max u t₀)|) ∧
      Asymptotics.IsRegularlyVarying (fun t ↦ |b (max t t₀)|) β ∧
      ∃ T₁ > 0, t₀ ≤ T₁ ∧
        ∀ u ≥ T₁, ∀ t ≥ T₁, b u / b t = |b (max u t₀)| / |b (max t t₀)| := by
  let bExt : ℝ → ℝ := fun u ↦ b (max u t₀)
  have hbExt_meas : Measurable (fun u ↦ |bExt u|) :=
    (hb_cont.comp_continuous (continuous_id.max continuous_const)
      fun _ ↦ le_max_right _ _).abs.measurable
  have hequiv : (fun t ↦ |bExt t|) ~[atTop] fun t ↦ |B t| := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one hB_rv.eventually_ne_zero]
    have hlim : Tendsto (fun t ↦ |b t / B t|) atTop (𝓝 1) := by
      simpa only [abs_one] using hbB_lim.abs
    exact hlim.congr' ((eventually_ge_atTop t₀).mono fun t ht ↦ by
      dsimp only [bExt, Pi.div_apply]; rw [max_eq_left ht, abs_div])
  have hrv_ext := hB_rv.of_isEquivalent hequiv
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hrv_ext.eventually_pos.and (eventually_ge_atTop t₀))
  have hb_ne : ∀ u ≥ T₁, b u ≠ 0 := fun u hu ↦ by
    have hp : 0 < |bExt u| := (hT₁ u hu).1
    dsimp only [bExt] at hp; rw [max_eq_left (hT₁ u hu).2] at hp; exact abs_pos.mp hp
  have hb_sign : (∀ u ≥ T₁, 0 < b u) ∨ (∀ u ≥ T₁, b u < 0) := by
    have hsub : ∀ u, Icc T₁ u ⊆ Ici t₀ := fun _ _ hw ↦ (hT₁ T₁ le_rfl).2.trans hw.1
    rcases lt_or_gt_of_ne (hb_ne T₁ le_rfl) with hneg | hpos
    · exact Or.inr fun u hu ↦ by
        by_contra! hn; obtain ⟨c, hcm, hc0⟩ := intermediate_value_Icc hu (hb_cont.mono (hsub u))
          ⟨hneg.le, (lt_of_le_of_ne hn (hb_ne u hu).symm).le⟩; exact hb_ne c hcm.1 hc0
    · exact Or.inl fun u hu ↦ by
        by_contra! hn; obtain ⟨c, hcm, hc0⟩ := intermediate_value_Icc' hu (hb_cont.mono (hsub u))
          ⟨(lt_of_le_of_ne hn (hb_ne u hu)).le, hpos.le⟩; exact hb_ne c hcm.1 hc0
  refine ⟨hbExt_meas, hrv_ext, T₁, ht₀.trans_le (hT₁ T₁ le_rfl).2, (hT₁ T₁ le_rfl).2,
    fun u hu t ht ↦ ?_⟩
  rw [max_eq_left (hT₁ u hu).2, max_eq_left (hT₁ t ht).2]
  rcases hb_sign with hp | hn
  · rw [abs_of_pos (hp u hu), abs_of_pos (hp t ht)]
  · rw [abs_of_neg (hn u hu), abs_of_neg (hn t ht), neg_div_neg_eq]

private lemma intervalIntegral_b_div_mul {t₀ t x : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t)
    (htx : t₀ ≤ t * x) {b : ℝ → ℝ} :
    (∫ u in t..(t * x), b u / u) = ∫ v in (1 : ℝ)..x, b (t * v) / v := by
  have ht_pos : 0 < t := ht₀.trans_le ht
  have hsub := intervalIntegral.mul_integral_comp_mul_left (f := fun u ↦ b u / u) (a := 1)
    (b := x) (c := t)
  rw [mul_one] at hsub; rw [← hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v hv ↦ ?_
  have hv_pos : 0 < v := by
    have hx_pos : 0 < x := pos_of_mul_pos_right (ht₀.trans_le htx) ht_pos.le
    rcases le_total 1 x with h1x | hx1
    · rw [uIcc_of_le h1x] at hv; exact zero_lt_one.trans_le hv.1
    · rw [uIcc_of_ge hx1] at hv; exact hx_pos.trans_le hv.1
  field_simp [ht_pos.ne', hv_pos.ne']

private lemma tendstoUniformlyOn_b_div_B {t₀ β a c : ℝ} (ht₀ : 0 < t₀) (ha : 0 < a)
    {b B : ℝ → ℝ} (hb_cont : ContinuousOn b (Ici t₀))
    (hB_rv : Asymptotics.IsRegularlyVarying (fun t ↦ |B t|) β)
    (hbB_lim : Tendsto (fun t ↦ b t / B t) atTop (𝓝 1)) :
    TendstoUniformlyOn (fun t v ↦ (b (t * v) / B t) / v) (fun v ↦ v ^ (β - 1))
      atTop (Icc a c) := by
  obtain ⟨hbExt_meas, hrv_ext, T₁, hT₁_pos, _, hsign⟩ :=
    continuous_bExt_and_rv ht₀ hb_cont hB_rv hbB_lim
  let bExt : ℝ → ℝ := fun u ↦ b (max u t₀)
  have hunif := hrv_ext.tendstoUniformlyOn_div hbExt_meas ha (b := c)
  obtain ⟨M_pow, hM_pow⟩ := (isCompact_Icc.image_of_continuousOn
    (ContinuousOn.rpow_const continuousOn_id fun v (hv : v ∈ Icc a c) ↦
      Or.inl (ha.trans_le hv.1).ne')).bddAbove
  let M : ℝ := max M_pow 1; have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢; intro ε hε
  let δ₁ : ℝ := min 1 (a * ε / (4 * M)); have hδ₁ : 0 < δ₁ := lt_min one_pos (by positivity)
  let δ₂ : ℝ := a * ε / 4
  filter_upwards [eventually_ge_atTop (max T₁ (T₁ / a)), hunif δ₂ (by positivity),
    hbB_lim.eventually (Metric.ball_mem_nhds (1 : ℝ) hδ₁)] with t ht hunif_t hratio v hv
  have hv_pos : 0 < v := ha.trans_le hv.1; have ht_T₁ : T₁ ≤ t := (le_max_left _ _).trans ht
  have htv_T₁ : T₁ ≤ t * v := ((div_le_iff₀ ha).mp ((le_max_right _ _).trans ht)).trans
    (mul_le_mul_of_nonneg_left hv.1 (hT₁_pos.trans_le ht_T₁).le)
  have hdist_r : |(|bExt (v * t)| / |bExt t|) - v ^ β| < δ₂ := by
    simpa [Real.dist_eq, abs_sub_comm] using hunif_t v hv
  have hdist_q : |b t / B t - 1| < δ₁ := by simpa [Real.dist_eq] using hratio
  have hq_le : |b t / B t| ≤ 2 := by
    linarith [abs_sub_abs_le_abs_sub (b t / B t) 1, hdist_q.le,
      min_le_left 1 (a * ε / (4 * M)), show |(1 : ℝ)| = 1 by simp]
  have hpow_abs : |v ^ β| ≤ M := by
    rw [abs_of_nonneg (Real.rpow_nonneg hv_pos.le β)]
    exact (hM_pow (mem_image_of_mem _ hv)).trans (le_max_left _ _)
  have hbt_ne : b t ≠ 0 := fun h0 ↦ by
    rw [h0, zero_div, zero_sub, abs_neg, abs_one] at hdist_q; exact hdist_q.not_ge (min_le_left _ _)
  have hident : (b (t * v) / B t) / v - v ^ (β - 1) =
      ((|bExt (v * t)| / |bExt t| - v ^ β) * (b t / B t) + v ^ β * (b t / B t - 1)) / v := by
    rw [show b (t * v) / B t = (b (t * v) / b t) * (b t / B t) by field_simp [hbt_ne],
      show b (t * v) / b t = |bExt (v * t)| / |bExt t| by
        rw [mul_comm v t]; exact hsign (t * v) htv_T₁ t ht_T₁,
      show v ^ (β - 1) = v ^ β / v by rw [Real.rpow_sub hv_pos, Real.rpow_one]]; ring
  rw [Real.dist_eq, abs_sub_comm, hident, abs_div, abs_of_pos hv_pos, div_lt_iff₀ hv_pos]
  have hnum : |(|bExt (v * t)| / |bExt t| - v ^ β) * (b t / B t) + v ^ β * (b t / B t - 1)| ≤
      δ₂ * 2 + M * δ₁ := (abs_add_le _ _).trans <| by
    rw [abs_mul, abs_mul]; exact add_le_add
      (mul_le_mul hdist_r.le hq_le (abs_nonneg _) (by positivity))
      (mul_le_mul hpow_abs hdist_q.le (abs_nonneg _) hM_pos.le)
  have h1 : M * δ₁ ≤ a * ε / 4 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le).trans_eq (by field_simp [hM_pos.ne'])
  have hlt : a * ε * 3 / 4 < ε * v := by
    have := mul_le_mul_of_nonneg_right hv.1 hε.le; nlinarith [mul_pos ha hε]
  exact hnum.trans_lt (lt_of_le_of_lt (by dsimp only [δ₂]; linarith) hlt)

/-- Von Mises / Karamata-integral second-order condition implies `HasWeibullSecondOrder`. -/
theorem HasWeibullSecondOrderVonMises.hasWeibullSecondOrder {F : ℝ → ℝ} {θ β : ℝ} {B : ℝ → ℝ}
    (h : HasWeibullSecondOrderVonMises F θ β B) : HasWeibullSecondOrder F θ β B := by
  obtain ⟨hθ, hβ, hWTQ, hB0, _, t₀, b, ht₀, hb_cont, hL_pos, h_int, hbranch⟩ := h
  refine ⟨hθ, hβ, hWTQ, hB0, ?_⟩
  rcases hbranch with ⟨hB_zero, hb_zero⟩ | ⟨hB_rv, hB_ne, hbB_lim⟩
  · refine Or.inl ⟨weibullSlowlyVarying F θ t₀, hL_pos t₀ le_rfl, hB_zero,
      (eventually_ge_atTop t₀).mono fun t ht ↦ ?_⟩
    have h0 : (∫ u in t₀..t, b u / u) = 0 :=
      (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ by
        rw [uIcc_of_le ht] at hu; rw [hb_zero u hu.1, zero_div]).trans
        intervalIntegral.integral_zero
    exact Real.log_injOn_pos (hL_pos t ht) (hL_pos t₀ le_rfl) (by linarith [h_int t ht])
  · refine Or.inr ⟨hB_rv, fun x hx ↦ ?_⟩
    let a : ℝ := min 1 x; let c : ℝ := max 1 x; have ha : 0 < a := lt_min one_pos hx
    have hunif := Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_b_div_B (c := c) ht₀ ha hb_cont hB_rv hbB_lim)
    rw [Metric.tendsto_atTop]; intro ε hε
    let M : ℝ := |x - 1| + 1; have hM_pos : 0 < M := by positivity
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hB_ne.and (hunif (ε / M) (div_pos hε hM_pos)))
    refine ⟨max T (max t₀ (t₀ / a)), fun t ht ↦ ?_⟩
    have ht_t₀ : t₀ ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
    have hta : t₀ / a ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
    have htx_t₀ : t₀ ≤ t * x := ((div_le_iff₀ ha).mp hta).trans
      (mul_le_mul_of_nonneg_left (min_le_right 1 x) (ht₀.trans_le ht_t₀).le)
    obtain ⟨_, hunif_t⟩ := hT t ((le_max_left _ _).trans ht)
    have hdiv_int : (Real.log (weibullSlowlyVarying F θ (t * x)) -
          Real.log (weibullSlowlyVarying F θ t)) / B t =
        ∫ v in (1 : ℝ)..x, (b (t * v) / B t) / v := by
      have hsub : Real.log (weibullSlowlyVarying F θ (t * x)) -
          Real.log (weibullSlowlyVarying F θ t) = ∫ u in t..(t * x), b u / u := by
        rw [← intervalIntegral.integral_interval_sub_left (a := t₀)
          (intervalIntegrable_div_id_of_continuousOn ht₀ hb_cont le_rfl htx_t₀)
          (intervalIntegrable_div_id_of_continuousOn ht₀ hb_cont le_rfl ht_t₀),
          ← h_int (t * x) htx_t₀, ← h_int t ht_t₀]; ring
      rw [hsub, intervalIntegral_b_div_mul ht₀ ht_t₀ htx_t₀, div_eq_inv_mul,
        ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have huIcc_sub : ∀ v ∈ uIcc 1 x, v ∈ Icc a c := fun v hv ↦ by
      rcases le_total 1 x with h1x | hx1
      · rw [uIcc_of_le h1x] at hv
        exact ⟨(min_le_left 1 x).trans hv.1, hv.2.trans (le_max_right 1 x)⟩
      · rw [uIcc_of_ge hx1] at hv
        exact ⟨(min_le_right 1 x).trans hv.1, hv.2.trans (le_max_left 1 x)⟩
    have hint1 : IntervalIntegrable (fun v ↦ (b (t * v) / B t) / v) volume 1 x :=
      ((hb_cont.comp (continuous_const.mul continuous_id).continuousOn fun v hv ↦
        ((div_le_iff₀ ha).mp hta).trans (mul_le_mul_of_nonneg_left (huIcc_sub v hv).1
          (ht₀.trans_le ht_t₀).le)).div_const (B t)).div continuousOn_id
        (fun v hv ↦ (ha.trans_le (huIcc_sub v hv).1).ne') |>.intervalIntegrable
    have hint2 : IntervalIntegrable (fun v ↦ v ^ (β - 1)) volume 1 x :=
      (ContinuousOn.rpow_const continuousOn_id fun v hv ↦
        Or.inl (ha.trans_le (huIcc_sub v hv).1).ne').intervalIntegrable
    rw [Real.dist_eq, hdiv_int, ← integral_rpow_sub_one_eq_secondOrderAux hx,
      ← intervalIntegral.integral_sub hint1 hint2]
    have hnorm : ‖∫ v in (1 : ℝ)..x, ((b (t * v) / B t) / v - v ^ (β - 1))‖ ≤
        (ε / M) * |x - 1| := intervalIntegral.norm_integral_le_of_norm_le_const fun v hv ↦ by
      have hd := hunif_t v (huIcc_sub v (uIoc_subset_uIcc hv))
      rw [Real.dist_eq, abs_sub_comm] at hd; simpa only [Real.norm_eq_abs] using hd.le
    rw [Real.norm_eq_abs] at hnorm
    exact hnorm.trans_lt ((mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε hM_pos)).trans_eq
      (div_mul_cancel₀ ε hM_pos.ne'))

private lemma integral_b_div_add_sub {F : ℝ → ℝ} {θ t₀ t y : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t)
    (hy : 0 < y) {b : ℝ → ℝ} (hb : ContinuousOn b (Ici t₀))
    (h_int : ∀ s ≥ t₀, Real.log (weibullSlowlyVarying F θ s) -
      Real.log (weibullSlowlyVarying F θ t₀) = ∫ u in t₀..s, b u / u) :
    Real.log (weibullSlowlyVarying F θ (t + y)) - Real.log (weibullSlowlyVarying F θ t) =
      ∫ s in (0 : ℝ)..(y / t), b (t * (1 + s)) / (1 + s) := by
  have ht_pos : 0 < t := ht₀.trans_le ht; have hty : t₀ ≤ t + y := ht.trans (by linarith)
  have hsub : Real.log (weibullSlowlyVarying F θ (t + y)) -
      Real.log (weibullSlowlyVarying F θ t) = ∫ u in t..(t + y), b u / u := by
    rw [← intervalIntegral.integral_interval_sub_left (a := t₀)
      (intervalIntegrable_div_id_of_continuousOn ht₀ hb le_rfl hty)
      (intervalIntegrable_div_id_of_continuousOn ht₀ hb le_rfl ht),
      ← h_int (t + y) hty, ← h_int t ht]; ring
  have htx : t + y = t * (1 + y / t) := by field_simp [ht_pos.ne']
  rw [hsub, htx, intervalIntegral_b_div_mul ht₀ ht (htx ▸ hty)]
  have hcomp := intervalIntegral.integral_comp_add_left (fun v ↦ b (t * v) / v) 1 (a := 0)
    (b := y / t)
  rw [add_zero] at hcomp; exact hcomp.symm

private lemma intervalIntegrable_b_shift_div {t₀ t a₀ b₀ : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t)
    (ha₀ : 0 ≤ a₀) (hab : a₀ ≤ b₀) {b B : ℝ → ℝ} (hb : ContinuousOn b (Ici t₀)) :
    IntervalIntegrable (fun s ↦ (b (t * (1 + s)) / B t) / (1 + s)) volume a₀ b₀ :=
  (((hb.comp (continuous_const.mul (continuous_const.add continuous_id)).continuousOn
    fun s hs ↦ ht.trans (le_mul_of_one_le_right (ht₀.trans_le ht).le (by
      simp only [Pi.add_apply, id_eq]; linarith [ha₀.trans hs.1]))).div_const _).div
    (continuous_const.add continuous_id).continuousOn fun s hs ↦ by
      simp only [Pi.add_apply, id_eq]; linarith [ha₀.trans hs.1]).intervalIntegrable_of_Icc hab

private lemma integral_b_shift_eq_zero {t₀ t y : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (hy : 0 < y)
    {b : ℝ → ℝ} (hb_zero : ∀ u ≥ t₀, b u = 0) :
    (∫ s in (0 : ℝ)..(y / t), b (t * (1 + s)) / (1 + s)) = 0 :=
  (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
    rw [uIcc_of_le (div_pos hy (ht₀.trans_le ht)).le] at hs
    rw [hb_zero _ (ht.trans (le_mul_of_one_le_right (ht₀.trans_le ht).le (by linarith [hs.1]))),
      zero_div]).trans intervalIntegral.integral_zero

private lemma exists_potter_bound_b_div_B {t₀ β : ℝ} (ht₀ : 0 < t₀) {b B : ℝ → ℝ}
    (hβ : β ≤ 0) (hb_cont : ContinuousOn b (Ici t₀))
    (hB_rv : Asymptotics.IsRegularlyVarying (fun t ↦ |B t|) β)
    (hB_ne : ∀ᶠ t in atTop, B t ≠ 0) (hbB_lim : Tendsto (fun t ↦ b t / B t) atTop (𝓝 1)) :
    ∃ A > 0, ∃ T_b > 0, t₀ ≤ T_b ∧
      ∀ t ≥ T_b, B t ≠ 0 ∧ ∀ s ≥ (0 : ℝ), |(b (t * (1 + s)) / B t) / (1 + s)| ≤ 2 * A := by
  obtain ⟨hbExt_meas, hrv_ext, T₁, _, _, hsign⟩ :=
    continuous_bExt_and_rv ht₀ hb_cont hB_rv hbB_lim
  let bExt : ℝ → ℝ := fun u ↦ b (max u t₀)
  obtain ⟨A, hA, T_p, hT_p, _, hpot⟩ := hrv_ext.hasPotterBound hbExt_meas (1 / 2) (by norm_num)
  obtain ⟨T_r, hT_r⟩ := eventually_atTop.mp
    (hbB_lim.eventually (Metric.ball_mem_nhds (1 : ℝ) one_pos))
  obtain ⟨T_ne, hT_ne⟩ := eventually_atTop.mp hB_ne
  let T_b : ℝ := max (max t₀ T₁) (max T_p (max T_r T_ne))
  have hT_b_pos : 0 < T_b := ht₀.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨A, hA, T_b, hT_b_pos, (le_max_left _ _).trans (le_max_left _ _), fun t ht ↦ ?_⟩
  have ht_T₁ : T₁ ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans ht
  have ht_Tp : T_p ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have ht_Tr : T_r ≤ t :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans ht
  have ht_pos : 0 < t := hT_b_pos.trans_le ht
  refine ⟨hT_ne t
    (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans ht),
    fun s hs ↦ ?_⟩
  have h1s : 1 ≤ 1 + s := by linarith
  have hratio_le : |b t / B t| ≤ 2 := by
    have hd := hT_r t ht_Tr; rw [Real.dist_eq] at hd
    linarith [abs_sub_abs_le_abs_sub (b t / B t) 1, show |(1 : ℝ)| = 1 by simp]
  have hpot_s := hpot t ht_Tp (t * (1 + s)) (ht_Tp.trans (le_mul_of_one_le_right ht_pos.le h1s))
  rw [show t * (1 + s) / t = 1 + s by field_simp [ht_pos.ne'],
    Asymptotics.max_rpow_eq_of_one_le h1s (by norm_num : (0 : ℝ) < 1 / 2)] at hpot_s
  have hbt_ne : b t ≠ 0 := fun h0 ↦ by
    have hd := hT_r t ht_Tr; rw [h0, zero_div, Real.dist_eq, zero_sub, abs_neg, abs_one] at hd
    exact lt_irrefl 1 hd
  rw [show (b (t * (1 + s)) / B t) / (1 + s) = ((b (t * (1 + s)) / b t) * (b t / B t)) / (1 + s)
    by field_simp [hbt_ne], abs_div, abs_mul, abs_of_pos (by linarith : 0 < 1 + s),
    show |b (t * (1 + s)) / b t| = |bExt (t * (1 + s))| / |bExt t| by
      rw [hsign (t * (1 + s)) (ht_T₁.trans (le_mul_of_one_le_right ht_pos.le h1s)) t ht_T₁,
        abs_div, abs_abs, abs_abs]]
  have hpow_le : (1 + s) ^ β * (1 + s) ^ (1 / 2 : ℝ) / (1 + s) ≤ 1 := by
    rw [← Real.rpow_add (by linarith), div_eq_mul_inv, ← Real.rpow_neg_one (1 + s),
      ← Real.rpow_add (by linarith)]
    exact Real.rpow_le_one_of_one_le_of_nonpos h1s (by linarith)
  calc _ ≤ ((A * (1 + s) ^ β * (1 + s) ^ (1 / 2 : ℝ)) * 2) / (1 + s) := by gcongr
    _ = 2 * A * ((1 + s) ^ β * (1 + s) ^ (1 / 2 : ℝ) / (1 + s)) := by ring
    _ ≤ 2 * A := by simpa using mul_le_mul_of_nonneg_left hpow_le (by positivity)

/-- Uniform-increment bound for `HasWeibullSecondOrderVonMises`: for every `ε > 0`, there exist
`T₀ > 0` and `C > 0` such that for all `t ≥ T₀` and all `y > 0`,
`|log L(t + y) - log L(t) - B t * (y / t)| ≤ |B t| * (ε * (y / t) + C * (y / t) ^ 2)`. -/
theorem HasWeibullSecondOrderVonMises.exists_abs_log_weibullSlowlyVarying_sub_le
    {F : ℝ → ℝ} {θ β : ℝ} {B : ℝ → ℝ} (h : HasWeibullSecondOrderVonMises F θ β B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ > 0, ∃ C > 0, ∀ t ≥ T₀, ∀ y > 0,
      |Real.log (weibullSlowlyVarying F θ (t + y)) -
          Real.log (weibullSlowlyVarying F θ t) - B t * (y / t)| ≤
        |B t| * (ε * (y / t) + C * (y / t) ^ 2) := by
  obtain ⟨_, hβ, _, _, _, t₀, b, ht₀, hb_cont, _, h_int, hbranch⟩ := h
  rcases hbranch with ⟨hB_zero, hb_zero⟩ | ⟨hB_rv, hB_ne, hbB_lim⟩
  · refine ⟨t₀, ht₀, 1, one_pos, fun t ht y hy ↦ ?_⟩
    rw [integral_b_div_add_sub ht₀ ht hy hb_cont h_int, integral_b_shift_eq_zero ht₀ ht hy hb_zero,
      hB_zero t, zero_mul, sub_zero, abs_zero, zero_mul]
  · obtain ⟨A, hA, T_b, hT_b, ht₀_Tb, hpot_b⟩ :=
      exists_potter_bound_b_div_B ht₀ hβ hb_cont hB_rv hB_ne hbB_lim
    obtain ⟨δ_c, hδ_c_pos, hδ_c⟩ := Metric.continuousAt_iff.mp
      (ContinuousAt.rpow_const (continuousAt_const.add continuousAt_id)
        (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0))) (ε / 2) (half_pos hε)
    let δ₀ : ℝ := min 1 (δ_c / 2); have hδ₀_pos : 0 < δ₀ := lt_min one_pos (half_pos hδ_c_pos)
    obtain ⟨T_u, hT_u⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_b_div_B (c := 1 + δ₀) ht₀ one_pos hb_cont hB_rv hbB_lim)
      (ε / 2) (half_pos hε))
    let C : ℝ := (2 * A + 1) / δ₀
    refine ⟨max T_b T_u, hT_b.trans_le (le_max_left _ _), C, by positivity, fun t ht y hy ↦ ?_⟩
    have ht_Tb : T_b ≤ t := (le_max_left _ _).trans ht; have ht_t₀ : t₀ ≤ t := ht₀_Tb.trans ht_Tb
    obtain ⟨hBt_ne, hpot_t⟩ := hpot_b t ht_Tb
    let u : ℝ := y / t; have hu_pos : 0 < u := div_pos hy (ht₀.trans_le ht_t₀)
    have hdiff_eq : Real.log (weibullSlowlyVarying F θ (t + y)) -
        Real.log (weibullSlowlyVarying F θ t) - B t * u =
        B t * ∫ s in (0 : ℝ)..u, ((b (t * (1 + s)) / B t) / (1 + s) - 1) := by
      rw [integral_b_div_add_sub ht₀ ht_t₀ hy hb_cont h_int, intervalIntegral.integral_sub
          (intervalIntegrable_b_shift_div ht₀ ht_t₀ le_rfl hu_pos.le hb_cont)
          intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        mul_one, mul_sub, ← intervalIntegral.integral_const_mul]
      congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by field_simp [hBt_ne]
    rw [hdiff_eq, abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hsmall : ∀ s ∈ Icc (0 : ℝ) δ₀, |(b (t * (1 + s)) / B t) / (1 + s) - 1| ≤ ε := fun s hs ↦ by
      have h1 := hT_u t ((le_max_right _ _).trans ht) (1 + s)
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [Real.dist_eq, abs_sub_comm] at h1
      have h2 : |(1 + s) ^ (β - 1) - 1| ≤ ε / 2 := by
        have hd : dist s 0 < δ_c := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
          exact hs.2.trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_c_pos))
        simpa [Real.dist_eq, add_zero, Real.one_rpow] using (hδ_c hd).le
      exact (abs_sub_le _ _ _).trans (add_le_add h1.le h2) |>.trans (le_of_eq (add_halves ε))
    have hint : ∀ a₀ b₀ : ℝ, 0 ≤ a₀ → a₀ ≤ b₀ →
        IntervalIntegrable (fun s ↦ (b (t * (1 + s)) / B t) / (1 + s) - 1) volume a₀ b₀ :=
      fun a₀ b₀ ha₀ hab ↦ (intervalIntegrable_b_shift_div ht₀ ht_t₀ ha₀ hab hb_cont).sub
        intervalIntegrable_const
    by_cases hud : u ≤ δ₀
    · have hle := abs_integral_le_const_mul hu_pos.le (hint 0 u le_rfl hu_pos.le)
        fun s hs ↦ hsmall s ⟨hs.1, hs.2.trans hud⟩
      rw [sub_zero] at hle; exact hle.trans (le_add_of_nonneg_right (by positivity))
    · have hdu : δ₀ ≤ u := le_of_not_ge hud
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint 0 δ₀ le_rfl hδ₀_pos.le) (hint δ₀ u hδ₀_pos.le hdu)]
      have h1 := abs_integral_le_const_mul hδ₀_pos.le (hint 0 δ₀ le_rfl hδ₀_pos.le) hsmall
      rw [sub_zero] at h1
      have h2 := abs_integral_le_const_mul hdu (hint δ₀ u hδ₀_pos.le hdu) fun s hs ↦
        (abs_sub _ _).trans
          (add_le_add (hpot_t s (hδ₀_pos.le.trans hs.1)) (by norm_num : |(1 : ℝ)| ≤ 1))
      have h2' : (2 * A + 1) * (u - δ₀) ≤ C * u ^ 2 := by
        calc _ ≤ (2 * A + 1) * u :=
              mul_le_mul_of_nonneg_left (sub_le_self u hδ₀_pos.le) (by positivity)
          _ ≤ ((2 * A + 1) * u) * (u / δ₀) := by
              conv_lhs => rw [← mul_one ((2 * A + 1) * u)]
              exact mul_le_mul_of_nonneg_left ((one_le_div hδ₀_pos).mpr hdu) (by positivity)
          _ = C * u ^ 2 := by dsimp only [C]; ring
      exact (abs_add_le _ _).trans (add_le_add h1 (h2.trans h2')) |>.trans
        (add_le_add (mul_le_mul_of_nonneg_left hdu hε.le) le_rfl)

/-- Linear uniform increment bound for `HasWeibullSecondOrderVonMises`: there exist `T₀ > 0` and
`M > 0` such that for all `t ≥ T₀` and all `y > 0`,
`|log L(t + y) - log L(t)| ≤ M * |B t| * (y / t)`. -/
theorem HasWeibullSecondOrderVonMises.exists_abs_log_weibullSlowlyVarying_sub_le_mul
    {F : ℝ → ℝ} {θ β : ℝ} {B : ℝ → ℝ} (h : HasWeibullSecondOrderVonMises F θ β B) :
    ∃ T₀ > 0, ∃ M > 0, ∀ t ≥ T₀, ∀ y > 0,
      |Real.log (weibullSlowlyVarying F θ (t + y)) -
          Real.log (weibullSlowlyVarying F θ t)| ≤ M * |B t| * (y / t) := by
  obtain ⟨_, hβ, _, _, _, t₀, b, ht₀, hb_cont, _, h_int, hbranch⟩ := h
  rcases hbranch with ⟨hB_zero, hb_zero⟩ | ⟨hB_rv, hB_ne, hbB_lim⟩
  · refine ⟨t₀, ht₀, 1, one_pos, fun t ht y hy ↦ ?_⟩
    rw [integral_b_div_add_sub ht₀ ht hy hb_cont h_int, integral_b_shift_eq_zero ht₀ ht hy hb_zero,
      abs_zero, hB_zero t, abs_zero, mul_zero, zero_mul]
  · obtain ⟨A, hA, T_b, hT_b, ht₀_Tb, hpot_b⟩ :=
      exists_potter_bound_b_div_B ht₀ hβ hb_cont hB_rv hB_ne hbB_lim
    refine ⟨T_b, hT_b, 2 * A + 1, by positivity, fun t ht y hy ↦ ?_⟩
    have ht_t₀ : t₀ ≤ t := ht₀_Tb.trans ht; obtain ⟨hBt_ne, hpot_t⟩ := hpot_b t ht
    let u : ℝ := y / t; have hu_pos : 0 < u := div_pos hy (ht₀.trans_le ht_t₀)
    have hmul : Real.log (weibullSlowlyVarying F θ (t + y)) -
        Real.log (weibullSlowlyVarying F θ t) =
        B t * ∫ s in (0 : ℝ)..u, (b (t * (1 + s)) / B t) / (1 + s) := by
      rw [integral_b_div_add_sub ht₀ ht_t₀ hy hb_cont h_int, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by field_simp [hBt_ne]
    have hle := abs_integral_le_const_mul (C := 2 * A + 1) hu_pos.le
      (intervalIntegrable_b_shift_div ht₀ ht_t₀ le_rfl hu_pos.le hb_cont (B := B))
      fun s hs ↦ (hpot_t s hs.1).trans (by linarith)
    rw [sub_zero] at hle
    calc _ = |B t| * |∫ s in (0 : ℝ)..u, (b (t * (1 + s)) / B t) / (1 + s)| := by rw [hmul, abs_mul]
      _ ≤ |B t| * ((2 * A + 1) * (y / t)) := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      _ = (2 * A + 1) * |B t| * (y / t) := by ring

/-- Uniform local stability of `B` under `HasWeibullSecondOrderVonMises`: for every `ε > 0`,
there exist `T₀ > 0` and `δ > 0` such that `|s / t - 1| ≤ δ` implies `|B s - B t| ≤ ε * |B t|`
whenever `t ≥ T₀`. -/
theorem HasWeibullSecondOrderVonMises.exists_abs_sub_le_mul
    {F : ℝ → ℝ} {θ β : ℝ} {B : ℝ → ℝ} (h : HasWeibullSecondOrderVonMises F θ β B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ > 0, ∃ δ > 0, ∀ t ≥ T₀, ∀ s, |s / t - 1| ≤ δ → |B s - B t| ≤ ε * |B t| := by
  obtain ⟨_, _, _, _, _, t₀, b, ht₀, hb_cont, _, _, hbranch⟩ := h
  rcases hbranch with ⟨hB_zero, _⟩ | ⟨hB_rv, hB_ne, hbB_lim⟩
  · refine ⟨1, one_pos, 1 / 2, by norm_num, fun t _ s _ ↦ ?_⟩
    rw [hB_zero s, hB_zero t, sub_zero, abs_zero, mul_zero]
  · let ε' : ℝ := min ε 1
    have hε' : 0 < ε' := lt_min hε one_pos; have hε'_le : ε' ≤ 1 := min_le_right ε 1
    obtain ⟨hbExt_meas, hrv_ext, T₁, _, _, hsign⟩ :=
      continuous_bExt_and_rv ht₀ hb_cont hB_rv hbB_lim
    obtain ⟨δ_c, hδ_c_pos, hδ_c⟩ := Metric.continuousAt_iff.mp
      (ContinuousAt.rpow_const continuousAt_id (Or.inl one_ne_zero)) (ε' / 8) (by positivity)
    let δ : ℝ := min (1 / 2) (δ_c / 2); let η : ℝ := min (1 / 2) (ε' / 16)
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    obtain ⟨T_u, hT_u⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
      (hrv_ext.tendstoUniformlyOn_div hbExt_meas (by norm_num : (0 : ℝ) < 1 / 2) (b := 3 / 2))
      (ε' / 8) (by positivity))
    obtain ⟨T_r, hT_r⟩ := eventually_atTop.mp
      (hbB_lim.eventually (Metric.ball_mem_nhds (1 : ℝ) hη_pos))
    obtain ⟨T_ne, hT_ne⟩ := eventually_atTop.mp hB_ne
    let T₀ : ℝ := max (2 * max T₁ (max T_r T_ne)) (max t₀ T_u)
    have hT₀_pos : 0 < T₀ := by
      linarith [ht₀, le_max_left t₀ T_u, le_max_right (2 * max T₁ (max T_r T_ne)) (max t₀ T_u)]
    refine ⟨T₀, hT₀_pos, δ, lt_min (by norm_num) (half_pos hδ_c_pos), fun t ht s hs ↦ ?_⟩
    have ht_pos : 0 < t := hT₀_pos.trans_le ht
    have hst_mem : s / t ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
      have habs := abs_le.mp (hs.trans (min_le_left _ _)); exact ⟨by linarith, by linarith⟩
    have hT_big : max T₁ (max T_r T_ne) ≤ t / 2 := by linarith [(le_max_left _ _).trans ht]
    have hgood : ∀ u ≥ t / 2, T₁ ≤ u ∧ B u ≠ 0 ∧ b u ≠ 0 ∧ |b u / B u - 1| < η := fun u hu ↦ by
      have hru : |b u / B u - 1| < η := by
        simpa [Real.dist_eq] using
          hT_r u (((le_max_left _ _).trans (le_max_right _ _)).trans (hT_big.trans hu))
      refine ⟨(le_max_left _ _).trans (hT_big.trans hu),
        hT_ne u (((le_max_right _ _).trans (le_max_right _ _)).trans (hT_big.trans hu)),
        fun h0 ↦ by
          rw [h0, zero_div, zero_sub, abs_neg, abs_one] at hru
          exact hru.not_ge ((min_le_left (1 / 2) (ε' / 16)).trans (by norm_num)), hru⟩
    obtain ⟨ht_T₁, hBt_ne, hbt_ne, hratio_t⟩ := hgood t (by linarith)
    obtain ⟨hs_T₁, hBs_ne, hbs_ne, hratio_s⟩ :=
      hgood s (by linarith [(le_div_iff₀ ht_pos).mp hst_mem.1])
    have hbs_Bs_lb : 1 / 2 ≤ |b s / B s| := by
      linarith [abs_sub_abs_le_abs_sub 1 (b s / B s), abs_sub_comm 1 (b s / B s),
        hratio_s.le, min_le_left (1 / 2) (ε' / 16), show |(1 : ℝ)| = 1 by simp]
    have hBs_bs : |B s / b s - 1| ≤ 2 * η := by
      rw [show B s / b s - 1 = -(b s / B s - 1) / (b s / B s) by field_simp [hBs_ne, hbs_ne]; ring,
        abs_div, abs_neg, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hbs_Bs_lb)]
      calc |b s / B s - 1| ≤ η := hratio_s.le
        _ = (2 * η) * (1 / 2) := by ring
        _ ≤ (2 * η) * |b s / B s| := mul_le_mul_of_nonneg_left hbs_Bs_lb (by positivity)
    have hb_div : |b s / b t - 1| ≤ ε' / 4 := by
      have hu := hT_u t ((le_max_right _ _).trans ((le_max_right _ _).trans ht)) (s / t) hst_mem
      rw [Real.dist_eq, abs_sub_comm, show (s / t) * t = s by field_simp [ht_pos.ne'],
        ← hsign s hs_T₁ t ht_T₁] at hu
      have hc : |(s / t) ^ β - 1| ≤ ε' / 8 := by
        have hd : dist (s / t) 1 < δ_c := by
          rw [Real.dist_eq]
          exact hs.trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_c_pos))
        simpa [Real.dist_eq, Real.one_rpow] using (hδ_c hd).le
      exact (abs_sub_le _ _ _).trans (add_le_add hu.le hc) |>.trans (le_of_eq (by ring))
    have hBs_Bt : |B s / B t - 1| ≤ ε' := by
      have hid : B s / B t - 1 = (B s / b s - 1) * (b s / b t) * (b t / B t) +
          (b s / b t - 1) * (b t / B t) + (b t / B t - 1) := by
        field_simp [hBt_ne, hBs_ne, hbt_ne, hbs_ne]; ring
      have hbt_Bt_le : |b t / B t| ≤ 3 / 2 := by
        linarith [abs_sub_abs_le_abs_sub (b t / B t) 1, hratio_t.le,
          min_le_left (1 / 2) (ε' / 16), show |(1 : ℝ)| = 1 by simp]
      have hbs_bt_le : |b s / b t| ≤ 5 / 4 := by
        linarith [abs_sub_abs_le_abs_sub (b s / b t) 1, hb_div, hε'_le, show |(1 : ℝ)| = 1 by simp]
      have hη_le : η ≤ ε' / 16 := min_le_right _ _
      calc |B s / B t - 1|
          ≤ |B s / b s - 1| * |b s / b t| * |b t / B t| +
              |b s / b t - 1| * |b t / B t| + |b t / B t - 1| := by
            rw [hid]
            refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl |>.trans ?_)
            simp only [abs_mul, le_rfl]
        _ ≤ (2 * η) * (5 / 4) * (3 / 2) + (ε' / 4) * (3 / 2) + η := by gcongr
        _ ≤ (2 * (ε' / 16)) * (5 / 4) * (3 / 2) + (ε' / 4) * (3 / 2) + (ε' / 16) := by gcongr
        _ ≤ ε' := by linarith
    rw [show B s - B t = B t * (B s / B t - 1) by field_simp [hBt_ne], abs_mul, mul_comm |B t| _]
    exact mul_le_mul_of_nonneg_right (hBs_Bt.trans (min_le_left _ _)) (abs_nonneg _)

/-- Ratio limit `B (s i) / B (t i) → 1` whenever `t i → +∞`, `s i / t i → 1`, and `B` is
eventually nonzero under `HasWeibullSecondOrderVonMises`. -/
theorem HasWeibullSecondOrderVonMises.tendsto_div_of_tendsto_div_one
    {ι : Type*} {l : Filter ι} {F : ℝ → ℝ} {θ β : ℝ} {B : ℝ → ℝ}
    (h : HasWeibullSecondOrderVonMises F θ β B) (hB_ne : ∀ᶠ t in atTop, B t ≠ 0)
    {s t : ι → ℝ} (ht : Tendsto t l atTop) (hst : Tendsto (fun i ↦ s i / t i) l (𝓝 1)) :
    Tendsto (fun i ↦ B (s i) / B (t i)) l (𝓝 1) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨T₀, _, δ, hδ, hbound⟩ := h.exists_abs_sub_le_mul (half_pos hε)
  filter_upwards [ht.eventually (eventually_ge_atTop T₀), ht.eventually hB_ne,
    hst.eventually (Metric.ball_mem_nhds (1 : ℝ) hδ)] with i hi_ge hi_ne hi_ball
  rw [Real.dist_eq, show B (s i) / B (t i) - 1 = (B (s i) - B (t i)) / B (t i) by
      field_simp [hi_ne], abs_div, div_lt_iff₀ (abs_pos.mpr hi_ne)]
  exact (hbound (t i) hi_ge (s i) (by simpa [Real.dist_eq] using hi_ball.le)).trans_lt
    (mul_lt_mul_of_pos_right (half_lt_self hε) (abs_pos.mpr hi_ne))

end VonMisesTheory

/-! ### 4. Canonical Distribution Instances and Standard Logistic Erratum -/

section CanonicalDistributions

private lemma hasWeibullTailQuantile_of_weibullSlowlyVarying_tendsto {F : ℝ → ℝ} {θ c : ℝ}
    (hθ : 0 < θ) (hc : 0 < c) (hinf : HasInfiniteRightEndpoint F)
    (hlim : Tendsto (weibullSlowlyVarying F θ) atTop (𝓝 c)) : HasWeibullTailQuantile F θ :=
  ⟨hθ, hinf, ((Asymptotics.IsSlowlyVarying.of_tendsto_nhds hc hlim).rpow_mul θ).congr
    ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
      dsimp only; rw [weibullSlowlyVarying_apply]; field_simp [(Real.rpow_pos_of_pos ht θ).ne'])⟩

/-- Every valid Weibull law `weibullMeasure k lam` (`k > 0, lam > 0`) satisfies
`HasWeibullSecondOrderVonMises` with tail index `1 / k`, arbitrary `β ≤ 0`, and rate `B = 0`. -/
theorem hasWeibullSecondOrderVonMises_cdf_weibullMeasure {k lam β : ℝ} (hk : 0 < k)
    (hlam : 0 < lam) (hβ : β ≤ 0) :
    HasWeibullSecondOrderVonMises (cdf (weibullMeasure k lam)) (1 / k) β (fun _ ↦ 0) := by
  have hL_eq : ∀ t > 0, weibullSlowlyVarying (cdf (weibullMeasure k lam)) (1 / k) t = lam :=
    fun t ht ↦ by
      rw [weibullSlowlyVarying_apply,
        reciprocalRightTailQuantile_cdf_weibullMeasure hk hlam (Real.one_lt_exp_iff.mpr ht),
        Real.log_exp]; field_simp [(Real.rpow_pos_of_pos ht (1 / k)).ne']
  have hWTQ := hasWeibullTailQuantile_of_weibullSlowlyVarying_tendsto (one_div_pos.mpr hk) hlam
    (hasInfiniteRightEndpoint_cdf_weibullMeasure hk hlam)
    (tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ (hL_eq t ht).symm))
  refine ⟨one_div_pos.mpr hk, hβ, hWTQ, tendsto_const_nhds,
    (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by rw [hL_eq t ht]; exact hlam,
    1, fun _ ↦ 0, one_pos, continuousOn_const,
    fun t ht ↦ by rw [hL_eq t (zero_lt_one.trans_le ht)]; exact hlam,
    fun t ht ↦ ?_, Or.inl ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩⟩
  rw [hL_eq t (zero_lt_one.trans_le ht), hL_eq 1 one_pos, sub_self,
    (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun _ _ ↦ by simp).trans
      intervalIntegral.integral_zero]

/-- The unit-rate exponential law `expMeasure 1` satisfies `HasWeibullSecondOrderVonMises`
with tail index `1`, arbitrary `β ≤ 0`, and rate `B = 0`. -/
theorem hasWeibullSecondOrderVonMises_cdf_expMeasure {β : ℝ} (hβ : β ≤ 0) :
    HasWeibullSecondOrderVonMises (cdf (expMeasure 1)) 1 β (fun _ ↦ 0) := by
  have h := hasWeibullSecondOrderVonMises_cdf_weibullMeasure one_pos one_pos hβ
  rwa [weibullMeasure_one_eq_expMeasure, inv_one, div_one] at h

private lemma hasWeibullSecondOrderVonMises_one_neg_one_of_hasDerivAt
    {F : ℝ → ℝ} (hinf : HasInfiniteRightEndpoint F) {t₀ c : ℝ} (ht₀ : 0 < t₀) (hc : c ≠ 0)
    {g g' : ℝ → ℝ} (hg_eq : ∀ t ≥ t₀, reciprocalRightTailQuantile F (Real.exp t) = g t)
    (hg_pos : ∀ t ≥ t₀, 0 < g t) (hg_deriv : ∀ t ≥ t₀, HasDerivAt g (g' t) t)
    (hg'_cont : ContinuousOn g' (Ici t₀)) (hg_sub : Tendsto (fun t ↦ g t - t) atTop (𝓝 (-c)))
    (hg'_lim : Tendsto (fun t ↦ t * (g' t - 1)) atTop (𝓝 0)) :
    HasWeibullSecondOrderVonMises F 1 (-1) (fun t ↦ c / t) := by
  have hg_div_t : Tendsto (fun t ↦ g t / t) atTop (𝓝 1) := by
    have hlim : Tendsto (fun t : ℝ ↦ 1 + (g t - t) / t) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hg_sub.div_atTop tendsto_id)
    exact hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by field_simp [ht.ne']; ring)
  have hL_eq : ∀ t ≥ t₀, weibullSlowlyVarying F 1 t = g t / t := fun t ht ↦ by
    rw [weibullSlowlyVarying_apply, hg_eq t ht, Real.rpow_one]
  have hWTQ := hasWeibullTailQuantile_of_weibullSlowlyVarying_tendsto one_pos one_pos hinf
    (hg_div_t.congr' ((eventually_ge_atTop t₀).mono fun t ht ↦ (hL_eq t ht).symm))
  let b : ℝ → ℝ := fun t ↦ (t * g' t - g t) / g t
  have hb_cont : ContinuousOn b (Ici t₀) := ((continuousOn_id.mul hg'_cont).sub
    (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)).div
    (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt) fun t ht ↦ (hg_pos t ht).ne'
  have h_int : ∀ t ≥ t₀, Real.log (weibullSlowlyVarying F 1 t) -
      Real.log (weibullSlowlyVarying F 1 t₀) = ∫ u in t₀..t, b u / u := fun t ht ↦ by
    rw [hL_eq t ht, hL_eq t₀ le_rfl]; symm
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ Real.log (g u / u))
      (fun u hu ↦ ?_) (intervalIntegrable_div_id_of_continuousOn ht₀ hb_cont le_rfl ht)
    rw [uIcc_of_le ht] at hu
    have hu₀ : 0 < u := ht₀.trans_le hu.1; have hgu_pos : 0 < g u := hg_pos u hu.1
    refine (((hg_deriv u hu.1).div (hasDerivAt_id u) hu₀.ne').log
      (div_pos hgu_pos hu₀).ne').congr_deriv ?_
    dsimp only [b, Pi.div_apply, id_eq]; field_simp [hu₀.ne', hgu_pos.ne']
  have hB_rv : Asymptotics.IsRegularlyVarying (fun t ↦ |c / t|) (-1) :=
    ((Asymptotics.isSlowlyVarying_const (abs_pos.mpr hc)).rpow_mul (-1)).congr
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
        dsimp only; rw [abs_div, abs_of_pos ht, Real.rpow_neg_one, div_eq_mul_inv, mul_comm])
  have hbB_lim : Tendsto (fun t ↦ b t / (c / t)) atTop (𝓝 1) := by
    have ht_div_g : Tendsto (fun t ↦ t / g t) atTop (𝓝 1) := by
      simpa only [inv_one] using (hg_div_t.inv₀ one_ne_zero).congr fun t ↦ by rw [inv_div]
    have htb : Tendsto (fun t ↦ t * b t) atTop (𝓝 c) := by
      have hlim := ht_div_g.mul (hg'_lim.sub hg_sub); rw [zero_sub, neg_neg, one_mul] at hlim
      exact hlim.congr' ((eventually_ge_atTop t₀).mono fun t ht ↦ by
        dsimp only [b]; field_simp [(hg_pos t ht).ne']; ring)
    have hlim_div := htb.div_const c; rw [div_self hc] at hlim_div
    exact hlim_div.congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by dsimp only; field_simp [hc, ht.ne'])
  refine ⟨one_pos, by norm_num, hWTQ, tendsto_const_nhds.div_atTop tendsto_id,
    (eventually_ge_atTop t₀).mono fun t ht ↦ by
      rw [hL_eq t ht]; exact div_pos (hg_pos t ht) (ht₀.trans_le ht),
    t₀, b, ht₀, hb_cont,
    fun t ht ↦ by rw [hL_eq t ht]; exact div_pos (hg_pos t ht) (ht₀.trans_le ht),
    h_int, Or.inr ⟨hB_rv, (eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦ div_ne_zero hc ht.ne',
      hbB_lim⟩⟩

private lemma neg_log_one_sub_bounds {u : ℝ} (_hu0 : 0 < u) (hu1 : u < 1) :
    u ≤ -Real.log (1 - u) ∧ -Real.log (1 - u) ≤ u / (1 - u) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  refine ⟨by linarith [Real.log_le_sub_one_of_pos h1u], ?_⟩
  have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u); rw [Real.log_inv] at hle
  have heq : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [h1u.ne']; ring
  linarith

private lemma tendsto_mul_exp_neg_atTop : Tendsto (fun t : ℝ ↦ t * Real.exp (-t)) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1

/-- A unit-scale Gumbel law `gumbelMeasure μ 1` with nonzero location `μ ≠ 0` satisfies
`HasWeibullSecondOrderVonMises` with tail index `1`, second-order parameter `-1`, and rate
`t ↦ -μ / t`. -/
theorem hasWeibullSecondOrderVonMises_cdf_gumbelMeasure {μ : ℝ} (hμ : μ ≠ 0) :
    HasWeibullSecondOrderVonMises (cdf (gumbelMeasure μ 1)) 1 (-1) (fun t ↦ -μ / t) := by
  let t₀ : ℝ := max 2 (|μ| + 2); have ht₀ : 0 < t₀ := by positivity
  let g : ℝ → ℝ := fun t ↦ μ - Real.log (-Real.log (1 - Real.exp (-t)))
  let g' : ℝ → ℝ := fun t ↦
    Real.exp (-t) / ((1 - Real.exp (-t)) * (-Real.log (1 - Real.exp (-t))))
  have hu_lt : ∀ t > 0, Real.exp (-t) < 1 := fun _ ht ↦ Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  have h1u_pos : ∀ t > 0, 0 < 1 - Real.exp (-t) := fun t ht ↦ sub_pos.mpr (hu_lt t ht)
  have hlog_pos : ∀ t > 0, 0 < -Real.log (1 - Real.exp (-t)) := fun t ht ↦
    neg_pos.mpr (Real.log_neg (h1u_pos t ht) (sub_lt_self 1 (Real.exp_pos (-t))))
  have hr_bounds : ∀ t > 0, 1 ≤ Real.exp t * (-Real.log (1 - Real.exp (-t))) ∧
      Real.exp t * (-Real.log (1 - Real.exp (-t))) ≤ (1 - Real.exp (-t))⁻¹ := fun t ht ↦ by
    have hb := neg_log_one_sub_bounds (Real.exp_pos (-t)) (hu_lt t ht)
    have hexp_eq : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    exact ⟨by simpa [hexp_eq] using mul_le_mul_of_nonneg_left hb.1 (Real.exp_pos t).le,
      (mul_le_mul_of_nonneg_left hb.2 (Real.exp_pos t).le).trans_eq
        (by rw [← mul_div_assoc, hexp_eq, one_div])⟩
  have hg_sub_eq : ∀ t > 0,
      g t - t = μ - Real.log (Real.exp t * (-Real.log (1 - Real.exp (-t)))) := fun t ht ↦ by
    dsimp only [g]; rw [Real.log_mul (Real.exp_pos t).ne' (hlog_pos t ht).ne', Real.log_exp]; ring
  have hg_pos : ∀ t ≥ t₀, 0 < g t := fun t ht ↦ by
    have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
    have hmu : |μ| + 2 ≤ t := (le_max_right _ _).trans ht
    have ht_pos : 0 < t := by linarith
    have hu3 : Real.exp (-t) ≤ 1 / 3 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos t) (by norm_num)]
      linarith [Real.add_one_le_exp t]
    have hinv_le : (1 - Real.exp (-t))⁻¹ ≤ 3 / 2 := by
      rw [inv_le_comm₀ (h1u_pos t ht_pos) (by norm_num)]; linarith
    have hlog_le : Real.log (Real.exp t * (-Real.log (1 - Real.exp (-t)))) ≤ 1 / 2 :=
      (Real.log_le_sub_one_of_pos (mul_pos (Real.exp_pos t) (hlog_pos t ht_pos))).trans
        (by linarith [(hr_bounds t ht_pos).2])
    rw [show g t = t + (g t - t) by ring, hg_sub_eq t ht_pos]; linarith [neg_abs_le μ]
  have hg_deriv : ∀ t ≥ t₀, HasDerivAt g (g' t) t := fun t ht ↦ by
    have ht_pos : 0 < t := ht₀.trans_le ht
    have hexp_d : HasDerivAt (fun u ↦ 1 - Real.exp (-u)) (Real.exp (-t)) t := by
      simpa using ((hasDerivAt_id t).neg.exp).const_sub 1
    refine (((hexp_d.log (h1u_pos t ht_pos).ne').neg.log
      (hlog_pos t ht_pos).ne').const_sub μ).congr_deriv ?_
    dsimp only [g', Pi.neg_apply]; field_simp [(h1u_pos t ht_pos).ne', (hlog_pos t ht_pos).ne']
  have hg'_cont : ContinuousOn g' (Ici t₀) := fun t ht ↦ by
    have ht_pos : 0 < t := ht₀.trans_le ht
    have h1 : ContinuousAt (fun u ↦ 1 - Real.exp (-u)) t := by fun_prop
    exact (ContinuousAt.div (by fun_prop) (h1.mul (h1.log (h1u_pos t ht_pos).ne').neg)
      (mul_ne_zero (h1u_pos t ht_pos).ne' (hlog_pos t ht_pos).ne')).continuousWithinAt
  have hr_lim : Tendsto (fun t ↦ Real.exp t * (-Real.log (1 - Real.exp (-t)))) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        Real.tendsto_exp_neg_atTop_nhds_zero).inv₀ (by norm_num))
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ (hr_bounds t ht).1)
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ (hr_bounds t ht).2)
  have hg_sub : Tendsto (fun t ↦ g t - t) atTop (𝓝 (-(-μ))) := by
    rw [neg_neg]
    have hlim := (tendsto_const_nhds (x := μ)).sub
      ((Real.continuousAt_log one_ne_zero).tendsto.comp hr_lim)
    rw [Real.log_one, sub_zero] at hlim
    exact hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ (hg_sub_eq t ht).symm)
  have hg'_lim : Tendsto (fun t ↦ t * (g' t - 1)) atTop (𝓝 0) := by
    have hden : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-t)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_exp_neg_atTop_nhds_zero
    have h1 := tendsto_mul_exp_neg_atTop.div hden one_ne_zero; rw [zero_div] at h1
    have hup : Tendsto (fun t : ℝ ↦ t * (Real.exp (-t) / (1 - Real.exp (-t)))) atTop (𝓝 0) :=
      h1.congr fun t ↦ by dsimp only [Pi.div_apply]; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    · have hb := neg_log_one_sub_bounds (Real.exp_pos (-t)) (hu_lt t ht)
      exact mul_nonneg ht.le (sub_nonneg.mpr ((one_le_div (mul_pos (h1u_pos t ht)
        (hlog_pos t ht))).mpr ((mul_le_mul_of_nonneg_left hb.2 (h1u_pos t ht).le).trans_eq
          (by field_simp [(h1u_pos t ht).ne']))))
    · have hb := neg_log_one_sub_bounds (Real.exp_pos (-t)) (hu_lt t ht)
      have hg'_le : g' t ≤ (1 - Real.exp (-t))⁻¹ := by
        dsimp only [g']; rw [div_le_iff₀ (mul_pos (h1u_pos t ht) (hlog_pos t ht))]
        exact hb.1.trans_eq (by field_simp [(h1u_pos t ht).ne'])
      have heq : (1 - Real.exp (-t))⁻¹ - 1 = Real.exp (-t) / (1 - Real.exp (-t)) := by
        field_simp [(h1u_pos t ht).ne']; ring
      exact mul_le_mul_of_nonneg_left (by linarith) ht.le
  have hinf : HasInfiniteRightEndpoint (cdf (gumbelMeasure μ 1)) := by
    rw [hasInfiniteRightEndpoint_iff]; intro x
    rw [cdf_gumbelMeasure_eq one_pos μ x, Real.exp_lt_one_iff]
    exact neg_neg_of_pos (Real.exp_pos _)
  refine hasWeibullSecondOrderVonMises_one_neg_one_of_hasDerivAt hinf ht₀ (neg_ne_zero.mpr hμ)
    (fun t ht ↦ ?_) hg_pos hg_deriv hg'_cont hg_sub hg'_lim
  rw [reciprocalRightTailQuantile_cdf_gumbelMeasure μ (Real.one_lt_exp_iff.mpr (ht₀.trans_le ht)),
    one_div, ← Real.exp_neg]

/-- The half-logistic CDF `halfLogisticCdf` satisfies `HasWeibullSecondOrderVonMises` with tail
index `1`, second-order parameter `-1`, and rate `t ↦ -Real.log 2 / t`. -/
theorem hasWeibullSecondOrderVonMises_halfLogisticCdf :
    HasWeibullSecondOrderVonMises halfLogisticCdf 1 (-1) (fun t ↦ -Real.log 2 / t) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (2 * Real.exp t - 1)
  let g' : ℝ → ℝ := fun t ↦ 2 * Real.exp t / (2 * Real.exp t - 1)
  have h2e : ∀ t > 0, 1 < 2 * Real.exp t - 1 := fun _ ht ↦ by linarith [Real.one_lt_exp_iff.mpr ht]
  have hg_pos : ∀ t ≥ (1 : ℝ), 0 < g t := fun t ht ↦ Real.log_pos (h2e t (zero_lt_one.trans_le ht))
  have hg_deriv : ∀ t ≥ (1 : ℝ), HasDerivAt g (g' t) t := fun t ht ↦
    (by simpa using ((Real.hasDerivAt_exp t).const_mul 2).sub_const 1 :
      HasDerivAt (fun u ↦ 2 * Real.exp u - 1) (2 * Real.exp t) t).log
      (zero_lt_one.trans (h2e t (zero_lt_one.trans_le ht))).ne'
  have hg'_cont : ContinuousOn g' (Ici 1) := fun t ht ↦
    ((Real.continuous_exp.continuousAt.const_mul 2).div
      ((Real.continuous_exp.continuousAt.const_mul 2).sub continuousAt_const)
      (zero_lt_one.trans (h2e t (zero_lt_one.trans_le ht))).ne').continuousWithinAt
  have hg_sub : Tendsto (fun t ↦ g t - t) atTop (𝓝 (-(-Real.log 2))) := by
    rw [neg_neg]
    have h1 : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-t) / 2) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (Real.tendsto_exp_neg_atTop_nhds_zero.div_const 2)
    have hlim := (tendsto_const_nhds (x := Real.log 2)).add
      ((Real.continuousAt_log one_ne_zero).tendsto.comp h1)
    rw [Real.log_one, add_zero] at hlim
    refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    have hpos1 : 0 < 1 - Real.exp (-t) / 2 := by
      linarith [Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)]
    have hmul : 2 * Real.exp t - 1 = 2 * Real.exp t * (1 - Real.exp (-t) / 2) := by
      rw [Real.exp_neg]; field_simp [(Real.exp_pos t).ne']
    dsimp only [g, Function.comp_apply]
    rw [hmul, Real.log_mul (by positivity) hpos1.ne', Real.log_mul two_pos.ne' (Real.exp_pos t).ne',
      Real.log_exp]; ring
  have hg'_lim : Tendsto (fun t ↦ t * (g' t - 1)) atTop (𝓝 0) := by
    have hden : Tendsto (fun t : ℝ ↦ 2 - Real.exp (-t)) atTop (𝓝 2) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub Real.tendsto_exp_neg_atTop_nhds_zero
    have hlim := tendsto_mul_exp_neg_atTop.div hden two_ne_zero; rw [zero_div] at hlim
    refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    have hne : 2 * Real.exp t - 1 ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr ht]
    dsimp only [g', Pi.div_apply]
    rw [Real.exp_neg, div_sub_one hne, show 2 * Real.exp t - (2 * Real.exp t - 1) = 1 by ring]
    field_simp [(Real.exp_pos t).ne', hne]
  exact hasWeibullSecondOrderVonMises_one_neg_one_of_hasDerivAt
    hasInfiniteRightEndpoint_halfLogisticCdf one_pos (neg_ne_zero.mpr (Real.log_pos one_lt_two).ne')
    (fun t ht ↦ reciprocalRightTailQuantile_halfLogisticCdf
      (Real.one_lt_exp_iff.mpr (zero_lt_one.trans_le ht)))
    hg_pos hg_deriv hg'_cont hg_sub hg'_lim

private lemma abs_log_one_add_le_two_mul_abs {z : ℝ} (hz : |z| ≤ 1 / 2) :
    |Real.log (1 + z)| ≤ 2 * |z| := by
  have hz_mem := abs_le.mp hz; have h1z : 0 < 1 + z := by linarith
  rcases le_total 0 z with h0z | hz0
  · rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg h0z]
    linarith [Real.log_le_sub_one_of_pos h1z]
  · rw [abs_of_nonpos (Real.log_nonpos h1z.le (by linarith)), abs_of_nonpos hz0]
    rcases eq_or_lt_of_le hz0 with rfl | hz_neg
    · simp
    · have hle := neg_log_one_sub_bounds (u := -z) (neg_pos.mpr hz_neg) (by linarith)
      rw [show 1 - (-z) = 1 + z by ring] at hle
      have hdiv : -z / (1 + z) ≤ 2 * (-z) := by rw [div_le_iff₀ h1z]; nlinarith
      linarith [hle.2]

/-- For the standard logistic law `logisticMeasure 0 1`, the second-order ratio with rate
`-Real.log 2 / t` at `x = 2` converges to `0` rather than `secondOrderAux (-1) 2 = 1 / 2`. -/
theorem tendsto_weibullSlowlyVarying_logisticMeasure_div :
    Tendsto (fun t ↦
      (Real.log (weibullSlowlyVarying (cdf (logisticMeasure 0 1)) 1 (t * 2)) -
        Real.log (weibullSlowlyVarying (cdf (logisticMeasure 0 1)) 1 t)) / (-Real.log 2 / t))
      atTop (𝓝 0) := by
  have hbound : ∀ t ≥ (2 : ℝ),
      |t * Real.log (weibullSlowlyVarying (cdf (logisticMeasure 0 1)) 1 t)| ≤
        4 * Real.exp (-t) := fun t ht ↦ by
    have ht0 : 0 < t := by linarith
    have hexp_neg : Real.exp (-t) ≤ 1 / 3 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos t) (by norm_num)]
      linarith [Real.add_one_le_exp t]
    have hlog_sub_abs : |Real.log (1 - Real.exp (-t))| ≤ 2 * Real.exp (-t) := by
      simpa [sub_eq_add_neg, abs_neg, abs_of_pos (Real.exp_pos (-t))] using
        abs_log_one_add_le_two_mul_abs (z := -Real.exp (-t))
          (by rw [abs_neg, abs_of_pos (Real.exp_pos (-t))]; linarith)
    have hL_eq : weibullSlowlyVarying (cdf (logisticMeasure 0 1)) 1 t =
        1 + Real.log (1 - Real.exp (-t)) / t := by
      rw [weibullSlowlyVarying_apply,
        reciprocalRightTailQuantile_cdf_logisticMeasure (Real.one_lt_exp_iff.mpr ht0),
        Real.rpow_one,
        show Real.exp t - 1 = Real.exp t * (1 - Real.exp (-t)) by
          rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero],
        Real.log_mul (Real.exp_pos t).ne' (by linarith), Real.log_exp]; field_simp [ht0.ne']
    have hu_le : |Real.log (1 - Real.exp (-t)) / t| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos ht0, div_le_iff₀ ht0]; nlinarith
    rw [hL_eq, abs_mul, abs_of_pos ht0]
    calc t * |Real.log (1 + Real.log (1 - Real.exp (-t)) / t)|
        ≤ t * (2 * |Real.log (1 - Real.exp (-t)) / t|) :=
          mul_le_mul_of_nonneg_left (abs_log_one_add_le_two_mul_abs hu_le) ht0.le
      _ = 2 * |Real.log (1 - Real.exp (-t))| := by
          rw [abs_div, abs_of_pos ht0]; field_simp [ht0.ne']
      _ ≤ 4 * Real.exp (-t) := by linarith
  have hnum_lim : Tendsto (fun t : ℝ ↦
      t * (Real.log (weibullSlowlyVarying (cdf (logisticMeasure 0 1)) 1 (t * 2)) -
        Real.log (weibullSlowlyVarying (cdf (logisticMeasure 0 1)) 1 t))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-(2 * t))) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (by norm_num : (-2 : ℝ) < 0))).congr fun _ ↦ by
          dsimp only [Function.comp_apply, id_eq]; rw [neg_mul]
    have hupper : Tendsto (fun t : ℝ ↦ 2 * Real.exp (-(2 * t)) + 4 * Real.exp (-t)) atTop (𝓝 0) :=
      by simpa using (h1.const_mul 2).add (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 4)
    have habs_le : ∀ t ≥ (2 : ℝ),
        |t * (Real.log (weibullSlowlyVarying (cdf (logisticMeasure 0 1)) 1 (t * 2)) -
            Real.log (weibullSlowlyVarying (cdf (logisticMeasure 0 1)) 1 t))| ≤
          2 * Real.exp (-(2 * t)) + 4 * Real.exp (-t) := fun t ht ↦ by
      rw [show t * (Real.log (weibullSlowlyVarying (cdf (logisticMeasure 0 1)) 1 (t * 2)) -
          Real.log (weibullSlowlyVarying (cdf (logisticMeasure 0 1)) 1 t)) =
          (t * 2 * Real.log (weibullSlowlyVarying (cdf (logisticMeasure 0 1)) 1 (t * 2))) / 2 -
            t * Real.log (weibullSlowlyVarying (cdf (logisticMeasure 0 1)) 1 t) by ring]
      calc _ ≤ |(t * 2 * Real.log _) / 2| + |t * Real.log _| := abs_sub _ _
        _ ≤ (4 * Real.exp (-(t * 2))) / 2 + 4 * Real.exp (-t) := by
            rw [abs_div, abs_two]
            exact add_le_add (div_le_div_of_nonneg_right
              (hbound (t * 2) (by linarith)) (by norm_num)) (hbound t ht)
        _ = 2 * Real.exp (-(2 * t)) + 4 * Real.exp (-t) := by rw [mul_comm t 2]; ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [neg_zero] using hupper.neg) hupper
      ((eventually_ge_atTop (2 : ℝ)).mono fun t ht ↦ neg_le_of_abs_le (habs_le t ht))
      ((eventually_ge_atTop (2 : ℝ)).mono fun t ht ↦ (le_abs_self _).trans (habs_le t ht))
  have hdiv := hnum_lim.div_const (-Real.log 2); rw [zero_div] at hdiv
  exact hdiv.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
    dsimp only; field_simp [ht.ne', neg_ne_zero.mpr (Real.log_pos one_lt_two).ne'])

/-- The standard logistic law `logisticMeasure 0 1` fails `HasWeibullSecondOrder` with the
half-logistic rate `t ↦ -Real.log 2 / t` and `β = -1`. -/
theorem not_hasWeibullSecondOrder_cdf_logisticMeasure_neg_log_two :
    ¬ HasWeibullSecondOrder (cdf (logisticMeasure 0 1)) 1 (-1) (fun t ↦ -Real.log 2 / t) := by
  intro h
  rcases h.2.2.2.2 with ⟨_, _, hzero, _⟩ | ⟨_, hlim⟩
  · have h1 := hzero 1; dsimp only at h1; rw [div_one, neg_eq_zero] at h1
    exact (Real.log_pos one_lt_two).ne' h1
  · have heq := tendsto_nhds_unique tendsto_weibullSlowlyVarying_logisticMeasure_div
      (hlim 2 two_pos)
    have hval : secondOrderAux (-1) 2 = 1 / 2 := by
      rw [secondOrderAux_of_ne_zero (by norm_num)]; norm_num
    linarith

end CanonicalDistributions

/-! ### 5. Pointwise Second-Order Convergence Without Uniform Increment Regularity -/

section PointwiseCounterexample

private lemma tendsto_mul_rpow_sin_zero {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ ↦ t * (t * x) ^ (-(3 / 2 : ℝ)) * Real.sin (t * x)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun t : ℝ ↦ x ^ (-(3 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
      (x ^ (-(3 / 2 : ℝ)))
  have habs : ∀ t > (0 : ℝ), |t * (t * x) ^ (-(3 / 2 : ℝ)) * Real.sin (t * x)| ≤
      x ^ (-(3 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) := fun t ht ↦ by
    rw [abs_mul, abs_mul, abs_of_pos ht, abs_of_nonneg (Real.rpow_nonneg (mul_pos ht hx).le _),
      Real.mul_rpow ht.le hx.le]
    have heq : t * (t ^ (-(3 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ))) =
        x ^ (-(3 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) := by
      rw [← mul_assoc, mul_comm (t * t ^ (-(3 / 2 : ℝ))) _]; congr 1
      conv_lhs => arg 1; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht]; congr 1; norm_num
    rw [heq]; exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one (t * x))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [neg_zero] using hpow.neg) hpow
    ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ neg_le_of_abs_le (habs t ht))
    ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ (le_abs_self _).trans (habs t ht))

/-- Pointwise second-order convergence at `β = -1` and `B(t) = -1 / t` does not imply boundedness
of normalized unit-shift increments: `L(t) = exp (1 / t + t ^ (-(3/2)) * sin t)` satisfies
`(log L(t * x) - log L(t)) / (-1 / t) → secondOrderAux (-1) x` for every `x > 0`, while
`t * (log L(t + 1) - log L(t)) / (-1 / t)` is unbounded as `t → +∞`. -/
theorem exists_pointwise_secondOrder_not_uniform_increment :
    ∃ L : ℝ → ℝ, (∀ t, 0 < L t) ∧
      (∀ x > 0, Tendsto (fun t ↦ (Real.log (L (t * x)) - Real.log (L t)) / (-1 / t))
        atTop (𝓝 (secondOrderAux (-1) x))) ∧
      ∀ M : ℝ, ∃ t ≥ M, M < |t * (Real.log (L (t + 1)) - Real.log (L t)) / (-1 / t)| := by
  let L : ℝ → ℝ := fun t ↦ Real.exp (1 / t + t ^ (-(3 / 2 : ℝ)) * Real.sin t)
  refine ⟨L, fun _ ↦ Real.exp_pos _, fun x hx ↦ ?_, fun M ↦ ?_⟩
  · have hlim := (tendsto_const_nhds (x := 1 - x⁻¹)).sub
      ((tendsto_mul_rpow_sin_zero hx).sub (by simpa using tendsto_mul_rpow_sin_zero one_pos))
    rw [sub_zero, sub_zero] at hlim
    rw [show secondOrderAux (-1) x = 1 - x⁻¹ by
      rw [secondOrderAux_of_ne_zero (by norm_num), Real.rpow_neg_one]; ring]
    refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    dsimp only [L]; rw [Real.log_exp, Real.log_exp]; field_simp [ht.ne', hx.ne']; ring
  · have hsin1 : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])
    let tSeq : ℕ → ℝ := fun n ↦ 2 * Real.pi * (n + 1)
    have ht_top : Tendsto tSeq atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
        (mul_pos two_pos Real.pi_pos)
    let c₀ : ℝ := Real.sin 1 * (1 / 2 : ℝ) ^ (3 / 2 : ℝ)
    have hrpow_top : Tendsto (fun n : ℕ ↦ c₀ * (tSeq n) ^ (1 / 2 : ℝ) - 1) atTop atTop :=
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp ht_top).const_mul_atTop
        (mul_pos hsin1 (Real.rpow_pos_of_pos (by norm_num) _))).atTop_add tendsto_const_nhds
    have hval_top : Tendsto (fun n : ℕ ↦
        |tSeq n * (Real.log (L (tSeq n + 1)) - Real.log (L (tSeq n))) / (-1 / tSeq n)|)
        atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ hrpow_top
      filter_upwards [ht_top.eventually (eventually_ge_atTop (1 : ℝ))] with n hn
      have hn_pos : 0 < tSeq n := by linarith
      have hsin_eq : Real.sin (tSeq n) = 0 := by
        rw [show tSeq n = 0 + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) by
            dsimp only [tSeq]; push_cast; ring, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
      have hsin_add_eq : Real.sin (tSeq n + 1) = Real.sin 1 := by
        rw [show tSeq n + 1 = 1 + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) by
          dsimp only [tSeq]; push_cast; ring, Real.sin_add_nat_mul_two_pi]
      have hdiff_eq : tSeq n * (Real.log (L (tSeq n + 1)) - Real.log (L (tSeq n))) / (-1 / tSeq n) =
          tSeq n / (tSeq n + 1) - (tSeq n) ^ 2 * (tSeq n + 1) ^ (-(3 / 2 : ℝ)) * Real.sin 1 := by
        dsimp only [L]; rw [Real.log_exp, Real.log_exp, hsin_eq, hsin_add_eq, mul_zero, add_zero]
        field_simp [hn_pos.ne', (by linarith : tSeq n + 1 ≠ 0)]; ring
      have hpow_eq : (tSeq n) ^ 2 * (tSeq n + 1) ^ (-(3 / 2 : ℝ)) =
          (tSeq n / (tSeq n + 1)) ^ (3 / 2 : ℝ) * (tSeq n) ^ (1 / 2 : ℝ) := by
        rw [Real.div_rpow hn_pos.le (by linarith), Real.rpow_neg (by linarith), div_eq_mul_inv]
        have h2 : (tSeq n) ^ 2 = (tSeq n) ^ (1 / 2 : ℝ) * (tSeq n) ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_add hn_pos, show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num, Real.rpow_two]
        rw [h2, mul_assoc]; rw [mul_comm ((tSeq n) ^ (1 / 2 : ℝ)) _]; simp only [div_eq_mul_inv]
      have hpow_ge : (1 / 2 : ℝ) ^ (3 / 2 : ℝ) ≤ (tSeq n / (tSeq n + 1)) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (by norm_num)
          ((le_div_iff₀ (by linarith)).mpr (by linarith)) (by norm_num)
      have hprod_ge : c₀ * (tSeq n) ^ (1 / 2 : ℝ) ≤
          (tSeq n / (tSeq n + 1)) ^ (3 / 2 : ℝ) * (tSeq n) ^ (1 / 2 : ℝ) * Real.sin 1 := by
        dsimp only [c₀]
        calc Real.sin 1 * (1 / 2 : ℝ) ^ (3 / 2 : ℝ) * (tSeq n) ^ (1 / 2 : ℝ)
            ≤ Real.sin 1 * (tSeq n / (tSeq n + 1)) ^ (3 / 2 : ℝ) * (tSeq n) ^ (1 / 2 : ℝ) := by
              gcongr
          _ = _ := by ring
      have hratio_le : tSeq n / (tSeq n + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have h1 := neg_le_abs (tSeq n / (tSeq n + 1) -
        (tSeq n / (tSeq n + 1)) ^ (3 / 2 : ℝ) * (tSeq n) ^ (1 / 2 : ℝ) * Real.sin 1)
      rw [hdiff_eq, hpow_eq]; linarith
    obtain ⟨n, hn1, hn2⟩ :=
      ((ht_top.eventually (eventually_ge_atTop M)).and
        (hval_top.eventually (eventually_gt_atTop M))).exists
    exact ⟨tSeq n, hn1, hn2⟩

end PointwiseCounterexample

end ProbabilityTheory
