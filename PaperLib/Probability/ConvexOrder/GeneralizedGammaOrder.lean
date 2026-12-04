module

public import PaperLib.Probability.ConvexOrder.PowerOrder
public import PaperLib.Probability.Distributions.GaussianMixture.Basic
public import TauCeti.Probability.Distributions.GeneralizedGamma.PDF
public import TauCeti.Probability.Distributions.GeneralizedGamma.Moments
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Order.IntermediateValue

/-!
# Generalized-Gamma Convex Order, Normalized Projection Power Laws, and Endpoint Limits

Building on `PaperLib.Probability.ConvexOrder.PowerOrder` and the canonical symmetric
generalized-Gamma law `ProbabilityTheory.symGenGammaLaw` from
`PaperLib.Probability.Distributions.GaussianMixture.Basic`, this module establishes:

1. **Measure symmetrization and generalized-gamma convex order**: real symmetrization
   (`ProbabilityTheory.symmetrizeMeasure`), positive real-power pushforwards of generalized gamma
   laws (`ProbabilityTheory.generalizedGammaMeasure_map_rpow_pos`), and the two-crossing convex
   order theorem (`ProbabilityTheory.isCallConvexOrder_generalizedGammaMeasure`,
   `ProbabilityTheory.convexOrder_generalizedGammaMeasure`) for equal-mean laws
   `GG(a₁, β₁, s₁) ≼_cx GG(a₂, β₂, s₂)` under `a₂ * β₂ ≤ a₁ * β₁` and `β₂ < β₁`.
2. **Normalized projection power laws and `L^p` monotonicity**: for `q > 1`, the radial law
   `GG(q⁻¹, q / (q - 1), 1)` and its symmetrization `symGenGammaLaw q` yield normalized power laws
   `T_q = |X_q|^p / E|X_q|^p` increasing in `ConvexOrder` on `(1, ∞)` for every `p > 0`, making
   `E|∑ a_i Y_{q,i}|^p` nondecreasing in `q` for `1 ≤ p ≤ 2` and nonincreasing for `p ≥ 2`.
3. **Endpoint limits (`q → 1⁺` and `q → ∞`)**: for `p > 0` and finite `a : ι → ℝ`,
   `E|∑ a_i Y_{q,i}|^p` tends to the i.i.d. Rademacher `p`-th moment as `q → 1⁺` and to
   `∑ |a_i|^p` as `q → ∞`.
4. **Non-vacuity and sharpness witnesses**: equal-mean `GG(2, 1, 1/2)` and `GG(1, 1/2, 1/2)`
   exhibit strict, non-reversible `ConvexOrder`.

## Main declarations

* `ProbabilityTheory.symmetrizeMeasure`: symmetrization `(1/2) μ + (1/2) (μ.map Neg.neg)` on `ℝ`.
* `ProbabilityTheory.generalizedGammaMeasure_map_rpow_pos`,
  `ProbabilityTheory.isCallConvexOrder_generalizedGammaMeasure`,
  `ProbabilityTheory.convexOrder_generalizedGammaMeasure`: generalized-gamma power pushforward and
  equal-mean convex order when `a₂ * β₂ ≤ a₁ * β₁` and `β₂ < β₁`.
* `ProbabilityTheory.projectionRadialLaw`, `ProbabilityTheory.symGenGammaLaw_eq_symmetrize`,
  `ProbabilityTheory.symGenGammaLaw_map_abs`: radial projection law and its symmetrization identity
  with `ProbabilityTheory.symGenGammaLaw`.
* `ProbabilityTheory.normalizedPowerLaw`, `ProbabilityTheory.normalizedProjectionSymmLaw`,
  `ProbabilityTheory.convexOrder_normalizedPowerLaw`: normalized `p`-th power laws and Barthe–Naor
  convex ordering across `1 < q₁ < q₂`.
* `ProbabilityTheory.integral_abs_sum_rpow_normalizedProjectionSymmLaw_mono`,
  `ProbabilityTheory.integral_abs_sum_rpow_normalizedProjectionSymmLaw_anti`: monotonicity in
  `q ∈ (1, ∞)` of `L^p` linear-combination moments for `1 ≤ p ≤ 2` and `p ≥ 2`.
* `ProbabilityTheory.tendsto_integral_abs_sum_rpow_nhdsGT_one`,
  `ProbabilityTheory.tendsto_integral_abs_sum_rpow_atTop`: Rademacher (`q → 1⁺`) and `ℓ^p`
  (`q → ∞`) endpoint limits.
-/

public section

open MeasureTheory Filter Set Real TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Measure symmetrization on `ℝ` -/
section Symmetrization
/-- The symmetrization `(1 / 2) • μ + (1 / 2) • μ.map (-·)` of a Borel measure `μ` on `ℝ`. -/
noncomputable def symmetrizeMeasure (μ : Measure ℝ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • μ + (1 / 2 : ℝ≥0∞) • μ.map Neg.neg

/-- Definitional unfolding of `ProbabilityTheory.symmetrizeMeasure`. -/
lemma symmetrizeMeasure_def (μ : Measure ℝ) :
    symmetrizeMeasure μ = (1 / 2 : ℝ≥0∞) • μ + (1 / 2 : ℝ≥0∞) • μ.map Neg.neg := by rfl

/-- Evaluation of `ProbabilityTheory.symmetrizeMeasure` on a measurable set. -/
@[simp, grind =]
lemma symmetrizeMeasure_apply (μ : Measure ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    symmetrizeMeasure μ s = (1 / 2 : ℝ≥0∞) * μ s + (1 / 2 : ℝ≥0∞) * μ (Neg.neg ⁻¹' s) := by
  simp only [symmetrizeMeasure_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Measure.map_apply measurable_neg hs]

/-- The symmetrization of a probability measure on `ℝ` is a probability measure. -/
instance isProbabilityMeasure_symmetrizeMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (symmetrizeMeasure μ) :=
  ⟨by rw [symmetrizeMeasure_apply μ MeasurableSet.univ, preimage_univ, measure_univ, mul_one,
    ENNReal.add_halves]⟩

/-- The symmetrization of a finite measure on `ℝ` is finite. -/
instance isFiniteMeasure_symmetrizeMeasure (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsFiniteMeasure (symmetrizeMeasure μ) :=
  ⟨by rw [symmetrizeMeasure_apply μ MeasurableSet.univ, preimage_univ]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) (measure_lt_top μ Set.univ),
        ENNReal.mul_lt_top (by simp) (measure_lt_top μ Set.univ)⟩⟩

@[simp] theorem symmetrizeMeasure_map_neg (μ : Measure ℝ) :
    (symmetrizeMeasure μ).map Neg.neg = symmetrizeMeasure μ := by
  rw [symmetrizeMeasure_def, Measure.map_add _ _ measurable_neg,
    Measure.map_smul _ measurable_neg.aemeasurable, Measure.map_smul _ measurable_neg.aemeasurable,
    Measure.map_map measurable_neg measurable_neg,
    show (Neg.neg ∘ Neg.neg : ℝ → ℝ) = id from funext neg_neg, Measure.map_id, add_comm]

theorem symmetrizeMeasure_map_of_even (μ : Measure ℝ) {β : Type*} [MeasurableSpace β]
    {f : ℝ → β} (hf : Measurable f) (heven : ∀ x, f (-x) = f x) :
    (symmetrizeMeasure μ).map f = μ.map f := by
  rw [symmetrizeMeasure_def, Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable,
    Measure.map_smul _ hf.aemeasurable, Measure.map_map hf measurable_neg,
    show f ∘ Neg.neg = f from funext heven, ← add_smul, ENNReal.add_halves, one_smul]

@[simp] theorem symmetrizeMeasure_map_abs (μ : Measure ℝ) :
    (symmetrizeMeasure μ).map abs = μ.map abs :=
  symmetrizeMeasure_map_of_even μ continuous_abs.measurable abs_neg

theorem symmetrizeMeasure_map_abs_of_ae_nonneg (μ : Measure ℝ) (hμ : ∀ᵐ x ∂μ, 0 ≤ x) :
    (symmetrizeMeasure μ).map abs = μ := by
  rw [symmetrizeMeasure_map_abs, Measure.map_congr (hμ.mono fun x hx ↦ abs_of_nonneg hx),
    Measure.map_id']

@[simp] theorem symmetrizeMeasure_map_abs_rpow (μ : Measure ℝ) (p : ℝ) :
    (symmetrizeMeasure μ).map (fun x : ℝ ↦ |x| ^ p) = μ.map (fun x : ℝ ↦ |x| ^ p) :=
  symmetrizeMeasure_map_of_even μ (by fun_prop) fun x ↦ by simp

theorem symmetrizeMeasure_map_const_mul (μ : Measure ℝ) (c : ℝ) :
    (symmetrizeMeasure μ).map (fun x : ℝ ↦ c * x) =
      symmetrizeMeasure (μ.map (fun x : ℝ ↦ c * x)) := by
  have hm : Measurable (fun x : ℝ ↦ c * x) := measurable_const.mul measurable_id
  rw [symmetrizeMeasure_def, symmetrizeMeasure_def, Measure.map_add _ _ hm,
    Measure.map_smul _ hm.aemeasurable, Measure.map_smul _ hm.aemeasurable,
    Measure.map_map hm measurable_neg, Measure.map_map measurable_neg hm,
    show (fun x : ℝ ↦ c * x) ∘ Neg.neg = Neg.neg ∘ (fun x : ℝ ↦ c * x) from
      funext fun x ↦ by simp [mul_neg]]

/-- Symmetrization of `μ` equals the product pushforward `(ε, x) ↦ ε * x` of `rademacherMeasure`
and `μ`. -/
theorem symmetrizeMeasure_eq_map_prod_rademacherMeasure (μ : Measure ℝ) [SFinite μ] :
    symmetrizeMeasure μ = (rademacherMeasure.prod μ).map (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ p.1 * p.2) := measurable_fst.mul measurable_snd
  have hcoe : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; simp
  have hdirac : ∀ c : ℝ, ((Measure.dirac c).prod μ).map (fun p : ℝ × ℝ ↦ p.1 * p.2) =
      μ.map (fun x : ℝ ↦ c * x) := fun c ↦ by
    ext s hs; rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs),
      lintegral_dirac' _ (measurable_measure_prodMk_left (hm hs)),
      Measure.map_apply (by fun_prop) hs]; rfl
  rw [rademacherMeasure_eq, Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left,
    Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable, Measure.map_smul _ hm.aemeasurable,
    hdirac (-1), hdirac 1, ENNReal.smul_def, ENNReal.smul_def, hcoe,
    show (fun x : ℝ ↦ (1 : ℝ) * x) = id from funext one_mul, Measure.map_id,
    show (fun x : ℝ ↦ (-1 : ℝ) * x) = Neg.neg from funext fun x ↦ by simp,
    symmetrizeMeasure_def, add_comm]

/-- Symmetrization of a Lebesgue density measure has the averaged symmetric density. -/
theorem symmetrizeMeasure_withDensity {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    symmetrizeMeasure (volume.withDensity f) =
      volume.withDensity (fun x ↦ (1 / 2 : ℝ≥0∞) * (f x + f (-x))) := by
  have hneg : (volume.withDensity f).map Neg.neg = volume.withDensity (fun x ↦ f (-x)) := by
    ext s hs; rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (measurable_neg hs),
      withDensity_apply _ hs, ← lintegral_indicator (measurable_neg hs), ← lintegral_indicator hs,
      ← (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp
        (hf.indicator (measurable_neg hs))]
    exact lintegral_congr fun x ↦ by by_cases hx : x ∈ s <;> simp [indicator, hx]
  have hfneg : Measurable (fun x : ℝ ↦ f (-x)) := hf.comp measurable_neg
  rw [symmetrizeMeasure_def, hneg, ← withDensity_smul _ hf, ← withDensity_smul _ hfneg,
    ← withDensity_add_left (hf.const_smul (1 / 2 : ℝ≥0∞))]
  exact withDensity_congr_ae (ae_of_all _ fun x ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add])

lemma integrable_symmetrizeMeasure_iff {μ : Measure ℝ} {f : ℝ → ℝ} :
    Integrable f (symmetrizeMeasure μ) ↔ Integrable f μ ∧ Integrable (fun x ↦ f (-x)) μ := by
  have hneg : Integrable f (μ.map Neg.neg) ↔ Integrable (fun x ↦ f (-x)) μ :=
    (MeasurableEquiv.neg ℝ).measurableEmbedding.integrable_map_iff
  rw [symmetrizeMeasure_def, integrable_add_measure,
    integrable_smul_measure (by simp : (1 / 2 : ℝ≥0∞) ≠ 0) (by simp : (1 / 2 : ℝ≥0∞) ≠ ⊤),
    integrable_smul_measure (by simp : (1 / 2 : ℝ≥0∞) ≠ 0) (by simp : (1 / 2 : ℝ≥0∞) ≠ ⊤), hneg]

/-- Integration against `symmetrizeMeasure μ` averages the integrals of `f` and `f ∘ (-·)`. -/
theorem integral_symmetrizeMeasure {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : Integrable f μ) (hf_neg : Integrable (fun x ↦ f (-x)) μ) :
    ∫ x, f x ∂(symmetrizeMeasure μ) = (1 / 2 : ℝ) * (∫ x, f x ∂μ + ∫ x, f (-x) ∂μ) := by
  have hneg : Integrable f (μ.map Neg.neg) :=
    (MeasurableEquiv.neg ℝ).measurableEmbedding.integrable_map_iff.mpr hf_neg
  rw [symmetrizeMeasure_def,
    integral_add_measure (hf.smul_measure (by simp)) (hneg.smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure,
    integral_map measurable_neg.aemeasurable hneg.aestronglyMeasurable]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]; ring

@[simp] theorem symmetrizeMeasure_dirac_one :
    symmetrizeMeasure (Measure.dirac (1 : ℝ)) = rademacherMeasure := by
  rw [symmetrizeMeasure_def, Measure.map_dirac' measurable_neg, rademacherMeasure_eq, add_comm]
  have hcoe : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; simp
  simp only [ENNReal.smul_def, hcoe]

end Symmetrization

/-! ### Generalized-gamma power pushforward and two-crossing convex order -/
section GeneralizedGammaOrder
/-- Pushing forward a valid generalized gamma law `GG(a, c, s)` by `x ↦ x ^ r` (`r > 0`) yields
`GG(a, c / r, s ^ r)`. -/
theorem generalizedGammaMeasure_map_rpow_pos {a c s r : ℝ}
    (ha : 0 < a) (hc : c ≠ 0) (hs : 0 < s) (hr : 0 < r) :
    (generalizedGammaMeasure a c s).map (fun x : ℝ ↦ x ^ r) =
      generalizedGammaMeasure a (c / r) (s ^ r) := by
  rw [generalizedGammaMeasure_of_valid ha hc hs,
    generalizedGammaMeasure_of_valid ha (div_ne_zero hc hr.ne') (rpow_pos_of_pos hs r),
    Measure.map_map (by fun_prop) (by fun_prop)]
  refine Measure.map_congr ((ae_pos_gammaMeasure a 1).mono fun x hx ↦ ?_)
  simp only [Function.comp_apply, mul_rpow hs.le (rpow_nonneg hx.le _), ← rpow_mul hx.le]
  congr 2; field_simp [hc, hr.ne']

/-- Pushing forward a valid generalized gamma law `GG(a, c, s)` by `x ↦ |x| ^ r` (`r > 0`) yields
`GG(a, c / r, s ^ r)`. -/
theorem generalizedGammaMeasure_map_abs_rpow_pos {a c s r : ℝ}
    (ha : 0 < a) (hc : c ≠ 0) (hs : 0 < s) (hr : 0 < r) :
    (generalizedGammaMeasure a c s).map (fun x : ℝ ↦ |x| ^ r) =
      generalizedGammaMeasure a (c / r) (s ^ r) := by
  rw [← generalizedGammaMeasure_map_rpow_pos ha hc hs hr]
  exact Measure.map_congr ((ae_pos_generalizedGammaMeasure a c s).mono fun x hx ↦ by
    dsimp only; rw [abs_of_pos hx])

private lemma tendsto_gg_logRatio_atTop {c₀ α d₁ d₂ β₁ β₂ : ℝ}
    (hd₁ : 0 < d₁) (hβ₂ : 0 < β₂) (hβ : β₂ < β₁) :
    Tendsto (fun x : ℝ ↦ c₀ - α * log x + d₁ * x ^ β₁ - d₂ * x ^ β₂) atTop atTop := by
  have hβ₁ : 0 < β₁ := hβ₂.trans hβ
  have h1 : Tendsto (fun x : ℝ ↦ c₀ * x ^ (-β₁)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hβ₁).const_mul c₀
  have h2 : Tendsto (fun x : ℝ ↦ α * (log x / x ^ β₁)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((isLittleO_log_rpow_atTop hβ₁).tendsto_div_nhds_zero).const_mul α
  have h3 : Tendsto (fun x : ℝ ↦ d₂ * x ^ (-(β₁ - β₂))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (sub_pos.mpr hβ)).const_mul d₂
  have hfac : Tendsto (fun x : ℝ ↦
      c₀ * x ^ (-β₁) - α * (log x / x ^ β₁) + d₁ - d₂ * x ^ (-(β₁ - β₂))) atTop (𝓝 d₁) := by
    simpa only [sub_zero, zero_add, sub_self] using ((h1.sub h2).add tendsto_const_nhds).sub h3
  refine (Filter.Tendsto.atTop_mul_pos hd₁ (tendsto_rpow_atTop hβ₁) hfac).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  have h1' : x ^ β₁ * x ^ (-β₁) = 1 := by rw [← rpow_add hx, add_neg_cancel, rpow_zero]
  have h2' : x ^ β₁ * x ^ (-(β₁ - β₂)) = x ^ β₂ := by rw [← rpow_add hx]; congr 1; ring
  calc x ^ β₁ * (c₀ * x ^ (-β₁) - α * (log x / x ^ β₁) + d₁ - d₂ * x ^ (-(β₁ - β₂)))
      = c₀ * (x ^ β₁ * x ^ (-β₁)) - α * (x ^ β₁ * (log x / x ^ β₁)) + d₁ * x ^ β₁ -
          d₂ * (x ^ β₁ * x ^ (-(β₁ - β₂))) := by ring
    _ = c₀ - α * log x + d₁ * x ^ β₁ - d₂ * x ^ β₂ := by
        rw [h1', h2', mul_div_cancel₀ _ (rpow_pos_of_pos hx β₁).ne', mul_one]

private lemma exists_unique_min_gg_logRatio {c₀ α d₁ d₂ β₁ β₂ : ℝ}
    (hα : 0 ≤ α) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hβ₂ : 0 < β₂) (hβ : β₂ < β₁) :
    let h : ℝ → ℝ := fun x ↦ c₀ - α * log x + d₁ * x ^ β₁ - d₂ * x ^ β₂
    ∃ x_star : ℝ, 0 < x_star ∧ ContinuousOn h (Set.Ioi 0) ∧
      StrictAntiOn h (Set.Ioc 0 x_star) ∧ StrictMonoOn h (Set.Ici x_star) := by
  intro h; have hβ₁ : 0 < β₁ := hβ₂.trans hβ; have hβ_diff : 0 < β₁ - β₂ := sub_pos.mpr hβ
  let φ : ℝ → ℝ := fun x ↦ -α + d₁ * β₁ * x ^ β₁ - d₂ * β₂ * x ^ β₂
  have hderiv_h : ∀ x, 0 < x → HasDerivAt h (x⁻¹ * φ x) x := fun x hx ↦ by
    refine ((((hasDerivAt_const x c₀).sub ((hasDerivAt_log hx.ne').const_mul α)).add
      ((hasDerivAt_rpow_const (p := β₁) (Or.inl hx.ne')).const_mul d₁)).sub
      ((hasDerivAt_rpow_const (p := β₂) (Or.inl hx.ne')).const_mul d₂)).congr_deriv ?_
    simp only [φ, rpow_sub_one hx.ne']; field_simp [hx.ne']; ring
  have hderiv_φ : ∀ x, 0 < x →
      HasDerivAt φ (x ^ (β₂ - 1) * (d₁ * β₁ ^ 2 * x ^ (β₁ - β₂) - d₂ * β₂ ^ 2)) x := fun x hx ↦ by
    refine (((hasDerivAt_const x (-α)).add
      ((hasDerivAt_rpow_const (p := β₁) (Or.inl hx.ne')).const_mul (d₁ * β₁))).sub
      ((hasDerivAt_rpow_const (p := β₂) (Or.inl hx.ne')).const_mul (d₂ * β₂))).congr_deriv ?_
    rw [show x ^ (β₁ - 1) = x ^ (β₂ - 1) * x ^ (β₁ - β₂) by rw [← rpow_add hx]; congr 1; ring]; ring
  let x₀ : ℝ := (d₂ * β₂ ^ 2 / (d₁ * β₁ ^ 2)) ^ (β₁ - β₂)⁻¹
  have hx₀ : 0 < x₀ := rpow_pos_of_pos (div_pos (by positivity) (by positivity)) _
  have hx₀_pow : d₁ * β₁ ^ 2 * x₀ ^ (β₁ - β₂) = d₂ * β₂ ^ 2 := by
    dsimp only [x₀]; rw [rpow_inv_rpow (div_pos (by positivity) (by positivity)).le hβ_diff.ne',
      mul_div_cancel₀ _ (by positivity)]
  have hφ_cont : ContinuousOn φ (Set.Ioi 0) := fun x hx ↦
    (hderiv_φ x hx).continuousAt.continuousWithinAt
  have hφ_anti : StrictAntiOn φ (Set.Ioc 0 x₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 x₀) (hφ_cont.mono Ioc_subset_Ioi_self)
      fun x hx ↦ ?_
    rw [interior_Ioc] at hx; rw [(hderiv_φ x hx.1).deriv, ← hx₀_pow]
    exact mul_neg_of_pos_of_neg (rpow_pos_of_pos hx.1 _)
      (sub_neg.mpr (mul_lt_mul_of_pos_left (rpow_lt_rpow hx.1.le hx.2 hβ_diff) (by positivity)))
  have hφ_mono : StrictMonoOn φ (Set.Ici x₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici x₀) (hφ_cont.mono fun _ hx ↦ hx₀.trans_le hx)
      fun x hx ↦ ?_
    rw [interior_Ici] at hx; rw [(hderiv_φ x (hx₀.trans hx)).deriv, ← hx₀_pow]
    exact mul_pos (rpow_pos_of_pos (hx₀.trans hx) _)
      (sub_pos.mpr (mul_lt_mul_of_pos_left (rpow_lt_rpow hx₀.le hx hβ_diff) (by positivity)))
  have hφ_zero : Tendsto φ (𝓝[>] 0) (𝓝 (-α)) := by
    have hpow : ∀ β : ℝ, 0 < β → Tendsto (fun x : ℝ ↦ x ^ β) (𝓝[>] 0) (𝓝 0) := fun β hβ0 ↦
      ((continuousAt_rpow_const 0 β (Or.inr hβ0.le)).tendsto.mono_left nhdsWithin_le_nhds).trans
        (by rw [zero_rpow hβ0.ne'])
    simpa only [mul_zero, add_zero, sub_zero] using
      (tendsto_const_nhds.add ((hpow β₁ hβ₁).const_mul (d₁ * β₁))).sub
        ((hpow β₂ hβ₂).const_mul (d₂ * β₂))
  have hφ_neg_Ioc : ∀ x, 0 < x → x ≤ x₀ → φ x < 0 := fun x hx hxx₀ ↦ by
    have hmid : 0 < x / 2 := half_pos hx
    have hlt1 := hφ_anti ⟨hmid, (half_lt_self hx).le.trans hxx₀⟩ ⟨hx, hxx₀⟩ (half_lt_self hx)
    have hle : φ (x / 2) ≤ -α := ge_of_tendsto hφ_zero <|
      Filter.mem_of_superset (Ioo_mem_nhdsGT hmid) fun y hy ↦ (hφ_anti ⟨hy.1, hy.2.le.trans
        ((half_lt_self hx).le.trans hxx₀)⟩ ⟨hmid, (half_lt_self hx).le.trans hxx₀⟩ hy.2).le
    linarith
  obtain ⟨Rφ, hRφ_gt, hRφ_pos⟩ : ∃ R, x₀ < R ∧ 0 < φ R := by
    have hφ_top : Tendsto φ atTop atTop := by
      simpa only [zero_mul, sub_zero] using tendsto_gg_logRatio_atTop (c₀ := -α) (α := 0)
        (d₁ := d₁ * β₁) (d₂ := d₂ * β₂) (mul_pos hd₁ hβ₁) hβ₂ hβ
    obtain ⟨R, hR⟩ := (hφ_top.eventually (eventually_gt_atTop (0 : ℝ))).exists_forall_of_atTop
    exact ⟨max (x₀ + 1) R, by linarith [le_max_left (x₀ + 1) R], hR _ (le_max_right _ _)⟩
  obtain ⟨x_star, hx_star_mem, hx_star_eq⟩ := intermediate_value_Icc hRφ_gt.le
    (hφ_cont.mono fun x hx ↦ hx₀.trans_le hx.1) ⟨(hφ_neg_Ioc x₀ hx₀ le_rfl).le, hRφ_pos.le⟩
  have hx_star_gt : x₀ < x_star := lt_of_le_of_ne hx_star_mem.1 fun heq ↦ by
    rw [← heq] at hx_star_eq; linarith [hφ_neg_Ioc x₀ hx₀ le_rfl]
  have hx_star_pos : 0 < x_star := hx₀.trans hx_star_gt
  have hh_cont : ContinuousOn h (Set.Ioi 0) := fun x hx ↦
    (hderiv_h x hx).continuousAt.continuousWithinAt
  refine ⟨x_star, hx_star_pos, hh_cont, ?_, ?_⟩
  · refine strictAntiOn_of_deriv_neg (convex_Ioc 0 x_star) (hh_cont.mono Ioc_subset_Ioi_self)
      fun x hx ↦ ?_
    rw [interior_Ioc] at hx; rw [(hderiv_h x hx.1).deriv]
    refine mul_neg_of_pos_of_neg (inv_pos.mpr hx.1) ?_
    rcases le_or_gt x x₀ with hle | hgt
    · exact hφ_neg_Ioc x hx.1 hle
    · rw [← hx_star_eq]; exact hφ_mono hgt.le hx_star_gt.le hx.2
  · refine strictMonoOn_of_deriv_pos (convex_Ici x_star)
      (hh_cont.mono fun _ hx ↦ hx_star_pos.trans_le hx) fun x hx ↦ ?_
    rw [interior_Ici] at hx; rw [(hderiv_h x (hx_star_pos.trans hx)).deriv]
    refine mul_pos (inv_pos.mpr (hx_star_pos.trans hx)) ?_
    rw [← hx_star_eq]; exact hφ_mono hx_star_gt.le (hx_star_gt.le.trans hx.le) hx

private lemma generalizedGammaPDFReal_eq_exp_form {a β s x : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hs : 0 < s) (hx : 0 < x) :
    generalizedGammaPDFReal a β s x =
      (β / (s * Real.Gamma a) * s ^ (-(a * β - 1))) * x ^ (a * β - 1) *
        exp (-(s ^ (-β) * x ^ β)) := by
  rw [generalizedGammaPDFReal_of_pos ha hβ.ne' hs hx, abs_of_pos hβ,
    div_rpow hx.le hs.le, div_rpow hx.le hs.le, rpow_neg hs.le, rpow_neg hs.le,
    div_eq_mul_inv (x ^ (a * β - 1)), div_eq_mul_inv (x ^ β), mul_comm (x ^ β)]; ring

private lemma prob_density_integrable_and_one {ξ : Measure ℝ} [IsProbabilityMeasure ξ]
    {φ : ℝ → ℝ} (hφm : AEMeasurable φ volume) (hφnn : ∀ᵐ x ∂volume, 0 ≤ φ x)
    (hξ : ξ = volume.withDensity (fun x ↦ ENNReal.ofReal (φ x))) :
    Integrable φ volume ∧ ∫ x, φ x ∂volume = 1 := by
  have hu : ∫⁻ x, ENNReal.ofReal (φ x) ∂volume = 1 := by
    have h1 : ξ Set.univ = 1 := measure_univ
    rwa [hξ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  exact ⟨⟨hφm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hφnn).mpr (hu.trans_lt ENNReal.one_lt_top)⟩, by
      rw [integral_eq_lintegral_of_nonneg_ae hφnn hφm.aestronglyMeasurable, hu, ENNReal.toReal_one]⟩

/-- **Two-crossing call-option convex order for generalized gamma laws**: if two valid
generalized gamma laws `GG(a₁, β₁, s₁)` and `GG(a₂, β₂, s₂)` with positive power parameters have
equal means and satisfy `a₂ * β₂ ≤ a₁ * β₁` and `β₂ < β₁`, then
`IsCallConvexOrder (GG(a₁, β₁, s₁)) (GG(a₂, β₂, s₂))`. -/
theorem isCallConvexOrder_generalizedGammaMeasure {a₁ β₁ s₁ a₂ β₂ s₂ : ℝ}
    (ha₁ : 0 < a₁) (hβ₁ : 0 < β₁) (hs₁ : 0 < s₁) (ha₂ : 0 < a₂) (hβ₂ : 0 < β₂) (hs₂ : 0 < s₂)
    (hmean : ∫ x, x ∂generalizedGammaMeasure a₁ β₁ s₁ = ∫ x, x ∂generalizedGammaMeasure a₂ β₂ s₂)
    (hab : a₂ * β₂ ≤ a₁ * β₁) (hβ : β₂ < β₁) :
    IsCallConvexOrder (generalizedGammaMeasure a₁ β₁ s₁) (generalizedGammaMeasure a₂ β₂ s₂) := by
  have := isProbabilityMeasure_generalizedGammaMeasure ha₁ hβ₁.ne' hs₁
  have := isProbabilityMeasure_generalizedGammaMeasure ha₂ hβ₂.ne' hs₂
  let f := generalizedGammaPDFReal a₁ β₁ s₁; let g := generalizedGammaPDFReal a₂ β₂ s₂
  have hf_meas : AEMeasurable f volume := (measurable_generalizedGammaPDFReal a₁ β₁ s₁).aemeasurable
  have hg_meas : AEMeasurable g volume := (measurable_generalizedGammaPDFReal a₂ β₂ s₂).aemeasurable
  have hf_nn : ∀ᵐ x ∂volume, 0 ≤ f x := ae_of_all _ (generalizedGammaPDFReal_nonneg a₁ β₁ s₁)
  have hg_nn : ∀ᵐ x ∂volume, 0 ≤ g x := ae_of_all _ (generalizedGammaPDFReal_nonneg a₂ β₂ s₂)
  have hμ_wd : generalizedGammaMeasure a₁ β₁ s₁ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
    rw [generalizedGammaMeasure_eq_withDensity]; congr 1; ext x
    exact generalizedGammaPDF_eq_ofReal ..
  have hν_wd : generalizedGammaMeasure a₂ β₂ s₂ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
    rw [generalizedGammaMeasure_eq_withDensity]; congr 1; ext x
    exact generalizedGammaPDF_eq_ofReal ..
  have hμ_id : Integrable id (generalizedGammaMeasure a₁ β₁ s₁) :=
    (integrable_id_generalizedGammaMeasure_iff ha₁ hs₁).mpr (by positivity)
  have hν_id : Integrable id (generalizedGammaMeasure a₂ β₂ s₂) :=
    (integrable_id_generalizedGammaMeasure_iff ha₂ hs₂).mpr (by positivity)
  let C₁ := β₁ / (s₁ * Real.Gamma a₁) * s₁ ^ (-(a₁ * β₁ - 1))
  let C₂ := β₂ / (s₂ * Real.Gamma a₂) * s₂ ^ (-(a₂ * β₂ - 1))
  let d₁ := s₁ ^ (-β₁); let d₂ := s₂ ^ (-β₂); let α := a₁ * β₁ - a₂ * β₂
  have hC₁ : 0 < C₁ :=
    mul_pos (div_pos hβ₁ (mul_pos hs₁ (Gamma_pos_of_pos ha₁))) (rpow_pos_of_pos hs₁ _)
  have hC₂ : 0 < C₂ :=
    mul_pos (div_pos hβ₂ (mul_pos hs₂ (Gamma_pos_of_pos ha₂))) (rpow_pos_of_pos hs₂ _)
  have hd₁ : 0 < d₁ := rpow_pos_of_pos hs₁ _; have hd₂ : 0 < d₂ := rpow_pos_of_pos hs₂ _
  let h : ℝ → ℝ := fun x ↦ log (C₂ / C₁) - α * log x + d₁ * x ^ β₁ - d₂ * x ^ β₂
  have hf_pos : ∀ x, 0 < x → 0 < f x := fun x hx ↦ by
    rw [show f x = _ from generalizedGammaPDFReal_eq_exp_form ha₁ hβ₁ hs₁ hx]; positivity
  have hratio : ∀ x, 0 < x → g x = f x * exp (h x) := fun x hx ↦ by
    rw [show f x = _ from generalizedGammaPDFReal_eq_exp_form ha₁ hβ₁ hs₁ hx,
      show g x = _ from generalizedGammaPDFReal_eq_exp_form ha₂ hβ₂ hs₂ hx]
    have hxp : exp ((-α) * log x) = x ^ (-α) := by rw [rpow_def_of_pos hx, mul_comm]
    have hlog : exp (h x) = (C₂ / C₁) * x ^ (-α) * exp (d₁ * x ^ β₁ - d₂ * x ^ β₂) := by
      simp only [h]; rw [show log (C₂ / C₁) - α * log x + d₁ * x ^ β₁ - d₂ * x ^ β₂ =
          (log (C₂ / C₁) + (-α) * log x) + (d₁ * x ^ β₁ - d₂ * x ^ β₂) by ring,
        exp_add, exp_add, exp_log (div_pos hC₂ hC₁), hxp]
    have hexp : exp (-(d₁ * x ^ β₁)) * exp (d₁ * x ^ β₁ - d₂ * x ^ β₂) = exp (-(d₂ * x ^ β₂)) := by
      rw [← exp_add]; congr 1; ring
    have hx_pow : x ^ (a₁ * β₁ - 1) * x ^ (-α) = x ^ (a₂ * β₂ - 1) := by
      rw [← rpow_add hx]; congr 1; dsimp only [α]; ring
    rw [hlog]
    calc C₂ * x ^ (a₂ * β₂ - 1) * exp (-(d₂ * x ^ β₂))
        = (C₁ * (C₂ / C₁)) * (x ^ (a₁ * β₁ - 1) * x ^ (-α)) *
            (exp (-(d₁ * x ^ β₁)) * exp (d₁ * x ^ β₁ - d₂ * x ^ β₂)) := by
          rw [mul_div_cancel₀ _ hC₁.ne', hx_pow, hexp]
      _ = C₁ * x ^ (a₁ * β₁ - 1) * exp (-(d₁ * x ^ β₁)) *
            (C₂ / C₁ * x ^ (-α) * exp (d₁ * x ^ β₁ - d₂ * x ^ β₂)) := by ring
  obtain ⟨x_star, hx_star_pos, hh_cont, hh_anti, hh_mono⟩ :=
    exists_unique_min_gg_logRatio (c₀ := log (C₂ / C₁)) (sub_nonneg.mpr hab) hd₁ hd₂ hβ₂ hβ
  have hh_min_neg : h x_star < 0 := by
    by_contra hnn; push Not at hnn
    have hgf_ae : ∀ᵐ x ∂volume, 0 ≤ g x - f x := ae_of_all _ fun x ↦ by
      rcases le_or_gt x 0 with hx | hx
      · simp [f, g, generalizedGammaPDFReal_of_nonpos hx]
      · rw [hratio x hx]; nlinarith [hf_pos x hx, one_le_exp (by
          rcases le_total x x_star with hle | hge
          · exact hnn.trans (hh_anti.antitoneOn ⟨hx, hle⟩ ⟨hx_star_pos, le_rfl⟩ hle)
          · exact hnn.trans (hh_mono.monotoneOn le_rfl hge hge) : 0 ≤ h x)]
    obtain ⟨hf_int, hf1⟩ := prob_density_integrable_and_one hf_meas hf_nn hμ_wd
    obtain ⟨hg_int, hg1⟩ := prob_density_integrable_and_one hg_meas hg_nn hν_wd
    have hae0 : (fun x ↦ g x - f x) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hgf_ae (hg_int.sub hf_int)).mp
        (by rw [integral_sub hg_int hf_int, hg1, hf1, sub_self])
    have : (ae (volume.restrict (Set.Ioi x_star))).NeBot := ae_neBot.mpr fun h0 ↦
      (isOpen_Ioi.measure_pos volume ⟨x_star + 1, lt_add_one x_star⟩).ne' <| by
        simpa [Measure.restrict_apply_univ] using congrArg (fun m : Measure ℝ ↦ m Set.univ) h0
    obtain ⟨x, hx0, hx_gt⟩ := ((ae_restrict_of_ae (s := Set.Ioi x_star) hae0).and
      (ae_restrict_mem measurableSet_Ioi)).exists
    have hx_pos : 0 < x := hx_star_pos.trans hx_gt; have hgx : g x - f x = 0 := hx0
    rw [hratio x hx_pos] at hgx
    nlinarith [hf_pos x hx_pos, one_lt_exp_iff.mpr (hnn.trans_lt (hh_mono le_rfl hx_gt.le hx_gt)),
      hgx]
  obtain ⟨Rh, hRh_gt, hRh_pos⟩ : ∃ R, x_star < R ∧ 0 < h R := by
    obtain ⟨R, hR⟩ := ((tendsto_gg_logRatio_atTop (c₀ := log (C₂ / C₁)) (α := α) hd₁ hβ₂ hβ
      ).eventually (eventually_gt_atTop (0 : ℝ))).exists_forall_of_atTop
    exact ⟨max (x_star + 1) R, by linarith [le_max_left (x_star + 1) R], hR _ (le_max_right _ _)⟩
  obtain ⟨b, hb_mem, hb_eq⟩ := intermediate_value_Icc hRh_gt.le
    (hh_cont.mono fun x hx ↦ hx_star_pos.trans_le hx.1) ⟨hh_min_neg.le, hRh_pos.le⟩
  have hb_gt : x_star < b := lt_of_le_of_ne hb_mem.1 fun heq ↦ by rw [← heq] at hb_eq; linarith
  have hright_all : ∀ x, b < x → f x ≤ g x := fun x hbx ↦ by
    have hx_pos : 0 < x := (hx_star_pos.trans hb_gt).trans hbx; rw [hratio x hx_pos]
    nlinarith [hf_pos x hx_pos,
      one_le_exp (hb_eq ▸ (hh_mono hb_gt.le (hb_gt.le.trans hbx.le) hbx).le)]
  by_cases hpos_left : ∃ y ∈ Set.Ioo 0 x_star, 0 < h y
  · obtain ⟨y, ⟨hy0, hy_lt⟩, hhy⟩ := hpos_left
    obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Icc' hy_lt.le
      (hh_cont.mono fun x hx ↦ hy0.trans_le hx.1) ⟨hh_min_neg.le, hhy.le⟩
    have ha_pos : 0 < a := hy0.trans_le ha_mem.1
    have ha_lt : a < x_star := lt_of_le_of_ne ha_mem.2 fun heq ↦ by rw [heq] at ha_eq; linarith
    refine isCallConvexOrder_of_two_crossing_density hf_meas hg_meas hf_nn hg_nn hμ_wd hν_wd
      hμ_id hν_id hmean (a := a) (b := b) (ae_of_all _ fun x hxa ↦ ?_)
      (ae_of_all _ fun x hax hxb ↦ ?_) (ae_of_all _ fun x hbx ↦ hright_all x hbx)
    · rcases le_or_gt x 0 with hx | hx
      · simp [f, g, generalizedGammaPDFReal_of_nonpos hx]
      · rw [hratio x hx]; nlinarith [hf_pos x hx,
          one_le_exp (ha_eq ▸ (hh_anti ⟨hx, (hxa.trans ha_lt).le⟩ ⟨ha_pos, ha_lt.le⟩ hxa).le)]
    · have hx_pos : 0 < x := ha_pos.trans hax; rw [hratio x hx_pos]
      have hhx : h x ≤ 0 := by
        rcases le_total x x_star with hle | hge
        · exact ha_eq ▸ (hh_anti ⟨ha_pos, ha_lt.le⟩ ⟨hx_pos, hle⟩ hax).le
        · exact hb_eq ▸ (hh_mono hge hb_gt.le hxb).le
      nlinarith [hf_pos x hx_pos, exp_le_one_iff.mpr hhx]
  · push Not at hpos_left
    refine isCallConvexOrder_of_two_crossing_density hf_meas hg_meas hf_nn hg_nn hμ_wd hν_wd
      hμ_id hν_id hmean (a := 0) (b := b)
      (ae_of_all _ fun x hx0 ↦ by simp [f, g, generalizedGammaPDFReal_of_nonpos hx0.le])
      (ae_of_all _ fun x hx0 hxb ↦ ?_) (ae_of_all _ fun x hbx ↦ hright_all x hbx)
    rw [hratio x hx0]
    have hhx : h x ≤ 0 := by
      rcases lt_or_ge x x_star with hlt | hge
      · exact hpos_left x ⟨hx0, hlt⟩
      · exact hb_eq ▸ (hh_mono hge hb_gt.le hxb).le
    nlinarith [hf_pos x hx0, exp_le_one_iff.mpr hhx]

/-- **Two-crossing convex order for generalized gamma laws**: under equal means,
`a₂ * β₂ ≤ a₁ * β₁`, and `β₂ < β₁`, `ConvexOrder (GG(a₁, β₁, s₁)) (GG(a₂, β₂, s₂))` holds. -/
theorem convexOrder_generalizedGammaMeasure {a₁ β₁ s₁ a₂ β₂ s₂ : ℝ}
    (ha₁ : 0 < a₁) (hβ₁ : 0 < β₁) (hs₁ : 0 < s₁) (ha₂ : 0 < a₂) (hβ₂ : 0 < β₂) (hs₂ : 0 < s₂)
    (hmean : ∫ x, x ∂generalizedGammaMeasure a₁ β₁ s₁ = ∫ x, x ∂generalizedGammaMeasure a₂ β₂ s₂)
    (hab : a₂ * β₂ ≤ a₁ * β₁) (hβ : β₂ < β₁) :
    ConvexOrder (generalizedGammaMeasure a₁ β₁ s₁) (generalizedGammaMeasure a₂ β₂ s₂) := by
  have := isProbabilityMeasure_generalizedGammaMeasure ha₁ hβ₁.ne' hs₁
  have := isProbabilityMeasure_generalizedGammaMeasure ha₂ hβ₂.ne' hs₂
  exact (isCallConvexOrder_generalizedGammaMeasure ha₁ hβ₁ hs₁ ha₂ hβ₂ hs₂ hmean hab hβ).convexOrder

end GeneralizedGammaOrder

/-! ### Projection-body power laws and `L^p` monotonicity -/
section ProjectionPowerLaws
/-- The radial projection-body generalized gamma law `GG(q⁻¹, q / (q - 1), 1)` on `(0, ∞)`. -/
noncomputable def projectionRadialLaw (q : ℝ) : Measure ℝ :=
  generalizedGammaMeasure q⁻¹ (q / (q - 1)) 1

/-- Definitional unfolding of `ProbabilityTheory.projectionRadialLaw`. -/
lemma projectionRadialLaw_def (q : ℝ) :
    projectionRadialLaw q = generalizedGammaMeasure q⁻¹ (q / (q - 1)) 1 := by rfl

theorem isProbabilityMeasure_projectionRadialLaw {q : ℝ} (hq : 1 < q) :
    IsProbabilityMeasure (projectionRadialLaw q) :=
  isProbabilityMeasure_generalizedGammaMeasure (inv_pos.mpr (zero_lt_one.trans hq))
    (div_ne_zero (zero_lt_one.trans hq).ne' (sub_pos.mpr hq).ne') zero_lt_one

theorem ae_pos_projectionRadialLaw (q : ℝ) : ∀ᵐ x ∂projectionRadialLaw q, 0 < x :=
  ae_pos_generalizedGammaMeasure q⁻¹ (q / (q - 1)) 1

theorem integrable_rpow_projectionRadialLaw {p q : ℝ} (hp : 0 < p) (hq : 1 < q) :
    Integrable (fun x : ℝ ↦ x ^ p) (projectionRadialLaw q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq; have hq1 : 0 < q - 1 := sub_pos.mpr hq
  rw [projectionRadialLaw_def,
    integrable_rpow_generalizedGammaMeasure_iff (inv_pos.mpr hq0) zero_lt_one]; positivity

theorem integral_rpow_projectionRadialLaw {p q : ℝ} (hp : 0 < p) (hq : 1 < q) :
    ∫ x, x ^ p ∂projectionRadialLaw q = Real.Gamma (q⁻¹ + p * (q - 1) / q) / Real.Gamma q⁻¹ := by
  have hq0 : 0 < q := zero_lt_one.trans hq; have hq1 : 0 < q - 1 := sub_pos.mpr hq
  rw [projectionRadialLaw_def, integral_rpow_generalizedGammaMeasure (inv_pos.mpr hq0)
      (div_ne_zero hq0.ne' hq1.ne') zero_lt_one (by positivity),
    one_rpow, one_mul, div_div_eq_mul_div]

/-- For `q > 1`, the canonical symmetric generalized-Gamma law `ProbabilityTheory.symGenGammaLaw q`
equals the symmetrization of `ProbabilityTheory.projectionRadialLaw q`. -/
theorem symGenGammaLaw_eq_symmetrize {q : ℝ} (hq : 1 < q) :
    symGenGammaLaw q = symmetrizeMeasure (projectionRadialLaw q) := by
  rw [symGenGammaLaw_eq_half_add_map_neg hq, symmetrizeMeasure_def, projectionRadialLaw_def,
    one_div, one_div]

theorem symGenGammaLaw_map_abs {q : ℝ} (hq : 1 < q) :
    (symGenGammaLaw q).map abs = projectionRadialLaw q := by
  rw [symGenGammaLaw_eq_symmetrize hq]
  exact symmetrizeMeasure_map_abs_of_ae_nonneg _
    ((ae_pos_projectionRadialLaw q).mono fun _ hx ↦ hx.le)

theorem integral_rpow_abs_symGenGammaLaw_pos {p q : ℝ} (hp : 0 < p) (hq : 1 < q) :
    0 < ∫ x, |x| ^ p ∂symGenGammaLaw q := by
  have hq0 : 0 < q := zero_lt_one.trans hq; have hq1 : 0 < q - 1 := sub_pos.mpr hq
  rw [integral_rpow_abs_symGenGammaLaw hq (by linarith [one_div_pos.mpr hq1])]
  exact div_pos (Gamma_pos_of_pos (by positivity)) (Gamma_pos_of_pos (by positivity))

/-- The normalized `p`-th power law `T_q = |X_q|^p / E|X_q|^p` of `X_q`. -/
noncomputable def normalizedPowerLaw (p q : ℝ) : Measure ℝ :=
  (symGenGammaLaw q).map (fun x : ℝ ↦ |x| ^ p / ∫ y, |y| ^ p ∂symGenGammaLaw q)

/-- Definitional unfolding of `ProbabilityTheory.normalizedPowerLaw`. -/
lemma normalizedPowerLaw_def (p q : ℝ) :
    normalizedPowerLaw p q =
      (symGenGammaLaw q).map (fun x : ℝ ↦ |x| ^ p / ∫ y, |y| ^ p ∂symGenGammaLaw q) := by rfl

/-- The `L^p`-normalized symmetric projection-body law `Y_q = X_q / (E|X_q|^p) ^ p⁻¹`. -/
noncomputable def normalizedProjectionSymmLaw (p q : ℝ) : Measure ℝ :=
  (symGenGammaLaw q).map (fun x : ℝ ↦ x / (∫ y, |y| ^ p ∂symGenGammaLaw q) ^ p⁻¹)

/-- Definitional unfolding of `ProbabilityTheory.normalizedProjectionSymmLaw`. -/
lemma normalizedProjectionSymmLaw_def (p q : ℝ) : normalizedProjectionSymmLaw p q =
    (symGenGammaLaw q).map (fun x : ℝ ↦ x / (∫ y, |y| ^ p ∂symGenGammaLaw q) ^ p⁻¹) := by rfl

theorem isProbabilityMeasure_normalizedPowerLaw (p : ℝ) {q : ℝ} (hq : 1 < q) :
    IsProbabilityMeasure (normalizedPowerLaw p q) := by
  have := isProbabilityMeasure_symGenGammaLaw hq
  exact ⟨by rw [normalizedPowerLaw_def, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

theorem isProbabilityMeasure_normalizedProjectionSymmLaw (p : ℝ) {q : ℝ} (hq : 1 < q) :
    IsProbabilityMeasure (normalizedProjectionSymmLaw p q) := by
  have := isProbabilityMeasure_symGenGammaLaw hq
  exact ⟨by rw [normalizedProjectionSymmLaw_def, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

@[simp] theorem normalizedProjectionSymmLaw_map_neg (p q : ℝ) :
    (normalizedProjectionSymmLaw p q).map Neg.neg = normalizedProjectionSymmLaw p q := by
  rw [normalizedProjectionSymmLaw_def, Measure.map_map measurable_neg (by fun_prop)]
  conv_rhs => rw [← symGenGammaLaw_map_neg q]
  rw [Measure.map_map (by fun_prop) measurable_neg]; congr 1; ext x; simp [neg_div]

/-- For `p > 0` and `q > 1`, `normalizedPowerLaw p q` is the generalized gamma law
`GG(q⁻¹, q / (p * (q - 1)), (E|X_q|^p)⁻¹)`. -/
theorem normalizedPowerLaw_eq_generalizedGammaMeasure {p q : ℝ} (hp : 0 < p) (hq : 1 < q) :
    normalizedPowerLaw p q =
      generalizedGammaMeasure q⁻¹ (q / (p * (q - 1))) (∫ y, |y| ^ p ∂symGenGammaLaw q)⁻¹ := by
  let m : ℝ := ∫ y, |y| ^ p ∂symGenGammaLaw q
  have hm := integral_rpow_abs_symGenGammaLaw_pos hp hq
  have hq0 : 0 < q := zero_lt_one.trans hq; have hq1 : 0 < q - 1 := sub_pos.mpr hq
  calc normalizedPowerLaw p q
      = ((symGenGammaLaw q).map (fun x : ℝ ↦ |x| ^ p)).map (fun t : ℝ ↦ m⁻¹ * t) := by
        rw [normalizedPowerLaw_def, Measure.map_map (by fun_prop) (by fun_prop)]
        congr 1; ext x; simp [div_eq_inv_mul, m]
    _ = ((projectionRadialLaw q).map (fun x : ℝ ↦ |x| ^ p)).map (fun t : ℝ ↦ m⁻¹ * t) := by
        rw [symGenGammaLaw_eq_symmetrize hq, symmetrizeMeasure_map_abs_rpow]
    _ = generalizedGammaMeasure q⁻¹ (q / (p * (q - 1))) m⁻¹ := by
        rw [projectionRadialLaw_def, generalizedGammaMeasure_map_abs_rpow_pos
          (inv_pos.mpr hq0) (div_ne_zero hq0.ne' hq1.ne') zero_lt_one hp, one_rpow,
          generalizedGammaMeasure_map_const_mul (inv_pos.mpr hm), mul_one, div_div,
          mul_comm (q - 1) p]

@[simp] theorem integral_id_normalizedPowerLaw {p q : ℝ} (hp : 0 < p) (hq : 1 < q) :
    ∫ t, t ∂normalizedPowerLaw p q = 1 := by
  rw [normalizedPowerLaw_def,
    integral_map (φ := fun x : ℝ ↦ |x| ^ p / ∫ y, |y| ^ p ∂symGenGammaLaw q)
      (f := fun t : ℝ ↦ t) (by fun_prop) aestronglyMeasurable_id, integral_div,
    div_self (integral_rpow_abs_symGenGammaLaw_pos hp hq).ne']

theorem normalizedProjectionSymmLaw_map_abs_rpow {p q : ℝ} (hp : 0 < p) (hq : 1 < q) :
    (normalizedProjectionSymmLaw p q).map (fun x : ℝ ↦ |x| ^ p) = normalizedPowerLaw p q := by
  have hm := integral_rpow_abs_symGenGammaLaw_pos hp hq
  rw [normalizedProjectionSymmLaw_def, normalizedPowerLaw_def,
    Measure.map_map (by fun_prop) (by fun_prop)]; congr 1; ext x
  simp only [Function.comp_apply, abs_div, abs_of_pos (rpow_pos_of_pos hm p⁻¹),
    div_rpow (abs_nonneg x) (rpow_pos_of_pos hm p⁻¹).le, rpow_inv_rpow hm.le hp.ne']

theorem integrable_abs_rpow_normalizedProjectionSymmLaw {s p q : ℝ}
    (hs : 0 < s) (hp : 0 < p) (hq : 1 < q) :
    Integrable (fun x : ℝ ↦ |x| ^ s) (normalizedProjectionSymmLaw p q) := by
  have hm := integral_rpow_abs_symGenGammaLaw_pos hp hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hs' : -(1 / (q - 1)) < s := by linarith [one_div_pos.mpr hq1]
  rw [normalizedProjectionSymmLaw_def, integrable_map_measure (by fun_prop) (by fun_prop)]
  refine ((integrable_rpow_abs_symGenGammaLaw hq hs').div_const
    (((∫ y, |y| ^ p ∂symGenGammaLaw q) ^ p⁻¹) ^ s)).congr (ae_of_all _ fun x ↦ ?_)
  simp only [Function.comp_apply, abs_div, abs_of_pos (rpow_pos_of_pos hm p⁻¹),
    div_rpow (abs_nonneg x) (rpow_pos_of_pos hm p⁻¹).le]

theorem integral_abs_rpow_normalizedProjectionSymmLaw {s p q : ℝ}
    (hs : 0 < s) (hp : 0 < p) (hq : 1 < q) :
    ∫ x, |x| ^ s ∂normalizedProjectionSymmLaw p q =
      (Real.Gamma q⁻¹) ^ (s / p - 1) * Real.Gamma (q⁻¹ + s * (q - 1) / q) /
        (Real.Gamma (q⁻¹ + p * (q - 1) / q)) ^ (s / p) := by
  have hm := integral_rpow_abs_symGenGammaLaw_pos hp hq
  have hq0 : 0 < q := zero_lt_one.trans hq; have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hG0 : 0 < Real.Gamma q⁻¹ := Gamma_pos_of_pos (inv_pos.mpr hq0)
  have hGp : 0 < Real.Gamma (q⁻¹ + p * (q - 1) / q) := Gamma_pos_of_pos (by positivity)
  have hs' : -(1 / (q - 1)) < s := by linarith [one_div_pos.mpr hq1]
  have hp' : -(1 / (q - 1)) < p := by linarith [one_div_pos.mpr hq1]
  rw [normalizedProjectionSymmLaw_def, integral_map (by fun_prop) (by fun_prop),
    show (fun x : ℝ ↦ |x / (∫ y, |y| ^ p ∂symGenGammaLaw q) ^ p⁻¹| ^ s) =
      fun x : ℝ ↦ |x| ^ s / (∫ y, |y| ^ p ∂symGenGammaLaw q) ^ (s / p) from by
        ext x; rw [abs_div, abs_of_pos (rpow_pos_of_pos hm p⁻¹),
          div_rpow (abs_nonneg x) (rpow_pos_of_pos hm p⁻¹).le, ← rpow_mul hm.le, inv_mul_eq_div],
    integral_div, integral_rpow_abs_symGenGammaLaw hq hs',
    integral_rpow_abs_symGenGammaLaw hq hp', one_div, div_rpow hGp.le hG0.le]
  rw [show Real.Gamma (q⁻¹ + s * (q - 1) / q) / Real.Gamma q⁻¹ /
        (Real.Gamma (q⁻¹ + p * (q - 1) / q) ^ (s / p) / Real.Gamma q⁻¹ ^ (s / p)) =
      ((Real.Gamma q⁻¹) ^ (s / p) / Real.Gamma q⁻¹) * Real.Gamma (q⁻¹ + s * (q - 1) / q) /
        (Real.Gamma (q⁻¹ + p * (q - 1) / q)) ^ (s / p) by
    field_simp [hG0.ne', (rpow_pos_of_pos hGp _).ne', (rpow_pos_of_pos hG0 _).ne'],
    rpow_sub_one hG0.ne']

@[simp] theorem integral_abs_rpow_normalizedProjectionSymmLaw_self {p q : ℝ}
    (hp : 0 < p) (hq : 1 < q) : ∫ x, |x| ^ p ∂normalizedProjectionSymmLaw p q = 1 := by
  have hq0 : 0 < q := zero_lt_one.trans hq; have hq1 : 0 < q - 1 := sub_pos.mpr hq
  rw [integral_abs_rpow_normalizedProjectionSymmLaw hp hp hq, div_self hp.ne', sub_self,
    rpow_zero, one_mul, rpow_one, div_self (Gamma_pos_of_pos (by positivity)).ne']

/-- **Barthe–Naor convex ordering of normalized projection power laws**: for all `p > 0` and
`1 < q₁ < q₂`, `ConvexOrder (normalizedPowerLaw p q₁) (normalizedPowerLaw p q₂)`. -/
theorem convexOrder_normalizedPowerLaw {p q₁ q₂ : ℝ} (hp : 0 < p) (hq₁ : 1 < q₁) (hq : q₁ < q₂) :
    ConvexOrder (normalizedPowerLaw p q₁) (normalizedPowerLaw p q₂) := by
  have hq₂ : 1 < q₂ := hq₁.trans hq
  have hq₁0 : 0 < q₁ := zero_lt_one.trans hq₁; have hq₂0 : 0 < q₂ := zero_lt_one.trans hq₂
  have hq₁1 : 0 < q₁ - 1 := sub_pos.mpr hq₁; have hq₂1 : 0 < q₂ - 1 := sub_pos.mpr hq₂
  have hm₁ := integral_rpow_abs_symGenGammaLaw_pos hp hq₁
  have hm₂ := integral_rpow_abs_symGenGammaLaw_pos hp hq₂
  have hab : q₂⁻¹ * (q₂ / (p * (q₂ - 1))) ≤ q₁⁻¹ * (q₁ / (p * (q₁ - 1))) := by
    rw [show q₂⁻¹ * (q₂ / (p * (q₂ - 1))) = 1 / (p * (q₂ - 1)) by field_simp [hq₂0.ne'],
      show q₁⁻¹ * (q₁ / (p * (q₁ - 1))) = 1 / (p * (q₁ - 1)) by field_simp [hq₁0.ne']]
    exact one_div_le_one_div_of_le (mul_pos hp hq₁1) (mul_le_mul_of_nonneg_left (by linarith) hp.le)
  have hβ : q₂ / (p * (q₂ - 1)) < q₁ / (p * (q₁ - 1)) := by
    rw [div_lt_div_iff₀ (mul_pos hp hq₂1) (mul_pos hp hq₁1)]; nlinarith
  rw [normalizedPowerLaw_eq_generalizedGammaMeasure hp hq₁,
    normalizedPowerLaw_eq_generalizedGammaMeasure hp hq₂]
  refine convexOrder_generalizedGammaMeasure (inv_pos.mpr hq₁0) (by positivity) (inv_pos.mpr hm₁)
    (inv_pos.mpr hq₂0) (by positivity) (inv_pos.mpr hm₂) ?_ hab hβ
  rw [← normalizedPowerLaw_eq_generalizedGammaMeasure hp hq₁,
    ← normalizedPowerLaw_eq_generalizedGammaMeasure hp hq₂,
    integral_id_normalizedPowerLaw hp hq₁, integral_id_normalizedPowerLaw hp hq₂]

/-- **Monotonicity of normalized `L^p` projection moments (`1 ≤ p ≤ 2`)**: for `1 ≤ p ≤ 2`,
`1 < q₁ < q₂`, and any finite coefficient vector `a : ι → ℝ`, the normalized `L^p` moment
`∫ |∑ a_i x_i|^p` is nondecreasing from `q₁` to `q₂`. -/
theorem integral_abs_sum_rpow_normalizedProjectionSymmLaw_mono {ι : Type*} [Fintype ι]
    {p q₁ q₂ : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hq₁ : 1 < q₁) (hq : q₁ < q₂) (a : ι → ℝ) :
    ∫ x, |∑ i, a i * x i| ^ p ∂(Measure.pi fun _ : ι ↦ normalizedProjectionSymmLaw p q₁) ≤
      ∫ y, |∑ i, a i * y i| ^ p ∂(Measure.pi fun _ : ι ↦ normalizedProjectionSymmLaw p q₂) := by
  have hp : 0 < p := zero_lt_one.trans_le hp1; have hq₂ : 1 < q₂ := hq₁.trans hq
  have := isProbabilityMeasure_normalizedProjectionSymmLaw p hq₁
  have := isProbabilityMeasure_normalizedProjectionSymmLaw p hq₂
  refine integral_abs_sum_rpow_le_of_convexOrder (fun _ ↦ normalizedProjectionSymmLaw_map_neg p q₁)
    (fun _ ↦ normalizedProjectionSymmLaw_map_neg p q₂) hp1 hp2 (fun _ ↦ ?_) a
  rw [normalizedProjectionSymmLaw_map_abs_rpow hp hq₁,
    normalizedProjectionSymmLaw_map_abs_rpow hp hq₂]
  exact convexOrder_normalizedPowerLaw hp hq₁ hq

/-- **Antitonicity of normalized `L^p` projection moments (`p ≥ 2`)**: for `2 ≤ p`,
`1 < q₁ < q₂`, and any finite coefficient vector `a : ι → ℝ`, the normalized `L^p` moment
`∫ |∑ a_i x_i|^p` is nonincreasing from `q₁` to `q₂`. -/
theorem integral_abs_sum_rpow_normalizedProjectionSymmLaw_anti {ι : Type*} [Fintype ι]
    {p q₁ q₂ : ℝ} (hp2 : 2 ≤ p) (hq₁ : 1 < q₁) (hq : q₁ < q₂) (a : ι → ℝ) :
    ∫ y, |∑ i, a i * y i| ^ p ∂(Measure.pi fun _ : ι ↦ normalizedProjectionSymmLaw p q₂) ≤
      ∫ x, |∑ i, a i * x i| ^ p ∂(Measure.pi fun _ : ι ↦ normalizedProjectionSymmLaw p q₁) := by
  have hp : 0 < p := by linarith
  have hq₂ : 1 < q₂ := hq₁.trans hq
  have := isProbabilityMeasure_normalizedProjectionSymmLaw p hq₁
  have := isProbabilityMeasure_normalizedProjectionSymmLaw p hq₂
  refine integral_abs_sum_rpow_ge_of_convexOrder (fun _ ↦ normalizedProjectionSymmLaw_map_neg p q₁)
    (fun _ ↦ normalizedProjectionSymmLaw_map_neg p q₂) hp2 (fun _ ↦ ?_) a
  rw [normalizedProjectionSymmLaw_map_abs_rpow hp hq₁,
    normalizedProjectionSymmLaw_map_abs_rpow hp hq₂]
  exact convexOrder_normalizedPowerLaw hp hq₁ hq
end ProjectionPowerLaws

/-! ### Endpoint limits (`q → 1⁺` and `q → ∞`) -/
section EndpointLimits
private lemma abs_sum_rpow_le' {ι : Type*} [Fintype ι] {p : ℝ} (hp : 0 < p) (u : ι → ℝ) :
    |∑ i, u i| ^ p ≤ (Fintype.card ι : ℝ) ^ p * ∑ i, |u i| ^ p := by
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |u i|) hne
    have hsum : |∑ i, u i| ≤ (Fintype.card ι : ℝ) * |u i₀| :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun i _ ↦ hi₀ i (Finset.mem_univ i)).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul])
    calc |∑ i, u i| ^ p
        ≤ ((Fintype.card ι : ℝ) * |u i₀|) ^ p := rpow_le_rpow (abs_nonneg _) hsum hp.le
      _ = (Fintype.card ι : ℝ) ^ p * |u i₀| ^ p := mul_rpow (Nat.cast_nonneg _) (abs_nonneg _)
      _ ≤ (Fintype.card ι : ℝ) ^ p * ∑ i, |u i| ^ p := mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun i _ ↦ rpow_nonneg (abs_nonneg (u i)) p) (Finset.mem_univ i₀))
          (rpow_nonneg (Nat.cast_nonneg _) p)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne, zero_rpow hp.ne']

private lemma rpow_le_one_add {t r : ℝ} (ht : 0 ≤ t) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    t ^ r ≤ 1 + t := by
  rcases le_total t 1 with ht1 | h1t
  · exact (rpow_le_one ht ht1 hr0).trans (by linarith)
  · exact (rpow_le_rpow_of_exponent_le h1t hr1).trans (by rw [rpow_one]; linarith)

private lemma gammaMeasure_eq_withDensity_half {a : ℝ} (ha : 1 / 2 ≤ a) :
    gammaMeasure a 1 = (gammaMeasure (1 / 2) 1).withDensity (fun t : ℝ ↦
      ENNReal.ofReal (Real.Gamma (1 / 2) / Real.Gamma a * t ^ (a - 1 / 2))) := by
  have ha0 : 0 < a := by linarith
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  rw [gammaMeasure_eq_withDensity_ofReal, gammaMeasure_eq_withDensity_ofReal,
    ← withDensity_mul volume (by fun_prop) (by fun_prop)]
  refine withDensity_congr_ae ((volume : Measure ℝ).ae_ne 0 |>.mono fun t ht ↦ ?_)
  simp only [Pi.mul_apply]; rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
  · simp [gammaPDFReal, not_le.mpr ht_neg]
  · rw [← ENNReal.ofReal_mul (gammaPDFReal_nonneg h12 zero_lt_one t)]
    congr 1; simp only [gammaPDFReal_of_nonneg ht_pos.le, one_rpow, one_mul]
    have hpow : t ^ ((1 / 2 : ℝ) - 1) * t ^ (a - 1 / 2) = t ^ (a - 1) := by
      rw [← rpow_add ht_pos]; congr 1; ring
    symm; calc (1 / Real.Gamma (1 / 2) * t ^ ((1 / 2 : ℝ) - 1) * exp (-t)) *
          (Real.Gamma (1 / 2) / Real.Gamma a * t ^ (a - 1 / 2))
        = (1 / Real.Gamma (1 / 2) * (Real.Gamma (1 / 2) / Real.Gamma a)) *
            (t ^ ((1 / 2 : ℝ) - 1) * t ^ (a - 1 / 2)) * exp (-t) := by ring
      _ = 1 / Real.Gamma a * t ^ (a - 1) * exp (-t) := by
          rw [hpow]; field_simp [(Gamma_pos_of_pos h12).ne', (Gamma_pos_of_pos ha0).ne']

private lemma pi_withDensity_fin {n : ℕ} (η : Measure ℝ) [IsProbabilityMeasure η]
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) [IsProbabilityMeasure (η.withDensity g)] :
    Measure.pi (fun _ : Fin n ↦ η.withDensity g) =
      (Measure.pi (fun _ : Fin n ↦ η)).withDensity (fun t ↦ ∏ i : Fin n, g (t i)) := by
  induction n with
  | zero =>
    ext s hs; simp only [Finset.univ_eq_empty, Finset.prod_empty, withDensity_apply _ hs,
      setLIntegral_one]
    by_cases h0 : (Fin.elim0 : Fin 0 → ℝ) ∈ s
    · simp [show s = Set.univ from by ext x; simp [Subsingleton.elim x Fin.elim0, h0], measure_univ]
    · simp [show s = ∅ from by ext x; simp [Subsingleton.elim x Fin.elim0, h0]]
  | succ m ih =>
    have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ η.withDensity g) 0).symm
    have h2 := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ η) 0).symm
    have hg_prod : Measurable (fun t : Fin m → ℝ ↦ ∏ j : Fin m, g (t j)) :=
      Finset.measurable_prod Finset.univ fun j _ ↦ hg.comp (measurable_pi_apply j)
    rw [← h1.map_eq, ih, prod_withDensity hg hg_prod, ← h2.map_eq]; ext s hs
    let e : (ℝ × (Fin m → ℝ)) ≃ᵐ (Fin (m + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    have hfg : Measurable (fun a : Fin (m + 1) → ℝ ↦ ∏ i : Fin (m + 1), g (a i)) :=
      Finset.measurable_prod Finset.univ fun i _ ↦ hg.comp (measurable_pi_apply i)
    rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
      withDensity_apply _ hs, ← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs,
      lintegral_map (hfg.indicator hs) e.measurable]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : e z ∈ s
    · have hpre : z ∈ e ⁻¹' s := hz
      simp only [indicator_of_mem hz, indicator_of_mem hpre]; dsimp only [e]
      rw [Fin.prod_univ_succ]; simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    · have hpre : z ∉ e ⁻¹' s := hz
      simp only [indicator_of_notMem hz, indicator_of_notMem hpre]

private lemma integrable_prod_pi_fin {n : ℕ} {η : Measure ℝ} [IsProbabilityMeasure η]
    (h : Fin n → ℝ → ℝ) (hh : ∀ i, Integrable (h i) η) :
    Integrable (fun t : Fin n → ℝ ↦ ∏ i : Fin n, h i (t i)) (Measure.pi fun _ : Fin n ↦ η) := by
  induction n with
  | zero => simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact integrable_const 1
  | succ m ih =>
    rw [← (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ η) 0).symm.integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm.measurableEmbedding]
    refine ((hh 0).mul_prod (ih (fun j ↦ h j.succ) (fun j ↦ hh j.succ))).congr
      (ae_of_all _ fun z ↦ by simp [Fin.prod_univ_succ, MeasurableEquiv.piFinSuccAbove_symm_apply])

private lemma integral_prod_pi_fin {n : ℕ} {η : Measure ℝ} [IsProbabilityMeasure η]
    (h : Fin n → ℝ → ℝ) :
    ∫ t : Fin n → ℝ, (∏ i : Fin n, h i (t i)) ∂(Measure.pi fun _ : Fin n ↦ η) =
      ∏ i : Fin n, ∫ x, h i x ∂η := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [← (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ η) 0).symm.integral_comp'
        (g := fun t ↦ ∏ i : Fin (m + 1), h i (t i)),
      show (fun z : ℝ × (Fin m → ℝ) ↦
          ∏ i : Fin (m + 1), h i ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm z i)) =
          fun z ↦ h 0 z.1 * ∏ j : Fin m, h j.succ (z.2 j) from by
        ext z; simp [Fin.prod_univ_succ, MeasurableEquiv.piFinSuccAbove_symm_apply],
      integral_prod_mul (f := h 0) (g := fun y : Fin m → ℝ ↦ ∏ j, h j.succ (y j)),
      ih (fun j ↦ h j.succ), Fin.prod_univ_succ]

private lemma normalizedProjectionSymmLaw_eq_map_prod_gamma (p : ℝ) {q : ℝ} (hq : 1 < q) :
    normalizedProjectionSymmLaw p q =
      (rademacherMeasure.prod (gammaMeasure q⁻¹ 1)).map (fun z : ℝ × ℝ ↦
        z.1 * (z.2 ^ ((q - 1) / q) / (∫ y, |y| ^ p ∂symGenGammaLaw q) ^ p⁻¹)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq; have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have := isProbabilityMeasure_projectionRadialLaw hq
  have := isProbabilityMeasure_gammaMeasure (inv_pos.mpr hq0) zero_lt_one
  have h1 : symGenGammaLaw q = (rademacherMeasure.prod (gammaMeasure q⁻¹ 1)).map
      (fun z : ℝ × ℝ ↦ z.1 * z.2 ^ ((q - 1) / q)) := by
    rw [symGenGammaLaw_eq_symmetrize hq, symmetrizeMeasure_eq_map_prod_rademacherMeasure,
      projectionRadialLaw_def,
      generalizedGammaMeasure_of_valid (inv_pos.mpr hq0) (div_ne_zero hq0.ne' hq1.ne') zero_lt_one]
    have hm := Measure.map_prod_map (f := id) (g := fun x : ℝ ↦ 1 * x ^ (q / (q - 1))⁻¹)
      rademacherMeasure (gammaMeasure q⁻¹ 1) measurable_id (by fun_prop)
    rw [Measure.map_id] at hm
    rw [hm, Measure.map_map (by fun_prop : Measurable fun z : ℝ × ℝ ↦ z.1 * z.2) (by fun_prop)]
    congr 1; ext z; simp [inv_div]
  rw [normalizedProjectionSymmLaw_def, h1, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext z; simp [mul_div_assoc]

private lemma tendsto_projectionMoment_nhdsGT_one {p : ℝ} (hp : 0 < p) :
    Tendsto (fun q : ℝ ↦ ∫ y, |y| ^ p ∂symGenGammaLaw q) (𝓝[>] 1) (𝓝 1) := by
  have hG1 : ContinuousAt Real.Gamma 1 :=
    (Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
  have hinv : Tendsto (fun q : ℝ ↦ q⁻¹) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    simpa only [inv_one] using
      (continuousAt_inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hc : ContinuousAt (fun q : ℝ ↦ p * (q - 1) / q) 1 := by fun_prop (disch := norm_num)
  have harg : Tendsto (fun q : ℝ ↦ q⁻¹ + p * (q - 1) / q) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    have h := hinv.add (by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
    rwa [add_zero] at h
  have hquot : Tendsto (fun q : ℝ ↦ Real.Gamma (q⁻¹ + p * (q - 1) / q) / Real.Gamma q⁻¹)
      (𝓝[>] 1) (𝓝 1) := by
    have h := (hG1.tendsto.comp harg).div (hG1.tendsto.comp hinv)
      (by rw [Real.Gamma_one]; exact one_ne_zero)
    rwa [Real.Gamma_one, div_one] at h
  refine hquot.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun q (hq : 1 < q) ↦ ?_)
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hp' : -(1 / (q - 1)) < p := by linarith [one_div_pos.mpr hq1]
  change Real.Gamma (q⁻¹ + p * (q - 1) / q) / Real.Gamma q⁻¹ = ∫ y, |y| ^ p ∂symGenGammaLaw q
  rw [integral_rpow_abs_symGenGammaLaw hq hp', one_div]

private lemma integrable_one_add_rpow_gammaHalf (r : ℝ) (hr : 0 ≤ r) :
    Integrable (fun x : ℝ ↦ (1 + x) ^ r) (gammaMeasure (1 / 2) 1) := by
  have := isProbabilityMeasure_gammaMeasure (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one
  have hxp := (integrable_rpow_gammaMeasure_iff (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one r).mpr
    (by linarith)
  refine (((integrable_const (1 : ℝ)).add hxp).const_mul (2 ^ r)).mono' (by fun_prop)
    ((ae_pos_gammaMeasure (1 / 2) 1).mono fun x hx ↦ ?_)
  rw [Real.norm_of_nonneg (rpow_nonneg (by linarith) r)]
  calc (1 + x) ^ r
      ≤ (2 * max 1 x) ^ r := rpow_le_rpow (by linarith)
          (by linarith [le_max_left 1 x, le_max_right 1 x]) hr
    _ = 2 ^ r * (max 1 x) ^ r := mul_rpow (by norm_num) (le_max_of_le_left zero_le_one)
    _ ≤ 2 ^ r * (1 + x ^ r) := mul_le_mul_of_nonneg_left (by
        rcases le_total 1 x with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h, one_rpow]; linarith [rpow_nonneg hx.le r])
        (rpow_nonneg (by norm_num) r)

private lemma ae_abs_eq_one_pi_rademacher {n : ℕ} :
    ∀ᵐ ε ∂(Measure.pi fun _ : Fin n ↦ rademacherMeasure), ∀ j : Fin n, |ε j| = 1 := by
  have h1 : ∀ᵐ x ∂rademacherMeasure, |x| = 1 := by
    rw [ae_iff, show {x : ℝ | ¬ |x| = 1} = {(-1 : ℝ), 1}ᶜ by
      ext x; simp [abs_eq (zero_le_one' ℝ), or_comm]]
    have hms : MeasurableSet ({(-1 : ℝ), 1}ᶜ : Set ℝ) :=
      (MeasurableSet.insert (MeasurableSet.singleton 1) (-1)).compl
    rw [rademacherMeasure_eq]; simp [Measure.dirac_apply' _ hms]
  exact ae_all_iff.mpr fun j ↦
    (measurePreserving_eval (fun _ : Fin n ↦ rademacherMeasure) j).quasiMeasurePreserving.ae h1

private lemma ae_pos_pi_gamma {n : ℕ} {a : ℝ} (ha : 0 < a) :
    ∀ᵐ t ∂(Measure.pi fun _ : Fin n ↦ gammaMeasure a 1), ∀ j : Fin n, 0 < t j := by
  have := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  exact ae_all_iff.mpr fun j ↦
    (measurePreserving_eval (fun _ : Fin n ↦ gammaMeasure a 1) j).quasiMeasurePreserving.ae
      (ae_pos_gammaMeasure a 1)

private lemma integral_abs_sum_rpow_equiv_fin {ι : Type*} [Fintype ι]
    (η : Measure ℝ) [IsProbabilityMeasure η] (p : ℝ) (a : ι → ℝ) :
    ∫ x, |∑ i, a i * x i| ^ p ∂(Measure.pi fun _ : ι ↦ η) =
      ∫ x, |∑ j : Fin (Fintype.card ι), a ((Fintype.equivFin ι).symm j) * x j| ^ p
        ∂(Measure.pi fun _ : Fin (Fintype.card ι) ↦ η) := by
  let e := Fintype.equivFin ι
  rw [← (measurePreserving_piCongrLeft (fun _ : ι ↦ η) e.symm).integral_comp'
    (g := fun x ↦ |∑ i, a i * x i| ^ p)]
  congr 1; ext x; congr 2; refine (Fintype.sum_equiv e.symm _ _ fun j ↦ ?_).symm
  rw [show (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e.symm) x (e.symm j) = x j from
    Equiv.piCongrLeft_apply_apply (fun _ ↦ ℝ) (e := e.symm) x j]

private lemma measurable_abs_sum_rpow_fin {n : ℕ} (p : ℝ) (b : Fin n → ℝ) :
    Measurable (fun x : Fin n → ℝ ↦ |∑ j : Fin n, b j * x j| ^ p) :=
  (continuous_abs.measurable.comp (Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.mul (measurable_pi_apply j))).pow_const p

/-- **Rademacher endpoint limit (`q → 1⁺`)**: for every `p > 0` and finite coefficient vector
`a : ι → ℝ`, the normalized `L^p` linear-combination moment converges to the i.i.d. Rademacher
`L^p` moment as `q → 1⁺`. -/
theorem tendsto_integral_abs_sum_rpow_nhdsGT_one {ι : Type*} [Fintype ι]
    {p : ℝ} (hp : 0 < p) (a : ι → ℝ) :
    Tendsto (fun q : ℝ ↦
        ∫ x, |∑ i, a i * x i| ^ p ∂(Measure.pi fun _ : ι ↦ normalizedProjectionSymmLaw p q))
      (𝓝[>] 1)
      (𝓝 (∫ ε, |∑ i, a i * ε i| ^ p ∂(Measure.pi fun _ : ι ↦ rademacherMeasure))) := by
  let n : ℕ := Fintype.card ι; let b : Fin n → ℝ := fun j ↦ a ((Fintype.equivFin ι).symm j)
  rw [integral_abs_sum_rpow_equiv_fin rademacherMeasure p a]
  suffices hfin : Tendsto (fun q : ℝ ↦ ∫ x, |∑ j : Fin n, b j * x j| ^ p
      ∂(Measure.pi fun _ : Fin n ↦ normalizedProjectionSymmLaw p q)) (𝓝[>] 1)
      (𝓝 (∫ ε, |∑ j : Fin n, b j * ε j| ^ p ∂(Measure.pi fun _ : Fin n ↦ rademacherMeasure))) by
    refine hfin.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun q (hq : 1 < q) ↦ ?_)
    have := isProbabilityMeasure_normalizedProjectionSymmLaw p hq
    exact (integral_abs_sum_rpow_equiv_fin (normalizedProjectionSymmLaw p q) p a).symm
  let η : Measure ℝ := gammaMeasure (1 / 2) 1
  have : IsProbabilityMeasure η := isProbabilityMeasure_gammaMeasure (by norm_num) zero_lt_one
  let μR : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ rademacherMeasure
  let μG : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ η
  let m : ℝ → ℝ := fun q ↦ ∫ y, |y| ^ p ∂symGenGammaLaw q
  let w : ℝ → ℝ → ℝ := fun q t ↦ Real.Gamma (1 / 2) / Real.Gamma q⁻¹ * t ^ (q⁻¹ - 1 / 2)
  let F : ℝ → (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun q z ↦ (∏ j : Fin n, w q (z.2 j)) *
    |∑ j : Fin n, b j * (z.1 j * (z.2 j ^ ((q - 1) / q) / m q ^ p⁻¹))| ^ p
  have hae_R : ∀ᵐ z : (Fin n → ℝ) × (Fin n → ℝ) ∂(μR.prod μG), ∀ j, |z.1 j| = 1 :=
    Measure.quasiMeasurePreserving_fst.ae ae_abs_eq_one_pi_rademacher
  have hae_G : ∀ᵐ z : (Fin n → ℝ) × (Fin n → ℝ) ∂(μR.prod μG), ∀ j, 0 < z.2 j :=
    Measure.quasiMeasurePreserving_snd.ae (ae_pos_pi_gamma (by norm_num))
  have hrewrite : ∀ q, 1 < q → q ≤ 2 → ∫ x, |∑ j : Fin n, b j * x j| ^ p
      ∂(Measure.pi fun _ : Fin n ↦ normalizedProjectionSymmLaw p q) =
        ∫ z, F q z ∂(μR.prod μG) := fun q hq1 hq2 ↦ by
    have hq0 : 0 < q := zero_lt_one.trans hq1
    have := isProbabilityMeasure_normalizedProjectionSymmLaw p hq1
    have := isProbabilityMeasure_gammaMeasure (inv_pos.mpr hq0) zero_lt_one
    have hmp := (measurePreserving_pi _ _ fun _ : Fin n ↦
        (⟨by fun_prop, (normalizedProjectionSymmLaw_eq_map_prod_gamma p hq1).symm⟩ :
          MeasurePreserving (fun u : ℝ × ℝ ↦ u.1 * (u.2 ^ ((q - 1) / q) / m q ^ p⁻¹))
            (rademacherMeasure.prod (gammaMeasure q⁻¹ 1)) (normalizedProjectionSymmLaw p q))).comp
      (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
        (fun _ ↦ rademacherMeasure) (fun _ ↦ gammaMeasure q⁻¹ 1)).symm
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (measurable_abs_sum_rpow_fin p b).aestronglyMeasurable]
    have hwd1 : gammaMeasure q⁻¹ 1 = η.withDensity (fun t ↦ ENNReal.ofReal (w q t)) :=
      gammaMeasure_eq_withDensity_half (by rw [one_div]; exact inv_anti₀ hq0 hq2)
    have : IsProbabilityMeasure (η.withDensity (fun t ↦ ENNReal.ofReal (w q t))) := by
      rw [← hwd1]; infer_instance
    have hwd_pi : Measure.pi (fun _ : Fin n ↦ gammaMeasure q⁻¹ 1) =
        μG.withDensity (fun t ↦ ∏ j : Fin n, ENNReal.ofReal (w q (t j))) := by
      simp_rw [hwd1]; exact pi_withDensity_fin η (by fun_prop)
    have hprod_g : Measurable (fun t : Fin n → ℝ ↦ ∏ j : Fin n, ENNReal.ofReal (w q (t j))) :=
      Finset.measurable_prod Finset.univ fun j _ ↦
        (by fun_prop : Measurable fun t : ℝ ↦ ENNReal.ofReal (w q t)).comp (measurable_pi_apply j)
    have hprod_z : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
        ∏ j : Fin n, ENNReal.ofReal (w q (z.2 j))) := hprod_g.comp measurable_snd
    rw [hwd_pi, prod_withDensity_right hprod_g,
      integral_withDensity_eq_integral_toReal_smul₀ hprod_z.aemeasurable
        (ae_of_all _ fun z ↦ ENNReal.prod_lt_top fun j _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (hae_G.mono fun z hz ↦ ?_)
    have hw_nn : ∀ j, 0 ≤ w q (z.2 j) := fun j ↦ mul_nonneg (div_nonneg
      (Gamma_pos_of_pos (by norm_num)).le (Gamma_pos_of_pos (inv_pos.mpr hq0)).le)
      (rpow_nonneg (hz j).le _)
    dsimp only; rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ hw_nn j),
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ ↦ hw_nn j), smul_eq_mul]; rfl
  let bound : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun z ↦
    (2 * Real.Gamma (1 / 2)) ^ n * ((n : ℝ) ^ p * 2) * ∑ j : Fin n, |b j| ^ p *
      ∏ i : Fin n, (if i = j then (1 + z.2 i) ^ (p + 1) else 1 + z.2 i)
  have hbound_int : Integrable bound (μR.prod μG) := by
    refine (integrable_finsetSum Finset.univ fun j _ ↦ ?_).const_mul _
    refine ((integrable_prod_pi_fin
      (fun i x ↦ if i = j then (1 + x) ^ (p + 1) else 1 + x) fun i ↦ ?_).comp_snd μR).const_mul _
    by_cases hij : i = j
    · simpa only [hij, ↓reduceIte] using integrable_one_add_rpow_gammaHalf (p + 1) (by linarith)
    · simpa only [hij, ↓reduceIte, rpow_one] using integrable_one_add_rpow_gammaHalf 1 zero_le_one
  have hm_tend := tendsto_projectionMoment_nhdsGT_one hp
  have hG1 : ContinuousAt Real.Gamma 1 :=
    (Real.differentiableAt_Gamma fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]).continuousAt
  have hinv : Tendsto (fun q : ℝ ↦ q⁻¹) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    simpa only [inv_one] using
      (continuousAt_inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hGinv_tend : Tendsto (fun q : ℝ ↦ Real.Gamma q⁻¹) (𝓝[>] 1) (𝓝 1) := by
    have h := hG1.tendsto.comp hinv; rwa [Real.Gamma_one] at h
  have hev_Ioo : ∀ᶠ q : ℝ in 𝓝[>] 1, 1 < q ∧ q ≤ 2 :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)) fun _ hq ↦ ⟨hq.1, hq.2.le⟩
  have hev : ∀ᶠ q : ℝ in 𝓝[>] 1, (1 < q ∧ q ≤ 2) ∧ 1 / 2 ≤ m q ∧ 1 / 2 ≤ Real.Gamma q⁻¹ :=
    hev_Ioo.and ((hm_tend.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
      (hGinv_tend.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))))
  let F_lim : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun z ↦
    (∏ j : Fin n, Real.Gamma (1 / 2) * (z.2 j) ^ (1 / 2 : ℝ)) * |∑ j : Fin n, b j * z.1 j| ^ p
  have hlim_eq : ∫ z, F_lim z ∂(μR.prod μG) = ∫ ε, |∑ j : Fin n, b j * ε j| ^ p ∂μR := by
    rw [integral_congr_ae (ae_of_all _ fun z ↦ mul_comm _ _ :
          F_lim =ᵐ[μR.prod μG] fun z ↦ |∑ j : Fin n, b j * z.1 j| ^ p *
            (∏ j : Fin n, Real.Gamma (1 / 2) * (z.2 j) ^ (1 / 2 : ℝ))),
      integral_prod_mul (f := fun ε : Fin n → ℝ ↦ |∑ j : Fin n, b j * ε j| ^ p)
        (g := fun t : Fin n → ℝ ↦ ∏ j : Fin n, Real.Gamma (1 / 2) * (t j) ^ (1 / 2 : ℝ)),
      integral_prod_pi_fin (fun _ x ↦ Real.Gamma (1 / 2) * x ^ (1 / 2 : ℝ))]
    have h1 : ∫ x : ℝ, Real.Gamma (1 / 2) * x ^ (1 / 2 : ℝ) ∂η = 1 := by
      rw [integral_const_mul,
        integral_rpow_gammaMeasure (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one (by norm_num),
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one, one_rpow, mul_one,
        mul_div_cancel₀ _ (Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne']
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1, one_pow, mul_one]
  rw [← hlim_eq]
  have htend_F : Tendsto (fun q : ℝ ↦ ∫ z, F q z ∂(μR.prod μG)) (𝓝[>] 1)
      (𝓝 (∫ z, F_lim z ∂(μR.prod μG))) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · exact Eventually.of_forall fun q ↦ (by fun_prop : Measurable (F q)).aestronglyMeasurable
    · filter_upwards [hev] with q ⟨⟨hq1, hq2⟩, hmq, hGq⟩
      have hq0 : 0 < q := zero_lt_one.trans hq1
      filter_upwards [hae_R, hae_G] with z hzR hzG
      have hG12_pos : 0 < Real.Gamma (1 / 2) := Gamma_pos_of_pos (by norm_num)
      have hw_nn : ∀ j, 0 ≤ w q (z.2 j) := fun j ↦
        mul_nonneg (div_nonneg hG12_pos.le (by linarith)) (rpow_nonneg (hzG j).le _)
      rw [Real.norm_of_nonneg (mul_nonneg (Finset.prod_nonneg fun j _ ↦ hw_nn j)
        (rpow_nonneg (abs_nonneg _) p))]
      have hprod_le : ∏ j : Fin n, w q (z.2 j) ≤
          (2 * Real.Gamma (1 / 2)) ^ n * ∏ j : Fin n, (1 + z.2 j) := by
        have hle := Finset.prod_le_prod₀ (s := Finset.univ)
          (g := fun j : Fin n ↦ 2 * Real.Gamma (1 / 2) * (1 + z.2 j)) (fun j _ ↦ hw_nn j)
          fun j _ ↦ by
            have hdiv : Real.Gamma (1 / 2) / Real.Gamma q⁻¹ ≤ 2 * Real.Gamma (1 / 2) := by
              rw [div_le_iff₀ (by linarith)]; nlinarith
            have h12 : (1 / 2 : ℝ) ≤ q⁻¹ := by rw [one_div]; exact inv_anti₀ hq0 hq2
            exact mul_le_mul hdiv (rpow_le_one_add (hzG j).le (by linarith)
              (by linarith [inv_lt_one_of_one_lt₀ hq1])) (rpow_nonneg (hzG j).le _) (by positivity)
        simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, mul_pow] using hle
      have hsum_le : |∑ j : Fin n, b j * (z.1 j * (z.2 j ^ ((q - 1) / q) / m q ^ p⁻¹))| ^ p ≤
          (n : ℝ) ^ p * (2 * ∑ j : Fin n, |b j| ^ p * (1 + z.2 j) ^ p) := by
        have hstep1 := abs_sum_rpow_le' hp
          (fun j : Fin n ↦ b j * (z.1 j * (z.2 j ^ ((q - 1) / q) / m q ^ p⁻¹)))
        rw [Fintype.card_fin] at hstep1
        refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (rpow_nonneg (Nat.cast_nonneg n) p))
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
        have hm_pos : 0 < m q := by linarith
        have hterm : |b j * (z.1 j * (z.2 j ^ ((q - 1) / q) / m q ^ p⁻¹))| ^ p =
            |b j| ^ p * ((z.2 j ^ ((q - 1) / q)) ^ p / m q) := by
          rw [abs_mul, abs_mul, hzR j, one_mul, abs_div,
            abs_of_pos (rpow_pos_of_pos (hzG j) _), abs_of_pos (rpow_pos_of_pos hm_pos _),
            mul_rpow (abs_nonneg _)
              (div_nonneg (rpow_nonneg (hzG j).le _) (rpow_nonneg hm_pos.le _)),
            div_rpow (rpow_nonneg (hzG j).le _) (rpow_nonneg hm_pos.le _),
            rpow_inv_rpow hm_pos.le hp.ne']
        have hpow_le : (z.2 j ^ ((q - 1) / q)) ^ p ≤ (1 + z.2 j) ^ p :=
          rpow_le_rpow (rpow_nonneg (hzG j).le _) (rpow_le_one_add (hzG j).le
            (div_nonneg (by linarith) hq0.le) ((div_le_one hq0).mpr (by linarith))) hp.le
        have hdiv_le : (z.2 j ^ ((q - 1) / q)) ^ p / m q ≤ 2 * (1 + z.2 j) ^ p := by
          rw [div_le_iff₀ hm_pos]; nlinarith [rpow_nonneg (by linarith [hzG j] : 0 ≤ 1 + z.2 j) p]
        rw [hterm, show 2 * (|b j| ^ p * (1 + z.2 j) ^ p) = |b j| ^ p * (2 * (1 + z.2 j) ^ p) by
          ring]
        exact mul_le_mul_of_nonneg_left hdiv_le (rpow_nonneg (abs_nonneg _) p)
      have hprod_nn : 0 ≤ ∏ i : Fin n, (1 + z.2 i) :=
        Finset.prod_nonneg fun i _ ↦ by linarith [hzG i]
      calc F q z
          ≤ ((2 * Real.Gamma (1 / 2)) ^ n * ∏ i : Fin n, (1 + z.2 i)) *
              ((n : ℝ) ^ p * (2 * ∑ j : Fin n, |b j| ^ p * (1 + z.2 j) ^ p)) :=
            mul_le_mul hprod_le hsum_le (rpow_nonneg (abs_nonneg _) p) (by positivity)
        _ = (2 * Real.Gamma (1 / 2)) ^ n * ((n : ℝ) ^ p * 2) *
              ∑ j : Fin n, |b j| ^ p * ((1 + z.2 j) ^ p * ∏ i : Fin n, (1 + z.2 i)) := by
            simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = bound z := by
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
            rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ 1 + z.2 i) (Finset.mem_univ j),
              ← Finset.mul_prod_erase Finset.univ
                (fun i ↦ if i = j then (1 + z.2 i) ^ (p + 1) else 1 + z.2 i) (Finset.mem_univ j),
              ite_eq_left rfl, ← mul_assoc, ← rpow_add_one (by linarith [hzG j] : 1 + z.2 j ≠ 0)]
            congr 1
            exact Finset.prod_congr rfl fun i hi ↦ (ite_eq_right (Finset.mem_erase.mp hi).1).symm
    · filter_upwards [hae_G] with z hzG
      have hw_tend : ∀ j : Fin n, Tendsto (fun q : ℝ ↦ w q (z.2 j)) (𝓝[>] 1)
          (𝓝 (Real.Gamma (1 / 2) * (z.2 j) ^ (1 / 2 : ℝ))) := fun j ↦ by
        have hcoef : Tendsto (fun q : ℝ ↦ Real.Gamma (1 / 2) / Real.Gamma q⁻¹) (𝓝[>] 1)
            (𝓝 (Real.Gamma (1 / 2))) := by
          have h := (tendsto_const_nhds (x := Real.Gamma (1 / 2))).div hGinv_tend one_ne_zero
          rwa [div_one] at h
        have hexp : Tendsto (fun q : ℝ ↦ q⁻¹ - (1 / 2 : ℝ)) (𝓝[>] 1) (𝓝 (1 / 2 : ℝ)) := by
          simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
            hinv.sub (tendsto_const_nhds (x := (1 / 2 : ℝ)))
        exact hcoef.mul (tendsto_const_nhds.rpow hexp (Or.inl (hzG j).ne'))
      have hm_pow_tend : Tendsto (fun q : ℝ ↦ m q ^ p⁻¹) (𝓝[>] 1) (𝓝 1) := by
        simpa only [one_rpow] using hm_tend.rpow_const (Or.inl one_ne_zero)
      have hterm_tend : ∀ j : Fin n, Tendsto
          (fun q : ℝ ↦ b j * (z.1 j * (z.2 j ^ ((q - 1) / q) / m q ^ p⁻¹)))
          (𝓝[>] 1) (𝓝 (b j * z.1 j)) := fun j ↦ by
        have hc : ContinuousAt (fun q : ℝ ↦ (q - 1) / q) 1 := by fun_prop (disch := norm_num)
        have hexp : Tendsto (fun q : ℝ ↦ (q - 1) / q) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        have hpow : Tendsto (fun q : ℝ ↦ z.2 j ^ ((q - 1) / q)) (𝓝[>] 1) (𝓝 1) := by
          simpa only [rpow_zero] using tendsto_const_nhds.rpow hexp (Or.inl (hzG j).ne')
        have hdiv : Tendsto (fun q : ℝ ↦ z.2 j ^ ((q - 1) / q) / m q ^ p⁻¹) (𝓝[>] 1) (𝓝 1) := by
          have h := hpow.div hm_pow_tend one_ne_zero; rwa [div_one] at h
        simpa only [mul_one] using (hdiv.const_mul (z.1 j)).const_mul (b j)
      exact (tendsto_finsetProd Finset.univ fun j _ ↦ hw_tend j).mul
        ((tendsto_finsetSum Finset.univ fun j _ ↦ hterm_tend j).abs.rpow_const (Or.inr hp.le))
  exact htend_F.congr' (hev_Ioo.mono fun q hq ↦ (hrewrite q hq.1 hq.2).symm)

private lemma abs_add_rpow_sub_add_le {p : ℝ} (hp : 0 < p) (u v : ℝ) :
    let r : ℝ := min (p / 2) 1; let C : ℝ := max 2 (p * 2 ^ (p - 1) + 1)
    abs (|u + v| ^ p - (|u| ^ p + |v| ^ p)) ≤
      C * (|u| ^ r * |v| ^ (p - r) + |u| ^ (p - r) * |v| ^ r) := by
  intro r C
  have hr_pos : 0 < r := lt_min (half_pos hp) zero_lt_one; have hr_le1 : r ≤ 1 := min_le_right _ _
  have hr_lep : r ≤ p := (min_le_left _ _).trans (by linarith)
  have haux : ∀ x y : ℝ, |x| ≤ |y| →
      abs (|x + y| ^ p - (|x| ^ p + |y| ^ p)) ≤ C * (|x| ^ r * |y| ^ (p - r)) := fun x y hxy ↦ by
    by_cases hy : y = 0
    · subst hy; have hx : x = 0 := abs_eq_zero.mp (le_antisymm (by simpa using hxy) (abs_nonneg x))
      subst hx; simp [zero_rpow hp.ne', zero_rpow hr_pos.ne']
    · have hy_pos : 0 < |y| := abs_pos.mpr hy
      let w : ℝ := x / y; let t : ℝ := |w|; have ht0 : 0 ≤ t := abs_nonneg w
      have ht1 : t ≤ 1 := by simp only [t, w, abs_div]; exact (div_le_one hy_pos).mpr hxy
      have hxt : |x| = |y| * t := by simp only [t, w, abs_div, mul_div_cancel₀ _ hy_pos.ne']
      have hscale_lhs : abs (|x + y| ^ p - (|x| ^ p + |y| ^ p)) =
          |y| ^ p * abs (|1 + w| ^ p - (1 + t ^ p)) := by
        have h1 : |x + y| ^ p = |y| ^ p * |1 + w| ^ p := by
          rw [show x + y = y * (1 + w) by dsimp only [w]; field_simp [hy]; ring,
            abs_mul, mul_rpow hy_pos.le (abs_nonneg _)]
        rw [h1, show |x| ^ p = |y| ^ p * t ^ p by rw [hxt, mul_rpow hy_pos.le ht0],
          show |y| ^ p * |1 + w| ^ p - (|y| ^ p * t ^ p + |y| ^ p) =
            |y| ^ p * (|1 + w| ^ p - (1 + t ^ p)) by ring,
          abs_mul, abs_of_pos (rpow_pos_of_pos hy_pos p)]
      have hscale_rhs : |x| ^ r * |y| ^ (p - r) = |y| ^ p * t ^ r := by
        rw [hxt, mul_rpow hy_pos.le ht0, mul_right_comm, ← rpow_add hy_pos, add_sub_cancel]
      rw [hscale_lhs, hscale_rhs, ← mul_assoc, mul_comm C (|y| ^ p), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (rpow_pos_of_pos hy_pos p).le
      rcases le_or_gt p 1 with hp1 | hp1
      · have hsubadd : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ p ≤ a ^ p + b ^ p := fun a b ha hb ↦ by
          by_cases hab : a + b = 0
          · simp [show a = 0 by linarith, show b = 0 by linarith, zero_rpow hp.ne']
          · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
            have hfrac : ∀ z : ℝ, 0 ≤ z → z ≤ a + b → z / (a + b) ≤ (z / (a + b)) ^ p :=
              fun z hz hle ↦ by
                have h := rpow_le_rpow_of_exponent_ge' (div_nonneg hz hab_pos.le)
                  ((div_le_one hab_pos).mpr hle) hp.le hp1
                rwa [rpow_one] at h
            have hsum : 1 ≤ (a / (a + b)) ^ p + (b / (a + b)) ^ p := by
              have : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab_pos.ne']
              linarith [hfrac a ha (by linarith), hfrac b hb (by linarith)]
            rwa [div_rpow ha hab_pos.le, div_rpow hb hab_pos.le, ← add_div,
              one_le_div (rpow_pos_of_pos hab_pos p)] at hsum
        have hup : |1 + w| ^ p ≤ 1 + t ^ p :=
          (rpow_le_rpow (abs_nonneg _) (by simpa only [abs_one] using abs_add_le 1 w) hp.le).trans
            (by simpa only [one_rpow] using hsubadd 1 t zero_le_one ht0)
        have hlo : 1 - t ^ p ≤ |1 + w| ^ p := by
          have htri : (1 : ℝ) ≤ |1 + w| + t := by
            simpa only [add_neg_cancel_right, abs_one, abs_neg] using abs_add_le (1 + w) (-w)
          have := (rpow_le_rpow zero_le_one htri hp.le).trans (hsubadd |1 + w| t (abs_nonneg _) ht0)
          rw [one_rpow] at this; linarith
        exact (abs_le.mpr ⟨by linarith, by linarith⟩ :
            abs (|1 + w| ^ p - (1 + t ^ p)) ≤ 2 * t ^ p).trans
          (mul_le_mul (le_max_left 2 _) (rpow_le_rpow_of_exponent_ge' ht0 ht1 hr_pos.le hr_lep)
            (rpow_nonneg ht0 p) (by positivity))
      · have hmv : abs (|1 + w| ^ p - 1) ≤ p * 2 ^ (p - 1) * t := by
          let u₁ : ℝ := min 1 |1 + w|; let u₂ : ℝ := max 1 |1 + w|
          have hu₁ : 0 ≤ u₁ := le_min zero_le_one (abs_nonneg _)
          have hu₂ : u₂ ≤ 2 := max_le (by norm_num) ((abs_add_le 1 w).trans (by simp; linarith))
          have hderiv : ∀ s : ℝ, HasDerivAt (fun z : ℝ ↦ z ^ p) (p * s ^ (p - 1)) s := fun s ↦ by
            simpa only [one_mul] using hasDerivAt_rpow_const (p := p) (x := s) (Or.inr hp1.le)
          have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun s _ ↦ (hderiv s).hasDerivWithinAt)
            (fun s hs ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg hp.le (rpow_nonneg (hu₁.trans hs.1) _))]
              exact mul_le_mul_of_nonneg_left
                (rpow_le_rpow (hu₁.trans hs.1) (hs.2.trans hu₂) (sub_nonneg.mpr hp1.le)) hp.le)
            (convex_Icc u₁ u₂) (⟨min_le_left _ _, le_max_left _ _⟩ : (1 : ℝ) ∈ Set.Icc u₁ u₂)
            (⟨min_le_right _ _, le_max_right _ _⟩ : |1 + w| ∈ Set.Icc u₁ u₂)
          simp only [one_rpow, Real.norm_eq_abs] at hnorm
          exact hnorm.trans (mul_le_mul_of_nonneg_left
            (by simpa only [abs_one, add_sub_cancel_left] using
              abs_abs_sub_abs_le_abs_sub (1 + w) 1) (by positivity))
        have htp : t ^ p ≤ t := by
          simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge' ht0 ht1 zero_le_one hp1.le
        have ht_r : t ≤ t ^ r := by
          simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge' ht0 ht1 hr_pos.le hr_le1
        have htri : abs (|1 + w| ^ p - (1 + t ^ p)) ≤ abs (|1 + w| ^ p - 1) + t ^ p := by
          have := abs_sub (|1 + w| ^ p - 1) (t ^ p)
          rw [abs_of_nonneg (rpow_nonneg ht0 p)] at this; simpa only [sub_sub] using this
        have hcomb : abs (|1 + w| ^ p - (1 + t ^ p)) ≤ (p * 2 ^ (p - 1) + 1) * t ^ r :=
          calc abs (|1 + w| ^ p - (1 + t ^ p))
              ≤ (p * 2 ^ (p - 1) + 1) * t := by linarith
            _ ≤ (p * 2 ^ (p - 1) + 1) * t ^ r := mul_le_mul_of_nonneg_left ht_r (by positivity)
        exact hcomb.trans (mul_le_mul_of_nonneg_right (le_max_right 2 _) (rpow_nonneg ht0 r))
  rcases le_total |u| |v| with h | h
  · exact (haux u v h).trans <| mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) (by positivity)
  · rw [add_comm u v, add_comm (|u| ^ p) (|v| ^ p),
      show |u| ^ r * |v| ^ (p - r) + |u| ^ (p - r) * |v| ^ r =
        |v| ^ r * |u| ^ (p - r) + |u| ^ r * |v| ^ (p - r) by ring]
    exact (haux v u h).trans <| mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) (by positivity)

private lemma tendsto_abs_rpow_normalizedProjectionSymmLaw_zero {s p : ℝ}
    (hs : 0 < s) (hsp : s < p) :
    Tendsto (fun q : ℝ ↦ ∫ x, |x| ^ s ∂normalizedProjectionSymmLaw p q) atTop (𝓝 0) := by
  have hp : 0 < p := hs.trans hsp
  have hinv : Tendsto (fun q : ℝ ↦ q⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hGcont : ∀ r : ℝ, 0 < r → ContinuousAt Real.Gamma r := fun r hr ↦
    (Real.differentiableAt_Gamma fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]).continuousAt
  have hGinv_atTop : Tendsto (fun q : ℝ ↦ Real.Gamma q⁻¹) atTop atTop := by
    have hGarg : Tendsto (fun q : ℝ ↦ Real.Gamma (q⁻¹ + 1)) atTop (𝓝 1) := by
      have harg : Tendsto (fun q : ℝ ↦ q⁻¹ + 1) atTop (𝓝 1) := by
        simpa only [zero_add] using hinv.add tendsto_const_nhds
      have h := (hGcont 1 zero_lt_one).tendsto.comp harg; rwa [Real.Gamma_one] at h
    refine (Filter.Tendsto.atTop_mul_pos zero_lt_one tendsto_id hGarg).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
    dsimp only [id]; rw [Real.Gamma_add_one (inv_ne_zero hq.ne')]; field_simp [hq.ne']
  have hbase : Tendsto (fun t : ℝ ↦ t ^ (s / p - 1)) atTop (𝓝 0) := by
    simpa only [neg_neg] using
      tendsto_rpow_neg_atTop (neg_pos.mpr (sub_neg.mpr ((div_lt_one hp).mpr hsp)))
  have harg_tend : ∀ r : ℝ, Tendsto (fun q : ℝ ↦ q⁻¹ + r * (q - 1) / q) atTop (𝓝 r) := fun r ↦ by
    refine (by simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add (hinv.const_mul (1 - r)) :
      Tendsto (fun q : ℝ ↦ r + (1 - r) * q⁻¹) atTop (𝓝 r)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq; field_simp [hq.ne']; ring
  have hden : Tendsto (fun q : ℝ ↦ (Real.Gamma (q⁻¹ + p * (q - 1) / q)) ^ (s / p)) atTop
      (𝓝 ((Real.Gamma p) ^ (s / p))) :=
    ((hGcont p hp).tendsto.comp (harg_tend p)).rpow_const (p := s / p)
      (Or.inl (Gamma_pos_of_pos hp).ne')
  have hquot : Tendsto (fun q : ℝ ↦
      (Real.Gamma q⁻¹) ^ (s / p - 1) * Real.Gamma (q⁻¹ + s * (q - 1) / q) /
        (Real.Gamma (q⁻¹ + p * (q - 1) / q)) ^ (s / p)) atTop (𝓝 0) := by
    have h := ((hbase.comp hGinv_atTop).mul ((hGcont s hs).tendsto.comp (harg_tend s))).div hden
      (rpow_pos_of_pos (Gamma_pos_of_pos hp) (s / p)).ne'
    rwa [zero_mul, zero_div] at h
  exact hquot.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun q hq ↦
    (integral_abs_rpow_normalizedProjectionSymmLaw hs hp hq).symm)

private lemma integrable_abs_sum_rpow_pi_general {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s : ℝ} (hs : 0 < s) (hμs : Integrable (fun x : ℝ ↦ |x| ^ s) μ) (a : Fin n → ℝ) :
    Integrable (fun x : Fin n → ℝ ↦ |∑ i : Fin n, a i * x i| ^ s)
      (Measure.pi fun _ : Fin n ↦ μ) := by
  have hcoord : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ ↦ |a i * x i| ^ s)
      (Measure.pi fun _ : Fin n ↦ μ) := fun i ↦
    ((measurePreserving_eval (fun _ : Fin n ↦ μ) i).integrable_comp_of_integrable
      (hμs.const_mul (|a i| ^ s))).congr (ae_of_all _ fun x ↦ by
        simp only [Function.comp_apply, abs_mul, mul_rpow (abs_nonneg (a i)) (abs_nonneg (x i))])
  refine ((integrable_finsetSum Finset.univ fun i _ ↦ hcoord i).const_mul ((n : ℝ) ^ s)).mono'
    (measurable_abs_sum_rpow_fin s a).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (rpow_nonneg (abs_nonneg _) s)]
  simpa only [Fintype.card_fin] using abs_sum_rpow_le' hs (fun i : Fin n ↦ a i * x i)

private lemma tendsto_abs_sum_rpow_fin_zero {n : ℕ} {s p : ℝ} (hs : 0 < s) (hsp : s < p)
    (a : Fin n → ℝ) :
    Tendsto (fun q : ℝ ↦ ∫ x, |∑ i : Fin n, a i * x i| ^ s
        ∂(Measure.pi fun _ : Fin n ↦ normalizedProjectionSymmLaw p q)) atTop (𝓝 0) := by
  have hp : 0 < p := hs.trans hsp
  have hdom_tend : Tendsto (fun q : ℝ ↦ ((n : ℝ) ^ s * ∑ i : Fin n, |a i| ^ s) *
        ∫ x, |x| ^ s ∂normalizedProjectionSymmLaw p q) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_abs_rpow_normalizedProjectionSymmLaw_zero hs hsp).const_mul
      ((n : ℝ) ^ s * ∑ i : Fin n, |a i| ^ s)
  refine squeeze_zero' (Eventually.of_forall fun q ↦
      integral_nonneg fun x ↦ rpow_nonneg (abs_nonneg _) s) ?_ hdom_tend
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with q hq
  have := isProbabilityMeasure_normalizedProjectionSymmLaw p hq
  let μ := normalizedProjectionSymmLaw p q
  have hμs := integrable_abs_rpow_normalizedProjectionSymmLaw hs hp hq
  have hcoord : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ ↦ |a i * x i| ^ s)
      (Measure.pi fun _ : Fin n ↦ μ) := fun i ↦
    ((measurePreserving_eval (fun _ : Fin n ↦ μ) i).integrable_comp_of_integrable
      (hμs.const_mul (|a i| ^ s))).congr (ae_of_all _ fun x ↦ by
        simp only [Function.comp_apply, abs_mul, mul_rpow (abs_nonneg (a i)) (abs_nonneg (x i))])
  refine (integral_mono (integrable_abs_sum_rpow_pi_general hs hμs a)
    ((integrable_finsetSum Finset.univ fun i _ ↦ hcoord i).const_mul ((n : ℝ) ^ s)) fun x ↦ by
      simpa only [Fintype.card_fin] using
        abs_sum_rpow_le' hs (fun i : Fin n ↦ a i * x i)).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hcoord i]
  have hterm : ∀ i : Fin n, ∫ x, |a i * x i| ^ s ∂(Measure.pi fun _ : Fin n ↦ μ) =
      |a i| ^ s * ∫ y, |y| ^ s ∂μ := fun i ↦ by
    have heval : ∫ y, |a i| ^ s * |y| ^ s ∂μ =
        ∫ x, |a i| ^ s * |x i| ^ s ∂(Measure.pi fun _ : Fin n ↦ μ) := by
      conv_lhs => rw [← (measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq]
      exact integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)
    rw [integral_const_mul] at heval; rw [heval]
    congr 1; ext x; rw [abs_mul, mul_rpow (abs_nonneg _) (abs_nonneg _)]
  simp_rw [hterm, ← Finset.sum_mul, mul_assoc]; rfl

/-- **Coordinate (`ℓ^p`) endpoint limit (`q → ∞`)**: for every `p > 0` and finite coefficient
vector `a : ι → ℝ`, the normalized `L^p` linear-combination moment converges to `∑ i, |a i| ^ p`
as `q → ∞`. -/
theorem tendsto_integral_abs_sum_rpow_atTop {ι : Type*} [Fintype ι]
    {p : ℝ} (hp : 0 < p) (a : ι → ℝ) :
    Tendsto (fun q : ℝ ↦
        ∫ x, |∑ i, a i * x i| ^ p ∂(Measure.pi fun _ : ι ↦ normalizedProjectionSymmLaw p q))
      atTop (𝓝 (∑ i, |a i| ^ p)) := by
  let n : ℕ := Fintype.card ι; let b : Fin n → ℝ := fun j ↦ a ((Fintype.equivFin ι).symm j)
  rw [show ∑ i, |a i| ^ p = ∑ j : Fin n, |b j| ^ p from
    (Fintype.sum_equiv (Fintype.equivFin ι).symm _ _ fun _ ↦ rfl).symm]
  suffices hfin : ∀ (m : ℕ) (c : Fin m → ℝ), Tendsto (fun q : ℝ ↦ ∫ x, |∑ j : Fin m, c j * x j| ^ p
      ∂(Measure.pi fun _ : Fin m ↦ normalizedProjectionSymmLaw p q))
      atTop (𝓝 (∑ j : Fin m, |c j| ^ p)) by
    refine (hfin n b).congr' ((eventually_gt_atTop (1 : ℝ)).mono fun q hq ↦ ?_)
    have := isProbabilityMeasure_normalizedProjectionSymmLaw p hq
    exact (integral_abs_sum_rpow_equiv_fin (normalizedProjectionSymmLaw p q) p a).symm
  intro m; induction m with
  | zero =>
    intro c; simp only [Finset.univ_eq_empty, Finset.sum_empty, abs_zero, zero_rpow hp.ne',
      integral_zero]; exact tendsto_const_nhds
  | succ k ih =>
    intro c
    let c' : Fin k → ℝ := fun j ↦ c j.succ
    let r : ℝ := min (p / 2) 1; let C : ℝ := max 2 (p * 2 ^ (p - 1) + 1)
    have hr_pos : 0 < r := lt_min (half_pos hp) zero_lt_one
    have hr_lt : r < p := (min_le_left _ _).trans_lt (half_lt_self hp)
    have hpr_pos : 0 < p - r := sub_pos.mpr hr_lt; have hpr_lt : p - r < p := sub_lt_self p hr_pos
    have htail := tendsto_const_nhds (x := |c 0| ^ p).add (ih c')
    rw [Fin.sum_univ_succ]
    have hdiff_zero : Tendsto (fun q : ℝ ↦ (∫ x, |∑ j : Fin (k + 1), c j * x j| ^ p
          ∂(Measure.pi fun _ : Fin (k + 1) ↦ normalizedProjectionSymmLaw p q)) -
        (|c 0| ^ p + ∫ y, |∑ j : Fin k, c' j * y j| ^ p
          ∂(Measure.pi fun _ : Fin k ↦ normalizedProjectionSymmLaw p q))) atTop (𝓝 0) := by
      have hcross_tend : Tendsto (fun q : ℝ ↦
          C * ((|c 0| ^ r * ∫ x, |x| ^ r ∂normalizedProjectionSymmLaw p q) *
              (∫ y, |∑ j : Fin k, c' j * y j| ^ (p - r)
                ∂(Measure.pi fun _ : Fin k ↦ normalizedProjectionSymmLaw p q)) +
            (|c 0| ^ (p - r) * ∫ x, |x| ^ (p - r) ∂normalizedProjectionSymmLaw p q) *
              (∫ y, |∑ j : Fin k, c' j * y j| ^ r
                ∂(Measure.pi fun _ : Fin k ↦ normalizedProjectionSymmLaw p q)))) atTop (𝓝 0) := by
        have h1 := ((tendsto_abs_rpow_normalizedProjectionSymmLaw_zero hr_pos hr_lt).const_mul
          (|c 0| ^ r)).mul (tendsto_abs_sum_rpow_fin_zero hpr_pos hpr_lt c')
        have h2 := ((tendsto_abs_rpow_normalizedProjectionSymmLaw_zero hpr_pos hpr_lt).const_mul
          (|c 0| ^ (p - r))).mul (tendsto_abs_sum_rpow_fin_zero hr_pos hr_lt c')
        simpa only [mul_zero, add_zero] using (h1.add h2).const_mul C
      refine squeeze_zero_norm' ?_ hcross_tend
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with q hq
      have := isProbabilityMeasure_normalizedProjectionSymmLaw p hq
      let μ := normalizedProjectionSymmLaw p q
      let μ' : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ μ
      have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ) 0).symm
      rw [← hmp.integral_comp' (g := fun x ↦ |∑ j : Fin (k + 1), c j * x j| ^ p),
        show (fun z : ℝ × (Fin k → ℝ) ↦ |∑ j : Fin (k + 1),
            c j * ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm z) j| ^ p) =
          fun z ↦ |c 0 * z.1 + ∑ j : Fin k, c' j * z.2 j| ^ p from by
            ext z; simp [c', Fin.sum_univ_succ, MeasurableEquiv.piFinSuccAbove_symm_apply]]
      have hμp := integrable_abs_rpow_normalizedProjectionSymmLaw hp hp hq
      have hμr := integrable_abs_rpow_normalizedProjectionSymmLaw hr_pos hp hq
      have hμpr := integrable_abs_rpow_normalizedProjectionSymmLaw hpr_pos hp hq
      have hmul_int : ∀ s : ℝ, Integrable (fun x : ℝ ↦ |x| ^ s) μ →
          Integrable (fun x : ℝ ↦ |c 0 * x| ^ s) μ := fun s hs ↦
        (hs.const_mul (|c 0| ^ s)).congr (ae_of_all _ fun x ↦ by
          dsimp only; rw [abs_mul, mul_rpow (abs_nonneg _) (abs_nonneg _)])
      have hL_int : Integrable (fun z : ℝ × (Fin k → ℝ) ↦
          |c 0 * z.1 + ∑ j : Fin k, c' j * z.2 j| ^ p) (μ.prod μ') :=
        (hmp.integrable_comp_of_integrable
          (integrable_abs_sum_rpow_pi_general hp hμp c)).congr (ae_of_all _ fun z ↦ by
            simp only [Function.comp_apply, c', Fin.sum_univ_succ,
              MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl)
      have hU_int : Integrable (fun z : ℝ × (Fin k → ℝ) ↦ |c 0 * z.1| ^ p) (μ.prod μ') :=
        (hmul_int p hμp).comp_fst μ'
      have hS_int : Integrable (fun z : ℝ × (Fin k → ℝ) ↦ |∑ j : Fin k, c' j * z.2 j| ^ p)
          (μ.prod μ') := (integrable_abs_sum_rpow_pi_general hp hμp c').comp_snd μ
      have hUS_int : Integrable (fun z : ℝ × (Fin k → ℝ) ↦
          |c 0 * z.1| ^ p + |∑ j : Fin k, c' j * z.2 j| ^ p) (μ.prod μ') := hU_int.add hS_int
      have hU_val : ∫ z, |c 0 * z.1| ^ p ∂(μ.prod μ') = |c 0| ^ p := by
        rw [integral_prod _ hU_int]; simp only [integral_const, probReal_univ, one_smul]
        rw [show (fun x : ℝ ↦ |c 0 * x| ^ p) = fun x ↦ |c 0| ^ p * |x| ^ p from by
            ext x; rw [abs_mul, mul_rpow (abs_nonneg _) (abs_nonneg _)],
          integral_const_mul, integral_abs_rpow_normalizedProjectionSymmLaw_self hp hq, mul_one]
      have hS_val : ∫ z, |∑ j : Fin k, c' j * z.2 j| ^ p ∂(μ.prod μ') =
          ∫ y, |∑ j : Fin k, c' j * y j| ^ p ∂μ' := by
        rw [integral_prod _ hS_int]; simp only [integral_const, probReal_univ, one_smul]
      have hRHS_eq : |c 0| ^ p + ∫ y, |∑ j : Fin k, c' j * y j| ^ p ∂μ' =
          ∫ z, (|c 0 * z.1| ^ p + |∑ j : Fin k, c' j * z.2 j| ^ p) ∂(μ.prod μ') := by
        rw [integral_add hU_int hS_int, hU_val, hS_val]
      rw [show (Measure.pi fun _ : Fin k ↦ μ) = μ' from rfl, hRHS_eq, ← integral_sub hL_int hUS_int]
      have hcross1 := (hmul_int r hμr).mul_prod (integrable_abs_sum_rpow_pi_general hpr_pos hμpr c')
      have hcross2 := (hmul_int (p - r) hμpr).mul_prod
        (integrable_abs_sum_rpow_pi_general hr_pos hμr c')
      refine (norm_integral_le_integral_norm _).trans <|
        (integral_mono (hL_int.sub hUS_int).norm ((hcross1.add hcross2).const_mul C) fun z ↦ by
          rw [Real.norm_eq_abs]
          exact abs_add_rpow_sub_add_le hp (c 0 * z.1) (∑ j : Fin k, c' j * z.2 j)).trans_eq ?_
      have hfac : ∀ s : ℝ, ∫ x, |c 0 * x| ^ s ∂μ = |c 0| ^ s * ∫ x, |x| ^ s ∂μ := fun s ↦ by
        rw [← integral_const_mul]; congr 1; ext x
        rw [abs_mul, mul_rpow (abs_nonneg _) (abs_nonneg _)]
      rw [integral_const_mul]; congr 1
      change (∫ z, (|c 0 * z.1| ^ r * |∑ j : Fin k, c' j * z.2 j| ^ (p - r) +
        |c 0 * z.1| ^ (p - r) * |∑ j : Fin k, c' j * z.2 j| ^ r) ∂(μ.prod μ')) = _
      rw [integral_add hcross1 hcross2,
        integral_prod_mul (f := fun x : ℝ ↦ |c 0 * x| ^ r)
          (g := fun y : Fin k → ℝ ↦ |∑ j : Fin k, c' j * y j| ^ (p - r)),
        integral_prod_mul (f := fun x : ℝ ↦ |c 0 * x| ^ (p - r))
          (g := fun y : Fin k → ℝ ↦ |∑ j : Fin k, c' j * y j| ^ r), hfac r, hfac (p - r)]
    simpa only [sub_add_cancel, zero_add] using hdiff_zero.add htail
end EndpointLimits

/-! ### Non-vacuity and sharpness witnesses -/
section Witnesses
private lemma gg_witness_moments :
    ∫ x, x ∂generalizedGammaMeasure 2 1 (1 / 2) =
      ∫ x, x ∂generalizedGammaMeasure 1 (1 / 2) (1 / 2) ∧
    ∫ x, x ^ (2 : ℕ) ∂generalizedGammaMeasure 2 1 (1 / 2) = 3 / 2 ∧
    ∫ x, x ^ (2 : ℕ) ∂generalizedGammaMeasure 1 (1 / 2) (1 / 2) = 6 := by
  have hGn : ∀ n : ℕ, Real.Gamma (n + 1) = n.factorial := Real.Gamma_nat_eq_factorial
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, hGn]; norm_num [Nat.factorial]
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, hGn]; norm_num [Nat.factorial]
  have hG4 : Real.Gamma 4 = 6 := by
    rw [show (4 : ℝ) = (3 : ℕ) + 1 by norm_num, hGn]; norm_num [Nat.factorial]
  have hG5 : Real.Gamma 5 = 24 := by
    rw [show (5 : ℝ) = (4 : ℕ) + 1 by norm_num, hGn]; norm_num [Nat.factorial]
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_id_generalizedGammaMeasure two_pos one_ne_zero (by norm_num) (by norm_num),
      integral_id_generalizedGammaMeasure zero_lt_one (by norm_num) (by norm_num) (by norm_num)]
    norm_num [Real.Gamma_one, hG2, hG3]
  · rw [integral_pow_generalizedGammaMeasure two_pos one_ne_zero (by norm_num) 2 (by norm_num)]
    norm_num [hG2, hG4]
  · rw [integral_pow_generalizedGammaMeasure zero_lt_one (by norm_num) (by norm_num) 2
      (by norm_num)]; norm_num [Real.Gamma_one, hG5]

/-- **Non-vacuity and strictness witness for generalized-gamma convex order**: the equal-mean
generalized gamma laws `GG(2, 1, 1/2)` and `GG(1, 1/2, 1/2)` are distinct and satisfy
`ConvexOrder (GG(2, 1, 1/2)) (GG(1, 1/2, 1/2))`. -/
theorem exists_ne_convexOrder_generalizedGammaMeasure :
    ∃ μ ν : Measure ℝ, μ ≠ ν ∧ ConvexOrder μ ν := by
  obtain ⟨hmean, hsq1, hsq2⟩ := gg_witness_moments
  refine ⟨generalizedGammaMeasure 2 1 (1 / 2), generalizedGammaMeasure 1 (1 / 2) (1 / 2), ?_,
    convexOrder_generalizedGammaMeasure two_pos zero_lt_one (by norm_num) zero_lt_one (by norm_num)
      (by norm_num) hmean (by norm_num) (by norm_num)⟩
  intro heq; rw [heq] at hsq1; linarith

/-- **Non-reversibility witness for generalized-gamma convex order**: the ordering
`ConvexOrder (GG(2, 1, 1/2)) (GG(1, 1/2, 1/2))` does not reverse. -/
theorem not_convexOrder_generalizedGammaMeasure_rev :
    ¬ ConvexOrder (generalizedGammaMeasure 1 (1 / 2) (1 / 2))
        (generalizedGammaMeasure 2 1 (1 / 2)) := by
  intro hrev; obtain ⟨_, hsq1, hsq2⟩ := gg_witness_moments
  linarith [hrev.integral_le (f := fun x : ℝ ↦ x ^ 2) (Even.convexOn_pow (by decide : Even 2))
    (continuous_pow 2)
    ((integrable_pow_generalizedGammaMeasure_iff zero_lt_one (by norm_num) 2).mpr (by norm_num))
    ((integrable_pow_generalizedGammaMeasure_iff two_pos (by norm_num) 2).mpr (by norm_num))]
end Witnesses
end ProbabilityTheory
