module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.HolderSpaces
public import PaperLib.Analysis.Sobolev.WeightedSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import PaperLib.Analysis.Sobolev.IntervalEmbedding
import PaperLib.Analysis.Sobolev.WeightedSpace.KadlecKufnerHardy
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Uniformly Weighted Endpoint-Degenerate Sobolev Spaces on `(-1, 1)`

Constructs endpoint-degenerate weights $w_\delta(\zeta)$ on $(-1, 1)$ ($(1 - \zeta^2)^\delta$ for
$\delta \neq -1$ and $(1 - \zeta^2)^{-1} \log^{-2}(2 / (1 - \zeta^2))$ for $\delta = -1$),
finite measures `uniformMeasure δ`, and Hilbert–Sobolev spaces `WeightedSobolev.UniformH k δ`
($H^k_\delta((-1, 1))$), defined as the closure of $C^\infty([-1, 1])$ in the weak-derivative jet
space `UniformJet k δ`. Establishes monotone inclusions `inclMonotoneL`, Kadlec–Kufner Hardy
weight improvement `weightImproveGenL` / `weightImproveL`, iterated reductions `toUnweightedEvenL`,
`toLogCriticalOddL`, and `toUnweightedHalfL`, and Sobolev–Hölder embeddings `toDomainCkHolderL` and
`toDomainCkHolderOfDiagonalL` into `PaperLib.PDE.DomainCkHolderSpace`.
-/

public section

noncomputable section

namespace WeightedSobolev

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

private abbrev SmoothIcc (f : ℝ → ℝ) : Prop := ContDiffOn ℝ ∞ f (Icc (-1 : ℝ) 1)

/-! ### 1. Uniform endpoint-degenerate weights and measures on `(-1, 1)` -/

section UniformMeasure

/-- Endpoint-degenerate weight `w_δ(ζ)` on `(-1, 1)`: `(1 - ζ²) ^ δ` for `δ ≠ -1`, and the
logarithmic-critical weight `((1 - ζ²) * (log (2 / (1 - ζ²))) ^ 2)⁻¹` for `δ = -1`. -/
def uniformWeight (δ ζ : ℝ) : ℝ :=
  @ite ℝ (δ = -1) (Classical.propDecidable _)
    ((1 - ζ ^ 2) * (Real.log (2 / (1 - ζ ^ 2))) ^ 2)⁻¹ ((1 - ζ ^ 2) ^ δ)

/-- Definitional unfolding of `WeightedSobolev.uniformWeight`. -/
theorem uniformWeight_def (δ ζ : ℝ) :
    uniformWeight δ ζ = @ite ℝ (δ = -1) (Classical.propDecidable _)
      ((1 - ζ ^ 2) * (Real.log (2 / (1 - ζ ^ 2))) ^ 2)⁻¹ ((1 - ζ ^ 2) ^ δ) := by rfl
/-- Logarithmic-critical evaluation of `WeightedSobolev.uniformWeight` at `δ = -1`. -/
@[simp, grind =] theorem uniformWeight_neg_one (ζ : ℝ) :
    uniformWeight (-1) ζ = ((1 - ζ ^ 2) * (Real.log (2 / (1 - ζ ^ 2))) ^ 2)⁻¹ := by
  simp [uniformWeight]
/-- Power-weight formula for `WeightedSobolev.uniformWeight` when `δ ≠ -1`. -/
theorem uniformWeight_of_ne {δ : ℝ} (hδ : δ ≠ -1) (ζ : ℝ) :
    uniformWeight δ ζ = (1 - ζ ^ 2) ^ δ := by simp [uniformWeight, hδ]
/-- The order-`0` uniform weight is identically `1`. -/
@[simp, grind =] theorem uniformWeight_zero (ζ : ℝ) : uniformWeight 0 ζ = 1 := by
  rw [uniformWeight_of_ne (by norm_num), Real.rpow_zero]

private lemma one_sub_sq_pos_of_mem_Ioo {ζ : ℝ} (hζ : ζ ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - ζ ^ 2 := by
  nlinarith [hζ.1, hζ.2]
private lemma log_two_div_pos_of_mem_Ioo {ζ : ℝ} (hζ : ζ ∈ Ioo (-1 : ℝ) 1) :
    0 < Real.log (2 / (1 - ζ ^ 2)) :=
  Real.log_pos ((one_lt_div (one_sub_sq_pos_of_mem_Ioo hζ)).2 (by linarith [sq_nonneg ζ]))

/-- Strict positivity of `WeightedSobolev.uniformWeight δ` on `(-1, 1)`. -/
theorem uniformWeight_pos_of_mem_Ioo (δ : ℝ) {ζ : ℝ} (hζ : ζ ∈ Ioo (-1 : ℝ) 1) :
    0 < uniformWeight δ ζ := by
  have h1z := one_sub_sq_pos_of_mem_Ioo hζ
  rcases eq_or_ne δ (-1) with rfl | hδ
  · rw [uniformWeight_neg_one]; have := log_two_div_pos_of_mem_Ioo hζ; positivity
  · rw [uniformWeight_of_ne hδ]; exact Real.rpow_pos_of_pos h1z δ

/-- Nonnegativity of `WeightedSobolev.uniformWeight δ` on `[-1, 1]`. -/
theorem uniformWeight_nonneg_of_mem_Icc (δ : ℝ) {ζ : ℝ} (hζ : ζ ∈ Icc (-1 : ℝ) 1) :
    0 ≤ uniformWeight δ ζ := by
  have h1z : 0 ≤ 1 - ζ ^ 2 := by nlinarith [hζ.1, hζ.2]
  rcases eq_or_ne δ (-1) with rfl | hδ
  · rw [uniformWeight_neg_one]; exact inv_nonneg.2 (mul_nonneg h1z (sq_nonneg _))
  · rw [uniformWeight_of_ne hδ]; exact Real.rpow_nonneg h1z δ

/-- Continuity of `WeightedSobolev.uniformWeight δ` on `(-1, 1)`. -/
theorem continuousOn_uniformWeight (δ : ℝ) : ContinuousOn (uniformWeight δ) (Ioo (-1 : ℝ) 1) := by
  have h1z : ContinuousOn (fun ζ : ℝ ↦ 1 - ζ ^ 2) (Ioo (-1) 1) :=
    (continuous_const.sub (continuous_id.pow 2)).continuousOn
  rcases eq_or_ne δ (-1) with rfl | hδ
  · exact ((h1z.mul (((continuousOn_const.div h1z fun _ hζ ↦
      (one_sub_sq_pos_of_mem_Ioo hζ).ne').log fun _ hζ ↦
      (div_pos two_pos (one_sub_sq_pos_of_mem_Ioo hζ)).ne').pow 2)).inv₀ fun _ hζ ↦
      mul_ne_zero (one_sub_sq_pos_of_mem_Ioo hζ).ne'
        (pow_ne_zero 2 (log_two_div_pos_of_mem_Ioo hζ).ne')).congr fun _ _ ↦
      uniformWeight_neg_one _
  · exact (h1z.rpow_const fun _ hζ ↦ Or.inl (one_sub_sq_pos_of_mem_Ioo hζ).ne').congr
      fun _ _ ↦ uniformWeight_of_ne hδ _

/-- Global measurability of `WeightedSobolev.uniformWeight δ`. -/
theorem measurable_uniformWeight (δ : ℝ) : Measurable (uniformWeight δ) := by
  have hm : Measurable (fun ζ : ℝ ↦ 1 - ζ ^ 2) := measurable_const.sub (measurable_id.pow_const 2)
  rcases eq_or_ne δ (-1) with rfl | hδ
  · rw [show uniformWeight (-1) = _ from funext uniformWeight_neg_one]
    exact (hm.mul (((measurable_const (a := (2 : ℝ))).div hm).log.pow_const 2)).inv
  · rw [show uniformWeight δ = _ from funext (uniformWeight_of_ne hδ)]; exact hm.pow_const δ

private lemma ae_uniformWeight_pos (δ : ℝ) :
    ∀ᵐ ζ ∂volume.restrict (Ioo (-1 : ℝ) 1), 0 < uniformWeight δ ζ :=
  (ae_restrict_iff' measurableSet_Ioo).2 <|
    Eventually.of_forall fun _ hζ ↦ uniformWeight_pos_of_mem_Ioo δ hζ

/-- The restricted weighted Lebesgue measure `w_δ(ζ) dζ` on `(-1, 1)`. -/
def uniformMeasure (δ : ℝ) : Measure ℝ :=
  (MeasureTheory.weightedLebesgue (uniformWeight δ)).restrict (Ioo (-1 : ℝ) 1)

/-- Definitional unfolding of `WeightedSobolev.uniformMeasure`. -/
theorem uniformMeasure_def (δ : ℝ) :
    uniformMeasure δ =
      (MeasureTheory.weightedLebesgue (uniformWeight δ)).restrict (Ioo (-1 : ℝ) 1) := by rfl
/-- The order-`0` uniform measure equals Lebesgue measure restricted to `(-1, 1)`. -/
@[simp, grind =] theorem uniformMeasure_zero :
    uniformMeasure 0 = volume.restrict (Ioo (-1 : ℝ) 1) := by
  rw [uniformMeasure_def, show uniformWeight 0 = fun _ ↦ (1 : ℝ) from
    funext uniformWeight_zero, weightedLebesgue_const_one]
/-- Mutual absolute continuity of `uniformMeasure δ` and `volume.restrict (Ioo (-1, 1))`. -/
theorem ae_uniformMeasure_iff (δ : ℝ) {P : ℝ → Prop} :
    (∀ᵐ ζ ∂uniformMeasure δ, P ζ) ↔ ∀ᵐ ζ ∂volume.restrict (Ioo (-1 : ℝ) 1), P ζ :=
  MeasureTheory.ae_restrict_weightedLebesgue_iff
    (measurable_uniformWeight δ).aemeasurable (ae_uniformWeight_pos δ)
/-- A.e. equality under `uniformMeasure δ` coincides with a.e. equality on `(-1, 1)`. -/
theorem eventuallyEq_uniformMeasure_iff (δ : ℝ) {f g : ℝ → ℝ} :
    f =ᵐ[uniformMeasure δ] g ↔ f =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] g :=
  ae_uniformMeasure_iff δ
/-- Unweighted Lebesgue measure on `(-1, 1)` is absolutely continuous wrt `uniformMeasure δ`. -/
theorem volume_restrict_absolutelyContinuous_uniformMeasure (δ : ℝ) :
    volume.restrict (Ioo (-1 : ℝ) 1) ≪ uniformMeasure δ :=
  Measure.AbsolutelyContinuous.mk fun _ _ hs ↦ by
    rwa [measure_eq_zero_iff_ae_notMem, ← ae_uniformMeasure_iff δ, ← measure_eq_zero_iff_ae_notMem]
private lemma uniformMeasure_absolutelyContinuous_volume_restrict (δ : ℝ) :
    uniformMeasure δ ≪ volume.restrict (Ioo (-1 : ℝ) 1) :=
  Measure.AbsolutelyContinuous.mk fun _ _ hs ↦ by
    rwa [measure_eq_zero_iff_ae_notMem, ae_uniformMeasure_iff δ, ← measure_eq_zero_iff_ae_notMem]

/-- Integrability of `uniformWeight δ` on `(-1, 1)` for `-1 ≤ δ`. -/
theorem integrableOn_uniformWeight {δ : ℝ} (hδ : -1 ≤ δ) :
    IntegrableOn (uniformWeight δ) (Ioo (-1 : ℝ) 1) volume := by
  rcases eq_or_lt_of_le hδ with rfl | hδgt
  · exact (symmetricHardyLogSq_integrableOn (f := fun _ ↦ 1) (f' := fun _ ↦ 0) continuousOn_const
      (fun _ _ ↦ hasDerivAt_const _ _) (((continuous_const.sub (continuous_id.pow 2)).mul
        continuous_const).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).congr_fun
      (fun _ _ ↦ by simp [uniformWeight_neg_one]) measurableSet_Ioo
  · have hrhs : IntegrableOn (fun ζ : ℝ ↦ (1 - ζ ^ 2) ^ (δ + 1 + 1) * ((1 : ℝ) ^ 2 + (0 : ℝ) ^ 2))
        (Ioo (-1) 1) := (integrableOn_const (C := (1 : ℝ)) (by simp)).mono'
      ((((continuous_const.sub (continuous_id.pow 2)).continuousOn.rpow_const fun _ hζ ↦
        Or.inl (one_sub_sq_pos_of_mem_Ioo hζ).ne').aestronglyMeasurable measurableSet_Ioo).mul
        aestronglyMeasurable_const)
      ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun ζ hζ ↦ by
        have h0 := (one_sub_sq_pos_of_mem_Ioo hζ).le
        have := Real.rpow_le_one h0 (by nlinarith [sq_nonneg ζ]) (by linarith : 0 ≤ δ + 1 + 1)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg h0 _) (by norm_num))]
        nlinarith))
    exact (symmetricHardyPower_integrableOn (by linarith : 0 < δ + 1) continuousOn_const
      (fun _ _ ↦ hasDerivAt_const _ _) hrhs).congr_fun
      (fun _ _ ↦ by simp [uniformWeight_of_ne hδgt.ne']) measurableSet_Ioo

/-- For `-1 ≤ δ`, `uniformMeasure δ` is a finite measure. -/
theorem isFiniteMeasure_uniformMeasure {δ : ℝ} (hδ : -1 ≤ δ) :
    IsFiniteMeasure (uniformMeasure δ) := ⟨by
  rw [uniformMeasure_def, weightedLebesgue_def, restrict_withDensity' (Ioo (-1 : ℝ) 1),
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_congr_ae
      ((ae_uniformWeight_pos δ).mono fun _ hζ ↦ (Real.eNorm_eq_ofReal hζ.le).symm)]
  exact (integrableOn_uniformWeight hδ).hasFiniteIntegral⟩

/-- Bochner integration against `uniformMeasure δ` in any real normed space. -/
theorem integral_uniformMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (δ : ℝ) (f : ℝ → F) :
    ∫ ζ, f ζ ∂uniformMeasure δ = ∫ ζ in Ioo (-1 : ℝ) 1, uniformWeight δ ζ • f ζ := by
  rw [uniformMeasure_def, weightedLebesgue_def, restrict_withDensity' (Ioo (-1 : ℝ) 1),
    integral_withDensity_eq_integral_toReal_smul₀
      (measurable_uniformWeight δ).aemeasurable.ennreal_ofReal.restrict
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae <| (ae_uniformWeight_pos δ).mono fun _ hζ ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal hζ.le]
/-- Scalar Bochner integration against `uniformMeasure δ`. -/
theorem integral_uniformMeasure_real (δ : ℝ) (g : ℝ → ℝ) :
    ∫ ζ, g ζ ∂uniformMeasure δ = ∫ ζ in Ioo (-1 : ℝ) 1, uniformWeight δ ζ * g ζ := by
  simpa only [smul_eq_mul] using integral_uniformMeasure δ g

/-- Local integrability of `(uniformWeight δ)⁻¹` on `(-1, 1)`. -/
theorem locallyIntegrableOn_inv_uniformWeight (δ : ℝ) :
    LocallyIntegrableOn (fun ζ ↦ (uniformWeight δ ζ)⁻¹) (Ioo (-1 : ℝ) 1) volume :=
  ((continuousOn_uniformWeight δ).inv₀
    fun _ hζ ↦ (uniformWeight_pos_of_mem_Ioo δ hζ).ne').locallyIntegrableOn measurableSet_Ioo

/-- A bounded measurable function on `(-1, 1)` belongs to `L²(uniformMeasure δ)` when `-1 ≤ δ`. -/
theorem memLp_uniformMeasure_of_bound {δ : ℝ} (hδ : -1 ≤ δ) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo (-1 : ℝ) 1)))
    {C : ℝ} (hf_bd : ∀ ζ ∈ Ioo (-1 : ℝ) 1, ‖f ζ‖ ≤ C) :
    MemLp f 2 (uniformMeasure δ) := by
  have := isFiniteMeasure_uniformMeasure hδ
  refine MemLp.of_bound ?_ C ((ae_uniformMeasure_iff δ).2
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hf_bd)))
  rw [uniformMeasure_def, weightedLebesgue_def, restrict_withDensity' (Ioo (-1 : ℝ) 1)]
  exact hf_meas.mono_ac (withDensity_absolutelyContinuous _ _)

private lemma rpow_mul_log_sq_le {α t : ℝ} (hα : 0 < α) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t ^ α * (Real.log (2 / t)) ^ 2 ≤ 16 * (2 : ℝ) ^ (α / 2) / α ^ 2 := by
  have hu : (α / 4) * Real.log (2 / t) ≤ (2 / t) ^ (α / 4) := by
    rw [← Real.log_rpow (by positivity)]
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hsq : (Real.log (2 / t)) ^ 2 ≤ (16 / α ^ 2) * (2 / t) ^ (α / 2) :=
    (pow_le_pow_left₀ (Real.log_pos ((one_lt_div ht0).2 (by linarith))).le (by
      calc Real.log (2 / t) = (4 / α) * ((α / 4) * Real.log (2 / t)) := by field_simp
        _ ≤ (4 / α) * (2 / t) ^ (α / 4) := mul_le_mul_of_nonneg_left hu (by positivity)) 2).trans_eq
      (by rw [mul_pow, ← Real.rpow_two ((2 / t) ^ (α / 4)), ← Real.rpow_mul (by positivity),
        show (4 / α) ^ 2 = 16 / α ^ 2 by ring, show α / 4 * 2 = α / 2 by ring])
  have h2 := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg ht0.le α)
  rw [Real.div_rpow (by norm_num) ht0.le, show t ^ α * ((16 / α ^ 2) * ((2 : ℝ) ^ (α / 2) /
    t ^ (α / 2))) = (16 * (2 : ℝ) ^ (α / 2) / α ^ 2) * (t ^ α / t ^ (α / 2)) by ring,
    ← Real.rpow_sub ht0, show α - α / 2 = α / 2 by ring] at h2
  exact h2.trans
    (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one ht0.le ht1 (by positivity)))

/-- Weight comparison on `(-1, 1)`: for `-1 ≤ δ₁ ≤ δ₀`, `w_{δ₀} ≤ C * w_{δ₁}` on `(-1, 1)`. -/
theorem exists_const_uniformWeight_le {δ₁ δ₀ : ℝ} (hδ₁ : -1 ≤ δ₁) (hδ : δ₁ ≤ δ₀) :
    ∃ C > 0, ∀ ζ ∈ Ioo (-1 : ℝ) 1, uniformWeight δ₀ ζ ≤ C * uniformWeight δ₁ ζ := by
  rcases eq_or_lt_of_le hδ with rfl | hδlt
  · exact ⟨1, zero_lt_one, fun _ _ ↦ by rw [one_mul]⟩
  rcases eq_or_lt_of_le hδ₁ with rfl | hδ₁gt
  · have hδpos : 0 < δ₀ + 1 := by linarith
    refine ⟨16 * (2 : ℝ) ^ ((δ₀ + 1) / 2) / (δ₀ + 1) ^ 2, by positivity, fun ζ hζ ↦ ?_⟩
    set t : ℝ := 1 - ζ ^ 2
    have ht0 := one_sub_sq_pos_of_mem_Ioo hζ; have hlog := log_two_div_pos_of_mem_Ioo hζ
    rw [uniformWeight_of_ne hδlt.ne', uniformWeight_neg_one, show (1 - ζ ^ 2) ^ δ₀ =
      (t ^ (δ₀ + 1) * (Real.log (2 / t)) ^ 2) * (t * (Real.log (2 / t)) ^ 2)⁻¹ by
        rw [show δ₀ = (δ₀ + 1) - 1 by ring, Real.rpow_sub ht0, Real.rpow_one]
        have : t ≠ 0 := ht0.ne'; have : Real.log (2 / t) ≠ 0 := hlog.ne'
        field_simp; dsimp [t]; ring_nf]
    exact mul_le_mul_of_nonneg_right
      (rpow_mul_log_sq_le hδpos ht0 (by dsimp [t]; nlinarith [sq_nonneg ζ]))
      (inv_nonneg.2 (mul_pos ht0 (sq_pos_of_ne_zero hlog.ne')).le)
  · exact ⟨1, zero_lt_one, fun ζ hζ ↦ by
      rw [one_mul, uniformWeight_of_ne (by linarith), uniformWeight_of_ne hδ₁gt.ne']
      exact Real.rpow_le_rpow_of_exponent_ge (one_sub_sq_pos_of_mem_Ioo hζ)
        (by nlinarith [sq_nonneg ζ]) hδ⟩

private lemma eLpNorm_uniformMeasure_sq {δ : ℝ} (f : Lp ℝ 2 (uniformMeasure δ)) :
    eLpNorm f 2 (uniformMeasure δ) ^ (2 : ℝ) =
      ∫⁻ ζ in Ioo (-1 : ℝ) 1, ENNReal.ofReal (uniformWeight δ ζ) * ‖f ζ‖ₑ ^ (2 : ℝ) ∂volume := by
  have hμ := congrArg (fun μ ↦ ∫⁻ ζ, ‖f ζ‖ₑ ^ (2 : ℝ) ∂μ) (uniformMeasure_def δ)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable f), ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul,
    show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, ENNReal.rpow_one]
  exact hμ.trans (setLIntegral_weightedLebesgue (measurable_uniformWeight δ).aemeasurable _ _)

private def lpTransferSqPair {μ ν : Measure ℝ} (hνμ : ν ≪ μ) (C : ℝ) (hC : 0 ≤ C)
    (hsq : ∀ f : Lp ℝ 2 μ,
      ∫⁻ ζ, ‖f ζ‖ₑ ^ (2 : ℝ) ∂ν ≤ ENNReal.ofReal C * eLpNorm f 2 μ ^ (2 : ℝ)) :
    { T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 ν // ∀ f : Lp ℝ 2 μ, ⇑(T f) =ᵐ[ν] ⇑f } :=
  have heLp (f : Lp ℝ 2 μ) :
      eLpNorm (f : ℝ → ℝ) 2 ν ≤ ENNReal.ofReal (Real.sqrt C) * eLpNorm f 2 μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      ((Lp.aestronglyMeasurable f).mono_ac hνμ), ENNReal.toReal_ofNat]
    refine (ENNReal.rpow_le_rpow (hsq f) (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), Real.sqrt_eq_rpow, one_div,
      ENNReal.ofReal_rpow_of_nonneg hC (by positivity), ← ENNReal.rpow_mul,
      show (2 : ℝ) * (2 : ℝ)⁻¹ = 1 by norm_num, ENNReal.rpow_one]
  have hmem (f : Lp ℝ 2 μ) : MemLp (f : ℝ → ℝ) 2 ν :=
    (heLp f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top f))
  ⟨LinearMap.mkContinuous
    { toFun f := (hmem f).toLp f
      map_add' f g := Lp.ext <| (hmem _).coeFn_toLp.trans <| (hνμ.ae_eq (Lp.coeFn_add f g)).trans
        (((hmem f).coeFn_toLp.symm.add (hmem g).coeFn_toLp.symm).trans (Lp.coeFn_add _ _).symm)
      map_smul' c f := Lp.ext <| (hmem _).coeFn_toLp.trans <| (hνμ.ae_eq (Lp.coeFn_smul c f)).trans
        (((hmem f).coeFn_toLp.symm.const_smul c).trans (Lp.coeFn_smul c _).symm) }
    (Real.sqrt C) fun f ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_def,
        eLpNorm_congr_ae (hmem f).coeFn_toLp]
      exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f))
        (heLp f)).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]),
    fun f ↦ (hmem f).coeFn_toLp⟩

private def lpInclusionPair {δ₁ δ₀ : ℝ} (hδ₁ : -1 ≤ δ₁) (hδ : δ₁ ≤ δ₀) :
    { T : Lp ℝ 2 (uniformMeasure δ₁) →L[ℝ] Lp ℝ 2 (uniformMeasure δ₀) //
      ∀ f, ⇑(T f) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] ⇑f } :=
  let hC := exists_const_uniformWeight_le hδ₁ hδ
  let p := lpTransferSqPair ((uniformMeasure_absolutelyContinuous_volume_restrict δ₀).trans
    (volume_restrict_absolutelyContinuous_uniformMeasure δ₁)) hC.choose hC.choose_spec.1.le
    fun f ↦ (congrArg (fun μ ↦ ∫⁻ ζ, ‖f ζ‖ₑ ^ (2 : ℝ) ∂μ) (uniformMeasure_def δ₀) |>.trans
      (setLIntegral_weightedLebesgue (measurable_uniformWeight δ₀).aemeasurable _ _)) ▸ by
      rw [eLpNorm_uniformMeasure_sq f, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioo fun ζ hζ ↦ ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul hC.choose_spec.1.le]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hC.choose_spec.2 ζ hζ)) zero_le
  ⟨p.1, fun f ↦ (ae_uniformMeasure_iff δ₀).mp (p.2 f)⟩

private def restrictLpIooPair (δ : ℝ) {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ Ioo (-1 : ℝ) 1) :
    { T : Lp ℝ 2 (uniformMeasure δ) →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) //
      ∀ f, ⇑(T f) =ᵐ[volume.restrict (Ioo a b)] ⇑f } :=
  let hx₀ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le)
    ((continuousOn_uniformWeight δ).mono hsub)
  let c := uniformWeight δ hx₀.choose
  have hc : 0 < c := uniformWeight_pos_of_mem_Ioo δ (hsub hx₀.choose_spec.1)
  lpTransferSqPair ((Measure.absolutelyContinuous_of_le (Measure.restrict_mono
      (Ioo_subset_Icc_self.trans hsub) le_rfl)).trans
      (volume_restrict_absolutelyContinuous_uniformMeasure δ)) c⁻¹ (inv_nonneg.2 hc.le)
    fun f ↦ by
      have hmul : ENNReal.ofReal c * ∫⁻ ζ in Ioo a b, ‖f ζ‖ₑ ^ (2 : ℝ) ∂volume ≤
          eLpNorm f 2 (uniformMeasure δ) ^ (2 : ℝ) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, eLpNorm_uniformMeasure_sq f]
        exact (setLIntegral_mono' measurableSet_Ioo fun _ hζ ↦ mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal (hx₀.choose_spec.2 (Ioo_subset_Icc_self hζ))) zero_le).trans
          (lintegral_mono' (Measure.restrict_mono (Ioo_subset_Icc_self.trans hsub) le_rfl) le_rfl)
      simpa only [← mul_assoc, ENNReal.ofReal_inv_of_pos hc, ENNReal.inv_mul_cancel
        (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top, one_mul] using
        mul_le_mul_right hmul (ENNReal.ofReal c⁻¹)

end UniformMeasure

/-! ### 2. Uniformly weighted Hilbert–Sobolev spaces `UniformH k δ` -/

section UniformSobolevSpace

/-- Ambient $L^2$-jet space of order `k` over the uniform measure `uniformMeasure δ`. -/
abbrev UniformJet (k : ℕ) (δ : ℝ) : Type :=
  PiLp 2 (fun _ : Fin (k + 1) ↦ Lp ℝ 2 (uniformMeasure δ))

/-- Submodule of `UniformJet k δ` cut out by the unweighted weak-derivative chain on `(-1, 1)`. -/
def uniformWeakSubmodule (k : ℕ) (δ : ℝ) : Submodule ℝ (UniformJet k δ) where
  carrier := {J | ∀ j : Fin k,
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ (J j.castSucc) (J j.succ) 1}
  zero_mem' _ :=
    have hz := (eventuallyEq_uniformMeasure_iff δ).mp (Lp.coeFn_zero ℝ 2 (uniformMeasure δ))
    ((hasWeakLineDerivOn_zero (μ := volume) (Ω := ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩)
      (F := ℝ) (v := 1)).congr_ae hz.symm).congr_ae_deriv hz.symm
  add_mem' {J₁ J₂} h₁ h₂ j :=
    have hadd (i : Fin (k + 1)) :=
      (eventuallyEq_uniformMeasure_iff δ).mp (Lp.coeFn_add (J₁ i) (J₂ i))
    (((h₁ j).add (h₂ j)).congr_ae (hadd j.castSucc).symm).congr_ae_deriv (hadd j.succ).symm
  smul_mem' c {J} h j :=
    have hsm (i : Fin (k + 1)) :=
      (eventuallyEq_uniformMeasure_iff δ).mp (Lp.coeFn_smul c (J i))
    (((h j).const_smul c).congr_ae (hsm j.castSucc).symm).congr_ae_deriv (hsm j.succ).symm

/-- Membership characterization for `WeightedSobolev.uniformWeakSubmodule`. -/
theorem mem_uniformWeakSubmodule_iff (k : ℕ) (δ : ℝ) (J : UniformJet k δ) :
    J ∈ uniformWeakSubmodule k δ ↔
      ∀ j : Fin k, TauCeti.HasWeakLineDerivOn volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩
        (J j.castSucc) (J j.succ) 1 := by rfl

private lemma tendsto_setLIntegral_enorm_sub_of_tendsto_uniformLp {δ : ℝ} {V : Opens ℝ}
    (hVc : IsCompact (closure (V : Set ℝ))) (hVΩ : closure (V : Set ℝ) ⊆ Ioo (-1 : ℝ) 1)
    {f_seq : ℕ → Lp ℝ 2 (uniformMeasure δ)} {f : Lp ℝ 2 (uniformMeasure δ)}
    (htend : Tendsto f_seq atTop (𝓝 f)) :
    Tendsto (fun n ↦ ∫⁻ x in (V : Set ℝ), ‖f_seq n x - f x‖ₑ ∂volume) atTop (𝓝 0) := by
  set C : ℝ≥0∞ :=
    (∫⁻ x in closure (V : Set ℝ), ENNReal.ofReal ((uniformWeight δ x)⁻¹) ∂volume) ^ (1 / 2 : ℝ)
  have hC : C < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity)
    ((lintegral_mono fun _ ↦ by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_lt
      ((locallyIntegrableOn_inv_uniformWeight δ).integrableOn_compact_subset
        hVΩ hVc).hasFiniteIntegral).ne
  have hbd (n) : ∫⁻ x in (V : Set ℝ), ‖f_seq n x - f x‖ₑ ∂volume ≤
      eLpNorm (f_seq n - f) 2 (uniformMeasure δ) * C :=
    (lintegral_congr_ae <| Filter.Eventually.mono
      (ae_mono (Measure.restrict_mono (subset_closure.trans hVΩ) le_rfl)
        ((ae_uniformMeasure_iff δ).mp (Lp.coeFn_sub (f_seq n) f)))
      fun _ hx ↦ by rw [hx, Pi.sub_apply]).trans_le <| (lintegral_mono'
        (Measure.restrict_mono subset_closure le_rfl) le_rfl).trans
        (setLIntegral_enorm_le_eLpNorm_weightedLebesgue_mul (Ω := ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩)
          (measurable_uniformWeight δ).aemeasurable (ae_uniformWeight_pos δ) hVΩ
          ((Lp.aestronglyMeasurable _).mono_ac
            (volume_restrict_absolutelyContinuous_uniformMeasure δ)))
  have heLp : Tendsto (fun n ↦ eLpNorm (f_seq n - f) 2 (uniformMeasure δ)) atTop (𝓝 0) :=
    (ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_iff_norm_sub_tendsto_zero.mp htend)).congr fun n ↦ by
        rw [Function.comp_apply, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.mul_const heLp (Or.inr hC.ne)) (fun _ ↦ zero_le) hbd

/-- The weak-derivative-chain submodule `uniformWeakSubmodule k δ` is closed in
`UniformJet k δ`. -/
theorem isClosed_uniformWeakSubmodule (k : ℕ) (δ : ℝ) :
    IsClosed (uniformWeakSubmodule k δ : Set (UniformJet k δ)) := by
  refine IsSeqClosed.isClosed fun J_seq J hmem htend ↦ ?_
  rw [SetLike.mem_coe, mem_uniformWeakSubmodule_iff]; intro j
  rw [TauCeti.hasWeakLineDerivOn_iff_forall_isCompact_closure]; intro V hVc hVΩ
  have hVO : (V : Set ℝ) ⊆ Ioo (-1 : ℝ) 1 := subset_closure.trans hVΩ
  have hloc (i : Fin (k + 1)) := (locallyIntegrableOn_of_memLp_weightedLebesgue
    (Ω := ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩) (measurable_uniformWeight δ).aemeasurable
    (ae_uniformWeight_pos δ) (locallyIntegrableOn_inv_uniformWeight δ)
    (Lp.memLp (J i))).mono_set hVO
  have hcont (i : Fin (k + 1)) : Tendsto (fun n ↦ J_seq n i) atTop (𝓝 (J i)) :=
    ((continuous_apply i).comp (PiLp.homeomorph 2 _).continuous).continuousAt.tendsto.comp htend
  exact hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub (hloc j.castSucc) (hloc j.succ)
    (fun n ↦ ((mem_uniformWeakSubmodule_iff k δ (J_seq n)).mp (hmem n) j).mono hVO)
    (tendsto_setLIntegral_enorm_sub_of_tendsto_uniformLp hVc hVΩ (hcont j.castSucc))
    (tendsto_setLIntegral_enorm_sub_of_tendsto_uniformLp hVc hVΩ (hcont j.succ))

private lemma iteratedDerivWithin_eq_iteratedDeriv_Ioo {f : ℝ → ℝ} :
    ∀ n : ℕ, Set.EqOn (iteratedDerivWithin n f (Icc (-1 : ℝ) 1)) (iteratedDeriv n f) (Ioo (-1) 1)
  | 0 => fun _ _ ↦ by simp
  | n + 1 => fun x hx ↦ by
    rw [iteratedDerivWithin_succ, iteratedDeriv_succ, derivWithin_of_mem_nhds
      (Icc_mem_nhds hx.1 hx.2)]
    exact ((iteratedDerivWithin_eq_iteratedDeriv_Ioo n).eventuallyEq_of_mem
      (isOpen_Ioo.mem_nhds hx)).deriv_eq

private lemma deriv_iteratedDerivWithin_eq_Ioo {f : ℝ → ℝ} (n : ℕ) :
    Set.EqOn (_root_.deriv (iteratedDerivWithin n f (Icc (-1 : ℝ) 1)))
      (iteratedDeriv (n + 1) f) (Ioo (-1 : ℝ) 1) := fun _ hζ ↦
  (iteratedDeriv_succ (n := n) (f := f)).symm ▸
    ((iteratedDerivWithin_eq_iteratedDeriv_Ioo n).eventuallyEq_of_mem
      (isOpen_Ioo.mem_nhds hζ)).deriv_eq

private lemma contDiffOn_infty_iteratedDerivWithin_Icc {f : ℝ → ℝ} (hf : SmoothIcc f) :
    ∀ n : ℕ, SmoothIcc (iteratedDerivWithin n f (Icc (-1 : ℝ) 1))
  | 0 => by simpa using hf
  | n + 1 => by
    rw [iteratedDerivWithin_succ]
    exact ((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc (by norm_num))).1
      (contDiffOn_infty_iteratedDerivWithin_Icc hf n)).2

private lemma differentiableAt_iteratedDeriv_Ioo {f : ℝ → ℝ} (hf : SmoothIcc f) (n : ℕ)
    {ζ : ℝ} (hζ : ζ ∈ Ioo (-1 : ℝ) 1) : DifferentiableAt ℝ (iteratedDeriv n f) ζ :=
  (((contDiffOn_infty_iteratedDerivWithin_Icc hf n ζ (Ioo_subset_Icc_self hζ)).contDiffAt
    (Icc_mem_nhds hζ.1 hζ.2)).differentiableAt (by simp)).congr_of_eventuallyEq
    ((iteratedDerivWithin_eq_iteratedDeriv_Ioo n).symm.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hζ))

private lemma continuousOn_iteratedDeriv_Ioo {f : ℝ → ℝ} (hf : SmoothIcc f) (n : ℕ) :
    ContinuousOn (iteratedDeriv n f) (Ioo (-1 : ℝ) 1) :=
  ((contDiffOn_infty_iteratedDerivWithin_Icc hf n).continuousOn.mono Ioo_subset_Icc_self).congr
    fun _ hζ ↦ (iteratedDerivWithin_eq_iteratedDeriv_Ioo n hζ).symm

/-- Submodule of `UniformJet k δ` consisting of jets represented by smooth `C^∞([-1, 1])`
functions. -/
def uniformSmoothSubmodule (k : ℕ) (δ : ℝ) : Submodule ℝ (UniformJet k δ) where
  carrier := {J | ∃ f : ℝ → ℝ, ContDiffOn ℝ ∞ f (Icc (-1 : ℝ) 1) ∧
    ∀ j : Fin (k + 1), ⇑(J j) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] iteratedDeriv j.val f}
  zero_mem' := ⟨0, contDiffOn_const, fun _ ↦
    ((eventuallyEq_uniformMeasure_iff δ).mp (by
      simpa only [PiLp.zero_apply] using Lp.coeFn_zero ℝ 2 (uniformMeasure δ))).trans
      (EventuallyEq.of_eq (by ext; simp))⟩
  add_mem' {J₁ J₂} h1 h2 := by
    obtain ⟨f₁, hf₁, hJ₁⟩ := h1; obtain ⟨f₂, hf₂, hJ₂⟩ := h2
    refine ⟨f₁ + f₂, hf₁.add hf₂, fun j ↦ ((eventuallyEq_uniformMeasure_iff δ).mp
      (by simpa only [PiLp.add_apply] using Lp.coeFn_add (J₁ j) (J₂ j))).trans
      (((hJ₁ j).add (hJ₂ j)).trans ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun _ hζ ↦
        (iteratedDeriv_add ((hf₁.contDiffAt (Icc_mem_nhds hζ.1 hζ.2)).of_le (by simp))
          ((hf₂.contDiffAt (Icc_mem_nhds hζ.1 hζ.2)).of_le (by simp))).symm)))⟩
  smul_mem' c {J} h := by
    obtain ⟨f, hf, hJ⟩ := h
    refine ⟨c • f, hf.const_smul c, fun j ↦ ((eventuallyEq_uniformMeasure_iff δ).mp
      (by simpa only [PiLp.smul_apply] using Lp.coeFn_smul c (J j))).trans
      (((hJ j).const_smul c).trans (.of_eq (by ext; simp [iteratedDeriv_const_smul_field])))⟩

/-- Membership characterization for `WeightedSobolev.uniformSmoothSubmodule`. -/
theorem mem_uniformSmoothSubmodule_iff (k : ℕ) (δ : ℝ) (J : UniformJet k δ) :
    J ∈ uniformSmoothSubmodule k δ ↔ ∃ f : ℝ → ℝ, ContDiffOn ℝ ∞ f (Icc (-1 : ℝ) 1) ∧
      ∀ j : Fin (k + 1), ⇑(J j) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] iteratedDeriv j.val f := by
  rfl

/-- Every smooth jet satisfies the weak-derivative-chain conditions on `(-1, 1)`. -/
theorem uniformSmoothSubmodule_le_uniformWeakSubmodule (k : ℕ) (δ : ℝ) :
    uniformSmoothSubmodule k δ ≤ uniformWeakSubmodule k δ := fun _ ⟨f, hf, hJ⟩ j ↦
  ((TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
    ((continuousOn_iteratedDeriv_Ioo hf j.castSucc.val).locallyIntegrableOn measurableSet_Ioo)
    ((continuousOn_iteratedDeriv_Ioo hf j.succ.val).locallyIntegrableOn measurableSet_Ioo)
    fun ζ hζ ↦ by
      simpa [Fin.val_succ, Fin.val_castSucc, iteratedDeriv_succ] using HasFDerivAt.hasLineDerivAt
        (differentiableAt_iteratedDeriv_Ioo hf j.castSucc.val hζ).hasDerivAt 1).congr_ae
    (hJ j.castSucc).symm).congr_ae_deriv (hJ j.succ).symm

/-- The uniform Hilbert–Sobolev submodule `uniformSubmodule k δ`, defined as the closure in
`UniformJet k δ` of jets arising from `C^∞([-1, 1])` functions. -/
def uniformSubmodule (k : ℕ) (δ : ℝ) : Submodule ℝ (UniformJet k δ) :=
  (uniformSmoothSubmodule k δ).topologicalClosure

/-- Definitional unfolding of `WeightedSobolev.uniformSubmodule`. -/
theorem uniformSubmodule_def (k : ℕ) (δ : ℝ) :
    uniformSubmodule k δ = (uniformSmoothSubmodule k δ).topologicalClosure := by rfl
/-- Every element of `uniformSubmodule k δ` satisfies the weak-derivative-chain condition. -/
theorem uniformSubmodule_le_uniformWeakSubmodule (k : ℕ) (δ : ℝ) :
    uniformSubmodule k δ ≤ uniformWeakSubmodule k δ :=
  (uniformSmoothSubmodule k δ).topologicalClosure_minimal
    (uniformSmoothSubmodule_le_uniformWeakSubmodule k δ) (isClosed_uniformWeakSubmodule k δ)
/-- `uniformSubmodule k δ` is closed in `UniformJet k δ`. -/
theorem isClosed_uniformSubmodule (k : ℕ) (δ : ℝ) :
    IsClosed (uniformSubmodule k δ : Set (UniformJet k δ)) :=
  (uniformSmoothSubmodule k δ).isClosed_topologicalClosure

/-- The uniformly weighted Hilbert–Sobolev space `H^k_δ((-1, 1))`. -/
def UniformH (k : ℕ) (δ : ℝ) : Type := uniformSubmodule k δ

/-- Normed additive commutative group structure on `UniformH k δ`. -/
instance instNormedAddCommGroupUniformH (k : ℕ) (δ : ℝ) : NormedAddCommGroup (UniformH k δ) :=
  inferInstanceAs (NormedAddCommGroup (uniformSubmodule k δ))
/-- Real inner product space structure on `UniformH k δ`. -/
instance instInnerProductSpaceUniformH (k : ℕ) (δ : ℝ) : InnerProductSpace ℝ (UniformH k δ) :=
  inferInstanceAs (InnerProductSpace ℝ (uniformSubmodule k δ))
/-- Completeness of `UniformH k δ`. -/
instance instCompleteSpaceUniformH (k : ℕ) (δ : ℝ) : CompleteSpace (UniformH k δ) :=
  (isClosed_uniformSubmodule k δ).completeSpace_coe

namespace UniformH

/-- Canonical linear isometric embedding of `UniformH k δ` into `UniformJet k δ`. -/
def subtypeₗᵢ {k : ℕ} {δ : ℝ} : UniformH k δ →ₗᵢ[ℝ] UniformJet k δ :=
  (uniformSubmodule k δ).subtypeₗᵢ
/-- Canonical continuous linear inclusion of `UniformH k δ` into `UniformJet k δ`. -/
def subtypeL {k : ℕ} {δ : ℝ} : UniformH k δ →L[ℝ] UniformJet k δ :=
  (uniformSubmodule k δ).subtypeL

private def jetProjL (k : ℕ) (δ : ℝ) (j : Fin (k + 1)) :
    UniformJet k δ →L[ℝ] Lp ℝ 2 (uniformMeasure δ) :=
  (PiLp.projₗ 2 (fun _ : Fin (k + 1) ↦ Lp ℝ 2 (uniformMeasure δ)) j).mkContinuous 1
    fun x ↦ by simpa only [one_mul, PiLp.projₗ_apply] using PiLp.norm_apply_le x j

/-- Continuous linear projection from `UniformH k δ` onto its `j`-th derivative component. -/
def derivL {k : ℕ} {δ : ℝ} (j : Fin (k + 1)) : UniformH k δ →L[ℝ] Lp ℝ 2 (uniformMeasure δ) :=
  (jetProjL k δ j).comp subtypeL
/-- The `j`-th weighted $L^2$ weak-derivative component of `u : UniformH k δ`. -/
def deriv {k : ℕ} {δ : ℝ} (j : Fin (k + 1)) (u : UniformH k δ) : Lp ℝ 2 (uniformMeasure δ) :=
  derivL j u

/-- Evaluation of `WeightedSobolev.UniformH.derivL`. -/
@[simp, grind =] theorem derivL_apply {k : ℕ} {δ : ℝ} (j : Fin (k + 1)) (u : UniformH k δ) :
    derivL j u = deriv j u := by rfl
/-- Zero derivative component of `0 : UniformH k δ`. -/
@[simp, grind =] theorem deriv_zero {k : ℕ} {δ : ℝ} (j : Fin (k + 1)) :
    deriv j (0 : UniformH k δ) = 0 := map_zero (derivL j)
/-- Derivative components commute with addition in `UniformH k δ`. -/
@[simp, grind =] theorem deriv_add {k : ℕ} {δ : ℝ} (j : Fin (k + 1)) (u v : UniformH k δ) :
    deriv j (u + v) = deriv j u + deriv j v := map_add (derivL j) u v
/-- Derivative components commute with negation in `UniformH k δ`. -/
@[simp, grind =] theorem deriv_neg {k : ℕ} {δ : ℝ} (j : Fin (k + 1)) (u : UniformH k δ) :
    deriv j (-u) = -deriv j u := map_neg (derivL j) u
/-- Derivative components commute with subtraction in `UniformH k δ`. -/
@[simp, grind =] theorem deriv_sub {k : ℕ} {δ : ℝ} (j : Fin (k + 1)) (u v : UniformH k δ) :
    deriv j (u - v) = deriv j u - deriv j v := map_sub (derivL j) u v
/-- Derivative components commute with scalar multiplication in `UniformH k δ`. -/
@[simp, grind =] theorem deriv_smul {k : ℕ} {δ : ℝ} (j : Fin (k + 1)) (c : ℝ) (u : UniformH k δ) :
    deriv j (c • u) = c • deriv j u := map_smul (derivL j) c u
/-- Component evaluation of `WeightedSobolev.UniformH.subtypeₗᵢ`. -/
@[simp, grind =] theorem subtypeₗᵢ_apply {k : ℕ} {δ : ℝ} (u : UniformH k δ) (j : Fin (k + 1)) :
    subtypeₗᵢ u j = deriv j u := by rfl

/-- Norm bound `‖deriv j u‖ ≤ ‖u‖`. -/
theorem norm_deriv_le {k : ℕ} {δ : ℝ} (j : Fin (k + 1)) (u : UniformH k δ) : ‖deriv j u‖ ≤ ‖u‖ := by
  simpa only [← subtypeₗᵢ_apply, subtypeₗᵢ.norm_map] using PiLp.norm_apply_le (subtypeₗᵢ u) j

/-- Continuous linear projection from `UniformH k δ` onto its weighted $L^2$ value component. -/
def valueL {k : ℕ} {δ : ℝ} : UniformH k δ →L[ℝ] Lp ℝ 2 (uniformMeasure δ) := derivL 0
/-- The weighted $L^2$ value component `deriv 0 u` of `u : UniformH k δ`. -/
def value {k : ℕ} {δ : ℝ} (u : UniformH k δ) : Lp ℝ 2 (uniformMeasure δ) := valueL u

/-- Identification `value u = deriv 0 u`. -/
theorem value_eq_deriv_zero {k : ℕ} {δ : ℝ} (u : UniformH k δ) : value u = deriv 0 u := by rfl
/-- Evaluation of `WeightedSobolev.UniformH.valueL`. -/
@[simp, grind =] theorem valueL_apply {k : ℕ} {δ : ℝ} (u : UniformH k δ) :
    valueL u = value u := by rfl
/-- Zero value component of `0 : UniformH k δ`. -/
@[simp, grind =] theorem value_zero {k : ℕ} {δ : ℝ} :
    value (0 : UniformH k δ) = 0 := map_zero valueL
/-- Value component commutes with addition in `UniformH k δ`. -/
@[simp, grind =] theorem value_add {k : ℕ} {δ : ℝ} (u v : UniformH k δ) :
    value (u + v) = value u + value v := map_add valueL u v
/-- Value component commutes with negation in `UniformH k δ`. -/
@[simp, grind =] theorem value_neg {k : ℕ} {δ : ℝ} (u : UniformH k δ) :
    value (-u) = -value u := map_neg valueL u
/-- Value component commutes with subtraction in `UniformH k δ`. -/
@[simp, grind =] theorem value_sub {k : ℕ} {δ : ℝ} (u v : UniformH k δ) :
    value (u - v) = value u - value v := map_sub valueL u v
/-- Value component commutes with scalar multiplication in `UniformH k δ`. -/
@[simp, grind =] theorem value_smul {k : ℕ} {δ : ℝ} (c : ℝ) (u : UniformH k δ) :
    value (c • u) = c • value u := map_smul valueL c u

/-- Norm bound `‖value u‖ ≤ ‖u‖`. -/
theorem norm_value_le {k : ℕ} {δ : ℝ} (u : UniformH k δ) : ‖value u‖ ≤ ‖u‖ := norm_deriv_le 0 u

/-- Squared `UniformH k δ` Hilbert norm identity. -/
theorem norm_sq_eq {k : ℕ} {δ : ℝ} (u : UniformH k δ) :
    ‖u‖ ^ 2 = ∑ j : Fin (k + 1),
      ∫ ζ in Ioo (-1 : ℝ) 1, uniformWeight δ ζ * (deriv j u ζ) ^ 2 := by
  rw [← subtypeₗᵢ.norm_map, PiLp.norm_sq_eq_of_L2]
  simp_rw [subtypeₗᵢ_apply, ← Lp.integral_norm_sq_eq_norm_sq, integral_uniformMeasure_real]
  exact Finset.sum_congr rfl fun _ _ ↦
    integral_congr_ae (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])

/-- Exact `UniformH k δ` Hilbert inner product formula. -/
theorem inner_eq {k : ℕ} {δ : ℝ} (u v : UniformH k δ) :
    inner ℝ u v = ∑ j : Fin (k + 1),
      ∫ ζ in Ioo (-1 : ℝ) 1, uniformWeight δ ζ * (deriv j u ζ * deriv j v ζ) := by
  rw [← subtypeₗᵢ.inner_map_map u v, PiLp.inner_apply]
  simp_rw [subtypeₗᵢ_apply, L2.inner_def, integral_uniformMeasure_real]
  exact Finset.sum_congr rfl fun _ _ ↦
    integral_congr_ae (ae_of_all _ fun _ ↦ by simp [RCLike.inner_apply, mul_comm])

/-- Adjacent components of `u : UniformH k δ` satisfy the weak-derivative relation on `(-1, 1)`. -/
theorem hasWeakLineDerivOn_deriv {k : ℕ} {δ : ℝ} (u : UniformH k δ) (j : Fin k) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩
      (deriv j.castSucc u) (deriv j.succ u) 1 :=
  uniformSubmodule_le_uniformWeakSubmodule k δ u.2 j

/-- Extensionality for `UniformH k δ` via all derivative components `deriv j`. -/
@[ext] theorem ext {k : ℕ} {δ : ℝ} {u v : UniformH k δ}
    (h : ∀ j : Fin (k + 1), deriv j u = deriv j v) : u = v :=
  Subtype.ext (PiLp.ext fun j ↦ by
    change subtypeₗᵢ u j = subtypeₗᵢ v j; rw [subtypeₗᵢ_apply, subtypeₗᵢ_apply, h j])

/-- Uniqueness in `UniformH k δ`: equality of value components determines all higher weak
derivatives. -/
theorem ext_value {k : ℕ} {δ : ℝ} {u v : UniformH k δ} (h : value u = value v) : u = v :=
  ext fun ⟨j, hj⟩ ↦ by
    induction j with
    | zero => simpa only [show (⟨0, hj⟩ : Fin (k + 1)) = 0 from rfl, ← value_eq_deriv_zero]
    | succ j ih =>
      have hj' : j < k := Nat.lt_of_succ_lt_succ hj
      exact Lp.ext ((ae_uniformMeasure_iff δ).mpr ((hasWeakLineDerivOn_deriv u ⟨j, hj'⟩).ae_eq
        (by simpa only [Fin.castSucc_mk, Fin.succ_mk, ih (Nat.lt_succ_of_lt hj')] using
          hasWeakLineDerivOn_deriv v ⟨j, hj'⟩)))

private lemma memLp_iteratedDeriv_uniform {δ : ℝ} (hδ : -1 ≤ δ) {f : ℝ → ℝ}
    (hf : SmoothIcc f) (n : ℕ) : MemLp (iteratedDeriv n f) 2 (uniformMeasure δ) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (contDiffOn_infty_iteratedDerivWithin_Icc hf n).continuousOn
  exact memLp_uniformMeasure_of_bound hδ
    ((continuousOn_iteratedDeriv_Ioo hf n).aestronglyMeasurable measurableSet_Ioo) (C := C)
    fun ζ hζ ↦ iteratedDerivWithin_eq_iteratedDeriv_Ioo n hζ ▸ hC ζ (Ioo_subset_Icc_self hζ)

/-- Embed any smooth function `f ∈ C^∞([-1, 1])` into `UniformH k δ` when `-1 ≤ δ`. -/
def ofSmooth (k : ℕ) {δ : ℝ} (hδ : -1 ≤ δ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc (-1 : ℝ) 1)) : UniformH k δ :=
  ⟨WithLp.toLp 2 fun j ↦ (memLp_iteratedDeriv_uniform hδ hf j.val).toLp (iteratedDeriv j.val f),
    Submodule.le_topologicalClosure _ ⟨f, hf, fun j ↦
      (ae_uniformMeasure_iff δ).mp (memLp_iteratedDeriv_uniform hδ hf j.val).coeFn_toLp⟩⟩

/-- Derivative components of `ofSmooth k hδ hf` agree a.e. on `(-1, 1)` with `iteratedDeriv`. -/
theorem deriv_ofSmooth_ae (k : ℕ) {δ : ℝ} (hδ : -1 ≤ δ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc (-1 : ℝ) 1)) (j : Fin (k + 1)) :
    ⇑(deriv j (ofSmooth k hδ hf)) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] iteratedDeriv j.val f :=
  (ae_uniformMeasure_iff δ).mp (memLp_iteratedDeriv_uniform hδ hf j.val).coeFn_toLp
/-- Value component of `ofSmooth k hδ hf` agrees a.e. on `(-1, 1)` with `f`. -/
theorem value_ofSmooth_ae (k : ℕ) {δ : ℝ} (hδ : -1 ≤ δ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc (-1 : ℝ) 1)) :
    ⇑(value (ofSmooth k hδ hf)) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] f := by
  simpa only [value_eq_deriv_zero, Fin.val_zero, iteratedDeriv_zero] using
    deriv_ofSmooth_ae k hδ hf 0

private lemma ofSmooth_eq_of_value_ae {k : ℕ} {δ : ℝ} (hδ : -1 ≤ δ) {f : ℝ → ℝ} (hf : SmoothIcc f)
    {u : UniformH k δ} (hu : ⇑(value u) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] f) :
    u = ofSmooth k hδ hf :=
  ext_value (Lp.ext ((ae_uniformMeasure_iff δ).mpr (hu.trans (value_ofSmooth_ae k hδ hf).symm)))

/-- Smooth embedding of `0` is `0`. -/
@[simp] theorem ofSmooth_zero (k : ℕ) {δ : ℝ} (hδ : -1 ≤ δ) :
    ofSmooth k hδ (contDiffOn_const (c := (0 : ℝ))) = 0 :=
  (ofSmooth_eq_of_value_ae hδ (contDiffOn_const (c := (0 : ℝ))) (by
    rw [value_zero]; exact (ae_uniformMeasure_iff δ).mp (Lp.coeFn_zero ℝ 2 _))).symm
/-- Smooth embedding respects addition. -/
theorem ofSmooth_add (k : ℕ) {δ : ℝ} (hδ : -1 ≤ δ) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc (-1 : ℝ) 1)) (hg : ContDiffOn ℝ ∞ g (Icc (-1 : ℝ) 1)) :
    ofSmooth k hδ (hf.add hg) = ofSmooth k hδ hf + ofSmooth k hδ hg := by
  refine (ofSmooth_eq_of_value_ae hδ (hf.add hg) ?_).symm; rw [value_add]
  exact ((eventuallyEq_uniformMeasure_iff δ).mp
    (Lp.coeFn_add (value (ofSmooth k hδ hf)) (value (ofSmooth k hδ hg)))).trans
    ((value_ofSmooth_ae k hδ hf).add (value_ofSmooth_ae k hδ hg))
/-- Smooth embedding respects scalar multiplication. -/
theorem ofSmooth_smul (k : ℕ) {δ : ℝ} (hδ : -1 ≤ δ) (c : ℝ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc (-1 : ℝ) 1)) :
    ofSmooth k hδ (hf.const_smul c) = c • ofSmooth k hδ hf := by
  refine (ofSmooth_eq_of_value_ae hδ (hf.const_smul c) ?_).symm; rw [value_smul]
  exact ((eventuallyEq_uniformMeasure_iff δ).mp
    (Lp.coeFn_smul c (value (ofSmooth k hδ hf)))).trans ((value_ofSmooth_ae k hδ hf).const_smul c)

/-- Squared `UniformH k δ` norm formula for `ofSmooth k hδ hf`. -/
theorem norm_sq_ofSmooth (k : ℕ) {δ : ℝ} (hδ : -1 ≤ δ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc (-1 : ℝ) 1)) :
    ‖ofSmooth k hδ hf‖ ^ 2 = ∑ j : Fin (k + 1),
      ∫ ζ in Ioo (-1 : ℝ) 1, uniformWeight δ ζ * (iteratedDeriv j.val f ζ) ^ 2 := by
  rw [norm_sq_eq]; refine Finset.sum_congr rfl fun j _ ↦ integral_congr_ae ?_
  filter_upwards [deriv_ofSmooth_ae k hδ hf j] with ζ hζ; rw [hζ]

private def smoothSubmodule (k : ℕ) (δ : ℝ) : Submodule ℝ (UniformH k δ) :=
  (uniformSmoothSubmodule k δ).comap subtypeₗᵢ.toLinearMap

private lemma eq_ofSmooth_of_mem_smoothSubmodule {k : ℕ} {δ : ℝ} (hδ : -1 ≤ δ)
    {u : UniformH k δ} (hu : u ∈ smoothSubmodule k δ) :
    ∃ (f : ℝ → ℝ) (hf : SmoothIcc f), u = ofSmooth k hδ hf :=
  let ⟨f, hf, hJ⟩ := hu
  ⟨f, hf, ofSmooth_eq_of_value_ae hδ hf (by
    simpa only [value_eq_deriv_zero, LinearIsometry.coe_toLinearMap, subtypeₗᵢ_apply,
      Fin.val_zero, iteratedDeriv_zero] using hJ 0)⟩

private lemma denseRange_smoothSubmodule (k : ℕ) (δ : ℝ) :
    DenseRange (smoothSubmodule k δ).subtypeL := by
  rw [DenseRange, Submodule.coe_subtypeL, Submodule.coe_subtype, Subtype.range_coe,
    dense_iff_closure_eq, eq_univ_iff_forall]
  intro u; rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨J, hJ, hdist⟩ := Metric.mem_closure_iff.1
    (show subtypeₗᵢ u ∈ closure (uniformSmoothSubmodule k δ : Set _) from u.2) ε hε
  let v : UniformH k δ :=
    ⟨J, (Submodule.le_topologicalClosure _ hJ : J ∈ uniformSubmodule k δ)⟩
  have hdist' : dist (subtypeₗᵢ u) (subtypeₗᵢ v) < ε := hdist
  exact ⟨v, hJ, by rw [← subtypeₗᵢ.isometry.dist_eq]; exact hdist'⟩

/-- The smooth submodule `{u : UniformH k δ | subtypeₗᵢ u ∈ uniformSmoothSubmodule k δ}` is
dense in `UniformH k δ`. -/
theorem dense_uniformSmoothSubmodule (k : ℕ) (δ : ℝ) :
    Dense {u : UniformH k δ | subtypeₗᵢ u ∈ uniformSmoothSubmodule k δ} := by
  refine (denseRange_smoothSubmodule k δ).mono ?_
  rintro _ ⟨y, rfl⟩; exact y.2

/-- Smooth `C^∞([-1, 1])` elements form a dense subset of `UniformH k δ` when `-1 ≤ δ`. -/
theorem dense_range_ofSmooth (k : ℕ) {δ : ℝ} (hδ : -1 ≤ δ) :
    Dense (Set.range fun p : {f : ℝ → ℝ // ContDiffOn ℝ ∞ f (Icc (-1 : ℝ) 1)} ↦
      ofSmooth k hδ p.2) := by
  refine (dense_uniformSmoothSubmodule k δ).mono fun u hu ↦ ?_
  obtain ⟨f, hf, rfl⟩ := eq_ofSmooth_of_mem_smoothSubmodule hδ hu
  exact ⟨⟨f, hf⟩, rfl⟩

private def extendFromSmoothL {k : ℕ} {δ : ℝ} (hδ : -1 ≤ δ) {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (G : ∀ {f : ℝ → ℝ}, SmoothIcc f → B)
    (hG_congr : ∀ {f g} (hf : SmoothIcc f) (hg : SmoothIcc g),
      f =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] g → G hf = G hg)
    (hG_add : ∀ {f g} (hf : SmoothIcc f) (hg : SmoothIcc g), G (hf.add hg) = G hf + G hg)
    (hG_smul : ∀ (c : ℝ) {f} (hf : SmoothIcc f), G (hf.const_smul c) = c • G hf)
    (C : ℝ) (hG_norm : ∀ {f} (hf : SmoothIcc f), ‖G hf‖ ≤ C * ‖ofSmooth k hδ hf‖) :
    { T : UniformH k δ →L[ℝ] B // ∀ {f} (hf : SmoothIcc f), T (ofSmooth k hδ hf) = G hf } :=
  let h (x : smoothSubmodule k δ) := eq_ofSmooth_of_mem_smoothSubmodule hδ x.2
  let hf_ (x : smoothSubmodule k δ) := (h x).choose_spec.choose
  let hux_ (x : smoothSubmodule k δ) := (h x).choose_spec.choose_spec
  have hmap_eq {x : smoothSubmodule k δ} {f} (hf : SmoothIcc f) (hx : x.1 = ofSmooth k hδ hf) :
      G (hf_ x) = G hf :=
    hG_congr _ hf ((value_ofSmooth_ae k hδ _).symm.trans (by
      rw [show value (ofSmooth k hδ (hf_ _)) = value (ofSmooth k hδ hf) by rw [← hux_, hx]]
      exact value_ofSmooth_ae k hδ hf))
  let T₀ : smoothSubmodule k δ →L[ℝ] B := LinearMap.mkContinuous
    { toFun x := G (hf_ x)
      map_add' x y := by
        rw [hmap_eq ((hf_ x).add (hf_ y)) ((congrArg₂ (· + ·) (hux_ x) (hux_ y)).trans
          (ofSmooth_add k hδ _ _).symm), hmap_eq _ (hux_ x), hmap_eq _ (hux_ y), hG_add]
      map_smul' c x := by
        rw [RingHom.id_apply, hmap_eq ((hf_ x).const_smul c) ((congrArg (c • ·) (hux_ x)).trans
          (ofSmooth_smul k hδ c _).symm), hmap_eq _ (hux_ x), hG_smul] }
    C fun x ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hmap_eq _ (hux_ x), show ‖x‖ = ‖ofSmooth k hδ (hf_ x)‖ by rw [← hux_ x]; rfl]
      exact hG_norm _
  ⟨T₀.extend (smoothSubmodule k δ).subtypeL, fun {f} hf ↦ by
    let u : smoothSubmodule k δ := ⟨ofSmooth k hδ hf, ⟨f, hf, deriv_ofSmooth_ae k hδ hf⟩⟩
    rw [show ofSmooth k hδ hf = (smoothSubmodule k δ).subtypeL u from rfl,
      ContinuousLinearMap.extend_eq _ (denseRange_smoothSubmodule k δ)
        (smoothSubmodule k δ).subtypeₗᵢ.isometry.isUniformInducing]
    exact hmap_eq hf rfl⟩

private lemma iUnion_compactIoo_eq :
    (⋃ n : ℕ, Ioo (-(1 - 1 / ((n : ℝ) + 2))) (1 - 1 / ((n : ℝ) + 2))) = Ioo (-1 : ℝ) 1 := by
  refine Subset.antisymm (iUnion_subset fun n ↦ Ioo_subset_Ioo
    (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity])
    (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity])) fun ζ hζ ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (abs_lt.mpr hζ))
  exact mem_iUnion.mpr ⟨n, abs_lt.mp (by
    linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < n + 1)
      (by linarith [n.cast_nonneg (α := ℝ)] : (n : ℝ) + 1 ≤ n + 2)])⟩

private lemma deriv_clm_ae_of_ofSmooth {k₁ k₀ : ℕ} {δ₁ δ₀ : ℝ} (hδ₁ : -1 ≤ δ₁) (hδ₀ : -1 ≤ δ₀)
    (T : UniformH k₁ δ₁ →L[ℝ] UniformH k₀ δ₀) (j : Fin (k₀ + 1)) (j' : Fin (k₁ + 1))
    (hj : j.val = j'.val)
    (hT : ∀ {f} (hf : SmoothIcc f), T (ofSmooth k₁ hδ₁ hf) = ofSmooth k₀ hδ₀ hf)
    (u : UniformH k₁ δ₁) : ⇑(deriv j (T u)) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] ⇑(deriv j' u) := by
  rw [← iUnion_compactIoo_eq, EventuallyEq, ae_restrict_iUnion_iff]; intro n
  set a := -(1 - 1 / ((n : ℝ) + 2)); set b := 1 - 1 / ((n : ℝ) + 2)
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  have hab : a < b := by
    have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 2)
      (by linarith [n.cast_nonneg (α := ℝ)] : (2 : ℝ) ≤ n + 2)
    dsimp [a, b]; linarith
  have hsub : Icc a b ⊆ Ioo (-1 : ℝ) 1 := fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let r₀ := restrictLpIooPair δ₀ hab hsub; let r₁ := restrictLpIooPair δ₁ hab hsub
  let L₁ := r₀.1.comp ((derivL j).comp T); let L₂ := r₁.1.comp (derivL j')
  have hL : L₁ = L₂ := ContinuousLinearMap.coeFn_injective <|
    Continuous.ext_on (dense_uniformSmoothSubmodule k₁ δ₁) L₁.continuous L₂.continuous fun w hw ↦ by
      obtain ⟨f, hf, rfl⟩ := eq_ofSmooth_of_mem_smoothSubmodule hδ₁ hw
      have hL₁ : L₁ (ofSmooth k₁ hδ₁ hf) = r₀.1 (deriv j (ofSmooth k₀ hδ₀ hf)) := by
        simp only [L₁, ContinuousLinearMap.comp_apply, derivL_apply, hT hf]
      refine Lp.ext ((hL₁ ▸ (r₀.2 _).trans (ae_mono (Measure.restrict_mono
        (Ioo_subset_Icc_self.trans hsub) le_rfl) (deriv_ofSmooth_ae k₀ hδ₀ hf j))).trans ?_)
      rw [hj]; exact ((r₁.2 _).trans (ae_mono (Measure.restrict_mono
        (Ioo_subset_Icc_self.trans hsub) le_rfl) (deriv_ofSmooth_ae k₁ hδ₁ hf j'))).symm
  exact (r₀.2 _).symm.trans ((EventuallyEq.of_eq (congrArg
    (fun f : Lp ℝ 2 (volume.restrict (Ioo a b)) ↦ (f : ℝ → ℝ)) (DFunLike.congr_fun hL u))).trans
    (r₁.2 _))

private lemma injective_of_ofSmooth {k₁ k₀ : ℕ} {δ₁ δ₀ : ℝ} (hδ₁ : -1 ≤ δ₁) (hδ₀ : -1 ≤ δ₀)
    (T : UniformH k₁ δ₁ →L[ℝ] UniformH k₀ δ₀)
    (hT : ∀ {f} (hf : SmoothIcc f), T (ofSmooth k₁ hδ₁ hf) = ofSmooth k₀ hδ₀ hf) :
    Function.Injective T := fun u v huv ↦ ext_value (Lp.ext ((ae_uniformMeasure_iff δ₁).mpr (by
  have hu := deriv_clm_ae_of_ofSmooth hδ₁ hδ₀ T 0 0 rfl hT u
  have hv := deriv_clm_ae_of_ofSmooth hδ₁ hδ₀ T 0 0 rfl hT v
  rw [← value_eq_deriv_zero, ← value_eq_deriv_zero] at hu hv
  exact hu.symm.trans (by rw [huv]; exact hv))))

end UniformH

end UniformSobolevSpace

/-! ### 3. Monotone inclusions and Kadlec–Kufner Hardy weight improvement -/

namespace UniformH

section InclusionsAndHardy

private def jetMonotoneL {k₀ k₁ : ℕ} {δ₁ δ₀ : ℝ} (hk : k₀ ≤ k₁) (hδ₁ : -1 ≤ δ₁) (hδ : δ₁ ≤ δ₀) :
    UniformJet k₁ δ₁ →L[ℝ] UniformJet k₀ δ₀ :=
  let inc := (lpInclusionPair hδ₁ hδ).1
  LinearMap.mkContinuous
    { toFun J := WithLp.toLp 2 fun j : Fin (k₀ + 1) ↦ inc (J (j.castLE (Nat.succ_le_succ hk)))
      map_add' _ _ := PiLp.ext fun _ ↦ by simp [map_add]
      map_smul' _ _ := PiLp.ext fun _ ↦ by simp [map_smul] }
    (Real.sqrt ((k₀ : ℝ) + 1) * ‖inc‖) fun J ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      exact (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) ((inc.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le J _) (norm_nonneg _))) 2).trans_eq
        (by simp [mul_pow, mul_assoc])

private lemma jetMonotoneL_maps_uniform {k₀ k₁ : ℕ} {δ₁ δ₀ : ℝ} (hk : k₀ ≤ k₁)
    (hδ₁ : -1 ≤ δ₁) (hδ : δ₁ ≤ δ₀) {J : UniformJet k₁ δ₁} (hJ : J ∈ uniformSubmodule k₁ δ₁) :
    jetMonotoneL hk hδ₁ hδ J ∈ uniformSubmodule k₀ δ₀ :=
  closure_minimal (by
    rintro _ ⟨J', ⟨f, hf, hJf⟩, rfl⟩
    exact Submodule.le_topologicalClosure _ ⟨f, hf, fun j ↦ ((lpInclusionPair hδ₁ hδ).2
      (J' (j.castLE (Nat.succ_le_succ hk)))).trans (hJf _)⟩)
    (isClosed_uniformSubmodule k₀ δ₀)
    (image_closure_subset_closure_image (jetMonotoneL hk hδ₁ hδ).continuous ⟨J, hJ, rfl⟩)

/-- Monotone continuous linear inclusion `UniformH k₁ δ₁ →L[ℝ] UniformH k₀ δ₀` for `k₀ ≤ k₁`,
`-1 ≤ δ₁`, and `δ₁ ≤ δ₀`. -/
def inclMonotoneL {k₀ k₁ : ℕ} {δ₁ δ₀ : ℝ} (hk : k₀ ≤ k₁) (hδ₁ : -1 ≤ δ₁) (hδ : δ₁ ≤ δ₀) :
    UniformH k₁ δ₁ →L[ℝ] UniformH k₀ δ₀ :=
  LinearMap.mkContinuous
    { toFun u := ⟨jetMonotoneL hk hδ₁ hδ u.1, jetMonotoneL_maps_uniform hk hδ₁ hδ u.2⟩
      map_add' u v := Subtype.ext ((jetMonotoneL hk hδ₁ hδ).map_add u.1 v.1)
      map_smul' c u := Subtype.ext ((jetMonotoneL hk hδ₁ hδ).map_smul c u.1) }
    ‖jetMonotoneL (k₀ := k₀) (k₁ := k₁) (δ₁ := δ₁) (δ₀ := δ₀) hk hδ₁ hδ‖
    fun u ↦ (jetMonotoneL hk hδ₁ hδ).le_opNorm u.1

/-- `inclMonotoneL` maps `ofSmooth k₁ hδ₁ hf` to `ofSmooth k₀ (hδ₁.trans hδ) hf`. -/
@[simp] theorem inclMonotoneL_ofSmooth {k₀ k₁ : ℕ} {δ₁ δ₀ : ℝ} (hk : k₀ ≤ k₁)
    (hδ₁ : -1 ≤ δ₁) (hδ : δ₁ ≤ δ₀) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc (-1 : ℝ) 1)) :
    inclMonotoneL hk hδ₁ hδ (ofSmooth k₁ hδ₁ hf) = ofSmooth k₀ (hδ₁.trans hδ) hf :=
  ofSmooth_eq_of_value_ae (hδ₁.trans hδ) hf <|
    ((lpInclusionPair hδ₁ hδ).2 (deriv 0 (ofSmooth k₁ hδ₁ hf))).trans (value_ofSmooth_ae k₁ hδ₁ hf)
/-- Derivative components are preserved a.e. on `(-1, 1)` by `inclMonotoneL`. -/
theorem deriv_inclMonotoneL_ae {k₀ k₁ : ℕ} {δ₁ δ₀ : ℝ} (hk : k₀ ≤ k₁) (hδ₁ : -1 ≤ δ₁)
    (hδ : δ₁ ≤ δ₀) (u : UniformH k₁ δ₁) (j : Fin (k₀ + 1)) :
    ⇑(deriv j (inclMonotoneL hk hδ₁ hδ u)) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      ⇑(deriv (j.castLE (Nat.succ_le_succ hk)) u) :=
  (lpInclusionPair hδ₁ hδ).2 (deriv (j.castLE (Nat.succ_le_succ hk)) u)
/-- Value component is preserved a.e. on `(-1, 1)` by `inclMonotoneL`. -/
theorem value_inclMonotoneL_ae {k₀ k₁ : ℕ} {δ₁ δ₀ : ℝ} (hk : k₀ ≤ k₁) (hδ₁ : -1 ≤ δ₁)
    (hδ : δ₁ ≤ δ₀) (u : UniformH k₁ δ₁) :
    ⇑(value (inclMonotoneL hk hδ₁ hδ u)) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] ⇑(value u) :=
  deriv_inclMonotoneL_ae hk hδ₁ hδ u 0
/-- `inclMonotoneL` is injective. -/
theorem inclMonotoneL_injective {k₀ k₁ : ℕ} {δ₁ δ₀ : ℝ} (hk : k₀ ≤ k₁) (hδ₁ : -1 ≤ δ₁)
    (hδ : δ₁ ≤ δ₀) : Function.Injective (inclMonotoneL hk hδ₁ hδ) :=
  injective_of_ofSmooth hδ₁ (hδ₁.trans hδ) _ (fun hf ↦ inclMonotoneL_ofSmooth hk hδ₁ hδ hf)

private def castUniformL {k₁ k₂ : ℕ} {δ₁ δ₂ : ℝ} (hk : k₁ = k₂) (hδ : δ₁ = δ₂) :
    UniformH k₁ δ₁ →L[ℝ] UniformH k₂ δ₂ := by subst hk hδ; exact ContinuousLinearMap.id ℝ _
private lemma castUniformL_ofSmooth {k₁ k₂ : ℕ} {δ₁ δ₂ : ℝ} (hk : k₁ = k₂) (hδ : δ₁ = δ₂)
    (hδ₁ : -1 ≤ δ₁) {f : ℝ → ℝ} (hf : SmoothIcc f) :
    castUniformL hk hδ (ofSmooth k₁ hδ₁ hf) = ofSmooth k₂ (hδ ▸ hδ₁) hf := by subst hk hδ; rfl
private lemma castUniformL_injective {k₁ k₂ : ℕ} {δ₁ δ₂ : ℝ} (hk : k₁ = k₂) (hδ : δ₁ = δ₂) :
    Function.Injective (castUniformL hk hδ) := by subst hk hδ; exact Function.injective_id
private lemma value_castUniformL_ae {k₁ k₂ : ℕ} {δ₁ δ₂ : ℝ} (hk : k₁ = k₂) (hδ : δ₁ = δ₂)
    (u : UniformH k₁ δ₁) : ⇑(value (castUniformL hk hδ u)) =ᵐ[
      volume.restrict (Ioo (-1 : ℝ) 1)] ⇑(value u) := by subst hk hδ; rfl

private lemma integrableOn_uniformWeight_iteratedDeriv_sq {δ : ℝ} (hδ : -1 ≤ δ) {f : ℝ → ℝ}
    (hf : SmoothIcc f) (n : ℕ) :
    IntegrableOn (fun ζ ↦ uniformWeight δ ζ * (iteratedDeriv n f ζ) ^ 2) (Ioo (-1) 1) := by
  have hmem := memLp_iteratedDeriv_uniform hδ hf n
  have hint := (integrable_withDensity_iff_integrable_smul₀'
    (measurable_uniformWeight δ).aemeasurable.ennreal_ofReal.restrict
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).1 (by
      simpa only [uniformMeasure_def, weightedLebesgue_def,
        restrict_withDensity' (Ioo (-1 : ℝ) 1), Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem)
  exact hint.congr ((ae_uniformWeight_pos δ).mono fun ζ hζ ↦ by
    simp [smul_eq_mul, ENNReal.toReal_ofReal hζ.le])

private def hardyStepConst (δ : ℝ) : ℝ :=
  if δ = 1 then 64 / Real.log 2 else max 1 ((2 : ℝ) ^ (δ - 2)) * hardyPowerConst (δ - 1)

private lemma hardyStepConst_pos {δ : ℝ} (hδ : 1 ≤ δ) : 0 < hardyStepConst δ := by
  unfold hardyStepConst; split_ifs with h1
  · have := Real.log_pos one_lt_two; positivity
  · exact mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      (hardyPowerConst_pos (by linarith [lt_of_le_of_ne hδ (Ne.symm h1)]))

private lemma hardy_smooth_step_le {δ : ℝ} (hδ : 1 ≤ δ) {f : ℝ → ℝ} (hf : SmoothIcc f) (n : ℕ) :
    (∫ ζ in Ioo (-1 : ℝ) 1, uniformWeight (δ - 2) ζ * (iteratedDeriv n f ζ) ^ 2) ≤
      hardyStepConst δ *
        ((∫ ζ in Ioo (-1 : ℝ) 1, uniformWeight δ ζ * (iteratedDeriv n f ζ) ^ 2) +
          ∫ ζ in Ioo (-1 : ℝ) 1, uniformWeight δ ζ * (iteratedDeriv (n + 1) f ζ) ^ 2) := by
  set g := iteratedDerivWithin n f (Icc (-1 : ℝ) 1)
  have hg1 : ContDiffOn ℝ 1 g (Icc (-1 : ℝ) 1) :=
    (contDiffOn_infty_iteratedDerivWithin_Icc hf n).of_le (by simp)
  have hg_eq : Set.EqOn g (iteratedDeriv n f) (Ioo (-1 : ℝ) 1) :=
    iteratedDerivWithin_eq_iteratedDeriv_Ioo n
  have hdg_eq : Set.EqOn (_root_.deriv g) (iteratedDeriv (n + 1) f) (Ioo (-1 : ℝ) 1) :=
    deriv_iteratedDerivWithin_eq_Ioo n
  have hrhs_eq : ∫ ζ in Ioo (-1 : ℝ) 1, uniformWeight δ ζ * (g ζ ^ 2 + _root_.deriv g ζ ^ 2) =
      (∫ ζ in Ioo (-1 : ℝ) 1, uniformWeight δ ζ * iteratedDeriv n f ζ ^ 2) +
        ∫ ζ in Ioo (-1 : ℝ) 1, uniformWeight δ ζ * iteratedDeriv (n + 1) f ζ ^ 2 := by
    rw [← integral_add (integrableOn_uniformWeight_iteratedDeriv_sq (by linarith) hf n)
      (integrableOn_uniformWeight_iteratedDeriv_sq (by linarith) hf (n + 1))]
    exact setIntegral_congr_fun measurableSet_Ioo fun ζ hζ ↦ by rw [hg_eq hζ, hdg_eq hζ]; ring
  rcases eq_or_lt_of_le hδ with rfl | hδgt
  · have hh := symmetricHardyLogSq_of_contDiffOn hg1
    have hlhs : ∫ ζ in Ioo (-1 : ℝ) 1, g ζ ^ 2 / ((1 - ζ ^ 2) * Real.log (2 / (1 - ζ ^ 2)) ^ 2) =
        ∫ ζ in Ioo (-1 : ℝ) 1, uniformWeight (1 - 2) ζ * iteratedDeriv n f ζ ^ 2 :=
      setIntegral_congr_fun measurableSet_Ioo fun ζ hζ ↦ by
        rw [show (1 : ℝ) - 2 = -1 by ring, uniformWeight_neg_one, hg_eq hζ, div_eq_mul_inv,
          mul_comm]
    have hrhs : ∫ ζ in Ioo (-1 : ℝ) 1, (1 - ζ ^ 2) * (g ζ ^ 2 + _root_.deriv g ζ ^ 2) =
        ∫ ζ in Ioo (-1 : ℝ) 1, uniformWeight 1 ζ * (g ζ ^ 2 + _root_.deriv g ζ ^ 2) :=
      setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
        rw [uniformWeight_of_ne (by norm_num), Real.rpow_one]
    rw [hlhs, hrhs, hrhs_eq] at hh; simpa [hardyStepConst] using hh
  · have hh := symmetricHardyPower_of_contDiffOn (by linarith : 0 < δ - 1) hg1
    have hlhs : ∫ ζ in Ioo (-1 : ℝ) 1, (1 - ζ ^ 2) ^ (δ - 1 - 1) * g ζ ^ 2 =
        ∫ ζ in Ioo (-1 : ℝ) 1, uniformWeight (δ - 2) ζ * iteratedDeriv n f ζ ^ 2 :=
      setIntegral_congr_fun measurableSet_Ioo fun ζ hζ ↦ by
        rw [show δ - 1 - 1 = δ - 2 by ring, uniformWeight_of_ne (by linarith), hg_eq hζ]
    have hrhs :
        ∫ ζ in Ioo (-1 : ℝ) 1, (1 - ζ ^ 2) ^ (δ - 1 + 1) * (g ζ ^ 2 + _root_.deriv g ζ ^ 2) =
        ∫ ζ in Ioo (-1 : ℝ) 1, uniformWeight δ ζ * (g ζ ^ 2 + _root_.deriv g ζ ^ 2) :=
      setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
        rw [show δ - 1 + 1 = δ by ring, uniformWeight_of_ne (by linarith)]
    rw [hlhs, hrhs, hrhs_eq] at hh
    simpa [hardyStepConst, hδgt.ne', show δ - 1 - 1 = δ - 2 by ring] using hh

private lemma hardy_smooth_norm_sq_bound {m : ℕ} {δ : ℝ} (hm : 1 ≤ m) (hδ : 1 ≤ δ) {f : ℝ → ℝ}
    (hf : SmoothIcc f) : ‖ofSmooth (m - 1) (by linarith : -1 ≤ δ - 2) hf‖ ^ 2 ≤
      2 * hardyStepConst δ * ‖ofSmooth m (by linarith : -1 ≤ δ) hf‖ ^ 2 := by
  let F : Fin (m + 1) → ℝ := fun i ↦
    ∫ ζ in Ioo (-1 : ℝ) 1, uniformWeight δ ζ * (iteratedDeriv i.val f ζ) ^ 2
  have hs (e : Fin (m - 1 + 1) ↪ Fin (m + 1)) : ∑ j, F (e j) ≤ ∑ i, F i :=
    (Finset.sum_map Finset.univ e F).symm ▸ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun _ _ _ ↦ setIntegral_nonneg measurableSet_Ioo fun _ hζ ↦
        mul_nonneg (uniformWeight_pos_of_mem_Ioo δ hζ).le (sq_nonneg _)
  have hC := (hardyStepConst_pos hδ).le
  let e₁ : Fin (m - 1 + 1) ↪ Fin (m + 1) := Fin.castLEEmb (by omega)
  let e₂ : Fin (m - 1 + 1) ↪ Fin (m + 1) :=
    ⟨fun j ↦ ⟨j.val + 1, by omega⟩, fun _ _ h ↦ by simpa [Fin.ext_iff] using h⟩
  rw [norm_sq_ofSmooth (m - 1) (by linarith) hf, norm_sq_ofSmooth m (by linarith) hf]
  calc ∑ j : Fin (m - 1 + 1),
        ∫ ζ in Ioo (-1 : ℝ) 1, uniformWeight (δ - 2) ζ * (iteratedDeriv j.val f ζ) ^ 2
      ≤ ∑ j : Fin (m - 1 + 1), hardyStepConst δ * (F (e₁ j) + F (e₂ j)) :=
        Finset.sum_le_sum fun j _ ↦ hardy_smooth_step_le hδ hf j.val
    _ = hardyStepConst δ * ((∑ j, F (e₁ j)) + ∑ j, F (e₂ j)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ hardyStepConst δ * ((∑ i, F i) + ∑ i, F i) := by gcongr <;> exact hs _
    _ = 2 * hardyStepConst δ * ∑ i : Fin (m + 1), F i := by ring

private def weightImproveGenPair {m : ℕ} {δ : ℝ} (hm : 1 ≤ m) (hδ : 1 ≤ δ) :
    { T : UniformH m δ →L[ℝ] UniformH (m - 1) (δ - 2) //
      ∀ {f} (hf : SmoothIcc f),
        T (ofSmooth m (by linarith) hf) = ofSmooth (m - 1) (by linarith) hf } :=
  extendFromSmoothL (k := m) (δ := δ) (by linarith) (fun {_} hf ↦ ofSmooth (m - 1) (by linarith) hf)
    (fun {_ _} hf hg hae ↦ ofSmooth_eq_of_value_ae (by linarith) hg
      ((value_ofSmooth_ae (m - 1) (by linarith) hf).trans hae))
    (fun {_ _} hf hg ↦ ofSmooth_add (m - 1) (by linarith) hf hg)
    (fun c {_} hf ↦ ofSmooth_smul (m - 1) (by linarith) c hf)
    (Real.sqrt (2 * hardyStepConst δ)) fun {_} hf ↦ by
      have hC := hardyStepConst_pos hδ
      refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
      rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hardy_smooth_norm_sq_bound hm hδ hf

/-- General Kadlec–Kufner Hardy weight improvement `UniformH m δ →L[ℝ] UniformH (m - 1) (δ - 2)`
for `1 ≤ m` and `1 ≤ δ`. -/
def weightImproveGenL {m : ℕ} {δ : ℝ} (hm : 1 ≤ m) (hδ : 1 ≤ δ) :
    UniformH m δ →L[ℝ] UniformH (m - 1) (δ - 2) := (weightImproveGenPair hm hδ).1

/-- `weightImproveGenL` preserves `ofSmooth`. -/
@[simp] theorem weightImproveGenL_ofSmooth {m : ℕ} {δ : ℝ} (hm : 1 ≤ m) (hδ : 1 ≤ δ)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc (-1 : ℝ) 1)) :
    weightImproveGenL hm hδ (ofSmooth m (by linarith) hf) =
      ofSmooth (m - 1) (by linarith) hf := (weightImproveGenPair hm hδ).2 hf

private lemma neg_one_le_nat (n : ℕ) : (-1 : ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) n]
private lemma neg_one_le_nat_sub_two {k : ℕ} (hk : 1 ≤ k) : (-1 : ℝ) ≤ (k : ℝ) - 2 := by
  linarith [show (1 : ℝ) ≤ k from by exact_mod_cast hk]

/-- Kadlec–Kufner Hardy weight improvement `UniformH k k →L[ℝ] UniformH (k - 1) (k - 2)` for
`1 ≤ k`. -/
def weightImproveL {k : ℕ} (hk : 1 ≤ k) :
    UniformH k (k : ℝ) →L[ℝ] UniformH (k - 1) ((k : ℝ) - 2) :=
  weightImproveGenL hk (by exact_mod_cast hk)

/-- `weightImproveL` maps `ofSmooth k _ hf` to `ofSmooth (k - 1) _ hf`. -/
@[simp] theorem weightImproveL_ofSmooth {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc (-1 : ℝ) 1)) :
    weightImproveL hk (ofSmooth k (by linarith [Nat.cast_nonneg (α := ℝ) k]) hf) =
      ofSmooth (k - 1) (by linarith [show (1 : ℝ) ≤ k from by exact_mod_cast hk]) hf :=
  weightImproveGenL_ofSmooth hk (by exact_mod_cast hk) hf
/-- Derivative components are preserved a.e. on `(-1, 1)` by `weightImproveL`. -/
theorem deriv_weightImproveL_ae {k : ℕ} (hk : 1 ≤ k) (u : UniformH k (k : ℝ)) (j : Fin k) :
    ⇑(deriv (j.cast (Nat.sub_add_cancel hk).symm) (weightImproveL hk u)) =ᵐ[
      volume.restrict (Ioo (-1 : ℝ) 1)] ⇑(deriv j.castSucc u) :=
  deriv_clm_ae_of_ofSmooth (neg_one_le_nat k) (neg_one_le_nat_sub_two hk) (weightImproveL hk)
    (j.cast (Nat.sub_add_cancel hk).symm) j.castSucc rfl (fun hf ↦ weightImproveL_ofSmooth hk hf) u
/-- Value component is preserved a.e. on `(-1, 1)` by `weightImproveL`. -/
theorem value_weightImproveL_ae {k : ℕ} (hk : 1 ≤ k) (u : UniformH k (k : ℝ)) :
    ⇑(value (weightImproveL hk u)) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] ⇑(value u) :=
  deriv_clm_ae_of_ofSmooth (neg_one_le_nat k) (neg_one_le_nat_sub_two hk) (weightImproveL hk)
    0 0 rfl (fun hf ↦ weightImproveL_ofSmooth hk hf) u
/-- `weightImproveL` is injective. -/
theorem weightImproveL_injective {k : ℕ} (hk : 1 ≤ k) : Function.Injective (weightImproveL hk) :=
  injective_of_ofSmooth (neg_one_le_nat k) (neg_one_le_nat_sub_two hk)
    (weightImproveL hk) (fun hf ↦ weightImproveL_ofSmooth hk hf)

private def iterWeightImproveL (m : ℕ) : ∀ (n : ℕ) {δ : ℝ}, -1 ≤ δ →
    (UniformH (m + n) (δ + 2 * (n : ℝ)) →L[ℝ] UniformH m δ)
  | 0, _, _ => castUniformL (Nat.add_zero m) (by ring)
  | n + 1, δ, hδ => (iterWeightImproveL m n hδ).comp
      ((castUniformL (by omega : m + (n + 1) - 1 = m + n)
        (by push_cast; ring : δ + 2 * ((n + 1 : ℕ) : ℝ) - 2 = δ + 2 * (n : ℝ))).comp
        (weightImproveGenL (by omega : 1 ≤ m + (n + 1)) (by push_cast; linarith)))

private lemma iterWeightImproveL_ofSmooth (m : ℕ) :
    ∀ (n : ℕ) {δ : ℝ} (hδ : -1 ≤ δ) {f : ℝ → ℝ} (hf : SmoothIcc f), iterWeightImproveL m n hδ
        (ofSmooth (m + n) (by have := Nat.cast_nonneg (α := ℝ) n; linarith) hf) = ofSmooth m hδ hf
  | 0, _, _, _, hf => castUniformL_ofSmooth (Nat.add_zero m) (by ring) _ hf
  | n + 1, δ, hδ, _, hf => by
    simp only [iterWeightImproveL, ContinuousLinearMap.comp_apply, weightImproveGenL_ofSmooth,
      castUniformL_ofSmooth, iterWeightImproveL_ofSmooth m n hδ hf]

/-- Iterated Hardy reduction `UniformH (2 * k) (2 * k) →L[ℝ] UniformH k 0` to unweighted
$H^k((-1, 1))$. -/
def toUnweightedEvenL (k : ℕ) : UniformH (2 * k) ((2 * k : ℕ) : ℝ) →L[ℝ] UniformH k 0 :=
  (iterWeightImproveL k k (by norm_num : (-1 : ℝ) ≤ 0)).comp
    (castUniformL (by ring : 2 * k = k + k) (by push_cast; ring))

/-- `toUnweightedEvenL` preserves `ofSmooth`. -/
@[simp] theorem toUnweightedEvenL_ofSmooth (k : ℕ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc (-1 : ℝ) 1)) :
    toUnweightedEvenL k (ofSmooth (2 * k) (by linarith [Nat.cast_nonneg (α := ℝ) (2 * k)]) hf) =
      ofSmooth k (by norm_num) hf := by
  simp only [toUnweightedEvenL, ContinuousLinearMap.comp_apply, castUniformL_ofSmooth,
    iterWeightImproveL_ofSmooth]
/-- Derivative components are preserved a.e. on `(-1, 1)` by `toUnweightedEvenL`. -/
theorem deriv_toUnweightedEvenL_ae (k : ℕ) (u : UniformH (2 * k) ((2 * k : ℕ) : ℝ))
    (j : Fin (k + 1)) :
    ⇑(deriv j (toUnweightedEvenL k u)) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      ⇑(deriv (j.castLE (by omega)) u) :=
  deriv_clm_ae_of_ofSmooth (neg_one_le_nat (2 * k)) (by norm_num) (toUnweightedEvenL k)
    j (j.castLE (by omega)) rfl (fun hf ↦ toUnweightedEvenL_ofSmooth k hf) u
/-- Value component is preserved a.e. on `(-1, 1)` by `toUnweightedEvenL`. -/
theorem value_toUnweightedEvenL_ae (k : ℕ) (u : UniformH (2 * k) ((2 * k : ℕ) : ℝ)) :
    ⇑(value (toUnweightedEvenL k u)) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] ⇑(value u) :=
  deriv_toUnweightedEvenL_ae k u 0
/-- `toUnweightedEvenL` is injective. -/
theorem toUnweightedEvenL_injective (k : ℕ) : Function.Injective (toUnweightedEvenL k) :=
  injective_of_ofSmooth (neg_one_le_nat (2 * k)) (by norm_num) (toUnweightedEvenL k)
    (fun hf ↦ toUnweightedEvenL_ofSmooth k hf)

/-- Iterated Hardy reduction `UniformH (2 * k + 1) (2 * k + 1) →L[ℝ] UniformH k (-1)` to the
logarithmic-critical space. -/
def toLogCriticalOddL (k : ℕ) :
    UniformH (2 * k + 1) ((2 * k + 1 : ℕ) : ℝ) →L[ℝ] UniformH k (-1) :=
  (iterWeightImproveL k (k + 1) le_rfl).comp
    (castUniformL (by ring : 2 * k + 1 = k + (k + 1)) (by push_cast; ring))

/-- `toLogCriticalOddL` preserves `ofSmooth`. -/
@[simp] theorem toLogCriticalOddL_ofSmooth (k : ℕ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc (-1 : ℝ) 1)) :
    toLogCriticalOddL k
        (ofSmooth (2 * k + 1) (by linarith [Nat.cast_nonneg (α := ℝ) (2 * k + 1)]) hf) =
      ofSmooth k le_rfl hf := by
  simp only [toLogCriticalOddL, ContinuousLinearMap.comp_apply, castUniformL_ofSmooth,
    iterWeightImproveL_ofSmooth]
/-- Derivative components are preserved a.e. on `(-1, 1)` by `toLogCriticalOddL`. -/
theorem deriv_toLogCriticalOddL_ae (k : ℕ) (u : UniformH (2 * k + 1) ((2 * k + 1 : ℕ) : ℝ))
    (j : Fin (k + 1)) :
    ⇑(deriv j (toLogCriticalOddL k u)) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      ⇑(deriv (j.castLE (by omega)) u) :=
  deriv_clm_ae_of_ofSmooth (neg_one_le_nat (2 * k + 1)) le_rfl (toLogCriticalOddL k)
    j (j.castLE (by omega)) rfl (fun hf ↦ toLogCriticalOddL_ofSmooth k hf) u
/-- Value component is preserved a.e. on `(-1, 1)` by `toLogCriticalOddL`. -/
theorem value_toLogCriticalOddL_ae (k : ℕ) (u : UniformH (2 * k + 1) ((2 * k + 1 : ℕ) : ℝ)) :
    ⇑(value (toLogCriticalOddL k u)) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] ⇑(value u) :=
  deriv_toLogCriticalOddL_ae k u 0
/-- `toLogCriticalOddL` is injective. -/
theorem toLogCriticalOddL_injective (k : ℕ) : Function.Injective (toLogCriticalOddL k) :=
  injective_of_ofSmooth (neg_one_le_nat (2 * k + 1)) le_rfl (toLogCriticalOddL k)
    (fun hf ↦ toLogCriticalOddL_ofSmooth k hf)

/-- Half-order unweighted embedding `UniformH k k →L[ℝ] UniformH (k / 2) 0`. -/
def toUnweightedHalfL (k : ℕ) : UniformH k (k : ℝ) →L[ℝ] UniformH (k / 2) 0 :=
  if _ : k % 2 = 0 then
    (toUnweightedEvenL (k / 2)).comp (castUniformL (by omega) (by norm_cast; omega))
  else
    (inclMonotoneL le_rfl le_rfl (by norm_num : (-1 : ℝ) ≤ 0)).comp
      ((toLogCriticalOddL (k / 2)).comp (castUniformL (by omega) (by norm_cast; omega)))

/-- `toUnweightedHalfL` preserves `ofSmooth`. -/
@[simp] theorem toUnweightedHalfL_ofSmooth (k : ℕ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc (-1 : ℝ) 1)) :
    toUnweightedHalfL k (ofSmooth k (by linarith [Nat.cast_nonneg (α := ℝ) k]) hf) =
      ofSmooth (k / 2) (by norm_num) hf := by
  dsimp only [toUnweightedHalfL]; split_ifs <;>
    simp only [ContinuousLinearMap.comp_apply, castUniformL_ofSmooth, toUnweightedEvenL_ofSmooth,
      toLogCriticalOddL_ofSmooth, inclMonotoneL_ofSmooth]
/-- Derivative components are preserved a.e. on `(-1, 1)` by `toUnweightedHalfL`. -/
theorem deriv_toUnweightedHalfL_ae (k : ℕ) (u : UniformH k (k : ℝ)) (j : Fin (k / 2 + 1)) :
    ⇑(deriv j (toUnweightedHalfL k u)) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      ⇑(deriv (j.castLE (by omega)) u) :=
  deriv_clm_ae_of_ofSmooth (neg_one_le_nat k) (by norm_num) (toUnweightedHalfL k)
    j (j.castLE (by omega)) rfl (fun hf ↦ toUnweightedHalfL_ofSmooth k hf) u
/-- Value component is preserved a.e. on `(-1, 1)` by `toUnweightedHalfL`. -/
theorem value_toUnweightedHalfL_ae (k : ℕ) (u : UniformH k (k : ℝ)) :
    ⇑(value (toUnweightedHalfL k u)) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] ⇑(value u) :=
  deriv_toUnweightedHalfL_ae k u 0
/-- `toUnweightedHalfL` is injective. -/
theorem toUnweightedHalfL_injective (k : ℕ) : Function.Injective (toUnweightedHalfL k) :=
  injective_of_ofSmooth (neg_one_le_nat k) (by norm_num) (toUnweightedHalfL k)
    (fun hf ↦ toUnweightedHalfL_ofSmooth k hf)

end InclusionsAndHardy

/-! ### 4. Sobolev–Hölder embeddings into `PaperLib.PDE.DomainCkHolderSpace` -/

section HolderEmbedding

private lemma integrableOn_iteratedDeriv_sq {f : ℝ → ℝ} (hf : SmoothIcc f) (n : ℕ) :
    IntegrableOn (fun ζ ↦ iteratedDeriv n f ζ ^ 2) (Ioo (-1) 1) := by
  simpa [uniformWeight_zero] using
    integrableOn_uniformWeight_iteratedDeriv_sq (by norm_num : (-1 : ℝ) ≤ 0) hf n

private lemma abs_integral_le_sqrt_mul_sqrt_integral_sq {x y : ℝ} (hxy : x < y)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc x y)) :
    |∫ s in x..y, g s| ≤ Real.sqrt (y - x) * Real.sqrt (∫ s in x..y, g s ^ 2) := by
  have : IsFiniteMeasure (volume.restrict (Ioo x y)) := ⟨by simp⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg
    ((Real.holderConjugate_iff (p := 2) (q := 2)).mpr ⟨by norm_num, by norm_num⟩)
    (ae_of_all _ fun _ ↦ zero_le_one) (ae_of_all _ fun _ ↦ abs_nonneg _)
    (memLp_const (1 : ℝ) (μ := volume.restrict (Ioo x y)))
    (MemLp.of_bound ((hg.abs.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)) C ((ae_restrict_iff' measurableSet_Ioo).2
      (.of_forall fun s hs ↦ by
        simpa only [Real.norm_eq_abs, abs_abs] using hC s (Ioo_subset_Icc_self hs))))
  have hvol : ∫ _ in Ioo x y, (1 : ℝ) ^ (2 : ℝ) = y - x := by
    simp [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy.le)]
  have hgsq : ∫ s in Ioo x y, |g s| ^ (2 : ℝ) = ∫ s in x..y, g s ^ 2 := by
    rw [intervalIntegral.integral_of_le hxy.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [Real.rpow_two, sq_abs]
  have habs : |∫ s in x..y, g s| ≤ ∫ s in Ioo x y, (1 : ℝ) * |g s| := by
    simpa [Real.norm_eq_abs, intervalIntegral.integral_of_le hxy.le, integral_Ioc_eq_integral_Ioo]
      using intervalIntegral.norm_integral_le_integral_norm hxy.le (f := g) (μ := volume)
  refine habs.trans (hcs.trans_eq ?_); simp_rw [hvol, hgsq, Real.sqrt_eq_rpow]

private lemma smooth_holderOnWith_iteratedFDeriv (m : ℕ) {f : ℝ → ℝ} (hf : SmoothIcc f) :
    let u := ofSmooth (m + 1) (by norm_num : (-1 : ℝ) ≤ 0) hf
    HolderOnWith ‖u‖₊ (1 / 2 : ℝ≥0) (_root_.iteratedFDeriv ℝ m f) (Ioo (-1 : ℝ) 1) := by
  intro u x hx y hy
  have hmain {a b : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (hb : b ∈ Ioo (-1 : ℝ) 1) (hab : a ≤ b) :
      edist (_root_.iteratedFDeriv ℝ m f a) (_root_.iteratedFDeriv ℝ m f b) ≤
        (‖u‖₊ : ℝ≥0∞) * edist a b ^ ((1 / 2 : ℝ≥0) : ℝ) := by
    rcases hab.eq_or_lt with rfl | halt; · simp
    have hsub : Icc a b ⊆ Ioo (-1 : ℝ) 1 := Icc_subset_Ioo ha.1 hb.2
    have hcont := (continuousOn_iteratedDeriv_Ioo hf (m + 1)).mono hsub
    have hftc : iteratedDeriv m f b - iteratedDeriv m f a =
        ∫ s in a..b, iteratedDeriv (m + 1) f s :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ by
        rw [uIcc_of_le halt.le] at hs; rw [iteratedDeriv_succ]
        exact (differentiableAt_iteratedDeriv_Ioo hf m (hsub hs)).hasDerivAt)
        (hcont.intervalIntegrable_of_Icc halt.le)).symm
    have hint_le : ∫ s in a..b, iteratedDeriv (m + 1) f s ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le halt.le, integral_Ioc_eq_integral_Ioo,
        norm_sq_ofSmooth (m + 1) (by norm_num) hf]
      simp_rw [uniformWeight_zero, one_mul]
      exact (setIntegral_mono_set (integrableOn_iteratedDeriv_sq hf (m + 1))
        (.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall fun _ (hs : _ ∈ Ioo a b) ↦
          hsub (Ioo_subset_Icc_self hs))).trans (Finset.single_le_sum
        (f := fun i : Fin (m + 2) ↦ ∫ ζ in Ioo (-1 : ℝ) 1, iteratedDeriv i.val f ζ ^ 2)
        (fun _ _ ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ (Fin.last (m + 1))))
    have hdiff : |iteratedDeriv m f a - iteratedDeriv m f b| ≤ ‖u‖ * |a - b| ^ (1 / 2 : ℝ) := by
      rw [abs_sub_comm, hftc]
      refine (abs_integral_le_sqrt_mul_sqrt_integral_sq halt hcont).trans
        ((mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hint_le).trans_eq
          (Real.sqrt_sq (norm_nonneg u))) (Real.sqrt_nonneg _)).trans_eq (by
          rw [mul_comm, Real.sqrt_eq_rpow, abs_sub_comm, abs_of_pos (sub_pos.mpr halt)]))
    rw [edist_dist, dist_eq_norm, iteratedFDeriv_eq_equiv_comp, Function.comp_apply,
      Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs,
      edist_dist, Real.dist_eq]
    refine (ENNReal.ofReal_le_ofReal hdiff).trans_eq ?_
    rw [← coe_nnNorm u, ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]; norm_num
  exact (le_total x y).elim (hmain hx hy) fun hyx ↦
    by rw [edist_comm, edist_comm x y]; exact hmain hy hx hyx

private abbrev unitIoo : TopologicalSpace.Opens ℝ := ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩
private abbrev DCH (m : ℕ) := PaperLib.PDE.DomainCkHolderSpace m (1 / 2 : ℝ≥0) unitIoo ℝ

private def domainCkHolderOfSmooth (m : ℕ) {f : ℝ → ℝ} (hf : SmoothIcc f) : DCH m :=
  PaperLib.PDE.DomainCkHolderSpace.ofContDiffOn (convex_Ioo (-1 : ℝ) 1) f
    ((hf.mono Ioo_subset_Icc_self).of_le (by simp))
    (fun i _ ↦ (isCompact_Icc.exists_bound_of_continuousOn
        (contDiffOn_infty_iteratedDerivWithin_Icc hf i).continuousOn).elim fun C hC ↦
      ⟨C, fun x hx ↦ by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
          ← iteratedDerivWithin_eq_iteratedDeriv_Ioo i hx]
        exact hC x (Ioo_subset_Icc_self hx)⟩)
    (by norm_num) (smooth_holderOnWith_iteratedFDeriv m hf)

private lemma domainCkHolderOfSmooth_apply {m : ℕ} {f : ℝ → ℝ} (hf : SmoothIcc f) {ζ : ℝ}
    (hζ : ζ ∈ Ioo (-1 : ℝ) 1) :
    domainCkHolderOfSmooth m hf ⟨ζ, subset_closure (show ζ ∈ (unitIoo : Set ℝ) from hζ)⟩ = f ζ :=
  PaperLib.PDE.DomainCkHolderSpace.ofContDiffOn_apply_of_mem _ _ _ _ _ _ hζ

private lemma dch_toAmbientFun_of_mem {m : ℕ} (f : DCH m) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    f.toAmbientFun x = f ⟨x, subset_closure (show x ∈ (unitIoo : Set ℝ) from hx)⟩ := by
  rw [PaperLib.PDE.DomainCkHolderSpace.toAmbientFun_of_mem f (subset_closure hx), f.toFun_eq_coe]

private lemma domainCkHolderOfSmooth_norm_le (m : ℕ) {f : ℝ → ℝ} (hf : SmoothIcc f) :
    ‖domainCkHolderOfSmooth m hf‖ ≤
      (((m : ℝ) + 1) * TauCeti.sobolevIntervalConst 2 + 1) *
        ‖ofSmooth (m + 1) (by norm_num : (-1 : ℝ) ≤ 0) hf‖ := by
  let g := domainCkHolderOfSmooth m hf
  let u := ofSmooth (m + 1) (by norm_num : (-1 : ℝ) ≤ 0) hf
  have hambient : Set.EqOn g.toAmbientFun f (unitIoo : Set ℝ) := fun x hx ↦
    (dch_toAmbientFun_of_mem g hx).trans (domainCkHolderOfSmooth_apply hf hx)
  have hfderiv_eq (i : Fin (m + 1)) {x : ℝ} (hx : x ∈ (unitIoo : Set ℝ)) :
      g.iteratedFDeriv i ⟨x, subset_closure hx⟩ = _root_.iteratedFDeriv ℝ i.val f x :=
    (g.iteratedFDeriv_toAmbientFun_eq i hx).symm.trans ((hambient.eventuallyEq_of_mem
      (unitIoo.isOpen.mem_nhds hx)).iteratedFDeriv ℝ i.val).eq_of_nhds
  have hnorm_i (i : Fin (m + 1)) : ‖g.iteratedFDeriv i‖ ≤ TauCeti.sobolevIntervalConst 2 * ‖u‖ :=
    (BoundedContinuousFunction.norm_le (mul_nonneg (TauCeti.sobolevIntervalConst_nonneg _)
      (norm_nonneg u))).2 fun y ↦ closure_minimal
      (s := {z : closure (unitIoo : Set ℝ) | z.1 ∈ (unitIoo : Set ℝ)})
      (fun z (hz : z.1 ∈ (unitIoo : Set ℝ)) ↦ by
        change ‖g.iteratedFDeriv i z‖ ≤ TauCeti.sobolevIntervalConst 2 * ‖u‖
        rw [show z = ⟨z.1, subset_closure hz⟩ from rfl, hfderiv_eq i hz,
          norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
        have habs := TauCeti.abs_le_sobolevIntervalConst_of_contDiffOn (by norm_num : (-1 : ℝ) < 1)
          ((contDiffOn_infty_iteratedDerivWithin_Icc hf i.val).of_le (by simp))
          (Ioo_subset_Icc_self hz)
        rw [iteratedDerivWithin_eq_iteratedDeriv_Ioo i.val hz,
          show (1 : ℝ) - (-1) = 2 by norm_num] at habs
        refine habs.trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt ?_).trans_eq
          (Real.sqrt_sq (norm_nonneg u))) (TauCeti.sobolevIntervalConst_nonneg _))
        rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
          norm_sq_ofSmooth (m + 1) (by norm_num) hf]
        simp_rw [uniformWeight_zero, one_mul]
        refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({i.castSucc, i.succ} : Finset (Fin (m + 2))))
          fun _ _ _ ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
        rw [Finset.sum_pair (by simp [Fin.ext_iff]), Fin.val_castSucc, Fin.val_succ, ← integral_add
          (integrableOn_iteratedDeriv_sq hf i.val) (integrableOn_iteratedDeriv_sq hf (i.val + 1))]
        exact le_of_eq (setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          rw [iteratedDerivWithin_eq_iteratedDeriv_Ioo i.val hs,
            deriv_iteratedDerivWithin_eq_Ioo i.val hs]))
      (isClosed_le (continuous_norm.comp (g.iteratedFDeriv i).continuous) continuous_const)
      (by rw [(PaperLib.PDE.dense_open_in_closure (unitIoo : Set ℝ)).closure_eq]; exact mem_univ y)
  have hholder_unif : UniformContinuousOn (_root_.iteratedFDeriv ℝ m f) (unitIoo : Set ℝ) :=
    (smooth_holderOnWith_iteratedFDeriv m hf).uniformContinuousOn (by norm_num)
  have heq_ext : (g.iteratedFDerivHolder : closure (unitIoo : Set ℝ) → ℝ [×m]→L[ℝ] ℝ) =
      PaperLib.PDE.extendToClosure (unitIoo : Set ℝ) (_root_.iteratedFDeriv ℝ m f) :=
    Continuous.ext_on (PaperLib.PDE.dense_open_in_closure (unitIoo : Set ℝ))
      g.iteratedFDerivHolder.continuous
      (PaperLib.PDE.uniformContinuous_extendToClosure hholder_unif).continuous fun y hy ↦ by
        change y.1 ∈ (unitIoo : Set ℝ) at hy
        rw [show y = ⟨y.1, subset_closure hy⟩ from rfl,
          ← TauCeti.HolderSpace.toBoundedContinuousFunction_apply,
          g.toBoundedContinuousFunction_iteratedFDerivHolder, hfderiv_eq (Fin.last m) hy]
        simpa only [Fin.val_last] using
          (PaperLib.PDE.extendToClosure_apply_of_mem hholder_unif hy).symm
  have hnn_le : (nnHolderNorm (1 / 2 : ℝ≥0) (g.iteratedFDerivHolder : _) : ℝ) ≤ ‖u‖ :=
    mod_cast (heq_ext ▸ PaperLib.PDE.holderWith_extendToClosure hholder_unif
      (smooth_holderOnWith_iteratedFDeriv m hf)).nnholderNorm_le
  rw [PaperLib.PDE.DomainCkHolderSpace.norm_eq g]
  linarith [(Finset.sum_le_sum fun i _ ↦ hnorm_i i).trans_eq (by simp; ring :
    ∑ _ : Fin (m + 1), TauCeti.sobolevIntervalConst 2 * ‖u‖ =
      ((m : ℝ) + 1) * TauCeti.sobolevIntervalConst 2 * ‖u‖)]

private def toDomainCkHolderPair (m : ℕ) :
    { T : UniformH (m + 1) 0 →L[ℝ] DCH m //
      ∀ {f} (hf : SmoothIcc f),
        T (ofSmooth (m + 1) (by norm_num) hf) = domainCkHolderOfSmooth m hf } :=
  extendFromSmoothL (k := m + 1) (δ := 0) (by norm_num) (fun {_} hf ↦ domainCkHolderOfSmooth m hf)
    (fun {_ _} hf hg hae ↦ PaperLib.PDE.DomainCkHolderSpace.ext_on_open fun ζ hζ ↦ by
      simp only [PaperLib.PDE.DomainCkHolderSpace.toFun_eq_coe, domainCkHolderOfSmooth_apply _ hζ]
      exact Measure.eqOn_of_ae_eq hae (hf.continuousOn.mono Ioo_subset_Icc_self)
        (hg.continuousOn.mono Ioo_subset_Icc_self)
        (by rw [isOpen_Ioo.interior_eq]; exact subset_closure) hζ)
    (fun {_ _} _ _ ↦ PaperLib.PDE.DomainCkHolderSpace.ext_on_open fun _ hζ ↦ by
      simp only [PaperLib.PDE.DomainCkHolderSpace.toFun_eq_coe,
        PaperLib.PDE.DomainCkHolderSpace.coe_add, Pi.add_apply, domainCkHolderOfSmooth_apply _ hζ])
    (fun _ {_} _ ↦ PaperLib.PDE.DomainCkHolderSpace.ext_on_open fun _ hζ ↦ by
      simp only [PaperLib.PDE.DomainCkHolderSpace.toFun_eq_coe,
        PaperLib.PDE.DomainCkHolderSpace.coe_smul, Pi.smul_apply, smul_eq_mul,
        domainCkHolderOfSmooth_apply _ hζ])
    (((m : ℝ) + 1) * TauCeti.sobolevIntervalConst 2 + 1)
    (fun {_} hf ↦ domainCkHolderOfSmooth_norm_le m hf)

/-- Continuous Sobolev–Hölder embedding `UniformH (m + 1) 0 →L[ℝ] C^{m, 1/2}([-1, 1])`. -/
def toDomainCkHolderL (m : ℕ) :
    UniformH (m + 1) 0 →L[ℝ]
      PaperLib.PDE.DomainCkHolderSpace m (1 / 2 : ℝ≥0) ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ ℝ :=
  (toDomainCkHolderPair m).1

/-- `toDomainCkHolderL` sends `ofSmooth (m + 1) _ hf` to `f` pointwise on `(-1, 1)`. -/
theorem toDomainCkHolderL_ofSmooth_apply (m : ℕ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc (-1 : ℝ) 1)) {ζ : ℝ} (hζ : ζ ∈ Ioo (-1 : ℝ) 1) :
    toDomainCkHolderL m (ofSmooth (m + 1) (by norm_num) hf) ⟨ζ, subset_closure hζ⟩ = f ζ := by
  dsimp only [toDomainCkHolderL]; rw [(toDomainCkHolderPair m).2 hf]
  exact domainCkHolderOfSmooth_apply hf hζ

private lemma ae_norm_iteratedDeriv_le_dch (m : ℕ) (j : Fin (m + 1)) (f : DCH m) :
    ∀ᵐ ζ ∂volume.restrict (Ioo (-1 : ℝ) 1),
      ‖_root_.iteratedDeriv j.val f.toAmbientFun ζ‖ ≤ ‖f‖ :=
  (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun ζ hζ ↦ by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact f.norm_iteratedFDeriv_apply_le (Nat.le_of_lt_succ j.2) hζ)

private lemma domainCkHolderMemLp (m : ℕ) (j : Fin (m + 1)) (f : DCH m) :
    MemLp (fun ζ ↦ _root_.iteratedDeriv j.val f.toAmbientFun ζ) 2 (uniformMeasure 0) := by
  rw [uniformMeasure_zero]
  have hcont : ContinuousOn (fun ζ ↦ _root_.iteratedDeriv j.val f.toAmbientFun ζ) (Ioo (-1) 1) :=
    ((f.contDiffOn.continuousOn_iteratedDerivWithin (by exact_mod_cast Nat.le_of_lt_succ j.2)
      isOpen_Ioo.uniqueDiffOn).congr fun _ hζ ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioo hζ).symm)
  exact MemLp.of_bound (hcont.aestronglyMeasurable measurableSet_Ioo) ‖f‖
    (ae_norm_iteratedDeriv_le_dch m j f)

private def domainCkHolderToLp (m : ℕ) (j : Fin (m + 1)) :
    DCH m →L[ℝ] Lp ℝ 2 (uniformMeasure 0) :=
  let toLp (f : DCH m) : Lp ℝ 2 (uniformMeasure 0) :=
    (domainCkHolderMemLp m j f).toLp (_root_.iteratedDeriv j.val f.toAmbientFun)
  have hae (f : DCH m) : ⇑(toLp f) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      _root_.iteratedDeriv j.val f.toAmbientFun :=
    (ae_uniformMeasure_iff 0).mp (domainCkHolderMemLp m j f).coeFn_toLp
  LinearMap.mkContinuous
    { toFun := toLp
      map_add' f g := Lp.ext ((ae_uniformMeasure_iff 0).mpr <| by
        filter_upwards [hae (f + g), (ae_uniformMeasure_iff 0).mp (Lp.coeFn_add (toLp f) (toLp g)),
          hae f, hae g, ae_restrict_mem measurableSet_Ioo] with ζ h1 h2 h3 h4 hζ
        rw [h1, h2, Pi.add_apply, h3, h4]
        have hd (k : DCH m) : ContDiffAt ℝ j.val k.toAmbientFun ζ :=
          ((k.contDiffOn ζ hζ).contDiffAt (isOpen_Ioo.mem_nhds hζ)).of_le
            (by exact_mod_cast Nat.le_of_lt_succ j.2)
        have hadd : (f + g).toAmbientFun =ᶠ[𝓝 ζ] f.toAmbientFun + g.toAmbientFun :=
          Filter.eventuallyEq_iff_exists_mem.2 ⟨Ioo (-1) 1, isOpen_Ioo.mem_nhds hζ, fun x hx ↦ by
            simp only [Pi.add_apply, dch_toAmbientFun_of_mem _ hx,
              PaperLib.PDE.DomainCkHolderSpace.coe_add]⟩
        rw [hadd.iteratedDeriv_eq]; simp_rw [iteratedDeriv_eq_equiv_comp, Function.comp_apply,
          iteratedFDeriv_add_apply (hd f) (hd g), map_add])
      map_smul' c f := Lp.ext ((ae_uniformMeasure_iff 0).mpr <| by
        filter_upwards [hae (c • f), (ae_uniformMeasure_iff 0).mp (Lp.coeFn_smul c (toLp f)),
          hae f, ae_restrict_mem measurableSet_Ioo] with ζ h1 h2 h3 hζ
        have hsm : (c • f).toAmbientFun =ᶠ[𝓝 ζ] c • f.toAmbientFun :=
          Filter.eventuallyEq_iff_exists_mem.2 ⟨Ioo (-1) 1, isOpen_Ioo.mem_nhds hζ, fun x hx ↦ by
            simp only [Pi.smul_apply, dch_toAmbientFun_of_mem _ hx,
              PaperLib.PDE.DomainCkHolderSpace.coe_smul]⟩
        simp only [RingHom.id_apply] at h2 ⊢; rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul,
          hsm.iteratedDeriv_eq, iteratedDeriv_const_smul_field, smul_eq_mul]) }
    (Real.sqrt 2) fun f ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_def, eLpNorm_congr_ae (domainCkHolderMemLp m j f).coeFn_toLp, uniformMeasure_zero]
      have h2 : ENNReal.ofReal 2 ^ (2 : ℝ)⁻¹ = ENNReal.ofReal (Real.sqrt 2) := by
        rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by positivity)]
        norm_num
      have hbd := eLpNorm_le_of_ae_bound (p := 2) (C := ‖f‖)
        (by rw [← uniformMeasure_zero]; exact (domainCkHolderMemLp m j f).aestronglyMeasurable)
        (ae_norm_iteratedDeriv_le_dch m j f)
      rw [Measure.restrict_apply_univ, Real.volume_Ioo, show (1 : ℝ) - (-1) = 2 by norm_num,
        ENNReal.toReal_ofNat, h2, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at hbd
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd).trans_eq
        (ENNReal.toReal_ofReal (by positivity))

private lemma domainCkHolderToLp_ae (m : ℕ) (j : Fin (m + 1)) (f : DCH m) :
    ⇑(domainCkHolderToLp m j f) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      _root_.iteratedDeriv j.val f.toAmbientFun :=
  (ae_uniformMeasure_iff 0).mp (domainCkHolderMemLp m j f).coeFn_toLp

/-- The iterated derivatives of `toDomainCkHolderL m u` agree a.e. on `(-1, 1)` with `deriv j u`. -/
theorem iteratedDeriv_toDomainCkHolderL_ae (m : ℕ) (u : UniformH (m + 1) 0) (j : Fin (m + 1)) :
    _root_.iteratedDeriv j.val (toDomainCkHolderL m u).toAmbientFun =ᵐ[
      volume.restrict (Ioo (-1 : ℝ) 1)] ⇑(deriv j.castSucc u) := by
  let L₁ := (domainCkHolderToLp m j).comp (toDomainCkHolderL m)
  let L₂ := derivL (k := m + 1) (δ := 0) j.castSucc
  have hL : L₁ = L₂ := ContinuousLinearMap.coeFn_injective <|
    Continuous.ext_on (dense_uniformSmoothSubmodule (m + 1) 0) L₁.continuous L₂.continuous
      fun w hw ↦ by
      obtain ⟨f, hf, rfl⟩ := eq_ofSmooth_of_mem_smoothSubmodule (by norm_num) hw
      exact Lp.ext ((ae_uniformMeasure_iff 0).mpr (((domainCkHolderToLp_ae m j _).trans
        ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun ζ hζ ↦
          (Filter.eventuallyEq_iff_exists_mem.2 ⟨Ioo (-1) 1, isOpen_Ioo.mem_nhds hζ, fun x hx ↦ by
            rw [dch_toAmbientFun_of_mem _ hx]; exact toDomainCkHolderL_ofSmooth_apply m hf hx⟩
          ).iteratedDeriv_eq j.val))).trans
        (deriv_ofSmooth_ae (m + 1) (by norm_num) hf j.castSucc).symm))
  exact (domainCkHolderToLp_ae m j _).symm.trans (EventuallyEq.of_eq
    (congrArg (fun T : UniformH (m + 1) 0 →L[ℝ] Lp ℝ 2 (uniformMeasure 0) ↦ ⇑(T u)) hL))
/-- The underlying function `(toDomainCkHolderL m u).toAmbientFun` agrees a.e. on `(-1, 1)` with
`value u`. -/
theorem value_toDomainCkHolderL_ae (m : ℕ) (u : UniformH (m + 1) 0) :
    (toDomainCkHolderL m u).toAmbientFun =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] ⇑(value u) := by
  simpa only [Fin.val_zero, iteratedDeriv_zero, Fin.castSucc_zero, ← value_eq_deriv_zero] using
    iteratedDeriv_toDomainCkHolderL_ae m u 0
/-- `toDomainCkHolderL` is injective. -/
theorem toDomainCkHolderL_injective (m : ℕ) : Function.Injective (toDomainCkHolderL m) :=
  fun u v huv ↦ ext_value (Lp.ext ((ae_uniformMeasure_iff 0).mpr
    ((value_toDomainCkHolderL_ae m u).symm.trans (huv ▸ value_toDomainCkHolderL_ae m v))))

/-- Diagonal Sobolev–Hölder embedding `UniformH k k →L[ℝ] C^{k/2 - 1, 1/2}([-1, 1])` for `2 ≤ k`. -/
def toDomainCkHolderOfDiagonalL {k : ℕ} (hk : 2 ≤ k) :
    UniformH k (k : ℝ) →L[ℝ]
      PaperLib.PDE.DomainCkHolderSpace (k / 2 - 1) (1 / 2 : ℝ≥0) ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ ℝ :=
  (toDomainCkHolderL (k / 2 - 1)).comp
    ((castUniformL (by omega : k / 2 = k / 2 - 1 + 1) rfl).comp (toUnweightedHalfL k))

/-- `toDomainCkHolderOfDiagonalL` sends `ofSmooth k _ hf` to `f` pointwise on `(-1, 1)`. -/
theorem toDomainCkHolderOfDiagonalL_ofSmooth_apply {k : ℕ} (hk : 2 ≤ k) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc (-1 : ℝ) 1)) {ζ : ℝ} (hζ : ζ ∈ Ioo (-1 : ℝ) 1) :
    toDomainCkHolderOfDiagonalL hk (ofSmooth k (by linarith [Nat.cast_nonneg (α := ℝ) k]) hf)
      ⟨ζ, subset_closure hζ⟩ = f ζ := by
  simp only [toDomainCkHolderOfDiagonalL, ContinuousLinearMap.comp_apply,
    toUnweightedHalfL_ofSmooth, castUniformL_ofSmooth, toDomainCkHolderL_ofSmooth_apply _ hf hζ]
/-- The underlying function `(toDomainCkHolderOfDiagonalL hk u).toAmbientFun` agrees a.e. on
`(-1, 1)` with `value u`. -/
theorem value_toDomainCkHolderOfDiagonalL_ae {k : ℕ} (hk : 2 ≤ k) (u : UniformH k (k : ℝ)) :
    (toDomainCkHolderOfDiagonalL hk u).toAmbientFun =ᵐ[
      volume.restrict (Ioo (-1 : ℝ) 1)] ⇑(value u) :=
  (value_toDomainCkHolderL_ae (k / 2 - 1) _).trans
    ((value_castUniformL_ae (by omega : k / 2 = k / 2 - 1 + 1) rfl _).trans
      (value_toUnweightedHalfL_ae k u))
/-- `toDomainCkHolderOfDiagonalL` is injective. -/
theorem toDomainCkHolderOfDiagonalL_injective {k : ℕ} (hk : 2 ≤ k) :
    Function.Injective (toDomainCkHolderOfDiagonalL hk) :=
  (toDomainCkHolderL_injective (k / 2 - 1)).comp
    ((castUniformL_injective (by omega : k / 2 = k / 2 - 1 + 1) rfl).comp
      (toUnweightedHalfL_injective k))

end HolderEmbedding

end UniformH

end WeightedSobolev

end
