module

public import PaperLib.Probability.RandomWalk.LevyWalkAsymptotics
public import PaperLib.Probability.RandomWalk.LevyWalk
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Three-Dimensional Isotropic Lévy Step Vectors and Coordinate Projections

This module develops the 3D Lebesgue density, moment and variance scaling, and exact marginal
coordinate-projection density for isotropic continuous truncated Lévy step vectors on
`EuclideanSpace ℝ (Fin 3)` under standard Lean axioms:

1. **Three-dimensional Lebesgue density** (`levyStepVectorDensity3D`,
   `levyStepVectorMeasure_eq_withDensity_3D`, `levyStepVectorDensity3D_antitone`): explicit
   spherically symmetric density on `EuclideanSpace ℝ (Fin 3)` and radial antitonicity for
   `0 ≤ μ`.
2. **Coordinate moments, variance, and exact marginal density**
   (`integral_coord_levyStepVectorMeasure_3D`, `integral_coord_sq_levyStepVectorMeasure_3D`,
   `variance_coord_levyStepVectorMeasure_3D`, `levyProjAbsDensity3D`,
   `map_abs_coord_levyStepVectorMeasure_3D_restrict_Ico`,
   `levyProjAbsDensity3D_bounds_of_le_half`): zero coordinate mean, exact coordinate variance
   `(1 / 3) * levyMoment μ lmax 2` with asymptotic scaling, and exact marginal density of `|v i|`
   on `[1, L)` via planar polar-coordinate integration.
3. **Concrete witness** (`levyStepVector3D_cauchy_witness`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Three-Dimensional Isotropic Lévy Step-Vector Density -/

section StepVector3D

/-- Lebesgue density of the 3D isotropic Lévy step-vector law on `EuclideanSpace ℝ (Fin 3)`,
taking value `⊤` at the origin and
`levyNormConst μ lmax / (4 * π * ‖v‖ ^ 2) * levyStepRawDensity μ lmax ‖v‖` away from `0`. -/
def levyStepVectorDensity3D (μ : ℝ) (lmax : ℝ≥0∞) (v : EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞ :=
  if v = 0 then ⊤
  else ENNReal.ofReal (levyNormConst μ lmax / (4 * Real.pi * ‖v‖ ^ 2)) *
    levyStepRawDensity μ lmax ‖v‖

/-- Definitional unfolding of `ProbabilityTheory.levyStepVectorDensity3D`. -/
theorem levyStepVectorDensity3D_def (μ : ℝ) (lmax : ℝ≥0∞) :
    levyStepVectorDensity3D μ lmax = fun v : EuclideanSpace ℝ (Fin 3) ↦
      if v = 0 then ⊤
      else ENNReal.ofReal (levyNormConst μ lmax / (4 * Real.pi * ‖v‖ ^ 2)) *
        levyStepRawDensity μ lmax ‖v‖ := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.levyStepVectorDensity3D`. -/
@[simp]
theorem levyStepVectorDensity3D_apply (μ : ℝ) (lmax : ℝ≥0∞) (v : EuclideanSpace ℝ (Fin 3)) :
    levyStepVectorDensity3D μ lmax v =
      if v = 0 then ⊤
      else ENNReal.ofReal (levyNormConst μ lmax / (4 * Real.pi * ‖v‖ ^ 2)) *
        levyStepRawDensity μ lmax ‖v‖ := (rfl)

/-- `levyStepVectorDensity3D μ lmax` is Borel measurable on `EuclideanSpace ℝ (Fin 3)`. -/
@[fun_prop]
theorem measurable_levyStepVectorDensity3D (μ : ℝ) (lmax : ℝ≥0∞) :
    Measurable (levyStepVectorDensity3D μ lmax) := by
  simp only [levyStepVectorDensity3D_def]
  refine Measurable.ite (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin 3))) measurable_const ?_
  refine (ENNReal.measurable_ofReal.comp ?_).mul
    ((measurable_levyStepRawDensity μ lmax).comp continuous_norm.measurable)
  exact measurable_const.div (measurable_const.mul (continuous_norm.measurable.pow_const 2))

private lemma toSphere_volume_univ_fin3 :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere Set.univ =
      ENNReal.ofReal (4 * Real.pi) := by
  rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
  congr 1
  have hGamma : Real.Gamma ((3 : ℝ) / 2) = (1 / 2 : ℝ) * √Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hpow : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * √Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hsqrt_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [Nat.cast_ofNat, hGamma, hpow]; field_simp [hsqrt_ne]; ring

/-- The 3D isotropic Lévy step-vector measure has Lebesgue density `levyStepVectorDensity3D`. -/
theorem levyStepVectorMeasure_eq_withDensity_3D (μ : ℝ) (lmax : ℝ≥0∞) :
    levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ lmax =
      volume.withDensity (levyStepVectorDensity3D μ lmax) := by
  have : SigmaFinite (levyStepLenMeasure μ lmax) := sigmaFinite_levyStepLenMeasure μ lmax
  have hscale : Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ ↦
      p.2 • (p.1 : EuclideanSpace ℝ (Fin 3))) :=
    continuous_snd.measurable.smul (continuous_subtype_val.comp continuous_fst).measurable
  refine Measure.ext fun s hs ↦ ?_
  rw [levyStepVectorMeasure_apply _ μ lmax hs, Measure.prod_apply (hscale hs),
    withDensity_apply _ hs, ← lintegral_indicator hs,
    TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
      ((measurable_levyStepVectorDensity3D μ lmax).indicator hs),
    TauCeti.Probability.uniformSphereMeasure_def, lintegral_smul_measure,
    toSphere_volume_univ_fin3, ← ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi),
    smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u ↦ ?_
  have hu_norm : ‖(u : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  let S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :=
    (fun p ↦ p.2 • (p.1 : EuclideanSpace ℝ (Fin 3))) ⁻¹' s
  let Su : Set ℝ := Prod.mk u ⁻¹' S
  have hslice_meas : MeasurableSet Su :=
    (hscale hs).preimage (measurable_const.prodMk measurable_id : Measurable fun r : ℝ ↦ (u, r))
  rw [levyStepLenMeasure_apply, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← setLIntegral_congr_fun measurableSet_Ioi (f := fun r ↦
      ENNReal.ofReal (4 * Real.pi)⁻¹ *
        S.indicator (fun p ↦ ENNReal.ofReal (levyNormConst μ lmax) *
          levyStepRawDensity μ lmax p.2) (u, r))]
  · rw [← lintegral_indicator hslice_meas]
    have hzero : ∫⁻ r in Set.Iic (0 : ℝ),
        Su.indicator (fun r ↦ ENNReal.ofReal (4 * Real.pi)⁻¹ *
          (ENNReal.ofReal (levyNormConst μ lmax) * levyStepRawDensity μ lmax r)) r = 0 := by
      refine (setLIntegral_congr_fun measurableSet_Iic fun r hr ↦ ?_).trans lintegral_zero
      have hr' : r ≤ 0 := hr
      by_cases hmem : r ∈ Su
      · rw [Set.indicator_of_mem hmem, levyStepRawDensity_apply,
          ite_eq_left_iff.mpr fun h ↦ False.elim (h hr'), mul_zero, mul_zero]
      · rw [Set.indicator_of_notMem hmem]
    rw [← setLIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      lintegral_union measurableSet_Ioi (Set.Iic_disjoint_Ioi le_rfl), hzero, zero_add]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    by_cases hmem : r ∈ Su
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (show (u, r) ∈ S from hmem)]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (show (u, r) ∉ S from hmem),
        mul_zero]
  · intro r hr
    have hr0 : 0 < r := hr
    have hru_norm : ‖r • (u : EuclideanSpace ℝ (Fin 3))‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le, hu_norm, mul_one]
    have hru_ne : r • (u : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
      intro h0; have := congrArg norm h0; rw [hru_norm, norm_zero] at this; exact hr0.ne' this
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2 := by
      rw [finrank_euclideanSpace_fin]
    dsimp only
    by_cases hmem : r • (u : EuclideanSpace ℝ (Fin 3)) ∈ s
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (show (u, r) ∈ S from hmem), hdim,
        levyStepVectorDensity3D_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hru_ne h),
        hru_norm, ← mul_assoc, ← mul_assoc]
      congr 1
      have hC_nn : 0 ≤ levyNormConst μ lmax := levyNormConst_nonneg _ _
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp [Real.pi_ne_zero, hr0.ne']
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (show (u, r) ∉ S from hmem),
        mul_zero, mul_zero]

private lemma levyStepRawDensity_antitoneOn_Ioi {μ : ℝ} (hμ : 0 ≤ μ) (lmax : ℝ≥0∞) :
    AntitoneOn (levyStepRawDensity μ lmax) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [levyStepRawDensity_apply, levyStepRawDensity_apply,
    ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hx h),
    ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hy h)]
  by_cases hy1 : y ≤ 1
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hy1),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h (hxy.trans hy1))]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hy1 h)]
    by_cases hx1 : x ≤ 1
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hx1)]
      split_ifs
      · exact ENNReal.ofReal_le_one.mpr
          (Real.rpow_le_one_of_one_le_of_nonpos (not_le.mp hy1).le (neg_nonpos.mpr hμ))
      · exact bot_le
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hx1 h)]
      split_ifs with hyl hxl
      · exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hx hxy (neg_nonpos.mpr hμ))
      · exact False.elim (hxl (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hxy) hyl))
      · exact bot_le
      · exact bot_le

/-- For `0 ≤ μ`, the 3D Lévy step-vector density is radially nonincreasing. -/
theorem levyStepVectorDensity3D_antitone {μ : ℝ} (hμ : 0 ≤ μ) (lmax : ℝ≥0∞) :
    ∀ ⦃x y : EuclideanSpace ℝ (Fin 3)⦄, ‖x‖ ≤ ‖y‖ →
      levyStepVectorDensity3D μ lmax y ≤ levyStepVectorDensity3D μ lmax x := by
  intro x y hxy
  rw [levyStepVectorDensity3D_apply, levyStepVectorDensity3D_apply]
  by_cases hx : x = 0
  · simp [hx]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le hx_pos hxy
    have hy : y ≠ 0 := norm_pos_iff.mp hy_pos
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hy h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hx h)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
      (levyStepRawDensity_antitoneOn_Ioi hμ lmax hx_pos hy_pos hxy)
    exact div_le_div_of_nonneg_left (levyNormConst_nonneg _ _) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx_pos.le hxy 2) (by positivity))

/-! ### 2. Coordinate Moments, Variance, and Exact Marginal Projection Density -/

/-- Every coordinate projection of `levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ lmax` has
zero mean by negation symmetry. -/
theorem integral_coord_levyStepVectorMeasure_3D (μ : ℝ) (lmax : ℝ≥0∞) (i : Fin 3) :
    ∫ v : EuclideanSpace ℝ (Fin 3), v i ∂(levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ lmax) =
      0 := by
  have hmp : MeasurePreserving (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin 3)))
      (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ lmax)
      (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ lmax) :=
    ⟨(MeasurableEquiv.neg _).measurable, map_neg_levyStepVectorMeasure _ μ lmax⟩
  have hsym : (∫ v : EuclideanSpace ℝ (Fin 3), v i
        ∂(levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ lmax)) =
      -(∫ v : EuclideanSpace ℝ (Fin 3), v i
        ∂(levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ lmax)) := by
    calc ∫ v, v i ∂(levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ lmax)
        = ∫ v, (-v) i ∂(levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ lmax) :=
          (hmp.integral_comp' (g := fun v : EuclideanSpace ℝ (Fin 3) ↦ v i)).symm
      _ = ∫ v, -(v i) ∂(levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ lmax) := by simp
      _ = -(∫ v, v i ∂(levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ lmax)) := integral_neg _
  linarith

private lemma memLp_coord_levyStepVectorMeasure_3D {μ L : ℝ} (hμ : 1 < μ) (hL : 1 < L) (i : Fin 3) :
    MemLp (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) 2
      (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ (ENNReal.ofReal L)) := by
  have : IsProbabilityMeasure
      (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ (ENNReal.ofReal L)) :=
    isProbabilityMeasure_levyStepVectorMeasure hμ (ENNReal.ofReal L)
  have h1L : (1 : ℝ≥0∞) < ENNReal.ofReal L := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hL
  have hae_norm : ∀ᵐ v ∂(levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ (ENNReal.ofReal L)),
      ENNReal.ofReal ‖v‖ < ENNReal.ofReal L := by
    have h := ae_ofReal_lt_levyStepLenMeasure μ h1L
    rw [← map_norm_levyStepVectorMeasure (E := EuclideanSpace ℝ (Fin 3)) μ (ENNReal.ofReal L)] at h
    exact ae_of_ae_map continuous_norm.measurable.aemeasurable h
  refine MemLp.of_bound ((EuclideanSpace.proj i).continuous.aestronglyMeasurable) L ?_
  filter_upwards [hae_norm] with v hv
  exact (PiLp.norm_apply_le v i).trans ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hv).le

/-- Exact coordinate second moment `(1 / 3) * levyMoment μ (ENNReal.ofReal L) 2` for the 3D
isotropic truncated Lévy step-vector law. -/
theorem integral_coord_sq_levyStepVectorMeasure_3D {μ L : ℝ} (hμ : 1 < μ) (hL : 1 < L)
    (i : Fin 3) :
    ∫ v : EuclideanSpace ℝ (Fin 3), (v i) ^ 2
        ∂(levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ (ENNReal.ofReal L)) =
      (1 / 3 : ℝ) * levyMoment μ (ENNReal.ofReal L) 2 := by
  let ν := levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ (ENNReal.ofReal L)
  have heq_coord : ∀ j : Fin 3, ∫ v : EuclideanSpace ℝ (Fin 3), (v j) ^ 2 ∂ν =
      ∫ v : EuclideanSpace ℝ (Fin 3), (v i) ^ 2 ∂ν := by
    intro j
    let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
    have hmp : MeasurePreserving e.toHomeomorph.toMeasurableEquiv ν ν :=
      ⟨e.continuous.measurable,
        map_levyStepVectorMeasure_linearIsometryEquiv e μ (ENNReal.ofReal L)⟩
    calc ∫ v, (v j) ^ 2 ∂ν = ∫ v, (e v j) ^ 2 ∂ν :=
          (hmp.integral_comp' (g := fun v : EuclideanSpace ℝ (Fin 3) ↦ (v j) ^ 2)).symm
      _ = ∫ v, (v i) ^ 2 ∂ν := integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by
          simp [e, LinearIsometryEquiv.piLpCongrLeft_apply])
  have hint : ∀ j : Fin 3, Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ (v j) ^ 2) ν :=
    fun j ↦ (memLp_coord_levyStepVectorMeasure_3D hμ hL j).integrable_sq
  have h01 : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ (v 0) ^ 2 + (v 1) ^ 2) ν :=
    (hint 0).add (hint 1)
  have hnorm_sq : (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ ^ 2) =
      fun v ↦ (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
    ext v; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
  have hsum : (∫ v, (v 0) ^ 2 ∂ν) + (∫ v, (v 1) ^ 2 ∂ν) + (∫ v, (v 2) ^ 2 ∂ν) =
      levyMoment μ (ENNReal.ofReal L) 2 := by
    rw [← integral_add (hint 0) (hint 1), ← integral_add h01 (hint 2), ← hnorm_sq, levyMoment_def,
      ← map_norm_levyStepVectorMeasure (E := EuclideanSpace ℝ (Fin 3)) μ (ENNReal.ofReal L),
      integral_map continuous_norm.measurable.aemeasurable (continuous_pow 2).aestronglyMeasurable]
  rw [heq_coord 0, heq_coord 1, heq_coord 2] at hsum; linarith

/-- Exact coordinate variance `(1 / 3) * levyMoment μ (ENNReal.ofReal L) 2` for the 3D isotropic
truncated Lévy step-vector law. -/
theorem variance_coord_levyStepVectorMeasure_3D {μ L : ℝ} (hμ : 1 < μ) (hL : 1 < L) (i : Fin 3) :
    variance (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i)
        (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ (ENNReal.ofReal L)) =
      (1 / 3 : ℝ) * levyMoment μ (ENNReal.ofReal L) 2 := by
  have : IsProbabilityMeasure
      (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ (ENNReal.ofReal L)) :=
    isProbabilityMeasure_levyStepVectorMeasure hμ (ENNReal.ofReal L)
  rw [variance_eq_sub (memLp_coord_levyStepVectorMeasure_3D hμ hL i),
    integral_coord_levyStepVectorMeasure_3D]
  simpa [Pi.pow_apply] using integral_coord_sq_levyStepVectorMeasure_3D hμ hL i

/-- Asymptotic scaling `Θ(L ^ (3 - μ))` of the 3D coordinate variance for `1 < μ < 3`. -/
theorem variance_coord_levyStepVectorMeasure_3D_asymptotic_of_lt_three {μ : ℝ} (hμ1 : 1 < μ)
    (hμ3 : μ < 3) (i : Fin 3) :
    ∃ c₁ c₂ L₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 1 < L₀ ∧
      ∀ L ≥ L₀,
        c₁ * L ^ (3 - μ) ≤ variance (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i)
          (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ (ENNReal.ofReal L)) ∧
        variance (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i)
          (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ (ENNReal.ofReal L)) ≤
          c₂ * L ^ (3 - μ) := by
  obtain ⟨a₁, a₂, L₀, ha₁, ha₂, hL₀, hM₂⟩ := levySecondMoment_asymptotic_of_lt_three hμ1 hμ3
  refine ⟨a₁ / 3, a₂ / 3, L₀, by positivity, by positivity, hL₀, fun L hL ↦ ?_⟩
  rw [variance_coord_levyStepVectorMeasure_3D hμ1 (lt_of_lt_of_le hL₀ hL) i]
  obtain ⟨hlo, hhi⟩ := hM₂ L hL; exact ⟨by linarith, by linarith⟩

/-- Asymptotic scaling `Θ(Real.log L)` of the 3D coordinate variance for `μ = 3`. -/
theorem variance_coord_levyStepVectorMeasure_3D_three_asymptotic (i : Fin 3) :
    ∃ c₁ c₂ L₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 1 < L₀ ∧
      ∀ L ≥ L₀,
        c₁ * Real.log L ≤ variance (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i)
          (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) 3 (ENNReal.ofReal L)) ∧
        variance (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i)
          (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) 3 (ENNReal.ofReal L)) ≤
          c₂ * Real.log L := by
  obtain ⟨a₁, a₂, L₀, ha₁, ha₂, hL₀, hM₂⟩ := levySecondMoment_three_asymptotic
  refine ⟨a₁ / 3, a₂ / 3, L₀, by positivity, by positivity, hL₀, fun L hL ↦ ?_⟩
  rw [variance_coord_levyStepVectorMeasure_3D (by norm_num : (1 : ℝ) < 3)
    (lt_of_lt_of_le hL₀ hL) i]
  obtain ⟨hlo, hhi⟩ := hM₂ L hL; exact ⟨by linarith, by linarith⟩

/-- Exact marginal Lebesgue density of `|v i|` on `[1, L)` for a 3D isotropic truncated Lévy
step vector with exponent `μ` and cutoff `L`, vanishing outside `[1, L)`. -/
def levyProjAbsDensity3D (μ L t : ℝ) : ℝ :=
  if 1 ≤ t ∧ t < L then
    (levyNormConst μ (ENNReal.ofReal L) / μ) * (t ^ (-μ) - L ^ (-μ))
  else 0

/-- Definitional unfolding of `ProbabilityTheory.levyProjAbsDensity3D`. -/
theorem levyProjAbsDensity3D_def (μ L : ℝ) :
    levyProjAbsDensity3D μ L = fun t ↦
      if 1 ≤ t ∧ t < L then
        (levyNormConst μ (ENNReal.ofReal L) / μ) * (t ^ (-μ) - L ^ (-μ))
      else 0 := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.levyProjAbsDensity3D`. -/
@[simp]
theorem levyProjAbsDensity3D_apply (μ L t : ℝ) :
    levyProjAbsDensity3D μ L t =
      if 1 ≤ t ∧ t < L then
        (levyNormConst μ (ENNReal.ofReal L) / μ) * (t ^ (-μ) - L ^ (-μ))
      else 0 := (rfl)

/-- `levyProjAbsDensity3D μ L` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_levyProjAbsDensity3D (μ L : ℝ) : Measurable (levyProjAbsDensity3D μ L) := by
  simp only [levyProjAbsDensity3D_def]
  refine Measurable.ite (measurableSet_Ico (a := (1 : ℝ)) (b := L)) ?_ measurable_const
  exact measurable_const.mul ((measurable_id.pow_const (-μ)).sub measurable_const)

private lemma intervalIntegral_radial_proj_3D {μ L t : ℝ} (hμ : 0 < μ) (ht1 : 1 ≤ t) (htL : t < L) :
    ∫ ρ in (0 : ℝ)..√(L ^ 2 - t ^ 2), ρ * (t ^ 2 + ρ ^ 2) ^ (-(μ + 2) / 2) =
      (1 / μ) * (t ^ (-μ) - L ^ (-μ)) := by
  have ht0 : 0 < t := by linarith
  have hL0 : 0 < L := by linarith
  have hsub_pos : 0 < L ^ 2 - t ^ 2 := by nlinarith
  let R : ℝ := √(L ^ 2 - t ^ 2)
  let F : ℝ → ℝ := fun ρ ↦ -(1 / μ) * (t ^ 2 + ρ ^ 2) ^ (-μ / 2)
  have hderiv : ∀ ρ ∈ Set.uIcc (0 : ℝ) R,
      HasDerivAt F (ρ * (t ^ 2 + ρ ^ 2) ^ (-(μ + 2) / 2)) ρ := by
    intro ρ _
    have hbase : 0 < t ^ 2 + ρ ^ 2 := by positivity
    have h1 : HasDerivAt (fun x : ℝ ↦ t ^ 2 + x ^ 2) (2 * ρ) ρ := by
      simpa using (hasDerivAt_pow 2 ρ).const_add (t ^ 2)
    have h2 := (h1.rpow_const (p := -μ / 2) (Or.inl hbase.ne')).const_mul (-(1 / μ))
    convert h2 using 1
    rw [show -μ / 2 - 1 = -(μ + 2) / 2 by ring]; field_simp [hμ.ne']
  have hcont : ContinuousOn (fun ρ : ℝ ↦ ρ * (t ^ 2 + ρ ^ 2) ^ (-(μ + 2) / 2))
      (Set.uIcc (0 : ℝ) R) :=
    continuousOn_id.mul (ContinuousOn.rpow_const (continuousOn_const.add (continuousOn_id.pow 2))
      fun ρ _ ↦ Or.inl (by positivity))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hsqR : t ^ 2 + R ^ 2 = L ^ 2 := by dsimp only [R]; rw [Real.sq_sqrt hsub_pos.le]; ring
  have hpow_t : (t ^ 2) ^ (-μ / 2) = t ^ (-μ) := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le]; congr 1; ring
  have hpow_L : (L ^ 2) ^ (-μ / 2) = L ^ (-μ) := by
    rw [← Real.rpow_natCast L 2, ← Real.rpow_mul hL0.le]; congr 1; ring
  dsimp only [F]; rw [hsqR, hpow_L, zero_pow two_ne_zero, add_zero, hpow_t]; ring

private lemma lintegral_plane_slice_3D {μ L x : ℝ} (hμ : 1 < μ) (hx1 : 1 ≤ |x|) (hxL : |x| < L) :
    ∫⁻ p : ℝ × ℝ, levyStepVectorDensity3D μ (ENNReal.ofReal L) (WithLp.toLp 2 ![x, p.1, p.2]) =
      ENNReal.ofReal ((1 / 2 : ℝ) * levyProjAbsDensity3D μ L |x|) := by
  have ht0 : 0 < |x| := by linarith
  have hL0 : 0 < L := by linarith
  have hμ0 : 0 < μ := by linarith
  have hsub_pos : 0 < L ^ 2 - |x| ^ 2 := by nlinarith
  let R : ℝ := √(L ^ 2 - |x| ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hsub_pos
  let g : ℝ → ℝ≥0∞ := fun ρ ↦
    if ρ < R then
      ENNReal.ofReal (levyNormConst μ (ENNReal.ofReal L) / (4 * Real.pi)) *
        ENNReal.ofReal (ρ * (|x| ^ 2 + ρ ^ 2) ^ (-(μ + 2) / 2))
    else 0
  have hg_meas : Measurable g :=
    Measurable.ite measurableSet_Iio
      (measurable_const.mul (ENNReal.measurable_ofReal.comp
        (measurable_id.mul ((measurable_const.add (measurable_id.pow_const 2)).pow_const _))))
      measurable_const
  rw [← lintegral_comp_polarCoord_symm (fun p : ℝ × ℝ ↦
      levyStepVectorDensity3D μ (ENNReal.ofReal L) (WithLp.toLp 2 ![x, p.1, p.2])),
    polarCoord_target]
  have hcongr : Set.EqOn
      (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1 •
        levyStepVectorDensity3D μ (ENNReal.ofReal L)
          (WithLp.toLp 2 ![x, (polarCoord.symm q).1, (polarCoord.symm q).2]))
      (fun q : ℝ × ℝ ↦ g q.1) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    intro q hq
    have hρ0 : 0 < q.1 := hq.1
    set v : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![x, (polarCoord.symm q).1, (polarCoord.symm q).2]
    have hv_sq : ‖v‖ ^ 2 = |x| ^ 2 + q.1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        polarCoord_symm_apply, Real.norm_eq_abs, sq_abs]
      nlinarith [Real.cos_sq_add_sin_sq q.2, sq_abs x]
    have hv_norm : ‖v‖ = √(|x| ^ 2 + q.1 ^ 2) := by rw [← Real.sqrt_sq (norm_nonneg v), hv_sq]
    have hv_gt1 : 1 < ‖v‖ := by
      rw [hv_norm, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by nlinarith)
    have hv_ne : v ≠ 0 := norm_pos_iff.mp (by linarith)
    have hlt_iff : ENNReal.ofReal ‖v‖ < ENNReal.ofReal L ↔ q.1 < R := by
      rw [ENNReal.ofReal_lt_ofReal_iff hL0]
      constructor
      · intro h
        have hsq : |x| ^ 2 + q.1 ^ 2 < L ^ 2 := by nlinarith [hv_sq, norm_nonneg v]
        rw [show R = √(L ^ 2 - |x| ^ 2) from rfl, ← Real.sqrt_sq hρ0.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
      · intro h
        have h1 : q.1 ^ 2 < R ^ 2 := by nlinarith [hR_pos, hρ0]
        rw [show R ^ 2 = L ^ 2 - |x| ^ 2 from Real.sq_sqrt hsub_pos.le] at h1
        nlinarith [hv_sq, norm_nonneg v]
    change ENNReal.ofReal q.1 • levyStepVectorDensity3D μ (ENNReal.ofReal L) v = g q.1
    rw [smul_eq_mul, levyStepVectorDensity3D_apply,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hv_ne h), levyStepRawDensity_apply,
      ite_eq_right_iff.mpr fun h ↦ False.elim (by linarith),
      ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hv_gt1 h)]
    dsimp only [g]
    by_cases hqR : q.1 < R
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (hlt_iff.mpr hqR)),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hqR)]
      have hbase : 0 < |x| ^ 2 + q.1 ^ 2 := by positivity
      have hC_nn : 0 ≤ levyNormConst μ (ENNReal.ofReal L) := levyNormConst_nonneg _ _
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hρ0.le,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hrpow : ‖v‖ ^ (-μ) = (|x| ^ 2 + q.1 ^ 2) ^ (-μ / 2) := by
        rw [hv_norm, Real.sqrt_eq_rpow, ← Real.rpow_mul hbase.le]; congr 1; ring
      have hdiv : (|x| ^ 2 + q.1 ^ 2) ^ (-μ / 2) / (|x| ^ 2 + q.1 ^ 2) =
          (|x| ^ 2 + q.1 ^ 2) ^ (-(μ + 2) / 2) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hbase]; congr 1; ring
      rw [hv_sq, hrpow]
      calc q.1 * (levyNormConst μ (ENNReal.ofReal L) / (4 * Real.pi * (|x| ^ 2 + q.1 ^ 2)) *
              (|x| ^ 2 + q.1 ^ 2) ^ (-μ / 2))
          = (levyNormConst μ (ENNReal.ofReal L) / (4 * Real.pi)) *
              (q.1 * ((|x| ^ 2 + q.1 ^ 2) ^ (-μ / 2) / (|x| ^ 2 + q.1 ^ 2))) := by
                field_simp [Real.pi_ne_zero, hbase.ne']
        _ = levyNormConst μ (ENNReal.ofReal L) / (4 * Real.pi) *
              (q.1 * (|x| ^ 2 + q.1 ^ 2) ^ (-(μ + 2) / 2)) := by rw [hdiv]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hqR (hlt_iff.mp h)),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hqR h), mul_zero, mul_zero]
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr,
    Measure.volume_eq_prod ℝ ℝ,
    setLIntegral_prod (fun q : ℝ × ℝ ↦ g q.1) (hg_meas.comp measurable_fst).aemeasurable]
  simp_rw [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add,
    show Real.pi + Real.pi = 2 * Real.pi by ring, lintegral_mul_const _ hg_meas]
  have hIoi : ∫⁻ ρ in Set.Ioi (0 : ℝ), g ρ =
      ENNReal.ofReal (levyNormConst μ (ENNReal.ofReal L) / (4 * Real.pi)) *
        ENNReal.ofReal ((1 / μ) * (|x| ^ (-μ) - L ^ (-μ))) := by
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioo 0 R ∪ Set.Ici R := by
      ext ρ; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
      exact ⟨fun h ↦ (lt_or_ge ρ R).imp (fun hlt ↦ ⟨h, hlt⟩) id,
        fun h ↦ h.elim And.left (lt_of_lt_of_le hR_pos)⟩
    have hIci : ∫⁻ ρ in Set.Ici R, g ρ = 0 :=
      (setLIntegral_congr_fun measurableSet_Ici fun ρ hρ ↦ by simp [g, not_lt.mpr hρ]).trans
        lintegral_zero
    have hIoo : ∫⁻ ρ in Set.Ioo (0 : ℝ) R, g ρ =
        ENNReal.ofReal (levyNormConst μ (ENNReal.ofReal L) / (4 * Real.pi)) *
          ∫⁻ ρ in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (ρ * (|x| ^ 2 + ρ ^ 2) ^ (-(μ + 2) / 2)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ by simp [g, hρ.2]
    have hint : IntegrableOn (fun ρ : ℝ ↦ ρ * (|x| ^ 2 + ρ ^ 2) ^ (-(μ + 2) / 2)) (Set.Ioo 0 R) :=
      (continuousOn_id.mul (ContinuousOn.rpow_const
        (continuousOn_const.add (continuousOn_id.pow 2))
        fun ρ _ ↦ Or.inl (show |x| ^ 2 + ρ ^ 2 ≠ 0 by positivity))).integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) R)]
        fun ρ : ℝ ↦ ρ * (|x| ^ 2 + ρ ^ 2) ^ (-(μ + 2) / 2) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
      exact mul_nonneg hρ.1.le (Real.rpow_nonneg (by positivity) _)
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) R) (Set.Ici R) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h1.2 h2
    rw [hsplit, lintegral_union measurableSet_Ici hdisj,
      hIci, add_zero, hIoo, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR_pos.le,
      intervalIntegral_radial_proj_3D hμ0 hx1 hxL]
  have hpow_le : L ^ (-μ) ≤ |x| ^ (-μ) := Real.rpow_le_rpow_of_nonpos ht0 hxL.le (by linarith)
  have hC_nn : 0 ≤ levyNormConst μ (ENNReal.ofReal L) := levyNormConst_nonneg _ _
  rw [hIoi, mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (by linarith)),
    ← ENNReal.ofReal_mul (div_nonneg hC_nn (by positivity)), levyProjAbsDensity3D_apply,
    ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hx1, hxL⟩)]
  congr 1; field_simp [Real.pi_ne_zero, hμ0.ne']; ring

private lemma measurable_toLp_fin3 :
    Measurable (fun q : ℝ × (ℝ × ℝ) ↦
      (WithLp.toLp 2 ![q.1, q.2.1, q.2.2] : EuclideanSpace ℝ (Fin 3))) := by
  have hpi : Measurable (fun q : ℝ × (ℝ × ℝ) ↦ (![q.1, q.2.1, q.2.2] : Fin 3 → ℝ)) :=
    measurable_pi_iff.mpr fun k ↦ by
      fin_cases k
      · exact measurable_fst
      · exact measurable_fst.comp measurable_snd
      · exact measurable_snd.comp measurable_snd
  exact (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp hpi

private lemma lintegral_euc3_eq_prod (f : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ v : EuclideanSpace ℝ (Fin 3), f v =
      ∫⁻ q : ℝ × (ℝ × ℝ), f (WithLp.toLp 2 ![q.1, q.2.1, q.2.2]) := by
  have h1 : (volume : Measure (EuclideanSpace ℝ (Fin 3))) =
      Measure.map (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm.map_eq.symm
  have h2 : (volume : Measure (Fin 3 → ℝ)) =
      Measure.map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
        (volume.prod volume) :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm.map_eq.symm
  have h3 : (volume : Measure (Fin 2 → ℝ)) =
      Measure.map (MeasurableEquiv.finTwoArrow (α := ℝ)).symm (volume.prod volume) :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm.map_eq.symm
  have hf1 : Measurable (fun a : Fin 3 → ℝ ↦ f (MeasurableEquiv.toLp 2 (Fin 3 → ℝ) a)) :=
    hf.comp (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable
  have hf2 : Measurable (fun p : ℝ × (Fin 2 → ℝ) ↦
      f (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm p))) :=
    hf1.comp (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm.measurable
  have hfq : Measurable (fun q : ℝ × (ℝ × ℝ) ↦ f (WithLp.toLp 2 ![q.1, q.2.1, q.2.2])) :=
    hf.comp measurable_toLp_fin3
  rw [h1, lintegral_map hf (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable, h2,
    lintegral_map hf1 (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm.measurable,
    lintegral_prod _ hf2.aemeasurable, Measure.volume_eq_prod ℝ (ℝ × ℝ),
    lintegral_prod _ hfq.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  have hf2x : Measurable (fun y : Fin 2 → ℝ ↦
      f (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm (x, y)))) :=
    hf2.comp (measurable_const.prodMk measurable_id)
  rw [h3, lintegral_map hf2x (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurable,
    Measure.volume_eq_prod ℝ ℝ]
  exact lintegral_congr fun p ↦ congrArg f (by ext k; fin_cases k <;> rfl)

/-- Exact marginal probability of `|v i| ∈ s` for any measurable `s ⊆ [1, L)` under the 3D
isotropic truncated Lévy step-vector law. -/
theorem map_abs_coord_levyStepVectorMeasure_3D_apply_of_subset_Ico {μ L : ℝ} (hμ : 1 < μ)
    (i : Fin 3) {s : Set ℝ} (hs : MeasurableSet s) (hs_sub : s ⊆ Set.Ico 1 L) :
    ((levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ (ENNReal.ofReal L)).map
      (fun v : EuclideanSpace ℝ (Fin 3) ↦ |v i|)) s =
    ∫⁻ t in s, ENNReal.ofReal (levyProjAbsDensity3D μ L t) := by
  have hmeas0 : Measurable (fun v : EuclideanSpace ℝ (Fin 3) ↦ |v 0|) :=
    continuous_abs.measurable.comp (EuclideanSpace.proj 0).continuous.measurable
  have hmeasi : Measurable (fun v : EuclideanSpace ℝ (Fin 3) ↦ |v i|) :=
    continuous_abs.measurable.comp (EuclideanSpace.proj i).continuous.measurable
  have hperm : (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ (ENNReal.ofReal L)).map
      (fun v : EuclideanSpace ℝ (Fin 3) ↦ |v i|) =
      (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ (ENNReal.ofReal L)).map
        (fun v : EuclideanSpace ℝ (Fin 3) ↦ |v 0|) := by
    let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 i)
    nth_rw 1 [← map_levyStepVectorMeasure_linearIsometryEquiv e μ (ENNReal.ofReal L)]
    rw [Measure.map_map hmeasi e.continuous.measurable]
    congr 1; ext v; simp [e, LinearIsometryEquiv.piLpCongrLeft_apply]
  rw [hperm, Measure.map_apply hmeas0 hs, levyStepVectorMeasure_eq_withDensity_3D,
    withDensity_apply _ (hmeas0 hs), ← lintegral_indicator (hmeas0 hs),
    lintegral_euc3_eq_prod _ ((measurable_levyStepVectorDensity3D μ (ENNReal.ofReal L)).indicator
      (hmeas0 hs))]
  have hcomp : ∀ q : ℝ × (ℝ × ℝ),
      ((fun v : EuclideanSpace ℝ (Fin 3) ↦ |v 0|) ⁻¹' s).indicator
        (levyStepVectorDensity3D μ (ENNReal.ofReal L)) (WithLp.toLp 2 ![q.1, q.2.1, q.2.2]) =
      ((abs ⁻¹' s) ×ˢ (Set.univ : Set (ℝ × ℝ))).indicator
        (fun q' : ℝ × (ℝ × ℝ) ↦
          levyStepVectorDensity3D μ (ENNReal.ofReal L) (WithLp.toLp 2 ![q'.1, q'.2.1, q'.2.2])) q :=
    fun ⟨x, p⟩ ↦ by by_cases hx : |x| ∈ s <;> simp [hx]
  simp_rw [hcomp]
  have hmeas_abs : MeasurableSet (abs ⁻¹' s : Set ℝ) := continuous_abs.measurable hs
  have hfd : Measurable (fun q : ℝ × (ℝ × ℝ) ↦
      levyStepVectorDensity3D μ (ENNReal.ofReal L) (WithLp.toLp 2 ![q.1, q.2.1, q.2.2])) :=
    (measurable_levyStepVectorDensity3D μ (ENNReal.ofReal L)).comp measurable_toLp_fin3
  rw [lintegral_indicator (hmeas_abs.prod MeasurableSet.univ), Measure.volume_eq_prod ℝ (ℝ × ℝ),
    setLIntegral_prod _ hfd.aemeasurable]
  simp_rw [setLIntegral_univ]
  rw [setLIntegral_congr_fun hmeas_abs
    (fun x hx ↦ lintegral_plane_slice_3D hμ (hs_sub hx).1 (hs_sub hx).2)]
  have hsplit : (abs ⁻¹' s : Set ℝ) = s ∪ Neg.neg ⁻¹' s := by
    ext x; simp only [Set.mem_preimage, Set.mem_union]
    constructor
    · intro hx; rcases le_total 0 x with h0 | h0
      · exact Or.inl (by rwa [abs_of_nonneg h0] at hx)
      · exact Or.inr (by rwa [abs_of_nonpos h0] at hx)
    · rintro (hx | hx)
      · have h1 : 1 ≤ x := (hs_sub hx).1; rwa [abs_of_nonneg (by linarith)]
      · have h1 : 1 ≤ -x := (hs_sub hx).1; rwa [abs_of_nonpos (by linarith)]
  have hdisj : Disjoint s (Neg.neg ⁻¹' s) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [(hs_sub hx1).1, (hs_sub hx2).1]
  have hneg : ∫⁻ x in Neg.neg ⁻¹' s,
        ENNReal.ofReal ((1 / 2 : ℝ) * levyProjAbsDensity3D μ L |x|) =
      ∫⁻ x in s, ENNReal.ofReal ((1 / 2 : ℝ) * levyProjAbsDensity3D μ L x) := by
    rw [← lintegral_indicator (continuous_neg.measurable hs),
      ← (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding]
    have hcongr' : (fun x : ℝ ↦ (Neg.neg ⁻¹' s).indicator
        (fun y ↦ ENNReal.ofReal ((1 / 2 : ℝ) * levyProjAbsDensity3D μ L |y|)) (-x)) =
        s.indicator (fun x ↦ ENNReal.ofReal ((1 / 2 : ℝ) * levyProjAbsDensity3D μ L x)) := by
      ext x
      have hneg_mem : (-x ∈ Neg.neg ⁻¹' s) ↔ (x ∈ s) := by simp
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem (hneg_mem.mpr hx), Set.indicator_of_mem hx, abs_neg,
          abs_of_nonneg (by linarith [(hs_sub hx).1])]
      · rw [Set.indicator_of_notMem (mt hneg_mem.mp hx), Set.indicator_of_notMem hx]
    rw [hcongr', lintegral_indicator hs]
  have hpos : ∫⁻ x in s, ENNReal.ofReal ((1 / 2 : ℝ) * levyProjAbsDensity3D μ L |x|) =
      ∫⁻ x in s, ENNReal.ofReal ((1 / 2 : ℝ) * levyProjAbsDensity3D μ L x) :=
    setLIntegral_congr_fun hs fun x hx ↦ by rw [abs_of_nonneg (by linarith [(hs_sub hx).1])]
  have hmeas_half : Measurable (fun x : ℝ ↦
      ENNReal.ofReal ((1 / 2 : ℝ) * levyProjAbsDensity3D μ L x)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_levyProjAbsDensity3D μ L))
  rw [hsplit, lintegral_union (continuous_neg.measurable hs) hdisj, hpos, hneg,
    ← lintegral_add_left hmeas_half]
  refine setLIntegral_congr_fun hs fun x hx ↦ ?_
  have hnn : 0 ≤ levyProjAbsDensity3D μ L x := by
    obtain ⟨hx1, hxL⟩ := hs_sub hx
    rw [levyProjAbsDensity3D_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hx1, hxL⟩)]
    have hpow : L ^ (-μ) ≤ x ^ (-μ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hxL.le (by linarith)
    exact mul_nonneg (div_nonneg (levyNormConst_nonneg _ _) (by linarith)) (by linarith)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- Restriction of the pushed-forward law of `|v i|` to `[1, L)` equals Lebesgue measure with
density `levyProjAbsDensity3D μ L`. -/
theorem map_abs_coord_levyStepVectorMeasure_3D_restrict_Ico {μ L : ℝ} (hμ : 1 < μ) (i : Fin 3) :
    ((levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ (ENNReal.ofReal L)).map
      (fun v : EuclideanSpace ℝ (Fin 3) ↦ |v i|)).restrict (Set.Ico 1 L) =
    volume.withDensity (fun t ↦ ENNReal.ofReal (levyProjAbsDensity3D μ L t)) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.restrict_apply hs,
    map_abs_coord_levyStepVectorMeasure_3D_apply_of_subset_Ico hμ i (hs.inter measurableSet_Ico)
      Set.inter_subset_right,
    withDensity_apply _ hs]
  have hzero : ∫⁻ t in s \ Set.Ico 1 L, ENNReal.ofReal (levyProjAbsDensity3D μ L t) = 0 := by
    refine (setLIntegral_congr_fun (hs.diff measurableSet_Ico) fun t ht ↦ ?_).trans lintegral_zero
    have hnot : ¬ (1 ≤ t ∧ t < L) := ht.2
    rw [levyProjAbsDensity3D_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h),
      ENNReal.ofReal_zero]
  have hdisj : Disjoint (s ∩ Set.Ico 1 L) (s \ Set.Ico 1 L) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  nth_rw 2 [← Set.inter_union_sdiff s (Set.Ico 1 L)]
  rw [lintegral_union (hs.diff measurableSet_Ico) hdisj, hzero, add_zero]

/-- Power-law upper bound on `levyProjAbsDensity3D μ L t` for all `t ∈ [1, L)`. -/
theorem levyProjAbsDensity3D_le {μ L t : ℝ} (hμ : 0 < μ) (ht1 : 1 ≤ t) (htL : t < L) :
    levyProjAbsDensity3D μ L t ≤ (levyNormConst μ (ENNReal.ofReal L) / μ) * t ^ (-μ) := by
  rw [levyProjAbsDensity3D_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨ht1, htL⟩)]
  have hL_nn : 0 ≤ L ^ (-μ) := Real.rpow_nonneg (by linarith) _
  exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (levyNormConst_nonneg _ _) hμ.le)

/-- Two-sided power-law bounds `Θ(t ^ (-μ))` on `levyProjAbsDensity3D μ L t` for
`t ∈ [1, L / 2]`. -/
theorem levyProjAbsDensity3D_bounds_of_le_half {μ L t : ℝ} (hμ : 0 < μ) (ht1 : 1 ≤ t)
    (htL : t ≤ L / 2) :
    (levyNormConst μ (ENNReal.ofReal L) / μ) * (1 - (2 : ℝ) ^ (-μ)) * t ^ (-μ) ≤
      levyProjAbsDensity3D μ L t ∧
    levyProjAbsDensity3D μ L t ≤ (levyNormConst μ (ENNReal.ofReal L) / μ) * t ^ (-μ) := by
  have ht_lt : t < L := by linarith
  refine ⟨?_, levyProjAbsDensity3D_le hμ ht1 ht_lt⟩
  rw [levyProjAbsDensity3D_apply,
    ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨ht1, ht_lt⟩), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (levyNormConst_nonneg _ _) hμ.le)
  have hpow : L ^ (-μ) ≤ (2 : ℝ) ^ (-μ) * t ^ (-μ) := by
    calc L ^ (-μ) ≤ (2 * t) ^ (-μ) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (neg_nonpos.mpr hμ.le)
      _ = (2 : ℝ) ^ (-μ) * t ^ (-μ) := Real.mul_rpow zero_le_two (by linarith)
  linarith

end StepVector3D

/-! ### 3. Concrete Witness -/

section Witnesses

/-- Concrete closed-form witness in 3D at `μ = 2`: verifies `levyProjAbsDensity3D 2 2 1 = 1 / 4`,
`levyProjAbsDensity3D 2 4 2 = 3 / 56`, and coordinate variance `8 / 27` at `L = 2`. -/
theorem levyStepVector3D_cauchy_witness :
    levyProjAbsDensity3D 2 2 1 = 1 / 4 ∧
    levyProjAbsDensity3D 2 4 2 = 3 / 56 ∧
    variance (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0)
      (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) 2 (ENNReal.ofReal 2)) = 8 / 27 := by
  have hC2 : levyNormConst 2 (ENNReal.ofReal 2) = 2 / 3 := by
    rw [levyNormConst_ofReal_eq one_lt_two one_lt_two,
      show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]; norm_num
  have hC4 : levyNormConst 2 (ENNReal.ofReal 4) = 4 / 7 := by
    rw [levyNormConst_ofReal_eq (by norm_num : (1 : ℝ) < 4) one_lt_two,
      show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]; norm_num
  have hproj1 : levyProjAbsDensity3D 2 2 1 = 1 / 4 := by
    rw [levyProjAbsDensity3D_apply,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨le_rfl, one_lt_two⟩),
      hC2, Real.one_rpow, Real.rpow_neg zero_le_two, Real.rpow_two]; norm_num
  have hproj2 : levyProjAbsDensity3D 2 4 2 = 3 / 56 := by
    rw [levyProjAbsDensity3D_apply,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨one_le_two, by norm_num⟩), hC4,
      Real.rpow_neg zero_le_two, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
      Real.rpow_two, Real.rpow_two]; norm_num
  have hvar : variance (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0)
      (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) 2 (ENNReal.ofReal 2)) = 8 / 27 := by
    rw [variance_coord_levyStepVectorMeasure_3D one_lt_two one_lt_two 0,
      levySecondMoment_eq_of_ne_three one_lt_two (by norm_num), hC2,
      show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one]; norm_num
  exact ⟨hproj1, hproj2, hvar⟩

end Witnesses

end ProbabilityTheory

end
