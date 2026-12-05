module

public import PaperLib.Geometry.Finsler.VolumeDensity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Cheng--Shen--Wu Volume Formulas and Matsumoto Surface Volume Forms

Cheng--Shen--Wu integral formulas for the Busemann--Hausdorff and Holmes--Thompson volume densities
of $(\alpha, \beta)$-metrics, Randers Holmes--Thompson invariance, closed-form 2D and 3D Matsumoto
Busemann--Hausdorff volume forms, and the induced jet density of a Matsumoto surface in `ℝ³`.

## Main declarations

- **Cheng--Shen--Wu $(\alpha, \beta)$ formulas**: `alphaBetaBHVolumeFactor`,
  `alphaBetaHTVolumeFactor`, `busemannHausdorffSigma_alphaBetaNorm`,
  `holmesThompsonSigma_alphaBetaNorm`, `alphaBetaHTVolumeFactor_randers`.
- **Matsumoto 2D & 3D volume forms**: `alphaBetaBHVolumeFactor_matsumoto_two`,
  `busemannHausdorffSigma_matsumotoNorm_two`, `busemannHausdorffSigma_matsumotoMetric_two`,
  `strictAntiOn_matsumotoTwoBHFactor`, `matsumotoTwoBHFactor_bounds`,
  `matsumotoTwoBHFactor_eq_one_iff`, `alphaBetaBHVolumeFactor_matsumoto_three`,
  `busemannHausdorffSigma_matsumotoNorm_three`.
- **Matsumoto surface jet density & witnesses**: `matsumotoJetE`, `matsumotoJetB`,
  `matsumotoJetE_eq_sq_jetAreaElement_sub`, `matsumotoJetE_eq_sum`, `matsumotoJetB_eq_E_div_C_sq`,
  `minkowskiBHJetDensity_minkowskiMatsumoto3`,
  `pullback_busemannHausdorffSigma_minkowskiMatsumoto3`,
  `indicatrixVolume_pullback_minkowskiMatsumoto3`,
  `alphaBetaBHVolumeFactor_matsumoto_two_quarter`,
  `alphaBetaBHVolumeFactor_matsumoto_three_quarter`,
  `minkowskiBHJetDensity_matsumoto3_witness`.
-/

@[expose] public section

open Filter Set Matrix MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

namespace FinslerGeometry

attribute [local instance] elementwiseTopologicalSpace

/-! ### 1. Cheng--Shen--Wu Integral Formulas for $(\alpha, \beta)$-Metrics -/

section ChengShenWu

private noncomputable def matLin {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp
    ((Matrix.toLin' P).comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap)

private lemma matLin_inj {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.det ≠ 0) :
    Function.Injective (matLin P) := fun x y hxy ↦ by
  have h : P *ᵥ x.ofLp = P *ᵥ y.ofLp := congrArg WithLp.ofLp hxy
  exact WithLp.ofLp_injective 2 (by
    simpa [mulVec_mulVec, Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP), one_mulVec] using
      congrArg (P⁻¹ *ᵥ ·) h)

/-- Busemann--Hausdorff volume scaling factor `f_BH(b)` for an $(\alpha, \beta)$-metric. -/
noncomputable def alphaBetaBHVolumeFactor (n : ℕ) (b : ℝ) (φ : ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (n - 2)) /
    (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (n - 2) / (φ (b * Real.cos t)) ^ n)

/-- Definitional formula for `alphaBetaBHVolumeFactor`. -/
theorem alphaBetaBHVolumeFactor_def (n : ℕ) (b : ℝ) (φ : ℝ → ℝ) :
    alphaBetaBHVolumeFactor n b φ = (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (n - 2)) /
      (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (n - 2) / (φ (b * Real.cos t)) ^ n) := rfl

/-- Holmes--Thompson volume scaling factor `f_HT(b)` for an $(\alpha, \beta)$-metric. -/
noncomputable def alphaBetaHTVolumeFactor (n : ℕ) (b : ℝ) (φ : ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (n - 2) * alphaBetaT n b φ (b * Real.cos t)) /
    (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (n - 2))

/-- Definitional formula for `alphaBetaHTVolumeFactor`. -/
theorem alphaBetaHTVolumeFactor_def (n : ℕ) (b : ℝ) (φ : ℝ → ℝ) :
    alphaBetaHTVolumeFactor n b φ =
      (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (n - 2) * alphaBetaT n b φ (b * Real.cos t)) /
        (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (n - 2)) := rfl

/-- Riemannian specialization (`φ ≡ 1`): `alphaBetaBHVolumeFactor n b (fun _ ↦ 1) = 1`. -/
theorem alphaBetaBHVolumeFactor_const_one (n : ℕ) (b : ℝ) :
    alphaBetaBHVolumeFactor n b (fun _ ↦ 1) = 1 := by
  simp only [alphaBetaBHVolumeFactor_def, one_pow, div_one]
  exact div_self (integral_sin_pow_pos (n := n - 2)).ne'

/-- Riemannian specialization (`φ ≡ 1`): `alphaBetaHTVolumeFactor n b (fun _ ↦ 1) = 1`. -/
theorem alphaBetaHTVolumeFactor_const_one (n : ℕ) (b : ℝ) :
    alphaBetaHTVolumeFactor n b (fun _ ↦ 1) = 1 := by
  have hT : ∀ s, alphaBetaT n b (fun _ ↦ 1) s = 1 := fun s ↦ by simp [alphaBetaT_def, deriv_const']
  simp only [alphaBetaHTVolumeFactor_def, hT, mul_one]
  exact div_self (integral_sin_pow_pos (n := n - 2)).ne'

/-- For a Randers profile `φ(s) = 1 + s`, `alphaBetaT n b φ s = 1 + s`. -/
theorem alphaBetaT_randers (n : ℕ) (b s : ℝ) : alphaBetaT n b (fun t ↦ 1 + t) s = 1 + s := by
  have hd1 : deriv (fun t : ℝ ↦ 1 + t) = fun _ ↦ (1 : ℝ) := funext fun t ↦
    ((hasDerivAt_id' t).const_add 1).deriv
  have hd2 : deriv (deriv (fun t : ℝ ↦ 1 + t)) s = 0 := by rw [hd1]; simp
  rw [alphaBetaT_def, hd2, hd1]; ring

/-- **Randers Holmes--Thompson Specialization.** For `φ(s) = 1 + s`, `f_HT(b) = 1` identically. -/
theorem alphaBetaHTVolumeFactor_randers (n : ℕ) (b : ℝ) :
    alphaBetaHTVolumeFactor n b (fun s ↦ 1 + s) = 1 := by
  simp_rw [alphaBetaHTVolumeFactor_def, alphaBetaT_randers]
  have hfun : (fun t ↦ Real.sin t ^ (n - 2) * (1 + b * Real.cos t)) =
      fun t ↦ Real.sin t ^ (n - 2) + b * (Real.sin t ^ (n - 2) * Real.cos t ^ (2 * 0 + 1)) := by
    ext t; ring
  have hadd := intervalIntegral.integral_add (μ := volume) (a := 0) (b := Real.pi)
    (f := fun t ↦ Real.sin t ^ (n - 2))
    (g := fun t ↦ b * (Real.sin t ^ (n - 2) * Real.cos t ^ (2 * 0 + 1)))
    ((Real.continuous_sin.pow _).intervalIntegrable _ _)
    ((continuous_const.mul ((Real.continuous_sin.pow _).mul
      (Real.continuous_cos.pow _))).intervalIntegrable _ _)
  rw [hfun, hadd, intervalIntegral.integral_const_mul, integral_sin_pow_mul_cos_pow_odd,
    Real.sin_zero, Real.sin_pi, intervalIntegral.integral_same, mul_zero, add_zero,
    div_self (integral_sin_pow_pos (n := n - 2)).ne']

/-! #### 1a. Cylindrical-Coordinate Master Integration Lemma -/

private lemma lintegral_cot_subst {r : ℝ} (hr : 0 < r) (g : ℝ → ENNReal) :
    ∫⁻ u : ℝ, g u = ∫⁻ t in Set.Ioo (0 : ℝ) Real.pi,
      ENNReal.ofReal (r / Real.sin t ^ 2) * g (r * (Real.cos t / Real.sin t)) := by
  let f : ℝ → ℝ := fun t ↦ r * (Real.cos t / Real.sin t)
  have hsin_pos : ∀ t ∈ Set.Ioo (0 : ℝ) Real.pi, 0 < Real.sin t := fun t ht ↦
    Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) Real.pi, HasDerivAt f (-r / Real.sin t ^ 2) t := fun t ht ↦ by
    have hs := (hsin_pos t ht).ne'
    have h1 : HasDerivAt (fun x ↦ Real.cos x / Real.sin x) (-1 / Real.sin t ^ 2) t := by
      convert (Real.hasDerivAt_cos t).div (Real.hasDerivAt_sin t) hs using 1
      have hsc := Real.sin_sq_add_cos_sq t; field_simp [hs]; linarith
    convert h1.const_mul r using 1; ring
  have hinj : Set.InjOn f (Set.Ioo (0 : ℝ) Real.pi) :=
    (strictAntiOn_of_deriv_neg (convex_Ioo 0 Real.pi)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt) fun t ht ↦ by
        have ht' : t ∈ Set.Ioo 0 Real.pi := by simpa [interior_Ioo] using ht
        rw [(hderiv t ht').deriv]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hr)
          (sq_pos_of_pos (hsin_pos t ht'))).injOn
  have himg : f '' Set.Ioo (0 : ℝ) Real.pi = Set.univ := by
    ext u; simp only [Set.mem_image, Set.mem_univ, iff_true]
    have hsq : 0 < u ^ 2 + r ^ 2 := by positivity
    set ρ := Real.sqrt (u ^ 2 + r ^ 2); have hρ : 0 < ρ := Real.sqrt_pos.mpr hsq
    have hu_lt : |u| < ρ := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg u) (by nlinarith)
    have hq_lt1 : u / ρ < 1 := (div_lt_one hρ).mpr (lt_of_le_of_lt (le_abs_self u) hu_lt)
    have hq_gt : -1 < u / ρ := by rw [lt_div_iff₀ hρ]; linarith [(abs_lt.mp hu_lt).1]
    refine ⟨Real.arccos (u / ρ), ⟨Real.arccos_pos.mpr hq_lt1, Real.arccos_lt_pi.mpr hq_gt⟩, ?_⟩
    have hcos := Real.cos_arccos hq_gt.le hq_lt1.le
    have hsin : Real.sin (Real.arccos (u / ρ)) = r / ρ := by
      rw [Real.sin_arccos, show 1 - (u / ρ) ^ 2 = (r / ρ) ^ 2 by
        have hρ2 : ρ ^ 2 = u ^ 2 + r ^ 2 := Real.sq_sqrt hsq.le; field_simp; linarith]
      exact Real.sqrt_sq (div_nonneg hr.le hρ.le)
    simp only [f, hcos, hsin]; field_simp [hρ.ne', hr.ne']
  have hsub := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) hinj g
  rw [himg, Measure.restrict_univ] at hsub; rw [hsub]
  exact setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
    rw [abs_div, abs_neg, abs_of_pos hr, abs_of_pos (sq_pos_of_pos (hsin_pos t ht))]

private lemma lintegral_ball_norm_scale {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ w in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) ρ, ENNReal.ofReal ‖w‖ =
      ENNReal.ofReal (ρ ^ (m + 1)) *
        ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1, ENNReal.ofReal ‖z‖ := by
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ρ • ContinuousLinearMap.id ℝ _
  have himg : L '' Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1 = Metric.ball 0 ρ := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩; rw [Metric.mem_ball, dist_zero_right] at hz ⊢
      change ‖ρ • z‖ < ρ; rw [norm_smul, Real.norm_of_nonneg hρ.le]
      linarith [mul_lt_mul_of_pos_left hz hρ]
    · intro hw; rw [Metric.mem_ball, dist_zero_right] at hw
      refine ⟨ρ⁻¹ • w, ?_, by change ρ • (ρ⁻¹ • w) = w; simp [smul_smul, mul_inv_cancel₀ hρ.ne']⟩
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
      calc ρ⁻¹ * ‖w‖ < ρ⁻¹ * ρ := mul_lt_mul_of_pos_left hw (inv_pos.mpr hρ)
        _ = 1 := inv_mul_cancel₀ hρ.ne'
  have hLdet : L.det = ρ ^ m := by
    change LinearMap.det (ρ • LinearMap.id) = ρ ^ m
    rw [LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin, mul_one]
  have hinj : Set.InjOn L (Metric.ball 0 1) := fun x _ y _ hxy ↦ by
    have : ρ • x = ρ • y := hxy
    simpa [smul_smul, inv_mul_cancel₀ hρ.ne'] using congrArg (ρ⁻¹ • ·) this
  have hf_eq := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    Metric.isOpen_ball.measurableSet (fun _ _ ↦ L.hasFDerivAt.hasFDerivWithinAt) hinj
    (fun w ↦ ENNReal.ofReal ‖w‖)
  rw [himg] at hf_eq; rw [hf_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ ↦ ?_
  rw [hLdet, abs_of_pos (pow_pos hρ m), show L z = ρ • z from rfl, norm_smul,
    Real.norm_of_nonneg hρ.le, ENNReal.ofReal_mul hρ.le, ← mul_assoc,
    ← ENNReal.ofReal_mul (pow_nonneg hρ.le m), pow_succ]

private lemma norm_ball_integral_pos_and_ne_top {m : ℕ} (hm : 1 ≤ m) :
    let C := ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1, ENNReal.ofReal ‖z‖
    0 < C ∧ C ≠ ⊤ := by
  intro C
  have hne_top : C ≠ ⊤ := ne_top_of_le_ne_top measure_ball_lt_top.ne (by
    calc C ≤ ∫⁻ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1, (1 : ENNReal) :=
          setLIntegral_mono' Metric.isOpen_ball.measurableSet fun z hz ↦ by
            rw [Metric.mem_ball, dist_zero_right] at hz; exact ENNReal.ofReal_le_one.mpr hz.le
      _ = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) := by
          rw [setLIntegral_const, one_mul])
  let p : EuclideanSpace ℝ (Fin m) := (3 / 4 : ℝ) • EuclideanSpace.single ⟨0, by omega⟩ 1
  have hp_norm : ‖p‖ = 3 / 4 := by simp [p, norm_smul, PiLp.norm_single]
  have hsub : Metric.ball p (1 / 8) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1 := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have htri : ‖z‖ ≤ ‖p‖ + ‖z - p‖ := by simpa [sub_eq_add_neg] using norm_add_le p (z - p)
    rw [← dist_eq_norm] at htri; linarith [hp_norm, Metric.mem_ball.mp hz]
  have h1 : ENNReal.ofReal (1 / 2) * volume (Metric.ball p (1 / 8)) ≤ C := by
    calc ENNReal.ofReal (1 / 2) * volume (Metric.ball p (1 / 8))
        = ∫⁻ _ in Metric.ball p (1 / 8), ENNReal.ofReal (1 / 2) := by rw [setLIntegral_const]
      _ ≤ ∫⁻ z in Metric.ball p (1 / 8), ENNReal.ofReal ‖z‖ :=
          setLIntegral_mono' Metric.isOpen_ball.measurableSet fun z hz ↦ ENNReal.ofReal_le_ofReal
            (by have hd : ‖p - z‖ < 1 / 8 := by rw [← dist_eq_norm, dist_comm]; exact hz
                have htri : ‖p‖ ≤ ‖z‖ + ‖p - z‖ := by simpa using norm_add_le z (p - z)
                linarith [hp_norm])
      _ ≤ C := lintegral_mono_set hsub
  exact ⟨lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    (Metric.measure_ball_pos volume p (by norm_num)).ne') h1, hne_top⟩

private noncomputable def splitEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin m) :=
  (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ))))

private lemma volume_preserving_splitEquiv (m : ℕ) :
    MeasurePreserving (splitEquiv m) volume volume :=
  ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin m))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))))

private lemma lintegral_radial_axis {m : ℕ} (hm : 1 ≤ m) {G R : ℝ → ℝ}
    (hG_meas : Measurable G) (hG_nn : ∀ s ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ G s)
    (hR_meas : Measurable R) (hR_pos : ∀ s ∈ Set.Icc (-1 : ℝ) 1, 0 < R s) :
    let C := ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1, ENNReal.ofReal ‖z‖
    ∫⁻ y in {y : EuclideanSpace ℝ (Fin (m + 1)) | y ≠ 0 ∧ ‖y‖ < R (y 0 / ‖y‖)},
        ENNReal.ofReal (G (y 0 / ‖y‖)) =
      C * ∫⁻ t in Set.Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (G (Real.cos t) * Real.sin t ^ (m - 1) * R (Real.cos t) ^ (m + 1)) := by
  intro C
  let S : Set (EuclideanSpace ℝ (Fin (m + 1))) := {y | y ≠ 0 ∧ ‖y‖ < R (y 0 / ‖y‖)}
  let F_int : EuclideanSpace ℝ (Fin (m + 1)) → ENNReal :=
    S.indicator fun y ↦ ENNReal.ofReal (G (y 0 / ‖y‖))
  have hproj : Measurable fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ y 0 / ‖y‖ :=
    ((EuclideanSpace.proj (0 : Fin (m + 1))).continuous.measurable).div continuous_norm.measurable
  have hS_meas : MeasurableSet S :=
    (measurableSet_singleton 0).compl.inter (measurableSet_lt continuous_norm.measurable
      (hR_meas.comp hproj))
  have hF_meas : Measurable F_int := (ENNReal.measurable_ofReal.comp (hG_meas.comp hproj)).indicator
    hS_meas
  have hprod : ∫⁻ y, F_int y = ∫⁻ w : EuclideanSpace ℝ (Fin m), ∫⁻ u : ℝ,
      F_int ((splitEquiv m).symm (u, w)) := by
    rw [← (volume_preserving_splitEquiv m).symm.lintegral_comp_emb
      (splitEquiv m).symm.measurableEmbedding F_int, Measure.volume_eq_prod]
    exact lintegral_prod_symm' (fun p ↦ F_int ((splitEquiv m).symm p))
      (hF_meas.comp (splitEquiv m).symm.measurable)
  rw [← lintegral_indicator hS_meas, hprod]
  have hzero_w : (volume : Measure (EuclideanSpace ℝ (Fin m))) {0} = 0 := by
    let _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩; exact measure_singleton 0
  have hae_w : (Set.univ \ {(0 : EuclideanSpace ℝ (Fin m))}) =ᵐ[volume] Set.univ :=
    sdiff_ae_eq_self.mpr (by simpa using hzero_w)
  have hinner : ∀ w : EuclideanSpace ℝ (Fin m), w ≠ 0 →
      ∫⁻ u : ℝ, F_int ((splitEquiv m).symm (u, w)) =
        ∫⁻ t in Set.Ioo (0 : ℝ) Real.pi,
          if ‖w‖ < Real.sin t * R (Real.cos t) then
            ENNReal.ofReal (‖w‖ / Real.sin t ^ 2) * ENNReal.ofReal (G (Real.cos t)) else 0 := by
    intro w hw; have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw; rw [lintegral_cot_subst hwn]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hsp : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
    set u := ‖w‖ * (Real.cos t / Real.sin t)
    have hy0 : ((splitEquiv m).symm (u, w)) 0 = u := rfl
    have hyn2 : ‖(splitEquiv m).symm (u, w)‖ ^ 2 = u ^ 2 + ‖w‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, hy0, EuclideanSpace.real_norm_sq_eq]
      rfl
    have hnorm : ‖(splitEquiv m).symm (u, w)‖ = ‖w‖ / Real.sin t := by
      have hsq : u ^ 2 + ‖w‖ ^ 2 = (‖w‖ / Real.sin t) ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq t; simp only [u]; field_simp [hsp.ne']; nlinarith
      rw [hsq] at hyn2
      nlinarith [norm_nonneg ((splitEquiv m).symm (u, w)), div_nonneg hwn.le hsp.le]
    have hy_ne : (splitEquiv m).symm (u, w) ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hnorm; exact (div_pos hwn hsp).ne' hnorm.symm
    have hratio : ((splitEquiv m).symm (u, w)) 0 / ‖(splitEquiv m).symm (u, w)‖ = Real.cos t := by
      rw [hy0, hnorm]; simp only [u]; field_simp [hwn.ne', hsp.ne']
    have hlt_iff : ‖(splitEquiv m).symm (u, w)‖ < R (Real.cos t) ↔
        ‖w‖ < Real.sin t * R (Real.cos t) := by rw [hnorm, div_lt_iff₀ hsp, mul_comm]
    by_cases hcond : ‖w‖ < Real.sin t * R (Real.cos t)
    · have hm : (splitEquiv m).symm (u, w) ∈ S := ⟨hy_ne, by rw [hratio]; exact hlt_iff.mpr hcond⟩
      simp only [hcond, ↓reduceIte, F_int, Set.indicator_of_mem hm, hratio]
    · simp only [hcond, ↓reduceIte, mul_eq_zero]; right
      exact Set.indicator_of_notMem (fun (h : (splitEquiv m).symm (u, w) ∈ S) ↦
        hcond (hlt_iff.mp (hratio ▸ h.2))) _
  have hswap : ∫⁻ w : EuclideanSpace ℝ (Fin m), ∫⁻ u : ℝ, F_int ((splitEquiv m).symm (u, w)) =
      ∫⁻ w : EuclideanSpace ℝ (Fin m), ∫⁻ t in Set.Ioo (0 : ℝ) Real.pi,
        if ‖w‖ < Real.sin t * R (Real.cos t) then
          ENNReal.ofReal (‖w‖ / Real.sin t ^ 2) * ENNReal.ofReal (G (Real.cos t)) else 0 := by
    rw [← setLIntegral_univ, ← setLIntegral_congr hae_w,
      setLIntegral_congr_fun (MeasurableSet.univ.diff (measurableSet_singleton 0))
        fun w hw ↦ hinner w hw.2,
      setLIntegral_congr hae_w, setLIntegral_univ]
  rw [hswap]
  have hmeas_prod : Measurable (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦
      if ‖p.1‖ < Real.sin p.2 * R (Real.cos p.2) then
        ENNReal.ofReal (‖p.1‖ / Real.sin p.2 ^ 2) * ENNReal.ofReal (G (Real.cos p.2)) else 0) :=
    Measurable.ite (measurableSet_lt (continuous_norm.measurable.comp measurable_fst)
      ((Real.continuous_sin.measurable.comp measurable_snd).mul
        (hR_meas.comp (Real.continuous_cos.measurable.comp measurable_snd))))
      ((ENNReal.measurable_ofReal.comp ((continuous_norm.measurable.comp measurable_fst).div
        ((Real.continuous_sin.measurable.comp measurable_snd).pow_const 2))).mul
        (ENNReal.measurable_ofReal.comp (hG_meas.comp
          (Real.continuous_cos.measurable.comp measurable_snd)))) measurable_const
  rw [lintegral_lintegral_swap hmeas_prod.aemeasurable,
    ← lintegral_const_mul' C _ (norm_ball_integral_pos_and_ne_top hm).2]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hsp : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hc : Real.cos t ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩
  have hGnn : 0 ≤ G (Real.cos t) := hG_nn _ hc
  set ρ := Real.sin t * R (Real.cos t); have hρ_pos : 0 < ρ := mul_pos hsp (hR_pos _ hc)
  have hball_eq : ∀ w : EuclideanSpace ℝ (Fin m),
      (if ‖w‖ < ρ then ENNReal.ofReal (‖w‖ / Real.sin t ^ 2) * ENNReal.ofReal (G (Real.cos t))
       else 0) = (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) ρ).indicator
        (fun w ↦ ENNReal.ofReal (G (Real.cos t) / Real.sin t ^ 2) * ENNReal.ofReal ‖w‖) w := by
    intro w; by_cases hw : ‖w‖ < ρ
    · have hwm : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) ρ := by
        simpa [Metric.mem_ball, dist_zero_right] using hw
      simp only [hw, ↓reduceIte, Set.indicator_of_mem hwm]
      rw [← ENNReal.ofReal_mul (div_nonneg (norm_nonneg w) (sq_nonneg _)),
        ← ENNReal.ofReal_mul (div_nonneg hGnn (sq_nonneg _))]; congr 1; ring
    · have hwm : w ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) ρ := by
        simpa [Metric.mem_ball, dist_zero_right] using hw
      simp only [hw, ↓reduceIte, Set.indicator_of_notMem hwm]
  simp_rw [hball_eq]
  rw [lintegral_indicator Metric.isOpen_ball.measurableSet,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_ball_norm_scale hρ_pos]
  change ENNReal.ofReal (G (Real.cos t) / Real.sin t ^ 2) * (ENNReal.ofReal (ρ ^ (m + 1)) * C) = _
  rw [← mul_assoc, mul_comm _ C, ← ENNReal.ofReal_mul (div_nonneg hGnn (sq_nonneg _))]
  congr 2
  have hpow : Real.sin t ^ (m + 1) / Real.sin t ^ 2 = Real.sin t ^ (m - 1) := by
    rw [show m + 1 = (m - 1) + 2 by omega, pow_add, mul_div_cancel_right₀ _ (pow_ne_zero 2 hsp.ne')]
  calc G (Real.cos t) / Real.sin t ^ 2 * (Real.sin t * R (Real.cos t)) ^ (m + 1)
      = G (Real.cos t) * (Real.sin t ^ (m + 1) / Real.sin t ^ 2) * R (Real.cos t) ^ (m + 1) := by
          rw [mul_pow]; ring
    _ = G (Real.cos t) * Real.sin t ^ (m - 1) * R (Real.cos t) ^ (m + 1) := by rw [hpow]

/-! #### 1b. Shared Radial Ratio Theorem and Cheng--Shen--Wu Formulas -/

private lemma coord_div_norm_mem_Icc {m : ℕ} {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ≠ 0) :
    y 0 / ‖y‖ ∈ Set.Icc (-1 : ℝ) 1 := by
  have h1 : |y 0| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y (0 : Fin (m + 1))
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  exact ⟨by rw [le_div_iff₀ hyn]; linarith [(abs_le.mp h1).1],
    by rw [div_le_iff₀ hyn]; linarith [(abs_le.mp h1).2]⟩

private lemma inner_single_zero {m : ℕ} (β : ℝ) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪(EuclideanSpace.single (0 : Fin (m + 1)) β : EuclideanSpace ℝ (Fin (m + 1))), y⟫ =
      β * y 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, dotProduct]
  simp [EuclideanSpace.single]

private lemma lintegral_Ioo_pi_eq_intervalIntegral {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 Real.pi)) (hf_nn : ∀ t ∈ Set.Icc 0 Real.pi, 0 ≤ f t) :
    (∫⁻ t in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (f t)).toReal =
      ∫ t in (0 : ℝ)..Real.pi, f t := by
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  refine (integral_eq_lintegral_of_nonneg_ae ?_
    ((hf_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)).symm
  exact (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht ↦
    hf_nn t (Ioo_subset_Icc_self ht))

private lemma radial_ratio_eq_intervalIntegral {m : ℕ} (hm : 1 ≤ m) {G R : ℝ → ℝ}
    (hG_c : Continuous G) (hG_nn : ∀ u ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ G u)
    (hR_c : Continuous R) (hR_pos : ∀ u ∈ Set.Icc (-1 : ℝ) 1, 0 < R u) :
    (∫⁻ y in {y : EuclideanSpace ℝ (Fin (m + 1)) | y ≠ 0 ∧ ‖y‖ < R (y 0 / ‖y‖)},
      ENNReal.ofReal (G (y 0 / ‖y‖))).toReal / unitBallVolume (m + 1) =
    (∫ t in (0 : ℝ)..Real.pi, G (Real.cos t) * Real.sin t ^ (m - 1) * R (Real.cos t) ^ (m + 1)) /
      (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (m - 1)) := by
  have hBeq : Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 \ {0} =
      {y | y ≠ 0 ∧ ‖y‖ < (1 : ℝ)} := by ext y; simp [Metric.mem_ball, dist_zero_right, and_comm]
  have hvol_B : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) =
      (∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1, ENNReal.ofReal ‖z‖) *
        ∫⁻ t in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin t ^ (m - 1)) := by
    rw [← measure_sdiff_null (measure_singleton (0 : EuclideanSpace ℝ (Fin (m + 1)))), hBeq,
      ← setLIntegral_one]
    simpa only [ENNReal.ofReal_one, one_mul, one_pow, mul_one] using
      lintegral_radial_axis hm (G := fun _ ↦ (1 : ℝ)) measurable_const (fun _ _ ↦ zero_le_one)
        (R := fun _ ↦ (1 : ℝ)) measurable_const (fun _ _ ↦ zero_lt_one)
  obtain ⟨hC_pos, hC_top⟩ := norm_ball_integral_pos_and_ne_top hm
  have hnum := lintegral_Ioo_pi_eq_intervalIntegral
    (f := fun t ↦ G (Real.cos t) * Real.sin t ^ (m - 1) * R (Real.cos t) ^ (m + 1))
    (((hG_c.comp Real.continuous_cos).mul (Real.continuous_sin.pow _)).mul
      ((hR_c.comp Real.continuous_cos).pow _)).continuousOn
    fun t ht ↦ mul_nonneg (mul_nonneg (hG_nn _ ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩)
      (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2) _))
      (pow_nonneg (hR_pos _ ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩).le _)
  have hden := lintegral_Ioo_pi_eq_intervalIntegral (f := fun t ↦ Real.sin t ^ (m - 1))
    (Real.continuous_sin.pow _).continuousOn
    fun t ht ↦ pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2) _
  rw [lintegral_radial_axis hm hG_c.measurable hG_nn hR_c.measurable hR_pos,
    unitBallVolume_def, Measure.real, hvol_B, ENNReal.toReal_mul, ENNReal.toReal_mul,
    mul_div_mul_left _ _ (ENNReal.toReal_pos hC_pos.ne' hC_top).ne', hnum, hden]

private lemma indicatrixBall_std_eq {m : ℕ} {β : ℝ} {φ : ℝ → ℝ} (hβ : 0 ≤ β)
    (hφ_pos : ∀ s ∈ Set.Icc (-β) β, 0 < φ s) :
    let clamp : ℝ → ℝ := fun u ↦ max (-1) (min 1 u)
    indicatrixBall (alphaBetaNorm 1 (EuclideanSpace.single (0 : Fin (m + 1)) β) φ) \ {0} =
      {y : EuclideanSpace ℝ (Fin (m + 1)) | y ≠ 0 ∧ ‖y‖ < (φ (β * clamp (y 0 / ‖y‖)))⁻¹} := by
  intro clamp; ext y
  have hclamp : ∀ u ∈ Set.Icc (-1 : ℝ) 1, clamp u = u := fun u hu ↦ by
    simp [clamp, min_eq_right hu.2, max_eq_right hu.1]
  have hmap : ∀ u ∈ Set.Icc (-1 : ℝ) 1, β * u ∈ Set.Icc (-β) β := fun u hu ↦
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  constructor
  · rintro ⟨hyB, hy0⟩; have hne : y ≠ 0 := hy0; refine ⟨hne, ?_⟩
    have hu := coord_div_norm_mem_Icc hne
    have hlt : ‖y‖ * φ (β * (y 0 / ‖y‖)) < 1 := by
      simpa only [mem_indicatrixBall, alphaBetaNorm_apply, hne, ↓reduceIte, riemannianNorm_one,
        inner_single_zero, mul_div_assoc] using hyB
    rw [hclamp _ hu, ← one_div, lt_div_iff₀ (hφ_pos _ (hmap _ hu))]; exact hlt
  · rintro ⟨hne, hlt⟩; refine ⟨?_, hne⟩
    have hu := coord_div_norm_mem_Icc hne
    rw [hclamp _ hu, ← one_div, lt_div_iff₀ (hφ_pos _ (hmap _ hu))] at hlt
    simpa only [mem_indicatrixBall, alphaBetaNorm_apply, hne, ↓reduceIte, riemannianNorm_one,
      inner_single_zero, mul_div_assoc] using hlt

/-- **Cheng--Shen--Wu Busemann--Hausdorff Volume Formula.** -/
theorem busemannHausdorffSigma_alphaBetaNorm {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ (Fin n)) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Icc (-Real.sqrt (covectorNormSq A b))
      (Real.sqrt (covectorNormSq A b))))
    (hφ_pos : ∀ s ∈ Set.Icc (-Real.sqrt (covectorNormSq A b))
      (Real.sqrt (covectorNormSq A b)), 0 < φ s) :
    busemannHausdorffSigma (alphaBetaNorm A b φ) =
      alphaBetaBHVolumeFactor n (Real.sqrt (covectorNormSq A b)) φ * Real.sqrt A.det := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; have hm : 1 ≤ m := by omega
  obtain ⟨P, hPne, hPdet, _, _, hPred⟩ := exists_alphaBeta_std_reduction (by omega : 1 ≤ m + 1) hA b
  set β := Real.sqrt (covectorNormSq A b); have hβ_nn : 0 ≤ β := Real.sqrt_nonneg _
  rw [show alphaBetaNorm A b φ = fun y ↦
      alphaBetaNorm 1 (EuclideanSpace.single (0 : Fin (m + 1)) β) φ
        (WithLp.toLp 2 (P.mulVec y.ofLp)) from funext (hPred φ),
    busemannHausdorffSigma_comp_mulVec _ hPne, hPdet, mul_comm (Real.sqrt A.det)]; congr 1
  let clamp : ℝ → ℝ := fun u ↦ max (-1) (min 1 u)
  have hcm : ∀ u, clamp u ∈ Set.Icc (-1 : ℝ) 1 := fun u ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hceq : ∀ u ∈ Set.Icc (-1 : ℝ) 1, clamp u = u := fun u hu ↦ by
    simp [clamp, min_eq_right hu.2, max_eq_right hu.1]
  have hmap : ∀ u ∈ Set.Icc (-1 : ℝ) 1, β * u ∈ Set.Icc (-β) β := fun u hu ↦
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  let R : ℝ → ℝ := fun u ↦ (φ (β * clamp u))⁻¹
  have hR_c : Continuous R :=
    (hφ_cont.comp_continuous (continuous_const.mul
      (continuous_const.max (continuous_const.min continuous_id))) fun u ↦ hmap _ (hcm u)).inv₀
      fun u ↦ (hφ_pos _ (hmap _ (hcm u))).ne'
  have hratio := radial_ratio_eq_intervalIntegral hm (G := fun _ ↦ (1 : ℝ)) continuous_const
    (fun _ _ ↦ zero_le_one) hR_c fun u _ ↦ inv_pos.mpr (hφ_pos _ (hmap _ (hcm u)))
  have hvol_eq : (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).real
      (indicatrixBall (alphaBetaNorm 1 (EuclideanSpace.single (0 : Fin (m + 1)) β) φ)) =
      (∫⁻ y in {y : EuclideanSpace ℝ (Fin (m + 1)) | y ≠ 0 ∧ ‖y‖ < R (y 0 / ‖y‖)},
        ENNReal.ofReal (1 : ℝ)).toReal := by
    rw [Measure.real, ← measure_sdiff_null (measure_singleton (0 : EuclideanSpace ℝ (Fin (m + 1)))),
      indicatrixBall_std_eq hβ_nn hφ_pos, ← setLIntegral_one]; simp [R, clamp]
  have hinv : busemannHausdorffSigma
      (alphaBetaNorm 1 (EuclideanSpace.single (0 : Fin (m + 1)) β) φ) =
      ((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).real
        (indicatrixBall (alphaBetaNorm 1 (EuclideanSpace.single (0 : Fin (m + 1)) β) φ)) /
          unitBallVolume (m + 1))⁻¹ := by rw [busemannHausdorffSigma_def, inv_div]
  rw [hinv, hvol_eq, hratio, inv_div, alphaBetaBHVolumeFactor_def]
  simp only [show m + 1 - 2 = m - 1 by omega]; congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hc : Real.cos t ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩
  simp only [R, hceq _ hc, one_mul, inv_pow, div_eq_mul_inv]

private lemma unit_vec_with_first_coord {m : ℕ} (hm : 1 ≤ m) {u : ℝ}
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ y : EuclideanSpace ℝ (Fin (m + 1)), y ≠ 0 ∧ ‖y‖ = 1 ∧ y 0 = u := by
  let i₀ : Fin (m + 1) := 0; let i₁ : Fin (m + 1) := ⟨1, by omega⟩
  let y : EuclideanSpace ℝ (Fin (m + 1)) :=
    u • EuclideanSpace.single i₀ 1 + Real.sqrt (1 - u ^ 2) • EuclideanSpace.single i₁ 1
  have h0 : y 0 = u := by simp [y, i₀, i₁, EuclideanSpace.single]
  have hyn : ‖y‖ = 1 := by
    rw [← Real.sqrt_one, ← Real.sqrt_sq (norm_nonneg y)]; congr 1
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, h0]
    let j₁ : Fin m := ⟨0, by omega⟩
    have hs : ∑ i : Fin m, y i.succ ^ 2 = 1 - u ^ 2 := by
      rw [Finset.sum_eq_single j₁ (fun k _ hkj ↦ by
        have hk0 : k.succ ≠ i₀ := Fin.succ_ne_zero k
        have hk1 : k.succ ≠ i₁ := fun h ↦ hkj (Fin.ext (by
          have := congrArg Fin.val h; simp [i₁, j₁] at this ⊢; omega))
        simp [y, EuclideanSpace.single, hk0.symm, hk1.symm]) (by simp)]
      have h1 : y j₁.succ = Real.sqrt (1 - u ^ 2) := by simp [y, i₀, i₁, j₁, EuclideanSpace.single]
      rw [h1, Real.sq_sqrt (by nlinarith [hu.1, hu.2])]
    rw [hs]; ring
  exact ⟨y, fun h0' ↦ by rw [h0', norm_zero] at hyn; norm_num at hyn, hyn, h0⟩

/-- **Cheng--Shen--Wu Holmes--Thompson Volume Formula.** -/
theorem holmesThompsonSigma_alphaBetaNorm {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ (Fin n)) {φ : ℝ → ℝ}
    (hF : IsMinkowskiNorm (alphaBetaNorm A b φ))
    (hφ_diff : ∀ s ∈ Set.Icc (-Real.sqrt (covectorNormSq A b))
      (Real.sqrt (covectorNormSq A b)), ContDiffAt ℝ 2 φ s) :
    holmesThompsonSigma (alphaBetaNorm A b φ) =
      alphaBetaHTVolumeFactor n (Real.sqrt (covectorNormSq A b)) φ * Real.sqrt A.det := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; have hm : 1 ≤ m := by omega
  obtain ⟨P, hPne, hPdet, _, _, hPred⟩ := exists_alphaBeta_std_reduction (by omega : 1 ≤ m + 1) hA b
  set β := Real.sqrt (covectorNormSq A b); have hβ_nn : 0 ≤ β := Real.sqrt_nonneg _
  set Fstd := alphaBetaNorm 1 (EuclideanSpace.single (0 : Fin (m + 1)) β) φ
  have hfn : alphaBetaNorm A b φ = fun y ↦ Fstd (WithLp.toLp 2 (P.mulVec y.ofLp)) :=
    funext (hPred φ)
  have hF_std : IsMinkowskiNorm Fstd := by
    have hPu : IsUnit P.det := isUnit_iff_ne_zero.mpr hPne
    rw [show Fstd = alphaBetaNorm A b φ ∘ (matLin P⁻¹).toContinuousLinearMap from funext fun y ↦ by
      change Fstd y = alphaBetaNorm A b φ (WithLp.toLp 2 (P⁻¹.mulVec y.ofLp))
      rw [hfn]
      simp only [mulVec_mulVec, Matrix.mul_nonsing_inv P hPu, one_mulVec, WithLp.toLp_ofLp]]
    exact hF.comp_continuousLinearMap (matLin_inj (by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hPne))
  rw [hfn, holmesThompsonSigma_comp_mulVec _ hPne, hPdet, mul_comm (Real.sqrt A.det),
    holmesThompsonSigma_eq_holmesThompsonIntegralSigma hF_std]; congr 1
  have hmap : ∀ u ∈ Set.Icc (-1 : ℝ) 1, β * u ∈ Set.Icc (-β) β := fun u hu ↦
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hφ_pos : ∀ s ∈ Set.Icc (-β) β, 0 < φ s := fun s hs ↦ by
    by_cases hβ0 : β = 0
    · have hs0 : s = 0 := le_antisymm (by linarith [hs.2, hβ0]) (by linarith [hs.1, hβ0])
      subst hs0; obtain ⟨y, hy0, hyn, _⟩ := unit_vec_with_first_coord hm (by norm_num : (0 : ℝ) ∈ _)
      have hp := hF_std.pos_of_ne_zero hy0; dsimp only [Fstd] at hp
      simpa only [alphaBetaNorm_apply, hy0, ↓reduceIte, riemannianNorm_one, hyn, inner_single_zero,
        hβ0, zero_mul, zero_div, one_mul] using hp
    · have hβp : 0 < β := lt_of_le_of_ne hβ_nn (Ne.symm hβ0)
      obtain ⟨y, hy0, hyn, hyc⟩ := unit_vec_with_first_coord hm
        (u := s / β) ⟨(le_div_iff₀ hβp).mpr (by linarith [hs.1]),
          (div_le_iff₀ hβp).mpr (by linarith [hs.2])⟩
      have hp := hF_std.pos_of_ne_zero hy0
      have hev : Fstd y = φ s := by
        rw [show Fstd y = ‖y‖ * φ (β * y 0 / ‖y‖) by
          simp only [Fstd, alphaBetaNorm_apply, hy0, ↓reduceIte, riemannianNorm_one,
            inner_single_zero], hyn, hyc, div_one, mul_div_cancel₀ _ hβp.ne', one_mul]
      rwa [hev] at hp
  have hφ_cont : ContinuousOn φ (Set.Icc (-β) β) := fun s hs ↦
    (hφ_diff s hs).continuousAt.continuousWithinAt
  have hφ'_cont : ContinuousOn (deriv φ) (Set.Icc (-β) β) := fun s hs ↦
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt.comp
      ((hφ_diff s hs).fderiv_right (m := 1) le_rfl).continuousAt).continuousWithinAt
  have hφ''_cont : ContinuousOn (deriv (deriv φ)) (Set.Icc (-β) β) := fun s hs ↦
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt.comp
      ((((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp s
        ((hφ_diff s hs).fderiv_right (m := 1) le_rfl)).fderiv_right (m := 0)
        le_rfl).continuousAt)).continuousWithinAt
  have hT_cont : ContinuousOn (alphaBetaT (m + 1) β φ) (Set.Icc (-β) β) :=
    (hφ_cont.mul ((hφ_cont.sub (continuousOn_id.mul hφ'_cont)).pow _)).mul
      ((hφ_cont.sub (continuousOn_id.mul hφ'_cont)).add
        ((continuousOn_const.sub (continuousOn_id.pow 2)).mul hφ''_cont))
  have hdet_std : ∀ {y : EuclideanSpace ℝ (Fin (m + 1))}, y ≠ 0 →
      (fundamentalMatrix Fstd y).det =
        φ (β * (y 0 / ‖y‖)) ^ (m + 1) * alphaBetaT (m + 1) β φ (β * (y 0 / ‖y‖)) := fun {y} hy ↦ by
    have h := det_fundamentalMatrix_alphaBetaNorm hn (Matrix.PosDef.one (n := Fin (m + 1)))
      (EuclideanSpace.single (0 : Fin (m + 1)) β) φ hy (by
        rw [inner_single_zero, riemannianNorm_one, mul_div_assoc]
        exact hφ_diff _ (hmap _ (coord_div_norm_mem_Icc hy)))
    simpa only [inner_single_zero, riemannianNorm_one, mul_div_assoc, covectorNormSq_one_single,
      Real.sqrt_sq hβ_nn, Matrix.det_one, mul_one] using h
  have hT_nn : ∀ u ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ alphaBetaT (m + 1) β φ (β * u) := fun u hu ↦ by
    obtain ⟨y, hy0, hyn, hyc⟩ := unit_vec_with_first_coord hm hu
    have hpos : 0 < (fundamentalMatrix Fstd y).det := (hF_std.fundamentalMatrix_posDef hy0).det_pos
    rw [hdet_std hy0, hyc, hyn, div_one] at hpos
    exact ((mul_pos_iff_of_pos_left (pow_pos (hφ_pos _ (hmap _ hu)) _)).mp hpos).le
  let clamp : ℝ → ℝ := fun u ↦ max (-1) (min 1 u)
  have hcc : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hcm : ∀ u, clamp u ∈ Set.Icc (-1 : ℝ) 1 := fun u ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hceq : ∀ u ∈ Set.Icc (-1 : ℝ) 1, clamp u = u := fun u hu ↦ by
    simp [clamp, min_eq_right hu.2, max_eq_right hu.1]
  let R : ℝ → ℝ := fun u ↦ (φ (β * clamp u))⁻¹
  let G : ℝ → ℝ := fun u ↦ φ (β * clamp u) ^ (m + 1) * alphaBetaT (m + 1) β φ (β * clamp u)
  have hR_c : Continuous R :=
    (hφ_cont.comp_continuous (continuous_const.mul hcc) fun u ↦ hmap _ (hcm u)).inv₀
      fun u ↦ (hφ_pos _ (hmap _ (hcm u))).ne'
  have hG_c : Continuous G :=
    ((hφ_cont.comp_continuous (continuous_const.mul hcc) fun u ↦ hmap _ (hcm u)).pow _).mul
      (hT_cont.comp_continuous (continuous_const.mul hcc) fun u ↦ hmap _ (hcm u))
  set s_set := indicatrixBall Fstd \ {0}
  have hs_meas : MeasurableSet s_set :=
    (hF_std.isOpen_indicatrixBall.sdiff isClosed_singleton).measurableSet
  have hdet_eq_G : ∀ y ∈ s_set, (fundamentalMatrix Fstd y).det = G (y 0 / ‖y‖) := fun y hy ↦ by
    rw [hdet_std hy.2]; simp only [G, hceq _ (coord_div_norm_mem_Icc hy.2)]
  have hcont_det : ContinuousOn (fun y ↦ (fundamentalMatrix Fstd y).det) s_set :=
    (hG_c.comp_continuousOn ((EuclideanSpace.proj 0).continuous.continuousOn.div
      continuous_norm.continuousOn fun y (hy : y ∈ s_set) ↦ norm_ne_zero_iff.mpr hy.2)).congr
      hdet_eq_G
  have hint_eq : ∫ y in indicatrixBall Fstd, (fundamentalMatrix Fstd y).det =
      ∫ y in s_set, (fundamentalMatrix Fstd y).det :=
    (setIntegral_congr_set (sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right
      (measure_singleton (0 : EuclideanSpace ℝ (Fin (m + 1))))))).symm
  have hnn_s : ∀ᵐ y ∂(volume.restrict s_set), 0 ≤ (fundamentalMatrix Fstd y).det :=
    (ae_restrict_iff' hs_meas).mpr (ae_of_all _ fun y hy ↦
      (hF_std.fundamentalMatrix_posDef hy.2).det_pos.le)
  rw [holmesThompsonIntegralSigma_def, ← div_eq_inv_mul, hint_eq,
    integral_eq_lintegral_of_nonneg_ae hnn_s (hcont_det.aestronglyMeasurable hs_meas),
    setLIntegral_congr_fun hs_meas fun y hy ↦ by rw [hdet_eq_G y hy],
    show s_set = indicatrixBall (alphaBetaNorm 1 (EuclideanSpace.single (0 : Fin (m + 1)) β) φ) \
      {0} from rfl,
    indicatrixBall_std_eq hβ_nn hφ_pos,
    radial_ratio_eq_intervalIntegral hm hG_c
      (fun u _ ↦ mul_nonneg (pow_nonneg (hφ_pos _ (hmap _ (hcm u))).le _) (hT_nn _ (hcm u)))
      hR_c (fun u _ ↦ inv_pos.mpr (hφ_pos _ (hmap _ (hcm u)))),
    alphaBetaHTVolumeFactor_def]
  simp only [show m + 1 - 2 = m - 1 by omega]; congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hc : Real.cos t ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩
  simp only [G, R, hceq _ hc, inv_pow]; field_simp [(hφ_pos _ (hmap _ hc)).ne']

end ChengShenWu

/-! ### 2. Closed-Form 2D and 3D Matsumoto Busemann--Hausdorff Volume -/

section MatsumotoVolume

/-- **2D Matsumoto Scaling Factor.** `alphaBetaBHVolumeFactor 2 b matsumotoProfile = 2/(2 + b²)`. -/
theorem alphaBetaBHVolumeFactor_matsumoto_two (b : ℝ) :
    alphaBetaBHVolumeFactor 2 b matsumotoProfile = 2 / (2 + b ^ 2) := by
  rw [alphaBetaBHVolumeFactor_def]
  have hnum : ∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (2 - 2) = Real.pi := by simp
  have hden : ∫ t in (0 : ℝ)..Real.pi,
      Real.sin t ^ (2 - 2) / (matsumotoProfile (b * Real.cos t)) ^ 2 =
      Real.pi * (2 + b ^ 2) / 2 := by
    have hfun : (fun t ↦ Real.sin t ^ (2 - 2) / (matsumotoProfile (b * Real.cos t)) ^ 2) =
        fun t ↦ ((1 : ℝ) - 2 * b * Real.cos t) + b ^ 2 * Real.cos t ^ 2 := by
      ext t; simp [matsumotoProfile_apply]; ring
    rw [hfun,
      intervalIntegral.integral_add
        (f := fun t ↦ (1 : ℝ) - 2 * b * Real.cos t) (g := fun t ↦ b ^ 2 * Real.cos t ^ 2)
        ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).intervalIntegrable _ _)
        ((continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _),
      intervalIntegral.integral_sub (f := fun _ ↦ (1 : ℝ)) (g := fun t ↦ 2 * b * Real.cos t)
        (continuous_const.intervalIntegrable _ _)
        ((continuous_const.mul Real.continuous_cos).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_cos_sq]
    simp [integral_cos]; ring
  rw [hnum, hden]; have hpi := Real.pi_pos.ne'; have hd : 2 + b ^ 2 ≠ 0 := by positivity
  field_simp [hpi, hd]

/-- **2D Matsumoto Busemann--Hausdorff Volume Density.** Sharp for `covectorNormSq A b < 1`. -/
theorem busemannHausdorffSigma_matsumotoNorm_two {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef)
    {b : EuclideanSpace ℝ (Fin 2)} (hb : covectorNormSq A b < 1) :
    busemannHausdorffSigma (matsumotoNorm A b) =
      (2 / (2 + covectorNormSq A b)) * Real.sqrt A.det := by
  have hnn := covectorNormSq_nonneg hA b
  have hlt1 : Real.sqrt (covectorNormSq A b) < 1 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt hnn hb
  rw [matsumotoNorm_eq_alphaBetaNorm hA b,
    busemannHausdorffSigma_alphaBetaNorm (by omega) hA b
      (fun _ hs ↦ (contDiffAt_matsumotoProfile
        (by linarith [hs.2, hlt1])).continuousAt.continuousWithinAt)
      (fun _ hs ↦ inv_pos.mpr (by linarith [hs.2, hlt1])),
    alphaBetaBHVolumeFactor_matsumoto_two, Real.sq_sqrt hnn]

/-- Pointwise 2D Matsumoto Busemann--Hausdorff volume density for a metric family. -/
theorem busemannHausdorffSigma_matsumotoMetric_two
    {A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hA : (A x).PosDef) (hb : covectorNormSq (A x) (b x) < 1) :
    busemannHausdorffSigma (matsumotoMetric A b x) =
      (2 / (2 + covectorNormSq (A x) (b x))) * Real.sqrt (A x).det :=
  busemannHausdorffSigma_matsumotoNorm_two hA hb

/-- Strict monotonicity of the 2D Matsumoto BH scaling factor `b ↦ 2 / (2 + b ^ 2)` on `[0, ∞)`. -/
theorem strictAntiOn_matsumotoTwoBHFactor :
    StrictAntiOn (fun b : ℝ ↦ 2 / (2 + b ^ 2)) (Set.Ici 0) := fun a ha b _ hab ↦
  div_lt_div_of_pos_left two_pos (by positivity) (by linarith [pow_lt_pow_left₀ hab ha two_ne_zero])

/-- Sharp range bounds `8 / 9 < 2 / (2 + b ^ 2) ≤ 1` for `0 ≤ b < 1 / 2`. -/
theorem matsumotoTwoBHFactor_bounds {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1 / 2) :
    8 / 9 < 2 / (2 + b ^ 2) ∧ 2 / (2 + b ^ 2) ≤ 1 := by
  have hsq : b ^ 2 < 1 / 4 := by nlinarith
  have hd : 0 < 2 + b ^ 2 := by positivity
  exact ⟨by rw [div_lt_div_iff₀ (by norm_num) hd]; linarith, (div_le_one hd).mpr (by nlinarith)⟩

/-- Equality `2 / (2 + b ^ 2) = 1` holds if and only if `b = 0`. -/
theorem matsumotoTwoBHFactor_eq_one_iff (b : ℝ) : 2 / (2 + b ^ 2) = 1 ↔ b = 0 := by
  rw [div_eq_iff (by positivity : 2 + b ^ 2 ≠ 0), one_mul]
  exact ⟨fun h ↦ sq_eq_zero_iff.mp (by linarith), fun h ↦ by subst h; ring⟩

/-- **3D Matsumoto Scaling Factor.** `alphaBetaBHVolumeFactor 3 b matsumotoProfile = 1/(1 + b²)`. -/
theorem alphaBetaBHVolumeFactor_matsumoto_three (b : ℝ) :
    alphaBetaBHVolumeFactor 3 b matsumotoProfile = 1 / (1 + b ^ 2) := by
  rw [alphaBetaBHVolumeFactor_def]
  have hnum : ∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (3 - 2) = 2 := by
    simp [integral_sin]; norm_num
  have hden : ∫ t in (0 : ℝ)..Real.pi,
      Real.sin t ^ (3 - 2) / (matsumotoProfile (b * Real.cos t)) ^ 3 = 2 * (1 + b ^ 2) := by
    have hfun : (fun t ↦ Real.sin t ^ (3 - 2) / (matsumotoProfile (b * Real.cos t)) ^ 3) =
        fun t ↦ Real.sin t * (1 - b * Real.cos t) ^ 3 := by ext t; simp [matsumotoProfile_apply]
    let F : ℝ → ℝ := fun t ↦ -Real.cos t + (3 / 2) * b * Real.cos t ^ 2 -
      b ^ 2 * Real.cos t ^ 3 + (1 / 4) * b ^ 3 * Real.cos t ^ 4
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt F (Real.sin t * (1 - b * Real.cos t) ^ 3) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun x ↦ -Real.cos x) (Real.sin t) t := by
        simpa using (Real.hasDerivAt_cos t).fun_neg
      have h2 := ((Real.hasDerivAt_cos t).pow 2).const_mul ((3 / 2 : ℝ) * b)
      have h3 := ((Real.hasDerivAt_cos t).pow 3).const_mul (b ^ 2)
      have h4 := ((Real.hasDerivAt_cos t).pow 4).const_mul ((1 / 4 : ℝ) * b ^ 3)
      convert ((h1.add h2).sub h3).add h4 using 1; ring
    rw [hfun, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_sin.mul ((continuous_const.sub (continuous_const.mul
        Real.continuous_cos)).pow 3)).intervalIntegrable _ _)]
    simp [F]; ring
  rw [hnum, hden]; field_simp [show (1 + b ^ 2 : ℝ) ≠ 0 by positivity]

/-- **3D Matsumoto Busemann--Hausdorff Volume Density.** Sharp for `covectorNormSq A b < 1`. -/
theorem busemannHausdorffSigma_matsumotoNorm_three {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef)
    {b : EuclideanSpace ℝ (Fin 3)} (hb : covectorNormSq A b < 1) :
    busemannHausdorffSigma (matsumotoNorm A b) =
      (1 / (1 + covectorNormSq A b)) * Real.sqrt A.det := by
  have hnn := covectorNormSq_nonneg hA b
  have hlt1 : Real.sqrt (covectorNormSq A b) < 1 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt hnn hb
  rw [matsumotoNorm_eq_alphaBetaNorm hA b,
    busemannHausdorffSigma_alphaBetaNorm (by omega) hA b
      (fun _ hs ↦ (contDiffAt_matsumotoProfile
        (by linarith [hs.2, hlt1])).continuousAt.continuousWithinAt)
      (fun _ hs ↦ inv_pos.mpr (by linarith [hs.2, hlt1])),
    alphaBetaBHVolumeFactor_matsumoto_three, Real.sq_sqrt hnn]

end MatsumotoVolume

/-! ### 3. Induced Jet Density of a Matsumoto Surface in `ℝ³` -/

section MatsumotoSurfaceJet

/-- Numerator quadratic jet functional `E(z) = b² (N₁(z)² + N₂(z)²)` for a Matsumoto surface. -/
def matsumotoJetE (b : ℝ) (z : Matrix (Fin 3) (Fin 2) ℝ) : ℝ :=
  b ^ 2 * ((surfaceNormalCross z 0) ^ 2 + (surfaceNormalCross z 1) ^ 2)

/-- Definitional formula for `matsumotoJetE`. -/
theorem matsumotoJetE_def (b : ℝ) (z : Matrix (Fin 3) (Fin 2) ℝ) :
    matsumotoJetE b z = b ^ 2 * ((surfaceNormalCross z 0) ^ 2 + (surfaceNormalCross z 1) ^ 2) := rfl

/-- Pointwise evaluation of `matsumotoJetE`. -/
@[simp, grind =] theorem matsumotoJetE_apply (b : ℝ) (z : Matrix (Fin 3) (Fin 2) ℝ) :
    matsumotoJetE b z = b ^ 2 * ((surfaceNormalCross z 0) ^ 2 + (surfaceNormalCross z 1) ^ 2) := rfl

/-- Nonnegativity of `matsumotoJetE`. -/
theorem matsumotoJetE_nonneg (b : ℝ) (z : Matrix (Fin 3) (Fin 2) ℝ) : 0 ≤ matsumotoJetE b z := by
  rw [matsumotoJetE_def]; positivity

/-- Lagrange-identity form `E(z) = b² (C(z)² - N₃(z)²)`. -/
theorem matsumotoJetE_eq_sq_jetAreaElement_sub (b : ℝ) (z : Matrix (Fin 3) (Fin 2) ℝ) :
    matsumotoJetE b z = b ^ 2 * (jetAreaElement z ^ 2 - (surfaceNormalCross z 2) ^ 2) := by
  have h := norm_sq_surfaceNormalCross_eq_det_jetGramMatrix z
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, ← sq_jetAreaElement] at h
  rw [matsumotoJetE_def]; congr 1; linarith

/-- Expanded adjugate-sum form of `matsumotoJetE b z`. -/
theorem matsumotoJetE_eq_sum (b : ℝ) (z : Matrix (Fin 3) (Fin 2) ℝ) :
    matsumotoJetE b z = b ^ 2 * ∑ γ : Fin 2, ∑ τ : Fin 2, ∑ k : Fin 3,
      (-1 : ℝ) ^ (γ.val + τ.val) * z k (1 - γ) * z k (1 - τ) * z 2 γ * z 2 τ := by
  rw [matsumotoJetE_def]; congr 1
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, surfaceNormalCross_zero, surfaceNormalCross_one]
  norm_num; ring

/-- Right `GL(2)`-equivariance of the cross-product normal: `N(z P) = (det P) • N(z)`. -/
theorem surfaceNormalCross_mul_right (z : Matrix (Fin 3) (Fin 2) ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    surfaceNormalCross (z * P) = P.det • surfaceNormalCross z := by
  ext i; fin_cases i <;>
    simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Right `GL(2)`-scaling of `matsumotoJetE`: `E(z P) = (det P)² * E(z)`. -/
theorem matsumotoJetE_mul_right (b : ℝ) (z : Matrix (Fin 3) (Fin 2) ℝ)
    (P : Matrix (Fin 2) (Fin 2) ℝ) : matsumotoJetE b (z * P) = P.det ^ 2 * matsumotoJetE b z := by
  simp only [matsumotoJetE_def, surfaceNormalCross_mul_right, PiLp.smul_apply, smul_eq_mul]; ring

/-- Smoothness (`C^∞`) of `matsumotoJetE b` on `Matrix (Fin 3) (Fin 2) ℝ`. -/
theorem contDiff_matsumotoJetE (b : ℝ) :
    ContDiff ℝ ∞ (matsumotoJetE b : Matrix (Fin 3) (Fin 2) ℝ → ℝ) := by
  let e (r : Fin 3) (c : Fin 2) : Matrix (Fin 3) (Fin 2) ℝ →L[ℝ] ℝ :=
    { toFun := fun w ↦ w r c, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := (continuous_apply c).comp (continuous_apply r) }
  rw [show (matsumotoJetE b : Matrix (Fin 3) (Fin 2) ℝ → ℝ) = fun w ↦
      b ^ 2 * ((e 1 0 w * e 2 1 w - e 2 0 w * e 1 1 w) ^ 2 +
        (e 2 0 w * e 0 1 w - e 0 0 w * e 2 1 w) ^ 2) from funext fun w ↦ by
      simp only [matsumotoJetE_def, surfaceNormalCross_zero, surfaceNormalCross_one]; rfl]
  exact contDiff_const.mul ((((e 1 0).contDiff.mul (e 2 1).contDiff).sub
    ((e 2 0).contDiff.mul (e 1 1).contDiff)).pow 2 |>.add
    ((((e 2 0).contDiff.mul (e 0 1).contDiff).sub
      ((e 0 0).contDiff.mul (e 2 1).contDiff)).pow 2))

/-- Squared dual norm `B(z) = b² ∑_{ε,η} (zᵀ z)⁻¹_{εη} z²_ε z²_η` of the induced 1-form. -/
noncomputable def matsumotoJetB (b : ℝ) (z : Matrix (Fin 3) (Fin 2) ℝ) : ℝ :=
  b ^ 2 * ∑ ε : Fin 2, ∑ η : Fin 2, (jetGramMatrix z)⁻¹ ε η * z 2 ε * z 2 η

/-- Definitional formula for `matsumotoJetB`. -/
theorem matsumotoJetB_def (b : ℝ) (z : Matrix (Fin 3) (Fin 2) ℝ) : matsumotoJetB b z =
    b ^ 2 * ∑ ε : Fin 2, ∑ η : Fin 2, (jetGramMatrix z)⁻¹ ε η * z 2 ε * z 2 η := rfl

/-- `matsumotoJetB b z` equals `covectorNormSq` of the pulled-back covector `zᵀ *ᵥ (b e₂)`. -/
theorem matsumotoJetB_eq_covectorNormSq (b : ℝ) (z : Matrix (Fin 3) (Fin 2) ℝ) :
    matsumotoJetB b z = covectorNormSq (jetGramMatrix z)
      (WithLp.toLp 2 (zᵀ *ᵥ (EuclideanSpace.single (Fin.last 2) b).ofLp)) := by
  set v := zᵀ *ᵥ (EuclideanSpace.single (Fin.last 2) b).ofLp
  have hv : ∀ ε : Fin 2, v ε = b * z 2 ε := fun ε ↦ by simp [v, EuclideanSpace.single]
  rw [matsumotoJetB_def, covectorNormSq_apply, WithLp.ofLp_toLp]
  change b ^ 2 * ∑ ε : Fin 2, ∑ η : Fin 2, (jetGramMatrix z)⁻¹ ε η * z 2 ε * z 2 η =
    ∑ ε : Fin 2, v ε * ∑ η : Fin 2, (jetGramMatrix z)⁻¹ ε η * v η
  simp_rw [hv, Fin.sum_univ_two]; ring

/-- On full-rank jets, `matsumotoJetB b z = matsumotoJetE b z / jetAreaElement z ^ 2`. -/
theorem matsumotoJetB_eq_E_div_C_sq (b : ℝ) {z : Matrix (Fin 3) (Fin 2) ℝ}
    (hz : Function.Injective z.mulVec) :
    matsumotoJetB b z = matsumotoJetE b z / jetAreaElement z ^ 2 := by
  set G := jetGramMatrix z; have hdet_pos : 0 < G.det := det_jetGramMatrix_pos hz
  rw [matsumotoJetB_def, sq_jetAreaElement,
    show G⁻¹ = (G.det)⁻¹ • Matrix.adjugate G by rw [Matrix.inv_def, Ring.inverse_eq_inv']]
  simp only [Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.adjugate_fin_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, matsumotoJetE_def,
    surfaceNormalCross_zero, surfaceNormalCross_one]
  simp only [G, jetGramMatrix_apply, Fin.sum_univ_three]
  field_simp [hdet_pos.ne']; ring

/-- Pullback bound `matsumotoJetB b z ≤ b ^ 2` for every full-rank `3 × 2` jet `z`. -/
theorem matsumotoJetB_le_sq (b : ℝ) {z : Matrix (Fin 3) (Fin 2) ℝ}
    (hz : Function.Injective z.mulVec) : matsumotoJetB b z ≤ b ^ 2 := by
  rw [matsumotoJetB_eq_covectorNormSq]
  have h := covectorNormSq_pullback_le (Matrix.PosDef.one (n := Fin 3)) hz
    (EuclideanSpace.single (Fin.last 2) b)
  rw [Matrix.mul_one] at h; simpa only [covectorNormSq_one_single, jetGramMatrix_def] using h

/-- **Induced BH Jet Density of a Matsumoto Surface (`B(z)` Form).** -/
theorem minkowskiBHJetDensity_minkowskiMatsumoto3_eq_B {b : ℝ} (hb : |b| < 1)
    {z : Matrix (Fin 3) (Fin 2) ℝ} (hz : Function.Injective z.mulVec) :
    minkowskiBHJetDensity (minkowskiMatsumotoNorm 2 b) z =
      (2 / (2 + matsumotoJetB b z)) * jetAreaElement z := by
  have hG : (jetGramMatrix z).PosDef := (jetGramMatrix_posDef_iff z).mpr hz
  have hb_sq : b ^ 2 < 1 := by
    simpa [sq_abs] using pow_lt_pow_left₀ hb (abs_nonneg b) two_ne_zero
  have hcov_lt : covectorNormSq (jetGramMatrix z)
      (WithLp.toLp 2 (zᵀ *ᵥ (EuclideanSpace.single (Fin.last 2) b).ofLp)) < 1 :=
    lt_of_le_of_lt ((matsumotoJetB_eq_covectorNormSq b z) ▸ matsumotoJetB_le_sq b hz) hb_sq
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      minkowskiMatsumotoNorm 2 b (WithLp.toLp 2 (z.mulVec y.ofLp))) =
      matsumotoNorm (jetGramMatrix z)
        (WithLp.toLp 2 (zᵀ *ᵥ (EuclideanSpace.single (Fin.last 2) b).ofLp)) :=
    funext fun y ↦ by
      rw [minkowskiMatsumotoNorm_apply, matsumotoNorm_comp_mulVec, Matrix.mul_one]; rfl
  rw [minkowskiBHJetDensity_eq_busemannHausdorffSigma, hfun,
    busemannHausdorffSigma_matsumotoNorm_two hG hcov_lt, ← matsumotoJetB_eq_covectorNormSq b z,
    jetAreaElement_def]

/-- **Induced BH Jet Density of a Matsumoto Surface (`C, E` Form).** -/
theorem minkowskiBHJetDensity_minkowskiMatsumoto3 {b : ℝ} (hb : |b| < 1)
    {z : Matrix (Fin 3) (Fin 2) ℝ} (hz : Function.Injective z.mulVec) :
    minkowskiBHJetDensity (minkowskiMatsumotoNorm 2 b) z =
      2 * jetAreaElement z ^ 3 / (2 * jetAreaElement z ^ 2 + matsumotoJetE b z) := by
  rw [minkowskiBHJetDensity_minkowskiMatsumoto3_eq_B hb hz, matsumotoJetB_eq_E_div_C_sq b hz]
  have hC := jetAreaElement_pos hz; have hE := matsumotoJetE_nonneg b z
  have hd : 2 * jetAreaElement z ^ 2 + matsumotoJetE b z ≠ 0 := by positivity
  field_simp [hC.ne', hd]

/-- Strict positivity of the induced Matsumoto surface BH jet density on full-rank jets. -/
theorem minkowskiBHJetDensity_minkowskiMatsumoto3_pos {b : ℝ} (hb : |b| < 1)
    {z : Matrix (Fin 3) (Fin 2) ℝ} (hz : Function.Injective z.mulVec) :
    0 < minkowskiBHJetDensity (minkowskiMatsumotoNorm 2 b) z := by
  rw [minkowskiBHJetDensity_minkowskiMatsumoto3 hb hz]
  have := jetAreaElement_pos hz; have := matsumotoJetE_nonneg b z; positivity

/-- Smoothness (`C^∞`) of the induced Matsumoto surface BH jet density at every full-rank jet. -/
theorem contDiffAt_minkowskiBHJetDensity_minkowskiMatsumoto3 {b : ℝ} (hb : |b| < 1)
    {z : Matrix (Fin 3) (Fin 2) ℝ} (hz : Function.Injective z.mulVec) :
    ContDiffAt ℝ ∞ (minkowskiBHJetDensity (minkowskiMatsumotoNorm 2 b) :
      Matrix (Fin 3) (Fin 2) ℝ → ℝ) z := by
  have hC := contDiffAt_jetAreaElement hz
  have hden_ne : 2 * jetAreaElement z ^ 2 + matsumotoJetE b z ≠ 0 := by
    have := jetAreaElement_pos hz; have := matsumotoJetE_nonneg b z; positivity
  have hform : ContDiffAt ℝ ∞ (fun w : Matrix (Fin 3) (Fin 2) ℝ ↦
      2 * jetAreaElement w ^ 3 / (2 * jetAreaElement w ^ 2 + matsumotoJetE b w)) z :=
    ((contDiffAt_const (c := (2 : ℝ))).mul (hC.pow 3)).div
      (((contDiffAt_const (c := (2 : ℝ))).mul (hC.pow 2)).add
        (contDiff_matsumotoJetE b).contDiffAt) hden_ne
  refine hform.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ w in 𝓝 z, 0 < (jetGramMatrix w).det := by
    have hcont : ContinuousAt (fun w : Matrix (Fin 3) (Fin 2) ℝ ↦ (jetGramMatrix w).det) z := by
      rw [show (fun w : Matrix (Fin 3) (Fin 2) ℝ ↦ (jetGramMatrix w).det) =
          fun w ↦ jetAreaElement w ^ 2 from funext fun w ↦ (sq_jetAreaElement w).symm]
      exact (hC.pow 2).continuousAt
    exact hcont.eventually (Ioi_mem_nhds (det_jetGramMatrix_pos hz))
  filter_upwards [hev] with w hw
  exact minkowskiBHJetDensity_minkowskiMatsumoto3 hb ((det_jetGramMatrix_pos_iff w).mp hw)

/-- Pullback BH volume density formula for an immersed surface `φ : ℝ² → ℝ³` in
`minkowskiMatsumoto3 b`. -/
theorem pullback_busemannHausdorffSigma_minkowskiMatsumoto3 {b : ℝ} (hb : |b| < 1)
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 2)}
    (hφ : Function.Injective (fderiv ℝ φ x)) :
    busemannHausdorffSigma (pullback φ (minkowskiMatsumoto3 b) x) =
      2 * jetAreaElement (jacobianMatrix φ x) ^ 3 /
        (2 * jetAreaElement (jacobianMatrix φ x) ^ 2 + matsumotoJetE b (jacobianMatrix φ x)) := by
  rw [pullback_busemannHausdorffSigma_eq_inducedBHJetDensity]
  exact minkowskiBHJetDensity_minkowskiMatsumoto3 hb
    ((injective_fderiv_iff_injective_mulVec_jacobianMatrix φ x).mp hφ)

/-- Exact area (Lebesgue measure) of the pulled-back indicatrix ball for a surface in `ℝ³`. -/
theorem indicatrixVolume_pullback_minkowskiMatsumoto3 {b : ℝ} (hb : |b| < 1)
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 2)}
    (hφ : Function.Injective (fderiv ℝ φ x)) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
        (indicatrixBall (pullback φ (minkowskiMatsumoto3 b) x)) =
      Real.pi * (2 * jetAreaElement (jacobianMatrix φ x) ^ 2 +
          matsumotoJetE b (jacobianMatrix φ x)) /
        (2 * jetAreaElement (jacobianMatrix φ x) ^ 3) := by
  have hz := (injective_fderiv_iff_injective_mulVec_jacobianMatrix φ x).mp hφ
  have hC := jetAreaElement_pos hz; have hE := matsumotoJetE_nonneg b (jacobianMatrix φ x)
  have hsig := pullback_busemannHausdorffSigma_minkowskiMatsumoto3 hb hφ
  rw [busemannHausdorffSigma_def, unitBallVolume_two] at hsig
  have hpos_rhs : 0 < 2 * jetAreaElement (jacobianMatrix φ x) ^ 3 /
      (2 * jetAreaElement (jacobianMatrix φ x) ^ 2 + matsumotoJetE b (jacobianMatrix φ x)) := by
    positivity
  have hV_ne : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
      (indicatrixBall (pullback φ (minkowskiMatsumoto3 b) x)) ≠ 0 := fun h0 ↦ by
    rw [h0, div_zero] at hsig; linarith
  have hden_ne : 2 * jetAreaElement (jacobianMatrix φ x) ^ 2 +
      matsumotoJetE b (jacobianMatrix φ x) ≠ 0 := by positivity
  rw [div_eq_div_iff hV_ne hden_ne] at hsig
  rw [eq_div_iff (by positivity : 2 * jetAreaElement (jacobianMatrix φ x) ^ 3 ≠ 0)]; linarith

end MatsumotoSurfaceJet

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete 2D Matsumoto factor at `b = 1 / 4`: `f_BH(1 / 4) = 32 / 33`. -/
theorem alphaBetaBHVolumeFactor_matsumoto_two_quarter :
    alphaBetaBHVolumeFactor 2 (1 / 4) matsumotoProfile = 32 / 33 := by
  rw [alphaBetaBHVolumeFactor_matsumoto_two]; norm_num

/-- Concrete 3D Matsumoto factor at `b = 1 / 4`: `f_BH(1 / 4) = 16 / 17`. -/
theorem alphaBetaBHVolumeFactor_matsumoto_three_quarter :
    alphaBetaBHVolumeFactor 3 (1 / 4) matsumotoProfile = 16 / 17 := by
  rw [alphaBetaBHVolumeFactor_matsumoto_three]; norm_num

/-- Concrete horizontal vs vertical plane jet witness in `(ℝ³, F_{1/4})`: horizontal plane has
density `1`, while vertical `xz`-plane has strictly smaller density `32 / 33`. -/
theorem minkowskiBHJetDensity_matsumoto3_witness :
    let zH : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
      if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else 0
    let zV : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
      if (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1 else 0
    minkowskiBHJetDensity (minkowskiMatsumotoNorm 2 (1 / 4)) zH = 1 ∧
      minkowskiBHJetDensity (minkowskiMatsumotoNorm 2 (1 / 4)) zV = 32 / 33 := by
  intro zH zV
  have hH_inj : Function.Injective zH.mulVec := fun u v huv ↦ by
    ext i; fin_cases i
    · simpa [zH, mulVec, dotProduct, Fin.sum_univ_two] using congrFun huv 0
    · simpa [zH, mulVec, dotProduct, Fin.sum_univ_two] using congrFun huv 1
  have hV_inj : Function.Injective zV.mulVec := fun u v huv ↦ by
    ext i; fin_cases i
    · simpa [zV, mulVec, dotProduct, Fin.sum_univ_two] using congrFun huv 0
    · simpa [zV, mulVec, dotProduct, Fin.sum_univ_two] using congrFun huv 2
  have hCH : jetAreaElement zH = 1 := by
    rw [jetAreaElement_def, ← norm_sq_surfaceNormalCross_eq_det_jetGramMatrix,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change (surfaceNormalCross zH 0 ^ 2 + surfaceNormalCross zH 1 ^ 2 +
      surfaceNormalCross zH 2 ^ 2).sqrt = 1
    rw [surfaceNormalCross_zero, surfaceNormalCross_one, surfaceNormalCross_two]
    simp [zH]
  have hCV : jetAreaElement zV = 1 := by
    rw [jetAreaElement_def, ← norm_sq_surfaceNormalCross_eq_det_jetGramMatrix,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change (surfaceNormalCross zV 0 ^ 2 + surfaceNormalCross zV 1 ^ 2 +
      surfaceNormalCross zV 2 ^ 2).sqrt = 1
    rw [surfaceNormalCross_zero, surfaceNormalCross_one, surfaceNormalCross_two]
    simp [zV]
  have hEH : matsumotoJetE (1 / 4) zH = 0 := by
    rw [matsumotoJetE_def, surfaceNormalCross_zero, surfaceNormalCross_one]; simp [zH]
  have hEV : matsumotoJetE (1 / 4) zV = 1 / 16 := by
    rw [matsumotoJetE_def, surfaceNormalCross_zero, surfaceNormalCross_one]; simp [zV]; norm_num
  exact ⟨by rw [minkowskiBHJetDensity_minkowskiMatsumoto3 (by norm_num) hH_inj, hCH, hEH]; norm_num,
    by rw [minkowskiBHJetDensity_minkowskiMatsumoto3 (by norm_num) hV_inj, hCV, hEV]; norm_num⟩

end Witnesses

end FinslerGeometry
