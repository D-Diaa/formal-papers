/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.DiscExpBound
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.DiscJensen
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Complex-Euclidean Plurisubharmonic Ball Estimates

Building on the 1D disc estimates (`DiscJensen.lean`, `DiscExpBound.lean`), this file proves the
complex-Euclidean `n`-dimensional ball estimates on any finite-dimensional complex normed space `E`
equipped with an additive Haar measure `μ`:

1. `det_real_complex_smul`: the real determinant of `w ↦ c • w` on `E` is
   `‖c‖ ^ (2 * Module.finrank ℂ E)`.
2. `ball_meanValue_le`: for `C²` plurisubharmonic `h` on `closedBall z₀ R`,
   `h z₀ ≤ (μ.real (Metric.ball z₀ R))⁻¹ * ∫ w in Metric.ball z₀ R, h w ∂μ`.
3. `ball_exp_integral_le`: for `1 ≤ Module.finrank ℂ E` and `C²` plurisubharmonic `h ≤ 0` on
   `closedBall 0 3` with `-M₁ ≤ h 0` (`0 ≤ M₁`), for all `0 ≤ α ≤ Real.log (6 / 5) / (M₁ + 1)`,
   `∫ z in Metric.ball (0 : E) 1, Real.exp (-α * h z) ∂μ ≤
     (2 * Real.pi * Real.log 2)⁻¹ * μ.real (Metric.ball (0 : E) 2) *
       (50 * Real.pi * Real.exp (981 * Real.log (6 / 5)))`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal Real

namespace TauCeti
namespace BandoMabuchi

section ComplexEuclideanBall

private theorem algebra_norm_complex (c : ℂ) : Algebra.norm ℝ c = ‖c‖ ^ 2 := by
  rw [Algebra.norm_eq_matrix_det Complex.basisOneI, Matrix.det_fin_two]
  have h00 : Algebra.leftMulMatrix Complex.basisOneI c 0 0 = c.re := by
    simp [Algebra.leftMulMatrix_eq_repr_mul, Complex.basisOneI]
  have h10 : Algebra.leftMulMatrix Complex.basisOneI c 1 0 = c.im := by
    simp [Algebra.leftMulMatrix_eq_repr_mul, Complex.basisOneI]
  have h01 : Algebra.leftMulMatrix Complex.basisOneI c 0 1 = -c.im := by
    simp [Algebra.leftMulMatrix_eq_repr_mul, Complex.basisOneI]
  have h11 : Algebra.leftMulMatrix Complex.basisOneI c 1 1 = c.re := by
    simp [Algebra.leftMulMatrix_eq_repr_mul, Complex.basisOneI]
  rw [h00, h10, h01, h11, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- Real determinant of complex scalar multiplication `w ↦ c • w` on a finite-dimensional
complex vector space `E` is `‖c‖ ^ (2 * Module.finrank ℂ E)`. -/
theorem det_real_complex_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (c : ℂ) :
    ((c • ContinuousLinearMap.id ℂ E).restrictScalars ℝ).det =
      ‖c‖ ^ (2 * Module.finrank ℂ E) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  change LinearMap.det ((c • (LinearMap.id : E →ₗ[ℂ] E)).restrictScalars ℝ) =
    ‖c‖ ^ (2 * Module.finrank ℂ E)
  rw [LinearMap.det_restrictScalars, LinearMap.det_smul, LinearMap.det_id, mul_one,
    map_pow, algebra_norm_complex, pow_mul]

private theorem lintegral_complex_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {c : ℂ} (hc : c ≠ 0) {s : Set E} (hs : MeasurableSet s) (f : E → ℝ≥0∞) :
    ∫⁻ z in (fun w : E ↦ c • w) '' s, f z ∂μ =
      ENNReal.ofReal (‖c‖ ^ (2 * Module.finrank ℂ E)) * ∫⁻ w in s, f (c • w) ∂μ := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let T : E →L[ℝ] E := (c • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
  have hinj : InjOn T s := fun w₁ _ w₂ _ h ↦ smul_right_injective E hc h
  have hfd : ∀ w ∈ s, HasFDerivWithinAt T T s w := fun _ _ ↦ T.hasFDerivWithinAt
  have hchg := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hs hfd hinj f
  have hdet : |T.det| = ‖c‖ ^ (2 * Module.finrank ℂ E) := by
    rw [det_real_complex_smul c, abs_of_nonneg (pow_nonneg (norm_nonneg c) _)]
  change ∫⁻ z in T '' s, f z ∂μ = _
  rw [hchg]
  simp_rw [hdet]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

private theorem integral_ball_complex_unit_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {c : ℂ} (hc : ‖c‖ = 1) {R : ℝ} (f : E → ℝ) :
    ∫ w in Metric.ball (0 : E) R, f (c • w) ∂μ = ∫ w in Metric.ball (0 : E) R, f w ∂μ := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have hc0 : c ≠ 0 := by intro h; subst h; simp at hc
  let T : E →L[ℝ] E := (c • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
  have hinj : InjOn T (Metric.ball (0 : E) R) := fun w₁ _ w₂ _ h ↦ smul_right_injective E hc0 h
  have hfd : ∀ w ∈ Metric.ball (0 : E) R, HasFDerivWithinAt T T (Metric.ball (0 : E) R) w :=
    fun _ _ ↦ T.hasFDerivWithinAt
  have himg : T '' Metric.ball (0 : E) R = Metric.ball (0 : E) R := by
    ext z
    simp only [mem_image, mem_ball_zero_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      change ‖c • w‖ < R
      rw [norm_smul, hc, one_mul]; exact hw
    · intro hz
      refine ⟨c⁻¹ • z, ?_, ?_⟩
      · rw [norm_smul, norm_inv, hc, inv_one, one_mul]; exact hz
      · change c • (c⁻¹ • z) = z; rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]
  have hchg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul μ measurableSet_ball
    hfd hinj f
  rw [himg] at hchg
  rw [hchg]
  refine setIntegral_congr_fun measurableSet_ball fun w _ ↦ ?_
  have hdet : |T.det| = 1 := by rw [det_real_complex_smul c, hc, one_pow, abs_one]
  rw [hdet, one_smul]; rfl

private theorem integral_ball_add_left {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (z₀ : E) (R : ℝ) (f : E → ℝ) :
    ∫ w in Metric.ball (0 : E) R, f (z₀ + w) ∂μ = ∫ w in Metric.ball z₀ R, f w ∂μ := by
  have h1 := MeasureTheory.integral_add_left_eq_self
    (fun w : E ↦ (Metric.ball z₀ R).indicator f w) z₀ (μ := μ)
  have hpre : (fun w : E ↦ (Metric.ball z₀ R).indicator f (z₀ + w)) =
      (Metric.ball (0 : E) R).indicator (fun w ↦ f (z₀ + w)) := by
    funext w
    by_cases hw : w ∈ Metric.ball (0 : E) R
    · have hw' : z₀ + w ∈ Metric.ball z₀ R := by
        simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left] using mem_ball_zero_iff.1 hw
      rw [indicator_of_mem hw', indicator_of_mem hw]
    · have hw' : z₀ + w ∉ Metric.ball z₀ R := by
        simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left] using (mt mem_ball_zero_iff.2 hw)
      rw [indicator_of_notMem hw', indicator_of_notMem hw]
  rw [hpre, integral_indicator measurableSet_ball, integral_indicator measurableSet_ball] at h1
  exact h1

private theorem lintegral_annulus_inv_norm_sq {r : ℝ} (hr : 0 < r) :
    ∫⁻ ζ in {ζ : ℂ | r / 2 < ‖ζ‖ ∧ ‖ζ‖ < r}, ENNReal.ofReal (‖ζ‖ ^ 2)⁻¹ =
      ENNReal.ofReal (2 * Real.pi * Real.log 2) := by
  let S : Set ℂ := {ζ : ℂ | r / 2 < ‖ζ‖ ∧ ‖ζ‖ < r}
  have hS_meas : MeasurableSet S :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have hcont_pol : Continuous Complex.polarCoord.symm :=
    Complex.equivRealProdCLM.symm.continuous.comp continuous_polarCoord_symm
  rw [← lintegral_indicator hS_meas, ← Complex.lintegral_comp_polarCoord_symm]
  have hset : Complex.polarCoord.symm ⁻¹' S ∩ polarCoord.target =
      Ioo (r / 2) r ×ˢ Ioo (-Real.pi) Real.pi := by
    ext ⟨t, θ⟩
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, Complex.norm_polarCoord_symm,
      polarCoord_target, mem_prod, mem_Ioi, mem_Ioo, S]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨ht, hθ⟩⟩
      rw [abs_of_pos ht] at h1 h2; exact ⟨⟨h1, h2⟩, hθ⟩
    · rintro ⟨⟨h1, h2⟩, hθ⟩
      have ht : 0 < t := lt_trans (half_pos hr) h1
      rw [abs_of_pos ht]; exact ⟨⟨h1, h2⟩, ⟨ht, hθ⟩⟩
  have hsm : (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 •
        S.indicator (fun w : ℂ ↦ ENNReal.ofReal (‖w‖ ^ 2)⁻¹) (Complex.polarCoord.symm p)) =
      (Complex.polarCoord.symm ⁻¹' S).indicator
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 *
          ENNReal.ofReal (‖Complex.polarCoord.symm p‖ ^ 2)⁻¹) := by
    funext p
    by_cases hp : Complex.polarCoord.symm p ∈ S
    · rw [indicator_of_mem hp, indicator_of_mem (mem_preimage.2 hp), smul_eq_mul]
    · rw [indicator_of_notMem hp, indicator_of_notMem (show p ∉ _ from hp), smul_zero]
  rw [hsm, setLIntegral_indicator (hS_meas.preimage hcont_pol.measurable), hset]
  have hcongr : ∀ p ∈ Ioo (r / 2) r ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 * ENNReal.ofReal (‖Complex.polarCoord.symm p‖ ^ 2)⁻¹ =
        ENNReal.ofReal p.1⁻¹ := fun p hp ↦ by
    have ht : 0 < p.1 := lt_trans (half_pos hr) hp.1.1
    rw [Complex.norm_polarCoord_symm, abs_of_pos ht, ← ENNReal.ofReal_mul ht.le]
    congr 1; field_simp [ht.ne']
  rw [setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hcongr]
  have hprod : ∫⁻ p in Ioo (r / 2) r ×ˢ Ioo (-Real.pi) Real.pi, ENNReal.ofReal p.1⁻¹ =
      (∫⁻ t in Ioo (r / 2) r, ENNReal.ofReal t⁻¹) * volume (Ioo (-Real.pi) Real.pi) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1⁻¹)
        (ENNReal.measurable_ofReal.comp measurable_fst.inv).aemeasurable]
    simp_rw [lintegral_const, Measure.restrict_apply_univ]
    rw [lintegral_mul_const' _ _ measure_Ioo_lt_top.ne]
  rw [hprod, Real.volume_Ioo, sub_neg_eq_add, ← two_mul]
  have hinv_cont : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Icc (r / 2) r) :=
    continuousOn_inv₀.mono fun t ht ↦ (lt_of_lt_of_le (half_pos hr) ht.1).ne'
  have hint_inv : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioo (r / 2) r) volume :=
    (hinv_cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have h1d : ∫⁻ t in Ioo (r / 2) r, ENNReal.ofReal t⁻¹ = ENNReal.ofReal (Real.log 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_inv
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
        inv_nonneg.2 (lt_trans (half_pos hr) ht.1).le)]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
      integral_inv_of_pos (half_pos hr) hr]
    congr 1; field_simp [hr.ne']
  rw [h1d, ← ENNReal.ofReal_mul (Real.log_nonneg (by norm_num))]
  congr 1; ring

/-- **Complex-Euclidean ball mean-value inequality**:
if `h : E → ℝ` is `C²` and plurisubharmonic along complex lines on an open set containing
`closedBall z₀ R` (`R > 0`), then for any additive Haar measure `μ` on `E`,
`h z₀ ≤ (μ.real (Metric.ball z₀ R))⁻¹ * ∫ w in Metric.ball z₀ R, h w ∂μ`. -/
theorem ball_meanValue_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {U : Set E} {h : E → ℝ} {z₀ : E} {R : ℝ}
    (hU : IsOpen U) (hR : 0 < R) (hsub : closedBall z₀ R ⊆ U) (hh : ContDiffOn ℝ 2 h U)
    (hpsh : ∀ z ∈ closedBall z₀ R, ∀ v : E, 0 ≤ lap2D (fun ζ : ℂ ↦ h (z + ζ • v)) 0) :
    h z₀ ≤ (μ.real (Metric.ball z₀ R))⁻¹ * ∫ w in Metric.ball z₀ R, h w ∂μ := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have hvol_pos : 0 < μ.real (Metric.ball z₀ R) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos (isOpen_ball.measure_pos μ (nonempty_ball.2 hR)).ne'
      measure_ball_lt_top.ne
  have hvol_eq : μ.real (Metric.ball (0 : E) R) = μ.real (Metric.ball z₀ R) := by
    simp [Measure.real_def, Measure.addHaar_ball_center]
  have hpt : ∀ w ∈ Metric.ball (0 : E) R,
      h z₀ ≤ (2 * Real.pi)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi, h (z₀ + Complex.exp ((θ : ℂ) * Complex.I) • w) := by
    intro w hw
    let f : ℂ → ℝ := fun ζ ↦ h (z₀ + ζ • w)
    let Uf : Set ℂ := (fun ζ : ℂ ↦ z₀ + ζ • w) ⁻¹' U
    have hUf : IsOpen Uf := hU.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have hsubf : closedBall (0 : ℂ) 1 ⊆ Uf := fun ζ hζ ↦ hsub <| by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
      have h1 : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.1 hζ
      have h2 : ‖w‖ ≤ R := (mem_ball_zero_iff.1 hw).le
      nlinarith [norm_nonneg ζ, norm_nonneg w]
    have hhf : ContDiffOn ℝ 2 f Uf :=
      hh.comp ((contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn)
        (mapsTo_preimage _ _)
    have hΔf : ∀ ζ ∈ closedBall (0 : ℂ) 1, 0 ≤ lap2D f ζ := fun ζ hζ ↦ by
      have hmem : z₀ + ζ • w ∈ closedBall z₀ R := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
        nlinarith [mem_closedBall_zero_iff.1 hζ, (mem_ball_zero_iff.1 hw).le,
          norm_nonneg ζ, norm_nonneg w]
      have hshift : (fun u : ℂ ↦ f (ζ + u)) = fun u : ℂ ↦ h ((z₀ + ζ • w) + u • w) := by
        funext u; dsimp only [f]; rw [add_smul, add_assoc]
      have hcd : ContDiffAt ℝ 2 f (ζ + 0) := by
        rw [add_zero]; exact hhf.contDiffAt (hUf.mem_nhds (hsubf hζ))
      have h1 := lap2D_comp_add (h := f) ζ 0 hcd
      rw [add_zero] at h1
      rw [← h1, hshift]
      exact hpsh (z₀ + ζ • w) hmem w
    have hmono := discCircleMean_monotoneOn hUf zero_le_one hsubf hhf hΔf
    have hle := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    rw [discCircleMean_zero] at hle
    have h0_eq : f 0 = h z₀ := by simp [f]
    have h1_eq : discCircleMean f 1 = (2 * Real.pi)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi, h (z₀ + Complex.exp ((θ : ℂ) * Complex.I) • w) := by
      change (2 * Real.pi)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi,
          h (z₀ + (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • w) = _
      simp only [Complex.ofReal_one, one_mul]
    rw [h0_eq, h1_eq] at hle
    exact hle
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let g : E → ℝ → ℝ := fun w θ ↦ h (z₀ + Complex.exp ((θ : ℂ) * Complex.I) • w)
  have hg_cont : ContinuousOn (Function.uncurry g)
      (closedBall (0 : E) R ×ˢ Icc (-Real.pi) Real.pi) := by
    have hmap : Continuous (fun p : E × ℝ ↦ z₀ + Complex.exp ((p.2 : ℂ) * Complex.I) • p.1) :=
      continuous_const.add ((Complex.continuous_exp.comp
        ((Complex.ofRealCLM.continuous.comp continuous_snd).mul continuous_const)).smul
        continuous_fst)
    refine hh.continuousOn.comp hmap.continuousOn fun p hp ↦ hsub ?_
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    exact mem_closedBall_zero_iff.1 hp.1
  have hg_int : Integrable (Function.uncurry g)
      ((μ.restrict (Metric.ball (0 : E) R)).prod (volume.restrict (Ioc (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict]
    exact (hg_cont.integrableOn_compact
      ((isCompact_closedBall (0 : E) R).prod isCompact_Icc)).mono_set
      (prod_mono ball_subset_closedBall Ioc_subset_Icc_self)
  have hswap := MeasureTheory.integral_integral_swap hg_int
  have hrhs_eq : ∫ w in Metric.ball (0 : E) R,
      ((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, g w θ) ∂μ =
      ∫ w in Metric.ball z₀ R, h w ∂μ := by
    rw [integral_const_mul]
    have hrew : ∫ w in Metric.ball (0 : E) R, (∫ θ in (-Real.pi)..Real.pi, g w θ) ∂μ =
        ∫ w in Metric.ball (0 : E) R, (∫ θ in Ioc (-Real.pi) Real.pi, g w θ) ∂μ :=
      setIntegral_congr_fun measurableSet_ball fun w _ ↦ intervalIntegral.integral_of_le hpi
    rw [hrew, hswap]
    have hinner (θ : ℝ) : ∫ w in Metric.ball (0 : E) R, g w θ ∂μ =
        ∫ w in Metric.ball z₀ R, h w ∂μ := by
      dsimp only [g]
      rw [integral_ball_complex_unit_smul μ (Complex.norm_exp_ofReal_mul_I θ)
        (fun w ↦ h (z₀ + w)), integral_ball_add_left μ z₀ R h]
    simp_rw [hinner]
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_neg_eq_add, ← two_mul,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
  have houter_int : IntegrableOn (fun w : E ↦
      (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, g w θ) (Metric.ball (0 : E) R) μ := by
    have h1 := hg_int.integral_prod_left.const_mul (2 * Real.pi)⁻¹
    refine h1.congr (ae_restrict_of_forall_mem measurableSet_ball fun w _ ↦ ?_)
    dsimp only [Function.uncurry]; rw [intervalIntegral.integral_of_le hpi]
  have hint_le : μ.real (Metric.ball (0 : E) R) * h z₀ ≤ ∫ w in Metric.ball z₀ R, h w ∂μ := by
    rw [← hrhs_eq]
    calc μ.real (Metric.ball (0 : E) R) * h z₀
        = ∫ _w in Metric.ball (0 : E) R, h z₀ ∂μ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ w in Metric.ball (0 : E) R,
            ((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, g w θ) ∂μ :=
          setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) houter_int
            measurableSet_ball hpt
  rw [hvol_eq] at hint_le
  rw [inv_mul_eq_div, le_div_iff₀ hvol_pos, mul_comm]
  exact hint_le

/-- **Complex-Euclidean ball uniform exponential integrability**:
on any finite-dimensional complex normed space `E` of complex dimension `n ≥ 1` with an additive
Haar measure `μ`, if `h : E → ℝ` is `C²` and plurisubharmonic on an open set containing
`closedBall 0 3` with `h ≤ 0` and `-M₁ ≤ h 0` (`M₁ ≥ 0`), then for every
`0 ≤ α ≤ Real.log (6 / 5) / (M₁ + 1)`,
`∫ z in Metric.ball (0 : E) 1, Real.exp (-α * h z) ∂μ ≤
  (2 * Real.pi * Real.log 2)⁻¹ * μ.real (Metric.ball (0 : E) 2) *
    (50 * Real.pi * Real.exp (981 * Real.log (6 / 5)))`. -/
theorem ball_exp_integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hn : 1 ≤ Module.finrank ℂ E)
    {U : Set E} {h : E → ℝ} {M₁ α : ℝ}
    (hU : IsOpen U) (hsub : closedBall (0 : E) 3 ⊆ U) (hh : ContDiffOn ℝ 2 h U)
    (hpsh : ∀ z ∈ closedBall (0 : E) 3, ∀ v : E, 0 ≤ lap2D (fun ζ : ℂ ↦ h (z + ζ • v)) 0)
    (hle0 : ∀ z ∈ closedBall (0 : E) 3, h z ≤ 0)
    (hM₁ : 0 ≤ M₁) (h0 : -M₁ ≤ h 0) (hα0 : 0 ≤ α) (hα : α ≤ Real.log (6 / 5) / (M₁ + 1)) :
    ∫ z in Metric.ball (0 : E) 1, Real.exp (-α * h z) ∂μ ≤
      (2 * Real.pi * Real.log 2)⁻¹ * μ.real (Metric.ball (0 : E) 2) *
        (50 * Real.pi * Real.exp (981 * Real.log (6 / 5))) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  set n : ℕ := Module.finrank ℂ E
  set C₁ : ℝ := 50 * Real.pi * Real.exp (981 * Real.log (6 / 5))
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
  let A : Set E := {w : E | 1 ≤ ‖w‖ ∧ ‖w‖ < 2}
  have hA_meas : MeasurableSet A :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have hA_sub : A ⊆ Metric.ball (0 : E) 2 := fun w hw ↦ mem_ball_zero_iff.2 hw.2
  let D : Set ℂ := Metric.ball (0 : ℂ) 1 \ {0}
  have hD_meas : MeasurableSet D := measurableSet_ball.diff (measurableSet_singleton 0)
  let F : E × ℂ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (‖p.2‖ ^ (2 * n - 2) * Real.exp (-α * h (p.2 • p.1)))
  have hF_meas : AEMeasurable F ((μ.restrict A).prod (volume.restrict D)) := by
    have hcont : ContinuousOn (fun p : E × ℂ ↦
        ‖p.2‖ ^ (2 * n - 2) * Real.exp (-α * h (p.2 • p.1))) (A ×ˢ D) := by
      have hmap : Continuous (fun p : E × ℂ ↦ p.2 • p.1) := continuous_snd.smul continuous_fst
      have hmaps : MapsTo (fun p : E × ℂ ↦ p.2 • p.1) (A ×ˢ D) U := fun p hp ↦ hsub <| by
        rw [mem_closedBall_zero_iff, norm_smul]
        have h1 : ‖p.2‖ < 1 := mem_ball_zero_iff.1 hp.2.1
        have h2 : ‖p.1‖ < 2 := hp.1.2
        nlinarith [norm_nonneg p.1, norm_nonneg p.2]
      exact (continuousOn_snd.norm.pow _).mul
        (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (hh.continuousOn.comp hmap.continuousOn hmaps)))
    rw [Measure.prod_restrict]
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      (hcont.aestronglyMeasurable (hA_meas.prod hD_meas)).aemeasurable
  have hslice_bound (w : E) (hw : w ∈ A) :
      ∫⁻ ζ in D, F (w, ζ) ≤ ENNReal.ofReal C₁ := by
    have hw1 : 1 ≤ ‖w‖ := hw.1
    have hw2 : ‖w‖ < 2 := hw.2
    have hw_pos : 0 < ‖w‖ := by linarith
    let v : E := (‖w‖⁻¹ : ℝ) • w
    have hv_norm : ‖v‖ = 1 := by
      dsimp only [v]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hw_pos),
        inv_mul_cancel₀ hw_pos.ne']
    let hv_fn : ℂ → ℝ := fun u ↦ h (u • v)
    let Uv : Set ℂ := (fun u : ℂ ↦ u • v) ⁻¹' U
    have hUv : IsOpen Uv := hU.preimage (continuous_id.smul continuous_const)
    have hsubv : closedBall (0 : ℂ) 3 ⊆ Uv := fun u hu ↦ hsub <| by
      rw [mem_closedBall_zero_iff, norm_smul, hv_norm, mul_one]
      exact mem_closedBall_zero_iff.1 hu
    have hhv : ContDiffOn ℝ 2 hv_fn Uv :=
      hh.comp (contDiff_id.smul contDiff_const).contDiffOn (mapsTo_preimage _ _)
    have hΔv : ∀ u ∈ closedBall (0 : ℂ) 3, 0 ≤ lap2D hv_fn u := fun u hu ↦ by
      have hmem : u • v ∈ closedBall (0 : E) 3 := by
        rw [mem_closedBall_zero_iff, norm_smul, hv_norm, mul_one]
        exact mem_closedBall_zero_iff.1 hu
      have hshift : (fun t : ℂ ↦ hv_fn (u + t)) = fun t : ℂ ↦ h (u • v + t • v) := by
        funext t; dsimp only [hv_fn]; rw [add_smul]
      have hcd : ContDiffAt ℝ 2 hv_fn (u + 0) := by
        rw [add_zero]; exact hhv.contDiffAt (hUv.mem_nhds (hsubv hu))
      have h1 := lap2D_comp_add (h := hv_fn) u 0 hcd
      rw [add_zero] at h1
      rw [← h1, hshift]
      exact hpsh (u • v) hmem v
    have hlev : ∀ u ∈ closedBall (0 : ℂ) 3, hv_fn u ≤ 0 := fun u hu ↦
      hle0 (u • v) (by
        rw [mem_closedBall_zero_iff, norm_smul, hv_norm, mul_one]
        exact mem_closedBall_zero_iff.1 hu)
    have h0v : -M₁ ≤ hv_fn 0 := by simpa only [hv_fn, zero_smul] using h0
    have h1d := disc_exp_integral_le hUv hsubv hhv hΔv hlev hM₁ h0v hα0 hα
    have h1d_int : IntegrableOn (fun u : ℂ ↦ Real.exp (-α * hv_fn u))
        (Metric.ball (0 : ℂ) 2) volume :=
      ((Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (hhv.continuousOn.mono
          ((closedBall_subset_closedBall (by norm_num)).trans hsubv)))).integrableOn_compact
        (isCompact_closedBall 0 2)).mono_set ball_subset_closedBall
    have h1d_lin : ∫⁻ u in Metric.ball (0 : ℂ) 2, ENNReal.ofReal (Real.exp (-α * hv_fn u)) ≤
        ENNReal.ofReal C₁ := by
      rw [← ofReal_integral_eq_lintegral_ofReal h1d_int
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal h1d
    have hscale_img : (fun ζ : ℂ ↦ (‖w‖ : ℂ) * ζ) '' Metric.ball (0 : ℂ) 1 =
        Metric.ball (0 : ℂ) ‖w‖ := by
      ext u
      simp only [mem_image, mem_ball_zero_iff]
      constructor
      · rintro ⟨ζ, hζ, rfl⟩
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw_pos]
        nlinarith
      · intro hu
        refine ⟨((‖w‖⁻¹ : ℝ) : ℂ) * u, ?_, ?_⟩
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hw_pos)]
          exact (inv_mul_lt_iff₀ hw_pos).2 (by simpa only [mul_one] using hu)
        · rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hw_pos.ne',
            Complex.ofReal_one, one_mul]
    have hchg := lintegral_complex_smul (E := ℂ) volume (s := Metric.ball (0 : ℂ) 1)
      (Complex.ofReal_ne_zero.2 hw_pos.ne') measurableSet_ball
      (fun u : ℂ ↦ ENNReal.ofReal (Real.exp (-α * hv_fn u)))
    have hfin1 : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
    simp only [smul_eq_mul, hscale_img, hfin1, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hw_pos] at hchg
    have hstep1 : ∫⁻ ζ in D, F (w, ζ) ≤
        ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (Real.exp (-α * h (ζ • w))) := by
      refine (lintegral_mono_ae (ae_restrict_of_forall_mem hD_meas fun ζ hζ ↦ ?_)).trans
        (lintegral_mono_set sdiff_subset)
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow : ‖ζ‖ ^ (2 * n - 2) ≤ 1 :=
        pow_le_one₀ (norm_nonneg ζ) (mem_ball_zero_iff.1 hζ.1).le
      exact mul_le_of_le_one_left (Real.exp_pos _).le hpow
    have harg (ζ : ℂ) : hv_fn ((‖w‖ : ℂ) * ζ) = h (ζ • w) := by
      dsimp only [hv_fn, v]
      congr 1
      rw [← Complex.coe_smul, smul_smul, mul_comm ((‖w‖ : ℂ)) ζ, mul_assoc,
        ← Complex.ofReal_mul, mul_inv_cancel₀ hw_pos.ne', Complex.ofReal_one, mul_one]
    have hstep2 : ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (Real.exp (-α * h (ζ • w))) ≤
        ENNReal.ofReal (‖w‖ ^ 2) *
          ∫⁻ ζ in Metric.ball (0 : ℂ) 1,
            ENNReal.ofReal (Real.exp (-α * hv_fn ((‖w‖ : ℂ) * ζ))) := by
      simp_rw [harg]
      have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (‖w‖ ^ 2) := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by nlinarith)
      simpa only [one_mul] using mul_le_mul' h1le le_rfl
    exact hstep1.trans <| hstep2.trans <| by
      rw [← hchg]
      exact (lintegral_mono_set (ball_subset_ball hw2.le)).trans h1d_lin
  have hJ_upper : ∫⁻ w in A, (∫⁻ ζ in D, F (w, ζ)) ∂μ ≤
      μ (Metric.ball (0 : E) 2) * ENNReal.ofReal C₁ := by
    calc ∫⁻ w in A, (∫⁻ ζ in D, F (w, ζ)) ∂μ
        ≤ ∫⁻ _w in A, ENNReal.ofReal C₁ ∂μ :=
          lintegral_mono_ae (ae_restrict_of_forall_mem hA_meas hslice_bound)
      _ = ENNReal.ofReal C₁ * μ A := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal C₁ * μ (Metric.ball (0 : E) 2) := mul_le_mul' le_rfl (measure_mono hA_sub)
      _ = μ (Metric.ball (0 : E) 2) * ENNReal.ofReal C₁ := mul_comm _ _
  have hswap1 : ∫⁻ w in A, (∫⁻ ζ in D, F (w, ζ)) ∂μ =
      ∫⁻ ζ in D, ∫⁻ w in A, F (w, ζ) ∂μ :=
    lintegral_lintegral_swap hF_meas
  let K : ℂ × E → ℝ≥0∞ := fun q ↦
    if ‖q.1‖ ≤ ‖q.2‖ ∧ ‖q.2‖ < 2 * ‖q.1‖ then
      ENNReal.ofReal (‖q.1‖ ^ 2)⁻¹ * ENNReal.ofReal (Real.exp (-α * h q.2))
    else 0
  have hinner_eq (ζ : ℂ) (hζ : ζ ∈ D) :
      ∫⁻ w in A, F (w, ζ) ∂μ = ∫⁻ z in Metric.ball (0 : E) 2, K (ζ, z) ∂μ := by
    have hζ0 : ζ ≠ 0 := hζ.2
    have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
    have hζ_lt1 : ‖ζ‖ < 1 := mem_ball_zero_iff.1 hζ.1
    have hpull : ∫⁻ w in A, F (w, ζ) ∂μ =
        ENNReal.ofReal (‖ζ‖ ^ (2 * n - 2)) *
          ∫⁻ w in A, ENNReal.ofReal (Real.exp (-α * h (ζ • w))) ∂μ := by
      have hrew : ∀ w : E, F (w, ζ) = ENNReal.ofReal (‖ζ‖ ^ (2 * n - 2)) *
          ENNReal.ofReal (Real.exp (-α * h (ζ • w))) := fun w ↦ by
        dsimp only [F]; rw [ENNReal.ofReal_mul (pow_nonneg (norm_nonneg ζ) _)]
      simp_rw [hrew]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    rw [hpull]
    have himg : (fun w : E ↦ ζ • w) '' A = {z : E | ‖ζ‖ ≤ ‖z‖ ∧ ‖z‖ < 2 * ‖ζ‖} := by
      ext z
      simp only [mem_image, mem_ofPred_eq, A]
      constructor
      · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
        rw [norm_smul]; exact ⟨by nlinarith, by nlinarith⟩
      · rintro ⟨h1, h2⟩
        refine ⟨ζ⁻¹ • z, ⟨?_, ?_⟩, by rw [smul_smul, mul_inv_cancel₀ hζ0, one_smul]⟩
        · rw [norm_smul, norm_inv, le_inv_mul_iff₀ hζ_pos]; linarith
        · rw [norm_smul, norm_inv, inv_mul_lt_iff₀ hζ_pos]; linarith
    have hchg := lintegral_complex_smul μ hζ0 hA_meas
      (fun z : E ↦ ENNReal.ofReal (Real.exp (-α * h z)))
    rw [himg] at hchg
    have hpow_mul : ENNReal.ofReal (‖ζ‖ ^ (2 * n - 2)) =
        ENNReal.ofReal (‖ζ‖ ^ 2)⁻¹ * ENNReal.ofReal (‖ζ‖ ^ (2 * n)) := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 (sq_nonneg _))]
      congr 1
      have h2n : 2 * n = 2 + (2 * n - 2) := by omega
      conv_rhs => rw [h2n, pow_add]
      field_simp [hζ_pos.ne']
    rw [hpow_mul, mul_assoc, ← hchg]
    let Sζ : Set E := {z : E | ‖ζ‖ ≤ ‖z‖ ∧ ‖z‖ < 2 * ‖ζ‖}
    have hSζ_meas : MeasurableSet Sζ :=
      (isClosed_le continuous_const continuous_norm).measurableSet.inter
        (isOpen_lt continuous_norm continuous_const).measurableSet
    have hSζ_sub : Sζ ⊆ Metric.ball (0 : E) 2 := fun z hz ↦ by
      rw [mem_ball_zero_iff]; linarith [hz.2]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hind_eq : ∀ z ∈ Metric.ball (0 : E) 2,
        K (ζ, z) = Sζ.indicator (fun z ↦
          ENNReal.ofReal (‖ζ‖ ^ 2)⁻¹ * ENNReal.ofReal (Real.exp (-α * h z))) z := fun z _ ↦ by
      dsimp only [K, Sζ]
      split_ifs with hz
      · rw [indicator_of_mem hz]
      · rw [indicator_of_notMem hz]
    rw [setLIntegral_congr_fun measurableSet_ball hind_eq, setLIntegral_indicator hSζ_meas,
      inter_eq_left.2 hSζ_sub]
  have hK_meas : AEMeasurable K
      ((volume.restrict D).prod (μ.restrict (Metric.ball (0 : E) 2))) := by
    let T : Set (ℂ × E) := {q : ℂ × E | ‖q.1‖ ≤ ‖q.2‖ ∧ ‖q.2‖ < 2 * ‖q.1‖}
    have hT_meas : MeasurableSet T :=
      (isClosed_le continuous_fst.norm continuous_snd.norm).measurableSet.inter
        (isOpen_lt continuous_snd.norm (continuous_const.mul continuous_fst.norm)).measurableSet
    have hbase : AEMeasurable (fun q : ℂ × E ↦
        ENNReal.ofReal (‖q.1‖ ^ 2)⁻¹ * ENNReal.ofReal (Real.exp (-α * h q.2)))
        ((volume.restrict D).prod (μ.restrict (Metric.ball (0 : E) 2))) := by
      have hm1 : Measurable (fun q : ℂ × E ↦ ENNReal.ofReal (‖q.1‖ ^ 2)⁻¹) :=
        ENNReal.measurable_ofReal.comp ((continuous_fst.norm.pow 2).measurable.inv)
      have hcont2 : ContinuousOn (fun z : E ↦ Real.exp (-α * h z)) (Metric.ball (0 : E) 2) :=
        Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (hh.continuousOn.mono
            (ball_subset_closedBall.trans
              ((closedBall_subset_closedBall (by norm_num)).trans hsub))))
      have hm2 : AEMeasurable (fun q : ℂ × E ↦ ENNReal.ofReal (Real.exp (-α * h q.2)))
          ((volume.restrict D).prod (μ.restrict (Metric.ball (0 : E) 2))) :=
        (ENNReal.measurable_ofReal.comp_aemeasurable
          (hcont2.aestronglyMeasurable measurableSet_ball).aemeasurable).comp_snd
      exact hm1.aemeasurable.mul hm2
    exact (hbase.indicator hT_meas).congr (ae_of_all _ fun q ↦ by
      dsimp only [K]
      split_ifs with hq
      · exact indicator_of_mem (show q ∈ T from hq) _
      · exact indicator_of_notMem (show q ∉ T from hq) _)
  have hJ_lower : ENNReal.ofReal (2 * Real.pi * Real.log 2) *
      ∫⁻ z in Metric.ball (0 : E) 1, ENNReal.ofReal (Real.exp (-α * h z)) ∂μ ≤
      ∫⁻ w in A, (∫⁻ ζ in D, F (w, ζ)) ∂μ := by
    rw [hswap1, setLIntegral_congr_fun hD_meas hinner_eq, lintegral_lintegral_swap hK_meas]
    let B1' : Set E := Metric.ball (0 : E) 1 \ {0}
    have hB1'_meas : MeasurableSet B1' := measurableSet_ball.diff (measurableSet_singleton 0)
    have hB1'_sub : B1' ⊆ Metric.ball (0 : E) 2 :=
      sdiff_subset.trans (ball_subset_ball (by norm_num))
    have hpt_z (z : E) (hz : z ∈ B1') :
        ENNReal.ofReal (2 * Real.pi * Real.log 2) * ENNReal.ofReal (Real.exp (-α * h z)) ≤
          ∫⁻ ζ in D, K (ζ, z) := by
      have hz0 : z ≠ 0 := hz.2
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have hz_lt1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz.1
      let Az : Set ℂ := {ζ : ℂ | ‖z‖ / 2 < ‖ζ‖ ∧ ‖ζ‖ < ‖z‖}
      have hAz_sub : Az ⊆ D := fun ζ hζ ↦
        ⟨mem_ball_zero_iff.2 (lt_trans hζ.2 hz_lt1),
          fun h0 ↦ by
            have h0' : ζ = 0 := mem_singleton_iff.1 h0
            subst h0'
            have hlt : ‖z‖ / 2 < ‖(0 : ℂ)‖ := hζ.1
            rw [norm_zero] at hlt
            linarith [half_pos hz_pos]⟩
      have hAz_meas : MeasurableSet Az :=
        (isOpen_lt continuous_const continuous_norm).measurableSet.inter
          (isOpen_lt continuous_norm continuous_const).measurableSet
      calc ENNReal.ofReal (2 * Real.pi * Real.log 2) * ENNReal.ofReal (Real.exp (-α * h z))
          = (∫⁻ ζ in Az, ENNReal.ofReal (‖ζ‖ ^ 2)⁻¹) * ENNReal.ofReal (Real.exp (-α * h z)) := by
            rw [lintegral_annulus_inv_norm_sq hz_pos]
        _ = ∫⁻ ζ in Az, ENNReal.ofReal (‖ζ‖ ^ 2)⁻¹ * ENNReal.ofReal (Real.exp (-α * h z)) := by
            rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        _ = ∫⁻ ζ in Az, K (ζ, z) := by
            refine setLIntegral_congr_fun hAz_meas fun ζ hζ ↦ ?_
            have h1 : ‖ζ‖ ≤ ‖z‖ := hζ.2.le
            have h2 : ‖z‖ < 2 * ‖ζ‖ := by linarith [hζ.1]
            simp only [K, h1, h2, and_self, ↓reduceIte]
        _ ≤ ∫⁻ ζ in D, K (ζ, z) := lintegral_mono_set hAz_sub
    have hnull0 : μ ({(0 : E)} : Set E) = 0 := by
      have : Nontrivial E := by
        have hpos : 0 < Module.finrank ℂ E := by omega
        exact Module.nontrivial_of_finrank_pos hpos
      exact measure_singleton 0
    have hball_ae : (Metric.ball (0 : E) 1 : Set E) =ᵐ[μ] B1' := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun x hx ↦ ?_) hnull0,
        measure_mono_null (fun x hx ↦ False.elim (hx.2 hx.1.1)) (measure_empty)⟩
      exact by_contra fun h0 ↦ hx.2 ⟨hx.1, h0⟩
    have hball_eq : ∫⁻ z in Metric.ball (0 : E) 1, ENNReal.ofReal (Real.exp (-α * h z)) ∂μ =
        ∫⁻ z in B1', ENNReal.ofReal (Real.exp (-α * h z)) ∂μ :=
      setLIntegral_congr hball_ae
    rw [hball_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (lintegral_mono_ae (ae_restrict_of_forall_mem hB1'_meas hpt_z)).trans
      (lintegral_mono_set hB1'_sub)
  have hcomb : ENNReal.ofReal (2 * Real.pi * Real.log 2) *
      ∫⁻ z in Metric.ball (0 : E) 1, ENNReal.ofReal (Real.exp (-α * h z)) ∂μ ≤
      μ (Metric.ball (0 : E) 2) * ENNReal.ofReal C₁ :=
    hJ_lower.trans hJ_upper
  have hexp_int : IntegrableOn (fun z : E ↦ Real.exp (-α * h z)) (Metric.ball (0 : E) 1) μ :=
    ((Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (hh.continuousOn.mono
        ((closedBall_subset_closedBall (by norm_num)).trans hsub)))).integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hlog2 : 0 < 2 * Real.pi * Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hvol2_eq : μ (Metric.ball (0 : E) 2) = ENNReal.ofReal (μ.real (Metric.ball (0 : E) 2)) := by
    rw [Measure.real_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  rw [← ofReal_integral_eq_lintegral_ofReal hexp_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    hvol2_eq, ← ENNReal.ofReal_mul hlog2.le, ← ENNReal.ofReal_mul measureReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcomb
  calc ∫ z in Metric.ball (0 : E) 1, Real.exp (-α * h z) ∂μ
      = (2 * Real.pi * Real.log 2)⁻¹ *
          (2 * Real.pi * Real.log 2 * ∫ z in Metric.ball (0 : E) 1, Real.exp (-α * h z) ∂μ) := by
        field_simp [hlog2.ne']
    _ ≤ (2 * Real.pi * Real.log 2)⁻¹ * (μ.real (Metric.ball (0 : E) 2) * C₁) :=
        mul_le_mul_of_nonneg_left hcomb (inv_nonneg.2 hlog2.le)
    _ = (2 * Real.pi * Real.log 2)⁻¹ * μ.real (Metric.ball (0 : E) 2) * C₁ := by ring

end ComplexEuclideanBall

end BandoMabuchi
end TauCeti

end
