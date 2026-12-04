/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.SpectralMeasure.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.Analysis.Fourier.SphereFourier.SincKernel
import PaperLib.MeasureTheory.Geometric.StiefelConcentration
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Distributions.Beta
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Bilinear Spherical Radon Kernel for Equilateral Triangles in $\mathbb{R}^4$

This module constructs the $O(4)$-invariant equilateral-triangle configuration probability measure
on $\mathbb{R}^4 \times \mathbb{R}^4$ and establishes its $S_3$ frequency permutation symmetry,
three-dimensional spherical-sinc slice representation, $L^2$ Plancherel decay, and $C^1$
non-stationary decay.

## Main definitions

* `PaperLib.MeasureTheory.equilConfigMeasure`: $O(4)$-averaged probability measure supported on
  equilateral pairs $(u, v) \in \mathbb{R}^4 \times \mathbb{R}^4$ with
  $\|u\| = \|v\| = \|u - v\| \in [1/8, 1/4]$.
* `PaperLib.MeasureTheory.equilFourierKernel`: two-frequency Fourier transform of
  `equilConfigMeasure`.

## Main results

* `PaperLib.MeasureTheory.equilConfigMeasure_compl_locus_eq_zero`: full concentration of
  `equilConfigMeasure` on equilateral triangles of side length in $[1/8, 1/4]$.
* `PaperLib.MeasureTheory.equilFourierKernel_neg`,
  `PaperLib.MeasureTheory.equilFourierKernel_swap`,
  `PaperLib.MeasureTheory.equilFourierKernel_third`: parity and $S_3$ permutation symmetries of
  `equilFourierKernel`.
* `PaperLib.MeasureTheory.exists_integral_norm_equilFourierKernel_sq_le`: $L^2$ Plancherel bound
  $O(\|\xi_1\|^{-2})$ in the second frequency variable.
* `PaperLib.MeasureTheory.exists_one_add_mul_norm_equilFourierKernel_le`: $C^1$ decay bound
  $(1 + \|\frac{1}{2}\xi_1 + \xi_2\|) \|K(\xi_1, \xi_2)\| \le C_2 (1 + \|\xi_1\|^2)$.

## References

* A. Iosevich and B. Liu, *Equilateral triangles in subsets of $\mathbb{R}^d$ of large Hausdorff
  dimension*, Israel Journal of Mathematics **231** (2019), 123–142.
* P. Mattila, *Fourier Analysis and Hausdorff Dimension*, Cambridge University Press, 2015.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal ContDiff FourierTransform InnerProductSpace RealInnerProductSpace
  Topology Matrix

namespace PaperLib.MeasureTheory

/-! ### 1. $O(4)$ equilateral configuration measure and $S_3$ Fourier symmetry -/

private def equilU0 : EuclideanSpace ℝ (Fin 4) :=
  (1 / 2 : ℝ) • EuclideanSpace.single 0 1 +
    (Real.sqrt 3 / 2) • EuclideanSpace.single 1 1

private def equilV0 : EuclideanSpace ℝ (Fin 4) :=
  EuclideanSpace.single 0 1

private lemma norm_equilV0 : ‖equilV0‖ = 1 := by simp [equilV0]

private lemma norm_equilU0 : ‖equilU0‖ = 1 := by
  have horth : ⟪(1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ),
      (Real.sqrt 3 / 2) • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)⟫_ℝ = 0 := by
    simp [inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_right]
  have hsq : ‖equilU0‖ ^ 2 = 1 := by
    rw [equilU0, norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, norm_smul]
    simp only [PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one, sq_abs]
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [norm_nonneg equilU0]

private lemma norm_equilU0_sub_equilV0 : ‖equilU0 - equilV0‖ = 1 := by
  have hsub : equilU0 - equilV0 =
      (-(1 / 2 : ℝ)) • EuclideanSpace.single 0 1 +
        (Real.sqrt 3 / 2) • EuclideanSpace.single 1 1 := by
    ext i; simp only [equilU0, equilV0, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]; ring
  have horth : ⟪(-(1 / 2 : ℝ)) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ),
      (Real.sqrt 3 / 2) • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)⟫_ℝ = 0 := by
    simp [inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_right]
  have hsq : ‖equilU0 - equilV0‖ ^ 2 = 1 := by
    rw [hsub, norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, norm_smul]
    simp only [PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one, sq_abs]
    rw [neg_sq, div_pow, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [norm_nonneg (equilU0 - equilV0)]

private def radialBumpRaw : ContDiffBump (3 / 16 : ℝ) where
  rIn := 1 / 32
  rOut := 1 / 16
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private lemma radialBumpRaw_int_pos : 0 < ∫ t : ℝ, radialBumpRaw t := by
  have hint : Integrable (fun t : ℝ ↦ radialBumpRaw t) volume :=
    radialBumpRaw.continuous.integrable_of_hasCompactSupport radialBumpRaw.hasCompactSupport
  have hlo : ∫ _t in Metric.closedBall (3 / 16 : ℝ) (1 / 32), (1 : ℝ) ≤
      ∫ t in Metric.closedBall (3 / 16 : ℝ) (1 / 32), radialBumpRaw t := by
    refine setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
      hint.integrableOn Metric.isClosed_closedBall.measurableSet fun t ht ↦ ?_
    exact (radialBumpRaw.one_of_mem_closedBall ht).ge
  have hle : ∫ t in Metric.closedBall (3 / 16 : ℝ) (1 / 32), radialBumpRaw t ≤
      ∫ t : ℝ, radialBumpRaw t :=
    setIntegral_le_integral hint (Eventually.of_forall fun t ↦ radialBumpRaw.nonneg' t)
  rw [setIntegral_const, smul_eq_mul, mul_one] at hlo
  have hvol : volume.real (Metric.closedBall (3 / 16 : ℝ) (1 / 32)) = 1 / 16 := by
    rw [Real.closedBall_eq_Icc, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  linarith

private def radialScaleWeight (t : ℝ) : ℝ :=
  (∫ s : ℝ, radialBumpRaw s)⁻¹ * radialBumpRaw t

private lemma radialScaleWeight_nonneg (t : ℝ) : 0 ≤ radialScaleWeight t :=
  mul_nonneg (inv_nonneg.mpr radialBumpRaw_int_pos.le) (radialBumpRaw.nonneg' t)

private lemma radialScaleWeight_eq_zero_of_notMem {t : ℝ} (ht : t ∉ Ioo (1 / 8 : ℝ) (1 / 4)) :
    radialScaleWeight t = 0 := by
  have hball : Metric.ball (3 / 16 : ℝ) radialBumpRaw.rOut = Ioo (1 / 8 : ℝ) (1 / 4) := by
    rw [Real.ball_eq_Ioo]; dsimp [radialBumpRaw]; norm_num
  have hsupp : radialBumpRaw t = 0 := by
    by_contra hne
    have hmem : t ∈ Function.support radialBumpRaw := hne
    rw [radialBumpRaw.support_eq, hball] at hmem
    exact ht hmem
  simp [radialScaleWeight, hsupp]

private lemma contDiff_radialScaleWeight : ContDiff ℝ ∞ radialScaleWeight :=
  contDiff_const.mul radialBumpRaw.contDiff

private lemma integral_radialScaleWeight : ∫ t : ℝ, radialScaleWeight t = 1 := by
  unfold radialScaleWeight
  rw [integral_const_mul, inv_mul_cancel₀ radialBumpRaw_int_pos.ne']

private def radialScaleMeasure : Measure ℝ :=
  volume.withDensity fun t ↦ ENNReal.ofReal (radialScaleWeight t)

private instance instIsProbabilityMeasureRadialScaleMeasure :
    IsProbabilityMeasure radialScaleMeasure where
  measure_univ := by
    rw [radialScaleMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint : Integrable radialScaleWeight volume :=
      (radialBumpRaw.continuous.integrable_of_hasCompactSupport
        radialBumpRaw.hasCompactSupport).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall radialScaleWeight_nonneg), integral_radialScaleWeight,
      ENNReal.ofReal_one]

private def equilConfigMap (p : ℝ × Matrix.orthogonalGroup (Fin 4) ℝ) :
    EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
  (p.1 • orthToLinearIsometryEquiv p.2 equilU0,
   p.1 • orthToLinearIsometryEquiv p.2 equilV0)

private lemma continuous_equilConfigMap : Continuous equilConfigMap := by
  refine Continuous.prodMk ?_ ?_
  · exact continuous_fst.smul
      (((continuous_orthToLinearIsometryEquiv 4).comp continuous_snd).clm_apply continuous_const)
  · exact continuous_fst.smul
      (((continuous_orthToLinearIsometryEquiv 4).comp continuous_snd).clm_apply continuous_const)

/-- $O(4)$-averaged equilateral-triangle configuration probability measure on
$\mathbb{R}^4 \times \mathbb{R}^4$. -/
def equilConfigMeasure :
    Measure (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :=
  (radialScaleMeasure.prod (orthogonalHaarProbMeasure 4)).map equilConfigMap

/-- `equilConfigMeasure` is a Borel probability measure. -/
instance instIsProbabilityMeasureEquilConfigMeasure :
    IsProbabilityMeasure equilConfigMeasure where
  measure_univ := by
    rw [equilConfigMeasure, Measure.map_apply continuous_equilConfigMap.measurable
      MeasurableSet.univ, preimage_univ, measure_univ]

private lemma equilConfigMap_norms {t : ℝ} (ht : t ∈ Icc (1 / 8 : ℝ) (1 / 4))
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ) :
    ‖(equilConfigMap (t, Q)).2‖ ∈ Icc (1 / 8 : ℝ) (1 / 4) ∧
      ‖(equilConfigMap (t, Q)).1‖ = t ∧
      ‖(equilConfigMap (t, Q)).2‖ = t ∧
      ‖(equilConfigMap (t, Q)).1 - (equilConfigMap (t, Q)).2‖ = t := by
  have ht_nn : 0 ≤ t := by linarith [ht.1]
  have hu : ‖t • orthToLinearIsometryEquiv Q equilU0‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg ht_nn, LinearIsometryEquiv.norm_map, norm_equilU0, mul_one]
  have hv : ‖t • orthToLinearIsometryEquiv Q equilV0‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg ht_nn, LinearIsometryEquiv.norm_map, norm_equilV0, mul_one]
  have huv : ‖t • orthToLinearIsometryEquiv Q equilU0 -
      t • orthToLinearIsometryEquiv Q equilV0‖ = t := by
    rw [← smul_sub, ← map_sub, norm_smul, Real.norm_of_nonneg ht_nn,
      LinearIsometryEquiv.norm_map, norm_equilU0_sub_equilV0, mul_one]
  exact ⟨by dsimp [equilConfigMap]; rwa [hv], hu, hv, huv⟩

/-- `equilConfigMeasure` assigns zero mass to the complement of the equilateral locus
$\{(u, v) \mid \|v\| \in [1/8, 1/4] \wedge \|u\| = \|v\| \wedge \|u - v\| = \|v\|\}$. -/
theorem equilConfigMeasure_compl_locus_eq_zero :
    equilConfigMeasure
      {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) |
        ‖p.2‖ < 1 / 8 ∨ 1 / 4 < ‖p.2‖ ∨ ‖p.1‖ ≠ ‖p.2‖ ∨
          ‖p.1 - p.2‖ ≠ ‖p.2‖} = 0 := by
  let S : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :=
    {p | ‖p.2‖ ∈ Icc (1 / 8 : ℝ) (1 / 4) ∧ ‖p.1‖ = ‖p.2‖ ∧ ‖p.1 - p.2‖ = ‖p.2‖}
  have hS_closed : IsClosed S := by
    refine (isClosed_Icc.preimage (continuous_norm.comp continuous_snd)).inter
      ((isClosed_eq (continuous_norm.comp continuous_fst)
        (continuous_norm.comp continuous_snd)).inter
        (isClosed_eq (continuous_norm.comp (continuous_fst.sub continuous_snd))
          (continuous_norm.comp continuous_snd)))
  have hsub : {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) |
      ‖p.2‖ < 1 / 8 ∨ 1 / 4 < ‖p.2‖ ∨ ‖p.1‖ ≠ ‖p.2‖ ∨
        ‖p.1 - p.2‖ ≠ ‖p.2‖} ⊆ Sᶜ := by
    intro p hp hs
    rcases hs with ⟨⟨h1, h2⟩, h3, h4⟩
    rcases hp with h | h | h | h
    · linarith
    · linarith
    · exact h h3
    · exact h h4
  refine measure_mono_null hsub ?_
  rw [equilConfigMeasure, Measure.map_apply continuous_equilConfigMap.measurable
    hS_closed.measurableSet.compl]
  have hpre : equilConfigMap ⁻¹' Sᶜ ⊆ (Icc (1 / 8 : ℝ) (1 / 4))ᶜ ×ˢ Set.univ := by
    rintro ⟨t, Q⟩ hnot
    refine ⟨fun ht ↦ hnot ?_, trivial⟩
    obtain ⟨hb, hu, hv, huv⟩ := equilConfigMap_norms ht Q
    exact ⟨hb, hu.trans hv.symm, huv.trans hv.symm⟩
  refine measure_mono_null hpre ?_
  have hrad0 : radialScaleMeasure (Icc (1 / 8 : ℝ) (1 / 4))ᶜ = 0 := by
    rw [radialScaleMeasure, withDensity_apply _ isClosed_Icc.measurableSet.compl]
    refine (setLIntegral_eq_zero_iff isClosed_Icc.measurableSet.compl
      (ENNReal.measurable_ofReal.comp contDiff_radialScaleWeight.continuous.measurable)).mpr ?_
    refine Eventually.of_forall fun t ht ↦ ?_
    have hnot : t ∉ Ioo (1 / 8 : ℝ) (1 / 4) := fun hioo ↦ ht ⟨hioo.1.le, hioo.2.le⟩
    simp [radialScaleWeight_eq_zero_of_notMem hnot]
  rw [Measure.prod_prod, hrad0, zero_mul]

/-- Two-frequency Fourier transform
$K(\xi_1, \xi_2) = \int e^{-2\pi i(\langle \xi_1, u\rangle + \langle \xi_2, v\rangle)}\,d\nu(u,v)$
of `equilConfigMeasure`. -/
@[expose] def equilFourierKernel (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  ∫ p, expChar ξ₁ p.1 * expChar ξ₂ p.2 ∂equilConfigMeasure

/-- Continuity of `equilFourierKernel` on $\mathbb{R}^4 \times \mathbb{R}^4$. -/
theorem continuous_equilFourierKernel :
    Continuous (fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      equilFourierKernel q.1 q.2) := by
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
    (fun q ↦ (by fun_prop))
    (fun q ↦ Eventually.of_forall fun p ↦ by simp)
    (integrable_const 1)
    (Eventually.of_forall fun p ↦ ?_)
  have h1 : Continuous fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      expChar q.1 p.1 := by
    simp_rw [expChar_comm _ p.1]
    exact (continuous_expChar p.1).comp continuous_fst
  have h2 : Continuous fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      expChar q.2 p.2 := by
    simp_rw [expChar_comm _ p.2]
    exact (continuous_expChar p.2).comp continuous_snd
  exact h1.mul h2

/-- Uniform $L^\infty$ bound `‖equilFourierKernel ξ₁ ξ₂‖ ≤ 1`. -/
theorem norm_equilFourierKernel_le_one (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin 4)) :
    ‖equilFourierKernel ξ₁ ξ₂‖ ≤ 1 := by
  rw [equilFourierKernel]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp

private lemma orthToLinearIsometryEquiv_mul_apply {m : ℕ}
    (Q R : Matrix.orthogonalGroup (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    orthToLinearIsometryEquiv (Q * R) v =
      orthToLinearIsometryEquiv Q (orthToLinearIsometryEquiv R v) := by
  simp [orthToLinearIsometryEquiv_apply, Matrix.mulVec_mulVec]

private theorem equilFourierKernel_eq_integral (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin 4)) :
    equilFourierKernel ξ₁ ξ₂ =
      ∫ t : ℝ, radialScaleWeight t •
        ∫ Q : Matrix.orthogonalGroup (Fin 4) ℝ,
          expChar ξ₁ (t • orthToLinearIsometryEquiv Q equilU0) *
            expChar ξ₂ (t • orthToLinearIsometryEquiv Q equilV0)
          ∂orthogonalHaarProbMeasure 4 := by
  let g : ℝ × Matrix.orthogonalGroup (Fin 4) ℝ → ℂ := fun p ↦
    expChar ξ₁ (equilConfigMap p).1 * expChar ξ₂ (equilConfigMap p).2
  have hg_cont : Continuous g :=
    ((continuous_expChar ξ₁).comp (continuous_fst.comp continuous_equilConfigMap)).mul
      ((continuous_expChar ξ₂).comp (continuous_snd.comp continuous_equilConfigMap))
  have hg_int : Integrable g (radialScaleMeasure.prod (orthogonalHaarProbMeasure 4)) :=
    (integrable_const (1 : ℝ)).mono' hg_cont.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by simp [g])
  rw [equilFourierKernel, equilConfigMeasure,
    integral_map continuous_equilConfigMap.measurable.aemeasurable
      (f := fun p ↦ expChar ξ₁ p.1 * expChar ξ₂ p.2) (by fun_prop),
    integral_prod g hg_int, radialScaleMeasure]
  have hw_meas : Measurable fun t : ℝ ↦ ENNReal.ofReal (radialScaleWeight t) :=
    ENNReal.measurable_ofReal.comp contDiff_radialScaleWeight.continuous.measurable
  have hw_lt : ∀ᵐ t : ℝ ∂volume, ENNReal.ofReal (radialScaleWeight t) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hw_meas hw_lt]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (radialScaleWeight_nonneg t)]
  rfl

private lemma continuous_orthCharPair (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    Continuous fun Q : Matrix.orthogonalGroup (Fin 4) ℝ ↦
      expChar ξ₁ (t • orthToLinearIsometryEquiv Q equilU0) *
        expChar ξ₂ (t • orthToLinearIsometryEquiv Q equilV0) := by
  have hc1 : Continuous fun Q : Matrix.orthogonalGroup (Fin 4) ℝ ↦
      t • orthToLinearIsometryEquiv Q equilU0 :=
    ((continuous_orthToLinearIsometryEquiv 4).clm_apply continuous_const).const_smul t
  have hc2 : Continuous fun Q : Matrix.orthogonalGroup (Fin 4) ℝ ↦
      t • orthToLinearIsometryEquiv Q equilV0 :=
    ((continuous_orthToLinearIsometryEquiv 4).clm_apply continuous_const).const_smul t
  exact ((continuous_expChar ξ₁).comp hc1).mul ((continuous_expChar ξ₂).comp hc2)

private def orthNeg4 : Matrix.orthogonalGroup (Fin 4) ℝ :=
  ⟨-1, by simp [Matrix.mem_orthogonalGroup_iff']⟩

/-- Antipodal parity `equilFourierKernel (-ξ₁) (-ξ₂) = equilFourierKernel ξ₁ ξ₂`. -/
theorem equilFourierKernel_neg (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin 4)) :
    equilFourierKernel (-ξ₁) (-ξ₂) = equilFourierKernel ξ₁ ξ₂ := by
  rw [equilFourierKernel_eq_integral, equilFourierKernel_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  congr 1
  let μO := orthogonalHaarProbMeasure 4
  let h : Matrix.orthogonalGroup (Fin 4) ℝ → ℂ := fun Q ↦
    expChar ξ₁ (t • orthToLinearIsometryEquiv Q equilU0) *
      expChar ξ₂ (t • orthToLinearIsometryEquiv Q equilV0)
  have hh_cont : Continuous h := continuous_orthCharPair ξ₁ ξ₂ t
  have hchg : ∫ Q, h Q ∂μO = ∫ Q, h (Q * orthNeg4) ∂μO := by
    rw [← integral_map (measurable_mul_const orthNeg4).aemeasurable hh_cont.aestronglyMeasurable,
      map_mul_right_eq_self μO orthNeg4]
  symm
  refine hchg.trans (integral_congr_ae (Eventually.of_forall fun Q ↦ ?_))
  have hmul : ∀ v : EuclideanSpace ℝ (Fin 4),
      orthToLinearIsometryEquiv (Q * orthNeg4) v = -orthToLinearIsometryEquiv Q v := fun v ↦ by
    ext i
    simp [orthNeg4, orthToLinearIsometryEquiv_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]
  simp only [h, hmul, smul_neg, expChar_def, inner_neg_left, inner_neg_right]

private def swapMat4 : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1 / 2, Real.sqrt 3 / 2, 0, 0],
    ![Real.sqrt 3 / 2, -(1 / 2), 0, 0],
    ![0, 0, 1, 0],
    ![0, 0, 0, 1]]

private def orthSwap4 : Matrix.orthogonalGroup (Fin 4) ℝ :=
  ⟨swapMat4, by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    dsimp [Matrix.transpose, swapMat4]
    fin_cases i <;> fin_cases j <;> simp <;>
      ring_nf <;> norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]⟩

private lemma orthSwap4_equilU0 :
    orthToLinearIsometryEquiv orthSwap4 equilU0 = equilV0 := by
  ext i
  rw [orthToLinearIsometryEquiv_apply]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  fin_cases i <;>
    simp [orthSwap4, swapMat4, equilU0, equilV0] <;>
    ring_nf; norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private lemma orthSwap4_equilV0 :
    orthToLinearIsometryEquiv orthSwap4 equilV0 = equilU0 := by
  ext i
  rw [orthToLinearIsometryEquiv_apply]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  fin_cases i <;>
    simp [orthSwap4, swapMat4, equilU0, equilV0]

/-- Swap symmetry `equilFourierKernel ξ₁ ξ₂ = equilFourierKernel ξ₂ ξ₁`. -/
theorem equilFourierKernel_swap (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin 4)) :
    equilFourierKernel ξ₁ ξ₂ = equilFourierKernel ξ₂ ξ₁ := by
  rw [equilFourierKernel_eq_integral, equilFourierKernel_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  congr 1
  let μO := orthogonalHaarProbMeasure 4
  let h : Matrix.orthogonalGroup (Fin 4) ℝ → ℂ := fun Q ↦
    expChar ξ₁ (t • orthToLinearIsometryEquiv Q equilU0) *
      expChar ξ₂ (t • orthToLinearIsometryEquiv Q equilV0)
  have hh_cont : Continuous h := continuous_orthCharPair ξ₁ ξ₂ t
  have hchg : ∫ Q, h Q ∂μO = ∫ Q, h (Q * orthSwap4) ∂μO := by
    rw [← integral_map (measurable_mul_const orthSwap4).aemeasurable hh_cont.aestronglyMeasurable,
      map_mul_right_eq_self μO orthSwap4]
  refine hchg.trans (integral_congr_ae (Eventually.of_forall fun Q ↦ ?_))
  dsimp [h]
  rw [orthToLinearIsometryEquiv_mul_apply, orthToLinearIsometryEquiv_mul_apply,
    orthSwap4_equilU0, orthSwap4_equilV0, mul_comm]

private def flipMat4 : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1, 0, 0, 0],
    ![0, -1, 0, 0],
    ![0, 0, 1, 0],
    ![0, 0, 0, 1]]

private def orthFlip4 : Matrix.orthogonalGroup (Fin 4) ℝ :=
  ⟨flipMat4, by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    dsimp [Matrix.transpose, flipMat4]
    fin_cases i <;> fin_cases j <;> simp⟩

private lemma orthFlip4_equilV0 :
    orthToLinearIsometryEquiv orthFlip4 equilV0 = equilV0 := by
  ext i
  rw [orthToLinearIsometryEquiv_apply]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  fin_cases i <;>
    simp [orthFlip4, flipMat4, equilV0]

private lemma orthFlip4_equilU0 :
    orthToLinearIsometryEquiv orthFlip4 equilU0 = equilV0 - equilU0 := by
  ext i
  rw [orthToLinearIsometryEquiv_apply]
  simp only [PiLp.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  fin_cases i <;>
    simp [orthFlip4, flipMat4, equilU0, equilV0]; ring

/-- Third-vertex symmetry `equilFourierKernel ξ₁ (-ξ₁ - ξ₂) = equilFourierKernel ξ₁ ξ₂`. -/
theorem equilFourierKernel_third (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin 4)) :
    equilFourierKernel ξ₁ (-ξ₁ - ξ₂) = equilFourierKernel ξ₁ ξ₂ := by
  rw [← equilFourierKernel_neg ξ₁ ξ₂, equilFourierKernel_eq_integral,
    equilFourierKernel_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  congr 1
  let μO := orthogonalHaarProbMeasure 4
  let h : Matrix.orthogonalGroup (Fin 4) ℝ → ℂ := fun Q ↦
    expChar ξ₁ (t • orthToLinearIsometryEquiv Q equilU0) *
      expChar (-ξ₁ - ξ₂) (t • orthToLinearIsometryEquiv Q equilV0)
  have hh_cont : Continuous h := continuous_orthCharPair ξ₁ (-ξ₁ - ξ₂) t
  have hchg : ∫ Q, h Q ∂μO = ∫ Q, h (Q * orthFlip4) ∂μO := by
    rw [← integral_map (measurable_mul_const orthFlip4).aemeasurable hh_cont.aestronglyMeasurable,
      map_mul_right_eq_self μO orthFlip4]
  refine hchg.trans (integral_congr_ae (Eventually.of_forall fun Q ↦ ?_))
  dsimp [h]
  rw [orthToLinearIsometryEquiv_mul_apply, orthToLinearIsometryEquiv_mul_apply,
    orthFlip4_equilU0, orthFlip4_equilV0, map_sub, smul_sub]
  simp only [expChar_def, inner_sub_right, inner_sub_left, inner_neg_left,
    Complex.ofReal_sub, Complex.ofReal_neg, mul_sub, ← Complex.exp_add]
  congr 1
  ring

/-! ### 2. Spherical-sinc slice representation, $L^2$ Plancherel decay, and $C^1$ decay -/

private lemma integral_orthFirstCol_eq_uniformSphereMeasure {m : ℕ} (hm : 0 < m)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 → E} (hf : Continuous f) :
    ∫ Q : Matrix.orthogonalGroup (Fin m) ℝ,
      f ⟨orthToLinearIsometryEquiv Q (EuclideanSpace.single ⟨0, hm⟩ 1), by
          rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]; simp⟩
      ∂orthogonalHaarProbMeasure m =
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1, f u
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m)) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) := inferInstance
  let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 :=
    ⟨EuclideanSpace.single ⟨0, hm⟩ 1, by simp⟩
  let μO := orthogonalHaarProbMeasure m
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))
  have : IsProbabilityMeasure μO := by dsimp [μO]; infer_instance
  have : IsProbabilityMeasure σ := by dsimp [σ]; infer_instance
  let act : Matrix.orthogonalGroup (Fin m) ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := fun p ↦
    ⟨orthToLinearIsometryEquiv p.1 p.2.1, by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]⟩
  have hact_cont : Continuous act :=
    Continuous.subtype_mk
      (((continuous_orthToLinearIsometryEquiv m).comp continuous_fst).clm_apply
        (continuous_subtype_val.comp continuous_snd)) _
  let G := f ∘ act
  have hG_cont : Continuous G := hf.comp hact_cont
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hG_cont.continuousOn
  have hG_int : Integrable G (μO.prod σ) :=
    Integrable.of_bound hG_cont.aestronglyMeasurable B
      (Eventually.of_forall fun p ↦ hB p (mem_univ p))
  have hfixed_Q : ∀ Q : Matrix.orthogonalGroup (Fin m) ℝ,
      ∫ u, G (Q, u) ∂σ = ∫ w, f w ∂σ := fun Q ↦ by
    let gQ : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 :=
      Subtype.map (orthToLinearIsometryEquiv Q) (fun x hx ↦ by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
        exact mem_sphere_zero_iff_norm.mp hx)
    have hgQ_cont : Continuous gQ :=
      (orthToLinearIsometryEquiv Q).continuous.subtype_map _
    have hmap : σ.map gQ = σ := (orthToLinearIsometryEquiv Q).map_uniformSphereMeasure
    calc ∫ u, G (Q, u) ∂σ
        = ∫ u, f (gQ u) ∂σ := rfl
      _ = ∫ w, f w ∂(σ.map gQ) :=
          (integral_map hgQ_cont.measurable.aemeasurable hf.aestronglyMeasurable).symm
      _ = ∫ w, f w ∂σ := by rw [hmap]
  have hfixed_u : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      ∫ Q, G (Q, e₀) ∂μO = ∫ Q, G (Q, u) ∂μO := fun u ↦ by
    have hnorm : ‖(e₀ : EuclideanSpace ℝ (Fin m))‖ = ‖(u : EuclideanSpace ℝ (Fin m))‖ := by
      rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]
    let L : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
      Submodule.reflection (ℝ ∙ ((e₀ : EuclideanSpace ℝ (Fin m)) - u.1))ᗮ
    have hL : L e₀.1 = u.1 := Submodule.reflection_sub hnorm
    obtain ⟨R, hR⟩ := orthToLinearIsometryEquiv_surjective m L
    have hRe₀ : orthToLinearIsometryEquiv R e₀.1 = u.1 := by rw [hR, hL]
    have hQ_cont : Continuous fun Q : Matrix.orthogonalGroup (Fin m) ℝ ↦ G (Q, e₀) :=
      hG_cont.comp (continuous_id.prodMk continuous_const)
    calc ∫ Q, G (Q, e₀) ∂μO
        = ∫ Q, G (Q * R, e₀) ∂μO := by
          rw [← integral_map (measurable_mul_const R).aemeasurable hQ_cont.aestronglyMeasurable,
            map_mul_right_eq_self μO R]
      _ = ∫ Q, G (Q, u) ∂μO := by
          refine integral_congr_ae (Eventually.of_forall fun Q ↦ ?_)
          dsimp [G, act]
          congr 1
          apply Subtype.ext
          dsimp only
          rw [orthToLinearIsometryEquiv_mul_apply, hRe₀]
  calc ∫ Q, G (Q, e₀) ∂μO
      = ∫ _u, (∫ Q, G (Q, e₀) ∂μO) ∂σ := by simp
    _ = ∫ u, (∫ Q, G (Q, u) ∂μO) ∂σ :=
        integral_congr_ae (Eventually.of_forall hfixed_u)
    _ = ∫ p, G p ∂(μO.prod σ) := (integral_prod_symm G hG_int).symm
    _ = ∫ Q, (∫ u, G (Q, u) ∂σ) ∂μO := integral_prod G hG_int
    _ = ∫ _Q, (∫ w, f w ∂σ) ∂μO :=
        integral_congr_ae (Eventually.of_forall hfixed_Q)
    _ = ∫ w, f w ∂σ := by simp

private def embedPerp3 (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (Fin.cons 0 w.ofLp)

private def projPerp3 (z : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun r : Fin 3 ↦ z r.succ)

private lemma inner_embedPerp3 (z : EuclideanSpace ℝ (Fin 4)) (w : EuclideanSpace ℝ (Fin 3)) :
    ⟪z, embedPerp3 w⟫_ℝ = ⟪projPerp3 z, w⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succ]
  simp [embedPerp3, projPerp3]

private lemma norm_projPerp3_sq (z : EuclideanSpace ℝ (Fin 4)) :
    ‖projPerp3 z‖ ^ 2 = ‖z‖ ^ 2 - (z 0) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_four]
  dsimp [projPerp3]
  ring

private lemma inner_equilV0_right (z : EuclideanSpace ℝ (Fin 4)) :
    ⟪z, equilV0⟫_ℝ = z 0 := by
  simp [equilV0, EuclideanSpace.inner_single_right]

private lemma blockDiag3_equilV0 (S : Matrix.orthogonalGroup (Fin 3) ℝ) :
    orthToLinearIsometryEquiv (Matrix.blockDiagOrthogonal (by decide : 1 ≤ 4) S) equilV0 =
      equilV0 := by
  ext i
  rw [orthToLinearIsometryEquiv_apply]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  fin_cases i <;>
    simp [equilV0, Matrix.blockDiagOrthogonal_def]

private lemma blockDiag3_equilU0 (S : Matrix.orthogonalGroup (Fin 3) ℝ) :
    orthToLinearIsometryEquiv (Matrix.blockDiagOrthogonal (by decide : 1 ≤ 4) S) equilU0 =
      (1 / 2 : ℝ) • equilV0 +
        (Real.sqrt 3 / 2) •
          embedPerp3 (orthToLinearIsometryEquiv S (EuclideanSpace.single 0 1)) := by
  ext i
  rw [orthToLinearIsometryEquiv_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [equilU0, equilV0, embedPerp3, orthToLinearIsometryEquiv_apply,
      Matrix.blockDiagOrthogonal_def]
  · simp only [equilU0, equilV0, embedPerp3, orthToLinearIsometryEquiv_apply,
      Matrix.blockDiagOrthogonal_def, Fin.cons_succ]
    fin_cases j <;> simp <;> ring

private def sphere4Area : ℝ :=
  ((volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere Set.univ).toReal

private lemma sphere4Area_pos : 0 < sphere4Area := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 4)) := inferInstance
  exact ENNReal.toReal_pos
    (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)) (measure_ne_top _ _)

private def equilRadFactor (v : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  sphere4Area⁻¹ * (radialScaleWeight ‖v‖ / ‖v‖ ^ 3)

private def equilPhaseArg (ξ₁ v : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (3 / 4 : ℝ) * (‖ξ₁‖ ^ 2 * ‖v‖ ^ 2 - ⟪ξ₁, v⟫_ℝ ^ 2)

private lemma equilPhaseArg_nonneg (ξ₁ v : EuclideanSpace ℝ (Fin 4)) :
    0 ≤ equilPhaseArg ξ₁ v := by
  unfold equilPhaseArg
  have hcs : |⟪ξ₁, v⟫_ℝ| ≤ ‖ξ₁‖ * ‖v‖ := abs_real_inner_le_norm ξ₁ v
  have hsq : ⟪ξ₁, v⟫_ℝ ^ 2 ≤ ‖ξ₁‖ ^ 2 * ‖v‖ ^ 2 := by
    have h1 := sq_le_sq.mpr (hcs.trans_eq (abs_of_nonneg (by positivity)).symm)
    simpa [mul_pow] using h1
  linarith

private def equilSliceDensity (ξ₁ v : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  equilRadFactor v * sinc3Sq (equilPhaseArg ξ₁ v)

private lemma equilRadFactor_eq_zero_of_norm_notMem {v : EuclideanSpace ℝ (Fin 4)}
    (hv : ‖v‖ ∉ Ioo (1 / 8 : ℝ) (1 / 4)) : equilRadFactor v = 0 := by
  simp [equilRadFactor, radialScaleWeight_eq_zero_of_notMem hv]

private lemma contDiff_equilRadFactor : ContDiff ℝ ∞ equilRadFactor := by
  rw [contDiff_iff_contDiffAt]
  intro v₀
  by_cases hv : ‖v₀‖ < 1 / 8
  · have hmem : Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (1 / 8) ∈ 𝓝 v₀ :=
      Metric.isOpen_ball.mem_nhds (by simpa using hv)
    have hev : equilRadFactor =ᶠ[𝓝 v₀] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hmem] with v hv'
      rw [Metric.mem_ball, dist_zero_right] at hv'
      exact equilRadFactor_eq_zero_of_norm_notMem (fun h ↦ not_lt_of_ge h.1.le hv')
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hv0 : v₀ ≠ 0 := by
      intro h0
      simp [h0] at hv
    have hsq_pos : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
    have hnorm_cd : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 4) ↦ Real.sqrt (‖v‖ ^ 2)) v₀ :=
      (contDiff_norm_sq ℝ).contDiffAt.sqrt hsq_pos.ne'
    have hcd : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 4) ↦
        sphere4Area⁻¹ *
          (radialScaleWeight (Real.sqrt (‖v‖ ^ 2)) / Real.sqrt (‖v‖ ^ 2) ^ 3)) v₀ := by
      refine contDiffAt_const.mul ((contDiff_radialScaleWeight.contDiffAt.comp v₀ hnorm_cd).div
        (hnorm_cd.pow 3) ?_)
      rw [Real.sqrt_sq (norm_nonneg v₀)]
      exact pow_ne_zero 3 (norm_pos_iff.mpr hv0).ne'
    refine hcd.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)
    simp [equilRadFactor, Real.sqrt_sq (norm_nonneg v)]

private lemma tsupport_equilRadFactor_subset :
    tsupport equilRadFactor ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) (1 / 4) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro v hv
  by_contra hnot
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
  exact hv (equilRadFactor_eq_zero_of_norm_notMem (fun h ↦ not_lt_of_ge h.2.le hnot))

private lemma exists_bound_equilRadFactor :
    ∃ M : ℝ, 0 < M ∧ ∀ v : EuclideanSpace ℝ (Fin 4),
      |equilRadFactor v| ≤ M ∧ ‖fderiv ℝ equilRadFactor v‖ ≤ M := by
  let S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) (1 / 4)
  have hS_comp : IsCompact S := isCompact_closedBall 0 (1 / 4)
  obtain ⟨M₀, hM₀⟩ := hS_comp.exists_bound_of_continuousOn
    contDiff_equilRadFactor.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hS_comp.exists_bound_of_continuousOn
    (contDiff_equilRadFactor.continuous_fderiv (by simp)).continuousOn
  refine ⟨max 1 (max M₀ M₁), by positivity, fun v ↦ ?_⟩
  by_cases hv : v ∈ S
  · refine ⟨(hM₀ v hv).trans (le_trans (le_max_left M₀ M₁) (le_max_right _ _)),
      (hM₁ v hv).trans (le_trans (le_max_right M₀ M₁) (le_max_right _ _))⟩
  · have hopen : Sᶜ ∈ 𝓝 v := Metric.isClosed_closedBall.isOpen_compl.mem_nhds hv
    have hev : equilRadFactor =ᶠ[𝓝 v] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hopen] with x hx
      exact Function.notMem_support.mp fun hsupp ↦
        hx (tsupport_equilRadFactor_subset (subset_tsupport _ hsupp))
    have hval : equilRadFactor v = 0 := hev.eq_of_nhds
    have hfderiv : fderiv ℝ equilRadFactor v = 0 := by
      rw [hev.fderiv_eq]; simp
    simp only [hval, abs_zero, hfderiv, norm_zero]
    exact ⟨by positivity, by positivity⟩

private lemma contDiff_equilSliceDensity (ξ₁ : EuclideanSpace ℝ (Fin 4)) :
    ContDiff ℝ 1 (equilSliceDensity ξ₁) := by
  have harg : ContDiff ℝ ∞ (equilPhaseArg ξ₁) := by
    unfold equilPhaseArg
    exact contDiff_const.mul
      ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub ((innerSL ℝ ξ₁).contDiff.pow 2))
  exact (contDiff_equilRadFactor.of_le (by simp)).mul (contDiff_sinc3Sq.comp (harg.of_le (by simp)))

private lemma tsupport_equilSliceDensity_subset (ξ₁ : EuclideanSpace ℝ (Fin 4)) :
    tsupport (fun v ↦ (equilSliceDensity ξ₁ v : ℂ)) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) (1 / 4) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro v hv
  by_contra hnot
  apply hv
  have h0 : equilRadFactor v = 0 :=
    Function.notMem_support.mp fun hs ↦
      hnot (tsupport_equilRadFactor_subset (subset_tsupport _ hs))
  simp [equilSliceDensity, h0]

private lemma orthIntegral_eq_sphereIntegral (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    ∫ Q : Matrix.orthogonalGroup (Fin 4) ℝ,
      expChar ξ₁ (t • orthToLinearIsometryEquiv Q equilU0) *
        expChar ξ₂ (t • orthToLinearIsometryEquiv Q equilV0)
      ∂orthogonalHaarProbMeasure 4 =
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      expChar ((1 / 2 : ℝ) • ξ₁ + ξ₂) (t • (u : EuclideanSpace ℝ (Fin 4))) *
        (sinc3Sq (equilPhaseArg ξ₁ (t • (u : EuclideanSpace ℝ (Fin 4)))) : ℂ)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4)) := by
  let μO4 := orthogonalHaarProbMeasure 4
  let μO3 := orthogonalHaarProbMeasure 3
  let B : Matrix.orthogonalGroup (Fin 3) ℝ → Matrix.orthogonalGroup (Fin 4) ℝ :=
    Matrix.blockDiagOrthogonal (by decide : 1 ≤ 4)
  let h : Matrix.orthogonalGroup (Fin 4) ℝ → ℂ := fun Q ↦
    expChar ξ₁ (t • orthToLinearIsometryEquiv Q equilU0) *
      expChar ξ₂ (t • orthToLinearIsometryEquiv Q equilV0)
  have hh_cont : Continuous h := continuous_orthCharPair ξ₁ ξ₂ t
  let H : Matrix.orthogonalGroup (Fin 4) ℝ × Matrix.orthogonalGroup (Fin 3) ℝ → ℂ :=
    fun p ↦ h (p.1 * B p.2)
  have hH_cont : Continuous H :=
    hh_cont.comp
      (continuous_fst.mul ((Matrix.continuous_blockDiagOrthogonal _).comp continuous_snd))
  have hH_int : Integrable H (μO4.prod μO3) :=
    (integrable_const (1 : ℝ)).mono' hH_cont.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by simp [H, h])
  have hS_inv : ∀ S : Matrix.orthogonalGroup (Fin 3) ℝ,
      ∫ Q, h Q ∂μO4 = ∫ Q, H (Q, S) ∂μO4 := fun S ↦ by
    rw [← integral_map (measurable_mul_const (B S)).aemeasurable hh_cont.aestronglyMeasurable,
      map_mul_right_eq_self μO4 (B S)]
  have havg : ∫ Q, h Q ∂μO4 = ∫ Q, (∫ S, H (Q, S) ∂μO3) ∂μO4 := by
    calc ∫ Q, h Q ∂μO4
        = ∫ _S, (∫ Q, h Q ∂μO4) ∂μO3 := by simp
      _ = ∫ S, (∫ Q, H (Q, S) ∂μO4) ∂μO3 :=
          integral_congr_ae (Eventually.of_forall hS_inv)
      _ = ∫ p, H p ∂(μO4.prod μO3) := (integral_prod_symm H hH_int).symm
      _ = ∫ Q, (∫ S, H (Q, S) ∂μO3) ∂μO4 := integral_prod H hH_int
  rw [havg]
  have hinner_eval : ∀ Q : Matrix.orthogonalGroup (Fin 4) ℝ,
      ∫ S, H (Q, S) ∂μO3 =
        expChar ((1 / 2 : ℝ) • ξ₁ + ξ₂) (t • orthToLinearIsometryEquiv Q equilV0) *
          (sinc3Sq (equilPhaseArg ξ₁ (t • orthToLinearIsometryEquiv Q equilV0)) : ℂ) := by
    intro Q
    let uQ := orthToLinearIsometryEquiv Q equilV0
    let zQ := (orthToLinearIsometryEquiv Q).symm ξ₁
    let ηQ : EuclideanSpace ℝ (Fin 3) := (t * Real.sqrt 3 / 2) • projPerp3 zQ
    have hfactor : ∀ S : Matrix.orthogonalGroup (Fin 3) ℝ,
        H (Q, S) =
          expChar ((1 / 2 : ℝ) • ξ₁ + ξ₂) (t • uQ) *
            expChar ηQ (orthToLinearIsometryEquiv S (EuclideanSpace.single 0 1)) := by
      intro S
      dsimp [H, h]
      rw [orthToLinearIsometryEquiv_mul_apply, orthToLinearIsometryEquiv_mul_apply,
        blockDiag3_equilU0, blockDiag3_equilV0, map_add, map_smul, map_smul, smul_add]
      have hadj : ∀ w : EuclideanSpace ℝ (Fin 3),
          ⟪ξ₁, t • ((Real.sqrt 3 / 2) • orthToLinearIsometryEquiv Q (embedPerp3 w))⟫_ℝ =
            ⟪ηQ, w⟫_ℝ := fun w ↦ by
        have h1 : ⟪ξ₁, orthToLinearIsometryEquiv Q (embedPerp3 w)⟫_ℝ = ⟪zQ, embedPerp3 w⟫_ℝ := by
          dsimp only [zQ]
          have h2 := (orthToLinearIsometryEquiv Q).symm.inner_map_map ξ₁
            (orthToLinearIsometryEquiv Q (embedPerp3 w))
          rw [(orthToLinearIsometryEquiv Q).symm_apply_apply] at h2
          exact h2.symm
        rw [inner_smul_right, inner_smul_right, h1, inner_embedPerp3]
        simp only [ηQ, inner_smul_left, RCLike.conj_to_real]
        ring
      simp only [expChar_def, inner_add_right, inner_add_left, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hadj, uQ, Complex.ofReal_add, Complex.ofReal_mul, ← Complex.exp_add]
      congr 1
      ring
    simp_rw [hfactor, integral_const_mul]
    congr 1
    let f3 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ := fun y ↦
      expChar ηQ (y : EuclideanSpace ℝ (Fin 3))
    have hf3_cont : Continuous f3 := (continuous_expChar ηQ).comp continuous_subtype_val
    have hcol3 := integral_orthFirstCol_eq_uniformSphereMeasure (by decide : 0 < 3) hf3_cont
    have hf3_eq : ∫ y, f3 y ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
        sphereMeasureFourier 3 ηQ := by
      rw [sphereMeasureFourier_def]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp [f3]
      rw [expChar_def]
      congr 1
      ring
    have hnorm_η : ‖ηQ‖ ^ 2 = equilPhaseArg ξ₁ (t • uQ) := by
      have huQ_norm : ‖uQ‖ = 1 := by
        dsimp only [uQ]
        rw [LinearIsometryEquiv.norm_map, norm_equilV0]
      have hzQ_norm : ‖zQ‖ = ‖ξ₁‖ := LinearIsometryEquiv.norm_map _ _
      have hzQ_0 : zQ 0 = ⟪ξ₁, uQ⟫_ℝ := by
        have h1 := (orthToLinearIsometryEquiv Q).symm.inner_map_map ξ₁ uQ
        have h2 : (orthToLinearIsometryEquiv Q).symm uQ = equilV0 :=
          (orthToLinearIsometryEquiv Q).symm_apply_apply equilV0
        rw [← inner_equilV0_right, ← h2]
        exact h1
      have hcoef : (t * Real.sqrt 3 / 2) ^ 2 = (3 / 4 : ℝ) * t ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        ring
      calc ‖ηQ‖ ^ 2
          = (t * Real.sqrt 3 / 2) ^ 2 * ‖projPerp3 zQ‖ ^ 2 := by
            rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        _ = (3 / 4 : ℝ) * t ^ 2 * (‖ξ₁‖ ^ 2 - ⟪ξ₁, uQ⟫_ℝ ^ 2) := by
            rw [norm_projPerp3_sq, hzQ_norm, hzQ_0, hcoef]
        _ = equilPhaseArg ξ₁ (t • uQ) := by
            unfold equilPhaseArg
            rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, huQ_norm, one_pow, mul_one,
              inner_smul_right]
            ring
    calc ∫ S, expChar ηQ (orthToLinearIsometryEquiv S (EuclideanSpace.single 0 1)) ∂μO3
        = ∫ y, f3 y ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := hcol3
      _ = sphereMeasureFourier 3 ηQ := hf3_eq
      _ = ((sphereMeasureFourier 3 ηQ).re : ℂ) := (ofReal_re_sphereMeasureFourier 3 ηQ).symm
      _ = (sinc3Sq (‖ηQ‖ ^ 2) : ℂ) := by rw [sinc3Sq_eq_sphereMeasureFourier_re]
      _ = (sinc3Sq (equilPhaseArg ξ₁ (t • uQ)) : ℂ) := by rw [hnorm_η]
  simp_rw [hinner_eval]
  let f4 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ := fun u ↦
    expChar ((1 / 2 : ℝ) • ξ₁ + ξ₂) (t • (u : EuclideanSpace ℝ (Fin 4))) *
      (sinc3Sq (equilPhaseArg ξ₁ (t • (u : EuclideanSpace ℝ (Fin 4)))) : ℂ)
  have hf4_cont : Continuous f4 := by
    have hsmul : Continuous fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
        t • (u : EuclideanSpace ℝ (Fin 4)) := continuous_subtype_val.const_smul t
    have harg : Continuous (equilPhaseArg ξ₁) := by
      unfold equilPhaseArg
      fun_prop
    exact ((continuous_expChar _).comp hsmul).mul
      (Complex.continuous_ofReal.comp (contDiff_sinc3Sq.continuous.comp (harg.comp hsmul)))
  exact integral_orthFirstCol_eq_uniformSphereMeasure (by decide : 0 < 4) hf4_cont

private theorem equilFourierKernel_eq_fourier_equilSliceDensity
    (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin 4)) :
    equilFourierKernel ξ₁ ξ₂ =
      𝓕 (fun v ↦ (equilSliceDensity ξ₁ v : ℂ)) ((1 / 2 : ℝ) • ξ₁ + ξ₂) := by
  set w := (1 / 2 : ℝ) • ξ₁ + ξ₂
  let g : EuclideanSpace ℝ (Fin 4) → ℂ := fun v ↦ (equilSliceDensity ξ₁ v : ℂ)
  have hg_cont : Continuous g :=
    Complex.continuous_ofReal.comp (contDiff_equilSliceDensity ξ₁).continuous
  have hg_supp : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1 / 4))
      ((subset_tsupport g).trans (tsupport_equilSliceDensity_subset ξ₁))
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_supp
  let F : EuclideanSpace ℝ (Fin 4) → ℂ := fun v ↦ 𝐞 (-⟪v, w⟫_ℝ) • g v
  have hF_eq : ∀ v, F v = expChar w v * g v := fun v ↦ by
    change (𝐞 (-⟪v, w⟫_ℝ) : ℂ) * g v = expChar w v * g v
    congr 1
    rw [Real.fourierChar_apply, expChar_def, real_inner_comm w v]
    congr 1
    push_cast
    ring
  have hF_int : Integrable F volume := by
    refine hg_int.norm.mono'
      (((continuous_expChar w).mul hg_cont).aestronglyMeasurable.congr
        (Eventually.of_forall fun v ↦ (hF_eq v).symm))
      (Eventually.of_forall fun v ↦ ?_)
    simp [hF_eq]
  have hfour : 𝓕 g w = ∫ v, F v := Real.fourier_eq g w
  rw [hfour, TauCeti.integral_eq_integral_Ioi_integral_toSphere F hF_int]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) - 1 = 3 := by
    rw [finrank_euclideanSpace_fin]
  rw [hdim, equilFourierKernel_eq_integral]
  simp_rw [orthIntegral_eq_sphereIntegral]
  have hsplit : ∫ t : ℝ, radialScaleWeight t •
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        expChar w (t • (u : EuclideanSpace ℝ (Fin 4))) *
          (sinc3Sq (equilPhaseArg ξ₁ (t • (u : EuclideanSpace ℝ (Fin 4)))) : ℂ)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4))) =
      ∫ t in Ioi (0 : ℝ), radialScaleWeight t •
        (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          expChar w (t • (u : EuclideanSpace ℝ (Fin 4))) *
            (sinc3Sq (equilPhaseArg ξ₁ (t • (u : EuclideanSpace ℝ (Fin 4)))) : ℂ)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4))) := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : 0 < t
    · simp [ht]
    · have hnot : t ∉ Ioo (1 / 8 : ℝ) (1 / 4) := fun h ↦ ht (by linarith [h.1])
      simp [ht, radialScaleWeight_eq_zero_of_notMem hnot]
  rw [hsplit]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr_pos : 0 < r := hr
  rw [TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
    ← sphere4Area]
  rw [← integral_smul, ← integral_smul, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  have hr_norm : ‖r • (u : EuclideanSpace ℝ (Fin 4))‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr_pos.le]
  dsimp only
  rw [hF_eq]
  dsimp [g, equilSliceDensity, equilRadFactor]
  rw [hr_norm]
  push_cast
  have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hs4_c : (sphere4Area : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr sphere4Area_pos.ne'
  field_simp [hr_c, hs4_c]

/-- **$L^2$ Plancherel decay of `equilFourierKernel`**: there exists $C_1 > 0$ such that for every
nonzero $\xi_1 \in \mathbb{R}^4$,
$\int_{\mathbb{R}^4} \|K(\xi_1, \xi_2)\|^2\,d\xi_2 \le C_1 \|\xi_1\|^{-2}$. -/
theorem exists_integral_norm_equilFourierKernel_sq_le :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ ξ₁ : EuclideanSpace ℝ (Fin 4), ξ₁ ≠ 0 →
      (Integrable (fun ξ₂ ↦ ‖equilFourierKernel ξ₁ ξ₂‖ ^ 2) volume ∧
        ∫ ξ₂ : EuclideanSpace ℝ (Fin 4), ‖equilFourierKernel ξ₁ ξ₂‖ ^ 2 ≤
          C₁ * (‖ξ₁‖ ^ 2)⁻¹) := by
  obtain ⟨M, hM_pos, hM⟩ := exists_bound_equilRadFactor
  have hs4_pos : 0 < sphere4Area := sphere4Area_pos
  let B_ratio := ProbabilityTheory.beta (1 / 2) (1 / 2) /
    ProbabilityTheory.beta (1 / 2) (3 / 2)
  have hB_pos : 0 < B_ratio :=
    div_pos (ProbabilityTheory.beta_pos (by norm_num) (by norm_num))
      (ProbabilityTheory.beta_pos (by norm_num) (by norm_num))
  let C₁ : ℝ := 2 * sphere4Area * M ^ 2 * (64 / (3 * Real.pi ^ 2)) * B_ratio + 1
  refine ⟨C₁, by positivity, fun ξ₁ hξ₁ ↦ ?_⟩
  have hξ₁_pos : 0 < ‖ξ₁‖ := norm_pos_iff.mpr hξ₁
  let g : EuclideanSpace ℝ (Fin 4) → ℂ := fun v ↦ (equilSliceDensity ξ₁ v : ℂ)
  have hg_cont : Continuous g :=
    Complex.continuous_ofReal.comp (contDiff_equilSliceDensity ξ₁).continuous
  have hg_supp : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1 / 4))
      ((subset_tsupport g).trans (tsupport_equilSliceDensity_subset ξ₁))
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_supp
  have hg_L2 : MemLp g 2 volume := hg_cont.memLp_of_hasCompactSupport hg_supp
  have hfour_L2 : MemLp (𝓕 g) 2 volume := hg_int.memLp_fourier_two hg_L2
  have hsq_four_int : Integrable (fun w ↦ ‖𝓕 g w‖ ^ 2) volume :=
    hfour_L2.integrable_norm_pow (by norm_num)
  have hK_int : Integrable (fun ξ₂ ↦ ‖equilFourierKernel ξ₁ ξ₂‖ ^ 2) volume := by
    have hshift := hsq_four_int.comp_add_left ((1 / 2 : ℝ) • ξ₁)
    refine hshift.congr (Eventually.of_forall fun ξ₂ ↦ ?_)
    dsimp only [g]
    rw [equilFourierKernel_eq_fourier_equilSliceDensity]
  refine ⟨hK_int, ?_⟩
  have hplanch : ∫ w, ‖𝓕 g w‖ ^ 2 = ∫ v, ‖g v‖ ^ 2 := by
    have heq := hg_int.eLpNorm_fourier_two_eq hg_L2
    rw [hfour_L2.eLpNorm_two_eq_ofReal_sqrt_integral,
      hg_L2.eLpNorm_two_eq_ofReal_sqrt_integral,
      ENNReal.ofReal_eq_ofReal_iff (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)] at heq
    exact (Real.sqrt_inj (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _)).mp heq
  have hK_eq_g : ∫ ξ₂, ‖equilFourierKernel ξ₁ ξ₂‖ ^ 2 = ∫ v, ‖g v‖ ^ 2 := by
    simp_rw [equilFourierKernel_eq_fourier_equilSliceDensity]
    rw [integral_add_left_eq_self (fun w ↦ ‖𝓕 g w‖ ^ 2) ((1 / 2 : ℝ) • ξ₁), hplanch]
  rw [hK_eq_g, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun v ↦ sq_nonneg ‖g v‖) (hg_cont.norm.pow 2).aestronglyMeasurable]
  set A : ℝ := 3 * Real.pi ^ 2 / 64 * ‖ξ₁‖ ^ 2
  have hA_pos : 0 < A := by positivity
  let eξ : EuclideanSpace ℝ (Fin 4) := ‖ξ₁‖⁻¹ • ξ₁
  have heξ_norm : ‖eξ‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hξ₁_pos.le), inv_mul_cancel₀ hξ₁_pos.ne']
  let φ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((1 + A * (1 - x))⁻¹)
  have hφ_meas : Measurable φ := by fun_prop
  let ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ :=
    fun u ↦ ⟪eξ, (u : EuclideanSpace ℝ (Fin 4))⟫_ℝ ^ 2
  have hψ_cont : Continuous ψ := (continuous_const.inner continuous_subtype_val).pow 2
  have hsphere_lin : ∫⁻ u, φ (ψ u)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4)) ≤
      ENNReal.ofReal (B_ratio * A⁻¹) := by
    have hmap := TauCeti.Probability.map_sq_inner_uniformSphereMeasure
      (E := EuclideanSpace ℝ (Fin 4)) (by simp) eξ
    have hdim4 : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) : ℝ) - 1) / 2 = 3 / 2 := by
      rw [finrank_euclideanSpace_fin]; norm_num
    rw [hdim4, heξ_norm, one_pow] at hmap
    simp only [one_mul, Measure.map_id'] at hmap
    have hm_pdf32 : Measurable (ProbabilityTheory.betaPDF (1 / 2) (3 / 2)) :=
      ENNReal.measurable_ofReal.comp (ProbabilityTheory.measurable_betaPDFReal _ _)
    have hm_pdf12 : Measurable (ProbabilityTheory.betaPDF (1 / 2) (1 / 2)) :=
      ENNReal.measurable_ofReal.comp (ProbabilityTheory.measurable_betaPDFReal _ _)
    rw [← lintegral_map hφ_meas hψ_cont.measurable, hmap, ProbabilityTheory.betaMeasure,
      lintegral_withDensity_eq_lintegral_mul _ hm_pdf32 hφ_meas]
    calc ∫⁻ x, ProbabilityTheory.betaPDF (1 / 2) (3 / 2) x * φ x
        ≤ ∫⁻ x, ENNReal.ofReal (B_ratio * A⁻¹) *
            ProbabilityTheory.betaPDF (1 / 2) (1 / 2) x := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : 0 < x ∧ x < 1
          · rw [ProbabilityTheory.betaPDF_of_pos_lt_one hx.1 hx.2,
              ProbabilityTheory.betaPDF_of_pos_lt_one hx.1 hx.2]
            dsimp only [φ]
            have hx_pos : 0 < x := hx.1
            have hy_pos : 0 < 1 - x := by linarith [hx.2]
            have hb32_pos : 0 < ProbabilityTheory.beta (1 / 2) (3 / 2) :=
              ProbabilityTheory.beta_pos (by norm_num) (by norm_num)
            have hb12_pos : 0 < ProbabilityTheory.beta (1 / 2) (1 / 2) :=
              ProbabilityTheory.beta_pos (by norm_num) (by norm_num)
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hrpow : (1 - x) ^ ((3 / 2 : ℝ) - 1) =
                (1 - x) * (1 - x) ^ ((1 / 2 : ℝ) - 1) := by
              rw [show (3 / 2 : ℝ) - 1 = 1 + ((1 / 2 : ℝ) - 1) by ring,
                Real.rpow_add hy_pos, Real.rpow_one]
            have hinv_le : (1 - x) * (1 + A * (1 - x))⁻¹ ≤ A⁻¹ := by
              rw [mul_inv_le_iff₀ (by positivity)]
              have hprod : A⁻¹ * (1 + A * (1 - x)) = A⁻¹ + (1 - x) := by
                rw [mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ hA_pos.ne', one_mul]
              linarith [inv_pos.mpr hA_pos]
            rw [hrpow]
            have hfac : 1 / ProbabilityTheory.beta (1 / 2) (3 / 2) * x ^ ((1 / 2 : ℝ) - 1) *
                  ((1 - x) * (1 - x) ^ ((1 / 2 : ℝ) - 1)) * (1 + A * (1 - x))⁻¹ =
                ((1 - x) * (1 + A * (1 - x))⁻¹) *
                  (1 / ProbabilityTheory.beta (1 / 2) (3 / 2) * x ^ ((1 / 2 : ℝ) - 1) *
                    (1 - x) ^ ((1 / 2 : ℝ) - 1)) := by ring
            have hfac2 : B_ratio * A⁻¹ *
                  (1 / ProbabilityTheory.beta (1 / 2) (1 / 2) * x ^ ((1 / 2 : ℝ) - 1) *
                    (1 - x) ^ ((1 / 2 : ℝ) - 1)) =
                A⁻¹ * (1 / ProbabilityTheory.beta (1 / 2) (3 / 2) * x ^ ((1 / 2 : ℝ) - 1) *
                  (1 - x) ^ ((1 / 2 : ℝ) - 1)) := by
              dsimp [B_ratio]
              field_simp [hb12_pos.ne', hb32_pos.ne']
            rw [hfac, hfac2]
            exact mul_le_mul_of_nonneg_right hinv_le (by positivity)
          · have h0_32 : ProbabilityTheory.betaPDF (1 / 2) (3 / 2) x = 0 := by
              simp [ProbabilityTheory.betaPDF_eq, hx]
            rw [h0_32, zero_mul]
            exact zero_le
      _ = ENNReal.ofReal (B_ratio * A⁻¹) := by
          rw [lintegral_const_mul _ hm_pdf12,
            ProbabilityTheory.lintegral_betaPDF_eq_one (by norm_num) (by norm_num), mul_one]
  have hpolar := TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 4))))
    (f := fun v ↦ ENNReal.ofReal (‖g v‖ ^ 2))
    (ENNReal.measurable_ofReal.comp (hg_cont.norm.pow 2).measurable)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) - 1 = 3 := by
    rw [finrank_euclideanSpace_fin]
  rw [hdim] at hpolar
  have hray : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ 3) * ENNReal.ofReal (‖g (r • (u : EuclideanSpace ℝ (Fin 4)))‖ ^ 2)) ≤
      ENNReal.ofReal (2 * M ^ 2) * φ (ψ u) := by
    intro u
    have hcs : ψ u ≤ 1 := by
      have h1 : |⟪eξ, (u : EuclideanSpace ℝ (Fin 4))⟫_ℝ| ≤ 1 := by
        simpa [heξ_norm, norm_eq_of_mem_sphere] using
          abs_real_inner_le_norm eξ (u : EuclideanSpace ℝ (Fin 4))
      simpa [ψ] using sq_le_sq.mpr
        (show |⟪eξ, (u : EuclideanSpace ℝ (Fin 4))⟫_ℝ| ≤ |1| by simpa using h1)
    calc ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ 3) * ENNReal.ofReal (‖g (r • (u : EuclideanSpace ℝ (Fin 4)))‖ ^ 2)
        ≤ ∫⁻ r in Ioi (0 : ℝ),
            (Icc (0 : ℝ) (1 / 4)).indicator
              (fun _ ↦ ENNReal.ofReal (2 * M ^ 2) * φ (ψ u)) r := by
          refine setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_
          have hr_pos : 0 < r := hr
          have hr_norm : ‖r • (u : EuclideanSpace ℝ (Fin 4))‖ = r := by
            rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr_pos.le]
          by_cases hmem : r ∈ Ioo (1 / 8 : ℝ) (1 / 4)
          · rw [Set.indicator_of_mem (s := Icc (0 : ℝ) (1 / 4)) ⟨hr_pos.le, hmem.2.le⟩,
              ← ENNReal.ofReal_mul (pow_nonneg hr_pos.le 3)]
            dsimp only [φ]
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hg_sq : ‖g (r • (u : EuclideanSpace ℝ (Fin 4)))‖ ^ 2 ≤
                M ^ 2 * (2 * (1 + A * (1 - ψ u))⁻¹) := by
              dsimp [g, equilSliceDensity]
              rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
              have hrad_le : equilRadFactor (r • (u : EuclideanSpace ℝ (Fin 4))) ^ 2 ≤ M ^ 2 :=
                sq_le_sq.mpr ((hM _).1.trans_eq (abs_of_pos hM_pos).symm)
              have hsinc_le :
                  sinc3Sq (equilPhaseArg ξ₁ (r • (u : EuclideanSpace ℝ (Fin 4)))) ^ 2 ≤
                    2 * (1 + A * (1 - ψ u))⁻¹ := by
                refine (sinc3Sq_sq_le (equilPhaseArg_nonneg _ _)).trans ?_
                refine mul_le_mul_of_nonneg_left ?_ zero_le_two
                refine inv_anti₀ (by nlinarith) ?_
                have harg_eq : 4 * Real.pi ^ 2 *
                    equilPhaseArg ξ₁ (r • (u : EuclideanSpace ℝ (Fin 4))) =
                    3 * Real.pi ^ 2 * r ^ 2 * ‖ξ₁‖ ^ 2 * (1 - ψ u) := by
                  unfold equilPhaseArg
                  dsimp [ψ, eξ]
                  rw [hr_norm, inner_smul_right, inner_smul_left]
                  simp only [RCLike.conj_to_real]
                  have hne : ‖ξ₁‖ ≠ 0 := hξ₁_pos.ne'
                  field_simp [hne]
                rw [harg_eq]
                have hr2_ge : (1 / 64 : ℝ) ≤ r ^ 2 := by nlinarith [hmem.1]
                have hprod_nn : 0 ≤ 3 * Real.pi ^ 2 * ‖ξ₁‖ ^ 2 * (1 - ψ u) :=
                  mul_nonneg (by positivity) (by linarith)
                have hcmp : 3 * Real.pi ^ 2 * (1 / 64 : ℝ) * ‖ξ₁‖ ^ 2 * (1 - ψ u) ≤
                    3 * Real.pi ^ 2 * r ^ 2 * ‖ξ₁‖ ^ 2 * (1 - ψ u) := by
                  nlinarith
                dsimp [A]
                linarith
              exact mul_le_mul hrad_le hsinc_le (sq_nonneg _) (by positivity)
            have hr3_le : r ^ 3 ≤ 1 := pow_le_one₀ hr_pos.le (by linarith [hmem.2])
            calc r ^ 3 * ‖g (r • (u : EuclideanSpace ℝ (Fin 4)))‖ ^ 2
                ≤ 1 * (M ^ 2 * (2 * (1 + A * (1 - ψ u))⁻¹)) :=
                  mul_le_mul hr3_le hg_sq (sq_nonneg _) zero_le_one
              _ = 2 * M ^ 2 * (1 + A * (1 - ψ u))⁻¹ := by ring
          · have hnot : ‖r • (u : EuclideanSpace ℝ (Fin 4))‖ ∉ Ioo (1 / 8 : ℝ) (1 / 4) := by
              rwa [hr_norm]
            have h0 : g (r • (u : EuclideanSpace ℝ (Fin 4))) = 0 := by
              simp [g, equilSliceDensity, equilRadFactor_eq_zero_of_norm_notMem hnot]
            simp [h0]
      _ ≤ ∫⁻ r, (Icc (0 : ℝ) (1 / 4)).indicator
            (fun _ ↦ ENNReal.ofReal (2 * M ^ 2) * φ (ψ u)) r := setLIntegral_le_lintegral _ _
      _ ≤ ENNReal.ofReal (2 * M ^ 2) * φ (ψ u) := by
          rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
          have hvol : ENNReal.ofReal ((1 / 4 : ℝ) - 0) ≤ 1 := by
            rw [sub_zero, ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (by norm_num)
          exact (mul_le_mul_right hvol _).trans_eq (mul_one _)
  have htot_lin : ∫⁻ v, ENNReal.ofReal (‖g v‖ ^ 2) ≤
      ENNReal.ofReal (2 * sphere4Area * M ^ 2 * B_ratio * A⁻¹) := by
    have htoSphere_eq : (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere =
        ENNReal.ofReal sphere4Area •
          TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4)) := by
      have : Nontrivial (EuclideanSpace ℝ (Fin 4)) := inferInstance
      rw [TauCeti.Probability.uniformSphereMeasure_def, smul_smul,
        show ENNReal.ofReal sphere4Area =
          (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere Set.univ from
          ENNReal.ofReal_toReal (measure_ne_top _ _),
        ENNReal.mul_inv_cancel (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _))
          (measure_ne_top _ _),
        one_smul]
    rw [hpolar, htoSphere_eq, lintegral_smul_measure, smul_eq_mul]
    calc ENNReal.ofReal sphere4Area *
          ∫⁻ u, (∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ 3) *
              ENNReal.ofReal (‖g (r • (u : EuclideanSpace ℝ (Fin 4)))‖ ^ 2))
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4))
        ≤ ENNReal.ofReal sphere4Area *
            ∫⁻ u, ENNReal.ofReal (2 * M ^ 2) * φ (ψ u)
              ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4)) :=
          mul_le_mul_right (lintegral_mono hray) _
      _ = ENNReal.ofReal sphere4Area *
            (ENNReal.ofReal (2 * M ^ 2) *
              ∫⁻ u, φ (ψ u)
                ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4))) := by
          rw [lintegral_const_mul _ (show Measurable fun u ↦ φ (ψ u) from
            hφ_meas.comp hψ_cont.measurable)]
      _ ≤ ENNReal.ofReal sphere4Area *
            (ENNReal.ofReal (2 * M ^ 2) * ENNReal.ofReal (B_ratio * A⁻¹)) :=
          mul_le_mul_right (mul_le_mul_right hsphere_lin _) _
      _ = ENNReal.ofReal (2 * sphere4Area * M ^ 2 * B_ratio * A⁻¹) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hs4_pos.le]
          congr 1
          ring
  have hreal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top htot_lin).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
  refine hreal.trans ?_
  have hA_inv : A⁻¹ = (64 / (3 * Real.pi ^ 2)) * (‖ξ₁‖ ^ 2)⁻¹ := by
    dsimp [A]
    field_simp [Real.pi_ne_zero, hξ₁_pos.ne']
  rw [hA_inv]
  dsimp [C₁]
  have h1 : 2 * sphere4Area * M ^ 2 * B_ratio * (64 / (3 * Real.pi ^ 2) * (‖ξ₁‖ ^ 2)⁻¹) =
      2 * sphere4Area * M ^ 2 * (64 / (3 * Real.pi ^ 2)) * B_ratio * (‖ξ₁‖ ^ 2)⁻¹ := by ring
  rw [h1]
  have hpos_inv : 0 ≤ (‖ξ₁‖ ^ 2)⁻¹ := by positivity
  linarith

/-- **$C^1$ non-stationary decay of `equilFourierKernel`**: there exists $C_2 > 0$ such that for
all $\xi_1, \xi_2 \in \mathbb{R}^4$,
$(1 + \|\frac{1}{2}\xi_1 + \xi_2\|) \|K(\xi_1, \xi_2)\| \le C_2 (1 + \|\xi_1\|^2)$. -/
theorem exists_one_add_mul_norm_equilFourierKernel_le :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ ξ₁ ξ₂ : EuclideanSpace ℝ (Fin 4),
      (1 + ‖(1 / 2 : ℝ) • ξ₁ + ξ₂‖) * ‖equilFourierKernel ξ₁ ξ₂‖ ≤
        C₂ * (1 + ‖ξ₁‖ ^ 2) := by
  obtain ⟨M, hM_pos, hM⟩ := exists_bound_equilRadFactor
  let S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) (1 / 4)
  have hS_fin : volume S ≠ ⊤ := measure_closedBall_lt_top.ne
  let B₀ : ℝ := M * (1 + 2 * Real.pi ^ 2)
  let C₂ : ℝ := 2 * (B₀ * volume.real S) + 1
  refine ⟨C₂, by positivity, fun ξ₁ ξ₂ ↦ ?_⟩
  let gR : EuclideanSpace ℝ (Fin 4) → ℝ := equilSliceDensity ξ₁
  let g : EuclideanSpace ℝ (Fin 4) → ℂ := fun v ↦ (gR v : ℂ)
  have hg_cd : ContDiff ℝ 1 g :=
    Complex.ofRealCLM.contDiff.comp (contDiff_equilSliceDensity ξ₁)
  have hfderiv_phase : ∀ v : EuclideanSpace ℝ (Fin 4),
      ‖fderiv ℝ (equilPhaseArg ξ₁) v‖ ≤ 3 * ‖ξ₁‖ ^ 2 * ‖v‖ := by
    intro v
    have hd1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ ‖ξ₁‖ ^ 2 * ‖x‖ ^ 2)
        ((2 * ‖ξ₁‖ ^ 2) • innerSL ℝ v) v := by
      have hnsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ ‖x‖ ^ 2)
          ((2 : ℝ) • innerSL ℝ v) v := by
        have hraw := (hasFDerivAt_id v).inner ℝ (hasFDerivAt_id v)
        simp only [id_eq, real_inner_self_eq_norm_sq] at hraw
        refine hraw.congr_fderiv (ContinuousLinearMap.ext fun y ↦ ?_)
        simp [real_inner_comm, two_smul]
      simpa [smul_smul, mul_comm] using hnsq.const_mul (‖ξ₁‖ ^ 2)
    have hd2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ ⟪ξ₁, x⟫_ℝ ^ 2)
        ((2 * ⟪ξ₁, v⟫_ℝ) • innerSL ℝ ξ₁) v := by
      have hin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ ⟪ξ₁, x⟫_ℝ)
          (innerSL ℝ ξ₁) v := (innerSL ℝ ξ₁).hasFDerivAt
      simpa [pow_one] using hin.pow 2
    have hd : HasFDerivAt (equilPhaseArg ξ₁)
        ((3 / 4 : ℝ) • (((2 * ‖ξ₁‖ ^ 2) • innerSL ℝ v) -
          ((2 * ⟪ξ₁, v⟫_ℝ) • innerSL ℝ ξ₁))) v := by
      unfold equilPhaseArg
      exact (hd1.sub hd2).const_mul (3 / 4 : ℝ)
    rw [hd.fderiv, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)).trans ?_
    have hn1 : ‖(2 * ‖ξ₁‖ ^ 2) • innerSL ℝ v‖ ≤ 2 * ‖ξ₁‖ ^ 2 * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), innerSL_apply_norm]
    have hn2 : ‖(2 * ⟪ξ₁, v⟫_ℝ) • innerSL ℝ ξ₁‖ ≤ 2 * ‖ξ₁‖ ^ 2 * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos, innerSL_apply_norm]
      have hcs := abs_real_inner_le_norm ξ₁ v
      nlinarith [norm_nonneg ξ₁]
    linarith
  have hderiv_bound : ∀ p ≤ 1, ∀ v : EuclideanSpace ℝ (Fin 4),
      ‖iteratedFDeriv ℝ p g v‖ ≤ B₀ * (1 + ‖ξ₁‖ ^ 2) := by
    intro p hp v
    interval_cases p
    · rw [norm_iteratedFDeriv_zero]
      dsimp [g, gR, equilSliceDensity]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have h1 : |equilRadFactor v| ≤ M := (hM v).1
      have h2 : |sinc3Sq (equilPhaseArg ξ₁ v)| ≤ 1 :=
        abs_sinc3Sq_le_one (equilPhaseArg_nonneg ξ₁ v)
      have hB_ge : M * 1 ≤ B₀ * (1 + ‖ξ₁‖ ^ 2) := by
        have hpi : 0 ≤ M * (2 * Real.pi ^ 2) := by positivity
        have hxi : 0 ≤ M * (1 + 2 * Real.pi ^ 2) * ‖ξ₁‖ ^ 2 := by positivity
        dsimp [B₀]
        linarith
      exact (mul_le_mul h1 h2 (abs_nonneg _) hM_pos.le).trans hB_ge
    · rw [norm_iteratedFDeriv_one]
      have hfd_c : fderiv ℝ g v = Complex.ofRealCLM.comp (fderiv ℝ gR v) := by
        have hd_gR : DifferentiableAt ℝ gR v :=
          (contDiff_equilSliceDensity ξ₁).differentiable one_ne_zero v
        exact ((Complex.ofRealCLM.hasFDerivAt (x := gR v)).comp v hd_gR.hasFDerivAt).fderiv
      have hnorm_le : ‖fderiv ℝ g v‖ ≤ ‖fderiv ℝ gR v‖ := by
        rw [hfd_c]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        have h1 : ‖(Complex.ofRealCLM : ℝ →L[ℝ] ℂ)‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
        exact mul_le_of_le_one_left (norm_nonneg _) h1
      refine hnorm_le.trans ?_
      by_cases hv : v ∈ S
      · have hv_norm : ‖v‖ ≤ 1 / 4 := by simpa [S, dist_zero_right] using hv
        have hd_rad : DifferentiableAt ℝ equilRadFactor v :=
          contDiff_equilRadFactor.differentiable (by simp) v
        have harg_cd : ContDiff ℝ 1 (equilPhaseArg ξ₁) := by
          unfold equilPhaseArg
          exact contDiff_const.mul
            ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub
              ((innerSL ℝ ξ₁).contDiff.pow 2))
        have hd_arg : DifferentiableAt ℝ (equilPhaseArg ξ₁) v :=
          harg_cd.differentiable one_ne_zero v
        have hd_sinc : HasFDerivAt (fun x ↦ sinc3Sq (equilPhaseArg ξ₁ x))
            (sinc3SqDeriv (equilPhaseArg ξ₁ v) • fderiv ℝ (equilPhaseArg ξ₁) v) v :=
          (hasDerivAt_sinc3Sq _).comp_hasFDerivAt v hd_arg.hasFDerivAt
        have hprod : fderiv ℝ gR v =
            equilRadFactor v • (sinc3SqDeriv (equilPhaseArg ξ₁ v) •
              fderiv ℝ (equilPhaseArg ξ₁) v) +
            sinc3Sq (equilPhaseArg ξ₁ v) • fderiv ℝ equilRadFactor v := by
          change fderiv ℝ (equilRadFactor * fun x ↦ sinc3Sq (equilPhaseArg ξ₁ x)) v = _
          rw [(hd_rad.hasFDerivAt.mul hd_sinc).fderiv]
        rw [hprod]
        refine (norm_add_le _ _).trans ?_
        have ht1 : ‖equilRadFactor v • (sinc3SqDeriv (equilPhaseArg ξ₁ v) •
            fderiv ℝ (equilPhaseArg ξ₁) v)‖ ≤ M * (2 * Real.pi ^ 2 * ‖ξ₁‖ ^ 2) := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          have hs1 := abs_sinc3SqDeriv_le (equilPhaseArg ξ₁ v)
          have hp1 : ‖fderiv ℝ (equilPhaseArg ξ₁) v‖ ≤ 3 * ‖ξ₁‖ ^ 2 := by
            nlinarith [hfderiv_phase v, hv_norm, sq_nonneg ‖ξ₁‖]
          have hsp : |sinc3SqDeriv (equilPhaseArg ξ₁ v)| *
              ‖fderiv ℝ (equilPhaseArg ξ₁) v‖ ≤ 2 * Real.pi ^ 2 * ‖ξ₁‖ ^ 2 := by
            calc |sinc3SqDeriv (equilPhaseArg ξ₁ v)| * ‖fderiv ℝ (equilPhaseArg ξ₁) v‖
                ≤ (2 * Real.pi ^ 2 / 3) * (3 * ‖ξ₁‖ ^ 2) :=
                  mul_le_mul hs1 hp1 (norm_nonneg _) (by positivity)
              _ = 2 * Real.pi ^ 2 * ‖ξ₁‖ ^ 2 := by ring
          exact mul_le_mul (hM v).1 hsp (by positivity) hM_pos.le
        have ht2 : ‖sinc3Sq (equilPhaseArg ξ₁ v) • fderiv ℝ equilRadFactor v‖ ≤ M := by
          rw [norm_smul, Real.norm_eq_abs]
          calc |sinc3Sq (equilPhaseArg ξ₁ v)| * ‖fderiv ℝ equilRadFactor v‖
              ≤ 1 * M := mul_le_mul (abs_sinc3Sq_le_one (equilPhaseArg_nonneg ξ₁ v))
                (hM v).2 (norm_nonneg _) zero_le_one
            _ = M := one_mul M
        have hB_sum : M * (2 * Real.pi ^ 2 * ‖ξ₁‖ ^ 2) + M ≤ B₀ * (1 + ‖ξ₁‖ ^ 2) := by
          have hpi : 0 ≤ M * (2 * Real.pi ^ 2) := by positivity
          have hxi : 0 ≤ M * ‖ξ₁‖ ^ 2 := by positivity
          dsimp [B₀]
          linarith
        exact (add_le_add ht1 ht2).trans hB_sum
      · have hopen : Sᶜ ∈ 𝓝 v := Metric.isClosed_closedBall.isOpen_compl.mem_nhds hv
        have hev : gR =ᶠ[𝓝 v] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hopen] with x hx
          have h0 : equilRadFactor x = 0 :=
            Function.notMem_support.mp fun hs ↦
              hx (tsupport_equilRadFactor_subset (subset_tsupport _ hs))
          simp [gR, equilSliceDensity, h0]
        rw [hev.fderiv_eq]
        have hf0 : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 4) ↦ (0 : ℝ)) v = 0 :=
          fderiv_const_apply 0
        rw [hf0, norm_zero]
        positivity
  have hdecay := TauCeti.one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset
    (N := 1) hg_cd hS_fin (tsupport_equilSliceDensity_subset ξ₁) hderiv_bound
    ((1 / 2 : ℝ) • ξ₁ + ξ₂)
  rw [pow_one, pow_one, ← equilFourierKernel_eq_fourier_equilSliceDensity] at hdecay
  refine hdecay.trans ?_
  dsimp [C₂]
  have h1 : 2 * (B₀ * (1 + ‖ξ₁‖ ^ 2) * volume.real S) =
      2 * (B₀ * volume.real S) * (1 + ‖ξ₁‖ ^ 2) := by ring
  rw [h1]
  have hnn : 0 ≤ 1 + ‖ξ₁‖ ^ 2 := by positivity
  linarith

end PaperLib.MeasureTheory
