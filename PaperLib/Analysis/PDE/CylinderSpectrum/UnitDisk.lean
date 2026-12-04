/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.BesselZero

import PaperLib.Analysis.Fourier.HankelTransform
import PaperLib.Analysis.PDE.EllipticAnalytic.MorreyNirenberg
import PaperLib.Analysis.PDE.PolarHarmonic
import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Angular Bessel Decomposition and Unit-Disk Dirichlet Spectrum

Provides the real-analytic angular Fourier projection calculus, Bessel ODE and Wronskian reduction,
radial Cauchy–Schwarz boundary trace bound on $W^{1,2}_0(D_1)$, and the complete characterization of
the Dirichlet Laplacian spectrum $\{j_{k, m}^2 \mid k \in \mathbb{N},\, m \ge 1\}$ and principal
eigenvalue $j_{0, 1}^2$ on `TauCeti.PDE.openUnitDisk`.

## Main declarations

* `CylinderSpectrum.openDisk`, `CylinderSpectrum.openDisk_def`, `CylinderSpectrum.mem_openDisk`,
  `CylinderSpectrum.coe_openDisk`, `CylinderSpectrum.openDisk_one`: open planar disks $B_{R_1}(0)$
  in `EuclideanSpace ℝ (Fin 2)`.
* `CylinderSpectrum.exists_analytic_decomp_of_isDirichletEigenvalue_openUnitDisk`: real-analytic
  decomposition and Bessel boundary vanishing for any Dirichlet eigenfunction on `openUnitDisk`.
* `CylinderSpectrum.isDirichletEigenvalue_laplacian_openUnitDisk_iff`,
  `CylinderSpectrum.isLeast_isDirichletEigenvalue_laplacian_openUnitDisk`,
  `CylinderSpectrum.firstDirichletEigenvalue_laplacian_openUnitDisk`: complete characterization of
  the Dirichlet Laplacian spectrum and principal eigenvalue on `openUnitDisk`.
* `CylinderSpectrum.besselJNatZero_zero_one_le`,
  `CylinderSpectrum.eq_zero_of_forall_integral_cos_sin_eq_zero`: Bessel zero monotonicity and
  periodic trigonometric completeness helper lemmas.
-/

@[expose] public section

noncomputable section

namespace CylinderSpectrum

open Bornology Filter InnerProductSpace Laplacian _root_.MeasureTheory Metric Set
  TauCeti TauCeti.PDE TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Real Topology

/-! ### 1. Open Planar Disks -/

section DiskDefinitions

/-- The open planar disk $D_{R_1} = B_{R_1}(0) \subset \mathbb{R}^2$. -/
def openDisk (R₁ : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 R₁, Metric.isOpen_ball⟩

/-- Definitional unfolding of `CylinderSpectrum.openDisk`. -/
lemma openDisk_def (R₁ : ℝ) :
    openDisk R₁ = ⟨Metric.ball 0 R₁, Metric.isOpen_ball⟩ := rfl

/-- Membership characterization for `CylinderSpectrum.openDisk`. -/
@[simp, grind =]
theorem mem_openDisk {R₁ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ openDisk R₁ ↔ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₁ := Iff.rfl

/-- Set coercion of `CylinderSpectrum.openDisk`. -/
@[simp]
theorem coe_openDisk (R₁ : ℝ) :
    (openDisk R₁ : Set (EuclideanSpace ℝ (Fin 2))) = Metric.ball 0 R₁ := rfl

/-- The radius-1 planar disk `CylinderSpectrum.openDisk 1` equals `TauCeti.PDE.openUnitDisk`. -/
@[simp]
theorem openDisk_one : openDisk 1 = openUnitDisk := by
  ext p; simp

end DiskDefinitions

/-! ### 2. Angular Fourier Projections, Bessel ODE, and Trace Bound on the Unit Disk -/

section UnitDiskBessel

private lemma integral_mul_sq_le_integral_sq_mul_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  have h1 := pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)) 2
  rw [sq_abs, mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at h1
  have h_eq (u v : α → ℝ) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
      ⟪hu.toLp u, hv.toLp v⟫_ℝ = ∫ x, u x * v x ∂μ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hux hvx
    rw [hux, hvx, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [h_eq f g hf hg, h_eq f f hf hf, h_eq g g hg hg] at h1
  simpa only [sq] using h1

private def angProj (g : EuclideanSpace ℝ (Fin 2) → ℝ) (w : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * π), g (polarVec2D r θ) * w θ

private def radialRayCLM (θ : ℝ) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (polarUnitVec θ)

private lemma radialRayCLM_apply (θ r : ℝ) : radialRayCLM θ r = polarVec2D r θ := by
  ext i; fin_cases i <;> simp [radialRayCLM, polarVec2D_def, polarUnitVec_def]

private lemma norm_radialRayCLM_le (θ : ℝ) : ‖radialRayCLM θ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by
    rw [radialRayCLM_apply, norm_polarVec2D, one_mul, Real.norm_eq_abs]

private lemma radialRayCLM_mem_openUnitDisk {θ r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    radialRayCLM θ r ∈ (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [coe_openUnitDisk, mem_ball_zero_iff, radialRayCLM_apply, norm_polarVec2D]
  exact abs_lt.mpr hr

private lemma iteratedFDeriv_polar_mul {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))))
    (w : ℝ → ℝ) {s : Set ℝ} (hs : s ⊆ Ioo (-1) 1) (hs_open : IsOpen s)
    {θ r : ℝ} (hr : r ∈ s) (k : ℕ) :
    iteratedFDeriv ℝ k (fun t ↦ g (polarVec2D t θ) * w θ) r =
      w θ • ((iteratedFDeriv ℝ k g (polarVec2D r θ)).compContinuousLinearMap
        (fun _ ↦ radialRayCLM θ)) := by
  have hpre :
      (radialRayCLM θ) ⁻¹' (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) = Ioo (-1) 1 := by
    ext t; simp [radialRayCLM_apply, coe_openUnitDisk, norm_polarVec2D, abs_lt]
  have hsub_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun t ↦ g (polarVec2D t θ)) s :=
    ((hg.comp_continuousLinearMap (radialRayCLM θ)).mono fun t ht ↦
      radialRayCLM_mem_openUnitDisk (hs ht)).congr fun t _ ↦ by
        rw [Function.comp_apply, radialRayCLM_apply]
  have hw := (radialRayCLM θ).iteratedFDerivWithin_comp_right hg isOpen_ball.uniqueDiffOn
    (by rw [hpre]; exact isOpen_Ioo.uniqueDiffOn) (radialRayCLM_mem_openUnitDisk (hs hr))
    (by simp : (k : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  have hmul_smul : (fun t ↦ g (polarVec2D t θ) * w θ) = w θ • (fun t ↦ g (polarVec2D t θ)) :=
    funext fun t ↦ mul_comm _ _
  rw [hmul_smul,
    iteratedFDeriv_const_smul_apply ((hsub_cd.contDiffAt (hs_open.mem_nhds hr)).of_le (by simp)),
    show (fun t ↦ g (polarVec2D t θ)) = g ∘ radialRayCLM θ from
      funext fun t ↦ by rw [Function.comp_apply, radialRayCLM_apply],
    ← radialRayCLM_apply θ r, ← iteratedFDerivWithin_of_isOpen k isOpen_Ioo (hs hr), ← hpre]
  rw [coe_openUnitDisk] at hw
  rw [← iteratedFDerivWithin_of_isOpen k isOpen_ball (radialRayCLM_mem_openUnitDisk (hs hr)),
    coe_openUnitDisk, hw]

private lemma analyticOnNhd_angProj {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : AnalyticOnNhd ℝ g (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))))
    {w : ℝ → ℝ} (hw : Continuous w) :
    AnalyticOnNhd ℝ (angProj g w) (Ioo (-1) 1) := by
  intro r₀ hr₀
  have hloc : ∀ θ ∈ Icc (0 : ℝ) (2 * π), ∃ ρ > 0, ∃ C ≥ 0, ∃ B ≥ 1,
      ∀ k : ℕ, ∀ x ∈ ball (polarVec2D r₀ θ) ρ,
        ‖iteratedFDeriv ℝ k g x‖ ≤ C * B ^ k * (k.factorial : ℝ) := fun θ _ ↦
    exists_norm_iteratedFDeriv_le_factorial_of_analyticAt (hg _ (by
      rw [coe_openUnitDisk, mem_ball_zero_iff, norm_polarVec2D]; exact abs_lt.mpr hr₀))
  choose ρ hρ C hC B hB hbd using hloc
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover
    (fun θ : Icc (0 : ℝ) (2 * π) ↦
      (polarVec2D r₀) ⁻¹' ball (polarVec2D r₀ θ.1) (ρ θ.1 θ.2 / 2))
    (fun θ ↦ isOpen_ball.preimage (continuous_polarVec2D_right r₀))
    fun θ hθ ↦ Set.mem_iUnion.mpr ⟨⟨θ, hθ⟩, mem_ball_self (half_pos (hρ θ hθ))⟩
  have hFne : F.Nonempty := by
    obtain ⟨i, hi, _⟩ := Set.mem_iUnion₂.mp (hF ⟨le_rfl, Real.two_pi_pos.le⟩); exact ⟨i, hi⟩
  let ρmin : ℝ := F.inf' hFne fun i ↦ ρ i.1 i.2 / 2
  let r₁ : ℝ := min ((1 - |r₀|) / 2) ρmin
  have hρmin : 0 < ρmin := (Finset.lt_inf'_iff hFne).mpr fun i _ ↦ half_pos (hρ i.1 i.2)
  have hr₁ : 0 < r₁ := lt_min (half_pos (sub_pos.mpr (abs_lt.mpr hr₀))) hρmin
  let C₀ : ℝ := ∑ i ∈ F, C i.1 i.2
  let B₀ : ℝ := 1 + ∑ i ∈ F, B i.1 i.2
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun i _ ↦ hC i.1 i.2
  have hB₀ : 1 ≤ B₀ := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ by linarith [hB i.1 i.2])
  have hg_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) g (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) :=
    hg.contDiffOn isOpen_ball.uniqueDiffOn
  let Y := Icc (0 : ℝ) (2 * π)
  let μ : Measure Y := volume.comap ((↑) : Y → ℝ)
  have hvol : μ univ = ENNReal.ofReal (2 * π) := by
    rw [Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun s hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs) _
      MeasurableSet.univ, Set.image_univ, Subtype.range_coe, Real.volume_Icc, sub_zero]
  have : IsFiniteMeasure μ := ⟨by rw [hvol]; exact ENNReal.ofReal_lt_top⟩
  let f : Y → ℝ → ℝ := fun θ r ↦ g (polarVec2D r θ.1) * w θ.1
  have hball_sub : ball r₀ r₁ ⊆ Ioo (-1) 1 := fun r hr ↦ by
    rw [mem_ball, Real.dist_eq] at hr
    have h1 : |r| ≤ |r₀| + |r - r₀| := by
      simpa [sub_add_cancel] using abs_add_le (r - r₀) r₀ |>.trans_eq (add_comm _ _)
    exact abs_lt.mp (by linarith [abs_lt.mpr hr₀, hr.trans_le (min_le_left _ _)])
  have hf_cd : ∀ θ : Y, ContDiffOn ℝ (∞ : WithTop ℕ∞) (f θ) (ball r₀ r₁) := fun θ ↦
    (((hg_cd.comp_continuousLinearMap (radialRayCLM θ.1)).mono fun r hr ↦
      radialRayCLM_mem_openUnitDisk (hball_sub hr)).congr fun r _ ↦ by
        rw [Function.comp_apply, radialRayCLM_apply]).mul contDiffOn_const
  have hjets : ∀ k : ℕ, ContinuousOn (fun p : Y × ℝ ↦ iteratedFDeriv ℝ k (f p.1) p.2)
      (univ ×ˢ ball r₀ r₁) := fun k ↦ by
    have hray : Continuous radialRayCLM :=
      (ContinuousLinearMap.smulRightL ℝ ℝ (EuclideanSpace ℝ (Fin 2))
        (1 : ℝ →L[ℝ] ℝ)).continuous.comp
        (contDiff_polarUnitVec (n := (∞ : WithTop ℕ∞))).continuous
    have hL_cont : Continuous (fun p : Y × ℝ ↦
        ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
          ℝ (fun _ : Fin k ↦ ℝ) (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin 2)) ℝ
          (fun _ ↦ radialRayCLM p.1.1)) :=
      ((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
        ℝ (fun _ : Fin k ↦ ℝ) (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin 2)) ℝ).cont.comp
        (continuous_pi fun _ ↦ continuous_id)).comp
        (hray.comp (continuous_subtype_val.comp continuous_fst))
    have hg_k : ContinuousOn (iteratedFDeriv ℝ k g)
        (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) :=
      (hg_cd.continuousOn_iteratedFDerivWithin (by simp : (k : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
        isOpen_ball.uniqueDiffOn).congr fun x hx ↦
          (iteratedFDerivWithin_of_isOpen k isOpen_ball hx).symm
    have hg_pol : ContinuousOn (fun p : Y × ℝ ↦ iteratedFDeriv ℝ k g (polarVec2D p.2 p.1.1))
        (univ ×ˢ ball r₀ r₁) :=
      hg_k.comp (continuous_polarVec2D.comp
        (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))).continuousOn
        fun p hp ↦ by
          rw [coe_openUnitDisk, mem_ball_zero_iff, norm_polarVec2D]
          exact abs_lt.mpr (hball_sub hp.2)
    refine ((hw.comp (continuous_subtype_val.comp continuous_fst)).continuousOn.smul
      (hL_cont.continuousOn.clm_apply hg_pol)).congr fun p hp ↦ ?_
    rw [iteratedFDeriv_polar_mul hg_cd w hball_sub isOpen_ball hp.2 k]; rfl
  obtain ⟨M_w, hM_w⟩ := isCompact_Icc.exists_bound_of_continuousOn hw.continuousOn
  have hang_eq : angProj g w = fun r ↦ ∫ θ : Y, f θ r ∂μ := funext fun r ↦ by
    rw [angProj, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      ← integral_Icc_eq_integral_Ioc, ← integral_subtype_comap measurableSet_Icc]
  refine analyticAt_of_norm_iteratedFDeriv_le_factorial hr₁
    (by positivity : 0 ≤ (max M_w 0) * (2 * π) * C₀) (A := B₀) (by positivity)
    (hang_eq ▸ contDiffOn_integral_of_continuous_jets (μ := μ) isOpen_ball hf_cd hjets)
    fun k r hr ↦ ?_
  rw [hang_eq, iteratedFDeriv_integral_of_continuous_jets (μ := μ) isOpen_ball hf_cd hjets k hr]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ θ : Y, ‖iteratedFDeriv ℝ k (f θ) r‖ ≤
      (max M_w 0) * C₀ * B₀ ^ k * (k.factorial : ℝ) := fun θ ↦ by
    rw [iteratedFDeriv_polar_mul hg_cd w hball_sub isOpen_ball hr k, norm_smul, Real.norm_eq_abs]
    have hw_le : |w θ.1| ≤ max M_w 0 := (hM_w θ.1 θ.2).trans (le_max_left _ _)
    have hcomp_le : ‖(iteratedFDeriv ℝ k g (polarVec2D r θ.1)).compContinuousLinearMap
        (fun _ ↦ radialRayCLM θ.1)‖ ≤ ‖iteratedFDeriv ℝ k g (polarVec2D r θ.1)‖ := by
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
      refine ((iteratedFDeriv ℝ k g (polarVec2D r θ.1)).le_opNorm _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      gcongr with i
      exact ((radialRayCLM θ.1).le_opNorm (v i)).trans
        (mul_le_mul_of_nonneg_right (norm_radialRayCLM_le θ.1) (norm_nonneg (v i)) |>.trans_eq
          (one_mul _))
    obtain ⟨i, hiF, hiθ⟩ := Set.mem_iUnion₂.mp (hF θ.2)
    have hball_i : polarVec2D r θ.1 ∈ ball (polarVec2D r₀ i.1) (ρ i.1 i.2) := by
      have hd1 : dist (polarVec2D r θ.1) (polarVec2D r₀ θ.1) < ρ i.1 i.2 / 2 := by
        rw [dist_eq_norm, show polarVec2D r θ.1 - polarVec2D r₀ θ.1 = polarVec2D (r - r₀) θ.1 by
          ext j; fin_cases j <;> simp [polarVec2D_def] <;> ring, norm_polarVec2D]
        rw [mem_ball, Real.dist_eq] at hr
        exact hr.trans_le ((min_le_right _ _).trans (Finset.inf'_le _ hiF))
      have hd2 : dist (polarVec2D r₀ θ.1) (polarVec2D r₀ i.1) < ρ i.1 i.2 / 2 := hiθ
      exact (dist_triangle _ (polarVec2D r₀ θ.1) _).trans_lt (by linarith)
    have hC_le : C i.1 i.2 ≤ C₀ := Finset.single_le_sum (fun j _ ↦ hC j.1 j.2) hiF
    have hB_le : B i.1 i.2 ≤ B₀ := (Finset.single_le_sum
      (f := fun j : Icc (0 : ℝ) (2 * π) ↦ B j.1 j.2)
      (fun j _ ↦ by linarith [hB j.1 j.2]) hiF).trans (le_add_of_nonneg_left zero_le_one)
    have hB_nn : 0 ≤ B i.1 i.2 := by linarith [hB i.1 i.2]
    have hg_le : ‖iteratedFDeriv ℝ k g (polarVec2D r θ.1)‖ ≤ C₀ * B₀ ^ k * (k.factorial : ℝ) :=
      (hbd i.1 i.2 k _ hball_i).trans (by gcongr)
    calc |w θ.1| * ‖(iteratedFDeriv ℝ k g (polarVec2D r θ.1)).compContinuousLinearMap
            (fun _ ↦ radialRayCLM θ.1)‖
        ≤ (max M_w 0) * ‖iteratedFDeriv ℝ k g (polarVec2D r θ.1)‖ :=
          mul_le_mul hw_le hcomp_le (norm_nonneg _) (le_max_right _ _)
      _ ≤ (max M_w 0) * (C₀ * B₀ ^ k * (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hg_le (le_max_right _ _)
      _ = (max M_w 0) * C₀ * B₀ ^ k * (k.factorial : ℝ) := by ring
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
    (integrable_const _) (ae_of_all _ hpt)).trans ?_
  rw [integral_const, smul_eq_mul, Measure.real, hvol, ENNReal.toReal_ofReal Real.two_pi_pos.le]
  exact le_of_eq (by ring)

private lemma polarVec2D_eq_smul_polarUnitVec (r θ : ℝ) :
    polarVec2D r θ = r • polarUnitVec θ := by
  ext i; fin_cases i <;> simp [polarVec2D_def, polarUnitVec_def]

private lemma hasDerivAt_polarVec2D_left (r θ : ℝ) :
    HasDerivAt (fun x ↦ polarVec2D x θ) (polarUnitVec θ) r := by
  rw [show (fun x ↦ polarVec2D x θ) = fun x ↦ x • polarUnitVec θ from
    funext fun x ↦ polarVec2D_eq_smul_polarUnitVec x θ]
  convert (hasDerivAt_id' r).smul_const (polarUnitVec θ) using 1
  rw [one_smul]

private lemma bessel_ode_angProj {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) g (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))))
    {s : ℝ} (hΔ : ∀ p ∈ (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))), Δ g p = -s ^ 2 * g p)
    {w : ℝ → ℝ} (hw_cd : ContDiff ℝ (∞ : WithTop ℕ∞) w)
    (hw_per : Function.Periodic w (2 * π)) {k : ℕ}
    (hw_ode : ∀ θ : ℝ, deriv (deriv w) θ = -(k : ℝ) ^ 2 * w θ)
    {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    r ^ 2 * deriv (deriv (angProj g w)) r + r * deriv (angProj g w) r +
      (s ^ 2 * r ^ 2 - (k : ℝ) ^ 2) * angProj g w r = 0 := by
  let U₂ : Set (ℝ × ℝ) := Ioo (-1) 1 ×ˢ univ
  have hU₂ : IsOpen U₂ := isOpen_Ioo.prod isOpen_univ
  have hpol_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ polarVec2D p.1 p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ polarVec2D p.1 p.2) = fun p ↦ p.1 • polarUnitVec p.2 from
      funext fun p ↦ polarVec2D_eq_smul_polarUnitVec p.1 p.2]
    exact contDiff_fst.smul ((contDiff_polarUnitVec (n := (∞ : WithTop ℕ∞))).comp contDiff_snd)
  have hmap : MapsTo (fun p : ℝ × ℝ ↦ polarVec2D p.1 p.2) U₂
      (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) := fun p hp ↦ by
    rw [coe_openUnitDisk, mem_ball_zero_iff, norm_polarVec2D]; exact abs_lt.mpr hp.1
  let G : ℝ × ℝ → ℝ := fun p ↦ g (polarVec2D p.1 p.2) * w p.2
  have hG_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) G U₂ :=
    (hg_cd.comp hpol_cd.contDiffOn hmap).mul (hw_cd.comp contDiff_snd).contDiffOn
  let G₁ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ g (polarVec2D p.1 p.2) (polarUnitVec p.2) * w p.2
  have hG₁_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) G₁ U₂ :=
    (((hg_cd.fderiv_of_isOpen isOpen_ball (by simp)).comp hpol_cd.contDiffOn hmap).clm_apply
      ((contDiff_polarUnitVec (n := (∞ : WithTop ℕ∞))).comp contDiff_snd).contDiffOn).mul
      (hw_cd.comp contDiff_snd).contDiffOn
  have hG₁_deriv (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) (θ : ℝ) :
      fderiv ℝ G (t, θ) (1, 0) = G₁ (t, θ) := by
    have hpt : (t, θ) ∈ U₂ := ⟨ht, trivial⟩
    have hfd_g := ((hg_cd.differentiableOn (by simp) _ (hmap hpt)).differentiableAt
      (isOpen_ball.mem_nhds (hmap hpt))).hasFDerivAt
    have hfd_G := (hfd_g.comp_hasDerivAt t (hasDerivAt_polarVec2D_left t θ)).mul_const (w θ)
    have hG_at := ((hG_cd.differentiableOn (by simp) (t, θ) hpt).differentiableAt
      (hU₂.mem_nhds hpt)).hasFDerivAt
    have hfd_G' : HasDerivAt (G ∘ fun x ↦ (x, θ)) (G₁ (t, θ)) t := hfd_G
    exact (hG_at.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t θ))).unique
      hfd_G'
  have hG₂_deriv (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) (θ : ℝ) :
      fderiv ℝ G₁ (t, θ) (1, 0) =
        iteratedFDeriv ℝ 2 g (polarVec2D t θ) ![polarUnitVec θ, polarUnitVec θ] * w θ := by
    have hpt : (t, θ) ∈ U₂ := ⟨ht, trivial⟩
    have hg2 : DifferentiableAt ℝ (fderiv ℝ g) (polarVec2D t θ) :=
      ((hg_cd.fderiv_of_isOpen isOpen_ball
          (by simp : (1 : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))).differentiableOn
        one_ne_zero _ (hmap hpt)).differentiableAt (isOpen_ball.mem_nhds (hmap hpt))
    have hfd_f := (hg2.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_polarVec2D_left t θ)).clm_apply
      (hasDerivAt_const t (polarUnitVec θ))
    have hfd_G₁ : HasDerivAt (G₁ ∘ fun x ↦ (x, θ))
        (iteratedFDeriv ℝ 2 g (polarVec2D t θ) ![polarUnitVec θ, polarUnitVec θ] * w θ) t := by
      change HasDerivAt (fun y ↦ fderiv ℝ g (polarVec2D y θ) (polarUnitVec θ) * w θ) _ t
      refine (hfd_f.mul_const (w θ)).congr_deriv ?_
      simp [iteratedFDeriv_two_apply]
    have hG₁_at := ((hG₁_cd.differentiableOn (by simp) (t, θ) hpt).differentiableAt
      (hU₂.mem_nhds hpt)).hasFDerivAt
    exact (hG₁_at.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t θ))).unique
      hfd_G₁
  have hderiv1 : ∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (angProj g w) (∫ θ in (0 : ℝ)..(2 * π), G₁ (t, θ)) t := fun t ht ↦
    ((hasDerivAt_intervalIntegral_of_contDiffOn hU₂ (hG_cd.of_le (by norm_num))
      (fun p hp ↦ ⟨hp.1.symm ▸ ht, trivial⟩)).2).congr_deriv
      (intervalIntegral.integral_congr fun θ _ ↦ hG₁_deriv t ht θ)
  have hparam2 := hasDerivAt_intervalIntegral_of_contDiffOn (a := 0) (b := 2 * π) hU₂
    (hG₁_cd.of_le (by norm_num)) (fun p hp ↦ ⟨hp.1.symm ▸ hr, trivial⟩)
  have hderiv2 : HasDerivAt (deriv (angProj g w))
      (∫ θ in (0 : ℝ)..(2 * π),
        iteratedFDeriv ℝ 2 g (polarVec2D r θ) ![polarUnitVec θ, polarUnitVec θ] * w θ) r := by
    have hev : deriv (angProj g w) =ᶠ[𝓝 r] fun t ↦ ∫ θ in (0 : ℝ)..(2 * π), G₁ (t, θ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht using (hderiv1 t ht).deriv
    exact (hparam2.2.congr_of_eventuallyEq hev).congr_deriv
      (intervalIntegral.integral_congr fun θ _ ↦ hG₂_deriv r hr θ)
  let h : ℝ → ℝ := fun θ ↦ g (polarVec2D r θ)
  let h' : ℝ → ℝ := fun θ ↦ fderiv ℝ g (polarVec2D r θ) (r • polarTanVec θ)
  let h'' : ℝ → ℝ := fun θ ↦
    r ^ 2 * iteratedFDeriv ℝ 2 g (polarVec2D r θ) ![polarTanVec θ, polarTanVec θ] -
      r * fderiv ℝ g (polarVec2D r θ) (polarUnitVec θ)
  have hh_deriv (θ : ℝ) : HasDerivAt h (h' θ) θ := by
    have hpt : polarVec2D r θ ∈ (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) :=
      hmap (x := (r, θ)) ⟨hr, trivial⟩
    have hfd_g := ((hg_cd.differentiableOn (by simp) _ hpt).differentiableAt
      (isOpen_ball.mem_nhds hpt)).hasFDerivAt
    have hcurve : HasDerivAt (fun φ ↦ polarVec2D r φ) (r • polarTanVec θ) θ := by
      rw [show (fun φ ↦ polarVec2D r φ) = fun φ ↦ r • polarUnitVec φ from
        funext fun φ ↦ polarVec2D_eq_smul_polarUnitVec r φ]
      exact (hasDerivAt_polarUnitVec θ).const_smul r
    exact hfd_g.comp_hasDerivAt θ hcurve
  have hh'_deriv (θ : ℝ) : HasDerivAt h' (h'' θ) θ := by
    have hpt : polarVec2D r θ ∈ (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) :=
      hmap (x := (r, θ)) ⟨hr, trivial⟩
    have hg2 : DifferentiableAt ℝ (fderiv ℝ g) (polarVec2D r θ) :=
      ((hg_cd.fderiv_of_isOpen isOpen_ball
          (by simp : (1 : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))).differentiableOn
        one_ne_zero _ hpt).differentiableAt (isOpen_ball.mem_nhds hpt)
    have hcurve : HasDerivAt (fun φ ↦ polarVec2D r φ) (r • polarTanVec θ) θ := by
      rw [show (fun φ ↦ polarVec2D r φ) = fun φ ↦ r • polarUnitVec φ from
        funext fun φ ↦ polarVec2D_eq_smul_polarUnitVec r φ]
      exact (hasDerivAt_polarUnitVec θ).const_smul r
    have htan : HasDerivAt (fun φ ↦ r • polarTanVec φ) (-r • polarUnitVec θ) θ := by
      convert (hasDerivAt_polarTanVec θ).const_smul r using 1; rw [neg_smul, smul_neg]
    refine ((hg2.hasFDerivAt.comp_hasDerivAt θ hcurve).clm_apply htan).congr_deriv ?_
    have hbil : fderiv ℝ (fderiv ℝ g) (polarVec2D r θ) (r • polarTanVec θ) (r • polarTanVec θ) =
        r ^ 2 * iteratedFDeriv ℝ 2 g (polarVec2D r θ) ![polarTanVec θ, polarTanVec θ] := by
      simp only [map_smul, smul_apply, smul_eq_mul, iteratedFDeriv_two_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    dsimp only [h'', Function.comp_apply]
    rw [hbil, neg_smul, map_neg, map_smul, smul_eq_mul]; ring
  have hh_per : Function.Periodic h (2 * π) := fun θ ↦ by simp [h, periodic_polarVec2D r θ]
  have hh'_per : Function.Periodic h' (2 * π) := fun θ ↦ by
    simp [h', periodic_polarVec2D r θ, polarTanVec_def, Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hw'_per : Function.Periodic (deriv w) (2 * π) := fun θ ↦ by
    have h2 : deriv (w ∘ fun φ ↦ φ + 2 * π) θ = deriv w (θ + 2 * π) := by
      simpa using (((hw_cd.differentiable (by simp) (θ + 2 * π)).hasDerivAt.comp θ
        ((hasDerivAt_id' θ).add_const (2 * π)))).deriv
    change deriv (fun φ ↦ w (φ + 2 * π)) θ = _ at h2
    rw [← h2, funext hw_per]
  have hcont_h'' : Continuous h'' := by
    have heq : h'' = fun θ ↦ deriv h' θ := funext fun θ ↦ (hh'_deriv θ).deriv.symm
    have hpol_r : ContDiff ℝ 1 (fun θ ↦ polarVec2D r θ) :=
      (hpol_cd.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
    have hh'_cd : ContDiff ℝ 1 h' :=
      ((hg_cd.fderiv_of_isOpen isOpen_ball
          (by simp : (1 : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))).comp_contDiff
        hpol_r (fun θ ↦ hmap (x := (r, θ)) ⟨hr, trivial⟩)).clm_apply
        ((contDiff_const (c := r)).smul (contDiff_polarTanVec (n := 1)))
    simpa [← heq] using (hh'_cd.continuous_deriv le_rfl)
  have hibp1 : ∫ θ in (0 : ℝ)..(2 * π), h'' θ * w θ =
      - ∫ θ in (0 : ℝ)..(2 * π), h' θ * deriv w θ := by
    have h0 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 2 * π)
      (u := w) (v := h') (u' := deriv w) (v' := h'')
      (fun θ _ ↦ (hw_cd.differentiable (by simp) θ).hasDerivAt) (fun θ _ ↦ hh'_deriv θ)
      ((hw_cd.continuous_deriv (by simp)).intervalIntegrable _ _) (hcont_h''.intervalIntegrable _ _)
    rw [show w (2 * π) = w 0 by simpa using hw_per 0,
      show h' (2 * π) = h' 0 by simpa using hh'_per 0, sub_self, zero_sub] at h0
    calc ∫ θ in (0 : ℝ)..(2 * π), h'' θ * w θ
        = ∫ θ in (0 : ℝ)..(2 * π), w θ * h'' θ :=
          intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
      _ = - ∫ θ in (0 : ℝ)..(2 * π), deriv w θ * h' θ := h0
      _ = - ∫ θ in (0 : ℝ)..(2 * π), h' θ * deriv w θ :=
          congrArg Neg.neg (intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _)
  have hibp2 : ∫ θ in (0 : ℝ)..(2 * π), h' θ * deriv w θ = (k : ℝ) ^ 2 * angProj g w r := by
    have hw_d2 (θ : ℝ) : HasDerivAt (deriv w) (-(k : ℝ) ^ 2 * w θ) θ := by
      rw [← hw_ode θ]
      have hw' : ContDiff ℝ 1 (deriv w) :=
        (hw_cd.of_le (by simp : (1 + 1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).deriv'
      exact (hw'.differentiable one_ne_zero θ).hasDerivAt
    have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 2 * π)
      (u := deriv w) (v := h) (u' := fun θ ↦ -(k : ℝ) ^ 2 * w θ) (v' := h')
      (fun θ _ ↦ hw_d2 θ) (fun θ _ ↦ hh_deriv θ)
      ((by fun_prop : Continuous fun θ ↦ -(k : ℝ) ^ 2 * w θ).intervalIntegrable _ _)
      ((continuous_iff_continuousAt.mpr fun θ ↦ (hh'_deriv θ).continuousAt).intervalIntegrable _ _)
    rw [show deriv w (2 * π) = deriv w 0 by simpa using hw'_per 0,
      show h (2 * π) = h 0 by simpa using hh_per 0, sub_self, zero_sub] at h2
    have hmul :
        ∫ θ in (0 : ℝ)..(2 * π), (-(k : ℝ) ^ 2 * w θ) * h θ = -(k : ℝ) ^ 2 * angProj g w r := by
      simp_rw [mul_assoc]
      rw [intervalIntegral.integral_const_mul]
      congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ mul_comm _ _
    calc ∫ θ in (0 : ℝ)..(2 * π), h' θ * deriv w θ
        = ∫ θ in (0 : ℝ)..(2 * π), deriv w θ * h' θ :=
          intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
      _ = - ∫ θ in (0 : ℝ)..(2 * π), (-(k : ℝ) ^ 2 * w θ) * h θ := h2
      _ = (k : ℝ) ^ 2 * angProj g w r := by rw [hmul]; ring
  have hθ_int : ∫ θ in (0 : ℝ)..(2 * π), h'' θ * w θ = -(k : ℝ) ^ 2 * angProj g w r := by
    rw [hibp1, hibp2]; ring
  have hi1 : IntervalIntegrable
      (fun θ ↦ iteratedFDeriv ℝ 2 g (polarVec2D r θ) ![polarUnitVec θ, polarUnitVec θ] * w θ)
      volume 0 (2 * π) :=
    hparam2.1.congr_ae (ae_of_all _ fun θ ↦ hG₂_deriv r hr θ)
  have hi2 : IntervalIntegrable (fun θ ↦ G₁ (r, θ)) volume 0 (2 * π) :=
    (continuousOn_univ.mp (hG₁_cd.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun θ _ ↦ ⟨hr, trivial⟩)).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun θ ↦ h'' θ * w θ) volume 0 (2 * π) :=
    (hcont_h''.mul hw_cd.continuous).intervalIntegrable _ _
  have hsum_int :
      ∫ θ in (0 : ℝ)..(2 * π),
        (r ^ 2 * (iteratedFDeriv ℝ 2 g (polarVec2D r θ) ![polarUnitVec θ, polarUnitVec θ] * w θ) +
          r * G₁ (r, θ) + h'' θ * w θ) =
      r ^ 2 * deriv (deriv (angProj g w)) r + r * deriv (angProj g w) r -
        (k : ℝ) ^ 2 * angProj g w r := by
    rw [intervalIntegral.integral_add ((hi1.const_mul _).add (hi2.const_mul _)) hi3,
      intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← hderiv2.deriv, ← (hderiv1 r hr).deriv, hθ_int]
    ring
  have hpt_eq : ∀ θ : ℝ,
      r ^ 2 * (iteratedFDeriv ℝ 2 g (polarVec2D r θ) ![polarUnitVec θ, polarUnitVec θ] * w θ) +
          r * G₁ (r, θ) + h'' θ * w θ =
        -s ^ 2 * r ^ 2 * (g (polarVec2D r θ) * w θ) := fun θ ↦ by
    have hlap := hΔ (polarVec2D r θ) (hmap (x := (r, θ)) ⟨hr, trivial⟩)
    rw [laplacian_eq_iteratedFDeriv_polarFrame g θ (polarVec2D r θ)] at hlap
    dsimp only [G₁, h'']
    linear_combination r ^ 2 * w θ * hlap
  simp_rw [hpt_eq, intervalIntegral.integral_const_mul] at hsum_int
  change -s ^ 2 * r ^ 2 * angProj g w r = _ at hsum_int
  linarith

private lemma exists_eq_mul_besselJ_of_angProj {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_an : AnalyticOnNhd ℝ g (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))))
    {s : ℝ} (hs : 0 < s)
    (hΔ : ∀ p ∈ (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))), Δ g p = -s ^ 2 * g p)
    {w : ℝ → ℝ} (hw_cd : ContDiff ℝ (∞ : WithTop ℕ∞) w)
    (hw_per : Function.Periodic w (2 * π)) {k : ℕ}
    (hw_ode : ∀ θ : ℝ, deriv (deriv w) θ = -(k : ℝ) ^ 2 * w θ) :
    ∃ α : ℝ, ∀ r ∈ Ioo (-1 : ℝ) 1, angProj g w r = α * Real.besselJ (k : ℝ) (s * r) := by
  have hg_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) g (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) :=
    hg_an.contDiffOn isOpen_ball.uniqueDiffOn
  let y : ℝ → ℝ := angProj g w
  let v : ℝ → ℝ := fun r ↦ Real.besselJ (k : ℝ) (s * r)
  have hy_an : AnalyticOnNhd ℝ y (Ioo (-1) 1) := analyticOnNhd_angProj hg_an hw_cd.continuous
  have hy_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) y (Ioo (-1) 1) :=
    hy_an.contDiffOn isOpen_Ioo.uniqueDiffOn
  have hv_an : AnalyticOnNhd ℝ v univ := fun r _ ↦
    (Real.analyticAt_besselJ_natCast k (s * r)).comp_of_eq
      ((s • ContinuousLinearMap.id ℝ ℝ).analyticAt r) rfl
  have hv_cd : ContDiff ℝ (∞ : WithTop ℕ∞) v := hv_an.contDiff
  have hy_ode : ∀ r ∈ Ioo (-1 : ℝ) 1,
      r ^ 2 * deriv (deriv y) r + r * deriv y r + (s ^ 2 * r ^ 2 - (k : ℝ) ^ 2) * y r = 0 :=
    fun r hr ↦ bessel_ode_angProj hg_cd hΔ hw_cd hw_per hw_ode hr
  have hv_ode : ∀ r : ℝ,
      r ^ 2 * deriv (deriv v) r + r * deriv v r + (s ^ 2 * r ^ 2 - (k : ℝ) ^ 2) * v r = 0 := by
    intro r
    have ho := Real.sq_mul_deriv_deriv_besselJ_int_add (k : ℤ) (s * r)
    have hv1 : deriv v r = s * deriv (Real.besselJ (k : ℝ)) (s * r) :=
      (Real.hasDerivAt_besselJ_natCast_mul k s r).deriv
    have hv2 : deriv (deriv v) r = s ^ 2 * deriv (deriv (Real.besselJ (k : ℝ))) (s * r) :=
      (Real.hasDerivAt_deriv_besselJ_natCast_mul k s r).deriv
    rw [Int.cast_natCast] at ho
    have h1 : (s * r) ^ 2 * deriv (deriv (Real.besselJ (k : ℝ))) (s * r) =
        r ^ 2 * deriv (deriv v) r := by rw [hv2]; ring
    have h2 : s * r * deriv (Real.besselJ (k : ℝ)) (s * r) = r * deriv v r := by rw [hv1]; ring
    rw [h1, h2] at ho
    dsimp only [v]
    convert ho using 2; ring
  let W : ℝ → ℝ := fun r ↦ r * (deriv y r * v r - y r * deriv v r)
  have hy1 : DifferentiableOn ℝ y (Ioo (-1) 1) := hy_cd.differentiableOn (by simp)
  have hy2 : DifferentiableOn ℝ (deriv y) (Ioo (-1) 1) := fun r hr ↦ by
    have hfd : DifferentiableAt ℝ (fderiv ℝ y) r :=
      ((hy_cd.fderiv_of_isOpen isOpen_Ioo (by simp)).differentiableOn one_ne_zero r hr
        ).differentiableAt (isOpen_Ioo.mem_nhds hr)
    have h1 : deriv y = fun t ↦ fderiv ℝ y t 1 := funext fun t ↦ by simp [fderiv_eq_smul_deriv]
    exact (h1 ▸ (hfd.clm_apply (differentiableAt_const 1))).differentiableWithinAt
  have hv1_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (deriv v) := hv_cd.deriv'
  have hW_deriv : ∀ r ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt W (deriv y r * v r - y r * deriv v r +
        r * (deriv (deriv y) r * v r - y r * deriv (deriv v) r)) r := fun r hr ↦ by
    have hd_y := ((hy1 r hr).differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
    have hd_y' := ((hy2 r hr).differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
    have hd_v := (hv_cd.differentiable (by simp) r).hasDerivAt
    have hd_v' := (hv1_cd.differentiable (by simp) r).hasDerivAt
    refine ((hasDerivAt_id' r).mul ((hd_y'.mul hd_v).sub (hd_y.mul hd_v'))).congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply]; ring
  have hW_zero_on : ∀ r ∈ Ioo (0 : ℝ) 1, deriv W r = 0 := fun r hr ↦ by
    have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    rw [(hW_deriv r hr').deriv]
    have hkey : (r ^ 2 * deriv (deriv y) r + r * deriv y r) * v r -
        y r * (r ^ 2 * deriv (deriv v) r + r * deriv v r) = 0 := by
      have h1 := hy_ode r hr'; have h2 := hv_ode r
      linear_combination v r * h1 - y r * h2
    exact (mul_eq_zero.mp (by linear_combination hkey)).resolve_left hr.1.ne'
  have hW_eq_zero : ∀ r ∈ Ioo (0 : ℝ) 1, W r = 0 := fun r hr ↦ by
    have hcont_W : ContinuousOn W (Icc 0 r) := fun t ht ↦
      (hW_deriv t ⟨by linarith [ht.1], ht.2.trans_lt hr.2⟩).continuousAt.continuousWithinAt
    have hdiff_W : DifferentiableOn ℝ W (interior (Icc 0 r)) := fun t ht ↦ by
      rw [interior_Icc] at ht
      exact (hW_deriv t ⟨by linarith [ht.1],
        ht.2.trans hr.2⟩).differentiableAt.differentiableWithinAt
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 r) hcont_W hdiff_W fun t ht ↦ by
      rw [interior_Icc] at ht; exact (hW_zero_on t ⟨ht.1, ht.2.trans hr.2⟩).ge
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 r) hcont_W hdiff_W fun t ht ↦ by
      rw [interior_Icc] at ht; exact (hW_zero_on t ⟨ht.1, ht.2.trans hr.2⟩).le
    have h0 : W 0 = 0 := by simp [W]
    exact le_antisymm
      ((hanti (left_mem_Icc.mpr hr.1.le) (right_mem_Icc.mpr hr.1.le) hr.1.le).trans_eq h0)
      (h0.symm.trans_le (hmono (left_mem_Icc.mpr hr.1.le) (right_mem_Icc.mpr hr.1.le) hr.1.le))
  let rmax : ℝ := min (1 / 2) (Real.besselJNatZero k 1 / (2 * s))
  have hrmax_pos : 0 < rmax :=
    lt_min (by norm_num) (div_pos (Real.besselJNatZero_pos k le_rfl) (by linarith))
  have hrmax_le : rmax ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hv_ne : ∀ r ∈ Ioo 0 rmax, v r ≠ 0 := fun r hr hz ↦ by
    have hsr : 0 < s * r := mul_pos hs hr.1
    obtain ⟨m, hm, hm_eq⟩ := (Real.besselJ_natCast_eq_zero_iff_exists_besselJNatZero k hsr).mp hz
    have h1 : Real.besselJNatZero k 1 ≤ s * r :=
      hm_eq ▸ (Real.strictMono_besselJNatZero k).monotone hm
    have hr_lt : r < Real.besselJNatZero k 1 / (2 * s) := hr.2.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at hr_lt
    linarith [Real.besselJNatZero_pos k le_rfl]
  have hdiv_deriv : ∀ r ∈ Ioo 0 rmax, deriv (fun t ↦ y t / v t) r = 0 := fun r hr ↦ by
    have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2.trans_le hrmax_le⟩
    have hd_y := ((hy1 r hr').differentiableAt (isOpen_Ioo.mem_nhds hr')).hasDerivAt
    have hd_v := (hv_cd.differentiable (by simp) r).hasDerivAt
    change deriv (y / v) r = 0
    rw [(hd_y.div hd_v (hv_ne r hr)).deriv]
    have hnum : deriv y r * v r - y r * deriv v r = 0 :=
      (mul_eq_zero.mp (hW_eq_zero r ⟨hr.1, hr.2.trans_le hrmax_le⟩)).resolve_left hr.1.ne'
    simp [hnum]
  have hconst : ∀ r ∈ Ioo 0 rmax, y r / v r = y (rmax / 2) / v (rmax / 2) := fun r hr ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo (fun t ht ↦ by
      have ht' : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2.trans_le hrmax_le⟩
      exact (((hy1 t ht').differentiableAt (isOpen_Ioo.mem_nhds ht')).div
        (hv_cd.differentiable (by simp) t) (hv_ne t ht)).differentiableWithinAt)
      hdiv_deriv hr ⟨half_pos hrmax_pos, half_lt_self hrmax_pos⟩
  let α : ℝ := y (rmax / 2) / v (rmax / 2)
  refine ⟨α, fun r hr ↦ ?_⟩
  have hα_an : AnalyticOnNhd ℝ (fun t ↦ α * v t) (Ioo (-1) 1) :=
    fun t _ ↦ analyticAt_const.mul (hv_an t trivial)
  have hev : y =ᶠ[𝓝 (rmax / 2)] fun t ↦ α * v t := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨half_pos hrmax_pos, half_lt_self hrmax_pos⟩] with t ht
    have ht_eq := hconst t ht
    dsimp only [α]
    rw [← ht_eq, div_mul_cancel₀ _ (hv_ne t ht)]
  exact hy_an.eqOn_of_preconnected_of_eventuallyEq hα_an isPreconnected_Ioo
    ⟨by linarith [hrmax_pos], (half_lt_self hrmax_pos).trans_le hrmax_le⟩ hev hr

private lemma angProj_test_sq_integral_le (ψ : 𝓓(openUnitDisk, ℝ)) {w : ℝ → ℝ}
    (hw_cd : ContDiff ℝ 1 w) (hw_bd : ∀ θ, |w θ| ≤ 1) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) :
    ∫ r in r₀..1, r * angProj (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) w r ^ 2 ≤
      π * (1 - r₀) ^ 2 *
        ‖W1p.gradient (W1p.ofTestFunctionₗ volume openUnitDisk 2 ψ)‖ ^ 2 := by
  have hψ_grad_norm : ‖W1p.gradient (W1p.ofTestFunctionₗ volume openUnitDisk 2 ψ)‖ ^ 2 =
      ∫ p : EuclideanSpace ℝ (Fin 2),
        ‖fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) p‖ ^ 2 := by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    have hae : (fun x ↦ ‖W1p.gradient (W1p.ofTestFunctionₗ volume openUnitDisk 2 ψ) x‖ ^ 2)
        =ᵐ[volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))]
        fun x ↦ ‖fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2 := by
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 ψ] with x hx
      rw [W1p.gradient_ofTestFunctionₗ, hx, norm_gradient_eq_norm_fderiv]
    rw [integral_congr_ae hae, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ fun hx' ↦ hx (ψ.tsupport_subset hx'), norm_zero,
      zero_pow two_ne_zero]
  have hψ_fderiv_cont : Continuous (fun p ↦ fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) p) :=
    ψ.contDiff.continuous_fderiv (by simp)
  have hψ_grad_int : Integrable
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ ‖fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) p‖ ^ 2)
      volume :=
    (hψ_fderiv_cont.norm.pow 2).integrable_of_hasCompactSupport
      (((ψ.hasCompactSupport.fderiv ℝ).norm).comp_left (zero_pow two_ne_zero))
  have hpol_grad := integral_eq_polar_euclideanFinTwo_zero_two_pi hψ_grad_int
  obtain ⟨M_g, hM_g⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).exists_bound_of_continuousOn
      hψ_fderiv_cont.norm.continuousOn
  simp only [norm_norm] at hM_g
  have hbd_g : ∀ p : EuclideanSpace ℝ (Fin 2),
      ‖fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) p‖ ≤ max M_g 0 := fun p ↦ by
    by_cases hp : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    · exact (hM_g p hp).trans (le_max_left _ _)
    · have hnot : p ∉ tsupport (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) := fun ht ↦
        hp (ball_subset_closedBall (ψ.tsupport_subset ht))
      rw [fderiv_of_notMem_tsupport ℝ hnot, norm_zero]; exact le_max_right _ _
  let G : ℝ × ℝ → ℝ := fun p ↦ (ψ (polarVec2D p.1 p.2)) * w p.2
  have hpol_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ polarVec2D p.1 p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ polarVec2D p.1 p.2) = fun p ↦ p.1 • polarUnitVec p.2 from
      funext fun p ↦ polarVec2D_eq_smul_polarUnitVec p.1 p.2]
    exact contDiff_fst.smul ((contDiff_polarUnitVec (n := 1)).comp contDiff_snd)
  have hG_cd : ContDiff ℝ 1 G :=
    ((ψ.contDiff.of_le (by simp)).comp hpol_cd).mul (hw_cd.comp contDiff_snd)
  let ang' : ℝ → ℝ := fun τ ↦
    ∫ θ in (0 : ℝ)..(2 * π), fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (polarVec2D τ θ)
      (polarUnitVec θ) * w θ
  have hang_deriv : ∀ τ : ℝ, HasDerivAt (angProj (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) w)
      (ang' τ) τ := fun τ ↦ by
    have h := (hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ hG_cd.contDiffOn
      (subset_univ ({τ} ×ˢ Set.uIcc (0 : ℝ) (2 * π)))).2
    refine h.congr_deriv (intervalIntegral.integral_congr fun θ _ ↦ ?_)
    have hfd_ψ := (ψ.contDiff.differentiable (by simp) (polarVec2D τ θ)).hasFDerivAt
    have h1 : HasDerivAt (fun x ↦ G (x, θ))
        (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (polarVec2D τ θ) (polarUnitVec θ) * w θ) τ :=
      (hfd_ψ.comp_hasDerivAt τ (hasDerivAt_polarVec2D_left τ θ)).mul_const (w θ)
    have h1' : HasDerivAt (G ∘ fun x ↦ (x, θ))
        (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (polarVec2D τ θ) (polarUnitVec θ) * w θ) τ :=
      h1
    exact (((hG_cd.differentiable one_ne_zero (τ, θ)).hasFDerivAt).comp_hasDerivAt τ
      ((hasDerivAt_id' τ).prodMk (hasDerivAt_const τ θ))).unique h1'
  have hang1 : angProj (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) w 1 = 0 := by
    rw [angProj, intervalIntegral.integral_congr (fun θ _ ↦ ?_), intervalIntegral.integral_zero]
    have hnot : polarVec2D 1 θ ∉ tsupport (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) := fun hm ↦ by
      have hm' := ψ.tsupport_subset hm
      rw [coe_openUnitDisk, mem_ball_zero_iff, norm_polarVec2D, abs_one] at hm'
      exact lt_irrefl 1 hm'
    rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
  have hang'_cont : Continuous ang' :=
    intervalIntegral.continuous_of_dominated_interval (bound := fun _ ↦ max M_g 0)
      (fun _ ↦ Continuous.aestronglyMeasurable
        (((hψ_fderiv_cont.comp (continuous_polarVec2D_right _)).clm_apply
          (contDiff_polarUnitVec (n := 1)).continuous).mul hw_cd.continuous))
      (fun τ ↦ ae_of_all _ fun θ _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hw_bd θ)).trans
          (((fderiv ℝ _ _).le_opNorm _).trans
            (by rw [norm_polarUnitVec, mul_one]; exact hbd_g _)))
      intervalIntegrable_const (ae_of_all _ fun θ _ ↦
        ((hψ_fderiv_cont.comp (continuous_polarVec2D.comp
          (continuous_id.prodMk continuous_const))).clm_apply continuous_const).mul
          continuous_const)
  have hpt_bound : ∀ r ∈ Ioo (0 : ℝ) 1,
      r * angProj (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) w r ^ 2 ≤
        2 * π * (1 - r) *
          ‖W1p.gradient (W1p.ofTestFunctionₗ volume openUnitDisk 2 ψ)‖ ^ 2 := by
    intro r hr
    have hftc : angProj (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) w r = - ∫ τ in r..1, ang' τ := by
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hang_deriv τ)
        (hang'_cont.intervalIntegrable r 1)
      linarith [hang1]
    have hang'_sq (τ : ℝ) : ang' τ ^ 2 ≤
        2 * π * ∫ θ in (0 : ℝ)..(2 * π),
          ‖fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (polarVec2D τ θ)‖ ^ 2 := by
      have hc1 : Continuous fun θ ↦ fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (polarVec2D τ θ) :=
        hψ_fderiv_cont.comp (continuous_polarVec2D_right τ)
      have habs : |ang' τ| ≤ ∫ θ in (0 : ℝ)..(2 * π),
          ‖fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (polarVec2D τ θ)‖ := by
        refine (intervalIntegral.abs_integral_le_integral_abs Real.two_pi_pos.le).trans ?_
        refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
          (((hc1.clm_apply (contDiff_polarUnitVec (n := 1)).continuous).mul
            hw_cd.continuous).abs.intervalIntegrable _ _)
          (hc1.norm.intervalIntegrable _ _) fun θ _ ↦ ?_
        rw [abs_mul, ← Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hw_bd θ)).trans
          (((fderiv ℝ _ _).le_opNorm _).trans (by rw [norm_polarUnitVec, mul_one]))
      have hcs := integral_mul_sq_le_integral_sq_mul_integral_sq
        (μ := volume.restrict (Ioc 0 (2 * π)))
        (f := fun θ ↦ ‖fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (polarVec2D τ θ)‖)
        (g := fun _ ↦ 1)
        (hc1.norm.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
          Ioc_subset_Icc_self 2)
        (continuousOn_const.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
          Ioc_subset_Icc_self 2)
      simp only [mul_one, one_pow, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
        sub_zero, ENNReal.toReal_ofReal Real.two_pi_pos.le] at hcs
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le] at habs ⊢
      have hsq : |ang' τ| ^ 2 ≤ (∫ θ in Ioc 0 (2 * π),
          ‖fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (polarVec2D τ θ)‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at hsq
      exact hsq.trans (hcs.trans_eq (by ring))
    let f₁ : ℝ → ℝ := fun τ ↦ 1 / Real.sqrt τ
    let f₂ : ℝ → ℝ := fun τ ↦ Real.sqrt τ * ang' τ
    have hf₁_cont : ContinuousOn f₁ (Icc r 1) := fun τ hτ ↦
      (continuousAt_const.div (continuous_id.sqrt.continuousAt)
        (Real.sqrt_pos.mpr (hr.1.trans_le hτ.1)).ne').continuousWithinAt
    have hf₁_mem : MemLp f₁ 2 (volume.restrict (Ioc r 1)) :=
      hf₁_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
        Ioc_subset_Icc_self 2
    have hf₂_mem : MemLp f₂ 2 (volume.restrict (Ioc r 1)) :=
      (Real.continuous_sqrt.mul hang'_cont).continuousOn.memLp_restrict_of_subset_isCompact
        isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self 2
    have hcs_r := integral_mul_sq_le_integral_sq_mul_integral_sq hf₁_mem hf₂_mem
    have hang_eq_prod : angProj (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) w r ^ 2 =
        (∫ τ in Ioc r 1, f₁ τ * f₂ τ) ^ 2 := by
      rw [hftc, neg_sq, intervalIntegral.integral_of_le hr.2.le]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
      dsimp only [f₁, f₂]; field_simp [(Real.sqrt_pos.mpr (hr.1.trans hτ.1)).ne']
    have h1_le : ∫ τ in Ioc r 1, f₁ τ ^ 2 ≤ (1 - r) / r := by
      refine (setIntegral_mono_on hf₁_mem.integrable_sq
        ((continuousOn_const (c := 1 / r)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        measurableSet_Ioc fun τ hτ ↦ ?_).trans_eq ?_
      · rw [show f₁ τ ^ 2 = 1 / τ by
          dsimp only [f₁]; rw [div_pow, one_pow, Real.sq_sqrt (hr.1.trans hτ.1).le]]
        exact one_div_le_one_div_of_le hr.1 hτ.1.le
      · rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith [hr.2])]; ring
    have h2_le : ∫ τ in Ioc r 1, f₂ τ ^ 2 ≤
        2 * π * ‖W1p.gradient (W1p.ofTestFunctionₗ volume openUnitDisk 2 ψ)‖ ^ 2 := by
      have hcongr : ∫ τ in Ioc r 1, f₂ τ ^ 2 = ∫ τ in Ioc r 1, τ * ang' τ ^ 2 := by
        refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
        dsimp only [f₂]; rw [mul_pow, Real.sq_sqrt (hr.1.trans hτ.1).le]
      let F : ℝ → ℝ := fun τ ↦ τ * ∫ θ in (0 : ℝ)..(2 * π),
        ‖fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (polarVec2D τ θ)‖ ^ 2
      have hF_cont : Continuous F :=
        continuous_id.mul (intervalIntegral.continuous_of_dominated_interval
          (bound := fun _ ↦ (max M_g 0) ^ 2)
          (fun _ ↦ Continuous.aestronglyMeasurable
            ((hψ_fderiv_cont.comp (continuous_polarVec2D_right _)).norm.pow 2))
          (fun τ ↦ ae_of_all _ fun θ _ ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hbd_g _) 2)
          intervalIntegrable_const (ae_of_all _ fun θ _ ↦
            (hψ_fderiv_cont.comp (continuous_polarVec2D.comp
              (continuous_id.prodMk continuous_const))).norm.pow 2))
      have hint_Ioi : IntegrableOn F (Ioi 0) volume := by
        have hIoi_eq : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := by
          ext τ; simp only [mem_Ioi, mem_union, mem_Ioc]; constructor <;> intro h
          · rcases le_or_gt τ 1 with h1 | h1
            · exact Or.inl ⟨h, h1⟩
            · exact Or.inr h1
          · rcases h with h1 | h1
            · exact h1.1
            · linarith
        rw [hIoi_eq]
        refine ((hF_cont.continuousOn.integrableOn_Icc (a := 0) (b := 1)).mono_set
          Ioc_subset_Icc_self).union ((integrableOn_zero (μ := volume) (s := Ioi (1 : ℝ))).congr_fun
            (fun τ (hτ : 1 < τ) ↦ by
              dsimp only [F]
              rw [intervalIntegral.integral_congr (fun θ _ ↦ ?_), intervalIntegral.integral_zero,
                mul_zero]
              have hnot_ts :
                  polarVec2D τ θ ∉ tsupport (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) := fun hm ↦ by
                have hm' := ψ.tsupport_subset hm
                rw [coe_openUnitDisk, mem_ball_zero_iff, norm_polarVec2D,
                  abs_of_pos (by linarith)] at hm'; linarith
              rw [fderiv_of_notMem_tsupport ℝ hnot_ts, norm_zero, zero_pow two_ne_zero])
            measurableSet_Ioi)
      rw [hcongr]
      calc ∫ τ in Ioc r 1, τ * ang' τ ^ 2
          ≤ ∫ τ in Ioc r 1, 2 * π * F τ :=
            setIntegral_mono_on
              ((continuous_id.mul (hang'_cont.pow 2)).continuousOn.integrableOn_Icc.mono_set
                Ioc_subset_Icc_self)
              ((hF_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _)
              measurableSet_Ioc fun τ hτ ↦ by
                dsimp only [F]; rw [mul_left_comm]
                exact mul_le_mul_of_nonneg_left (hang'_sq τ) (hr.1.trans hτ.1).le
        _ = 2 * π * ∫ τ in Ioc r 1, F τ := integral_const_mul _ _
        _ ≤ 2 * π * ∫ τ in Ioi 0, F τ := mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hint_Ioi ((ae_restrict_mem measurableSet_Ioi).mono
              fun τ (hτ : 0 < τ) ↦ mul_nonneg hτ.le
                (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _))
              (Eventually.of_forall fun τ hτ ↦ hr.1.trans hτ.1)) Real.two_pi_pos.le
        _ = 2 * π * ‖W1p.gradient (W1p.ofTestFunctionₗ volume openUnitDisk 2 ψ)‖ ^ 2 := by
            rw [hψ_grad_norm, hpol_grad]
            rfl
    have hsq_le : angProj (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) w r ^ 2 ≤
        (1 - r) / r *
          (2 * π * ‖W1p.gradient (W1p.ofTestFunctionₗ volume openUnitDisk 2 ψ)‖ ^ 2) := by
      rw [hang_eq_prod]
      exact hcs_r.trans (mul_le_mul h1_le h2_le
        (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _)
        (div_nonneg (sub_nonneg.mpr hr.2.le) hr.1.le))
    calc r * angProj (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) w r ^ 2
        ≤ r * ((1 - r) / r *
            (2 * π * ‖W1p.gradient (W1p.ofTestFunctionₗ volume openUnitDisk 2 ψ)‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq_le hr.1.le
      _ = 2 * π * (1 - r) * ‖W1p.gradient (W1p.ofTestFunctionₗ volume openUnitDisk 2 ψ)‖ ^ 2 := by
          field_simp [hr.1.ne']
  have hleft_cont :
      Continuous (fun r ↦ r * angProj (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) w r ^ 2) :=
    continuous_id.mul ((continuous_iff_continuousAt.mpr fun r ↦ (hang_deriv r).continuousAt).pow 2)
  refine (intervalIntegral.integral_mono_on hr₀.2.le (hleft_cont.intervalIntegrable r₀ 1)
    ((by fun_prop : Continuous fun r ↦ 2 * π * (1 - r) *
      ‖W1p.gradient (W1p.ofTestFunctionₗ volume openUnitDisk 2 ψ)‖ ^ 2).intervalIntegrable r₀ 1)
    fun r hr ↦ by
      rcases eq_or_lt_of_le hr.1 with rfl | hr1
      · exact hpt_bound r₀ hr₀
      · rcases eq_or_lt_of_le hr.2 with rfl | hr2
        · simp [hang1]
        · exact hpt_bound r ⟨hr₀.1.trans hr1, hr2⟩).trans_eq ?_
  rw [intervalIntegral.integral_mul_const]
  have hd : ∀ r ∈ uIcc r₀ 1, HasDerivAt (fun t ↦ -π + 2 * π * t - π * t ^ 2) (2 * π * (1 - r)) r :=
    fun r _ ↦ by
      refine (((hasDerivAt_const r (-π)).add ((hasDerivAt_id' r).const_mul (2 * π))).sub
        (((hasDerivAt_id' r).pow 2).const_mul π)).congr_deriv ?_
      ring
  have hlin := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable r₀ 1)
  rw [hlin]; ring

private lemma continuous_angProj_test (φ : 𝓓(openUnitDisk, ℝ)) {w : ℝ → ℝ}
    (hw_cd : ContDiff ℝ 1 w) (hw_bd : ∀ θ, |w θ| ≤ 1) :
    Continuous fun r ↦ angProj (φ : EuclideanSpace ℝ (Fin 2) → ℝ) w r := by
  obtain ⟨M_φ, hM_φ⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).exists_bound_of_continuousOn
      φ.contDiff.continuous.abs.continuousOn
  simp only [Real.norm_eq_abs, abs_abs] at hM_φ
  refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ ↦ max M_φ 0)
    (fun _ ↦ Continuous.aestronglyMeasurable
      ((φ.contDiff.continuous.comp (continuous_polarVec2D_right _)).mul hw_cd.continuous))
    (fun r ↦ ae_of_all _ fun θ _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) (hw_bd θ)).trans ?_
      by_cases hp : polarVec2D r θ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
      · exact (hM_φ _ hp).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport
            fun hm ↦ hp (ball_subset_closedBall (φ.tsupport_subset hm)), abs_zero]
        exact le_max_right _ _)
    intervalIntegrable_const (ae_of_all _ fun θ _ ↦
      (φ.contDiff.continuous.comp (continuous_polarVec2D.comp
        (continuous_id.prodMk continuous_const))).mul continuous_const)

private lemma angProj_sub_sq_integral_le {u : W1p0 volume openUnitDisk 2}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) g (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))))
    (hug : W1p.value (u : W1p volume openUnitDisk 2)
      =ᵐ[volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))] g)
    {w : ℝ → ℝ} (hw_cd : ContDiff ℝ (∞ : WithTop ℕ∞) w) (hw_bd : ∀ θ, |w θ| ≤ 1)
    {k : ℕ} {s α : ℝ}
    (hproj : ∀ r ∈ Ioo (-1 : ℝ) 1, angProj g w r = α * Real.besselJ (k : ℝ) (s * r))
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) (φ : 𝓓(openUnitDisk, ℝ)) :
    ∫ r in r₀..1, r * (angProj (φ : EuclideanSpace ℝ (Fin 2) → ℝ) w r -
      α * Real.besselJ (k : ℝ) (s * r)) ^ 2 ≤
      2 * π * ‖W1p.value (W1p.ofTestFunctionₗ volume openUnitDisk 2 φ) -
        W1p.value (u : W1p volume openUnitDisk 2)‖ ^ 2 := by
  let D : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ (φ p - g p) ^ 2
  have hdiff_ae : (fun p ↦ (φ p : ℝ) - g p)
      =ᵐ[volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))]
      ⇑(W1p.value (W1p.ofTestFunctionₗ volume openUnitDisk 2 φ) -
        W1p.value (u : W1p volume openUnitDisk 2)) := by
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := openUnitDisk)
        (p := 2) φ, hug, Lp.coeFn_sub
        (W1p.value (W1p.ofTestFunctionₗ volume openUnitDisk 2 φ))
        (W1p.value (u : W1p volume openUnitDisk 2))] with p hp1 hp2 hp3
    rw [hp3, Pi.sub_apply, hp1, hp2]
  have hD_int : Integrable ((openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))).indicator D) volume :=
    (integrable_indicator_iff isOpen_ball.measurableSet).mpr
      ((Lp.memLp _).ae_eq hdiff_ae.symm).integrable_sq
  have hD_val : ∫ p, (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))).indicator D p =
      ‖W1p.value (W1p.ofTestFunctionₗ volume openUnitDisk 2 φ) -
        W1p.value (u : W1p volume openUnitDisk 2)‖ ^ 2 := by
    have hsub_val : W1p.value (W1p.ofTestFunctionₗ volume openUnitDisk 2 φ -
          (u : W1p volume openUnitDisk 2)) =
        W1p.value (W1p.ofTestFunctionₗ volume openUnitDisk 2 φ) -
          W1p.value (u : W1p volume openUnitDisk 2) := by
      simp_rw [← W1p.valueL_apply, map_sub]
    rw [integral_indicator openUnitDisk.isOpen.measurableSet, ← hsub_val,
      ← W1p.integral_value_sq_eq_norm_value_sq
        (W1p.ofTestFunctionₗ volume openUnitDisk 2 φ - (u : W1p volume openUnitDisk 2))]
    refine integral_congr_ae ?_
    filter_upwards [hdiff_ae] with p hp
    rw [hsub_val, ← hp]
  have hpol_D := integral_eq_polar_euclideanFinTwo_zero_two_pi hD_int
  have hsub_pt : ∀ r ∈ Ioo r₀ 1,
      r * (angProj (φ : EuclideanSpace ℝ (Fin 2) → ℝ) w r -
        α * Real.besselJ (k : ℝ) (s * r)) ^ 2 ≤
        2 * π * (r * ∫ θ in (0 : ℝ)..(2 * π),
          (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))).indicator D (polarVec2D r θ)) := by
    intro r hr
    rw [← hproj r ⟨by linarith [hr₀.1, hr.1], hr.2⟩]
    have hball : ∀ θ, polarVec2D r θ ∈ (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) := fun θ ↦ by
      rw [coe_openUnitDisk, mem_ball_zero_iff, norm_polarVec2D, abs_of_pos (hr₀.1.trans hr.1)]
      exact hr.2
    have hcongr_ang : angProj (φ : EuclideanSpace ℝ (Fin 2) → ℝ) w r - angProj g w r =
        ∫ θ in (0 : ℝ)..(2 * π), (φ (polarVec2D r θ) - g (polarVec2D r θ)) * w θ := by
      rw [angProj, angProj, ← intervalIntegral.integral_sub]
      · exact intervalIntegral.integral_congr fun θ _ ↦ by ring
      · exact (φ.contDiff.continuous.comp (continuous_polarVec2D_right r) |>.mul
          hw_cd.continuous).intervalIntegrable _ _
      · exact (((hg_cd.continuousOn.comp (continuous_polarVec2D_right r).continuousOn
          fun θ _ ↦ hball θ).mul hw_cd.continuous.continuousOn).intervalIntegrable_of_Icc
            Real.two_pi_pos.le)
    have hcs := integral_mul_sq_le_integral_sq_mul_integral_sq
      (μ := volume.restrict (Ioc 0 (2 * π)))
      (f := fun θ ↦ φ (polarVec2D r θ) - g (polarVec2D r θ)) (g := w)
      ((φ.contDiff.continuous.comp (continuous_polarVec2D_right r)).continuousOn.sub
        (hg_cd.continuousOn.comp (continuous_polarVec2D_right r).continuousOn
          fun θ _ ↦ hball θ) |>.memLp_restrict_of_subset_isCompact
          isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self 2)
      (hw_cd.continuous.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
        measurableSet_Ioc Ioc_subset_Icc_self 2)
    have hw_int : ∫ θ in Ioc 0 (2 * π), w θ ^ 2 ≤ 2 * π := by
      refine (setIntegral_mono_on (hw_cd.continuous.pow 2 |>.continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self)
        ((continuousOn_const (c := (1 : ℝ))).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        measurableSet_Ioc fun θ _ ↦ by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (w θ)) (hw_bd θ) 2).trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal Real.two_pi_pos.le, mul_one]
    have hd_eq : ∫ θ in (0 : ℝ)..(2 * π),
          (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))).indicator D (polarVec2D r θ) =
        ∫ θ in Ioc 0 (2 * π), (φ (polarVec2D r θ) - g (polarVec2D r θ)) ^ 2 := by
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ by rw [indicator_of_mem (hball θ)]
    rw [hcongr_ang, intervalIntegral.integral_of_le Real.two_pi_pos.le, hd_eq]
    have hr_nn : 0 ≤ r := (hr₀.1.trans hr.1).le
    calc r * (∫ θ in Ioc 0 (2 * π), (φ (polarVec2D r θ) - g (polarVec2D r θ)) * w θ) ^ 2
        ≤ r * ((∫ θ in Ioc 0 (2 * π), (φ (polarVec2D r θ) - g (polarVec2D r θ)) ^ 2) *
            (∫ θ in Ioc 0 (2 * π), w θ ^ 2)) := mul_le_mul_of_nonneg_left hcs hr_nn
      _ ≤ r * ((∫ θ in Ioc 0 (2 * π), (φ (polarVec2D r θ) - g (polarVec2D r θ)) ^ 2) *
            (2 * π)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hw_int
            (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _)) hr_nn
      _ = 2 * π * (r * ∫ θ in Ioc 0 (2 * π), (φ (polarVec2D r θ) - g (polarVec2D r θ)) ^ 2) := by
          ring
  have hD_pol_int : IntegrableOn (fun r : ℝ ↦ r * ∫ θ in (0 : ℝ)..(2 * π),
        (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))).indicator D (polarVec2D r θ))
      (Ioi 0) volume := by
    have hpol_sub := integrable_polar_euclideanFinTwo_iff.mp hD_int
    have hper_eq (r : ℝ) : ∫ θ in (0 : ℝ)..(2 * π),
          (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))).indicator D (polarVec2D r θ) =
        ∫ θ in (-π)..π,
          (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))).indicator D (polarVec2D r θ) := by
      have h := ((periodic_polarVec2D r).comp
        ((openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))).indicator D)).intervalIntegral_add_eq
        (-π) 0
      rw [show -π + 2 * π = π by ring, zero_add] at h
      exact h.symm
    simp_rw [hper_eq, intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π),
      integral_Ioc_eq_integral_Ioo]
    rw [Measure.volume_eq_prod, IntegrableOn, ← Measure.prod_restrict] at hpol_sub
    have h1 := hpol_sub.integral_prod_left
    have h2 : (fun r : ℝ ↦ ∫ θ in Ioo (-π) π,
          r * (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))).indicator D (polarVec2D r θ)) =
        fun r : ℝ ↦ r * ∫ θ in Ioo (-π) π,
          (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))).indicator D (polarVec2D r θ) :=
      funext fun r ↦ integral_const_mul r _
    rw [← h2, coe_openUnitDisk]
    exact h1
  have hlhs_int : IntegrableOn (fun r : ℝ ↦ r * (angProj (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
        w r - α * Real.besselJ (k : ℝ) (s * r)) ^ 2) (Ioo r₀ 1) volume :=
    ((continuous_id.mul (((continuous_angProj_test φ (hw_cd.of_le (by simp)) hw_bd).sub
      (continuous_const.mul ((Real.continuous_besselJ_natCast k).comp
        (continuous_const.mul continuous_id)))).pow 2)
      ).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [intervalIntegral.integral_of_le hr₀.2.le, integral_Ioc_eq_integral_Ioo]
  refine (setIntegral_mono_on hlhs_int
    ((hD_pol_int.mono_set fun r (hr : r ∈ Ioo r₀ 1) ↦ hr₀.1.trans hr.1).const_mul (2 * π))
    measurableSet_Ioo hsub_pt).trans ?_
  rw [integral_const_mul, ← hD_val, hpol_D]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_set (s := Ioo r₀ 1) hD_pol_int
    ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) ↦ mul_nonneg hr.le
      (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ indicator_nonneg
        (fun _ _ ↦ sq_nonneg _) _))
    (ae_of_all _ fun r (hr : r ∈ Ioo r₀ 1) ↦ hr₀.1.trans hr.1)) Real.two_pi_pos.le

private lemma angProj_mul_besselJ_eq_zero_of_w1p0 {u : W1p0 volume openUnitDisk 2}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_an : AnalyticOnNhd ℝ g (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))))
    (hug : W1p.value (u : W1p volume openUnitDisk 2)
      =ᵐ[volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))] g)
    {w : ℝ → ℝ} (hw_cd : ContDiff ℝ (∞ : WithTop ℕ∞) w) (hw_bd : ∀ θ, |w θ| ≤ 1)
    {k : ℕ} {s α : ℝ} (_hs : 0 < s)
    (hproj : ∀ r ∈ Ioo (-1 : ℝ) 1, angProj g w r = α * Real.besselJ (k : ℝ) (s * r)) :
    α * Real.besselJ (k : ℝ) s = 0 := by
  have hg_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) g (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) :=
    hg_an.contDiffOn isOpen_ball.uniqueDiffOn
  have htrace : ∀ r₀ ∈ Ioo (0 : ℝ) 1,
      ∫ r in r₀..1, r * angProj g w r ^ 2 ≤
        π * (1 - r₀) ^ 2 * ‖W1p.gradient (u : W1p volume openUnitDisk 2)‖ ^ 2 := by
    intro r₀ hr₀
    have hmem : ∀ j : ℕ, ∃ φ : 𝓓(openUnitDisk, ℝ),
        dist (u : W1p volume openUnitDisk 2) (W1p.ofTestFunctionₗ volume openUnitDisk 2 φ) <
          1 / ((j : ℝ) + 1) := fun j ↦ by
      have hc : (u : W1p volume openUnitDisk 2) ∈
          closure (Set.range (W1p.ofTestFunctionₗ volume openUnitDisk 2)) := by
        rw [← coe_w1p0Submodule]; exact u.2
      obtain ⟨y, ⟨φ, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp hc (1 / ((j : ℝ) + 1)) (by positivity)
      exact ⟨φ, hy⟩
    choose ψ hψ using hmem
    have htend_u : Tendsto (fun j ↦ W1p.ofTestFunctionₗ volume openUnitDisk 2 (ψ j))
        atTop (𝓝 (u : W1p volume openUnitDisk 2)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      exact ⟨N, fun j hj ↦ by
        rw [dist_comm]; exact (hψ j).trans_le ((Nat.one_div_le_one_div hj).trans hN.le)⟩
    have htend_grad : Tendsto
        (fun j ↦ π * (1 - r₀) ^ 2 *
          ‖W1p.gradient (W1p.ofTestFunctionₗ volume openUnitDisk 2 (ψ j))‖ ^ 2)
        atTop (𝓝 (π * (1 - r₀) ^ 2 * ‖W1p.gradient (u : W1p volume openUnitDisk 2)‖ ^ 2)) := by
      simp_rw [← W1p.gradientL_apply]
      exact ((W1p.gradientL.continuous.tendsto _ |>.comp htend_u).norm.pow 2).const_mul _
    have htend_val : Tendsto
        (fun j ↦ 2 * π * ‖W1p.value (W1p.ofTestFunctionₗ volume openUnitDisk 2 (ψ j)) -
          W1p.value (u : W1p volume openUnitDisk 2)‖ ^ 2) atTop (𝓝 0) := by
      have h0 : Tendsto (fun j ↦ W1p.valueL (W1p.ofTestFunctionₗ volume openUnitDisk 2 (ψ j)) -
          W1p.valueL (u : W1p volume openUnitDisk 2)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, sub_self] using
          (W1p.valueL.continuous.tendsto _ |>.comp htend_u).sub_const
            (W1p.valueL (u : W1p volume openUnitDisk 2))
      simpa only [W1p.valueL_apply, norm_zero, zero_pow two_ne_zero, mul_zero] using
        (h0.norm.pow 2).const_mul (2 * π)
    have hsqrt_le (j : ℕ) :
        Real.sqrt (∫ r in r₀..1, r * angProj g w r ^ 2) ≤
          Real.sqrt (π * (1 - r₀) ^ 2 *
            ‖W1p.gradient (W1p.ofTestFunctionₗ volume openUnitDisk 2 (ψ j))‖ ^ 2) +
          Real.sqrt (2 * π * ‖W1p.value (W1p.ofTestFunctionₗ volume openUnitDisk 2 (ψ j)) -
            W1p.value (u : W1p volume openUnitDisk 2)‖ ^ 2) := by
      let μr := volume.restrict (Ioo r₀ 1)
      let A : ℝ → ℝ :=
        fun r ↦ Real.sqrt r * angProj (ψ j : EuclideanSpace ℝ (Fin 2) → ℝ) w r
      let B : ℝ → ℝ := fun r ↦ Real.sqrt r *
        (α * Real.besselJ (k : ℝ) (s * r) - angProj (ψ j : EuclideanSpace ℝ (Fin 2) → ℝ) w r)
      have hcont_ψj := continuous_angProj_test (ψ j) (hw_cd.of_le (by simp)) hw_bd
      have hmem_A : MemLp A 2 μr :=
        (Real.continuous_sqrt.mul hcont_ψj).continuousOn.memLp_restrict_of_subset_isCompact
          isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
      have hmem_B : MemLp B 2 μr :=
        ((Real.continuous_sqrt.mul ((continuous_const.mul ((Real.continuous_besselJ_natCast k).comp
          (continuous_const.mul continuous_id))).sub
          hcont_ψj)).continuousOn).memLp_restrict_of_subset_isCompact
          isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
      have hnorm_eq (f : ℝ → ℝ) (hf : MemLp f 2 μr) :
          Real.sqrt (∫ r in Ioo r₀ 1, f r ^ 2) = ‖hf.toLp f‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (hf.toLp f)), ← real_inner_self_eq_norm_sq, L2.inner_def]
        congr 1; refine integral_congr_ae ?_
        filter_upwards [hf.coeFn_toLp] with r hr; rw [RCLike.inner_apply, conj_trivial, hr, sq]
      have hsum_eq : (∫ r in r₀..1, r * angProj g w r ^ 2) =
          ∫ r in Ioo r₀ 1, (A r + B r) ^ 2 := by
        rw [intervalIntegral.integral_of_le hr₀.2.le, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt (hr₀.1.trans hr.1).le
        rw [hproj r ⟨by linarith [hr₀.1, hr.1], hr.2⟩]
        dsimp only [A, B]; linear_combination (α * Real.besselJ (k : ℝ) (s * r)) ^ 2 * hsq.symm
      have hAB_eq : (hmem_A.add hmem_B).toLp (fun r ↦ A r + B r) =
          hmem_A.toLp A + hmem_B.toLp B := by
        refine Lp.ext ?_
        filter_upwards [(hmem_A.add hmem_B).coeFn_toLp, hmem_A.coeFn_toLp, hmem_B.coeFn_toLp,
          Lp.coeFn_add (hmem_A.toLp A) (hmem_B.toLp B)] with r hr0 hr1 hr2 hr3
        have hr0' : ((hmem_A.add hmem_B).toLp (fun t ↦ A t + B t)) r = A r + B r := hr0
        rw [hr0', hr3, Pi.add_apply, hr1, hr2]
      have htri : Real.sqrt (∫ r in r₀..1, r * angProj g w r ^ 2) ≤
          Real.sqrt (∫ r in Ioo r₀ 1, A r ^ 2) + Real.sqrt (∫ r in Ioo r₀ 1, B r ^ 2) := by
        rw [hsum_eq, hnorm_eq (fun r ↦ A r + B r) (hmem_A.add hmem_B), hAB_eq,
          hnorm_eq A hmem_A, hnorm_eq B hmem_B]
        exact norm_add_le _ _
      have hA_eq : ∫ r in Ioo r₀ 1, A r ^ 2 =
          ∫ r in r₀..1, r * angProj (ψ j : EuclideanSpace ℝ (Fin 2) → ℝ) w r ^ 2 := by
        rw [intervalIntegral.integral_of_le hr₀.2.le, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        dsimp only [A]; rw [mul_pow, Real.sq_sqrt (hr₀.1.trans hr.1).le]
      have hB_eq : ∫ r in Ioo r₀ 1, B r ^ 2 =
          ∫ r in r₀..1, r * (angProj (ψ j : EuclideanSpace ℝ (Fin 2) → ℝ) w r -
            α * Real.besselJ (k : ℝ) (s * r)) ^ 2 := by
        rw [intervalIntegral.integral_of_le hr₀.2.le, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        dsimp only [B]; rw [mul_pow, Real.sq_sqrt (hr₀.1.trans hr.1).le]; ring
      exact htri.trans (add_le_add
        (Real.sqrt_le_sqrt (hA_eq.trans_le
          (angProj_test_sq_integral_le (ψ j) (hw_cd.of_le (by simp)) hw_bd hr₀)))
        (Real.sqrt_le_sqrt (hB_eq.trans_le
          (angProj_sub_sq_integral_le hg_cd hug hw_cd hw_bd hproj hr₀ (ψ j)))))
    have htend_rhs := ((htend_grad.sqrt).add (by simpa using htend_val.sqrt))
    have hsq_final :=
      le_of_tendsto_of_tendsto tendsto_const_nhds htend_rhs (Eventually.of_forall hsqrt_le)
    rw [add_zero] at hsq_final
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_final 2
    rwa [Real.sq_sqrt (intervalIntegral.integral_nonneg hr₀.2.le fun r hr ↦
      mul_nonneg (hr₀.1.le.trans hr.1) (sq_nonneg _)), Real.sq_sqrt (by positivity)] at h1
  let F : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..r, t * Real.besselJ (k : ℝ) (s * t) ^ 2
  have hF_deriv : HasDerivAt F (Real.besselJ (k : ℝ) s ^ 2) 1 := by
    have h0 := intervalIntegral.integral_hasDerivAt_right
      ((by fun_prop :
        Continuous fun t ↦ t * Real.besselJ (k : ℝ) (s * t) ^ 2).intervalIntegrable 0 1)
      ((by fun_prop :
        Continuous fun t ↦ t * Real.besselJ (k : ℝ) (s * t) ^ 2).stronglyMeasurableAtFilter _ _)
      (by fun_prop : Continuous fun t ↦ t * Real.besselJ (k : ℝ) (s * t) ^ 2).continuousAt
    simpa only [one_mul, mul_one] using h0
  have hslope_tend : Tendsto (fun r₀ : ℝ ↦ (F 1 - F r₀) / (1 - r₀)) (𝓝[<] 1)
      (𝓝 (Real.besselJ (k : ℝ) s ^ 2)) := by
    have hs1 := (hasDerivAt_iff_tendsto_slope.mp hF_deriv).mono_left
      (nhdsWithin_mono 1 (fun _ (hx : _ ∈ Iio (1 : ℝ)) ↦ ne_of_lt hx))
    refine hs1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r₀ (hr₀ : r₀ < 1)
    simp only [slope_def_field, F]
    rw [← neg_sub r₀ 1, ← neg_sub (F r₀) (F 1), neg_div_neg_eq]
  have hle_slope : ∀ r₀ ∈ Ioo (0 : ℝ) 1,
      α ^ 2 * ((F 1 - F r₀) / (1 - r₀)) ≤
        π * (1 - r₀) * ‖W1p.gradient (u : W1p volume openUnitDisk 2)‖ ^ 2 := by
    intro r₀ hr₀
    have htr := htrace r₀ hr₀
    have heq_ang : ∫ r in r₀..1, r * angProj g w r ^ 2 = α ^ 2 * (F 1 - F r₀) := by
      have hcongr : ∫ r in r₀..1, r * angProj g w r ^ 2 =
          α ^ 2 * ∫ r in r₀..1, r * Real.besselJ (k : ℝ) (s * r) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hr₀.2.le,
          intervalIntegral.integral_of_le hr₀.2.le, integral_Ioc_eq_integral_Ioo,
          integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        rw [hproj r ⟨by linarith [hr₀.1, hr.1], hr.2⟩]; ring
      have hsub : ∫ r in r₀..1, r * Real.besselJ (k : ℝ) (s * r) ^ 2 = F 1 - F r₀ := by
        dsimp only [F]
        have hi0 :=
          (by fun_prop : Continuous fun t ↦ t * Real.besselJ (k : ℝ) (s * t) ^ 2).intervalIntegrable
            (μ := volume) 0 r₀
        have hi1 :=
          (by fun_prop : Continuous fun t ↦ t * Real.besselJ (k : ℝ) (s * t) ^ 2).intervalIntegrable
            (μ := volume) r₀ 1
        rw [eq_sub_iff_add_eq', intervalIntegral.integral_add_adjacent_intervals hi0 hi1]
      rw [hcongr, hsub]
    rw [heq_ang] at htr
    have h1r₀ : 0 < 1 - r₀ := sub_pos.mpr hr₀.2
    calc α ^ 2 * ((F 1 - F r₀) / (1 - r₀))
        = (α ^ 2 * (F 1 - F r₀)) / (1 - r₀) := by ring
      _ ≤ (π * (1 - r₀) ^ 2 * ‖W1p.gradient (u : W1p volume openUnitDisk 2)‖ ^ 2) / (1 - r₀) :=
          div_le_div_of_nonneg_right htr h1r₀.le
      _ = π * (1 - r₀) * ‖W1p.gradient (u : W1p volume openUnitDisk 2)‖ ^ 2 := by
          field_simp [h1r₀.ne']
  have hrhs_tend : Tendsto (fun r₀ : ℝ ↦
      π * (1 - r₀) * ‖W1p.gradient (u : W1p volume openUnitDisk 2)‖ ^ 2) (𝓝[<] 1) (𝓝 0) := by
    have h0 : Tendsto (fun r₀ : ℝ ↦ 1 - r₀) (𝓝[<] 1) (𝓝 0) := by
      have hc : ContinuousAt (fun r₀ : ℝ ↦ 1 - r₀) 1 :=
        (continuous_const.sub continuous_id).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa using (h0.const_mul π).mul_const (‖W1p.gradient (u : W1p volume openUnitDisk 2)‖ ^ 2)
  have hle0 := le_of_tendsto_of_tendsto (hslope_tend.const_mul (α ^ 2)) hrhs_tend
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hle_slope)
  have hsq0 : (α * Real.besselJ (k : ℝ) s) ^ 2 = 0 :=
    le_antisymm (by linear_combination hle0) (sq_nonneg _)
  exact sq_eq_zero_iff.mp hsq0

lemma eq_zero_of_forall_integral_cos_sin_eq_zero {h : ℝ → ℝ} (hh_cont : Continuous h)
    (hh_per : Function.Periodic h (2 * π))
    (hcos : ∀ k : ℕ, ∫ θ in (0 : ℝ)..(2 * π), h θ * Real.cos (k * θ) = 0)
    (hsin : ∀ k : ℕ, ∫ θ in (0 : ℝ)..(2 * π), h θ * Real.sin (k * θ) = 0) :
    ∀ θ : ℝ, h θ = 0 := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  let F : C(AddCircle (2 * π), ℂ) :=
    ⟨fun z ↦ (hh_per.lift z : ℂ), Complex.continuous_ofReal.comp (hh_cont.quotient_liftOn' _)⟩
  have hF0 : F = 0 := by
    refine ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero F fun n ↦ ?_
    rw [fourierCoeff_eq_intervalIntegral (⇑F) n 0, zero_add]
    have hpt (θ : ℝ) : @fourier (2 * π) (-n) θ • F θ =
        (h θ : ℂ) * Complex.exp (-(((n : ℤ) : ℝ) * θ : ℝ) * Complex.I) := by
      rw [fourier_coe_apply, smul_eq_mul, mul_comm _ (F θ)]
      have hFθ : F θ = (h θ : ℂ) := rfl
      rw [hFθ]; congr 2
      have h2pi : (2 * (π : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      push_cast; field_simp [h2pi]
    simp_rw [hpt]
    have hexp (θ : ℝ) : (h θ : ℂ) * Complex.exp (-(((n : ℤ) : ℝ) * θ : ℝ) * Complex.I) =
        ((h θ * Real.cos (n.natAbs * θ) : ℝ) : ℂ) +
          (if (0 : ℤ) ≤ n then -Complex.I else Complex.I) *
            ((h θ * Real.sin (n.natAbs * θ) : ℝ) : ℂ) := by
      rw [show -(((n : ℤ) : ℝ) * θ : ℝ) * Complex.I = (((-(n : ℝ) * θ : ℝ) : ℂ) * Complex.I) by
        push_cast; ring, Complex.exp_mul_I]
      by_cases hn0 : (0 : ℤ) ≤ n
      · have hcast : (n : ℝ) = (n.natAbs : ℝ) := by
          rw [← Int.cast_natCast]
          exact congrArg Int.cast (Int.natAbs_of_nonneg hn0).symm
        simp only [hn0, ↓reduceIte]
        rw [hcast]
        simp only [neg_mul, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_natCast,
          Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]; ring
      · have hcast : (n : ℝ) = -(n.natAbs : ℝ) := by
          rw [← Int.cast_natCast, ← Int.cast_neg]
          exact congrArg Int.cast (by
            have h1 := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hn0)
            omega)
        simp only [hn0, ↓reduceIte]
        rw [hcast]
        simp only [neg_neg, Complex.ofReal_mul, Complex.ofReal_natCast,
          Complex.ofReal_cos, Complex.ofReal_sin]; ring
    simp_rw [hexp]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun θ ↦
          ((h θ * Real.cos (n.natAbs * θ) : ℝ) : ℂ)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun θ ↦ (if (0 : ℤ) ≤ n then -Complex.I else Complex.I) *
          ((h θ * Real.sin (n.natAbs * θ) : ℝ) : ℂ)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal, hcos n.natAbs, hsin n.natAbs]
    simp
  intro θ
  have h1 := DFunLike.congr_fun hF0 (θ : AddCircle (2 * π))
  simpa [F] using h1

private lemma eq_zero_on_openUnitDisk_of_forall_angProj_eq_zero {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_an : AnalyticOnNhd ℝ g (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))))
    (hcos : ∀ k : ℕ, ∀ r ∈ Ioo (-1 : ℝ) 1, angProj g (fun θ ↦ Real.cos (k * θ)) r = 0)
    (hsin : ∀ k : ℕ, ∀ r ∈ Ioo (-1 : ℝ) 1, angProj g (fun θ ↦ Real.sin (k * θ)) r = 0) :
    ∀ p ∈ (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))), g p = 0 := by
  intro p hp
  rcases eq_or_ne p 0 with rfl | hp0
  · let ray : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, 0]
    have hray0 : ray 0 = 0 := by ext i; fin_cases i <;> simp [ray]
    have hray_cont : Continuous ray :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
        (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
    have hlim : Tendsto (fun t : ℝ ↦ g (ray t)) (𝓝[>] 0) (𝓝 (g 0)) :=
      ((hg_an 0 (by simp [coe_openUnitDisk])).continuousAt.tendsto.comp
        ((hray_cont.continuousAt (x := 0)).tendsto.trans (by rw [hray0]))).mono_left
          nhdsWithin_le_nhds
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hpol_t : ∀ θ : ℝ, g (polarVec2D t θ) = 0 :=
      eq_zero_of_forall_integral_cos_sin_eq_zero
        (hg_an.continuousOn.comp_continuous (continuous_polarVec2D_right t) fun θ ↦ by
          rw [coe_openUnitDisk, mem_ball_zero_iff, norm_polarVec2D, abs_of_pos ht.1]
          exact ht.2)
        (fun θ ↦ congrArg g (periodic_polarVec2D t θ))
        (fun k ↦ hcos k t ⟨by linarith [ht.1], ht.2⟩)
        (fun k ↦ hsin k t ⟨by linarith [ht.1], ht.2⟩)
    simpa [ray, polarVec2D_def] using (hpol_t 0).symm
  · have hr_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
    have hr_lt : ‖p‖ < 1 := by simpa [coe_openUnitDisk] using hp
    let θp : ℝ := Complex.arg (⟨p 0, p 1⟩ : ℂ)
    have hpol_p : polarVec2D ‖p‖ θp = p := by
      have hnorm_c : ‖(⟨p 0, p 1⟩ : ℂ)‖ = ‖p‖ := by
        rw [Complex.norm_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [Complex.normSq_apply, Real.norm_eq_abs, sq]
      ext i; fin_cases i
      · simpa [polarVec2D_def, θp, hnorm_c] using Complex.norm_mul_cos_arg (⟨p 0, p 1⟩ : ℂ)
      · simpa [polarVec2D_def, θp, hnorm_c] using Complex.norm_mul_sin_arg (⟨p 0, p 1⟩ : ℂ)
    have hpol_eq := eq_zero_of_forall_integral_cos_sin_eq_zero
      (hg_an.continuousOn.comp_continuous (continuous_polarVec2D_right ‖p‖) fun θ ↦ by
        rw [coe_openUnitDisk, mem_ball_zero_iff, norm_polarVec2D, abs_of_pos hr_pos]
        exact hr_lt)
      ((periodic_polarVec2D ‖p‖).comp g)
      (fun k ↦ hcos k ‖p‖ ⟨by linarith, hr_lt⟩)
      (fun k ↦ hsin k ‖p‖ ⟨by linarith, hr_lt⟩) θp
    change g (polarVec2D ‖p‖ θp) = 0 at hpol_eq
    rwa [hpol_p] at hpol_eq

private lemma exists_analytic_helmholtz_of_testFunction
    {u : W1p volume openUnitDisk 2} {kappa : ℝ} (hκ_pos : 0 < kappa)
    (heig : ∀ φ : 𝓓(openUnitDisk, ℝ),
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 u
          (W1p.ofTestFunctionₗ volume openUnitDisk 2 φ) =
        kappa * ⟪W1p.value u,
          W1p.value (W1p.ofTestFunctionₗ volume openUnitDisk 2 φ)⟫_ℝ) :
    ∃ g : EuclideanSpace ℝ (Fin 2) → ℝ,
      AnalyticOnNhd ℝ g (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) ∧
      W1p.value u =ᵐ[volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))] g ∧
      ∀ p ∈ (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))),
        Δ g p = -Real.sqrt kappa ^ 2 * g p := by
  have h1 := uniformlyEllipticOn_const_one_one (X := EuclideanSpace ℝ (Fin 2)) (n := Fin 2)
    (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))
  have hcoeff0 : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) x)
      ((0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x)
      ((0 : EuclideanSpace ℝ (Fin 2) → ℝ) x)) ⊤
      (volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))) :=
    memLp_energyIntegrand_of_bounds (mu := volume) (Omega := openUnitDisk)
      h1.upper_nonneg aestronglyMeasurable_const aestronglyMeasurable_const
      aestronglyMeasurable_const (fun _ hx eta xi ↦ h1.upper_bound hx eta xi)
      (beta := 0) (fun _ _ ↦ le_of_eq (norm_zero (E := EuclideanSpace ℝ (Fin 2))))
      (gamma := 0) (fun _ _ ↦ le_of_eq (norm_zero (E := ℝ)))
  have heq_pot : ∀ φ : 𝓓(openUnitDisk, ℝ),
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 (fun _ ↦ -kappa)
          u (W1p.ofTestFunctionₗ volume openUnitDisk 2 φ) =
        ∫ x in (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))), (0 : ℝ) * φ x := fun φ ↦ by
    have hm := energyFormH1_mass_sub_const (a := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (b := (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
      (c := (0 : EuclideanSpace ℝ (Fin 2) → ℝ)) hcoeff0 kappa
      u (W1p.ofTestFunctionₗ volume openUnitDisk 2 φ)
    have h0sub : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ) - kappa) = fun _ ↦ -kappa :=
      funext fun _ ↦ zero_sub kappa
    have heq_rhs : (∫ x in (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))),
          (0 : ℝ) * φ x) = 0 := by
      simp_rw [zero_mul, integral_zero]
    rw [heq_rhs]
    exact h0sub ▸ hm.trans (sub_eq_zero.mpr (heig φ))
  obtain ⟨g, hg_an, hug, hg_pde⟩ :=
    exists_analyticOnNhd_ae_eq_of_forall_energyFormH1_ofTestFunctionₗ (n := 2)
      (Omega := openUnitDisk) (W := fun _ ↦ -kappa) (F := fun _ ↦ (0 : ℝ))
      (fun _ _ ↦ analyticAt_const) (fun _ _ ↦ analyticAt_const) heq_pot
  refine ⟨g, hg_an, hug, fun p hp ↦ ?_⟩
  have hpde := hg_pde p hp
  rw [Real.sq_sqrt hκ_pos.le]; linarith

/-- **Real-analytic angular Bessel decomposition on the unit disk.** Any nonzero Dirichlet
eigenfunction `u ∈ W^{1,2}_0(D_1)` of `-Δ` at eigenvalue `kappa` satisfies `0 < kappa`, agrees
a.e. with a real-analytic function `g` on `openUnitDisk`, has cosine/sine angular projections
`α k * J_k(√kappa * r)` and `β k * J_k(√kappa * r)`, satisfies `α k * J_k(√kappa) = 0` and
`β k * J_k(√kappa) = 0`, and has at least one nonzero coefficient. -/
theorem exists_analytic_decomp_of_isDirichletEigenvalue_openUnitDisk
    {u : W1p0 volume openUnitDisk 2} (hu0 : u ≠ 0) {kappa : ℝ}
    (heig : ∀ v : W1p0 volume openUnitDisk 2,
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
          (u : W1p volume openUnitDisk 2) (v : W1p volume openUnitDisk 2) =
        kappa * ⟪W1p.value (u : W1p volume openUnitDisk 2),
          W1p.value (v : W1p volume openUnitDisk 2)⟫_ℝ) :
    0 < kappa ∧ ∃ (g : EuclideanSpace ℝ (Fin 2) → ℝ) (α β : ℕ → ℝ),
      AnalyticOnNhd ℝ g (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) ∧
      W1p.value (u : W1p volume openUnitDisk 2)
        =ᵐ[volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))] g ∧
      (∀ k : ℕ, ∀ r ∈ Ioo (-1 : ℝ) 1,
        (∫ θ in (0 : ℝ)..(2 * π),
          g (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]) * Real.cos (k * θ)) =
          α k * Real.besselJ (k : ℝ) (Real.sqrt kappa * r)) ∧
      (∀ k : ℕ, ∀ r ∈ Ioo (-1 : ℝ) 1,
        (∫ θ in (0 : ℝ)..(2 * π),
          g (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]) * Real.sin (k * θ)) =
          β k * Real.besselJ (k : ℝ) (Real.sqrt kappa * r)) ∧
      (∀ k : ℕ, α k * Real.besselJ (k : ℝ) (Real.sqrt kappa) = 0 ∧
        β k * Real.besselJ (k : ℝ) (Real.sqrt kappa) = 0) ∧
      (∃ k : ℕ, α k ≠ 0 ∨ β k ≠ 0) := by
  have hκ_pos : 0 < kappa := pos_of_isDirichletEigenvalue_laplacian_of_subset_ball
    (z := 0) (R := 1) (fun _ h ↦ h) ((isDirichletEigenvalue_iff _).mpr ⟨u, hu0, heig⟩)
  have hs_pos : 0 < Real.sqrt kappa := Real.sqrt_pos.mpr hκ_pos
  obtain ⟨g, hg_an, hug, hΔ⟩ := exists_analytic_helmholtz_of_testFunction hκ_pos
    fun φ ↦ heig ⟨W1p.ofTestFunctionₗ volume openUnitDisk 2 φ,
      W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  have hcos_ode (k : ℕ) (θ : ℝ) :
      deriv (deriv (fun φ ↦ Real.cos ((k : ℝ) * φ))) θ =
        -(k : ℝ) ^ 2 * Real.cos ((k : ℝ) * θ) := by
    have h1 : deriv (fun φ ↦ Real.cos ((k : ℝ) * φ)) =
        fun φ ↦ -(k : ℝ) * Real.sin ((k : ℝ) * φ) :=
      funext fun φ ↦ (((Real.hasDerivAt_cos ((k : ℝ) * φ)).comp φ
        ((hasDerivAt_id' φ).const_mul (k : ℝ))).congr_deriv (by ring)).deriv
    rw [h1]
    exact ((((Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ
      ((hasDerivAt_id' θ).const_mul (k : ℝ))).const_mul (-(k : ℝ))).congr_deriv (by ring)).deriv
  have hsin_ode (k : ℕ) (θ : ℝ) :
      deriv (deriv (fun φ ↦ Real.sin ((k : ℝ) * φ))) θ =
        -(k : ℝ) ^ 2 * Real.sin ((k : ℝ) * θ) := by
    have h1 : deriv (fun φ ↦ Real.sin ((k : ℝ) * φ)) =
        fun φ ↦ (k : ℝ) * Real.cos ((k : ℝ) * φ) :=
      funext fun φ ↦ (((Real.hasDerivAt_sin ((k : ℝ) * φ)).comp φ
        ((hasDerivAt_id' φ).const_mul (k : ℝ))).congr_deriv (by ring)).deriv
    rw [h1]
    exact ((((Real.hasDerivAt_cos ((k : ℝ) * θ)).comp θ
      ((hasDerivAt_id' θ).const_mul (k : ℝ))).const_mul (k : ℝ)).congr_deriv (by ring)).deriv
  have hcos_proj : ∀ k : ℕ, ∃ αk : ℝ, ∀ r ∈ Ioo (-1 : ℝ) 1,
      angProj g (fun θ ↦ Real.cos (k * θ)) r =
        αk * Real.besselJ (k : ℝ) (Real.sqrt kappa * r) :=
    fun k ↦ exists_eq_mul_besselJ_of_angProj hg_an hs_pos hΔ (by fun_prop)
      (fun θ ↦ by
        rw [show (k : ℝ) * (θ + 2 * π) = (k : ℝ) * θ + (k : ℕ) * (2 * π) by ring,
          Real.cos_add_nat_mul_two_pi]) (hcos_ode k)
  have hsin_proj : ∀ k : ℕ, ∃ βk : ℝ, ∀ r ∈ Ioo (-1 : ℝ) 1,
      angProj g (fun θ ↦ Real.sin (k * θ)) r =
        βk * Real.besselJ (k : ℝ) (Real.sqrt kappa * r) :=
    fun k ↦ exists_eq_mul_besselJ_of_angProj hg_an hs_pos hΔ (by fun_prop)
      (fun θ ↦ by
        rw [show (k : ℝ) * (θ + 2 * π) = (k : ℝ) * θ + (k : ℕ) * (2 * π) by ring,
          Real.sin_add_nat_mul_two_pi]) (hsin_ode k)
  choose α hα using hcos_proj
  choose β hβ using hsin_proj
  have hbd_zero : ∀ k : ℕ, α k * Real.besselJ (k : ℝ) (Real.sqrt kappa) = 0 ∧
      β k * Real.besselJ (k : ℝ) (Real.sqrt kappa) = 0 := fun k ↦
    ⟨angProj_mul_besselJ_eq_zero_of_w1p0 hg_an hug (by fun_prop)
      (fun θ ↦ Real.abs_cos_le_one _) hs_pos (hα k),
     angProj_mul_besselJ_eq_zero_of_w1p0 hg_an hug (by fun_prop)
      (fun θ ↦ Real.abs_sin_le_one _) hs_pos (hβ k)⟩
  have hne : ∃ k : ℕ, α k ≠ 0 ∨ β k ≠ 0 := by
    by_contra! hzero
    have hg0 := eq_zero_on_openUnitDisk_of_forall_angProj_eq_zero hg_an
      (fun k r hr ↦ by rw [hα k r hr, (hzero k).1, zero_mul])
      (fun k r hr ↦ by rw [hβ k r hr, (hzero k).2, zero_mul])
    have hu_val0 : W1p.value (u : W1p volume openUnitDisk 2) = 0 := by
      refine Lp.ext (hug.trans ?_)
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,
        Lp.coeFn_zero ℝ 2 (volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))))]
        with p hp hp0
      rw [hg0 p hp, hp0]; rfl
    exact hu0 (Subtype.ext (W1p.ext_value (by rw [hu_val0, ← W1p0.valueL_apply, map_zero])))
  refine ⟨hκ_pos, g, α, β, hg_an, hug, fun k r hr ↦ ?_, fun k r hr ↦ ?_, hbd_zero, hne⟩
  · simpa only [angProj, polarVec2D_def] using hα k r hr
  · simpa only [angProj, polarVec2D_def] using hβ k r hr

/-- **Complete Dirichlet spectrum of $-\Delta$ on the unit disk $D_1$.**
A real number $\kappa$ is a Dirichlet eigenvalue of $-\Delta$ on `TauCeti.PDE.openUnitDisk` if and
only if $\kappa = j_{k, m}^2$ for some $k \in \mathbb{N}$ and $m \ge 1$. -/
theorem isDirichletEigenvalue_laplacian_openUnitDisk_iff {kappa : ℝ} :
    IsDirichletEigenvalue volume openUnitDisk (fun _ ↦ 1) 0 0 kappa ↔
      ∃ k m : ℕ, 1 ≤ m ∧ kappa = Real.besselJNatZero k m ^ 2 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨u, hu0, heig⟩ := (isDirichletEigenvalue_iff _).mp h
    obtain ⟨hκ_pos, _, α, β, _, _, _, _, hbd_zero, k, hne⟩ :=
      exists_analytic_decomp_of_isDirichletEigenvalue_openUnitDisk hu0 heig
    have hs0 : Real.besselJ (k : ℝ) (Real.sqrt kappa) = 0 := by
      rcases hne with hα | hβ
      · exact (mul_eq_zero.mp (hbd_zero k).1).resolve_left hα
      · exact (mul_eq_zero.mp (hbd_zero k).2).resolve_left hβ
    obtain ⟨m, hm, hm_eq⟩ := (Real.besselJ_natCast_eq_zero_iff_exists_besselJNatZero k
      (Real.sqrt_pos.mpr hκ_pos)).mp hs0
    exact ⟨k, m, hm, by rw [← hm_eq, Real.sq_sqrt hκ_pos.le]⟩
  · rintro ⟨k, m, hm, rfl⟩
    exact isDirichletEigenvalue_laplacian_openUnitDisk k hm

/-- Ordering of Bessel zeros: $j_{0, 1} \le j_{k, m}$ for all $k \in \mathbb{N}$ and $m \ge 1$. -/
lemma besselJNatZero_zero_one_le (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    Real.besselJNatZero 0 1 ≤ Real.besselJNatZero k m := by
  have hk1 : ∀ j : ℕ, Real.besselJNatZero 0 1 ≤ Real.besselJNatZero j 1 := fun j ↦ by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact ih.trans (Real.besselJNatZero_lt_succ_order_lt_succ j le_rfl).1.le
  exact (hk1 k).trans ((Real.strictMono_besselJNatZero k).monotone hm)

/-- **Least Dirichlet eigenvalue on the unit disk.** The principal Dirichlet eigenvalue
$j_{0, 1}^2$ is the least element of the Dirichlet spectrum of $-\Delta$ on
`TauCeti.PDE.openUnitDisk`. -/
theorem isLeast_isDirichletEigenvalue_laplacian_openUnitDisk :
    IsLeast {kappa | IsDirichletEigenvalue volume openUnitDisk (fun _ ↦ 1) 0 0 kappa}
      (Real.besselJNatZero 0 1 ^ 2) := by
  refine ⟨isDirichletEigenvalue_laplacian_openUnitDisk 0 le_rfl, fun kappa hkappa ↦ ?_⟩
  obtain ⟨k, m, hm, rfl⟩ := isDirichletEigenvalue_laplacian_openUnitDisk_iff.mp hkappa
  exact pow_le_pow_left₀ (Real.besselJNatZero_pos 0 le_rfl).le (besselJNatZero_zero_one_le k hm) 2

/-- **First Dirichlet eigenvalue on the unit disk.** For any boundedness and coercivity witnesses
on `TauCeti.PDE.openUnitDisk`, `firstDirichletEigenvalue hcoeff hcoercive = j_{0, 1}^2`. -/
theorem firstDirichletEigenvalue_laplacian_openUnitDisk
    (hcoeff : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) x)
        ((0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x)
        ((0 : EuclideanSpace ℝ (Fin 2) → ℝ) x)) ⊤
        (volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) :
    firstDirichletEigenvalue hcoeff hcoercive = Real.besselJNatZero 0 1 ^ 2 := by
  have hsymm : ∀ u v : W1p0 volume openUnitDisk 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume openUnitDisk 2)
          (v : W1p volume openUnitDisk 2) =
        energyFormH1 (fun _ ↦ 1) 0 0 (v : W1p volume openUnitDisk 2)
          (u : W1p volume openUnitDisk 2) :=
    fun u v ↦ energyFormH1_comm_of_isSymm_ae (ae_of_all _ fun _ ↦ Matrix.isSymm_one) _ _
  have hne : (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    ⟨0, by simp [coe_openUnitDisk]⟩
  exact le_antisymm
    (firstDirichletEigenvalue_le hcoeff hcoercive
      (isDirichletEigenvalue_laplacian_openUnitDisk 0 le_rfl))
    (isLeast_isDirichletEigenvalue_laplacian_openUnitDisk.2
      (isDirichletEigenvalue_first hcoeff hcoercive Metric.isBounded_ball hsymm hne))

end UnitDiskBessel

end CylinderSpectrum
