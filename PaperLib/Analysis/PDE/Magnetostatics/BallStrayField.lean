/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.CliffordAnalysis.BallGaussGreen
public import PaperLib.Analysis.PDE.Magnetostatics.StrayField
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Ball Stray Fields and the Uniform Single-Domain Property

Building on the distributional static Maxwell characterization in
`PaperLib.Analysis.PDE.Magnetostatics.StrayField` and the Euclidean ball Gauss--Green theorem in
`PaperLib.Analysis.HarmonicAnalysis.CliffordAnalysis.BallGaussGreen`, this module develops two
classical results in three-dimensional magnetostatics on Euclidean balls
$B_R = B(0, R) \subset \mathbb{R}^3$:

1. **Piecewise-harmonic ball stray-field theorem**: if a divergence-free magnetization
   $m \in C(\overline{B_R}; \mathbb{R}^3) \cap C^1(B_R; \mathbb{R}^3)$ admits a continuous
   scalar potential $\Phi : \mathbb{R}^3 \to \mathbb{R}$ that is $C^2$ and harmonic on $B_R$ and
   on $\mathbb{R}^3 \setminus \overline{B_R}$, whose interior and exterior gradients extend
   continuously to $\partial B_R$, satisfies the normal-flux jump condition
   $\langle m - \nabla \Phi_{\mathrm{in}}, \nu \rangle = \langle -\nabla \Phi_{\mathrm{ext}},
   \nu \rangle$ on $\partial B_R$, and obeys the dipole decay bounds
   $|\Phi(x)| \le C / \|x\|^2$ and $\|\nabla \Phi(x)\| \le C / \|x\|^3$ for $\|x\| > R$, then the
   demagnetizing field $H_d(E_{B_R} m)$ equals $-\nabla \Phi$ almost everywhere on $\mathbb{R}^3$
   and the self-energy equals $\int_{B_R} \langle \nabla \Phi, m \rangle\,\mathrm{d}x$.
2. **Uniform single-domain property on Euclidean balls** (Osborn 1945, Brown 1962, Di Fratta 2016):
   for every constant magnetization $\sigma \in \mathbb{R}^3$ on $B_R$, the interior stray field is
   uniform and equals $-\frac{1}{3}\sigma$, the self-energy equals
   $\frac{1}{3}\|\sigma\|_{L^2(B_R)}^2 = \frac{4}{9}\pi R^3 \|\sigma\|^2$, and every
   $m \in L^2(B_R; \mathbb{R}^3)$ satisfies the mean-magnetization lower bound
   $E_{\mathrm{mag}}(B_R, m) \ge \frac{1}{3}|B_R|\,\|\overline{m}\|^2$.

## Main declarations

* Exterior ball divergence theorem:
  `PaperLib.Magnetostatics.integral_fderivDivergence_compl_closedBall_eq_neg_sphere`.
* Piecewise-harmonic ball stray-field characterization:
  `PaperLib.Magnetostatics.piecewiseBallStrayField`,
  `PaperLib.Magnetostatics.piecewiseBallStrayField_def`,
  `PaperLib.Magnetostatics.piecewiseBallStrayField_of_mem_ball`,
  `PaperLib.Magnetostatics.piecewiseBallStrayField_of_notMem_ball`,
  `PaperLib.Magnetostatics.memLp_piecewiseBallStrayField`,
  `PaperLib.Magnetostatics.demagField_eq_piecewiseBallStrayField`,
  `PaperLib.Magnetostatics.demagField_eq_neg_grad_of_piecewiseHarmonic_ball`,
  `PaperLib.Magnetostatics.magnetostaticEnergy_eq_integral_grad_of_piecewiseHarmonic_ball`.
* Uniform magnetization on a ball and Osborn--Brown--Di Fratta lower bound:
  `PaperLib.Magnetostatics.memLp_const_ball`, `PaperLib.Magnetostatics.constBallLp`,
  `PaperLib.Magnetostatics.constBallLp_def`, `PaperLib.Magnetostatics.coeFn_constBallLp`,
  `PaperLib.Magnetostatics.norm_constBallLp_sq`,
  `PaperLib.Magnetostatics.uniformBallPotential`,
  `PaperLib.Magnetostatics.uniformBallPotential_def`,
  `PaperLib.Magnetostatics.uniformBallPotential_of_norm_le`,
  `PaperLib.Magnetostatics.uniformBallPotential_of_norm_gt`,
  `PaperLib.Magnetostatics.uniformBallExtGradient`,
  `PaperLib.Magnetostatics.uniformBallExtGradient_def`,
  `PaperLib.Magnetostatics.continuous_uniformBallPotential`,
  `PaperLib.Magnetostatics.gradient_uniformBallPotential_ball`,
  `PaperLib.Magnetostatics.gradient_uniformBallPotential_compl_closedBall`,
  `PaperLib.Magnetostatics.laplacian_uniformBallPotential_ball`,
  `PaperLib.Magnetostatics.laplacian_uniformBallPotential_compl_closedBall`,
  `PaperLib.Magnetostatics.memLp_uniformBallStrayField`,
  `PaperLib.Magnetostatics.demagField_constBallLp`,
  `PaperLib.Magnetostatics.demagField_constBallLp_ae`,
  `PaperLib.Magnetostatics.magnetostaticEnergy_constBallLp`,
  `PaperLib.Magnetostatics.magnetostaticEnergy_constBallLp_eq_pi`,
  `PaperLib.Magnetostatics.magnetostaticEnergy_ball_ge_mean`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter IncompressibleNavierStokes InnerProductSpace Laplacian
  MeasureTheory Metric PaperLib.MeasureTheory Set
open scoped ContDiff ENNReal Gradient InnerProductSpace RealInnerProductSpace SchwartzMap Topology

namespace PaperLib.Magnetostatics

/-! ### Exterior Ball Divergence Theorem and Differential-Calculus Helpers -/

section ExteriorDivergence

private lemma fderivDivergence_smul_at {f : Vec3 → ℝ} {F : Vec3 → Vec3} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hF : DifferentiableAt ℝ F x) :
    fderivDivergence (fun y ↦ f y • F y) x =
      ⟪_root_.gradient f x, F x⟫_ℝ + f x * fderivDivergence F x := by
  have hterm : ∀ j : Fin 3,
      fderiv ℝ (fun y : Vec3 ↦ f y * F y j) x (EuclideanSpace.single j 1) =
        fderiv ℝ f x (EuclideanSpace.single j 1) * F x j +
          f x * fderiv ℝ (fun y : Vec3 ↦ F y j) x (EuclideanSpace.single j 1) := fun j ↦ by
    have hFj : DifferentiableAt ℝ (fun y : Vec3 ↦ F y j) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hF
    rw [(hf.hasFDerivAt.fun_mul hFj.hasFDerivAt).fderiv]; simp; ring
  have hgrad_coord : ∀ j : Fin 3,
      fderiv ℝ f x (EuclideanSpace.single j 1) = _root_.gradient f x j := fun j ↦ by
    rw [_root_.gradient, ← InnerProductSpace.toDual_symm_apply, real_inner_comm,
      EuclideanSpace.inner_single_left, conj_trivial, one_mul]
  simp only [fderivDivergence_apply, PiLp.smul_apply, smul_eq_mul, hterm, Finset.sum_add_distrib,
    ← Finset.mul_sum, hgrad_coord, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma fderivDivergence_gradient_eq_laplacian_at {Φ : Vec3 → ℝ} {x : Vec3}
    (hΦ : ContDiffAt ℝ 2 Φ x) :
    fderivDivergence (_root_.gradient Φ) x = Δ Φ x := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ Φ) x :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hdiff,
    fderivDivergence_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcoord : (fun y : Vec3 ↦ _root_.gradient Φ y j) =
      fun y : Vec3 ↦ fderiv ℝ Φ y (EuclideanSpace.single j 1) := by
    ext y
    exact (by
      rw [_root_.gradient, ← InnerProductSpace.toDual_symm_apply, real_inner_comm,
        EuclideanSpace.inner_single_left, conj_trivial, one_mul] :
      fderiv ℝ Φ y (EuclideanSpace.single j 1) = _root_.gradient Φ y j).symm
  rw [hcoord]
  simp [EuclideanSpace.basisFun_apply]

private lemma contDiffOn_of_eqOn_gradient {Φ : Vec3 → ℝ} {g : Vec3 → Vec3} {U : Set Vec3}
    (hU : IsOpen U) (hΦ : ContDiffOn ℝ 2 Φ U) (hg : ∀ x ∈ U, _root_.gradient Φ x = g x) :
    ContDiffOn ℝ 1 g U :=
  ((InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp_contDiffOn
    (hΦ.fderiv_of_isOpen hU (by norm_num))).congr fun x hx ↦ (hg x hx).symm

private lemma fderivDivergence_eq_laplacian_of_eqOn_gradient {Φ : Vec3 → ℝ} {g : Vec3 → Vec3}
    {U : Set Vec3} (hU : IsOpen U) (hΦ : ContDiffOn ℝ 2 Φ U)
    (hg : ∀ x ∈ U, _root_.gradient Φ x = g x) {x : Vec3} (hx : x ∈ U) :
    fderivDivergence g x = Δ Φ x := by
  have hev : g =ᶠ[𝓝 x] _root_.gradient Φ :=
    eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ (hg y hy).symm
  have hdiv_eq : fderivDivergence g x = fderivDivergence (_root_.gradient Φ) x := by
    simp only [fderivDivergence_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hevj : (fun y : Vec3 ↦ g y j) =ᶠ[𝓝 x] fun y : Vec3 ↦ _root_.gradient Φ y j :=
      hev.mono fun y hy ↦ congrArg (· j) hy
    rw [hevj.fderiv_eq]
  rw [hdiv_eq, fderivDivergence_gradient_eq_laplacian_at (hΦ.contDiffAt (hU.mem_nhds hx))]

private lemma fderivDivergence_add_at {F G : Vec3 → Vec3} {x : Vec3}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    fderivDivergence (fun y ↦ F y + G y) x = fderivDivergence F x + fderivDivergence G x := by
  simp only [fderivDivergence_apply, PiLp.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hFj : DifferentiableAt ℝ (fun y : Vec3 ↦ F y j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hF
  have hGj : DifferentiableAt ℝ (fun y : Vec3 ↦ G y j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hG
  rw [(hFj.hasFDerivAt.fun_add hGj.hasFDerivAt).fderiv, add_apply]

private lemma fderivDivergence_neg_at {F : Vec3 → Vec3} (x : Vec3) :
    fderivDivergence (fun y ↦ -F y) x = -fderivDivergence F x := by
  simp only [fderivDivergence_apply, PiLp.neg_apply, fderiv_fun_neg, neg_apply,
    Finset.sum_neg_distrib]

private lemma fderivDivergence_sub_at {F G : Vec3 → Vec3} {x : Vec3}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    fderivDivergence (fun y ↦ F y - G y) x = fderivDivergence F x - fderivDivergence G x := by
  have heq : (fun y : Vec3 ↦ F y - G y) = fun y ↦ F y + (-G) y := by ext y; simp [sub_eq_add_neg]
  rw [heq, fderivDivergence_add_at hF hG.neg, show fderivDivergence (-G) x = -fderivDivergence G x
    from fderivDivergence_neg_at x, sub_eq_add_neg]

private lemma fderivDivergence_vecCurl_eq_zero {ψ : Vec3 → Vec3} (hψ : ContDiff ℝ 2 ψ)
    (x : Vec3) : fderivDivergence (vecCurl ψ) x = 0 := by
  rw [fderivDivergence_apply]
  simpa only [IncompressibleNavierStokes.spatialDiv_apply] using
    PaperLib.PDE.spatialDiv_vecCurl_eq_zero hψ x

private lemma integral_fderivDivergence_ball_sdiff_ball {R r ρ : ℝ} (hR : 0 < R)
    (hr : R < r) (hρ : r < ρ) {F : Vec3 → Vec3}
    (hF_cd : ContDiffOn ℝ 1 F (Metric.closedBall (0 : Vec3) R)ᶜ) :
    ∫ x in Metric.ball (0 : Vec3) ρ \ Metric.ball (0 : Vec3) r, fderivDivergence F x =
      (∫ y in Metric.sphere (0 : Vec3) ρ, ⟪F y, ‖y‖⁻¹ • y⟫_ℝ ∂μHE[2]) -
        ∫ y in Metric.sphere (0 : Vec3) r, ⟪F y, ‖y‖⁻¹ • y⟫_ℝ ∂μHE[2] := by
  let b : ContDiffBump (0 : Vec3) := ⟨(2 * R + r) / 3, (R + 2 * r) / 3, by linarith, by linarith⟩
  let Ftilde : Vec3 → Vec3 := fun y ↦ (1 - b y) • F y
  have hFtilde_cd : ContDiff ℝ 1 Ftilde := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : ‖y‖ < (2 * R + r) / 3
    · refine (contDiffAt_const (c := (0 : Vec3))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hy)] with z hz
      simp [Ftilde, b.one_of_mem_closedBall (ball_subset_closedBall hz)]
    · have hy_ext : y ∈ (Metric.closedBall (0 : Vec3) R)ᶜ := by
        simpa [mem_closedBall_zero_iff] using (by linarith [not_lt.mp hy] : R < ‖y‖)
      exact (contDiffAt_const.sub (b.contDiffAt (n := 1))).smul
        (hF_cd.contDiffAt (isClosed_closedBall.isOpen_compl.mem_nhds hy_ext))
  have hFtilde_eq : ∀ {y : Vec3}, (R + 2 * r) / 3 ≤ ‖y‖ → Ftilde y = F y := fun {y} hy ↦ by
    simp [Ftilde, b.zero_of_le_dist (by simpa [dist_zero_right] using hy)]
  have hFtilde_div_eq : ∀ {y : Vec3}, (R + 2 * r) / 3 < ‖y‖ →
      fderivDivergence Ftilde y = fderivDivergence F y := fun {y} hy ↦ by
    have hev : Ftilde =ᶠ[𝓝 y] F := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
      exact hFtilde_eq (le_of_lt hz)
    simp only [fderivDivergence_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hevj : (fun z : Vec3 ↦ Ftilde z j) =ᶠ[𝓝 y] fun z : Vec3 ↦ F z j :=
      hev.mono fun z hz ↦ congrArg (· j) hz
    rw [hevj.fderiv_eq]
  have hr0 : 0 < r := hR.trans hr
  have hρ0 : 0 < ρ := hr0.trans hρ
  obtain ⟨hi_ρ, -, hgg_ρ⟩ := (isGaussGreenBoundaryDomain_iff.mp
    (isGaussGreenBoundaryDomain_ball (n := 3) (by omega) 0 hρ0)).2.2.2.2.2.2.2 Ftilde hFtilde_cd
  obtain ⟨-, -, hgg_r⟩ := (isGaussGreenBoundaryDomain_iff.mp
    (isGaussGreenBoundaryDomain_ball (n := 3) (by omega) 0 hr0)).2.2.2.2.2.2.2 Ftilde hFtilde_cd
  rw [ballGaussGreenBundle_boundaryMeasure, Measure.restrict_restrict_of_subset subset_rfl,
    frontier_ball 0 hρ0.ne', ballGaussGreenBundle_outwardNormal] at hgg_ρ
  rw [ballGaussGreenBundle_boundaryMeasure, Measure.restrict_restrict_of_subset subset_rfl,
    frontier_ball 0 hr0.ne', ballGaussGreenBundle_outwardNormal] at hgg_r
  have hsdiff :
      (∫ x in Metric.ball (0 : Vec3) ρ \ Metric.ball (0 : Vec3) r, fderivDivergence F x) =
        (∫ x in Metric.ball (0 : Vec3) ρ, fderivDivergence Ftilde x) -
          ∫ x in Metric.ball (0 : Vec3) r, fderivDivergence Ftilde x := by
    rw [← setIntegral_sdiff measurableSet_ball hi_ρ (ball_subset_ball hρ.le)]
    refine setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) fun x hx ↦ ?_
    have hx_ge : r ≤ ‖x‖ := not_lt.mp (mem_ball_zero_iff.not.mp hx.2)
    exact (hFtilde_div_eq (by linarith)).symm
  have hbd_ρ :
      (∫ y in Metric.sphere (0 : Vec3) ρ, ⟪Ftilde y, ‖y - 0‖⁻¹ • (y - 0)⟫_ℝ ∂μHE[2]) =
        ∫ y in Metric.sphere (0 : Vec3) ρ, ⟪F y, ‖y‖⁻¹ • y⟫_ℝ ∂μHE[2] :=
    setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ by
      rw [sub_zero, hFtilde_eq (by linarith [mem_sphere_zero_iff_norm.mp hy])]
  have hbd_r :
      (∫ y in Metric.sphere (0 : Vec3) r, ⟪Ftilde y, ‖y - 0‖⁻¹ • (y - 0)⟫_ℝ ∂μHE[2]) =
        ∫ y in Metric.sphere (0 : Vec3) r, ⟪F y, ‖y‖⁻¹ • y⟫_ℝ ∂μHE[2] :=
    setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ by
      rw [sub_zero, hFtilde_eq (by linarith [mem_sphere_zero_iff_norm.mp hy])]
  rw [hsdiff, hgg_ρ, hgg_r, hbd_ρ, hbd_r]

private lemma setIntegral_sphere_radial_eq {r : ℝ} (hr : 0 < r) (F : Vec3 → Vec3) :
    (∫ y in Metric.sphere (0 : Vec3) r, ⟪F y, ‖y‖⁻¹ • y⟫_ℝ ∂μHE[2]) =
      r ^ 2 * ∫ u in Metric.sphere (0 : Vec3) 1, ⟪F (r • u), u⟫_ℝ ∂μHE[2] := by
  rw [TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one 2 (0 : Vec3) hr, smul_eq_mul]
  congr 1
  refine setIntegral_congr_fun isClosed_sphere.measurableSet fun u hu ↦ ?_
  have hnorm : ‖r • u‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp hu, mul_one]
  rw [zero_add, hnorm, inv_smul_smul₀ hr.ne']

private lemma measure_sphere_unit_lt_top :
    (μHE[2] : Measure Vec3) (Metric.sphere (0 : Vec3) 1) < ⊤ := by
  rw [show (2 : ℕ) = Module.finrank ℝ Vec3 - 1 by rw [finrank_euclideanSpace_fin],
    TauCeti.euclideanHausdorffMeasure_sphere_zero_one_eq_ofReal]
  exact ENNReal.ofReal_lt_top

private lemma tendsto_sphere_flux_atTop_zero {R : ℝ} (hR : 0 < R) {F : Vec3 → Vec3}
    (hdecay : ∃ C : ℝ, ∀ x : Vec3, R < ‖x‖ → ‖F x‖ ≤ C / ‖x‖ ^ 3) :
    Tendsto (fun ρ : ℝ ↦ ∫ y in Metric.sphere (0 : Vec3) ρ, ⟪F y, ‖y‖⁻¹ • y⟫_ℝ ∂μHE[2])
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hdecay
  let C' : ℝ := max C 0
  let M : ℝ := C' * (μHE[2] : Measure Vec3).real (Metric.sphere (0 : Vec3) 1)
  refine squeeze_zero_norm' ?_ (by simpa [mul_zero] using (tendsto_inv_atTop_zero.const_mul M))
  filter_upwards [eventually_gt_atTop R] with ρ hρ
  have hρ0 : 0 < ρ := hR.trans hρ
  rw [setIntegral_sphere_radial_eq hρ0, norm_mul, Real.norm_of_nonneg (sq_nonneg ρ)]
  have hle : ‖∫ u in Metric.sphere (0 : Vec3) 1, ⟪F (ρ • u), u⟫_ℝ ∂μHE[2]‖ ≤
      (C' / ρ ^ 3) * (μHE[2] : Measure Vec3).real (Metric.sphere (0 : Vec3) 1) := by
    refine norm_setIntegral_le_of_norm_le_const measure_sphere_unit_lt_top fun u hu ↦ ?_
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have hnorm : ‖ρ • u‖ = ρ := by rw [norm_smul, Real.norm_of_nonneg hρ0.le, hu1, mul_one]
    calc ‖⟪F (ρ • u), u⟫_ℝ‖
      _ ≤ ‖F (ρ • u)‖ * ‖u‖ := norm_inner_le_norm _ _
      _ = ‖F (ρ • u)‖ := by rw [hu1, mul_one]
      _ ≤ C / ‖ρ • u‖ ^ 3 := hC _ (hnorm.symm ▸ hρ)
      _ ≤ C' / ρ ^ 3 := by rw [hnorm]; gcongr; exact le_max_left C 0
  calc ρ ^ 2 * ‖∫ u in Metric.sphere (0 : Vec3) 1, ⟪F (ρ • u), u⟫_ℝ ∂μHE[2]‖
    _ ≤ ρ ^ 2 * ((C' / ρ ^ 3) * (μHE[2] : Measure Vec3).real (Metric.sphere (0 : Vec3) 1)) :=
        mul_le_mul_of_nonneg_left hle (sq_nonneg ρ)
    _ = M * ρ⁻¹ := by dsimp only [M]; field_simp

private lemma tendsto_sphere_flux_nhdsGT {R : ℝ} (hR : 0 < R) {F : Vec3 → Vec3}
    (hF_cont : ContinuousOn F (Metric.ball (0 : Vec3) R)ᶜ) :
    Tendsto (fun r : ℝ ↦ ∫ y in Metric.sphere (0 : Vec3) r, ⟪F y, ‖y‖⁻¹ • y⟫_ℝ ∂μHE[2])
      (𝓝[>] R) (𝓝 (∫ y in Metric.sphere (0 : Vec3) R, ⟪F y, ‖y‖⁻¹ • y⟫_ℝ ∂μHE[2])) := by
  have : IsFiniteMeasure ((μHE[2] : Measure Vec3).restrict (Metric.sphere (0 : Vec3) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_sphere_unit_lt_top⟩
  let K : Set Vec3 := Metric.closedBall (0 : Vec3) (R + 1) \ Metric.ball (0 : Vec3) R
  have hK_comp : IsCompact K := (isCompact_closedBall (0 : Vec3) (R + 1)).diff isOpen_ball
  obtain ⟨CF, hCF⟩ := hK_comp.exists_bound_of_continuousOn (hF_cont.mono fun _ hx ↦ hx.2)
  have hunit_lim : Tendsto
      (fun r : ℝ ↦ ∫ u in Metric.sphere (0 : Vec3) 1, ⟪F (r • u), u⟫_ℝ ∂μHE[2])
      (𝓝[>] R) (𝓝 (∫ u in Metric.sphere (0 : Vec3) 1, ⟪F (R • u), u⟫_ℝ ∂μHE[2])) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max CF 0)
      (by
        filter_upwards [Ioo_mem_nhdsGT (lt_add_one R)] with r hr
        have hmaps : MapsTo (fun u : Vec3 ↦ r • u) (Metric.sphere 0 1) (Metric.ball 0 R)ᶜ :=
          fun u hu ↦ by
            rw [mem_compl_iff, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hR.trans hr.1).le,
              mem_sphere_zero_iff_norm.mp hu, mul_one]; linarith [hr.1]
        exact ((hF_cont.comp (continuous_const_smul r).continuousOn hmaps).inner (𝕜 := ℝ)
          continuousOn_id).aestronglyMeasurable isClosed_sphere.measurableSet)
      (by
        filter_upwards [Ioo_mem_nhdsGT (lt_add_one R)] with r hr
        filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with u hu
        have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
        have hnorm : ‖r • u‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg (hR.trans hr.1).le, hu1, mul_one]
        have hmemK : r • u ∈ K := ⟨by rw [mem_closedBall_zero_iff, hnorm]; exact hr.2.le,
          by rw [mem_ball_zero_iff, hnorm]; linarith [hr.1]⟩
        calc ‖⟪F (r • u), u⟫_ℝ‖
          _ ≤ ‖F (r • u)‖ * ‖u‖ := norm_inner_le_norm _ _
          _ = ‖F (r • u)‖ := by rw [hu1, mul_one]
          _ ≤ max CF 0 := (hCF _ hmemK).trans (le_max_left _ _))
      (integrable_const _)
      (by
        filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with u hu
        have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
        have hmemR : R • u ∈ (Metric.ball (0 : Vec3) R)ᶜ := by
          rw [mem_compl_iff, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hR.le, hu1, mul_one]
          exact lt_irrefl R
        have hmaps : ∀ᶠ r in 𝓝[>] R, r • u ∈ (Metric.ball (0 : Vec3) R)ᶜ := by
          filter_upwards [Ioo_mem_nhdsGT (lt_add_one R)] with r hr
          rw [mem_compl_iff, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hR.trans hr.1).le,
            hu1, mul_one]; linarith [hr.1]
        have harg : Tendsto (fun r : ℝ ↦ r • u) (𝓝[>] R) (𝓝[(Metric.ball (0 : Vec3) R)ᶜ] (R • u)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id : Tendsto id (𝓝 R) (𝓝 R))).smul
              tendsto_const_nhds) hmaps
        exact ((hF_cont _ hmemR).tendsto.comp harg).inner tendsto_const_nhds)
  have hmul := ((tendsto_nhdsWithin_of_tendsto_nhds
    (tendsto_id : Tendsto id (𝓝 R) (𝓝 R))).pow 2).mul hunit_lim
  rw [← setIntegral_sphere_radial_eq hR] at hmul
  exact hmul.congr' (eventually_of_mem (Ioo_mem_nhdsGT (lt_add_one R)) fun r hr ↦
    (setIntegral_sphere_radial_eq (hR.trans hr.1) F).symm)

/-- **Exterior three-dimensional ball divergence theorem**: if $R > 0$ and
$F \in C(\mathbb{R}^3 \setminus B(0, R); \mathbb{R}^3) \cap
C^1(\mathbb{R}^3 \setminus \overline{B}(0, R); \mathbb{R}^3)$ has integrable divergence on
$\mathbb{R}^3 \setminus \overline{B}(0, R)$ and satisfies the dipole decay bound
$\|F(x)\| \le C / \|x\|^3$ for $\|x\| > R$, then
$\int_{\mathbb{R}^3 \setminus \overline{B}(0, R)} \mathrm{div}\,F(x)\,\mathrm{d}x =
-\int_{\partial B(0, R)} \langle F(y), \|y\|^{-1} y \rangle\,
\mathrm{d}\mathcal{H}^2_{\mathrm{E}}(y)$. -/
theorem integral_fderivDivergence_compl_closedBall_eq_neg_sphere
    {R : ℝ} (hR : 0 < R) {F : Vec3 → Vec3}
    (hF_cont : ContinuousOn F (Metric.ball (0 : Vec3) R)ᶜ)
    (hF_cd : ContDiffOn ℝ 1 F (Metric.closedBall (0 : Vec3) R)ᶜ)
    (hdiv_int : IntegrableOn (fderivDivergence F) (Metric.closedBall (0 : Vec3) R)ᶜ volume)
    (hdecay : ∃ C : ℝ, ∀ x : Vec3, R < ‖x‖ → ‖F x‖ ≤ C / ‖x‖ ^ 3) :
    ∫ x in (Metric.closedBall (0 : Vec3) R)ᶜ, fderivDivergence F x =
      -∫ y in Metric.sphere (0 : Vec3) R, ⟪F y, ‖y‖⁻¹ • y⟫_ℝ ∂μHE[2] := by
  have hext_r : ∀ r : ℝ, R < r →
      ∫ x in (Metric.ball (0 : Vec3) r)ᶜ, fderivDivergence F x =
        -∫ y in Metric.sphere (0 : Vec3) r, ⟪F y, ‖y‖⁻¹ • y⟫_ℝ ∂μHE[2] := by
    intro r hr
    have hsub : (Metric.ball (0 : Vec3) r)ᶜ ⊆ (Metric.closedBall (0 : Vec3) R)ᶜ := fun x hx ↦ by
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
      exact hr.trans_le (not_lt.mp (mem_ball_zero_iff.not.mp hx))
    have hdiv_r : IntegrableOn (fderivDivergence F) (Metric.ball (0 : Vec3) r)ᶜ volume :=
      hdiv_int.mono_set hsub
    have hlim_lhs : Tendsto
        (fun ρ : ℝ ↦ ∫ x in Metric.ball (0 : Vec3) ρ \ Metric.ball (0 : Vec3) r,
          fderivDivergence F x)
        atTop (𝓝 (∫ x in (Metric.ball (0 : Vec3) r)ᶜ, fderivDivergence F x)) := by
      have hdom := tendsto_integral_filter_of_dominated_convergence
        (μ := volume.restrict (Metric.ball (0 : Vec3) r)ᶜ) (l := atTop)
        (F := fun ρ : ℝ ↦ (Metric.ball (0 : Vec3) ρ).indicator (fderivDivergence F))
        (f := fderivDivergence F) (bound := fun x ↦ ‖fderivDivergence F x‖)
        (Eventually.of_forall fun ρ ↦ hdiv_r.aestronglyMeasurable.indicator measurableSet_ball)
        (Eventually.of_forall fun ρ ↦ ae_of_all _ fun x ↦ by
          by_cases hx : x ∈ Metric.ball (0 : Vec3) ρ <;> simp [hx])
        hdiv_r.norm
        (ae_of_all _ fun x ↦
          (tendsto_const_nhds (f := atTop) (x := fderivDivergence F x)).congr'
            ((eventually_gt_atTop ‖x‖).mono fun ρ hρ ↦
              (indicator_of_mem (mem_ball_zero_iff.mpr hρ) _).symm))
      exact hdom.congr' ((eventually_gt_atTop r).mono fun ρ _ ↦ by
        rw [setIntegral_indicator measurableSet_ball, inter_comm, ← sdiff_eq])
    have hlim_rhs : Tendsto
        (fun ρ : ℝ ↦ (∫ y in Metric.sphere (0 : Vec3) ρ, ⟪F y, ‖y‖⁻¹ • y⟫_ℝ ∂μHE[2]) -
          ∫ y in Metric.sphere (0 : Vec3) r, ⟪F y, ‖y‖⁻¹ • y⟫_ℝ ∂μHE[2])
        atTop (𝓝 (-∫ y in Metric.sphere (0 : Vec3) r, ⟪F y, ‖y‖⁻¹ • y⟫_ℝ ∂μHE[2])) := by
      simpa [zero_sub] using (tendsto_sphere_flux_atTop_zero hR hdecay).sub tendsto_const_nhds
    exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr'
      ((eventually_gt_atTop r).mono fun ρ hρ ↦
        (integral_fderivDivergence_ball_sdiff_ball hR hr hρ hF_cd).symm))
  have hlim_vol : Tendsto
      (fun r : ℝ ↦ ∫ x in (Metric.ball (0 : Vec3) r)ᶜ, fderivDivergence F x)
      (𝓝[>] R) (𝓝 (∫ x in (Metric.closedBall (0 : Vec3) R)ᶜ, fderivDivergence F x)) := by
    have hdom := tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Metric.closedBall (0 : Vec3) R)ᶜ) (l := 𝓝[>] R)
      (F := fun r : ℝ ↦ (Metric.ball (0 : Vec3) r)ᶜ.indicator (fderivDivergence F))
      (f := fderivDivergence F) (bound := fun x ↦ ‖fderivDivergence F x‖)
      (Eventually.of_forall fun r ↦
        hdiv_int.aestronglyMeasurable.indicator measurableSet_ball.compl)
      (Eventually.of_forall fun r ↦ ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ (Metric.ball (0 : Vec3) r)ᶜ <;> simp [hx])
      hdiv_int.norm
      (by
        filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with x hx
        have hxR : R < ‖x‖ := not_le.mp (mem_closedBall_zero_iff.not.mp hx)
        refine (tendsto_const_nhds (f := 𝓝[>] R) (x := fderivDivergence F x)).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hxR] with r hr
        exact (indicator_of_mem (by rw [mem_compl_iff, mem_ball_zero_iff]; linarith [hr.2]) _).symm)
    refine hdom.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : R < r)
    have hsub : (Metric.ball (0 : Vec3) r)ᶜ ⊆ (Metric.closedBall (0 : Vec3) R)ᶜ := fun x hx ↦ by
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
      exact hr.trans_le (not_lt.mp (mem_ball_zero_iff.not.mp hx))
    rw [setIntegral_indicator measurableSet_ball.compl, inter_eq_self_of_subset_right hsub]
  exact tendsto_nhds_unique hlim_vol ((tendsto_sphere_flux_nhdsGT hR hF_cont).neg.congr'
    (eventually_of_mem self_mem_nhdsWithin fun r (hr : R < r) ↦ (hext_r r hr).symm))

end ExteriorDivergence

/-! ### Piecewise-Harmonic Ball Stray-Field Theorem -/

section PiecewiseHarmonicBall

/-- Piecewise ball stray field equal to $-g_{\mathrm{in}}$ on $B(0, R)$ and $-g_{\mathrm{ext}}$
outside $B(0, R)$. -/
def piecewiseBallStrayField (R : ℝ) (gIn gExt : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  if ‖x‖ < R then -gIn x else -gExt x

/-- Definitional unfolding of `piecewiseBallStrayField`. -/
theorem piecewiseBallStrayField_def (R : ℝ) (gIn gExt : Vec3 → Vec3) (x : Vec3) :
    piecewiseBallStrayField R gIn gExt x =
      if ‖x‖ < R then -gIn x else -gExt x := by
  unfold piecewiseBallStrayField; rfl

/-- Evaluation of `piecewiseBallStrayField` inside the open ball $B(0, R)$. -/
@[simp, grind =]
theorem piecewiseBallStrayField_of_mem_ball {R : ℝ} {gIn gExt : Vec3 → Vec3} {x : Vec3}
    (hx : x ∈ Metric.ball (0 : Vec3) R) :
    piecewiseBallStrayField R gIn gExt x = -gIn x := by
  rw [piecewiseBallStrayField_def, ite_eq_left_iff]
  exact fun h ↦ absurd (mem_ball_zero_iff.mp hx) h

/-- Evaluation of `piecewiseBallStrayField` outside the open ball $B(0, R)$. -/
@[simp, grind =]
theorem piecewiseBallStrayField_of_notMem_ball {R : ℝ} {gIn gExt : Vec3 → Vec3} {x : Vec3}
    (hx : x ∉ Metric.ball (0 : Vec3) R) :
    piecewiseBallStrayField R gIn gExt x = -gExt x := by
  rw [piecewiseBallStrayField_def, ite_eq_right_iff]
  exact fun h ↦ absurd (mem_ball_zero_iff.mpr h) hx

private lemma ae_mem_ball_union_compl_closedBall (R : ℝ) :
    Metric.ball (0 : Vec3) R ∪ (Metric.closedBall (0 : Vec3) R)ᶜ =ᵐ[volume]
      (Set.univ : Set Vec3) := by
  rw [ae_eq_univ]
  have hcompl : (Metric.ball (0 : Vec3) R ∪ (Metric.closedBall (0 : Vec3) R)ᶜ)ᶜ =
      Metric.sphere (0 : Vec3) R := by
    rw [compl_union, compl_compl, inter_comm, ← sdiff_eq, Metric.closedBall_sdiff_ball]
  rw [hcompl]
  exact Measure.addHaar_sphere volume (0 : Vec3) R

private lemma integral_eq_ball_add_compl_closedBall {R : ℝ} {f : Vec3 → ℝ}
    (hf : Integrable f volume) :
    ∫ x : Vec3, f x =
      (∫ x in Metric.ball (0 : Vec3) R, f x) +
        ∫ x in (Metric.closedBall (0 : Vec3) R)ᶜ, f x := by
  rw [← setIntegral_univ, ← setIntegral_congr_set (ae_mem_ball_union_compl_closedBall R),
    setIntegral_union (disjoint_compl_right.mono_left ball_subset_closedBall)
      isClosed_closedBall.measurableSet.compl hf.integrableOn hf.integrableOn]

/-- Square-integrability on $\mathbb{R}^3$ of `piecewiseBallStrayField R gIn gExt` under continuity
of $g_{\mathrm{in}}$ on $\overline{B}(0, R)$, continuity of $g_{\mathrm{ext}}$ on
$\mathbb{R}^3 \setminus B(0, R)$, and inverse-cube decay $\|g_{\mathrm{ext}}(x)\| \le C / \|x\|^3$
outside $\overline{B}(0, R)$. -/
theorem memLp_piecewiseBallStrayField {R : ℝ} (hR : 0 < R) {gIn gExt : Vec3 → Vec3}
    (hgIn_cont : ContinuousOn gIn (Metric.closedBall (0 : Vec3) R))
    (hgExt_cont : ContinuousOn gExt (Metric.ball (0 : Vec3) R)ᶜ)
    (hgExt_decay : ∃ C : ℝ, ∀ x : Vec3, R < ‖x‖ → ‖gExt x‖ ≤ C / ‖x‖ ^ 3) :
    MemLp (piecewiseBallStrayField R gIn gExt) 2 (volume : Measure Vec3) := by
  have hsplit : piecewiseBallStrayField R gIn gExt =
      (Metric.ball (0 : Vec3) R).indicator (-gIn) +
        (Metric.ball (0 : Vec3) R)ᶜ.indicator (-gExt) := by
    ext x
    by_cases hx : x ∈ Metric.ball (0 : Vec3) R
    · simp [hx]
    · simp [hx]
  rw [hsplit]
  refine MemLp.add ?_ ?_
  · refine (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr ?_
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vec3) R).exists_bound_of_continuousOn hgIn_cont
    have : IsFiniteMeasure ((volume : Measure Vec3).restrict (Metric.ball (0 : Vec3) R)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    refine MemLp.of_bound
      ((hgIn_cont.mono ball_subset_closedBall).neg.aestronglyMeasurable measurableSet_ball) M ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Pi.neg_apply, norm_neg]
    exact hM x (ball_subset_closedBall hx)
  · obtain ⟨C, hC⟩ := hgExt_decay
    let C' : ℝ := max C 0
    have hae_meas : AEStronglyMeasurable
        ((Metric.ball (0 : Vec3) R)ᶜ.indicator (-gExt)) (volume : Measure Vec3) :=
      (aestronglyMeasurable_indicator_iff measurableSet_ball.compl).mpr
        (hgExt_cont.neg.aestronglyMeasurable measurableSet_ball.compl)
    rw [memLp_two_iff_integrable_sq_norm hae_meas]
    have hrpow : IntegrableOn (fun x : Vec3 ↦ ‖x‖ ^ (-6 : ℝ))
        (Metric.closedBall (0 : Vec3) R)ᶜ volume := by
      rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff hR, finrank_euclideanSpace_fin]
      norm_num
    have hdom : Integrable
        ((Metric.closedBall (0 : Vec3) R)ᶜ.indicator (fun x : Vec3 ↦ C' ^ 2 * ‖x‖ ^ (-6 : ℝ)))
        volume :=
      IntegrableOn.integrable_indicator (hrpow.const_mul (C' ^ 2))
        isClosed_closedBall.measurableSet.compl
    refine hdom.mono' (hae_meas.norm.pow 2) ?_
    have hnsph : ∀ᵐ x : Vec3 ∂volume, x ∉ Metric.sphere (0 : Vec3) R :=
      compl_mem_ae_iff.mpr (by simpa using Measure.addHaar_sphere volume (0 : Vec3) R)
    filter_upwards [hnsph] with x hx_sph
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hx : x ∈ Metric.ball (0 : Vec3) R
    · rw [indicator_of_notMem (by simp [hx]), norm_zero, zero_pow two_ne_zero]
      exact indicator_nonneg
        (fun y _ ↦ mul_nonneg (sq_nonneg C') (Real.rpow_nonneg (norm_nonneg y) _)) x
    · have hgt : R < ‖x‖ :=
        lt_of_le_of_ne (not_lt.mp (mem_ball_zero_iff.not.mp hx))
          (Ne.symm (by simpa [mem_sphere_zero_iff_norm] using hx_sph))
      have hx_ext : x ∈ (Metric.closedBall (0 : Vec3) R)ᶜ := by
        simpa [mem_closedBall_zero_iff] using hgt
      rw [indicator_of_mem (mem_compl hx), Pi.neg_apply, norm_neg, indicator_of_mem hx_ext]
      have hbd : ‖gExt x‖ ≤ C' / ‖x‖ ^ 3 :=
        (hC x hgt).trans (div_le_div_of_nonneg_right (le_max_left C 0) (by positivity))
      have hpow : (‖x‖ ^ 3)⁻¹ ^ 2 = ‖x‖ ^ (-6 : ℝ) := by
        have hxpos : 0 < ‖x‖ := hR.trans hgt
        rw [← Real.rpow_natCast ‖x‖ 3, ← Real.rpow_neg hxpos.le, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul hxpos.le]
        norm_num
      calc ‖gExt x‖ ^ 2
        _ ≤ (C' / ‖x‖ ^ 3) ^ 2 := by gcongr
        _ = C' ^ 2 * (‖x‖ ^ 3)⁻¹ ^ 2 := by ring
        _ = C' ^ 2 * ‖x‖ ^ (-6 : ℝ) := by rw [hpow]

/-- **Piecewise-harmonic ball stray-field theorem**: if a divergence-free magnetization
$m \in C(\overline{B}(0, R); \mathbb{R}^3) \cap C^1(B(0, R); \mathbb{R}^3)$ admits a continuous
scalar potential $\Phi : \mathbb{R}^3 \to \mathbb{R}$ that is $C^2$ and harmonic on $B(0, R)$ and
on $\mathbb{R}^3 \setminus \overline{B}(0, R)$, whose interior and exterior gradients
$g_{\mathrm{in}}$ and $g_{\mathrm{ext}}$ extend continuously to $\partial B(0, R)$, satisfies the
normal-flux matching condition on $\partial B(0, R)$, and obeys $|\Phi(x)| \le C / \|x\|^2$ and
$\|g_{\mathrm{ext}}(x)\| \le C / \|x\|^3$ for $\|x\| > R$, then the demagnetizing field
$H_d(E_{B(0, R)} m)$ equals `piecewiseBallStrayField R gIn gExt` in
$L^2(\mathbb{R}^3; \mathbb{R}^3)$. -/
theorem demagField_eq_piecewiseBallStrayField {R : ℝ} (hR : 0 < R)
    {m : Vec3 → Vec3} {mLp : Lp Vec3 2 (volume.restrict (Metric.ball (0 : Vec3) R))}
    (hm_ae : (mLp : Vec3 → Vec3) =ᵐ[volume.restrict (Metric.ball (0 : Vec3) R)] m)
    {Φ : Vec3 → ℝ} {gIn gExt : Vec3 → Vec3}
    (hΦ_cont : Continuous Φ)
    (hm_cont : ContinuousOn m (Metric.closedBall (0 : Vec3) R))
    (hm_cd : ContDiffOn ℝ 1 m (Metric.ball (0 : Vec3) R))
    (hm_div : ∀ x ∈ Metric.ball (0 : Vec3) R, fderivDivergence m x = 0)
    (hΦ_in_cd : ContDiffOn ℝ 2 Φ (Metric.ball (0 : Vec3) R))
    (hΦ_in_lap : ∀ x ∈ Metric.ball (0 : Vec3) R, Δ Φ x = 0)
    (hgIn_cont : ContinuousOn gIn (Metric.closedBall (0 : Vec3) R))
    (hgIn_eq : ∀ x ∈ Metric.ball (0 : Vec3) R, _root_.gradient Φ x = gIn x)
    (hΦ_ext_cd : ContDiffOn ℝ 2 Φ (Metric.closedBall (0 : Vec3) R)ᶜ)
    (hΦ_ext_lap : ∀ x ∈ (Metric.closedBall (0 : Vec3) R)ᶜ, Δ Φ x = 0)
    (hgExt_cont : ContinuousOn gExt (Metric.ball (0 : Vec3) R)ᶜ)
    (hgExt_eq : ∀ x ∈ (Metric.closedBall (0 : Vec3) R)ᶜ, _root_.gradient Φ x = gExt x)
    (hflux : ∀ θ : Metric.sphere (0 : Vec3) 1,
      ⟪m (R • (θ : Vec3)) - gIn (R • (θ : Vec3)), (θ : Vec3)⟫_ℝ =
        ⟪-gExt (R • (θ : Vec3)), (θ : Vec3)⟫_ℝ)
    (hdecay : ∃ C : ℝ, ∀ x : Vec3, R < ‖x‖ →
      |Φ x| ≤ C / ‖x‖ ^ 2 ∧ ‖gExt x‖ ≤ C / ‖x‖ ^ 3) :
    demagField (extendByZeroLp (Metric.ball (0 : Vec3) R) mLp) =
      (memLp_piecewiseBallStrayField hR hgIn_cont hgExt_cont
        (hdecay.imp fun _ h x hx ↦ (h x hx).2)).toLp
          (piecewiseBallStrayField R gIn gExt) := by
  have hw_mem : MemLp (piecewiseBallStrayField R gIn gExt) 2 (volume : Measure Vec3) :=
    memLp_piecewiseBallStrayField hR hgIn_cont hgExt_cont (hdecay.imp fun _ h x hx ↦ (h x hx).2)
  let wLp : Lp Vec3 2 (volume : Measure Vec3) := hw_mem.toLp (piecewiseBallStrayField R gIn gExt)
  have hgIn_cd : ContDiffOn ℝ 1 gIn (Metric.ball (0 : Vec3) R) :=
    contDiffOn_of_eqOn_gradient isOpen_ball hΦ_in_cd hgIn_eq
  have hgExt_cd : ContDiffOn ℝ 1 gExt (Metric.closedBall (0 : Vec3) R)ᶜ :=
    contDiffOn_of_eqOn_gradient isClosed_closedBall.isOpen_compl hΦ_ext_cd hgExt_eq
  have hgIn_div : ∀ x ∈ Metric.ball (0 : Vec3) R, fderivDivergence gIn x = 0 := fun x hx ↦ by
    rw [fderivDivergence_eq_laplacian_of_eqOn_gradient isOpen_ball hΦ_in_cd hgIn_eq hx,
      hΦ_in_lap x hx]
  have hgExt_div : ∀ x ∈ (Metric.closedBall (0 : Vec3) R)ᶜ, fderivDivergence gExt x = 0 :=
    fun x hx ↦ by
      rw [fderivDivergence_eq_laplacian_of_eqOn_gradient isClosed_closedBall.isOpen_compl
        hΦ_ext_cd hgExt_eq hx, hΦ_ext_lap x hx]
  symm
  refine eq_demagField_of_distributional_maxwell ?_ ?_
  · intro φ
    let gφ : Lp Vec3 2 (volume : Measure Vec3) := (gradSchwartz φ).toLp 2 volume
    have hint_all : Integrable
        (fun x : Vec3 ↦ ⟪(extendByZeroLp (Metric.ball (0 : Vec3) R) mLp) x + wLp x,
          _root_.gradient (φ : Vec3 → ℝ) x⟫_ℝ) volume := by
      refine (L2.integrable_inner (extendByZeroLp (Metric.ball (0 : Vec3) R) mLp + wLp) gφ).congr ?_
      filter_upwards [Lp.coeFn_add (extendByZeroLp (Metric.ball (0 : Vec3) R) mLp) wLp,
        (gradSchwartz φ).coeFn_toLp 2 volume] with x ha hg
      rw [ha, Pi.add_apply, hg, gradSchwartz_apply]
    have hae_in :
        (fun x : Vec3 ↦ ⟪(extendByZeroLp (Metric.ball (0 : Vec3) R) mLp) x + wLp x,
          _root_.gradient (φ : Vec3 → ℝ) x⟫_ℝ)
        =ᵐ[volume.restrict (Metric.ball (0 : Vec3) R)]
        fderivDivergence (fun y ↦ φ y • (m y - gIn y)) := by
      filter_upwards [ae_restrict_of_ae (coeFn_extendByZeroLp measurableSet_ball mLp),
        hm_ae, ae_restrict_of_ae hw_mem.coeFn_toLp, ae_restrict_mem measurableSet_ball]
        with x hext hm hw hx
      have hmd : DifferentiableAt ℝ m x :=
        (hm_cd.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hx)
      have hgd : DifferentiableAt ℝ gIn x :=
        (hgIn_cd.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hx)
      rw [hext, indicator_of_mem hx, hm, hw, piecewiseBallStrayField_of_mem_ball hx,
        ← sub_eq_add_neg, fderivDivergence_smul_at φ.differentiableAt (hmd.fun_sub hgd),
        fderivDivergence_sub_at hmd hgd, hm_div x hx, hgIn_div x hx, sub_self, mul_zero,
        add_zero, real_inner_comm]
    have hae_ext :
        (fun x : Vec3 ↦ ⟪(extendByZeroLp (Metric.ball (0 : Vec3) R) mLp) x + wLp x,
          _root_.gradient (φ : Vec3 → ℝ) x⟫_ℝ)
        =ᵐ[volume.restrict (Metric.closedBall (0 : Vec3) R)ᶜ]
        fderivDivergence (fun y ↦ φ y • (-gExt y)) := by
      filter_upwards [ae_restrict_of_ae (coeFn_extendByZeroLp measurableSet_ball mLp),
        ae_restrict_of_ae hw_mem.coeFn_toLp,
        ae_restrict_mem isClosed_closedBall.measurableSet.compl] with x hext hw hx
      have hx_nb : x ∉ Metric.ball (0 : Vec3) R := fun h ↦ hx (ball_subset_closedBall h)
      have hgd : DifferentiableAt ℝ gExt x :=
        (hgExt_cd.differentiableOn one_ne_zero).differentiableAt
          (isClosed_closedBall.isOpen_compl.mem_nhds hx)
      rw [hext, indicator_of_notMem hx_nb, zero_add, hw,
        piecewiseBallStrayField_of_notMem_ball hx_nb,
        fderivDivergence_smul_at φ.differentiableAt hgd.fun_neg, fderivDivergence_neg_at,
        hgExt_div x hx, neg_zero, mul_zero, add_zero, real_inner_comm]
    have hFin_gg := integral_fderivDivergence_ball_eq_sphere (n := 3) (by omega) (0 : Vec3) hR
      (F := fun y ↦ φ y • (m y - gIn y)) (φ.continuous.continuousOn.smul (hm_cont.sub hgIn_cont))
      ((φ.smooth 1).contDiffOn.smul (hm_cd.sub hgIn_cd))
      (Integrable.congr hint_all.integrableOn hae_in)
    obtain ⟨C, hC⟩ := hdecay
    obtain ⟨Mφ, hMφ_nn, hMφ⟩ := φ.decay 0 0
    have hFext_decay : ∃ C₁ : ℝ, ∀ x : Vec3, R < ‖x‖ → ‖φ x • (-gExt x)‖ ≤ C₁ / ‖x‖ ^ 3 := by
      refine ⟨Mφ * max C 0, fun x hx ↦ ?_⟩
      have hφx : ‖φ x‖ ≤ Mφ := by simpa using hMφ x
      have hgx : ‖gExt x‖ ≤ max C 0 / ‖x‖ ^ 3 :=
        (hC x hx).2.trans (div_le_div_of_nonneg_right (le_max_left C 0) (by positivity))
      rw [norm_smul, norm_neg]
      calc ‖φ x‖ * ‖gExt x‖
        _ ≤ Mφ * (max C 0 / ‖x‖ ^ 3) := mul_le_mul hφx hgx (norm_nonneg _) hMφ_nn.le
        _ = Mφ * max C 0 / ‖x‖ ^ 3 := by ring
    have hFext_gg := integral_fderivDivergence_compl_closedBall_eq_neg_sphere hR
      (F := fun y ↦ φ y • (-gExt y)) (φ.continuous.continuousOn.smul hgExt_cont.neg)
      ((φ.smooth 1).contDiffOn.smul hgExt_cd.neg)
      (Integrable.congr hint_all.integrableOn hae_ext) hFext_decay
    rw [integral_eq_ball_add_compl_closedBall (R := R) hint_all, integral_congr_ae hae_in,
      integral_congr_ae hae_ext, hFin_gg, hFext_gg]
    have hbd_eq :
        (∫ y in Metric.sphere (0 : Vec3) R,
          ⟪φ y • (m y - gIn y), ‖y - 0‖⁻¹ • (y - 0)⟫_ℝ ∂μHE[2]) =
        ∫ y in Metric.sphere (0 : Vec3) R,
          ⟪φ y • (-gExt y), ‖y‖⁻¹ • y⟫_ℝ ∂μHE[2] := by
      refine setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ ?_
      have hy_norm : ‖y‖ = R := mem_sphere_zero_iff_norm.mp hy
      let θ : Metric.sphere (0 : Vec3) 1 := ⟨R⁻¹ • y, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
          hy_norm, inv_mul_cancel₀ hR.ne']⟩
      have hRθ : R • (θ : Vec3) = y := by
        change R • (R⁻¹ • y) = y; rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
      rw [sub_zero, hy_norm, inner_smul_left, inner_smul_left]
      congr 1; simpa only [θ, hRθ] using hflux θ
    rw [hbd_eq, add_neg_cancel]
  · intro ψ
    let cψ : Lp Vec3 2 (volume : Measure Vec3) := (curlSchwartz ψ).toLp 2 volume
    let V : Vec3 → Vec3 := vecCurl (ψ : Vec3 → Vec3)
    let G : Vec3 → Vec3 := fun y ↦ (-Φ y) • V y
    have hV_cd : ContDiff ℝ 1 V := (ψ.smooth 2).vecCurl (m := 1) (by norm_num)
    have hV_div : ∀ x : Vec3, fderivDivergence V x = 0 :=
      fderivDivergence_vecCurl_eq_zero (ψ.smooth 2)
    have hint_all : Integrable (fun x : Vec3 ↦ ⟪wLp x, V x⟫_ℝ) volume := by
      refine (L2.integrable_inner wLp cψ).congr ?_
      filter_upwards [(curlSchwartz ψ).coeFn_toLp 2 volume] with x hc
      rw [hc, curlSchwartz_apply]
    have hae_in : (fun x : Vec3 ↦ ⟪wLp x, V x⟫_ℝ)
        =ᵐ[volume.restrict (Metric.ball (0 : Vec3) R)] fderivDivergence G := by
      filter_upwards [ae_restrict_of_ae hw_mem.coeFn_toLp, ae_restrict_mem measurableSet_ball]
        with x hw hx
      have hΦx : DifferentiableAt ℝ Φ x :=
        (hΦ_in_cd.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds hx)
      have hgn : _root_.gradient (fun y ↦ -Φ y) x = -_root_.gradient Φ x := by
        rw [_root_.gradient, _root_.gradient, fderiv_fun_neg, map_neg]
      rw [hw, piecewiseBallStrayField_of_mem_ball hx,
        fderivDivergence_smul_at hΦx.fun_neg (hV_cd.differentiable one_ne_zero x),
        hV_div x, mul_zero, add_zero, hgn, hgIn_eq x hx]
    have hae_ext : (fun x : Vec3 ↦ ⟪wLp x, V x⟫_ℝ)
        =ᵐ[volume.restrict (Metric.closedBall (0 : Vec3) R)ᶜ] fderivDivergence G := by
      filter_upwards [ae_restrict_of_ae hw_mem.coeFn_toLp,
        ae_restrict_mem isClosed_closedBall.measurableSet.compl] with x hw hx
      have hx_nb : x ∉ Metric.ball (0 : Vec3) R := fun h ↦ hx (ball_subset_closedBall h)
      have hΦx : DifferentiableAt ℝ Φ x :=
        (hΦ_ext_cd.differentiableOn (by norm_num)).differentiableAt
          (isClosed_closedBall.isOpen_compl.mem_nhds hx)
      have hgn : _root_.gradient (fun y ↦ -Φ y) x = -_root_.gradient Φ x := by
        rw [_root_.gradient, _root_.gradient, fderiv_fun_neg, map_neg]
      rw [hw, piecewiseBallStrayField_of_notMem_ball hx_nb,
        fderivDivergence_smul_at hΦx.fun_neg (hV_cd.differentiable one_ne_zero x),
        hV_div x, mul_zero, add_zero, hgn, hgExt_eq x hx]
    have hGin_gg := integral_fderivDivergence_ball_eq_sphere (n := 3) (by omega) (0 : Vec3) hR
      (F := G) (hΦ_cont.neg.smul hV_cd.continuous).continuousOn
      ((hΦ_in_cd.of_le (by norm_num)).neg.smul hV_cd.contDiffOn)
      (Integrable.congr hint_all.integrableOn hae_in)
    obtain ⟨C, hC⟩ := hdecay
    obtain ⟨MV, -, hMV⟩ := (curlSchwartz ψ).decay 1 0
    have hGext_decay : ∃ C₁ : ℝ, ∀ x : Vec3, R < ‖x‖ → ‖G x‖ ≤ C₁ / ‖x‖ ^ 3 := by
      refine ⟨max C 0 * MV, fun x hx ↦ ?_⟩
      have hxpos : 0 < ‖x‖ := hR.trans hx
      have hΦx : |Φ x| ≤ max C 0 / ‖x‖ ^ 2 :=
        (hC x hx).1.trans (div_le_div_of_nonneg_right (le_max_left C 0) (by positivity))
      have hVx : ‖V x‖ ≤ MV / ‖x‖ :=
        (le_div_iff₀' hxpos).mpr (by simpa [curlSchwartz_apply, V] using hMV x)
      rw [show G x = (-Φ x) • V x from rfl, norm_smul, norm_neg, Real.norm_eq_abs]
      calc |Φ x| * ‖V x‖
        _ ≤ (max C 0 / ‖x‖ ^ 2) * (MV / ‖x‖) := mul_le_mul hΦx hVx (norm_nonneg _) (by positivity)
        _ = max C 0 * MV / ‖x‖ ^ 3 := by ring
    have hGext_gg := integral_fderivDivergence_compl_closedBall_eq_neg_sphere hR (F := G)
      (hΦ_cont.neg.smul hV_cd.continuous).continuousOn
      ((hΦ_ext_cd.of_le (by norm_num)).neg.smul hV_cd.contDiffOn)
      (Integrable.congr hint_all.integrableOn hae_ext) hGext_decay
    rw [integral_eq_ball_add_compl_closedBall (R := R) hint_all, integral_congr_ae hae_in,
      integral_congr_ae hae_ext, hGin_gg, hGext_gg]
    simp_rw [sub_zero]; rw [add_neg_cancel]

/-- Almost-everywhere whole-space gradient identity $H_d(E_{B(0, R)} m) = -\nabla \Phi$ for a
piecewise-harmonic magnetostatic potential $\Phi$ on a Euclidean ball $B(0, R)$. -/
theorem demagField_eq_neg_grad_of_piecewiseHarmonic_ball {R : ℝ} (hR : 0 < R)
    {m : Vec3 → Vec3} {mLp : Lp Vec3 2 (volume.restrict (Metric.ball (0 : Vec3) R))}
    (hm_ae : (mLp : Vec3 → Vec3) =ᵐ[volume.restrict (Metric.ball (0 : Vec3) R)] m)
    {Φ : Vec3 → ℝ} {gIn gExt : Vec3 → Vec3}
    (hΦ_cont : Continuous Φ)
    (hm_cont : ContinuousOn m (Metric.closedBall (0 : Vec3) R))
    (hm_cd : ContDiffOn ℝ 1 m (Metric.ball (0 : Vec3) R))
    (hm_div : ∀ x ∈ Metric.ball (0 : Vec3) R, fderivDivergence m x = 0)
    (hΦ_in_cd : ContDiffOn ℝ 2 Φ (Metric.ball (0 : Vec3) R))
    (hΦ_in_lap : ∀ x ∈ Metric.ball (0 : Vec3) R, Δ Φ x = 0)
    (hgIn_cont : ContinuousOn gIn (Metric.closedBall (0 : Vec3) R))
    (hgIn_eq : ∀ x ∈ Metric.ball (0 : Vec3) R, _root_.gradient Φ x = gIn x)
    (hΦ_ext_cd : ContDiffOn ℝ 2 Φ (Metric.closedBall (0 : Vec3) R)ᶜ)
    (hΦ_ext_lap : ∀ x ∈ (Metric.closedBall (0 : Vec3) R)ᶜ, Δ Φ x = 0)
    (hgExt_cont : ContinuousOn gExt (Metric.ball (0 : Vec3) R)ᶜ)
    (hgExt_eq : ∀ x ∈ (Metric.closedBall (0 : Vec3) R)ᶜ, _root_.gradient Φ x = gExt x)
    (hflux : ∀ θ : Metric.sphere (0 : Vec3) 1,
      ⟪m (R • (θ : Vec3)) - gIn (R • (θ : Vec3)), (θ : Vec3)⟫_ℝ =
        ⟪-gExt (R • (θ : Vec3)), (θ : Vec3)⟫_ℝ)
    (hdecay : ∃ C : ℝ, ∀ x : Vec3, R < ‖x‖ →
      |Φ x| ≤ C / ‖x‖ ^ 2 ∧ ‖gExt x‖ ≤ C / ‖x‖ ^ 3) :
    (demagField (extendByZeroLp (Metric.ball (0 : Vec3) R) mLp) : Vec3 → Vec3) =ᵐ[volume]
      fun x ↦ -_root_.gradient Φ x := by
  have heq := demagField_eq_piecewiseBallStrayField hR hm_ae hΦ_cont hm_cont hm_cd hm_div
    hΦ_in_cd hΦ_in_lap hgIn_cont hgIn_eq hΦ_ext_cd hΦ_ext_lap hgExt_cont hgExt_eq hflux hdecay
  have hmem := memLp_piecewiseBallStrayField hR hgIn_cont hgExt_cont
    (hdecay.imp fun _ h x hx ↦ (h x hx).2)
  have hnsph : ∀ᵐ x : Vec3 ∂volume, x ∉ Metric.sphere (0 : Vec3) R :=
    compl_mem_ae_iff.mpr (by simpa using Measure.addHaar_sphere volume (0 : Vec3) R)
  rw [heq]
  filter_upwards [hmem.coeFn_toLp, hnsph] with x hx hx_sph
  rw [hx]
  by_cases hxb : x ∈ Metric.ball (0 : Vec3) R
  · rw [piecewiseBallStrayField_of_mem_ball hxb, hgIn_eq x hxb]
  · have hx_ext : x ∈ (Metric.closedBall (0 : Vec3) R)ᶜ := by
      have hgt : R < ‖x‖ := lt_of_le_of_ne (not_lt.mp (mem_ball_zero_iff.not.mp hxb))
        (Ne.symm (by simpa [mem_sphere_zero_iff_norm] using hx_sph))
      simpa [mem_closedBall_zero_iff] using hgt
    rw [piecewiseBallStrayField_of_notMem_ball hxb, hgExt_eq x hx_ext]

/-- Magnetostatic self-energy formula for a piecewise-harmonic ball potential:
$E_{\mathrm{mag}}(B(0, R), m) = \int_{B(0, R)} \langle g_{\mathrm{in}}(x), m(x) \rangle\,
\mathrm{d}x$. -/
theorem magnetostaticEnergy_eq_integral_grad_of_piecewiseHarmonic_ball {R : ℝ} (hR : 0 < R)
    {m : Vec3 → Vec3} {mLp : Lp Vec3 2 (volume.restrict (Metric.ball (0 : Vec3) R))}
    (hm_ae : (mLp : Vec3 → Vec3) =ᵐ[volume.restrict (Metric.ball (0 : Vec3) R)] m)
    {Φ : Vec3 → ℝ} {gIn gExt : Vec3 → Vec3}
    (hΦ_cont : Continuous Φ)
    (hm_cont : ContinuousOn m (Metric.closedBall (0 : Vec3) R))
    (hm_cd : ContDiffOn ℝ 1 m (Metric.ball (0 : Vec3) R))
    (hm_div : ∀ x ∈ Metric.ball (0 : Vec3) R, fderivDivergence m x = 0)
    (hΦ_in_cd : ContDiffOn ℝ 2 Φ (Metric.ball (0 : Vec3) R))
    (hΦ_in_lap : ∀ x ∈ Metric.ball (0 : Vec3) R, Δ Φ x = 0)
    (hgIn_cont : ContinuousOn gIn (Metric.closedBall (0 : Vec3) R))
    (hgIn_eq : ∀ x ∈ Metric.ball (0 : Vec3) R, _root_.gradient Φ x = gIn x)
    (hΦ_ext_cd : ContDiffOn ℝ 2 Φ (Metric.closedBall (0 : Vec3) R)ᶜ)
    (hΦ_ext_lap : ∀ x ∈ (Metric.closedBall (0 : Vec3) R)ᶜ, Δ Φ x = 0)
    (hgExt_cont : ContinuousOn gExt (Metric.ball (0 : Vec3) R)ᶜ)
    (hgExt_eq : ∀ x ∈ (Metric.closedBall (0 : Vec3) R)ᶜ, _root_.gradient Φ x = gExt x)
    (hflux : ∀ θ : Metric.sphere (0 : Vec3) 1,
      ⟪m (R • (θ : Vec3)) - gIn (R • (θ : Vec3)), (θ : Vec3)⟫_ℝ =
        ⟪-gExt (R • (θ : Vec3)), (θ : Vec3)⟫_ℝ)
    (hdecay : ∃ C : ℝ, ∀ x : Vec3, R < ‖x‖ →
      |Φ x| ≤ C / ‖x‖ ^ 2 ∧ ‖gExt x‖ ≤ C / ‖x‖ ^ 3) :
    magnetostaticEnergy (Metric.ball (0 : Vec3) R) mLp =
      ∫ x in Metric.ball (0 : Vec3) R, ⟪gIn x, m x⟫_ℝ := by
  have heq := demagField_eq_piecewiseBallStrayField hR hm_ae hΦ_cont hm_cont hm_cd hm_div
    hΦ_in_cd hΦ_in_lap hgIn_cont hgIn_eq hΦ_ext_cd hΦ_ext_lap hgExt_cont hgExt_eq hflux hdecay
  have hmem := memLp_piecewiseBallStrayField hR hgIn_cont hgExt_cont
    (hdecay.imp fun _ h x hx ↦ (h x hx).2)
  rw [magnetostaticEnergy_apply, heq]
  have hae : (fun x : Vec3 ↦ ⟪(hmem.toLp (piecewiseBallStrayField R gIn gExt)) x, mLp x⟫_ℝ)
      =ᵐ[volume.restrict (Metric.ball (0 : Vec3) R)] fun x : Vec3 ↦ -⟪gIn x, m x⟫_ℝ := by
    filter_upwards [ae_restrict_of_ae hmem.coeFn_toLp, hm_ae, ae_restrict_mem measurableSet_ball]
      with x hx hm hxb
    rw [hx, hm, piecewiseBallStrayField_of_mem_ball hxb, inner_neg_left]
  rw [integral_congr_ae hae, integral_neg, neg_neg]

end PiecewiseHarmonicBall

/-! ### Uniform Single-Domain Property on Euclidean Balls -/

section UniformBall

private lemma volume_real_ball_vec3 {R : ℝ} (hR : 0 < R) :
    volume.real (Metric.ball (0 : Vec3) R) = (4 / 3 : ℝ) * Real.pi * R ^ 3 := by
  rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three (0 : Vec3) R,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le,
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Square-integrability of any constant vector field on the Euclidean ball $B(0, R)$. -/
theorem memLp_const_ball (R : ℝ) (σ : Vec3) :
    MemLp (fun _ : Vec3 ↦ σ) 2 (volume.restrict (Metric.ball (0 : Vec3) R)) := by
  have : IsFiniteMeasure ((volume : Measure Vec3).restrict (Metric.ball (0 : Vec3) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact memLp_const σ

/-- Constant magnetization $\sigma \in \mathbb{R}^3$ viewed as an element of
$L^2(B(0, R); \mathbb{R}^3)$. -/
def constBallLp (R : ℝ) (σ : Vec3) : Lp Vec3 2 (volume.restrict (Metric.ball (0 : Vec3) R)) :=
  (memLp_const_ball R σ).toLp (fun _ : Vec3 ↦ σ)

/-- Definitional unfolding of `constBallLp`. -/
theorem constBallLp_def (R : ℝ) (σ : Vec3) :
    constBallLp R σ = (memLp_const_ball R σ).toLp (fun _ : Vec3 ↦ σ) := by
  unfold constBallLp; rfl

/-- Almost-everywhere constant representation of `constBallLp R σ` on $B(0, R)$. -/
theorem coeFn_constBallLp (R : ℝ) (σ : Vec3) :
    (constBallLp R σ : Vec3 → Vec3) =ᵐ[volume.restrict (Metric.ball (0 : Vec3) R)]
      fun _ ↦ σ := by
  rw [constBallLp_def]
  exact (memLp_const_ball R σ).coeFn_toLp

/-- Squared $L^2$ norm of a constant magnetization on the ball $B(0, R)$ ($R > 0$):
$\|\sigma\|_{L^2(B(0, R))}^2 = \frac{4}{3}\pi R^3 \|\sigma\|^2$. -/
theorem norm_constBallLp_sq {R : ℝ} (hR : 0 < R) (σ : Vec3) :
    ‖constBallLp R σ‖ ^ 2 = (4 / 3 : ℝ) * Real.pi * R ^ 3 * ‖σ‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae : (fun x : Vec3 ↦ ⟪(constBallLp R σ) x, (constBallLp R σ) x⟫_ℝ)
      =ᵐ[volume.restrict (Metric.ball (0 : Vec3) R)] fun _ : Vec3 ↦ ‖σ‖ ^ 2 :=
    (coeFn_constBallLp R σ).mono fun _ hx ↦ by dsimp only; rw [hx, real_inner_self_eq_norm_sq]
  rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, volume_real_ball_vec3 hR]

/-- Explicit continuous magnetostatic scalar potential for a uniform magnetization $\sigma$ on
$B(0, R)$: $\Phi(x) = \frac{1}{3}\langle \sigma, x \rangle$ for $\|x\| \le R$ and
$\Phi(x) = \frac{R^3}{3\|x\|^3}\langle \sigma, x \rangle$ for $\|x\| > R$. -/
def uniformBallPotential (R : ℝ) (σ : Vec3) (x : Vec3) : ℝ :=
  if ‖x‖ ≤ R then (1 / 3 : ℝ) * ⟪σ, x⟫_ℝ else (R ^ 3 / (3 * ‖x‖ ^ 3)) * ⟪σ, x⟫_ℝ

/-- Definitional unfolding of `uniformBallPotential`. -/
theorem uniformBallPotential_def (R : ℝ) (σ : Vec3) (x : Vec3) :
    uniformBallPotential R σ x =
      if ‖x‖ ≤ R then (1 / 3 : ℝ) * ⟪σ, x⟫_ℝ else (R ^ 3 / (3 * ‖x‖ ^ 3)) * ⟪σ, x⟫_ℝ := by
  unfold uniformBallPotential; rfl

/-- Evaluation of `uniformBallPotential` on the closed ball $\overline{B}(0, R)$. -/
@[simp, grind =]
theorem uniformBallPotential_of_norm_le {R : ℝ} {σ x : Vec3} (hx : ‖x‖ ≤ R) :
    uniformBallPotential R σ x = (1 / 3 : ℝ) * ⟪σ, x⟫_ℝ := by
  rw [uniformBallPotential_def, ite_eq_left_iff]; exact fun h ↦ absurd hx h

/-- Evaluation of `uniformBallPotential` strictly outside $\overline{B}(0, R)$. -/
@[simp, grind =]
theorem uniformBallPotential_of_norm_gt {R : ℝ} {σ x : Vec3} (hx : R < ‖x‖) :
    uniformBallPotential R σ x = (R ^ 3 / (3 * ‖x‖ ^ 3)) * ⟪σ, x⟫_ℝ := by
  rw [uniformBallPotential_def, ite_eq_right_iff]; exact fun h ↦ absurd h hx.not_ge

/-- Exterior gradient field of `uniformBallPotential R σ`:
$g_{\mathrm{ext}}(x) = \frac{R^3}{3\|x\|^3}\sigma -
\frac{R^3 \langle \sigma, x \rangle}{\|x\|^5} x$. -/
def uniformBallExtGradient (R : ℝ) (σ : Vec3) (x : Vec3) : Vec3 :=
  (R ^ 3 / (3 * ‖x‖ ^ 3)) • σ - (R ^ 3 * ⟪σ, x⟫_ℝ / ‖x‖ ^ 5) • x

/-- Definitional unfolding of `uniformBallExtGradient`. -/
theorem uniformBallExtGradient_def (R : ℝ) (σ : Vec3) (x : Vec3) :
    uniformBallExtGradient R σ x =
      (R ^ 3 / (3 * ‖x‖ ^ 3)) • σ - (R ^ 3 * ⟪σ, x⟫_ℝ / ‖x‖ ^ 5) • x := by
  unfold uniformBallExtGradient; rfl

/-- For $R > 0$, `uniformBallPotential R σ` is continuous on all of $\mathbb{R}^3$. -/
theorem continuous_uniformBallPotential {R : ℝ} (hR : 0 < R) (σ : Vec3) :
    Continuous (uniformBallPotential R σ) := by
  have huniv : {x : Vec3 | ‖x‖ ≤ R} ∪ {x : Vec3 | R ≤ ‖x‖} = univ := by
    ext x; simpa using le_total ‖x‖ R
  rw [← continuousOn_univ, ← huniv]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le continuous_norm continuous_const)
    (isClosed_le continuous_const continuous_norm)
  · exact (continuous_const.mul (continuous_const.inner continuous_id)).continuousOn.congr
      fun x hx ↦ uniformBallPotential_of_norm_le hx
  · have hcont : ContinuousOn (fun x : Vec3 ↦ (R ^ 3 / (3 * ‖x‖ ^ 3)) * ⟪σ, x⟫_ℝ)
        {x : Vec3 | R ≤ ‖x‖} :=
      (continuousOn_const.div (continuousOn_const.mul (continuous_norm.pow 3).continuousOn)
        fun x hx ↦ mul_ne_zero (by norm_num) (pow_ne_zero 3 (hR.trans_le hx).ne')).mul
        (continuous_const.inner continuous_id).continuousOn
    refine hcont.congr fun x (hx : R ≤ ‖x‖) ↦ ?_
    rcases eq_or_lt_of_le hx with heq | hlt
    · dsimp only; rw [uniformBallPotential_of_norm_le heq.symm.le, ← heq]; field_simp
    · exact uniformBallPotential_of_norm_gt hlt

private lemma uniformBallPotential_eventuallyEq_in {R : ℝ} {σ x : Vec3}
    (hx : x ∈ Metric.ball (0 : Vec3) R) :
    uniformBallPotential R σ =ᶠ[𝓝 x] fun y ↦ (1 / 3 : ℝ) * ⟪σ, y⟫_ℝ :=
  eventually_of_mem (isOpen_ball.mem_nhds hx) fun _ hy ↦
    uniformBallPotential_of_norm_le (mem_ball_zero_iff.mp hy).le

private lemma uniformBallPotential_eventuallyEq_ext {R : ℝ} {σ x : Vec3}
    (hx : x ∈ (Metric.closedBall (0 : Vec3) R)ᶜ) :
    uniformBallPotential R σ =ᶠ[𝓝 x] fun y ↦ (R ^ 3 / (3 * ‖y‖ ^ 3)) * ⟪σ, y⟫_ℝ :=
  eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hx) fun _ hy ↦
    uniformBallPotential_of_norm_gt (not_le.mp (mem_closedBall_zero_iff.not.mp hy))

private lemma laplacian_clm (L : Vec3 →L[ℝ] ℝ) (x : Vec3) : Δ (L : Vec3 → ℝ) x = 0 := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have hf : fderiv ℝ (L : Vec3 → ℝ) = fun _ ↦ L := funext fun _ ↦ L.fderiv
  simp [iteratedFDeriv_two_apply, hf]

private lemma inv_norm_cube_eq_rpow (x : Vec3) :
    (‖x‖ ^ 3)⁻¹ = (‖x‖ ^ 2) ^ (-(3 : ℝ) / 2) := by
  by_cases hx : x = 0
  · subst hx; norm_num
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [← Real.rpow_natCast ‖x‖ 3, ← Real.rpow_neg hpos.le, ← Real.rpow_natCast ‖x‖ 2,
      ← Real.rpow_mul hpos.le]
    norm_num

private lemma hasGradientAt_inv_norm_cube {x : Vec3} (hx : x ≠ 0) :
    HasGradientAt (fun y : Vec3 ↦ (‖y‖ ^ 3)⁻¹) ((-(3 : ℝ) / ‖x‖ ^ 5) • x) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [show (fun y : Vec3 ↦ (‖y‖ ^ 3)⁻¹) = fun y : Vec3 ↦ (‖y‖ ^ 2) ^ (-(3 : ℝ) / 2) from
    funext inv_norm_cube_eq_rpow, hasGradientAt_iff_hasFDerivAt]
  have hd := (Real.hasDerivAt_rpow_const (p := -(3 : ℝ) / 2)
    (Or.inl (pow_ne_zero 2 hpos.ne'))).comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  refine hd.congr_fderiv ?_
  have hrpow : (‖x‖ ^ 2) ^ (-(3 : ℝ) / 2 - 1) = (‖x‖ ^ 5)⁻¹ := by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hpos.le, ← Real.rpow_natCast ‖x‖ 5,
      ← Real.rpow_neg hpos.le]
    norm_num
  ext z
  simp only [toDual_apply_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
    real_inner_smul_left, hrpow]
  ring

private lemma laplacian_inv_norm_cube {x : Vec3} (hx : x ≠ 0) :
    Δ (fun y : Vec3 ↦ (‖y‖ ^ 3)⁻¹) x = 6 / ‖x‖ ^ 5 := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hpos
  have hcomp := (Real.contDiffAt_rpow_const (p := -(3 : ℝ) / 2)
    (Or.inl hsq.ne')).laplacian_comp (q := fun y : Vec3 ↦ ‖y‖ ^ 2) (contDiff_norm_sq ℝ).contDiffAt
  have hd1 : deriv (fun t : ℝ ↦ t ^ (-(3 : ℝ) / 2)) (‖x‖ ^ 2) =
      (-(3 : ℝ) / 2) * (‖x‖ ^ 2) ^ (-(5 : ℝ) / 2) := by
    simpa [show -(3 : ℝ) / 2 - 1 = -(5 : ℝ) / 2 by ring] using
      (Real.hasDerivAt_rpow_const (p := -(3 : ℝ) / 2) (Or.inl hsq.ne')).deriv
  have hd_ev : deriv (fun t : ℝ ↦ t ^ (-(3 : ℝ) / 2)) =ᶠ[𝓝 (‖x‖ ^ 2)]
      fun t : ℝ ↦ (-(3 : ℝ) / 2) * t ^ (-(5 : ℝ) / 2) :=
    eventually_of_mem (isOpen_ne.mem_nhds hsq.ne') fun t ht ↦ by
      simpa [show -(3 : ℝ) / 2 - 1 = -(5 : ℝ) / 2 by ring] using
        (Real.hasDerivAt_rpow_const (p := -(3 : ℝ) / 2) (Or.inl ht)).deriv
  have hd2 : deriv (deriv (fun t : ℝ ↦ t ^ (-(3 : ℝ) / 2))) (‖x‖ ^ 2) =
      (15 / 4 : ℝ) * (‖x‖ ^ 2) ^ (-(7 : ℝ) / 2) := by
    rw [hd_ev.deriv_eq, ((Real.hasDerivAt_rpow_const (p := -(5 : ℝ) / 2)
      (Or.inl hsq.ne')).const_mul (-(3 : ℝ) / 2)).deriv,
      show -(5 : ℝ) / 2 - 1 = -(7 : ℝ) / 2 by ring]; ring
  have hgrad_q : ‖_root_.gradient (fun y : Vec3 ↦ ‖y‖ ^ 2) x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
    have hg : _root_.gradient (fun y : Vec3 ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
      simpa using TauCeti.gradient_mul_norm_sq_add (2 : ℝ) 0 x
    rw [hg, norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
  have hlap_q : Δ (fun y : Vec3 ↦ ‖y‖ ^ 2) x = 6 := by
    rw [TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]; norm_num
  have h5 : (‖x‖ ^ 2) ^ (-(5 : ℝ) / 2) = (‖x‖ ^ 5)⁻¹ := by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hpos.le, ← Real.rpow_natCast ‖x‖ 5,
      ← Real.rpow_neg hpos.le]; norm_num
  have h7 : (‖x‖ ^ 2) ^ (-(7 : ℝ) / 2) * ‖x‖ ^ 2 = (‖x‖ ^ 5)⁻¹ := by
    rw [← Real.rpow_add_one hsq.ne', show -(7 : ℝ) / 2 + 1 = -(5 : ℝ) / 2 by ring, h5]
  rw [show (fun y : Vec3 ↦ (‖y‖ ^ 3)⁻¹) = fun y : Vec3 ↦ (‖y‖ ^ 2) ^ (-(3 : ℝ) / 2) from
    funext inv_norm_cube_eq_rpow]
  change Δ ((fun t : ℝ ↦ t ^ (-(3 : ℝ) / 2)) ∘ fun y : Vec3 ↦ ‖y‖ ^ 2) x = 6 / ‖x‖ ^ 5
  rw [hcomp, hd1, hd2, hgrad_q, hlap_q, h5]
  have hmul : (15 / 4 : ℝ) * (‖x‖ ^ 2) ^ (-(7 : ℝ) / 2) * (4 * ‖x‖ ^ 2) = 15 * (‖x‖ ^ 5)⁻¹ := by
    linear_combination 15 * h7
  rw [hmul]; ring

private lemma contDiffOn_uniformBallPotential_ball (R : ℝ) (σ : Vec3) :
    ContDiffOn ℝ 2 (uniformBallPotential R σ) (Metric.ball (0 : Vec3) R) := by
  have hcd : ContDiff ℝ ⊤ (fun y : Vec3 ↦ (1 / 3 : ℝ) * ⟪σ, y⟫_ℝ) :=
    contDiff_const.mul (contDiff_const.inner ℝ contDiff_id)
  exact (hcd.contDiffOn.congr fun x hx ↦
    uniformBallPotential_of_norm_le (mem_ball_zero_iff.mp hx).le).of_le le_top

private lemma contDiffOn_uniformBallPotential_compl_closedBall {R : ℝ} (hR : 0 < R) (σ : Vec3) :
    ContDiffOn ℝ 2 (uniformBallPotential R σ) (Metric.closedBall (0 : Vec3) R)ᶜ := by
  have hne : ∀ x ∈ (Metric.closedBall (0 : Vec3) R)ᶜ, x ≠ 0 := fun x hx ↦
    norm_pos_iff.mp (hR.trans (not_le.mp (mem_closedBall_zero_iff.not.mp hx)))
  have hcd : ContDiffOn ℝ ⊤ (fun x : Vec3 ↦ (R ^ 3 / (3 * ‖x‖ ^ 3)) * ⟪σ, x⟫_ℝ)
      (Metric.closedBall (0 : Vec3) R)ᶜ :=
    (contDiffOn_const.div (contDiffOn_const.mul ((contDiffOn_id.norm ℝ hne).pow 3)) fun x hx ↦
      mul_ne_zero (by norm_num) (pow_ne_zero 3 (norm_ne_zero_iff.mpr (hne x hx)))).mul
      (contDiff_const.inner ℝ contDiff_id).contDiffOn
  exact (hcd.congr fun x hx ↦
    uniformBallPotential_of_norm_gt (not_le.mp (mem_closedBall_zero_iff.not.mp hx))).of_le le_top

/-- On the open ball $B(0, R)$, the gradient of `uniformBallPotential R σ` is the constant vector
$\frac{1}{3}\sigma$. -/
theorem gradient_uniformBallPotential_ball (R : ℝ) (σ : Vec3) {x : Vec3}
    (hx : x ∈ Metric.ball (0 : Vec3) R) :
    _root_.gradient (uniformBallPotential R σ) x = (1 / 3 : ℝ) • σ := by
  rw [(uniformBallPotential_eventuallyEq_in hx).gradient_eq]
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
  refine (((innerSL ℝ σ).hasFDerivAt (x := x)).const_mul (1 / 3 : ℝ)).congr_fderiv ?_
  ext z; simp

/-- For $R > 0$, on $\mathbb{R}^3 \setminus \overline{B}(0, R)$, the gradient of
`uniformBallPotential R σ` equals `uniformBallExtGradient R σ`. -/
theorem gradient_uniformBallPotential_compl_closedBall {R : ℝ} (hR : 0 < R) (σ : Vec3) {x : Vec3}
    (hx : x ∈ (Metric.closedBall (0 : Vec3) R)ᶜ) :
    _root_.gradient (uniformBallPotential R σ) x = uniformBallExtGradient R σ x := by
  have hne : x ≠ 0 := norm_pos_iff.mp (hR.trans (not_le.mp (mem_closedBall_zero_iff.not.mp hx)))
  have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  rw [(uniformBallPotential_eventuallyEq_ext hx).gradient_eq]
  have hmul : HasFDerivAt (fun y : Vec3 ↦ (R ^ 3 / (3 * ‖y‖ ^ 3)) * ⟪σ, y⟫_ℝ)
      ((R ^ 3 / 3) • ((‖x‖ ^ 3)⁻¹ • innerSL ℝ σ +
        ⟪σ, x⟫_ℝ • toDual ℝ Vec3 ((-(3 : ℝ) / ‖x‖ ^ 5) • x))) x := by
    refine ((((hasGradientAt_inv_norm_cube hne).hasFDerivAt).fun_mul
      (innerSL ℝ σ).hasFDerivAt).const_mul (R ^ 3 / 3)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp only [innerSL_apply_apply]; ring)
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr (hmul.congr_fderiv ?_))
  ext z
  simp only [toDual_apply_apply, smul_apply, add_apply, innerSL_apply_apply, smul_eq_mul,
    uniformBallExtGradient_def, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial]
  field_simp; ring

/-- On the open ball $B(0, R)$, `uniformBallPotential R σ` is harmonic ($\Delta \Phi = 0$). -/
theorem laplacian_uniformBallPotential_ball (R : ℝ) (σ : Vec3) {x : Vec3}
    (hx : x ∈ Metric.ball (0 : Vec3) R) :
    Δ (uniformBallPotential R σ) x = 0 := by
  rw [(laplacian_congr_nhds (uniformBallPotential_eventuallyEq_in hx)).eq_of_nhds,
    show (fun y : Vec3 ↦ (1 / 3 : ℝ) * ⟪σ, y⟫_ℝ) = (((1 / 3 : ℝ) • innerSL ℝ σ : Vec3 →L[ℝ] ℝ))
      by ext y; simp]
  exact laplacian_clm ((1 / 3 : ℝ) • innerSL ℝ σ) x

/-- For $R > 0$, on $\mathbb{R}^3 \setminus \overline{B}(0, R)$, `uniformBallPotential R σ` is
harmonic ($\Delta \Phi = 0$). -/
theorem laplacian_uniformBallPotential_compl_closedBall {R : ℝ} (hR : 0 < R) (σ : Vec3) {x : Vec3}
    (hx : x ∈ (Metric.closedBall (0 : Vec3) R)ᶜ) :
    Δ (uniformBallPotential R σ) x = 0 := by
  have hne : x ≠ 0 := norm_pos_iff.mp (hR.trans (not_le.mp (mem_closedBall_zero_iff.not.mp hx)))
  have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  rw [(laplacian_congr_nhds (uniformBallPotential_eventuallyEq_ext hx)).eq_of_nhds]
  have hfun : (fun y : Vec3 ↦ (R ^ 3 / (3 * ‖y‖ ^ 3)) * ⟪σ, y⟫_ℝ) =
      (R ^ 3 / 3 : ℝ) • fun y : Vec3 ↦ ⟪σ, y⟫_ℝ * (‖y‖ ^ 3)⁻¹ := by
    ext y; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hf : ContDiffAt ℝ 2 (fun y : Vec3 ↦ ⟪σ, y⟫_ℝ) x := (innerSL ℝ σ).contDiff.contDiffAt
  have hg : ContDiffAt ℝ 2 (fun y : Vec3 ↦ (‖y‖ ^ 3)⁻¹) x := by
    rw [show (fun y : Vec3 ↦ (‖y‖ ^ 3)⁻¹) = fun y : Vec3 ↦ (‖y‖ ^ 2) ^ (-(3 : ℝ) / 2) from
      funext inv_norm_cube_eq_rpow]
    exact (Real.contDiffAt_rpow_const (Or.inl (pow_ne_zero 2 hnorm_ne))).comp x
      (contDiff_norm_sq ℝ).contDiffAt
  have hlap_f : Δ (fun y : Vec3 ↦ ⟪σ, y⟫_ℝ) x = 0 := laplacian_clm (innerSL ℝ σ) x
  have hgrad_f : _root_.gradient (fun y : Vec3 ↦ ⟪σ, y⟫_ℝ) x = σ :=
    HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr
      ((innerSL ℝ σ).hasFDerivAt.congr_fderiv (by ext z; simp)))
  rw [hfun, laplacian_smul (R ^ 3 / 3) (hf.mul hg), hf.laplacian_fun_mul hg, hlap_f, hgrad_f,
    laplacian_inv_norm_cube hne, (hasGradientAt_inv_norm_cube hne).gradient, real_inner_smul_right]
  simp only [smul_eq_mul]; field_simp; ring

private lemma continuousOn_uniformBallExtGradient {R : ℝ} (hR : 0 < R) (σ : Vec3) :
    ContinuousOn (uniformBallExtGradient R σ) (Metric.ball (0 : Vec3) R)ᶜ := by
  have hne : ∀ x ∈ (Metric.ball (0 : Vec3) R)ᶜ, ‖x‖ ≠ 0 := fun x hx ↦
    (hR.trans_le (not_lt.mp (mem_ball_zero_iff.not.mp hx))).ne'
  refine ContinuousOn.sub ?_ ?_
  · exact (continuousOn_const.div (continuousOn_const.mul (continuous_norm.pow 3).continuousOn)
      fun x hx ↦ mul_ne_zero (by norm_num) (pow_ne_zero 3 (hne x hx))).smul continuousOn_const
  · exact ((continuousOn_const.mul (continuous_const.inner continuous_id).continuousOn).div
      (continuous_norm.pow 5).continuousOn fun x hx ↦ pow_ne_zero 5 (hne x hx)).smul
      continuousOn_id

private lemma normalFlux_uniformBallPotential {R : ℝ} (hR : 0 < R) (σ : Vec3)
    (θ : Metric.sphere (0 : Vec3) 1) :
    ⟪σ - (1 / 3 : ℝ) • σ, (θ : Vec3)⟫_ℝ =
      ⟪-uniformBallExtGradient R σ (R • (θ : Vec3)), (θ : Vec3)⟫_ℝ := by
  have hθ : ‖(θ : Vec3)‖ = 1 := norm_eq_of_mem_sphere θ
  have hnorm : ‖R • (θ : Vec3)‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg hR.le, hθ, mul_one]
  rw [uniformBallExtGradient_def, hnorm, inner_neg_left, inner_sub_left, inner_sub_left,
    inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_left,
    real_inner_self_eq_norm_sq, hθ, one_pow, mul_one]
  simp only [starRingEnd_apply, star_trivial]
  field_simp; ring

private lemma decay_uniformBallPotential {R : ℝ} (hR : 0 < R) (σ : Vec3) :
    ∃ C : ℝ, ∀ x : Vec3, R < ‖x‖ →
      |uniformBallPotential R σ x| ≤ C / ‖x‖ ^ 2 ∧
        ‖uniformBallExtGradient R σ x‖ ≤ C / ‖x‖ ^ 3 := by
  refine ⟨(4 / 3 : ℝ) * R ^ 3 * ‖σ‖, fun x hx ↦ ?_⟩
  have hx0 : 0 < ‖x‖ := hR.trans hx
  have hcs : |⟪σ, x⟫_ℝ| ≤ ‖σ‖ * ‖x‖ := abs_real_inner_le_norm σ x
  constructor
  · rw [uniformBallPotential_of_norm_gt hx, abs_mul, abs_of_nonneg (by positivity)]
    calc (R ^ 3 / (3 * ‖x‖ ^ 3)) * |⟪σ, x⟫_ℝ|
      _ ≤ (R ^ 3 / (3 * ‖x‖ ^ 3)) * (‖σ‖ * ‖x‖) := mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (1 / 3 : ℝ) * R ^ 3 * ‖σ‖ / ‖x‖ ^ 2 := by field_simp
      _ ≤ (4 / 3 : ℝ) * R ^ 3 * ‖σ‖ / ‖x‖ ^ 2 := by gcongr; norm_num
  · calc ‖uniformBallExtGradient R σ x‖
      _ ≤ ‖(R ^ 3 / (3 * ‖x‖ ^ 3)) • σ‖ + ‖(R ^ 3 * ⟪σ, x⟫_ℝ / ‖x‖ ^ 5) • x‖ :=
          norm_sub_le _ _
      _ = (R ^ 3 / (3 * ‖x‖ ^ 3)) * ‖σ‖ + (R ^ 3 * |⟪σ, x⟫_ℝ| / ‖x‖ ^ 5) * ‖x‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs,
            abs_div, abs_mul, abs_of_nonneg (pow_nonneg hR.le 3),
            abs_of_nonneg (pow_nonneg hx0.le 5)]
      _ ≤ (R ^ 3 / (3 * ‖x‖ ^ 3)) * ‖σ‖ + (R ^ 3 * (‖σ‖ * ‖x‖) / ‖x‖ ^ 5) * ‖x‖ := by gcongr
      _ = (4 / 3 : ℝ) * R ^ 3 * ‖σ‖ / ‖x‖ ^ 3 := by field_simp; ring

/-- Square-integrability of the explicit piecewise stray field of a uniform magnetization on
$B(0, R)$ ($R > 0$). -/
theorem memLp_uniformBallStrayField {R : ℝ} (hR : 0 < R) (σ : Vec3) :
    MemLp (piecewiseBallStrayField R (fun _ ↦ (1 / 3 : ℝ) • σ) (uniformBallExtGradient R σ))
      2 (volume : Measure Vec3) :=
  memLp_piecewiseBallStrayField hR continuousOn_const (continuousOn_uniformBallExtGradient hR σ)
    ((decay_uniformBallPotential hR σ).imp fun _ h x hx ↦ (h x hx).2)

/-- Whole-space demagnetizing field of a uniform magnetization $\sigma$ on $B(0, R)$ ($R > 0$):
equals $-\frac{1}{3}\sigma$ inside $B(0, R)$ and $-\nabla \Phi_{\mathrm{ext}}$ outside $B(0, R)$.
-/
theorem demagField_constBallLp {R : ℝ} (hR : 0 < R) (σ : Vec3) :
    demagField (extendByZeroLp (Metric.ball (0 : Vec3) R) (constBallLp R σ)) =
      (memLp_uniformBallStrayField hR σ).toLp
        (piecewiseBallStrayField R (fun _ ↦ (1 / 3 : ℝ) • σ) (uniformBallExtGradient R σ)) :=
  demagField_eq_piecewiseBallStrayField hR (coeFn_constBallLp R σ)
    (continuous_uniformBallPotential hR σ) continuousOn_const contDiffOn_const
    (fun x _ ↦ by simp [fderivDivergence_apply])
    (contDiffOn_uniformBallPotential_ball R σ)
    (fun _ hx ↦ laplacian_uniformBallPotential_ball R σ hx)
    continuousOn_const (fun _ hx ↦ gradient_uniformBallPotential_ball R σ hx)
    (contDiffOn_uniformBallPotential_compl_closedBall hR σ)
    (fun _ hx ↦ laplacian_uniformBallPotential_compl_closedBall hR σ hx)
    (continuousOn_uniformBallExtGradient hR σ)
    (fun _ hx ↦ gradient_uniformBallPotential_compl_closedBall hR σ hx)
    (normalFlux_uniformBallPotential hR σ) (decay_uniformBallPotential hR σ)

/-- **Uniform Single-Domain Property on Euclidean Balls** (Osborn 1945, Brown 1962):
for $R > 0$ and any constant magnetization $\sigma \in \mathbb{R}^3$, the interior demagnetizing
field on $B(0, R)$ equals the constant vector $-\frac{1}{3}\sigma$ almost everywhere. -/
theorem demagField_constBallLp_ae {R : ℝ} (hR : 0 < R) (σ : Vec3) :
    (demagField (extendByZeroLp (Metric.ball (0 : Vec3) R) (constBallLp R σ)) : Vec3 → Vec3)
      =ᵐ[volume.restrict (Metric.ball (0 : Vec3) R)] fun _ ↦ -((1 / 3 : ℝ) • σ) := by
  rw [demagField_constBallLp hR σ]
  filter_upwards [ae_restrict_of_ae (memLp_uniformBallStrayField hR σ).coeFn_toLp,
    ae_restrict_mem measurableSet_ball] with x hx hxb
  rw [hx, piecewiseBallStrayField_of_mem_ball hxb]

/-- Explicit magnetostatic self-energy of a uniform magnetization $\sigma$ on $B(0, R)$ ($R > 0$):
$E_{\mathrm{mag}}(B(0, R), \sigma) = \frac{4}{9}\pi R^3 \|\sigma\|^2$. -/
theorem magnetostaticEnergy_constBallLp_eq_pi {R : ℝ} (hR : 0 < R) (σ : Vec3) :
    magnetostaticEnergy (Metric.ball (0 : Vec3) R) (constBallLp R σ) =
      (4 / 9 : ℝ) * Real.pi * R ^ 3 * ‖σ‖ ^ 2 := by
  rw [magnetostaticEnergy_eq_integral_grad_of_piecewiseHarmonic_ball hR (coeFn_constBallLp R σ)
    (continuous_uniformBallPotential hR σ) continuousOn_const contDiffOn_const
    (fun x _ ↦ by simp [fderivDivergence_apply])
    (contDiffOn_uniformBallPotential_ball R σ)
    (fun _ hx ↦ laplacian_uniformBallPotential_ball R σ hx)
    continuousOn_const (fun _ hx ↦ gradient_uniformBallPotential_ball R σ hx)
    (contDiffOn_uniformBallPotential_compl_closedBall hR σ)
    (fun _ hx ↦ laplacian_uniformBallPotential_compl_closedBall hR σ hx)
    (continuousOn_uniformBallExtGradient hR σ)
    (fun _ hx ↦ gradient_uniformBallPotential_compl_closedBall hR σ hx)
    (normalFlux_uniformBallPotential hR σ) (decay_uniformBallPotential hR σ)]
  simp only [inner_smul_left, real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial,
    setIntegral_const, smul_eq_mul, volume_real_ball_vec3 hR]
  ring

/-- Demagnetizing factor $\frac{1}{3}$ identity for a Euclidean ball $B(0, R)$ ($R > 0$):
$E_{\mathrm{mag}}(B(0, R), \sigma) = \frac{1}{3}\|\sigma\|_{L^2(B(0, R))}^2$. -/
theorem magnetostaticEnergy_constBallLp {R : ℝ} (hR : 0 < R) (σ : Vec3) :
    magnetostaticEnergy (Metric.ball (0 : Vec3) R) (constBallLp R σ) =
      (1 / 3 : ℝ) * ‖constBallLp R σ‖ ^ 2 := by
  rw [magnetostaticEnergy_constBallLp_eq_pi hR σ, norm_constBallLp_sq hR σ]; ring

/-- **Mean-Magnetization Lower Bound on Euclidean Balls** (Di Fratta 2016):
for every $R > 0$ and $m \in L^2(B(0, R); \mathbb{R}^3)$,
$$E_{\mathrm{mag}}(B(0, R), m) \ge
\frac{1}{3}\,|B(0, R)|\,\Bigl\||B(0, R)|^{-1} \int_{B(0, R)} m(x)\,\mathrm{d}x\Bigr\|^2.$$ -/
theorem magnetostaticEnergy_ball_ge_mean {R : ℝ} (hR : 0 < R)
    (m : Lp Vec3 2 (volume.restrict (Metric.ball (0 : Vec3) R))) :
    (1 / 3 : ℝ) * volume.real (Metric.ball (0 : Vec3) R) *
        ‖(volume.real (Metric.ball (0 : Vec3) R))⁻¹ •
          ∫ x in Metric.ball (0 : Vec3) R, m x‖ ^ 2 ≤
      magnetostaticEnergy (Metric.ball (0 : Vec3) R) m := by
  let V : ℝ := volume.real (Metric.ball (0 : Vec3) R)
  have hV_pos : 0 < V := by dsimp only [V]; rw [volume_real_ball_vec3 hR]; positivity
  let mbar : Vec3 := V⁻¹ • ∫ x in Metric.ball (0 : Vec3) R, m x
  let u : Lp Vec3 2 (volume.restrict (Metric.ball (0 : Vec3) R)) := constBallLp R mbar
  have : IsFiniteMeasure ((volume : Measure Vec3).restrict (Metric.ball (0 : Vec3) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hm_int : Integrable (m : Vec3 → Vec3) (volume.restrict (Metric.ball (0 : Vec3) R)) :=
    (Lp.memLp m).integrable one_le_two
  have h1 : (∫ x in Metric.ball (0 : Vec3) R,
        ⟪demagField (extendByZeroLp (Metric.ball (0 : Vec3) R) u) x, m x⟫_ℝ) =
      -(1 / 3 : ℝ) * V * ‖mbar‖ ^ 2 := by
    have hae : (fun x : Vec3 ↦
          ⟪demagField (extendByZeroLp (Metric.ball (0 : Vec3) R) u) x, m x⟫_ℝ)
        =ᵐ[volume.restrict (Metric.ball (0 : Vec3) R)]
        fun x : Vec3 ↦ ⟪-((1 / 3 : ℝ) • mbar), m x⟫_ℝ :=
      (demagField_constBallLp_ae hR mbar).mono fun _ hx ↦ by dsimp only [u]; rw [hx]
    have hVm : V • mbar = ∫ x in Metric.ball (0 : Vec3) R, m x := by
      dsimp only [mbar]; rw [smul_smul, mul_inv_cancel₀ hV_pos.ne', one_smul]
    rw [integral_congr_ae hae, integral_inner hm_int, ← hVm, inner_neg_left, inner_smul_left,
      inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [starRingEnd_apply, star_trivial]; ring
  have h2 : (∫ x in Metric.ball (0 : Vec3) R,
        ⟪demagField (extendByZeroLp (Metric.ball (0 : Vec3) R) u) x, u x⟫_ℝ) =
      -(1 / 3 : ℝ) * V * ‖mbar‖ ^ 2 := by
    have hae : (fun x : Vec3 ↦
          ⟪demagField (extendByZeroLp (Metric.ball (0 : Vec3) R) u) x, u x⟫_ℝ)
        =ᵐ[volume.restrict (Metric.ball (0 : Vec3) R)]
        fun _ : Vec3 ↦ -(1 / 3 : ℝ) * ‖mbar‖ ^ 2 := by
      filter_upwards [demagField_constBallLp_ae hR mbar, coeFn_constBallLp R mbar] with _ h1 h2
      dsimp only [u]; rw [h1, h2, inner_neg_left, inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [starRingEnd_apply, star_trivial]; ring
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul]; dsimp only [V]; ring
  have hineq := magnetostaticEnergy_sub_two_mul_le (Metric.ball (0 : Vec3) R) m u
  rw [h1, h2] at hineq
  change (1 / 3 : ℝ) * V * ‖mbar‖ ^ 2 ≤ magnetostaticEnergy (Metric.ball (0 : Vec3) R) m
  linarith

end UniformBall

end PaperLib.Magnetostatics

end
