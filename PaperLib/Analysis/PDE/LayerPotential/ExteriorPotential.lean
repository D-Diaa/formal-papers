/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.LayerPotential.SingleLayer

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.EllipticPDE.HopfStrongMinimum
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Exterior Harmonicity, Decay at Infinity, and Ball Friedrichs Inequalities

Exterior $C^2$ harmonicity and $O(\|x\|^{-1})$ decay at infinity of the three-dimensional Laplace
single-layer potential `LayerPotential.singleLayerPotential3D` on $(\partial\Omega)^c$ for
bounded Lipschitz domains $\Omega \subseteq \mathbb{R}^3$, openness of the zero locus of a
nonnegative single-layer potential via the Hopf strong maximum principle, and a compactly supported
ball Friedrichs $L^2$-gradient inequality on $\mathbb{R}^3$.

## Main definitions

None.

## Main results

* `PaperLib.LayerPotential.contDiffOn_two_singleLayerPotential3D`: $C^2$ regularity and
  harmonicity $\Delta \mathcal{S}_\Omega[\psi] = 0$ on $(\partial\Omega)^c$.
* `PaperLib.LayerPotential.tendsto_singleLayerPotential3D_cobounded`: decay
  $\mathcal{S}_\Omega[\psi](x) \to 0$ as $\|x\| \to \infty$.
* `PaperLib.LayerPotential.isOpen_zero_locus_of_singleLayerPotential3D_nonneg`: openness of
  $\{x \in (\partial\Omega)^c \mid \mathcal{S}_\Omega[\psi](x) = 0\}$ when
  $\mathcal{S}_\Omega[\psi] \ge 0$ on $(\partial\Omega)^c$.
* `PaperLib.LayerPotential.integral_sq_le_grad_sq_of_tsupport_subset_ball`: Friedrichs inequality
  $\int_{\mathbb{R}^3} v^2 \le 4 R^2 \int_{\mathbb{R}^3} \|\nabla v\|^2$ for
  $v \in C_c^\infty(B(0, R))$.

## References

* H. Ammari, H. Kang, and H. Lee, *Layer Potential Techniques in Spectral Analysis*,
  Mathematical Surveys and Monographs 153, Amer. Math. Soc., 2009, Ch. 2.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Springer, 1983, Ch. 2–3, 7.
-/

public section

noncomputable section

namespace PaperLib.LayerPotential

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set TopologicalSpace
open scoped BigOperators ContDiff InnerProductSpace Topology

private lemma isFiniteMeasure_surface {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) :
    IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  refine ⟨?_⟩
  rw [TauCeti.PDE.euclideanSurfaceMeasure_univ]
  have hlt := TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
  rwa [TauCeti.PDE.euclideanSurfaceMeasure_apply Ω isClosed_frontier.measurableSet,
    inter_self] at hlt

private lemma ae_of_forall_frontier {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {P : EuclideanSpace ℝ (Fin 3) → Prop} (h : ∀ x ∈ frontier Ω, P x) :
    ∀ᵐ x ∂TauCeti.PDE.euclideanSurfaceMeasure Ω, P x := by
  rw [TauCeti.PDE.euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
  exact Eventually.of_forall h

private lemma isCompact_frontier_of_isBoundedLipschitzDomain
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) :
    IsCompact (frontier Ω) :=
  isCompact_of_isClosed_isBounded isClosed_frontier
    ((MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ).1.closure.subset frontier_subset_closure)

/-! ### 1. Exterior Harmonicity, Decay at Infinity, and Zero-Locus Openness -/

private lemma hasFDerivAt_inv_norm_fin3 {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖⁻¹)
      ((-(‖u‖ ^ 3)⁻¹) • innerSL ℝ u) u := by
  have hnu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ u) u := by
    simpa [two_smul] using ((hasFDerivAt_id u).norm_sq)
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)))
      ((-(1 / 2 : ℝ)) * (‖u‖ ^ 2) ^ (-(1 / 2 : ℝ) - 1)) (‖u‖ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl (sq_pos_of_pos hnu_pos).ne')
  have hcomp := hrpow.comp_hasFDerivAt u hsq
  rw [Function.comp_def] at hcomp
  have hfn : (fun x : EuclideanSpace ℝ (Fin 3) ↦ (‖x‖ ^ 2) ^ (-(1 / 2 : ℝ))) =
      fun x ↦ ‖x‖⁻¹ := by
    ext x
    rw [← Real.rpow_natCast ‖x‖ 2, Nat.cast_ofNat, ← Real.rpow_mul (norm_nonneg x),
      show (2 : ℝ) * (-(1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
  rw [hfn] at hcomp
  refine hcomp.congr_fderiv ?_
  have hpow : (‖u‖ ^ 2) ^ (-(1 / 2 : ℝ) - 1) = (‖u‖ ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast ‖u‖ 2, Nat.cast_ofNat, ← Real.rpow_mul (norm_nonneg u),
      show (2 : ℝ) * (-(1 / 2 : ℝ) - 1) = -3 by norm_num, Real.rpow_neg (norm_nonneg u),
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hpow, smul_smul]
  congr 1
  ring

private lemma contDiffAt_laplaceGreen3D_sub {x y : EuclideanSpace ℝ (Fin 3)} (hxy : x ≠ y) :
    ContDiffAt ℝ 2
      (fun z : EuclideanSpace ℝ (Fin 3) ↦ LayerPotential.laplaceGreen3D (z - y)) x := by
  have heq : (fun z : EuclideanSpace ℝ (Fin 3) ↦ LayerPotential.laplaceGreen3D (z - y)) =
      fun z ↦ -(4 * Real.pi * ‖z - y‖)⁻¹ := by
    ext z; exact LayerPotential.laplaceGreen3D_eq (z - y)
  rw [heq]
  have hnorm : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z - y‖) x :=
    (contDiffAt_norm ℝ (sub_ne_zero.mpr hxy)).comp x (contDiffAt_id.sub contDiffAt_const)
  exact ((contDiffAt_const.mul hnorm).inv (by
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    positivity)).neg

private lemma fderiv_laplaceGreen3D_eq {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ LayerPotential.laplaceGreen3D z) u =
      ((4 * Real.pi)⁻¹ * (‖u‖ ^ 3)⁻¹) • innerSL ℝ u := by
  have hG : (fun z : EuclideanSpace ℝ (Fin 3) ↦ LayerPotential.laplaceGreen3D z) =
      fun z ↦ -(4 * Real.pi)⁻¹ * ‖z‖⁻¹ := by
    ext z; rw [LayerPotential.laplaceGreen3D_eq, mul_inv, mul_inv, neg_mul]
  rw [hG, ((hasFDerivAt_inv_norm_fin3 hu).const_mul (-(4 * Real.pi)⁻¹)).fderiv, smul_smul]
  congr 1; ring

private lemma continuousOn_fderiv_laplaceGreen3D {r : ℝ} (hr : 0 < r) :
    ContinuousOn (fun u : EuclideanSpace ℝ (Fin 3) ↦
        fderiv ℝ (fun z ↦ LayerPotential.laplaceGreen3D z) u)
      {u | r ≤ ‖u‖} := by
  have heq : EqOn (fun u : EuclideanSpace ℝ (Fin 3) ↦
        fderiv ℝ (fun z ↦ LayerPotential.laplaceGreen3D z) u)
      (fun u : EuclideanSpace ℝ (Fin 3) ↦
        ((4 * Real.pi)⁻¹ * (‖u‖ ^ 3)⁻¹) • innerSL ℝ u) {u | r ≤ ‖u‖} := fun u hu ↦
    fderiv_laplaceGreen3D_eq (norm_pos_iff.mp (hr.trans_le hu))
  refine ContinuousOn.congr ?_ heq
  exact (continuousOn_const.mul ((continuous_norm.continuousOn.pow 3).inv₀ fun u hu ↦
    pow_ne_zero 3 (hr.trans_le hu).ne')).smul (innerSL ℝ).continuous.continuousOn

private lemma fderiv2_laplaceGreen3D_eq {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ LayerPotential.laplaceGreen3D z)) u =
      ((4 * Real.pi)⁻¹ * (‖u‖ ^ 3)⁻¹) • (innerSL ℝ).toContinuousLinearMap +
        (((-3 * (4 * Real.pi)⁻¹) * (‖u‖ ^ 5)⁻¹) •
          (innerSL ℝ u).smulRight (innerSL ℝ u)) := by
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnear : (fun v : EuclideanSpace ℝ (Fin 3) ↦
        fderiv ℝ (fun z ↦ LayerPotential.laplaceGreen3D z) v) =ᶠ[𝓝 u]
      fun v ↦ ((4 * Real.pi)⁻¹ * (‖v‖ ^ 3)⁻¹) • innerSL ℝ v := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_self hnu)] with v hv
    have hv0 : v ≠ 0 := by
      intro h0; subst h0; simp [dist_zero_left] at hv
    exact fderiv_laplaceGreen3D_eq hv0
  have hsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ u) u := by
    simpa [two_smul] using ((hasFDerivAt_id u).norm_sq)
  have hrpow3 : HasDerivAt (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ)))
      ((-(3 / 2 : ℝ)) * (‖u‖ ^ 2) ^ (-(3 / 2 : ℝ) - 1)) (‖u‖ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl (sq_pos_of_pos hnu).ne')
  have hpow3 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ (‖x‖ ^ 3)⁻¹)
      (((-3 : ℝ) * (‖u‖ ^ 5)⁻¹) • innerSL ℝ u) u := by
    have hc := hrpow3.comp_hasFDerivAt u hsq
    rw [Function.comp_def] at hc
    have hfn : (fun x : EuclideanSpace ℝ (Fin 3) ↦ (‖x‖ ^ 2) ^ (-(3 / 2 : ℝ))) =
        fun x ↦ (‖x‖ ^ 3)⁻¹ := by
      ext x
      rw [← Real.rpow_natCast ‖x‖ 2, Nat.cast_ofNat, ← Real.rpow_mul (norm_nonneg x),
        show (2 : ℝ) * (-(3 / 2 : ℝ)) = -3 by norm_num, Real.rpow_neg (norm_nonneg x),
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hfn] at hc
    refine hc.congr_fderiv ?_
    have h5 : (‖u‖ ^ 2) ^ (-(3 / 2 : ℝ) - 1) = (‖u‖ ^ 5)⁻¹ := by
      rw [← Real.rpow_natCast ‖u‖ 2, Nat.cast_ofNat, ← Real.rpow_mul (norm_nonneg u),
        show (2 : ℝ) * (-(3 / 2 : ℝ) - 1) = -5 by norm_num, Real.rpow_neg (norm_nonneg u),
        show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h5, smul_smul]; congr 1; ring
  have hc_prod : HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin 3) ↦ ((4 * Real.pi)⁻¹ * (‖v‖ ^ 3)⁻¹) • innerSL ℝ v)
      (((4 * Real.pi)⁻¹ * (‖u‖ ^ 3)⁻¹) • (innerSL ℝ).toContinuousLinearMap +
        (((-3 * (4 * Real.pi)⁻¹) * (‖u‖ ^ 5)⁻¹) •
          (innerSL ℝ u).smulRight (innerSL ℝ u))) u := by
    have hsc : HasFDerivAt
        (fun v : EuclideanSpace ℝ (Fin 3) ↦ (4 * Real.pi)⁻¹ * (‖v‖ ^ 3)⁻¹)
        (((4 * Real.pi)⁻¹ * (-3 * (‖u‖ ^ 5)⁻¹)) • innerSL ℝ u) u := by
      simpa [smul_smul] using hpow3.const_mul (4 * Real.pi)⁻¹
    have hid : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) ↦ innerSL ℝ v)
        (innerSL ℝ).toContinuousLinearMap u := (innerSL ℝ).hasFDerivAt
    refine (hsc.smul hid).congr_fderiv ?_
    ext v w
    simp [ContinuousLinearMap.smulRight_apply, mul_comm, mul_left_comm, mul_assoc]
  change fderiv ℝ (fun v ↦ fderiv ℝ (fun z ↦ LayerPotential.laplaceGreen3D z) v) u = _
  rw [hnear.fderiv_eq]
  exact hc_prod.fderiv

private lemma continuousOn_fderiv2_laplaceGreen3D {r : ℝ} (hr : 0 < r) :
    ContinuousOn (fun u : EuclideanSpace ℝ (Fin 3) ↦
        fderiv ℝ (fderiv ℝ (fun z ↦ LayerPotential.laplaceGreen3D z)) u)
      {u | r ≤ ‖u‖} := by
  let A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun u ↦
    ((4 * Real.pi)⁻¹ * (‖u‖ ^ 3)⁻¹) • (innerSL ℝ).toContinuousLinearMap +
      (((-3 * (4 * Real.pi)⁻¹) * (‖u‖ ^ 5)⁻¹) •
        (innerSL ℝ u).smulRight (innerSL ℝ u))
  have hA_cont : ContinuousOn A {u | r ≤ ‖u‖} := by
    have h1 : ContinuousOn (fun u : EuclideanSpace ℝ (Fin 3) ↦
        ((4 * Real.pi)⁻¹ * (‖u‖ ^ 3)⁻¹) •
          (innerSL ℝ : EuclideanSpace ℝ (Fin 3) →L[ℝ]
            StrongDual ℝ (EuclideanSpace ℝ (Fin 3))).toContinuousLinearMap)
        {u | r ≤ ‖u‖} :=
      (continuousOn_const.mul ((continuous_norm.continuousOn.pow 3).inv₀ fun u hu ↦
        pow_ne_zero 3 (hr.trans_le hu).ne')).smul continuousOn_const
    have h2 : ContinuousOn (fun u : EuclideanSpace ℝ (Fin 3) ↦
        ((-3 * (4 * Real.pi)⁻¹) * (‖u‖ ^ 5)⁻¹) •
          (innerSL ℝ u).smulRight (innerSL ℝ u)) {u | r ≤ ‖u‖} := by
      refine (continuousOn_const.mul ((continuous_norm.continuousOn.pow 5).inv₀ fun u hu ↦
        pow_ne_zero 5 (hr.trans_le hu).ne')).smul ?_
      exact Continuous.continuousOn
        (((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 3))
          (StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))).continuous.comp
            (innerSL ℝ).continuous).clm_apply (innerSL ℝ).continuous)
    exact h1.add h2
  have heq : EqOn (fun u : EuclideanSpace ℝ (Fin 3) ↦
        fderiv ℝ (fderiv ℝ (fun z ↦ LayerPotential.laplaceGreen3D z)) u)
      A {u | r ≤ ‖u‖} := fun u hu ↦
    fderiv2_laplaceGreen3D_eq (norm_pos_iff.mp (hr.trans_le hu))
  exact hA_cont.congr heq

/-- Exterior $C^2$ regularity and harmonicity of `LayerPotential.singleLayerPotential3D` on
$(\partial\Omega)^c$ for any bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^3$ and
$\psi \in L^2(\partial\Omega)$. -/
theorem contDiffOn_two_singleLayerPotential3D
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (ψ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) :
    ContDiffOn ℝ 2 (LayerPotential.singleLayerPotential3D Ω ψ) (frontier Ω)ᶜ ∧
      ∀ x ∈ (frontier Ω)ᶜ, Δ (LayerPotential.singleLayerPotential3D Ω ψ) x = 0 := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have : IsFiniteMeasure σ := isFiniteMeasure_surface hΩ
  have hK : IsCompact (frontier Ω) := isCompact_frontier_of_isBoundedLipschitzDomain hΩ
  have hψ_int : Integrable (fun y ↦ ‖ψ y‖) σ := ((Lp.memLp ψ).integrable one_le_two).norm
  have hstep (x₀ : EuclideanSpace ℝ (Fin 3)) (hx₀ : x₀ ∈ (frontier Ω)ᶜ) :
      ContDiffAt ℝ 2 (LayerPotential.singleLayerPotential3D Ω ψ) x₀ ∧
        Δ (LayerPotential.singleLayerPotential3D Ω ψ) x₀ = 0 := by
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp isClosed_frontier.isOpen_compl x₀ hx₀
    let r : ℝ := r₀ / 2
    have hr : 0 < r := half_pos hr₀
    have hsep : ∀ x ∈ closedBall x₀ r, ∀ y ∈ frontier Ω, r ≤ ‖x - y‖ := fun x hx y hy ↦ by
      have hxy0 : r₀ ≤ dist y x₀ := not_lt.mp fun hlt ↦ hr₀_sub hlt hy
      have hx0 : dist x x₀ ≤ r := mem_closedBall.mp hx
      have htri := dist_triangle y x x₀
      rw [dist_comm y x] at htri
      rw [← dist_eq_norm]
      linarith [show r = r₀ / 2 from rfl]
    let S_cpt : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
      closedBall x₀ r ×ˢ frontier Ω
    have hS_cpt : IsCompact S_cpt := (isCompact_closedBall x₀ r).prod hK
    have himg_maps : MapsTo (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        p.1 - p.2) S_cpt {u | r ≤ ‖u‖} := fun p hp ↦ hsep p.1 hp.1 p.2 hp.2
    have hD1_cont : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          fderiv ℝ (fun z ↦ LayerPotential.laplaceGreen3D z) (p.1 - p.2)) S_cpt :=
      (continuousOn_fderiv_laplaceGreen3D hr).comp
        (continuous_fst.sub continuous_snd).continuousOn himg_maps
    have hD2_cont : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          fderiv ℝ (fderiv ℝ (fun z ↦ LayerPotential.laplaceGreen3D z)) (p.1 - p.2)) S_cpt :=
      (continuousOn_fderiv2_laplaceGreen3D hr).comp
        (continuous_fst.sub continuous_snd).continuousOn himg_maps
    obtain ⟨C1, hC1⟩ := hS_cpt.exists_bound_of_continuousOn hD1_cont
    obtain ⟨C2, hC2⟩ := hS_cpt.exists_bound_of_continuousOn hD2_cont
    let C1' : ℝ := max C1 0
    let C2' : ℝ := max C2 0
    have hG_int (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ ball x₀ r) :
        Integrable (fun y ↦ LayerPotential.laplaceGreen3D (x - y) * ψ y) σ := by
      have hmeas_G : Measurable fun y ↦ LayerPotential.laplaceGreen3D (x - y) := by
        simp_rw [LayerPotential.laplaceGreen3D_eq]; fun_prop
      refine (hψ_int.const_mul (4 * Real.pi * r)⁻¹).mono'
        (hmeas_G.aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ))
        (ae_of_forall_frontier fun y hy ↦ ?_)
      have hsep_xy : r ≤ ‖x - y‖ := hsep x (ball_subset_closedBall hx) y hy
      rw [Real.norm_eq_abs, abs_mul, LayerPotential.laplaceGreen3D_eq, abs_neg, abs_inv,
        abs_of_nonneg (by positivity), Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hsep_xy (by positivity))
    let D1 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun x y ↦
      (ψ y) • (((4 * Real.pi)⁻¹ * (‖x - y‖ ^ 3)⁻¹) • innerSL ℝ (x - y))
    let D2 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun x y ↦
      (ψ y) • (((4 * Real.pi)⁻¹ * (‖x - y‖ ^ 3)⁻¹) • (innerSL ℝ).toContinuousLinearMap +
        (((-3 * (4 * Real.pi)⁻¹) * (‖x - y‖ ^ 5)⁻¹) •
          (innerSL ℝ (x - y)).smulRight (innerSL ℝ (x - y))))
    have hD1_eq (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ ball x₀ r)
        (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ frontier Ω) :
        D1 x y = (ψ y) • fderiv ℝ (fun z ↦ LayerPotential.laplaceGreen3D z) (x - y) := by
      have hxy : x - y ≠ 0 :=
        norm_pos_iff.mp (hr.trans_le (hsep x (ball_subset_closedBall hx) y hy))
      dsimp only [D1]; rw [fderiv_laplaceGreen3D_eq hxy]
    have hD2_eq (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ ball x₀ r)
        (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ frontier Ω) :
        D2 x y = (ψ y) • fderiv ℝ (fderiv ℝ (fun z ↦ LayerPotential.laplaceGreen3D z)) (x - y) := by
      have hxy : x - y ≠ 0 :=
        norm_pos_iff.mp (hr.trans_le (hsep x (ball_subset_closedBall hx) y hy))
      dsimp only [D2]; rw [fderiv2_laplaceGreen3D_eq hxy]
    have hD1_int (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ ball x₀ r) :
        Integrable (D1 x) σ := by
      have hmeas_d1 : Measurable (fun y ↦
          (((4 * Real.pi)⁻¹ * (‖x - y‖ ^ 3)⁻¹) • innerSL ℝ (x - y))) := by
        fun_prop
      refine (hψ_int.const_mul C1').mono'
        ((Lp.aestronglyMeasurable ψ).smul hmeas_d1.aestronglyMeasurable) ?_
      refine ae_of_forall_frontier fun y hy ↦ ?_
      rw [hD1_eq x hx y hy, norm_smul, Real.norm_eq_abs, mul_comm C1']
      exact mul_le_mul_of_nonneg_left
        ((hC1 (x, y) ⟨ball_subset_closedBall hx, hy⟩).trans (le_max_left _ _)) (abs_nonneg _)
    have hD2_int (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ ball x₀ r) :
        Integrable (D2 x) σ := by
      have hmeas_d2 : Measurable (fun y ↦
          (((4 * Real.pi)⁻¹ * (‖x - y‖ ^ 3)⁻¹) • (innerSL ℝ).toContinuousLinearMap +
            (((-3 * (4 * Real.pi)⁻¹) * (‖x - y‖ ^ 5)⁻¹) •
              (innerSL ℝ (x - y)).smulRight (innerSL ℝ (x - y))))) := by
        have h_smulR : Continuous (fun y : EuclideanSpace ℝ (Fin 3) ↦
            (innerSL ℝ (x - y)).smulRight (innerSL ℝ (x - y))) :=
          ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 3))
            (StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))).continuous.comp
            ((innerSL ℝ).continuous.comp (continuous_const.sub continuous_id))).clm_apply
            ((innerSL ℝ).continuous.comp (continuous_const.sub continuous_id))
        exact ((measurable_const.mul
          (((continuous_norm.comp
            (continuous_const.sub continuous_id)).measurable.pow_const 3).inv)).smul
            measurable_const).add
          ((measurable_const.mul
            (((continuous_norm.comp
              (continuous_const.sub continuous_id)).measurable.pow_const 5).inv)).smul
            h_smulR.measurable)
      refine (hψ_int.const_mul C2').mono'
        ((Lp.aestronglyMeasurable ψ).smul hmeas_d2.aestronglyMeasurable) ?_
      refine ae_of_forall_frontier fun y hy ↦ ?_
      rw [hD2_eq x hx y hy, norm_smul, Real.norm_eq_abs, mul_comm C2']
      exact mul_le_mul_of_nonneg_left
        ((hC2 (x, y) ⟨ball_subset_closedBall hx, hy⟩).trans (le_max_left _ _)) (abs_nonneg _)
    let F1 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      fun x ↦ ∫ y, D1 x y ∂σ
    let F2 : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      fun x ↦ ∫ y, D2 x y ∂σ
    have hF1_deriv (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ ball x₀ r) :
        HasFDerivAt (LayerPotential.singleLayerPotential3D Ω ψ) (F1 x) x := by
      have h_eq : LayerPotential.singleLayerPotential3D Ω ψ =
          fun x ↦ ∫ y, LayerPotential.laplaceGreen3D (x - y) * ψ y ∂σ :=
        funext (LayerPotential.singleLayerPotential3D_def Ω ψ)
      rw [h_eq]
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.isOpen_ball.mem_nhds hx)
        (Metric.isOpen_ball.eventually_mem hx |>.mono fun z hz ↦ (hG_int z hz).aestronglyMeasurable)
        (hG_int x hx) (hD1_int x hx).aestronglyMeasurable
        (ae_of_forall_frontier fun y hy z hz ↦ ?_)
        (hψ_int.const_mul C1') (ae_of_forall_frontier fun y hy z hz ↦ ?_)
      · rw [hD1_eq z hz y hy, norm_smul, Real.norm_eq_abs, mul_comm C1']
        exact mul_le_mul_of_nonneg_left
          ((hC1 (z, y) ⟨ball_subset_closedBall hz, hy⟩).trans (le_max_left _ _)) (abs_nonneg _)
      · have hzy : z ≠ y := by
          intro h0; subst h0
          have h00 : r ≤ ‖z - z‖ := hsep z (ball_subset_closedBall hz) z hy
          rw [sub_self, norm_zero] at h00
          linarith
        have hd_G : HasFDerivAt (fun u ↦ LayerPotential.laplaceGreen3D (u - y))
            (fderiv ℝ (fun u ↦ LayerPotential.laplaceGreen3D u) (z - y)) z := by
          have hc : ContDiffAt ℝ 2 (fun u ↦ LayerPotential.laplaceGreen3D u) (z - y) := by
            simpa using (contDiffAt_laplaceGreen3D_sub (x := z - y)
              (y := (0 : EuclideanSpace ℝ (Fin 3)))
              (sub_ne_zero.mpr hzy)).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by simp)
          have hfd := (hc.differentiableAt (by norm_num)).hasFDerivAt
          exact (hfd.comp z ((hasFDerivAt_id z).sub_const y)).congr_fderiv (by simp)
        have hmul := hd_G.mul_const (ψ y)
        refine hmul.congr_fderiv ?_
        rw [hD1_eq z hz y hy]
    have hF2_deriv (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ ball x₀ r) :
        HasFDerivAt F1 (F2 x) x := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.isOpen_ball.mem_nhds hx)
        (Metric.isOpen_ball.eventually_mem hx |>.mono fun z hz ↦
          (hD1_int z hz).aestronglyMeasurable)
        (hD1_int x hx) (hD2_int x hx).aestronglyMeasurable
        (ae_of_forall_frontier fun y hy z hz ↦ ?_)
        (hψ_int.const_mul C2') (ae_of_forall_frontier fun y hy z hz ↦ ?_)
      · rw [hD2_eq z hz y hy, norm_smul, Real.norm_eq_abs, mul_comm C2']
        exact mul_le_mul_of_nonneg_left
          ((hC2 (z, y) ⟨ball_subset_closedBall hz, hy⟩).trans (le_max_left _ _)) (abs_nonneg _)
      · have hzy : z ≠ y := by
          intro h0; subst h0
          have h00 : r ≤ ‖z - z‖ := hsep z (ball_subset_closedBall hz) z hy
          rw [sub_self, norm_zero] at h00
          linarith
        have hd_dG : HasFDerivAt
            (fun u ↦ fderiv ℝ (fun w ↦ LayerPotential.laplaceGreen3D w) (u - y))
            (fderiv ℝ (fderiv ℝ (fun w ↦ LayerPotential.laplaceGreen3D w)) (z - y)) z := by
          have hc : ContDiffAt ℝ 2 (fun w ↦ LayerPotential.laplaceGreen3D w) (z - y) := by
            simpa using (contDiffAt_laplaceGreen3D_sub (x := z - y)
              (y := (0 : EuclideanSpace ℝ (Fin 3)))
              (sub_ne_zero.mpr hzy)).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by simp)
          have hfd := ((hc.fderiv_right (by norm_num)).differentiableAt
            one_ne_zero).hasFDerivAt
          have hcomp := hfd.comp z ((hasFDerivAt_id z).sub_const y)
          refine hcomp.congr_fderiv ?_
          ext a b; simp
        have hsm := hd_dG.const_smul (ψ y)
        have hloc : (fun u ↦ D1 u y) =ᶠ[𝓝 z]
            (ψ y • fun u ↦ fderiv ℝ (fun w ↦ LayerPotential.laplaceGreen3D w) (u - y)) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
          exact hD1_eq u hu y hy
        exact (hsm.congr_of_eventuallyEq hloc).congr_fderiv (by rw [hD2_eq z hz y hy])
    have hF2_contOn : ContinuousOn F2 (ball x₀ r) := by
      intro x hx
      refine (continuousAt_of_dominated
        (Metric.isOpen_ball.eventually_mem hx |>.mono fun z hz ↦
          (hD2_int z hz).aestronglyMeasurable)
        (Metric.isOpen_ball.eventually_mem hx |>.mono fun z hz ↦
          ae_of_forall_frontier fun y hy ↦ ?_)
        (hψ_int.const_mul C2') (ae_of_forall_frontier fun y hy ↦ ?_)).continuousWithinAt
      · rw [hD2_eq z hz y hy, norm_smul, Real.norm_eq_abs, mul_comm C2']
        exact mul_le_mul_of_nonneg_left
          ((hC2 (z, y) ⟨ball_subset_closedBall hz, hy⟩).trans (le_max_left _ _)) (abs_nonneg _)
      · have hxy : x - y ≠ 0 :=
          norm_pos_iff.mp (hr.trans_le (hsep x (ball_subset_closedBall hx) y hy))
        have h_smulR : Continuous (fun z : EuclideanSpace ℝ (Fin 3) ↦
            (innerSL ℝ (z - y)).smulRight (innerSL ℝ (z - y))) :=
          ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 3))
            (StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))).continuous.comp
            ((innerSL ℝ).continuous.comp (continuous_id.sub continuous_const))).clm_apply
            ((innerSL ℝ).continuous.comp (continuous_id.sub continuous_const))
        refine ContinuousAt.const_smul ?_ (ψ y)
        refine ContinuousAt.add ?_ ?_
        · exact (continuousAt_const.mul
            (((continuous_norm.continuousAt.comp
              (continuousAt_id.sub continuousAt_const)).pow 3).inv₀
                (pow_ne_zero 3 (norm_ne_zero_iff.mpr hxy)))).smul continuousAt_const
        · exact (continuousAt_const.mul
            (((continuous_norm.continuousAt.comp
              (continuousAt_id.sub continuousAt_const)).pow 5).inv₀
                (pow_ne_zero 5 (norm_ne_zero_iff.mpr hxy)))).smul h_smulR.continuousAt
    have hcd1 : ContDiffAt ℝ 1 F1 x₀ := by
      refine (contDiffAt_succ_iff_hasFDerivAt (n := 0)).mpr ?_
      refine ⟨F2, ⟨ball x₀ r, Metric.isOpen_ball.mem_nhds (mem_ball_self hr), hF2_deriv⟩, ?_⟩
      exact contDiffAt_zero.mpr
        ⟨ball x₀ r, Metric.isOpen_ball.mem_nhds (mem_ball_self hr), hF2_contOn⟩
    have hcd2 : ContDiffAt ℝ 2 (LayerPotential.singleLayerPotential3D Ω ψ) x₀ := by
      refine (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr ?_
      exact ⟨F1, ⟨ball x₀ r, Metric.isOpen_ball.mem_nhds (mem_ball_self hr), hF1_deriv⟩, hcd1⟩
    refine ⟨hcd2, ?_⟩
    rw [TauCeti.laplacian_eq_traceL, TauCeti.traceL_apply]
    have hF1_eq : fderiv ℝ (LayerPotential.singleLayerPotential3D Ω ψ) =ᶠ[𝓝 x₀] F1 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_self hr)] with x hx
      exact (hF1_deriv x hx).fderiv
    have hF2_eq : fderiv ℝ (fderiv ℝ (LayerPotential.singleLayerPotential3D Ω ψ)) x₀ = F2 x₀ := by
      rw [hF1_eq.fderiv_eq, (hF2_deriv x₀ (mem_ball_self hr)).fderiv]
    rw [hF2_eq]
    let e := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 3))
    have hsum : (∑ i, F2 x₀ (e i) (e i)) =
        ∫ y, ∑ i, D2 x₀ y (e i) (e i) ∂σ := by
      have hint_i (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :
          Integrable (fun y ↦ D2 x₀ y (e i) (e i)) σ :=
        ((hD2_int x₀ (mem_ball_self hr)).apply_continuousLinearMap (e i)).apply_continuousLinearMap
          (e i)
      have hFi (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :
          F2 x₀ (e i) (e i) = ∫ y, D2 x₀ y (e i) (e i) ∂σ := by
        dsimp only [F2]
        rw [ContinuousLinearMap.integral_apply (hD2_int x₀ (mem_ball_self hr)) (e i),
          ContinuousLinearMap.integral_apply
            ((hD2_int x₀ (mem_ball_self hr)).apply_continuousLinearMap (e i)) (e i)]
      simp_rw [hFi]
      rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    rw [hsum]
    refine integral_eq_zero_of_ae ?_
    refine ae_of_forall_frontier fun y hy ↦ ?_
    have hx₀y : x₀ ≠ y := fun h0 ↦ hx₀ (h0 ▸ hy)
    have hharm := LayerPotential.harmonicAt_laplaceGreen3D_sub hx₀y
    have hlap : Δ (fun z ↦ LayerPotential.laplaceGreen3D (z - y)) x₀ = 0 :=
      hharm.2.eq_of_nhds
    rw [TauCeti.laplacian_eq_traceL, TauCeti.traceL_apply] at hlap
    have hfd1_near : fderiv ℝ (fun z ↦ LayerPotential.laplaceGreen3D (z - y)) =ᶠ[𝓝 x₀]
        fun z ↦ fderiv ℝ (fun w ↦ LayerPotential.laplaceGreen3D w) (z - y) := by
      filter_upwards [isOpen_ne.mem_nhds hx₀y] with z hz
      have hc : ContDiffAt ℝ 2 (fun w ↦ LayerPotential.laplaceGreen3D w) (z - y) := by
        simpa using (contDiffAt_laplaceGreen3D_sub (x := z - y) (y := 0)
          (sub_ne_zero.mpr hz)).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by simp)
      have hfd := (hc.differentiableAt (by norm_num)).hasFDerivAt
      have hcomp := hfd.comp z ((hasFDerivAt_id z).sub_const y)
      exact hcomp.fderiv.trans (by simp)
    have hfd2_sub : fderiv ℝ (fderiv ℝ (fun z ↦ LayerPotential.laplaceGreen3D (z - y))) x₀ =
        fderiv ℝ (fderiv ℝ (fun z ↦ LayerPotential.laplaceGreen3D z)) (x₀ - y) := by
      rw [hfd1_near.fderiv_eq]
      have hc : ContDiffAt ℝ 2 (fun w ↦ LayerPotential.laplaceGreen3D w) (x₀ - y) := by
        simpa using (contDiffAt_laplaceGreen3D_sub (x := x₀ - y) (y := 0)
          (sub_ne_zero.mpr hx₀y)).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by simp)
      have hfd := ((hc.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      have hcomp := hfd.comp x₀ ((hasFDerivAt_id x₀).sub_const y)
      exact hcomp.fderiv.trans (by simp)
    rw [hfd2_sub] at hlap
    have hD2_pt : ∑ i, D2 x₀ y (e i) (e i) =
        ψ y * ∑ i, fderiv ℝ (fderiv ℝ (fun z ↦ LayerPotential.laplaceGreen3D z))
          (x₀ - y) (e i) (e i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hD2_eq x₀ (mem_ball_self hr) y hy]
      simp [smul_eq_mul]
    change ∑ i, D2 x₀ y (e i) (e i) = 0
    rw [hD2_pt, hlap, mul_zero]
  refine ⟨fun x hx ↦ (hstep x hx).1.contDiffWithinAt, fun x hx ↦ (hstep x hx).2⟩

/-- Decay at infinity $\mathcal{S}_\Omega[\psi](x) \to 0$ as $\|x\| \to \infty$ for any bounded
Lipschitz domain $\Omega \subseteq \mathbb{R}^3$ and $\psi \in L^2(\partial\Omega)$. -/
theorem tendsto_singleLayerPotential3D_cobounded
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (ψ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) :
    Tendsto (LayerPotential.singleLayerPotential3D Ω ψ)
      (Bornology.cobounded (EuclideanSpace ℝ (Fin 3))) (𝓝 0) := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have : IsFiniteMeasure σ := isFiniteMeasure_surface hΩ
  have hK : IsCompact (frontier Ω) := isCompact_frontier_of_isBoundedLipschitzDomain hΩ
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))
  let R₀ : ℝ := max R 0
  have hK_sub : frontier Ω ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₀ :=
    hR.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hψ_int : Integrable (fun y ↦ |ψ y|) σ := ((Lp.memLp ψ).integrable one_le_two).abs
  let M : ℝ := ∫ y, |ψ y| ∂σ
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ abs_nonneg _
  rw [Metric.tendsto_nhds, Metric.cobounded_eq_cocompact]
  intro ε hε
  let R₁ : ℝ := R₀ + M / (4 * Real.pi * (ε / 2)) + 1
  have hR₁_pos : 0 < R₁ - R₀ := by dsimp [R₁]; ring_nf; positivity
  refine Filter.mem_cocompact.mpr ⟨closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₁,
    isCompact_closedBall _ _, fun x hx ↦ ?_⟩
  have hx_norm : R₁ < ‖x‖ := by
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
    exact hx
  change dist (LayerPotential.singleLayerPotential3D Ω ψ x) 0 < ε
  rw [Real.dist_eq, sub_zero, LayerPotential.singleLayerPotential3D_def]
  have hpt : ∀ y ∈ frontier Ω,
      ‖LayerPotential.laplaceGreen3D (x - y) * ψ y‖ ≤
        (4 * Real.pi * (R₁ - R₀))⁻¹ * |ψ y| := fun y hy ↦ by
    have hy_norm : ‖y‖ ≤ R₀ := by simpa [mem_closedBall, dist_zero_right] using hK_sub hy
    have hxy : R₁ - R₀ ≤ ‖x - y‖ := by
      have htri := norm_sub_norm_le x y
      linarith
    rw [Real.norm_eq_abs, abs_mul, LayerPotential.laplaceGreen3D_eq, abs_neg, abs_inv,
      abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hxy (by positivity))
  have hint : Integrable (fun y ↦ LayerPotential.laplaceGreen3D (x - y) * ψ y) σ := by
    have hm : Measurable fun y ↦ LayerPotential.laplaceGreen3D (x - y) := by
      simp_rw [LayerPotential.laplaceGreen3D_eq]; fun_prop
    exact (hψ_int.const_mul (4 * Real.pi * (R₁ - R₀))⁻¹).mono'
      (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ))
      (ae_of_forall_frontier hpt)
  have hle : |∫ y, LayerPotential.laplaceGreen3D (x - y) * ψ y ∂σ| ≤
      (4 * Real.pi * (R₁ - R₀))⁻¹ * M := by
    calc |∫ y, LayerPotential.laplaceGreen3D (x - y) * ψ y ∂σ|
        ≤ ∫ y, ‖LayerPotential.laplaceGreen3D (x - y) * ψ y‖ ∂σ := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ y, (4 * Real.pi * (R₁ - R₀))⁻¹ * |ψ y| ∂σ :=
            integral_mono_ae hint.norm (hψ_int.const_mul _) (ae_of_forall_frontier hpt)
      _ = (4 * Real.pi * (R₁ - R₀))⁻¹ * M := integral_const_mul _ _
  refine hle.trans_lt ?_
  have hden : M / (4 * Real.pi * (ε / 2)) < R₁ - R₀ := by dsimp [R₁]; linarith
  have hdiv : M / (4 * Real.pi * (R₁ - R₀)) < ε / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : M < (4 * Real.pi * (ε / 2)) * (R₁ - R₀) := by
      rwa [div_lt_iff₀' (by positivity)] at hden
    linarith
  calc (4 * Real.pi * (R₁ - R₀))⁻¹ * M
      = M / (4 * Real.pi * (R₁ - R₀)) := by ring
    _ < ε / 2 := hdiv
    _ < ε := half_lt_self hε

/-- If `LayerPotential.singleLayerPotential3D Ω ψ` is nonnegative on $(\partial\Omega)^c$, then
its zero locus $\{x \in (\partial\Omega)^c \mid \mathcal{S}_\Omega[\psi](x) = 0\}$ is open. -/
theorem isOpen_zero_locus_of_singleLayerPotential3D_nonneg
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (ψ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω))
    (hU_nn : ∀ x ∈ (frontier Ω)ᶜ, 0 ≤ LayerPotential.singleLayerPotential3D Ω ψ x) :
    IsOpen {x ∈ (frontier Ω)ᶜ | LayerPotential.singleLayerPotential3D Ω ψ x = 0} := by
  have ⟨hU_cd, hU_harm⟩ := contDiffOn_two_singleLayerPotential3D hΩ ψ
  rw [Metric.isOpen_iff]
  rintro x₀ ⟨hx₀_compl, hx₀_zero⟩
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp isClosed_frontier.isOpen_compl x₀ hx₀_compl
  refine ⟨r, hr, fun y hy ↦ ⟨hr_sub hy, ?_⟩⟩
  let B : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨ball x₀ r, Metric.isOpen_ball⟩
  by_contra hy_ne
  have hy_pos : 0 < LayerPotential.singleLayerPotential3D Ω ψ y :=
    lt_of_le_of_ne (hU_nn y (hr_sub hy)) (Ne.symm hy_ne)
  have hpos_all := EllipticPDE.contDiffOn_two_pos_of_neg_laplacian_add_nonneg_mul_nonneg
    (n := 3) (by positivity) (Ω := B) (convex_ball x₀ r).isPreconnected
    (hU_cd.mono hr_sub) (fun z hz ↦ hU_nn z (hr_sub hz)) (M := 0) le_rfl
    (fun z hz ↦ by simp [hU_harm z (hr_sub hz)]) (y₀ := y) hy hy_pos
  exact (hpos_all x₀ (mem_ball_self hr)).ne' hx₀_zero

/-! ### 2. Friedrichs Inequality on Balls in `ℝ³` -/

private lemma sq_intervalIntegral_le_mul {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : Continuous f) :
    (∫ s in a..b, f s) ^ 2 ≤ (b - a) * ∫ s in a..b, (f s) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hi1 : IntervalIntegrable f volume a b := hf.intervalIntegrable a b
    have hi2 : IntervalIntegrable (fun s ↦ (f s) ^ 2) volume a b :=
      (hf.pow 2).intervalIntegrable a b
    let c : ℝ := (∫ s in a..b, f s) / (b - a)
    have hnn : 0 ≤ ∫ s in a..b, (c - f s) ^ 2 := by
      refine intervalIntegral.integral_nonneg hab fun s _ ↦ sq_nonneg _
    have hexp : ∫ s in a..b, (c - f s) ^ 2 =
        c ^ 2 * (b - a) - 2 * c * (∫ s in a..b, f s) + ∫ s in a..b, (f s) ^ 2 := by
      have hrew : (fun s ↦ (c - f s) ^ 2) =
          fun s ↦ (c ^ 2 - 2 * c * f s) + (f s) ^ 2 := by
        ext s; ring
      have h1 : IntervalIntegrable (fun s ↦ c ^ 2 - 2 * c * f s) volume a b :=
        (continuous_const.sub (continuous_const.mul hf)).intervalIntegrable a b
      have hadd := intervalIntegral.integral_add h1 hi2
      have hsub := intervalIntegral.integral_sub (f := fun _ ↦ c ^ 2) (g := fun s ↦ 2 * c * f s)
        (continuous_const.intervalIntegrable a b) (hi1.const_mul (2 * c))
      rw [hrew, hadd, hsub, intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_const_mul]
      ring
    rw [hexp] at hnn
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hcomb : c ^ 2 * (b - a) - 2 * c * (∫ s in a..b, f s) =
        -((∫ s in a..b, f s) ^ 2 / (b - a)) := by
      dsimp [c]; field_simp [hba.ne']; ring
    rw [hcomb] at hnn
    have hle : (∫ s in a..b, f s) ^ 2 / (b - a) ≤ ∫ s in a..b, (f s) ^ 2 := by linarith
    exact (div_le_iff₀' hba).mp hle

/-- Friedrichs inequality on a ball in $\mathbb{R}^3$: if $v \in C^\infty(\mathbb{R}^3)$ is
supported in $B(0, R)$ ($R > 0$), then $\int_{\mathbb{R}^3} v^2 \le 4 R^2 \int_{\mathbb{R}^3}
\|\nabla v\|^2$. -/
theorem integral_sq_le_grad_sq_of_tsupport_subset_ball
    {v : EuclideanSpace ℝ (Fin 3) → ℝ} (hv_cd : ContDiff ℝ ∞ v)
    (hv_supp : HasCompactSupport v) {R : ℝ} (hR : 0 < R)
    (hsub : tsupport v ⊆ ball (0 : EuclideanSpace ℝ (Fin 3)) R) :
    ∫ x : EuclideanSpace ℝ (Fin 3), (v x) ^ 2 ≤
      (4 * R ^ 2) * ∫ x : EuclideanSpace ℝ (Fin 3), ‖gradient v x‖ ^ 2 := by
  let e := EuclideanSpace.consEquivL ℝ 2
  have he_mp : MeasurePreserving e volume volume := EuclideanSpace.measurePreserving_consEquivL 2
  have he10 : e (1, 0) = EuclideanSpace.single 0 (1 : ℝ) := by
    ext i; fin_cases i <;> simp [e, EuclideanSpace.consEquivL_apply]; rfl
  have hv_sq_int : Integrable (fun x ↦ (v x) ^ 2) :=
    (hv_cd.continuous.pow 2).integrable_of_hasCompactSupport
      (hv_supp.comp_left (zero_pow two_ne_zero))
  have hgrad_cd : ContDiff ℝ ∞ (gradient v) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.contDiff.comp
      (hv_cd.fderiv_right (by simp))
  have hgrad_supp : HasCompactSupport (gradient v) := by
    have hfd_supp : HasCompactSupport (fderiv ℝ v) := hv_supp.fderiv ℝ
    exact hfd_supp.comp_left (map_zero _)
  have hgrad_sq_int : Integrable (fun x ↦ ‖gradient v x‖ ^ 2) :=
    (hgrad_cd.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hgrad_supp.norm.comp_left (zero_pow two_ne_zero))
  have hcomp_v : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (v (e p)) ^ 2) :=
    (he_mp.integrable_comp_emb e.toHomeomorph.measurableEmbedding).mpr hv_sq_int
  have hcomp_g : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ‖gradient v (e p)‖ ^ 2) :=
    (he_mp.integrable_comp_emb e.toHomeomorph.measurableEmbedding).mpr hgrad_sq_int
  have hv_zero_outside : ∀ (t : ℝ) (y' : EuclideanSpace ℝ (Fin 2)),
      R ≤ |t| → v (e (t, y')) = 0 := by
    intro t y' ht
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hball := hsub hmem
    rw [mem_ball, dist_zero_right] at hball
    have hcoord : |t| ≤ ‖e (t, y')‖ := by
      have h0 : (e (t, y')) 0 = t := by simp [e, EuclideanSpace.consEquivL_apply]
      nth_rw 1 [← h0]
      rw [← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (e (t, y')) 0
    linarith
  have hslice (y' : EuclideanSpace ℝ (Fin 2)) :
      ∫ t : ℝ, (v (e (t, y'))) ^ 2 ≤ (4 * R ^ 2) * ∫ t : ℝ, ‖gradient v (e (t, y'))‖ ^ 2 := by
    let g : ℝ → ℝ := fun t ↦ v (e (t, y'))
    let g' : ℝ → ℝ := fun t ↦ fderiv ℝ v (e (t, y')) (EuclideanSpace.single 0 (1 : ℝ))
    have hg_cd : ContDiff ℝ 1 g :=
      (hv_cd.of_le (by simp)).comp (e.contDiff.comp (contDiff_id.prodMk contDiff_const))
    have hg_deriv (t : ℝ) : HasDerivAt g (g' t) t := by
      have hfd_v := (hv_cd.differentiable (by simp)).differentiableAt.hasFDerivAt
        (x := e (t, y'))
      have hfd_e : HasFDerivAt (fun s : ℝ ↦ e (s, y')) (e.toContinuousLinearMap.comp
          (ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin 2)))) t := by
        exact e.hasFDerivAt.comp t ((hasFDerivAt_id t).prodMk (hasFDerivAt_const y' t))
      have hc := (hfd_v.comp t hfd_e).hasDerivAt
      refine hc.congr_deriv ?_
      simp [g', he10]
    have hg'_cont : Continuous g' :=
      ((hv_cd.continuous_fderiv (by simp)).comp
        (e.continuous.comp (continuous_id.prodMk continuous_const))).clm_apply continuous_const
    have hg'_le (t : ℝ) : (g' t) ^ 2 ≤ ‖gradient v (e (t, y'))‖ ^ 2 := by
      have h1 : |g' t| ≤ ‖gradient v (e (t, y'))‖ := by
        have hin : ⟪gradient v (e (t, y')), EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ = g' t := by
          simp [gradient, g']
        rw [← hin]
        calc |⟪gradient v (e (t, y')), EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ|
            ≤ ‖gradient v (e (t, y'))‖ * ‖EuclideanSpace.single 0 (1 : ℝ)‖ :=
                abs_real_inner_le_norm _ _
          _ = ‖gradient v (e (t, y'))‖ := by simp
      exact sq_le_sq.mpr (by simpa [Real.norm_eq_abs] using h1)
    have hpt (t : ℝ) (ht : t ∈ Set.Icc (-R) R) :
        (g t) ^ 2 ≤ (2 * R) * ∫ s in (-R)..R, ‖gradient v (e (s, y'))‖ ^ 2 := by
      have hftc : ∫ s in (-R)..t, g' s = g t - g (-R) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg_deriv s)
          (hg'_cont.intervalIntegrable (-R) t)
      have hgmR : g (-R) = 0 := hv_zero_outside (-R) y' (by simp [abs_neg, abs_of_pos hR])
      rw [hgmR, sub_zero] at hftc
      have hcs := sq_intervalIntegral_le_mul ht.1 hg'_cont
      rw [hftc] at hcs
      have hsub_int : ∫ s in (-R)..t, (g' s) ^ 2 ≤ ∫ s in (-R)..R, (g' s) ^ 2 := by
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le (by linarith),
          ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
        refine integral_mono
          ((hg'_cont.pow 2).integrableOn_Ioc.integrable_indicator measurableSet_Ioc)
          ((hg'_cont.pow 2).integrableOn_Ioc.integrable_indicator measurableSet_Ioc)
          (indicator_le_indicator_of_subset (Ioc_subset_Ioc_right ht.2) fun _ ↦ sq_nonneg _)
      have hle_grad : ∫ s in (-R)..R, (g' s) ^ 2 ≤
          ∫ s in (-R)..R, ‖gradient v (e (s, y'))‖ ^ 2 := by
        refine intervalIntegral.integral_mono_on (by linarith)
          ((hg'_cont.pow 2).intervalIntegrable (-R) R)
          (((hgrad_cd.continuous.norm.pow 2).comp (e.continuous.comp
            (continuous_id.prodMk continuous_const))).intervalIntegrable (-R) R)
          fun s _ ↦ hg'_le s
      have hlen : t - (-R) ≤ 2 * R := by linarith [ht.2]
      have hnn : 0 ≤ ∫ s in (-R)..t, (g' s) ^ 2 :=
        intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _
      calc (g t) ^ 2
          ≤ (t - (-R)) * ∫ s in (-R)..t, (g' s) ^ 2 := hcs
        _ ≤ (2 * R) * ∫ s in (-R)..t, (g' s) ^ 2 := mul_le_mul_of_nonneg_right hlen hnn
        _ ≤ (2 * R) * ∫ s in (-R)..R, ‖gradient v (e (s, y'))‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (hsub_int.trans hle_grad) (by positivity)
    have hgrad_slice_int : Integrable (fun t : ℝ ↦ ‖gradient v (e (t, y'))‖ ^ 2) := by
      refine ((hgrad_cd.continuous.norm.pow 2).comp (e.continuous.comp
        (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
        fun t ht ↦ ?_
      have hne : gradient v (e (t, y')) ≠ 0 := by
        intro h0; simp [h0] at ht
      have hmem_v : e (t, y') ∈ tsupport v := by
        by_contra hnot
        have hfd0 : fderiv ℝ v (e (t, y')) = 0 :=
          image_eq_zero_of_notMem_tsupport fun hmem ↦ hnot (tsupport_fderiv_subset ℝ hmem)
        exact hne (by simp [gradient, hfd0])
      have hb := hsub hmem_v
      rw [mem_ball, dist_zero_right] at hb
      have hc : |t| ≤ ‖e (t, y')‖ := by
        have h0 : (e (t, y')) 0 = t := by simp [e, EuclideanSpace.consEquivL_apply]
        nth_rw 1 [← h0]
        rw [← Real.norm_eq_abs]
        exact PiLp.norm_apply_le (e (t, y')) 0
      exact abs_le.mp (hc.trans hb.le)
    have hv_slice_int : Integrable (fun t : ℝ ↦ (g t) ^ 2) := by
      refine ((hg_cd.continuous.pow 2)).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
        fun t ht ↦ ?_
      by_contra hnot
      have hgt : R < |t| := not_le.mp (mt abs_le.mp hnot)
      exact absurd (hv_zero_outside t y' hgt.le) (by simpa [g] using ht)
    have hconst_int :
        ∫ t in Set.Icc (-R) R, ((2 * R) * ∫ s in (-R)..R, ‖gradient v (e (s, y'))‖ ^ 2) =
          (4 * R ^ 2) * ∫ s in (-R)..R, ‖gradient v (e (s, y'))‖ ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
      ring
    have hsplit : ∫ t : ℝ, (g t) ^ 2 = ∫ t in Set.Icc (-R) R, (g t) ^ 2 := by
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      by_cases ht : t ∈ Set.Icc (-R) R
      · simp [ht]
      · have hgt : R < |t| := not_le.mp (mt abs_le.mp ht)
        simp [ht, g, hv_zero_outside t y' hgt.le]
    have hgrad_icc :
        ∫ s in (-R)..R, ‖gradient v (e (s, y'))‖ ^ 2 ≤ ∫ t : ℝ, ‖gradient v (e (t, y'))‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_le_integral hgrad_slice_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
    calc ∫ t : ℝ, (v (e (t, y'))) ^ 2
        = ∫ t in Set.Icc (-R) R, (g t) ^ 2 := hsplit
      _ ≤ ∫ t in Set.Icc (-R) R, ((2 * R) * ∫ s in (-R)..R, ‖gradient v (e (s, y'))‖ ^ 2) := by
          refine setIntegral_mono_on (hv_slice_int.integrableOn)
            (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
            fun t ht ↦ hpt t ht
      _ = (4 * R ^ 2) * ∫ s in (-R)..R, ‖gradient v (e (s, y'))‖ ^ 2 := hconst_int
      _ ≤ (4 * R ^ 2) * ∫ t : ℝ, ‖gradient v (e (t, y'))‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hgrad_icc (by positivity)
  have hL : (∫ x : EuclideanSpace ℝ (Fin 3), (v x) ^ 2) =
      ∫ y' : EuclideanSpace ℝ (Fin 2), ∫ t : ℝ, (v (e (t, y'))) ^ 2 := by
    rw [← (he_mp.integral_comp e.toHomeomorph.measurableEmbedding fun x ↦ (v x) ^ 2)]
    exact integral_prod_symm (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (v (e p)) ^ 2) hcomp_v
  have hR_int : (∫ x : EuclideanSpace ℝ (Fin 3), ‖gradient v x‖ ^ 2) =
      ∫ y' : EuclideanSpace ℝ (Fin 2), ∫ t : ℝ, ‖gradient v (e (t, y'))‖ ^ 2 := by
    rw [← (he_mp.integral_comp e.toHomeomorph.measurableEmbedding fun x ↦ ‖gradient v x‖ ^ 2)]
    exact integral_prod_symm (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ‖gradient v (e p)‖ ^ 2)
      hcomp_g
  rw [hL, hR_int, ← integral_const_mul]
  exact integral_mono hcomp_v.integral_prod_right
    (hcomp_g.integral_prod_right.const_mul _) hslice

end PaperLib.LayerPotential

end
