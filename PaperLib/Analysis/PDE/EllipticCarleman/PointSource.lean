/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.EllipticCarleman.PointSource.Core

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Global Point-Source Elliptic Carleman Estimates and Witnesses

This module proves the global real-valued and complex-valued elliptic point-source Carleman
estimates on bounded `C^{1,1}` domains `Ω ⊂ ℝ^d` (`d ≥ 1`, `x₀ ∉ closure Ω`, `β > 1`) together with
weighted `L²` integrability, radial bubble non-vacuity witnesses, and boundary-condition sharpness
counterexamples on the unit ball, building on
`PaperLib.Analysis.PDE.EllipticCarleman.PointSource.Core`.

## Main results

* `PaperLib.EllipticCarleman.integrableOn_pointSourceCarlemanWeight_norm_sq`,
  `PaperLib.EllipticCarleman.integrableOn_pointSourceCarlemanWeight_gradient_sq`,
  `PaperLib.EllipticCarleman.integrableOn_pointSourceCarlemanWeight_laplacian_sq`,
  `PaperLib.EllipticCarleman.integrableOn_pointSourceCarlemanWeight_complexGradNormSq`,
  `PaperLib.EllipticCarleman.integrableOn_pointSourceCarlemanWeight_complexLaplacian_sq`:
  weighted `L²` integrability of values, gradients, and Laplacians on bounded `C^{1,1}` domains.
* `PaperLib.EllipticCarleman.point_source_carleman_estimate_real`,
  `PaperLib.EllipticCarleman.point_source_carleman_estimate_complex`: global elliptic point-source
  Carleman estimates for real and complex `C²(closure Ω)` functions with homogeneous Cauchy data.
* `PaperLib.EllipticCarleman.contDiffOn_radial_bubble_unitBall`,
  `PaperLib.EllipticCarleman.radial_bubble_vanishes_on_frontier_unitBall`,
  `PaperLib.EllipticCarleman.radial_bubble_weighted_integral_pos`: radial bubble regularity,
  vanishing Cauchy data, and weighted `L²` positivity on the unit ball.
* `PaperLib.EllipticCarleman.not_carleman_ineq_const_one_unitBall`,
  `PaperLib.EllipticCarleman.not_carleman_ineq_coord_unitBall`: boundary-condition sharpness
  counterexamples.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Springer, 2003,
  `doi:10.1007/978-3-642-61497-2`.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 2007
  (orig. 1985), `doi:10.1007/978-3-540-49938-1`.
* J. Le Rousseau and G. Lebeau, *On Carleman estimates for elliptic and parabolic operators.
  Applications to unique continuation and control of parabolic equations*, ESAIM Control Optim.
  Calc. Var. **18** (2012), no. 3, 712–747, `doi:10.1051/cocv/2011168`.
* G. Lebeau and L. Robbiano, *Contrôle exact de l'équation de la chaleur*, Comm. Partial
  Differential Equations **20** (1995), no. 1–2, 335–356, `doi:10.1080/03605309508821097`.
* H. Koch and D. Tataru, *Carleman estimates and unique continuation for second-order elliptic
  equations with nonsmooth coefficients*, Comm. Pure Appl. Math. **54** (2001), no. 3, 339–360,
  `doi:10.1002/1097-0312(200103)54:3<339::aid-cpa3>3.0.co;2-d`.
-/

public section

noncomputable section

namespace PaperLib.EllipticCarleman

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti.PDE
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

/-! ### Section 4: Global elliptic point-source Carleman estimate -/

section CarlemanEstimate

variable {d : ℕ}

private lemma continuousOn_pointSourceCarlemanWeight {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure Ω) (lam β : ℝ) :
    ContinuousOn (pointSourceCarlemanWeight x₀ lam β) (closure Ω) := by
  rw [pointSourceCarlemanWeight_def]
  refine Real.continuous_exp.comp_continuousOn (continuousOn_const.mul ?_)
  exact ((continuous_id.sub continuous_const).norm.continuousOn).rpow_const fun x hx ↦
    Or.inl (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦
      hx₀ (by rw [← show x = x₀ from h]; exact hx)))

/-- Integrability of `pointSourceCarlemanWeight x₀ lam β x * ‖v x‖ ^ 2` on a `C^{1,1}` domain `Ω`
with `x₀ ∉ closure Ω` and `v ∈ C^2(closure Ω; F)`. -/
theorem integrableOn_pointSourceCarlemanWeight_norm_sq {hd : 0 < d}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsC11Domain hd Ω)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure Ω) (lam β : ℝ)
    {v : EuclideanSpace ℝ (Fin d) → F} (hv : ContDiffOn ℝ 2 v (closure Ω)) :
    IntegrableOn (fun x ↦ pointSourceCarlemanWeight x₀ lam β x * ‖v x‖ ^ 2) Ω volume :=
  (((continuousOn_pointSourceCarlemanWeight hx₀ lam β).mul
    (hv.continuousOn.norm.pow 2)).integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure

/-- Integrability of `pointSourceCarlemanWeight x₀ lam β x * ‖gradient v x‖ ^ 2` on `Ω` for
`v ∈ C^2(closure Ω)`. -/
theorem integrableOn_pointSourceCarlemanWeight_gradient_sq {hd : 0 < d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsC11Domain hd Ω)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure Ω) (lam β : ℝ)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : ContDiffOn ℝ 2 v (closure Ω)) :
    IntegrableOn (fun x ↦ pointSourceCarlemanWeight x₀ lam β x * ‖gradient v x‖ ^ 2) Ω volume := by
  have hcont : ContinuousOn (fun x ↦
      pointSourceCarlemanWeight x₀ lam β x * ‖fderivWithin ℝ v (closure Ω) x‖ ^ 2) (closure Ω) :=
    (continuousOn_pointSourceCarlemanWeight hx₀ lam β).mul
      (((hv.fderivWithin (IsC11Domain.uniqueDiffOn_closure hΩ) (m := 1)
        (by norm_num)).continuousOn).norm.pow 2)
  refine ((hcont.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure).congr_fun
    (fun x hx ↦ ?_) hΩ.isOpen.measurableSet
  dsimp only
  rw [TauCeti.norm_gradient_eq_norm_fderiv,
    fderivWithin_of_mem_nhds (Filter.mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure)]

/-- Integrability of `pointSourceCarlemanWeight x₀ lam β x * ‖Δ v x‖ ^ 2` on `Ω` for
`v ∈ C^2(closure Ω)`. -/
theorem integrableOn_pointSourceCarlemanWeight_laplacian_sq {hd : 0 < d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsC11Domain hd Ω)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure Ω) (lam β : ℝ)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : ContDiffOn ℝ 2 v (closure Ω)) :
    IntegrableOn (fun x ↦ pointSourceCarlemanWeight x₀ lam β x * ‖Δ v x‖ ^ 2) Ω volume := by
  have hUD := IsC11Domain.uniqueDiffOn_closure hΩ
  let v₂ := fderivWithin ℝ (fderivWithin ℝ v (closure Ω)) (closure Ω)
  have hv₂_cont : ContinuousOn v₂ (closure Ω) :=
    ((hv.fderivWithin hUD (m := 1) (by norm_num)).fderivWithin hUD (m := 0) le_rfl).continuousOn
  have hcont : ContinuousOn
      (fun x ↦ pointSourceCarlemanWeight x₀ lam β x * ‖TauCeti.traceL (v₂ x)‖ ^ 2) (closure Ω) :=
    (continuousOn_pointSourceCarlemanWeight hx₀ lam β).mul
      ((TauCeti.traceL.continuous.comp_continuousOn hv₂_cont).norm.pow 2)
  refine ((hcont.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure).congr_fun
    (fun x hx ↦ ?_) hΩ.isOpen.measurableSet
  dsimp only [v₂]
  have hev1 : fderivWithin ℝ v (closure Ω) =ᶠ[𝓝 x] fderiv ℝ v :=
    eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦
      fderivWithin_of_mem_nhds (Filter.mem_of_superset (hΩ.isOpen.mem_nhds hy) subset_closure)
  have heq2 : fderivWithin ℝ (fderivWithin ℝ v (closure Ω)) (closure Ω) x =
      fderiv ℝ (fderiv ℝ v) x := by
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure),
      hev1.fderiv_eq]
  rw [heq2, ← TauCeti.laplacian_eq_traceL]

/-- Integrability of `pointSourceCarlemanWeight x₀ lam β x * complexGradNormSq v x` on `Ω` for
`v ∈ C^2(closure Ω; ℂ)`. -/
theorem integrableOn_pointSourceCarlemanWeight_complexGradNormSq {hd : 0 < d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsC11Domain hd Ω)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure Ω) (lam β : ℝ)
    {v : EuclideanSpace ℝ (Fin d) → ℂ} (hv : ContDiffOn ℝ 2 v (closure Ω)) :
    IntegrableOn (fun x ↦ pointSourceCarlemanWeight x₀ lam β x * complexGradNormSq v x)
      Ω volume := by
  have hre : ContDiffOn ℝ 2 (fun y ↦ (v y).re) (closure Ω) :=
    Complex.reCLM.contDiff.comp_contDiffOn hv
  have him : ContDiffOn ℝ 2 (fun y ↦ (v y).im) (closure Ω) :=
    Complex.imCLM.contDiff.comp_contDiffOn hv
  refine ((integrableOn_pointSourceCarlemanWeight_gradient_sq hΩ hx₀ lam β hre).add
    (integrableOn_pointSourceCarlemanWeight_gradient_sq hΩ hx₀ lam β him)).congr_fun
    (fun x hx ↦ ?_) hΩ.isOpen.measurableSet
  have hvd : DifferentiableAt ℝ v x :=
    ((hv.mono subset_closure).contDiffAt (hΩ.isOpen.mem_nhds hx)).differentiableAt (by norm_num)
  change pointSourceCarlemanWeight x₀ lam β x * ‖gradient (fun y ↦ (v y).re) x‖ ^ 2 +
      pointSourceCarlemanWeight x₀ lam β x * ‖gradient (fun y ↦ (v y).im) x‖ ^ 2 =
    pointSourceCarlemanWeight x₀ lam β x * complexGradNormSq v x
  rw [complexGradNormSq_eq_add_norm_gradient_sq hvd, mul_add]

/-- Integrability of `pointSourceCarlemanWeight x₀ lam β x * ‖complexLaplacian v x‖ ^ 2` on `Ω` for
`v ∈ C^2(closure Ω; ℂ)`. -/
theorem integrableOn_pointSourceCarlemanWeight_complexLaplacian_sq {hd : 0 < d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsC11Domain hd Ω)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure Ω) (lam β : ℝ)
    {v : EuclideanSpace ℝ (Fin d) → ℂ} (hv : ContDiffOn ℝ 2 v (closure Ω)) :
    IntegrableOn
      (fun x ↦ pointSourceCarlemanWeight x₀ lam β x * ‖complexLaplacian v x‖ ^ 2) Ω volume := by
  have hre : ContDiffOn ℝ 2 (fun y ↦ (v y).re) (closure Ω) :=
    Complex.reCLM.contDiff.comp_contDiffOn hv
  have him : ContDiffOn ℝ 2 (fun y ↦ (v y).im) (closure Ω) :=
    Complex.imCLM.contDiff.comp_contDiffOn hv
  refine ((integrableOn_pointSourceCarlemanWeight_laplacian_sq hΩ hx₀ lam β hre).add
    (integrableOn_pointSourceCarlemanWeight_laplacian_sq hΩ hx₀ lam β him)).congr_fun
    (fun x _ ↦ by
      change pointSourceCarlemanWeight x₀ lam β x * ‖Δ (fun y ↦ (v y).re) x‖ ^ 2 +
          pointSourceCarlemanWeight x₀ lam β x * ‖Δ (fun y ↦ (v y).im) x‖ ^ 2 =
        pointSourceCarlemanWeight x₀ lam β x * ‖complexLaplacian v x‖ ^ 2
      rw [norm_complexLaplacian_sq, mul_add]) hΩ.isOpen.measurableSet

private lemma hasFDerivAt_norm_sq_sub_rpow (x₀ : EuclideanSpace ℝ (Fin d)) (p : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ x₀) :
    HasFDerivAt (fun y ↦ (‖y - x₀‖ ^ 2) ^ p)
      ((2 * p * ‖x - x₀‖ ^ (2 * p - 2)) • innerSL ℝ (x - x₀)) x := by
  have hr_pos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hsq : HasFDerivAt (fun y ↦ ‖y - x₀‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x - x₀)) x :=
    (hasGradientAt_iff_hasFDerivAt.mp (TauCeti.hasGradientAt_norm_sq_sub x₀ x)).congr_fderiv
      (by ext v; simp [toDual_apply_apply])
  have hrpow : (‖x - x₀‖ ^ 2) ^ (p - 1) = ‖x - x₀‖ ^ (2 * p - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; push_cast; ring_nf
  have hr := Real.hasDerivAt_rpow_const (p := p) (Or.inl (pow_ne_zero 2 hr_pos.ne'))
  exact (hr.comp_hasFDerivAt x hsq).congr_fderiv (by
    ext v
    change ((p * (‖x - x₀‖ ^ 2) ^ (p - 1)) • ((2 : ℝ) • innerSL ℝ (x - x₀))) v =
      ((2 * p * ‖x - x₀‖ ^ (2 * p - 2)) • innerSL ℝ (x - x₀)) v
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
    rw [hrpow]; ring)

private lemma gradient_norm_sq_sub_rpow (x₀ : EuclideanSpace ℝ (Fin d)) (p : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ x₀) :
    gradient (fun y ↦ (‖y - x₀‖ ^ 2) ^ p) x =
      (2 * p * ‖x - x₀‖ ^ (2 * p - 2)) • (x - x₀) := by
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
  exact (hasFDerivAt_norm_sq_sub_rpow x₀ p hx).congr_fderiv (by ext v; simp [toDual_apply_apply])

private lemma sndFDeriv_norm_sq_sub_rpow (x₀ : EuclideanSpace ℝ (Fin d)) (p : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ x₀) (ξ : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (fun y ↦ (‖y - x₀‖ ^ 2) ^ p)) x ξ ξ =
      4 * p * (p - 1) * ‖x - x₀‖ ^ (2 * p - 4) * ⟪x - x₀, ξ⟫_ℝ ^ 2 +
        2 * p * ‖x - x₀‖ ^ (2 * p - 2) * ‖ξ‖ ^ 2 := by
  have hr_pos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hev : fderiv ℝ (fun y ↦ (‖y - x₀‖ ^ 2) ^ p) =ᶠ[𝓝 x]
      fun y ↦ ((2 * p) * (‖y - x₀‖ ^ 2) ^ (p - 1)) • innerSL ℝ (y - x₀) := by
    filter_upwards [(isClosed_singleton (x := x₀)).isOpen_compl.mem_nhds hx] with y hy
    rw [(hasFDerivAt_norm_sq_sub_rpow x₀ p hy).fderiv]
    have hrpow : (‖y - x₀‖ ^ 2) ^ (p - 1) = ‖y - x₀‖ ^ (2 * p - 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; push_cast; ring_nf
    rw [hrpow]
  have ha := (hasFDerivAt_norm_sq_sub_rpow x₀ (p - 1) hx).const_mul (2 * p)
  have hL : HasFDerivAt (fun y ↦ (innerSL ℝ (y - x₀) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
      (innerSL ℝ) x :=
    ((innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt.comp
      x ((hasFDerivAt_id x).sub_const x₀)).congr_fderiv (by ext u v; simp)
  have hrpow1 : (‖x - x₀‖ ^ 2) ^ (p - 1) = ‖x - x₀‖ ^ (2 * p - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; push_cast; ring_nf
  have hrpow2 : ‖x - x₀‖ ^ (2 * (p - 1) - 2) = ‖x - x₀‖ ^ (2 * p - 4) := by ring_nf
  rw [hev.fderiv_eq, (ha.fun_smul hL).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    hrpow1, hrpow2, smul_eq_mul]
  change 2 * p * ‖x - x₀‖ ^ (2 * p - 2) * ⟪ξ, ξ⟫_ℝ +
      2 * p * (2 * (p - 1) * ‖x - x₀‖ ^ (2 * p - 4) * ⟪x - x₀, ξ⟫_ℝ) * ⟪x - x₀, ξ⟫_ℝ = _
  rw [real_inner_self_eq_norm_sq]; ring

private lemma carleman_scalar_coeff_lb
    {lam c₃ c_rx K₂ K₁ P₂ P₁ : ℝ}
    (hlam1 : 1 ≤ lam) (hK₂ : -K₂ ≤ P₂) (hK₁ : -K₁ ≤ P₁) (hK₁_nn : 0 ≤ K₁)
    (habs : K₂ + K₁ ≤ lam * (c₃ / 2)) (hc3_le : c₃ ≤ c_rx) :
    (c₃ / 2) * lam ^ 3 ≤ lam ^ 3 * c_rx + lam ^ 2 * P₂ + lam * P₁ := by
  have hlam_nn : 0 ≤ lam := zero_le_one.trans hlam1
  have h1 : -(lam ^ 2 * K₂) ≤ lam ^ 2 * P₂ := by
    simpa [mul_neg] using mul_le_mul_of_nonneg_left hK₂ (sq_nonneg lam)
  have h2 : -(lam * K₁) ≤ lam * P₁ := by
    simpa [mul_neg] using mul_le_mul_of_nonneg_left hK₁ hlam_nn
  have hK1_le : lam * K₁ ≤ lam ^ 2 * K₁ := by
    have hsq : lam ≤ lam ^ 2 := by nlinarith [hlam1]
    exact mul_le_mul_of_nonneg_right hsq hK₁_nn
  have hP : -(lam ^ 2 * (K₂ + K₁)) ≤ lam ^ 2 * P₂ + lam * P₁ := by linarith
  have hdom : lam ^ 2 * (K₂ + K₁) ≤ lam ^ 3 * (c₃ / 2) := by
    have := mul_le_mul_of_nonneg_left habs (sq_nonneg lam); nlinarith
  have hcub : lam ^ 3 * c₃ ≤ lam ^ 3 * c_rx :=
    mul_le_mul_of_nonneg_left hc3_le (pow_nonneg hlam_nn 3)
  linarith [hP, hdom, hcub]

private lemma carleman_pointwise_combine_scalar
    {a_g b_g a_v b_v P_rem lam β r₁ r₂ w₁₂ q_lead d_lap flux M₁ M₂ : ℝ}
    (hC_g : a_g ≤ b_g) (hC_v : a_v ≤ b_v)
    (hcomb : b_g + lam ^ 3 * (4 * β ^ 3 * (β - 1) * r₂) * w₁₂ ≤
      2 * lam * β * r₁ * q_lead + lam ^ 3 * (β ^ 3 * (4 * β - 2) * r₂) * w₁₂)
    (hgrad_lb : 2 * lam * β * r₁ * q_lead ≤ d_lap)
    (hpot_lb : b_v ≤ (lam ^ 3 * (4 * β ^ 3 * (β - 1) * r₂) + P_rem) * w₁₂)
    (hRM : d_lap + (lam ^ 3 * (β ^ 3 * (4 * β - 2) * r₂) + P_rem) * w₁₂ = 2 * M₁ * M₂ - flux)
    (hsq : 2 * M₁ * M₂ ≤ (M₁ + M₂) ^ 2) :
    a_g + a_v ≤ (M₁ + M₂) ^ 2 - flux := by
  have hid : lam ^ 3 * (β ^ 3 * (4 * β - 2) * r₂) * w₁₂ -
      lam ^ 3 * (4 * β ^ 3 * (β - 1) * r₂) * w₁₂ =
      2 * lam ^ 3 * β ^ 3 * r₂ * w₁₂ := by ring
  have hid2 : (lam ^ 3 * (β ^ 3 * (4 * β - 2) * r₂) + P_rem) * w₁₂ =
      2 * lam ^ 3 * β ^ 3 * r₂ * w₁₂ +
        (lam ^ 3 * (4 * β ^ 3 * (β - 1) * r₂) + P_rem) * w₁₂ := by ring
  linarith [hC_g, hC_v, hcomb, hgrad_lb, hpot_lb, hRM, hsq, hid, hid2]

private lemma exists_nonneg_bound_on_compact {α : Type*} [TopologicalSpace α]
    {K : Set α} (hK : IsCompact K) {f : α → ℝ} (hf : Continuous f) :
    ∃ M ≥ (0 : ℝ), ∀ x ∈ K, |f x| ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, fun _ h ↦ h.elim⟩
  · obtain ⟨x₁, _, hx₁⟩ := hK.exists_isMaxOn hne hf.abs.continuousOn
    exact ⟨max 0 |f x₁|, le_max_left _ _, fun x hx ↦ (hx₁ hx).trans (le_max_right _ _)⟩

/-- Global elliptic point-source Carleman estimate for real-valued `v ∈ C^2(closure Ω)` with
homogeneous Cauchy data on a bounded `C^{1,1}` domain `Ω ⊂ ℝ^d` (`d ≥ 1`, `x₀ ∉ closure Ω`,
`β > 1`). -/
theorem point_source_carleman_estimate_real (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsC11Domain hd Ω)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure Ω)
    {β : ℝ} (hβ : 1 < β) :
    ∃ lam₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ lam ≥ lam₀, ∀ v : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiffOn ℝ 2 v (closure Ω) →
      (∀ x ∈ frontier Ω, v x = 0) →
      (∀ x ∈ frontier Ω,
        fderivWithin ℝ v (closure Ω) x (intrinsicOutwardNormal Ω x) = 0) →
      C * lam * (∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖gradient v x‖ ^ 2) +
        C * lam ^ 3 * (∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖v x‖ ^ 2) ≤
        ∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖Δ v x‖ ^ 2 := by
  have hK := hΩ.isCompact_closure
  have hr_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - x₀‖) :=
    (continuous_id.sub continuous_const).norm
  obtain ⟨xmin, hxmin_cl, hxmin⟩ := hK.exists_isMinOn (hΩ.nonempty.mono subset_closure)
    hr_cont.continuousOn
  obtain ⟨xmax, _, hxmax⟩ := hK.exists_isMaxOn (hΩ.nonempty.mono subset_closure)
    hr_cont.continuousOn
  let rmin : ℝ := ‖xmin - x₀‖
  let rmax : ℝ := ‖xmax - x₀‖
  have hrmin_pos : 0 < rmin := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hx₀ (h ▸ hxmin_cl))
  have hrmax_pos : 0 < rmax := hrmin_pos.trans_le (hxmax hxmin_cl)
  obtain ⟨χ, hχ_cd, hχ_range, hχ_one, _, hχ_ts⟩ :=
    (isCompact_closedBall x₀ (rmin / 4)).exists_contDiff_cutoff (isOpen_ball (x := x₀)
      (ε := rmin / 2)) (closedBall_subset_ball (by linarith))
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ‖y - x₀‖ ^ 2 + χ y
  have hq_cd : ContDiff ℝ ∞ q := ((contDiff_id.sub contDiff_const).norm_sq ℝ).add hχ_cd
  have hq_pos : ∀ y, 0 < q y := fun y ↦ by
    by_cases hy : y ∈ closedBall x₀ (rmin / 4)
    · have h1 : χ y = 1 := mem_singleton_iff.mp (mem_preimage.mp (interior_subset (hχ_one hy)))
      dsimp only [q]; nlinarith [sq_nonneg ‖y - x₀‖]
    · have hlt : rmin / 4 < ‖y - x₀‖ :=
        not_le.mp (by simpa [mem_closedBall, dist_eq_norm] using hy)
      have h0 : 0 ≤ χ y := (hχ_range (mem_range_self y)).1
      dsimp only [q]; nlinarith [mul_self_pos.mpr (by positivity : rmin / 4 ≠ 0)]
  let U₀ : Set (EuclideanSpace ℝ (Fin d)) := {y | rmin / 2 < ‖y - x₀‖}
  have hU₀_open : IsOpen U₀ := isOpen_lt continuous_const hr_cont
  have hcl_U₀ : closure Ω ⊆ U₀ := fun z hz ↦ by
    change rmin / 2 < ‖z - x₀‖; linarith [show rmin ≤ ‖z - x₀‖ from hxmin hz]
  have hq_eq_U₀ : ∀ y ∈ U₀, q y = ‖y - x₀‖ ^ 2 := fun y hy ↦ by
    have hnot_ball : y ∉ ball x₀ (rmin / 2) := by
      rw [mem_ball, dist_eq_norm]; linarith [show rmin / 2 < ‖y - x₀‖ from hy]
    have hχ0 : χ y = 0 := image_eq_zero_of_notMem_tsupport fun hts ↦ hnot_ball (hχ_ts hts)
    simp [q, hχ0]
  let ϕ₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ q y ^ (-β / 2)
  let γ₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ -3 * β * q y ^ (-(β + 2) / 2)
  have hϕ₁_cd : ContDiff ℝ ∞ ϕ₁ := hq_cd.rpow_const_of_ne fun y ↦ (hq_pos y).ne'
  have hγ₁_cd : ContDiff ℝ ∞ γ₁ :=
    contDiff_const.mul (hq_cd.rpow_const_of_ne fun y ↦ (hq_pos y).ne')
  let Q₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ‖gradient ϕ₁ y‖ ^ 2
  let Q₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ -γ₁ y
  let A₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ Δ ϕ₁ y - γ₁ y
  have hQ₁_cd : ContDiff ℝ ∞ Q₁ := hγ₁_cd.neg
  have hA₁_cd : ContDiff ℝ ∞ A₁ := (hϕ₁_cd.laplacian (by simp)).sub hγ₁_cd
  let P₂ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ 2 * ⟪gradient Q₁ y, gradient ϕ₁ y⟫_ℝ + 2 * Q₁ y * γ₁ y
  let P₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ -Δ A₁ y
  have hP₂_cont : Continuous P₂ :=
    (continuous_const.mul ((hQ₁_cd.gradient_right (m := 0) (by simp)).continuous.inner
      (hϕ₁_cd.gradient_right (m := 0) (by simp)).continuous)).add
      ((continuous_const.mul hQ₁_cd.continuous).mul hγ₁_cd.continuous)
  have hP₁_cont : Continuous P₁ := (hA₁_cd.of_le (by simp)).continuous_laplacian.neg
  obtain ⟨K₂, _, hK₂_bd⟩ := exists_nonneg_bound_on_compact hK hP₂_cont
  obtain ⟨K₁, _, hK₁_bd⟩ := exists_nonneg_bound_on_compact hK hP₁_cont
  have hϕ₁_U₀ : ∀ z ∈ U₀, ϕ₁ =ᶠ[𝓝 z] fun y ↦ (‖y - x₀‖ ^ 2) ^ (-β / 2) := fun z hz ↦
    eventually_of_mem (hU₀_open.mem_nhds hz) fun y hy ↦ by dsimp only [ϕ₁]; rw [hq_eq_U₀ y hy]
  have hϕ₁_grad_U₀ : ∀ z ∈ U₀,
      gradient ϕ₁ z = (-β * ‖z - x₀‖ ^ (-β - 2)) • (z - x₀) := fun z hz ↦ by
    have hz_ne : z ≠ x₀ := fun h ↦ by
      have : rmin / 2 < ‖z - x₀‖ := hz
      rw [h, sub_self, norm_zero] at this; linarith
    rw [gradient, (hϕ₁_U₀ z hz).fderiv_eq, ← gradient, gradient_norm_sq_sub_rpow x₀ (-β / 2) hz_ne]
    congr 1; ring_nf
  have hQ₂_eq_U₀ : ∀ z ∈ U₀, Q₂ z = β ^ 2 * ‖z - x₀‖ ^ (-2 * β - 2) := fun z hz ↦ by
    have hr_pos : 0 < ‖z - x₀‖ := lt_trans (by positivity) hz
    dsimp only [Q₂]
    rw [hϕ₁_grad_U₀ z hz, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      show (-β * ‖z - x₀‖ ^ (-β - 2)) ^ 2 * ‖z - x₀‖ ^ 2 =
        β ^ 2 * (‖z - x₀‖ ^ (-β - 2) * ‖z - x₀‖ ^ (-β - 2) * ‖z - x₀‖ ^ (2 : ℕ)) by ring,
      ← Real.rpow_natCast ‖z - x₀‖ 2, ← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]
    congr 2; push_cast; ring
  have hQ₂_grad_U₀ : ∀ z ∈ U₀,
      gradient Q₂ z = (β ^ 2 * (-2 * β - 2) * ‖z - x₀‖ ^ (-2 * β - 4)) • (z - x₀) := fun z hz ↦ by
    have hz_ne : z ≠ x₀ := fun h ↦ by
      have : rmin / 2 < ‖z - x₀‖ := hz
      rw [h, sub_self, norm_zero] at this; linarith
    have hev : Q₂ =ᶠ[𝓝 z] fun y ↦ β ^ 2 * (‖y - x₀‖ ^ 2) ^ (-β - 1) := by
      filter_upwards [hU₀_open.mem_nhds hz] with y hy
      have hy_pos : 0 < ‖y - x₀‖ := lt_trans (by positivity) hy
      rw [hQ₂_eq_U₀ y hy, ← Real.rpow_natCast ‖y - x₀‖ 2, ← Real.rpow_mul hy_pos.le]
      congr 1; push_cast; ring_nf
    have hd_rpow := (hasFDerivAt_norm_sq_sub_rpow x₀ (-β - 1) hz_ne).const_mul (β ^ 2)
    have hg_rpow : gradient (fun y ↦ β ^ 2 * (‖y - x₀‖ ^ 2) ^ (-β - 1)) z =
        (β ^ 2 * (-2 * β - 2) * ‖z - x₀‖ ^ (-2 * β - 4)) • (z - x₀) := by
      refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr (hd_rpow.congr_fderiv ?_))
      ext v; simp [toDual_apply_apply]; ring_nf
    rw [gradient, hev.fderiv_eq, ← gradient, hg_rpow]
  have hγ₁_eq_U₀ : ∀ z ∈ U₀, γ₁ z = -3 * β * ‖z - x₀‖ ^ (-β - 2) := fun z hz ↦ by
    have hz_pos : 0 < ‖z - x₀‖ := lt_trans (by positivity) hz
    dsimp only [γ₁]; rw [hq_eq_U₀ z hz, ← Real.rpow_natCast, ← Real.rpow_mul hz_pos.le]
    congr 2; push_cast; ring_nf
  have hϕ₁_rpow_U₀ : ∀ z ∈ U₀, ϕ₁ z = ‖z - x₀‖ ^ (-β) := fun z hz ↦ by
    have hz_pos : 0 < ‖z - x₀‖ := lt_trans (by positivity) hz
    dsimp only [ϕ₁]; rw [hq_eq_U₀ z hz, ← Real.rpow_natCast, ← Real.rpow_mul hz_pos.le]
    congr 1; push_cast; ring
  have hc_grad_pos : 0 < β * rmax ^ (-β - 2) := by positivity
  have hc_val_pos : 0 < 4 * β ^ 3 * (β - 1) * rmax ^ (-3 * β - 4) := by
    have : 0 < β - 1 := sub_pos.mpr hβ; positivity
  let c₃ : ℝ := 4 * β ^ 3 * (β - 1) * rmax ^ (-3 * β - 4)
  let lam₀ : ℝ := max 1 ((K₂ + K₁) / (c₃ / 2))
  have hlam₀_pos : 0 < lam₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C : ℝ := min (β * rmax ^ (-β - 2)) (c₃ / 2)
  have hC_pos : 0 < C := lt_min hc_grad_pos (half_pos hc_val_pos)
  refine ⟨lam₀, hlam₀_pos, C, hC_pos, fun lam hlam v hv hv_dir hv_neu ↦ ?_⟩
  have hlam1 : 1 ≤ lam := (le_max_left _ _).trans hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  have hlam_abs : K₂ + K₁ ≤ lam * (c₃ / 2) :=
    (div_le_iff₀ (half_pos hc_val_pos)).mp ((le_max_right _ _).trans hlam)
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ lam * ϕ₁ y
  let γ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ lam * γ₁ y
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ Real.exp (ψ y) * v y
  have hψ_cd : ContDiff ℝ 4 ψ := contDiff_const.mul (hϕ₁_cd.of_le (by simp))
  have hγ_cd : ContDiff ℝ 2 γ := contDiff_const.mul (hγ₁_cd.of_le (by simp))
  have hw_cd : ContDiffOn ℝ 2 w (closure Ω) :=
    ((hψ_cd.of_le (by norm_num)).exp.contDiffOn).mul hv
  have hbd_v_zero : ∀ x ∈ frontier Ω, fderivWithin ℝ v (closure Ω) x = 0 := fun x hx ↦
    fderivWithin_eq_zero_of_vanishing_cauchy hx (IsC11Domain.isIntrinsicOutwardNormal hΩ hx)
      ((hv x (frontier_subset_closure hx)).differentiableWithinAt (by norm_num))
      hv_dir (hv_neu x hx)
  have hbd_w : ∀ x ∈ frontier Ω, w x = 0 ∧ fderivWithin ℝ w (closure Ω) x = 0 := by
    intro x hx
    refine ⟨by simp [w, hv_dir x hx], ?_⟩
    have hexp_d : DifferentiableWithinAt ℝ (fun y ↦ Real.exp (ψ y)) (closure Ω) x :=
      (hψ_cd.exp.differentiable (by norm_num) x).differentiableWithinAt
    have hv_d := (hv x (frontier_subset_closure hx)).differentiableWithinAt (by norm_num)
    have hmul := (hexp_d.hasFDerivWithinAt.fun_mul hv_d.hasFDerivWithinAt).fderivWithin
      (IsC11Domain.uniqueDiffOn_closure hΩ x (frontier_subset_closure hx))
    dsimp only [w]; rw [hmul, hv_dir x hx, hbd_v_zero x hx]; simp
  have hdiv_zero := integral_divergence_rellichMorawetzFlux_eq_zero hΩ.isOpen hΩ.isBounded
    (IsC11Domain.uniqueDiffOn_closure hΩ) hψ_cd hγ_cd hw_cd hbd_w
  have hpt_bound : ∀ x ∈ Ω,
      C * lam * (pointSourceCarlemanWeight x₀ lam β x * ‖gradient v x‖ ^ 2) +
        C * lam ^ 3 * (pointSourceCarlemanWeight x₀ lam β x * ‖v x‖ ^ 2) ≤
        pointSourceCarlemanWeight x₀ lam β x * ‖Δ v x‖ ^ 2 -
          divergence (rellichMorawetzFlux ψ γ w) x := by
    intro x hxΩ
    have hx_cl : x ∈ closure Ω := subset_closure hxΩ
    have hx_U₀ : x ∈ U₀ := hcl_U₀ hx_cl
    have hr_pos : 0 < ‖x - x₀‖ := lt_trans (by positivity) hx_U₀
    have hr_le : ‖x - x₀‖ ≤ rmax := hxmax hx_cl
    have hψ_grad : gradient ψ x = lam • gradient ϕ₁ x := by
      have hd := (hϕ₁_cd.differentiable (by simp) x).hasFDerivAt
      rw [gradient, (hd.const_mul lam).fderiv, map_smul]; rfl
    have hψ_hess : fderiv ℝ (fderiv ℝ ψ) x (gradient w x) (gradient w x) =
        lam * fderiv ℝ (fderiv ℝ ϕ₁) x (gradient w x) (gradient w x) := by
      have hfd : fderiv ℝ ψ = fun y ↦ lam • fderiv ℝ ϕ₁ y := by
        ext y u
        change fderiv ℝ (fun z ↦ lam * ϕ₁ z) y u = _
        rw [fderiv_const_mul (hϕ₁_cd.differentiable (by simp) y) lam]
      have hD : DifferentiableAt ℝ (fderiv ℝ ϕ₁) x :=
        (hϕ₁_cd.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x
      have hsm : fderiv ℝ (fun y ↦ lam • fderiv ℝ ϕ₁ y) x = lam • fderiv ℝ (fderiv ℝ ϕ₁) x :=
        (hD.hasFDerivAt.const_smul lam).fderiv
      rw [hfd, hsm]; rfl
    have hϕ₁_hess : fderiv ℝ (fderiv ℝ ϕ₁) x (gradient w x) (gradient w x) =
        β * (β + 2) * ‖x - x₀‖ ^ (-β - 4) * ⟪x - x₀, gradient w x⟫_ℝ ^ 2 -
          β * ‖x - x₀‖ ^ (-β - 2) * ‖gradient w x‖ ^ 2 := by
      have h1 : fderiv ℝ ϕ₁ =ᶠ[𝓝 x] fderiv ℝ (fun y ↦ (‖y - x₀‖ ^ 2) ^ (-β / 2)) :=
        (hϕ₁_U₀ x hx_U₀).fderiv
      have hx_ne : x ≠ x₀ := fun h ↦ by simp [h] at hr_pos
      rw [h1.fderiv_eq, sndFDeriv_norm_sq_sub_rpow x₀ (-β / 2) hx_ne]; ring_nf
    have hgrad_quad_lb : 2 * lam * β * ‖x - x₀‖ ^ (-β - 2) * ‖gradient w x‖ ^ 2 ≤
        4 * fderiv ℝ (fderiv ℝ ψ) x (gradient w x) (gradient w x) -
          2 * γ x * ‖gradient w x‖ ^ 2 := by
      have hgrad_quad : 4 * fderiv ℝ (fderiv ℝ ψ) x (gradient w x) (gradient w x) -
            2 * γ x * ‖gradient w x‖ ^ 2 =
          2 * lam * β * ‖x - x₀‖ ^ (-β - 2) * ‖gradient w x‖ ^ 2 +
            4 * lam * β * (β + 2) * ‖x - x₀‖ ^ (-β - 4) * ⟪x - x₀, gradient w x⟫_ℝ ^ 2 := by
        rw [hψ_hess, hϕ₁_hess, show γ x = lam * γ₁ x from rfl, hγ₁_eq_U₀ x hx_U₀]; ring
      rw [hgrad_quad]
      have hnonneg : 0 ≤ 4 * lam * β * (β + 2) * ‖x - x₀‖ ^ (-β - 4) *
          ⟪x - x₀, gradient w x⟫_ℝ ^ 2 := by positivity
      linarith
    have hQ_eq : rellichMorawetzPotQ ψ γ = fun y ↦ lam ^ 2 * Q₂ y + lam * Q₁ y := by
      ext y; simp only [rellichMorawetzPotQ_apply, Q₂, Q₁, ψ, γ]
      have hd := (hϕ₁_cd.differentiable (by simp) y).hasFDerivAt
      have hgrad_y : gradient (fun z ↦ lam * ϕ₁ z) y = lam • gradient ϕ₁ y := by
        rw [gradient, (hd.const_mul lam).fderiv, map_smul]; rfl
      rw [hgrad_y, norm_smul, Real.norm_of_nonneg hlam_pos.le, mul_pow]; ring
    have hA_eq : rellichMorawetzPotA ψ γ = fun y ↦ lam * A₁ y := by
      ext y; simp only [rellichMorawetzPotA_apply, A₁, ψ, γ]
      rw [show (fun z ↦ lam * ϕ₁ z) = lam • ϕ₁ from rfl,
        InnerProductSpace.laplacian_smul lam (hϕ₁_cd.contDiffAt.of_le (by simp)), smul_eq_mul]
      ring
    have hgrad_Q_eq : gradient (rellichMorawetzPotQ ψ γ) x =
        lam ^ 2 • gradient Q₂ x + lam • gradient Q₁ x := by
      have hQ₂_d : DifferentiableAt ℝ Q₂ x :=
        ((hϕ₁_cd.gradient_right (m := 1) (by simp)).norm_sq ℝ).differentiable one_ne_zero x
      have hQ₁_d : DifferentiableAt ℝ Q₁ x := hQ₁_cd.differentiable (by simp) x
      have hsum_d := (hQ₂_d.hasFDerivAt.const_mul (lam ^ 2)).fun_add
        (hQ₁_d.hasFDerivAt.const_mul lam)
      rw [hQ_eq, gradient, hsum_d.fderiv, map_add, map_smul, map_smul]; rfl
    have hlap_A_eq : Δ (rellichMorawetzPotA ψ γ) x = lam * Δ A₁ x := by
      rw [hA_eq]; exact InnerProductSpace.laplacian_smul lam (hA₁_cd.contDiffAt.of_le (by simp))
    have hQ₂_lead : 2 * ⟪gradient Q₂ x, gradient ϕ₁ x⟫_ℝ + 2 * Q₂ x * γ₁ x =
        β ^ 3 * (4 * β - 2) * ‖x - x₀‖ ^ (-3 * β - 4) := by
      rw [hQ₂_grad_U₀ x hx_U₀, hϕ₁_grad_U₀ x hx_U₀, hQ₂_eq_U₀ x hx_U₀, hγ₁_eq_U₀ x hx_U₀,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have h1 : 2 * (β ^ 2 * (-2 * β - 2) * ‖x - x₀‖ ^ (-2 * β - 4) *
          (-β * ‖x - x₀‖ ^ (-β - 2) * ‖x - x₀‖ ^ 2)) =
          β ^ 3 * (4 * β + 4) * (‖x - x₀‖ ^ (-2 * β - 4) * ‖x - x₀‖ ^ (-β - 2) *
            ‖x - x₀‖ ^ (2 : ℕ)) := by ring
      have h1' : ‖x - x₀‖ ^ (-2 * β - 4) * ‖x - x₀‖ ^ (-β - 2) * ‖x - x₀‖ ^ (2 : ℕ) =
          ‖x - x₀‖ ^ (-3 * β - 4) := by
        rw [← Real.rpow_natCast ‖x - x₀‖ 2, ← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]
        congr 1; push_cast; ring
      have h2 : 2 * (β ^ 2 * ‖x - x₀‖ ^ (-2 * β - 2)) * (-3 * β * ‖x - x₀‖ ^ (-β - 2)) =
          -6 * β ^ 3 * (‖x - x₀‖ ^ (-2 * β - 2) * ‖x - x₀‖ ^ (-β - 2)) := by ring
      have h2' : ‖x - x₀‖ ^ (-2 * β - 2) * ‖x - x₀‖ ^ (-β - 2) = ‖x - x₀‖ ^ (-3 * β - 4) := by
        rw [← Real.rpow_add hr_pos]; congr 1; ring
      rw [h1, h1', h2, h2']; ring
    have hzero_pot_eq :
        2 * ⟪gradient (rellichMorawetzPotQ ψ γ) x, gradient ψ x⟫_ℝ +
          2 * rellichMorawetzPotQ ψ γ x * γ x - Δ (rellichMorawetzPotA ψ γ) x =
        lam ^ 3 * (β ^ 3 * (4 * β - 2) * ‖x - x₀‖ ^ (-3 * β - 4)) +
          lam ^ 2 * P₂ x + lam * P₁ x := by
      rw [hgrad_Q_eq, hψ_grad, hQ_eq, hlap_A_eq, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
      dsimp only [γ, P₂, P₁]; linear_combination lam ^ 3 * hQ₂_lead
    have hw_exp : w x ^ 2 = pointSourceCarlemanWeight x₀ lam β x * v x ^ 2 := by
      dsimp only [w, ψ]
      rw [pointSourceCarlemanWeight_apply, hϕ₁_rpow_U₀ x hx_U₀, mul_pow, sq, ← Real.exp_add]
      congr 1; rw [show lam * ‖x - x₀‖ ^ (-β) + lam * ‖x - x₀‖ ^ (-β) =
        2 * lam * ‖x - x₀‖ ^ (-β) by ring]
    have hgrad_w_eq : Real.exp (ψ x) • gradient v x = gradient w x - w x • gradient ψ x := by
      have hψ_d := (hψ_cd.differentiable (by norm_num) x).hasFDerivAt
      have hv_d := ((hv.mono subset_closure).contDiffAt (hΩ.isOpen.mem_nhds hxΩ)).differentiableAt
        (by norm_num) |>.hasFDerivAt
      have hexp_d : HasFDerivAt (fun y ↦ Real.exp (ψ y))
          (Real.exp (ψ x) • fderiv ℝ ψ x) x :=
        ((Real.hasDerivAt_exp (ψ x)).comp_hasFDerivAt x hψ_d).congr_fderiv (by ext u; simp)
      have hgw_d : gradient w x =
          Real.exp (ψ x) • gradient v x + (Real.exp (ψ x) * v x) • gradient ψ x := by
        rw [show w = fun y ↦ Real.exp (ψ y) * v y from rfl, gradient,
          (hexp_d.fun_mul hv_d).fderiv, map_add, map_smul, map_smul, map_smul, smul_smul,
          add_comm, mul_comm (v x)]
        change (Real.exp (ψ x) * v x) • gradient ψ x + Real.exp (ψ x) • gradient v x = _
        abel
      rw [hgw_d]
      abel
    have hgrad_split :
        (1 / 2 : ℝ) * (pointSourceCarlemanWeight x₀ lam β x * ‖gradient v x‖ ^ 2) -
          ‖gradient ψ x‖ ^ 2 * w x ^ 2 ≤ ‖gradient w x‖ ^ 2 := by
      have he2 : Real.exp (ψ x) ^ 2 = pointSourceCarlemanWeight x₀ lam β x := by
        dsimp only [ψ]
        rw [pointSourceCarlemanWeight_apply, hϕ₁_rpow_U₀ x hx_U₀, sq, ← Real.exp_add]
        congr 1; ring
      have hhalf : (1 / 2 : ℝ) * ‖Real.exp (ψ x) • gradient v x‖ ^ 2 -
          ‖w x • gradient ψ x‖ ^ 2 ≤ ‖gradient w x‖ ^ 2 := by
        rw [hgrad_w_eq]
        have htri : ‖gradient w x - w x • gradient ψ x‖ ≤
            ‖gradient w x‖ + ‖w x • gradient ψ x‖ := norm_sub_le _ _
        have hsq : ‖gradient w x - w x • gradient ψ x‖ ^ 2 ≤
            2 * ‖gradient w x‖ ^ 2 + 2 * ‖w x • gradient ψ x‖ ^ 2 := by
          nlinarith [sq_nonneg (‖gradient w x‖ - ‖w x • gradient ψ x‖),
            norm_nonneg (gradient w x - w x • gradient ψ x)]
        linarith
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, he2,
        norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hhalf
      linarith
    have hgrad_ψ_norm : ‖gradient ψ x‖ ^ 2 = lam ^ 2 * Q₂ x := by
      rw [hψ_grad, norm_smul, Real.norm_of_nonneg hlam_pos.le, mul_pow]
    have hcombine :
        lam * β * ‖x - x₀‖ ^ (-β - 2) *
            (pointSourceCarlemanWeight x₀ lam β x * ‖gradient v x‖ ^ 2) +
          lam ^ 3 * (4 * β ^ 3 * (β - 1) * ‖x - x₀‖ ^ (-3 * β - 4)) * w x ^ 2 ≤
        2 * lam * β * ‖x - x₀‖ ^ (-β - 2) * ‖gradient w x‖ ^ 2 +
          lam ^ 3 * (β ^ 3 * (4 * β - 2) * ‖x - x₀‖ ^ (-3 * β - 4)) * w x ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hgrad_split
        (by positivity : 0 ≤ 2 * lam * β * ‖x - x₀‖ ^ (-β - 2))
      rw [hgrad_ψ_norm, hQ₂_eq_U₀ x hx_U₀] at hmul
      have hcomb : 2 * lam * β * ‖x - x₀‖ ^ (-β - 2) *
          (lam ^ 2 * (β ^ 2 * ‖x - x₀‖ ^ (-2 * β - 2)) * w x ^ 2) =
          2 * lam ^ 3 * β ^ 3 * ‖x - x₀‖ ^ (-3 * β - 4) * w x ^ 2 := by
        rw [show 2 * lam * β * ‖x - x₀‖ ^ (-β - 2) *
              (lam ^ 2 * (β ^ 2 * ‖x - x₀‖ ^ (-2 * β - 2)) * w x ^ 2) =
            2 * lam ^ 3 * β ^ 3 * (‖x - x₀‖ ^ (-β - 2) * ‖x - x₀‖ ^ (-2 * β - 2)) * w x ^ 2 by
            ring, ← Real.rpow_add hr_pos, show -β - 2 + (-2 * β - 2) = -3 * β - 4 by ring]
      linarith
    have hrmax_grad : rmax ^ (-β - 2) ≤ ‖x - x₀‖ ^ (-β - 2) :=
      Real.rpow_le_rpow_of_nonpos hr_pos hr_le (by linarith)
    have hrmax_val : rmax ^ (-3 * β - 4) ≤ ‖x - x₀‖ ^ (-3 * β - 4) :=
      Real.rpow_le_rpow_of_nonpos hr_pos hr_le (by linarith)
    have hC_grad_lb : C * lam * (pointSourceCarlemanWeight x₀ lam β x * ‖gradient v x‖ ^ 2) ≤
        lam * β * ‖x - x₀‖ ^ (-β - 2) *
          (pointSourceCarlemanWeight x₀ lam β x * ‖gradient v x‖ ^ 2) := by
      have h1 : C ≤ β * ‖x - x₀‖ ^ (-β - 2) :=
        (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hrmax_grad (by linarith))
      have h2 : C * lam ≤ lam * β * ‖x - x₀‖ ^ (-β - 2) := by
        have := mul_le_mul_of_nonneg_right h1 hlam_pos.le; linarith
      exact mul_le_mul_of_nonneg_right h2
        (mul_nonneg (pointSourceCarlemanWeight_pos x₀ lam β x).le (sq_nonneg _))
    have hC_val_lb : (c₃ / 2) * lam ^ 3 * w x ^ 2 ≤
        (lam ^ 3 * (4 * β ^ 3 * (β - 1) * ‖x - x₀‖ ^ (-3 * β - 4)) +
          lam ^ 2 * P₂ x + lam * P₁ x) * w x ^ 2 := by
      have hc3_le : c₃ ≤ 4 * β ^ 3 * (β - 1) * ‖x - x₀‖ ^ (-3 * β - 4) := by
        dsimp only [c₃]; have : 0 < β - 1 := sub_pos.mpr hβ; gcongr
      have hK1_nn : 0 ≤ K₁ := (abs_nonneg (P₁ x)).trans (hK₁_bd x hx_cl)
      have hcoeff : (c₃ / 2) * lam ^ 3 ≤
          lam ^ 3 * (4 * β ^ 3 * (β - 1) * ‖x - x₀‖ ^ (-3 * β - 4)) +
            lam ^ 2 * P₂ x + lam * P₁ x :=
        carleman_scalar_coeff_lb hlam1 (abs_le.mp (hK₂_bd x hx_cl)).1
          (abs_le.mp (hK₁_bd x hx_cl)).1 hK1_nn hlam_abs hc3_le
      exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    have hC_val_lb' : C * lam ^ 3 * (pointSourceCarlemanWeight x₀ lam β x * ‖v x‖ ^ 2) ≤
        (c₃ / 2) * lam ^ 3 * w x ^ 2 := by
      rw [hw_exp, Real.norm_eq_abs, sq_abs]
      have h1 : C ≤ c₃ / 2 := min_le_right _ _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity))
        (mul_nonneg (pointSourceCarlemanWeight_pos x₀ lam β x).le (sq_nonneg _))
    have hRM := rellich_morawetz_pointwise_identity_exp_mul hΩ.isOpen hψ_cd hγ_cd
      (hv.mono subset_closure) x hxΩ
    have hconj := exp_mul_laplacian_eq_rellichMorawetz_add hΩ.isOpen (γ := γ) hψ_cd
      (hv.mono subset_closure) x hxΩ
    have heq_sq : pointSourceCarlemanWeight x₀ lam β x * ‖Δ v x‖ ^ 2 =
        (rellichMorawetzSymOp ψ γ w x + rellichMorawetzSkewOp ψ γ w x) ^ 2 := by
      have h1 : pointSourceCarlemanWeight x₀ lam β x * ‖Δ v x‖ ^ 2 =
          (Real.exp (ψ x) * Δ v x) ^ 2 := by
        dsimp only [ψ]
        rw [pointSourceCarlemanWeight_apply, hϕ₁_rpow_U₀ x hx_U₀, mul_pow, sq (Real.exp _),
          ← Real.exp_add, Real.norm_eq_abs, sq_abs]
        congr 2; ring
      rw [h1, hconj]
    have hsq_ineq : 2 * rellichMorawetzSymOp ψ γ w x * rellichMorawetzSkewOp ψ γ w x ≤
        (rellichMorawetzSymOp ψ γ w x + rellichMorawetzSkewOp ψ γ w x) ^ 2 := by
      have hid : (rellichMorawetzSymOp ψ γ w x + rellichMorawetzSkewOp ψ γ w x) ^ 2 -
          2 * rellichMorawetzSymOp ψ γ w x * rellichMorawetzSkewOp ψ γ w x =
          rellichMorawetzSymOp ψ γ w x ^ 2 + rellichMorawetzSkewOp ψ γ w x ^ 2 := by ring
      have hnn : 0 ≤ rellichMorawetzSymOp ψ γ w x ^ 2 + rellichMorawetzSkewOp ψ γ w x ^ 2 :=
        add_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith [hid, hnn]
    have hRM' :
        (4 * fderiv ℝ (fderiv ℝ ψ) x (gradient w x) (gradient w x) -
            2 * γ x * ‖gradient w x‖ ^ 2) +
          (lam ^ 3 * (β ^ 3 * (4 * β - 2) * ‖x - x₀‖ ^ (-3 * β - 4)) +
            (lam ^ 2 * P₂ x + lam * P₁ x)) * w x ^ 2 =
          2 * rellichMorawetzSymOp ψ γ w x * rellichMorawetzSkewOp ψ γ w x -
            divergence (rellichMorawetzFlux ψ γ w) x := by
      rw [show lam ^ 3 * (β ^ 3 * (4 * β - 2) * ‖x - x₀‖ ^ (-3 * β - 4)) +
          (lam ^ 2 * P₂ x + lam * P₁ x) =
          2 * ⟪gradient (rellichMorawetzPotQ ψ γ) x, gradient ψ x⟫_ℝ +
            2 * rellichMorawetzPotQ ψ γ x * γ x - Δ (rellichMorawetzPotA ψ γ) x by
          rw [hzero_pot_eq, add_assoc]]
      exact hRM.symm
    have h_pot_lb' : (c₃ / 2) * lam ^ 3 * w x ^ 2 ≤
        (lam ^ 3 * (4 * β ^ 3 * (β - 1) * ‖x - x₀‖ ^ (-3 * β - 4)) +
          (lam ^ 2 * P₂ x + lam * P₁ x)) * w x ^ 2 := by
      rw [← add_assoc]
      exact hC_val_lb
    rw [heq_sq]
    exact carleman_pointwise_combine_scalar hC_grad_lb hC_val_lb' hcombine
      hgrad_quad_lb h_pot_lb' hRM' hsq_ineq
  have hi_grad := (integrableOn_pointSourceCarlemanWeight_gradient_sq hΩ hx₀ lam β hv).const_mul
    (C * lam)
  have hi_val := (integrableOn_pointSourceCarlemanWeight_norm_sq hΩ hx₀ lam β hv).const_mul
    (C * lam ^ 3)
  have hi_lap := integrableOn_pointSourceCarlemanWeight_laplacian_sq hΩ hx₀ lam β hv
  have hi_div := integrableOn_divergence_rellichMorawetzFlux hΩ.isOpen hΩ.isBounded
    (IsC11Domain.uniqueDiffOn_closure hΩ) hψ_cd hγ_cd hw_cd hbd_w
  have hint := setIntegral_mono_on (hi_grad.add hi_val) (hi_lap.sub hi_div) hΩ.isOpen.measurableSet
    fun x hx ↦ hpt_bound x hx
  have hL : ∫ x in Ω,
      ((fun x ↦ C * lam * (pointSourceCarlemanWeight x₀ lam β x * ‖gradient v x‖ ^ 2)) +
        fun x ↦ C * lam ^ 3 * (pointSourceCarlemanWeight x₀ lam β x * ‖v x‖ ^ 2)) x =
      C * lam * (∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖gradient v x‖ ^ 2) +
        C * lam ^ 3 * (∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖v x‖ ^ 2) := by
    change ∫ x in Ω,
        (C * lam * (pointSourceCarlemanWeight x₀ lam β x * ‖gradient v x‖ ^ 2) +
          C * lam ^ 3 * (pointSourceCarlemanWeight x₀ lam β x * ‖v x‖ ^ 2)) = _
    rw [integral_add hi_grad hi_val, integral_const_mul, integral_const_mul]
  have hR : ∫ x in Ω,
      ((fun x ↦ pointSourceCarlemanWeight x₀ lam β x * ‖Δ v x‖ ^ 2) -
        divergence (rellichMorawetzFlux ψ γ w)) x =
      ∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖Δ v x‖ ^ 2 := by
    change ∫ x in Ω,
        (pointSourceCarlemanWeight x₀ lam β x * ‖Δ v x‖ ^ 2 -
          divergence (rellichMorawetzFlux ψ γ w) x) = _
    rw [integral_sub hi_lap hi_div, hdiv_zero, sub_zero]
  rw [← hL, ← hR]
  exact hint

/-- Global elliptic point-source Carleman estimate for complex-valued `v ∈ C^2(closure Ω; ℂ)` with
homogeneous Cauchy data on a bounded `C^{1,1}` domain `Ω ⊂ ℝ^d` (`d ≥ 1`, `x₀ ∉ closure Ω`,
`β > 1`). -/
theorem point_source_carleman_estimate_complex (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsC11Domain hd Ω)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure Ω)
    {β : ℝ} (hβ : 1 < β) :
    ∃ lam₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ lam ≥ lam₀, ∀ v : EuclideanSpace ℝ (Fin d) → ℂ,
      ContDiffOn ℝ 2 v (closure Ω) →
      (∀ x ∈ frontier Ω, v x = 0) →
      (∀ x ∈ frontier Ω,
        fderivWithin ℝ v (closure Ω) x (intrinsicOutwardNormal Ω x) = 0) →
      C * lam * (∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * complexGradNormSq v x) +
        C * lam ^ 3 * (∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖v x‖ ^ 2) ≤
        ∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖complexLaplacian v x‖ ^ 2 := by
  obtain ⟨lam₀, hlam₀, C, hC, hreal⟩ := point_source_carleman_estimate_real hd hΩ hx₀ hβ
  refine ⟨lam₀, hlam₀, C, hC, fun lam hlam v hv hv_dir hv_neu ↦ ?_⟩
  let u₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (v y).re
  let u₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (v y).im
  have hu₁_cd : ContDiffOn ℝ 2 u₁ (closure Ω) := Complex.reCLM.contDiff.comp_contDiffOn hv
  have hu₂_cd : ContDiffOn ℝ 2 u₂ (closure Ω) := Complex.imCLM.contDiff.comp_contDiffOn hv
  have hu₁_dir : ∀ x ∈ frontier Ω, u₁ x = 0 := fun x hx ↦ by simp [u₁, hv_dir x hx]
  have hu₂_dir : ∀ x ∈ frontier Ω, u₂ x = 0 := fun x hx ↦ by simp [u₂, hv_dir x hx]
  have hu₁_neu : ∀ x ∈ frontier Ω,
      fderivWithin ℝ u₁ (closure Ω) x (intrinsicOutwardNormal Ω x) = 0 := fun x hx ↦ by
    have hv_d := ((hv x (frontier_subset_closure hx)).differentiableWithinAt (by norm_num))
    have hre_f := (Complex.reCLM.hasFDerivAt.comp_hasFDerivWithinAt x hv_d.hasFDerivWithinAt)
      |>.fderivWithin (IsC11Domain.uniqueDiffOn_closure hΩ x (frontier_subset_closure hx))
    change fderivWithin ℝ (⇑Complex.reCLM ∘ v) (closure Ω) x (intrinsicOutwardNormal Ω x) = 0
    rw [hre_f, ContinuousLinearMap.comp_apply, hv_neu x hx, map_zero]
  have hu₂_neu : ∀ x ∈ frontier Ω,
      fderivWithin ℝ u₂ (closure Ω) x (intrinsicOutwardNormal Ω x) = 0 := fun x hx ↦ by
    have hv_d := ((hv x (frontier_subset_closure hx)).differentiableWithinAt (by norm_num))
    have him_f := (Complex.imCLM.hasFDerivAt.comp_hasFDerivWithinAt x hv_d.hasFDerivWithinAt)
      |>.fderivWithin (IsC11Domain.uniqueDiffOn_closure hΩ x (frontier_subset_closure hx))
    change fderivWithin ℝ (⇑Complex.imCLM ∘ v) (closure Ω) x (intrinsicOutwardNormal Ω x) = 0
    rw [him_f, ContinuousLinearMap.comp_apply, hv_neu x hx, map_zero]
  have h1 := hreal lam hlam u₁ hu₁_cd hu₁_dir hu₁_neu
  have h2 := hreal lam hlam u₂ hu₂_cd hu₂_dir hu₂_neu
  have hgrad_split :
      ∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * complexGradNormSq v x =
        (∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖gradient u₁ x‖ ^ 2) +
          ∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖gradient u₂ x‖ ^ 2 := by
    rw [← integral_add (integrableOn_pointSourceCarlemanWeight_gradient_sq hΩ hx₀ lam β hu₁_cd)
      (integrableOn_pointSourceCarlemanWeight_gradient_sq hΩ hx₀ lam β hu₂_cd)]
    refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ ?_
    have hvd := ((hv.mono subset_closure).contDiffAt (hΩ.isOpen.mem_nhds hx)).differentiableAt
      (by norm_num)
    change _ = pointSourceCarlemanWeight x₀ lam β x * ‖gradient u₁ x‖ ^ 2 +
      pointSourceCarlemanWeight x₀ lam β x * ‖gradient u₂ x‖ ^ 2
    rw [complexGradNormSq_eq_add_norm_gradient_sq hvd, mul_add]
  have hval_split :
      ∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖v x‖ ^ 2 =
        (∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖u₁ x‖ ^ 2) +
          ∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖u₂ x‖ ^ 2 := by
    rw [← integral_add (integrableOn_pointSourceCarlemanWeight_norm_sq hΩ hx₀ lam β hu₁_cd)
      (integrableOn_pointSourceCarlemanWeight_norm_sq hΩ hx₀ lam β hu₂_cd)]
    refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ ?_
    change _ = pointSourceCarlemanWeight x₀ lam β x * ‖u₁ x‖ ^ 2 +
      pointSourceCarlemanWeight x₀ lam β x * ‖u₂ x‖ ^ 2
    rw [Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]; ring
  have hlap_split :
      ∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖complexLaplacian v x‖ ^ 2 =
        (∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖Δ u₁ x‖ ^ 2) +
          ∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖Δ u₂ x‖ ^ 2 := by
    rw [← integral_add (integrableOn_pointSourceCarlemanWeight_laplacian_sq hΩ hx₀ lam β hu₁_cd)
      (integrableOn_pointSourceCarlemanWeight_laplacian_sq hΩ hx₀ lam β hu₂_cd)]
    refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ ?_
    rw [norm_complexLaplacian_sq, mul_add]
  have hsum :
      C * lam * ((∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖gradient u₁ x‖ ^ 2) +
          ∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖gradient u₂ x‖ ^ 2) +
        C * lam ^ 3 * ((∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖u₁ x‖ ^ 2) +
          ∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖u₂ x‖ ^ 2) ≤
      (∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖Δ u₁ x‖ ^ 2) +
        ∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖Δ u₂ x‖ ^ 2 := by
    rw [mul_add, mul_add]
    linarith [h1, h2]
  rwa [← hgrad_split, ← hval_split, ← hlap_split] at hsum

end CarlemanEstimate

/-! ### Section 5: Radial bubble witness and boundary-condition sharpness -/

section Witnesses

variable {d : ℕ}

private lemma setIntegral_pos_of_nonneg_of_continuousOn_open_ball
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {y : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hr : 0 < r) (hf_int : IntegrableOn f (ball (0 : EuclideanSpace ℝ (Fin d)) 1) volume)
    (hf_nn : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, 0 ≤ f x)
    (hsub : ball y r ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hf_cont : ContinuousAt f y) (hfy : 0 < f y) :
    0 < ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1, f x := by
  have hlt := Metric.tendsto_nhds.mp hf_cont.tendsto (f y / 2) (half_pos hfy)
  rw [Metric.eventually_nhds_iff] at hlt
  obtain ⟨δ, hδ_pos, hδ⟩ := hlt
  let ρ : ℝ := min r δ
  have hρ_pos : 0 < ρ := lt_min hr hδ_pos
  have hball_sub : ball y ρ ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    (ball_subset_ball (min_le_left _ _)).trans hsub
  have hpos_on : ∀ x ∈ ball y ρ, 0 < f x := fun x hx ↦ by
    have hd := hδ (mem_ball.mp hx |>.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' isOpen_ball.measurableSet).mpr (Eventually.of_forall hf_nn)) hf_int]
  have hsub_supp : ball y ρ ⊆ Function.support f ∩ ball (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    fun x hx ↦ ⟨Function.mem_support.mpr (hpos_on x hx).ne', hball_sub hx⟩
  exact lt_of_lt_of_le (isOpen_ball.measure_pos volume ⟨y, mem_ball_self hρ_pos⟩)
    (measure_mono hsub_supp)

/-- The radial bubble `v(x) = (1 - ‖x‖^2)^2` is `C^2` on `closure (ball 0 1)`. -/
theorem contDiffOn_radial_bubble_unitBall :
    ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 - ‖x‖ ^ 2) ^ 2)
      (closure (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) :=
  (((((contDiff_const (c := (1 : ℝ))).sub (contDiff_id.norm_sq ℝ)).pow 2 :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 - ‖x‖ ^ 2) ^ 2))).contDiffOn)

/-- The radial bubble `v(x) = (1 - ‖x‖^2)^2` vanishes with its full boundary Fréchet derivative
(and hence normal derivative) on `frontier (ball 0 1)`. -/
theorem radial_bubble_vanishes_on_frontier_unitBall (hd : 0 < d) :
    let Ω : Set (EuclideanSpace ℝ (Fin d)) := ball 0 1
    let v : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (1 - ‖x‖ ^ 2) ^ 2
    (∀ x ∈ frontier Ω, v x = 0) ∧
      (∀ x ∈ frontier Ω, fderivWithin ℝ v (closure Ω) x (intrinsicOutwardNormal Ω x) = 0) := by
  intro Ω v
  have hnorm : ∀ x ∈ frontier Ω, ‖x‖ = 1 := fun x hx ↦ by
    simpa [Ω, frontier_ball_eq_sphere (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one, mem_sphere,
      dist_zero_right] using hx
  refine ⟨fun x hx ↦ by simp [v, hnorm x hx], fun x hx ↦ ?_⟩
  have hUD := IsC11Domain.uniqueDiffOn_closure
    (isC11Domain_ball hd (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one) x (frontier_subset_closure hx)
  have hfd_at : HasFDerivAt v ((-4 * (1 - ‖x‖ ^ 2)) • innerSL ℝ x) x := by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 - ‖y‖ ^ 2)
        ((-2 : ℝ) • innerSL ℝ x) x := by
      simpa [neg_smul] using ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub 1).congr_fderiv
        (by ext u; simp)
    simpa [pow_one] using (h1.pow 2).congr_fderiv (by ext u; simp; ring)
  rw [hfd_at.hasFDerivWithinAt.fderivWithin hUD]
  simp [hnorm x hx]

/-- Strict positivity of the weighted `L²` integral of the radial bubble `v(x) = (1 - ‖x‖^2)^2`
on `ball (0 : EuclideanSpace ℝ (Fin d)) 1` for every `x₀ ∉ closure (ball 0 1)` and `lam, β ∈ ℝ`. -/
theorem radial_bubble_weighted_integral_pos
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure (ball (0 : EuclideanSpace ℝ (Fin d)) 1))
    (lam β : ℝ) :
    0 < ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      pointSourceCarlemanWeight x₀ lam β x * ‖((1 - ‖x‖ ^ 2) ^ 2 : ℝ)‖ ^ 2 := by
  let Ω : Set (EuclideanSpace ℝ (Fin d)) := ball 0 1
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    pointSourceCarlemanWeight x₀ lam β x * ‖((1 - ‖x‖ ^ 2) ^ 2 : ℝ)‖ ^ 2
  have hcont_cl : ContinuousOn f (closure Ω) :=
    (continuousOn_pointSourceCarlemanWeight hx₀ lam β).mul
      (((((contDiff_const (c := (1 : ℝ))).sub
        (contDiff_id.norm_sq ℝ (n := (2 : ℕ)))).pow 2).continuous.norm.pow 2).continuousOn)
  have hf_int : IntegrableOn f Ω volume :=
    (hcont_cl.integrableOn_compact isBounded_ball.isCompact_closure).mono_set subset_closure
  have hf_at0 : ContinuousAt f 0 :=
    (hcont_cl.mono subset_closure).continuousAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  exact setIntegral_pos_of_nonneg_of_continuousOn_open_ball zero_lt_one hf_int
    (fun x _ ↦ mul_nonneg (pointSourceCarlemanWeight_pos x₀ lam β x).le (sq_nonneg _))
    Subset.rfl hf_at0 (by simpa [f] using pointSourceCarlemanWeight_pos x₀ lam β 0)

/-- Non-vacuity witness: on `Ω = ball 0 1` (`d ≥ 1`), the radial bubble `v(x) = (1 - ‖x‖^2)^2`
satisfies all regularity and homogeneous Cauchy data hypotheses of the point-source Carleman
estimate, with strictly positive weighted `L²` mass for every `x₀ ∉ closure (ball 0 1)` and
`lam, β ∈ ℝ`. -/
private theorem radial_bubble_carleman_witness (hd : 0 < d) :
    let Ω : Set (EuclideanSpace ℝ (Fin d)) := ball 0 1
    let v : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (1 - ‖x‖ ^ 2) ^ 2
    ContDiffOn ℝ 2 v (closure Ω) ∧
      (∀ x ∈ frontier Ω, v x = 0) ∧
      (∀ x ∈ frontier Ω, fderivWithin ℝ v (closure Ω) x (intrinsicOutwardNormal Ω x) = 0) ∧
      (∀ x₀ ∉ closure Ω, ∀ lam β : ℝ,
        0 < ∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖v x‖ ^ 2) :=
  ⟨contDiffOn_radial_bubble_unitBall,
    (radial_bubble_vanishes_on_frontier_unitBall hd).1,
    (radial_bubble_vanishes_on_frontier_unitBall hd).2,
    fun _ hx₀ lam β ↦ radial_bubble_weighted_integral_pos hx₀ lam β⟩

/-- Boundary-condition sharpness witness 1: the constant harmonic function `v₁(x) = 1` on
`ball 0 1` (`d ≥ 1`) satisfies `Δ v₁ = 0` and vanishing normal derivative on `frontier (ball 0 1)`,
yet violates the Carleman inequality for every `C > 0`, `lam > 0`, `x₀ ∉ closure (ball 0 1)`,
and `β ∈ ℝ`. -/
theorem not_carleman_ineq_const_one_unitBall (hd : 0 < d)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure (ball (0 : EuclideanSpace ℝ (Fin d)) 1))
    (β : ℝ) {C lam : ℝ} (hC : 0 < C) (hlam : 0 < lam) :
    let Ω : Set (EuclideanSpace ℝ (Fin d)) := ball 0 1
    let v₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 1
    (∀ x, Δ v₁ x = 0) ∧
      (∀ x ∈ frontier Ω, fderivWithin ℝ v₁ (closure Ω) x (intrinsicOutwardNormal Ω x) = 0) ∧
      ¬ (C * lam * (∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖gradient v₁ x‖ ^ 2) +
          C * lam ^ 3 * (∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖v₁ x‖ ^ 2) ≤
          ∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖Δ v₁ x‖ ^ 2) := by
  intro Ω v₁
  have hv₁_lap : ∀ x, Δ v₁ x = 0 := fun x ↦ by simp [v₁]
  have hv₁_neu : ∀ x ∈ frontier Ω,
      fderivWithin ℝ v₁ (closure Ω) x (intrinsicOutwardNormal Ω x) = 0 := fun x hx ↦ by
    have hUD := IsC11Domain.uniqueDiffOn_closure
      (isC11Domain_ball hd (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one)
      x (frontier_subset_closure hx)
    rw [(hasFDerivAt_const (1 : ℝ) x).hasFDerivWithinAt.fderivWithin hUD]; simp
  refine ⟨hv₁_lap, hv₁_neu, fun hle ↦ ?_⟩
  have hRHS : ∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖Δ v₁ x‖ ^ 2 = 0 := by simp [hv₁_lap]
  have hgrad_nn : 0 ≤ C * lam *
      (∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖gradient v₁ x‖ ^ 2) :=
    mul_nonneg (mul_pos hC hlam).le
      (setIntegral_nonneg isOpen_ball.measurableSet fun x _ ↦
        mul_nonneg (pointSourceCarlemanWeight_pos x₀ lam β x).le (sq_nonneg _))
  have hcont_f : ContinuousOn (fun x ↦ pointSourceCarlemanWeight x₀ lam β x * ‖v₁ x‖ ^ 2)
      (closure Ω) :=
    (continuousOn_pointSourceCarlemanWeight hx₀ lam β).mul
      (by simpa [v₁] using (continuousOn_const (c := (1 : ℝ)) :
        ContinuousOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) (closure Ω)))
  have hf_int : IntegrableOn (fun x ↦ pointSourceCarlemanWeight x₀ lam β x * ‖v₁ x‖ ^ 2)
      Ω volume :=
    (hcont_f.integrableOn_compact isBounded_ball.isCompact_closure).mono_set subset_closure
  have hf_at0 : ContinuousAt (fun x ↦ pointSourceCarlemanWeight x₀ lam β x * ‖v₁ x‖ ^ 2) 0 :=
    (hcont_f.mono subset_closure).continuousAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  have hval_pos : 0 < ∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖v₁ x‖ ^ 2 :=
    setIntegral_pos_of_nonneg_of_continuousOn_open_ball zero_lt_one hf_int
      (fun x _ ↦ mul_nonneg (pointSourceCarlemanWeight_pos x₀ lam β x).le (sq_nonneg _))
      Subset.rfl hf_at0 (by simpa [v₁] using pointSourceCarlemanWeight_pos x₀ lam β 0)
  have hterm_pos : 0 < C * lam ^ 3 *
      (∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖v₁ x‖ ^ 2) :=
    mul_pos (mul_pos hC (pow_pos hlam 3)) hval_pos
  have hsum_pos : 0 <
      C * lam * (∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖gradient v₁ x‖ ^ 2) +
        C * lam ^ 3 * (∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖v₁ x‖ ^ 2) :=
    add_pos_of_nonneg_of_pos hgrad_nn hterm_pos
  exact hsum_pos.not_ge (hle.trans hRHS.le)

/-- Boundary-condition sharpness witness 2: the coordinate harmonic function `v₂(x) = x ⟨0, hd⟩`
on `ball 0 1` (`d ≥ 1`) satisfies `Δ v₂ = 0`, yet violates the Carleman inequality for every
`C > 0`, `lam > 0`, `x₀ ∉ closure (ball 0 1)`, and `β ∈ ℝ`. -/
theorem not_carleman_ineq_coord_unitBall (hd : 0 < d)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure (ball (0 : EuclideanSpace ℝ (Fin d)) 1))
    (β : ℝ) {C lam : ℝ} (hC : 0 < C) (hlam : 0 < lam) :
    let Ω : Set (EuclideanSpace ℝ (Fin d)) := ball 0 1
    let v₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ x ⟨0, hd⟩
    (∀ x, Δ v₂ x = 0) ∧
      ¬ (C * lam * (∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖gradient v₂ x‖ ^ 2) +
          C * lam ^ 3 * (∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖v₂ x‖ ^ 2) ≤
          ∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖Δ v₂ x‖ ^ 2) := by
  intro Ω v₂
  let p0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hd⟩
  have hv₂_lap : ∀ x, Δ v₂ x = 0 := fun x ↦ by
    have h2 : fderiv ℝ (fderiv ℝ v₂) x = 0 := by
      have : fderiv ℝ v₂ = fun _ ↦ p0 := funext fun _ ↦ p0.fderiv
      rw [this]; exact fderiv_const_apply p0
    rw [TauCeti.laplacian_eq_traceL, h2, map_zero]
  refine ⟨hv₂_lap, fun hle ↦ ?_⟩
  have hRHS : ∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖Δ v₂ x‖ ^ 2 = 0 := by simp [hv₂_lap]
  have hgrad_nn : 0 ≤ C * lam *
      (∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖gradient v₂ x‖ ^ 2) :=
    mul_nonneg (mul_pos hC hlam).le
      (setIntegral_nonneg isOpen_ball.measurableSet fun x _ ↦
        mul_nonneg (pointSourceCarlemanWeight_pos x₀ lam β x).le (sq_nonneg _))
  let y₀ : EuclideanSpace ℝ (Fin d) := (3 / 4 : ℝ) • EuclideanSpace.single ⟨0, hd⟩ 1
  have hy₀_norm : ‖y₀‖ = 3 / 4 := by
    simp [y₀, norm_smul, PiLp.norm_single, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 4)]
  have hsub : ball y₀ (1 / 4) ⊆ Ω := fun z hz ↦ by
    rw [mem_ball, dist_zero_right]
    have hzy : ‖z - y₀‖ < 1 / 4 := by simpa [mem_ball, dist_eq_norm] using hz
    have htri : ‖z‖ ≤ ‖z - y₀‖ + ‖y₀‖ := by simpa using norm_add_le (z - y₀) y₀
    linarith
  have hcont_f : ContinuousOn (fun x ↦ pointSourceCarlemanWeight x₀ lam β x * ‖v₂ x‖ ^ 2)
      (closure Ω) :=
    (continuousOn_pointSourceCarlemanWeight hx₀ lam β).mul (p0.continuous.norm.pow 2).continuousOn
  have hf_int : IntegrableOn (fun x ↦ pointSourceCarlemanWeight x₀ lam β x * ‖v₂ x‖ ^ 2)
      Ω volume :=
    (hcont_f.integrableOn_compact isBounded_ball.isCompact_closure).mono_set subset_closure
  have hf_at : ContinuousAt (fun x ↦ pointSourceCarlemanWeight x₀ lam β x * ‖v₂ x‖ ^ 2) y₀ :=
    (hcont_f.mono subset_closure).continuousAt (isOpen_ball.mem_nhds (hsub (mem_ball_self
      (by norm_num))))
  have hfy : 0 < pointSourceCarlemanWeight x₀ lam β y₀ * ‖v₂ y₀‖ ^ 2 := by
    have hv₂_y₀ : v₂ y₀ = 3 / 4 := by simp [v₂, y₀]
    have hnorm_y₀_0 : ‖v₂ y₀‖ = 3 / 4 := by
      rw [hv₂_y₀, Real.norm_of_nonneg (by positivity)]
    have hw_pos := pointSourceCarlemanWeight_pos x₀ lam β y₀
    rw [hnorm_y₀_0]; positivity
  have hval_pos : 0 < ∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖v₂ x‖ ^ 2 :=
    setIntegral_pos_of_nonneg_of_continuousOn_open_ball (by norm_num) hf_int
      (fun x _ ↦ mul_nonneg (pointSourceCarlemanWeight_pos x₀ lam β x).le (sq_nonneg _))
      hsub hf_at hfy
  have hterm_pos : 0 < C * lam ^ 3 *
      (∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖v₂ x‖ ^ 2) :=
    mul_pos (mul_pos hC (pow_pos hlam 3)) hval_pos
  have hsum_pos : 0 <
      C * lam * (∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖gradient v₂ x‖ ^ 2) +
        C * lam ^ 3 * (∫ x in Ω, pointSourceCarlemanWeight x₀ lam β x * ‖v₂ x‖ ^ 2) :=
    add_pos_of_nonneg_of_pos hgrad_nn hterm_pos
  exact hsum_pos.not_ge (hle.trans hRHS.le)

end Witnesses

end PaperLib.EllipticCarleman
