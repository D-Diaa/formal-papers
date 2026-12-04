/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Topology.VectorBundle.Riemannian
import TauCeti.Geometry.Manifold.Flow.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Global Extremum and Quadratic Gradient Bounds from Collinear Gradient Norm

On a complete, connected, boundaryless smooth Riemannian manifold $(M, g)$, suppose
$f \in C^\infty(M)$ satisfies a collinear gradient-norm identity
$$
  \nabla\bigl(\|\nabla f\|_g^2\bigr)(x) = \kappa(x)\,\nabla f(x)
$$
for a smooth proportionality factor $\kappa \in C^\infty(M)$ bounded uniformly away from zero.
Flowing forward along $-\nabla f$ (when $0 < \kappa_1 \le \kappa \le \kappa_2$) shows that every
downward gradient trajectory converges exponentially in $(M, g)$ to a critical point of $f$ at
which $\mathrm{Hess}\,f \ge 0$, that $\lim_{t \to \infty} f(\Phi_t(x))$ is locally constant and
hence globally constant on connected $M$, and therefore that $f$ attains a global minimum
$x_0 \in M$ satisfying
$$
  \kappa_1\bigl(f(x) - f(x_0)\bigr) \le \|\nabla f(x)\|_g^2 \le \kappa_2\bigl(f(x) - f(x_0)\bigr)
$$
everywhere on $M$ and is unbounded above whenever $f$ is nonconstant. Dualizing via $-f$ yields
the corresponding global maximum, unboundedness below, and two-sided gradient bounds when
$-\kappa_2 \le \kappa \le -\kappa_1 < 0$.

## Main declarations

- `Manifold.isMinOn_and_norm_mgradient_sq_bounds_of_mgradient_norm_sq_eq_smul`:
  global minimum, unboundedness above, and two-sided quadratic gradient bounds when
  $0 < \kappa_1 \le \kappa \le \kappa_2$.
- `Manifold.isMaxOn_and_norm_mgradient_sq_bounds_of_mgradient_norm_sq_eq_smul`:
  global maximum, unboundedness below, and two-sided quadratic gradient bounds when
  $-\kappa_2 \le \kappa \le -\kappa_1 < 0$.
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Metric Module Set
  TopologicalSpace
open scoped Bundle ContDiff EuclideanSpace InnerProductSpace Manifold RealInnerProductSpace
  TauCeti Topology

namespace Manifold

open TauCeti TauCeti.Manifold

section CollinearGradientEstimates

private theorem le_of_hasDerivAt_nonneg {g g' : ℝ → ℝ} {a c : ℝ} (hac : a ≤ c)
    (hg_cont : ContinuousOn g (Icc a c))
    (hg_deriv : ∀ t ∈ Ioo a c, HasDerivAt g (g' t) t)
    (hg_nn : ∀ t ∈ Ioo a c, 0 ≤ g' t) : g a ≤ g c := by
  rcases hac.eq_or_lt with rfl | hlt
  · exact le_rfl
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt hg_cont hg_deriv
    have h0 := hg_nn ξ hξ
    rw [hslope, le_div_iff₀ (sub_pos.mpr hlt), zero_mul] at h0
    linarith

private theorem le_of_hasDerivAt_nonpos {g g' : ℝ → ℝ} {a c : ℝ} (hac : a ≤ c)
    (hg_cont : ContinuousOn g (Icc a c))
    (hg_deriv : ∀ t ∈ Ioo a c, HasDerivAt g (g' t) t)
    (hg_np : ∀ t ∈ Ioo a c, g' t ≤ 0) : g c ≤ g a := by
  have h := le_of_hasDerivAt_nonneg (g := fun t ↦ -g t) hac hg_cont.neg
    (fun t ht ↦ (hg_deriv t ht).neg) (fun t ht ↦ neg_nonneg.mpr (hg_np t ht))
  linarith

private theorem dist_flowOf_le_of_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (x : M) {u w : ℝ} (huw : u ≤ w) (hsub : Icc u w ⊆ {t | (t, x) ∈ flowDomain V})
    {g ψ : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc u w))
    (hg_le : ∀ t ∈ Icc u w, ‖V (flowOf V t x)‖ ≤ g t)
    (hψ_deriv : ∀ t ∈ Icc u w, HasDerivAt ψ (g t) t) :
    dist (flowOf V u x) (flowOf V w x) ≤ ψ w - ψ u := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hV1 : CMDiff 1 (T% V) := hV.of_le (by simp)
  set D : Set ℝ := {t | (t, x) ∈ flowDomain V}
  have hD_open : IsOpen D := by
    have heq : D = maximalIntegralCurveInterval V x := by ext t; exact mem_flowDomain
    rw [heq]
    exact isOpen_maximalIntegralCurveInterval
  set γ : ℝ → M := fun t ↦ flowOf V t x
  have hγ1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ D :=
    (contMDiffOn_flowOf (n := 1) le_rfl hV1).comp
      ((contMDiff_id (I := 𝓘(ℝ, ℝ))).prodMk contMDiff_const).contMDiffOn (fun t ht ↦ ht)
  have hlen : Manifold.pathELength I γ u w =
      ENNReal.ofReal (∫ t in u..w, ‖curveVelocityWithin I γ D t‖) :=
    hγ1.pathELength_eq_ofReal_integral_norm_curveVelocityWithin hsub
  have hint_vel : IntervalIntegrable (fun t ↦ ‖curveVelocityWithin I γ D t‖) volume u w :=
    ((hγ1.continuousOn_norm_curveVelocityWithin hD_open.uniqueMDiffOn).mono
      (by rwa [Set.uIcc_of_le huw])).intervalIntegrable
  have hle_pt : ∀ t ∈ Icc u w, ‖curveVelocityWithin I γ D t‖ ≤ g t := fun t ht ↦ by
    have htD : t ∈ D := hsub ht
    rw [curveVelocityWithin_eq_of_hasMFDerivWithinAt
      ((isMIntegralCurveOn_flowOf hV1 x) t htD) (hD_open.uniqueDiffOn t htD)]
    exact hg_le t ht
  have hint_rhs : IntervalIntegrable g volume u w :=
    (hg_cont.mono (by rw [Set.uIcc_of_le huw])).intervalIntegrable
  have hint_le : ∫ t in u..w, ‖curveVelocityWithin I γ D t‖ ≤ ∫ t in u..w, g t :=
    intervalIntegral.integral_mono_on huw hint_vel hint_rhs hle_pt
  have hftc : ∫ t in u..w, g t = ψ w - ψ u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hψ_deriv t (by simpa [huw] using ht))
      hint_rhs
  have hdist : dist (γ u) (γ w) ≤ (Manifold.pathELength I γ u w).toReal :=
    TauCeti.IsRiemannianManifold.dist_le_toReal_pathELength (I := I)
      (hγ1.mono hsub) rfl rfl huw (by rw [hlen]; exact ENNReal.ofReal_ne_top)
  rw [hlen, ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg huw
    fun _ _ ↦ norm_nonneg _)] at hdist
  linarith

private theorem hessian_self_nonneg_of_mgradient_norm_sq_eq_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {f κ : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hκ : ContMDiff I 𝓘(ℝ) ∞ κ)
    (hgrad_sq : ∀ x : M, mgradient I (fun y ↦ ‖mgradient I f y‖ ^ 2) x = κ x • mgradient I f x)
    {z₀ : M} (hz₀ : mgradient I f z₀ = 0) (hκz₀ : 0 < κ z₀) (u : TangentSpace I z₀) :
    0 ≤ hessian I f z₀ u u := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  set cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  let G : Π y : M, TangentSpace I y := mgradient I f
  let N : M → ℝ := fun y ↦ ‖mgradient I f y‖ ^ 2
  have hG_sm : CMDiff ∞ (T% G) := contMDiff_mgradient (n := ∞) hf
  have hN_eq : N = fun y ↦ inner ℝ (G y) (G y) :=
    funext fun y ↦ (real_inner_self_eq_norm_sq _).symm
  have hN_sm : ContMDiff I 𝓘(ℝ) ∞ N := contMDiff_norm_sq_mgradient (n := ∞) hf
  have hGN_sm : CMDiff ∞ (T% (mgradient I N)) := contMDiff_mgradient (n := ∞) hN_sm
  have hcov_N : cov (mgradient I N) z₀ u = κ z₀ • cov G z₀ u := by
    have heq := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hGN_sm.mdifferentiable (by simp) z₀)
      ((hκ.mdifferentiable (by simp) z₀).smul_section (hG_sm.mdifferentiable (by simp) z₀))
      Filter.univ_mem (Eventually.of_forall hgrad_sq)
    rw [DFunLike.congr_fun heq u,
      cov.covariantDerivative_smul_section_apply (hκ.mdifferentiable (by simp) z₀)
        (hG_sm.mdifferentiable (by simp) z₀) u]
    have hGz₀ : G z₀ = 0 := hz₀
    rw [hGz₀, smul_zero, add_zero]
  have hhess_N : hessian I N z₀ u u = κ z₀ * hessian I f z₀ u u := by
    rw [hessian_def, hcov_N, real_inner_smul_left, ← hessian_def]
  obtain ⟨U, hU_sm, hUz₀⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  let φ₁ : M → ℝ := fun y ↦ inner ℝ (mgradient I N y) (U y)
  let φ₂ : M → ℝ := fun y ↦ 2 * inner ℝ (cov G y (U y)) (G y)
  have hφ_eq : φ₁ = φ₂ := funext fun y ↦ by
    dsimp only [φ₁, φ₂]
    rw [inner_mgradient, hN_eq]
    have hm := hmc.mvfderiv_inner_eq (FiberBundle.extend E (U y))
      (hG_sm.mdifferentiable (by simp) y) (hG_sm.mdifferentiable (by simp) y)
    simp only [FiberBundle.extend_apply_self] at hm
    rw [hm, real_inner_comm (G y) (cov G y (U y))]
    ring
  have hd₁ : mvfderiv I φ₁ z₀ u = hessian I N z₀ u u := by
    have hm := hmc.mvfderiv_inner_eq (FiberBundle.extend E u)
      (hGN_sm.mdifferentiable (by simp) z₀) (hU_sm.mdifferentiable (by simp) z₀)
    simp only [FiberBundle.extend_apply_self] at hm
    have hGNz₀ : mgradient I N z₀ = 0 := by rw [hgrad_sq z₀, hz₀, smul_zero]
    dsimp only [φ₁]
    rw [hm, hGNz₀, inner_zero_left, add_zero, hUz₀, ← hessian_def]
  have hd₂ : mvfderiv I φ₂ z₀ u = 2 * ‖cov G z₀ u‖ ^ 2 := by
    let CG : Π y : M, TangentSpace I y := fun y ↦ cov G y (U y)
    have hCG_sm : CMDiff ∞ (T% CG) := cov.contMDiff_apply hU_sm hG_sm
    have hinn_sm : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (CG y) (G y)) :=
      ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
        (v := CG) (w := G) hCG_sm hG_sm
    have hinn_diff : MDiffAt (fun y ↦ inner ℝ (CG y) (G y)) z₀ :=
      hinn_sm.mdifferentiable (by simp) z₀
    have hm := hmc.mvfderiv_inner_eq (FiberBundle.extend E u)
      (hCG_sm.mdifferentiable (by simp) z₀) (hG_sm.mdifferentiable (by simp) z₀)
    simp only [FiberBundle.extend_apply_self] at hm
    have hmul := DFunLike.congr_fun
      (mvfderiv_fun_mul (mdifferentiableAt_const (c := (2 : ℝ))) hinn_diff) u
    change mvfderiv I φ₂ z₀ u = _ at hmul
    rw [hmul]
    simp only [_root_.add_apply, _root_.smul_apply, mvfderiv_const, _root_.zero_apply, mul_zero,
      smul_eq_mul, hm]
    have hGz₀ : G z₀ = 0 := hz₀
    dsimp only [CG]
    rw [hGz₀, inner_zero_right, zero_add, add_zero, hUz₀, real_inner_self_eq_norm_sq]
  have heq_val : κ z₀ * hessian I f z₀ u u = 2 * ‖cov G z₀ u‖ ^ 2 := by
    rw [← hhess_N, ← hd₁, hφ_eq, hd₂]
  have hnn : 0 ≤ κ z₀ * hessian I f z₀ u u := by rw [heq_val]; positivity
  exact nonneg_of_mul_nonneg_right hnn hκz₀

private theorem quadratic_first_order_approx {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {r : ℝ} (hr : 0 < r) (hg : ContDiffOn ℝ 2 g (Metric.ball 0 (2 * r))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ η₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r,
      ∀ η₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r,
        |g η₁ - g η₂| ≤ ‖fderiv ℝ g η₂‖ * ‖η₁ - η₂‖ + K * ‖η₁ - η₂‖ ^ 2 := by
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ Metric.ball 0 (2 * r) :=
    fun w hw ↦ by
      rw [Metric.mem_ball]
      exact lt_of_le_of_lt (Metric.mem_closedBall.mp hw) (by linarith)
  have hd1_on : ContDiffOn ℝ 1 (fderiv ℝ g) (Metric.ball 0 (2 * r)) :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) Metric.isOpen_ball).mp hg).2.2
  have hd2_cont : ContinuousOn (fun w ↦ ‖fderiv ℝ (fderiv ℝ g) w‖) (Metric.closedBall 0 r) :=
    (((contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) Metric.isOpen_ball).mp hd1_on
      ).2.2.continuousOn.norm).mono hsub
  obtain ⟨w_max, _, hw_max⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r
    ).exists_isMaxOn ⟨0, Metric.mem_closedBall_self hr.le⟩ hd2_cont
  set K : ℝ := ‖fderiv ℝ (fderiv ℝ g) w_max‖
  refine ⟨K, norm_nonneg _, fun η₁ hη₁ η₂ hη₂ ↦ ?_⟩
  let v := η₁ - η₂
  have hseg_mem : ∀ t ∈ Icc (0 : ℝ) 1, η₂ + t • v ∈ Metric.closedBall 0 r := fun t ht ↦ by
    have hconv := convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) r hη₂ hη₁
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    simpa [v, smul_sub, sub_smul, one_smul, add_sub, add_comm, add_left_comm] using hconv
  have hd1_diff : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ g (η₂ + t • v) - fderiv ℝ g η₂‖ ≤ K * (t * ‖v‖) := fun t ht ↦ by
    have hlip := (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) r
      ).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦ (hd1_on.contDiffAt (Metric.isOpen_ball.mem_nhds (hsub hw))).differentiableAt
        one_ne_zero)
      (fun w hw ↦ hw_max hw) hη₂ (hseg_mem t ht)
    simpa [norm_smul, Real.norm_of_nonneg ht.1] using hlip
  let φ : ℝ → ℝ := fun t ↦ g (η₂ + t • v) - fderiv ℝ g η₂ (t • v)
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt φ ((fderiv ℝ g (η₂ + t • v) - fderiv ℝ g η₂) v) (Icc 0 1) t := fun t ht ↦ by
    have hmem_ball : η₂ + t • v ∈ Metric.ball 0 (2 * r) := hsub (hseg_mem t ht)
    have hdg : DifferentiableAt ℝ g (η₂ + t • v) :=
      (hg.contDiffAt (Metric.isOpen_ball.mem_nhds hmem_ball)).differentiableAt (by simp)
    have hlin : HasDerivAt (fun s : ℝ ↦ η₂ + s • v) v t :=
      (((hasDerivAt_id' t).smul_const v).const_add η₂).congr_deriv (one_smul ℝ v)
    have h1 := hdg.hasFDerivAt.comp_hasDerivAt t hlin
    have h2 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ g η₂ (s • v)) (fderiv ℝ g η₂ v) t := by
      have heq : (fun s : ℝ ↦ fderiv ℝ g η₂ (s • v)) = fun s : ℝ ↦ s * fderiv ℝ g η₂ v :=
        funext fun s ↦ by rw [map_smul, smul_eq_mul]
      rw [heq]
      exact ((hasDerivAt_id' t).mul_const (fderiv ℝ g η₂ v)).congr_deriv (one_mul _)
    exact (h1.sub h2).hasDerivWithinAt
  have hφ_bd : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖(fderiv ℝ g (η₂ + t • v) - fderiv ℝ g η₂) v‖ ≤ K * ‖v‖ ^ 2 := fun t ht ↦ by
    have ht1 : t * ‖v‖ ≤ ‖v‖ := mul_le_of_le_one_left (norm_nonneg v) ht.2.le
    calc ‖(fderiv ℝ g (η₂ + t • v) - fderiv ℝ g η₂) v‖
        ≤ ‖fderiv ℝ g (η₂ + t • v) - fderiv ℝ g η₂‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
      _ ≤ (K * (t * ‖v‖)) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (hd1_diff t ⟨ht.1, ht.2.le⟩) (norm_nonneg v)
      _ ≤ (K * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht1 (norm_nonneg _)) (norm_nonneg v)
      _ = K * ‖v‖ ^ 2 := by ring
  have hseg := norm_image_sub_le_of_norm_deriv_le_segment_01' hφ_deriv hφ_bd
  simp only [φ, zero_smul, add_zero, map_zero, sub_zero, one_smul, show η₂ + v = η₁ by simp [v],
    Real.norm_eq_abs] at hseg
  have htri : |g η₁ - g η₂| ≤ |fderiv ℝ g η₂ v| + |g η₁ - fderiv ℝ g η₂ v - g η₂| := by
    have := abs_add_le (fderiv ℝ g η₂ v) (g η₁ - fderiv ℝ g η₂ v - g η₂)
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
  have hop : |fderiv ℝ g η₂ v| ≤ ‖fderiv ℝ g η₂‖ * ‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact (fderiv ℝ g η₂).le_opNorm v
  linarith

private theorem norm_sub_le_mul_exp_of_fderiv_inner_le {d : ℕ}
    {v_hat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {r κ₁ : ℝ}
    (hv_diff : ∀ ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r,
      DifferentiableAt ℝ v_hat ξ ∧ ∀ u, inner ℝ (fderiv ℝ v_hat ξ u) u ≤ (κ₁ / 8) * ‖u‖ ^ 2)
    {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ} (ht : 0 ≤ t)
    (hy_mem : ∀ s : ℝ, 0 ≤ s → y₁ s ∈ Metric.closedBall 0 r ∧ y₂ s ∈ Metric.closedBall 0 r)
    (hy_deriv : ∀ s : ℝ, 0 ≤ s →
      HasDerivAt y₁ (v_hat (y₁ s)) s ∧ HasDerivAt y₂ (v_hat (y₂ s)) s) :
    ‖y₁ t - y₂ t‖ ≤ ‖y₁ 0 - y₂ 0‖ * Real.exp ((κ₁ / 8) * t) := by
  let Δ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ y₁ s - y₂ s
  let φ : ℝ → ℝ := fun s ↦ Real.exp (-(κ₁ / 4) * s) * ‖Δ s‖ ^ 2
  let dφ : ℝ → ℝ := fun s ↦ -(κ₁ / 4) * Real.exp (-(κ₁ / 4) * s) * ‖Δ s‖ ^ 2 +
    Real.exp (-(κ₁ / 4) * s) * (2 * inner ℝ (Δ s) (v_hat (y₁ s) - v_hat (y₂ s)))
  have hφ_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivAt φ (dφ s) s ∧ dφ s ≤ 0 := fun s hs ↦ by
    obtain ⟨hd₁, hd₂⟩ := hy_deriv s hs
    have hdΔ : HasDerivAt Δ (v_hat (y₁ s) - v_hat (y₂ s)) s := hd₁.sub hd₂
    have hdsq : HasDerivAt (fun τ ↦ ‖Δ τ‖ ^ 2)
        (2 * inner ℝ (Δ s) (v_hat (y₁ s) - v_hat (y₂ s))) s := by
      have heq_sq : (fun τ ↦ ‖Δ τ‖ ^ 2) = fun τ ↦ inner ℝ (Δ τ) (Δ τ) :=
        funext fun τ ↦ (real_inner_self_eq_norm_sq _).symm
      rw [heq_sq]
      refine (hdΔ.inner ℝ hdΔ).congr_deriv ?_
      rw [real_inner_comm (v_hat (y₁ s) - v_hat (y₂ s)) (Δ s), two_mul]
    have hdexp : HasDerivAt (fun τ ↦ Real.exp (-(κ₁ / 4) * τ))
        (-(κ₁ / 4) * Real.exp (-(κ₁ / 4) * s)) s :=
      (((hasDerivAt_id' s).const_mul (-(κ₁ / 4))).exp).congr_deriv (by ring)
    refine ⟨hdexp.mul hdsq, ?_⟩
    obtain ⟨hy₁_cl, hy₂_cl⟩ := hy_mem s hs
    let h_seg : ℝ → ℝ := fun θ ↦ inner ℝ (v_hat (y₂ s + θ • Δ s)) (Δ s)
    have hseg_cl : ∀ θ ∈ Icc (0 : ℝ) 1, y₂ s + θ • Δ s ∈ Metric.closedBall 0 r := fun θ hθ ↦ by
      have hc := convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) r hy₂_cl hy₁_cl
        (sub_nonneg.mpr hθ.2) hθ.1 (sub_add_cancel 1 θ)
      simpa [Δ, smul_sub, sub_smul, one_smul, add_sub, add_comm, add_left_comm] using hc
    have hh_seg_deriv : ∀ θ ∈ Icc (0 : ℝ) 1,
        HasDerivAt h_seg (inner ℝ (fderiv ℝ v_hat (y₂ s + θ • Δ s) (Δ s)) (Δ s)) θ :=
      fun θ hθ ↦ by
        have hlin : HasDerivAt (fun τ : ℝ ↦ y₂ s + τ • Δ s) (Δ s) θ :=
          (((hasDerivAt_id' θ).smul_const (Δ s)).const_add (y₂ s)).congr_deriv (one_smul ℝ _)
        have hdv := (hv_diff _ (hseg_cl θ hθ)).1.hasFDerivAt.comp_hasDerivAt θ hlin
        exact (hdv.inner ℝ (hasDerivAt_const θ (Δ s))).congr_deriv (by simp)
    have hle_seg := le_of_hasDerivAt_nonpos
      (g := fun θ ↦ h_seg θ - ((κ₁ / 8) * ‖Δ s‖ ^ 2) * θ) zero_le_one
      (fun θ hθ ↦ ((hh_seg_deriv θ hθ).sub
        (((hasDerivAt_id' θ).const_mul ((κ₁ / 8) * ‖Δ s‖ ^ 2)).congr_deriv
          (mul_one _))).continuousAt.continuousWithinAt)
      (fun θ hθ ↦ (hh_seg_deriv θ ⟨hθ.1.le, hθ.2.le⟩).sub
        (((hasDerivAt_id' θ).const_mul ((κ₁ / 8) * ‖Δ s‖ ^ 2)).congr_deriv (mul_one _)))
      (fun θ hθ ↦ by
        have hb := (hv_diff _ (hseg_cl θ ⟨hθ.1.le, hθ.2.le⟩)).2 (Δ s)
        linarith)
    simp only [h_seg, zero_smul, add_zero, mul_zero, sub_zero, one_smul,
      show y₂ s + Δ s = y₁ s by simp [Δ], mul_one] at hle_seg
    have hinn : inner ℝ (Δ s) (v_hat (y₁ s) - v_hat (y₂ s)) ≤ (κ₁ / 8) * ‖Δ s‖ ^ 2 := by
      rw [real_inner_comm, inner_sub_left]
      linarith
    have hfac : dφ s = Real.exp (-(κ₁ / 4) * s) *
        (2 * inner ℝ (Δ s) (v_hat (y₁ s) - v_hat (y₂ s)) - (κ₁ / 4) * ‖Δ s‖ ^ 2) := by
      dsimp only [dφ]; ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hφ_le : φ t ≤ φ 0 := le_of_hasDerivAt_nonpos ht
    (fun s hs ↦ (hφ_deriv s hs.1).1.continuousAt.continuousWithinAt)
    (fun s hs ↦ (hφ_deriv s hs.1.le).1)
    (fun s hs ↦ (hφ_deriv s hs.1.le).2)
  dsimp only [φ, Δ] at hφ_le
  rw [mul_zero, Real.exp_zero, one_mul] at hφ_le
  have hm := mul_le_mul_of_nonneg_left hφ_le (Real.exp_pos ((κ₁ / 4) * t)).le
  have hL : Real.exp ((κ₁ / 4) * t) * (Real.exp (-(κ₁ / 4) * t) * ‖y₁ t - y₂ t‖ ^ 2) =
      ‖y₁ t - y₂ t‖ ^ 2 := by
    rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
  have hR : Real.exp ((κ₁ / 4) * t) * ‖y₁ 0 - y₂ 0‖ ^ 2 =
      (‖y₁ 0 - y₂ 0‖ * Real.exp ((κ₁ / 8) * t)) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by linarith)

private theorem eventually_tendsto_flow_eq_at_crit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {f κ : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hκ : ContMDiff I 𝓘(ℝ) ∞ κ)
    {κ₁ : ℝ} (hκ₁_pos : 0 < κ₁)
    (hgrad_sq : ∀ x : M, mgradient I (fun y ↦ ‖mgradient I f y‖ ^ 2) x = κ x • mgradient I f x)
    {v : Π x : M, TangentSpace I x} (hv_def : v = fun x ↦ -mgradient I f x)
    (hv_sm : CMDiff ∞ (T% v))
    (hdom : ∀ x : M, ∀ t : ℝ, 0 ≤ t → (t, x) ∈ flowDomain v)
    (hdecay : ∀ x : M, ∀ t : ℝ, 0 ≤ t →
      ‖mgradient I f (flowOf v t x)‖ ≤ ‖mgradient I f x‖ * Real.exp (-(κ₁ / 2) * t))
    (hdist : ∀ x : M, ∀ t : ℝ, 0 ≤ t → dist x (flowOf v t x) ≤ 2 * ‖mgradient I f x‖ / κ₁)
    {z₀ : M} (hz₀ : mgradient I f z₀ = 0) (hκz₀ : κ₁ ≤ κ z₀)
    {d : ℕ} (b₀ : OrthonormalBasis (Fin d) ℝ (TangentSpace I z₀)) :
    ∃ W ∈ 𝓝 z₀, ∀ x ∈ W, Tendsto (fun t ↦ f (flowOf v t x)) atTop (𝓝 (f z₀)) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hvz₀ : v z₀ = 0 := by rw [hv_def]; simp [hz₀]
  have hhess_nn : ∀ u : TangentSpace I z₀, 0 ≤ hessian I f z₀ u u :=
    hessian_self_nonneg_of_mgradient_norm_sq_eq_smul hf hκ hgrad_sq hz₀
      (hκ₁_pos.trans_le hκz₀)
  let B_lin : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] E :=
    b₀.repr.symm.toLinearEquiv.trans
      { toFun := fun w ↦ w
        invFun := fun w ↦ w
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  let B : EuclideanSpace ℝ (Fin d) ≃L[ℝ] E := B_lin.toContinuousLinearEquiv
  set e := trivializationAt E (TangentSpace I) z₀
  set x₀_e : E := extChartAt I z₀ z₀
  let Ψ : M → EuclideanSpace ℝ (Fin d) := fun x ↦ B.symm (extChartAt I z₀ x - x₀_e)
  let Ψ_inv : EuclideanSpace ℝ (Fin d) → M := fun ξ ↦ (extChartAt I z₀).symm (x₀_e + B ξ)
  let g_coord : M → E := fun x ↦ e.continuousLinearMapAt ℝ x (v x)
  let v_hat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun ξ ↦ B.symm (g_coord (Ψ_inv ξ))
  have hz₀_base : z₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) z₀
  have hx₀_tgt : x₀_e ∈ interior (extChartAt I z₀).target := by
    rw [← I.isInteriorPoint_iff]
    exact BoundarylessManifold.isInteriorPoint
  have hg_cd_e : ContDiffAt ℝ ∞ (g_coord ∘ (extChartAt I z₀).symm) x₀_e := by
    have hon := TauCeti.Manifold.contDiffOn_trivializationAt_extChartAt_symm (𝕜 := ℝ) (I := I)
      (n := ∞) v z₀ (V := Set.univ) hv_sm.contMDiffOn
    have hnhds : (extChartAt I z₀).target ∩ (extChartAt I z₀).symm ⁻¹' Set.univ ∈
        𝓝 x₀_e := by
      rw [Set.preimage_univ, Set.inter_univ]
      exact Filter.mem_of_superset (isOpen_interior.mem_nhds hx₀_tgt) interior_subset
    refine (hon.contDiffAt hnhds).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_interior.mem_nhds hx₀_tgt] with w hw
    have hwb : (extChartAt I z₀).symm w ∈ e.baseSet :=
      TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet (interior_subset hw)
    dsimp only [Function.comp_apply, g_coord]
    exact e.continuousLinearMapAt_apply_of_mem (R := ℝ) hwb _
  have hv_hat_cd0 : ContDiffAt ℝ ∞ v_hat 0 := by
    have haff : ContDiffAt ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin d) ↦ x₀_e + B ξ) 0 :=
      (contDiffAt_const (c := x₀_e)).add B.toContinuousLinearMap.contDiff.contDiffAt
    have hg_cd0 : ContDiffAt ℝ ∞ (g_coord ∘ (extChartAt I z₀).symm) (x₀_e + B 0) := by
      rw [show x₀_e + B 0 = x₀_e by simp]
      exact hg_cd_e
    have hcomp1 : ContDiffAt ℝ ∞ ((g_coord ∘ (extChartAt I z₀).symm) ∘
        fun ξ : EuclideanSpace ℝ (Fin d) ↦ x₀_e + B ξ) 0 :=
      hg_cd0.comp 0 haff
    change ContDiffAt ℝ ∞ (B.symm ∘ ((g_coord ∘ (extChartAt I z₀).symm) ∘
      fun ξ : EuclideanSpace ℝ (Fin d) ↦ x₀_e + B ξ)) 0
    exact B.symm.toContinuousLinearMap.contDiff.contDiffAt.comp 0 hcomp1
  have hg_cm : ContMDiffAt I 𝓘(ℝ, E) ∞ g_coord z₀ := by
    have heq : g_coord =ᶠ[𝓝 z₀] (g_coord ∘ (extChartAt I z₀).symm) ∘ extChartAt I z₀ := by
      filter_upwards [extChartAt_source_mem_nhds (I := I) z₀] with y hy
      dsimp only [Function.comp_apply]
      rw [(extChartAt I z₀).left_inv hy]
    exact (hg_cd_e.contMDiffAt.comp z₀ (contMDiffAt_extChartAt (I := I))).congr_of_eventuallyEq heq
  have hg_mdiff : MDifferentiableAt I 𝓘(ℝ, E) g_coord z₀ := hg_cm.mdifferentiableAt (by simp)
  have hv_hat_fderiv0 : ∀ u : EuclideanSpace ℝ (Fin d),
      inner ℝ (fderiv ℝ v_hat 0 u) u ≤ 0 := fun u ↦ by
    have haff : HasFDerivAt (fun ξ : EuclideanSpace ℝ (Fin d) ↦ x₀_e + B ξ)
        B.toContinuousLinearMap 0 :=
      B.toContinuousLinearMap.hasFDerivAt.const_add x₀_e
    have h0 : x₀_e + B 0 = x₀_e := by simp
    have hd_gc0 : DifferentiableAt ℝ (g_coord ∘ (extChartAt I z₀).symm) (x₀_e + B 0) := by
      rw [h0]
      exact hg_cd_e.differentiableAt (by simp)
    have hd_gc_eq : fderiv ℝ (g_coord ∘ (extChartAt I z₀).symm) (x₀_e + B 0) =
        fderiv ℝ (g_coord ∘ (extChartAt I z₀).symm) x₀_e := by rw [h0]
    have hcomp1 : HasFDerivAt (fun ξ ↦ g_coord (Ψ_inv ξ))
        ((fderiv ℝ (g_coord ∘ (extChartAt I z₀).symm) x₀_e).comp B.toContinuousLinearMap) 0 := by
      rw [← hd_gc_eq]
      exact hd_gc0.hasFDerivAt.comp 0 haff
    have hcomp2 : HasFDerivAt v_hat
        (B.symm.toContinuousLinearMap.comp
          ((fderiv ℝ (g_coord ∘ (extChartAt I z₀).symm) x₀_e).comp B.toContinuousLinearMap)) 0 :=
      B.symm.toContinuousLinearMap.hasFDerivAt.comp 0 hcomp1
    have hfd_eq : B (fderiv ℝ v_hat 0 u) =
        fderiv ℝ (g_coord ∘ (extChartAt I z₀).symm) x₀_e (B u) := by
      rw [hcomp2.fderiv]
      simp
    let u_T : TangentSpace I z₀ := b₀.repr.symm u
    have hmv : mvfderiv I g_coord z₀ u_T =
        fderiv ℝ (g_coord ∘ (extChartAt I z₀).symm) x₀_e (B u) := by
      have hev := TauCeti.Manifold.mvfderiv_extend_eventuallyEq (hg_cm.of_le (by simp)) u_T
      have hz := hev.self_of_nhds
      dsimp only [Function.comp_apply] at hz
      rw [FiberBundle.extend_apply_self] at hz
      exact hz
    let b_fin := Module.finBasis ℝ E
    set cov := leviCivitaConnection I M
    have hcov_on : IsCovariantDerivativeOn E cov e.baseSet := cov.isCovariantDerivativeOn
    have hsym_eq := TauCeti.Manifold.covariantDerivative_symm_comp_apply_symm b_fin hcov_on
      hz₀_base hg_mdiff (B u)
    have hsec_eq : (fun y ↦ e.symm y (g_coord y)) =ᶠ[𝓝 z₀] v := by
      filter_upwards [e.open_baseSet.mem_nhds hz₀_base] with y hy
      dsimp only [g_coord]
      rw [e.continuousLinearMapAt_apply_of_mem (R := ℝ) hy, e.symm_apply_apply_mk hy]
    have hcov_congr := DFunLike.congr_fun (cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((e.mdifferentiableAt_section_iff I _ hz₀_base).mpr
        (hg_mdiff.congr_of_eventuallyEq (Filter.eventually_of_mem
          (e.open_baseSet.mem_nhds hz₀_base) fun y hy ↦
            congrArg Prod.snd (e.apply_mk_symm hy (g_coord y)))))
      (hv_sm.mdifferentiable (by simp) z₀) Filter.univ_mem hsec_eq) (e.symm z₀ (B u))
    rw [hcov_congr] at hsym_eq
    have hgz₀ : g_coord z₀ = 0 := by simp [g_coord, hvz₀]
    have hsym_u : e.symm z₀ (B u) = u_T := TangentBundle.trivializationAt_symm_apply_self z₀ (B u)
    rw [hsym_u, hgz₀, map_zero, zero_apply, add_zero] at hsym_eq
    have hsym_mv : e.symm z₀ (mvfderiv I g_coord z₀ u_T) =
        b₀.repr.symm (fderiv ℝ v_hat 0 u) := by
      rw [hmv, ← hfd_eq]
      exact TangentBundle.trivializationAt_symm_apply_self z₀ (B (fderiv ℝ v_hat 0 u))
    rw [hsym_mv] at hsym_eq
    have hcov_neg : cov v z₀ u_T = -cov (mgradient I f) z₀ u_T := by
      have hv_eq : v = (fun _ : M ↦ (-1 : ℝ)) • mgradient I f := by ext y; simp [hv_def]
      have hG_md : MDiffAt (T% (mgradient I f)) z₀ :=
        (contMDiff_mgradient (n := ∞) hf).mdifferentiable (by simp) z₀
      rw [hv_eq, cov.covariantDerivative_smul_section_apply mdifferentiableAt_const hG_md,
        mvfderiv_const, _root_.zero_apply, zero_smul, add_zero, neg_one_smul]
    rw [← b₀.repr.symm.inner_map_map (fderiv ℝ v_hat 0 u) u, ← hsym_eq, hcov_neg, inner_neg_left]
    change -inner ℝ (cov (mgradient I f) z₀ u_T) u_T ≤ 0
    rw [← hessian_def]
    exact neg_nonpos.mpr (hhess_nn u_T)
  obtain ⟨C_symm, hC_symm_pos, hC_symm_ev⟩ :=
    eventually_norm_symmL_trivializationAt_lt (F := E) (E := TangentSpace I) z₀
  have haff_cont : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ x₀_e + B ξ) :=
    (continuous_const (y := x₀_e)).add B.continuous
  have hΨ_inv_cont0 : ContinuousAt Ψ_inv 0 := by
    have hs : ContinuousAt (extChartAt I z₀).symm (x₀_e + B 0) := by
      rw [show x₀_e + B 0 = x₀_e by simp]
      exact continuousAt_extChartAt_symm (I := I) z₀
    exact ContinuousAt.comp (f := fun ξ : EuclideanSpace ℝ (Fin d) ↦ x₀_e + B ξ) (x := 0)
      hs haff_cont.continuousAt
  have hΨ_inv0 : Ψ_inv 0 = z₀ := by simp [Ψ_inv, x₀_e]
  have hv_hat_ev2 : ∀ᶠ ξ in 𝓝 (0 : EuclideanSpace ℝ (Fin d)), ContDiffAt ℝ 2 v_hat ξ :=
    (hv_hat_cd0.of_le (by simp) : ContDiffAt ℝ 2 v_hat 0).eventually (by simp)
  obtain ⟨R_v, hR_v_pos, hR_v_ball⟩ := Metric.eventually_nhds_iff.mp hv_hat_ev2
  have hdf_cont : ContinuousAt (fderiv ℝ v_hat) 0 := by
    have hon : ContDiffOn ℝ 2 v_hat (Metric.ball 0 R_v) :=
      fun ξ hξ ↦ (hR_v_ball (Metric.mem_ball.mp hξ)).contDiffWithinAt
    exact (((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) Metric.isOpen_ball).mp hon
      ).2.2.continuousOn).continuousAt (Metric.ball_mem_nhds 0 hR_v_pos)
  have h_open_cond : ∀ᶠ ξ : EuclideanSpace ℝ (Fin d) in 𝓝 0,
      x₀_e + B ξ ∈ interior (extChartAt I z₀).target ∧
      ContDiffAt ℝ 2 v_hat ξ ∧
      ContDiffAt ℝ 2 (f ∘ Ψ_inv) ξ ∧
      ‖fderiv ℝ v_hat ξ - fderiv ℝ v_hat 0‖ ≤ κ₁ / 8 ∧
      ‖e.symmL ℝ (Ψ_inv ξ)‖ < C_symm := by
    have h1 : ∀ᶠ ξ in 𝓝 (0 : EuclideanSpace ℝ (Fin d)),
        x₀_e + B ξ ∈ interior (extChartAt I z₀).target :=
      haff_cont.continuousAt.eventually (isOpen_interior.mem_nhds
        (by dsimp only; rw [show x₀_e + B 0 = x₀_e by simp]; exact hx₀_tgt))
    have hf_cd0 : ContDiffAt ℝ 2 (f ∘ Ψ_inv) 0 := by
      have haff2 : ContDiffAt ℝ 2 (fun ξ : EuclideanSpace ℝ (Fin d) ↦ x₀_e + B ξ) 0 :=
        (contDiffAt_const (c := x₀_e)).add B.toContinuousLinearMap.contDiff.contDiffAt
      have hf_ext0 : ContDiffAt ℝ 2 (f ∘ (extChartAt I z₀).symm) (x₀_e + B 0) := by
        rw [show x₀_e + B 0 = x₀_e by simp]
        exact hf.contMDiffAt.contDiffAt_comp_extChartAt_symm.of_le (by simp)
      change ContDiffAt ℝ 2 ((f ∘ (extChartAt I z₀).symm) ∘ fun ξ ↦ x₀_e + B ξ) 0
      exact hf_ext0.comp 0 haff2
    have h3 : ∀ᶠ ξ in 𝓝 0, ContDiffAt ℝ 2 (f ∘ Ψ_inv) ξ :=
      hf_cd0.eventually (by simp)
    have h4 : ∀ᶠ ξ in 𝓝 0, ‖fderiv ℝ v_hat ξ - fderiv ℝ v_hat 0‖ ≤ κ₁ / 8 := by
      have hmem : Metric.closedBall (fderiv ℝ v_hat 0) (κ₁ / 8) ∈ 𝓝 (fderiv ℝ v_hat 0) :=
        Metric.closedBall_mem_nhds _ (by positivity)
      filter_upwards [hdf_cont.eventually hmem] with ξ hξ
      simpa [dist_eq_norm] using hξ
    have h5 : ∀ᶠ ξ in 𝓝 0, ‖e.symmL ℝ (Ψ_inv ξ)‖ < C_symm := by
      have hev' : ∀ᶠ y in 𝓝 (Ψ_inv 0), ‖e.symmL ℝ y‖ < C_symm := by
        rw [hΨ_inv0]
        exact hC_symm_ev
      exact hΨ_inv_cont0.eventually hev'
    filter_upwards [h1, hv_hat_ev2, h3, h4, h5] with ξ h1' h2' h3' h4' h5'
    exact ⟨h1', h2', h3', h4', h5'⟩
  obtain ⟨R₀, hR₀_pos, hR₀_ball⟩ := Metric.eventually_nhds_iff.mp h_open_cond
  set r : ℝ := R₀ / 3
  have hr_pos : 0 < r := by positivity
  have h2r_le : ∀ ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (2 * r), dist ξ 0 < R₀ :=
    fun ξ hξ ↦ lt_trans (Metric.mem_ball.mp hξ) (by dsimp [r]; linarith)
  have hf_tilde_cd : ContDiffOn ℝ 2 (f ∘ Ψ_inv) (Metric.ball 0 (2 * r)) := fun ξ hξ ↦
    (hR₀_ball (h2r_le ξ hξ)).2.2.1.contDiffWithinAt
  obtain ⟨K_f, hK_f_nn, hTaylor_f⟩ := quadratic_first_order_approx hr_pos hf_tilde_cd
  have hv_hat_diff_r : ∀ ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r,
      DifferentiableAt ℝ v_hat ξ ∧ ∀ u, inner ℝ (fderiv ℝ v_hat ξ u) u ≤ (κ₁ / 8) * ‖u‖ ^ 2 := by
    intro ξ hξ
    have hdR : dist ξ 0 < R₀ :=
      lt_of_le_of_lt (Metric.mem_closedBall.mp hξ) (by dsimp [r]; linarith)
    obtain ⟨_, hv_cd, _, hv_op, _⟩ := hR₀_ball hdR
    refine ⟨hv_cd.differentiableAt (by simp), fun u ↦ ?_⟩
    have h0 := hv_hat_fderiv0 u
    have hdiff : inner ℝ (fderiv ℝ v_hat ξ u - fderiv ℝ v_hat 0 u) u ≤ (κ₁ / 8) * ‖u‖ ^ 2 := by
      calc inner ℝ ((fderiv ℝ v_hat ξ - fderiv ℝ v_hat 0) u) u
          ≤ ‖(fderiv ℝ v_hat ξ - fderiv ℝ v_hat 0) u‖ * ‖u‖ := real_inner_le_norm _ _
        _ ≤ ‖fderiv ℝ v_hat ξ - fderiv ℝ v_hat 0‖ * ‖u‖ * ‖u‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ u) (norm_nonneg u)
        _ ≤ (κ₁ / 8) * ‖u‖ * ‖u‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv_op (norm_nonneg u))
            (norm_nonneg u)
        _ = (κ₁ / 8) * ‖u‖ ^ 2 := by ring
    rw [inner_sub_left] at hdiff
    linarith
  let U_r : Set M := {x ∈ (extChartAt I z₀).source | Ψ x ∈ Metric.ball 0 r}
  have hU_r_nhds : U_r ∈ 𝓝 z₀ := by
    have hΨ_cont : ContinuousAt Ψ z₀ :=
      B.symm.continuous.continuousAt.comp
        ((continuousAt_extChartAt (I := I) z₀).sub continuousAt_const)
    have hΨ0 : Ψ z₀ = 0 := by simp [Ψ, x₀_e]
    exact Filter.inter_mem (extChartAt_source_mem_nhds (I := I) z₀)
      (hΨ_cont.eventually (by rw [hΨ0]; exact Metric.ball_mem_nhds 0 hr_pos))
  have hΨ_left : ∀ x ∈ U_r, Ψ_inv (Ψ x) = x := fun x hx ↦ by
    dsimp only [Ψ_inv, Ψ]
    rw [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel, (extChartAt I z₀).left_inv hx.1]
  have hΨ_right : ∀ ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      Ψ (Ψ_inv ξ) = ξ ∧ Ψ_inv ξ ∈ U_r := fun ξ hξ ↦ by
    have hdR : dist ξ 0 < R₀ := lt_trans (Metric.mem_ball.mp hξ) (by dsimp [r]; linarith)
    have htgt : x₀_e + B ξ ∈ (extChartAt I z₀).target := interior_subset (hR₀_ball hdR).1
    have hsrc : Ψ_inv ξ ∈ (extChartAt I z₀).source := (extChartAt I z₀).map_target htgt
    have heq : Ψ (Ψ_inv ξ) = ξ := by
      dsimp only [Ψ, Ψ_inv]
      rw [(extChartAt I z₀).right_inv htgt, add_sub_cancel_left, B.symm_apply_apply]
    exact ⟨heq, hsrc, by rw [heq]; exact hξ⟩
  have hgrad_f_tilde : ∀ x ∈ U_r,
      ‖fderiv ℝ (f ∘ Ψ_inv) (Ψ x)‖ ≤ (C_symm * ‖B.toContinuousLinearMap‖) * ‖mgradient I f x‖ := by
    intro x hx
    set ξ := Ψ x
    have hξ_ball : ξ ∈ Metric.ball 0 r := hx.2
    have hdR : dist ξ 0 < R₀ := lt_trans (Metric.mem_ball.mp hξ_ball) (by dsimp [r]; linarith)
    have hsymm_lt : ‖e.symmL ℝ (Ψ_inv ξ)‖ < C_symm := (hR₀_ball hdR).2.2.2.2
    have hx_eq : Ψ_inv ξ = x := hΨ_left x hx
    rw [hx_eq] at hsymm_lt
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg hC_symm_pos.le (norm_nonneg _)) (norm_nonneg _)) fun u ↦ ?_
    have htgt : x₀_e + B ξ ∈ interior (extChartAt I z₀).target := (hR₀_ball hdR).1
    have hsymm_md : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I z₀).symm (x₀_e + B ξ) := by
      have := mdifferentiableWithinAt_extChartAt_symm (I := I) (interior_subset htgt)
      rwa [I.range_eq_univ, mdifferentiableWithinAt_univ] at this
    have haff_md : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E)
        (fun η ↦ x₀_e + B η) ξ :=
      (((contDiff_const (c := x₀_e)).add B.toContinuousLinearMap.contDiff).contMDiff
        (n := ∞)).mdifferentiable (by simp) ξ
    have hΨ_md : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I Ψ_inv ξ :=
      hsymm_md.comp ξ haff_md
    have hmf_comp := mvfderiv_comp_apply_of_eq (g := f) ξ
      (hf.mdifferentiable (by simp) x) hΨ_md hx_eq u
    rw [mvfderiv_eq_fderiv] at hmf_comp
    change fderiv ℝ (f ∘ Ψ_inv) ξ u =
      mvfderiv I f x (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I Ψ_inv ξ u) at hmf_comp
    have hmf_Ψ : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I Ψ_inv ξ u = e.symmL ℝ x (B u) := by
      have hc := mfderiv_comp_apply ξ hsymm_md haff_md u
      have haff_fd : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) (fun η ↦ x₀_e + B η) ξ u =
          B u := by
        rw [mfderiv_eq_fderiv]
        have hd : HasFDerivAt (fun η ↦ x₀_e + B η) B.toContinuousLinearMap ξ :=
          B.toContinuousLinearMap.hasFDerivAt.const_add x₀_e
        rw [hd.fderiv]
        rfl
      have hx_chart : x ∈ (chartAt H z₀).source := by simpa [extChartAt_source] using hx.1
      have hx_ext : x₀_e + B ξ = extChartAt I z₀ x := by
        dsimp only [ξ, Ψ]
        rw [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
      change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I ((extChartAt I z₀).symm ∘
        fun η ↦ x₀_e + B η) ξ u = _
      rw [hc, haff_fd, hx_ext, ← mfderivWithin_univ, ← I.range_eq_univ,
        ← TangentBundle.symmL_trivializationAt hx_chart]
      rfl
    rw [hmf_comp, hmf_Ψ, ← inner_mgradient]
    calc ‖inner ℝ (mgradient I f x) (e.symmL ℝ x (B u))‖
        ≤ ‖mgradient I f x‖ * ‖e.symmL ℝ x (B u)‖ := by
          rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
      _ ≤ ‖mgradient I f x‖ * (‖e.symmL ℝ x‖ * (‖B.toContinuousLinearMap‖ * ‖u‖)) :=
          mul_le_mul_of_nonneg_left
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_left (B.toContinuousLinearMap.le_opNorm u) (norm_nonneg _)))
            (norm_nonneg _)
      _ ≤ ‖mgradient I f x‖ * (C_symm * (‖B.toContinuousLinearMap‖ * ‖u‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsymm_lt.le
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
            (norm_nonneg _)
      _ = C_symm * ‖B.toContinuousLinearMap‖ * ‖mgradient I f x‖ * ‖u‖ := by ring
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hU_r_nhds
  have hW_sub_nhds : {x : M | dist x z₀ < δ / 2 ∧ 2 * ‖mgradient I f x‖ / κ₁ < δ / 2} ∈ 𝓝 z₀ := by
    have h1 : Metric.ball z₀ (δ / 2) ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ (by positivity)
    have hcont_norm : Continuous (fun y : M ↦ 2 * ‖mgradient I f y‖ / κ₁) :=
      ((continuous_const.mul (continuous_norm_mgradient (hf.of_le (by simp)))).div_const κ₁)
    have h2 : {x : M | 2 * ‖mgradient I f x‖ / κ₁ < δ / 2} ∈ 𝓝 z₀ :=
      (isOpen_lt hcont_norm continuous_const).mem_nhds (by simp [hz₀, hδ_pos])
    exact Filter.inter_mem h1 h2
  have hW_sub_nhds0 : {x : M | dist x z₀ < δ / 2 ∧ 2 * ‖mgradient I f x‖ / κ₁ < δ / 2} ∈
      𝓝 (Ψ_inv 0) := by
    rw [hΨ_inv0]
    exact hW_sub_nhds
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.eventually_nhds_iff.mp
    (hΨ_inv_cont0.eventually hW_sub_nhds0)
  set r₀ : ℝ := min (r / 2) (r₁ / 2)
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by positivity)
  have hr₀_lt_r : r₀ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr₀_lt_r₁ : r₀ < r₁ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have htraj_in_U_r : ∀ ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r₀,
      ∀ t : ℝ, 0 ≤ t → flowOf v t (Ψ_inv ξ) ∈ U_r := fun ξ hξ t ht ↦ by
    have hd1 : dist ξ 0 < r₁ := lt_of_le_of_lt (Metric.mem_closedBall.mp hξ) hr₀_lt_r₁
    obtain ⟨hxz₀, hgrad_bd⟩ := hr₁_ball hd1
    have hdt := hdist (Ψ_inv ξ) t ht
    have hball_z₀ : flowOf v t (Ψ_inv ξ) ∈ Metric.ball z₀ δ := by
      rw [Metric.mem_ball, dist_comm]
      calc dist z₀ (flowOf v t (Ψ_inv ξ))
          ≤ dist z₀ (Ψ_inv ξ) + dist (Ψ_inv ξ) (flowOf v t (Ψ_inv ξ)) := dist_triangle _ _ _
        _ < δ / 2 + δ / 2 :=
            add_lt_add (by rw [dist_comm]; exact hxz₀) (lt_of_le_of_lt hdt hgrad_bd)
        _ = δ := add_halves δ
    exact hδ_sub hball_z₀
  have htraj_deriv : ∀ x : M, ∀ t : ℝ, 0 ≤ t → flowOf v t x ∈ U_r →
      HasDerivAt (fun s ↦ Ψ (flowOf v s x)) (v_hat (Ψ (flowOf v t x))) t := by
    intro x t ht hp_Ur
    set p := flowOf v t x
    have hp_chart : p ∈ (chartAt H z₀).source := by simpa [extChartAt_source] using hp_Ur.1
    have hd_ext := hasDerivAt_comp_flowOf (hv_sm.of_le (by simp)) (hdom x t ht)
      (mdifferentiableAt_extChartAt hp_chart)
    have hd_Ψ := B.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hd_ext.sub_const x₀_e)
    refine hd_Ψ.congr_deriv ?_
    change B.symm (mvfderiv I (extChartAt I z₀) p (v p)) = v_hat (Ψ p)
    have hlin := TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hp_chart
    have hval : mvfderiv I (extChartAt I z₀) p (v p) = g_coord p := by
      rw [mvfderiv_apply_eq_mfderiv_apply, ← hlin]
      rfl
    rw [hval]
    dsimp only [v_hat]
    rw [hΨ_left p hp_Ur]
  have hpair_sep : ∀ ξ₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r₀,
      ∀ ξ₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r₀,
      ∀ t : ℝ, 0 ≤ t →
        ‖Ψ (flowOf v t (Ψ_inv ξ₁)) - Ψ (flowOf v t (Ψ_inv ξ₂))‖ ≤
          ‖ξ₁ - ξ₂‖ * Real.exp ((κ₁ / 8) * t) := by
    intro ξ₁ hξ₁ ξ₂ hξ₂ t ht
    have hsep0 := norm_sub_le_mul_exp_of_fderiv_inner_le hv_hat_diff_r ht
      (y₁ := fun s ↦ Ψ (flowOf v s (Ψ_inv ξ₁)))
      (y₂ := fun s ↦ Ψ (flowOf v s (Ψ_inv ξ₂)))
      (fun s hs ↦ ⟨Metric.ball_subset_closedBall (htraj_in_U_r ξ₁ hξ₁ s hs).2,
        Metric.ball_subset_closedBall (htraj_in_U_r ξ₂ hξ₂ s hs).2⟩)
      (fun s hs ↦ ⟨htraj_deriv _ s hs (htraj_in_U_r ξ₁ hξ₁ s hs),
        htraj_deriv _ s hs (htraj_in_U_r ξ₂ hξ₂ s hs)⟩)
    have hy₁0 : Ψ (flowOf v 0 (Ψ_inv ξ₁)) = ξ₁ := by
      rw [flowOf_zero]
      exact (hΨ_right ξ₁ (lt_of_le_of_lt (Metric.mem_closedBall.mp hξ₁) hr₀_lt_r)).1
    have hy₂0 : Ψ (flowOf v 0 (Ψ_inv ξ₂)) = ξ₂ := by
      rw [flowOf_zero]
      exact (hΨ_right ξ₂ (lt_of_le_of_lt (Metric.mem_closedBall.mp hξ₂) hr₀_lt_r)).1
    rwa [hy₁0, hy₂0] at hsep0
  have hcont_mgrad_inv : ContinuousOn (fun ξ ↦ ‖mgradient I f (Ψ_inv ξ)‖)
      (Metric.closedBall 0 r₀) := by
    intro ξ hξ
    have hdR : dist ξ 0 < R₀ :=
      lt_of_le_of_lt (Metric.mem_closedBall.mp hξ) (hr₀_lt_r.trans (by dsimp [r]; linarith))
    have htgt : x₀_e + B ξ ∈ interior (extChartAt I z₀).target := (hR₀_ball hdR).1
    have hΨ_cont : ContinuousAt Ψ_inv ξ :=
      ContinuousAt.comp (f := fun η : EuclideanSpace ℝ (Fin d) ↦ x₀_e + B η) (x := ξ)
        (continuousAt_extChartAt_symm'' (I := I) (interior_subset htgt)) haff_cont.continuousAt
    exact ((continuous_norm_mgradient (hf.of_le (by simp))).continuousAt.comp
      hΨ_cont).continuousWithinAt
  obtain ⟨ξ_M, _, hξ_M⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r₀
    ).exists_isMaxOn ⟨0, Metric.mem_closedBall_self hr₀_pos.le⟩ hcont_mgrad_inv
  set M₀ : ℝ := ‖mgradient I f (Ψ_inv ξ_M)‖
  set C₀ : ℝ := C_symm * ‖B.toContinuousLinearMap‖
  have hC₀_nn : 0 ≤ C₀ := mul_nonneg hC_symm_pos.le (norm_nonneg _)
  let W_final : Set M := {x ∈ U_r | Ψ x ∈ Metric.ball 0 r₀}
  have hW_final_nhds : W_final ∈ 𝓝 z₀ := by
    have hΨ_cont : ContinuousAt Ψ z₀ :=
      B.symm.continuous.continuousAt.comp
        ((continuousAt_extChartAt (I := I) z₀).sub continuousAt_const)
    have hΨ0 : Ψ z₀ = 0 := by simp [Ψ, x₀_e]
    exact Filter.inter_mem hU_r_nhds
      (hΨ_cont.eventually (by rw [hΨ0]; exact Metric.ball_mem_nhds 0 hr₀_pos))
  refine ⟨W_final, hW_final_nhds, fun x hx ↦ ?_⟩
  set ξ₁ := Ψ x
  have hξ₁_cl : ξ₁ ∈ Metric.closedBall 0 r₀ := Metric.ball_subset_closedBall hx.2
  have hx_eq : Ψ_inv ξ₁ = x := hΨ_left x hx.1
  have hbound_t : ∀ t : ℝ, 0 ≤ t →
      |f (flowOf v t x) - f z₀| ≤
        C₀ * M₀ * ‖ξ₁‖ * Real.exp (-(3 * κ₁ / 8) * t) := by
    intro t ht
    have h_N : ∀ n : ℕ, 1 ≤ n →
        |f (flowOf v t x) - f z₀| ≤
          C₀ * M₀ * ‖ξ₁‖ * Real.exp (-(3 * κ₁ / 8) * t) +
            K_f * ‖ξ₁‖ ^ 2 * Real.exp ((κ₁ / 4) * t) / (n : ℝ) := by
      intro n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      let pt : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ ((k : ℝ) / (n : ℝ)) • ξ₁
      have hpt_cl : ∀ k : ℕ, k ≤ n → pt k ∈ Metric.closedBall 0 r₀ := fun k hk ↦ by
        have h1 : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hk)
        have h0 : 0 ≤ (k : ℝ) / (n : ℝ) := by positivity
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg h0]
        calc ((k : ℝ) / (n : ℝ)) * ‖ξ₁‖ ≤ 1 * ‖ξ₁‖ :=
              mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = ‖ξ₁‖ := one_mul _
          _ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ₁_cl
      let η : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ Ψ (flowOf v t (Ψ_inv (pt k)))
      have hη0 : f (flowOf v t (Ψ_inv (pt 0))) = f z₀ := by
        have hpt0 : Ψ_inv (pt 0) = z₀ := by simp [pt, hΨ_inv0]
        rw [hpt0]
        have hstat : flowOf v t z₀ = z₀ := by
          rw [flowOf_apply]
          exact (isMIntegralCurve_const hvz₀).maximalIntegralCurve_eq
            (hv_sm.of_le (by simp)) t
        rw [hstat]
      have hηn : flowOf v t (Ψ_inv (pt n)) = flowOf v t x := by
        have hptn : pt n = ξ₁ := by simp [pt, div_self hn_pos.ne']
        rw [hptn, hx_eq]
      have hstep : ∀ k ∈ Finset.range n,
          |f (flowOf v t (Ψ_inv (pt (k + 1)))) - f (flowOf v t (Ψ_inv (pt k)))| ≤
            C₀ * M₀ * (‖ξ₁‖ / (n : ℝ)) * Real.exp (-(3 * κ₁ / 8) * t) +
              K_f * (‖ξ₁‖ / (n : ℝ)) ^ 2 * Real.exp ((κ₁ / 4) * t) := by
        intro k hk
        have hk_lt : k < n := Finset.mem_range.mp hk
        have hk1_cl := hpt_cl (k + 1) (by omega)
        have hk_cl := hpt_cl k (by omega)
        have hU1 := htraj_in_U_r (pt (k + 1)) hk1_cl t ht
        have hU0 := htraj_in_U_r (pt k) hk_cl t ht
        have hf1 : f (flowOf v t (Ψ_inv (pt (k + 1)))) = (f ∘ Ψ_inv) (η (k + 1)) := by
          dsimp only [Function.comp_apply, η]; rw [hΨ_left _ hU1]
        have hf0 : f (flowOf v t (Ψ_inv (pt k))) = (f ∘ Ψ_inv) (η k) := by
          dsimp only [Function.comp_apply, η]; rw [hΨ_left _ hU0]
        rw [hf1, hf0]
        have hη1_cl : η (k + 1) ∈ Metric.closedBall 0 r := Metric.ball_subset_closedBall hU1.2
        have hη0_cl : η k ∈ Metric.closedBall 0 r := Metric.ball_subset_closedBall hU0.2
        have htay := hTaylor_f (η (k + 1)) hη1_cl (η k) hη0_cl
        have hsep := hpair_sep (pt (k + 1)) hk1_cl (pt k) hk_cl t ht
        have hpt_diff : ‖pt (k + 1) - pt k‖ = ‖ξ₁‖ / (n : ℝ) := by
          have hsub : pt (k + 1) - pt k = (1 / (n : ℝ)) • ξ₁ := by
            dsimp only [pt]
            rw [← sub_smul]
            congr 1
            push_cast
            field_simp [hn_pos.ne']
            ring
          rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
          ring
        rw [hpt_diff] at hsep
        have hdf_bd : ‖fderiv ℝ (f ∘ Ψ_inv) (η k)‖ ≤
            C₀ * M₀ * Real.exp (-(κ₁ / 2) * t) := by
          have hg1 := hgrad_f_tilde (flowOf v t (Ψ_inv (pt k))) hU0
          have hg2 := hdecay (Ψ_inv (pt k)) t ht
          have hg3 : ‖mgradient I f (Ψ_inv (pt k))‖ ≤ M₀ := hξ_M hk_cl
          calc ‖fderiv ℝ (f ∘ Ψ_inv) (η k)‖
              ≤ C₀ * ‖mgradient I f (flowOf v t (Ψ_inv (pt k)))‖ := hg1
            _ ≤ C₀ * (‖mgradient I f (Ψ_inv (pt k))‖ * Real.exp (-(κ₁ / 2) * t)) :=
              mul_le_mul_of_nonneg_left hg2 hC₀_nn
            _ ≤ C₀ * (M₀ * Real.exp (-(κ₁ / 2) * t)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hg3 (Real.exp_pos _).le) hC₀_nn
            _ = C₀ * M₀ * Real.exp (-(κ₁ / 2) * t) := by ring
        set n_ξ : ℝ := ‖ξ₁‖
        set d_η : ℝ := ‖η (k + 1) - η k‖
        set g_η : ℝ := ‖fderiv ℝ (f ∘ Ψ_inv) (η k)‖
        have hsep' : d_η ≤ n_ξ / (n : ℝ) * Real.exp ((κ₁ / 8) * t) := hsep
        have hdf_bd' : g_η ≤ C₀ * M₀ * Real.exp (-(κ₁ / 2) * t) := hdf_bd
        have hterm1 : g_η * d_η ≤
            C₀ * M₀ * (n_ξ / (n : ℝ)) * Real.exp (-(3 * κ₁ / 8) * t) := by
          calc g_η * d_η
              ≤ (C₀ * M₀ * Real.exp (-(κ₁ / 2) * t)) *
                  (n_ξ / (n : ℝ) * Real.exp ((κ₁ / 8) * t)) :=
                mul_le_mul hdf_bd' hsep' (norm_nonneg _) (by positivity)
            _ = C₀ * M₀ * (n_ξ / (n : ℝ)) *
                  (Real.exp (-(κ₁ / 2) * t) * Real.exp ((κ₁ / 8) * t)) := by ring
            _ = C₀ * M₀ * (n_ξ / (n : ℝ)) * Real.exp (-(3 * κ₁ / 8) * t) := by
                rw [← Real.exp_add]; congr 2; ring
        have hterm2 : K_f * d_η ^ 2 ≤
            K_f * (n_ξ / (n : ℝ)) ^ 2 * Real.exp ((κ₁ / 4) * t) := by
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hsep' 2
          calc K_f * d_η ^ 2
              ≤ K_f * (n_ξ / (n : ℝ) * Real.exp ((κ₁ / 8) * t)) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq hK_f_nn
            _ = K_f * (n_ξ / (n : ℝ)) ^ 2 * Real.exp ((κ₁ / 8) * t) ^ 2 := by ring
            _ = K_f * (n_ξ / (n : ℝ)) ^ 2 * Real.exp ((κ₁ / 4) * t) := by
                rw [← Real.exp_nat_mul]; congr 2; push_cast; ring
        have htay' : |(f ∘ Ψ_inv) (η (k + 1)) - (f ∘ Ψ_inv) (η k)| ≤ g_η * d_η + K_f * d_η ^ 2 :=
          htay
        linarith
      have htel : f (flowOf v t (Ψ_inv (pt n))) - f (flowOf v t (Ψ_inv (pt 0))) =
          ∑ k ∈ Finset.range n,
            (f (flowOf v t (Ψ_inv (pt (k + 1)))) - f (flowOf v t (Ψ_inv (pt k)))) :=
        (Finset.sum_range_sub (fun k ↦ f (flowOf v t (Ψ_inv (pt k)))) n).symm
      have habs_sum : |f (flowOf v t x) - f z₀| ≤
          ∑ k ∈ Finset.range n,
            |f (flowOf v t (Ψ_inv (pt (k + 1)))) - f (flowOf v t (Ψ_inv (pt k)))| := by
        rw [← hηn, ← hη0, htel]
        exact Finset.abs_sum_le_sum_abs _ _
      have hsum_le := Finset.sum_le_sum hstep
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
      set n_ξ : ℝ := ‖ξ₁‖
      calc |f (flowOf v t x) - f z₀| ≤ _ := habs_sum
        _ ≤ ↑n * (C₀ * M₀ * (n_ξ / ↑n) * Real.exp (-(3 * κ₁ / 8) * t) +
              K_f * (n_ξ / ↑n) ^ 2 * Real.exp (κ₁ / 4 * t)) := hsum_le
        _ = C₀ * M₀ * n_ξ * Real.exp (-(3 * κ₁ / 8) * t) +
              K_f * n_ξ ^ 2 * Real.exp ((κ₁ / 4) * t) / (n : ℝ) := by
            field_simp [hn_pos.ne']
    set n_ξ : ℝ := ‖ξ₁‖
    have hlim_n : Tendsto (fun n : ℕ ↦ C₀ * M₀ * n_ξ * Real.exp (-(3 * κ₁ / 8) * t) +
        K_f * n_ξ ^ 2 * Real.exp ((κ₁ / 4) * t) / (n : ℝ)) atTop
        (𝓝 (C₀ * M₀ * n_ξ * Real.exp (-(3 * κ₁ / 8) * t) + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hlim_n
    refine ge_of_tendsto hlim_n ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn using h_N n hn
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set n_ξ : ℝ := ‖ξ₁‖
  have hlim_t : Tendsto (fun t : ℝ ↦ C₀ * M₀ * n_ξ * Real.exp (-(3 * κ₁ / 8) * t)) atTop
      (𝓝 0) := by
    have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-((3 * κ₁ / 8) * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.Tendsto.const_mul_atTop (by positivity) tendsto_id)
    have hmul := (tendsto_const_nhds (x := C₀ * M₀ * n_ξ)).mul hexp0
    rw [mul_zero] at hmul
    exact hmul.congr fun t ↦ by ring_nf
  refine squeeze_zero_norm' ?_ hlim_t
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
  exact hbound_t t ht

/-- **Global minimum, unboundedness, and two-sided gradient bounds** for any smooth function
$f \in C^\infty(M)$ on a complete, connected, boundaryless smooth Riemannian manifold satisfying
$\nabla(\|\nabla f\|^2) = \kappa\,\nabla f$ with $0 < \kappa_1 \le \kappa \le \kappa_2$. -/
theorem isMinOn_and_norm_mgradient_sq_bounds_of_mgradient_norm_sq_eq_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [ConnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {f κ : M → ℝ} {κ₁ κ₂ : ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hκ : ContMDiff I 𝓘(ℝ) ∞ κ)
    (hκ₁_pos : 0 < κ₁) (hκ_bds : ∀ x : M, κ₁ ≤ κ x ∧ κ x ≤ κ₂)
    (hgrad_sq : ∀ x : M, mgradient I (fun y ↦ ‖mgradient I f y‖ ^ 2) x = κ x • mgradient I f x) :
    (∃ x₀ : M, IsMinOn f Set.univ x₀) ∧
      (∀ x₀ : M, IsMinOn f Set.univ x₀ → ∀ x : M,
        κ₁ * (f x - f x₀) ≤ ‖mgradient I f x‖ ^ 2 ∧
          ‖mgradient I f x‖ ^ 2 ≤ κ₂ * (f x - f x₀)) ∧
      ((∃ x y : M, f x ≠ f y) → ∀ C : ℝ, ∃ x : M, C < f x) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let N : M → ℝ := fun y ↦ ‖mgradient I f y‖ ^ 2
  have hG_sm : CMDiff ∞ (T% (mgradient I f)) := contMDiff_mgradient (n := ∞) hf
  have hN_sm : ContMDiff I 𝓘(ℝ) ∞ N := contMDiff_norm_sq_mgradient (n := ∞) hf
  have hmv_N : ∀ (x : M) (w : TangentSpace I x),
      mvfderiv I N x w = κ x * mvfderiv I f x w := fun x w ↦ by
    rw [← inner_mgradient, hgrad_sq x, real_inner_smul_left, inner_mgradient]
  let v : Π x : M, TangentSpace I x := fun x ↦ -mgradient I f x
  have hv_sm : CMDiff ∞ (T% v) := by
    have hv_eq : v = (fun _ : M ↦ (-1 : ℝ)) • mgradient I f := by ext x; simp [v]
    rw [hv_eq]
    exact (contMDiff_const (c := (-1 : ℝ))).smul_section hG_sm
  have hv1 : CMDiff 1 (T% v) := hv_sm.of_le (by simp)
  have hf_flow_deriv : ∀ x t, (t, x) ∈ flowDomain v →
      HasDerivAt (fun s ↦ f (flowOf v s x)) (-N (flowOf v t x)) t := fun x t ht ↦ by
    have hd := hasDerivAt_comp_flowOf hv1 ht (hf.mdifferentiable (by simp) _)
    refine hd.congr_deriv ?_
    dsimp only [v, N]
    rw [map_neg, ← inner_mgradient, real_inner_self_eq_norm_sq]
  have hN_flow_deriv : ∀ x t, (t, x) ∈ flowDomain v →
      HasDerivAt (fun s ↦ N (flowOf v s x)) (-κ (flowOf v t x) * N (flowOf v t x)) t :=
    fun x t ht ↦ by
      have hd := hasDerivAt_comp_flowOf hv1 ht (hN_sm.mdifferentiable (by simp) _)
      refine hd.congr_deriv ?_
      rw [hmv_N]
      dsimp only [v, N]
      rw [map_neg, ← inner_mgradient, real_inner_self_eq_norm_sq]
      ring
  have hN_decay_dom : ∀ x t, 0 ≤ t → (t, x) ∈ flowDomain v →
      N (flowOf v t x) ≤ N x * Real.exp (-κ₁ * t) := fun x t ht htd ↦ by
    have h0d : ((0 : ℝ), x) ∈ flowDomain v := mem_flowDomain_zero hv1 x
    have hIcc : Icc 0 t ⊆ {s | (s, x) ∈ flowDomain v} := fun s hs ↦
      mem_flowDomain.mpr (ordConnected_maximalIntegralCurveInterval.out
        (mem_flowDomain.mp h0d) (mem_flowDomain.mp htd) hs)
    let φ : ℝ → ℝ := fun s ↦ Real.exp (κ₁ * s) * N (flowOf v s x)
    have hφ_cont : ContinuousOn φ (Icc 0 t) := fun s hs ↦
      ((Continuous.continuousAt (by fun_prop)).mul
        (hN_flow_deriv x s (hIcc hs)).continuousAt).continuousWithinAt
    have hle := le_of_hasDerivAt_nonpos ht hφ_cont
      (fun s hs ↦ by
        have hsd := hIcc ⟨hs.1.le, hs.2.le⟩
        have hdexp : HasDerivAt (fun r ↦ Real.exp (κ₁ * r)) (κ₁ * Real.exp (κ₁ * s)) s :=
          (((hasDerivAt_id' s).const_mul κ₁).exp).congr_deriv (by ring)
        exact hdexp.mul (hN_flow_deriv x s hsd))
      (fun s hs ↦ by
        have hfac : κ₁ * Real.exp (κ₁ * s) * N (flowOf v s x) +
            Real.exp (κ₁ * s) * (-κ (flowOf v s x) * N (flowOf v s x)) =
            Real.exp (κ₁ * s) * N (flowOf v s x) * (κ₁ - κ (flowOf v s x)) := by ring
        rw [hfac]
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
          (by linarith [(hκ_bds (flowOf v s x)).1]))
    dsimp only [φ] at hle
    rw [mul_zero, Real.exp_zero, one_mul, flowOf_zero] at hle
    have hm := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-κ₁ * t)).le
    have hL : Real.exp (κ₁ * t) * N (flowOf v t x) * Real.exp (-κ₁ * t) = N (flowOf v t x) := by
      rw [mul_right_comm, ← Real.exp_add]
      ring_nf
      simp
    rwa [hL] at hm
  have hnorm_decay_dom : ∀ x t, 0 ≤ t → (t, x) ∈ flowDomain v →
      ‖mgradient I f (flowOf v t x)‖ ≤ ‖mgradient I f x‖ * Real.exp (-(κ₁ / 2) * t) :=
    fun x t ht htd ↦ by
      have hd := hN_decay_dom x t ht htd
      have hR : N x * Real.exp (-κ₁ * t) = (‖mgradient I f x‖ * Real.exp (-(κ₁ / 2) * t)) ^ 2 := by
        dsimp only [N]
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        push_cast
        ring
      rw [hR] at hd
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hd
  have hdist_uv_dom : ∀ x {u w : ℝ}, 0 ≤ u → u ≤ w → (w, x) ∈ flowDomain v →
      dist (flowOf v u x) (flowOf v w x) ≤
        (2 * ‖mgradient I f x‖ / κ₁) *
          (Real.exp (-(κ₁ / 2) * u) - Real.exp (-(κ₁ / 2) * w)) := by
    intro x u w hu0 huw hwd
    have h0d : ((0 : ℝ), x) ∈ flowDomain v := mem_flowDomain_zero hv1 x
    have hIcc : Icc u w ⊆ {s | (s, x) ∈ flowDomain v} := fun s hs ↦
      mem_flowDomain.mpr (ordConnected_maximalIntegralCurveInterval.out
        (mem_flowDomain.mp h0d) (mem_flowDomain.mp hwd) ⟨hu0.trans hs.1, hs.2⟩)
    have hle := dist_flowOf_le_of_norm_le hv_sm x huw hIcc
      (g := fun s ↦ ‖mgradient I f x‖ * Real.exp (-(κ₁ / 2) * s))
      (ψ := fun s ↦ -(2 * ‖mgradient I f x‖ / κ₁) * Real.exp (-(κ₁ / 2) * s))
      (by fun_prop)
      (fun s hs ↦ by
        dsimp only [v]
        rw [norm_neg]
        exact hnorm_decay_dom x s (hu0.trans hs.1) (hIcc hs))
      (fun s _ ↦ by
        have hdexp : HasDerivAt (fun r ↦ Real.exp (-(κ₁ / 2) * r))
            (-(κ₁ / 2) * Real.exp (-(κ₁ / 2) * s)) s :=
          (((hasDerivAt_id' s).const_mul (-(κ₁ / 2))).exp).congr_deriv (by ring)
        refine (hdexp.const_mul (-(2 * ‖mgradient I f x‖ / κ₁))).congr_deriv ?_
        field_simp [hκ₁_pos.ne'])
    linarith
  have hdom : ∀ x : M, ∀ t : ℝ, 0 ≤ t → (t, x) ∈ flowDomain v := fun x t ht ↦ by
    have _ : ProperSpace M := ((tfae_expDomain_eq_univ (I := I) x).out 3 2).mp ‹_›
    have hmaps : MapsTo (maximalIntegralCurve v x) (maximalIntegralCurveInterval v x ∩ Ici 0)
        (Metric.closedBall x (2 * ‖mgradient I f x‖ / κ₁)) := by
      rintro s ⟨hsI, hs0⟩
      rw [Metric.mem_closedBall, dist_comm, ← flowOf_apply]
      have hd := hdist_uv_dom x le_rfl (mem_Ici.mp hs0) (mem_flowDomain.mpr hsI)
      rw [flowOf_zero, mul_zero, Real.exp_zero] at hd
      exact hd.trans (mul_le_of_le_one_right (by positivity)
        (sub_le_self 1 (Real.exp_pos _).le))
    exact mem_flowDomain.mpr
      (Ici_subset_maximalIntegralCurveInterval_of_isCompact_of_mapsTo hv1
        (isCompact_closedBall _ _) hmaps ht)
  have hdecay : ∀ x : M, ∀ t : ℝ, 0 ≤ t →
      ‖mgradient I f (flowOf v t x)‖ ≤ ‖mgradient I f x‖ * Real.exp (-(κ₁ / 2) * t) :=
    fun x t ht ↦ hnorm_decay_dom x t ht (hdom x t ht)
  have hdist : ∀ x : M, ∀ t : ℝ, 0 ≤ t → dist x (flowOf v t x) ≤ 2 * ‖mgradient I f x‖ / κ₁ :=
    fun x t ht ↦ by
      have hd := hdist_uv_dom x le_rfl ht (hdom x t ht)
      rw [flowOf_zero, mul_zero, Real.exp_zero] at hd
      exact hd.trans (mul_le_of_le_one_right (by positivity)
        (sub_le_self 1 (Real.exp_pos _).le))
  have hex_lim : ∀ x : M, ∃ y : M,
      Tendsto (fun t ↦ flowOf v t x) atTop (𝓝 y) ∧ mgradient I f y = 0 ∧
        κ₁ * (f x - f y) ≤ N x ∧ N x ≤ κ₂ * (f x - f y) := fun x ↦ by
    have hcauchy : Cauchy (Filter.map (fun t ↦ flowOf v t x) atTop) := by
      rw [Metric.cauchy_iff]
      refine ⟨inferInstance, fun ε hε ↦ ?_⟩
      have hexp_lim : Tendsto (fun t : ℝ ↦ (2 * ‖mgradient I f x‖ / κ₁) *
          Real.exp (-(κ₁ / 2) * t)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-((κ₁ / 2) * t))) atTop (𝓝 0) :=
          Real.tendsto_exp_neg_atTop_nhds_zero.comp
            (Filter.Tendsto.const_mul_atTop (by positivity) tendsto_id)
        have hm := (tendsto_const_nhds (x := 2 * ‖mgradient I f x‖ / κ₁)).mul h0
        rw [mul_zero] at hm
        exact hm.congr fun t ↦ by ring_nf
      obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
        (hexp_lim.eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
      set T₀ := max 0 T
      refine ⟨(fun t ↦ flowOf v t x) '' Ici T₀,
        Filter.image_mem_map (Filter.mem_atTop T₀), ?_⟩
      rintro p₁ ⟨t₁, ht₁, rfl⟩ p₂ ⟨t₂, ht₂, rfl⟩
      have ht₁0 : 0 ≤ t₁ := (le_max_left 0 T).trans ht₁
      have ht₂0 : 0 ≤ t₂ := (le_max_left 0 T).trans ht₂
      have hbd (t : ℝ) (htT : T₀ ≤ t) :
          (2 * ‖mgradient I f x‖ / κ₁) * Real.exp (-(κ₁ / 2) * t) < ε / 2 := by
        have h := hT t ((le_max_right 0 T).trans htT)
        rwa [Real.dist_0_eq_abs, abs_of_nonneg (by positivity)] at h
      rcases le_total t₁ t₂ with h12 | h21
      · calc dist (flowOf v t₁ x) (flowOf v t₂ x)
            ≤ (2 * ‖mgradient I f x‖ / κ₁) *
                (Real.exp (-(κ₁ / 2) * t₁) - Real.exp (-(κ₁ / 2) * t₂)) :=
              hdist_uv_dom x ht₁0 h12 (hdom x t₂ ht₂0)
          _ ≤ (2 * ‖mgradient I f x‖ / κ₁) * Real.exp (-(κ₁ / 2) * t₁) :=
              mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) (by positivity)
          _ < ε / 2 := hbd t₁ ht₁
          _ < ε := half_lt_self hε
      · rw [dist_comm]
        calc dist (flowOf v t₂ x) (flowOf v t₁ x)
            ≤ (2 * ‖mgradient I f x‖ / κ₁) *
                (Real.exp (-(κ₁ / 2) * t₂) - Real.exp (-(κ₁ / 2) * t₁)) :=
              hdist_uv_dom x ht₂0 h21 (hdom x t₁ ht₁0)
          _ ≤ (2 * ‖mgradient I f x‖ / κ₁) * Real.exp (-(κ₁ / 2) * t₂) :=
              mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) (by positivity)
          _ < ε / 2 := hbd t₂ ht₂
          _ < ε := half_lt_self hε
    obtain ⟨y, hy⟩ := CompleteSpace.complete hcauchy
    have hNy_lim1 : Tendsto (fun t ↦ N (flowOf v t x)) atTop (𝓝 (N y)) :=
      hN_sm.continuous.continuousAt.tendsto.comp hy
    have hNy_lim0 : Tendsto (fun t ↦ N (flowOf v t x)) atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun t : ℝ ↦ N x * Real.exp (-κ₁ * t)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-(κ₁ * t))) atTop (𝓝 0) :=
          Real.tendsto_exp_neg_atTop_nhds_zero.comp
            (Filter.Tendsto.const_mul_atTop hκ₁_pos tendsto_id)
        have hm := (tendsto_const_nhds (x := N x)).mul h0
        rw [mul_zero] at hm
        exact hm.congr fun t ↦ by ring_nf
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ hexp0
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      exact hN_decay_dom x t ht (hdom x t ht)
    have hNy0 : N y = 0 := tendsto_nhds_unique hNy_lim1 hNy_lim0
    have hy_crit : mgradient I f y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hNy0)
    have hfy_lim : Tendsto (fun t ↦ f (flowOf v t x)) atTop (𝓝 (f y)) :=
      hf.continuous.continuousAt.tendsto.comp hy
    have hmono1 : ∀ t : ℝ, 0 ≤ t →
        N (flowOf v t x) - κ₁ * f (flowOf v t x) ≤ N x - κ₁ * f x := fun t ht ↦ by
      let φ₁ : ℝ → ℝ := fun s ↦ N (flowOf v s x) - κ₁ * f (flowOf v s x)
      have hle := le_of_hasDerivAt_nonpos (g := φ₁) ht
        (fun s hs ↦ ((hN_flow_deriv x s (hdom x s hs.1)).sub
          ((hf_flow_deriv x s (hdom x s hs.1)).const_mul κ₁)).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hN_flow_deriv x s (hdom x s hs.1.le)).sub
          ((hf_flow_deriv x s (hdom x s hs.1.le)).const_mul κ₁))
        (fun s hs ↦ by
          have hfac : -κ (flowOf v s x) * N (flowOf v s x) - κ₁ * -N (flowOf v s x) =
              (κ₁ - κ (flowOf v s x)) * N (flowOf v s x) := by ring
          rw [hfac]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(hκ_bds (flowOf v s x)).1])
            (sq_nonneg _))
      simpa [φ₁, flowOf_zero] using hle
    have hmono2 : ∀ t : ℝ, 0 ≤ t →
        κ₂ * f (flowOf v t x) - N (flowOf v t x) ≤ κ₂ * f x - N x := fun t ht ↦ by
      let φ₂ : ℝ → ℝ := fun s ↦ κ₂ * f (flowOf v s x) - N (flowOf v s x)
      have hle := le_of_hasDerivAt_nonpos (g := φ₂) ht
        (fun s hs ↦ (((hf_flow_deriv x s (hdom x s hs.1)).const_mul κ₂).sub
          (hN_flow_deriv x s (hdom x s hs.1))).continuousAt.continuousWithinAt)
        (fun s hs ↦ ((hf_flow_deriv x s (hdom x s hs.1.le)).const_mul κ₂).sub
          (hN_flow_deriv x s (hdom x s hs.1.le)))
        (fun s hs ↦ by
          have hfac : κ₂ * -N (flowOf v s x) - -κ (flowOf v s x) * N (flowOf v s x) =
              (κ (flowOf v s x) - κ₂) * N (flowOf v s x) := by ring
          rw [hfac]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(hκ_bds (flowOf v s x)).2])
            (sq_nonneg _))
      simpa [φ₂, flowOf_zero] using hle
    have hlim_low := le_of_tendsto (hNy_lim0.sub (hfy_lim.const_mul κ₁))
      (by filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht using hmono1 t ht)
    have hlim_high := le_of_tendsto ((hfy_lim.const_mul κ₂).sub hNy_lim0)
      (by filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht using hmono2 t ht)
    exact ⟨y, hy, hy_crit, by linarith, by linarith⟩
  have hloc_const : ∀ x : M, ∃ c : ℝ, ∃ U ∈ 𝓝 x,
      ∀ w ∈ U, Tendsto (fun t ↦ f (flowOf v t w)) atTop (𝓝 c) := fun x ↦ by
    obtain ⟨y, hy, hy_crit, -, -⟩ := hex_lim x
    obtain ⟨W, hW, hW_lim⟩ := eventually_tendsto_flow_eq_at_crit hf hκ hκ₁_pos hgrad_sq rfl
      hv_sm hdom hdecay hdist hy_crit (hκ_bds y).1 (stdOrthonormalBasis ℝ (TangentSpace I y))
    have hW_int : interior W ∈ 𝓝 y := interior_mem_nhds.mpr hW
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (hy.eventually hW_int)
    set T₀ := max 0 T
    have hT₀_ge0 : 0 ≤ T₀ := le_max_left 0 T
    have hγT₀_int : flowOf v T₀ x ∈ interior W := hT T₀ (le_max_right 0 T)
    have hflowT_cont : ContinuousAt (flowOf v T₀) x :=
      (contMDiffAt_flowOf_comp le_rfl hv1 contMDiffAt_const contMDiffAt_id
        (hdom x T₀ hT₀_ge0)).continuousAt
    let U : Set M := {w : M | (T₀, w) ∈ flowDomain v ∧ flowOf v T₀ w ∈ interior W}
    have hU_nhds : U ∈ 𝓝 x := Filter.inter_mem
      ((continuous_const.prodMk continuous_id).continuousAt.eventually
        ((isOpen_flowDomain hv1).mem_nhds (hdom x T₀ hT₀_ge0)))
      (hflowT_cont.eventually (isOpen_interior.mem_nhds hγT₀_int))
    refine ⟨f y, U, hU_nhds, fun w hw ↦ ?_⟩
    have hw_lim := hW_lim (flowOf v T₀ w) (interior_subset hw.2)
    have hshift : Tendsto (fun t : ℝ ↦ f (flowOf v (t - T₀) (flowOf v T₀ w))) atTop (𝓝 (f y)) :=
      hw_lim.comp (Filter.tendsto_atTop_add_const_right atTop (-T₀) tendsto_id)
    refine hshift.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop T₀] with t ht
    have hadd := (flowOf_add hv1 hw.1 (hdom (flowOf v T₀ w) (t - T₀) (sub_nonneg.mpr ht))).2
    rw [add_sub_cancel] at hadd
    rw [hadd]
  obtain ⟨q₀⟩ := (inferInstance : ConnectedSpace M).toNonempty
  obtain ⟨z₀, hz₀_tend, _, _, _⟩ := hex_lim q₀
  have hq₀_lim : Tendsto (fun t ↦ f (flowOf v t q₀)) atTop (𝓝 (f z₀)) :=
    hf.continuous.continuousAt.tendsto.comp hz₀_tend
  let A : Set M := {x : M | Tendsto (fun t ↦ f (flowOf v t x)) atTop (𝓝 (f z₀))}
  have hA_open : IsOpen A := isOpen_iff_mem_nhds.mpr fun x hx ↦ by
    obtain ⟨c, U, hU, hU_lim⟩ := hloc_const x
    have hc_eq : c = f z₀ := tendsto_nhds_unique (hU_lim x (mem_of_mem_nhds hU)) hx
    filter_upwards [hU] with w hw
    change Tendsto (fun t ↦ f (flowOf v t w)) atTop (𝓝 (f z₀))
    rw [← hc_eq]
    exact hU_lim w hw
  have hAc_open : IsOpen Aᶜ := isOpen_iff_mem_nhds.mpr fun x hx ↦ by
    obtain ⟨c, U, hU, hU_lim⟩ := hloc_const x
    have hc_ne : c ≠ f z₀ := fun h ↦ hx (by
      change Tendsto (fun t ↦ f (flowOf v t x)) atTop (𝓝 (f z₀))
      rw [← h]
      exact hU_lim x (mem_of_mem_nhds hU))
    filter_upwards [hU] with w hw hwA
    exact hc_ne (tendsto_nhds_unique (hU_lim w hw) hwA)
  have hA_cl : IsClosed A := by
    have hc := hAc_open.isClosed_compl
    rwa [compl_compl] at hc
  have hA_univ : A = Set.univ :=
    (isClopen_iff.mp ⟨hA_cl, hA_open⟩).resolve_left
      (Set.nonempty_iff_ne_empty.mp ⟨q₀, hq₀_lim⟩)
  have hall_bds : ∀ x : M, κ₁ * (f x - f z₀) ≤ N x ∧ N x ≤ κ₂ * (f x - f z₀) := fun x ↦ by
    obtain ⟨y, hy, -, hlow, hhigh⟩ := hex_lim x
    have hxA : x ∈ A := hA_univ.symm ▸ mem_univ x
    have hfy : f y = f z₀ :=
      tendsto_nhds_unique (hf.continuous.continuousAt.tendsto.comp hy) hxA
    rw [hfy] at hlow hhigh
    exact ⟨hlow, hhigh⟩
  have hκ₂_pos : 0 < κ₂ := hκ₁_pos.trans_le ((hκ_bds z₀).1.trans (hκ_bds z₀).2)
  have hz₀_min : IsMinOn f Set.univ z₀ := fun x _ ↦ by
    change f z₀ ≤ f x
    have hhigh := (hall_bds x).2
    have hnn : 0 ≤ N x := sq_nonneg _
    have hsub_nn : 0 ≤ f x - f z₀ := nonneg_of_mul_nonneg_right (hnn.trans hhigh) hκ₂_pos
    linarith
  refine ⟨⟨z₀, hz₀_min⟩, fun x₀ hx₀ x ↦ ?_, fun ⟨x₁, x₂, hne⟩ C ↦ ?_⟩
  · have hfx₀ : f x₀ = f z₀ := le_antisymm (hx₀ (mem_univ z₀)) (hz₀_min (mem_univ x₀))
    rw [hfx₀]
    exact hall_bds x
  · have hex_reg : ∃ p : M, mgradient I f p ≠ 0 := by
      by_contra! hall0
      exact hne ((hf.mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero
        (fun q ↦ mgradient_eq_zero_iff.mp (hall0 q)) x₁ x₂)
    obtain ⟨p, hp⟩ := hex_reg
    have hNp_pos : 0 < N p := sq_pos_of_pos (norm_pos_iff.mpr hp)
    let W : Π y : M, TangentSpace I y := fun y ↦ (1 + N y)⁻¹ • mgradient I f y
    have hW_sm : CMDiff ∞ (T% W) := by
      have h1N : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ (1 + N y)⁻¹) :=
        (contMDiff_const.add hN_sm).inv₀ fun y ↦ by dsimp [N]; positivity
      exact h1N.smul_section hG_sm
    have hW1 : CMDiff 1 (T% W) := hW_sm.of_le (by simp)
    have hW_norm_le : ∀ y : M, ‖W y‖ ≤ 1 := fun y ↦ by
      have h1N_pos : 0 < 1 + N y := by dsimp [N]; positivity
      dsimp only [W]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1N_pos.le), inv_mul_le_iff₀ h1N_pos,
        mul_one]
      dsimp only [N]
      nlinarith [sq_nonneg (‖mgradient I f y‖ - 1)]
    have hW_dom : ∀ t : ℝ, 0 ≤ t → (t, p) ∈ flowDomain W := fun t ht ↦ by
      by_contra hnot
      have h0W : (0 : ℝ) ∈ maximalIntegralCurveInterval W p :=
        zero_mem_maximalIntegralCurveInterval hW1.contMDiffAt
      have hbdd : BddAbove (maximalIntegralCurveInterval W p) := ⟨t, fun s hs ↦ by
        by_contra! hts
        exact hnot (mem_flowDomain.mpr
          (ordConnected_maximalIntegralCurveInterval.out h0W hs ⟨ht, hts.le⟩))⟩
      set B_sup := sSup (maximalIntegralCurveInterval W p)
      have _ : ProperSpace M := ((tfae_expDomain_eq_univ (I := I) p).out 3 2).mp ‹_›
      have hmaps : MapsTo (maximalIntegralCurve W p) (maximalIntegralCurveInterval W p ∩ Ici 0)
          (Metric.closedBall p B_sup) := by
        rintro s ⟨hsI, hs0⟩
        rw [Metric.mem_closedBall, dist_comm, ← flowOf_apply]
        have hIcc : Icc 0 s ⊆ {r | (r, p) ∈ flowDomain W} := fun r hr ↦
          mem_flowDomain.mpr (ordConnected_maximalIntegralCurveInterval.out h0W hsI hr)
        have hd := dist_flowOf_le_of_norm_le hW_sm p (mem_Ici.mp hs0) hIcc
          (g := fun _ ↦ (1 : ℝ)) (ψ := id) continuousOn_const
          (fun r _ ↦ hW_norm_le _) (fun r _ ↦ hasDerivAt_id r)
        rw [flowOf_zero, id_eq, id_eq, sub_zero] at hd
        exact hd.trans (le_csSup hbdd hsI)
      have hIci := Ici_subset_maximalIntegralCurveInterval_of_isCompact_of_mapsTo hW1
        (isCompact_closedBall p B_sup) hmaps
      exact hnot (mem_flowDomain.mpr (hIci ht))
    have hNW_ge : ∀ t : ℝ, 0 ≤ t → N p ≤ N (flowOf W t p) := fun t ht ↦ by
      have hIcc : Icc 0 t ⊆ {r | (r, p) ∈ flowDomain W} := fun r hr ↦ hW_dom r hr.1
      have hdN : ∀ r ∈ Icc 0 t, HasDerivAt (fun s ↦ N (flowOf W s p))
          (κ (flowOf W r p) * N (flowOf W r p) / (1 + N (flowOf W r p))) r := fun r hr ↦ by
        have hd := hasDerivAt_comp_flowOf hW1 (hIcc hr) (hN_sm.mdifferentiable (by simp) _)
        refine hd.congr_deriv ?_
        rw [hmv_N]
        dsimp only [W, N]
        rw [map_smul, smul_eq_mul, ← inner_mgradient, real_inner_self_eq_norm_sq]
        ring
      have hle := le_of_hasDerivAt_nonneg (g := fun s ↦ N (flowOf W s p)) ht
        (fun r hr ↦ (hdN r hr).continuousAt.continuousWithinAt)
        (fun r hr ↦ hdN r ⟨hr.1.le, hr.2.le⟩)
        (fun r hr ↦ by
          have hk := hκ₁_pos.le.trans (hκ_bds (flowOf W r p)).1
          have hnn : 0 ≤ N (flowOf W r p) := sq_nonneg _
          exact div_nonneg (mul_nonneg hk hnn) (by linarith))
      simpa [flowOf_zero] using hle
    set slope_p : ℝ := N p / (1 + N p)
    have hslope_pos : 0 < slope_p := div_pos hNp_pos (by linarith)
    have hfW_ge : ∀ t : ℝ, 0 ≤ t → f p + slope_p * t ≤ f (flowOf W t p) := fun t ht ↦ by
      have hIcc : Icc 0 t ⊆ {r | (r, p) ∈ flowDomain W} := fun r hr ↦ hW_dom r hr.1
      have hdf : ∀ r ∈ Icc 0 t, HasDerivAt (fun s ↦ f (flowOf W s p))
          (N (flowOf W r p) / (1 + N (flowOf W r p))) r := fun r hr ↦ by
        have hd := hasDerivAt_comp_flowOf hW1 (hIcc hr) (hf.mdifferentiable (by simp) _)
        refine hd.congr_deriv ?_
        dsimp only [W, N]
        rw [map_smul, smul_eq_mul, ← inner_mgradient, real_inner_self_eq_norm_sq]
        ring
      have hle := le_of_hasDerivAt_nonneg (g := fun s ↦ f (flowOf W s p) - slope_p * s) ht
        (fun r hr ↦ ((hdf r hr).sub
          (((hasDerivAt_id' r).const_mul slope_p).congr_deriv
            (mul_one _))).continuousAt.continuousWithinAt)
        (fun r hr ↦ (hdf r ⟨hr.1.le, hr.2.le⟩).sub
          (((hasDerivAt_id' r).const_mul slope_p).congr_deriv (mul_one _)))
        (fun r hr ↦ by
          have hNge := hNW_ge r hr.1.le
          have h1 : 0 < 1 + N p := by linarith
          have h2 : 0 < 1 + N (flowOf W r p) := by linarith
          have hquot : slope_p ≤ N (flowOf W r p) / (1 + N (flowOf W r p)) := by
            dsimp only [slope_p]
            rw [div_le_div_iff₀ h1 h2]
            linarith
          linarith)
      simp only [flowOf_zero, mul_zero, sub_zero] at hle
      linarith
    set T_big : ℝ := max 0 ((C - f p + 1) / slope_p)
    have hT_big_nn : 0 ≤ T_big := le_max_left _ _
    refine ⟨flowOf W T_big p, ?_⟩
    have h1 := hfW_ge T_big hT_big_nn
    have h2 : C - f p + 1 ≤ slope_p * T_big := by
      have hm : (C - f p + 1) / slope_p ≤ T_big := le_max_right _ _
      rwa [div_le_iff₀ hslope_pos, mul_comm] at hm
    linarith

/-- **Global maximum, unboundedness below, and two-sided gradient bounds** for any smooth function
$f \in C^\infty(M)$ on a complete, connected, boundaryless smooth Riemannian manifold satisfying
$\nabla(\|\nabla f\|^2) = \kappa\,\nabla f$ with $-\kappa_2 \le \kappa \le -\kappa_1 < 0$. -/
theorem isMaxOn_and_norm_mgradient_sq_bounds_of_mgradient_norm_sq_eq_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [ConnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {f κ : M → ℝ} {κ₁ κ₂ : ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hκ : ContMDiff I 𝓘(ℝ) ∞ κ)
    (hκ₁_pos : 0 < κ₁) (hκ_bds : ∀ x : M, -κ₂ ≤ κ x ∧ κ x ≤ -κ₁)
    (hgrad_sq : ∀ x : M, mgradient I (fun y ↦ ‖mgradient I f y‖ ^ 2) x = κ x • mgradient I f x) :
    (∃ x₀ : M, IsMaxOn f Set.univ x₀) ∧
      (∀ x₀ : M, IsMaxOn f Set.univ x₀ → ∀ x : M,
        κ₁ * (f x₀ - f x) ≤ ‖mgradient I f x‖ ^ 2 ∧
          ‖mgradient I f x‖ ^ 2 ≤ κ₂ * (f x₀ - f x)) ∧
      ((∃ x y : M, f x ≠ f y) → ∀ C : ℝ, ∃ x : M, f x < C) := by
  let f' : M → ℝ := fun x ↦ -f x
  let κ' : M → ℝ := fun x ↦ -κ x
  have hf'_smul : f' = (-1 : ℝ) • f := funext fun x ↦ by simp [f']
  have hf' : ContMDiff I 𝓘(ℝ) ∞ f' := hf.neg
  have hκ' : ContMDiff I 𝓘(ℝ) ∞ κ' := hκ.neg
  have hnorm_eq : (fun y : M ↦ ‖mgradient I f' y‖ ^ 2) = fun y : M ↦ ‖mgradient I f y‖ ^ 2 := by
    ext y
    rw [hf'_smul, mgradient_smul, Pi.smul_apply, neg_one_smul, norm_neg]
  have hgrad_sq' : ∀ x : M,
      mgradient I (fun y ↦ ‖mgradient I f' y‖ ^ 2) x = κ' x • mgradient I f' x := fun x ↦ by
    rw [hnorm_eq, hgrad_sq x, hf'_smul, mgradient_smul, Pi.smul_apply, neg_one_smul]
    dsimp only [κ']
    rw [smul_neg, neg_smul, neg_neg]
  obtain ⟨⟨x₀, hx₀⟩, hbds, hunb⟩ :=
    isMinOn_and_norm_mgradient_sq_bounds_of_mgradient_norm_sq_eq_smul (κ₁ := κ₁) (κ₂ := κ₂)
      hf' hκ' hκ₁_pos
      (fun x ↦ ⟨by dsimp [κ']; linarith [(hκ_bds x).2], by dsimp [κ']; linarith [(hκ_bds x).1]⟩)
      hgrad_sq'
  have hx₀_max : IsMaxOn f Set.univ x₀ := by
    rw [isMaxOn_iff]
    intro x hx
    have h : f' x₀ ≤ f' x := hx₀ hx
    dsimp only [f'] at h
    linarith
  refine ⟨⟨x₀, hx₀_max⟩, fun y₀ hy₀ x ↦ ?_, fun ⟨x₁, x₂, hne⟩ C ↦ ?_⟩
  · have hy₀_min : IsMinOn f' Set.univ y₀ := by
      rw [isMinOn_iff]
      intro z hz
      have h : f z ≤ f y₀ := hy₀ hz
      dsimp only [f']
      linarith
    have hb := hbds y₀ hy₀_min x
    have hnorm_x := congrFun hnorm_eq x
    dsimp only [f'] at hb hnorm_x
    rw [hnorm_x] at hb
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · obtain ⟨x, hx⟩ := hunb ⟨x₁, x₂, fun h ↦ hne (by dsimp only [f'] at h; linarith)⟩ (-C)
    dsimp only [f'] at hx
    exact ⟨x, by linarith⟩

end CollinearGradientEstimates

end Manifold
