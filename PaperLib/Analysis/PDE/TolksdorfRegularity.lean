/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import PaperLib.Analysis.PDE.Tolksdorf.AffineRescaling
import PaperLib.Analysis.PDE.Tolksdorf.FluxSobolev
import PaperLib.Analysis.PDE.Tolksdorf.UnitBallGradient
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Tolksdorf Interior $C^{1,\alpha}$ Gradient Regularity and $W^{1,2}$ Flux Estimates

This module proves the canonical interior regularity theorems of Tolksdorf (1984) and
DiBenedetto (1983) for bounded weak solutions of the inhomogeneous $p$-Laplace equation
$-\Delta_p u = f$ on Euclidean balls $B_R(x_0) \subseteq \mathbb{R}^N$ ($N \ge 1$) strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), derives direct corollaries,
and proves unconditional base-case witnesses and hypothesis-sharpness counterexamples:

1. **Tolksdorf--DiBenedetto interior $C^{1,\alpha}$ gradient estimate**
   (`PaperLib.NonlinearPotentialPDE.tolksdorf_gradient_bound`): for $1 < p$, any weak solution
   $u \in W^{1,p}(B_R)$ of $-\Delta_p u = f$ with $\|u\|_{L^\infty(B_R)} \le M_v$ and
   $\|f\|_{L^\infty(B_R)} \le M_f$ admits a $C^1$ representative $v$ on $B_{R/2}$ satisfying the
   scale-invariant $L^\infty$ and $\alpha$-Hölder gradient estimates with constant $C(N, p)$ and
   exponent $\alpha(N, p) \in (0, 1)$.
2. **Tolksdorf nonlinear flux $W^{1,2}$ (weighted Hessian) estimate**
   (`PaperLib.NonlinearPotentialPDE.tolksdorf_weighted_hessian_bound`): for $2 \le p$, any weak
   solution $u \in W^{1,p}(B_R)$ of $-\Delta_p u = f$ with $\|\nabla u\|_{L^\infty(B_R)} \le M_g$
   and $\|f\|_{L^\infty(B_R)} \le M_f$ has nonlinear flux
   $J_p(\nabla u) \in W^{1,2}(B_{R/2}; \mathbb{R}^N)$ controlled by
   $C(N, p) \, \mathrm{vol}(B_{R/2}) \, \bigl((M_g^{p-1} / R)^2 + M_f^2\bigr)$.
3. **Unit-ball and homogeneous specializations**
   (`PaperLib.NonlinearPotentialPDE.tolksdorf_gradient_bound_ball_one`,
   `PaperLib.NonlinearPotentialPDE.tolksdorf_gradient_bound_harmonic`,
   `PaperLib.NonlinearPotentialPDE.tolksdorf_weighted_hessian_bound_harmonic`).
4. **Affine base cases and private sharpness counterexamples**
   (`PaperLib.NonlinearPotentialPDE.tolksdorf_gradient_bound_affine`,
   `PaperLib.NonlinearPotentialPDE.tolksdorf_weighted_hessian_linear`).

## Main results

* `PaperLib.NonlinearPotentialPDE.tolksdorf_gradient_bound`,
  `PaperLib.NonlinearPotentialPDE.tolksdorf_weighted_hessian_bound`.
* `PaperLib.NonlinearPotentialPDE.tolksdorf_gradient_bound_ball_one`,
  `PaperLib.NonlinearPotentialPDE.tolksdorf_gradient_bound_harmonic`,
  `PaperLib.NonlinearPotentialPDE.tolksdorf_weighted_hessian_bound_harmonic`.
* `PaperLib.NonlinearPotentialPDE.tolksdorf_gradient_bound_affine`,
  `PaperLib.NonlinearPotentialPDE.tolksdorf_weighted_hessian_linear`.

## References

* P. Tolksdorf, *Regularity for a more general class of quasilinear elliptic equations*,
  J. Differential Equations 51 (1984), no. 1, 126--150, Theorem 1 and Proposition 1.
* E. DiBenedetto, *$C^{1+\alpha}$ local regularity of weak solutions of degenerate elliptic
  equations*, Nonlinear Anal. 7 (1983), no. 8, 827--850.
* A. Cianchi and V. G. Maz'ya, *Second-order two-sided estimates in nonlinear elliptic
  problems*, Arch. Ration. Mech. Anal. 229 (2018), no. 2, 569--599, Theorem 1.1.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open TauCeti TauCeti.PDE
open scoped Distributions ENNReal Gradient InnerProductSpace Topology

namespace PaperLib.NonlinearPotentialPDE

/-! ### 1. Canonical Tolksdorf Regularity Theorems -/

section MainTheorems

/-- **Tolksdorf--DiBenedetto Interior $C^{1,\alpha}$ Gradient Regularity (Tolksdorf 1984, Thm. 1;
DiBenedetto 1983)**: for $N \ge 1$ and $1 < p$, there exist constants $C > 0$ and
$\alpha \in (0, 1)$ depending only on $N$ and $p$ such that for every ball $B_R(x_0) \subseteq
\mathbb{R}^N$ ($R > 0$), every bounded measurable source $|f| \le M_f$ ($M_f \ge 0$), and every
weak solution $u \in W^{1,p}(B_R(x_0))$ of $-\Delta_p u = f$ with $|u| \le M_v$ a.e. ($M_v \ge 0$),
$u$ admits a $C^1$ representative $v$ on $B_{R/2}(x_0)$ agreeing a.e. with $u$ and $\nabla u$,
satisfying the scale-invariant $L^\infty$ gradient estimate and $\alpha$-Hölder gradient estimate
on $B_{R/2}(x_0)$. -/
theorem tolksdorf_gradient_bound {N : ℕ} [NeZero N] {p : ℝ} (hp : 1 < p) :
    ∃ C α : ℝ, 0 < C ∧ α ∈ Set.Ioo 0 1 ∧
      ∀ [Fact (1 ≤ ENNReal.ofReal p)] {x₀ : EuclideanSpace ℝ (Fin N)} {R M_v M_f : ℝ},
        0 < R → 0 ≤ M_v → 0 ≤ M_f →
        ∀ {f : EuclideanSpace ℝ (Fin N) → ℝ},
          AEStronglyMeasurable f (volume.restrict (ball x₀ R)) →
          (∀ᵐ x ∂volume.restrict (ball x₀ R), |f x| ≤ M_f) →
        ∀ {u : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)},
          (∀ᵐ x ∂volume.restrict (ball x₀ R), |W1p.value u x| ≤ M_v) →
          (∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
            ∫ x in ball x₀ R,
              ⟪pLaplaceVec p (W1p.gradient u x),
                ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
            ∫ x in ball x₀ R, f x * φ x) →
          ∃ v : EuclideanSpace ℝ (Fin N) → ℝ,
            ContDiffOn ℝ 1 v (ball x₀ (R / 2)) ∧
            W1p.value u =ᵐ[volume.restrict (ball x₀ (R / 2))] v ∧
            W1p.gradient u =ᵐ[volume.restrict (ball x₀ (R / 2))] ∇ v ∧
            (∀ x ∈ ball x₀ (R / 2),
              ‖∇ v x‖ ≤ C * (M_v / R + (R * M_f) ^ (1 / (p - 1)))) ∧
            (∀ x ∈ ball x₀ (R / 2), ∀ y ∈ ball x₀ (R / 2),
              ‖∇ v x - ∇ v y‖ ≤
                C * (M_v / R + (R * M_f) ^ (1 / (p - 1))) *
                  (‖x - y‖ / R) ^ α) := by
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨C, α, hC, hα, hunit⟩ := pLaplace_unitBall_c1alpha_bound (N := N) hp
  refine ⟨C, α, hC, hα, fun {hfact x₀ R M_v M_f} hR hMv hMf {f} hf_meas hf_bdd {u} hu_bdd hpde ↦ ?_⟩
  let A : ℝ := M_v / R + (R * M_f) ^ (1 / (p - 1))
  have hA_nn : 0 ≤ A := by positivity
  have hsub_half : ball x₀ (R / 2) ⊆ ball x₀ R := ball_subset_ball (by linarith)
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hMvR0 : M_v / R = 0 := le_antisymm (by
        have h1 : 0 ≤ (R * M_f) ^ (1 / (p - 1)) := by positivity
        linarith [hA0.symm]) (div_nonneg hMv hR.le)
    have hMv0 : M_v = 0 := (div_eq_zero_iff.mp hMvR0).resolve_right hR.ne'
    have hu0 : W1p.value u =ᵐ[volume.restrict (ball x₀ R)] (0 : E → ℝ) :=
      hu_bdd.mono fun x hx ↦ abs_nonpos_iff.mp (hx.trans_eq hMv0)
    have hwd0 : HasWeakFDerivOn volume ⟨ball x₀ R, isOpen_ball⟩ (0 : E → ℝ)
        (fun x ↦ innerSL ℝ (W1p.gradient u x)) :=
      (W1p.hasWeakFDerivOn u).congr_ae hu0
    have hwd_zero : HasWeakFDerivOn volume ⟨ball x₀ R, isOpen_ball⟩ (0 : E → ℝ)
        (0 : E → StrongDual ℝ E) :=
      hasWeakFDerivOn_zero
    have hgrad0 : W1p.gradient u =ᵐ[volume.restrict (ball x₀ R)] (0 : E → E) :=
      (hwd0.ae_eq hwd_zero).mono fun x hx ↦
        (InnerProductSpace.toDual ℝ E).injective (hx.trans (map_zero (innerSL ℝ)).symm)
    have hgz : ∀ z : E, ∇ (fun _ : E ↦ (0 : ℝ)) z = 0 := fun z ↦ by
      change ∇ (Function.const E (0 : ℝ)) z = 0
      exact gradient_const z 0
    refine ⟨fun _ ↦ (0 : ℝ), contDiffOn_const,
      ae_restrict_of_ae_restrict_of_subset hsub_half hu0,
      (ae_restrict_of_ae_restrict_of_subset hsub_half hgrad0).mono fun x hx ↦ ?_,
      fun x _ ↦ ?_, fun x _ y _ ↦ ?_⟩
    · rw [hgz x]; exact hx
    · rw [hgz x, norm_zero]; positivity
    · rw [hgz x, hgz y, sub_self, norm_zero]; positivity
  · have hp1 : 0 < p - 1 := sub_pos.mpr hp
    obtain ⟨u₁, hu₁_val, hu₁_grad, hf₁_meas, hf₁_bdd, hu₁_pde⟩ :=
      pLaplace_affine_rescale_ball hp hR hA_pos hMf hf_meas hf_bdd hpde
    let Φ : E → E := fun z ↦ x₀ + R • z
    let Ψ : E → E := fun x ↦ R⁻¹ • (x - x₀)
    have hΦ_cont : Continuous Φ := continuous_const.add (continuous_id.const_smul R)
    have hΨ_cont : Continuous Ψ := (continuous_id.sub continuous_const).const_smul R⁻¹
    have hΦΨ : ∀ x, Φ (Ψ x) = x := fun x ↦ by simp [Φ, Ψ, smul_smul, mul_inv_cancel₀ hR.ne']
    have hmap_ac : Measure.map Φ (volume.restrict (ball (0 : E) 1)) ≪ volume.restrict (ball x₀ R) :=
      map_affine_ball_ac hR
    have hu₁_val_bdd : ∀ᵐ z ∂volume.restrict (ball (0 : E) 1), |W1p.value u₁ z| ≤ 1 := by
      have hMv_le : M_v ≤ A * R := by
        have h1 : M_v / R ≤ A := le_add_of_nonneg_right (by positivity)
        exact (div_le_iff₀ hR).mp h1
      filter_upwards [hu₁_val, ae_of_ae_map hΦ_cont.aemeasurable (hmap_ac hu_bdd)] with z hz1 hz2
      rw [hz1, abs_mul, abs_of_pos (inv_pos.2 (mul_pos hA_pos hR))]
      exact (mul_le_mul_of_nonneg_left hz2 (inv_nonneg.2 (mul_pos hA_pos hR).le)).trans
        ((inv_mul_le_iff₀ (mul_pos hA_pos hR)).2 (by linarith))
    have hf₁_bdd_one : ∀ᵐ z ∂volume.restrict (ball (0 : E) 1),
        |(R / A ^ (p - 1)) * f (Φ z)| ≤ 1 := by
      have hRMf_le : R * M_f ≤ A ^ (p - 1) := by
        have h1 : (R * M_f) ^ (1 / (p - 1)) ≤ A := le_add_of_nonneg_left (div_nonneg hMv hR.le)
        have h2 := Real.rpow_le_rpow (by positivity) h1 hp1.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp1.ne', Real.rpow_one] at h2
        exact h2
      filter_upwards [hf₁_bdd] with z hz
      exact hz.trans ((div_le_one (Real.rpow_pos_of_pos hA_pos _)).2 hRMf_le)
    obtain ⟨v₁, hv₁_cd, hu₁v₁, hu₁gv₁, hv₁_bnd, hv₁_hol⟩ :=
      hunit hf₁_meas hf₁_bdd_one hu₁_val_bdd hu₁_pde
    let v : E → ℝ := fun x ↦ (A * R) * v₁ (Ψ x)
    have hΨ_maps_half : MapsTo Ψ (ball x₀ (R / 2)) (ball (0 : E) (1 / 2)) := fun x hx ↦ by
      rw [mem_ball, dist_zero_right, show Ψ x = R⁻¹ • (x - x₀) from rfl, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hR.le), inv_mul_lt_iff₀ hR]
      rw [mem_ball, dist_eq_norm] at hx
      linarith
    have hΨ_smooth : ContDiff ℝ 1 Ψ := (contDiff_id.sub contDiff_const).const_smul R⁻¹
    have hv_cd : ContDiffOn ℝ 1 v (ball x₀ (R / 2)) :=
      contDiffOn_const.mul (hv₁_cd.comp hΨ_smooth.contDiffOn hΨ_maps_half)
    have hmap_half_ac : Measure.map Ψ (volume.restrict (ball x₀ (R / 2))) ≪
        volume.restrict (ball (0 : E) (1 / 2)) := by
      simpa only [show R * (1 / 2 : ℝ) = R / 2 by ring] using
        map_inv_affine_ball_ac (x₀ := x₀) (r := 1 / 2) hR (by norm_num)
    have hsub_unit_half : ball (0 : E) (1 / 2) ⊆ ball (0 : E) 1 := ball_subset_ball (by norm_num)
    have hu_val_half : W1p.value u =ᵐ[volume.restrict (ball x₀ (R / 2))] v := by
      have hp1_eq : (fun z ↦ (A * R)⁻¹ * W1p.value u (Φ z)) =ᵐ[
          volume.restrict (ball (0 : E) (1 / 2))] v₁ := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_unit_half hu₁_val, hu₁v₁] with
          z hz1 hz2
        exact hz1.symm.trans hz2
      filter_upwards [ae_of_ae_map hΨ_cont.aemeasurable (hmap_half_ac hp1_eq)] with x hx
      change (A * R)⁻¹ * W1p.value u (Φ (Ψ x)) = v₁ (Ψ x) at hx
      rw [hΦΨ x] at hx
      calc W1p.value u x = (A * R) * ((A * R)⁻¹ * W1p.value u x) := by
            field_simp [hA_pos.ne', hR.ne']
        _ = (A * R) * v₁ (Ψ x) := by rw [hx]
    have hgrad_v : ∀ x ∈ ball x₀ (R / 2), ∇ v x = A • ∇ v₁ (Ψ x) := fun x hx ↦ by
      have hv₁_at : DifferentiableAt ℝ v₁ (Ψ x) :=
        (hv₁_cd.differentiableOn one_ne_zero (Ψ x) (hΨ_maps_half hx)).differentiableAt
          (isOpen_ball.mem_nhds (hΨ_maps_half hx))
      have hΨ_has : HasFDerivAt Ψ (R⁻¹ • ContinuousLinearMap.id ℝ E) x := by
        have hΨ_eq : Ψ = fun y ↦ (R⁻¹ • ContinuousLinearMap.id ℝ E) y - R⁻¹ • x₀ :=
          funext fun y ↦ by simp [Ψ, smul_sub]
        rw [hΨ_eq]
        exact ((R⁻¹ • ContinuousLinearMap.id ℝ E).hasFDerivAt (x := x)).sub_const (R⁻¹ • x₀)
      have hcomp : HasFDerivAt (fun y ↦ v₁ (Ψ y))
          ((fderiv ℝ v₁ (Ψ x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ E)) x :=
        hv₁_at.hasFDerivAt.comp x hΨ_has
      have hv_has : HasFDerivAt v
          ((A * R) • ((fderiv ℝ v₁ (Ψ x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ E))) x :=
        hcomp.const_mul (A * R)
      have hscale : (A * R) • ((fderiv ℝ v₁ (Ψ x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ E)) =
          A • fderiv ℝ v₁ (Ψ x) := by
        ext w
        simp only [smul_apply, ContinuousLinearMap.comp_apply, map_smul,
          ContinuousLinearMap.id_apply, smul_eq_mul]
        rw [← mul_assoc, mul_assoc A R R⁻¹, mul_inv_cancel₀ hR.ne', mul_one]
      have hgrad_eq : ∇ v x = (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ v x) := rfl
      rw [hgrad_eq, hv_has.fderiv, hscale, map_smul]
      rfl
    have hu_grad_half : W1p.gradient u =ᵐ[volume.restrict (ball x₀ (R / 2))] ∇ v := by
      have hp1_eq : (fun z ↦ A⁻¹ • W1p.gradient u (Φ z)) =ᵐ[
          volume.restrict (ball (0 : E) (1 / 2))] ∇ v₁ := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_unit_half hu₁_grad, hu₁gv₁] with
          z hz1 hz2
        exact hz1.symm.trans hz2
      filter_upwards [ae_of_ae_map hΨ_cont.aemeasurable (hmap_half_ac hp1_eq),
        ae_restrict_mem measurableSet_ball] with x hx hxB
      change A⁻¹ • W1p.gradient u (Φ (Ψ x)) = ∇ v₁ (Ψ x) at hx
      rw [hΦΨ x] at hx
      rw [hgrad_v x hxB, ← hx, smul_smul, mul_inv_cancel₀ hA_pos.ne', one_smul]
    refine ⟨v, hv_cd, hu_val_half, hu_grad_half, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
    · rw [hgrad_v x hx, norm_smul, Real.norm_of_nonneg hA_nn, mul_comm C A]
      exact mul_le_mul_of_nonneg_left (hv₁_bnd (Ψ x) (hΨ_maps_half hx)) hA_nn
    · rw [hgrad_v x hx, hgrad_v y hy, ← smul_sub, norm_smul, Real.norm_of_nonneg hA_nn]
      have hdist : ‖Ψ x - Ψ y‖ = ‖x - y‖ / R := by
        have hsub : Ψ x - Ψ y = R⁻¹ • (x - y) := by simp only [Ψ]; module
        rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), inv_mul_eq_div]
      calc A * ‖∇ v₁ (Ψ x) - ∇ v₁ (Ψ y)‖
          ≤ A * (C * ‖Ψ x - Ψ y‖ ^ α) :=
            mul_le_mul_of_nonneg_left (hv₁_hol (Ψ x) (hΨ_maps_half hx) (Ψ y) (hΨ_maps_half hy))
              hA_nn
        _ = C * A * (‖x - y‖ / R) ^ α := by rw [hdist]; ring

/-- **Tolksdorf Nonlinear Flux $W^{1,2}$ (Weighted Hessian) Estimate (Tolksdorf 1984, Prop. 1)**:
for $N \ge 1$ and $2 \le p$, there exists $C > 0$ depending only on $N$ and $p$ such that for every
ball $B_R(x_0) \subseteq \mathbb{R}^N$ ($R > 0$), every bounded measurable source $|f| \le M_f$
($M_f \ge 0$), and every weak solution $u \in W^{1,p}(B_R(x_0))$ of $-\Delta_p u = f$ with
$\|\nabla u\| \le M_g$ a.e. ($M_g \ge 0$), each coordinate component $i \in \{0, \dots, N - 1\}$
of the nonlinear flux $x \mapsto J_p(\nabla u(x))$ belongs to $W^{1,2}(B_{R/2}(x_0))$, with total
$L^2$ gradient energy bounded by
$C \, \mathrm{vol}(B_{R/2}(x_0)) \, \bigl((M_g^{p-1} / R)^2 + M_f^2\bigr)$. -/
theorem tolksdorf_weighted_hessian_bound {N : ℕ} [NeZero N] {p : ℝ} (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ [Fact (1 ≤ ENNReal.ofReal p)] {x₀ : EuclideanSpace ℝ (Fin N)} {R M_g M_f : ℝ},
        0 < R → 0 ≤ M_g → 0 ≤ M_f →
        ∀ {f : EuclideanSpace ℝ (Fin N) → ℝ},
          AEStronglyMeasurable f (volume.restrict (ball x₀ R)) →
          (∀ᵐ x ∂volume.restrict (ball x₀ R), |f x| ≤ M_f) →
        ∀ {u : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)},
          (∀ᵐ x ∂volume.restrict (ball x₀ R), ‖W1p.gradient u x‖ ≤ M_g) →
          (∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
            ∫ x in ball x₀ R,
              ⟪pLaplaceVec p (W1p.gradient u x),
                ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
            ∫ x in ball x₀ R, f x * φ x) →
          ∃ w : Fin N → W1p volume ⟨ball x₀ (R / 2), isOpen_ball⟩ 2,
            (∀ i : Fin N,
              W1p.value (w i) =ᵐ[volume.restrict (ball x₀ (R / 2))]
                fun x ↦ (pLaplaceVec p (W1p.gradient u x)) i) ∧
            (∑ i : Fin N, ∫ x in ball x₀ (R / 2), ‖W1p.gradient (w i) x‖ ^ 2) ≤
              C * volume.real (ball x₀ (R / 2)) * ((M_g ^ (p - 1) / R) ^ 2 + M_f ^ 2) := by
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨C, hC, hunit⟩ := pLaplace_unitBall_flux_w12 (N := N) hp
  refine ⟨C, hC, fun {hfact x₀ R M_g M_f} hR hMg hMf {f} hf_meas hf_bdd {u} hu_grad hpde ↦ ?_⟩
  have hsub_half : ball x₀ (R / 2) ⊆ ball x₀ R := ball_subset_ball (by linarith)
  rcases eq_or_lt_of_le hMg with rfl | hMg_pos
  · have hgrad0 : W1p.gradient u =ᵐ[volume.restrict (ball x₀ R)] (0 : E → E) :=
      hu_grad.mono fun x hx ↦ norm_le_zero_iff.mp hx
    refine ⟨fun _ ↦ 0, fun i ↦ ?_, ?_⟩
    · have hw0 : W1p.value (0 : W1p volume ⟨ball x₀ (R / 2), isOpen_ball⟩ 2) =ᵐ[
          volume.restrict (ball x₀ (R / 2))] (0 : E → ℝ) := by
        rw [← W1p.valueL_apply, map_zero]
        exact Lp.coeFn_zero ℝ 2 _
      filter_upwards [hw0, ae_restrict_of_ae_restrict_of_subset hsub_half hgrad0] with x hx1 hx2
      rw [hx1, hx2, Pi.zero_apply, Pi.zero_apply, pLaplaceVec_zero]; rfl
    · have hzero : (∑ i : Fin N, ∫ x in ball x₀ (R / 2),
          ‖W1p.gradient (0 : W1p volume ⟨ball x₀ (R / 2), isOpen_ball⟩ 2) x‖ ^ 2) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [← W1p.gradientL_apply, map_zero]
          refine integral_eq_zero_of_ae ?_
          filter_upwards [Lp.coeFn_zero E 2 (volume.restrict (ball x₀ (R / 2)))] with x hx
          rw [hx]; simp
      rw [hzero]
      positivity
  · have hp1 : 1 < p := by linarith
    obtain ⟨u₁, _, hu₁_grad, hf₁_meas, hf₁_bdd, hu₁_pde⟩ :=
      pLaplace_affine_rescale_ball hp1 hR hMg_pos hMf hf_meas hf_bdd hpde
    let Φ : E → E := fun z ↦ x₀ + R • z
    let Ψ : E → E := fun x ↦ R⁻¹ • (x - x₀)
    have hΦ_cont : Continuous Φ := continuous_const.add (continuous_id.const_smul R)
    have hΨ_cont : Continuous Ψ := (continuous_id.sub continuous_const).const_smul R⁻¹
    have hΦΨ : ∀ x, Φ (Ψ x) = x := fun x ↦ by simp [Φ, Ψ, smul_smul, mul_inv_cancel₀ hR.ne']
    have hΨΦ : ∀ z, Ψ (Φ z) = z := fun z ↦ by simp [Φ, Ψ, smul_smul, inv_mul_cancel₀ hR.ne']
    have hmap_ac : Measure.map Φ (volume.restrict (ball (0 : E) 1)) ≪ volume.restrict (ball x₀ R) :=
      map_affine_ball_ac hR
    have hu₁_grad_bdd : ∀ᵐ z ∂volume.restrict (ball (0 : E) 1), ‖W1p.gradient u₁ z‖ ≤ 1 := by
      filter_upwards [hu₁_grad, ae_of_ae_map hΦ_cont.aemeasurable (hmap_ac hu_grad)] with z hz1 hz2
      rw [hz1, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hMg_pos.le)]
      exact (inv_mul_le_one₀ hMg_pos).2 hz2
    let Mf_tilde : ℝ := R * M_f / M_g ^ (p - 1)
    have hMf_tilde_nn : 0 ≤ Mf_tilde := div_nonneg (mul_nonneg hR.le hMf)
      (Real.rpow_nonneg hMg_pos.le _)
    obtain ⟨w₁, hw₁_val, hw₁_ener⟩ :=
      hunit hMf_tilde_nn hf₁_meas hf₁_bdd hu₁_grad_bdd hu₁_pde
    let Bhalf_unit : Opens E := ⟨ball (0 : E) (1 / 2), isOpen_ball⟩
    let Bhalf : Opens E := ⟨ball x₀ (R / 2), isOpen_ball⟩
    have hΨ_has : ∀ x : E, HasFDerivAt Ψ (R⁻¹ • ContinuousLinearMap.id ℝ E) x := fun x ↦ by
      have hΨ_eq : Ψ = fun y ↦ (R⁻¹ • ContinuousLinearMap.id ℝ E) y - R⁻¹ • x₀ :=
        funext fun y ↦ by simp [Ψ, smul_sub]
      rw [hΨ_eq]
      exact ((R⁻¹ • ContinuousLinearMap.id ℝ E).hasFDerivAt (x := x)).sub_const (R⁻¹ • x₀)
    have hΨ_diff : DifferentiableOn ℝ Ψ (Bhalf : Set E) := fun x _ ↦
      (hΨ_has x).differentiableAt.differentiableWithinAt
    have hΨ_inj : InjOn Ψ (Bhalf : Set E) := fun x₁ _ x₂ _ h ↦
      sub_left_inj.mp (smul_right_injective E (inv_ne_zero hR.ne') h)
    have hΨ_maps : MapsTo Ψ (Bhalf : Set E) (Bhalf_unit : Set E) := fun x hx ↦ by
      dsimp only [Bhalf, Bhalf_unit, Opens.coe_mk] at hx ⊢
      rw [mem_ball, dist_zero_right, show Ψ x = R⁻¹ • (x - x₀) from rfl, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hR.le), inv_mul_lt_iff₀ hR]
      rw [mem_ball, dist_eq_norm] at hx
      linarith
    have hΨ_norm : ∀ x ∈ (Bhalf : Set E), ‖fderiv ℝ Ψ x‖ ≤ R⁻¹ := fun x _ ↦ by
      rw [(hΨ_has x).fderiv, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
      exact mul_le_of_le_one_right (inv_nonneg.2 hR.le) ContinuousLinearMap.norm_id_le
    have hRinvN : 0 < (R⁻¹) ^ N := pow_pos (inv_pos.2 hR) N
    have hΨ_det : ∀ x ∈ (Bhalf : Set E), (R⁻¹) ^ N ≤ |(fderiv ℝ Ψ x).det| := fun x _ ↦ by
      rw [(hΨ_has x).fderiv]
      change (R⁻¹) ^ N ≤ |LinearMap.det (R⁻¹ • LinearMap.id)|
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
        abs_of_pos hRinvN]
    let w : Fin N → W1p volume Bhalf 2 := fun i ↦
      (M_g ^ (p - 1)) •
        W1p.compL Ψ ENNReal.ofNat_ne_top hΨ_diff hΨ_inj hΨ_maps hΨ_norm hRinvN hΨ_det (w₁ i)
    have hmap_half_ac : Measure.map Ψ (volume.restrict (ball x₀ (R / 2))) ≪
        volume.restrict (ball (0 : E) (1 / 2)) := by
      simpa only [show R * (1 / 2 : ℝ) = R / 2 by ring] using
        map_inv_affine_ball_ac (x₀ := x₀) (r := 1 / 2) hR (by norm_num)
    have hsub_unit_half : ball (0 : E) (1 / 2) ⊆ ball (0 : E) 1 := ball_subset_ball (by norm_num)
    refine ⟨w, fun i ↦ ?_, ?_⟩
    · have hw_comp : W1p.value (w i) =ᵐ[volume.restrict (ball x₀ (R / 2))]
          fun x ↦ M_g ^ (p - 1) * W1p.value (w₁ i) (Ψ x) := by
        have hsm : W1p.value (w i) = (M_g ^ (p - 1)) • W1p.value (W1p.compL Ψ ENNReal.ofNat_ne_top
            hΨ_diff hΨ_inj hΨ_maps hΨ_norm hRinvN hΨ_det (w₁ i)) := by
          dsimp only [w]
          rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
        have hcoe : W1p.value (w i) =ᵐ[volume.restrict (ball x₀ (R / 2))] fun x ↦
            M_g ^ (p - 1) * W1p.value (W1p.compL Ψ ENNReal.ofNat_ne_top hΨ_diff hΨ_inj hΨ_maps
              hΨ_norm hRinvN hΨ_det (w₁ i)) x := by
          change (W1p.value (w i) : E → ℝ) =ᵐ[_] _
          rw [hsm]
          filter_upwards [Lp.coeFn_smul (M_g ^ (p - 1))
            (W1p.value (W1p.compL Ψ ENNReal.ofNat_ne_top hΨ_diff hΨ_inj hΨ_maps hΨ_norm hRinvN
              hΨ_det (w₁ i)))] with x hx
          simpa only [Pi.smul_apply, smul_eq_mul] using hx
        refine hcoe.trans ?_
        filter_upwards [W1p.value_compL_ae Ψ ENNReal.ofNat_ne_top hΨ_diff hΨ_inj hΨ_maps
          hΨ_norm hRinvN hΨ_det (w₁ i)] with x hx
        rw [hx]
      have hpull_val := ae_of_ae_map hΨ_cont.aemeasurable (hmap_half_ac (hw₁_val i))
      have hpull_grad := ae_of_ae_map hΨ_cont.aemeasurable
        (hmap_half_ac (ae_restrict_of_ae_restrict_of_subset hsub_unit_half hu₁_grad))
      filter_upwards [hw_comp, hpull_val, hpull_grad] with x hx1 hx2 hx3
      change W1p.value (w₁ i) (Ψ x) = (pLaplaceVec p (W1p.gradient u₁ (Ψ x))) i at hx2
      change W1p.gradient u₁ (Ψ x) = M_g⁻¹ • W1p.gradient u (Φ (Ψ x)) at hx3
      rw [hΦΨ x] at hx3
      rw [hx1, hx2, hx3, pLaplaceVec_smul_of_nonneg hp1 (inv_nonneg.2 hMg_pos.le),
        PiLp.smul_apply, smul_eq_mul, Real.inv_rpow hMg_pos.le, ← mul_assoc,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hMg_pos _).ne', one_mul]
    · have hw_grad : ∀ i : Fin N, W1p.gradient (w i) =ᵐ[volume.restrict (ball x₀ (R / 2))]
          fun x ↦ (M_g ^ (p - 1) / R) • W1p.gradient (w₁ i) (Ψ x) := fun i ↦ by
        have hsm : W1p.gradient (w i) = (M_g ^ (p - 1)) • W1p.gradient (W1p.compL Ψ
            ENNReal.ofNat_ne_top hΨ_diff hΨ_inj hΨ_maps hΨ_norm hRinvN hΨ_det (w₁ i)) := by
          dsimp only [w]
          rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
        have hcoe : W1p.gradient (w i) =ᵐ[volume.restrict (ball x₀ (R / 2))] fun x ↦
            M_g ^ (p - 1) • W1p.gradient (W1p.compL Ψ ENNReal.ofNat_ne_top hΨ_diff hΨ_inj hΨ_maps
              hΨ_norm hRinvN hΨ_det (w₁ i)) x := by
          change (W1p.gradient (w i) : E → E) =ᵐ[_] _
          rw [hsm]
          exact Lp.coeFn_smul (M_g ^ (p - 1)) _
        filter_upwards [hcoe, W1p.gradient_compL_ae Ψ ENNReal.ofNat_ne_top hΨ_diff hΨ_inj
          hΨ_maps hΨ_norm hRinvN hΨ_det (w₁ i)] with x hx1 hx2
        rw [hx1, hx2, (hΨ_has x).fderiv, map_smul, ContinuousLinearMap.adjoint_id,
          smul_apply, ContinuousLinearMap.id_apply, smul_smul, div_eq_mul_inv]
      have hcov_half : ∀ g : E → ℝ,
          ∫ x in ball x₀ (R / 2), g (Ψ x) = R ^ N * ∫ z in ball (0 : E) (1 / 2), g z := fun g ↦ by
        have h := setIntegral_comp_affine_ball (x₀ := x₀) hR (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (fun x ↦ g (Ψ x))
        have h1 : ∀ z, g (Ψ (x₀ + R • z)) = g z := fun z ↦ by
          rw [show x₀ + R • z = Φ z from rfl, hΨΦ]
        simp_rw [h1, show R * (1 / 2 : ℝ) = R / 2 by ring] at h
        have hRN : R ^ N ≠ 0 := (pow_pos hR N).ne'
        calc ∫ x in ball x₀ (R / 2), g (Ψ x)
            = R ^ N * ((R ^ N)⁻¹ * ∫ x in ball x₀ (R / 2), g (Ψ x)) := by
              rw [← mul_assoc, mul_inv_cancel₀ hRN, one_mul]
          _ = R ^ N * ∫ z in ball (0 : E) (1 / 2), g z := by rw [← h]
      have hvol_scale : volume.real (ball x₀ (R / 2)) =
          R ^ N * volume.real (ball (0 : E) (1 / 2)) := by
        simpa [Measure.real, setIntegral_const, smul_eq_mul,
          mul_one] using hcov_half (fun _ ↦ (1 : ℝ))
      have hsum_eq :
          (∑ i : Fin N, ∫ x in ball x₀ (R / 2), ‖W1p.gradient (w i) x‖ ^ 2) =
            (M_g ^ (p - 1) / R) ^ 2 * R ^ N *
              (∑ i : Fin N, ∫ z in ball (0 : E) (1 / 2), ‖W1p.gradient (w₁ i) z‖ ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hint_congr :
            ∫ x in ball x₀ (R / 2), ‖W1p.gradient (w i) x‖ ^ 2 =
              (M_g ^ (p - 1) / R) ^ 2 *
                ∫ x in ball x₀ (R / 2), ‖W1p.gradient (w₁ i) (Ψ x)‖ ^ 2 := by
          rw [← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [hw_grad i] with x hx
          rw [hx, norm_smul, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hMg_pos.le _) hR.le),
            mul_pow]
        rw [hint_congr, hcov_half (fun z ↦ ‖W1p.gradient (w₁ i) z‖ ^ 2), mul_assoc]
      rw [hsum_eq]
      calc (M_g ^ (p - 1) / R) ^ 2 * R ^ N *
              (∑ i : Fin N, ∫ z in ball (0 : E) (1 / 2), ‖W1p.gradient (w₁ i) z‖ ^ 2)
          ≤ (M_g ^ (p - 1) / R) ^ 2 * R ^ N *
              (C * volume.real (ball (0 : E) (1 / 2)) * (1 + Mf_tilde ^ 2)) := by
            gcongr
        _ = C * (R ^ N * volume.real (ball (0 : E) (1 / 2))) *
              ((M_g ^ (p - 1) / R) ^ 2 * (1 + (R * M_f / M_g ^ (p - 1)) ^ 2)) := by
            dsimp only [Mf_tilde]; ring
        _ = C * volume.real (ball x₀ (R / 2)) * ((M_g ^ (p - 1) / R) ^ 2 + M_f ^ 2) := by
            rw [← hvol_scale]
            have hMp : M_g ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hMg_pos _).ne'
            field_simp [hR.ne', hMp]

end MainTheorems

/-! ### 2. Unit-Ball and Homogeneous Corollaries -/

section Corollaries

/-- **Unit-Ball Tolksdorf--DiBenedetto Gradient Estimate.** Specialization of
`tolksdorf_gradient_bound` to unit balls $B_1(x_0)$, yielding interior $C^{1,\alpha}$ estimates
on $B_{1/2}(x_0)$ with bound $C (M_v + M_f^{1/(p-1)})$. -/
theorem tolksdorf_gradient_bound_ball_one {N : ℕ} [NeZero N] {p : ℝ} (hp : 1 < p) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ α < 1 ∧
      ∀ [Fact (1 ≤ ENNReal.ofReal p)] {x₀ : EuclideanSpace ℝ (Fin N)} {M_v M_f : ℝ},
        0 ≤ M_v → 0 ≤ M_f →
        ∀ {f : EuclideanSpace ℝ (Fin N) → ℝ},
          AEStronglyMeasurable f (volume.restrict (ball x₀ 1)) →
          (∀ᵐ x ∂volume.restrict (ball x₀ 1), |f x| ≤ M_f) →
        ∀ {u : W1p volume ⟨ball x₀ 1, isOpen_ball⟩ (ENNReal.ofReal p)},
          (∀ᵐ x ∂volume.restrict (ball x₀ 1), |W1p.value u x| ≤ M_v) →
          (∀ φ : 𝓓(⟨ball x₀ 1, isOpen_ball⟩, ℝ),
            ∫ x in ball x₀ 1,
              ⟪pLaplaceVec p (W1p.gradient u x),
                ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
            ∫ x in ball x₀ 1, f x * φ x) →
          ∃ v : EuclideanSpace ℝ (Fin N) → ℝ,
            ContDiffOn ℝ 1 v (ball x₀ (1 / 2)) ∧
            W1p.value u =ᵐ[volume.restrict (ball x₀ (1 / 2))] v ∧
            W1p.gradient u =ᵐ[volume.restrict (ball x₀ (1 / 2))] ∇ v ∧
            (∀ x ∈ ball x₀ (1 / 2),
              ‖∇ v x‖ ≤ C * (M_v + M_f ^ (1 / (p - 1)))) ∧
            (∀ x ∈ ball x₀ (1 / 2), ∀ y ∈ ball x₀ (1 / 2),
              ‖∇ v x - ∇ v y‖ ≤
                C * (M_v + M_f ^ (1 / (p - 1))) * ‖x - y‖ ^ α) := by
  obtain ⟨C, α, hC, ⟨hα0, hα1⟩, hbound⟩ := tolksdorf_gradient_bound (N := N) hp
  refine ⟨C, α, hC, hα0, hα1, fun {hfact x₀ M_v M_f} hMv hMf {f} hf_m hf_b {u} hu_b hu_eq ↦ ?_⟩
  simpa only [div_one, one_mul] using
    hbound (x₀ := x₀) (R := 1) zero_lt_one hMv hMf hf_m hf_b hu_b hu_eq

/-- **Homogeneous Tolksdorf--DiBenedetto Gradient Estimate.** Specialization of
`tolksdorf_gradient_bound` to weakly $p$-harmonic functions ($f = 0$, $M_f = 0$), yielding
$L^\infty$ and $\alpha$-Hölder gradient estimates controlled by $C M_v / R$. -/
theorem tolksdorf_gradient_bound_harmonic {N : ℕ} [NeZero N] {p : ℝ} (hp : 1 < p) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ α < 1 ∧
      ∀ [Fact (1 ≤ ENNReal.ofReal p)] {x₀ : EuclideanSpace ℝ (Fin N)} {R M_v : ℝ},
        0 < R → 0 ≤ M_v →
        ∀ {u : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)},
          (∀ᵐ x ∂volume.restrict (ball x₀ R), |W1p.value u x| ≤ M_v) →
          (∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
            ∫ x in ball x₀ R,
              ⟪pLaplaceVec p (W1p.gradient u x),
                ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ = 0) →
          ∃ v : EuclideanSpace ℝ (Fin N) → ℝ,
            ContDiffOn ℝ 1 v (ball x₀ (R / 2)) ∧
            W1p.value u =ᵐ[volume.restrict (ball x₀ (R / 2))] v ∧
            W1p.gradient u =ᵐ[volume.restrict (ball x₀ (R / 2))] ∇ v ∧
            (∀ x ∈ ball x₀ (R / 2), ‖∇ v x‖ ≤ C * (M_v / R)) ∧
            (∀ x ∈ ball x₀ (R / 2), ∀ y ∈ ball x₀ (R / 2),
              ‖∇ v x - ∇ v y‖ ≤ C * (M_v / R) * (‖x - y‖ / R) ^ α) := by
  have hp_pos : (1 / (p - 1)) ≠ 0 := one_div_ne_zero (sub_pos.mpr hp).ne'
  obtain ⟨C, α, hC, ⟨hα0, hα1⟩, hbound⟩ := tolksdorf_gradient_bound (N := N) hp
  refine ⟨C, α, hC, hα0, hα1, fun {hfact x₀ R M_v} hR hMv {u} hu_b hu_eq ↦ ?_⟩
  have hres := hbound (x₀ := x₀) (R := R) hR hMv le_rfl (f := fun _ ↦ (0 : ℝ))
    aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by simp) hu_b
    fun φ ↦ by simpa only [zero_mul, integral_zero] using hu_eq φ
  simpa only [mul_zero, Real.zero_rpow hp_pos, add_zero] using hres

/-- **Homogeneous Tolksdorf Nonlinear Flux $W^{1,2}$ Estimate.** Specialization of
`tolksdorf_weighted_hessian_bound` to weakly $p$-harmonic functions ($f = 0$, $M_f = 0$). -/
theorem tolksdorf_weighted_hessian_bound_harmonic {N : ℕ} [NeZero N] {p : ℝ} (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ [Fact (1 ≤ ENNReal.ofReal p)] {x₀ : EuclideanSpace ℝ (Fin N)} {R M_g : ℝ},
        0 < R → 0 ≤ M_g →
        ∀ {u : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)},
          (∀ᵐ x ∂volume.restrict (ball x₀ R), ‖W1p.gradient u x‖ ≤ M_g) →
          (∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
            ∫ x in ball x₀ R,
              ⟪pLaplaceVec p (W1p.gradient u x),
                ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ = 0) →
          ∃ w : Fin N → W1p volume ⟨ball x₀ (R / 2), isOpen_ball⟩ 2,
            (∀ i : Fin N,
              W1p.value (w i) =ᵐ[volume.restrict (ball x₀ (R / 2))]
                fun x ↦ (pLaplaceVec p (W1p.gradient u x)) i) ∧
            (∑ i : Fin N, ∫ x in ball x₀ (R / 2), ‖W1p.gradient (w i) x‖ ^ 2) ≤
              C * volume.real (ball x₀ (R / 2)) * (M_g ^ (p - 1) / R) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := tolksdorf_weighted_hessian_bound (N := N) hp
  refine ⟨C, hC, fun {hfact x₀ R M_g} hR hMg {u} hu_g hu_eq ↦ ?_⟩
  have hres := hbound (x₀ := x₀) (R := R) hR hMg le_rfl (f := fun _ ↦ (0 : ℝ))
    aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by simp) hu_g
    fun φ ↦ by simpa only [zero_mul, integral_zero] using hu_eq φ
  simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] using hres

end Corollaries

/-! ### 3. Affine Base Cases and Sharpness Counterexamples (Standard Lean Axioms) -/

section BaseCasesAndSharpness

private lemma affine_mem_w1p_and_harmonic {N : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (p : ℝ)
    (x₀ ξ : EuclideanSpace ℝ (Fin N)) (c : ℝ) {R : ℝ} :
    let v : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ⟪ξ, x⟫_ℝ + c
    ContDiff ℝ ⊤ v ∧
      (∀ x : EuclideanSpace ℝ (Fin N), ∇ v x = ξ) ∧
      ∃ u : W1p volume ⟨ball x₀ R, isOpen_ball⟩ q,
        W1p.value u =ᵐ[volume.restrict (ball x₀ R)] v ∧
        W1p.gradient u =ᵐ[volume.restrict (ball x₀ R)] (fun _ ↦ ξ) ∧
        ∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
          ∫ x in ball x₀ R,
            ⟪pLaplaceVec p (W1p.gradient u x),
              ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
          ∫ x in ball x₀ R, (0 : ℝ) * φ x := by
  let B : Opens (EuclideanSpace ℝ (Fin N)) := ⟨ball x₀ R, isOpen_ball⟩
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin N)) := innerSL ℝ ξ
  let v : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ⟪ξ, x⟫_ℝ + c
  have hv_cd : ContDiff ℝ ⊤ v := ℓ.contDiff.add contDiff_const
  have hgrad_v : ∀ x : EuclideanSpace ℝ (Fin N), ∇ v x = ξ := fun x ↦ by
    have hfd : HasFDerivAt v ℓ x := by simpa [v, ℓ] using ℓ.hasFDerivAt.add_const c
    have hg : HasGradientAt v ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm ℓ) x :=
      hasGradientAt_iff_hasFDerivAt.2 (by simpa using hfd)
    rw [hg.gradient]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm_apply_apply ξ
  have hfin : IsFiniteMeasure (volume.restrict (ball x₀ R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isBounded_ball.measure_lt_top⟩
  obtain ⟨u₀, hu₀v, hu₀g⟩ :=
    W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (Omega := B) (p := q)
      isBounded_ball ℓ
  let u : W1p volume B q := u₀ + W1p.const c
  have huv : W1p.value u =ᵐ[volume.restrict (ball x₀ R)] v := by
    filter_upwards [W1p.value_add_const_ae u₀ c, hu₀v] with x hx1 hx2
    simpa [u, v, ℓ, hx2] using hx1
  have hug : W1p.gradient u =ᵐ[volume.restrict (ball x₀ R)] (fun _ ↦ ξ) := by
    rw [W1p.gradient_add_const]
    filter_upwards [hu₀g] with x hx
    rw [hx]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm_apply_apply ξ
  refine ⟨hv_cd, hgrad_v, u, huv, hug, fun φ ↦ ?_⟩
  have heq :
      (fun x ↦ ⟪pLaplaceVec p (W1p.gradient u x), ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ)
        =ᵐ[volume.restrict (ball x₀ R)]
      fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x (pLaplaceVec p ξ) := by
    filter_upwards [hug] with x hx
    rw [hx, real_inner_comm, inner_gradient_left,
      (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
  rw [integral_congr_ae heq]
  simp only [zero_mul, integral_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact TestFunction.integral_lineDeriv_eq_zero φ (pLaplaceVec p ξ)
  · intro x hx
    exact TauCeti.lineDeriv_of_notMem_tsupport (fun hxt ↦ hx (φ.tsupport_subset hxt)) _

/-- **Affine Base Case for Tolksdorf Gradient Regularity (Standard Lean Axioms).**
For every dimension $N \in \mathbb{N}$, exponent $p > 1$, center $x_0 \in \mathbb{R}^N$, radius
$R > 0$, exponent $\alpha \in \mathbb{R}$, gradient vector $\xi \in \mathbb{R}^N$, and offset $c \in
\mathbb{R}$, the affine function $v(x) = \langle \xi, x\rangle + c$ represents a weakly
$p$-harmonic Sobolev function $u \in W^{1,p}(B_R(x_0))$ with $L^\infty$ bound
$M_v = |\langle \xi, x_0\rangle + c| + \|\xi\| R$ satisfying all $C^1$, $L^\infty$-gradient, and
$\alpha$-Hölder gradient bounds of `tolksdorf_gradient_bound` explicitly with $C = 1$. -/
theorem tolksdorf_gradient_bound_affine {N : ℕ} {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (x₀ ξ : EuclideanSpace ℝ (Fin N)) (c : ℝ) {R : ℝ}
    (hR : 0 < R) (α : ℝ) :
    let v : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ⟪ξ, x⟫_ℝ + c
    let M_v : ℝ := |⟪ξ, x₀⟫_ℝ + c| + ‖ξ‖ * R
    0 ≤ M_v ∧
      ∃ u : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p),
        (∀ᵐ x ∂volume.restrict (ball x₀ R), |W1p.value u x| ≤ M_v) ∧
        (∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
          ∫ x in ball x₀ R,
            ⟪pLaplaceVec p (W1p.gradient u x),
              ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
          ∫ x in ball x₀ R, (0 : ℝ) * φ x) ∧
        ContDiffOn ℝ 1 v (ball x₀ (R / 2)) ∧
        W1p.value u =ᵐ[volume.restrict (ball x₀ (R / 2))] v ∧
        W1p.gradient u =ᵐ[volume.restrict (ball x₀ (R / 2))] ∇ v ∧
        (∀ x ∈ ball x₀ (R / 2),
          ‖∇ v x‖ ≤ 1 * (M_v / R + (R * 0) ^ (1 / (p - 1)))) ∧
        (∀ x ∈ ball x₀ (R / 2), ∀ y ∈ ball x₀ (R / 2),
          ‖∇ v x - ∇ v y‖ ≤
            1 * (M_v / R + (R * 0) ^ (1 / (p - 1))) * (‖x - y‖ / R) ^ α) := by
  let v : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ⟪ξ, x⟫_ℝ + c
  let M_v : ℝ := |⟪ξ, x₀⟫_ℝ + c| + ‖ξ‖ * R
  have hMv : 0 ≤ M_v := by positivity
  obtain ⟨hv_cd, hgrad_v, u, huv, hug, hharm⟩ :=
    affine_mem_w1p_and_harmonic (q := ENNReal.ofReal p) (R := R) p x₀ ξ c
  have hv_le : ∀ x ∈ ball x₀ R, |v x| ≤ M_v := fun x hx ↦ by
    have hdist : ‖x - x₀‖ ≤ R := (mem_ball.1 hx).le.trans_eq' (dist_eq_norm x x₀).symm
    calc |⟪ξ, x⟫_ℝ + c|
        = |⟪ξ, x - x₀⟫_ℝ + (⟪ξ, x₀⟫_ℝ + c)| := by rw [inner_sub_right]; ring_nf
      _ ≤ |⟪ξ, x - x₀⟫_ℝ| + |⟪ξ, x₀⟫_ℝ + c| := abs_add_le _ _
      _ ≤ ‖ξ‖ * ‖x - x₀‖ + |⟪ξ, x₀⟫_ℝ + c| := by gcongr; exact abs_real_inner_le_norm ξ (x - x₀)
      _ ≤ ‖ξ‖ * R + |⟪ξ, x₀⟫_ℝ + c| := by gcongr
      _ = M_v := add_comm _ _
  have hu_bound : ∀ᵐ x ∂volume.restrict (ball x₀ R), |W1p.value u x| ≤ M_v := by
    filter_upwards [huv, ae_restrict_mem measurableSet_ball] with x hx hxB
    rw [hx]
    exact hv_le x hxB
  have hsub : ball x₀ (R / 2) ⊆ ball x₀ R := ball_subset_ball (by linarith)
  have huv_half : W1p.value u =ᵐ[volume.restrict (ball x₀ (R / 2))] v :=
    ae_restrict_of_ae_restrict_of_subset hsub huv
  have hug_half : W1p.gradient u =ᵐ[volume.restrict (ball x₀ (R / 2))] ∇ v := by
    refine (ae_restrict_of_ae_restrict_of_subset hsub hug).mono fun x hx ↦ ?_
    rw [hx, hgrad_v x]
  have hp_pos : 1 / (p - 1) ≠ 0 := one_div_ne_zero (sub_pos.mpr hp).ne'
  have hgrad_bound : ∀ x ∈ ball x₀ (R / 2),
      ‖∇ v x‖ ≤ 1 * (M_v / R + (R * 0) ^ (1 / (p - 1))) := fun x _ ↦ by
    rw [hgrad_v x, mul_zero, Real.zero_rpow hp_pos, add_zero, one_mul, le_div_iff₀ hR]
    calc ‖ξ‖ * R ≤ |⟪ξ, x₀⟫_ℝ + c| + ‖ξ‖ * R := le_add_of_nonneg_left (abs_nonneg _)
      _ = M_v := rfl
  have hholder_bound : ∀ x ∈ ball x₀ (R / 2), ∀ y ∈ ball x₀ (R / 2),
      ‖∇ v x - ∇ v y‖ ≤ 1 * (M_v / R + (R * 0) ^ (1 / (p - 1))) * (‖x - y‖ / R) ^ α :=
    fun x _ y _ ↦ by
      rw [hgrad_v x, hgrad_v y, sub_self, norm_zero]
      positivity
  exact ⟨hMv, u, hu_bound, hharm, (hv_cd.of_le le_top).contDiffOn, huv_half, hug_half,
    hgrad_bound, hholder_bound⟩

/-- **Linear/Affine Base Case for Tolksdorf $W^{1,2}$ Flux Regularity (Standard Lean Axioms).**
For every dimension $N \in \mathbb{N}$, exponent $p \ge 2$, center $x_0 \in \mathbb{R}^N$, radius
$R > 0$, slope $\xi \in \mathbb{R}^N$, and offset $c \in \mathbb{R}$, the affine function
$v(x) = \langle \xi, x\rangle + c$ represents a weakly $p$-harmonic Sobolev function
$u \in W^{1,p}(B_R(x_0))$ with $\|\nabla u\| \le \|\xi\|$ a.e., whose constant flux
$w_i = (J_p(\xi))_i$ belongs to $W^{1,2}(B_{R/2}(x_0))$ with zero gradient, flux norm
$\|J_p(\xi)\| = \|\xi\|^{p - 1}$, positive half-ball volume, and weighted Hessian bound matching
`tolksdorf_weighted_hessian_bound` explicitly with $C = 1$. -/
theorem tolksdorf_weighted_hessian_linear {N : ℕ} {p : ℝ} (hp : 2 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] (x₀ ξ : EuclideanSpace ℝ (Fin N)) (c : ℝ) {R : ℝ}
    (hR : 0 < R) :
    let v : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ⟪ξ, x⟫_ℝ + c
    0 < volume.real (ball x₀ (R / 2)) ∧
      ‖pLaplaceVec p ξ‖ = ‖ξ‖ ^ (p - 1) ∧
      ∃ u : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p),
        W1p.value u =ᵐ[volume.restrict (ball x₀ R)] v ∧
        W1p.gradient u =ᵐ[volume.restrict (ball x₀ R)] (fun _ ↦ ξ) ∧
        (∀ᵐ x ∂volume.restrict (ball x₀ R), ‖W1p.gradient u x‖ ≤ ‖ξ‖) ∧
        (∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
          ∫ x in ball x₀ R,
            ⟪pLaplaceVec p (W1p.gradient u x),
              ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
          ∫ x in ball x₀ R, (0 : ℝ) * φ x) ∧
        ∃ w : Fin N → W1p volume ⟨ball x₀ (R / 2), isOpen_ball⟩ 2,
          (∀ i : Fin N,
            W1p.value (w i) =ᵐ[volume.restrict (ball x₀ (R / 2))]
              fun x ↦ (pLaplaceVec p (W1p.gradient u x)) i) ∧
          (∀ i : Fin N, W1p.gradient (w i) = 0) ∧
          (∑ i : Fin N, ∫ x in ball x₀ (R / 2), ‖W1p.gradient (w i) x‖ ^ 2) ≤
            1 * volume.real (ball x₀ (R / 2)) * ((‖ξ‖ ^ (p - 1) / R) ^ 2 + (0 : ℝ) ^ 2) := by
  have hvol_pos : 0 < volume.real (ball x₀ (R / 2)) :=
    ENNReal.toReal_pos (measure_ball_pos volume x₀ (half_pos hR)).ne'
      isBounded_ball.measure_lt_top.ne
  have hflux_norm : ‖pLaplaceVec p ξ‖ = ‖ξ‖ ^ (p - 1) :=
    norm_pLaplaceVec (by linarith) ξ
  obtain ⟨_, _, u, huv, hug, hharm⟩ :=
    affine_mem_w1p_and_harmonic (q := ENNReal.ofReal p) (R := R) p x₀ ξ c
  have hug_bound : ∀ᵐ x ∂volume.restrict (ball x₀ R), ‖W1p.gradient u x‖ ≤ ‖ξ‖ :=
    hug.mono fun x hx ↦ by rw [hx]
  have hfin_half : IsFiniteMeasure (volume.restrict (ball x₀ (R / 2))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isBounded_ball.measure_lt_top⟩
  let Bhalf : Opens (EuclideanSpace ℝ (Fin N)) := ⟨ball x₀ (R / 2), isOpen_ball⟩
  let w : Fin N → W1p volume Bhalf 2 := fun i ↦ W1p.const ((pLaplaceVec p ξ) i)
  have hsub : ball x₀ (R / 2) ⊆ ball x₀ R := ball_subset_ball (by linarith)
  have hw_val : ∀ i : Fin N, W1p.value (w i) =ᵐ[volume.restrict (ball x₀ (R / 2))]
      fun x ↦ (pLaplaceVec p (W1p.gradient u x)) i := fun i ↦ by
    have hconst : W1p.value (w i) =ᵐ[volume.restrict (ball x₀ (R / 2))]
        fun _ ↦ (pLaplaceVec p ξ) i := by
      rw [W1p.value_const]
      exact Lp.coeFn_const 2 (volume.restrict (ball x₀ (R / 2))) _
    filter_upwards [hconst, ae_restrict_of_ae_restrict_of_subset hsub hug] with x hx1 hx2
    rw [hx1, hx2]
  have hw_grad : ∀ i : Fin N, W1p.gradient (w i) = 0 := fun i ↦ W1p.gradient_const _
  have hw_energy :
      (∑ i : Fin N, ∫ x in ball x₀ (R / 2), ‖W1p.gradient (w i) x‖ ^ 2) ≤
        1 * volume.real (ball x₀ (R / 2)) * ((‖ξ‖ ^ (p - 1) / R) ^ 2 + (0 : ℝ) ^ 2) := by
    have hzero : (∑ i : Fin N, ∫ x in ball x₀ (R / 2), ‖W1p.gradient (w i) x‖ ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hw_grad i]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin N)) 2
        (volume.restrict (ball x₀ (R / 2)))] with x hx
      rw [hx]
      simp
    rw [hzero]
    positivity
  exact ⟨hvol_pos, hflux_norm, u, huv, hug, hug_bound, hharm, w, hw_val, hw_grad, hw_energy⟩

/-! #### 3a. One-Dimensional Tools for Sharpness Counterexamples -/

private def lineEquiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr

private lemma lineEquiv_apply_zero (t : ℝ) : lineEquiv t 0 = t :=
  OrthonormalBasis.singleton_repr t 0

private lemma lineEquiv_symm_apply (x : EuclideanSpace ℝ (Fin 1)) : lineEquiv.symm x = x 0 := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext i
  fin_cases i
  exact (lineEquiv_apply_zero (x 0)).symm

private lemma lineEquiv_one_eq_single :
    lineEquiv 1 = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext i
  fin_cases i
  simp [lineEquiv_apply_zero]

private lemma measurePreserving_lineEquiv : MeasurePreserving lineEquiv volume volume :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr

private lemma eq_on_of_ae_eq_continuousOn {U : Set (EuclideanSpace ℝ (Fin 1))} (hU : IsOpen U)
    {f g : EuclideanSpace ℝ (Fin 1) → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hae : f =ᵐ[volume.restrict U] g) : ∀ x ∈ U, f x = g x := by
  intro x hx
  by_contra hne
  let V : Set (EuclideanSpace ℝ (Fin 1)) := {y ∈ U | f y ≠ g y}
  have hV_open : IsOpen V := by
    have hsub : IsOpen {y : U | f y ≠ g y} :=
      isOpen_ne_fun (continuousOn_iff_continuous_domRestrict.1 hf)
        (continuousOn_iff_continuous_domRestrict.1 hg)
    rw [show V = Subtype.val '' {y : U | f y ≠ g y} from by ext; simp [V, and_comm]]
    exact hU.isOpenMap_subtype_val _ hsub
  have hV_pos : 0 < volume V := hV_open.measure_pos volume ⟨x, hx, hne⟩
  have hV_sub : V ⊆ U := fun _ hy ↦ hy.1
  have hnull : volume.restrict U V = 0 :=
    measure_mono_null (fun _ hy ↦ hy.2) (ae_iff.1 hae)
  rw [Measure.restrict_apply hV_open.measurableSet, inter_eq_self_of_subset_left hV_sub] at hnull
  exact hV_pos.ne' hnull

private lemma hasDerivAt_comp_lineEquiv_of_contDiffOn {v : EuclideanSpace ℝ (Fin 1) → ℝ}
    {r : ℝ} (hr : 0 < r) (hv : ContDiffOn ℝ 1 v (ball 0 r)) :
    DifferentiableAt ℝ (fun t ↦ v (lineEquiv t)) 0 := by
  have hmem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ ball 0 r := mem_ball_self hr
  have hv_at : DifferentiableAt ℝ v (lineEquiv 0) := by
    rw [map_zero]
    exact (hv.differentiableOn one_ne_zero 0 hmem).differentiableAt (isOpen_ball.mem_nhds hmem)
  exact hv_at.comp 0 lineEquiv.differentiableAt

private lemma not_contDiffOn_of_slope_jump {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin 1)) 1, isOpen_ball⟩ q}
    {g : EuclideanSpace ℝ (Fin 1) → ℝ} (hg_cont : Continuous g)
    (huv : W1p.value u =ᵐ[volume.restrict (ball 0 1)] g)
    {sR sL : ℝ} (hne : sR ≠ sL)
    (hgR : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), (g (lineEquiv t) - g (lineEquiv 0)) / t = sR)
    (hgL : ∀ t ∈ Ioo (-1 / 2 : ℝ) 0, (g (lineEquiv t) - g (lineEquiv 0)) / t = sL) :
    ¬ ∃ v : EuclideanSpace ℝ (Fin 1) → ℝ,
      ContDiffOn ℝ 1 v (ball 0 (1 / 2)) ∧
      W1p.value u =ᵐ[volume.restrict (ball 0 (1 / 2))] v := by
  rintro ⟨v, hv_cd, huv_half⟩
  have hsub : ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) ⊆ ball 0 1 :=
    ball_subset_ball (by norm_num)
  have hae_half : g =ᵐ[volume.restrict (ball 0 (1 / 2))] v := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub huv, huv_half] with x hx1 hx2
    exact hx1.symm.trans hx2
  have hveq : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2), v x = g x := fun x hx ↦
    (eq_on_of_ae_eq_continuousOn isOpen_ball hg_cont.continuousOn
      hv_cd.continuousOn hae_half x hx).symm
  have hdiff := hasDerivAt_comp_lineEquiv_of_contDiffOn (by norm_num : (0 : ℝ) < 1 / 2) hv_cd
  let d : ℝ := deriv (fun t ↦ v (lineEquiv t)) 0
  have hd : HasDerivAt (fun t ↦ v (lineEquiv t)) d 0 := hdiff.hasDerivAt
  have hd_right : Tendsto (fun t : ℝ ↦ (v (lineEquiv t) - v (lineEquiv 0)) / t)
      (𝓝[>] 0) (𝓝 d) := by
    simpa only [zero_add, map_zero, smul_eq_mul, inv_mul_eq_div] using hd.tendsto_slope_zero_right
  have hd_left : Tendsto (fun t : ℝ ↦ (v (lineEquiv t) - v (lineEquiv 0)) / t)
      (𝓝[<] 0) (𝓝 d) := by
    simpa only [zero_add, map_zero, smul_eq_mul, inv_mul_eq_div] using hd.tendsto_slope_zero_left
  have h0B : lineEquiv 0 ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) := by simp [mem_ball]
  have hR : Tendsto (fun t : ℝ ↦ (v (lineEquiv t) - v (lineEquiv 0)) / t)
      (𝓝[>] 0) (𝓝 sR) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    have htB : lineEquiv t ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) := by
      simp [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht.1]
      linarith [ht.2]
    rw [hveq _ htB, hveq _ h0B, hgR t ht]
  have hL : Tendsto (fun t : ℝ ↦ (v (lineEquiv t) - v (lineEquiv 0)) / t)
      (𝓝[<] 0) (𝓝 sL) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 / 2 : ℝ) < 0)] with t ht
    have htB : lineEquiv t ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) := by
      simp only [mem_ball, dist_zero_right, lineEquiv.norm_map, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    rw [hveq _ htB, hveq _ h0B, hgL t ht]
  exact hne ((tendsto_nhds_unique hd_right hR).symm.trans (tendsto_nhds_unique hd_left hL))

private lemma hasDerivAt_testFun_comp_lineEquiv {r : ℝ}
    (φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin 1)) r, isOpen_ball⟩, ℝ)) (t : ℝ) :
    HasDerivAt (fun s ↦ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (lineEquiv s))
      ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
        ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (lineEquiv t)⟫_ℝ t := by
  have hfd : HasFDerivAt (φ : EuclideanSpace ℝ (Fin 1) → ℝ)
      (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (lineEquiv t)) (lineEquiv t) :=
    ((φ.contDiff.differentiable (by simp)) (lineEquiv t)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ lineEquiv s) (lineEquiv 1) t := by
    simpa using lineEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.hasDerivAt
  have hcomp := hfd.comp_hasDerivAt t hline
  refine hcomp.congr_deriv ?_
  rw [lineEquiv_one_eq_single, real_inner_comm, inner_gradient_left]

private lemma setIntegral_ball_oneDim_eq_interval {r : ℝ} (hr : 0 ≤ r)
    (g : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) r, g x =
      ∫ t in (-r)..r, g (lineEquiv t) := by
  have hpre : lineEquiv ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 1)) r = Ioo (-r) r := by
    ext t
    simp [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
  rw [← measurePreserving_lineEquiv.setIntegral_preimage_emb
      lineEquiv.toHomeomorph.measurableEmbedding g (ball (0 : EuclideanSpace ℝ (Fin 1)) r),
    hpre, ← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le (by linarith)]

private lemma abs_coord_flux_pairing_eq {r : ℝ} (hr : 0 < r)
    (φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin 1)) r, isOpen_ball⟩, ℝ)) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) r,
      ⟪if 0 < x 0 then EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
        else -EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
        ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ =
      -2 * (φ : EuclideanSpace ℝ (Fin 1) → ℝ) 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let ψ : ℝ → ℝ := fun t ↦ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (lineEquiv t)
  have hψ_deriv : ∀ t : ℝ,
      HasDerivAt ψ ⟪e₀, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (lineEquiv t)⟫_ℝ t :=
    hasDerivAt_testFun_comp_lineEquiv φ
  have hψ_cont : Continuous fun t : ℝ ↦
      ⟪e₀, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (lineEquiv t)⟫_ℝ := by
    have hgrad_cont : Continuous (∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ)) := by
      have hfd_cont : Continuous (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ)) :=
        φ.contDiff.continuous_fderiv (by simp)
      have heq : ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) =
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm ∘
            fderiv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) := rfl
      rw [heq]
      exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp hfd_cont
    exact continuous_const.inner (hgrad_cont.comp lineEquiv.continuous)
  have hψ_r : ψ r = 0 := by
    change (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (lineEquiv r) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hball : lineEquiv r ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) r := φ.tsupport_subset hmem
    simp [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hr] at hball
  have hψ_nr : ψ (-r) = 0 := by
    change (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (lineEquiv (-r)) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hball : lineEquiv (-r) ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) r := φ.tsupport_subset hmem
    simp [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hr] at hball
  rw [setIntegral_ball_oneDim_eq_interval hr.le]
  change ∫ t in (-r)..r, ⟪if 0 < lineEquiv t 0 then e₀ else -e₀,
      ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (lineEquiv t)⟫_ℝ =
    -2 * (φ : EuclideanSpace ℝ (Fin 1) → ℝ) 0
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (f := fun t ↦ ⟪if 0 < lineEquiv t 0 then e₀ else -e₀,
      ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (lineEquiv t)⟫_ℝ)
    (a := -r) (b := 0) (c := r) ?_ ?_
  · rw [← hsplit]
    have hleft : ∫ t in (-r)..0,
        ⟪if 0 < lineEquiv t 0 then e₀ else -e₀,
          ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (lineEquiv t)⟫_ℝ =
        -(ψ 0 - ψ (-r)) := by
      have hcongr : ∫ t in (-r)..0,
          ⟪if 0 < lineEquiv t 0 then e₀ else -e₀,
            ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (lineEquiv t)⟫_ℝ =
          ∫ t in (-r)..0, -⟪e₀, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (lineEquiv t)⟫_ℝ := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le (neg_nonpos.mpr hr.le)] at ht
        rw [lineEquiv_apply_zero]
        split_ifs with h
        · linarith [ht.2]
        · exact inner_neg_left _ _
      rw [hcongr, intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hψ_deriv t)
          (hψ_cont.intervalIntegrable _ _)]
    have hright : ∫ t in (0 : ℝ)..r,
        ⟪if 0 < lineEquiv t 0 then e₀ else -e₀,
          ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (lineEquiv t)⟫_ℝ =
        ψ r - ψ 0 := by
      have hcongr : ∫ t in (0 : ℝ)..r,
          ⟪if 0 < lineEquiv t 0 then e₀ else -e₀,
            ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (lineEquiv t)⟫_ℝ =
          ∫ t in (0 : ℝ)..r, ⟪e₀, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (lineEquiv t)⟫_ℝ := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
        rw [uIoc_of_le hr.le] at ht
        rw [lineEquiv_apply_zero]
        split_ifs with h
        · rfl
        · linarith [ht.1]
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hψ_deriv t)
        (hψ_cont.intervalIntegrable _ _)]
    rw [hleft, hright, hψ_r, hψ_nr]
    simp only [ψ, map_zero]
    ring
  · refine ((hψ_cont.neg).intervalIntegrable (-r) 0).congr fun t ht ↦ ?_
    rw [uIoc_of_le (neg_nonpos.mpr hr.le)] at ht
    rw [lineEquiv_apply_zero]
    split_ifs with h
    · linarith [ht.2]
    · exact (inner_neg_left _ _).symm
  · refine (hψ_cont.intervalIntegrable 0 r).congr fun t ht ↦ ?_
    rw [uIoc_of_le hr.le] at ht
    rw [lineEquiv_apply_zero]
    split_ifs with h
    · rfl
    · linarith [ht.1]

/-- **Sharpness Witness for the Weak PDE and Flux Hypotheses (Standard Lean Axioms).**
On the unit ball $B = B_1(0) \subseteq \mathbb{R}^1$, the function $x \mapsto |x_0|$ represents an
element $u \in W^{1,2}(B)$ satisfying $|u| \le 1$ and $\|\nabla u\| \le 1$ a.e. (hence all
boundedness hypotheses of `tolksdorf_gradient_bound` and `tolksdorf_weighted_hessian_bound`),
yet:
1. $u$ admits no $C^1$ representative on $B_{1/2}(0)$;
2. its nonlinear $2$-Laplace flux $J_2(\nabla u) = \nabla u$ admits no $W^{1,2}(B_{1/2}(0))$
   representative; and
3. $u$ does not solve $-\Delta_2 u = f$ weakly on $B_1(0)$ for any $f \in L^\infty(B_1(0))$ (since
   $-\Delta_2 |x| = -2 \delta_0$). -/
private theorem abs_coord_sharpness_witness :
    let B : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨ball 0 1, isOpen_ball⟩
    let Bhalf : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨ball 0 (1 / 2), isOpen_ball⟩
    let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
    ∃ u : W1p volume B (ENNReal.ofReal 2),
      W1p.value u =ᵐ[volume.restrict (ball 0 1)] (fun x ↦ |x 0|) ∧
      (∀ᵐ x ∂volume.restrict (ball 0 1), |W1p.value u x| ≤ 1) ∧
      (∀ᵐ x ∂volume.restrict (ball 0 1), ‖W1p.gradient u x‖ ≤ 1) ∧
      (¬ ∃ v : EuclideanSpace ℝ (Fin 1) → ℝ,
        ContDiffOn ℝ 1 v (ball 0 (1 / 2)) ∧
        W1p.value u =ᵐ[volume.restrict (ball 0 (1 / 2))] v) ∧
      (¬ ∃ w : Fin 1 → W1p volume Bhalf 2,
        ∀ i : Fin 1,
          W1p.value (w i) =ᵐ[volume.restrict (ball 0 (1 / 2))]
            fun x ↦ (pLaplaceVec 2 (W1p.gradient u x)) i) ∧
      (¬ ∃ M_f : ℝ, 0 ≤ M_f ∧ ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ,
        AEStronglyMeasurable f (volume.restrict (ball 0 1)) ∧
        (∀ᵐ x ∂volume.restrict (ball 0 1), |f x| ≤ M_f) ∧
        ∀ φ : 𝓓(B, ℝ),
          ∫ x in ball 0 1,
            ⟪pLaplaceVec 2 (W1p.gradient u x),
              ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ =
          ∫ x in ball 0 1, f x * φ x) := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
  dsimp only
  let B : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨ball 0 1, isOpen_ball⟩
  let Bhalf : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨ball 0 (1 / 2), isOpen_ball⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have h2_ne_top : ENNReal.ofReal 2 ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨_, _, coord, hcoord_v, hcoord_g, _⟩ :=
    affine_mem_w1p_and_harmonic (q := ENNReal.ofReal 2) (R := 1) 2
      (0 : EuclideanSpace ℝ (Fin 1)) e₀ 0
  have hcoord_x : ∀ x : EuclideanSpace ℝ (Fin 1), ⟪e₀, x⟫_ℝ + 0 = x 0 := fun x ↦ by
    simp [e₀, EuclideanSpace.inner_single_left]
  let u : W1p volume B (ENNReal.ofReal 2) :=
    W1p.posPart h2_ne_top coord + W1p.posPart h2_ne_top (-coord)
  have huv : W1p.value u =ᵐ[volume.restrict (ball 0 1)] fun x ↦ |x 0| := by
    filter_upwards [W1p.value_add_ae (W1p.posPart h2_ne_top coord) (W1p.posPart h2_ne_top (-coord)),
      W1p.value_posPart (mu := volume) (Omega := B) h2_ne_top coord ▸
        Lp.coeFn_posPart (W1p.value coord),
      W1p.value_posPart (mu := volume) (Omega := B) h2_ne_top (-coord) ▸
        Lp.coeFn_posPart (W1p.value (-coord)),
      W1p.value_neg_ae coord, hcoord_v] with x hadd hp1 hp2 hneg hc
    simp only [Pi.add_apply, Pi.neg_apply, hcoord_x] at hadd hp1 hp2 hneg hc
    rw [hadd, hp1, hp2, hneg, hc]
    rcases le_total (x 0) 0 with hx | hx
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_add, abs_of_nonpos hx]
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), add_zero, abs_of_nonneg hx]
  have hug_sign : ∀ᵐ x ∂volume.restrict (ball 0 1),
      W1p.gradient u x =
        {y : EuclideanSpace ℝ (Fin 1) | 0 < y 0}.indicator (fun _ ↦ e₀) x +
          {y : EuclideanSpace ℝ (Fin 1) | y 0 < 0}.indicator (fun _ ↦ -e₀) x := by
    filter_upwards [Lp.coeFn_add (W1p.gradient (W1p.posPart h2_ne_top coord))
        (W1p.gradient (W1p.posPart h2_ne_top (-coord))),
      W1p.gradient_posPart_ae h2_ne_top coord,
      W1p.gradient_posPart_ae h2_ne_top (-coord),
      W1p.value_neg_ae coord,
      Lp.coeFn_neg (W1p.gradient coord),
      hcoord_v, hcoord_g] with x hadd hg1 hg2 hvneg hgneg hcv hcg
    rw [W1p.gradient_add, hadd, Pi.add_apply, hg1, hg2]
    have hc_val : W1p.value coord x = x 0 := by simpa [hcoord_x] using hcv
    have hc_neg : W1p.value (-coord) x = -x 0 := by simpa [Pi.neg_apply, hc_val] using hvneg
    have hgrad_neg : W1p.gradient (-coord) x = -e₀ := by
      rw [W1p.gradient_neg, hgneg, Pi.neg_apply, hcg]
    congr 1
    · by_cases hx : 0 < x 0
      · simp [indicator_of_mem, hx, hc_val, hcg]
      · simp [indicator_of_notMem, hx, hc_val]
    · by_cases hx : x 0 < 0
      · have hx' : 0 < W1p.value (-coord) x := by rw [hc_neg]; linarith
        simp [indicator_of_mem, hx, hx', hgrad_neg]
      · have hx' : ¬ 0 < W1p.value (-coord) x := by rw [hc_neg]; linarith
        simp [indicator_of_notMem, hx, hx']
  have hug_ae : ∀ᵐ x ∂volume.restrict (ball 0 1),
      W1p.gradient u x = if 0 < x 0 then e₀ else -e₀ := by
    have hzero_vol : volume ({x : EuclideanSpace ℝ (Fin 1) | x 0 = 0}) = 0 := by
      have hpre : lineEquiv ⁻¹' {x : EuclideanSpace ℝ (Fin 1) | x 0 = 0} = {0} := by
        ext t; simp [lineEquiv_apply_zero]
      have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := by fun_prop
      have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | x 0 = 0} :=
        (isClosed_eq hcont continuous_const).measurableSet
      rw [← measurePreserving_lineEquiv.measure_preimage hmeas.nullMeasurableSet, hpre,
        Real.volume_singleton]
    have hzero_null :
        volume.restrict (ball 0 1) ({x : EuclideanSpace ℝ (Fin 1) | x 0 = 0}) = 0 :=
      le_zero_iff.1 ((Measure.restrict_apply_le _ _).trans_eq hzero_vol)
    have hne0 : ∀ᵐ x : EuclideanSpace ℝ (Fin 1) ∂volume.restrict (ball 0 1), x 0 ≠ 0 :=
      ae_iff.mpr (by simpa [ne_eq, not_not] using hzero_null)
    filter_upwards [hug_sign, hne0] with x hx hx0
    rw [hx]
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · simp [indicator_of_notMem, indicator_of_mem, hlt, hlt.not_gt]
    · simp [indicator_of_notMem, indicator_of_mem, hgt, hgt.not_gt]
  have hu_val_b : ∀ᵐ x ∂volume.restrict (ball 0 1), |W1p.value u x| ≤ 1 := by
    filter_upwards [huv, ae_restrict_mem measurableSet_ball] with x hx hxB
    rw [hx]
    have hnorm : |x 0| ≤ ‖x‖ := by
      have h := PiLp.norm_apply_le x (0 : Fin 1)
      simpa [Real.norm_eq_abs] using h
    rw [abs_abs]
    exact hnorm.trans (mem_ball_zero_iff.1 hxB).le
  have hu_grad_b : ∀ᵐ x ∂volume.restrict (ball 0 1), ‖W1p.gradient u x‖ ≤ 1 := by
    filter_upwards [hug_ae] with x hx
    rw [hx]
    split_ifs <;> simp [he₀_norm]
  have hnot_c1 : ¬ ∃ v : EuclideanSpace ℝ (Fin 1) → ℝ,
      ContDiffOn ℝ 1 v (ball 0 (1 / 2)) ∧
      W1p.value u =ᵐ[volume.restrict (ball 0 (1 / 2))] v :=
    not_contDiffOn_of_slope_jump (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0|)
      huv (by norm_num : (1 : ℝ) ≠ -1)
      (fun t ht ↦ by
        simp [lineEquiv_apply_zero, abs_of_pos ht.1, div_self ht.1.ne'])
      (fun t ht ↦ by
        simp [lineEquiv_apply_zero, abs_of_neg ht.2, neg_div, div_self ht.2.ne])
  have hnot_w12 : ¬ ∃ w : Fin 1 → W1p volume Bhalf 2,
      ∀ i : Fin 1,
        W1p.value (w i) =ᵐ[volume.restrict (ball 0 (1 / 2))]
          fun x ↦ (pLaplaceVec 2 (W1p.gradient u x)) i := by
    rintro ⟨w, hw⟩
    let M : ℝ := ‖W1p.gradient (w 0)‖
    let δ : ℝ := min (1 / 4) (1 / (2 * (M + 1) ^ 2))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_lt : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
    let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1)) :=
      ⟨δ / 2, δ, half_pos hδ_pos, half_lt_self hδ_pos⟩
    have hb_supp : tsupport b ⊆ ball 0 (1 / 2) := by
      rw [b.tsupport_eq]
      exact closedBall_subset_ball hδ_lt
    let φ : 𝓓(Bhalf, ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, hb_supp⟩
    have hφ0 : (φ : EuclideanSpace ℝ (Fin 1) → ℝ) 0 = 1 :=
      b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
    have hsub : ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) ⊆ ball 0 1 :=
      ball_subset_ball (by norm_num)
    have hw_ae : W1p.value (w 0) =ᵐ[volume.restrict (ball 0 (1 / 2))]
        fun x ↦ if 0 < x 0 then (1 : ℝ) else -1 := by
      filter_upwards [hw 0, ae_restrict_of_ae_restrict_of_subset hsub hug_ae] with x hx1 hx2
      rw [hx1, hx2, pLaplaceVec_two]
      split_ifs <;> simp [e₀]
    have hweak :=
      (mem_w1pSubmodule_iff ((w 0 : W1p volume Bhalf 2) : Sobolev1JetLp volume Bhalf 2)).1
        (w 0).2 φ e₀
    rw [← W1p.value_coe] at hweak
    change ∫ x in ball 0 (1 / 2),
        (lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x e₀ * W1p.value (w 0) x +
          (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x *
            Sobolev1JetLp.candidateWeakFDeriv
              ((w 0 : W1p volume Bhalf 2) : Sobolev1JetLp volume Bhalf 2) x e₀) = 0 at hweak
    have hint1 : Integrable (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x e₀ *
        W1p.value (w 0) x) (volume.restrict (ball 0 (1 / 2))) := by
      have hld : MemLp (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x e₀) 2
          (volume.restrict (ball 0 (1 / 2))) := by
        have hm := memLp_testFunction (mu := volume) 2 (TestFunction.lineDerivCLM ℝ e₀ φ)
        rwa [show ((TestFunction.lineDerivCLM ℝ e₀ φ : 𝓓(Bhalf, ℝ)) :
          EuclideanSpace ℝ (Fin 1) → ℝ) = fun x ↦
            lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x e₀ from
          funext fun _ ↦ TestFunction.lineDerivCLM_apply_of_le le_top] at hm
      exact hld.integrable_mul (Lp.memLp (W1p.value (w 0)))
    have hint2 : Integrable (fun x ↦ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x *
        Sobolev1JetLp.candidateWeakFDeriv ((w 0 : W1p volume Bhalf 2) :
          Sobolev1JetLp volume Bhalf 2) x e₀) (volume.restrict (ball 0 (1 / 2))) := by
      have hc : MemLp (fun x ↦ Sobolev1JetLp.candidateWeakFDeriv
          ((w 0 : W1p volume Bhalf 2) : Sobolev1JetLp volume Bhalf 2) x e₀) 2
          (volume.restrict (ball 0 (1 / 2))) := by
        simp only [Sobolev1JetLp.candidateWeakFDeriv_apply, ← W1p.gradient_coe]
        exact (Lp.memLp (W1p.gradient (w 0))).const_inner e₀
      exact (memLp_testFunction (mu := volume) 2 φ).integrable_mul hc
    rw [integral_add hint1 hint2] at hweak
    have hterm1 : ∫ x in ball 0 (1 / 2),
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x e₀ * W1p.value (w 0) x = -2 := by
      have heq : (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x e₀ * W1p.value (w 0) x)
          =ᵐ[volume.restrict (ball 0 (1 / 2))]
          fun x ↦ ⟪if 0 < x 0 then e₀ else -e₀,
            ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ := by
        filter_upwards [hw_ae] with x hx
        rw [hx, (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
          ← inner_gradient_left, real_inner_comm]
        split_ifs
        · simp [e₀]
        · simp [e₀]
      rw [integral_congr_ae heq, abs_coord_flux_pairing_eq (by norm_num), hφ0, mul_one]
    have hterm2_eq : ∫ x in ball 0 (1 / 2),
        (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x *
          Sobolev1JetLp.candidateWeakFDeriv ((w 0 : W1p volume Bhalf 2) :
            Sobolev1JetLp volume Bhalf 2) x e₀ = 2 := by
      linarith [hweak, hterm1]
    have hφ_mem : MemLp (φ : EuclideanSpace ℝ (Fin 1) → ℝ) 2 (volume.restrict (ball 0 (1 / 2))) :=
      memLp_testFunction (mu := volume) 2 φ
    have hg_mem : MemLp (fun x ↦ ⟪e₀, W1p.gradient (w 0) x⟫_ℝ) 2
        (volume.restrict (ball 0 (1 / 2))) :=
      (Lp.memLp (W1p.gradient (w 0))).const_inner e₀
    have hterm2_inner :
        ⟪hφ_mem.toLp (φ : EuclideanSpace ℝ (Fin 1) → ℝ),
          hg_mem.toLp (fun x ↦ ⟪e₀, W1p.gradient (w 0) x⟫_ℝ)⟫_ℝ = 2 := by
      rw [L2.inner_def]
      refine (integral_congr_ae ?_).trans hterm2_eq
      filter_upwards [hφ_mem.coeFn_toLp, hg_mem.coeFn_toLp] with x hpx hgx
      rw [hpx, hgx, Sobolev1JetLp.candidateWeakFDeriv_apply, ← W1p.gradient_coe]
      simp [RCLike.inner_apply, mul_comm]
    have hφ_norm : ‖hφ_mem.toLp (φ : EuclideanSpace ℝ (Fin 1) → ℝ)‖ ≤ Real.sqrt (2 * δ) := by
      have hsq : ‖hφ_mem.toLp (φ : EuclideanSpace ℝ (Fin 1) → ℝ)‖ ^ 2 ≤ 2 * δ := by
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        have hcongr : ∫ x in ball 0 (1 / 2),
            ‖hφ_mem.toLp (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x‖ ^ 2 =
            ∫ x in ball 0 (1 / 2), ((φ : EuclideanSpace ℝ (Fin 1) → ℝ) x) ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [hφ_mem.coeFn_toLp] with x hx
          rw [hx, Real.norm_eq_abs, sq_abs]
        rw [hcongr]
        have hle_ind : ∫ x in ball 0 (1 / 2), ((φ : EuclideanSpace ℝ (Fin 1) → ℝ) x) ^ 2 ≤
            ∫ x in ball 0 (1 / 2), (ball (0 : EuclideanSpace ℝ (Fin 1)) δ).indicator
              (fun _ ↦ (1 : ℝ)) x := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
            ((integrable_indicator_iff measurableSet_ball).2
              (integrableOn_const
                (hs := (isBounded_ball.measure_lt_top.trans_le'
                  (Measure.restrict_apply_le _ _)).ne)))
            (ae_of_all _ fun x ↦ ?_)
          by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) δ
          · rw [indicator_of_mem hx]
            have hb1 : (b x) ≤ 1 := b.le_one
            have hb0 : 0 ≤ b x := b.nonneg
            change (b x) ^ 2 ≤ 1
            nlinarith
          · rw [indicator_of_notMem hx]
            have hbx0 : (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x = 0 := by
              change b x = 0
              exact b.zero_of_le_dist (by simpa [mem_ball, not_lt, dist_comm] using hx)
            simp [hbx0]
        refine hle_ind.trans ?_
        have hsubδ : ball (0 : EuclideanSpace ℝ (Fin 1)) δ ⊆ ball 0 (1 / 2) :=
          ball_subset_ball hδ_lt.le
        rw [setIntegral_indicator measurableSet_ball, inter_eq_self_of_subset_right hsubδ,
          setIntegral_const, smul_eq_mul, mul_one]
        have hvol : volume.real (ball (0 : EuclideanSpace ℝ (Fin 1)) δ) = 2 * δ := by
          have hpre : lineEquiv ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 1)) δ = Ioo (-δ) δ := by
            ext t
            simp [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
          rw [Measure.real, ← measurePreserving_lineEquiv.measure_preimage
            measurableSet_ball.nullMeasurableSet, hpre, Real.volume_Ioo,
            ENNReal.toReal_ofReal (by linarith)]
          ring
        exact hvol.le
      calc ‖hφ_mem.toLp (φ : EuclideanSpace ℝ (Fin 1) → ℝ)‖
          = Real.sqrt (‖hφ_mem.toLp (φ : EuclideanSpace ℝ (Fin 1) → ℝ)‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (2 * δ) := Real.sqrt_le_sqrt hsq
    have hg_norm : ‖hg_mem.toLp (fun x ↦ ⟪e₀, W1p.gradient (w 0) x⟫_ℝ)‖ ≤ M := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [hg_mem.coeFn_toLp] with x hx
      rw [hx, Real.norm_eq_abs]
      calc |⟪e₀, W1p.gradient (w 0) x⟫_ℝ| ≤ ‖e₀‖ * ‖W1p.gradient (w 0) x‖ :=
            abs_real_inner_le_norm _ _
        _ = ‖W1p.gradient (w 0) x‖ := by rw [he₀_norm, one_mul]
    have hcs := abs_real_inner_le_norm (hφ_mem.toLp (φ : EuclideanSpace ℝ (Fin 1) → ℝ))
      (hg_mem.toLp (fun x ↦ ⟪e₀, W1p.gradient (w 0) x⟫_ℝ))
    rw [hterm2_inner, abs_of_pos zero_lt_two] at hcs
    have hbound_prod : Real.sqrt (2 * δ) * M < 2 := by
      have hδ_le : 2 * δ ≤ 1 / (M + 1) ^ 2 := by
        have h1 : δ ≤ 1 / (2 * (M + 1) ^ 2) := min_le_right _ _
        calc 2 * δ ≤ 2 * (1 / (2 * (M + 1) ^ 2)) := by gcongr
          _ = 1 / (M + 1) ^ 2 := by field_simp
      have hsqrt : Real.sqrt (2 * δ) ≤ 1 / (M + 1) := by
        calc Real.sqrt (2 * δ) ≤ Real.sqrt (1 / (M + 1) ^ 2) := Real.sqrt_le_sqrt hδ_le
          _ = 1 / (M + 1) := by
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)]
      have hM_nn : 0 ≤ M := norm_nonneg _
      have hlt : 1 / (M + 1) * M < 1 := by
        rw [one_div, inv_mul_lt_one₀ (by positivity)]
        linarith
      calc Real.sqrt (2 * δ) * M ≤ (1 / (M + 1)) * M := by gcongr
        _ < 1 := hlt
        _ < 2 := one_lt_two
    have h2_le : (2 : ℝ) ≤ Real.sqrt (2 * δ) * M := hcs.trans (mul_le_mul hφ_norm hg_norm
      (norm_nonneg _) (Real.sqrt_nonneg _))
    linarith
  have hnot_pde : ¬ ∃ M_f : ℝ, 0 ≤ M_f ∧ ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ,
      AEStronglyMeasurable f (volume.restrict (ball 0 1)) ∧
      (∀ᵐ x ∂volume.restrict (ball 0 1), |f x| ≤ M_f) ∧
      ∀ φ : 𝓓(B, ℝ),
        ∫ x in ball 0 1,
          ⟪pLaplaceVec 2 (W1p.gradient u x),
            ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ =
        ∫ x in ball 0 1, f x * φ x := by
    rintro ⟨M_f, hMf, f, hf_m, hf_b, hpde⟩
    let δ : ℝ := min (1 / 2) (1 / (2 * (M_f + 1)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_lt : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1)) :=
      ⟨δ / 2, δ, half_pos hδ_pos, half_lt_self hδ_pos⟩
    have hb_supp : tsupport b ⊆ ball 0 1 := by
      rw [b.tsupport_eq]
      exact closedBall_subset_ball hδ_lt
    let φ : 𝓓(B, ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, hb_supp⟩
    have hφ0 : (φ : EuclideanSpace ℝ (Fin 1) → ℝ) 0 = 1 :=
      b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
    have hlhs : ∫ x in ball 0 1,
        ⟪pLaplaceVec 2 (W1p.gradient u x),
          ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ = -2 := by
      have heq : (fun x ↦ ⟪pLaplaceVec 2 (W1p.gradient u x),
            ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ)
          =ᵐ[volume.restrict (ball 0 1)]
          fun x ↦ ⟪if 0 < x 0 then e₀ else -e₀,
            ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ := by
        filter_upwards [hug_ae] with x hx
        rw [hx, pLaplaceVec_two]
      rw [integral_congr_ae heq, abs_coord_flux_pairing_eq zero_lt_one, hφ0, mul_one]
    have hrhs_le : |∫ x in ball 0 1, f x * (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x| ≤
        M_f * (2 * δ) := by
      have hint_ind : IntegrableOn
          (fun x ↦ (ball (0 : EuclideanSpace ℝ (Fin 1)) δ).indicator (fun _ ↦ M_f) x)
          (ball 0 1) volume :=
        (integrable_indicator_iff measurableSet_ball).2
          (integrableOn_const
            (hs := (isBounded_ball.measure_lt_top.trans_le'
              (Measure.restrict_apply_le _ _)).ne))
      have hle_norm : |∫ x in ball 0 1, f x * (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x| ≤
          ∫ x in ball 0 1, ‖f x * (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x‖ :=
        (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      refine hle_norm.trans ?_
      have hmono : ∫ x in ball 0 1, ‖f x * (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x‖ ≤
          ∫ x in ball 0 1, (ball (0 : EuclideanSpace ℝ (Fin 1)) δ).indicator (fun _ ↦ M_f) x := by
        refine integral_mono_ae ?_ hint_ind ?_
        · have hf_int : IntegrableOn (fun x ↦ ‖f x * (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x‖)
              (ball 0 1) volume := by
            refine hint_ind.mono' (hf_m.mul φ.continuous.aestronglyMeasurable).norm ?_
            filter_upwards [hf_b] with x hx
            by_cases hxδ : x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) δ
            · rw [indicator_of_mem hxδ, norm_norm, Real.norm_eq_abs, abs_mul]
              have hφ1 : |(φ : EuclideanSpace ℝ (Fin 1) → ℝ) x| ≤ 1 := by
                change |b x| ≤ 1
                rw [abs_of_nonneg b.nonneg]
                exact b.le_one
              exact (mul_le_mul hx hφ1 (abs_nonneg _) hMf).trans_eq (mul_one _)
            · have hbx0 : (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x = 0 := by
                change b x = 0
                exact b.zero_of_le_dist (by simpa [mem_ball, not_lt, dist_comm] using hxδ)
              rw [indicator_of_notMem hxδ, hbx0, mul_zero, norm_zero, norm_zero]
          exact hf_int
        · filter_upwards [hf_b] with x hx
          by_cases hxδ : x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) δ
          · rw [indicator_of_mem hxδ, Real.norm_eq_abs, abs_mul]
            have hφ1 : |(φ : EuclideanSpace ℝ (Fin 1) → ℝ) x| ≤ 1 := by
              change |b x| ≤ 1
              rw [abs_of_nonneg b.nonneg]
              exact b.le_one
            exact (mul_le_mul hx hφ1 (abs_nonneg _) hMf).trans_eq (mul_one _)
          · have hbx0 : (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x = 0 := by
              change b x = 0
              exact b.zero_of_le_dist (by simpa [mem_ball, not_lt, dist_comm] using hxδ)
            rw [indicator_of_notMem hxδ, hbx0, mul_zero, norm_zero]
      refine hmono.trans ?_
      have hsubδ : ball (0 : EuclideanSpace ℝ (Fin 1)) δ ⊆ ball 0 1 :=
        ball_subset_ball hδ_lt.le
      rw [setIntegral_indicator measurableSet_ball, inter_eq_self_of_subset_right hsubδ,
        setIntegral_const, smul_eq_mul, mul_comm]
      have hvol : volume.real (ball (0 : EuclideanSpace ℝ (Fin 1)) δ) = 2 * δ := by
        have hpre : lineEquiv ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 1)) δ = Ioo (-δ) δ := by
          ext t
          simp [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
        rw [Measure.real, ← measurePreserving_lineEquiv.measure_preimage
          measurableSet_ball.nullMeasurableSet, hpre, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith)]
        ring
      rw [hvol]
    have hcontra := hpde φ
    rw [hlhs] at hcontra
    have h2_le : (2 : ℝ) ≤ M_f * (2 * δ) := by
      calc (2 : ℝ) = |(-2 : ℝ)| := by norm_num
        _ = |∫ x in ball 0 1, f x * (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x| := by rw [hcontra]
        _ ≤ M_f * (2 * δ) := hrhs_le
    have hlt : M_f * (2 * δ) < 1 := by
      have hδ2 : 2 * δ ≤ 1 / (M_f + 1) := by
        have h1 : δ ≤ 1 / (2 * (M_f + 1)) := min_le_right _ _
        calc 2 * δ ≤ 2 * (1 / (2 * (M_f + 1))) := by gcongr
          _ = 1 / (M_f + 1) := by field_simp
      calc M_f * (2 * δ) ≤ M_f * (1 / (M_f + 1)) := by gcongr
        _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
    linarith
  exact ⟨u, huv, hu_val_b, hu_grad_b, hnot_c1, hnot_w12, hnot_pde⟩

/-- **Sharpness Witness for $1 < p$ at $p = 1$ (Standard Lean Axioms).**
On the unit ball $B = B_1(0) \subseteq \mathbb{R}^1$ at $p = 1$, the piecewise linear function
$x \mapsto \max(x_0, 0) + x_0$ represents a bounded weak $1$-harmonic Sobolev function
$u \in W^{1,1}(B)$ with $|u| \le 2$ a.e. and
$\int_B \langle J_1(\nabla u), \nabla \varphi\rangle = 0$ for all $\varphi \in \mathcal{D}(B)$,
yet $u$ admits no $C^1$ representative on $B_{1/2}(0)$. -/
private theorem oneLaplace_kink_sharpness_witness :
    let B : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨ball 0 1, isOpen_ball⟩
    let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal 1) := ⟨by simp⟩
    ∃ u : W1p volume B (ENNReal.ofReal 1),
      W1p.value u =ᵐ[volume.restrict (ball 0 1)]
        (fun x ↦ if x 0 ≤ 0 then x 0 else 2 * x 0) ∧
      (∀ᵐ x ∂volume.restrict (ball 0 1), |W1p.value u x| ≤ 2) ∧
      (∀ φ : 𝓓(B, ℝ),
        ∫ x in ball 0 1,
          ⟪pLaplaceVec 1 (W1p.gradient u x),
            ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ =
        ∫ x in ball 0 1, (0 : ℝ) * φ x) ∧
      (¬ ∃ v : EuclideanSpace ℝ (Fin 1) → ℝ,
        ContDiffOn ℝ 1 v (ball 0 (1 / 2)) ∧
        W1p.value u =ᵐ[volume.restrict (ball 0 (1 / 2))] v) := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal 1) := ⟨by simp⟩
  dsimp only
  let B : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨ball 0 1, isOpen_ball⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have h1_ne_top : ENNReal.ofReal 1 ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨_, _, coord, hcoord_v, hcoord_g, _⟩ :=
    affine_mem_w1p_and_harmonic (q := ENNReal.ofReal 1) (R := 1) 1
      (0 : EuclideanSpace ℝ (Fin 1)) e₀ 0
  have hcoord_x : ∀ x : EuclideanSpace ℝ (Fin 1), ⟪e₀, x⟫_ℝ + 0 = x 0 := fun x ↦ by
    simp [e₀, EuclideanSpace.inner_single_left]
  let u : W1p volume B (ENNReal.ofReal 1) := coord + W1p.posPart h1_ne_top coord
  have huv : W1p.value u =ᵐ[volume.restrict (ball 0 1)]
      fun x ↦ if x 0 ≤ 0 then x 0 else 2 * x 0 := by
    filter_upwards [W1p.value_add_ae coord (W1p.posPart h1_ne_top coord),
      W1p.value_posPart (mu := volume) (Omega := B) h1_ne_top coord ▸
        Lp.coeFn_posPart (W1p.value coord),
      hcoord_v] with x hadd hp hc
    simp only [Pi.add_apply, hcoord_x] at hadd hp hc
    rw [hadd, hp, hc]
    split_ifs with hx
    · rw [max_eq_right hx, add_zero]
    · rw [max_eq_left (not_le.1 hx).le]; ring
  have hu_bound : ∀ᵐ x ∂volume.restrict (ball 0 1), |W1p.value u x| ≤ 2 := by
    filter_upwards [huv, ae_restrict_mem measurableSet_ball] with x hx hxB
    rw [hx]
    have hnorm : |x 0| ≤ 1 := by
      have h := PiLp.norm_apply_le x (0 : Fin 1)
      simpa [Real.norm_eq_abs] using h.trans (mem_ball_zero_iff.1 hxB).le
    split_ifs with hle
    · linarith
    · rw [abs_mul, abs_of_pos zero_lt_two]; linarith
  have hug_ae : ∀ᵐ x ∂volume.restrict (ball 0 1),
      W1p.gradient u x = (if 0 < x 0 then (2 : ℝ) else 1) • e₀ := by
    filter_upwards [Lp.coeFn_add (W1p.gradient coord)
        (W1p.gradient (W1p.posPart h1_ne_top coord)),
      W1p.gradient_posPart_ae h1_ne_top coord, hcoord_v, hcoord_g] with x hadd hgp hcv hcg
    rw [W1p.gradient_add, hadd, Pi.add_apply, hgp, hcg]
    have hc_val : W1p.value coord x = x 0 := by simpa [hcoord_x] using hcv
    by_cases hx : 0 < x 0
    · simp [indicator_of_mem, hx, hc_val, hcg, two_smul]
    · simp [indicator_of_notMem, hx, hc_val]
  have hp1_flux : ∀ᵐ x ∂volume.restrict (ball 0 1),
      pLaplaceVec 1 (W1p.gradient u x) = e₀ := by
    filter_upwards [hug_ae] with x hx
    rw [hx]
    have ht : 0 < (if 0 < x 0 then (2 : ℝ) else 1) := by split_ifs <;> norm_num
    rw [pLaplaceVec_def, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg ht.le,
      show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, smul_smul, inv_mul_cancel₀ ht.ne',
      one_smul]
  have hharm : ∀ φ : 𝓓(B, ℝ),
      ∫ x in ball 0 1,
        ⟪pLaplaceVec 1 (W1p.gradient u x),
          ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ =
      ∫ x in ball 0 1, (0 : ℝ) * φ x := fun φ ↦ by
    have heq : (fun x ↦ ⟪pLaplaceVec 1 (W1p.gradient u x),
          ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ)
        =ᵐ[volume.restrict (ball 0 1)]
        fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x e₀ := by
      filter_upwards [hp1_flux] with x hx
      rw [hx, real_inner_comm, inner_gradient_left,
        (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
    rw [integral_congr_ae heq]
    simp only [zero_mul, integral_zero]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact TestFunction.integral_lineDeriv_eq_zero φ e₀
    · intro x hx
      exact TauCeti.lineDeriv_of_notMem_tsupport (fun hxt ↦ hx (φ.tsupport_subset hxt)) _
  have hnot_c1 : ¬ ∃ v : EuclideanSpace ℝ (Fin 1) → ℝ,
      ContDiffOn ℝ 1 v (ball 0 (1 / 2)) ∧
      W1p.value u =ᵐ[volume.restrict (ball 0 (1 / 2))] v := by
    let kink : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if x 0 ≤ 0 then x 0 else 2 * x 0
    have hkink_cont : Continuous kink := by
      have h_eq : kink = fun x ↦ x 0 + max (x 0) 0 := funext fun x ↦ by
        simp only [kink]
        split_ifs with hx
        · rw [max_eq_right hx, add_zero]
        · rw [max_eq_left (not_le.1 hx).le]; ring
      rw [h_eq]; fun_prop
    refine not_contDiffOn_of_slope_jump hkink_cont huv (by norm_num : (2 : ℝ) ≠ 1)
      (fun t ht ↦ by simp [kink, lineEquiv_apply_zero, ht.1.not_ge, ht.1.ne'])
      (fun t ht ↦ by simp [kink, lineEquiv_apply_zero, ht.2.le, ht.2.ne])
  exact ⟨u, huv, hu_bound, hharm, hnot_c1⟩

end BaseCasesAndSharpness

end PaperLib.NonlinearPotentialPDE
