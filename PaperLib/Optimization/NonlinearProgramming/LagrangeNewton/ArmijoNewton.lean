/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import PaperLib.Optimization.NonlinearProgramming.LagrangeNewton.KKTEnvelope
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Brezzi
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Lagrange–Newton Method with Armijo Backtracking on Hilbert Spaces

Dimension-free global and local convergence theory for the equality-constrained Lagrange–Newton
method with Armijo backtracking on real Hilbert spaces `V` and `Y`.

Given a surjective continuous linear constraint operator `L : V →L[ℝ] Y`, right-hand side `B : Y`,
and an `m`-strongly convex objective `f : V → ℝ` (`0 < m`) with `M`-Lipschitz gradient `g : V → V`
and Fréchet derivative `H : V → V →L[ℝ] V`, the linearized KKT system at `(a, lam)` is uniquely
solvable via Brezzi's saddle-point splitting theorem. Combining the resulting feasible Newton
direction with Armijo backtracking yields global R-linear primal–dual convergence, eventual unit
step acceptance when `0 < η < 1 / 2` and `H` is continuous at the KKT solution `aStar`, local
primal–dual superlinear convergence, and local quadratic convergence when `H` is locally Lipschitz
at `aStar`.

## Main declarations

* Second-order Hessian properties: `PaperLib.Optimization.hessian_symmetric`,
  `PaperLib.Optimization.norm_hessian_le`, `PaperLib.Optimization.hessian_coercive`,
  `PaperLib.Optimization.inner_hessian_sq_le`.
* Linearized KKT system & Brezzi solvability: `PaperLib.Optimization.IsLinearizedKKTStep`,
  `PaperLib.Optimization.existsUnique_isLinearizedKKTStep_of_coercive`,
  `PaperLib.Optimization.existsUnique_isLinearizedKKTStep`,
  `PaperLib.Optimization.linearizedKKTStep`,
  `PaperLib.Optimization.isLinearizedKKTStep_linearizedKKTStep`,
  `PaperLib.Optimization.eq_linearizedKKTStep_of_isLinearizedKKTStep`.
* Armijo backtracking line search: `PaperLib.Optimization.armijoBacktrackingExp`,
  `PaperLib.Optimization.armijoBacktrackingStep`,
  `PaperLib.Optimization.exists_armijoBacktracking_exp`,
  `PaperLib.Optimization.armijoBacktrackingStep_armijo_le`,
  `PaperLib.Optimization.armijoBacktrackingStep_satisfiesArmijo`,
  `PaperLib.Optimization.armijoBacktrackingExp_minimal`,
  `PaperLib.Optimization.min_le_armijoBacktrackingStep`.
* Lagrange–Newton sequence & global/local convergence: `PaperLib.Optimization.lagrangeNewtonStep`,
  `PaperLib.Optimization.lagrangeNewtonSeq`, `PaperLib.Optimization.lagrangeNewtonSeq_feasible`,
  `PaperLib.Optimization.lagrangeNewtonSeq_step_ker`,
  `PaperLib.Optimization.lagrangeNewtonSeq_step_size_ge`,
  `PaperLib.Optimization.lagrangeNewtonSeq_objective_contraction`,
  `PaperLib.Optimization.lagrangeNewtonSeq_primal_rlinear`,
  `PaperLib.Optimization.lagrangeNewtonSeq_tendsto_primal`,
  `PaperLib.Optimization.lagrangeNewtonSeq_dual_rlinear`,
  `PaperLib.Optimization.lagrangeNewtonSeq_tendsto_dual`,
  `PaperLib.Optimization.lagrangeNewtonSeq_tendsto`,
  `PaperLib.Optimization.lagrangeNewtonSeq_eventually_unit_step`,
  `PaperLib.Optimization.lagrangeNewtonSeq_superlinear_primal`,
  `PaperLib.Optimization.lagrangeNewtonSeq_superlinear`,
  `PaperLib.Optimization.lagrangeNewtonSeq_quadratic_primal`,
  `PaperLib.Optimization.lagrangeNewtonSeq_quadratic`.
-/

public section

noncomputable section

open Asymptotics Filter Metric Set Topology
open _root_.Optimization (SatisfiesArmijo satisfiesArmijo_iff_of_hasDerivAt)
open scoped InnerProductSpace RealInnerProductSpace

namespace PaperLib.Optimization

/-! ### 1. Second-order Hessian properties from strong convexity and smoothness -/

section HessianProperties

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {m M : ℝ} {f : V → ℝ} {g : V → V} {H : V → V →L[ℝ] V}

/-- Symmetry of the Hessian operator `H x = D g(x)` for a differentiable gradient `g` of `f`. -/
theorem hessian_symmetric (hf : ∀ x : V, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hH : ∀ x : V, HasFDerivAt g (H x) x) (x u v : V) :
    ⟪H x u, v⟫_ℝ = ⟪u, H x v⟫_ℝ := by
  have h := second_derivative_symmetric hf ((innerSL ℝ).hasFDerivAt.comp x (hH x)) u v
  change ⟪H x u, v⟫_ℝ = ⟪H x v, u⟫_ℝ at h
  rw [h, real_inner_comm]

/-- Operator norm bound `‖H x‖ ≤ M` for the derivative of an `M`-Lipschitz gradient field. -/
theorem norm_hessian_le (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hH : ∀ x : V, HasFDerivAt g (H x) x) (x : V) : ‖H x‖ ≤ M := by
  refine (H x).opNorm_le_bound hsmooth.nonneg fun v ↦ ?_
  have hd : HasDerivAt (fun t : ℝ ↦ g (x + t • v)) (H x v) 0 :=
    ((by simpa using hH x : HasFDerivAt g (H x) (x + (0 : ℝ) • v))).comp_hasDerivAt 0
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  have htend : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (g (x + t • v) - g x)‖) (𝓝[>] 0) (𝓝 ‖H x v‖) := by
    simpa [slope_def_module, zero_add] using hd.tendsto_slope_zero_right.norm
  refine le_of_tendsto htend (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
  calc ‖t⁻¹ • (g (x + t • v) - g x)‖
      = t⁻¹ * ‖g (x + t • v) - g x‖ := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
    _ ≤ t⁻¹ * (M * ‖(x + t • v) - x‖) :=
        mul_le_mul_of_nonneg_left (hsmooth.lipschitz _ _) (inv_nonneg.2 ht.le)
    _ = M * ‖v‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]; field_simp [ht.ne']

/-- Hessian coercivity `m * ‖v‖ ^ 2 ≤ ⟪H x v, v⟫_ℝ` for an `m`-strongly convex function with
differentiable gradient `g`. -/
theorem hessian_coercive (hconv : StrongConvexOn Set.univ m f)
    (hf : ∀ x : V, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hH : ∀ x : V, HasFDerivAt g (H x) x) (x v : V) :
    m * ‖v‖ ^ 2 ≤ ⟪H x v, v⟫_ℝ := by
  have hd : HasDerivAt (fun t : ℝ ↦ g (x + t • v)) (H x v) 0 :=
    ((by simpa using hH x : HasFDerivAt g (H x) (x + (0 : ℝ) • v))).comp_hasDerivAt 0
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (g (x + t • v) - g x)) (𝓝[>] 0) (𝓝 (H x v)) := by
    simpa [slope_def_module, zero_add] using hd.tendsto_slope_zero_right
  refine ge_of_tendsto (hslope.inner tendsto_const_nhds)
    (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
  have h1 := hconv.add_inner_add_half_le_of_hasFDerivAt (hf x) (x + t • v)
  have h2 := hconv.add_inner_add_half_le_of_hasFDerivAt (hf (x + t • v)) x
  rw [add_sub_cancel_left] at h1
  rw [show x - (x + t • v) = -(t • v) by abel, inner_neg_right, norm_neg] at h2
  have hmono : m * (t ^ 2 * ‖v‖ ^ 2) ≤ t * ⟪g (x + t • v) - g x, v⟫_ℝ := by
    have : m * ‖t • v‖ ^ 2 ≤ ⟪g (x + t • v) - g x, t • v⟫_ℝ := by rw [inner_sub_left]; linarith
    rwa [norm_smul, Real.norm_of_nonneg ht.le, mul_pow, inner_smul_right] at this
  rw [inner_smul_left, RCLike.conj_to_real, le_inv_mul_iff₀ ht]
  exact le_of_mul_le_mul_left (by nlinarith) ht

/-- Symmetric positive-semidefinite Cauchy–Schwarz inequality for `A : V →L[ℝ] V`:
`⟪A u, v⟫_ℝ ^ 2 ≤ ⟪A u, u⟫_ℝ * ⟪A v, v⟫_ℝ`. -/
theorem inner_hessian_sq_le {A : V →L[ℝ] V}
    (hsym : ∀ u v : V, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ)
    (hpsd : ∀ v : V, 0 ≤ ⟪A v, v⟫_ℝ) (u v : V) :
    ⟪A u, v⟫_ℝ ^ 2 ≤ ⟪A u, u⟫_ℝ * ⟪A v, v⟫_ℝ := by
  have hquad (t : ℝ) : 0 ≤ ⟪A u, u⟫_ℝ + 2 * t * ⟪A u, v⟫_ℝ + t ^ 2 * ⟪A v, v⟫_ℝ := by
    have hvu : ⟪A v, u⟫_ℝ = ⟪A u, v⟫_ℝ := by rw [real_inner_comm, hsym u v]
    have h0 := hpsd (u + t • v)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, hvu] at h0
    linarith
  rcases (hpsd v).eq_or_lt with hv0 | hvpos
  · have hzero : ⟪A u, v⟫_ℝ = 0 := by
      by_contra hne
      have hq := hquad (-(⟪A u, u⟫_ℝ + 1) / (2 * ⟪A u, v⟫_ℝ))
      rw [← hv0, mul_zero, add_zero] at hq
      have hcalc : 2 * (-(⟪A u, u⟫_ℝ + 1) / (2 * ⟪A u, v⟫_ℝ)) * ⟪A u, v⟫_ℝ = -(⟪A u, u⟫_ℝ + 1) := by
        field_simp [hne]
      linarith
    rw [hzero, ← hv0]; norm_num
  · have hq := hquad (-⟪A u, v⟫_ℝ / ⟪A v, v⟫_ℝ)
    have hcalc :
        (⟪A u, u⟫_ℝ + 2 * (-⟪A u, v⟫_ℝ / ⟪A v, v⟫_ℝ) * ⟪A u, v⟫_ℝ +
          (-⟪A u, v⟫_ℝ / ⟪A v, v⟫_ℝ) ^ 2 * ⟪A v, v⟫_ℝ) * ⟪A v, v⟫_ℝ =
        ⟪A u, u⟫_ℝ * ⟪A v, v⟫_ℝ - ⟪A u, v⟫_ℝ ^ 2 := by field_simp [hvpos.ne']; ring
    linarith [mul_nonneg hq hvpos.le]

private lemma continuousAt_of_local_lip {H : V → V →L[ℝ] V} {aStar : V} {K_H δ : ℝ}
    (hKH : 0 ≤ K_H) (hδ : 0 < δ)
    (hHlip : ∀ x ∈ Metric.ball aStar δ, ‖H x - H aStar‖ ≤ K_H * ‖x - aStar‖) :
    ContinuousAt H aStar := by
  rw [Metric.continuousAt_iff]
  refine fun ε hε ↦ ⟨min δ (ε / (K_H + 1)), lt_min hδ (by positivity), fun x hx ↦ ?_⟩
  have hxe : dist x aStar < ε / (K_H + 1) := lt_of_lt_of_le hx (min_le_right _ _)
  rw [dist_eq_norm] at hxe ⊢
  calc ‖H x - H aStar‖ ≤ K_H * ‖x - aStar‖ := hHlip x (lt_of_lt_of_le hx (min_le_left _ _))
    _ ≤ K_H * (ε / (K_H + 1)) := mul_le_mul_of_nonneg_left hxe.le hKH
    _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith

private lemma hasDerivAt_ray_sub_linear {g : V → V} {H : V → V →L[ℝ] V}
    (hH : ∀ z : V, HasFDerivAt g (H z) z) (a da : V) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ g (a + t • da) - t • H a da) ((H (a + s • da) - H a) da) s :=
  ((hH (a + s • da)).comp_hasDerivAt s
      (by simpa using ((hasDerivAt_id s).smul_const da).const_add a)).fun_sub
    (by simpa using (hasDerivAt_id s).smul_const (H a da))

private lemma norm_grad_taylor_le_of_local_lip {g : V → V} {H : V → V →L[ℝ] V} {aStar x : V}
    {K_H δ : ℝ} (hKH : 0 ≤ K_H) (hH : ∀ z : V, HasFDerivAt g (H z) z)
    (hHlip : ∀ z ∈ Metric.ball aStar δ, ‖H z - H aStar‖ ≤ K_H * ‖z - aStar‖)
    (hx : x ∈ Metric.ball aStar δ) :
    ‖g x - g aStar - H aStar (x - aStar)‖ ≤ K_H * ‖x - aStar‖ ^ 2 := by
  let φ : ℝ → V := fun s ↦ g (aStar + s • (x - aStar)) - s • H aStar (x - aStar)
  have hle := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := φ)
    (f' := fun s ↦ (H (aStar + s • (x - aStar)) - H aStar) (x - aStar))
    (C := K_H * ‖x - aStar‖ ^ 2)
    (fun s _ ↦ (hasDerivAt_ray_sub_linear hH aStar (x - aStar) s).hasDerivWithinAt) (fun s hs ↦ by
      have hsball : aStar + s • (x - aStar) ∈ Metric.ball aStar δ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hs.1]
        have hxnorm : ‖x - aStar‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hx
        exact (mul_le_mul_of_nonneg_right hs.2.le (norm_nonneg _)).trans_lt (by simpa using hxnorm)
      calc ‖(H (aStar + s • (x - aStar)) - H aStar) (x - aStar)‖
          ≤ ‖H (aStar + s • (x - aStar)) - H aStar‖ * ‖x - aStar‖ :=
            (H (aStar + s • (x - aStar)) - H aStar).le_opNorm _
        _ ≤ (K_H * ‖(aStar + s • (x - aStar)) - aStar‖) * ‖x - aStar‖ :=
            mul_le_mul_of_nonneg_right (hHlip _ hsball) (norm_nonneg _)
        _ = K_H * (s * ‖x - aStar‖) * ‖x - aStar‖ := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
        _ ≤ K_H * (1 * ‖x - aStar‖) * ‖x - aStar‖ := by gcongr; exact hs.2.le
        _ = K_H * ‖x - aStar‖ ^ 2 := by ring)
  have hdiff : φ 1 - φ 0 = g x - g aStar - H aStar (x - aStar) := by
    simp only [φ, one_smul, zero_smul, add_sub_cancel, add_zero, sub_zero]; abel
  rwa [hdiff] at hle

private lemma second_order_remainder_le {M ε : ℝ} {f : V → ℝ} {g : V → V} {H : V → V →L[ℝ] V}
    {a da : V} (hsmooth : TauCeti.HasLipschitzGrad M f g) (hH : ∀ x : V, HasFDerivAt g (H x) x)
    (hε : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖H (a + s • da) - H a‖ ≤ ε) :
    f (a + da) - f a - ⟪g a, da⟫_ℝ - (1 / 2) * ⟪H a da, da⟫_ℝ ≤ ε / 2 * ‖da‖ ^ 2 := by
  let ψ : ℝ → V := fun s ↦ g (a + s • da) - s • H a da
  have hψ_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖ψ t - ψ 0‖ ≤ ε * ‖da‖ * t := fun t ht ↦ by
    simpa only [sub_zero] using norm_image_sub_le_of_norm_deriv_le_segment' (a := (0 : ℝ)) (b := 1)
      (f := ψ) (f' := fun s ↦ (H (a + s • da) - H a) da) (C := ε * ‖da‖)
      (fun s _ ↦ (hasDerivAt_ray_sub_linear hH a da s).hasDerivWithinAt)
      (fun s hs ↦ ((H (a + s • da) - H a).le_opNorm da).trans
        (mul_le_mul_of_nonneg_right (hε s (Ico_subset_Icc_self hs)) (norm_nonneg da))) t ht
  let χ : ℝ → ℝ := fun t ↦
    f (a + t • da) - f a - t * ⟪g a, da⟫_ℝ - (t ^ 2 / 2) * ⟪H a da, da⟫_ℝ -
      (ε / 2 * ‖da‖ ^ 2) * t ^ 2
  have hχ_deriv : ∀ t : ℝ, HasDerivAt χ (⟪ψ t - ψ 0, da⟫_ℝ - ε * ‖da‖ ^ 2 * t) t := fun t ↦ by
    have hray : HasDerivAt (fun s : ℝ ↦ a + s • da) da t := by
      simpa using ((hasDerivAt_id t).smul_const da).const_add a
    have h1 : HasDerivAt (fun s : ℝ ↦ f (a + s • da)) ⟪g (a + t • da), da⟫_ℝ t := by
      simpa only [Function.comp_def, innerSL_apply_apply] using
        (hsmooth.hasFDerivAt (a + t • da)).comp_hasDerivAt t hray
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_id' t).fun_pow 2
    have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 * ⟪H a da, da⟫_ℝ) (t * ⟪H a da, da⟫_ℝ) t := by
      convert (hsq.div_const 2).mul_const ⟪H a da, da⟫_ℝ using 1; ring
    have h4 : HasDerivAt (fun s : ℝ ↦ ε / 2 * ‖da‖ ^ 2 * s ^ 2) (ε * ‖da‖ ^ 2 * t) t := by
      convert hsq.const_mul (ε / 2 * ‖da‖ ^ 2) using 1; ring
    convert (((h1.sub_const (f a)).fun_sub
      (by simpa using (hasDerivAt_id t).mul_const ⟪g a, da⟫_ℝ)).fun_sub h3).fun_sub h4 using 1
    simp only [ψ, zero_smul, add_zero, sub_zero, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real]
    ring
  have hχ_le : χ 1 ≤ χ 0 := by
    by_contra hgt; push Not at hgt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope χ zero_lt_one
      (fun t _ ↦ (hχ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hχ_deriv t).differentiableAt.differentiableWithinAt)
    rw [(hχ_deriv c).deriv, sub_zero, div_one] at hslope
    have hle : ⟪ψ c - ψ 0, da⟫_ℝ ≤ ε * ‖da‖ ^ 2 * c :=
      (real_inner_le_norm _ _).trans <|
        (mul_le_mul_of_nonneg_right (hψ_bound c (Ioo_subset_Icc_self hc)) (norm_nonneg da)).trans_eq
          (by ring)
    linarith
  simp only [χ, one_smul, zero_smul, add_zero, sub_self, one_mul, zero_mul, one_pow,
    zero_pow (by norm_num : 2 ≠ 0), zero_div, mul_one, mul_zero] at hχ_le
  linarith

end HessianProperties

/-! ### 2. Linearized KKT system, right inverse, and Brezzi unique solvability -/

section LinearizedKKT

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {g : V → V} {H : V → V →L[ℝ] V} {L : V →L[ℝ] Y} {B : Y}

/-- The linearized KKT Newton step predicate at `(a, lam)` for gradient `g`, Hessian `H`,
constraint operator `L`, and right-hand side `B`. -/
@[expose]
def IsLinearizedKKTStep (g : V → V) (H : V → V →L[ℝ] V) (L : V →L[ℝ] Y) (B : Y)
    (a : V) (lam : Y) (da : V) (dlam : Y) : Prop :=
  (∀ v : V, ⟪H a da, v⟫_ℝ - ⟪dlam, L v⟫_ℝ = -⟪g a, v⟫_ℝ + ⟪lam, L v⟫_ℝ) ∧
  (∀ μ : Y, ⟪L da, μ⟫_ℝ = -⟪L a - B, μ⟫_ℝ)

/-- Definitional unfolding of `IsLinearizedKKTStep`. -/
theorem isLinearizedKKTStep_def (g : V → V) (H : V → V →L[ℝ] V) (L : V →L[ℝ] Y) (B : Y)
    (a : V) (lam : Y) (da : V) (dlam : Y) :
    IsLinearizedKKTStep g H L B a lam da dlam =
      ((∀ v : V, ⟪H a da, v⟫_ℝ - ⟪dlam, L v⟫_ℝ = -⟪g a, v⟫_ℝ + ⟪lam, L v⟫_ℝ) ∧
        (∀ μ : Y, ⟪L da, μ⟫_ℝ = -⟪L a - B, μ⟫_ℝ)) := rfl

/-- Characterization of `IsLinearizedKKTStep`. -/
@[grind =]
theorem isLinearizedKKTStep_iff {a : V} {lam : Y} {da : V} {dlam : Y} :
    IsLinearizedKKTStep g H L B a lam da dlam ↔
      (∀ v : V, ⟪H a da, v⟫_ℝ - ⟪dlam, L v⟫_ℝ = -⟪g a, v⟫_ℝ + ⟪lam, L v⟫_ℝ) ∧
        (∀ μ : Y, ⟪L da, μ⟫_ℝ = -⟪L a - B, μ⟫_ℝ) := Iff.rfl

/-- Any linearized KKT step restores primal feasibility in one full step: `L (a + da) = B`. -/
theorem IsLinearizedKKTStep.map_add_eq {a : V} {lam : Y} {da : V} {dlam : Y}
    (h : IsLinearizedKKTStep g H L B a lam da dlam) : L (a + da) = B := by
  have hzero : L da + (L a - B) = 0 :=
    (inner_self_eq_zero (𝕜 := ℝ)).1 (by rw [inner_add_left, h.2]; linarith)
  rw [map_add]
  exact sub_eq_zero.1 (by rw [show L a + L da - B = L da + (L a - B) by abel, hzero])

/-- At a feasible point `L a = B`, every linearized KKT step lies in `ker L`. -/
theorem IsLinearizedKKTStep.map_eq_zero_of_feasible {a : V} {lam : Y} {da : V} {dlam : Y}
    (h : IsLinearizedKKTStep g H L B a lam da dlam) (hfeas : L a = B) : L da = 0 := by
  have hadd := h.map_add_eq; rw [map_add, hfeas] at hadd; exact add_eq_left.1 hadd

/-- At a feasible point `L a = B`, every damped update `a + τ • da` remains feasible. -/
theorem IsLinearizedKKTStep.feasible_add_smul {a : V} {lam : Y} {da : V} {dlam : Y}
    (h : IsLinearizedKKTStep g H L B a lam da dlam) (hfeas : L a = B) (τ : ℝ) :
    L (a + τ • da) = B := by
  rw [map_add, map_smul, h.map_eq_zero_of_feasible hfeas, smul_zero, add_zero, hfeas]

/-- Exact directional derivative identity at a feasible point: `⟪g a, da⟫_ℝ = -⟪H a da, da⟫_ℝ`. -/
theorem IsLinearizedKKTStep.inner_grad_eq_neg_hessian {a : V} {lam : Y} {da : V} {dlam : Y}
    (h : IsLinearizedKKTStep g H L B a lam da dlam) (hfeas : L a = B) :
    ⟪g a, da⟫_ℝ = -⟪H a da, da⟫_ℝ := by
  have h1 := h.1 da
  rw [h.map_eq_zero_of_feasible hfeas, inner_zero_right, inner_zero_right] at h1; linarith

/-- Strict-descent inequality `⟪g a, da⟫_ℝ ≤ -m * ‖da‖ ^ 2` at a feasible point when `H a` is
`m`-coercive. -/
theorem IsLinearizedKKTStep.inner_grad_le_neg_mul_norm_sq {a : V} {lam : Y} {da : V} {dlam : Y}
    {m : ℝ} (h : IsLinearizedKKTStep g H L B a lam da dlam) (hfeas : L a = B)
    (hcoerc : m * ‖da‖ ^ 2 ≤ ⟪H a da, da⟫_ℝ) :
    ⟪g a, da⟫_ℝ ≤ -m * ‖da‖ ^ 2 := by
  rw [h.inner_grad_eq_neg_hessian hfeas]; linarith

/-- Canonical linearized KKT step selector returning the unique solution when one exists (and
`(0, 0)` otherwise). -/
@[expose]
def linearizedKKTStep (g : V → V) (H : V → V →L[ℝ] V) (L : V →L[ℝ] Y) (B : Y)
    (a : V) (lam : Y) : V × Y := by
  classical
  exact if h : ∃ p : V × Y, IsLinearizedKKTStep g H L B a lam p.1 p.2 then h.choose else (0, 0)

/-- Definitional unfolding of `linearizedKKTStep`. -/
theorem linearizedKKTStep_def (g : V → V) (H : V → V →L[ℝ] V) (L : V →L[ℝ] Y) (B : Y)
    (a : V) (lam : Y) :
    linearizedKKTStep g H L B a lam =
      (by classical
          exact if h : ∃ p : V × Y, IsLinearizedKKTStep g H L B a lam p.1 p.2 then
            h.choose else (0, 0)) := rfl

private lemma constrained_quadratic_growth {m : ℝ} {f : V → ℝ} {aStar : V} {lamStar : Y} {a : V}
    (hconv : StrongConvexOn Set.univ m f) (hf : HasFDerivAt f (innerSL ℝ (g aStar)) aStar)
    (hkkt : IsEqKKTPoint g L B aStar lamStar) (hfeas : L a = B) :
    m / 2 * ‖a - aStar‖ ^ 2 ≤ f a - f aStar := by
  have hsc := hconv.add_inner_add_half_le_of_hasFDerivAt hf a
  have hker : L (a - aStar) = 0 := by rw [map_sub, hfeas, hkkt.feasible, sub_self]
  have hgrad : ⟪g aStar, a - aStar⟫_ℝ = 0 := by
    rw [hkkt.stationarity (a - aStar), hker, inner_zero_right]
  linarith

private lemma two_mul_gap_le_mul_hessian_step {m M : ℝ} {f : V → ℝ} {aStar a da : V} {lam dlam : Y}
    (hm : 0 < m) (hconv : StrongConvexOn Set.univ m f)
    (hsmooth : TauCeti.HasLipschitzGrad M f g) (hH : ∀ x : V, HasFDerivAt g (H x) x)
    (hstep : IsLinearizedKKTStep g H L B a lam da dlam) (hfeas : L a = B)
    (hfeasStar : L aStar = B) :
    2 * m * (f a - f aStar) ≤ M * ⟪H a da, da⟫_ℝ := by
  have hcoerc := hessian_coercive hconv hsmooth.hasFDerivAt hH a
  have hpsd : ∀ v : V, 0 ≤ ⟪H a v, v⟫_ℝ := fun v ↦
    le_trans (mul_nonneg hm.le (sq_nonneg _)) (hcoerc v)
  by_cases ha : a = aStar
  · subst ha; simp only [sub_self, mul_zero]; exact mul_nonneg hsmooth.nonneg (hpsd da)
  · have hr2pos : 0 < ‖aStar - a‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm ha)))
    have hker : L (aStar - a) = 0 := by rw [map_sub, hfeasStar, hfeas, sub_self]
    have hgrad_eq : ⟪g a, aStar - a⟫_ℝ = -⟪H a da, aStar - a⟫_ℝ := by
      have h1 := hstep.1 (aStar - a); rw [hker, inner_zero_right, inner_zero_right] at h1; linarith
    have hcs : ⟪g a, aStar - a⟫_ℝ ^ 2 ≤ ⟪H a da, da⟫_ℝ * (M * ‖aStar - a‖ ^ 2) := by
      calc ⟪g a, aStar - a⟫_ℝ ^ 2 = ⟪H a da, aStar - a⟫_ℝ ^ 2 := by rw [hgrad_eq, neg_sq]
        _ ≤ ⟪H a da, da⟫_ℝ * ⟪H a (aStar - a), aStar - a⟫_ℝ :=
            inner_hessian_sq_le (hessian_symmetric hsmooth.hasFDerivAt hH a) hpsd da (aStar - a)
        _ ≤ ⟪H a da, da⟫_ℝ * (M * ‖aStar - a‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (hpsd da)
            calc ⟪H a (aStar - a), aStar - a⟫_ℝ ≤ ‖H a (aStar - a)‖ * ‖aStar - a‖ :=
                  real_inner_le_norm _ _
              _ ≤ (‖H a‖ * ‖aStar - a‖) * ‖aStar - a‖ := by gcongr; exact (H a).le_opNorm _
              _ ≤ (M * ‖aStar - a‖) * ‖aStar - a‖ := by gcongr; exact norm_hessian_le hsmooth hH a
              _ = M * ‖aStar - a‖ ^ 2 := by ring
    have hsc := hconv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt a) aStar
    have hkey : 2 * m * ‖aStar - a‖ ^ 2 * (f a - f aStar) ≤ ⟪g a, aStar - a⟫_ℝ ^ 2 := by
      have hsq : 0 ≤ (-⟪g a, aStar - a⟫_ℝ - m * ‖aStar - a‖ ^ 2) ^ 2 := sq_nonneg _
      have hmul : 2 * m * ‖aStar - a‖ ^ 2 * (f a - f aStar) ≤
          2 * m * ‖aStar - a‖ ^ 2 * (-⟪g a, aStar - a⟫_ℝ - m / 2 * ‖aStar - a‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    exact le_of_mul_le_mul_right (by linarith) hr2pos

private lemma norm_step_le_div_mul_norm_sub {m M : ℝ} {f : V → ℝ} {aStar a da : V}
    {lamStar lam dlam : Y} (hm : 0 < m) (hconv : StrongConvexOn Set.univ m f)
    (hsmooth : TauCeti.HasLipschitzGrad M f g) (hH : ∀ x : V, HasFDerivAt g (H x) x)
    (hkkt : IsEqKKTPoint g L B aStar lamStar)
    (hstep : IsLinearizedKKTStep g H L B a lam da dlam) (hfeas : L a = B) :
    ‖da‖ ≤ (M / m) * ‖a - aStar‖ := by
  by_cases hda : da = 0
  · rw [hda, norm_zero]; exact mul_nonneg (div_nonneg hsmooth.nonneg hm.le) (norm_nonneg _)
  · have hgStar : ⟪g aStar, da⟫_ℝ = 0 := by
      rw [hkkt.stationarity da, hstep.map_eq_zero_of_feasible hfeas, inner_zero_right]
    have h1 : m * ‖da‖ ^ 2 ≤ M * ‖a - aStar‖ * ‖da‖ := by
      calc m * ‖da‖ ^ 2 ≤ ⟪H a da, da⟫_ℝ := hessian_coercive hconv hsmooth.hasFDerivAt hH a da
        _ = ⟪g aStar - g a, da⟫_ℝ := by
            rw [inner_sub_left, hgStar, zero_sub, hstep.inner_grad_eq_neg_hessian hfeas, neg_neg]
        _ ≤ ‖g aStar - g a‖ * ‖da‖ := real_inner_le_norm _ _
        _ ≤ (M * ‖aStar - a‖) * ‖da‖ := by gcongr; exact hsmooth.lipschitz aStar a
        _ = M * ‖a - aStar‖ * ‖da‖ := by rw [norm_sub_rev]
    rw [div_mul_eq_mul_div, le_div_iff₀' hm]
    exact le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using h1) (norm_pos_iff.2 hda)

private lemma unit_step_error_bounds {m M : ℝ} {f : V → ℝ} {aStar a da : V} {lamStar lam dlam : Y}
    {R : Y →L[ℝ] V} (hm : 0 < m) (hconv : StrongConvexOn Set.univ m f)
    (hsmooth : TauCeti.HasLipschitzGrad M f g) (hH : ∀ x : V, HasFDerivAt g (H x) x)
    (hLR : L.comp R = ContinuousLinearMap.id ℝ Y)
    (hkkt : IsEqKKTPoint g L B aStar lamStar)
    (hstep : IsLinearizedKKTStep g H L B a lam da dlam) :
    let E := ‖g a - g aStar - H aStar (a - aStar)‖ + ‖H a - H aStar‖ * ‖a - aStar‖
    ‖(a + da) - aStar‖ ≤ (1 / m) * E ∧
      ‖(lam + dlam) - lamStar‖ ≤ ‖R‖ * (1 + M / m) * E := by
  intro E
  have hident : g a - g aStar + H a da =
      H a ((a + da) - aStar) + (g a - g aStar - H aStar (a - aStar)) -
        (H a - H aStar) (a - aStar) := by
    have h2 : H a da = H a ((a + da) - aStar) - H a (a - aStar) := by
      conv_lhs => rw [show da = ((a + da) - aStar) - (a - aStar) by abel]
      exact map_sub (H a) _ _
    have h3 : (H a - H aStar) (a - aStar) = H a (a - aStar) - H aStar (a - aStar) := rfl
    rw [h2, h3]; abel
  have hdiff_eq : ∀ v : V,
      ⟪g a - g aStar + H a da, v⟫_ℝ = ⟪(lam + dlam) - lamStar, L v⟫_ℝ := fun v ↦ by
    have h1 := hstep.1 v; have h2 := hkkt.stationarity v
    simp only [inner_sub_left, inner_add_left]; linarith
  have hE0 : 0 ≤ E := add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hprimal : ‖(a + da) - aStar‖ ≤ (1 / m) * E := by
    set u := (a + da) - aStar
    by_cases hu0 : u = 0
    · rw [hu0, norm_zero]; exact mul_nonneg (div_nonneg zero_le_one hm.le) hE0
    · have horth : ⟪g a - g aStar + H a da, u⟫_ℝ = 0 := by
        have hLu : L u = 0 := by rw [map_sub, hstep.map_add_eq, hkkt.feasible, sub_self]
        rw [hdiff_eq u, hLu, inner_zero_right]
      have hHuu : ⟪H a u, u⟫_ℝ =
          ⟪(H a - H aStar) (a - aStar) - (g a - g aStar - H aStar (a - aStar)), u⟫_ℝ := by
        rw [hident, inner_sub_left, inner_add_left] at horth; rw [inner_sub_left]; linarith
      have hsq : m * ‖u‖ ^ 2 ≤ E * ‖u‖ := by
        calc m * ‖u‖ ^ 2 ≤ ⟪H a u, u⟫_ℝ := hessian_coercive hconv hsmooth.hasFDerivAt hH a u
          _ = ⟪(H a - H aStar) (a - aStar) - (g a - g aStar - H aStar (a - aStar)), u⟫_ℝ := hHuu
          _ ≤ ‖(H a - H aStar) (a - aStar) - (g a - g aStar - H aStar (a - aStar))‖ * ‖u‖ :=
              real_inner_le_norm _ _
          _ ≤ (‖(H a - H aStar) (a - aStar)‖ + ‖g a - g aStar - H aStar (a - aStar)‖) * ‖u‖ := by
              gcongr; exact norm_sub_le _ _
          _ ≤ (‖H a - H aStar‖ * ‖a - aStar‖ + ‖g a - g aStar - H aStar (a - aStar)‖) * ‖u‖ := by
              gcongr; exact (H a - H aStar).le_opNorm _
          _ = E * ‖u‖ := by dsimp [E]; ring
      rw [one_div_mul_eq_div, le_div_iff₀' hm]
      exact le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hsq) (norm_pos_iff.2 hu0)
  refine ⟨hprimal, (norm_le_opNorm_mul_of_inner_eq hLR hdiff_eq).trans ?_⟩
  have hvec : ‖g a - g aStar + H a da‖ ≤ (1 + M / m) * E := by
    calc ‖g a - g aStar + H a da‖
        = ‖H a ((a + da) - aStar) + (g a - g aStar - H aStar (a - aStar)) -
            (H a - H aStar) (a - aStar)‖ := by rw [hident]
      _ ≤ (‖H a ((a + da) - aStar)‖ + ‖g a - g aStar - H aStar (a - aStar)‖) +
            ‖H a - H aStar‖ * ‖a - aStar‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) ((H a - H aStar).le_opNorm _))
      _ ≤ ‖H a‖ * ‖(a + da) - aStar‖ + E := by
          have := (H a).le_opNorm ((a + da) - aStar); dsimp [E]; linarith
      _ ≤ M * ((1 / m) * E) + E := add_le_add
          (mul_le_mul (norm_hessian_le hsmooth hH a) hprimal (norm_nonneg _) hsmooth.nonneg) le_rfl
      _ = (1 + M / m) * E := by ring
  calc ‖R‖ * ‖g a - g aStar + H a da‖ ≤ ‖R‖ * ((1 + M / m) * E) := by gcongr
    _ = ‖R‖ * (1 + M / m) * E := by ring

end LinearizedKKT

section BrezziSolvability

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {m : ℝ} {f : V → ℝ} {g : V → V} {H : V → V →L[ℝ] V} {L : V →L[ℝ] Y}

/-- Unique solvability of the linearized KKT system via Brezzi's saddle-point theorem, assuming
`m`-coercivity of `H a` and surjectivity of `L`. -/
theorem existsUnique_isLinearizedKKTStep_of_coercive {a : V} (hm : 0 < m)
    (hcoerc : ∀ v : V, m * ‖v‖ ^ 2 ≤ ⟪H a v, v⟫_ℝ) (hL : Function.Surjective L) (B : Y) (lam : Y) :
    ∃! p : V × Y, IsLinearizedKKTStep g H L B a lam p.1 p.2 := by
  obtain ⟨R, hLR, -⟩ := exists_continuousLinearMap_rightInverse_of_surjective hL
  have hLR_apply : ∀ y : Y, L (R y) = y := fun y ↦ by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      DFunLike.congr_fun hLR y
  let aForm : V →L[ℝ] V →L[ℝ] ℝ := (innerSL ℝ).comp (H a)
  let bForm : V →L[ℝ] Y →L[ℝ] ℝ := -((innerSL ℝ).comp L)
  have ha : ∀ v ∈ bForm.ker, m * ‖v‖ ^ 2 ≤ aForm v v := fun v _ ↦ hcoerc v
  have hR1 : 0 < ‖R‖ + 1 := by linarith [norm_nonneg R]
  have hb : bForm.flip.SatisfiesInfSupWith (‖R‖ + 1)⁻¹ := by
    rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
    refine ⟨inv_pos.2 hR1, fun μ ↦ ?_⟩
    by_cases hμ : μ = 0
    · simp [hμ]
    · have h1 : ‖μ‖ ^ 2 ≤ ‖bForm.flip μ‖ * ((‖R‖ + 1) * ‖μ‖) := by
        have hval : bForm.flip μ (R μ) = -‖μ‖ ^ 2 := by
          change -⟪L (R μ), μ⟫_ℝ = -‖μ‖ ^ 2; rw [hLR_apply μ, real_inner_self_eq_norm_sq]
        calc ‖μ‖ ^ 2 = ‖bForm.flip μ (R μ)‖ := by
              rw [hval, norm_neg, Real.norm_of_nonneg (sq_nonneg _)]
          _ ≤ ‖bForm.flip μ‖ * ‖R μ‖ := (bForm.flip μ).le_opNorm (R μ)
          _ ≤ ‖bForm.flip μ‖ * (‖R‖ * ‖μ‖) := by gcongr; exact R.le_opNorm μ
          _ ≤ ‖bForm.flip μ‖ * ((‖R‖ + 1) * ‖μ‖) := by gcongr; linarith [norm_nonneg R]
      have h2 : ‖μ‖ ≤ ‖bForm.flip μ‖ * (‖R‖ + 1) :=
        le_of_mul_le_mul_right (by nlinarith [sq ‖μ‖]) (norm_pos_iff.2 hμ)
      rw [show (‖R‖ + 1)⁻¹ * ‖μ‖ = ‖μ‖ / (‖R‖ + 1) by simp [div_eq_inv_mul]]
      exact (div_le_iff₀ hR1).2 h2
  obtain ⟨p, hp, huniq⟩ := ContinuousLinearMap.existsUnique_saddlePoint hm ha hb
    (-(innerSL ℝ (g a)) + (innerSL ℝ lam).comp L) (innerSL ℝ (L a - B))
  have heqv : ∀ q : V × Y,
      ((∀ v : V, aForm q.1 v + bForm v q.2 = (-(innerSL ℝ (g a)) + (innerSL ℝ lam).comp L) v) ∧
        (∀ μ : Y, bForm q.1 μ = innerSL ℝ (L a - B) μ)) ↔
        IsLinearizedKKTStep g H L B a lam q.1 q.2 := fun q ↦ by
    rw [isLinearizedKKTStep_iff]
    refine and_congr (forall_congr' fun v ↦ ?_) (forall_congr' fun μ ↦ ?_)
    · change ⟪H a q.1, v⟫_ℝ + -⟪L v, q.2⟫_ℝ = -⟪g a, v⟫_ℝ + ⟪lam, L v⟫_ℝ ↔ _
      rw [real_inner_comm (L v) q.2]; constructor <;> intro h <;> linarith
    · change -⟪L q.1, μ⟫_ℝ = ⟪L a - B, μ⟫_ℝ ↔ _; constructor <;> intro h <;> linarith
  exact ⟨p, (heqv p).1 hp, fun q hq ↦ huniq q ((heqv q).2 hq)⟩

/-- Unique solvability of the linearized KKT system for an `m`-strongly convex function with
differentiable gradient `g` and surjective linear constraint `L`. -/
theorem existsUnique_isLinearizedKKTStep (hm : 0 < m) (hconv : StrongConvexOn Set.univ m f)
    (hf : ∀ x : V, HasFDerivAt f (innerSL ℝ (g x)) x) (hH : ∀ x : V, HasFDerivAt g (H x) x)
    (hL : Function.Surjective L) (B : Y) (a : V) (lam : Y) :
    ∃! p : V × Y, IsLinearizedKKTStep g H L B a lam p.1 p.2 :=
  existsUnique_isLinearizedKKTStep_of_coercive hm (hessian_coercive hconv hf hH a) hL B lam

/-- Specification of `linearizedKKTStep`. -/
theorem isLinearizedKKTStep_linearizedKKTStep (hm : 0 < m) (hconv : StrongConvexOn Set.univ m f)
    (hf : ∀ x : V, HasFDerivAt f (innerSL ℝ (g x)) x) (hH : ∀ x : V, HasFDerivAt g (H x) x)
    (hL : Function.Surjective L) (B : Y) (a : V) (lam : Y) :
    IsLinearizedKKTStep g H L B a lam
      (linearizedKKTStep g H L B a lam).1 (linearizedKKTStep g H L B a lam).2 := by
  have hex := (existsUnique_isLinearizedKKTStep hm hconv hf hH hL B a lam).exists
  classical
  rw [linearizedKKTStep_def]; simp only [hex, ↓reduceDIte]; exact hex.choose_spec

/-- Uniqueness characterization of `linearizedKKTStep`. -/
theorem eq_linearizedKKTStep_of_isLinearizedKKTStep (hm : 0 < m)
    (hconv : StrongConvexOn Set.univ m f) (hf : ∀ x : V, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hH : ∀ x : V, HasFDerivAt g (H x) x) (hL : Function.Surjective L)
    {B : Y} {a : V} {lam : Y} {da : V} {dlam : Y}
    (h : IsLinearizedKKTStep g H L B a lam da dlam) :
    (da, dlam) = linearizedKKTStep g H L B a lam :=
  (existsUnique_isLinearizedKKTStep hm hconv hf hH hL B a lam).unique h
    (isLinearizedKKTStep_linearizedKKTStep hm hconv hf hH hL B a lam)

end BrezziSolvability

/-! ### 3. Armijo backtracking line search -/

section ArmijoBacktracking

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {M m q η : ℝ} {f : V → ℝ} {g : V → V}

/-- Smallest backtracking exponent `j : ℕ` satisfying the Armijo inequality
`f (a + q ^ j • da) ≤ f a + η * q ^ j * ⟪g a, da⟫_ℝ` (returning `0` if none exists). -/
@[expose]
def armijoBacktrackingExp (f : V → ℝ) (g : V → V) (q η : ℝ) (a da : V) : ℕ := by
  classical
  exact if h : ∃ j : ℕ, f (a + q ^ j • da) ≤ f a + η * q ^ j * ⟪g a, da⟫_ℝ then Nat.find h else 0

/-- Definitional unfolding of `armijoBacktrackingExp`. -/
theorem armijoBacktrackingExp_def (f : V → ℝ) (g : V → V) (q η : ℝ) (a da : V) :
    armijoBacktrackingExp f g q η a da =
      (by classical
          exact if h : ∃ j : ℕ, f (a + q ^ j • da) ≤ f a + η * q ^ j * ⟪g a, da⟫_ℝ then
            Nat.find h else 0) := rfl

/-- Armijo backtracking step size `τ = q ^ (armijoBacktrackingExp f g q η a da)`. -/
@[expose]
def armijoBacktrackingStep (f : V → ℝ) (g : V → V) (q η : ℝ) (a da : V) : ℝ :=
  q ^ armijoBacktrackingExp f g q η a da

/-- Definitional unfolding of `armijoBacktrackingStep`. -/
theorem armijoBacktrackingStep_def (f : V → ℝ) (g : V → V) (q η : ℝ) (a da : V) :
    armijoBacktrackingStep f g q η a da = q ^ armijoBacktrackingExp f g q η a da := rfl

/-- Positivity of the Armijo backtracking step size whenever `0 < q`. -/
theorem armijoBacktrackingStep_pos (hq : 0 < q) (a da : V) :
    0 < armijoBacktrackingStep f g q η a da := pow_pos hq _

/-- Upper bound `armijoBacktrackingStep ≤ 1` whenever `0 ≤ q ≤ 1`. -/
theorem armijoBacktrackingStep_le_one (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (a da : V) :
    armijoBacktrackingStep f g q η a da ≤ 1 := pow_le_one₀ hq0 hq1

/-- If the full step `τ = 1` satisfies Armijo, then the backtracking exponent is `0`. -/
theorem armijoBacktrackingExp_eq_zero_of_step_one {a da : V}
    (h1 : f (a + da) ≤ f a + η * ⟪g a, da⟫_ℝ) : armijoBacktrackingExp f g q η a da = 0 := by
  have hex : ∃ j : ℕ, f (a + q ^ j • da) ≤ f a + η * q ^ j * ⟪g a, da⟫_ℝ := ⟨0, by simpa using h1⟩
  classical
  rw [armijoBacktrackingExp_def]; simp only [hex, ↓reduceDIte]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' hex (by simpa using h1))

/-- If the full step `τ = 1` satisfies Armijo, then the backtracking step size equals `1`. -/
theorem armijoBacktrackingStep_eq_one_of_step_one {a da : V}
    (h1 : f (a + da) ≤ f a + η * ⟪g a, da⟫_ℝ) : armijoBacktrackingStep f g q η a da = 1 := by
  rw [armijoBacktrackingStep_def, armijoBacktrackingExp_eq_zero_of_step_one h1, pow_zero]

/-- For a zero search direction `da = 0`, the Armijo backtracking exponent is `0`. -/
@[simp, grind =]
theorem armijoBacktrackingExp_zero_dir (f : V → ℝ) (g : V → V) (q η : ℝ) (a : V) :
    armijoBacktrackingExp f g q η a 0 = 0 := armijoBacktrackingExp_eq_zero_of_step_one (by simp)

/-- For a zero search direction `da = 0`, the Armijo backtracking step size is `1`. -/
@[simp, grind =]
theorem armijoBacktrackingStep_zero_dir (f : V → ℝ) (g : V → V) (q η : ℝ) (a : V) :
    armijoBacktrackingStep f g q η a 0 = 1 := by
  rw [armijoBacktrackingStep_def, armijoBacktrackingExp_zero_dir, pow_zero]

private lemma armijo_of_mul_le {τ : ℝ} {a da : V} (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hη1 : η < 1) (hdesc : ⟪g a, da⟫_ℝ ≤ -m * ‖da‖ ^ 2) (hτ : 0 ≤ τ)
    (hbound : M * τ ≤ 2 * (1 - η) * m) :
    f (a + τ • da) ≤ f a + η * τ * ⟪g a, da⟫_ℝ := by
  have hup := hsmooth.apply_le_add_inner_add_div_norm_sq a (a + τ • da)
  rw [add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_of_nonneg hτ, mul_pow] at hup
  have h1 := mul_le_mul_of_nonneg_left hdesc (mul_nonneg (sub_pos.2 hη1).le hτ)
  have h2 := mul_le_mul_of_nonneg_right hbound (mul_nonneg hτ (sq_nonneg ‖da‖))
  linarith

/-- Existence of a valid Armijo backtracking exponent under `M`-smoothness and strict descent. -/
theorem exists_armijoBacktracking_exp {a da : V} (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hm : 0 < m) (hq0 : 0 < q) (hq1 : q < 1) (hη1 : η < 1) (hdesc : ⟪g a, da⟫_ℝ ≤ -m * ‖da‖ ^ 2) :
    ∃ j : ℕ, f (a + q ^ j • da) ≤ f a + η * q ^ j * ⟪g a, da⟫_ℝ := by
  rcases hsmooth.nonneg.eq_or_lt with hM0 | hMpos
  · refine ⟨0, armijo_of_mul_le hsmooth hη1 hdesc zero_le_one ?_⟩
    rw [← hM0, zero_mul]; exact mul_nonneg (mul_nonneg (by norm_num) (sub_pos.2 hη1).le) hm.le
  · obtain ⟨j, hj⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).eventually
      (gt_mem_nhds (show 0 < 2 * (1 - η) * m / M by positivity))).exists
    exact ⟨j, armijo_of_mul_le hsmooth hη1 hdesc (pow_nonneg hq0.le j)
      ((le_div_iff₀' hMpos).1 hj.le)⟩

/-- The Armijo backtracking step satisfies the Armijo sufficient-decrease inequality. -/
theorem armijoBacktrackingStep_armijo_le {a da : V} (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hm : 0 < m) (hq0 : 0 < q) (hq1 : q < 1) (hη1 : η < 1) (hdesc : ⟪g a, da⟫_ℝ ≤ -m * ‖da‖ ^ 2) :
    f (a + armijoBacktrackingStep f g q η a da • da) ≤
      f a + η * armijoBacktrackingStep f g q η a da * ⟪g a, da⟫_ℝ := by
  have hex := exists_armijoBacktracking_exp hsmooth hm hq0 hq1 hη1 hdesc
  classical
  rw [armijoBacktrackingStep_def, armijoBacktrackingExp_def]; simp only [hex, ↓reduceDIte]
  exact Nat.find_spec hex

/-- Bridge to `Optimization.SatisfiesArmijo` along the ray `t ↦ f (a + t • da)`. -/
theorem armijoBacktrackingStep_satisfiesArmijo {a da : V} (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hm : 0 < m) (hq0 : 0 < q) (hq1 : q < 1) (hη1 : η < 1) (hdesc : ⟪g a, da⟫_ℝ ≤ -m * ‖da‖ ^ 2) :
    SatisfiesArmijo (fun t : ℝ ↦ f (a + t • da)) η (armijoBacktrackingStep f g q η a da) := by
  have hray : HasDerivAt (fun t : ℝ ↦ a + t • da) da 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const da).const_add a
  have hderiv : HasDerivAt (fun t : ℝ ↦ f (a + t • da)) ⟪g a, da⟫_ℝ 0 := by
    have hfa : HasFDerivAt f (innerSL ℝ (g a)) (a + (0 : ℝ) • da) := by
      simpa using hsmooth.hasFDerivAt a
    simpa only [Function.comp_def, innerSL_apply_apply] using hfa.comp_hasDerivAt 0 hray
  rw [satisfiesArmijo_iff_of_hasDerivAt hderiv]
  exact ⟨armijoBacktrackingStep_pos hq0 a da,
    by simpa using armijoBacktrackingStep_armijo_le hsmooth hm hq0 hq1 hη1 hdesc⟩

/-- Minimality of the Armijo backtracking exponent: every strictly smaller exponent fails Armijo. -/
theorem armijoBacktrackingExp_minimal {a da : V} (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hm : 0 < m) (hq0 : 0 < q) (hq1 : q < 1) (hη1 : η < 1) (hdesc : ⟪g a, da⟫_ℝ ≤ -m * ‖da‖ ^ 2)
    {j : ℕ} (hj : j < armijoBacktrackingExp f g q η a da) :
    f a + η * q ^ j * ⟪g a, da⟫_ℝ < f (a + q ^ j • da) := by
  have hex := exists_armijoBacktracking_exp hsmooth hm hq0 hq1 hη1 hdesc
  classical
  rw [armijoBacktrackingExp_def] at hj; simp only [hex, ↓reduceDIte] at hj
  exact lt_of_not_ge (Nat.find_min hex hj)

/-- Uniform positive lower bound on the Armijo backtracking step size:
`min 1 (q * 2 * (1 - η) * m / M) ≤ armijoBacktrackingStep f g q η a da`. -/
theorem min_le_armijoBacktrackingStep {a da : V} (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hm : 0 < m) (hq0 : 0 < q) (hq1 : q < 1) (hη1 : η < 1) (hdesc : ⟪g a, da⟫_ℝ ≤ -m * ‖da‖ ^ 2) :
    min 1 (q * 2 * (1 - η) * m / M) ≤ armijoBacktrackingStep f g q η a da := by
  cases hj : armijoBacktrackingExp f g q η a da with
  | zero => rw [armijoBacktrackingStep_def, hj, pow_zero]; exact min_le_left _ _
  | succ k =>
    have hfail := armijoBacktrackingExp_minimal hsmooth hm hq0 hq1 hη1 hdesc
      (by rw [hj]; exact Nat.lt_succ_self k)
    have hgt : 2 * (1 - η) * m < M * q ^ k := by
      by_contra hle; push Not at hle
      exact hfail.not_ge (armijo_of_mul_le hsmooth hη1 hdesc (pow_nonneg hq0.le k) hle)
    have hMpos : 0 < M := by
      rcases hsmooth.nonneg.eq_or_lt with hM0 | hMpos
      · rw [← hM0, zero_mul] at hgt; linarith [show 0 < 2 * (1 - η) * m by positivity]
      · exact hMpos
    have hmul : q * (2 * (1 - η) * m) < M * q ^ (k + 1) := by
      calc q * (2 * (1 - η) * m) < q * (M * q ^ k) := mul_lt_mul_of_pos_left hgt hq0
        _ = M * q ^ (k + 1) := by rw [pow_succ]; ring
    rw [armijoBacktrackingStep_def, hj]
    exact (min_le_right _ _).trans ((div_lt_iff₀ hMpos).2 (by linarith)).le

end ArmijoBacktracking

/-! ### 4. Lagrange–Newton iteration and global R-linear convergence -/

section IterationDefs

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- One step of the Armijo-backtracking Lagrange–Newton method on `V × Y`. -/
@[expose]
def lagrangeNewtonStep (f : V → ℝ) (g : V → V) (H : V → V →L[ℝ] V) (L : V →L[ℝ] Y) (B : Y)
    (q η : ℝ) (al : V × Y) : V × Y :=
  let d := linearizedKKTStep g H L B al.1 al.2
  let τ := armijoBacktrackingStep f g q η al.1 d.1
  (al.1 + τ • d.1, al.2 + τ • d.2)

/-- Definitional unfolding of `lagrangeNewtonStep`. -/
theorem lagrangeNewtonStep_def (f : V → ℝ) (g : V → V) (H : V → V →L[ℝ] V) (L : V →L[ℝ] Y) (B : Y)
    (q η : ℝ) (al : V × Y) :
    lagrangeNewtonStep f g H L B q η al =
      (al.1 + armijoBacktrackingStep f g q η al.1 (linearizedKKTStep g H L B al.1 al.2).1 •
          (linearizedKKTStep g H L B al.1 al.2).1,
        al.2 + armijoBacktrackingStep f g q η al.1 (linearizedKKTStep g H L B al.1 al.2).1 •
          (linearizedKKTStep g H L B al.1 al.2).2) := rfl

/-- The Lagrange–Newton iterate sequence `(a_k, lam_k)` starting from `(a₀, lam₀)`. -/
@[expose]
def lagrangeNewtonSeq (f : V → ℝ) (g : V → V) (H : V → V →L[ℝ] V) (L : V →L[ℝ] Y) (B : Y)
    (q η : ℝ) (a₀ : V) (lam₀ : Y) : ℕ → V × Y
  | 0 => (a₀, lam₀)
  | k + 1 => lagrangeNewtonStep f g H L B q η (lagrangeNewtonSeq f g H L B q η a₀ lam₀ k)

/-- Definitional unfolding of `lagrangeNewtonSeq` at `0`. -/
@[simp, grind =]
theorem lagrangeNewtonSeq_zero (f : V → ℝ) (g : V → V) (H : V → V →L[ℝ] V) (L : V →L[ℝ] Y) (B : Y)
    (q η : ℝ) (a₀ : V) (lam₀ : Y) :
    lagrangeNewtonSeq f g H L B q η a₀ lam₀ 0 = (a₀, lam₀) := rfl

/-- Recursive unfolding of `lagrangeNewtonSeq` at `k + 1`. -/
@[simp, grind =]
theorem lagrangeNewtonSeq_succ (f : V → ℝ) (g : V → V) (H : V → V →L[ℝ] V) (L : V →L[ℝ] Y) (B : Y)
    (q η : ℝ) (a₀ : V) (lam₀ : Y) (k : ℕ) :
    lagrangeNewtonSeq f g H L B q η a₀ lam₀ (k + 1) =
      lagrangeNewtonStep f g H L B q η (lagrangeNewtonSeq f g H L B q η a₀ lam₀ k) := rfl

private lemma rlinear_of_linear_recurrence {u : ℕ → ℝ} {α β D : ℝ}
    (hu : ∀ k, 0 ≤ u k) (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hD : 0 ≤ D)
    (hrec : ∀ k, u (k + 1) ≤ α * u k + D * β ^ k) :
    ∃ E ≥ 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ k, u k ≤ E * r ^ k := by
  let r : ℝ := (1 + max α β) / 2
  have hr0 : 0 < r := by have := le_trans hα0 (le_max_left α β); dsimp [r]; linarith
  have hr1 : r < 1 := by have := max_lt hα1 hβ1; dsimp [r]; linarith
  have hαr : α < r := by have := le_max_left α β; dsimp [r]; linarith
  have hβr : β ≤ r := by have := le_max_right α β; dsimp [r]; linarith
  let E : ℝ := max (u 0) (D / (r - α))
  refine ⟨E, le_trans (hu 0) (le_max_left _ _), r, ⟨hr0, hr1⟩, fun k ↦ ?_⟩
  induction k with
  | zero => simp [E]
  | succ k ih =>
    have hDle : D ≤ E * (r - α) := (div_le_iff₀ (sub_pos.2 hαr)).1 (le_max_right _ _)
    calc u (k + 1) ≤ α * u k + D * β ^ k := hrec k
      _ ≤ α * (E * r ^ k) + D * r ^ k :=
          add_le_add (mul_le_mul_of_nonneg_left ih hα0)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ0 hβr k) hD)
      _ = (α * E + D) * r ^ k := by ring
      _ ≤ (r * E) * r ^ k := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr0.le k)
      _ = E * r ^ (k + 1) := by rw [pow_succ]; ring

end IterationDefs

section CompleteConvergence

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {m M K_H δ : ℝ} {f : V → ℝ} {g : V → V} {H : V → V →L[ℝ] V} {L : V →L[ℝ] Y} {B : Y}
  {q η : ℝ} {a₀ aStar : V} {lam₀ lamStar : Y}

/-- Feasibility preservation along the Lagrange–Newton sequence: if `L a₀ = B`, then `L a_k = B`
for every `k : ℕ`. -/
theorem lagrangeNewtonSeq_feasible (hm : 0 < m) (hconv : StrongConvexOn Set.univ m f)
    (hf : ∀ x : V, HasFDerivAt f (innerSL ℝ (g x)) x) (hH : ∀ x : V, HasFDerivAt g (H x) x)
    (hL : Function.Surjective L) (hfeas₀ : L a₀ = B) (k : ℕ) :
    L (lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).1 = B := by
  induction k with
  | zero => exact hfeas₀
  | succ k ih =>
    rw [lagrangeNewtonSeq_succ, lagrangeNewtonStep_def]
    exact (isLinearizedKKTStep_linearizedKKTStep hm hconv hf hH hL B _ _).feasible_add_smul ih _

/-- Every primal Newton direction along a feasible Lagrange–Newton sequence lies in `ker L`. -/
theorem lagrangeNewtonSeq_step_ker (hm : 0 < m) (hconv : StrongConvexOn Set.univ m f)
    (hf : ∀ x : V, HasFDerivAt f (innerSL ℝ (g x)) x) (hH : ∀ x : V, HasFDerivAt g (H x) x)
    (hL : Function.Surjective L) (hfeas₀ : L a₀ = B) (k : ℕ) :
    L (linearizedKKTStep g H L B (lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).1
      (lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).2).1 = 0 :=
  (isLinearizedKKTStep_linearizedKKTStep hm hconv hf hH hL B _ _).map_eq_zero_of_feasible
    (lagrangeNewtonSeq_feasible (q := q) (η := η) (lam₀ := lam₀) hm hconv hf hH hL hfeas₀ k)

/-- Uniform positive lower bound on the Armijo step size at every iteration `k`. -/
theorem lagrangeNewtonSeq_step_size_ge (hm : 0 < m) (hconv : StrongConvexOn Set.univ m f)
    (hsmooth : TauCeti.HasLipschitzGrad M f g) (hH : ∀ x : V, HasFDerivAt g (H x) x)
    (hL : Function.Surjective L) (hq0 : 0 < q) (hq1 : q < 1) (hη1 : η < 1)
    (hfeas₀ : L a₀ = B) (k : ℕ) :
    min 1 (q * 2 * (1 - η) * m / M) ≤
      armijoBacktrackingStep f g q η (lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).1
        (linearizedKKTStep g H L B (lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).1
          (lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).2).1 :=
  min_le_armijoBacktrackingStep hsmooth hm hq0 hq1 hη1
    ((isLinearizedKKTStep_linearizedKKTStep hm hconv hsmooth.hasFDerivAt hH hL B _
      _).inner_grad_le_neg_mul_norm_sq
      (lagrangeNewtonSeq_feasible (q := q) (η := η) (lam₀ := lam₀)
        hm hconv hsmooth.hasFDerivAt hH hL hfeas₀ k)
      (hessian_coercive hconv hsmooth.hasFDerivAt hH _ _))

section GlobalAndLocal

variable (hm : 0 < m) (hconv : StrongConvexOn Set.univ m f)
  (hsmooth : TauCeti.HasLipschitzGrad M f g) (hH : ∀ x : V, HasFDerivAt g (H x) x)
  (hL : Function.Surjective L)
  (hkkt : IsEqKKTPoint g L B aStar lamStar)

include hm hconv hsmooth hH hL hkkt

private lemma lagrangeNewtonSeq_gap_nonneg (hfeas₀ : L a₀ = B) (k : ℕ) :
    0 ≤ f (lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).1 - f aStar := by
  have := constrained_quadratic_growth hconv (hsmooth.hasFDerivAt aStar) hkkt
    (lagrangeNewtonSeq_feasible (q := q) (η := η) (lam₀ := lam₀)
      hm hconv hsmooth.hasFDerivAt hH hL hfeas₀ k)
  linarith [mul_nonneg (div_nonneg hm.le (by norm_num : (0 : ℝ) ≤ 2))
    (sq_nonneg ‖(lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).1 - aStar‖)]

/-- **Global geometric objective contraction**: for every `k : ℕ`,
`f a_k - f aStar ≤ (1 - 2 * η * min 1 (q * 2 * (1 - η) * m / M) * m / M) ^ k * (f a₀ - f aStar)`. -/
theorem lagrangeNewtonSeq_objective_contraction
    (hq0 : 0 < q) (hq1 : q < 1) (hη0 : 0 < η) (hη1 : η < 1) (hfeas₀ : L a₀ = B) (k : ℕ) :
    f (lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).1 - f aStar ≤
      (1 - 2 * η * min 1 (q * 2 * (1 - η) * m / M) * m / M) ^ k * (f a₀ - f aStar) := by
  by_cases hnt : Nontrivial V
  · have hMpos : 0 < M := lt_of_lt_of_le hm (hconv.le_of_hasLipschitzGrad hsmooth)
    let τmin : ℝ := min 1 (q * 2 * (1 - η) * m / M)
    let ρ : ℝ := 1 - 2 * η * τmin * m / M
    have hstep_dec (n : ℕ) :
        f (lagrangeNewtonSeq f g H L B q η a₀ lam₀ (n + 1)).1 - f aStar ≤
          ρ * (f (lagrangeNewtonSeq f g H L B q η a₀ lam₀ n).1 - f aStar) ∧
        f (lagrangeNewtonSeq f g H L B q η a₀ lam₀ (n + 1)).1 ≤
          f (lagrangeNewtonSeq f g H L B q η a₀ lam₀ n).1 := by
      set al := lagrangeNewtonSeq f g H L B q η a₀ lam₀ n
      set d := linearizedKKTStep g H L B al.1 al.2
      set τ := armijoBacktrackingStep f g q η al.1 d.1
      have hfeas := lagrangeNewtonSeq_feasible (q := q) (η := η) (lam₀ := lam₀)
        hm hconv hsmooth.hasFDerivAt hH hL hfeas₀ n
      have hstep := isLinearizedKKTStep_linearizedKKTStep hm hconv hsmooth.hasFDerivAt hH hL B
        al.1 al.2
      have hcoerc := hessian_coercive hconv hsmooth.hasFDerivAt hH al.1 d.1
      have hdesc := hstep.inner_grad_le_neg_mul_norm_sq hfeas hcoerc
      have harm := armijoBacktrackingStep_armijo_le hsmooth hm hq0 hq1 hη1 hdesc
      have hτmin : τmin ≤ τ := min_le_armijoBacktrackingStep hsmooth hm hq0 hq1 hη1 hdesc
      have hpl := two_mul_gap_le_mul_hessian_step hm hconv hsmooth hH hstep hfeas hkkt.feasible
      have hHnonneg : 0 ≤ ⟪H al.1 d.1, d.1⟫_ℝ :=
        le_trans (mul_nonneg hm.le (sq_nonneg _)) hcoerc
      rw [hstep.inner_grad_eq_neg_hessian hfeas] at harm
      have h1 : f (al.1 + τ • d.1) - f al.1 ≤ -(η * τmin * ⟪H al.1 d.1, d.1⟫_ℝ) := by
        have : η * τmin * ⟪H al.1 d.1, d.1⟫_ℝ ≤ η * τ * ⟪H al.1 d.1, d.1⟫_ℝ := by gcongr
        linarith
      have h2 : 2 * m / M * (f al.1 - f aStar) ≤ ⟪H al.1 d.1, d.1⟫_ℝ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hMpos]; linarith
      have hτmin0 : 0 ≤ τmin := le_min zero_le_one (by positivity)
      have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hη0.le hτmin0)
      have hring : ρ * (f al.1 - f aStar) =
          (f al.1 - f aStar) - η * τmin * (2 * m / M * (f al.1 - f aStar)) := by dsimp [ρ]; ring
      have hdec0 : 0 ≤ η * τmin * ⟪H al.1 d.1, d.1⟫_ℝ :=
        mul_nonneg (mul_nonneg hη0.le hτmin0) hHnonneg
      exact ⟨by change f (al.1 + τ • d.1) - f aStar ≤ _; linarith,
        by change f (al.1 + τ • d.1) ≤ _; linarith⟩
    have hgap0 := fun n ↦ lagrangeNewtonSeq_gap_nonneg (q := q) (η := η) (lam₀ := lam₀)
      hm hconv hsmooth hH hL hkkt hfeas₀ n
    rcases (hgap0 0).eq_or_lt with h0 | hpos
    · have hle0 : f (lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).1 ≤ f a₀ := by
        induction k with | zero => exact le_rfl | succ k ih => exact (hstep_dec k).2.trans ih
      rw [lagrangeNewtonSeq_zero] at h0; rw [← h0, mul_zero]; linarith
    · have hρ0 : 0 ≤ ρ := nonneg_of_mul_nonneg_left ((hgap0 1).trans (hstep_dec 0).1) hpos
      induction k with
      | zero => simp
      | succ k ih =>
        calc f (lagrangeNewtonSeq f g H L B q η a₀ lam₀ (k + 1)).1 - f aStar
            ≤ ρ * (f (lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).1 - f aStar) := (hstep_dec k).1
          _ ≤ ρ * (ρ ^ k * (f a₀ - f aStar)) := mul_le_mul_of_nonneg_left ih hρ0
          _ = ρ ^ (k + 1) * (f a₀ - f aStar) := by rw [pow_succ']; ring
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [Subsingleton.elim (lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).1 aStar,
      Subsingleton.elim a₀ aStar, sub_self, mul_zero]

/-- **Global R-linear primal convergence**: explicit square-root geometric decay of
`‖a_k - aStar‖`. -/
theorem lagrangeNewtonSeq_primal_rlinear
    (hq0 : 0 < q) (hq1 : q < 1) (hη0 : 0 < η) (hη1 : η < 1) (hfeas₀ : L a₀ = B) (k : ℕ) :
    ‖(lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).1 - aStar‖ ≤
      Real.sqrt (2 * (f a₀ - f aStar) / m) *
        (Real.sqrt (1 - 2 * η * min 1 (q * 2 * (1 - η) * m / M) * m / M)) ^ k := by
  let ρ : ℝ := 1 - 2 * η * min 1 (q * 2 * (1 - η) * m / M) * m / M
  have hgrow := constrained_quadratic_growth hconv (hsmooth.hasFDerivAt aStar) hkkt
    (lagrangeNewtonSeq_feasible (q := q) (η := η) (lam₀ := lam₀)
      hm hconv hsmooth.hasFDerivAt hH hL hfeas₀ k)
  have hgap := lagrangeNewtonSeq_objective_contraction (lam₀ := lam₀)
    hm hconv hsmooth hH hL hkkt hq0 hq1 hη0 hη1 hfeas₀ k
  have hgap0 : 0 ≤ f a₀ - f aStar := lagrangeNewtonSeq_gap_nonneg (q := q) (η := η) (lam₀ := lam₀)
    hm hconv hsmooth hH hL hkkt hfeas₀ 0
  rcases hgap0.eq_or_lt with h0 | hpos
  · have hsq0 : ‖(lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).1 - aStar‖ ^ 2 ≤ 0 := by
      rw [← h0, mul_zero] at hgap; nlinarith
    rw [sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _)), ← h0]; simp
  · have hρ0 : 0 ≤ ρ := by
      have h1 := lagrangeNewtonSeq_objective_contraction (lam₀ := lam₀)
        hm hconv hsmooth hH hL hkkt hq0 hq1 hη0 hη1 hfeas₀ 1
      have hnonneg1 := lagrangeNewtonSeq_gap_nonneg (q := q) (η := η) (lam₀ := lam₀)
        hm hconv hsmooth hH hL hkkt hfeas₀ 1
      rw [pow_one] at h1; exact nonneg_of_mul_nonneg_left (hnonneg1.trans h1) hpos
    have hsq : ‖(lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).1 - aStar‖ ^ 2 ≤
        (Real.sqrt (2 * (f a₀ - f aStar) / m) * (Real.sqrt ρ) ^ k) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (by positivity),
        Real.sq_sqrt hρ0, div_mul_eq_mul_div, le_div_iff₀ hm]
      linarith [hgrow.trans hgap]
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) k))

/-- **Global primal convergence**: `(lagrangeNewtonSeq ... k).1 → aStar`. -/
theorem lagrangeNewtonSeq_tendsto_primal
    (hq0 : 0 < q) (hq1 : q < 1) (hη0 : 0 < η) (hη1 : η < 1) (hfeas₀ : L a₀ = B) :
    Tendsto (fun k ↦ (lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).1) atTop (𝓝 aStar) := by
  by_cases hnt : Nontrivial V
  · have hMpos : 0 < M := lt_of_lt_of_le hm (hconv.le_of_hasLipschitzGrad hsmooth)
    let τmin : ℝ := min 1 (q * 2 * (1 - η) * m / M)
    have hτmin_pos : 0 < τmin := lt_min zero_lt_one (by positivity)
    have hsqrt_lt1 : Real.sqrt (1 - 2 * η * τmin * m / M) < 1 :=
      (Real.sqrt_lt' zero_lt_one).2 (by linarith [show 0 < 2 * η * τmin * m / M by positivity])
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (lagrangeNewtonSeq_primal_rlinear hm hconv hsmooth hH hL hkkt hq0 hq1 hη0 hη1 hfeas₀) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _) hsqrt_lt1).const_mul
      (Real.sqrt (2 * (f a₀ - f aStar) / m))
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hconst : (fun k ↦ (lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).1) = fun _ ↦ aStar :=
      funext fun _ ↦ Subsingleton.elim _ _
    rw [hconst]; exact tendsto_const_nhds

/-- **Global R-linear dual convergence**: there exist `C ≥ 0` and `r ∈ (0, 1)` such that
`‖(lagrangeNewtonSeq ... k).2 - lamStar‖ ≤ C * r ^ k` for all `k`. -/
theorem lagrangeNewtonSeq_dual_rlinear
    (hq0 : 0 < q) (hq1 : q < 1) (hη0 : 0 < η) (hη1 : η < 1) (hfeas₀ : L a₀ = B) :
    ∃ C ≥ 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ,
      ‖(lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).2 - lamStar‖ ≤ C * r ^ k := by
  by_cases hnt : Nontrivial V
  · obtain ⟨R, hLR, -⟩ := exists_continuousLinearMap_rightInverse_of_surjective hL
    have hMpos : 0 < M := lt_of_lt_of_le hm (hconv.le_of_hasLipschitzGrad hsmooth)
    let τmin : ℝ := min 1 (q * 2 * (1 - η) * m / M)
    let ρ : ℝ := 1 - 2 * η * τmin * m / M
    have hτmin_pos : 0 < τmin := lt_min zero_lt_one (by positivity)
    have hsqrt_lt1 : Real.sqrt ρ < 1 :=
      (Real.sqrt_lt' zero_lt_one).2
        (by dsimp [ρ]; linarith [show 0 < 2 * η * τmin * m / M by positivity])
    let C_lam : ℝ := ‖R‖ * M * (1 + M / m)
    have hClam0 : 0 ≤ C_lam := by positivity
    let D : ℝ := C_lam * Real.sqrt (2 * (f a₀ - f aStar) / m)
    refine rlinear_of_linear_recurrence (u := fun k ↦
        ‖(lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).2 - lamStar‖)
      (α := 1 - τmin) (β := Real.sqrt ρ) (D := D)
      (fun _ ↦ norm_nonneg _) (by linarith [min_le_left (1 : ℝ) (q * 2 * (1 - η) * m / M)])
      (by linarith) (Real.sqrt_nonneg _) hsqrt_lt1 (mul_nonneg hClam0 (Real.sqrt_nonneg _))
      fun k ↦ ?_
    set al := lagrangeNewtonSeq f g H L B q η a₀ lam₀ k
    set d := linearizedKKTStep g H L B al.1 al.2
    set τ := armijoBacktrackingStep f g q η al.1 d.1
    have hfeas := lagrangeNewtonSeq_feasible (q := q) (η := η) (lam₀ := lam₀)
      hm hconv hsmooth.hasFDerivAt hH hL hfeas₀ k
    have hstep := isLinearizedKKTStep_linearizedKKTStep hm hconv hsmooth.hasFDerivAt hH hL B
      al.1 al.2
    have hτ_le1 : τ ≤ 1 := armijoBacktrackingStep_le_one hq0.le hq1.le _ _
    have hτ_ge : τmin ≤ τ := lagrangeNewtonSeq_step_size_ge hm hconv hsmooth hH hL hq0 hq1 hη1
      hfeas₀ k
    have hτ_pos : 0 < τ := armijoBacktrackingStep_pos hq0 _ _
    have hplus_bound : ‖(al.2 + d.2) - lamStar‖ ≤ C_lam * ‖al.1 - aStar‖ := by
      have he_eq : ∀ v : V,
          ⟪(g al.1 - g aStar) + H al.1 d.1, v⟫_ℝ = ⟪(al.2 + d.2) - lamStar, L v⟫_ℝ := fun v ↦ by
        have h1 := hstep.1 v; have h2 := hkkt.stationarity v
        simp only [inner_sub_left, inner_add_left]; linarith
      have hd_le := norm_step_le_div_mul_norm_sub hm hconv hsmooth hH hkkt hstep hfeas
      have hvec : ‖(g al.1 - g aStar) + H al.1 d.1‖ ≤ M * (1 + M / m) * ‖al.1 - aStar‖ := by
        calc ‖(g al.1 - g aStar) + H al.1 d.1‖
            ≤ ‖g al.1 - g aStar‖ + ‖H al.1 d.1‖ := norm_add_le _ _
          _ ≤ M * ‖al.1 - aStar‖ + ‖H al.1‖ * ‖d.1‖ :=
              add_le_add (hsmooth.lipschitz _ _) ((H al.1).le_opNorm _)
          _ ≤ M * ‖al.1 - aStar‖ + M * ((M / m) * ‖al.1 - aStar‖) :=
              add_le_add le_rfl (mul_le_mul (norm_hessian_le hsmooth hH al.1) hd_le (norm_nonneg _)
                hsmooth.nonneg)
          _ = M * (1 + M / m) * ‖al.1 - aStar‖ := by ring
      calc ‖(al.2 + d.2) - lamStar‖ ≤ ‖R‖ * ‖(g al.1 - g aStar) + H al.1 d.1‖ :=
            norm_le_opNorm_mul_of_inner_eq hLR he_eq
        _ ≤ ‖R‖ * (M * (1 + M / m) * ‖al.1 - aStar‖) := by gcongr
        _ = C_lam * ‖al.1 - aStar‖ := by dsimp [C_lam]; ring
    have hprimal := lagrangeNewtonSeq_primal_rlinear (lam₀ := lam₀)
      hm hconv hsmooth hH hL hkkt hq0 hq1 hη0 hη1 hfeas₀ k
    change ‖(al.2 + τ • d.2) - lamStar‖ ≤ (1 - τmin) * ‖al.2 - lamStar‖ + D * (Real.sqrt ρ) ^ k
    calc ‖(al.2 + τ • d.2) - lamStar‖
        = ‖(1 - τ) • (al.2 - lamStar) + τ • ((al.2 + d.2) - lamStar)‖ := by congr 1; module
      _ ≤ (1 - τ) * ‖al.2 - lamStar‖ + τ * ‖(al.2 + d.2) - lamStar‖ := by
            simpa [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hτ_le1),
              Real.norm_of_nonneg hτ_pos.le] using
              norm_add_le ((1 - τ) • (al.2 - lamStar)) (τ • ((al.2 + d.2) - lamStar))
      _ ≤ (1 - τmin) * ‖al.2 - lamStar‖ + 1 * (C_lam * ‖al.1 - aStar‖) :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
            ((mul_le_mul_of_nonneg_left hplus_bound hτ_pos.le).trans
              (mul_le_mul_of_nonneg_right hτ_le1 (mul_nonneg hClam0 (norm_nonneg _))))
      _ ≤ (1 - τmin) * ‖al.2 - lamStar‖ +
            C_lam * (Real.sqrt (2 * (f a₀ - f aStar) / m) * (Real.sqrt ρ) ^ k) := by
          rw [one_mul]; gcongr
      _ = (1 - τmin) * ‖al.2 - lamStar‖ + D * (Real.sqrt ρ) ^ k := by dsimp [D]; ring
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have : Subsingleton Y := ⟨fun y₁ y₂ ↦ by
      obtain ⟨v₁, rfl⟩ := hL y₁; obtain ⟨v₂, rfl⟩ := hL y₂; rw [Subsingleton.elim v₁ v₂]⟩
    exact ⟨0, le_rfl, 1 / 2, ⟨by norm_num, by norm_num⟩, fun k ↦ by
      rw [Subsingleton.elim (lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).2 lamStar]; simp⟩

/-- **Global dual convergence**: `(lagrangeNewtonSeq ... k).2 → lamStar`. -/
theorem lagrangeNewtonSeq_tendsto_dual
    (hq0 : 0 < q) (hq1 : q < 1) (hη0 : 0 < η) (hη1 : η < 1) (hfeas₀ : L a₀ = B) :
    Tendsto (fun k ↦ (lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).2) atTop (𝓝 lamStar) := by
  obtain ⟨C, _, r, ⟨hr0, hr1⟩, hbound⟩ :=
    lagrangeNewtonSeq_dual_rlinear (lam₀ := lam₀) hm hconv hsmooth hH hL hkkt hq0 hq1 hη0 hη1 hfeas₀
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul C)

/-- **Global primal–dual convergence**: `lagrangeNewtonSeq ... k → (aStar, lamStar)`. -/
theorem lagrangeNewtonSeq_tendsto
    (hq0 : 0 < q) (hq1 : q < 1) (hη0 : 0 < η) (hη1 : η < 1) (hfeas₀ : L a₀ = B) :
    Tendsto (lagrangeNewtonSeq f g H L B q η a₀ lam₀) atTop (𝓝 (aStar, lamStar)) :=
  (lagrangeNewtonSeq_tendsto_primal hm hconv hsmooth hH hL hkkt hq0 hq1 hη0 hη1 hfeas₀).prodMk_nhds
    (lagrangeNewtonSeq_tendsto_dual hm hconv hsmooth hH hL hkkt hq0 hq1 hη0 hη1 hfeas₀)

/-! ### 5. Eventual unit step, local superlinear, and local quadratic convergence -/

/-- **Eventual unit step acceptance**: when `0 < η < 1 / 2` and `H` is continuous at `aStar`, the
Armijo backtracking step size equals `1` for all sufficiently large `k`. -/
theorem lagrangeNewtonSeq_eventually_unit_step
    (hq0 : 0 < q) (hq1 : q < 1) (hη0 : 0 < η) (hηhalf : η < 1 / 2)
    (hfeas₀ : L a₀ = B) (hHcont : ContinuousAt H aStar) :
    ∀ᶠ k in atTop,
      armijoBacktrackingStep f g q η (lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).1
        (linearizedKKTStep g H L B (lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).1
          (lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).2).1 = 1 := by
  let ε : ℝ := (1 - 2 * η) * m
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.1 hHcont (ε / 2)
    (half_pos (mul_pos (by linarith) hm))
  have htend_a := lagrangeNewtonSeq_tendsto_primal (lam₀ := lam₀)
    hm hconv hsmooth hH hL hkkt hq0 hq1 hη0 (by linarith) hfeas₀
  have htend_da : Tendsto (fun k ↦ (linearizedKKTStep g H L B
      (lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).1
      (lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).2).1) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦
      norm_step_le_div_mul_norm_sub hm hconv hsmooth hH hkkt
        (isLinearizedKKTStep_linearizedKKTStep hm hconv hsmooth.hasFDerivAt hH hL B _ _)
        (lagrangeNewtonSeq_feasible (q := q) (η := η) (lam₀ := lam₀)
          hm hconv hsmooth.hasFDerivAt hH hL hfeas₀ k))
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 htend_a).const_mul (M / m))
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.1 htend_a).eventually
      (gt_mem_nhds (half_pos hδpos)),
    (tendsto_zero_iff_norm_tendsto_zero.1 htend_da).eventually
      (gt_mem_nhds (half_pos hδpos))] with k ha hda
  set al := lagrangeNewtonSeq f g H L B q η a₀ lam₀ k
  set d := linearizedKKTStep g H L B al.1 al.2
  have hfeas := lagrangeNewtonSeq_feasible (q := q) (η := η) (lam₀ := lam₀)
    hm hconv hsmooth.hasFDerivAt hH hL hfeas₀ k
  have hstep := isLinearizedKKTStep_linearizedKKTStep hm hconv hsmooth.hasFDerivAt hH hL B al.1 al.2
  have hHvar : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖H (al.1 + s • d.1) - H al.1‖ ≤ ε := fun s hs ↦ by
    have hdist1 : dist (al.1 + s • d.1) aStar < δ := by
      rw [dist_eq_norm, show al.1 + s • d.1 - aStar = (al.1 - aStar) + s • d.1 by abel]
      calc ‖(al.1 - aStar) + s • d.1‖ ≤ ‖al.1 - aStar‖ + ‖s • d.1‖ := norm_add_le _ _
        _ = ‖al.1 - aStar‖ + s * ‖d.1‖ := by rw [norm_smul, Real.norm_of_nonneg hs.1]
        _ ≤ ‖al.1 - aStar‖ + 1 * ‖d.1‖ := by gcongr; exact hs.2
        _ < δ := by linarith
    have hdist2 : dist al.1 aStar < δ := by rw [dist_eq_norm]; linarith
    calc ‖H (al.1 + s • d.1) - H al.1‖
        = ‖(H (al.1 + s • d.1) - H aStar) - (H al.1 - H aStar)‖ := by abel_nf
      _ ≤ dist (H (al.1 + s • d.1)) (H aStar) + dist (H al.1) (H aStar) := by
          simpa only [dist_eq_norm] using norm_sub_le _ _
      _ ≤ ε := by linarith [hδ hdist1, hδ hdist2]
  have hrem := second_order_remainder_le hsmooth hH hHvar
  have hgrad_eq : ⟪g al.1, d.1⟫_ℝ = -⟪H al.1 d.1, d.1⟫_ℝ :=
    hstep.inner_grad_eq_neg_hessian hfeas
  have h1 : ε / 2 * ‖d.1‖ ^ 2 ≤ (1 / 2 - η) * ⟪H al.1 d.1, d.1⟫_ℝ := by
    rw [show ε / 2 = (1 / 2 - η) * m by dsimp [ε]; ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hessian_coercive hconv hsmooth.hasFDerivAt hH al.1 d.1)
      (by linarith)
  refine armijoBacktrackingStep_eq_one_of_step_one ?_
  rw [hgrad_eq] at hrem ⊢
  have hneg : η * -⟪H al.1 d.1, d.1⟫_ℝ = -(η * ⟪H al.1 d.1, d.1⟫_ℝ) := by ring
  have hdist : (1 / 2 - η) * ⟪H al.1 d.1, d.1⟫_ℝ =
      1 / 2 * ⟪H al.1 d.1, d.1⟫_ℝ - η * ⟪H al.1 d.1, d.1⟫_ℝ := by ring
  linarith

private lemma lagrangeNewtonSeq_eventually_error_bounds {R : Y →L[ℝ] V}
    (hLR : L.comp R = ContinuousLinearMap.id ℝ Y) (hq0 : 0 < q) (hq1 : q < 1) (hη0 : 0 < η)
    (hηhalf : η < 1 / 2) (hfeas₀ : L a₀ = B) (hHcont : ContinuousAt H aStar) :
    ∀ᶠ k in atTop,
      let a := (lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).1
      let E := ‖g a - g aStar - H aStar (a - aStar)‖ + ‖H a - H aStar‖ * ‖a - aStar‖
      ‖(lagrangeNewtonSeq f g H L B q η a₀ lam₀ (k + 1)).1 - aStar‖ ≤ (1 / m) * E ∧
        ‖lagrangeNewtonSeq f g H L B q η a₀ lam₀ (k + 1) - (aStar, lamStar)‖ ≤
          max (1 / m) (‖R‖ * (1 + M / m)) * E := by
  filter_upwards [lagrangeNewtonSeq_eventually_unit_step (lam₀ := lam₀)
    hm hconv hsmooth hH hL hkkt hq0 hq1 hη0 hηhalf hfeas₀ hHcont] with k hunit
  set al := lagrangeNewtonSeq f g H L B q η a₀ lam₀ k
  set d := linearizedKKTStep g H L B al.1 al.2
  have hnext : lagrangeNewtonSeq f g H L B q η a₀ lam₀ (k + 1) = (al.1 + d.1, al.2 + d.2) := by
    rw [lagrangeNewtonSeq_succ, lagrangeNewtonStep_def]
    simp only [al, d]; rw [hunit, one_smul, one_smul]
  have hb := unit_step_error_bounds hm hconv hsmooth hH hLR hkkt
    (isLinearizedKKTStep_linearizedKKTStep hm hconv hsmooth.hasFDerivAt hH hL B al.1 al.2)
  have hE0 : 0 ≤ ‖g al.1 - g aStar - H aStar (al.1 - aStar)‖ +
      ‖H al.1 - H aStar‖ * ‖al.1 - aStar‖ := by positivity
  rw [hnext]
  exact ⟨hb.1, by
    rw [Prod.norm_def]
    exact max_le (hb.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hE0))
      (hb.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hE0))⟩

private lemma lagrangeNewtonSeq_error_small (hq0 : 0 < q) (hq1 : q < 1) (hη0 : 0 < η)
    (hηhalf : η < 1 / 2) (hfeas₀ : L a₀ = B) (hHcont : ContinuousAt H aStar) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      let a := (lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).1
      ‖g a - g aStar - H aStar (a - aStar)‖ + ‖H a - H aStar‖ * ‖a - aStar‖ ≤ ε * ‖a - aStar‖ := by
  have htend_a := lagrangeNewtonSeq_tendsto_primal (lam₀ := lam₀)
    hm hconv hsmooth hH hL hkkt hq0 hq1 hη0 (by linarith) hfeas₀
  filter_upwards [(Asymptotics.isLittleO_iff.1 ((hH aStar).isLittleO.comp_tendsto htend_a))
      (half_pos hε),
    (tendsto_iff_norm_sub_tendsto_zero.1 (hHcont.tendsto.comp htend_a)).eventually
      (gt_mem_nhds (half_pos hε))] with k h1 h2
  calc _ ≤ ε / 2 * ‖(lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).1 - aStar‖ +
        ε / 2 * ‖(lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).1 - aStar‖ :=
      add_le_add h1 (mul_le_mul_of_nonneg_right h2.le (norm_nonneg _))
    _ = ε * ‖(lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).1 - aStar‖ := by ring

/-- **Local primal superlinear convergence**: when `0 < η < 1 / 2` and `H` is continuous at
`aStar`, `(a_{k+1} - aStar) =o[atTop] (a_k - aStar)`. -/
theorem lagrangeNewtonSeq_superlinear_primal (hq0 : 0 < q) (hq1 : q < 1) (hη0 : 0 < η)
    (hηhalf : η < 1 / 2) (hfeas₀ : L a₀ = B) (hHcont : ContinuousAt H aStar) :
    (fun k ↦ (lagrangeNewtonSeq f g H L B q η a₀ lam₀ (k + 1)).1 - aStar) =o[atTop]
      (fun k ↦ (lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).1 - aStar) := by
  obtain ⟨R, hLR, -⟩ := exists_continuousLinearMap_rightInverse_of_surjective hL
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [lagrangeNewtonSeq_eventually_error_bounds (lam₀ := lam₀)
      hm hconv hsmooth hH hL hkkt hLR hq0 hq1 hη0 hηhalf hfeas₀ hHcont,
    lagrangeNewtonSeq_error_small (lam₀ := lam₀) hm hconv hsmooth hH hL hkkt
      hq0 hq1 hη0 hηhalf hfeas₀ hHcont (mul_pos hc hm)] with k hk hE
  calc ‖(lagrangeNewtonSeq f g H L B q η a₀ lam₀ (k + 1)).1 - aStar‖
      ≤ (1 / m) * (c * m * ‖(lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).1 - aStar‖) :=
        hk.1.trans (mul_le_mul_of_nonneg_left hE (by positivity))
    _ = c * ‖(lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).1 - aStar‖ := by field_simp [hm.ne']

/-- **Local primal–dual superlinear convergence**: when `0 < η < 1 / 2` and `H` is continuous at
`aStar`, `(seq (k + 1) - (aStar, lamStar)) =o[atTop] (seq k - (aStar, lamStar))`. -/
theorem lagrangeNewtonSeq_superlinear (hq0 : 0 < q) (hq1 : q < 1) (hη0 : 0 < η)
    (hηhalf : η < 1 / 2) (hfeas₀ : L a₀ = B) (hHcont : ContinuousAt H aStar) :
    (fun k ↦ lagrangeNewtonSeq f g H L B q η a₀ lam₀ (k + 1) - (aStar, lamStar)) =o[atTop]
      (fun k ↦ lagrangeNewtonSeq f g H L B q η a₀ lam₀ k - (aStar, lamStar)) := by
  obtain ⟨R, hLR, -⟩ := exists_continuousLinearMap_rightInverse_of_surjective hL
  let K0 : ℝ := max (1 / m) (‖R‖ * (1 + M / m))
  have hK0pos : 0 < K0 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [lagrangeNewtonSeq_eventually_error_bounds (lam₀ := lam₀)
      hm hconv hsmooth hH hL hkkt hLR hq0 hq1 hη0 hηhalf hfeas₀ hHcont,
    lagrangeNewtonSeq_error_small (lam₀ := lam₀) hm hconv hsmooth hH hL hkkt
      hq0 hq1 hη0 hηhalf hfeas₀ hHcont (div_pos hc hK0pos)] with k hk hE
  set al := lagrangeNewtonSeq f g H L B q η a₀ lam₀ k
  calc ‖lagrangeNewtonSeq f g H L B q η a₀ lam₀ (k + 1) - (aStar, lamStar)‖
      ≤ K0 * (c / K0 * ‖al.1 - aStar‖) := hk.2.trans (mul_le_mul_of_nonneg_left hE hK0pos.le)
    _ = c * ‖al.1 - aStar‖ := by field_simp [hK0pos.ne']
    _ ≤ c * ‖al - (aStar, lamStar)‖ := mul_le_mul_of_nonneg_left (le_max_left _ _) hc.le

private lemma lagrangeNewtonSeq_error_quad (hq0 : 0 < q) (hq1 : q < 1) (hη0 : 0 < η)
    (hηhalf : η < 1 / 2) (hfeas₀ : L a₀ = B) (hKH : 0 ≤ K_H) (hδ : 0 < δ)
    (hHlip : ∀ x ∈ Metric.ball aStar δ, ‖H x - H aStar‖ ≤ K_H * ‖x - aStar‖) :
    ∀ᶠ k in atTop,
      let a := (lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).1
      ‖g a - g aStar - H aStar (a - aStar)‖ + ‖H a - H aStar‖ * ‖a - aStar‖ ≤
        2 * K_H * ‖a - aStar‖ ^ 2 := by
  have htend_a := lagrangeNewtonSeq_tendsto_primal (lam₀ := lam₀)
    hm hconv hsmooth hH hL hkkt hq0 hq1 hη0 (by linarith) hfeas₀
  filter_upwards [htend_a.eventually (Metric.ball_mem_nhds aStar hδ)] with k hball
  set a := (lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).1
  calc _ ≤ K_H * ‖a - aStar‖ ^ 2 + (K_H * ‖a - aStar‖) * ‖a - aStar‖ :=
        add_le_add (norm_grad_taylor_le_of_local_lip hKH hH hHlip hball)
          (mul_le_mul_of_nonneg_right (hHlip a hball) (norm_nonneg _))
    _ = 2 * K_H * ‖a - aStar‖ ^ 2 := by ring

/-- **Local primal quadratic convergence**: when `0 < η < 1 / 2` and `H` is locally Lipschitz at
`aStar` with constant `K_H`, eventually `‖a_{k+1} - aStar‖ ≤ (2 * K_H / m) * ‖a_k - aStar‖ ^ 2`. -/
theorem lagrangeNewtonSeq_quadratic_primal (hq0 : 0 < q) (hq1 : q < 1) (hη0 : 0 < η)
    (hηhalf : η < 1 / 2) (hfeas₀ : L a₀ = B) (hKH : 0 ≤ K_H) (hδ : 0 < δ)
    (hHlip : ∀ x ∈ Metric.ball aStar δ, ‖H x - H aStar‖ ≤ K_H * ‖x - aStar‖) :
    ∀ᶠ k in atTop,
      ‖(lagrangeNewtonSeq f g H L B q η a₀ lam₀ (k + 1)).1 - aStar‖ ≤
        (2 * K_H / m) * ‖(lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).1 - aStar‖ ^ 2 := by
  obtain ⟨R, hLR, -⟩ := exists_continuousLinearMap_rightInverse_of_surjective hL
  filter_upwards [lagrangeNewtonSeq_eventually_error_bounds (lam₀ := lam₀)
      hm hconv hsmooth hH hL hkkt hLR hq0 hq1 hη0 hηhalf hfeas₀
      (continuousAt_of_local_lip hKH hδ hHlip),
    lagrangeNewtonSeq_error_quad (lam₀ := lam₀) hm hconv hsmooth hH hL hkkt
      hq0 hq1 hη0 hηhalf hfeas₀ hKH hδ hHlip] with k hk hE
  calc ‖(lagrangeNewtonSeq f g H L B q η a₀ lam₀ (k + 1)).1 - aStar‖
      ≤ (1 / m) * (2 * K_H * ‖(lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).1 - aStar‖ ^ 2) :=
        hk.1.trans (mul_le_mul_of_nonneg_left hE (by positivity))
    _ = (2 * K_H / m) * ‖(lagrangeNewtonSeq f g H L B q η a₀ lam₀ k).1 - aStar‖ ^ 2 := by ring

/-- **Local primal–dual quadratic convergence**: when `0 < η < 1 / 2` and `H` is locally Lipschitz
at `aStar`, there exists `C ≥ 0` such that eventually
`‖seq (k + 1) - (aStar, lamStar)‖ ≤ C * ‖seq k - (aStar, lamStar)‖ ^ 2`. -/
theorem lagrangeNewtonSeq_quadratic (hq0 : 0 < q) (hq1 : q < 1) (hη0 : 0 < η)
    (hηhalf : η < 1 / 2) (hfeas₀ : L a₀ = B) (hKH : 0 ≤ K_H) (hδ : 0 < δ)
    (hHlip : ∀ x ∈ Metric.ball aStar δ, ‖H x - H aStar‖ ≤ K_H * ‖x - aStar‖) :
    ∃ C ≥ 0, ∀ᶠ k in atTop,
      ‖lagrangeNewtonSeq f g H L B q η a₀ lam₀ (k + 1) - (aStar, lamStar)‖ ≤
        C * ‖lagrangeNewtonSeq f g H L B q η a₀ lam₀ k - (aStar, lamStar)‖ ^ 2 := by
  obtain ⟨R, hLR, -⟩ := exists_continuousLinearMap_rightInverse_of_surjective hL
  let K0 : ℝ := max (1 / m) (‖R‖ * (1 + M / m))
  have hK0nonneg : 0 ≤ K0 := le_trans (by positivity) (le_max_left _ _)
  refine ⟨2 * K0 * K_H, by positivity, ?_⟩
  filter_upwards [lagrangeNewtonSeq_eventually_error_bounds (lam₀ := lam₀)
      hm hconv hsmooth hH hL hkkt hLR hq0 hq1 hη0 hηhalf hfeas₀
      (continuousAt_of_local_lip hKH hδ hHlip),
    lagrangeNewtonSeq_error_quad (lam₀ := lam₀) hm hconv hsmooth hH hL hkkt
      hq0 hq1 hη0 hηhalf hfeas₀ hKH hδ hHlip] with k hk hE
  set al := lagrangeNewtonSeq f g H L B q η a₀ lam₀ k
  have hfst_le : ‖al.1 - aStar‖ ≤ ‖al - (aStar, lamStar)‖ := le_max_left _ _
  calc ‖lagrangeNewtonSeq f g H L B q η a₀ lam₀ (k + 1) - (aStar, lamStar)‖
      ≤ K0 * (2 * K_H * ‖al.1 - aStar‖ ^ 2) := hk.2.trans (mul_le_mul_of_nonneg_left hE hK0nonneg)
    _ = 2 * K0 * K_H * ‖al.1 - aStar‖ ^ 2 := by ring
    _ ≤ 2 * K0 * K_H * ‖al - (aStar, lamStar)‖ ^ 2 := by gcongr

end GlobalAndLocal

end CompleteConvergence

/-! ### 6. Domain-authentic non-vacuity witnesses -/

section Witnesses

private lemma proj1_surjective :
    Function.Surjective (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := fun y ↦
  ⟨EuclideanSpace.single 1 y, by simp⟩

private lemma strongConvexOn_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    StrongConvexOn Set.univ 1 (fun z : E ↦ ‖z‖ ^ 2 / 2) := by
  rw [strongConvexOn_iff_convex,
    show (fun z : E ↦ ‖z‖ ^ 2 / 2 - 1 / 2 * ‖z‖ ^ 2) = fun _ ↦ (0 : ℝ) from funext fun _ ↦ by ring]
  exact convexOn_const 0 convex_univ

/- **Quadratic 1-step exact convergence witness**: on `EuclideanSpace ℝ (Fin 2)` with objective
`f x = ‖x‖ ^ 2 / 2` and linear constraint `L x = x 1 = 1`, starting from the strictly non-optimal
feasible pair `(a₀, 0)` with `a₀ = (2, 1)`, one step of `lagrangeNewtonSeq` lands exactly on the
unique KKT solution `(aStar, lamStar) = ((0, 1), 1)`. -/
example :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let H : EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ ContinuousLinearMap.id ℝ _
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    let a₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2 + EuclideanSpace.single 1 1
    let aStar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    a₀ ≠ aStar ∧ L a₀ = 1 ∧
      lagrangeNewtonSeq f g H L 1 (1 / 2) (1 / 4) a₀ 0 1 = (aStar, 1) := by
  intro f g H L a₀ aStar
  have hne : a₀ ≠ aStar := fun h ↦ by
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h; simp [a₀, aStar] at h0
  have hfeas₀ : L a₀ = 1 := by simp [L, a₀]
  have hstep_sol : IsLinearizedKKTStep g H L 1 a₀ 0 (aStar - a₀) 1 := by
    rw [isLinearizedKKTStep_iff]
    refine ⟨fun v ↦ ?_, fun μ ↦ ?_⟩
    · have hinner : ⟪aStar, v⟫_ℝ = ⟪(1 : ℝ), L v⟫_ℝ := by
        rw [EuclideanSpace.inner_single_left]; simp [L, mul_comm]
      simp only [H, g, ContinuousLinearMap.id_apply, id_eq, inner_zero_left, add_zero]
      rw [inner_sub_left, hinner]; ring
    · have hLaStar : L aStar = 1 := by simp [L, aStar]
      rw [map_sub, hLaStar, hfeas₀, sub_self, inner_zero_left, neg_zero]
  have hlin_eq : linearizedKKTStep g H L 1 a₀ 0 = (aStar - a₀, 1) :=
    (eq_linearizedKKTStep_of_isLinearizedKKTStep zero_lt_one strongConvexOn_half_norm_sq
      TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (fun x ↦ hasFDerivAt_id x)
      proj1_surjective hstep_sol).symm
  have hnorm_a₀ : ‖a₀‖ ^ 2 = 5 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [a₀]; norm_num
  have hnorm_aStar : ‖aStar‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [aStar]
  have hinner_desc : ⟪g a₀, aStar - a₀⟫_ℝ = -4 := by
    have hda : aStar - a₀ = -(EuclideanSpace.single 0 (2 : ℝ)) := by
      ext i; fin_cases i <;> simp [a₀, aStar]
    rw [hda, inner_neg_right, EuclideanSpace.inner_single_right]; simp [g, a₀]; norm_num
  have hτ1 : armijoBacktrackingStep f g (1 / 2) (1 / 4) a₀ (aStar - a₀) = 1 := by
    refine armijoBacktrackingStep_eq_one_of_step_one ?_
    rw [add_sub_cancel, show f aStar = ‖aStar‖ ^ 2 / 2 from rfl,
      show f a₀ = ‖a₀‖ ^ 2 / 2 from rfl, hnorm_aStar, hnorm_a₀, hinner_desc]; norm_num
  refine ⟨hne, hfeas₀, ?_⟩
  rw [lagrangeNewtonSeq_succ, lagrangeNewtonSeq_zero, lagrangeNewtonStep_def, hlin_eq]
  dsimp only; rw [hτ1, one_smul, one_smul, add_sub_cancel, zero_add]

private lemma scalar_sqrt_derivs (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * Real.sqrt (1 + s ^ 2))
      ((1 / 4 : ℝ) * (t / Real.sqrt (1 + t ^ 2))) t ∧
    HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * (s / Real.sqrt (1 + s ^ 2)))
      ((1 / 4 : ℝ) / ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2))) t ∧
    HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) / ((1 + s ^ 2) * Real.sqrt (1 + s ^ 2)))
      (-(3 / 4 : ℝ) * t / ((1 + t ^ 2) ^ 2 * Real.sqrt (1 + t ^ 2))) t := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hne : 1 + t ^ 2 ≠ 0 := hpos.ne'
  have hsqne : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hpos.le
  have hpoly : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_id' t).fun_pow 2).const_add (1 : ℝ)
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + s ^ 2)) (t / Real.sqrt (1 + t ^ 2)) t := by
    convert hpoly.sqrt hne using 1; field_simp [hsqne]
  have hd2 : HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * (s / Real.sqrt (1 + s ^ 2)))
      ((1 / 4 : ℝ) / ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2))) t := by
    convert ((hasDerivAt_id' t).fun_div hsqrt hsqne).const_mul (1 / 4 : ℝ) using 1
    field_simp [hne, hsqne]; rw [hsq]; ring
  have hprod : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2) * Real.sqrt (1 + s ^ 2))
      (3 * t * Real.sqrt (1 + t ^ 2)) t := by
    convert hpoly.fun_mul hsqrt using 1; field_simp [hsqne]; rw [hsq]; ring
  refine ⟨hsqrt.const_mul (1 / 4 : ℝ), hd2, ?_⟩
  convert (hasDerivAt_const t (1 / 4 : ℝ)).fun_div hprod (mul_ne_zero hne hsqne) using 1
  field_simp [hne, hsqne]; ring

private lemma scalar_sqrt_props :
    let φ : ℝ → ℝ := fun t ↦ (1 / 4) * Real.sqrt (1 + t ^ 2)
    let φ' : ℝ → ℝ := fun t ↦ (1 / 4) * (t / Real.sqrt (1 + t ^ 2))
    let φ'' : ℝ → ℝ := fun t ↦ (1 / 4) / ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2))
    ConvexOn ℝ Set.univ φ ∧ (∀ s t : ℝ, ‖φ' s - φ' t‖ ≤ (1 / 4) * ‖s - t‖) ∧
      (∀ s t : ℝ, ‖φ'' s - φ'' t‖ ≤ (3 / 4) * ‖s - t‖) := by
  intro φ φ' φ''
  have hsq_ge1 (t : ℝ) : 1 ≤ Real.sqrt (1 + t ^ 2) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t]))
  have hφ''_bound (t : ℝ) : 0 ≤ φ'' t ∧ φ'' t ≤ 1 / 4 :=
    ⟨by dsimp [φ'']; positivity, div_le_self (by norm_num) (by nlinarith [sq_nonneg t, hsq_ge1 t])⟩
  have hderiv_φ : deriv φ = φ' := funext fun t ↦ (scalar_sqrt_derivs t).1.deriv
  refine ⟨convexOn_of_deriv2_nonneg convex_univ
      (continuous_iff_continuousAt.2 fun t ↦ (scalar_sqrt_derivs t).1.continuousAt).continuousOn
      (fun t _ ↦ (scalar_sqrt_derivs t).1.differentiableAt.differentiableWithinAt)
      (by rw [hderiv_φ]; exact fun t _ ↦
        (scalar_sqrt_derivs t).2.1.differentiableAt.differentiableWithinAt)
      (fun t _ ↦ by
        rw [Function.iterate_succ_apply', Function.iterate_one, hderiv_φ,
          (scalar_sqrt_derivs t).2.1.deriv]; exact (hφ''_bound t).1),
    fun s t ↦ Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ ↦ (scalar_sqrt_derivs u).2.1.hasDerivWithinAt)
      (fun u _ ↦ by rw [Real.norm_of_nonneg (hφ''_bound u).1]; exact (hφ''_bound u).2)
      convex_univ (mem_univ t) (mem_univ s),
    fun s t ↦ Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ ↦ (scalar_sqrt_derivs u).2.2.hasDerivWithinAt)
      (fun u _ ↦ by
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_neg,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4),
          abs_of_pos (show 0 < (1 + u ^ 2) ^ 2 * Real.sqrt (1 + u ^ 2) by positivity),
          div_le_iff₀ (by positivity)]
        have h1 : 1 ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg u]
        have hprod : |u| ≤ (1 + u ^ 2) ^ 2 * Real.sqrt (1 + u ^ 2) :=
          (by nlinarith [sq_abs u, sq_nonneg (|u| - 1)] : |u| ≤ 1 + u ^ 2).trans
            ((by nlinarith : 1 + u ^ 2 ≤ (1 + u ^ 2) ^ 2).trans
              (le_mul_of_one_le_right (by positivity) (hsq_ge1 u)))
        linarith)
      convex_univ (mem_univ t) (mem_univ s)⟩

/- **Genuinely nonlinear non-constant-Hessian witness**: on `EuclideanSpace ℝ (Fin 2)` with
`f x = ‖x‖ ^ 2 / 2 + (1 / 4) * Real.sqrt (1 + (x 0) ^ 2)` and `L x = x 1 = 1`, all hypotheses of
global linear, eventual unit-step, local superlinear, and local quadratic Lagrange–Newton
convergence hold with strictly non-constant Hessian (`H a₀ ≠ H aStar`). -/
example :
    let φ : ℝ → ℝ := fun t ↦ (1 / 4) * Real.sqrt (1 + t ^ 2)
    let φ' : ℝ → ℝ := fun t ↦ (1 / 4) * (t / Real.sqrt (1 + t ^ 2))
    let φ'' : ℝ → ℝ := fun t ↦ (1 / 4) / ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2))
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2 + φ (x 0)
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x + φ' (x 0) • e₀
    let H : EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ ContinuousLinearMap.id ℝ _ + φ'' (x 0) • p₀.smulRight e₀
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    let a₀ : EuclideanSpace ℝ (Fin 2) := e₀ + EuclideanSpace.single 1 1
    let aStar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    H a₀ ≠ H aStar ∧
      Tendsto (lagrangeNewtonSeq f g H L 1 (1 / 2) (1 / 4) a₀ 0) atTop (𝓝 (aStar, 1)) ∧
      (∀ᶠ k in atTop,
        armijoBacktrackingStep f g (1 / 2) (1 / 4)
          (lagrangeNewtonSeq f g H L 1 (1 / 2) (1 / 4) a₀ 0 k).1
          (linearizedKKTStep g H L 1
            (lagrangeNewtonSeq f g H L 1 (1 / 2) (1 / 4) a₀ 0 k).1
            (lagrangeNewtonSeq f g H L 1 (1 / 2) (1 / 4) a₀ 0 k).2).1 = 1) ∧
      ((fun k ↦ lagrangeNewtonSeq f g H L 1 (1 / 2) (1 / 4) a₀ 0 (k + 1) - (aStar, 1))
        =o[atTop]
        (fun k ↦ lagrangeNewtonSeq f g H L 1 (1 / 2) (1 / 4) a₀ 0 k - (aStar, 1))) ∧
      (∃ C ≥ 0, ∀ᶠ k in atTop,
        ‖lagrangeNewtonSeq f g H L 1 (1 / 2) (1 / 4) a₀ 0 (k + 1) - (aStar, 1)‖ ≤
          C * ‖lagrangeNewtonSeq f g H L 1 (1 / 2) (1 / 4) a₀ 0 k - (aStar, 1)‖ ^ 2) := by
  intro φ φ' φ'' e₀ p₀ f g H L a₀ aStar
  obtain ⟨hφ_conv, hφ'_lip, hφ''_lip⟩ := scalar_sqrt_props
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hp₀_le (v : EuclideanSpace ℝ (Fin 2)) : ‖p₀ v‖ ≤ ‖v‖ := by
    simpa [p₀] using PiLp.norm_apply_le v (0 : Fin 2)
  have hconv : StrongConvexOn Set.univ 1 f := by
    rw [strongConvexOn_iff_convex,
      show (fun x : EuclideanSpace ℝ (Fin 2) ↦ f x - 1 / 2 * ‖x‖ ^ 2) = fun x ↦ φ (p₀ x) from
        funext fun x ↦ by dsimp [f, p₀]; ring]
    exact hφ_conv.comp_linearMap p₀.toLinearMap
  have hsmooth : TauCeti.HasLipschitzGrad (5 / 4) f g := by
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ φ (p₀ z)) (φ' (x 0) • p₀) x := by
        simpa only [Function.comp_def] using
          (scalar_sqrt_derivs (x 0)).1.comp_hasFDerivAt x p₀.hasFDerivAt
      refine ((TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x).fun_add h2).congr_fderiv ?_
      ext v; simp [g, p₀, e₀, EuclideanSpace.inner_single_left]
    · have hsub : g x - g y = (x - y) + (φ' (x 0) - φ' (y 0)) • e₀ := by simp only [g]; module
      calc ‖g x - g y‖ = ‖(x - y) + (φ' (x 0) - φ' (y 0)) • e₀‖ := by rw [hsub]
        _ ≤ ‖x - y‖ + ‖φ' (x 0) - φ' (y 0)‖ := by
            simpa [norm_smul, he₀_norm] using norm_add_le (x - y) ((φ' (x 0) - φ' (y 0)) • e₀)
        _ ≤ ‖x - y‖ + (1 / 4) * ‖x - y‖ := by
            gcongr; exact (hφ'_lip (x 0) (y 0)).trans (by gcongr; simpa [p₀] using hp₀_le (x - y))
        _ = (5 / 4) * ‖x - y‖ := by ring
  have hH (x : EuclideanSpace ℝ (Fin 2)) : HasFDerivAt g (H x) x := by
    have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ φ' (p₀ z)) (φ'' (x 0) • p₀) x := by
      simpa only [Function.comp_def] using
        (scalar_sqrt_derivs (x 0)).2.1.comp_hasFDerivAt x p₀.hasFDerivAt
    exact (hasFDerivAt_id x).fun_add ((h2.smul_const e₀).congr_fderiv
      (by ext v; simp [ContinuousLinearMap.smulRight_apply, mul_smul]))
  have hHlip : ∀ x ∈ Metric.ball aStar 1, ‖H x - H aStar‖ ≤ (3 / 4) * ‖x - aStar‖ := fun x _ ↦ by
    have hsub : H x - H aStar = (φ'' (x 0) - φ'' (aStar 0)) • p₀.smulRight e₀ := by
      ext v; simp [H, sub_smul]
    have hsmul_norm : ‖p₀.smulRight e₀‖ ≤ 1 :=
      (p₀.smulRight e₀).opNorm_le_bound zero_le_one fun v ↦ by
        rw [ContinuousLinearMap.smulRight_apply, norm_smul, he₀_norm, mul_one, one_mul]
        exact hp₀_le v
    calc ‖H x - H aStar‖ = ‖φ'' (x 0) - φ'' (aStar 0)‖ * ‖p₀.smulRight e₀‖ := by
          rw [hsub, norm_smul]
      _ ≤ ((3 / 4) * ‖x 0 - aStar 0‖) * 1 :=
          mul_le_mul (hφ''_lip _ _) hsmul_norm (norm_nonneg _) (by positivity)
      _ ≤ (3 / 4) * ‖x - aStar‖ := by rw [mul_one]; gcongr; simpa [p₀] using hp₀_le (x - aStar)
  have hHcont := continuousAt_of_local_lip (by norm_num) zero_lt_one hHlip
  have hkkt : IsEqKKTPoint g L 1 aStar 1 := by
    rw [isEqKKTPoint_iff]
    refine ⟨fun v ↦ ?_, by simp [L, aStar]⟩
    have hgS : g aStar = aStar := by simp [g, aStar, φ']
    rw [hgS, EuclideanSpace.inner_single_left]; simp [L, mul_comm]
  have hfeas₀ : L a₀ = 1 := by simp [L, a₀, e₀]
  have hHne : H a₀ ≠ H aStar := fun heq ↦ by
    have hv := congr_arg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      (T e₀) 0) heq
    have ha0_0 : a₀ 0 = 1 := by simp [a₀, e₀]
    have haS_0 : aStar 0 = 0 := by simp [aStar]
    have hφeq : φ'' 1 = φ'' 0 := by simpa [H, p₀, e₀, ha0_0, haS_0] using hv
    dsimp [φ''] at hφeq; norm_num at hφeq
    have hsq2 : 1 < Real.sqrt 2 :=
      Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one (by norm_num))
    rw [div_eq_iff (show (0 : ℝ) < 2 * Real.sqrt 2 by positivity).ne'] at hφeq; nlinarith
  exact ⟨hHne,
    lagrangeNewtonSeq_tendsto zero_lt_one hconv hsmooth hH proj1_surjective hkkt
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hfeas₀,
    lagrangeNewtonSeq_eventually_unit_step zero_lt_one hconv hsmooth hH proj1_surjective hkkt
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hfeas₀ hHcont,
    lagrangeNewtonSeq_superlinear zero_lt_one hconv hsmooth hH proj1_surjective hkkt
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hfeas₀ hHcont,
    lagrangeNewtonSeq_quadratic zero_lt_one hconv hsmooth hH proj1_surjective hkkt
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hfeas₀ (by norm_num) zero_lt_one
      hHlip⟩

end Witnesses

end PaperLib.Optimization

end
