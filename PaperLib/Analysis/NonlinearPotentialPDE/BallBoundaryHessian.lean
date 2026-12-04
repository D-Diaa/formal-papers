/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.BallRotationGeometry

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Boundary Hessian Recovery and Hölder Estimates on the Unit Ball

This module provides the geometric, algebraic, and boundary-recovery ingredients for the global
Evans–Krylov $C^{2,\gamma}(\overline{B_1})$ theorem on the unit ball `B₁(0) ⊆ ℝ^{n+1}`:

* `PaperLib.Analysis.NonlinearPotentialPDE.norm_sub_le_mul_of_hasFDerivAt_ball`: global
  mean-value Lipschitz bound on `closedBall c r` in a real normed space from a derivative bound on
  `ball c r` and continuity up to `closedBall c r`.
* `PaperLib.Analysis.NonlinearPotentialPDE.norm_nonnormal_part_le` and
  `PaperLib.Analysis.NonlinearPotentialPDE.norm_sub_le_of_pde_nonnormal`:
  normal-entry recovery of a Hessian difference `B₁ - B₂` at `q ∈ ∂B₁(0)` from its tangential
  and mixed tangential-normal entries together with the uniformly elliptic PDE difference
  `|G B₁ - G B₂|`.
* `PaperLib.Analysis.NonlinearPotentialPDE.fderiv_rotResid_at_radial`: exact gradient identity at
  radial interior points `x = (1 - ρ) • q` for
  `L_{ij}(y) = rotDeriv Dh i j y - (-D2h q q (rotGen i j q)) * ballDist y`.
* `PaperLib.Analysis.NonlinearPotentialPDE.ball_boundary_hessian_holder`: boundary
  `C^{γ_b}(∂B₁)` Hölder estimate for the full second-order jet `D2v` on `sphere 0 1`, combining
  tangential second-jet identities, angular-derivative boundary Hölder bounds, and PDE
  normal-entry recovery.
-/

noncomputable section

open Filter Matrix Metric Set TauCeti.PDE Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace PaperLib.Analysis.NonlinearPotentialPDE

/-! ### 1. Mean-Value, Orthogonal Projection, and Quadratic-Shift Helpers -/

/-- Global Lipschitz bound on `closedBall c r` for a function continuous on `closedBall c r`
with bounded Fréchet derivative on `ball c r`. -/
public theorem norm_sub_le_mul_of_hasFDerivAt_ball {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {c : X} {r : ℝ} {F : X → Y} {DF : X → X →L[ℝ] Y} {M : ℝ}
    (hF_cont : ContinuousOn F (closedBall c r))
    (hDF : ∀ x ∈ ball c r, HasFDerivAt F (DF x) x)
    (hM : ∀ x ∈ ball c r, ‖DF x‖ ≤ M)
    {x y : X} (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) :
    ‖F x - F y‖ ≤ M * ‖x - y‖ := by
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · exfalso
    linarith [mem_closedBall.1 hx, dist_nonneg (x := x) (y := c)]
  · rw [closedBall_zero, mem_singleton_iff] at hx hy
    subst hx; subst hy
    simp
  · have hball : ∀ u ∈ ball c r, ∀ w ∈ ball c r, ‖F u - F w‖ ≤ M * ‖u - w‖ := by
      intro u hu w hw
      exact (convex_ball c r).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z hz => (hDF z hz).hasFDerivWithinAt) hM hw hu
    let approx : ℕ → X → X := fun m z => c + (1 - (1 : ℝ) / ((m : ℝ) + 2)) • (z - c)
    have hseq_mem : ∀ z ∈ closedBall c r, ∀ m : ℕ, approx m z ∈ ball c r := fun z hz m => by
      have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hlt1 : (1 : ℝ) / ((m : ℝ) + 2) < 1 := by rw [div_lt_one hm]; linarith
      have hpos : 0 < (1 : ℝ) / ((m : ℝ) + 2) := div_pos one_pos hm
      have hzc : ‖z - c‖ ≤ r := by simpa [dist_eq_norm] using mem_closedBall.1 hz
      rw [mem_ball, dist_eq_norm, show approx m z - c =
        (1 - (1 : ℝ) / ((m : ℝ) + 2)) • (z - c) from by simp [approx],
        norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_nonneg (z - c)]
    have hrad_lim : ∀ z ∈ closedBall c r,
        Tendsto (fun m : ℕ => approx m z) atTop (𝓝[closedBall c r] z) := fun z hz => by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun m => ball_subset_closedBall (hseq_mem z hz m))
      have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun m => by
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
      have hlim : Tendsto (fun m : ℕ => c + (1 - (1 : ℝ) / ((m : ℝ) + 2)) • (z - c)) atTop
          (𝓝 (c + ((1 : ℝ) - 0) • (z - c))) :=
        tendsto_const_nhds.add (((tendsto_const_nhds (x := (1 : ℝ))).sub h1).smul_const (z - c))
      simpa [approx] using hlim
    have hlim_lhs : Tendsto (fun m : ℕ => ‖F (approx m x) - F (approx m y)‖)
        atTop (𝓝 ‖F x - F y‖) :=
      (((hF_cont x hx).tendsto.comp (hrad_lim x hx)).sub
        ((hF_cont y hy).tendsto.comp (hrad_lim y hy))).norm
    have hlim_rhs : Tendsto (fun m : ℕ => M * ‖approx m x - approx m y‖)
        atTop (𝓝 (M * ‖x - y‖)) :=
      tendsto_const_nhds.mul
        ((((hrad_lim x hx).mono_right nhdsWithin_le_nhds).sub
          ((hrad_lim y hy).mono_right nhdsWithin_le_nhds)).norm)
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (Eventually.of_forall fun m => hball _ (hseq_mem x hx m) _ (hseq_mem y hy m))

/-- Orthogonality of the tangential projection `a - ⟪a, q⟫ • q` to a unit vector `q`. -/
public theorem inner_orthProj_eq_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {q : H} (hq : ‖q‖ = 1) (a : H) :
    ⟪q, a - ⟪a, q⟫ • q⟫ = 0 := by
  simp only [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hq, one_pow, mul_one, real_inner_comm]
  ring

/-- Contraction property of the tangential projection onto `q⊥` for a unit vector `q`. -/
public theorem norm_orthProj_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {q : H} (hq : ‖q‖ = 1) (a : H) :
    ‖a - ⟪a, q⟫ • q‖ ≤ ‖a‖ := by
  set aT : H := a - ⟪a, q⟫ • q
  have hsq : ‖aT‖ ^ 2 ≤ ‖a‖ ^ 2 := by
    have haT_orth : ⟪q, aT⟫ = 0 := inner_orthProj_eq_zero hq a
    have hpyth : ‖a‖ ^ 2 = ‖aT‖ ^ 2 + ⟪a, q⟫ ^ 2 := by
      have ha_eq : a = aT + ⟪a, q⟫ • q := by simp [aT]
      conv_lhs => rw [ha_eq]
      rw [norm_add_sq_real, norm_smul, hq, mul_one, Real.norm_eq_abs, sq_abs,
        real_inner_smul_right, real_inner_comm q aT, haT_orth]
      ring
    nlinarith [sq_nonneg ⟪a, q⟫]
  nlinarith [norm_nonneg aT, norm_nonneg a]

private theorem norm_orthProj_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {q₁ q₂ a : H} (hq₁ : ‖q₁‖ = 1) (hq₂ : ‖q₂‖ = 1) :
    ‖(a - ⟪a, q₁⟫ • q₁) - ⟪a - ⟪a, q₁⟫ • q₁, q₂⟫ • q₂ - (a - ⟪a, q₁⟫ • q₁)‖ ≤
      ‖a‖ * ‖q₁ - q₂‖ := by
  set aT : H := a - ⟪a, q₁⟫ • q₁
  have haT_orth : ⟪q₁, aT⟫ = 0 := inner_orthProj_eq_zero hq₁ a
  have h0 : ⟪aT, q₂⟫ = ⟪aT, q₂ - q₁⟫ := by
    rw [inner_sub_right, real_inner_comm q₁ aT, haT_orth, sub_zero]
  have heq : aT - ⟪aT, q₂⟫ • q₂ - aT = (-⟪aT, q₂ - q₁⟫) • q₂ := by rw [h0]; module
  rw [heq, norm_smul, hq₂, mul_one, Real.norm_eq_abs, abs_neg]
  calc |⟪aT, q₂ - q₁⟫| ≤ ‖aT‖ * ‖q₂ - q₁‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖a‖ * ‖q₁ - q₂‖ := by
        rw [norm_sub_rev q₂ q₁]
        exact mul_le_mul_of_nonneg_right (norm_orthProj_le hq₁ a) (norm_nonneg _)

/-- Quadratic subtraction `ṽ(z) = v z - (1 / 2) * B₀ z z` shifts the Hessian of a `C²` function
by `-B₀` whenever `B₀` is symmetric. -/
public theorem fderiv_fderiv_sub_quadForm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {v : X → ℝ} {B₀ : X →L[ℝ] X →L[ℝ] ℝ} {Ω : Set X}
    (hΩ : IsOpen Ω) (hv : ContDiffOn ℝ 2 v Ω) (hB₀_sym : ∀ a b : X, B₀ a b = B₀ b a)
    {x : X} (hx : x ∈ Ω) :
    _root_.fderiv ℝ (_root_.fderiv ℝ (fun z => v z - (1 / 2 : ℝ) * B₀ z z)) x =
      _root_.fderiv ℝ (_root_.fderiv ℝ v) x - B₀ := by
  have hq_d1 : ∀ z : X, HasFDerivAt (fun y : X => (1 / 2 : ℝ) * B₀ y y) (B₀ z) z := fun z => by
    have hpair : HasFDerivAt (fun y : X => B₀ y y) (B₀ z + B₀.flip z) z :=
      B₀.hasFDerivAt.clm_apply (hasFDerivAt_id z)
    have hsym_eq : B₀ z + B₀.flip z = (2 : ℝ) • B₀ z := by
      ext a
      simp only [add_apply, ContinuousLinearMap.flip_apply,
        smul_apply, smul_eq_mul, hB₀_sym a z]
      ring
    rw [hsym_eq] at hpair
    convert hpair.const_mul (1 / 2 : ℝ) using 1
    ext a; simp
  have hd1 : _root_.fderiv ℝ (fun z => v z - (1 / 2 : ℝ) * B₀ z z) =ᶠ[𝓝 x]
      fun z => _root_.fderiv ℝ v z - B₀ z := by
    filter_upwards [hΩ.mem_nhds hx] with z hz
    have hvz := (hv.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)
    exact (hvz.hasFDerivAt.fun_sub (hq_d1 z)).fderiv
  have hv2 := ((hv.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (m := 1)
    (by norm_num)).differentiableAt one_ne_zero
  rw [hd1.fderiv_eq, (hv2.hasFDerivAt.fun_sub B₀.hasFDerivAt).fderiv]

section BallHessian

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))
local notation "Bilin" => (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
  EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)

/-! ### 2. Rank-One Normal Recovery and PDE Ellipticity Recovery -/

/-- Rank-one symmetric bilinear form `a, b ↦ ⟪a, q⟫ * ⟪b, q⟫`. -/
public def rankOneBilin (q : E) : Bilin :=
  (innerSL ℝ q).smulRight (innerSL ℝ q)

/-- Pointwise evaluation of `rankOneBilin`. -/
public theorem rankOneBilin_apply (q a b : E) :
    rankOneBilin q a b = ⟪a, q⟫ * ⟪b, q⟫ := by
  simp only [rankOneBilin, ContinuousLinearMap.smulRight_apply, coe_innerSL_apply, smul_apply,
    smul_eq_mul, real_inner_comm q a, real_inner_comm q b]

private theorem norm_rankOneBilin_le {q : E} (hq : ‖q‖ = 1) : ‖rankOneBilin q‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun b => ?_
  rw [Real.norm_eq_abs, rankOneBilin_apply, abs_mul]
  have ha : |⟪a, q⟫| ≤ ‖a‖ := by
    have := abs_real_inner_le_norm a q; rwa [hq, mul_one] at this
  have hb : |⟪b, q⟫| ≤ ‖b‖ := by
    have := abs_real_inner_le_norm b q; rwa [hq, mul_one] at this
  exact mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)

/-- Bound the non-normal part `Δ - Δ q q • (q ⊗ q)` of a symmetric bilinear form `Δ` from its
pure tangential and mixed tangential-normal bounds at a unit vector `q`. -/
public theorem norm_nonnormal_part_le {Δ : Bilin} (hΔ_sym : ∀ a b : E, Δ a b = Δ b a)
    {q : E} (hq : ‖q‖ = 1) {CT CM : ℝ} (hCT : 0 ≤ CT) (hCM : 0 ≤ CM)
    (hT : ∀ a b : E, |Δ (a - ⟪a, q⟫ • q) (b - ⟪b, q⟫ • q)| ≤ CT * ‖a‖ * ‖b‖)
    (hM : ∀ a : E, |Δ q (a - ⟪a, q⟫ • q)| ≤ CM * ‖a‖) :
    ‖Δ - Δ q q • rankOneBilin q‖ ≤ CT + 2 * CM := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun a => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
  rw [Real.norm_eq_abs]
  have hval : (Δ - Δ q q • rankOneBilin q) a b =
      Δ (a - ⟪a, q⟫ • q) (b - ⟪b, q⟫ • q) +
      ⟪a, q⟫ * Δ q (b - ⟪b, q⟫ • q) +
      ⟪b, q⟫ * Δ q (a - ⟪a, q⟫ • q) := by
    simp only [sub_apply, smul_apply, smul_eq_mul, rankOneBilin_apply]
    have hdec := bilin_decomp_at_sphere hΔ_sym q a b
    linarith
  rw [hval]
  have haq : |⟪a, q⟫| ≤ ‖a‖ := by
    have := abs_real_inner_le_norm a q; rwa [hq, mul_one] at this
  have hbq : |⟪b, q⟫| ≤ ‖b‖ := by
    have := abs_real_inner_le_norm b q; rwa [hq, mul_one] at this
  have h1 := hT a b
  have h2 : |⟪a, q⟫ * Δ q (b - ⟪b, q⟫ • q)| ≤ CM * ‖a‖ * ‖b‖ := by
    rw [abs_mul]
    calc |⟪a, q⟫| * |Δ q (b - ⟪b, q⟫ • q)|
        ≤ ‖a‖ * (CM * ‖b‖) := mul_le_mul haq (hM b) (abs_nonneg _) (norm_nonneg _)
      _ = CM * ‖a‖ * ‖b‖ := by ring
  have h3 : |⟪b, q⟫ * Δ q (a - ⟪a, q⟫ • q)| ≤ CM * ‖a‖ * ‖b‖ := by
    rw [abs_mul]
    calc |⟪b, q⟫| * |Δ q (a - ⟪a, q⟫ • q)|
        ≤ ‖b‖ * (CM * ‖a‖) := mul_le_mul hbq (hM a) (abs_nonneg _) (norm_nonneg _)
      _ = CM * ‖a‖ * ‖b‖ := by ring
  calc |Δ (a - ⟪a, q⟫ • q) (b - ⟪b, q⟫ • q) + ⟪a, q⟫ * Δ q (b - ⟪b, q⟫ • q) +
          ⟪b, q⟫ * Δ q (a - ⟪a, q⟫ • q)|
      ≤ |Δ (a - ⟪a, q⟫ • q) (b - ⟪b, q⟫ • q) + ⟪a, q⟫ * Δ q (b - ⟪b, q⟫ • q)| +
        |⟪b, q⟫ * Δ q (a - ⟪a, q⟫ • q)| := abs_add_le _ _
    _ ≤ |Δ (a - ⟪a, q⟫ • q) (b - ⟪b, q⟫ • q)| + |⟪a, q⟫ * Δ q (b - ⟪b, q⟫ • q)| +
        |⟪b, q⟫ * Δ q (a - ⟪a, q⟫ • q)| := by
          linarith [abs_add_le (Δ (a - ⟪a, q⟫ • q) (b - ⟪b, q⟫ • q))
            (⟪a, q⟫ * Δ q (b - ⟪b, q⟫ • q))]
    _ ≤ CT * ‖a‖ * ‖b‖ + CM * ‖a‖ * ‖b‖ + CM * ‖a‖ * ‖b‖ := by linarith
    _ = (CT + 2 * CM) * ‖a‖ * ‖b‖ := by ring

/-- **PDE normal-entry recovery**: controls `‖B₁ - B₂‖` by the norm of its non-normal part at a
unit vector `q` and the PDE difference `|G B₁ - G B₂|`. -/
public theorem norm_sub_le_of_pde_nonnormal {U : Set Bilin} {G : Bilin → ℝ} {lam Lam Crem : ℝ}
    {B₁ B₂ : Bilin} {q : E}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hG_diff : DifferentiableOn ℝ G U)
    (hlam : 0 < lam)
    (hG_ell : ∀ B ∈ U,
      (∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ (gradMat G B).toQuadraticForm' ξ) ∧
      (∀ η ξ : E, |η ⬝ᵥ (gradMat G B *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖))
    (hB₁ : B₁ ∈ U) (hB₂ : B₂ ∈ U) (hq : ‖q‖ = 1)
    (hrem : ‖(B₁ - B₂) - (B₁ - B₂) q q • rankOneBilin q‖ ≤ Crem) :
    ‖B₁ - B₂‖ ≤ (1 + (n + 1 : ℝ) ^ 2 * (Lam / lam)) * Crem + |G B₁ - G B₂| / lam := by
  have hCrem : 0 ≤ Crem := (norm_nonneg _).trans hrem
  set Δ : Bilin := B₁ - B₂
  set Δrem : Bilin := Δ - Δ q q • rankOneBilin q
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, B₂ + t • Δ ∈ U := fun t ht => by
    have heq : B₂ + t • Δ = (1 - t) • B₂ + t • B₁ := by simp only [Δ]; module
    rw [heq]
    exact hU_conv hB₂ hB₁ (by linarith [ht.2]) ht.1 (by ring)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => G (B₂ + s • Δ))
        (_root_.fderiv ℝ G (B₂ + t • Δ) Δ) t := fun t ht => by
    have hGt : HasFDerivAt G (_root_.fderiv ℝ G (B₂ + t • Δ)) (B₂ + t • Δ) :=
      (hG_diff.differentiableAt (hU_open.mem_nhds (hseg t ht))).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => B₂ + s • Δ) Δ t := by
      simpa using (hasDerivAt_const t B₂).fun_add ((hasDerivAt_id t).smul_const Δ)
    exact hGt.comp_hasDerivAt t hline
  obtain ⟨t₀, ht₀, ht₀_eq⟩ := exists_hasDerivAt_eq_slope (fun s => G (B₂ + s • Δ))
    (fun s => _root_.fderiv ℝ G (B₂ + s • Δ) Δ) zero_lt_one
    (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht => hderiv t ⟨ht.1.le, ht.2.le⟩)
  set Bmid : Bilin := B₂ + t₀ • Δ
  have hBmid : Bmid ∈ U := hseg t₀ ⟨ht₀.1.le, ht₀.2.le⟩
  have hmvt : _root_.fderiv ℝ G Bmid Δ = G B₁ - G B₂ := by
    have h1 : B₂ + (1 : ℝ) • Δ = B₁ := by simp [Δ]
    have h0 : B₂ + (0 : ℝ) • Δ = B₂ := by simp
    rw [h1, h0, sub_zero, div_one] at ht₀_eq
    exact ht₀_eq
  have hΔ_split : Δ = Δrem + Δ q q • rankOneBilin q := by simp [Δrem]
  have hlin : _root_.fderiv ℝ G Bmid Δ =
      _root_.fderiv ℝ G Bmid Δrem + Δ q q * _root_.fderiv ℝ G Bmid (rankOneBilin q) := by
    conv_lhs => rw [hΔ_split]
    simp [map_add, map_smul, smul_eq_mul]
  have hqq_ge : lam ≤ _root_.fderiv ℝ G Bmid (rankOneBilin q) := by
    have hexp : _root_.fderiv ℝ G Bmid (rankOneBilin q) =
        (gradMat G Bmid).toQuadraticForm' q := by
      conv_lhs => rw [bilin_eq_sum_basisBilin (rankOneBilin q)]
      simp only [map_sum, map_smul, smul_eq_mul, gradMat_apply, rankOneBilin_apply,
        EuclideanSpace.inner_single_left, one_mul, starRingEnd_apply, star_trivial,
        Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hexp]
    have := (hG_ell Bmid hBmid).1 q
    rwa [hq, one_pow, mul_one] at this
  have hLam_nn : 0 ≤ Lam := by
    have h0 := (hG_ell Bmid hBmid).2 (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
    have he : ‖(EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) : E)‖ = 1 := by
      simp [PiLp.norm_single]
    rw [he, mul_one, mul_one] at h0
    exact (abs_nonneg _).trans h0
  have hentry_A : ∀ a b : Fin (n + 1), |gradMat G Bmid a b| ≤ Lam := fun a b => by
    have h1 := (hG_ell Bmid hBmid).2 (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
    have ha : ‖(EuclideanSpace.single a (1 : ℝ) : E)‖ = 1 := by simp [PiLp.norm_single]
    have hb : ‖(EuclideanSpace.single b (1 : ℝ) : E)‖ = 1 := by simp [PiLp.norm_single]
    rw [ha, hb, mul_one, mul_one] at h1
    have hdot : (EuclideanSpace.single a (1 : ℝ) : E).ofLp ⬝ᵥ
        (gradMat G Bmid *ᵥ (EuclideanSpace.single b (1 : ℝ) : E).ofLp) =
        gradMat G Bmid a b := by
      simp only [dotProduct, Matrix.mulVec, PiLp.ofLp_single, Pi.single_apply, ite_mul,
        one_mul, zero_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single b]
        · simp
        · intro c _ hcb; simp [hcb]
        · intro h; exact absurd (Finset.mem_univ b) h
      · intro c _ hca; simp [hca]
      · intro h; exact absurd (Finset.mem_univ a) h
    rwa [hdot] at h1
  have hrem_eval : |_root_.fderiv ℝ G Bmid Δrem| ≤ (n + 1 : ℝ) ^ 2 * Lam * Crem := by
    have hexp : _root_.fderiv ℝ G Bmid Δrem =
        ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
          gradMat G Bmid a b * Δrem (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
      conv_lhs => rw [bilin_eq_sum_basisBilin Δrem]
      simp only [map_sum, map_smul, smul_eq_mul, gradMat_apply]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
    rw [hexp]
    have hentry_rem : ∀ a b : Fin (n + 1),
        |Δrem (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)| ≤ Crem := fun a b => by
      have ha : ‖(EuclideanSpace.single a (1 : ℝ) : E)‖ = 1 := by simp [PiLp.norm_single]
      have hb : ‖(EuclideanSpace.single b (1 : ℝ) : E)‖ = 1 := by simp [PiLp.norm_single]
      rw [← Real.norm_eq_abs]
      calc ‖Δrem (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)‖
          ≤ (‖Δrem‖ * ‖(EuclideanSpace.single a (1 : ℝ) : E)‖) *
              ‖(EuclideanSpace.single b (1 : ℝ) : E)‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        _ ≤ Crem := by rw [ha, hb, mul_one, mul_one]; exact hrem
    calc |∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
            gradMat G Bmid a b * Δrem (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)|
        ≤ ∑ a : Fin (n + 1), |∑ b : Fin (n + 1),
            gradMat G Bmid a b * Δrem (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
            |gradMat G Bmid a b| *
              |Δrem (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)| := by
          refine Finset.sum_le_sum fun a _ => ?_
          simpa [abs_mul] using Finset.abs_sum_le_sum_abs
            (fun b => gradMat G Bmid a b *
              Δrem (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) Finset.univ
      _ ≤ ∑ _a : Fin (n + 1), ∑ _b : Fin (n + 1), (Lam * Crem) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            mul_le_mul (hentry_A a b) (hentry_rem a b) (abs_nonneg _) hLam_nn
      _ = (n + 1 : ℝ) ^ 2 * Lam * Crem := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]
          ring
  have hnorm_qq : |Δ q q| ≤ (n + 1 : ℝ) ^ 2 * (Lam / lam) * Crem + |G B₁ - G B₂| / lam := by
    have hmul : lam * |Δ q q| ≤ |G B₁ - G B₂| + (n + 1 : ℝ) ^ 2 * Lam * Crem := by
      have h1 : lam * |Δ q q| ≤ |Δ q q * _root_.fderiv ℝ G Bmid (rankOneBilin q)| := by
        rw [abs_mul, abs_of_pos (hlam.trans_le hqq_ge), mul_comm]
        exact mul_le_mul_of_nonneg_left hqq_ge (abs_nonneg _)
      have h2 : Δ q q * _root_.fderiv ℝ G Bmid (rankOneBilin q) =
          (G B₁ - G B₂) - _root_.fderiv ℝ G Bmid Δrem := by linarith
      rw [h2] at h1
      exact h1.trans ((abs_sub _ _).trans (add_le_add le_rfl hrem_eval))
    have hdiv := (le_div_iff₀' hlam).2 hmul
    calc |Δ q q| ≤ (|G B₁ - G B₂| + (n + 1 : ℝ) ^ 2 * Lam * Crem) / lam := hdiv
      _ = (n + 1 : ℝ) ^ 2 * (Lam / lam) * Crem + |G B₁ - G B₂| / lam := by ring
  calc ‖Δ‖ = ‖Δrem + Δ q q • rankOneBilin q‖ := by rw [← hΔ_split]
    _ ≤ ‖Δrem‖ + ‖Δ q q • rankOneBilin q‖ := norm_add_le _ _
    _ = ‖Δrem‖ + |Δ q q| * ‖rankOneBilin q‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ Crem + |Δ q q| * 1 :=
        add_le_add hrem (mul_le_mul_of_nonneg_left (norm_rankOneBilin_le hq) (abs_nonneg _))
    _ = Crem + |Δ q q| := by rw [mul_one]
    _ ≤ Crem + ((n + 1 : ℝ) ^ 2 * (Lam / lam) * Crem + |G B₁ - G B₂| / lam) :=
        add_le_add le_rfl hnorm_qq
    _ = (1 + (n + 1 : ℝ) ^ 2 * (Lam / lam)) * Crem + |G B₁ - G B₂| / lam := by ring

/-! ### 3. Unified Gradient Identity for Radial-to-Boundary Interpolation -/

/-- Exact gradient identity at a radial interior point `x = (1 - ρ) • q` (`q ∈ ∂B₁(0)`) for
`L_{ij}(y) = rotDeriv Dh i j y - (-D2h q q (rotGen i j q)) * ballDist y`. -/
public theorem fderiv_rotResid_at_radial {h : E → ℝ} {Dh : E → E →L[ℝ] ℝ} {D2h : E → Bilin}
    (hh_cont : ContinuousOn h (closedBall (0 : E) 1))
    (hDh_cont : ContinuousOn Dh (closedBall (0 : E) 1))
    (hD2h_cont : ContinuousOn D2h (closedBall (0 : E) 1))
    (hDh_eq : ∀ y ∈ ball (0 : E) 1, HasFDerivAt h (Dh y) y)
    (hD2h_eq : ∀ y ∈ ball (0 : E) 1, HasFDerivAt Dh (D2h y) y)
    (hh_zero : ∀ q ∈ sphere (0 : E) 1, h q = 0)
    (i j : Fin (n + 1)) {q : E} (hq : q ∈ sphere (0 : E) 1) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (a : E) :
    let x : E := (1 - ρ) • q
    let L : E → ℝ := fun y => rotDeriv Dh i j y - (-D2h q q (rotGen i j q)) * ballDist y
    HasFDerivAt L
      ((Dh x).comp (rotGen i j) + (D2h x).flip (rotGen i j x) -
        (-D2h q q (rotGen i j q)) • (-(innerSL ℝ x))) x ∧
    (((Dh x).comp (rotGen i j) + (D2h x).flip (rotGen i j x) -
        (-D2h q q (rotGen i j q)) • (-(innerSL ℝ x))) a =
      (1 - ρ) * (D2h x a (rotGen i j q) - D2h q a (rotGen i j q)) +
      (Dh x - Dh q) (rotGen i j a) + ρ * Dh q (rotGen i j a)) := by
  intro x L
  have hq_norm : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
  have hx_ball : x ∈ ball (0 : E) 1 := by
    rw [mem_ball_zero_iff, show x = (1 - ρ) • q from rfl, norm_smul, hq_norm, mul_one,
      Real.norm_of_nonneg (by linarith)]
    linarith
  have hfd_rot : HasFDerivAt (rotDeriv Dh i j)
      ((Dh x).comp (rotGen i j) + (D2h x).flip (rotGen i j x)) x :=
    (hD2h_eq x hx_ball).clm_apply (rotGen i j).hasFDerivAt
  have hfd_dist : HasFDerivAt (fun y => (-D2h q q (rotGen i j q)) * ballDist y)
      ((-D2h q q (rotGen i j q)) • (-(innerSL ℝ x))) x :=
    (hasFDerivAt_ballDist x).const_mul _
  refine ⟨hfd_rot.fun_sub hfd_dist, ?_⟩
  have hcancel : D2h q a (rotGen i j q) + Dh q (rotGen i j a) =
      ⟪a, q⟫ * D2h q q (rotGen i j q) := by
    set aT : E := a - ⟪a, q⟫ • q
    have ha_split : a = aT + ⟪a, q⟫ • q := by simp [aT]
    have haT_orth : ⟪q, aT⟫ = 0 := inner_orthProj_eq_zero hq_norm a
    have hD2_split : D2h q a (rotGen i j q) =
        Dh q q * ⟪aT, rotGen i j q⟫ + ⟪a, q⟫ * D2h q q (rotGen i j q) := by
      conv_lhs => rw [ha_split]
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
      rw [ball_jet_tangential_secondFDeriv_bilin hh_cont hDh_cont hD2h_cont hDh_eq hD2h_eq
        hh_zero hq haT_orth (inner_self_rotGen i j q)]
    have hDh_val : Dh q (rotGen i j a) = -Dh q q * ⟪aT, rotGen i j q⟫ := by
      set z : E := rotGen i j a
      set zT : E := z - ⟪z, q⟫ • q
      have hz_split : z = zT + ⟪z, q⟫ • q := by simp [zT]
      have hzT_orth : ⟪q, zT⟫ = 0 := inner_orthProj_eq_zero hq_norm z
      have h1 : Dh q z = ⟪z, q⟫ * Dh q q := by
        conv_lhs => rw [hz_split]
        rw [map_add, ball_jet_tangential_fderiv_eq_zero hh_cont hDh_cont hDh_eq hh_zero hq
          hzT_orth, zero_add, map_smul, smul_eq_mul]
      have h2 : ⟪z, q⟫ = -⟪aT, rotGen i j q⟫ := by
        simp only [z, aT, inner_sub_left, real_inner_smul_left, inner_self_rotGen, mul_zero,
          sub_zero]
        exact inner_rotGen_skew i j a q
      rw [h1, h2]; ring
    linarith
  have hJx : rotGen i j x = (1 - ρ) • rotGen i j q := by simp [x, map_smul]
  have hinner_x : ⟪x, a⟫ = (1 - ρ) * ⟪a, q⟫ := by
    simp only [x, real_inner_smul_left, real_inner_comm q a]
  simp only [sub_apply, add_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    smul_apply, neg_apply, coe_innerSL_apply,
    smul_eq_mul, hJx, map_smul, hinner_x]
  linear_combination (1 - ρ) * hcancel

/-! ### 4. Boundary `C^{γ_b}(∂B₁)` Hölder Estimate for the Second Jet -/

/-- Boundary `C^{γb}` Hölder estimate on `sphere 0 1` for the full second-order jet `D2v` of a
solution to `G (D2v x) = g x` with boundary data `v = φ` on `sphere 0 1`, combining tangential
second-jet identities, angular-derivative boundary Hölder bounds, and PDE normal-entry recovery. -/
public theorem ball_boundary_hessian_holder
    {U : Set Bilin} {G : Bilin → ℝ} {lam Lam γb Crot Mh Mg Mφ : ℝ}
    {v φ g : E → ℝ} {Dv : E → E →L[ℝ] ℝ} {D2v : E → Bilin}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hG_diff : DifferentiableOn ℝ G U)
    (hlam : 0 < lam)
    (hG_ell : ∀ B ∈ U,
      (∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ (gradMat G B).toQuadraticForm' ξ) ∧
      (∀ η ξ : E, |η ⬝ᵥ (gradMat G B *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖))
    (hγb_pos : 0 < γb) (hγb_lt1 : γb < 1)
    (hh_cont : ContinuousOn (fun x => v x - φ x) (closedBall (0 : E) 1))
    (hDh_cont : ContinuousOn (fun x => Dv x - _root_.fderiv ℝ φ x) (closedBall (0 : E) 1))
    (hD2h_cont : ContinuousOn (fun x => D2v x - _root_.fderiv ℝ (_root_.fderiv ℝ φ) x)
      (closedBall (0 : E) 1))
    (hDh_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt (fun y => v y - φ y)
      (Dv x - _root_.fderiv ℝ φ x) x)
    (hD2h_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt (fun y => Dv y - _root_.fderiv ℝ φ y)
      (D2v x - _root_.fderiv ℝ (_root_.fderiv ℝ φ) x) x)
    (hh_zero : ∀ q ∈ sphere (0 : E) 1, v q - φ q = 0)
    (hD2v_sym : ∀ q ∈ closedBall (0 : E) 1, ∀ a b : E, D2v q a b = D2v q b a)
    (hD2v_U : ∀ q ∈ closedBall (0 : E) 1, D2v q ∈ U)
    (hpde_cl : ∀ q ∈ closedBall (0 : E) 1, G (D2v q) = g q)
    (hDh_bd : ∀ x ∈ closedBall (0 : E) 1, ‖Dv x - _root_.fderiv ℝ φ x‖ ≤ Mh)
    (hD2h_bd : ∀ x ∈ closedBall (0 : E) 1,
      ‖D2v x - _root_.fderiv ℝ (_root_.fderiv ℝ φ) x‖ ≤ Mh)
    (hg_lip : ∀ x ∈ closedBall (0 : E) 1, ∀ y ∈ closedBall (0 : E) 1,
      |g x - g y| ≤ Mg * ‖x - y‖)
    (hD2φ_lip : ∀ x ∈ closedBall (0 : E) 1, ∀ y ∈ closedBall (0 : E) 1,
      ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) x - _root_.fderiv ℝ (_root_.fderiv ℝ φ) y‖ ≤
        Mφ * ‖x - y‖)
    (hrot_bdry : ∀ i j : Fin (n + 1), ∀ q₁ ∈ sphere (0 : E) 1, ∀ q₂ ∈ sphere (0 : E) 1,
      |(D2v q₁ - _root_.fderiv ℝ (_root_.fderiv ℝ φ) q₁) q₁ (rotGen i j q₁) -
        (D2v q₂ - _root_.fderiv ℝ (_root_.fderiv ℝ φ) q₂) q₂ (rotGen i j q₂)| ≤
        Crot * ‖q₁ - q₂‖ ^ γb)
    {q₁ q₂ : E} (hq₁ : q₁ ∈ sphere (0 : E) 1) (hq₂ : q₂ ∈ sphere (0 : E) 1) :
    ‖D2v q₁ - D2v q₂‖ ≤
      ((1 + (n + 1 : ℝ) ^ 2 * (Lam / lam)) *
          (12 * Mh + 6 * Mφ + 2 * (n + 1 : ℝ) ^ 2 * (Crot + 4 * Mh)) +
        2 * Mg / lam) * ‖q₁ - q₂‖ ^ γb := by
  let Dh : E → E →L[ℝ] ℝ := fun x => Dv x - _root_.fderiv ℝ φ x
  let D2h : E → Bilin := fun x => D2v x - _root_.fderiv ℝ (_root_.fderiv ℝ φ) x
  set N : ℝ := (n + 1 : ℝ)
  have hMh_nn : 0 ≤ Mh :=
    (norm_nonneg (Dh 0)).trans (hDh_bd 0 (mem_closedBall_self zero_le_one))
  set e₀ : E := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₀_sph : e₀ ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.2 he₀_norm
  have hneg_e₀_sph : -e₀ ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_neg, he₀_norm]
  have he₀_cl : e₀ ∈ closedBall (0 : E) 1 := sphere_subset_closedBall he₀_sph
  have h0_cl : (0 : E) ∈ closedBall (0 : E) 1 := mem_closedBall_self zero_le_one
  have hMg_nn : 0 ≤ Mg := by
    have h := hg_lip e₀ he₀_cl 0 h0_cl
    rw [sub_zero, he₀_norm, mul_one] at h
    exact (abs_nonneg _).trans h
  have hMφ_nn : 0 ≤ Mφ := by
    have h := hD2φ_lip e₀ he₀_cl 0 h0_cl
    rw [sub_zero, he₀_norm, mul_one] at h
    exact (norm_nonneg _).trans h
  have hCrot_nn : 0 ≤ Crot := by
    have h := hrot_bdry 0 0 e₀ he₀_sph (-e₀) hneg_e₀_sph
    have hdist : ‖e₀ - (-e₀)‖ = 2 := by
      rw [sub_neg_eq_add, ← two_smul ℝ e₀, norm_smul, Real.norm_of_nonneg (by norm_num),
        he₀_norm, mul_one]
    rw [hdist] at h
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ γb := by positivity
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) hpow_pos
  have hDh_lip : ∀ x ∈ closedBall (0 : E) 1, ∀ y ∈ closedBall (0 : E) 1,
      ‖Dh x - Dh y‖ ≤ Mh * ‖x - y‖ := fun x hx y hy =>
    norm_sub_le_mul_of_hasFDerivAt_ball hDh_cont hD2h_eq
      (fun z hz => hD2h_bd z (ball_subset_closedBall hz)) hx hy
  have hq₁_norm : ‖q₁‖ = 1 := mem_sphere_zero_iff_norm.1 hq₁
  have hq₂_norm : ‖q₂‖ = 1 := mem_sphere_zero_iff_norm.1 hq₂
  have hq₁_cl : q₁ ∈ closedBall (0 : E) 1 := sphere_subset_closedBall hq₁
  have hq₂_cl : q₂ ∈ closedBall (0 : E) 1 := sphere_subset_closedBall hq₂
  have hdist_le2 : ‖q₁ - q₂‖ ≤ 2 := by
    calc ‖q₁ - q₂‖ ≤ ‖q₁‖ + ‖q₂‖ := norm_sub_le _ _
      _ = 2 := by rw [hq₁_norm, hq₂_norm]; norm_num
  have hpow_lin : ‖q₁ - q₂‖ ≤ 2 * ‖q₁ - q₂‖ ^ γb := by
    by_cases h0 : ‖q₁ - q₂‖ = 0
    · rw [h0, Real.zero_rpow hγb_pos.ne', mul_zero]
    · have hpos : 0 < ‖q₁ - q₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hratio : (‖q₁ - q₂‖ / 2) ≤ (‖q₁ - q₂‖ / 2) ^ γb := by
        have hle1 : ‖q₁ - q₂‖ / 2 ≤ 1 := (div_le_one (by norm_num)).2 hdist_le2
        simpa using Real.rpow_le_rpow_of_exponent_ge (by positivity) hle1 hγb_lt1.le
      rw [Real.div_rpow hpos.le (by norm_num : (0 : ℝ) ≤ 2)] at hratio
      have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ γb := Real.one_le_rpow (by norm_num) hγb_pos.le
      have h1 : ‖q₁ - q₂‖ ≤ 2 * (‖q₁ - q₂‖ ^ γb / (2 : ℝ) ^ γb) := by linarith
      have h2 : ‖q₁ - q₂‖ ^ γb / (2 : ℝ) ^ γb ≤ ‖q₁ - q₂‖ ^ γb :=
        div_le_self (by positivity) h2pow
      linarith
  set Δ : Bilin := D2v q₁ - D2v q₂
  have hΔ_sym : ∀ a b : E, Δ a b = Δ b a := fun a b => by
    simp only [Δ, sub_apply, hD2v_sym q₁ hq₁_cl a b, hD2v_sym q₂ hq₂_cl a b]
  have hT_bd : ∀ a b : E,
      |Δ (a - ⟪a, q₁⟫ • q₁) (b - ⟪b, q₁⟫ • q₁)| ≤
        ((12 * Mh + 2 * Mφ) * ‖q₁ - q₂‖ ^ γb) * ‖a‖ * ‖b‖ := fun a b => by
    set aT : E := a - ⟪a, q₁⟫ • q₁
    set bT : E := b - ⟪b, q₁⟫ • q₁
    have haT_orth : ⟪q₁, aT⟫ = 0 := inner_orthProj_eq_zero hq₁_norm a
    have hbT_orth : ⟪q₁, bT⟫ = 0 := inner_orthProj_eq_zero hq₁_norm b
    have haT_norm : ‖aT‖ ≤ ‖a‖ := norm_orthProj_le hq₁_norm a
    have hbT_norm : ‖bT‖ ≤ ‖b‖ := norm_orthProj_le hq₁_norm b
    set aT2 : E := aT - ⟪aT, q₂⟫ • q₂
    set bT2 : E := bT - ⟪bT, q₂⟫ • q₂
    have haT2_orth : ⟪q₂, aT2⟫ = 0 := inner_orthProj_eq_zero hq₂_norm aT
    have hbT2_orth : ⟪q₂, bT2⟫ = 0 := inner_orthProj_eq_zero hq₂_norm bT
    have haT2_diff : ‖aT2 - aT‖ ≤ ‖a‖ * ‖q₁ - q₂‖ := norm_orthProj_sub_le hq₁_norm hq₂_norm
    have hbT2_diff : ‖bT2 - bT‖ ≤ ‖b‖ * ‖q₁ - q₂‖ := norm_orthProj_sub_le hq₁_norm hq₂_norm
    have haT2_norm : ‖aT2‖ ≤ ‖a‖ := (norm_orthProj_le hq₂_norm aT).trans haT_norm
    have hbT2_norm : ‖bT2‖ ≤ ‖b‖ := (norm_orthProj_le hq₂_norm bT).trans hbT_norm
    have hDh_qq : |Dh q₁ q₁ - Dh q₂ q₂| ≤ 2 * Mh * ‖q₁ - q₂‖ := by
      have hsp : Dh q₁ q₁ - Dh q₂ q₂ = (Dh q₁ - Dh q₂) q₁ + Dh q₂ (q₁ - q₂) := by
        simp [sub_apply, map_sub]
      rw [hsp]
      have h1 : |(Dh q₁ - Dh q₂) q₁| ≤ Mh * ‖q₁ - q₂‖ := by
        rw [← Real.norm_eq_abs]
        calc ‖(Dh q₁ - Dh q₂) q₁‖ ≤ ‖Dh q₁ - Dh q₂‖ * ‖q₁‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ Mh * ‖q₁ - q₂‖ := by
              rw [hq₁_norm, mul_one]; exact hDh_lip q₁ hq₁_cl q₂ hq₂_cl
      have h2 : |Dh q₂ (q₁ - q₂)| ≤ Mh * ‖q₁ - q₂‖ := by
        rw [← Real.norm_eq_abs]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hDh_bd q₂ hq₂_cl) (norm_nonneg _))
      linarith [abs_add_le ((Dh q₁ - Dh q₂) q₁) (Dh q₂ (q₁ - q₂))]
    have hinner_diff : |⟪aT, bT⟫ - ⟪aT2, bT2⟫| ≤ 2 * ‖a‖ * ‖b‖ * ‖q₁ - q₂‖ := by
      have hsp : ⟪aT, bT⟫ - ⟪aT2, bT2⟫ = ⟪aT - aT2, bT⟫ + ⟪aT2, bT - bT2⟫ := by
        rw [inner_sub_left aT aT2 bT, inner_sub_right aT2 bT bT2]; ring
      rw [hsp]
      have h1 : |⟪aT - aT2, bT⟫| ≤ ‖a‖ * ‖b‖ * ‖q₁ - q₂‖ := by
        calc |⟪aT - aT2, bT⟫| ≤ ‖aT - aT2‖ * ‖bT‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖a‖ * ‖q₁ - q₂‖) * ‖b‖ := by
              rw [norm_sub_rev aT aT2]
              exact mul_le_mul haT2_diff hbT_norm (norm_nonneg _) (by positivity)
          _ = ‖a‖ * ‖b‖ * ‖q₁ - q₂‖ := by ring
      have h2 : |⟪aT2, bT - bT2⟫| ≤ ‖a‖ * ‖b‖ * ‖q₁ - q₂‖ := by
        calc |⟪aT2, bT - bT2⟫| ≤ ‖aT2‖ * ‖bT - bT2‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖a‖ * (‖b‖ * ‖q₁ - q₂‖) := by
              rw [norm_sub_rev bT bT2]
              exact mul_le_mul haT2_norm hbT2_diff (norm_nonneg _) (norm_nonneg _)
          _ = ‖a‖ * ‖b‖ * ‖q₁ - q₂‖ := by ring
      linarith [abs_add_le ⟪aT - aT2, bT⟫ ⟪aT2, bT - bT2⟫]
    have hterm_tang : |D2h q₁ aT bT - D2h q₂ aT2 bT2| ≤
        4 * Mh * ‖q₁ - q₂‖ * ‖a‖ * ‖b‖ := by
      rw [ball_jet_tangential_secondFDeriv_bilin hh_cont hDh_cont hD2h_cont hDh_eq hD2h_eq
          hh_zero hq₁ haT_orth hbT_orth,
        ball_jet_tangential_secondFDeriv_bilin hh_cont hDh_cont hD2h_cont hDh_eq hD2h_eq
          hh_zero hq₂ haT2_orth hbT2_orth]
      have hsp : Dh q₁ q₁ * ⟪aT, bT⟫ - Dh q₂ q₂ * ⟪aT2, bT2⟫ =
          (Dh q₁ q₁ - Dh q₂ q₂) * ⟪aT, bT⟫ + Dh q₂ q₂ * (⟪aT, bT⟫ - ⟪aT2, bT2⟫) := by ring
      rw [hsp]
      have hinner_ab : |⟪aT, bT⟫| ≤ ‖a‖ * ‖b‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul haT_norm hbT_norm (norm_nonneg _)
          (norm_nonneg _))
      have hDh2 : |Dh q₂ q₂| ≤ Mh := by
        rw [← Real.norm_eq_abs]
        calc ‖Dh q₂ q₂‖ ≤ ‖Dh q₂‖ * ‖q₂‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ Mh := by rw [hq₂_norm, mul_one]; exact hDh_bd q₂ hq₂_cl
      have h1 : |(Dh q₁ q₁ - Dh q₂ q₂) * ⟪aT, bT⟫| ≤
          2 * Mh * ‖q₁ - q₂‖ * ‖a‖ * ‖b‖ := by
        rw [abs_mul]
        calc |Dh q₁ q₁ - Dh q₂ q₂| * |⟪aT, bT⟫|
            ≤ (2 * Mh * ‖q₁ - q₂‖) * (‖a‖ * ‖b‖) :=
              mul_le_mul hDh_qq hinner_ab (abs_nonneg _) (by positivity)
          _ = 2 * Mh * ‖q₁ - q₂‖ * ‖a‖ * ‖b‖ := by ring
      have h2 : |Dh q₂ q₂ * (⟪aT, bT⟫ - ⟪aT2, bT2⟫)| ≤
          2 * Mh * ‖q₁ - q₂‖ * ‖a‖ * ‖b‖ := by
        rw [abs_mul]
        calc |Dh q₂ q₂| * |⟪aT, bT⟫ - ⟪aT2, bT2⟫|
            ≤ Mh * (2 * ‖a‖ * ‖b‖ * ‖q₁ - q₂‖) :=
              mul_le_mul hDh2 hinner_diff (abs_nonneg _) (by positivity)
          _ = 2 * Mh * ‖q₁ - q₂‖ * ‖a‖ * ‖b‖ := by ring
      calc |(Dh q₁ q₁ - Dh q₂ q₂) * ⟪aT, bT⟫ + Dh q₂ q₂ * (⟪aT, bT⟫ - ⟪aT2, bT2⟫)|
          ≤ |(Dh q₁ q₁ - Dh q₂ q₂) * ⟪aT, bT⟫| + |Dh q₂ q₂ * (⟪aT, bT⟫ - ⟪aT2, bT2⟫)| :=
            abs_add_le _ _
        _ ≤ 4 * Mh * ‖q₁ - q₂‖ * ‖a‖ * ‖b‖ := by linarith
    have hterm_swap : |D2h q₂ aT2 bT2 - D2h q₂ aT bT| ≤
        2 * Mh * ‖q₁ - q₂‖ * ‖a‖ * ‖b‖ := by
      have hsp : D2h q₂ aT2 bT2 - D2h q₂ aT bT =
          D2h q₂ (aT2 - aT) bT2 + D2h q₂ aT (bT2 - bT) := by
        simp [map_sub, sub_apply]
      rw [hsp]
      have h1 : |D2h q₂ (aT2 - aT) bT2| ≤ Mh * ‖q₁ - q₂‖ * ‖a‖ * ‖b‖ := by
        rw [← Real.norm_eq_abs]
        calc ‖D2h q₂ (aT2 - aT) bT2‖
            ≤ (‖D2h q₂‖ * ‖aT2 - aT‖) * ‖bT2‖ :=
              (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
          _ ≤ (Mh * (‖a‖ * ‖q₁ - q₂‖)) * ‖b‖ :=
              mul_le_mul
                (mul_le_mul (hD2h_bd q₂ hq₂_cl) haT2_diff (norm_nonneg _) (by positivity))
                hbT2_norm (norm_nonneg _) (by positivity)
          _ = Mh * ‖q₁ - q₂‖ * ‖a‖ * ‖b‖ := by ring
      have h2 : |D2h q₂ aT (bT2 - bT)| ≤ Mh * ‖q₁ - q₂‖ * ‖a‖ * ‖b‖ := by
        rw [← Real.norm_eq_abs]
        calc ‖D2h q₂ aT (bT2 - bT)‖
            ≤ (‖D2h q₂‖ * ‖aT‖) * ‖bT2 - bT‖ :=
              (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
          _ ≤ (Mh * ‖a‖) * (‖b‖ * ‖q₁ - q₂‖) :=
              mul_le_mul
                (mul_le_mul (hD2h_bd q₂ hq₂_cl) haT_norm (norm_nonneg _) (by positivity))
                hbT2_diff (norm_nonneg _) (by positivity)
          _ = Mh * ‖q₁ - q₂‖ * ‖a‖ * ‖b‖ := by ring
      linarith [abs_add_le (D2h q₂ (aT2 - aT) bT2) (D2h q₂ aT (bT2 - bT))]
    have hterm_φ : |(_root_.fderiv ℝ (_root_.fderiv ℝ φ) q₁ -
        _root_.fderiv ℝ (_root_.fderiv ℝ φ) q₂) aT bT| ≤ Mφ * ‖q₁ - q₂‖ * ‖a‖ * ‖b‖ := by
      rw [← Real.norm_eq_abs]
      calc ‖(_root_.fderiv ℝ (_root_.fderiv ℝ φ) q₁ -
              _root_.fderiv ℝ (_root_.fderiv ℝ φ) q₂) aT bT‖
          ≤ (‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) q₁ -
              _root_.fderiv ℝ (_root_.fderiv ℝ φ) q₂‖ * ‖aT‖) * ‖bT‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        _ ≤ ((Mφ * ‖q₁ - q₂‖) * ‖a‖) * ‖b‖ :=
            mul_le_mul (mul_le_mul (hD2φ_lip q₁ hq₁_cl q₂ hq₂_cl) haT_norm (norm_nonneg _)
              (by positivity)) hbT_norm (norm_nonneg _) (by positivity)
        _ = Mφ * ‖q₁ - q₂‖ * ‖a‖ * ‖b‖ := by ring
    have hΔ_eq : Δ aT bT = (D2h q₁ aT bT - D2h q₂ aT2 bT2) + (D2h q₂ aT2 bT2 - D2h q₂ aT bT) +
        (_root_.fderiv ℝ (_root_.fderiv ℝ φ) q₁ -
          _root_.fderiv ℝ (_root_.fderiv ℝ φ) q₂) aT bT := by
      simp only [Δ, D2h, sub_apply]; ring
    rw [hΔ_eq]
    calc |(D2h q₁ aT bT - D2h q₂ aT2 bT2) + (D2h q₂ aT2 bT2 - D2h q₂ aT bT) +
            (_root_.fderiv ℝ (_root_.fderiv ℝ φ) q₁ -
              _root_.fderiv ℝ (_root_.fderiv ℝ φ) q₂) aT bT|
        ≤ |D2h q₁ aT bT - D2h q₂ aT2 bT2| + |D2h q₂ aT2 bT2 - D2h q₂ aT bT| +
          |(_root_.fderiv ℝ (_root_.fderiv ℝ φ) q₁ -
            _root_.fderiv ℝ (_root_.fderiv ℝ φ) q₂) aT bT| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (6 * Mh + Mφ) * ‖q₁ - q₂‖ * ‖a‖ * ‖b‖ := by linarith
      _ ≤ (6 * Mh + Mφ) * (2 * ‖q₁ - q₂‖ ^ γb) * ‖a‖ * ‖b‖ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg a))
            (norm_nonneg b)
          exact mul_le_mul_of_nonneg_left hpow_lin (by positivity)
      _ = ((12 * Mh + 2 * Mφ) * ‖q₁ - q₂‖ ^ γb) * ‖a‖ * ‖b‖ := by ring
  have hM_bd : ∀ a : E,
      |Δ q₁ (a - ⟪a, q₁⟫ • q₁)| ≤
        ((N ^ 2 * (Crot + 4 * Mh) + 2 * Mφ) * ‖q₁ - q₂‖ ^ γb) * ‖a‖ := fun a => by
    set aT : E := a - ⟪a, q₁⟫ • q₁
    have haT_norm : ‖aT‖ ≤ ‖a‖ := norm_orthProj_le hq₁_norm a
    have hterm_φ : |(_root_.fderiv ℝ (_root_.fderiv ℝ φ) q₁ -
        _root_.fderiv ℝ (_root_.fderiv ℝ φ) q₂) q₁ aT| ≤
        2 * Mφ * ‖q₁ - q₂‖ ^ γb * ‖a‖ := by
      rw [← Real.norm_eq_abs]
      calc ‖(_root_.fderiv ℝ (_root_.fderiv ℝ φ) q₁ -
              _root_.fderiv ℝ (_root_.fderiv ℝ φ) q₂) q₁ aT‖
          ≤ (‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) q₁ -
              _root_.fderiv ℝ (_root_.fderiv ℝ φ) q₂‖ * ‖q₁‖) * ‖aT‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        _ ≤ (Mφ * ‖q₁ - q₂‖) * ‖a‖ := by
            rw [hq₁_norm, mul_one]
            exact mul_le_mul (hD2φ_lip q₁ hq₁_cl q₂ hq₂_cl) haT_norm (norm_nonneg _)
              (by positivity)
        _ ≤ (Mφ * (2 * ‖q₁ - q₂‖ ^ γb)) * ‖a‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_lin hMφ_nn) (norm_nonneg _)
        _ = 2 * Mφ * ‖q₁ - q₂‖ ^ γb * ‖a‖ := by ring
    have hterm_h : |(D2h q₁ - D2h q₂) q₁ aT| ≤
        N ^ 2 * (Crot + 4 * Mh) * ‖q₁ - q₂‖ ^ γb * ‖a‖ := by
      rw [bilin_normal_tangent_eq_sum_rotGen (D2h q₁ - D2h q₂) hq₁_norm a]
      have hcomp : ∀ i j : Fin (n + 1),
          |(q₁ j * a i) * (D2h q₁ - D2h q₂) q₁ (rotGen i j q₁)| ≤
            (Crot + 4 * Mh) * ‖q₁ - q₂‖ ^ γb * ‖a‖ := fun i j => by
        have hqi : |q₁ j| ≤ 1 := by
          have := PiLp.norm_apply_le q₁ j; rw [hq₁_norm, Real.norm_eq_abs] at this; exact this
        have hai : |a i| ≤ ‖a‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le a i
        have hsp : (D2h q₁ - D2h q₂) q₁ (rotGen i j q₁) =
            (D2h q₁ q₁ (rotGen i j q₁) - D2h q₂ q₂ (rotGen i j q₂)) +
            D2h q₂ (q₂ - q₁) (rotGen i j q₁) + D2h q₂ q₂ (rotGen i j (q₂ - q₁)) := by
          simp only [sub_apply, map_sub]; ring
        have hb1 : |D2h q₁ q₁ (rotGen i j q₁) - D2h q₂ q₂ (rotGen i j q₂)| ≤
            Crot * ‖q₁ - q₂‖ ^ γb := hrot_bdry i j q₁ hq₁ q₂ hq₂
        have hb2 : |D2h q₂ (q₂ - q₁) (rotGen i j q₁)| ≤ 2 * Mh * ‖q₁ - q₂‖ ^ γb := by
          rw [← Real.norm_eq_abs]
          calc ‖D2h q₂ (q₂ - q₁) (rotGen i j q₁)‖
              ≤ (‖D2h q₂‖ * ‖q₂ - q₁‖) * ‖rotGen i j q₁‖ :=
                (ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
            _ ≤ (Mh * ‖q₁ - q₂‖) * 1 := by
                rw [norm_sub_rev q₂ q₁]
                exact mul_le_mul (mul_le_mul_of_nonneg_right (hD2h_bd q₂ hq₂_cl) (norm_nonneg _))
                  ((norm_rotGen_apply_le i j q₁).trans hq₁_norm.le) (norm_nonneg _)
                  (by positivity)
            _ ≤ Mh * (2 * ‖q₁ - q₂‖ ^ γb) := by
                rw [mul_one]
                exact mul_le_mul_of_nonneg_left hpow_lin hMh_nn
            _ = 2 * Mh * ‖q₁ - q₂‖ ^ γb := by ring
        have hb3 : |D2h q₂ q₂ (rotGen i j (q₂ - q₁))| ≤ 2 * Mh * ‖q₁ - q₂‖ ^ γb := by
          rw [← Real.norm_eq_abs]
          calc ‖D2h q₂ q₂ (rotGen i j (q₂ - q₁))‖
              ≤ (‖D2h q₂‖ * ‖q₂‖) * ‖rotGen i j (q₂ - q₁)‖ :=
                (ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
            _ ≤ Mh * ‖q₁ - q₂‖ := by
                rw [hq₂_norm, mul_one]
                exact mul_le_mul (hD2h_bd q₂ hq₂_cl)
                  ((norm_rotGen_apply_le i j _).trans (by rw [norm_sub_rev])) (norm_nonneg _)
                  (by positivity)
            _ ≤ Mh * (2 * ‖q₁ - q₂‖ ^ γb) :=
                mul_le_mul_of_nonneg_left hpow_lin hMh_nn
            _ = 2 * Mh * ‖q₁ - q₂‖ ^ γb := by ring
        have htot : |(D2h q₁ - D2h q₂) q₁ (rotGen i j q₁)| ≤
            (Crot + 4 * Mh) * ‖q₁ - q₂‖ ^ γb := by
          rw [hsp]
          calc |(D2h q₁ q₁ (rotGen i j q₁) - D2h q₂ q₂ (rotGen i j q₂)) +
                  D2h q₂ (q₂ - q₁) (rotGen i j q₁) + D2h q₂ q₂ (rotGen i j (q₂ - q₁))|
              ≤ |D2h q₁ q₁ (rotGen i j q₁) - D2h q₂ q₂ (rotGen i j q₂)| +
                  |D2h q₂ (q₂ - q₁) (rotGen i j q₁)| +
                  |D2h q₂ q₂ (rotGen i j (q₂ - q₁))| :=
                (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
            _ ≤ (Crot + 4 * Mh) * ‖q₁ - q₂‖ ^ γb := by linarith
        rw [abs_mul, abs_mul]
        calc |q₁ j| * |a i| * |(D2h q₁ - D2h q₂) q₁ (rotGen i j q₁)|
            ≤ (1 * ‖a‖) * ((Crot + 4 * Mh) * ‖q₁ - q₂‖ ^ γb) :=
              mul_le_mul (mul_le_mul hqi hai (abs_nonneg _) zero_le_one) htot (abs_nonneg _)
                (by positivity)
          _ = (Crot + 4 * Mh) * ‖q₁ - q₂‖ ^ γb * ‖a‖ := by ring
      calc |∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
              (q₁ j * a i) * (D2h q₁ - D2h q₂) q₁ (rotGen i j q₁)|
          ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
              |(q₁ j * a i) * (D2h q₁ - D2h q₂) q₁ (rotGen i j q₁)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin (n + 1), ∑ _j : Fin (n + 1),
              ((Crot + 4 * Mh) * ‖q₁ - q₂‖ ^ γb * ‖a‖) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcomp i j
        _ = N ^ 2 * (Crot + 4 * Mh) * ‖q₁ - q₂‖ ^ γb * ‖a‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_add, Nat.cast_one, N]
            ring
    have hsp : Δ q₁ aT = (D2h q₁ - D2h q₂) q₁ aT +
        (_root_.fderiv ℝ (_root_.fderiv ℝ φ) q₁ -
          _root_.fderiv ℝ (_root_.fderiv ℝ φ) q₂) q₁ aT := by
      simp only [Δ, D2h, sub_apply]; ring
    rw [hsp]
    calc |(D2h q₁ - D2h q₂) q₁ aT + (_root_.fderiv ℝ (_root_.fderiv ℝ φ) q₁ -
            _root_.fderiv ℝ (_root_.fderiv ℝ φ) q₂) q₁ aT|
        ≤ |(D2h q₁ - D2h q₂) q₁ aT| + |(_root_.fderiv ℝ (_root_.fderiv ℝ φ) q₁ -
            _root_.fderiv ℝ (_root_.fderiv ℝ φ) q₂) q₁ aT| := abs_add_le _ _
      _ ≤ N ^ 2 * (Crot + 4 * Mh) * ‖q₁ - q₂‖ ^ γb * ‖a‖ +
          2 * Mφ * ‖q₁ - q₂‖ ^ γb * ‖a‖ := add_le_add hterm_h hterm_φ
      _ = ((N ^ 2 * (Crot + 4 * Mh) + 2 * Mφ) * ‖q₁ - q₂‖ ^ γb) * ‖a‖ := by ring
  have hrem_bd := norm_nonnormal_part_le hΔ_sym hq₁_norm (by positivity) (by positivity) hT_bd hM_bd
  have hpde_diff : |G (D2v q₁) - G (D2v q₂)| ≤ 2 * Mg * ‖q₁ - q₂‖ ^ γb := by
    rw [hpde_cl q₁ hq₁_cl, hpde_cl q₂ hq₂_cl]
    calc |g q₁ - g q₂| ≤ Mg * ‖q₁ - q₂‖ := hg_lip q₁ hq₁_cl q₂ hq₂_cl
      _ ≤ Mg * (2 * ‖q₁ - q₂‖ ^ γb) := mul_le_mul_of_nonneg_left hpow_lin hMg_nn
      _ = 2 * Mg * ‖q₁ - q₂‖ ^ γb := by ring
  have hrec := norm_sub_le_of_pde_nonnormal hU_open hU_conv hG_diff hlam hG_ell
    (hD2v_U q₁ hq₁_cl) (hD2v_U q₂ hq₂_cl) hq₁_norm hrem_bd
  calc ‖D2v q₁ - D2v q₂‖
      ≤ (1 + N ^ 2 * (Lam / lam)) * ((12 * Mh + 2 * Mφ) * ‖q₁ - q₂‖ ^ γb +
          2 * ((N ^ 2 * (Crot + 4 * Mh) + 2 * Mφ) * ‖q₁ - q₂‖ ^ γb)) +
        (2 * Mg * ‖q₁ - q₂‖ ^ γb) / lam := by
          have hdiv := div_le_div_of_nonneg_right hpde_diff hlam.le
          simp only [N]
          linarith [hrec, hdiv]
    _ = ((1 + N ^ 2 * (Lam / lam)) *
            (12 * Mh + 6 * Mφ + 2 * N ^ 2 * (Crot + 4 * Mh)) +
          2 * Mg / lam) * ‖q₁ - q₂‖ ^ γb := by ring

end BallHessian

end PaperLib.Analysis.NonlinearPotentialPDE
