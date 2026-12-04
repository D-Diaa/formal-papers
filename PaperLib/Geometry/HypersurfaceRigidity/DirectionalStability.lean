module

public import PaperLib.Geometry.HypersurfaceRigidity.MovingPlaneGeometry
public import PaperLib.Geometry.HypersurfaceRigidity.TorsionDeficit

import PaperLib.Geometry.HypersurfaceRigidity.TouchingBallBounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Concentric-Ball and Radial-Graph Stability from Directional Approximate Symmetry

Deduction under standard Lean axioms of quantitative concentric-ball containment and linear `C^1`
radial-graph hypersurface diffeomorphism bounds from uniform directional approximate reflection
symmetry across critical moving hyperplanes, following Ciraolo–Vezzoni (2018, §4.2).

## Main declarations

* `HypersurfaceRigidity.abs_inner_coordCenter_sub_criticalMovingParam_le`:
  bound `|⟪c, ω⟫ - criticalMovingParam Ω ω| ≤ ((n + 2) / 2) * C₁ * oscillationOn H (frontier Ω)`
  relating the coordinate critical center `c` to every directional critical hyperplane.
* `HypersurfaceRigidity.exists_concentric_radial_graph_of_directional_symmetry`:
  deduction of concentric-ball containment and `C^1` radial-graph hypersurface diffeomorphism
  bounds from uniform directional approximate reflection symmetry under standard Lean axioms.
-/

@[expose] public section

namespace HypersurfaceRigidity

open MeasureTheory Metric Set
open scoped Pointwise Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "e[" i "]" => EuclideanSpace.single i (1 : ℝ)

/-! ### 1. Critical Center Hyperplane Proximity and Radial Constancy Across Hops -/

private lemma norm_inv_norm_smul_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']

private lemma subset_of_isPreconnected_disjoint_frontier_open {E : Type*} [TopologicalSpace E]
    {Ω S : Set E} (hΩ : IsOpen Ω) (hS : IsPreconnected S) (hdisj : Disjoint S (frontier Ω))
    (hne : (S ∩ Ω).Nonempty) : S ⊆ Ω := by
  classical
  intro x hx; by_contra hxΩ
  have hcl : ∀ y ∈ S, y ∉ Ω → y ∈ (closure Ω)ᶜ := fun y hy hyΩ h ↦
    Set.disjoint_left.mp hdisj hy ⟨h, hΩ.interior_eq.symm ▸ hyΩ⟩
  rcases hS Ω (closure Ω)ᶜ hΩ isClosed_closure.isOpen_compl
    (fun y hy ↦ if hyΩ : y ∈ Ω then Or.inl hyΩ else Or.inr (hcl y hy hyΩ))
    hne ⟨x, hx, hcl x hx hxΩ⟩ with ⟨_, _, hyΩ, hycl⟩
  exact hycl (subset_closure hyΩ)

private lemma norm_single_eq_one {d : ℕ} (i : Fin d) : ‖(e[i] : Euc[d])‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 i

/-- Distance from the coordinate critical center
`c = coordCenter (fun i ↦ criticalMovingParam Ω e[i])` to any directional critical hyperplane
`movingHyperplane ω (criticalMovingParam Ω ω)` (`‖ω‖ = 1`), bounded by
`((n + 2) / 2) * (C₁ * oscillationOn H (frontier Ω))`. -/
theorem abs_inner_coordCenter_sub_criticalMovingParam_le {n : ℕ} {C₁ : ℝ}
    {Ω : Set Euc[n + 1]} {ν : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    {ω : Euc[n + 1]} (hΩ : IsC2BoundedOpen n Ω) (hω : ‖ω‖ = 1)
    (hdir_coord : ∀ i : Fin (n + 1), ∀ p ∈ frontier Ω, ∃ q ∈ frontier Ω,
      ‖reflectHyperplane e[i] (criticalMovingParam Ω e[i]) p - q‖ +
        ‖reflectLinear e[i] (ν p) - ν q‖ ≤ C₁ * oscillationOn H (frontier Ω))
    (hdir_ω : ∀ p ∈ frontier Ω, ∃ q ∈ frontier Ω,
      ‖reflectHyperplane ω (criticalMovingParam Ω ω) p - q‖ +
        ‖reflectLinear ω (ν p) - ν q‖ ≤ C₁ * oscillationOn H (frontier Ω)) :
    |inner ℝ (coordCenter (fun i : Fin (n + 1) ↦ criticalMovingParam Ω e[i])) ω -
      criticalMovingParam Ω ω| ≤ ((n + 2 : ℝ) / 2) * (C₁ * oscillationOn H (frontier Ω)) := by
  let ε₀ : ℝ := C₁ * oscillationOn H (frontier Ω)
  let l : Fin (n + 1) → ℝ := fun i ↦ criticalMovingParam Ω e[i]
  let c : Euc[n + 1] := coordCenter l
  let lω : ℝ := criticalMovingParam Ω ω
  have hcont : ContinuousOn (fun x : Euc[n + 1] ↦ inner ℝ x ω) (frontier Ω) :=
    (continuous_id.inner continuous_const).continuousOn
  obtain ⟨p_max, hp_max, hmax⟩ :=
    hΩ.isCompact_frontier.exists_isMaxOn hΩ.frontier_nonempty hcont
  obtain ⟨p_min, hp_min, hmin⟩ :=
    hΩ.isCompact_frontier.exists_isMinOn hΩ.frontier_nonempty hcont
  have hcent : ∀ p ∈ frontier Ω, ∃ q ∈ frontier Ω,
      ‖((2 : ℝ) • c - p) - q‖ ≤ (n + 1 : ℝ) * ε₀ := fun p hp ↦ by
    have hdir' : ∀ i : Fin (n + 1), ∀ x ∈ frontier Ω, ∃ y ∈ frontier Ω,
        dist (reflectHyperplane e[i] (l i) x) y +
          dist (reflectLinear e[i] (ν x)) (ν y) ≤ ε₀ := fun i x hx ↦ by
      rcases hdir_coord i x hx with ⟨y, hy, hbd⟩
      exact ⟨y, hy, by simpa only [dist_eq_norm] using hbd⟩
    obtain ⟨q, hq, hbd⟩ :=
      approximate_central_symmetry_of_coord_reflections (frontier Ω) ν l ε₀ hdir' hp
    rw [coordReflectionComp_eq_pointReflection, dist_eq_norm, dist_eq_norm, Nat.cast_add,
      Nat.cast_one] at hbd
    exact ⟨q, hq, le_trans (le_add_of_nonneg_right (norm_nonneg _)) hbd⟩
  have hinner_diff : ∀ a b : Euc[n + 1], |inner ℝ a ω - inner ℝ b ω| ≤ ‖a - b‖ := fun a b ↦ by
    rw [← inner_sub_left]
    simpa [hω] using abs_real_inner_le_norm (a - b) ω
  obtain ⟨q₁, hq₁, hbd_q₁⟩ := hdir_ω p_max hp_max
  obtain ⟨q₂, hq₂, hbd_q₂⟩ := hdir_ω p_min hp_min
  obtain ⟨r₁, hr₁, hbd_r₁⟩ := hcent p_max hp_max
  obtain ⟨r₂, hr₂, hbd_r₂⟩ := hcent p_min hp_min
  have h1 : |2 * lω - inner ℝ p_max ω - inner ℝ q₁ ω| ≤ ε₀ := by
    have h := (hinner_diff (reflectHyperplane ω lω p_max) q₁).trans
      (le_trans (le_add_of_nonneg_right (norm_nonneg _)) hbd_q₁)
    rwa [inner_reflectHyperplane hω] at h
  have h2 : |2 * lω - inner ℝ p_min ω - inner ℝ q₂ ω| ≤ ε₀ := by
    have h := (hinner_diff (reflectHyperplane ω lω p_min) q₂).trans
      (le_trans (le_add_of_nonneg_right (norm_nonneg _)) hbd_q₂)
    rwa [inner_reflectHyperplane hω] at h
  have h3 : |2 * inner ℝ c ω - inner ℝ p_max ω - inner ℝ r₁ ω| ≤ (n + 1 : ℝ) * ε₀ := by
    have h := (hinner_diff ((2 : ℝ) • c - p_max) r₁).trans hbd_r₁
    rwa [inner_sub_left, real_inner_smul_left] at h
  have h4 : |2 * inner ℝ c ω - inner ℝ p_min ω - inner ℝ r₂ ω| ≤ (n + 1 : ℝ) * ε₀ := by
    have h := (hinner_diff ((2 : ℝ) • c - p_min) r₂).trans hbd_r₂
    rwa [inner_sub_left, real_inner_smul_left] at h
  have hq₁_ge : inner ℝ p_min ω ≤ inner ℝ q₁ ω := hmin hq₁
  have hq₂_le : inner ℝ q₂ ω ≤ inner ℝ p_max ω := hmax hq₂
  have hr₁_ge : inner ℝ p_min ω ≤ inner ℝ r₁ ω := hmin hr₁
  have hr₂_le : inner ℝ r₂ ω ≤ inner ℝ p_max ω := hmax hr₂
  rw [abs_le] at h1 h2 h3 h4 ⊢
  exact ⟨by linarith, by linarith⟩

private lemma abs_inner_normal_orth_le {n : ℕ} {C₁ ρ₀ : ℝ}
    {Ω : Set Euc[n + 1]} {ν : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hΩ : IsC2BoundedOpen n Ω) (hν : IsOutwardUnitNormal Ω ν)
    (hρ₀ : HasTouchingBallCondition Ω ρ₀)
    (_hosc_nn : 0 ≤ oscillationOn H (frontier Ω)) (_hC₁ : 0 < C₁)
    (hdir : ∀ ω : Euc[n + 1], ‖ω‖ = 1 → ∀ p ∈ frontier Ω, ∃ q ∈ frontier Ω,
      ‖reflectHyperplane ω (criticalMovingParam Ω ω) p - q‖ +
        ‖reflectLinear ω (ν p) - ν q‖ ≤ C₁ * oscillationOn H (frontier Ω))
    {x w : Euc[n + 1]} (hx : x ∈ frontier Ω)
    (hw : inner ℝ (x - coordCenter (fun i : Fin (n + 1) ↦ criticalMovingParam Ω e[i])) w = 0) :
    |inner ℝ (ν x) w| ≤
      (((n + 3 : ℝ) / ρ₀ + 1 / 2) * C₁) * oscillationOn H (frontier Ω) * ‖w‖ := by
  have hρ₀_pos : 0 < ρ₀ := hρ₀.pos
  have hopen : IsOpen Ω := ((isC2BoundedOpen_iff n Ω).mp hΩ).1
  let c := coordCenter (fun i : Fin (n + 1) ↦ criticalMovingParam Ω e[i])
  let δ := oscillationOn H (frontier Ω)
  by_cases hw0 : w = 0
  · simp [hw0]
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let ω : Euc[n + 1] := ‖w‖⁻¹ • w
    have hω : ‖ω‖ = 1 := norm_inv_norm_smul_eq_one hw0
    have hxω_eq : inner ℝ x ω = inner ℝ c ω := by
      have h0 : inner ℝ (x - c) ω = 0 := by rw [real_inner_smul_right, hw, mul_zero]
      rwa [inner_sub_left, sub_eq_zero] at h0
    let lω := criticalMovingParam Ω ω
    have hclω : |inner ℝ c ω - lω| ≤ ((n + 2 : ℝ) / 2) * (C₁ * δ) :=
      abs_inner_coordCenter_sub_criticalMovingParam_le hΩ hω
        (fun i ↦ hdir e[i] (norm_single_eq_one i)) (hdir ω hω)
    have hrefl_x : ‖reflectHyperplane ω lω x - x‖ ≤ (n + 2 : ℝ) * (C₁ * δ) := by
      rw [reflectHyperplane_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hω, mul_one,
        hxω_eq, abs_mul, abs_of_pos two_pos, abs_sub_comm]
      linarith
    obtain ⟨q, hq, hbd⟩ := hdir ω hω x hx
    have hxq : ‖x - q‖ ≤ (n + 3 : ℝ) * (C₁ * δ) := by
      have htri : ‖x - q‖ ≤ ‖reflectHyperplane ω lω x - x‖ + ‖reflectHyperplane ω lω x - q‖ := by
        calc ‖x - q‖ = ‖(x - reflectHyperplane ω lω x) + (reflectHyperplane ω lω x - q)‖ := by
              abel_nf
          _ ≤ ‖x - reflectHyperplane ω lω x‖ + ‖reflectHyperplane ω lω x - q‖ := norm_add_le _ _
          _ = ‖reflectHyperplane ω lω x - x‖ + ‖reflectHyperplane ω lω x - q‖ := by
              rw [norm_sub_rev x (reflectHyperplane ω lω x)]
      linarith [norm_nonneg (reflectLinear ω (ν x) - ν q)]
    have hlip : ‖ν x - ν q‖ ≤ (2 / ρ₀) * ((n + 3 : ℝ) * (C₁ * δ)) :=
      (norm_normal_sub_le_of_touchingBall hopen hν hρ₀ hx hq).trans
        (mul_le_mul_of_nonneg_left hxq (by positivity))
    have hrefl_ν : 2 * |inner ℝ (ν x) ω| ≤
        (2 / ρ₀) * ((n + 3 : ℝ) * (C₁ * δ)) + C₁ * δ := by
      have hnorm_eq : ‖ν x - reflectLinear ω (ν x)‖ = 2 * |inner ℝ (ν x) ω| := by
        rw [reflectLinear_def, sub_sub_cancel, norm_smul, Real.norm_eq_abs, hω, mul_one, abs_mul,
          abs_of_pos two_pos]
      have htri : ‖ν x - reflectLinear ω (ν x)‖ ≤
          ‖ν x - ν q‖ + ‖reflectLinear ω (ν x) - ν q‖ := by
        calc ‖ν x - reflectLinear ω (ν x)‖
            = ‖(ν x - ν q) - (reflectLinear ω (ν x) - ν q)‖ := by abel_nf
          _ ≤ ‖ν x - ν q‖ + ‖reflectLinear ω (ν x) - ν q‖ := norm_sub_le _ _
      linarith [norm_nonneg (reflectHyperplane ω lω x - q)]
    have hω_bd : |inner ℝ (ν x) ω| ≤ (((n + 3 : ℝ) / ρ₀ + 1 / 2) * C₁) * δ := by
      have hrew : (2 / ρ₀) * ((n + 3 : ℝ) * (C₁ * δ)) + C₁ * δ =
          2 * ((((n + 3 : ℝ) / ρ₀ + 1 / 2) * C₁) * δ) := by ring
      linarith
    have hw_eq : w = ‖w‖ • ω := by simp [ω, smul_smul, hw_pos.ne']
    conv_lhs => rw [hw_eq]
    rw [real_inner_smul_right, abs_mul, abs_of_pos hw_pos, mul_comm ‖w‖]
    exact mul_le_mul_of_nonneg_right hω_bd hw_pos.le

private lemma norm_tangential_disp_le {n : ℕ} {K_perp δ : ℝ} {c x : Euc[n + 1]}
    {ν : Euc[n + 1] → Euc[n + 1]} (hν1 : ‖ν x‖ = 1) (hKδ : 0 ≤ K_perp * δ)
    (horth : ∀ w : Euc[n + 1], inner ℝ (x - c) w = 0 → |inner ℝ (ν x) w| ≤ K_perp * δ * ‖w‖) :
    ‖(x - c) - inner ℝ (x - c) (ν x) • ν x‖ ≤ K_perp * δ * ‖x - c‖ := by
  by_cases hxc : x - c = 0
  · simp [hxc]
  · have hpos : 0 < ‖x - c‖ := norm_pos_iff.mpr hxc
    let u : Euc[n + 1] := ‖x - c‖⁻¹ • (x - c)
    have hu : ‖u‖ = 1 := norm_inv_norm_smul_eq_one hxc
    let w : Euc[n + 1] := ν x - inner ℝ (ν x) u • u
    have hw_orth : inner ℝ (x - c) w = 0 := by
      have huw : inner ℝ u w = 0 := by
        simp [w, inner_sub_right, real_inner_smul_right, hu, real_inner_comm]
      have hxc_eq : x - c = ‖x - c‖ • u := by simp [u, smul_smul, hpos.ne']
      rw [hxc_eq, real_inner_smul_left, huw, mul_zero]
    have hw_sq : ‖w‖ ^ 2 = 1 - inner ℝ (ν x) u ^ 2 := by
      rw [norm_sub_sq_real (ν x) (inner ℝ (ν x) u • u), norm_smul, Real.norm_eq_abs, hu, mul_one,
        sq_abs, real_inner_smul_right, hν1]
      ring
    have hw_inner : inner ℝ (ν x) w = ‖w‖ ^ 2 := by
      rw [hw_sq]; dsimp [w]
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hν1]
      ring
    have hw_le_mul : ‖w‖ ^ 2 ≤ K_perp * δ * ‖w‖ := by
      rw [← hw_inner]; exact (le_abs_self _).trans (horth w hw_orth)
    have hw_le : ‖w‖ ≤ K_perp * δ := by
      by_cases hw0 : ‖w‖ = 0
      · rw [hw0]; exact hKδ
      · exact le_of_mul_le_mul_right (by simpa [sq] using hw_le_mul)
          (lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0))
    let v : Euc[n + 1] := u - inner ℝ u (ν x) • ν x
    have hv_sq : ‖v‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [norm_sub_sq_real u (inner ℝ u (ν x) • ν x), hu, norm_smul, Real.norm_eq_abs, hν1,
        mul_one, sq_abs, real_inner_smul_right, hw_sq, real_inner_comm (ν x) u]
      ring
    have hv_eq_w : ‖v‖ = ‖w‖ := by nlinarith [norm_nonneg v, norm_nonneg w]
    have hdisp_eq : (x - c) - inner ℝ (x - c) (ν x) • ν x = ‖x - c‖ • v := by
      have hxc_eq : x - c = ‖x - c‖ • u := by simp [u, smul_smul, hpos.ne']
      dsimp only [v]
      conv_lhs => rw [hxc_eq]
      rw [real_inner_smul_left, smul_sub, smul_smul ‖x - c‖ (inner ℝ u (ν x)) (ν x)]
    rw [hdisp_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, mul_comm, hv_eq_w]
    exact mul_le_mul_of_nonneg_right hw_le hpos.le

private lemma abs_sub_le_sum_range (f : ℕ → ℝ) :
    ∀ m : ℕ, |f m - f 0| ≤ ∑ k ∈ Finset.range m, |f (k + 1) - f k|
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ]
    calc |f (m + 1) - f 0| = |(f (m + 1) - f m) + (f m - f 0)| := by ring_nf
      _ ≤ |f (m + 1) - f m| + |f m - f 0| := abs_add_le _ _
      _ ≤ |f (m + 1) - f m| + ∑ k ∈ Finset.range m, |f (k + 1) - f k| :=
          add_le_add le_rfl (abs_sub_le_sum_range f m)
      _ = ∑ k ∈ Finset.range m, |f (k + 1) - f k| + |f (m + 1) - f m| := add_comm _ _

private lemma abs_norm_sub_sq_step_le {n : ℕ} {K_perp δ ρ₀ R_max : ℝ} {c a b : Euc[n + 1]}
    {Ω : Set Euc[n + 1]} {ν : Euc[n + 1] → Euc[n + 1]}
    (hopen : IsOpen Ω) (hν : IsOutwardUnitNormal Ω ν) (hρ₀ : HasTouchingBallCondition Ω ρ₀)
    (hKδ : 0 ≤ K_perp * δ) (hR_pos : 0 ≤ R_max)
    (hR_bd : ∀ p ∈ frontier Ω, ‖p - c‖ ≤ R_max)
    (horth : ∀ p ∈ frontier Ω, ∀ w : Euc[n + 1], inner ℝ (p - c) w = 0 →
      |inner ℝ (ν p) w| ≤ K_perp * δ * ‖w‖)
    (ha : a ∈ frontier Ω) (hb : b ∈ frontier Ω) :
    |‖b - c‖ ^ 2 - ‖a - c‖ ^ 2| ≤
      (1 + R_max / ρ₀) * ‖b - a‖ ^ 2 + (2 * K_perp * R_max * δ) * ‖b - a‖ := by
  have hρ₀_pos : 0 < ρ₀ := hρ₀.pos
  have hνa : ‖ν a‖ = 1 := ((isOutwardUnitNormal_iff Ω ν).mp hν a ha).1
  have hac_le : ‖a - c‖ ≤ R_max := hR_bd a ha
  have hident : ‖b - c‖ ^ 2 - ‖a - c‖ ^ 2 = ‖b - a‖ ^ 2 + 2 * inner ℝ (b - a) (a - c) := by
    rw [show b - c = (b - a) + (a - c) by abel, norm_add_sq_real (b - a) (a - c)]; ring
  let v_tan := (a - c) - inner ℝ (a - c) (ν a) • ν a
  have hv_le : ‖v_tan‖ ≤ K_perp * δ * R_max :=
    (norm_tangential_disp_le hνa hKδ (horth a ha)).trans
      (mul_le_mul_of_nonneg_left hac_le hKδ)
  have hdecomp : inner ℝ (b - a) (a - c) =
      inner ℝ (a - c) (ν a) * inner ℝ (b - a) (ν a) + inner ℝ (b - a) v_tan := by
    conv_lhs => rw [show a - c = inner ℝ (a - c) (ν a) • ν a + v_tan by simp [v_tan]]
    rw [inner_add_right, real_inner_smul_right]
  have hn_le : |inner ℝ (a - c) (ν a) * inner ℝ (b - a) (ν a)| ≤
      R_max * (‖b - a‖ ^ 2 / (2 * ρ₀)) := by
    rw [abs_mul]
    have h1 : |inner ℝ (a - c) (ν a)| ≤ R_max :=
      (abs_real_inner_le_norm (a - c) (ν a)).trans (by rw [hνa, mul_one]; exact hac_le)
    exact mul_le_mul h1 (abs_inner_sub_normal_le_of_touchingBall hopen hν hρ₀ ha hb)
      (abs_nonneg _) hR_pos
  have ht_le : |inner ℝ (b - a) v_tan| ≤ ‖b - a‖ * (K_perp * δ * R_max) :=
    (abs_real_inner_le_norm (b - a) v_tan).trans
      (mul_le_mul_of_nonneg_left hv_le (norm_nonneg _))
  have hinner_abs : |inner ℝ (b - a) (a - c)| ≤
      R_max * (‖b - a‖ ^ 2 / (2 * ρ₀)) + ‖b - a‖ * (K_perp * δ * R_max) := by
    rw [hdecomp]; exact (abs_add_le _ _).trans (add_le_add hn_le ht_le)
  rw [hident]
  calc |‖b - a‖ ^ 2 + 2 * inner ℝ (b - a) (a - c)|
      ≤ |‖b - a‖ ^ 2| + |2 * inner ℝ (b - a) (a - c)| := abs_add_le _ _
    _ = ‖b - a‖ ^ 2 + 2 * |inner ℝ (b - a) (a - c)| := by
        rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_pos two_pos]
    _ ≤ ‖b - a‖ ^ 2 +
          2 * (R_max * (‖b - a‖ ^ 2 / (2 * ρ₀)) + ‖b - a‖ * (K_perp * δ * R_max)) := by linarith
    _ = (1 + R_max / ρ₀) * ‖b - a‖ ^ 2 + (2 * K_perp * R_max * δ) * ‖b - a‖ := by
        field_simp [hρ₀_pos.ne']; ring

private lemma abs_norm_sub_sq_sub_le_of_hop {n : ℕ} {K_perp δ ρ₀ R_max : ℝ} {c z y : Euc[n + 1]}
    {Ω : Set Euc[n + 1]} {ν : Euc[n + 1] → Euc[n + 1]}
    (hopen : IsOpen Ω) (hν : IsOutwardUnitNormal Ω ν) (hρ₀ : HasTouchingBallCondition Ω ρ₀)
    (hKδ : 0 ≤ K_perp * δ) (hR_pos : 0 ≤ R_max)
    (hR_bd : ∀ p ∈ frontier Ω, ‖p - c‖ ≤ R_max)
    (horth : ∀ p ∈ frontier Ω, ∀ w : Euc[n + 1], inner ℝ (p - c) w = 0 →
      |inner ℝ (ν p) w| ≤ K_perp * δ * ‖w‖)
    (hz : z ∈ frontier Ω) (hy : y ∈ frontier Ω) (hdist : dist z y < ρ₀ / 8) :
    |‖y - c‖ ^ 2 - ‖z - c‖ ^ 2| ≤ 2 * K_perp * R_max * ρ₀ * δ := by
  have hρ₀_pos : 0 < ρ₀ := hρ₀.pos
  let u : Euc[n + 1] := ν z
  have hu : ‖u‖ = 1 := ((isOutwardUnitNormal_iff Ω ν).mp hν z hz).1
  obtain ⟨hin_z, hout_z⟩ := touchingBall_centers_of_isOutwardUnitNormal hν hρ₀ hz
  have hyz_norm : ‖y - z‖ < ρ₀ / 8 := by rwa [dist_comm, dist_eq_norm] at hdist
  let w : Euc[n + 1] := (y - z) - inner ℝ u (y - z) • u
  have hw_orth : inner ℝ u w = 0 := by
    simp [w, inner_sub_right, real_inner_smul_right, hu]
  have hw_orth' : inner ℝ w u = 0 := by rw [real_inner_comm, hw_orth]
  have hpyth_w : ‖y - z‖ ^ 2 = ‖w‖ ^ 2 + inner ℝ u (y - z) ^ 2 := by
    conv_lhs => rw [show y - z = w + inner ℝ u (y - z) • u by simp [w]]
    rw [norm_add_sq_real w (inner ℝ u (y - z) • u), norm_smul, Real.norm_eq_abs, hu, mul_one,
      sq_abs, real_inner_smul_right, hw_orth']
    ring
  have hw_lt : ‖w‖ < ρ₀ / 8 := by
    nlinarith [norm_nonneg w, norm_nonneg (y - z), sq_nonneg (inner ℝ u (y - z))]
  have hgraph_lip : ∀ (v₁ v₂ : Euc[n + 1]) (s₁ s₂ : ℝ),
      inner ℝ u v₁ = 0 → inner ℝ u v₂ = 0 → ‖v₁‖ < ρ₀ / 8 → ‖v₂‖ < ρ₀ / 8 →
      |s₁| ≤ ρ₀ / 4 → |s₂| ≤ ρ₀ / 4 →
      z + v₁ + s₁ • u ∈ frontier Ω → z + v₂ + s₂ • u ∈ frontier Ω →
      |s₂ - s₁| ≤ (3 / 2 : ℝ) * ‖v₂ - v₁‖ := by
    intro v₁ v₂ s₁ s₂ hv₁u hv₂u hv₁ hv₂ hs₁ hs₂ hp₁ hp₂
    let p₁ := z + v₁ + s₁ • u
    let p₂ := z + v₂ + s₂ • u
    have hnorm_p : ∀ (v : Euc[n + 1]) (s : ℝ), inner ℝ u v = 0 → ‖v‖ < ρ₀ / 8 →
        |s| ≤ ρ₀ / 4 → z + v + s • u ∈ frontier Ω → ‖(z + v + s • u) - z‖ < ρ₀ / 5 := by
      intro v s hvu hv hs hp
      have hvu' : inner ℝ v u = 0 := by rw [real_inner_comm, hvu]
      have hsub : (z + v + s • u) - z = v + s • u := by abel
      have hsq : ‖(z + v + s • u) - z‖ ^ 2 = ‖v‖ ^ 2 + s ^ 2 := by
        rw [hsub, norm_add_sq_real v (s • u), norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs,
          real_inner_smul_right, hvu']
        ring
      have hinner : inner ℝ ((z + v + s • u) - z) u = s := by
        rw [hsub, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow,
          mul_one, hvu', zero_add]
      have hb := (le_div_iff₀ (by positivity : 0 < 2 * ρ₀)).mp
        (abs_inner_sub_normal_le_of_touchingBall hopen hν hρ₀ hz hp)
      rw [show ν z = u from rfl, hinner, hsq] at hb
      have hs_lt : |s| < ρ₀ / 8 := by
        have hv_sq : ‖v‖ ^ 2 < (ρ₀ / 8) ^ 2 := pow_lt_pow_left₀ hv (norm_nonneg v) two_ne_zero
        have hs_sq_le : s ^ 2 ≤ (ρ₀ / 4) * |s| := by
          rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right hs (abs_nonneg s)
        nlinarith [hρ₀_pos, sq_pos_of_pos hρ₀_pos]
      have hs_sq : s ^ 2 < (ρ₀ / 8) ^ 2 := by
        simpa [sq_abs] using pow_lt_pow_left₀ hs_lt (abs_nonneg s) two_ne_zero
      have hv_sq : ‖v‖ ^ 2 < (ρ₀ / 8) ^ 2 := pow_lt_pow_left₀ hv (norm_nonneg v) two_ne_zero
      nlinarith [norm_nonneg ((z + v + s • u) - z)]
    have hp₁z : ‖p₁ - z‖ < ρ₀ / 5 := hnorm_p v₁ s₁ hv₁u hv₁ hs₁ hp₁
    have hp₂z : ‖p₂ - z‖ < ρ₀ / 5 := hnorm_p v₂ s₂ hv₂u hv₂ hs₂ hp₂
    have hp₂₁_lt : ‖p₂ - p₁‖ < (2 / 5 : ℝ) * ρ₀ := by
      have htri : ‖p₂ - p₁‖ ≤ ‖p₂ - z‖ + ‖p₁ - z‖ := by
        calc ‖p₂ - p₁‖ = ‖(p₂ - z) - (p₁ - z)‖ := by abel_nf
          _ ≤ ‖p₂ - z‖ + ‖p₁ - z‖ := norm_sub_le _ _
      linarith
    have hv₁u' : inner ℝ v₁ u = 0 := by rw [real_inner_comm, hv₁u]
    have hv₂u' : inner ℝ v₂ u = 0 := by rw [real_inner_comm, hv₂u]
    have hinner_diff : inner ℝ (p₂ - p₁) u = s₂ - s₁ := by
      have hsub : p₂ - p₁ = (v₂ - v₁) + (s₂ - s₁) • u := by dsimp [p₁, p₂]; module
      rw [hsub, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hu, one_pow, mul_one, hv₂u', hv₁u', sub_zero, zero_add]
    have hν_diff : ‖ν p₁ - u‖ ≤ 2 / 5 := by
      have h1 := norm_normal_sub_le_of_touchingBall hopen hν hρ₀ hp₁ hz
      have h2 : (2 / ρ₀) * ‖p₁ - z‖ ≤ (2 / ρ₀) * (ρ₀ / 5) :=
        mul_le_mul_of_nonneg_left hp₁z.le (by positivity)
      have h3 : (2 / ρ₀) * (ρ₀ / 5) = 2 / 5 := by field_simp [hρ₀_pos.ne']
      linarith
    have hs_diff : |s₂ - s₁| ≤ (3 / 5 : ℝ) * ‖p₂ - p₁‖ := by
      rw [← hinner_diff, show inner ℝ (p₂ - p₁) u =
        inner ℝ (p₂ - p₁) (ν p₁) + inner ℝ (p₂ - p₁) (u - ν p₁) by
          rw [← inner_add_right]; simp]
      have h1 : |inner ℝ (p₂ - p₁) (ν p₁)| ≤ (1 / 5 : ℝ) * ‖p₂ - p₁‖ := by
        have hb := abs_inner_sub_normal_le_of_touchingBall hopen hν hρ₀ hp₁ hp₂
        have hq : ‖p₂ - p₁‖ ^ 2 / (2 * ρ₀) ≤ ((2 / 5 : ℝ) * ρ₀) * ‖p₂ - p₁‖ / (2 * ρ₀) := by
          rw [sq]; exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hp₂₁_lt.le (norm_nonneg _)) (by positivity)
        have hsimp : ((2 / 5 : ℝ) * ρ₀) * ‖p₂ - p₁‖ / (2 * ρ₀) = (1 / 5 : ℝ) * ‖p₂ - p₁‖ := by
          field_simp [hρ₀_pos.ne']
        exact hb.trans (hq.trans_eq hsimp)
      have h2 : |inner ℝ (p₂ - p₁) (u - ν p₁)| ≤ (2 / 5 : ℝ) * ‖p₂ - p₁‖ := by
        calc |inner ℝ (p₂ - p₁) (u - ν p₁)|
            ≤ ‖p₂ - p₁‖ * ‖u - ν p₁‖ := abs_real_inner_le_norm _ _
          _ = ‖u - ν p₁‖ * ‖p₂ - p₁‖ := mul_comm _ _
          _ ≤ (2 / 5 : ℝ) * ‖p₂ - p₁‖ := by
              rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right hν_diff (norm_nonneg _)
      exact (abs_add_le _ _).trans (by linarith)
    have hp_tri : ‖p₂ - p₁‖ ≤ ‖v₂ - v₁‖ + |s₂ - s₁| := by
      rw [show p₂ - p₁ = (v₂ - v₁) + (s₂ - s₁) • u by dsimp [p₁, p₂]; module]
      exact (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs, hu, mul_one])
    linarith
  have hex : ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ s ∈ Icc (-(ρ₀ / 4)) (ρ₀ / 4), z + (t • w) + s • u ∈ frontier Ω := by
    intro t ht
    have htw_lt : ‖t • w‖ < ρ₀ / 8 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      nlinarith [ht.2, norm_nonneg w]
    have htw_orth' : inner ℝ (t • w) u = 0 := by rw [real_inner_smul_left, hw_orth', mul_zero]
    let L : ℝ → Euc[n + 1] := fun s ↦ z + (t • w) + s • u
    have hL_cont : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
    have hL_neg : L (-(ρ₀ / 4)) ∈ Ω := hin_z <| by
      rw [mem_ball, dist_eq_norm,
        show L (-(ρ₀ / 4)) - (z - ρ₀ • u) = (t • w) + (3 * ρ₀ / 4) • u by dsimp [L]; module]
      have hsq : ‖(t • w) + (3 * ρ₀ / 4) • u‖ ^ 2 < ρ₀ ^ 2 := by
        rw [norm_add_sq_real (t • w) ((3 * ρ₀ / 4) • u), norm_smul (3 * ρ₀ / 4) u,
          Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 3 * ρ₀ / 4), hu, mul_one,
          real_inner_smul_right, htw_orth', mul_zero, mul_zero, add_zero]
        have h1 : ‖t • w‖ ^ 2 < (ρ₀ / 8) ^ 2 :=
          pow_lt_pow_left₀ htw_lt (norm_nonneg _) two_ne_zero
        nlinarith
      nlinarith [norm_nonneg ((t • w) + (3 * ρ₀ / 4) • u)]
    have hL_pos : L (ρ₀ / 4) ∉ Ω := fun hmem ↦ by
      have hball : L (ρ₀ / 4) ∈ ball (z + ρ₀ • u) ρ₀ := by
        rw [mem_ball, dist_eq_norm,
          show L (ρ₀ / 4) - (z + ρ₀ • u) = (t • w) - (3 * ρ₀ / 4) • u by dsimp [L]; module]
        have hsq : ‖(t • w) - (3 * ρ₀ / 4) • u‖ ^ 2 < ρ₀ ^ 2 := by
          rw [norm_sub_sq_real (t • w) ((3 * ρ₀ / 4) • u), norm_smul (3 * ρ₀ / 4) u,
            Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 3 * ρ₀ / 4), hu, mul_one,
            real_inner_smul_right, htw_orth', mul_zero, mul_zero, sub_zero]
          have h1 : ‖t • w‖ ^ 2 < (ρ₀ / 8) ^ 2 :=
            pow_lt_pow_left₀ htw_lt (norm_nonneg _) two_ne_zero
          nlinarith
        nlinarith [norm_nonneg ((t • w) - (3 * ρ₀ / 4) • u)]
      exact Set.disjoint_left.mp hout_z hball (subset_closure hmem)
    have hnot_disj : ¬ Disjoint (L '' Icc (-(ρ₀ / 4)) (ρ₀ / 4)) (frontier Ω) := fun hdisj ↦
      hL_pos (subset_of_isPreconnected_disjoint_frontier_open hopen
        ((convex_Icc _ _).isPreconnected.image L hL_cont.continuousOn) hdisj
        ⟨L (-(ρ₀ / 4)), ⟨-(ρ₀ / 4), ⟨le_rfl, by linarith⟩, rfl⟩, hL_neg⟩
        ⟨ρ₀ / 4, ⟨by linarith, le_rfl⟩, rfl⟩)
    rcases Set.not_disjoint_iff.mp hnot_disj with ⟨_, ⟨s, hs, rfl⟩, hs_fr⟩
    exact ⟨s, hs, hs_fr⟩
  classical
  let σ : ℝ → ℝ := fun t ↦ if ht : t ∈ Icc (0 : ℝ) 1 then Classical.choose (hex t ht) else 0
  let γ : ℝ → Euc[n + 1] := fun t ↦ z + (t • w) + σ t • u
  have hσ_spec : ∀ t (ht : t ∈ Icc (0 : ℝ) 1),
      |σ t| ≤ ρ₀ / 4 ∧ γ t ∈ frontier Ω := fun t ht ↦ by
    have h := Classical.choose_spec (hex t ht)
    have hσ_eq : σ t = Classical.choose (hex t ht) := by simp only [σ, ht, ↓reduceDIte]
    exact ⟨abs_le.mpr (hσ_eq ▸ h.1), by dsimp only [γ]; rw [hσ_eq]; exact h.2⟩
  have hγ0 : γ 0 = z := by
    have ht0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h0 := hgraph_lip 0 0 0 (σ 0) (inner_zero_right u) (inner_zero_right u)
      (by simpa using div_pos hρ₀_pos (by norm_num : (0 : ℝ) < 8))
      (by simpa using div_pos hρ₀_pos (by norm_num : (0 : ℝ) < 8))
      (by rw [abs_zero]; positivity) (hσ_spec 0 ht0).1 (by simpa using hz)
      (by simpa [γ] using (hσ_spec 0 ht0).2)
    have hσ0 : σ 0 = 0 := by
      rw [sub_self, norm_zero, mul_zero, sub_zero] at h0
      exact abs_nonpos_iff.mp h0
    simp [γ, hσ0]
  have hγ1 : γ 1 = y := by
    have ht1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    let sy := inner ℝ u (y - z)
    have hsy_le : |sy| ≤ ρ₀ / 4 := by
      have h1 : |sy| ≤ ‖y - z‖ := by simpa [sy, hu] using abs_real_inner_le_norm u (y - z)
      linarith
    have hy_eq : z + w + sy • u = y := by dsimp [w, sy]; abel
    have h1 := hgraph_lip w w sy (σ 1) hw_orth hw_orth hw_lt hw_lt hsy_le
      (hσ_spec 1 ht1).1 (hy_eq.symm ▸ hy) (by simpa [γ] using (hσ_spec 1 ht1).2)
    have hσ1 : σ 1 = sy := by
      rw [sub_self, norm_zero, mul_zero] at h1
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h1)
    dsimp [γ]; rw [one_smul, hσ1, hy_eq]
  have hγ_lip : ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
      ‖γ t₂ - γ t₁‖ ≤ ρ₀ * |t₂ - t₁| := by
    intro t₁ ht₁ t₂ ht₂
    have htw₁_lt : ‖t₁ • w‖ < ρ₀ / 8 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₁.1]; nlinarith [ht₁.2, norm_nonneg w]
    have htw₂_lt : ‖t₂ • w‖ < ρ₀ / 8 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₂.1]; nlinarith [ht₂.2, norm_nonneg w]
    have hs := hgraph_lip (t₁ • w) (t₂ • w) (σ t₁) (σ t₂)
      (by rw [real_inner_smul_right, hw_orth, mul_zero])
      (by rw [real_inner_smul_right, hw_orth, mul_zero])
      htw₁_lt htw₂_lt (hσ_spec t₁ ht₁).1 (hσ_spec t₂ ht₂).1
      (hσ_spec t₁ ht₁).2 (hσ_spec t₂ ht₂).2
    rw [show t₂ • w - t₁ • w = (t₂ - t₁) • w from (sub_smul t₂ t₁ w).symm, norm_smul,
      Real.norm_eq_abs] at hs
    have htri : ‖γ t₂ - γ t₁‖ ≤ |t₂ - t₁| * ‖w‖ + |σ t₂ - σ t₁| := by
      rw [show γ t₂ - γ t₁ = (t₂ - t₁) • w + (σ t₂ - σ t₁) • u by dsimp [γ]; module]
      exact (norm_add_le _ _).trans_eq
        (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu, mul_one])
    have hw_bd : (5 / 2 : ℝ) * ‖w‖ * |t₂ - t₁| ≤ ρ₀ * |t₂ - t₁| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    linarith
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  let A : ℝ := (1 + R_max / ρ₀) * ρ₀ ^ 2
  have hA_pos : 0 < A := by positivity
  let M : ℕ := Nat.floor (A / η) + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hA_div_lt : A / (M : ℝ) < η := by
    rw [div_lt_iff₀ hM_pos]
    have hgt : A / η < (M : ℝ) := by
      dsimp [M]; push_cast; exact Nat.lt_floor_add_one (A / η)
    nlinarith [mul_lt_mul_of_pos_right hgt hη, div_mul_cancel₀ A hη.ne']
  let f : ℕ → ℝ := fun k ↦ ‖γ ((k : ℝ) / (M : ℝ)) - c‖ ^ 2
  have hf0 : f 0 = ‖z - c‖ ^ 2 := by simp [f, hγ0]
  have hfM : f M = ‖y - c‖ ^ 2 := by simp [f, hM_pos.ne', hγ1]
  have hstep_f : ∀ k ∈ Finset.range M,
      |f (k + 1) - f k| ≤
        (1 + R_max / ρ₀) * (ρ₀ / (M : ℝ)) ^ 2 +
          (2 * K_perp * R_max * δ) * (ρ₀ / (M : ℝ)) := by
    intro k hk
    have hkM : k < M := Finset.mem_range.mp hk
    let t₁ : ℝ := (k : ℝ) / (M : ℝ)
    let t₂ : ℝ := ((k + 1 : ℕ) : ℝ) / (M : ℝ)
    have ht₁ : t₁ ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast hkM.le)⟩
    have ht₂ : t₂ ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast hkM)⟩
    have hd_γ : ‖γ t₂ - γ t₁‖ ≤ ρ₀ / (M : ℝ) := by
      have hdiff : t₂ - t₁ = 1 / (M : ℝ) := by dsimp [t₁, t₂]; push_cast; ring
      have hlip := hγ_lip t₁ ht₁ t₂ ht₂
      rw [hdiff, abs_of_pos (by positivity)] at hlip
      simpa [div_eq_mul_inv] using hlip
    have hst := abs_norm_sub_sq_step_le hopen hν hρ₀ hKδ hR_pos hR_bd horth
      (hσ_spec t₁ ht₁).2 (hσ_spec t₂ ht₂).2
    exact hst.trans (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd_γ 2) (by positivity))
      (mul_le_mul_of_nonneg_left hd_γ (by nlinarith)))
  have hsum := (abs_sub_le_sum_range f M).trans (Finset.sum_le_sum hstep_f)
  rw [hfM, hf0, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hsimp : (M : ℝ) * ((1 + R_max / ρ₀) * (ρ₀ / (M : ℝ)) ^ 2 +
      (2 * K_perp * R_max * δ) * (ρ₀ / (M : ℝ))) =
      2 * K_perp * R_max * ρ₀ * δ + A / (M : ℝ) := by
    dsimp [A]; field_simp [hM_pos.ne']; ring
  linarith

/-! ### 2. Radial-Graph `C^1` Hypersurface Diffeomorphism and Tangential Gradient Bound -/

private theorem exists_ray_frontier {n : ℕ} {c u : Euc[n + 1]} {r R : ℝ} {Ω : Set Euc[n + 1]}
    (hr : 0 < r) (hrR : r ≤ R) (hsub : ball c r ⊆ Ω) (hsup : Ω ⊆ ball c R)
    (hu : ‖u‖ = 1) : ∃ t ∈ Icc r R, c + t • u ∈ frontier Ω := by
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) R | c + t • u ∈ Ω}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hr.le.trans hrR⟩, hsub (by simpa [mem_ball] using hr)⟩
  have hba : BddAbove S := ⟨R, fun _ ht ↦ ht.1.2⟩
  set t₀ : ℝ := sSup S
  have ht₀_le : t₀ ≤ R := csSup_le ⟨0, h0S⟩ fun _ ht ↦ ht.1.2
  have hr_le : r ≤ t₀ := by
    refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
    set t : ℝ := max 0 a
    have ht_nonneg : 0 ≤ t := le_max_left 0 a
    have ht_lt : t < r := max_lt hr ha
    have htS : t ∈ S := ⟨⟨ht_nonneg, ht_lt.le.trans hrR⟩, hsub (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht_nonneg, hu, mul_one]; exact ht_lt)⟩
    exact (le_max_right 0 a).trans (le_csSup hba htS)
  refine ⟨t₀, ⟨hr_le, ht₀_le⟩, Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, fun hint ↦ ?_⟩
  · obtain ⟨t, htS, hlt⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ (sub_lt_self t₀ hε)
    have htle : t ≤ t₀ := le_csSup hba htS
    refine ⟨c + t • u, htS.2, ?_⟩
    rw [dist_eq_norm, show c + t₀ • u - (c + t • u) = (t₀ - t) • u by module, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr htle), hu, mul_one]
    linarith
  · obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (c + t₀ • u) hint
    rcases eq_or_lt_of_le ht₀_le with hEq | hLt
    · have hmem : c + R • u ∈ ball c R := hsup (interior_subset (hEq ▸ hint))
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (hr.trans_le hrR), hu, mul_one] at hmem
      exact lt_irrefl R hmem
    · set δ : ℝ := min (ε / 2) ((R - t₀) / 2)
      have hδpos : 0 < δ := lt_min (half_pos hεpos) (half_pos (sub_pos.mpr hLt))
      have htS : t₀ + δ ∈ S :=
        ⟨⟨by linarith, by linarith [min_le_right (ε / 2) ((R - t₀) / 2)]⟩,
          interior_subset (hball (by
            rw [mem_ball, dist_eq_norm, show c + (t₀ + δ) • u - (c + t₀ • u) = δ • u by module,
              norm_smul, Real.norm_eq_abs, abs_of_pos hδpos, hu, mul_one]
            linarith [min_le_left (ε / 2) ((R - t₀) / 2)]))⟩
      linarith [le_csSup hba htS]

private lemma exists_radial_graph_diffeo {n : ℕ} {K_perp C_rad δ ρ₀ r R : ℝ}
    {c : Euc[n + 1]} {Ω : Set Euc[n + 1]} {ν : Euc[n + 1] → Euc[n + 1]}
    (hopen : IsOpen Ω) (hν : IsOutwardUnitNormal Ω ν) (hρ₀ : HasTouchingBallCondition Ω ρ₀)
    (_hKδ : 0 ≤ K_perp * δ) (hr : 0 < r) (hrR : r ≤ R)
    (hsub : ball c r ⊆ Ω) (hsup : Ω ⊆ ball c R)
    (hRr_osc : R - r ≤ C_rad * δ) (hRr_ρ₀ : R - r ≤ ρ₀ / 2) (_hr_ge : ρ₀ / 2 ≤ r)
    (horth : ∀ y ∈ frontier Ω, ∀ w : Euc[n + 1], inner ℝ (y - c) w = 0 →
      |inner ℝ (ν y) w| ≤ K_perp * δ * ‖w‖)
    (hrad_ν : ∀ y ∈ frontier Ω, ‖ν y - ‖y - c‖⁻¹ • (y - c)‖ ≤ 1 / 4) :
    ∃ Ψ : Euc[n + 1] → ℝ,
      (∃ W : Set Euc[n + 1], IsOpen W ∧ sphere c r ⊆ W ∧ ContDiffOn ℝ 1 Ψ W) ∧
      IsHypersurfaceDiffeo 1 (sphere c r) (frontier Ω)
        (fun x ↦ x + Ψ x • (r⁻¹ • (x - c))) ∧
      ∀ x ∈ sphere c r,
        |Ψ x| + ‖tangentialGrad (fun y ↦ r⁻¹ • (y - c)) Ψ x‖ ≤
          (C_rad + 4 * K_perp) * δ := by
  have hρ₀_pos : 0 < ρ₀ := hρ₀.pos
  let W : Set Euc[n + 1] := {c}ᶜ
  have hW_open : IsOpen W := isClosed_singleton.isOpen_compl
  have hsp_W : sphere c r ⊆ W := fun x hx hxc ↦ by
    rw [mem_singleton_iff] at hxc
    rw [hxc, mem_sphere, dist_self] at hx; linarith
  have hfr_ann : ∀ y ∈ frontier Ω, r ≤ ‖y - c‖ ∧ ‖y - c‖ ≤ R := fun y hy ↦ by
    have hcl : y ∈ closedBall c R :=
      closure_ball_subset_closedBall (closure_mono hsup hy.1)
    have hnb : y ∉ ball c r := fun hyr ↦
      hy.2 (interior_maximal hsub isOpen_ball hyr)
    exact ⟨le_of_not_gt (by simpa [mem_ball, dist_eq_norm] using hnb),
      by simpa [mem_closedBall, dist_eq_norm] using hcl⟩
  have hfr_W : frontier Ω ⊆ W := fun y hy hyc ↦ by
    rw [mem_singleton_iff] at hyc
    have h := (hfr_ann y hy).1; rw [hyc, sub_self, norm_zero] at h; linarith
  let u_ray : Euc[n + 1] → Euc[n + 1] := fun z ↦ ‖z - c‖⁻¹ • (z - c)
  have hu_unit : ∀ z ∈ W, ‖u_ray z‖ = 1 := fun z hz ↦
    norm_inv_norm_smul_eq_one (sub_ne_zero.mpr (mem_compl_singleton_iff.mp hz))
  have hu_cd_at : ∀ z₀ ∈ W, ContDiffAt ℝ 2 u_ray z₀ := fun z₀ hz₀ ↦ by
    have hsub_z : ContDiffAt ℝ 2 (fun z : Euc[n + 1] ↦ z - c) z₀ :=
      contDiffAt_id.sub contDiffAt_const
    have hne : z₀ - c ≠ 0 := sub_ne_zero.mpr (mem_compl_singleton_iff.mp hz₀)
    exact ((hsub_z.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hsub_z
  have hray_uniq : ∀ (u : Euc[n + 1]) (t₁ t₂ : ℝ), ‖u‖ = 1 → 0 < t₁ → 0 < t₂ →
      c + t₁ • u ∈ frontier Ω → c + t₂ • u ∈ frontier Ω → t₁ = t₂ := by
    intro u t₁ t₂ hu ht₁ ht₂ hy₁ hy₂
    let y₁ := c + t₁ • u
    let y₂ := c + t₂ • u
    have hy₁c : y₁ - c = t₁ • u := add_sub_cancel_left c (t₁ • u)
    have hy₂c : y₂ - c = t₂ • u := add_sub_cancel_left c (t₂ • u)
    have ht₁_ann : r ≤ t₁ ∧ t₁ ≤ R := by
      have h := hfr_ann y₁ hy₁
      rwa [hy₁c, norm_smul, Real.norm_eq_abs, abs_of_pos ht₁, hu, mul_one] at h
    have ht₂_ann : r ≤ t₂ ∧ t₂ ≤ R := by
      have h := hfr_ann y₂ hy₂
      rwa [hy₂c, norm_smul, Real.norm_eq_abs, abs_of_pos ht₂, hu, mul_one] at h
    have hdiff_le : |t₂ - t₁| ≤ ρ₀ / 2 := by
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have hu_y₁ : ‖y₁ - c‖⁻¹ • (y₁ - c) = u := by
      rw [hy₁c, norm_smul, Real.norm_eq_abs, abs_of_pos ht₁, hu, mul_one, smul_smul,
        inv_mul_cancel₀ ht₁.ne', one_smul]
    have hνu_ge : 3 / 4 ≤ inner ℝ u (ν y₁) := by
      have h1 := hrad_ν y₁ hy₁
      rw [hu_y₁] at h1
      have h2 : |inner ℝ u (u - ν y₁)| ≤ 1 / 4 :=
        (abs_real_inner_le_norm u (u - ν y₁)).trans (by rw [hu, one_mul, norm_sub_rev]; exact h1)
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hu, one_pow] at h2
      linarith [(abs_le.mp h2).2]
    have hb := abs_inner_sub_normal_le_of_touchingBall hopen hν hρ₀ hy₁ hy₂
    have hy₂₁ : y₂ - y₁ = (t₂ - t₁) • u := by dsimp [y₁, y₂]; module
    rw [hy₂₁, real_inner_smul_left, abs_mul, abs_of_pos (by linarith : 0 < inner ℝ u (ν y₁)),
      norm_smul, Real.norm_eq_abs, hu, mul_one] at hb
    have h34 : (3 / 4 : ℝ) * |t₂ - t₁| ≤ (1 / 4 : ℝ) * |t₂ - t₁| := by
      calc (3 / 4 : ℝ) * |t₂ - t₁|
          ≤ |t₂ - t₁| * inner ℝ u (ν y₁) := by nlinarith [abs_nonneg (t₂ - t₁)]
        _ ≤ |t₂ - t₁| ^ 2 / (2 * ρ₀) := hb
        _ ≤ ((ρ₀ / 2) * |t₂ - t₁|) / (2 * ρ₀) := by
            rw [sq]; exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hdiff_le (abs_nonneg _)) (by positivity)
        _ = (1 / 4 : ℝ) * |t₂ - t₁| := by field_simp [hρ₀_pos.ne']; ring
    exact (sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith))).symm
  classical
  let τ : Euc[n + 1] → ℝ := fun z ↦
    if hz : z ∈ W then Classical.choose (exists_ray_frontier hr hrR hsub hsup (hu_unit z hz)) else r
  let Ψ : Euc[n + 1] → ℝ := fun z ↦ τ z - r
  have hτ_spec : ∀ z ∈ W, τ z ∈ Icc r R ∧ c + τ z • u_ray z ∈ frontier Ω := fun z hz ↦ by
    simpa only [τ, hz, ↓reduceDIte] using
      Classical.choose_spec (exists_ray_frontier hr hrR hsub hsup (hu_unit z hz))
  have hτ_cd_at : ∀ z₀ ∈ W, ContDiffAt ℝ 1 τ z₀ := fun z₀ hz₀ ↦ by
    let t₀ := τ z₀
    have ht₀_pos : 0 < t₀ := hr.trans_le (hτ_spec z₀ hz₀).1.1
    let y₀ := c + t₀ • u_ray z₀
    have hy₀_fr : y₀ ∈ frontier Ω := (hτ_spec z₀ hz₀).2
    rcases (isOutwardUnitNormal_iff Ω ν).mp hν y₀ hy₀_fr with
      ⟨-, U, hU, hy₀U, φ, hφcd, -, hφfr, hg_ne, hνy₀⟩
    let p₀ : Euc[n + 1] × ℝ := (z₀, t₀)
    let γ_map : Euc[n + 1] × ℝ → Euc[n + 1] := fun p ↦ c + p.2 • u_ray p.1
    have hγ_p₀ : γ_map p₀ = y₀ := rfl
    have hu_fst : ContDiffAt ℝ 2 (fun p : Euc[n + 1] × ℝ ↦ u_ray p.1) p₀ :=
      ContDiffAt.comp (g := u_ray) (f := Prod.fst) p₀ (hu_cd_at z₀ hz₀) contDiffAt_fst
    have hγ_cd : ContDiffAt ℝ 2 γ_map p₀ :=
      contDiffAt_const.add (contDiffAt_snd.smul hu_fst)
    let ψ : Euc[n + 1] × ℝ → ℝ := fun p ↦ φ (γ_map p)
    have hψ_cd : ContDiffAt ℝ 2 ψ p₀ :=
      (hφcd.contDiffAt (hU.mem_nhds (hγ_p₀ ▸ hy₀U))).comp p₀ hγ_cd
    let Dψ : (Euc[n + 1] × ℝ) →L[ℝ] ℝ := fderiv ℝ ψ p₀
    have hψ_fd : HasFDerivAt ψ Dψ p₀ := (hψ_cd.differentiableAt (by norm_num)).hasFDerivAt
    let L : Euc[n + 1] →L[ℝ] ℝ := Dψ.comp (ContinuousLinearMap.inl ℝ Euc[n + 1] ℝ)
    let a : ℝ := Dψ (0, 1)
    have ha_ne : a ≠ 0 := by
      have hpair_fd : HasFDerivAt (fun t : ℝ ↦ (z₀, t))
          ((0 : ℝ →L[ℝ] Euc[n + 1]).prod (ContinuousLinearMap.id ℝ ℝ)) t₀ :=
        (hasFDerivAt_const z₀ t₀).prodMk (hasFDerivAt_id t₀)
      have hd1 : HasDerivAt (fun t : ℝ ↦ ψ (z₀, t)) a t₀ := by
        have hc : HasDerivAt (ψ ∘ fun t : ℝ ↦ (z₀, t)) a t₀ :=
          (hψ_fd.comp t₀ hpair_fd).hasDerivAt.congr_deriv rfl
        exact hc
      have hfd_φ : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ y₀)) y₀ :=
        hasGradientAt_iff_hasFDerivAt.mp
          (((hφcd.contDiffAt (hU.mem_nhds hy₀U)).differentiableAt (by norm_num)).hasGradientAt)
      have hd_ray : HasDerivAt (fun t : ℝ ↦ c + t • u_ray z₀) (u_ray z₀) t₀ :=
        (((hasDerivAt_id t₀).smul_const (u_ray z₀)).const_add c).congr_deriv (one_smul ℝ _)
      have hd2 : HasDerivAt (fun t : ℝ ↦ ψ (z₀, t)) (inner ℝ (gradient φ y₀) (u_ray z₀)) t₀ :=
        (hfd_φ.comp_hasDerivAt t₀ hd_ray).congr_deriv InnerProductSpace.toDual_apply_apply
      have ha_eq : a = inner ℝ (gradient φ y₀) (u_ray z₀) := hd1.unique hd2
      have hg_pos : 0 < ‖gradient φ y₀‖ := norm_pos_iff.mpr hg_ne
      have hg_eq : gradient φ y₀ = ‖gradient φ y₀‖ • ν y₀ := by
        rw [hνy₀, smul_smul, mul_inv_cancel₀ hg_pos.ne', one_smul]
      have hu_y₀ : ‖y₀ - c‖⁻¹ • (y₀ - c) = u_ray z₀ := by
        have hy₀c : y₀ - c = t₀ • u_ray z₀ := add_sub_cancel_left c _
        rw [hy₀c, norm_smul, Real.norm_eq_abs, abs_of_pos ht₀_pos, hu_unit z₀ hz₀, mul_one,
          smul_smul, inv_mul_cancel₀ ht₀_pos.ne', one_smul]
      have hνu_pos : 0 < inner ℝ (ν y₀) (u_ray z₀) := by
        have h1 := hrad_ν y₀ hy₀_fr; rw [hu_y₀] at h1
        have h2 : |inner ℝ (u_ray z₀) (u_ray z₀ - ν y₀)| ≤ 1 / 4 :=
          (abs_real_inner_le_norm _ _).trans
            (by rw [hu_unit z₀ hz₀, one_mul, norm_sub_rev]; exact h1)
        rw [inner_sub_right, real_inner_self_eq_norm_sq, hu_unit z₀ hz₀, one_pow,
          real_inner_comm (ν y₀) (u_ray z₀)] at h2
        linarith [(abs_le.mp h2).2]
      rw [ha_eq, hg_eq, real_inner_smul_left]
      exact (mul_pos hg_pos hνu_pos).ne'
    have hDψ_apply : ∀ p : Euc[n + 1] × ℝ, Dψ p = L p.1 + p.2 * a := fun p ↦ by
      have hp_eq : p = ContinuousLinearMap.inl ℝ Euc[n + 1] ℝ p.1 + p.2 • (0, 1) := by
        ext <;> simp
      conv_lhs => rw [hp_eq]
      rw [map_add, map_smul, smul_eq_mul]; rfl
    let A_map : (Euc[n + 1] × ℝ) →L[ℝ] (Euc[n + 1] × ℝ) :=
      (ContinuousLinearMap.fst ℝ Euc[n + 1] ℝ).prod Dψ
    let B_map : (Euc[n + 1] × ℝ) →L[ℝ] (Euc[n + 1] × ℝ) :=
      (ContinuousLinearMap.fst ℝ Euc[n + 1] ℝ).prod
        (a⁻¹ • (ContinuousLinearMap.snd ℝ Euc[n + 1] ℝ -
          L.comp (ContinuousLinearMap.fst ℝ Euc[n + 1] ℝ)))
    have hAB : A_map.toLinearMap.comp B_map.toLinearMap = LinearMap.id :=
      LinearMap.ext fun p ↦ Prod.ext rfl (by
        change Dψ (p.1, a⁻¹ * (p.2 - L p.1)) = p.2
        rw [hDψ_apply]; dsimp only
        field_simp [ha_ne]; ring)
    have hBA : B_map.toLinearMap.comp A_map.toLinearMap = LinearMap.id :=
      LinearMap.ext fun p ↦ Prod.ext rfl (by
        change a⁻¹ * (Dψ p - L p.1) = p.2
        rw [hDψ_apply, add_sub_cancel_left]
        field_simp [ha_ne])
    let f' : (Euc[n + 1] × ℝ) ≃L[ℝ] (Euc[n + 1] × ℝ) :=
      { toLinearEquiv := LinearEquiv.ofLinearMap A_map.toLinearMap B_map.toLinearMap hAB hBA
        continuous_toFun := A_map.continuous
        continuous_invFun := B_map.continuous }
    let Φ : Euc[n + 1] × ℝ → Euc[n + 1] × ℝ := fun p ↦ (p.1, ψ p)
    have hΦ_cd1 : ContDiffAt ℝ 1 Φ p₀ := (contDiffAt_fst.prodMk hψ_cd).of_le (by norm_num)
    have hΦ_fd : HasFDerivAt Φ (f' : (Euc[n + 1] × ℝ) →L[ℝ] (Euc[n + 1] × ℝ)) p₀ := by
      have h : (f' : (Euc[n + 1] × ℝ) →L[ℝ] (Euc[n + 1] × ℝ)) = A_map :=
        ContinuousLinearMap.ext fun _ ↦ rfl
      rw [h]; exact hasFDerivAt_fst.prodMk hψ_fd
    have hΦ_p₀ : Φ p₀ = (z₀, 0) := Prod.ext rfl ((hφfr y₀ hy₀U).mp hy₀_fr)
    let Φ_inv := hΦ_cd1.localInverse hΦ_fd one_ne_zero
    have hinv_cd : ContDiffAt ℝ 1 Φ_inv (z₀, 0) :=
      hΦ_p₀ ▸ hΦ_cd1.to_localInverse hΦ_fd one_ne_zero
    let τ_loc : Euc[n + 1] → ℝ := fun z ↦ (Φ_inv (z, 0)).2
    have hsec_cd : ContDiffAt ℝ 1 (fun z : Euc[n + 1] ↦ Φ_inv (z, 0)) z₀ :=
      hinv_cd.comp z₀ (contDiffAt_id.prodMk contDiffAt_const)
    have hτ_loc_cd : ContDiffAt ℝ 1 τ_loc z₀ := contDiffAt_snd.comp z₀ hsec_cd
    have hinv_p₀ : Φ_inv (z₀, 0) = p₀ :=
      hΦ_p₀ ▸ hΦ_cd1.localInverse_apply_image hΦ_fd one_ne_zero
    have hright : ∀ᶠ z in 𝓝 z₀, Φ (Φ_inv (z, 0)) = (z, 0) :=
      (continuousAt_id.prodMk (continuousAt_const (y := (0 : ℝ)))).eventually
        (hΦ_p₀ ▸ (hΦ_cd1.hasStrictFDerivAt hΦ_fd one_ne_zero).eventually_right_inverse)
    have hτ_loc_z₀ : τ_loc z₀ = t₀ := congrArg Prod.snd hinv_p₀
    have hγ_sec_cd : ContDiffAt ℝ 1 (fun z : Euc[n + 1] ↦ γ_map (Φ_inv (z, 0))) z₀ :=
      ContDiffAt.comp (g := γ_map) (f := fun z ↦ Φ_inv (z, 0)) z₀
        (hinv_p₀.symm ▸ hγ_cd.of_le (by norm_num)) hsec_cd
    have hγ_sec_z₀ : γ_map (Φ_inv (z₀, 0)) = y₀ := by rw [hinv_p₀, hγ_p₀]
    have hev_eq : τ =ᶠ[𝓝 z₀] τ_loc := by
      filter_upwards [hW_open.mem_nhds hz₀, hright,
        hτ_loc_cd.continuousAt.preimage_mem_nhds (hτ_loc_z₀.symm ▸ Ioi_mem_nhds ht₀_pos),
        hγ_sec_cd.continuousAt.preimage_mem_nhds (hγ_sec_z₀.symm ▸ hU.mem_nhds hy₀U)]
        with z hzW hΦz hposz hUz
      have hz_fst : (Φ_inv (z, 0)).1 = z := congrArg Prod.fst hΦz
      have hz_φ0 : φ (γ_map (Φ_inv (z, 0))) = 0 := congrArg Prod.snd hΦz
      have hγ_eq : γ_map (Φ_inv (z, 0)) = c + τ_loc z • u_ray z := by
        dsimp [γ_map, τ_loc]; rw [hz_fst]
      have hfr_z : c + τ_loc z • u_ray z ∈ frontier Ω :=
        hγ_eq ▸ (hφfr _ hUz).mpr hz_φ0
      exact hray_uniq (u_ray z) (τ z) (τ_loc z) (hu_unit z hzW)
        (hr.trans_le (hτ_spec z hzW).1.1) hposz (hτ_spec z hzW).2 hfr_z
    exact hτ_loc_cd.congr_of_eventuallyEq hev_eq
  have hτ_cd : ContDiffOn ℝ 1 τ W := fun z hz ↦ (hτ_cd_at z hz).contDiffWithinAt
  have hΨ_cd : ContDiffOn ℝ 1 Ψ W := hτ_cd.sub contDiffOn_const
  let F : Euc[n + 1] → Euc[n + 1] := fun x ↦ x + Ψ x • (r⁻¹ • (x - c))
  let G : Euc[n + 1] → Euc[n + 1] := fun y ↦ c + r • u_ray y
  have hF_cd : ContDiffOn ℝ 1 F W :=
    contDiffOn_id.add (hΨ_cd.smul ((contDiffOn_id.sub contDiffOn_const).const_smul r⁻¹))
  have hu_cd_on : ContDiffOn ℝ 2 u_ray W := fun z hz ↦ (hu_cd_at z hz).contDiffWithinAt
  have hG_cd : ContDiffOn ℝ 1 G W :=
    contDiffOn_const.add ((hu_cd_on.of_le (by norm_num)).const_smul r)
  have hF_sp : ∀ x ∈ sphere c r, F x = c + τ x • u_ray x := fun x hx ↦ by
    have hxc : ‖x - c‖ = r := mem_sphere_iff_norm.mp hx
    have hu_eq : r⁻¹ • (x - c) = u_ray x := by simp [u_ray, hxc]
    have hx_eq : x - r • u_ray x = c := by
      rw [← hu_eq, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_sub_cancel]
    calc F x = x + (τ x - r) • u_ray x := by dsimp [F, Ψ]; rw [hu_eq]
      _ = (x - r • u_ray x) + τ x • u_ray x := by module
      _ = c + τ x • u_ray x := by rw [hx_eq]
  have hF_maps : MapsTo F (sphere c r) (frontier Ω) := fun x hx ↦ by
    rw [hF_sp x hx]; exact (hτ_spec x (hsp_W hx)).2
  have hG_maps : MapsTo G (frontier Ω) (sphere c r) := fun y hy ↦ by
    rw [mem_sphere, dist_eq_norm, show G y - c = r • u_ray y from add_sub_cancel_left c _,
      norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu_unit y (hfr_W hy), mul_one]
  have hleft : LeftInvOn G F (sphere c r) := fun x hx ↦ by
    have hxW : x ∈ W := hsp_W hx
    have hτ_pos : 0 < τ x := hr.trans_le (hτ_spec x hxW).1.1
    have hFc : F x - c = τ x • u_ray x := by rw [hF_sp x hx, add_sub_cancel_left]
    have hu_Fx : u_ray (F x) = u_ray x := by
      dsimp [u_ray]
      rw [hFc, norm_smul, Real.norm_eq_abs, abs_of_pos hτ_pos, hu_unit x hxW, mul_one,
        smul_smul, inv_mul_cancel₀ hτ_pos.ne', one_smul]
    have hxc : ‖x - c‖ = r := mem_sphere_iff_norm.mp hx
    dsimp [G]; rw [hu_Fx]; dsimp [u_ray]
    rw [hxc, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have hright_inv : RightInvOn G F (frontier Ω) := fun y hy ↦ by
    have hyW : y ∈ W := hfr_W hy
    have hGy_sp : G y ∈ sphere c r := hG_maps hy
    have hGy_W : G y ∈ W := hsp_W hGy_sp
    have hu_Gy : u_ray (G y) = u_ray y := by
      dsimp [G, u_ray]
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
        show ‖‖y - c‖⁻¹ • (y - c)‖ = 1 from hu_unit y hyW, mul_one, smul_smul,
        inv_mul_cancel₀ hr.ne', one_smul]
    have hy_pos : 0 < ‖y - c‖ := hr.trans_le (hfr_ann y hy).1
    have hy_eq : c + ‖y - c‖ • u_ray y = y := by
      dsimp [u_ray]; rw [smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul, add_sub_cancel]
    have hτ_Gy : τ (G y) = ‖y - c‖ :=
      hray_uniq (u_ray (G y)) (τ (G y)) ‖y - c‖ (hu_unit _ hGy_W)
        (hr.trans_le (hτ_spec _ hGy_W).1.1) hy_pos (hτ_spec _ hGy_W).2
        (hu_Gy.symm ▸ hy_eq.symm ▸ hy)
    rw [hF_sp (G y) hGy_sp, hu_Gy, hτ_Gy, hy_eq]
  refine ⟨Ψ, ⟨W, hW_open, hsp_W, hΨ_cd⟩,
    (isHypersurfaceDiffeo_iff 1 (sphere c r) (frontier Ω) F).mpr
      ⟨W, W, G, hW_open, hsp_W, hW_open, hfr_W, hF_cd, hG_cd, hF_maps, hG_maps,
        hleft, hright_inv⟩, fun x hx ↦ ?_⟩
  have hxW : x ∈ W := hsp_W hx
  have hxc : ‖x - c‖ = r := mem_sphere_iff_norm.mp hx
  have hΨ_abs : |Ψ x| ≤ C_rad * δ := by
    rcases (hτ_spec x hxW).1 with ⟨hge, hle⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    linarith
  let u_x : Euc[n + 1] := r⁻¹ • (x - c)
  have hu_x_eq : u_x = u_ray x := by simp [u_x, u_ray, hxc]
  have hu_x : ‖u_x‖ = 1 := hu_x_eq ▸ hu_unit x hxW
  let v : Euc[n + 1] := tangentialGrad (fun y ↦ r⁻¹ • (y - c)) Ψ x
  have hv_orth : inner ℝ v u_x = 0 := inner_tangentialGrad_normal (f := Ψ) hu_x
  have hv_orth' : inner ℝ u_x v = 0 := by rw [real_inner_comm, hv_orth]
  have hxc_v : inner ℝ (x - c) v = 0 := by
    have h : x - c = r • u_x := by simp [u_x, smul_smul, hr.ne']
    rw [h, real_inner_smul_left, hv_orth', mul_zero]
  have hΨ_diff : DifferentiableAt ℝ Ψ x :=
    ((hΨ_cd.contDiffAt (hW_open.mem_nhds hxW)).differentiableAt one_ne_zero)
  have hd_Ls : HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x).congr_deriv (one_smul ℝ v)
  have hx0 : x + (0 : ℝ) • v = x := by simp
  have hfd_Ψ0 : HasFDerivAt Ψ (InnerProductSpace.toDual ℝ _ (gradient Ψ x))
      (x + (0 : ℝ) • v) :=
    hx0.symm ▸ hasGradientAt_iff_hasFDerivAt.mp hΨ_diff.hasGradientAt
  have hd_Ψs : HasDerivAt (Ψ ∘ fun s : ℝ ↦ x + s • v) (inner ℝ (gradient Ψ x) v) 0 :=
    (hfd_Ψ0.comp_hasDerivAt 0 hd_Ls).congr_deriv InnerProductSpace.toDual_apply_apply
  have hd_τs : HasDerivAt (fun s : ℝ ↦ Ψ (x + s • v) + r) (inner ℝ (gradient Ψ x) v) 0 := by
    have h : HasDerivAt (fun s : ℝ ↦ Ψ (x + s • v)) (inner ℝ (gradient Ψ x) v) 0 := hd_Ψs
    exact h.add_const r
  have hfd_sq0 : HasFDerivAt (fun z : Euc[n + 1] ↦ ‖z - c‖ ^ 2)
      (InnerProductSpace.toDual ℝ _ ((2 : ℝ) • (x - c))) (x + (0 : ℝ) • v) :=
    hx0.symm ▸ hasFDerivAt_norm_sub_sq c x
  have hd_norm_sq : HasDerivAt (fun s : ℝ ↦ ‖(x + s • v) - c‖ ^ 2) 0 0 := by
    refine (hfd_sq0.comp_hasDerivAt 0 hd_Ls).congr_deriv ?_
    rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_left, hxc_v, mul_zero]
  have hd_norm : HasDerivAt (fun s : ℝ ↦ ‖(x + s • v) - c‖) 0 0 := by
    have heq : (fun s : ℝ ↦ ‖(x + s • v) - c‖) =
        fun s ↦ Real.sqrt (‖(x + s • v) - c‖ ^ 2) :=
      funext fun s ↦ (Real.sqrt_sq (norm_nonneg _)).symm
    rw [heq]
    have h0 : ‖(x + (0 : ℝ) • v) - c‖ ^ 2 ≠ 0 := by
      rw [zero_smul, add_zero, hxc]; exact (pow_pos hr 2).ne'
    exact ((Real.hasDerivAt_sqrt h0).comp 0 hd_norm_sq).congr_deriv (mul_zero _)
  have hd_inv_norm : HasDerivAt (fun s : ℝ ↦ ‖(x + s • v) - c‖⁻¹) 0 0 := by
    have h0 : ‖(x + (0 : ℝ) • v) - c‖ ≠ 0 := by rw [zero_smul, add_zero, hxc]; exact hr.ne'
    exact (hd_norm.inv h0).congr_deriv (by simp)
  have hd_uray : HasDerivAt (fun s : ℝ ↦ u_ray (x + s • v)) (r⁻¹ • v) 0 := by
    have hd_sub : HasDerivAt (fun s : ℝ ↦ (x + s • v) - c) v 0 := hd_Ls.sub_const c
    refine (hd_inv_norm.smul hd_sub).congr_deriv ?_
    simp [hxc]
  let Γ : ℝ → Euc[n + 1] := fun s ↦ c + (Ψ (x + s • v) + r) • u_ray (x + s • v)
  let y : Euc[n + 1] := c + τ x • u_ray x
  have hΓ0 : Γ 0 = y := by simp [Γ, y, Ψ]
  have hy_fr : y ∈ frontier Ω := (hτ_spec x hxW).2
  have hd_Γ : HasDerivAt Γ (inner ℝ (gradient Ψ x) v • u_x + τ x • (r⁻¹ • v)) 0 := by
    have h := (hd_τs.smul hd_uray).const_add c
    refine h.congr_deriv ?_
    rw [zero_smul, add_zero, ← hu_x_eq, show Ψ x + r = τ x from sub_add_cancel (τ x) r]
    exact add_comm _ _
  rcases (isOutwardUnitNormal_iff Ω ν).mp hν y hy_fr with
    ⟨-, U, hU, hyU, φ, hφcd, -, hφfr, hg_ne, hνy⟩
  have hfd_φ : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ y)) (Γ 0) :=
    hΓ0.symm ▸ hasGradientAt_iff_hasFDerivAt.mp
      (((hφcd.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by norm_num)).hasGradientAt)
  have hd_comp : HasDerivAt (φ ∘ Γ)
      (inner ℝ (gradient φ y) (inner ℝ (gradient Ψ x) v • u_x + τ x • (r⁻¹ • v))) 0 :=
    (hfd_φ.comp_hasDerivAt 0 hd_Γ).congr_deriv InnerProductSpace.toDual_apply_apply
  have hev_zero : (φ ∘ Γ) =ᶠ[𝓝 0] fun _ : ℝ ↦ (0 : ℝ) := by
    filter_upwards [hd_Ls.continuousAt.preimage_mem_nhds (by simpa using hW_open.mem_nhds hxW),
      hd_Γ.continuousAt.preimage_mem_nhds (hΓ0.symm ▸ hU.mem_nhds hyU)] with s hsW hsU
    have hΓs_fr : Γ s ∈ frontier Ω := by
      dsimp [Γ, Ψ]; rw [sub_add_cancel]; exact (hτ_spec (x + s • v) hsW).2
    exact (hφfr (Γ s) hsU).mp hΓs_fr
  have h0_eq : inner ℝ (gradient φ y) (inner ℝ (gradient Ψ x) v • u_x + τ x • (r⁻¹ • v)) = 0 :=
    hd_comp.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev_zero)
  have hg_pos : 0 < ‖gradient φ y‖ := norm_pos_iff.mpr hg_ne
  have hg_eq : gradient φ y = ‖gradient φ y‖ • ν y := by
    rw [hνy, smul_smul, mul_inv_cancel₀ hg_pos.ne', one_smul]
  rw [hg_eq, real_inner_smul_left] at h0_eq
  have hν_rel : inner ℝ (gradient Ψ x) v * inner ℝ (ν y) u_x +
      (τ x * r⁻¹) * inner ℝ (ν y) v = 0 := by
    have h := (mul_eq_zero.mp h0_eq).resolve_left hg_pos.ne'
    have hlin : ∀ (z w₁ w₂ : Euc[n + 1]) (s₁ s₂ : ℝ),
        inner ℝ z (s₁ • w₁ + s₂ • w₂) = s₁ * inner ℝ z w₁ + s₂ * inner ℝ z w₂ :=
      fun _ _ _ _ _ ↦ by rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [smul_smul (τ x) r⁻¹ v, hlin] at h
    exact h
  have hgrad_v : inner ℝ (gradient Ψ x) v = ‖v‖ ^ 2 := by
    conv_lhs => rw [show gradient Ψ x = v + inner ℝ (gradient Ψ x) u_x • u_x by
      simp [v, u_x, tangentialGrad_def]]
    rw [inner_add_left, real_inner_self_eq_norm_sq, real_inner_smul_left, hv_orth', mul_zero,
      add_zero]
  have hτ_pos : 0 < τ x := hr.trans_le (hτ_spec x hxW).1.1
  have hyc_eq : y - c = τ x • u_x := by rw [hu_x_eq]; exact add_sub_cancel_left c _
  have hu_y : ‖y - c‖⁻¹ • (y - c) = u_x := by
    rw [hyc_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hτ_pos, hu_x, mul_one, smul_smul,
      inv_mul_cancel₀ hτ_pos.ne', one_smul]
  have hνy_ux : 1 / 2 ≤ inner ℝ (ν y) u_x := by
    have h1 := hrad_ν y hy_fr; rw [hu_y] at h1
    have h2 : |inner ℝ u_x (u_x - ν y)| ≤ 1 / 4 :=
      (abs_real_inner_le_norm _ _).trans (by rw [hu_x, one_mul, norm_sub_rev]; exact h1)
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hu_x, one_pow,
      real_inner_comm (ν y) u_x] at h2
    linarith [(abs_le.mp h2).2]
  have hyc_v : inner ℝ (y - c) v = 0 := by
    rw [hyc_eq, real_inner_smul_left, hv_orth', mul_zero]
  have hνy_v : |inner ℝ (ν y) v| ≤ K_perp * δ * ‖v‖ := horth y hy_fr v hyc_v
  have hτr_le : τ x * r⁻¹ ≤ 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hr]
    linarith [(hτ_spec x hxW).1.2]
  have hv_sq_le : (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ 2 * (K_perp * δ * ‖v‖) := by
    have heq : ‖v‖ ^ 2 * inner ℝ (ν y) u_x = -((τ x * r⁻¹) * inner ℝ (ν y) v) := by
      rw [← hgrad_v]; linarith
    calc (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ ‖v‖ ^ 2 * inner ℝ (ν y) u_x := by nlinarith [sq_nonneg ‖v‖]
      _ = |‖v‖ ^ 2 * inner ℝ (ν y) u_x| :=
          (abs_of_nonneg (mul_nonneg (sq_nonneg _) (by linarith))).symm
      _ = |(τ x * r⁻¹) * inner ℝ (ν y) v| := by rw [heq, abs_neg]
      _ = (τ x * r⁻¹) * |inner ℝ (ν y) v| := by
          rw [abs_mul, abs_of_pos (mul_pos hτ_pos (inv_pos.mpr hr))]
      _ ≤ 2 * (K_perp * δ * ‖v‖) :=
          mul_le_mul hτr_le hνy_v (abs_nonneg _) two_pos.le
  have hv_le : ‖v‖ ≤ 4 * K_perp * δ := by
    by_cases hv0 : ‖v‖ = 0
    · rw [hv0]; linarith [norm_nonneg v]
    · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
      have h1 : (1 / 2 : ℝ) * ‖v‖ ≤ 2 * (K_perp * δ) :=
        le_of_mul_le_mul_right
          (by linarith : ((1 / 2 : ℝ) * ‖v‖) * ‖v‖ ≤ (2 * (K_perp * δ)) * ‖v‖) hv_pos
      linarith
  linarith

/-! ### 3. Synthesis of Concentric-Ball and `C^1` Radial-Graph Stability -/

private lemma isOutwardUnitNormal_at_max_dist {n : ℕ} {Ω : Set Euc[n + 1]}
    {ν : Euc[n + 1] → Euc[n + 1]} {c x_max : Euc[n + 1]}
    (hν : IsOutwardUnitNormal Ω ν) (hx_max_fr : x_max ∈ frontier Ω)
    (hR_pos : 0 < ‖x_max - c‖) (hsup_ball : Ω ⊆ ball c ‖x_max - c‖) :
    ν x_max = ‖x_max - c‖⁻¹ • (x_max - c) := by
  let R : ℝ := ‖x_max - c‖
  rcases (isOutwardUnitNormal_iff Ω ν).mp hν x_max hx_max_fr with
    ⟨-, U, hU, hxU, φ, hφcd, hφΩ, hφfr, hg_ne, hνeq⟩
  let g := gradient φ x_max
  have hfd : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ g) x_max :=
    hasGradientAt_iff_hasFDerivAt.mp
      (((hφcd.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by norm_num)).hasGradientAt)
  let u₀ : Euc[n + 1] := R⁻¹ • (x_max - c)
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos),
      show ‖x_max - c‖ = R from rfl, inv_mul_cancel₀ hR_pos.ne']
  have hxc₀ : x_max - c = R • u₀ := by
    dsimp [u₀]; rw [smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]
  have horth_g : ∀ w : Euc[n + 1], inner ℝ u₀ w = 0 → inner ℝ g w = 0 := fun w hwu ↦ by
    let σ : ℝ → Euc[n + 1] := fun t ↦ x_max + t • w
    have hσ0 : σ 0 = x_max := by simp [σ]
    have hσd : HasDerivAt σ w 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x_max).congr_deriv (one_smul ℝ w)
    have hσ_out : ∀ t : ℝ, σ t ∉ Ω := fun t htΩ ↦ by
      have hsq : R ^ 2 ≤ ‖σ t - c‖ ^ 2 := by
        rw [show σ t - c = R • u₀ + t • w by dsimp [σ]; rw [add_sub_right_comm, hxc₀],
          norm_add_sq_real (R • u₀) (t • w), norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, hu₀,
          mul_one, real_inner_smul_left, real_inner_smul_right, hwu, mul_zero, mul_zero, mul_zero,
          add_zero]
        nlinarith [sq_nonneg ‖t • w‖]
      have hlt : ‖σ t - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hsup_ball htΩ
      nlinarith [norm_nonneg (σ t - c)]
    have hmin_loc : IsLocalMin (φ ∘ σ) 0 := by
      filter_upwards [hσd.continuousAt.preimage_mem_nhds (hσ0.symm ▸ hU.mem_nhds hxU)] with t htU
      simp only [Function.comp_apply, hσ0, (hφfr x_max hxU).mp hx_max_fr]
      exact le_of_not_gt fun hlt ↦ hσ_out t ((hφΩ (σ t) htU).mpr hlt)
    exact hmin_loc.hasDerivAt_eq_zero
      (((hσ0.symm ▸ hfd).comp_hasDerivAt 0 hσd).congr_deriv InnerProductSpace.toDual_apply_apply)
  let α : ℝ := inner ℝ g u₀
  have hg_eq : g = α • u₀ := by
    let w := g - α • u₀
    have hwu : inner ℝ u₀ w = 0 := by
      simp [w, α, inner_sub_right, real_inner_smul_right, hu₀, real_inner_comm]
    have hgw := horth_g w hwu
    exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp
      (by rw [inner_sub_left, hgw, real_inner_smul_left, hwu]; simp))
  have hα_nonneg : 0 ≤ α := by
    let σ : ℝ → Euc[n + 1] := fun t ↦ x_max + t • u₀
    have hσ0 : σ 0 = x_max := by simp [σ]
    have hσd : HasDerivAt σ u₀ 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const u₀).const_add x_max).congr_deriv (one_smul ℝ u₀)
    have htend := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      (((hσ0.symm ▸ hfd).comp_hasDerivAt 0 hσd).congr_deriv
        InnerProductSpace.toDual_apply_apply).hasDerivWithinAt
    have hev : ∀ᶠ t in 𝓝[>] 0, 0 ≤ slope (φ ∘ σ) 0 t := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (hσd.continuousAt.preimage_mem_nhds (hσ0.symm ▸ hU.mem_nhds hxU))]
        with t htpos htU
      have hnotΩ : σ t ∉ Ω := fun htΩ ↦ by
        have hlt : ‖σ t - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hsup_ball htΩ
        rw [show σ t - c = (R + t) • u₀ by dsimp [σ]; rw [add_sub_right_comm, hxc₀, add_smul],
          norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [show (0 : ℝ) < t from htpos]),
          hu₀, mul_one] at hlt
        linarith [show (0 : ℝ) < t from htpos]
      rw [slope_def_field, Function.comp_apply, Function.comp_apply, hσ0,
        (hφfr x_max hxU).mp hx_max_fr, sub_zero, sub_zero]
      exact div_nonneg (le_of_not_gt fun hlt ↦ hnotΩ ((hφΩ (σ t) htU).mpr hlt))
        (show (0 : ℝ) < t from htpos).le
    exact ge_of_tendsto htend hev
  have hα_pos : 0 < α := lt_of_le_of_ne hα_nonneg fun h0 ↦
    hg_ne (by rw [show gradient φ x_max = g from rfl, hg_eq, ← h0, zero_smul])
  rw [hνeq, show gradient φ x_max = g from rfl, hg_eq, norm_smul, Real.norm_eq_abs,
    abs_of_pos hα_pos, hu₀, mul_one, smul_smul, inv_mul_cancel₀ hα_pos.ne', one_smul]

private lemma norm_normal_sub_unitRay_le {n : ℕ} {Ω : Set Euc[n + 1]}
    {ν : Euc[n + 1] → Euc[n + 1]} {c x_max : Euc[n + 1]} {ρ₀ r K_perp δ : ℝ}
    (hopen : IsOpen Ω) (hconn : IsPreconnected (frontier Ω)) (hν : IsOutwardUnitNormal Ω ν)
    (hρ₀ : HasTouchingBallCondition Ω ρ₀) (hx_max_fr : x_max ∈ frontier Ω)
    (hν_xmax : ν x_max = ‖x_max - c‖⁻¹ • (x_max - c))
    (hr_pos : 0 < r) (hmin_r : ∀ y ∈ frontier Ω, r ≤ ‖y - c‖)
    (hK_pos : 0 < K_perp) (hosc_nn : 0 ≤ δ) (h2K_δ : 2 * K_perp * δ ≤ 1 / 4)
    (horth_ν : ∀ p ∈ frontier Ω, ∀ w : Euc[n + 1], inner ℝ (p - c) w = 0 →
      |inner ℝ (ν p) w| ≤ K_perp * δ * ‖w‖) :
    ∀ y ∈ frontier Ω, ‖ν y - ‖y - c‖⁻¹ • (y - c)‖ ≤ 1 / 4 := by
  have hρ₀_pos : 0 < ρ₀ := hρ₀.pos
  let f_in : Euc[n + 1] → ℝ := fun y ↦ inner ℝ (ν y) (‖y - c‖⁻¹ • (y - c))
  have hν_lip : LipschitzOnWith (Real.toNNReal (2 / ρ₀)) ν (frontier Ω) :=
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
      rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
      exact norm_normal_sub_le_of_touchingBall hopen hν hρ₀ ha hb
  have hfr_ne_c : ∀ y ∈ frontier Ω, y - c ≠ 0 := fun y hy h0 ↦ by
    have hge : r ≤ ‖y - c‖ := hmin_r y hy
    rw [h0, norm_zero] at hge; linarith
  have hu_cont : ContinuousOn (fun y : Euc[n + 1] ↦ ‖y - c‖⁻¹ • (y - c)) (frontier Ω) :=
    (((continuousOn_id.sub continuousOn_const).norm.inv₀ fun y hy ↦
      norm_ne_zero_iff.mpr (hfr_ne_c y hy)).smul (continuousOn_id.sub continuousOn_const))
  have hf_cont : ContinuousOn f_in (frontier Ω) := hν_lip.continuousOn.inner hu_cont
  have hf_sq : ∀ y ∈ frontier Ω, 1 - f_in y ^ 2 ≤ (K_perp * δ) ^ 2 := fun y hy ↦ by
    have hνy1 : ‖ν y‖ = 1 := ((isOutwardUnitNormal_iff Ω ν).mp hν y hy).1
    let u_y := ‖y - c‖⁻¹ • (y - c)
    have hu_y1 : ‖u_y‖ = 1 := norm_inv_norm_smul_eq_one (hfr_ne_c y hy)
    let w := ν y - f_in y • u_y
    have hw_orth : inner ℝ (y - c) w = 0 := by
      have huy_w : inner ℝ u_y w = 0 := by
        simp [w, f_in, u_y, inner_sub_right, real_inner_smul_right, hu_y1, real_inner_comm]
      have hyc_eq : y - c = ‖y - c‖ • u_y := by
        simp [u_y, smul_smul, (norm_pos_iff.mpr (hfr_ne_c y hy)).ne']
      rw [hyc_eq, real_inner_smul_left, huy_w, mul_zero]
    have hw_sq : ‖w‖ ^ 2 = 1 - f_in y ^ 2 := by
      rw [norm_sub_sq_real (ν y) (f_in y • u_y), norm_smul, Real.norm_eq_abs, hu_y1, mul_one,
        sq_abs, real_inner_smul_right, hνy1]
      dsimp [f_in, u_y]; ring
    have hw_in : inner ℝ (ν y) w = ‖w‖ ^ 2 := by
      rw [hw_sq]; dsimp [w]
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hνy1]
      dsimp [f_in, u_y]; ring
    have hw_mul : ‖w‖ ^ 2 ≤ K_perp * δ * ‖w‖ :=
      hw_in ▸ (le_abs_self _).trans (horth_ν y hy w hw_orth)
    have hw_le : ‖w‖ ≤ K_perp * δ := by
      by_cases hw0 : ‖w‖ = 0
      · rw [hw0]; exact mul_nonneg hK_pos.le hosc_nn
      · exact le_of_mul_le_mul_right (by simpa [sq] using hw_mul)
          (lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0))
    rw [← hw_sq]; exact pow_le_pow_left₀ (norm_nonneg w) hw_le 2
  have hf_xmax : f_in x_max = 1 := by
    dsimp [f_in]; rw [← hν_xmax, real_inner_self_eq_norm_sq,
      ((isOutwardUnitNormal_iff Ω ν).mp hν x_max hx_max_fr).1, one_pow]
  have hf_pos : ∀ y ∈ frontier Ω, 0 < f_in y := fun y hy ↦ by
    by_contra hle; push Not at hle
    have h0_mem : (0 : ℝ) ∈ Icc (f_in y) (f_in x_max) := ⟨hle, by linarith [hf_xmax]⟩
    obtain ⟨z, hz_fr, hfz0⟩ :=
      (hconn.image f_in hf_cont).Icc_subset ⟨y, hy, rfl⟩ ⟨x_max, hx_max_fr, rfl⟩ h0_mem
    have hsq := hf_sq z hz_fr
    rw [hfz0] at hsq
    have hKδ_le : K_perp * δ ≤ 1 / 8 := by linarith
    nlinarith [mul_nonneg hK_pos.le hosc_nn]
  intro y hy
  have hνy1 : ‖ν y‖ = 1 := ((isOutwardUnitNormal_iff Ω ν).mp hν y hy).1
  have hu_y1 : ‖‖y - c‖⁻¹ • (y - c)‖ = 1 := norm_inv_norm_smul_eq_one (hfr_ne_c y hy)
  have hnorm_sq : ‖ν y - ‖y - c‖⁻¹ • (y - c)‖ ^ 2 = 2 * (1 - f_in y) := by
    rw [norm_sub_sq_real (ν y) (‖y - c‖⁻¹ • (y - c)), hνy1, hu_y1]; dsimp [f_in]; ring
  have hfy_pos : 0 < f_in y := hf_pos y hy
  have hfy_le1 : f_in y ≤ 1 :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans_eq (by rw [hνy1, hu_y1, mul_one]))
  have h1m : 1 - f_in y ≤ 1 - f_in y ^ 2 := by nlinarith
  have hsq_le : ‖ν y - ‖y - c‖⁻¹ • (y - c)‖ ^ 2 ≤ (2 * K_perp * δ) ^ 2 := by
    rw [hnorm_sq]; nlinarith [hf_sq y hy]
  have hle_2K : ‖ν y - ‖y - c‖⁻¹ • (y - c)‖ ≤ 2 * K_perp * δ := by
    nlinarith [norm_nonneg (ν y - ‖y - c‖⁻¹ • (y - c)), mul_nonneg hK_pos.le hosc_nn]
  exact hle_2K.trans h2K_δ

/-- Deduction of quantitative concentric-ball containment and linear `C^1` radial-graph
hypersurface diffeomorphism bounds from uniform directional approximate reflection symmetry under
standard Lean axioms (Ciraolo–Vezzoni 2018, §4.2). -/
theorem exists_concentric_radial_graph_of_directional_symmetry {n : ℕ} (_hn : 1 ≤ n)
    {M_invρ M_area ε₁ C₁ : ℝ} (hM1 : 0 < M_invρ) (hM2 : 0 < M_area)
    (hε₁ : 0 < ε₁) (hC₁ : 0 < C₁) :
    ∃ ε > 0, ε ≤ ε₁ ∧ ∃ C > 0,
      ∀ (Ω : Set Euc[n + 1]) (ν : Euc[n + 1] → Euc[n + 1])
        (H : Euc[n + 1] → ℝ) (ρ : ℝ),
        IsC2BoundedDomain n Ω →
        IsPreconnected (frontier Ω) →
        IsOutwardUnitNormal Ω ν →
        0 ≤ oscillationOn H (frontier Ω) →
        HasTouchingBallCondition Ω ρ →
        ρ⁻¹ ≤ M_invρ →
        euclideanPerimeter n Ω ≤ M_area →
        oscillationOn H (frontier Ω) ≤ ε →
        (∀ ω : Euc[n + 1], ‖ω‖ = 1 → ∀ p ∈ frontier Ω, ∃ q ∈ frontier Ω,
          ‖reflectHyperplane ω (criticalMovingParam Ω ω) p - q‖ +
            ‖reflectLinear ω (ν p) - ν q‖ ≤ C₁ * oscillationOn H (frontier Ω)) →
        ∃ (c : Euc[n + 1]) (r R : ℝ),
          0 < r ∧ r ≤ R ∧
            (ball c r ⊆ Ω ∧ Ω ⊆ ball c R) ∧
            R - r ≤ C * oscillationOn H (frontier Ω) ∧
            ∃ (Ψ : Euc[n + 1] → ℝ),
              (∃ W : Set Euc[n + 1], IsOpen W ∧ sphere c r ⊆ W ∧ ContDiffOn ℝ 1 Ψ W) ∧
              IsHypersurfaceDiffeo 1 (sphere c r) (frontier Ω)
                (fun x ↦ x + Ψ x • (r⁻¹ • (x - c))) ∧
              ∀ x ∈ sphere c r,
                |Ψ x| + ‖tangentialGrad (fun y ↦ r⁻¹ • (y - c)) Ψ x‖ ≤
                  C * oscillationOn H (frontier Ω) := by
  let ρ₀ : ℝ := M_invρ⁻¹
  have hρ₀_pos : 0 < ρ₀ := inv_pos.mpr hM1
  let r₀ : ℝ := ρ₀ / 16
  have hr₀_pos : 0 < r₀ := by positivity
  let c_vol : ℝ := (volume (ball (0 : Euc[n]) (r₀ / 4))).toReal
  have hc_vol_pos : 0 < c_vol :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Euc[n]) (by positivity)).ne'
      measure_ball_lt_top.ne
  let M_net : ℕ := Nat.floor (M_area / c_vol)
  let D_max : ℝ := 2 * ((M_net + 2 : ℕ) : ℝ) * (ρ₀ / 8)
  have hD_pos : 0 < D_max := by positivity
  let R_upper : ℝ := (D_max + (n + 1 : ℝ) * C₁ * ε₁) / 2 + ρ₀
  have hRup_pos : 0 < R_upper := by positivity
  let K_perp : ℝ := ((n + 3 : ℝ) / ρ₀ + 1 / 2) * C₁
  have hK_pos : 0 < K_perp := by positivity
  let C_rad : ℝ := ((M_net + 2 : ℕ) : ℝ) * (2 * K_perp * R_upper)
  have hCrad_pos : 0 < C_rad := by positivity
  let ε : ℝ := min ε₁ (min (ρ₀ / (2 * C_rad)) (1 / (8 * K_perp)))
  have hε_pos : 0 < ε := lt_min hε₁ (lt_min (by positivity) (by positivity))
  have hε_le₁ : ε ≤ ε₁ := min_le_left _ _
  have hε_rad : C_rad * ε ≤ ρ₀ / 2 := by
    have hle : ε ≤ ρ₀ / (2 * C_rad) := (min_le_right _ _).trans (min_le_left _ _)
    have hmul := mul_le_mul_of_nonneg_left hle hCrad_pos.le
    have hsimp : C_rad * (ρ₀ / (2 * C_rad)) = ρ₀ / 2 := by field_simp [hCrad_pos.ne']
    linarith
  have hε_K : 2 * K_perp * ε ≤ 1 / 4 := by
    have hle : ε ≤ 1 / (8 * K_perp) := (min_le_right _ _).trans (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * K_perp)
    have hsimp : (2 * K_perp) * (1 / (8 * K_perp)) = 1 / 4 := by field_simp [hK_pos.ne']; ring
    linarith
  let C : ℝ := C_rad + 4 * K_perp
  have hC_pos : 0 < C := by positivity
  refine ⟨ε, hε_pos, hε_le₁, C, hC_pos,
    fun Ω ν H ρ hΩ_dom hconn hν hosc_nn hρ hinv hP hosc hdir ↦ ?_⟩
  have hΩ : IsC2BoundedOpen n Ω := isC2BoundedOpen_of_isC2BoundedDomain hΩ_dom
  rcases (isC2BoundedOpen_iff n Ω).mp hΩ with ⟨hopen, hbdd, -, -⟩
  have hρ₀_le : ρ₀ ≤ ρ := by
    have hρ_pos : 0 < ρ := hρ.pos
    dsimp [ρ₀]; rwa [inv_le_comm₀ hM1 hρ_pos]
  have hρ₀ : HasTouchingBallCondition Ω ρ₀ := hasTouchingBallCondition_mono hρ hρ₀_pos hρ₀_le
  have hρ_net : HasTouchingBallCondition Ω (r₀ / 2) :=
    hasTouchingBallCondition_mono hρ₀ (by positivity) (by dsimp [r₀]; linarith)
  let δ : ℝ := oscillationOn H (frontier Ω)
  have hCrad_δ : C_rad * δ ≤ ρ₀ / 2 :=
    (mul_le_mul_of_nonneg_left hosc hCrad_pos.le).trans hε_rad
  have h2K_δ : 2 * K_perp * δ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left hosc (by positivity)).trans hε_K
  let c : Euc[n + 1] := coordCenter (fun i : Fin (n + 1) ↦ criticalMovingParam Ω e[i])
  have hsep_card : ∀ F : Finset Euc[n + 1], (↑F : Set Euc[n + 1]) ⊆ frontier Ω →
      (F : Set Euc[n + 1]).Pairwise (fun a b ↦ r₀ ≤ dist a b) → F.card ≤ M_net := by
    intro F hFS hpair
    have hdisj : (F : Set Euc[n + 1]).Pairwise
        (Function.onFun Disjoint fun z ↦ frontier Ω ∩ ball z (r₀ / 2)) := by
      intro z₁ hz₁ z₂ hz₂ hne
      refine Set.disjoint_left.mpr fun p ⟨_, hp₁⟩ ⟨_, hp₂⟩ ↦ ?_
      rw [mem_ball] at hp₁ hp₂
      linarith [hpair hz₁ hz₂ hne, dist_comm z₁ p ▸ dist_triangle z₁ p z₂]
    have hfin : ∀ z ∈ F, μHE[n] (frontier Ω ∩ ball z (r₀ / 2)) ≠ ⊤ :=
      fun _ _ ↦ ((measure_mono inter_subset_left).trans_lt hΩ.measure_frontier_lt_top).ne
    have hmeas : ∀ z ∈ F, MeasurableSet (frontier Ω ∩ ball z (r₀ / 2)) :=
      fun _ _ ↦ isClosed_frontier.measurableSet.inter measurableSet_ball
    have hsum_le : (F.card : ℝ) * c_vol ≤ M_area := by
      calc (F.card : ℝ) * c_vol
          = ∑ _z ∈ F, c_vol := by simp
        _ ≤ ∑ z ∈ F, (μHE[n] (frontier Ω ∩ ball z (r₀ / 2))).toReal :=
            Finset.sum_le_sum fun z hz ↦ by
              have hb := frontier_ball_measure_ge_of_touchingBall hΩ hν hρ_net (hFS hz)
              rwa [show r₀ / 2 / 2 = r₀ / 4 by ring] at hb
        _ = (μHE[n] (⋃ z ∈ F, (frontier Ω ∩ ball z (r₀ / 2)))).toReal := by
            rw [measure_biUnion_finset hdisj hmeas, ENNReal.toReal_sum hfin]
        _ ≤ (μHE[n] (frontier Ω)).toReal :=
            ENNReal.toReal_mono hΩ.measure_frontier_lt_top.ne
              (measure_mono (iUnion₂_subset fun _ _ ↦ inter_subset_left))
        _ = euclideanPerimeter n Ω := (euclideanPerimeter_def n Ω).symm
        _ ≤ M_area := hP
    exact (Nat.le_floor_iff (div_nonneg hM2.le hc_vol_pos.le)).mpr
      ((le_div_iff₀ hc_vol_pos).mpr hsum_le)
  obtain ⟨x_max, hx_max_cl, hx_max_le⟩ := hbdd.isCompact_closure.exists_isMaxOn
    (hΩ.frontier_nonempty.mono frontier_subset_closure)
    ((continuous_id.sub continuous_const).norm.continuousOn)
  let R : ℝ := ‖x_max - c‖
  have hR_ge_ρ₀ : ρ₀ ≤ R := by
    rcases hΩ.frontier_nonempty with ⟨p₀, hp₀⟩
    obtain ⟨hin₀, -⟩ := touchingBall_centers_of_isOutwardUnitNormal hν hρ₀ hp₀
    let c₀ := p₀ - ρ₀ • ν p₀
    let e₀ : Euc[n + 1] := e[(0 : Fin (n + 1))]
    have he₀ : ‖e₀‖ = 1 := norm_single_eq_one 0
    refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    let t : ℝ := max (ρ₀ / 2) (ρ₀ - η / 2)
    have ht_pos : 0 < t := lt_of_lt_of_le (half_pos hρ₀_pos) (le_max_left _ _)
    have ht_lt : t < ρ₀ := max_lt (half_lt_self hρ₀_pos) (by linarith)
    have hp₁ : c₀ + t • e₀ ∈ closure Ω := subset_closure (hin₀ (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht_pos, he₀, mul_one]; exact ht_lt))
    have hp₂ : c₀ - t • e₀ ∈ closure Ω := subset_closure (hin₀ (by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht_pos, he₀, mul_one]; exact ht_lt))
    have hle₁ : ‖(c₀ + t • e₀) - c‖ ≤ R := hx_max_le hp₁
    have hle₂ : ‖(c₀ - t • e₀) - c‖ ≤ R := hx_max_le hp₂
    have h2t : 2 * t ≤ ‖(c₀ + t • e₀) - c‖ + ‖(c₀ - t • e₀) - c‖ := by
      have hdiff : ((c₀ + t • e₀) - c) - ((c₀ - t • e₀) - c) = (2 * t) • e₀ := by module
      have hnorm : ‖((c₀ + t • e₀) - c) - ((c₀ - t • e₀) - c)‖ = 2 * t := by
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he₀, mul_one]
      linarith [norm_sub_le ((c₀ + t • e₀) - c) ((c₀ - t • e₀) - c)]
    linarith [le_max_right (ρ₀ / 2) (ρ₀ - η / 2)]
  have hR_pos : 0 < R := hρ₀_pos.trans_le hR_ge_ρ₀
  have hsup_ball : Ω ⊆ ball c R := fun y hyΩ ↦ by
    rw [mem_ball, dist_eq_norm]
    refine lt_of_le_of_ne (hx_max_le (subset_closure hyΩ)) fun heq ↦ ?_
    rcases Metric.isOpen_iff.mp hopen y hyΩ with ⟨η, hη, hball_y⟩
    let u_y : Euc[n + 1] := R⁻¹ • (y - c)
    have hu_y : ‖u_y‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos), heq,
        inv_mul_cancel₀ hR_pos.ne']
    let z := y + (η / 2) • u_y
    have hz_cl : z ∈ closure Ω := subset_closure (hball_y (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hη), hu_y, mul_one]; linarith))
    have hzc : z - c = (R + η / 2) • u_y := by
      have hyc : y - c = R • u_y := by simp [u_y, smul_smul, hR_pos.ne']
      dsimp [z]; rw [add_sub_right_comm, hyc, add_smul]
    have hz_le : ‖z - c‖ ≤ R := hx_max_le hz_cl
    rw [hzc, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hu_y, mul_one] at hz_le
    linarith
  have hx_max_fr : x_max ∈ frontier Ω :=
    ⟨hx_max_cl, fun hint ↦ (lt_irrefl R) (by
      have h := hsup_ball (interior_subset hint)
      rwa [mem_ball, dist_eq_norm] at h)⟩
  obtain ⟨hhop_dist, hhop_sub⟩ :=
    dist_and_sub_le_of_isPreconnected_sep hconn hx_max_fr hr₀_pos hsep_card
  have hdiam_fr : ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, dist x y ≤ D_max := by
    intro x hx y hy
    have hx_d := hhop_dist x hx
    have hy_d := hhop_dist y hy
    have h2r₀ : 2 * r₀ = ρ₀ / 8 := by dsimp [r₀]; ring
    rw [h2r₀] at hx_d hy_d
    dsimp [D_max]
    linarith [dist_comm x_max x ▸ dist_triangle x x_max y]
  have hR_le_up : R ≤ R_upper := by
    have hdir' : ∀ i : Fin (n + 1), ∀ x ∈ frontier Ω, ∃ y ∈ frontier Ω,
        dist (reflectHyperplane e[i] (criticalMovingParam Ω e[i]) x) y +
          dist (reflectLinear e[i] (ν x)) (ν y) ≤ C₁ * δ := fun i x hx ↦ by
      rcases hdir e[i] (norm_single_eq_one i) x hx with ⟨y, hy, hbd⟩
      exact ⟨y, hy, by simpa only [dist_eq_norm] using hbd⟩
    obtain ⟨q, hq, hbd⟩ := approximate_central_symmetry_of_coord_reflections (frontier Ω) ν
      (fun i ↦ criticalMovingParam Ω e[i]) (C₁ * δ) hdir' hx_max_fr
    rw [coordReflectionComp_eq_pointReflection, dist_eq_norm, dist_eq_norm, Nat.cast_add,
      Nat.cast_one] at hbd
    have hsub_eq : ((2 : ℝ) • c - x_max) - q = (x_max - q) - (2 : ℝ) • (x_max - c) := by module
    have h2R : 2 * R - ‖x_max - q‖ ≤ ‖((2 : ℝ) • c - x_max) - q‖ := by
      rw [hsub_eq]
      have h1 := norm_sub_norm_le ((2 : ℝ) • (x_max - c)) (x_max - q)
      rwa [norm_sub_rev ((2 : ℝ) • (x_max - c)) (x_max - q), norm_smul, Real.norm_eq_abs,
        abs_of_pos two_pos] at h1
    have hxq : ‖x_max - q‖ ≤ D_max := by simpa [dist_eq_norm] using hdiam_fr x_max hx_max_fr q hq
    have hδ_le₁ : δ ≤ ε₁ := hosc.trans hε_le₁
    have hbd' : ‖((2 : ℝ) • c - x_max) - q‖ ≤ (n + 1 : ℝ) * C₁ * ε₁ := by
      have h1 : ‖((2 : ℝ) • c - x_max) - q‖ ≤ (n + 1 : ℝ) * (C₁ * δ) :=
        le_trans (le_add_of_nonneg_right (norm_nonneg _)) hbd
      have h2 : (n + 1 : ℝ) * (C₁ * δ) ≤ (n + 1 : ℝ) * C₁ * ε₁ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ_le₁ hC₁.le) (by positivity)
      exact h1.trans h2
    dsimp [R_upper]; linarith
  have horth_ν : ∀ p ∈ frontier Ω, ∀ w : Euc[n + 1], inner ℝ (p - c) w = 0 →
      |inner ℝ (ν p) w| ≤ K_perp * δ * ‖w‖ :=
    fun p hp w hw ↦ abs_inner_normal_orth_le hΩ hν hρ₀ hosc_nn hC₁ hdir hp hw
  have hstep_sq : ∀ a ∈ frontier Ω, ∀ b ∈ frontier Ω, dist a b < 2 * r₀ →
      |‖b - c‖ ^ 2 - ‖a - c‖ ^ 2| ≤ 2 * K_perp * R_upper * ρ₀ * δ := by
    intro a ha b hb hab
    have h2r₀ : 2 * r₀ = ρ₀ / 8 := by dsimp [r₀]; ring
    rw [h2r₀] at hab
    have hst := abs_norm_sub_sq_sub_le_of_hop hopen hν hρ₀
      (mul_nonneg hK_pos.le hosc_nn) hR_pos.le
      (fun p hp ↦ hx_max_le (frontier_subset_closure hp)) horth_ν ha hb hab
    have hmono : 2 * K_perp * R * ρ₀ * δ ≤ 2 * K_perp * R_upper * ρ₀ * δ := by
      have h1 : 2 * K_perp * R ≤ 2 * K_perp * R_upper :=
        mul_le_mul_of_nonneg_left hR_le_up (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 hρ₀_pos.le) hosc_nn
    exact hst.trans hmono
  have hrad_diff : ∀ x ∈ frontier Ω, |‖x - c‖ - R| ≤ C_rad * δ := by
    intro x hx
    have hsq_bd : |‖x - c‖ ^ 2 - R ^ 2| ≤
        ((M_net + 2 : ℕ) : ℝ) * (2 * K_perp * R_upper * ρ₀ * δ) :=
      hhop_sub (fun p ↦ ‖p - c‖ ^ 2) _ hstep_sq x hx
    have hfact : ‖x - c‖ ^ 2 - R ^ 2 = (‖x - c‖ - R) * (‖x - c‖ + R) := by ring
    have hprod_eq : |‖x - c‖ ^ 2 - R ^ 2| = |‖x - c‖ - R| * (‖x - c‖ + R) := by
      rw [hfact, abs_mul, abs_of_pos (by linarith [norm_nonneg (x - c)] : 0 < ‖x - c‖ + R)]
    have hle_ρ₀ : |‖x - c‖ - R| * ρ₀ ≤ |‖x - c‖ ^ 2 - R ^ 2| := by
      rw [hprod_eq]
      exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (x - c)]) (abs_nonneg _)
    have hrhs_eq : (((M_net + 2 : ℕ) : ℝ) * (2 * K_perp * R_upper * ρ₀ * δ)) =
        (C_rad * δ) * ρ₀ := by dsimp [C_rad]; ring
    exact le_of_mul_le_mul_right (hle_ρ₀.trans (hsq_bd.trans_eq hrhs_eq)) hρ₀_pos
  obtain ⟨x_min, hx_min_fr, hx_min_le⟩ := hΩ.isCompact_frontier.exists_isMinOn
    hΩ.frontier_nonempty ((continuous_id.sub continuous_const).norm.continuousOn)
  let r : ℝ := ‖x_min - c‖
  have hr_le_R : r ≤ R := hx_max_le (frontier_subset_closure hx_min_fr)
  have hRr_le : R - r ≤ C_rad * δ := by
    have h := hrad_diff x_min hx_min_fr
    linarith [(abs_le.mp h).1]
  have hr_ge_half : ρ₀ / 2 ≤ r := by linarith
  have hr_pos : 0 < r := (half_pos hρ₀_pos).trans_le hr_ge_half
  have hν_xmax : ν x_max = R⁻¹ • (x_max - c) :=
    isOutwardUnitNormal_at_max_dist hν hx_max_fr hR_pos hsup_ball
  have hrad_ν : ∀ y ∈ frontier Ω, ‖ν y - ‖y - c‖⁻¹ • (y - c)‖ ≤ 1 / 4 :=
    norm_normal_sub_unitRay_le hopen hconn hν hρ₀ hx_max_fr hν_xmax hr_pos
      (fun y hy ↦ hx_min_le hy) hK_pos hosc_nn h2K_δ horth_ν
  have hsub_ball : ball c r ⊆ Ω := by
    have hdisj_fr : Disjoint (ball c r) (frontier Ω) :=
      Set.disjoint_left.mpr fun z hzr hzfr ↦
        not_lt_of_ge (hx_min_le hzfr) (by simpa [mem_ball, dist_eq_norm] using hzr)
    obtain ⟨hin_min, -⟩ := touchingBall_centers_of_isOutwardUnitNormal hν hρ₀ hx_min_fr
    let t : ℝ := ρ₀ / 4
    have ht_pos : 0 < t := by positivity
    let z₀ : Euc[n + 1] := x_min - t • ν x_min
    have hz₀_Ω : z₀ ∈ Ω := hin_min <| by
      rw [mem_ball, dist_eq_norm,
        show z₀ - (x_min - ρ₀ • ν x_min) = (3 * ρ₀ / 4) • ν x_min by dsimp [z₀, t]; module,
        norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 3 * ρ₀ / 4),
        ((isOutwardUnitNormal_iff Ω ν).mp hν x_min hx_min_fr).1, mul_one]
      linarith
    have hz₀_ball : z₀ ∈ ball c r := by
      let u_min : Euc[n + 1] := r⁻¹ • (x_min - c)
      have hu_min : ‖u_min‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos),
          show ‖x_min - c‖ = r from rfl, inv_mul_cancel₀ hr_pos.ne']
      have hxmin_eq : x_min - c = r • u_min := by simp [u_min, smul_smul, hr_pos.ne']
      have hz₀_sub : z₀ - c = (r - t) • u_min - t • (ν x_min - u_min) := by
        dsimp [z₀]; rw [sub_right_comm, hxmin_eq]; module
      have hrt_pos : 0 < r - t := by dsimp [t]; linarith
      have hν_min : ‖ν x_min - u_min‖ ≤ 1 / 4 := hrad_ν x_min hx_min_fr
      rw [mem_ball, dist_eq_norm, hz₀_sub]
      calc ‖(r - t) • u_min - t • (ν x_min - u_min)‖
          ≤ ‖(r - t) • u_min‖ + ‖t • (ν x_min - u_min)‖ := norm_sub_le _ _
        _ = (r - t) + t * ‖ν x_min - u_min‖ := by
            rw [norm_smul (r - t) u_min, norm_smul t (ν x_min - u_min), Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_pos hrt_pos, abs_of_pos ht_pos, hu_min, mul_one]
        _ ≤ (r - t) + t * (1 / 4) := by linarith [mul_le_mul_of_nonneg_left hν_min ht_pos.le]
        _ < r := by linarith
    exact subset_of_isPreconnected_disjoint_frontier_open hopen (convex_ball c r).isPreconnected
      hdisj_fr ⟨z₀, hz₀_ball, hz₀_Ω⟩
  obtain ⟨Ψ, hΨ_W, hdiffeo, hΨ_bd⟩ := exists_radial_graph_diffeo hopen hν hρ₀
    (mul_nonneg hK_pos.le hosc_nn) hr_pos hr_le_R hsub_ball hsup_ball
    hRr_le (hRr_le.trans hCrad_δ) hr_ge_half horth_ν hrad_ν
  have hC_rad_le : C_rad * δ ≤ C * δ :=
    mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hosc_nn
  exact ⟨c, r, R, hr_pos, hr_le_R, ⟨hsub_ball, hsup_ball⟩,
    hRr_le.trans hC_rad_le, Ψ, hΨ_W, hdiffeo, hΨ_bd⟩

end HypersurfaceRigidity
