/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Minimax.LocalMinimax.SchurHessian

import PaperLib.Analysis.Calculus.SecondOrderTaylor
import PaperLib.Optimization.Minimax.DanskinEnvelope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Local Minimax Optimality: First- and Second-Order Necessary and Sufficient Conditions

Coordinate-free local minimax theory on real Hilbert spaces under standard Lean axioms, following
Jin–Netrapalli–Jordan (2020):

## Main definitions

* `PaperLib.Optimization.supValue`: unconstrained upper envelope `x ↦ sSup (Set.range (U x))`.
* `PaperLib.Optimization.IsLocalMinimax`: local minimax optimality via vanishing radius schedules
  `h δ → 0⁺` as `δ → 0⁺`.

## Main results

* `PaperLib.Optimization.le_supValue_of_bddAbove`,
  `PaperLib.Optimization.isLocalMinimax_iff_sSup_of_bddAbove`,
  `PaperLib.Optimization.isLocalMinimax_iff_exists_le`: upper envelope bounds, `sSup` bridge, and
  compact-ball attainment equivalence in proper spaces.
* `PaperLib.Optimization.IsLocalMinimax.grad_eq_zero`: first-order stationarity
  `(∇_x f, ∇_y f) = (0, 0)` under `C¹`.
* `PaperLib.Optimization.IsLocalMinimax.isNegSemidefOp_hessSndSnd`,
  `PaperLib.Optimization.IsLocalMinimax.isPosSemidefOp_schurHessian_of_coercive`,
  `PaperLib.Optimization.IsLocalMinimax.isNegDefOp_and_isPosSemidefOp_schurHessian`: second-order
  necessary conditions.
* `PaperLib.Optimization.isLocalMinimax_of_second_order_coercive`,
  `PaperLib.Optimization.isLocalMinimax_of_second_order`,
  `PaperLib.Optimization.isLocalMinimax_of_localSaddle`: second-order sufficient conditions and
  local saddle embedding.

## References

* C. Jin, P. Netrapalli, and M. I. Jordan, *What is Local Optimality in Nonconvex-Nonconcave
  Minimax Optimization*, ICML 2020 (arXiv:1902.00618).
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer, 1998,
  doi:10.1007/978-3-642-02431-3.
* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, doi:10.1007/978-3-319-48311-5.
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology TauCeti
open scoped ContDiff InnerProductSpace

namespace PaperLib.Optimization

section LocalMinimax

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Unconstrained supremum value function `x ↦ sSup (Set.range (U x))` for `U : X → Y → ℝ`
(complementing the constrained compact-set supremum envelope). -/
@[expose]
def supValue (U : X → Y → ℝ) (x : X) : ℝ := sSup (Set.range (U x))

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] in
/-- Definitional formula for `PaperLib.Optimization.supValue`. -/
theorem supValue_def (U : X → Y → ℝ) (x : X) :
    supValue U x = sSup (Set.range (U x)) := rfl

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] in
/-- Pointwise upper bound `U x y ≤ supValue U x` when `Set.range (U x)` is bounded above. -/
theorem le_supValue_of_bddAbove {U : X → Y → ℝ} {x : X} (hbdd : BddAbove (Set.range (U x)))
    (y : Y) : U x y ≤ supValue U x :=
  le_csSup hbdd ⟨y, rfl⟩

/-- **Local minimax optimality** (Jin–Netrapalli–Jordan 2020, Definition 14): `(x₀, y₀)` is a
local minimax point of `f : X → Y → ℝ` if `y₀` is a local maximizer of `f x₀` and there exist
`δ₀ > 0` and a radius schedule `h : ℝ → ℝ` with `h δ → 0` as `δ → 0⁺` such that for every
`δ ∈ (0, δ₀]` and `x ∈ closedBall x₀ δ`, `f x₀ y₀ ≤ sup_{y ∈ closedBall y₀ (h δ)} f x y`. -/
@[expose]
def IsLocalMinimax (f : X → Y → ℝ) (x₀ : X) (y₀ : Y) : Prop :=
  IsLocalMax (f x₀) y₀ ∧
    ∃ δ₀ > 0, ∃ h : ℝ → ℝ, Tendsto h (𝓝[>] 0) (𝓝 0) ∧
      ∀ δ ∈ Set.Ioc 0 δ₀, ∀ x ∈ Metric.closedBall x₀ δ,
        ∀ ε > 0, ∃ y ∈ Metric.closedBall y₀ (h δ), f x₀ y₀ - ε < f x y

omit [InnerProductSpace ℝ X] [CompleteSpace X] [InnerProductSpace ℝ Y] [CompleteSpace Y] in
/-- Definitional formula for `PaperLib.Optimization.IsLocalMinimax`. -/
theorem isLocalMinimax_def (f : X → Y → ℝ) (x₀ : X) (y₀ : Y) :
    IsLocalMinimax f x₀ y₀ =
      (IsLocalMax (f x₀) y₀ ∧
        ∃ δ₀ > 0, ∃ h : ℝ → ℝ, Tendsto h (𝓝[>] 0) (𝓝 0) ∧
          ∀ δ ∈ Set.Ioc 0 δ₀, ∀ x ∈ Metric.closedBall x₀ δ,
            ∀ ε > 0, ∃ y ∈ Metric.closedBall y₀ (h δ), f x₀ y₀ - ε < f x y) := rfl

omit [InnerProductSpace ℝ X] [CompleteSpace X] [InnerProductSpace ℝ Y] [CompleteSpace Y] in
/-- Characterization of `PaperLib.Optimization.IsLocalMinimax`. -/
@[grind =]
theorem isLocalMinimax_iff {f : X → Y → ℝ} {x₀ : X} {y₀ : Y} :
    IsLocalMinimax f x₀ y₀ ↔
      IsLocalMax (f x₀) y₀ ∧
        ∃ δ₀ > 0, ∃ h : ℝ → ℝ, Tendsto h (𝓝[>] 0) (𝓝 0) ∧
          ∀ δ ∈ Set.Ioc 0 δ₀, ∀ x ∈ Metric.closedBall x₀ δ,
            ∀ ε > 0, ∃ y ∈ Metric.closedBall y₀ (h δ), f x₀ y₀ - ε < f x y := Iff.rfl

omit [InnerProductSpace ℝ X] [CompleteSpace X] [InnerProductSpace ℝ Y] [CompleteSpace Y] in
/-- Bridge to `sSup` under explicit local upper boundedness of `f x` on `closedBall y₀ (h δ)`. -/
theorem isLocalMinimax_iff_sSup_of_bddAbove {f : X → Y → ℝ} {x₀ : X} {y₀ : Y}
    (hbdd : ∃ r₀ > 0, ∀ x ∈ Metric.closedBall x₀ r₀, ∀ r ∈ Set.Icc 0 r₀,
      BddAbove ((f x) '' Metric.closedBall y₀ r)) :
    IsLocalMinimax f x₀ y₀ ↔
      IsLocalMax (f x₀) y₀ ∧
        ∃ δ₀ > 0, ∃ h : ℝ → ℝ, (∀ δ ∈ Set.Ioc 0 δ₀, 0 ≤ h δ) ∧ Tendsto h (𝓝[>] 0) (𝓝 0) ∧
          ∀ δ ∈ Set.Ioc 0 δ₀, ∀ x ∈ Metric.closedBall x₀ δ,
            f x₀ y₀ ≤ sSup ((f x) '' Metric.closedBall y₀ (h δ)) := by
  obtain ⟨r₀, hr₀, hbdd'⟩ := hbdd
  constructor
  · rintro ⟨hmax, δ₀, hδ₀, h, htend, hprop⟩
    obtain ⟨δ₁, hδ₁, hle_r₀⟩ := Metric.mem_nhdsWithin_iff.1 (htend.eventually (ge_mem_nhds hr₀))
    let δ' : ℝ := min δ₀ (min r₀ (δ₁ / 2))
    have hδ' : 0 < δ' := lt_min hδ₀ (lt_min hr₀ (half_pos hδ₁))
    refine ⟨hmax, δ', hδ', h, fun δ hδ ↦ ?_, htend, fun δ hδ x hx ↦ ?_⟩
    · obtain ⟨y, hy, -⟩ := hprop δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩ x₀
        (Metric.mem_closedBall_self hδ.1.le) 1 zero_lt_one
      exact dist_nonneg.trans (Metric.mem_closedBall.1 hy)
    · have hδ0 : δ ∈ Set.Ioc 0 δ₀ := ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
      have hh_nn : 0 ≤ h δ := by
        obtain ⟨y, hy, -⟩ := hprop δ hδ0 x₀ (Metric.mem_closedBall_self hδ.1.le) 1 zero_lt_one
        exact dist_nonneg.trans (Metric.mem_closedBall.1 hy)
      have hh_le : h δ ≤ r₀ := hle_r₀ ⟨by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ.1]
        exact (hδ.2.trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt
          (half_lt_self hδ₁), hδ.1⟩
      have hx_r₀ : x ∈ Metric.closedBall x₀ r₀ :=
        Metric.closedBall_subset_closedBall
          (hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _))) hx
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨y, hyB, hyval⟩ := hprop δ hδ0 x hx ε hε
      have hle_sup : f x y ≤ sSup ((f x) '' Metric.closedBall y₀ (h δ)) :=
        le_csSup (hbdd' x hx_r₀ (h δ) ⟨hh_nn, hh_le⟩) ⟨y, hyB, rfl⟩
      linarith
  · rintro ⟨hmax, δ₀, hδ₀, h, hnn, htend, hsup⟩
    refine ⟨hmax, δ₀, hδ₀, h, htend, fun δ hδ x hx ε hε ↦ ?_⟩
    have hne : ((f x) '' Metric.closedBall y₀ (h δ)).Nonempty :=
      ⟨f x y₀, y₀, Metric.mem_closedBall_self (hnn δ hδ), rfl⟩
    obtain ⟨_, ⟨y, hyB, rfl⟩, hygt⟩ :=
      exists_lt_of_lt_csSup hne (lt_of_lt_of_le (sub_lt_self _ hε) (hsup δ hδ x hx))
    exact ⟨y, hyB, hygt⟩

omit [InnerProductSpace ℝ X] [CompleteSpace X] [InnerProductSpace ℝ Y] [CompleteSpace Y] in
/-- Compact-ball attainment equivalence for `IsLocalMinimax` in proper spaces (e.g.
finite-dimensional Hilbert spaces) when `f` is continuous near `(x₀, y₀)`. -/
theorem isLocalMinimax_iff_exists_le [ProperSpace Y] {f : X → Y → ℝ} {x₀ : X} {y₀ : Y}
    (hev_cont : ∀ᶠ p : X × Y in 𝓝 (x₀, y₀), ContinuousAt (f p.1) p.2) :
    IsLocalMinimax f x₀ y₀ ↔
      IsLocalMax (f x₀) y₀ ∧
        ∃ δ₀ > 0, ∃ h : ℝ → ℝ, Tendsto h (𝓝[>] 0) (𝓝 0) ∧
          ∀ δ ∈ Set.Ioc 0 δ₀, ∀ x ∈ Metric.closedBall x₀ δ,
            ∃ y ∈ Metric.closedBall y₀ (h δ), f x₀ y₀ ≤ f x y := by
  constructor
  · rintro ⟨hmax, δ₀, hδ₀, h, htend, hprop⟩
    obtain ⟨r₀, hr₀, hr₀_cont⟩ := Metric.eventually_nhds_iff.1 hev_cont
    obtain ⟨δ₁, hδ₁, hle_r⟩ :=
      Metric.mem_nhdsWithin_iff.1 (htend.eventually (ge_mem_nhds (half_pos hr₀)))
    let δ' : ℝ := min δ₀ (min (r₀ / 2) (δ₁ / 2))
    have hδ' : 0 < δ' := lt_min hδ₀ (lt_min (half_pos hr₀) (half_pos hδ₁))
    refine ⟨hmax, δ', hδ', h, htend, fun δ hδ x hx ↦ ?_⟩
    have hδ0 : δ ∈ Set.Ioc 0 δ₀ := ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
    have hh_nn : 0 ≤ h δ := by
      obtain ⟨y, hy, -⟩ := hprop δ hδ0 x₀ (Metric.mem_closedBall_self hδ.1.le) 1 zero_lt_one
      exact dist_nonneg.trans (Metric.mem_closedBall.1 hy)
    have hh_le : h δ ≤ r₀ / 2 := hle_r ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ.1]
      exact (hδ.2.trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt
        (half_lt_self hδ₁), hδ.1⟩
    have hcont_on : ContinuousOn (f x) (Metric.closedBall y₀ (h δ)) := fun y hy ↦ by
      have hdist : dist (x, y) (x₀, y₀) < r₀ := by
        rw [Prod.dist_eq, max_lt_iff]
        have hx' : dist x x₀ ≤ r₀ / 2 :=
          (Metric.mem_closedBall.1 hx).trans
            (hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _)))
        exact ⟨hx'.trans_lt (half_lt_self hr₀),
          ((Metric.mem_closedBall.1 hy).trans hh_le).trans_lt (half_lt_self hr₀)⟩
      exact (hr₀_cont hdist).continuousWithinAt
    obtain ⟨y, hyB, hymax⟩ := (isCompact_closedBall y₀ (h δ)).exists_isMaxOn
      ⟨y₀, Metric.mem_closedBall_self hh_nn⟩ hcont_on
    refine ⟨y, hyB, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
    obtain ⟨y', hy'B, hy'val⟩ := hprop δ hδ0 x hx ε hε
    have hy'le : f x y' ≤ f x y := hymax hy'B
    linarith
  · rintro ⟨hmax, δ₀, hδ₀, h, htend, hle⟩
    refine ⟨hmax, δ₀, hδ₀, h, htend, fun δ hδ x hx ε hε ↦ ?_⟩
    obtain ⟨y, hyB, hyval⟩ := hle δ hδ x hx
    exact ⟨y, hyB, by linarith⟩

/-- **First-order necessary condition for local minimax points** (Jin–Netrapalli–Jordan 2020,
Proposition 19): if `(x₀, y₀)` is a local minimax point of `f` and `Function.uncurry f` is `C¹` at
`(x₀, y₀)`, then `gradFst f x₀ y₀ = 0 ∧ gradSnd f x₀ y₀ = 0`. -/
theorem IsLocalMinimax.grad_eq_zero {f : X → Y → ℝ} {x₀ : X} {y₀ : Y}
    (hf : ContDiffAt ℝ 1 (Function.uncurry f) (x₀, y₀)) (hlm : IsLocalMinimax f x₀ y₀) :
    gradFst f x₀ y₀ = 0 ∧ gradSnd f x₀ y₀ = 0 := by
  have hgs : gradSnd f x₀ y₀ = 0 := by
    have hmax : IsLocalMax (f x₀) y₀ := hlm.1
    rw [gradSnd_def, gradient, hmax.fderiv_eq_zero, map_zero]
  refine ⟨?_, hgs⟩
  by_contra hgx_ne
  set g : X := gradFst f x₀ y₀
  have hgn_pos : 0 < ‖g‖ := norm_pos_iff.2 hgx_ne
  have hev_diff : ∀ᶠ p : X × Y in 𝓝 (x₀, y₀), DifferentiableAt ℝ (Function.uncurry f) p :=
    (hf.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt one_ne_zero
  have hev_small : ∀ᶠ p : X × Y in 𝓝 (x₀, y₀),
      DifferentiableAt ℝ (Function.uncurry f) p ∧ ‖gradFst f p.1 p.2 - g‖ ≤ ‖g‖ / 2 := by
    filter_upwards [hev_diff,
      (continuousAt_gradFst_of_contDiffAt hf).eventually
        (Metric.closedBall_mem_nhds g (half_pos hgn_pos))] with p hpd hpb
    exact ⟨hpd, mem_closedBall_iff_norm.1 hpb⟩
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.1 hev_small
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.eventually_nhds_iff.1 hlm.1
  obtain ⟨δ₀, hδ₀_pos, h, htend, hprop⟩ := hlm.2
  let r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  obtain ⟨δ₁, hδ₁_pos, hle_r⟩ := Metric.mem_nhdsWithin_iff.1 (htend.eventually (gt_mem_nhds hr_pos))
  let δ : ℝ := min (δ₀ / 2) (min (r / 2) (δ₁ / 2))
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (lt_min (half_pos hr_pos) (half_pos hδ₁_pos))
  have hδ_mem : δ ∈ Set.Ioc 0 δ₀ :=
    ⟨hδ_pos, (min_le_left _ _).trans (half_lt_self hδ₀_pos).le⟩
  have hh_lt_r : h δ < r := hle_r ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₁_pos)), hδ_pos⟩
  let x : X := x₀ - (δ / ‖g‖) • g
  have hx_sub : x - x₀ = -((δ / ‖g‖) • g) := by
    simp only [x, sub_eq_add_neg, add_assoc]
    abel
  have hx_dist : dist x x₀ = δ := by
    rw [dist_eq_norm, hx_sub, norm_neg, norm_smul, Real.norm_of_nonneg (div_pos hδ_pos hgn_pos).le,
      div_mul_cancel₀ _ hgn_pos.ne']
  obtain ⟨y, hy_ball, hy_gt⟩ := hprop δ hδ_mem x (by rw [Metric.mem_closedBall, hx_dist])
    (δ * ‖g‖ / 4) (by positivity)
  have hy_lt_r : dist y y₀ < r := (Metric.mem_closedBall.1 hy_ball).trans_lt hh_lt_r
  have hy_max : f x₀ y ≤ f x₀ y₀ := hr₂ (hy_lt_r.trans_le (min_le_right _ _))
  let φ : ℝ → ℝ := fun t ↦ f (x₀ + t • (x - x₀)) y
  let φ' : ℝ → ℝ := fun t ↦ ⟪gradFst f (x₀ + t • (x - x₀)) y, x - x₀⟫_ℝ
  have hφ_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hpt_dist : dist (x₀ + t • (x - x₀), y) (x₀, y₀) < r₁ := by
      rw [Prod.dist_eq, max_lt_iff]
      have hx_seg : dist (x₀ + t • (x - x₀)) x₀ < r₁ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
        have hle1 : t * ‖x - x₀‖ ≤ 1 * δ := by
          rw [← dist_eq_norm, hx_dist]
          exact mul_le_mul ht.2 le_rfl hδ_pos.le zero_le_one
        have hδ_lt_r : δ < r :=
          (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_pos))
        linarith [min_le_left r₁ r₂]
      exact ⟨hx_seg, hy_lt_r.trans_le (min_le_left _ _)⟩
    have hpair_d := (hr₁ hpt_dist).1
    have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • (x - x₀)) (x - x₀) t := by
      simpa using ((hasDerivAt_id t).smul_const (x - x₀)).const_add x₀
    have hf1 : HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gradFst f (x₀ + t • (x - x₀)) y))
        (x₀ + t • (x - x₀)) := by
      rw [gradFst_eq_toDual_symm_of_differentiableAt hpair_d]
      have hm : HasFDerivAt (fun e : X ↦ (e, y)) (ContinuousLinearMap.inl ℝ X Y)
          (x₀ + t • (x - x₀)) := hasFDerivAt_prodMk_left _ y
      have hs := hpair_d.hasFDerivAt.comp (x₀ + t • (x - x₀)) hm
      refine (hs.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
      ext v
      change _ = ⟪(toDual ℝ X).symm _, v⟫_ℝ
      rw [← toDual_apply_apply, (toDual ℝ X).apply_symm_apply]
    simpa [φ, φ', Function.comp_def] using hf1.comp_hasDerivAt t hline
  obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one
    (fun t ht ↦ (hφ_diff t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hφ_diff t (Set.Ioo_subset_Icc_self ht))
  simp only [sub_zero, div_one, φ, zero_smul, add_zero, one_smul, add_sub_cancel] at hslope
  have hθ_dist : dist (x₀ + θ • (x - x₀), y) (x₀, y₀) < r₁ := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, hy_lt_r.trans_le (min_le_left _ _)⟩
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ.1.le, ← dist_eq_norm,
      hx_dist]
    have hδ_lt_r : δ < r :=
      (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_pos))
    exact (by nlinarith [hθ.2] : θ * δ < r).trans_le (min_le_left _ _)
  have hgrad_err : ‖gradFst f (x₀ + θ • (x - x₀)) y - g‖ ≤ ‖g‖ / 2 := (hr₁ hθ_dist).2
  have hinner_g : ⟪g, x - x₀⟫_ℝ = -(δ * ‖g‖) := by
    rw [hx_sub, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hgn_pos.ne']
  have hinner_err : |⟪gradFst f (x₀ + θ • (x - x₀)) y - g, x - x₀⟫_ℝ| ≤ δ * ‖g‖ / 2 := by
    calc |⟪gradFst f (x₀ + θ • (x - x₀)) y - g, x - x₀⟫_ℝ|
        ≤ ‖gradFst f (x₀ + θ • (x - x₀)) y - g‖ * ‖x - x₀‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖g‖ / 2) * δ := by
          rw [← dist_eq_norm x x₀, hx_dist]
          exact mul_le_mul_of_nonneg_right hgrad_err hδ_pos.le
      _ = δ * ‖g‖ / 2 := by ring
  have hsplit_inner : φ' θ =
      ⟪g, x - x₀⟫_ℝ + ⟪gradFst f (x₀ + θ • (x - x₀)) y - g, x - x₀⟫_ℝ := by
    change ⟪gradFst f (x₀ + θ • (x - x₀)) y, x - x₀⟫_ℝ = _
    rw [← inner_add_left, add_sub_cancel]
  have hdg : 0 < δ * ‖g‖ := mul_pos hδ_pos hgn_pos
  linarith [(abs_le.1 hinner_err).2]

omit [CompleteSpace X] in
/-- **Second-order necessary condition (dual concavity)** without nondegeneracy:
at any `C²` local minimax point `(x₀, y₀)`, `hessSndSnd f x₀ y₀` is negative semidefinite. -/
theorem IsLocalMinimax.isNegSemidefOp_hessSndSnd {f : X → Y → ℝ} {x₀ : X} {y₀ : Y}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x₀, y₀)) (hlm : IsLocalMinimax f x₀ y₀) :
    IsNegSemidefOp (hessSndSnd f x₀ y₀) := by
  intro w
  have hf_slice : ContDiffAt ℝ 2 (f x₀) y₀ := hf.comp y₀ (contDiffAt_const.prodMk contDiffAt_id)
  have hmax0 : IsLocalMax (fun y ↦ f x₀ y - (0 : ℝ)) y₀ := by
    simpa only [sub_zero] using hlm.1
  have hle := ContDiff.fderiv_two_le_of_isLocalMax hf_slice contDiffAt_const hmax0 w
  have hzero : fderiv ℝ (fderiv ℝ (fun _ : Y ↦ (0 : ℝ))) y₀ w w = 0 := by simp
  rw [hzero] at hle
  have heq : fderiv ℝ (fderiv ℝ (f x₀)) y₀ w w = ⟪hessSndSnd f x₀ y₀ w, w⟫_ℝ := by
    change fderiv ℝ (fderiv ℝ (fun y ↦ Function.uncurry f (x₀, y))) y₀ w w = _
    rw [TauCeti.fderiv_fderiv_slice_right_apply hf w w, inner_hessSndSnd_eq hf]
  linarith

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] in
private lemma isMaxOn_ball_of_hessSndSnd_coercive {f : X → Y → ℝ} {x : X} {y₀ y₁ : Y}
    {r c : ℝ} (hc : 0 < c)
    (hdiff : ∀ y ∈ Metric.ball y₀ r,
      DifferentiableAt ℝ (f x) y ∧ DifferentiableAt ℝ (gradSnd f x) y ∧
        ∀ v : Y, ⟪hessSndSnd f x y v, v⟫_ℝ ≤ -c * ‖v‖ ^ 2)
    (hy₁ : y₁ ∈ Metric.ball y₀ r) (hgs : gradSnd f x y₁ = 0) :
    IsMaxOn (f x) (Metric.ball y₀ r) y₁ := by
  intro y₂ hy₂
  by_cases h_eq : y₂ = y₁
  · subst h_eq; exact le_rfl
  let φ : ℝ → ℝ := fun t ↦ f x (y₁ + t • (y₂ - y₁))
  let ψ : ℝ → ℝ := fun t ↦ ⟪gradSnd f x (y₁ + t • (y₂ - y₁)), y₂ - y₁⟫_ℝ
  let ψ' : ℝ → ℝ := fun t ↦ ⟪hessSndSnd f x (y₁ + t • (y₂ - y₁)) (y₂ - y₁), y₂ - y₁⟫_ℝ
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, y₁ + t • (y₂ - y₁) ∈ Metric.ball y₀ r := fun t ht ↦ by
    simpa [add_sub_cancel_left] using (convex_ball y₀ r).add_smul_sub_mem hy₁ hy₂ ht
  have hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (ψ t) t := fun t ht ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ y₁ + s • (y₂ - y₁)) (y₂ - y₁) t := by
      simpa using ((hasDerivAt_id t).smul_const (y₂ - y₁)).const_add y₁
    have hfd : HasFDerivAt (f x) (innerSL ℝ (gradSnd f x (y₁ + t • (y₂ - y₁))))
        (y₁ + t • (y₂ - y₁)) :=
      _root_.Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.1
        (hdiff _ (hseg t ht)).1.hasGradientAt
    simpa [φ, ψ, Function.comp_def] using hfd.comp_hasDerivAt t hline
  obtain ⟨θ, hθ, hslope1⟩ := exists_hasDerivAt_eq_slope φ ψ zero_lt_one
    (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hφ t (Set.Ioo_subset_Icc_self ht))
  have hψ : ∀ t ∈ Set.Icc (0 : ℝ) θ, HasDerivAt ψ (ψ' t) t := fun t ht ↦ by
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hθ.2.le⟩
    have hline : HasDerivAt (fun s : ℝ ↦ y₁ + s • (y₂ - y₁)) (y₂ - y₁) t := by
      simpa using ((hasDerivAt_id t).smul_const (y₂ - y₁)).const_add y₁
    have hgd := (hdiff _ (hseg t ht01)).2.1.hasFDerivAt.comp_hasDerivAt t hline
    have hdin := hgd.inner ℝ (hasDerivAt_const t (y₂ - y₁))
    simp only [Function.comp_def, inner_zero_right, zero_add] at hdin
    exact hdin
  obtain ⟨η, hη, hslope2⟩ := exists_hasDerivAt_eq_slope ψ ψ' hθ.1
    (fun t ht ↦ (hψ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hψ t (Set.Ioo_subset_Icc_self ht))
  have hneg : ψ' η ≤ 0 := by
    have hbd := (hdiff _ (hseg η ⟨hη.1.le, hη.2.le.trans hθ.2.le⟩)).2.2 (y₂ - y₁)
    have hnn : 0 ≤ c * ‖y₂ - y₁‖ ^ 2 := by positivity
    linarith
  have hψ0 : ψ 0 = 0 := by simp [ψ, hgs]
  rw [hψ0, sub_zero, sub_zero, eq_comm, div_eq_iff hθ.1.ne'] at hslope2
  have hψθ_le : ψ θ ≤ 0 := by
    rw [hslope2]
    exact mul_nonpos_of_nonpos_of_nonneg hneg hθ.1.le
  simp only [φ, zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero, div_one] at hslope1
  change f x y₂ ≤ f x y₁
  linarith

omit [CompleteSpace X] in
private lemma exists_ball_hessSndSnd_coercive {f : X → Y → ℝ} {x₀ : X} {y₀ : Y}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x₀, y₀)) {c_y : ℝ} (hc_y : 0 < c_y)
    (hco : ∀ v : Y, ⟪hessSndSnd f x₀ y₀ v, v⟫_ℝ ≤ -c_y * ‖v‖ ^ 2) :
    ∃ ρ > 0, ∀ x ∈ Metric.ball x₀ ρ, ∀ y ∈ Metric.ball y₀ ρ,
      DifferentiableAt ℝ (f x) y ∧ DifferentiableAt ℝ (gradSnd f x) y ∧
        ∀ v : Y, ⟪hessSndSnd f x y v, v⟫_ℝ ≤ -(c_y / 2) * ‖v‖ ^ 2 := by
  have hcd_gs := contDiffAt_gradSnd_uncurry hf
  have hev : ∀ᶠ p : X × Y in 𝓝 (x₀, y₀),
      DifferentiableAt ℝ (Function.uncurry f) p ∧
      DifferentiableAt ℝ (fun q : X × Y ↦ gradSnd f q.1 q.2) p ∧
      ‖hessSndSnd f p.1 p.2 - hessSndSnd f x₀ y₀‖ ≤ c_y / 2 := by
    filter_upwards [(hf.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt (by norm_num),
      (hcd_gs.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt one_ne_zero,
      (continuousAt_hessSndSnd_of_contDiffAt hf).eventually
        (Metric.closedBall_mem_nhds _ (half_pos hc_y))] with p hp1 hp2 hp3
    exact ⟨hp1, hp2, mem_closedBall_iff_norm.1 hp3⟩
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ρ, hρ_pos, fun x hx y hy ↦ ?_⟩
  have hxy : dist (x, y) (x₀, y₀) < ρ := by rw [Prod.dist_eq, max_lt_iff]; exact ⟨hx, hy⟩
  obtain ⟨hd1, hd2, hnorm⟩ := hρ hxy
  have hf_diff : DifferentiableAt ℝ (f x) y := by
    simpa [Function.comp_def] using
      (hd1.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)).differentiableAt
  have hgs_diff : DifferentiableAt ℝ (gradSnd f x) y := by
    simpa [Function.comp_def] using
      (hd2.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)).differentiableAt
  refine ⟨hf_diff, hgs_diff, fun v ↦ ?_⟩
  have hdiff_in : ⟪hessSndSnd f x y v, v⟫_ℝ - ⟪hessSndSnd f x₀ y₀ v, v⟫_ℝ ≤
      (c_y / 2) * ‖v‖ ^ 2 := by
    calc ⟪hessSndSnd f x y v, v⟫_ℝ - ⟪hessSndSnd f x₀ y₀ v, v⟫_ℝ
        = ⟪(hessSndSnd f x y - hessSndSnd f x₀ y₀) v, v⟫_ℝ := by
          rw [sub_apply, inner_sub_left]
      _ ≤ ‖(hessSndSnd f x y - hessSndSnd f x₀ y₀) v‖ * ‖v‖ := real_inner_le_norm _ _
      _ ≤ (‖hessSndSnd f x y - hessSndSnd f x₀ y₀‖ * ‖v‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
      _ ≤ ((c_y / 2) * ‖v‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hnorm (norm_nonneg v)) (norm_nonneg v)
      _ = (c_y / 2) * ‖v‖ ^ 2 := by ring
  linarith [hco v]

/-- **Second-order necessary condition (Schur complement)** on general real Hilbert spaces under
coercive negative definiteness and invertibility of `hessSndSnd f x₀ y₀`. -/
theorem IsLocalMinimax.isPosSemidefOp_schurHessian_of_coercive {f : X → Y → ℝ} {x₀ : X} {y₀ : Y}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x₀, y₀)) (hlm : IsLocalMinimax f x₀ y₀)
    {c_y : ℝ} (hc_y : 0 < c_y) (hco : ∀ v : Y, ⟪hessSndSnd f x₀ y₀ v, v⟫_ℝ ≤ -c_y * ‖v‖ ^ 2)
    (hinv : (hessSndSnd f x₀ y₀).IsInvertible) :
    IsPosSemidefOp (schurHessian f x₀ y₀) := by
  have hgs : gradSnd f x₀ y₀ = 0 := (hlm.grad_eq_zero (hf.of_le (by norm_num))).2
  obtain ⟨r, hr0, hr_cd, _, hr_eq, _, _, hgrad_fderiv, hPhi_cd2, _⟩ :=
    exists_implicitBestResponse_schurHessian hf hgs hinv
  obtain ⟨ρ, hρ_pos, hρ⟩ := exists_ball_hessSndSnd_coercive hf hc_y hco
  obtain ⟨δ₀, hδ₀_pos, h, htend, hprop⟩ := hlm.2
  have hPhi_min : IsLocalMin (fun x ↦ f x (r x)) x₀ := by
    have hr_cont : ContinuousAt r x₀ := hr_cd.continuousAt
    have hev_y : ∀ᶠ x in 𝓝 x₀, r x ∈ Metric.ball y₀ ρ :=
      hr_cont.eventually (by rw [hr0]; exact Metric.ball_mem_nhds y₀ hρ_pos)
    have hev_x : ∀ᶠ x in 𝓝 x₀,
        x ∈ Metric.ball x₀ ρ ∧ r x ∈ Metric.ball y₀ ρ ∧ gradSnd f x (r x) = 0 :=
      Filter.inter_mem (Metric.ball_mem_nhds x₀ hρ_pos) (Filter.inter_mem hev_y hr_eq)
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.1 hev_x
    obtain ⟨δ₁, hδ₁_pos, hle_ρ⟩ := Metric.mem_nhdsWithin_iff.1
      (htend.eventually (gt_mem_nhds hρ_pos))
    let r₂ : ℝ := min δ₀ (min r₁ (δ₁ / 2))
    have hr₂_pos : 0 < r₂ := lt_min hδ₀_pos (lt_min hr₁_pos (half_pos hδ₁_pos))
    refine Metric.eventually_nhds_iff.2 ⟨r₂, hr₂_pos, fun x hx ↦ ?_⟩
    by_cases hx0 : x = x₀
    · subst hx0; exact le_rfl
    · set δ : ℝ := dist x x₀
      have hδ_pos : 0 < δ := dist_pos.2 hx0
      have hδ_lt_r₂ : δ < r₂ := Metric.mem_ball.1 hx
      have hδ_mem : δ ∈ Set.Ioc 0 δ₀ := ⟨hδ_pos, hδ_lt_r₂.le.trans (min_le_left _ _)⟩
      have hx_ball : x ∈ Metric.closedBall x₀ δ := by simp [δ]
      have hx_r₁ : dist x x₀ < r₁ := hδ_lt_r₂.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      obtain ⟨hx_ρ, hrx_ρ, hgx_0⟩ := hr₁ hx_r₁
      have hh_lt_ρ : h δ < ρ := hle_ρ ⟨by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
        exact lt_trans (hδ_lt_r₂.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
          (half_lt_self hδ₁_pos), hδ_pos⟩
      have hmax_x := isMaxOn_ball_of_hessSndSnd_coercive (half_pos hc_y) (hρ x hx_ρ) hrx_ρ hgx_0
      change f x₀ (r x₀) ≤ f x (r x)
      rw [hr0]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨y, hy_ball, hy_gt⟩ := hprop δ hδ_mem x hx_ball ε hε
      have hy_ρ : y ∈ Metric.ball y₀ ρ := (Metric.mem_closedBall.1 hy_ball).trans_lt hh_lt_ρ
      have hy_le : f x y ≤ f x (r x) := hmax_x hy_ρ
      linarith
  intro u
  have hmin0 : IsLocalMin (fun x ↦ f x (r x) - (0 : ℝ)) x₀ := by
    simpa only [sub_zero] using hPhi_min
  have hle := ContDiff.fderiv_two_le_of_isLocalMin hPhi_cd2 contDiffAt_const hmin0 u
  have hzero : fderiv ℝ (fderiv ℝ (fun _ : X ↦ (0 : ℝ))) x₀ u u = 0 := by simp
  rw [hzero] at hle
  have hfd_grad : fderiv ℝ (fun x ↦ f x (r x)) =ᶠ[𝓝 x₀]
      fun x ↦ innerSL ℝ (gradient (fun x'' ↦ f x'' (r x'')) x) :=
    (hPhi_cd2.eventually (by simp)).mono fun x hx ↦
      (hx.differentiableAt (by norm_num)).hasGradientAt.hasFDerivAt.fderiv
  have hfd_snd : fderiv ℝ (fderiv ℝ (fun x ↦ f x (r x))) x₀ =
      (innerSL ℝ).comp (schurHessian f x₀ y₀) := by
    rw [hfd_grad.fderiv_eq]
    exact ((innerSL ℝ).hasFDerivAt.comp x₀ hgrad_fderiv).fderiv
  have heq : fderiv ℝ (fderiv ℝ (fun x ↦ f x (r x))) x₀ u u =
      ⟪schurHessian f x₀ y₀ u, u⟫_ℝ := by
    rw [hfd_snd]; rfl
  linarith

/-- **Second-order necessary condition (Jin–Netrapalli–Jordan 2020, Theorem 17)** in finite
dimensions: at any `C²` local minimax point `(x₀, y₀)` with nonsingular `hessSndSnd f x₀ y₀`,
`hessSndSnd f x₀ y₀` is strictly negative definite and `schurHessian f x₀ y₀` is positive
semidefinite. -/
theorem IsLocalMinimax.isNegDefOp_and_isPosSemidefOp_schurHessian [FiniteDimensional ℝ Y]
    {f : X → Y → ℝ} {x₀ : X} {y₀ : Y}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x₀, y₀)) (hlm : IsLocalMinimax f x₀ y₀)
    (hinv : (hessSndSnd f x₀ y₀).IsInvertible) :
    IsNegDefOp (hessSndSnd f x₀ y₀) ∧ IsPosSemidefOp (schurHessian f x₀ y₀) := by
  have hneg := (hlm.isNegSemidefOp_hessSndSnd hf).isNegDefOp_of_isInvertible
    (isSymmetric_hessSndSnd hf) hinv
  obtain ⟨c_y, hc_y, hco⟩ := hneg.exists_le_neg_mul_norm_sq
  exact ⟨hneg, hlm.isPosSemidefOp_schurHessian_of_coercive hf hc_y hco hinv⟩

/-- **Second-order sufficient condition for local minimax optimality** on general real Hilbert
spaces under coercivity of `-hessSndSnd` and `schurHessian`. -/
theorem isLocalMinimax_of_second_order_coercive {f : X → Y → ℝ} {x₀ : X} {y₀ : Y}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x₀, y₀))
    (hgx : gradFst f x₀ y₀ = 0) (hgs : gradSnd f x₀ y₀ = 0)
    (hinv : (hessSndSnd f x₀ y₀).IsInvertible)
    {c_y c_s : ℝ} (hc_y : 0 < c_y) (hc_s : 0 < c_s)
    (hco_y : ∀ v : Y, ⟪hessSndSnd f x₀ y₀ v, v⟫_ℝ ≤ -c_y * ‖v‖ ^ 2)
    (hco_s : ∀ u : X, c_s * ‖u‖ ^ 2 ≤ ⟪schurHessian f x₀ y₀ u, u⟫_ℝ) :
    IsLocalMinimax f x₀ y₀ := by
  obtain ⟨ρ, hρ_pos, hρ⟩ := exists_ball_hessSndSnd_coercive hf hc_y hco_y
  have hmax : IsLocalMax (f x₀) y₀ :=
    Metric.eventually_nhds_iff.2 ⟨ρ, hρ_pos, fun y hy ↦
      isMaxOn_ball_of_hessSndSnd_coercive (half_pos hc_y)
        (hρ x₀ (Metric.mem_ball_self hρ_pos)) (Metric.mem_ball_self hρ_pos) hgs hy⟩
  obtain ⟨r, hr0, hr_cd, _, -, -, hPhi_fderiv, hgrad_fderiv, _, _⟩ :=
    exists_implicitBestResponse_schurHessian hf hgs hinv
  let Φ : X → ℝ := fun x ↦ f x (r x)
  have hgrad_phi0 : gradient Φ x₀ = 0 := by
    have h0 := hPhi_fderiv.self_of_nhds
    rw [hr0, hgx] at h0
    exact (_root_.Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.2 h0).gradient
  have hev_grad : ∀ᶠ x in 𝓝 x₀,
      ‖gradient Φ x - schurHessian f x₀ y₀ (x - x₀)‖ ≤ (c_s / 2) * ‖x - x₀‖ := by
    have hl := (Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO.1 hgrad_fderiv))
      (half_pos hc_s)
    filter_upwards [hl] with x hx
    simpa [Φ, hgrad_phi0] using hx
  have hev_lip : ∀ᶠ x in 𝓝 x₀, ‖r x - y₀‖ ≤ (‖fderiv ℝ r x₀‖ + 1) * ‖x - x₀‖ := by
    have hfd := hr_cd.differentiableAt one_ne_zero |>.hasFDerivAt
    have hl := (Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO.1 hfd)) zero_lt_one
    filter_upwards [hl] with x hx
    have hadd : r x - y₀ = fderiv ℝ r x₀ (x - x₀) + (r x - r x₀ - fderiv ℝ r x₀ (x - x₀)) := by
      rw [hr0]; abel
    have htri : ‖r x - y₀‖ ≤ ‖fderiv ℝ r x₀ (x - x₀)‖ + ‖r x - r x₀ - fderiv ℝ r x₀ (x - x₀)‖ :=
      hadd ▸ norm_add_le _ _
    have hop := ContinuousLinearMap.le_opNorm (fderiv ℝ r x₀) (x - x₀)
    have hle1 : ‖fderiv ℝ r x₀ (x - x₀)‖ + ‖r x - r x₀ - fderiv ℝ r x₀ (x - x₀)‖ ≤
        (‖fderiv ℝ r x₀‖ + 1) * ‖x - x₀‖ := by
      linarith [show 1 * ‖x - x₀‖ = ‖x - x₀‖ from one_mul _]
    exact htri.trans hle1
  have hgood : ∀ᶠ x in 𝓝 x₀,
      HasFDerivAt Φ (innerSL ℝ (gradFst f x (r x))) x ∧
      ‖gradient Φ x - schurHessian f x₀ y₀ (x - x₀)‖ ≤ (c_s / 2) * ‖x - x₀‖ ∧
      ‖r x - y₀‖ ≤ (‖fderiv ℝ r x₀‖ + 1) * ‖x - x₀‖ :=
    Filter.inter_mem hPhi_fderiv (Filter.inter_mem hev_grad hev_lip)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.1 hgood
  let h : ℝ → ℝ := fun δ ↦ (‖fderiv ℝ r x₀‖ + 1) * δ
  have htend : Tendsto h (𝓝[>] 0) (𝓝 0) :=
    (continuous_const.mul continuous_id).continuousWithinAt.tendsto.trans (by simp)
  refine ⟨hmax, δ₀ / 2, half_pos hδ₀_pos, h, htend, fun δ hδ x hx ε hε ↦ ?_⟩
  have hx_lt : dist x x₀ < δ₀ := (Metric.mem_closedBall.1 hx).trans_lt
    (hδ.2.trans_lt (half_lt_self hδ₀_pos))
  have hr_ball : r x ∈ Metric.closedBall y₀ (h δ) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hδ₀ hx_lt).2.2.trans <| mul_le_mul_of_nonneg_left
      (by simpa [dist_eq_norm] using Metric.mem_closedBall.1 hx) (by positivity)
  have hΦ_ge : f x₀ y₀ ≤ f x (r x) := by
    by_cases hx0 : x = x₀
    · subst hx0; rw [hr0]
    let ψ : ℝ → ℝ := fun t ↦ Φ (x₀ + t • (x - x₀))
    let ψ' : ℝ → ℝ := fun t ↦ ⟪gradient Φ (x₀ + t • (x - x₀)), x - x₀⟫_ℝ
    have hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := fun t ht ↦ by
      have hseg : dist (x₀ + t • (x - x₀)) x₀ < δ₀ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
        have hxn : ‖x - x₀‖ < δ₀ := by simpa [dist_eq_norm] using hx_lt
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hxn
      have hfd := (hδ₀ hseg).1
      have hgrad : HasFDerivAt Φ (innerSL ℝ (gradient Φ (x₀ + t • (x - x₀))))
          (x₀ + t • (x - x₀)) := by
        rw [(_root_.Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.2 hfd).gradient]
        exact hfd
      have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • (x - x₀)) (x - x₀) t := by
        simpa using ((hasDerivAt_id t).smul_const (x - x₀)).const_add x₀
      simpa [ψ, ψ', Function.comp_def] using hgrad.comp_hasDerivAt t hline
    obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' zero_lt_one
      (fun t ht ↦ (hψ t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hψ t (Set.Ioo_subset_Icc_self ht))
    simp only [sub_zero, div_one, ψ, zero_smul, add_zero, one_smul, add_sub_cancel] at hslope
    have hθ_lt : dist (x₀ + θ • (x - x₀)) x₀ < δ₀ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2.le).trans_lt
        (by simpa [dist_eq_norm] using hx_lt)
    have herr := (hδ₀ hθ_lt).2.1
    rw [add_sub_cancel_left] at herr
    have hco_θ : c_s * (θ * ‖x - x₀‖ ^ 2) ≤ ⟪schurHessian f x₀ y₀ (θ • (x - x₀)), x - x₀⟫_ℝ := by
      rw [map_smul, real_inner_smul_left]
      exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left (hco_s (x - x₀)) hθ.1.le)
    have herr_in :
        |⟪gradient Φ (x₀ + θ • (x - x₀)) - schurHessian f x₀ y₀ (θ • (x - x₀)), x - x₀⟫_ℝ| ≤
          (c_s / 2) * (θ * ‖x - x₀‖ ^ 2) := by
      calc |⟪gradient Φ (x₀ + θ • (x - x₀)) - schurHessian f x₀ y₀ (θ • (x - x₀)), x - x₀⟫_ℝ|
          ≤ ‖gradient Φ (x₀ + θ • (x - x₀)) - schurHessian f x₀ y₀ (θ • (x - x₀))‖ *
              ‖x - x₀‖ := abs_real_inner_le_norm _ _
        _ ≤ ((c_s / 2) * ‖θ • (x - x₀)‖) * ‖x - x₀‖ :=
            mul_le_mul_of_nonneg_right herr (norm_nonneg _)
        _ = (c_s / 2) * (θ * ‖x - x₀‖ ^ 2) := by
            rw [norm_smul, Real.norm_of_nonneg hθ.1.le]; ring
    have hsplit : ψ' θ =
        ⟪schurHessian f x₀ y₀ (θ • (x - x₀)), x - x₀⟫_ℝ +
          ⟪gradient Φ (x₀ + θ • (x - x₀)) - schurHessian f x₀ y₀ (θ • (x - x₀)), x - x₀⟫_ℝ := by
      change ⟪gradient Φ (x₀ + θ • (x - x₀)), x - x₀⟫_ℝ = _
      rw [← inner_add_left, add_sub_cancel]
    have hθ0 : 0 ≤ θ := hθ.1.le
    have hnonneg : 0 ≤ (c_s / 2) * (θ * ‖x - x₀‖ ^ 2) := by positivity
    have hge0 : 0 ≤ Φ x - Φ x₀ := by linarith [(abs_le.1 herr_in).1]
    simpa [Φ, hr0] using hge0
  exact ⟨r x, hr_ball, by linarith⟩

/-- **Second-order sufficient condition for local minimax optimality** (Jin–Netrapalli–Jordan
2020, Proposition 18) in finite-dimensional Hilbert spaces: `gradFst f x₀ y₀ = 0`,
`gradSnd f x₀ y₀ = 0`, `IsNegDefOp (hessSndSnd f x₀ y₀)`, and `IsPosDefOp (schurHessian f x₀ y₀)`
imply `IsLocalMinimax f x₀ y₀`. -/
theorem isLocalMinimax_of_second_order [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {f : X → Y → ℝ} {x₀ : X} {y₀ : Y}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x₀, y₀))
    (hgx : gradFst f x₀ y₀ = 0) (hgs : gradSnd f x₀ y₀ = 0)
    (hyy : IsNegDefOp (hessSndSnd f x₀ y₀)) (hschur : IsPosDefOp (schurHessian f x₀ y₀)) :
    IsLocalMinimax f x₀ y₀ := by
  obtain ⟨c_y, hc_y, hco_y⟩ := hyy.exists_le_neg_mul_norm_sq
  obtain ⟨c_s, hc_s, hco_s⟩ := hschur.exists_mul_norm_sq_le
  exact isLocalMinimax_of_second_order_coercive hf hgx hgs hyy.isInvertible hc_y hc_s hco_y hco_s

omit [InnerProductSpace ℝ X] [CompleteSpace X] [InnerProductSpace ℝ Y] [CompleteSpace Y] in
/-- Every local saddle point (`f x₀ y ≤ f x₀ y₀ ≤ f x y₀` near `(x₀, y₀)`) is a local minimax
point (using constant radius schedule `h ≡ 0`). -/
theorem isLocalMinimax_of_localSaddle {f : X → Y → ℝ} {x₀ : X} {y₀ : Y}
    (hsad : ∃ r > 0, ∀ x ∈ Metric.closedBall x₀ r, ∀ y ∈ Metric.closedBall y₀ r,
      f x₀ y ≤ f x₀ y₀ ∧ f x₀ y₀ ≤ f x y₀) :
    IsLocalMinimax f x₀ y₀ := by
  obtain ⟨r, hr, hprop⟩ := hsad
  refine ⟨Metric.eventually_nhds_iff.2 ⟨r, hr, fun y hy ↦ (hprop x₀
    (Metric.mem_closedBall_self hr.le) y (Metric.mem_ball.1 hy).le).1⟩,
    r, hr, fun _ ↦ 0, tendsto_const_nhds, fun δ hδ x hx ε hε ↦ ?_⟩
  refine ⟨y₀, Metric.mem_closedBall_self le_rfl, ?_⟩
  have hx_r : x ∈ Metric.closedBall x₀ r := Metric.closedBall_subset_closedBall hδ.2 hx
  linarith [(hprop x hx_r y₀ (Metric.mem_closedBall_self hr.le)).2]

end LocalMinimax

end PaperLib.Optimization

end
