/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Convex.NormedConvexDuality
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Dual Norms, Norm-Induced Separating Cuts, and Subgradient Angle Bounds

On a finite-dimensional real inner product space `E`, every definite seminorm `p : Seminorm ℝ E`
(a true norm) is equivalent to the ambient Euclidean norm, has a compact convex unit ball
`{x : E | p x ≤ 1}`, and induces a definite dual norm `p.dualNorm hp` defined by the attained
supremum `y ↦ sup {⟪y, x⟫_ℝ | p x ≤ 1}`. By Hahn–Banach separation on the closed convex unit ball,
the dual norm satisfies biduality `(p.dualNorm hp).dualNorm _ = p` and pairs with `p` into a
canonical `TauCeti.IsDualNormPair`.

For any seminorm `q : Seminorm ℝ E`, its Fenchel subdifferential at `x` with respect to the inner
product pairing `innerₗ E` consists precisely of those vectors `g` bounded by `q` everywhere
(`∀ z, ⟪z, g⟫_ℝ ≤ q z`) that attain equality at `x` (`⟪x, g⟫_ℝ = q x`). Combining this with
separation between a nonempty closed convex set `Q` and an open dual-norm ball centered at an
exterior point `xCheck ∉ Q` establishes the closest-point / maximum-violation separating-cut
duality (Boyd 1995, Lemma 1, with the exact outward subgradient sign `-lamStar`) and a uniform
strictly acute upper bound `Real.pi / 2 - θmin` on the angle between any nonzero point `x` and
any subgradient `g ∈ ∂q(x)` of a definite seminorm `q` (Boyd 1995, Lemma 2).

## Main declarations

* `Seminorm.exists_le_mul_norm_of_finiteDimensional`, `Seminorm.exists_norm_equiv_seminorm`,
  `Seminorm.isClosed_unitBall`, `Seminorm.isCompact_unitBall`, `Seminorm.convex_unitBall`:
  finite-dimensional norm equivalence and compactness/convexity of unit balls (building on
  `Seminorm.continuous_of_finiteDimensional` from
  `TauCeti.Topology.Algebra.Module.FiniteDimension`).
* `Seminorm.dualNormFun`, `Seminorm.dualNorm`, `Seminorm.dualNorm_apply`,
  `Seminorm.exists_mem_unitBall_inner_eq_dualNorm`, `Seminorm.inner_le_mul_dualNorm`,
  `Seminorm.inner_le_mul_dualNorm_right`, `Seminorm.dualNorm_eq_zero_iff`,
  `Seminorm.dualNorm_dualNorm`, `Seminorm.isDualNormPair_dualNorm`,
  `Seminorm.dualNorm_normSeminorm`: dual norm construction, attainment, Hölder inequality,
  definiteness, biduality, and `TauCeti.IsDualNormPair` compatibility.
* `Convex.mem_subdifferential_seminorm_iff`, `Convex.mem_subdifferential_dualNorm_iff`,
  `Convex.mem_subdifferential_seminorm_sub_iff`,
  `Convex.mem_subdifferential_dualNorm_sub_of_minDist`: subdifferential characterization for
  seminorms, shifted seminorms, and shifted dual norms at a closest point.
* `Convex.inner_sub_le_dualNorm_of_valid_cut`, `Convex.exists_normCut_and_closest_of_closed_convex`,
  `Convex.normCut_strong_duality`: closest-point and maximum-violation separating-cut strong
  duality for closed convex sets.
* `Convex.cos_angle_subdifferential_seminorm_ge`, `Convex.exists_angle_subdifferential_seminorm_le`:
  uniform acute angle bound between any nonzero vector and any subgradient of a definite seminorm.
* `Convex.exists_subgradient_angle_zero_fin_two`,
  `Convex.exists_degenerate_seminorm_subgradient_angle_pi_div_two`: non-vacuity and sharpness
  witnesses on `EuclideanSpace ℝ (Fin 2)` showing the definiteness hypothesis cannot be dropped.
-/

public section
noncomputable section

open Set Topology
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Finite-dimensional seminorm equivalence and unit balls -/

namespace Seminorm

section UnitBallGeneral

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The unit ball `{x : E | p x ≤ 1}` of any seminorm is convex. -/
theorem convex_unitBall (p : Seminorm ℝ E) : Convex ℝ {x : E | p x ≤ 1} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq] at hx hy ⊢
  calc p (a • x + b • y)
      ≤ p (a • x) + p (b • y) := map_add_le_add p _ _
    _ = a * p x + b * p y := by
        rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = 1 := by linarith

/-- The unit ball `{x : E | p x ≤ 1}` of any seminorm is nonempty (it contains `0`). -/
theorem unitBall_nonempty (p : Seminorm ℝ E) : ({x : E | p x ≤ 1}).Nonempty :=
  ⟨0, by simp⟩

end UnitBallGeneral

section FiniteDimEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every seminorm on a finite-dimensional real normed space is bounded above by a positive
multiple of the ambient norm. -/
theorem exists_le_mul_norm_of_finiteDimensional (p : Seminorm ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E, p x ≤ C * ‖x‖ := by
  have hcont : ContinuousAt p 0 := p.continuous_of_finiteDimensional.continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  refine ⟨2 / δ, by positivity, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set t : ℝ := δ / (2 * ‖x‖)
    have ht : 0 < t := by positivity
    have hy : dist (t • x) 0 < δ := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
      have hmul : t * ‖x‖ = δ / 2 := by
        dsimp [t]
        field_simp [hxn.ne']
      rw [hmul]
      linarith
    have hpy : p (t • x) < 1 := by
      have hdist := hball hy
      rw [map_zero, Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg p _)] at hdist
      exact hdist
    rw [map_smul_eq_mul, Real.norm_of_nonneg ht.le] at hpy
    have hle : p x ≤ t⁻¹ := by
      have hdiv := (lt_div_iff₀' ht).mpr hpy
      rw [one_div] at hdiv
      exact hdiv.le
    have htinv : t⁻¹ = 2 / δ * ‖x‖ := by
      dsimp [t]
      field_simp [hδ.ne', hxn.ne']
    rwa [htinv] at hle

/-- Every definite seminorm on a finite-dimensional real normed space is equivalent to the ambient
norm with explicit constants `0 < c ≤ C`. -/
theorem exists_norm_equiv_seminorm (p : Seminorm ℝ E) (hp : ∀ x, p x = 0 → x = 0) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ x : E, c * ‖x‖ ≤ p x ∧ p x ≤ C * ‖x‖ := by
  obtain ⟨C, hC, hle⟩ := p.exists_le_mul_norm_of_finiteDimensional
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine ⟨1, max 1 C, zero_lt_one, le_max_left 1 C, fun x ↦ ?_⟩
    rw [Subsingleton.elim x 0]
    simp
  · have hS_comp : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
    have hS_ne : (Metric.sphere (0 : E) 1).Nonempty := by
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      refine ⟨‖v‖⁻¹ • v, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hvn.le),
        inv_mul_cancel₀ hvn.ne']
    obtain ⟨x₀, hx₀S, hx₀min⟩ := hS_comp.exists_isMinOn hS_ne
      p.continuous_of_finiteDimensional.continuousOn
    have hx₀_norm : ‖x₀‖ = 1 := by simpa [Metric.mem_sphere] using hx₀S
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hx₀_norm
      exact zero_ne_one hx₀_norm
    have hc_pos : 0 < p x₀ :=
      lt_of_le_of_ne (apply_nonneg p x₀) (fun h ↦ hx₀_ne (hp x₀ h.symm))
    have hcC : p x₀ ≤ C := by
      simpa [hx₀_norm] using hle x₀
    refine ⟨p x₀, C, hc_pos, hcC, fun x ↦ ⟨?_, hle x⟩⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hmem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hxn.le), inv_mul_cancel₀ hxn.ne']
      have hmin : p x₀ ≤ p (‖x‖⁻¹ • x) := hx₀min hmem
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 hxn.le)] at hmin
      have hmul := mul_le_mul_of_nonneg_right hmin hxn.le
      rwa [mul_right_comm, inv_mul_cancel₀ hxn.ne', one_mul] at hmul

/-- The unit ball `{x : E | p x ≤ 1}` of a seminorm on a finite-dimensional real normed space is
closed. -/
theorem isClosed_unitBall (p : Seminorm ℝ E) : IsClosed {x : E | p x ≤ 1} :=
  isClosed_le p.continuous_of_finiteDimensional continuous_const

/-- The unit ball `{x : E | p x ≤ 1}` of a definite seminorm on a finite-dimensional real normed
space is compact. -/
theorem isCompact_unitBall (p : Seminorm ℝ E) (hp : ∀ x, p x = 0 → x = 0) :
    IsCompact {x : E | p x ≤ 1} := by
  obtain ⟨c, _, hc, _, hbounds⟩ := p.exists_norm_equiv_seminorm hp
  refine (isCompact_closedBall (0 : E) (1 / c)).of_isClosed_subset p.isClosed_unitBall fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hcx : c * ‖x‖ ≤ 1 := (hbounds x).1.trans hx
  exact (le_div_iff₀' hc).mpr hcx

end FiniteDimEquiv

/-! ### Dual norm on finite-dimensional real inner product spaces -/

section DualNormDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Raw dual-norm function `y ↦ sup {⟪y, x⟫_ℝ | p x ≤ 1}` associated to a seminorm `p` on a real
inner product space. -/
def dualNormFun (p : Seminorm ℝ E) (y : E) : ℝ :=
  sSup ((fun x : E ↦ ⟪y, x⟫_ℝ) '' {x : E | p x ≤ 1})

/-- Unfolding formula of `Seminorm.dualNormFun`. -/
theorem dualNormFun_def (p : Seminorm ℝ E) (y : E) :
    p.dualNormFun y = sSup ((fun x : E ↦ ⟪y, x⟫_ℝ) '' {x : E | p x ≤ 1}) := by
  rfl

private lemma dualNormFun_eq_of_isGreatest {p : Seminorm ℝ E} {y x : E}
    (h : IsGreatest ((fun z : E ↦ ⟪y, z⟫_ℝ) '' {z : E | p z ≤ 1}) ⟪y, x⟫_ℝ) :
    p.dualNormFun y = ⟪y, x⟫_ℝ :=
  h.csSup_eq

end DualNormDef

section DualNorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exists_isGreatest_dualNorm_image (p : Seminorm ℝ E) (hp : ∀ x, p x = 0 → x = 0)
    (y : E) :
    ∃ x : E, p x ≤ 1 ∧
      IsGreatest ((fun z : E ↦ ⟪y, z⟫_ℝ) '' {z : E | p z ≤ 1}) ⟪y, x⟫_ℝ := by
  have hcomp : IsCompact {z : E | p z ≤ 1} := p.isCompact_unitBall hp
  have hcont : ContinuousOn (fun z : E ↦ ⟪y, z⟫_ℝ) {z : E | p z ≤ 1} :=
    (continuous_const.inner continuous_id).continuousOn
  obtain ⟨x, hx, hxmax⟩ := hcomp.exists_isMaxOn p.unitBall_nonempty hcont
  refine ⟨x, hx, ⟨x, hx, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hxmax hz

private lemma inner_le_dualNormFun (p : Seminorm ℝ E) (hp : ∀ x, p x = 0 → x = 0)
    {y x : E} (hx : p x ≤ 1) : ⟪y, x⟫_ℝ ≤ p.dualNormFun y := by
  obtain ⟨x₀, _, hmax⟩ := exists_isGreatest_dualNorm_image p hp y
  rw [dualNormFun_eq_of_isGreatest hmax]
  exact hmax.2 ⟨x, hx, rfl⟩

private lemma dualNormFun_zero (p : Seminorm ℝ E) (hp : ∀ x, p x = 0 → x = 0) :
    p.dualNormFun 0 = 0 := by
  obtain ⟨x₀, _, hmax⟩ := exists_isGreatest_dualNorm_image p hp 0
  rw [dualNormFun_eq_of_isGreatest hmax, inner_zero_left]

private lemma dualNormFun_add_le (p : Seminorm ℝ E) (hp : ∀ x, p x = 0 → x = 0) (y₁ y₂ : E) :
    p.dualNormFun (y₁ + y₂) ≤ p.dualNormFun y₁ + p.dualNormFun y₂ := by
  obtain ⟨x₀, hx₀, hmax⟩ := exists_isGreatest_dualNorm_image p hp (y₁ + y₂)
  rw [dualNormFun_eq_of_isGreatest hmax, inner_add_left]
  exact add_le_add (inner_le_dualNormFun p hp hx₀) (inner_le_dualNormFun p hp hx₀)

private lemma dualNormFun_neg (p : Seminorm ℝ E) (hp : ∀ x, p x = 0 → x = 0) (y : E) :
    p.dualNormFun (-y) = p.dualNormFun y := by
  have hle : ∀ u : E, p.dualNormFun (-u) ≤ p.dualNormFun u := fun u ↦ by
    obtain ⟨x₀, hx₀, hmax⟩ := exists_isGreatest_dualNorm_image p hp (-u)
    rw [dualNormFun_eq_of_isGreatest hmax, inner_neg_left, ← inner_neg_right]
    exact inner_le_dualNormFun p hp (by simpa [map_neg_eq_map] using hx₀)
  exact le_antisymm (hle y) (by simpa using hle (-y))

private lemma dualNormFun_smul (p : Seminorm ℝ E) (hp : ∀ x, p x = 0 → x = 0) (c : ℝ) (y : E) :
    p.dualNormFun (c • y) = ‖c‖ * p.dualNormFun y := by
  have hnonneg : ∀ {a : ℝ} (ha : 0 ≤ a) (u : E),
      p.dualNormFun (a • u) = a * p.dualNormFun u := fun {a} ha u ↦ by
    apply le_antisymm
    · obtain ⟨x₀, hx₀, hmax⟩ := exists_isGreatest_dualNorm_image p hp (a • u)
      rw [dualNormFun_eq_of_isGreatest hmax, real_inner_smul_left]
      exact mul_le_mul_of_nonneg_left (inner_le_dualNormFun p hp hx₀) ha
    · obtain ⟨x₀, hx₀, hmax⟩ := exists_isGreatest_dualNorm_image p hp u
      rw [dualNormFun_eq_of_isGreatest hmax, ← real_inner_smul_left]
      exact inner_le_dualNormFun p hp hx₀
  rw [Real.norm_eq_abs]
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc]
    exact hnonneg hc y
  · rw [abs_of_nonpos hc, show c • y = (-c) • (-y) by simp, hnonneg (neg_nonneg.2 hc) (-y),
      dualNormFun_neg p hp]

/-- The dual norm `p_*` of a definite seminorm `p` on a finite-dimensional real inner product
space, packaged as a `Seminorm ℝ E`. -/
def dualNorm (p : Seminorm ℝ E) (hp : ∀ x, p x = 0 → x = 0) : Seminorm ℝ E where
  toFun := p.dualNormFun
  map_zero' := dualNormFun_zero p hp
  add_le' := dualNormFun_add_le p hp
  neg' := dualNormFun_neg p hp
  smul' := dualNormFun_smul p hp

/-- Unfolding formula of `Seminorm.dualNorm`. -/
theorem dualNorm_def (p : Seminorm ℝ E) (hp : ∀ x, p x = 0 → x = 0) :
    (p.dualNorm hp : E → ℝ) = p.dualNormFun := by
  rfl

/-- Evaluation formula for `Seminorm.dualNorm`. -/
@[simp, grind =]
theorem dualNorm_apply (p : Seminorm ℝ E) (hp : ∀ x, p x = 0 → x = 0) (y : E) :
    p.dualNorm hp y = p.dualNormFun y := by
  rfl

/-- The dual norm supremum is attained on the unit ball `{x : E | p x ≤ 1}`. -/
theorem exists_mem_unitBall_inner_eq_dualNorm (p : Seminorm ℝ E) (hp : ∀ x, p x = 0 → x = 0)
    (y : E) : ∃ x : E, p x ≤ 1 ∧ ⟪y, x⟫_ℝ = p.dualNorm hp y := by
  obtain ⟨x, hx, hmax⟩ := exists_isGreatest_dualNorm_image p hp y
  exact ⟨x, hx, (dualNormFun_eq_of_isGreatest hmax).symm⟩

/-- For `x` in the `p`-unit ball, `⟪y, x⟫_ℝ ≤ p.dualNorm hp y`. -/
theorem inner_le_dualNorm_of_le_one (p : Seminorm ℝ E) (hp : ∀ x, p x = 0 → x = 0)
    {y x : E} (hx : p x ≤ 1) : ⟪y, x⟫_ℝ ≤ p.dualNorm hp y :=
  inner_le_dualNormFun p hp hx

/-- Generalized Cauchy–Schwarz / Hölder inequality `⟪y, x⟫_ℝ ≤ p.dualNorm hp y * p x`. -/
theorem inner_le_mul_dualNorm (p : Seminorm ℝ E) (hp : ∀ x, p x = 0 → x = 0) (y x : E) :
    ⟪y, x⟫_ℝ ≤ p.dualNorm hp y * p x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hpx : 0 < p x := lt_of_le_of_ne (apply_nonneg p x) (fun h ↦ hx (hp x h.symm))
    have hu : p ((p x)⁻¹ • x) ≤ 1 := by
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 hpx.le), inv_mul_cancel₀ hpx.ne']
    have hle := p.inner_le_dualNorm_of_le_one hp (y := y) hu
    rw [real_inner_smul_right] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hpx.le
    rwa [mul_right_comm, inv_mul_cancel₀ hpx.ne', one_mul] at hmul

/-- Symmetric generalized Cauchy–Schwarz / Hölder inequality `⟪x, y⟫_ℝ ≤ p x * p.dualNorm hp y`. -/
theorem inner_le_mul_dualNorm_right (p : Seminorm ℝ E) (hp : ∀ x, p x = 0 → x = 0) (x y : E) :
    ⟪x, y⟫_ℝ ≤ p x * p.dualNorm hp y := by
  rw [real_inner_comm, mul_comm]
  exact p.inner_le_mul_dualNorm hp y x

/-- The dual norm of a definite seminorm is definite: `p.dualNorm hp y = 0 ↔ y = 0`. -/
theorem dualNorm_eq_zero_iff (p : Seminorm ℝ E) (hp : ∀ x, p x = 0 → x = 0) (y : E) :
    p.dualNorm hp y = 0 ↔ y = 0 := by
  refine ⟨fun hy ↦ ?_, fun h0 ↦ by rw [h0, map_zero]⟩
  by_contra hne
  have hpy : 0 < p y := lt_of_le_of_ne (apply_nonneg p y) (fun h ↦ hne (hp y h.symm))
  have hu : p ((p y)⁻¹ • y) ≤ 1 := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 hpy.le), inv_mul_cancel₀ hpy.ne']
  have hle := p.inner_le_dualNorm_of_le_one hp (y := y) hu
  rw [hy, real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
  have hpos : 0 < (p y)⁻¹ * ‖y‖ ^ 2 := mul_pos (inv_pos.2 hpy) (sq_pos_of_pos (norm_pos_iff.2 hne))
  linarith

/-- Biduality of the dual norm on a finite-dimensional real inner product space:
`(p.dualNorm hp).dualNorm _ x = p x`. -/
theorem dualNorm_dualNorm (p : Seminorm ℝ E) (hp : ∀ x, p x = 0 → x = 0) (x : E) :
    (p.dualNorm hp).dualNorm (fun y hy ↦ (p.dualNorm_eq_zero_iff hp y).1 hy) x = p x := by
  set q := p.dualNorm hp
  have hq : ∀ y, q y = 0 → y = 0 := fun y hy ↦ (p.dualNorm_eq_zero_iff hp y).1 hy
  apply le_antisymm
  · obtain ⟨y, hy, heq⟩ := q.exists_mem_unitBall_inner_eq_dualNorm hq x
    rw [← heq]
    exact (p.inner_le_mul_dualNorm_right hp x y).trans
      (mul_le_of_le_one_right (apply_nonneg p x) hy)
  · by_contra hlt
    push Not at hlt
    obtain ⟨r, hr_gt, hr_lt⟩ := exists_between hlt
    have hr_pos : 0 < r := lt_of_le_of_lt (apply_nonneg (q.dualNorm hq) x) hr_gt
    set x₀ : E := r⁻¹ • x
    have hx₀_notMem : x₀ ∉ {z : E | p z ≤ 1} := by
      simp only [mem_ofPred_eq, not_le, x₀, map_smul_eq_mul,
        Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le)]
      exact (one_lt_inv_mul₀ hr_pos).mpr hr_lt
    obtain ⟨f, u, hfu, hu_lt⟩ :=
      geometric_hahn_banach_closed_point p.convex_unitBall p.isClosed_unitBall hx₀_notMem
    set y : E := (InnerProductSpace.toDual ℝ E).symm f
    have hy_eq : ∀ z : E, ⟪y, z⟫_ℝ = f z := fun z ↦ by
      simp [y]
    have hu_pos : 0 < u := by
      have h0 := hfu 0 (by simp)
      rwa [map_zero] at h0
    set w : E := u⁻¹ • y
    have hqw : q w ≤ 1 := by
      obtain ⟨z, hz, heq⟩ := p.exists_mem_unitBall_inner_eq_dualNorm hp w
      rw [← heq, show ⟪w, z⟫_ℝ = u⁻¹ * f z by rw [real_inner_smul_left, hy_eq]]
      exact (inv_mul_le_one₀ hu_pos).mpr (hfu z hz).le
    have hxw_gt : r < ⟪x, w⟫_ℝ := by
      have h1 : 1 < ⟪x₀, w⟫_ℝ := by
        rw [real_inner_comm, show ⟪w, x₀⟫_ℝ = u⁻¹ * f x₀ by rw [real_inner_smul_left, hy_eq]]
        exact (one_lt_inv_mul₀ hu_pos).mpr hu_lt
      have h2 : ⟪x₀, w⟫_ℝ = r⁻¹ * ⟪x, w⟫_ℝ := by rw [real_inner_smul_left]
      rw [h2] at h1
      exact (one_lt_inv_mul₀ hr_pos).mp h1
    have hxw_le : ⟪x, w⟫_ℝ ≤ q.dualNorm hq x := q.inner_le_dualNorm_of_le_one hq hqw
    linarith

/-- Every definite seminorm `p` and its dual norm `p.dualNorm hp` form a canonical
`TauCeti.IsDualNormPair`. -/
theorem isDualNormPair_dualNorm (p : Seminorm ℝ E) (hp : ∀ x, p x = 0 → x = 0) :
    TauCeti.IsDualNormPair (p : E → ℝ) (p.dualNorm hp) := by
  have hq : ∀ y, p.dualNorm hp y = 0 → y = 0 := fun y hy ↦ (p.dualNorm_eq_zero_iff hp y).1 hy
  refine TauCeti.IsDualNormPair.of_exists_dual_eq
    (fun x ↦ apply_nonneg p x) (fun v ↦ apply_nonneg (p.dualNorm hp) v)
    (fun c x ↦ by rw [map_smul_eq_mul, Real.norm_eq_abs])
    (fun c v ↦ by rw [map_smul_eq_mul, Real.norm_eq_abs])
    (p.inner_le_mul_dualNorm_right hp) (fun x ↦ ?_) (fun v ↦ ?_)
  · obtain ⟨w, hw, heq⟩ := (p.dualNorm hp).exists_mem_unitBall_inner_eq_dualNorm hq x
    exact ⟨w, hw, heq.trans (p.dualNorm_dualNorm hp x)⟩
  · obtain ⟨x, hx, heq⟩ := p.exists_mem_unitBall_inner_eq_dualNorm hp v
    exact ⟨x, hx, by rwa [real_inner_comm]⟩

/-- The dual norm of the ambient Hilbert norm `normSeminorm ℝ E` is the ambient Hilbert norm
itself. -/
theorem dualNorm_normSeminorm (y : E) :
    (normSeminorm ℝ E).dualNorm (fun _ hx ↦ norm_eq_zero.mp hx) y = ‖y‖ := by
  apply le_antisymm
  · obtain ⟨x, hx, heq⟩ :=
      (normSeminorm ℝ E).exists_mem_unitBall_inner_eq_dualNorm (fun _ h ↦ norm_eq_zero.mp h) y
    rw [← heq]
    exact (real_inner_le_norm y x).trans (mul_le_of_le_one_right (norm_nonneg y) hx)
  · by_cases hy : y = 0
    · rw [hy, map_zero, norm_zero]
    · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hu : normSeminorm ℝ E (‖y‖⁻¹ • y) ≤ 1 := by
        simp [norm_smul, inv_mul_cancel₀ hyn.ne']
      have hle := (normSeminorm ℝ E).inner_le_dualNorm_of_le_one
        (fun _ h ↦ norm_eq_zero.mp h) (y := y) hu
      rwa [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hyn.ne', one_mul] at hle

end DualNorm

end Seminorm

/-! ### Subdifferentials of seminorms, norm-induced cuts, and subgradient angles -/

namespace Convex

section SubdifferentialGeneral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Subdifferential characterization of a seminorm `q`: `g ∈ ∂q(x)` if and only if
`∀ z, ⟪z, g⟫_ℝ ≤ q z` and `⟪x, g⟫_ℝ = q x`. -/
theorem mem_subdifferential_seminorm_iff (q : Seminorm ℝ E) (x g : E) :
    g ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (q z : EReal)) x ↔
      (∀ z : E, ⟪z, g⟫_ℝ ≤ q z) ∧ ⟪x, g⟫_ℝ = q x := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  constructor
  · intro h
    have h0 := h 0
    simp only [innerₗ_apply_apply, zero_sub, inner_neg_left, map_zero] at h0
    have h2 := h ((2 : ℝ) • x)
    have h2sub : (2 : ℝ) • x - x = x := by module
    rw [h2sub, innerₗ_apply_apply, map_smul_eq_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      at h2
    have heq : ⟪x, g⟫_ℝ = q x := by linarith
    refine ⟨fun z ↦ ?_, heq⟩
    have hz := h z
    rw [innerₗ_apply_apply, inner_sub_left, heq] at hz
    linarith
  · rintro ⟨hle, heq⟩ z
    rw [innerₗ_apply_apply, inner_sub_left, heq]
    linarith [hle z]

/-- Translation invariance of the subdifferential of a shifted seminorm:
`g ∈ ∂(z ↦ q (z - xCheck))(x) ↔ g ∈ ∂q(x - xCheck)`. -/
theorem mem_subdifferential_seminorm_sub_iff (q : Seminorm ℝ E) (xCheck x g : E) :
    g ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (q (z - xCheck) : EReal)) x ↔
      g ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (q z : EReal)) (x - xCheck) := by
  rw [TauCeti.mem_subdifferential_coe_iff, TauCeti.mem_subdifferential_coe_iff]
  constructor
  · intro h w
    simpa only [show w + xCheck - x = w - (x - xCheck) by abel, add_sub_cancel_right] using
      h (w + xCheck)
  · intro h z
    simpa only [show z - xCheck - (x - xCheck) = z - x by abel] using h (z - xCheck)

end SubdifferentialGeneral

section NormCutDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Subdifferential characterization of a dual norm `p.dualNorm hp`:
`g ∈ ∂(p.dualNorm hp)(x)` if and only if `p g ≤ 1` and `⟪x, g⟫_ℝ = p.dualNorm hp x`. -/
theorem mem_subdifferential_dualNorm_iff (p : Seminorm ℝ E) (hp : ∀ x, p x = 0 → x = 0) (x g : E) :
    g ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (p.dualNorm hp z : EReal)) x ↔
      p g ≤ 1 ∧ ⟪x, g⟫_ℝ = p.dualNorm hp x := by
  rw [mem_subdifferential_seminorm_iff]
  refine and_congr_left' ⟨fun hle ↦ ?_, fun hpg z ↦ ?_⟩
  · have hq : ∀ y, p.dualNorm hp y = 0 → y = 0 := fun y hy ↦ (p.dualNorm_eq_zero_iff hp y).1 hy
    obtain ⟨z, hz, heq⟩ := (p.dualNorm hp).exists_mem_unitBall_inner_eq_dualNorm hq g
    rw [← p.dualNorm_dualNorm hp g, ← heq, real_inner_comm]
    exact (hle z).trans hz
  · exact (p.inner_le_mul_dualNorm hp z g).trans
      (mul_le_of_le_one_right (apply_nonneg (p.dualNorm hp) z) hpg)

/-- **Boyd (1995) Lemma 1 (outward subgradient sign)**: if `p lamStar ≤ 1` and
`⟪lamStar, xCheck - xStar⟫_ℝ = p.dualNorm hp (xStar - xCheck)`, then `-lamStar` is a subgradient of
`z ↦ p.dualNorm hp (z - xCheck)` at `xStar`. -/
theorem mem_subdifferential_dualNorm_sub_of_minDist
    (p : Seminorm ℝ E) (hp : ∀ x, p x = 0 → x = 0) {xCheck xStar lamStar : E}
    (hlam : p lamStar ≤ 1)
    (heq : ⟪lamStar, xCheck - xStar⟫_ℝ = p.dualNorm hp (xStar - xCheck)) :
    -lamStar ∈ TauCeti.subdifferential (innerₗ E)
      (fun z ↦ (p.dualNorm hp (z - xCheck) : EReal)) xStar := by
  rw [mem_subdifferential_seminorm_sub_iff, mem_subdifferential_dualNorm_iff]
  refine ⟨by simpa [map_neg_eq_map] using hlam, ?_⟩
  calc ⟪xStar - xCheck, -lamStar⟫_ℝ
      = ⟪lamStar, xCheck - xStar⟫_ℝ := by
        rw [inner_neg_right, real_inner_comm, ← inner_neg_right, neg_sub]
    _ = p.dualNorm hp (xStar - xCheck) := heq

/-- Weak duality between normalized valid separating cuts for `Q` and dual-norm distance from
`xCheck` to any point `xStar ∈ Q`. -/
theorem inner_sub_le_dualNorm_of_valid_cut
    (p : Seminorm ℝ E) (hp : ∀ x, p x = 0 → x = 0)
    {Q : Set E} {xCheck xStar π : E} {π₀ : ℝ}
    (hxStar : xStar ∈ Q) (hπ : p π ≤ 1) (hcut : ∀ y ∈ Q, ⟪π, y⟫_ℝ ≤ π₀) :
    ⟪π, xCheck⟫_ℝ - π₀ ≤ p.dualNorm hp (xStar - xCheck) := by
  have h1 : ⟪π, xCheck⟫_ℝ - π₀ ≤ ⟪π, xCheck - xStar⟫_ℝ := by
    rw [inner_sub_right]
    linarith [hcut xStar hxStar]
  have h2 : ⟪π, xCheck - xStar⟫_ℝ ≤ p π * p.dualNorm hp (xCheck - xStar) :=
    p.inner_le_mul_dualNorm_right hp π (xCheck - xStar)
  have h3 : p.dualNorm hp (xCheck - xStar) = p.dualNorm hp (xStar - xCheck) := by
    rw [← neg_sub xStar xCheck, map_neg_eq_map]
  rw [h3] at h2
  calc ⟪π, xCheck⟫_ℝ - π₀
      ≤ p π * p.dualNorm hp (xStar - xCheck) := h1.trans h2
    _ ≤ 1 * p.dualNorm hp (xStar - xCheck) :=
        mul_le_mul_of_nonneg_right hπ (apply_nonneg (p.dualNorm hp) _)
    _ = p.dualNorm hp (xStar - xCheck) := one_mul _

/-- **Existence of dual-norm closest point and supporting separating cut**: for any nonempty closed
convex set `Q` and any exterior point `xCheck ∉ Q`, there exist a dual-norm closest point
`xStar ∈ Q` and a `p`-unit vector `lamStar` separating `xCheck` from `Q` with violation equal to
`p.dualNorm hp (xStar - xCheck) > 0`, and `-lamStar` lies in the subdifferential of
`z ↦ p.dualNorm hp (z - xCheck)` at `xStar`. -/
theorem exists_normCut_and_closest_of_closed_convex
    (p : Seminorm ℝ E) (hp : ∀ x, p x = 0 → x = 0)
    {Q : Set E} (hQ_ne : Q.Nonempty) (hQ_closed : IsClosed Q) (hQ_conv : Convex ℝ Q)
    {xCheck : E} (hx : xCheck ∉ Q) :
    ∃ xStar ∈ Q, ∃ lamStar : E,
      (∀ y ∈ Q, p.dualNorm hp (xStar - xCheck) ≤ p.dualNorm hp (y - xCheck)) ∧
      (p lamStar ≤ 1 ∧ ∀ y ∈ Q, ⟪lamStar, y⟫_ℝ ≤ ⟪lamStar, xStar⟫_ℝ) ∧
      (⟪lamStar, xCheck - xStar⟫_ℝ = p.dualNorm hp (xStar - xCheck) ∧
        0 < ⟪lamStar, xCheck - xStar⟫_ℝ) ∧
      -lamStar ∈ TauCeti.subdifferential (innerₗ E)
        (fun z ↦ (p.dualNorm hp (z - xCheck) : EReal)) xStar := by
  set q := p.dualNorm hp
  have hq : ∀ y, q y = 0 → y = 0 := fun y hy ↦ (p.dualNorm_eq_zero_iff hp y).1 hy
  have hq_cont : Continuous (fun y : E ↦ q (y - xCheck)) :=
    q.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  -- Step 1: obtain a closest point `xStar ∈ Q` in the dual norm `q`.
  obtain ⟨y₀, hy₀⟩ := hQ_ne
  set R : ℝ := q (y₀ - xCheck)
  set K : Set E := Q ∩ {y : E | q (y - xCheck) ≤ R}
  have hK_ne : K.Nonempty := ⟨y₀, hy₀, Set.mem_ofPred_eq.mpr le_rfl⟩
  have hK_closed : IsClosed K := hQ_closed.inter (isClosed_le hq_cont continuous_const)
  obtain ⟨c, _, hc, _, hq_bounds⟩ := q.exists_norm_equiv_seminorm hq
  have hK_comp : IsCompact K := by
    refine (isCompact_closedBall xCheck (R / c)).of_isClosed_subset hK_closed fun y hy ↦ ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (le_div_iff₀' hc).mpr ((hq_bounds (y - xCheck)).1.trans hy.2)
  obtain ⟨xStar, hxStarK, hxStarMin⟩ := hK_comp.exists_isMinOn hK_ne hq_cont.continuousOn
  have hxStarQ : xStar ∈ Q := hxStarK.1
  have hmin : ∀ y ∈ Q, q (xStar - xCheck) ≤ q (y - xCheck) := fun y hy ↦ by
    by_cases hR : q (y - xCheck) ≤ R
    · exact hxStarMin ⟨hy, hR⟩
    · exact hxStarK.2.trans (le_of_not_ge hR)
  set d : ℝ := q (xStar - xCheck)
  have hd_pos : 0 < d := by
    have hne : xStar - xCheck ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (h ▸ hxStarQ)
    exact lt_of_le_of_ne (apply_nonneg q _) (fun h ↦ hne (hq _ h.symm))
  -- Step 2: separate the open dual-norm ball `U` of radius `d` around `xCheck` from `Q`.
  set U : Set E := {y : E | q (y - xCheck) < d}
  have hU_open : IsOpen U := isOpen_lt hq_cont continuous_const
  have hU_conv : Convex ℝ U := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    simp only [U, mem_ofPred_eq] at hy₁ hy₂ ⊢
    have hcomb : a • y₁ + b • y₂ - xCheck = a • (y₁ - xCheck) + b • (y₂ - xCheck) := by
      conv_lhs => rw [show xCheck = (a + b) • xCheck by rw [hab, one_smul], add_smul]
      module
    rw [hcomb]
    have htri : q (a • (y₁ - xCheck) + b • (y₂ - xCheck)) ≤
        a * q (y₁ - xCheck) + b * q (y₂ - xCheck) := by
      calc q (a • (y₁ - xCheck) + b • (y₂ - xCheck))
          ≤ q (a • (y₁ - xCheck)) + q (b • (y₂ - xCheck)) := map_add_le_add q _ _
        _ = a * q (y₁ - xCheck) + b * q (y₂ - xCheck) := by
            rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hstrict : a * q (y₁ - xCheck) + b * q (y₂ - xCheck) < a * d + b * d := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        simpa [hb1] using hy₂
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hy₁ ha_pos)
          (mul_le_mul_of_nonneg_left hy₂.le hb)
    linarith [htri, hstrict, show a * d + b * d = d by rw [← add_mul, hab, one_mul]]
  have hU_disj : Disjoint U Q := Set.disjoint_left.mpr fun y hyU hyQ ↦
    not_lt_of_ge (hmin y hyQ) hyU
  obtain ⟨f, u, hfu_lt, hfu_ge⟩ := geometric_hahn_banach_open hU_conv hU_open hQ_conv hU_disj
  set v : E := -((InnerProductSpace.toDual ℝ E).symm f)
  have hv_eq : ∀ y : E, ⟪v, y⟫_ℝ = -f y := fun y ↦ by
    simp [v]
  have hvQ : ∀ y ∈ Q, ⟪v, y⟫_ℝ ≤ -u := fun y hy ↦ by
    rw [hv_eq]
    exact neg_le_neg (hfu_ge y hy)
  have hvU : ∀ y ∈ U, -u < ⟪v, y⟫_ℝ := fun y hy ↦ by
    rw [hv_eq]
    exact neg_lt_neg (hfu_lt y hy)
  -- Step 3: show `⟪v, xStar⟫_ℝ = -u` by approaching `xStar` from inside `U`.
  have hv_xStar : ⟪v, xStar⟫_ℝ = -u := by
    apply le_antisymm (hvQ xStar hxStarQ)
    by_contra hlt
    push Not at hlt
    have hpos : 0 < (-u) - ⟪v, xStar⟫_ℝ := sub_pos.mpr hlt
    have hmem_t : ∀ t ∈ Ioo (0 : ℝ) 1, xCheck + t • (xStar - xCheck) ∈ U := fun t ht ↦ by
      simp only [U, mem_ofPred_eq, add_sub_cancel_left, map_smul_eq_mul,
        Real.norm_of_nonneg ht.1.le]
      exact (mul_lt_iff_lt_one_left hd_pos).mpr ht.2
    have hdiff_pos : 0 < ⟪v, xCheck - xStar⟫_ℝ := by
      have hxU : xCheck ∈ U := by simpa [U] using hd_pos
      have h1 := hvU xCheck hxU
      rw [inner_sub_right]
      linarith
    set t : ℝ := 1 - min (1 / 2) (((-u) - ⟪v, xStar⟫_ℝ) / (2 * ⟪v, xCheck - xStar⟫_ℝ))
    have ht_pos : 0 < t := by
      have : min (1 / 2) (((-u) - ⟪v, xStar⟫_ℝ) / (2 * ⟪v, xCheck - xStar⟫_ℝ)) ≤ 1 / 2 :=
        min_le_left _ _
      linarith
    have ht_lt : t < 1 := by
      have hmin_pos : 0 < min (1 / 2) (((-u) - ⟪v, xStar⟫_ℝ) / (2 * ⟪v, xCheck - xStar⟫_ℝ)) :=
        lt_min (by norm_num) (div_pos hpos (mul_pos two_pos hdiff_pos))
      linarith
    have hval := hvU _ (hmem_t t ⟨ht_pos, ht_lt⟩)
    have hid : ⟪v, xCheck + t • (xStar - xCheck)⟫_ℝ =
        ⟪v, xStar⟫_ℝ + (1 - t) * ⟪v, xCheck - xStar⟫_ℝ := by
      rw [inner_add_right, real_inner_smul_right, inner_sub_right, inner_sub_right]
      ring
    rw [hid] at hval
    have h1t : 1 - t ≤ ((-u) - ⟪v, xStar⟫_ℝ) / (2 * ⟪v, xCheck - xStar⟫_ℝ) := by
      dsimp [t]
      linarith [min_le_right (1 / 2) (((-u) - ⟪v, xStar⟫_ℝ) / (2 * ⟪v, xCheck - xStar⟫_ℝ))]
    have hmul : (1 - t) * ⟪v, xCheck - xStar⟫_ℝ ≤ ((-u) - ⟪v, xStar⟫_ℝ) / 2 := by
      have := mul_le_mul_of_nonneg_right h1t hdiff_pos.le
      have hsimp : ((-u) - ⟪v, xStar⟫_ℝ) / (2 * ⟪v, xCheck - xStar⟫_ℝ) * ⟪v, xCheck - xStar⟫_ℝ =
          ((-u) - ⟪v, xStar⟫_ℝ) / 2 := by
        field_simp [hdiff_pos.ne']
      rwa [hsimp] at this
    linarith
  -- Step 4: deduce `p v * d = ⟪v, xCheck - xStar⟫_ℝ > 0` and normalize `lamStar = (p v)⁻¹ • v`.
  have hv_gap_pos : 0 < ⟪v, xCheck - xStar⟫_ℝ := by
    have hxU : xCheck ∈ U := by simpa [U] using hd_pos
    rw [inner_sub_right, hv_xStar]
    linarith [hvU xCheck hxU]
  have hpv_le : p v * d ≤ ⟪v, xCheck - xStar⟫_ℝ := by
    obtain ⟨z, hz, heq⟩ := q.exists_mem_unitBall_inner_eq_dualNorm hq v
    rw [← p.dualNorm_dualNorm hp v, ← heq]
    by_contra hlt
    push Not at hlt
    have hpos : 0 < ⟪v, z⟫_ℝ * d - ⟪v, xCheck - xStar⟫_ℝ := sub_pos.mpr hlt
    have hvz_pos : 0 < ⟪v, z⟫_ℝ := by
      nlinarith [hd_pos, hv_gap_pos]
    set ε : ℝ := min (1 / 2) ((⟪v, z⟫_ℝ * d - ⟪v, xCheck - xStar⟫_ℝ) / (2 * (⟪v, z⟫_ℝ * d)))
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hpos (by positivity))
    have hε_lt : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set t : ℝ := 1 - ε
    have ht_pos : 0 < t := by linarith
    have ht_lt : t < 1 := by linarith
    have hmem : xCheck - (t * d) • z ∈ U := by
      simp only [U, mem_ofPred_eq, sub_sub_cancel_left, map_neg_eq_map, map_smul_eq_mul,
        Real.norm_of_nonneg (mul_nonneg ht_pos.le hd_pos.le)]
      calc t * d * q z ≤ t * d * 1 := mul_le_mul_of_nonneg_left hz (mul_nonneg ht_pos.le hd_pos.le)
        _ = t * d := mul_one _
        _ < 1 * d := mul_lt_mul_of_pos_right ht_lt hd_pos
        _ = d := one_mul _
    have hval := hvU _ hmem
    rw [inner_sub_right, real_inner_smul_right, ← hv_xStar] at hval
    have hbound : ⟪v, xCheck - xStar⟫_ℝ > t * d * ⟪v, z⟫_ℝ := by
      rw [inner_sub_right]
      linarith
    have hε_le : ε ≤ (⟪v, z⟫_ℝ * d - ⟪v, xCheck - xStar⟫_ℝ) / (2 * (⟪v, z⟫_ℝ * d)) :=
      min_le_right _ _
    have hprod_pos : 0 < ⟪v, z⟫_ℝ * d := mul_pos hvz_pos hd_pos
    have hεmul : ε * (⟪v, z⟫_ℝ * d) ≤ (⟪v, z⟫_ℝ * d - ⟪v, xCheck - xStar⟫_ℝ) / 2 := by
      have := mul_le_mul_of_nonneg_right hε_le hprod_pos.le
      have hsimp :
          (⟪v, z⟫_ℝ * d - ⟪v, xCheck - xStar⟫_ℝ) / (2 * (⟪v, z⟫_ℝ * d)) * (⟪v, z⟫_ℝ * d) =
          (⟪v, z⟫_ℝ * d - ⟪v, xCheck - xStar⟫_ℝ) / 2 := by
        field_simp [hprod_pos.ne']
      rwa [hsimp] at this
    have ht_eq : t * d * ⟪v, z⟫_ℝ = ⟪v, z⟫_ℝ * d - ε * (⟪v, z⟫_ℝ * d) := by
      dsimp [t]
      ring
    linarith
  have hpv_ge : ⟪v, xCheck - xStar⟫_ℝ ≤ p v * d := by
    have hcs : ⟪v, xCheck - xStar⟫_ℝ ≤ p v * q (xCheck - xStar) :=
      p.inner_le_mul_dualNorm_right hp v (xCheck - xStar)
    have hsym : q (xCheck - xStar) = d := by
      rw [← neg_sub xStar xCheck, map_neg_eq_map]
    rwa [hsym] at hcs
  have hpv_eq : p v * d = ⟪v, xCheck - xStar⟫_ℝ := le_antisymm hpv_le hpv_ge
  have hpv_pos : 0 < p v := by
    by_contra hle
    push Not at hle
    have : p v * d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hd_pos.le
    linarith
  set lamStar : E := (p v)⁻¹ • v
  have hlam_norm : p lamStar ≤ 1 := by
    rw [show p lamStar = 1 by
      simp only [lamStar, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 hpv_pos.le),
        inv_mul_cancel₀ hpv_pos.ne']]
  have hlam_cut : ∀ y ∈ Q, ⟪lamStar, y⟫_ℝ ≤ ⟪lamStar, xStar⟫_ℝ := fun y hy ↦ by
    simp only [lamStar, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left ((hvQ y hy).trans hv_xStar.ge) (inv_nonneg.2 hpv_pos.le)
  have hlam_eq : ⟪lamStar, xCheck - xStar⟫_ℝ = q (xStar - xCheck) := by
    rw [show ⟪lamStar, xCheck - xStar⟫_ℝ = (p v)⁻¹ * ⟪v, xCheck - xStar⟫_ℝ by
      rw [real_inner_smul_left], ← hpv_eq, ← mul_assoc, inv_mul_cancel₀ hpv_pos.ne', one_mul]
  refine ⟨xStar, hxStarQ, lamStar, hmin, ⟨hlam_norm, hlam_cut⟩,
    ⟨hlam_eq, by rwa [hlam_eq]⟩, mem_subdifferential_dualNorm_sub_of_minDist p hp hlam_norm hlam_eq⟩

/-- **Strong duality for norm-normalized separating cuts**: for nonempty closed convex `Q` and
`xCheck ∉ Q`, the maximum violation `⟪π, xCheck⟫_ℝ - π₀` over valid cuts (`p π ≤ 1`,
`∀ y ∈ Q, ⟪π, y⟫_ℝ ≤ π₀`) is attained and equals the minimum dual-norm distance
`p.dualNorm hp (xStar - xCheck)`. -/
theorem normCut_strong_duality
    (p : Seminorm ℝ E) (hp : ∀ x, p x = 0 → x = 0)
    {Q : Set E} (hQ_ne : Q.Nonempty) (hQ_closed : IsClosed Q) (hQ_conv : Convex ℝ Q)
    {xCheck : E} (hx : xCheck ∉ Q) :
    ∃ xStar ∈ Q, ∃ lamStar : E,
      (∀ y ∈ Q, p.dualNorm hp (xStar - xCheck) ≤ p.dualNorm hp (y - xCheck)) ∧
      p lamStar ≤ 1 ∧
      (∀ y ∈ Q, ⟪lamStar, y⟫_ℝ ≤ ⟪lamStar, xStar⟫_ℝ) ∧
      ⟪lamStar, xCheck⟫_ℝ - ⟪lamStar, xStar⟫_ℝ = p.dualNorm hp (xStar - xCheck) ∧
      ∀ (π : E) (π₀ : ℝ), p π ≤ 1 → (∀ y ∈ Q, ⟪π, y⟫_ℝ ≤ π₀) →
        ⟪π, xCheck⟫_ℝ - π₀ ≤ ⟪lamStar, xCheck⟫_ℝ - ⟪lamStar, xStar⟫_ℝ := by
  obtain ⟨xStar, hxStarQ, lamStar, hmin, ⟨hlam_norm, hlam_cut⟩, ⟨hlam_eq, _⟩, _⟩ :=
    exists_normCut_and_closest_of_closed_convex p hp hQ_ne hQ_closed hQ_conv hx
  have hsub : ⟪lamStar, xCheck⟫_ℝ - ⟪lamStar, xStar⟫_ℝ = p.dualNorm hp (xStar - xCheck) := by
    rwa [← inner_sub_right]
  refine ⟨xStar, hxStarQ, lamStar, hmin, hlam_norm, hlam_cut, hsub, fun π π₀ hπ hcut ↦ ?_⟩
  rw [hsub]
  exact inner_sub_le_dualNorm_of_valid_cut p hp hxStarQ hπ hcut

end NormCutDuality

/-! ### Boyd (1995) Lemma 2: uniform acute angle bound for norm subgradients -/

section SubgradientAngle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Explicit cosine lower bound for subgradients of a seminorm `q` satisfying
`c * ‖z‖ ≤ q z ≤ C * ‖z‖`: every subgradient `g ∈ ∂q(x)` at `x ≠ 0` is nonzero with `‖g‖ ≤ C`
and satisfies `c / C ≤ Real.cos (InnerProductGeometry.angle g x)`. -/
theorem cos_angle_subdifferential_seminorm_ge
    (q : Seminorm ℝ E) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hbounds : ∀ z : E, c * ‖z‖ ≤ q z ∧ q z ≤ C * ‖z‖)
    {x g : E} (hx : x ≠ 0)
    (hg : g ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (q z : EReal)) x) :
    g ≠ 0 ∧ ‖g‖ ≤ C ∧ c / C ≤ Real.cos (InnerProductGeometry.angle g x) := by
  obtain ⟨hg_le, hg_eq⟩ := (mem_subdifferential_seminorm_iff q x g).1 hg
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hgx_ge : c * ‖x‖ ≤ ⟪g, x⟫_ℝ := by
    rw [real_inner_comm, hg_eq]
    exact (hbounds x).1
  have hg_ne : g ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left] at hgx_ge
    linarith [mul_pos hc hxn]
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  have hg_norm_le : ‖g‖ ≤ C := by
    have hsq : ‖g‖ * ‖g‖ ≤ C * ‖g‖ := by
      calc ‖g‖ * ‖g‖ = ‖g‖ ^ 2 := (sq ‖g‖).symm
        _ = ⟪g, g⟫_ℝ := (real_inner_self_eq_norm_sq g).symm
        _ ≤ q g := hg_le g
        _ ≤ C * ‖g‖ := (hbounds g).2
    exact le_of_mul_le_mul_right hsq hgn
  refine ⟨hg_ne, hg_norm_le, ?_⟩
  rw [InnerProductGeometry.cos_angle]
  rw [le_div_iff₀ (mul_pos hgn hxn)]
  calc c / C * (‖g‖ * ‖x‖)
      ≤ c / C * (C * ‖x‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg_norm_le hxn.le)
          (div_nonneg hc.le hC.le)
    _ = c * ‖x‖ := by field_simp [hC.ne']
    _ ≤ ⟪g, x⟫_ℝ := hgx_ge

/-- **Boyd (1995) Lemma 2**: for any definite seminorm `q` on a finite-dimensional real inner
product space `E`, there exists `θmin ∈ (0, π / 2)` such that for every `x ≠ 0` and every
subgradient `g ∈ ∂q(x)`, the angle between `g` and `x` is at most `π / 2 - θmin`. -/
theorem exists_angle_subdifferential_seminorm_le [FiniteDimensional ℝ E]
    (q : Seminorm ℝ E) (hq : ∀ x, q x = 0 → x = 0) :
    ∃ θmin : ℝ, 0 < θmin ∧ θmin < Real.pi / 2 ∧
      ∀ ⦃x g : E⦄, x ≠ 0 →
        g ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (q z : EReal)) x →
        InnerProductGeometry.angle g x ≤ Real.pi / 2 - θmin := by
  obtain ⟨c, C, hc, hcC, hbounds⟩ := q.exists_norm_equiv_seminorm hq
  have hC : 0 < C := hc.trans_le hcC
  have hratio_pos : 0 < c / C := div_pos hc hC
  have hratio_le : c / C ≤ 1 := (div_le_one hC).mpr hcC
  set α : ℝ := Real.arcsin (c / C)
  have hα_pos : 0 < α := Real.arcsin_pos.mpr hratio_pos
  have hα_le : α ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two (c / C)
  set θmin : ℝ := α / 2
  have hθ_pos : 0 < θmin := half_pos hα_pos
  have hθ_lt_α : θmin < α := half_lt_self hα_pos
  have hθ_lt : θmin < Real.pi / 2 := lt_of_lt_of_le hθ_lt_α hα_le
  have hsin_lt : Real.sin θmin < c / C := by
    have hmem1 : θmin ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, hθ_lt.le⟩
    have hmem2 : α ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, hα_le⟩
    have hlt := Real.strictMonoOn_sin hmem1 hmem2 hθ_lt_α
    rwa [Real.sin_arcsin (by linarith) hratio_le] at hlt
  refine ⟨θmin, hθ_pos, hθ_lt, fun x g hx hg ↦ ?_⟩
  have hcos_ge := (cos_angle_subdifferential_seminorm_ge q hc hC hbounds hx hg).2.2
  have hcos_lt : Real.cos (Real.pi / 2 - θmin) < Real.cos (InnerProductGeometry.angle g x) := by
    rw [Real.cos_pi_div_two_sub]
    exact lt_of_lt_of_le hsin_lt hcos_ge
  have hmem_ang : InnerProductGeometry.angle g x ∈ Icc 0 Real.pi :=
    ⟨InnerProductGeometry.angle_nonneg g x, InnerProductGeometry.angle_le_pi g x⟩
  have hmem_rhs : Real.pi / 2 - θmin ∈ Icc 0 Real.pi :=
    ⟨by linarith, by linarith [Real.pi_pos]⟩
  exact ((Real.strictAntiOn_cos.lt_iff_gt hmem_rhs hmem_ang).1 hcos_lt).le

end SubgradientAngle

/-! ### Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: for the Euclidean norm `normSeminorm`,
`x = (1, 0)` is a nonzero vector with subgradient `g = x` achieving `angle g x = 0 < π / 2`. -/
theorem exists_subgradient_angle_zero_fin_two :
    ∃ x g : EuclideanSpace ℝ (Fin 2), x ≠ 0 ∧
      g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2)) z : EReal)) x ∧
      InnerProductGeometry.angle g x = 0 := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hx_norm : ‖x‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [x, Fin.sum_univ_two]
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx_norm
    exact zero_ne_one hx_norm
  refine ⟨x, x, hx_ne, ?_, InnerProductGeometry.angle_self hx_ne⟩
  rw [mem_subdifferential_seminorm_iff]
  refine ⟨fun z ↦ ?_, ?_⟩
  · simpa [hx_norm] using real_inner_le_norm z x
  · rw [real_inner_self_eq_norm_sq]
    simp [hx_norm]

/-- Sharpness witness on `EuclideanSpace ℝ (Fin 2)`: the definiteness hypothesis
`∀ x, q x = 0 → x = 0` in `Convex.exists_angle_subdifferential_seminorm_le` cannot be dropped,
since for the degenerate seminorm `q(z) = |z 0|`, the nonzero orthogonal vectors `x = (0, 1)` and
`g = (1, 0)` satisfy `g ∈ ∂q(x)` and `InnerProductGeometry.angle g x = π / 2`. -/
theorem exists_degenerate_seminorm_subgradient_angle_pi_div_two :
    ∃ (q : Seminorm ℝ (EuclideanSpace ℝ (Fin 2))) (x g : EuclideanSpace ℝ (Fin 2)),
      x ≠ 0 ∧ g ≠ 0 ∧
      g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (q z : EReal)) x ∧
      InnerProductGeometry.angle g x = Real.pi / 2 := by
  let q : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (normSeminorm ℝ ℝ).comp (EuclideanSpace.proj (0 : Fin 2)).toLinearMap
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hx_ne : x ≠ 0 := by
    intro h0
    have h1 : x.ofLp 1 = 0 := by rw [h0]; rfl
    simp [x] at h1
  have hg_ne : g ≠ 0 := by
    intro h0
    have h0' : g.ofLp 0 = 0 := by rw [h0]; rfl
    simp [g] at h0'
  have hinner_zg (z : EuclideanSpace ℝ (Fin 2)) : ⟪z, g⟫_ℝ = z.ofLp 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [g]
  have hq_apply (z : EuclideanSpace ℝ (Fin 2)) : q z = |z.ofLp 0| := by
    simp [q, Real.norm_eq_abs]
  have hgx_zero : ⟪g, x⟫_ℝ = 0 := by
    rw [real_inner_comm, hinner_zg]
    simp [x]
  refine ⟨q, x, g, hx_ne, hg_ne, ?_, ?_⟩
  · rw [mem_subdifferential_seminorm_iff]
    refine ⟨fun z ↦ ?_, ?_⟩
    · rw [hinner_zg, hq_apply]
      exact le_abs_self (z.ofLp 0)
    · rw [hinner_zg, hq_apply]
      simp [x]
  · rw [InnerProductGeometry.angle, hgx_zero, zero_div, Real.arccos_zero]

end Witnesses

end Convex

end
end
