/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Conic.AsymptoticConic.DualNorm
public import PaperLib.Optimization.Convex.NormedConvexDuality
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import PaperLib.Topology.FixedPoint.Lassonde
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
import PaperLib.Optimization.VariationalAnalysis.Coderivative
import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
import PaperLib.Optimization.VariationalAnalysis.NormalCone
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Arbitrary-Norm Distance Subdifferentials and Convex-Composite Chain Rules

Subdifferential calculus for definite norms, arbitrary-norm distance functions and their
set-valued metric projections (`Seminorm.projSet`), and exact chain and sum rules for smooth
convex-composite functions on real inner product spaces.

All results are proved under standard Lean axioms.

## Main declarations

* `VariationalAnalysis.normInfDist`, `VariationalAnalysis.abs_normInfDist_sub_le`,
  `VariationalAnalysis.convexOn_normInfDist`, `VariationalAnalysis.mem_projSet_iff_normInfDist`:
  arbitrary-norm distance function on real vector spaces, nonexpansiveness, convexity, and
  equivalence with `Seminorm.projSet`.
* `VariationalAnalysis.exists_norm_equiv_bounds`, `VariationalAnalysis.normInfDist_lipschitzWith`,
  `VariationalAnalysis.continuous_normInfDist`, `VariationalAnalysis.nonempty_projSet`,
  `VariationalAnalysis.normInfDist_eq_zero_iff`, `VariationalAnalysis.mem_projSet_of_tendsto`,
  `VariationalAnalysis.normInfDist_eq_infDist_of_normSeminorm`: norm equivalence, continuity,
  projection attainment, and outer semicontinuity on real normed spaces.
* `VariationalAnalysis.dualNormVal`, `VariationalAnalysis.isDualNormPair_dualNormVal`,
  `VariationalAnalysis.mem_innerLimitingSubdiff_seminorm_iff`: Riesz-identified dual norm via
  `PaperLib.Convex.dualNorm`, duality pairing with `TauCeti.IsDualNormPair`, and exact
  subdifferential of a definite seminorm.
* `VariationalAnalysis.innerLimitingSubdiff_normInfDist_of_mem`,
  `VariationalAnalysis.innerLimitingSubdiff_normInfDist_of_notMem`,
  `VariationalAnalysis.dualNormVal_eq_one_and_mem_normalCone_of_mem_subdiff_normInfDist_of_notMem`:
  exact subdifferential of the arbitrary-norm distance to a closed convex set.
* `VariationalAnalysis.adjoint_mem_innerFrechetSubdiff_convex_comp`,
  `VariationalAnalysis.innerLimitingSubdiff_convex_comp_eq`,
  `VariationalAnalysis.innerLimitingSubdiff_add_convex_comp_eq`: exact chain rule and additive
  sum rule for smooth convex-composite functions.
* `VariationalAnalysis.l1SeminormFin2`, `VariationalAnalysis.nonnegOrthantFin2`: concrete witness
  in two-dimensional Euclidean space with the $\ell_1$ norm and nonnegative orthant.
-/

public section
noncomputable section

open Filter Set Topology
open scoped BigOperators InnerProductSpace NNReal Pointwise

namespace VariationalAnalysis

/-! ### Arbitrary-norm distance and metric projection on real vector spaces -/

section NormInfDistAlgebraic

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

/-- Distance from a point `y` to a set `K` measured with respect to a seminorm `p`. -/
def normInfDist (p : Seminorm ℝ Y) (K : Set Y) (y : Y) : ℝ :=
  sInf ((fun z ↦ p (y - z)) '' K)

/-- Defining formula of `VariationalAnalysis.normInfDist`. -/
theorem normInfDist_def (p : Seminorm ℝ Y) (K : Set Y) (y : Y) :
    normInfDist p K y = sInf ((fun z ↦ p (y - z)) '' K) := by
  rw [normInfDist]

/-- The arbitrary-norm distance is always nonnegative. -/
theorem normInfDist_nonneg (p : Seminorm ℝ Y) (K : Set Y) (y : Y) : 0 ≤ normInfDist p K y := by
  rw [normInfDist_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨z, _, rfl⟩
  exact apply_nonneg p (y - z)

/-- The arbitrary-norm distance is bounded above by the `p`-distance to any point of `K`. -/
theorem normInfDist_le_of_mem {p : Seminorm ℝ Y} {K : Set Y} {y z : Y} (hz : z ∈ K) :
    normInfDist p K y ≤ p (y - z) := by
  rw [normInfDist_def]
  refine csInf_le ⟨0, ?_⟩ ⟨z, hz, rfl⟩
  rintro _ ⟨w, _, rfl⟩
  exact apply_nonneg p (y - w)

/-- Lower-bound characterization of `normInfDist` on a nonempty set `K`. -/
theorem le_normInfDist_iff {p : Seminorm ℝ Y} {K : Set Y} (hK : K.Nonempty) {y : Y} {r : ℝ} :
    r ≤ normInfDist p K y ↔ ∀ z ∈ K, r ≤ p (y - z) := by
  rw [normInfDist_def]
  constructor
  · intro hr z hz
    exact hr.trans (normInfDist_le_of_mem hz)
  · intro h
    refine le_csInf (hK.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact h z hz

/-- The arbitrary-norm distance vanishes at every point of `K`. -/
theorem normInfDist_of_mem {p : Seminorm ℝ Y} {K : Set Y} {y : Y} (hy : y ∈ K) :
    normInfDist p K y = 0 :=
  le_antisymm ((normInfDist_le_of_mem hy).trans_eq (by simp)) (normInfDist_nonneg p K y)

/-- Nonexpansiveness of `normInfDist` with respect to the seminorm `p`. -/
theorem abs_normInfDist_sub_le {p : Seminorm ℝ Y} {K : Set Y} (hK : K.Nonempty) (y₁ y₂ : Y) :
    |normInfDist p K y₁ - normInfDist p K y₂| ≤ p (y₁ - y₂) := by
  have hone : ∀ a b : Y, normInfDist p K a - normInfDist p K b ≤ p (a - b) := fun a b ↦ by
    have hle : normInfDist p K a - p (a - b) ≤ normInfDist p K b := by
      rw [le_normInfDist_iff hK]
      intro z hz
      have htri : p (a - z) ≤ p (a - b) + p (b - z) := by
        simpa [sub_add_sub_cancel] using map_add_le_add p (a - b) (b - z)
      linarith [normInfDist_le_of_mem (p := p) (y := a) hz]
    linarith
  rw [abs_le]
  refine ⟨?_, hone y₁ y₂⟩
  have hrev := hone y₂ y₁
  rw [show y₂ - y₁ = -(y₁ - y₂) by abel, map_neg_eq_map] at hrev
  linarith

/-- The arbitrary-norm distance to a nonempty convex set is convex on `Set.univ`. -/
theorem convexOn_normInfDist {p : Seminorm ℝ Y} {K : Set Y} (hK_conv : Convex ℝ K)
    (hK_ne : K.Nonempty) :
    ConvexOn ℝ Set.univ (normInfDist p K) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  change normInfDist p K (a • y₁ + b • y₂) ≤ a * normInfDist p K y₁ + b * normInfDist p K y₂
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [show b = 1 by linarith]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [show a = 1 by linarith]
  have hstep1 : ∀ z₁ ∈ K,
      normInfDist p K (a • y₁ + b • y₂) - a * p (y₁ - z₁) ≤ b * normInfDist p K y₂ := by
    intro z₁ hz₁
    have hle : (normInfDist p K (a • y₁ + b • y₂) - a * p (y₁ - z₁)) / b ≤ normInfDist p K y₂ := by
      rw [le_normInfDist_iff hK_ne]
      intro z₂ hz₂
      rw [div_le_iff₀ hb_pos]
      have hz_mem : a • z₁ + b • z₂ ∈ K := hK_conv hz₁ hz₂ ha hb hab
      have hdist := normInfDist_le_of_mem (p := p) (y := a • y₁ + b • y₂) hz_mem
      have hsplit : (a • y₁ + b • y₂) - (a • z₁ + b • z₂) = a • (y₁ - z₁) + b • (y₂ - z₂) := by
        module
      rw [hsplit] at hdist
      have htri : p (a • (y₁ - z₁) + b • (y₂ - z₂)) ≤ a * p (y₁ - z₁) + b * p (y₂ - z₂) :=
        (map_add_le_add p _ _).trans (by
          rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
      linarith
    linarith [(div_le_iff₀ hb_pos).1 hle]
  have hle2 : (normInfDist p K (a • y₁ + b • y₂) - b * normInfDist p K y₂) / a ≤
      normInfDist p K y₁ := by
    rw [le_normInfDist_iff hK_ne]
    intro z₁ hz₁
    rw [div_le_iff₀ ha_pos]
    linarith [hstep1 z₁ hz₁]
  linarith [(div_le_iff₀ ha_pos).1 hle2]

/-- Characterization of `Seminorm.projSet` in terms of `VariationalAnalysis.normInfDist`: a point
`xStar` belongs to `p.projSet K y` if and only if `xStar ∈ K` and
`p (y - xStar) = normInfDist p K y`. -/
theorem mem_projSet_iff_normInfDist {p : Seminorm ℝ Y} {K : Set Y} {y xStar : Y} :
    xStar ∈ p.projSet K y ↔ xStar ∈ K ∧ p (y - xStar) = normInfDist p K y := by
  rw [Seminorm.mem_projSet_iff]
  refine and_congr_right fun hxK ↦ ⟨fun hmin ↦ ?_, fun heq z hz ↦ ?_⟩
  · exact le_antisymm ((le_normInfDist_iff ⟨xStar, hxK⟩).2 hmin) (normInfDist_le_of_mem hxK)
  · exact heq.le.trans (normInfDist_le_of_mem hz)

end NormInfDistAlgebraic

/-! ### Norm equivalence, continuity, attainment, and outer semicontinuity on normed spaces -/

section NormEquivAndMetric

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- On a finite-dimensional real normed space, every definite seminorm is equivalent to the ambient
norm with explicit positive constants `0 < c_l ≤ c_u`. -/
theorem exists_norm_equiv_bounds [FiniteDimensional ℝ Y] {p : Seminorm ℝ Y}
    (hp : PaperLib.Convex.IsDefiniteNorm p) :
    ∃ c_l c_u : ℝ, 0 < c_l ∧ c_l ≤ c_u ∧ ∀ y : Y, c_l * ‖y‖ ≤ p y ∧ p y ≤ c_u * ‖y‖ := by
  obtain ⟨m, hm, hlow⟩ := PaperLib.Convex.exists_pos_mul_norm_le_of_isDefiniteNorm hp
  obtain ⟨M, _, hup⟩ := PaperLib.Convex.exists_le_mul_norm_of_seminorm p
  refine ⟨m, max m M, hm, le_max_left m M, fun y ↦ ⟨hlow y, ?_⟩⟩
  exact (hup y).trans (mul_le_mul_of_nonneg_right (le_max_right m M) (norm_nonneg y))

/-- Global Lipschitz bound for `normInfDist` when `p` is bounded above by `c_u * ‖·‖`. -/
theorem normInfDist_lipschitzWith {p : Seminorm ℝ Y} {K : Set Y} (hK : K.Nonempty) {c_u : ℝ}
    (hp : ∀ y, p y ≤ c_u * ‖y‖) (y₁ y₂ : Y) :
    |normInfDist p K y₁ - normInfDist p K y₂| ≤ c_u * ‖y₁ - y₂‖ :=
  (abs_normInfDist_sub_le hK y₁ y₂).trans (hp (y₁ - y₂))

/-- On a finite-dimensional real normed space, `normInfDist p K` is continuous for every seminorm
`p` and every subset `K`. -/
theorem continuous_normInfDist [FiniteDimensional ℝ Y] (p : Seminorm ℝ Y) (K : Set Y) :
    Continuous (normInfDist p K) := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · have h0 : normInfDist p ∅ = fun _ ↦ (0 : ℝ) := by
      funext y
      simp [normInfDist_def]
    rw [h0]
    exact continuous_const
  · obtain ⟨M, hM, hup⟩ := PaperLib.Convex.exists_le_mul_norm_of_seminorm p
    refine (LipschitzWith.of_dist_le_mul (K := ⟨M, hM.le⟩) fun y₁ y₂ ↦ ?_).continuous
    rw [Real.dist_eq, dist_eq_norm]
    exact normInfDist_lipschitzWith hK_ne hup y₁ y₂

/-- Existence of a metric projection in `p.projSet K y` onto a nonempty closed set in finite
dimensions for any definite seminorm `p`. -/
theorem nonempty_projSet [FiniteDimensional ℝ Y] {p : Seminorm ℝ Y}
    (hp : PaperLib.Convex.IsDefiniteNorm p) {K : Set Y} (hK_cl : IsClosed K) (hK_ne : K.Nonempty)
    (y : Y) :
    (p.projSet K y).Nonempty := by
  obtain ⟨c_l, _, hcl, _, hbd⟩ := exists_norm_equiv_bounds hp
  obtain ⟨z₀, hz₀⟩ := hK_ne
  let R : ℝ := p (y - z₀) / c_l
  let S : Set Y := K ∩ Metric.closedBall y R
  have hS_comp : IsCompact S :=
    (isCompact_closedBall y R).of_isClosed_subset
      (hK_cl.inter Metric.isClosed_closedBall) inter_subset_right
  have hz₀_S : z₀ ∈ S := by
    refine ⟨hz₀, Metric.mem_closedBall.2 ?_⟩
    rw [dist_eq_norm, norm_sub_rev, le_div_iff₀ hcl, mul_comm]
    exact (hbd (y - z₀)).1
  have hcont : Continuous (fun z ↦ p (y - z)) :=
    (PaperLib.Convex.continuous_of_seminorm p).comp (continuous_const.sub continuous_id)
  obtain ⟨zStar, hzStar_S, hzStar_min⟩ := hS_comp.exists_isMinOn ⟨z₀, hz₀_S⟩ hcont.continuousOn
  refine ⟨zStar, Seminorm.mem_projSet_iff.2 ⟨hzStar_S.1, fun z hz ↦ ?_⟩⟩
  by_cases hzB : z ∈ Metric.closedBall y R
  · exact hzStar_min ⟨hz, hzB⟩
  · have hlt : R < ‖y - z‖ := by
      rw [Metric.mem_closedBall, not_le, dist_eq_norm, norm_sub_rev] at hzB
      exact hzB
    have hmul : p (y - z₀) < c_l * ‖y - z‖ := by
      have := mul_lt_mul_of_pos_left hlt hcl
      rwa [mul_div_cancel₀ _ hcl.ne'] at this
    exact (hzStar_min hz₀_S).trans (hmul.le.trans (hbd (y - z)).1)

/-- For a definite seminorm on a finite-dimensional real normed space and a nonempty closed set `K`,
the arbitrary-norm distance vanishes at `y` if and only if `y ∈ K`. -/
theorem normInfDist_eq_zero_iff [FiniteDimensional ℝ Y] {p : Seminorm ℝ Y}
    (hp : PaperLib.Convex.IsDefiniteNorm p) {K : Set Y} (hK_cl : IsClosed K) (hK_ne : K.Nonempty)
    {y : Y} :
    normInfDist p K y = 0 ↔ y ∈ K := by
  refine ⟨fun h0 ↦ ?_, normInfDist_of_mem⟩
  obtain ⟨zStar, hzStar⟩ := nonempty_projSet hp hK_cl hK_ne y
  obtain ⟨hzK, hzEq⟩ := mem_projSet_iff_normInfDist.1 hzStar
  rw [h0] at hzEq
  have hyz : y = zStar := sub_eq_zero.1 (hp.eq_zero_iff.mp hzEq)
  rwa [hyz]

/-- Outer semicontinuity of the set-valued metric projection `p.projSet K` onto a closed set `K`
under any seminorm `p` on a finite-dimensional real normed space. -/
theorem mem_projSet_of_tendsto [FiniteDimensional ℝ Y] {p : Seminorm ℝ Y}
    {K : Set Y} (hK_cl : IsClosed K)
    {yn zn : ℕ → Y} {yBar zBar : Y}
    (hy : Tendsto yn atTop (𝓝 yBar)) (hz : Tendsto zn atTop (𝓝 zBar))
    (hmem : ∀ n, zn n ∈ p.projSet K (yn n)) :
    zBar ∈ p.projSet K yBar := by
  refine Seminorm.mem_projSet_iff.2
    ⟨hK_cl.mem_of_tendsto hz (Eventually.of_forall fun n ↦ (hmem n).1), fun x hx ↦ ?_⟩
  have hcont := PaperLib.Convex.continuous_of_seminorm p
  exact le_of_tendsto_of_tendsto
    ((hcont.tendsto _).comp (hy.sub hz))
    ((hcont.tendsto _).comp (hy.sub tendsto_const_nhds))
    (Eventually.of_forall fun n ↦ (hmem n).2 x hx)

end NormEquivAndMetric

/-- For the ambient norm seminorm `normSeminorm ℝ Y` on any real seminormed space, `normInfDist`
coincides with `Metric.infDist`. -/
theorem normInfDist_eq_infDist_of_normSeminorm {Y : Type*} [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] (K : Set Y) (y : Y) :
    normInfDist (normSeminorm ℝ Y) K y = Metric.infDist y K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp [normInfDist_def]
  · rw [normInfDist_def, Metric.infDist_eq_iInf]
    have himg : ((fun z ↦ normSeminorm ℝ Y (y - z)) '' K) =
        Set.range (fun z : K ↦ dist y (z : Y)) := by
      ext r
      simp only [mem_image, mem_range, Subtype.exists, coe_normSeminorm, dist_eq_norm, exists_prop]
    rw [himg, sInf_range]

/-! ### Dual norm on real inner product spaces and subdifferential of a seminorm -/

section DualNorm

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The dual norm value associated with a seminorm `p` on a real inner product space `Y`, defined
via the Riesz functional `innerSL ℝ u` as `PaperLib.Convex.dualNorm p (innerSL ℝ u)`. -/
def dualNormVal (p : Seminorm ℝ Y) (u : Y) : ℝ :=
  PaperLib.Convex.dualNorm p (innerSL ℝ u)

/-- Defining formula of `VariationalAnalysis.dualNormVal`. -/
theorem dualNormVal_def (p : Seminorm ℝ Y) (u : Y) :
    dualNormVal p u = PaperLib.Convex.dualNorm p (innerSL ℝ u) := by
  rw [dualNormVal]

/-- The dual norm value is always nonnegative. -/
theorem dualNormVal_nonneg (p : Seminorm ℝ Y) (u : Y) : 0 ≤ dualNormVal p u :=
  PaperLib.Convex.dualNorm_nonneg p (innerSL ℝ u)

/-- The dual norm value of `0` is `0`. -/
@[simp, grind =]
theorem dualNormVal_zero (p : Seminorm ℝ Y) : dualNormVal p 0 = 0 := by
  rw [dualNormVal_def, map_zero, PaperLib.Convex.dualNorm_zero]

/-- The dual norm value is symmetric under negation. -/
@[simp, grind =]
theorem dualNormVal_neg (p : Seminorm ℝ Y) (u : Y) : dualNormVal p (-u) = dualNormVal p u := by
  rw [dualNormVal_def, map_neg, PaperLib.Convex.dualNorm_neg, ← dualNormVal_def]

/-- The dual norm value is absolutely homogeneous. -/
theorem dualNormVal_smul (p : Seminorm ℝ Y) (c : ℝ) (u : Y) :
    dualNormVal p (c • u) = |c| * dualNormVal p u := by
  rw [dualNormVal_def, map_smulₛₗ, starRingEnd_apply, star_trivial, PaperLib.Convex.dualNorm_smul,
    ← dualNormVal_def]

/-- Upper-bound characterization of `dualNormVal` for a definite seminorm in finite dimensions. -/
theorem dualNormVal_le_iff [FiniteDimensional ℝ Y] {p : Seminorm ℝ Y}
    (hp : PaperLib.Convex.IsDefiniteNorm p) {u : Y} {M : ℝ} :
    dualNormVal p u ≤ M ↔ ∀ y : Y, p y ≤ 1 → ⟪u, y⟫_ℝ ≤ M := by
  simpa only [dualNormVal_def, innerSL_apply_apply] using
    PaperLib.Convex.dualNorm_le_iff hp (b := innerSL ℝ u) (C := M)

/-- Unit-ball characterization of `dualNormVal` for a definite seminorm in finite dimensions. -/
theorem dualNormVal_le_one_iff [FiniteDimensional ℝ Y] {p : Seminorm ℝ Y}
    (hp : PaperLib.Convex.IsDefiniteNorm p) {u : Y} :
    dualNormVal p u ≤ 1 ↔ ∀ y : Y, p y ≤ 1 → ⟪u, y⟫_ℝ ≤ 1 :=
  dualNormVal_le_iff hp

/-- Subadditivity of `dualNormVal` for a definite seminorm in finite dimensions. -/
theorem dualNormVal_add_le [FiniteDimensional ℝ Y] {p : Seminorm ℝ Y}
    (hp : PaperLib.Convex.IsDefiniteNorm p) (u₁ u₂ : Y) :
    dualNormVal p (u₁ + u₂) ≤ dualNormVal p u₁ + dualNormVal p u₂ := by
  simpa only [dualNormVal_def, map_add] using
    PaperLib.Convex.dualNorm_add_le hp (innerSL ℝ u₁) (innerSL ℝ u₂)

/-- One-sided generalized Cauchy--Schwarz / Hölder inequality for a definite seminorm and its dual
norm. -/
theorem inner_le_dualNormVal_mul [FiniteDimensional ℝ Y] {p : Seminorm ℝ Y}
    (hp : PaperLib.Convex.IsDefiniteNorm p) (u y : Y) :
    ⟪u, y⟫_ℝ ≤ dualNormVal p u * p y :=
  PaperLib.Convex.apply_le_dualNorm_mul hp (innerSL ℝ u) y

/-- Two-sided generalized Cauchy--Schwarz / Hölder inequality for a definite seminorm and its dual
norm. -/
theorem abs_inner_le_dualNormVal_mul [FiniteDimensional ℝ Y] {p : Seminorm ℝ Y}
    (hp : PaperLib.Convex.IsDefiniteNorm p) (u y : Y) :
    |⟪u, y⟫_ℝ| ≤ dualNormVal p u * p y :=
  PaperLib.Convex.abs_apply_le_dualNorm_mul hp (innerSL ℝ u) y

/-- The dual norm of a definite seminorm is itself definite in finite dimensions. -/
theorem dualNormVal_eq_zero_iff [FiniteDimensional ℝ Y] {p : Seminorm ℝ Y}
    (hp : PaperLib.Convex.IsDefiniteNorm p) {u : Y} :
    dualNormVal p u = 0 ↔ u = 0 := by
  rw [dualNormVal_def, PaperLib.Convex.dualNorm_eq_zero_iff hp]
  constructor
  · intro h0
    have hself : ⟪u, u⟫_ℝ = 0 := by
      simpa only [innerSL_apply_apply, zero_apply] using DFunLike.congr_fun h0 u
    exact inner_self_eq_zero.1 hself
  · rintro rfl
    exact map_zero _

private theorem convexOn_seminorm (p : Seminorm ℝ Y) : ConvexOn ℝ Set.univ p := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  change p (a • x + b • y) ≤ a * p x + b * p y
  exact (map_add_le_add p _ _).trans (by
    rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ha, abs_of_nonneg hb])

/-- Exact limiting subdifferential of a definite seminorm on a finite-dimensional real inner
product space: `u ∈ ∂p(w)` if and only if `p_*(u) ≤ 1` and `⟪u, w⟫_ℝ = p(w)`. -/
theorem mem_innerLimitingSubdiff_seminorm_iff [FiniteDimensional ℝ Y] {p : Seminorm ℝ Y}
    (hp : PaperLib.Convex.IsDefiniteNorm p) {w u : Y} :
    u ∈ innerLimitingSubdiff (fun z ↦ (p z : EReal)) w ↔
      dualNormVal p u ≤ 1 ∧ ⟪u, w⟫_ℝ = p w := by
  rw [innerLimitingSubdiff_coe_eq_subdifferential_of_convexOn (convexOn_seminorm p),
    TauCeti.mem_subdifferential_iff]
  simp only [ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true, true_and,
    innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
  constructor
  · intro hsub
    have h0 := hsub 0
    simp only [zero_sub, inner_neg_left, map_zero] at h0
    have h2 := hsub ((2 : ℝ) • w)
    have h2sub : (2 : ℝ) • w - w = w := by module
    rw [h2sub, map_smul_eq_mul, Real.norm_of_nonneg (by positivity)] at h2
    have heq : ⟪u, w⟫_ℝ = p w := by
      rw [real_inner_comm]
      linarith
    refine ⟨(dualNormVal_le_one_iff hp).2 fun y hy ↦ ?_, heq⟩
    have hy' := hsub y
    rw [inner_sub_left, real_inner_comm u y, real_inner_comm u w] at hy'
    linarith
  · rintro ⟨hdu, heq⟩ z
    rw [inner_sub_left, real_inner_comm u z, real_inner_comm u w, heq]
    have hcs := inner_le_dualNormVal_mul hp u z
    have hle : dualNormVal p u * p z ≤ p z :=
      mul_le_of_le_one_left (apply_nonneg p z) hdu
    linarith

/-- On a finite-dimensional real inner product space, a definite seminorm `p` and its dual norm
`dualNormVal p` form a `TauCeti.IsDualNormPair`. -/
theorem isDualNormPair_dualNormVal [FiniteDimensional ℝ Y] {p : Seminorm ℝ Y}
    (hp : PaperLib.Convex.IsDefiniteNorm p) :
    TauCeti.IsDualNormPair p (dualNormVal p) := by
  obtain ⟨_, hlip⟩ := PaperLib.Convex.lipschitzWith_of_seminorm p
  have hloc : ∀ x : Y, IsLocallyLipschitzAt p x :=
    locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hlip.locallyLipschitz
  rw [TauCeti.isDualNormPair_iff]
  refine ⟨apply_nonneg p, dualNormVal_nonneg p,
    fun c x ↦ by simpa [Real.norm_eq_abs] using map_smul_eq_mul p c x,
    dualNormVal_smul p,
    fun x v ↦ by
      rw [real_inner_comm, mul_comm]
      exact inner_le_dualNormVal_mul hp v x,
    fun x ε hε ↦ ?_, fun v ε hε ↦ ?_⟩
  · obtain ⟨v, hv⟩ := nonempty_innerLimitingSubdiff_of_isLocallyLipschitzAt (hloc x)
    obtain ⟨hdv, heq⟩ := (mem_innerLimitingSubdiff_seminorm_iff hp).1 hv
    exact ⟨v, hdv, by rw [real_inner_comm, heq]; linarith⟩
  · obtain ⟨x, hx, hle⟩ := (PaperLib.Convex.le_dualNorm_iff hp (b := innerSL ℝ v)).1 le_rfl
    refine ⟨x, hx, ?_⟩
    rw [real_inner_comm]
    have hle' : dualNormVal p v ≤ ⟪v, x⟫_ℝ := by
      simpa only [dualNormVal_def, innerSL_apply_apply] using hle
    linarith

end DualNorm

/-! ### Subdifferential of the arbitrary-norm distance function -/

section NormInfDistSubdiff

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private theorem mem_innerLimitingNormalCone_iff_of_convex {K : Set Y} (hK_conv : Convex ℝ K)
    {x u : Y} (hx : x ∈ K) :
    u ∈ innerLimitingNormalCone K x ↔ ∀ z ∈ K, ⟪u, z - x⟫_ℝ ≤ 0 := by
  rw [mem_innerLimitingNormalCone_iff, limitingNormalCone_eq_frechetNormalCone_of_convex hK_conv hx,
    mem_frechetNormalCone_iff_of_convex hK_conv hx]
  simp only [innerSL_apply_apply]

/-- Exact limiting subdifferential of `normInfDist p K` at a point `yBar ∈ K` for a closed convex
set `K` and a definite seminorm `p` on a finite-dimensional real inner product space. -/
theorem innerLimitingSubdiff_normInfDist_of_mem [FiniteDimensional ℝ Y] {p : Seminorm ℝ Y}
    (hp : PaperLib.Convex.IsDefiniteNorm p) {K : Set Y} (hK_cl : IsClosed K) (hK_conv : Convex ℝ K)
    {yBar : Y} (hy : yBar ∈ K) :
    innerLimitingSubdiff (fun y ↦ (normInfDist p K y : EReal)) yBar =
      {u ∈ innerLimitingNormalCone K yBar | dualNormVal p u ≤ 1} := by
  have hK_ne : K.Nonempty := ⟨yBar, hy⟩
  ext u
  rw [innerLimitingSubdiff_coe_eq_subdifferential_of_convexOn (convexOn_normInfDist hK_conv hK_ne),
    TauCeti.mem_subdifferential_iff, mem_ofPred_eq,
    mem_innerLimitingNormalCone_iff_of_convex hK_conv hy]
  simp only [ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true, true_and,
    innerₗ_apply_apply]
  simp only [normInfDist_of_mem hy, EReal.coe_zero, zero_add, EReal.coe_le_coe_iff]
  constructor
  · intro hsub
    refine ⟨fun z hz ↦ ?_, (dualNormVal_le_one_iff hp).2 fun v hv ↦ ?_⟩
    · rw [real_inner_comm]
      exact (hsub z).trans_eq (normInfDist_of_mem hz)
    · have h1 := hsub (yBar + v)
      rw [add_sub_cancel_left, real_inner_comm] at h1
      have h2 : normInfDist p K (yBar + v) ≤ p v := by
        simpa [add_sub_cancel_left] using normInfDist_le_of_mem (p := p) (y := yBar + v) hy
      exact h1.trans (h2.trans hv)
  · rintro ⟨hnorm, hdu⟩ y
    obtain ⟨zStar, hzStar⟩ := nonempty_projSet hp hK_cl hK_ne y
    obtain ⟨hzK, hzEq⟩ := mem_projSet_iff_normInfDist.1 hzStar
    rw [real_inner_comm, ← hzEq, show y - yBar = (y - zStar) + (zStar - yBar) by abel,
      inner_add_right]
    have h1 : ⟪u, y - zStar⟫_ℝ ≤ p (y - zStar) :=
      (inner_le_dualNormVal_mul hp u (y - zStar)).trans
        (mul_le_of_le_one_left (apply_nonneg p _) hdu)
    linarith [hnorm zStar hzK]

/-- Exact limiting subdifferential of `normInfDist p K` for a nonempty closed convex set `K` and a
definite seminorm `p` on a finite-dimensional real inner product space (in particular, at any
exterior point `yBar ∉ K`). -/
theorem innerLimitingSubdiff_normInfDist_of_notMem [FiniteDimensional ℝ Y] {p : Seminorm ℝ Y}
    (hp : PaperLib.Convex.IsDefiniteNorm p) {K : Set Y} (hK_cl : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_ne : K.Nonempty) {yBar : Y} :
    innerLimitingSubdiff (fun y ↦ (normInfDist p K y : EReal)) yBar =
      ⋃ xStar ∈ p.projSet K yBar,
        (Neg.neg '' innerLimitingSubdiff (fun z ↦ (p z : EReal)) (xStar - yBar)) ∩
          innerLimitingNormalCone K xStar := by
  ext u
  rw [innerLimitingSubdiff_coe_eq_subdifferential_of_convexOn (convexOn_normInfDist hK_conv hK_ne),
    TauCeti.mem_subdifferential_iff, mem_iUnion₂]
  simp only [ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true, true_and,
    innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff, mem_inter_iff, mem_image]
  constructor
  · intro hsub
    obtain ⟨xStar, hxStar⟩ := nonempty_projSet hp hK_cl hK_ne yBar
    obtain ⟨hxK, hxEq⟩ := mem_projSet_iff_normInfDist.1 hxStar
    refine ⟨xStar, hxStar, ⟨-u, ?_, neg_neg u⟩, ?_⟩
    · rw [mem_innerLimitingSubdiff_seminorm_iff hp, dualNormVal_neg]
      have hdu : dualNormVal p u ≤ 1 := (dualNormVal_le_one_iff hp).2 fun v hv ↦ by
        have h1 := hsub (yBar + v)
        rw [add_sub_cancel_left, real_inner_comm] at h1
        have h2 := (abs_le.1 (abs_normInfDist_sub_le (p := p) hK_ne (yBar + v) yBar)).2
        rw [add_sub_cancel_left] at h2
        linarith
      have hpeq : p (xStar - yBar) = normInfDist p K yBar := by
        rw [show xStar - yBar = -(yBar - xStar) by abel, map_neg_eq_map, hxEq]
      have hle1 : ⟪-u, xStar - yBar⟫_ℝ ≤ p (xStar - yBar) :=
        (inner_le_dualNormVal_mul hp (-u) (xStar - yBar)).trans
          (by rw [dualNormVal_neg]; exact mul_le_of_le_one_left (apply_nonneg p _) hdu)
      have hle2 : normInfDist p K yBar ≤ ⟪-u, xStar - yBar⟫_ℝ := by
        have h1 := hsub xStar
        rw [normInfDist_of_mem hxK, real_inner_comm] at h1
        rw [inner_neg_left]
        linarith
      exact ⟨hdu, le_antisymm hle1 (by linarith)⟩
    · rw [mem_innerLimitingNormalCone_iff_of_convex hK_conv hxK]
      intro z hz
      have h1 := hsub z
      rw [normInfDist_of_mem hz, real_inner_comm] at h1
      have hdu : dualNormVal p u ≤ 1 := (dualNormVal_le_one_iff hp).2 fun v hv ↦ by
        have hv1 := hsub (yBar + v)
        rw [add_sub_cancel_left, real_inner_comm] at hv1
        have hv2 := (abs_le.1 (abs_normInfDist_sub_le (p := p) hK_ne (yBar + v) yBar)).2
        rw [add_sub_cancel_left] at hv2
        linarith
      have hup : ⟪u, yBar - xStar⟫_ℝ ≤ normInfDist p K yBar := by
        rw [← hxEq]
        exact (inner_le_dualNormVal_mul hp u (yBar - xStar)).trans
          (mul_le_of_le_one_left (apply_nonneg p _) hdu)
      have hsplit : z - yBar = (z - xStar) - (yBar - xStar) := by abel
      rw [hsplit, inner_sub_right] at h1
      linarith
  · rintro ⟨xStar, hxStar, ⟨v, hv, rfl⟩, hnorm⟩ y
    obtain ⟨hxK, hxEq⟩ := mem_projSet_iff_normInfDist.1 hxStar
    rw [mem_innerLimitingSubdiff_seminorm_iff hp] at hv
    rw [mem_innerLimitingNormalCone_iff_of_convex hK_conv hxK] at hnorm
    have hdu : dualNormVal p (-v) ≤ 1 := by rw [dualNormVal_neg]; exact hv.1
    have hpeq : p (xStar - yBar) = normInfDist p K yBar := by
      rw [show xStar - yBar = -(yBar - xStar) by abel, map_neg_eq_map, hxEq]
    have hinner_eq : ⟪-v, yBar - xStar⟫_ℝ = normInfDist p K yBar := by
      rw [inner_neg_left, show yBar - xStar = -(xStar - yBar) by abel, inner_neg_right, neg_neg,
        hv.2, hpeq]
    obtain ⟨zStar, hzStar⟩ := nonempty_projSet hp hK_cl hK_ne y
    obtain ⟨hzK, hzEq⟩ := mem_projSet_iff_normInfDist.1 hzStar
    rw [real_inner_comm, ← hzEq]
    have hsplit : y - yBar = (y - zStar) + (zStar - xStar) - (yBar - xStar) := by abel
    rw [hsplit, inner_sub_right, inner_add_right, hinner_eq]
    have h1 : ⟪-v, y - zStar⟫_ℝ ≤ p (y - zStar) :=
      (inner_le_dualNormVal_mul hp (-v) (y - zStar)).trans
        (mul_le_of_le_one_left (apply_nonneg p _) hdu)
    linarith [hnorm zStar hzK]

/-- Every limiting subgradient of `normInfDist p K` at an exterior point `yBar ∉ K` has unit dual
norm and belongs to the limiting normal cone to `K` at some metric projection `xStar`. -/
theorem dualNormVal_eq_one_and_mem_normalCone_of_mem_subdiff_normInfDist_of_notMem
    [FiniteDimensional ℝ Y] {p : Seminorm ℝ Y} (hp : PaperLib.Convex.IsDefiniteNorm p) {K : Set Y}
    (hK_cl : IsClosed K) (hK_conv : Convex ℝ K) (hK_ne : K.Nonempty) {yBar u : Y}
    (hy : yBar ∉ K) (hu : u ∈ innerLimitingSubdiff (fun y ↦ (normInfDist p K y : EReal)) yBar) :
    dualNormVal p u = 1 ∧ ∃ xStar ∈ p.projSet K yBar, u ∈ innerLimitingNormalCone K xStar := by
  rw [innerLimitingSubdiff_normInfDist_of_notMem hp hK_cl hK_conv hK_ne, mem_iUnion₂] at hu
  rcases hu with ⟨xStar, hxStar, ⟨v, hv, rfl⟩, hnorm⟩
  obtain ⟨_, hxEq⟩ := mem_projSet_iff_normInfDist.1 hxStar
  rw [mem_innerLimitingSubdiff_seminorm_iff hp] at hv
  have hd_pos : 0 < normInfDist p K yBar :=
    lt_of_le_of_ne (normInfDist_nonneg p K yBar) fun h0 ↦
      hy ((normInfDist_eq_zero_iff hp hK_cl hK_ne).1 h0.symm)
  have hpeq : p (xStar - yBar) = normInfDist p K yBar := by
    rw [show xStar - yBar = -(yBar - xStar) by abel, map_neg_eq_map, hxEq]
  have hdu_le : dualNormVal p (-v) ≤ 1 := by rw [dualNormVal_neg]; exact hv.1
  have hdu_ge : 1 ≤ dualNormVal p (-v) := by
    have hcs := inner_le_dualNormVal_mul hp v (xStar - yBar)
    rw [hv.2, hpeq, ← dualNormVal_neg p v] at hcs
    have hmul : 1 * normInfDist p K yBar ≤ dualNormVal p (-v) * normInfDist p K yBar := by
      simpa only [one_mul] using hcs
    exact le_of_mul_le_mul_right hmul hd_pos
  exact ⟨le_antisymm hdu_le hdu_ge, xStar, hxStar, hnorm⟩

end NormInfDistSubdiff

/-! ### Exact chain rule and sum rule for smooth convex-composite functions -/

section ConvexComposite

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Adjoint pullback of a global convex subgradient of `ψ` at `g x` through a Fréchet derivative
`L` of `g` at `x` yields a Fréchet subgradient of `ψ ∘ g` at `x`. -/
theorem adjoint_mem_innerFrechetSubdiff_convex_comp [CompleteSpace X] [CompleteSpace Y]
    {ψ : Y → ℝ} {g : X → Y} {L : X →L[ℝ] Y} {x : X} {u : Y}
    (hg : HasFDerivAt g L x)
    (hu : u ∈ TauCeti.subdifferential (innerₗ Y) (fun y ↦ (ψ y : EReal)) (g x)) :
    ContinuousLinearMap.adjoint L u ∈ innerFrechetSubdiff (fun z ↦ (ψ (g z) : EReal)) x := by
  rw [TauCeti.mem_subdifferential_iff] at hu
  have hsub : ∀ y : Y, ψ (g x) + ⟪u, y - g x⟫_ℝ ≤ ψ y := fun y ↦ by
    have h := hu.2.2 y
    simp only [innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    rwa [real_inner_comm]
  rw [mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_coe_iff]
  intro ε hε
  by_cases hu0 : u = 0
  · subst hu0
    filter_upwards with z
    simp only [map_zero, zero_apply, add_zero]
    have h0 := hsub (g z)
    rw [inner_zero_left, add_zero] at h0
    nlinarith [norm_nonneg (z - x)]
  · have hun : 0 < ‖u‖ := norm_pos_iff.2 hu0
    have hbound := hg.isLittleO.bound (div_pos hε hun)
    filter_upwards [hbound] with z hz
    simp only [innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left]
    have herr : ⟪u, L (z - x) - (g z - g x)⟫_ℝ ≤ ε * ‖z - x‖ := by
      calc ⟪u, L (z - x) - (g z - g x)⟫_ℝ
          ≤ ‖u‖ * ‖L (z - x) - (g z - g x)‖ := real_inner_le_norm _ _
        _ = ‖u‖ * ‖g z - g x - L (z - x)‖ := by rw [norm_sub_rev]
        _ ≤ ‖u‖ * (ε / ‖u‖ * ‖z - x‖) := mul_le_mul_of_nonneg_left hz hun.le
        _ = ε * ‖z - x‖ := by field_simp [hun.ne']
    rw [inner_sub_right] at herr
    linarith [hsub (g z)]

private theorem isLocallyLipschitzAt_of_convexOn [FiniteDimensional ℝ Y]
    {ψ : Y → ℝ} (hψ : ConvexOn ℝ Set.univ ψ) (y : Y) : IsLocallyLipschitzAt ψ y :=
  locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hψ.locallyLipschitz y

private theorem smul_mem_innerFrechetSubdiff_coe {f : X → ℝ} {x v : X} {c : ℝ} (hc : 0 < c)
    (hv : v ∈ innerFrechetSubdiff (fun z ↦ (f z : EReal)) x) :
    c • v ∈ innerFrechetSubdiff (fun z ↦ ((c * f z : ℝ) : EReal)) x := by
  rw [mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_coe_iff] at hv ⊢
  intro ε hε
  filter_upwards [hv (ε / c) (div_pos hε hc)] with z hz
  simp only [innerSL_apply_apply, real_inner_smul_left] at hz ⊢
  have hmul := mul_le_mul_of_nonneg_left hz hc.le
  have hcancel : c * (ε / c * ‖z - x‖) = ε * ‖z - x‖ := by field_simp [hc.ne']
  linarith

private theorem isLocallyLipschitzAt_mul_comp {ψ : Y → ℝ} {g : X → Y} {x : X}
    (hψ : IsLocallyLipschitzAt ψ (g x)) (hg : ContDiffAt ℝ 1 g x) (ρ : ℝ) :
    IsLocallyLipschitzAt (fun z ↦ ρ * ψ (g z)) x := by
  obtain ⟨Kψ, hKψ_nn, Uψ, hUψ, hψ_lip⟩ := isLocallyLipschitzAt_iff.1 hψ
  obtain ⟨Kg, Ug, hUg, hg_lip⟩ :=
    (hg.hasStrictFDerivAt (hg.differentiableAt one_ne_zero).hasFDerivAt
      one_ne_zero).locallyLipschitzAt
  have hg_cont : ContinuousAt g x := hg.continuousAt
  let V : Set X := Ug ∩ g ⁻¹' Uψ
  have hV : V ∈ 𝓝 x := Filter.inter_mem hUg (hg_cont.preimage_mem_nhds hUψ)
  refine isLocallyLipschitzAt_iff.2 ⟨|ρ| * Kψ * (Kg : ℝ), by positivity, V, hV,
    fun y hy z hz ↦ ?_⟩
  have h1 : |ρ * ψ (g y) - ρ * ψ (g z)| = |ρ| * |ψ (g y) - ψ (g z)| := by
    rw [← mul_sub, abs_mul]
  have h2 : |ψ (g y) - ψ (g z)| ≤ Kψ * ‖g y - g z‖ := hψ_lip (g y) hy.2 (g z) hz.2
  have h3 : ‖g y - g z‖ ≤ (Kg : ℝ) * ‖y - z‖ := by
    simpa [dist_eq_norm] using hg_lip.dist_le_mul y hy.1 z hz.1
  calc |ρ * ψ (g y) - ρ * ψ (g z)|
      = |ρ| * |ψ (g y) - ψ (g z)| := h1
    _ ≤ |ρ| * (Kψ * ‖g y - g z‖) := mul_le_mul_of_nonneg_left h2 (abs_nonneg ρ)
    _ ≤ |ρ| * (Kψ * ((Kg : ℝ) * ‖y - z‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hKψ_nn) (abs_nonneg ρ)
    _ = |ρ| * Kψ * (Kg : ℝ) * ‖y - z‖ := by ring

/-- Exact limiting subdifferential chain rule for the composition of a finite-valued convex
function `ψ` with a continuously differentiable map `g` between finite-dimensional real inner
product spaces. -/
theorem innerLimitingSubdiff_convex_comp_eq
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {ψ : Y → ℝ} {g : X → Y} {x : X}
    (hψ : ConvexOn ℝ Set.univ ψ) (hg : ContDiffAt ℝ 1 g x) :
    innerLimitingSubdiff (fun z ↦ (ψ (g z) : EReal)) x =
      (ContinuousLinearMap.adjoint (fderiv ℝ g x)) ''
        innerLimitingSubdiff (fun y ↦ (ψ y : EReal)) (g x) := by
  have hstrict : HasStrictFDerivAt g (fderiv ℝ g x) x :=
    hg.hasStrictFDerivAt (hg.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  apply Set.Subset.antisymm
  · exact innerLimitingSubdiff_comp_subset_of_hasStrictFDerivAt
      (isLocallyLipschitzAt_of_convexOn hψ (g x)) hstrict
  · rintro _ ⟨u, hu, rfl⟩
    rw [innerLimitingSubdiff_coe_eq_subdifferential_of_convexOn hψ] at hu
    exact innerFrechetSubdiff_subset_innerLimitingSubdiff _ _
      (adjoint_mem_innerFrechetSubdiff_convex_comp hstrict.hasFDerivAt hu)

/-- Exact limiting subdifferential sum-and-chain rule for `f + ϑ + ρ * (ψ ∘ g)` with `f, g`
continuously differentiable at `x`, `ϑ, ψ` finite-valued convex, and `ρ > 0`. -/
theorem innerLimitingSubdiff_add_convex_comp_eq
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {f ϑ : X → ℝ} {ψ : Y → ℝ} {g : X → Y} {x : X} {ρ : ℝ}
    (hf : ContDiffAt ℝ 1 f x) (hϑ : ConvexOn ℝ Set.univ ϑ)
    (hψ : ConvexOn ℝ Set.univ ψ) (hg : ContDiffAt ℝ 1 g x) (hρ : 0 < ρ) :
    innerLimitingSubdiff (fun z ↦ ((f z + ϑ z + ρ * ψ (g z) : ℝ) : EReal)) x =
      {gradient f x} + innerLimitingSubdiff (fun z ↦ (ϑ z : EReal)) x +
        (ρ • innerLimitingSubdiff (fun z ↦ (ψ (g z) : EReal)) x) := by
  have hfun : (fun z ↦ ((f z + ϑ z + ρ * ψ (g z) : ℝ) : EReal)) =
      fun z ↦ (((ϑ z + ρ * ψ (g z) : ℝ) : EReal) + (f z : EReal)) := by
    ext z; rw [← EReal.coe_add]; congr 1; ring
  have hgrad_sl : innerSL ℝ (gradient f x) = fderiv ℝ f x := by
    ext v
    exact inner_gradient_left
  have hshift : ∀ w : X,
      w ∈ innerLimitingSubdiff (fun z ↦ ((f z + ϑ z + ρ * ψ (g z) : ℝ) : EReal)) x ↔
        w - gradient f x ∈ innerLimitingSubdiff (fun z ↦ ((ϑ z + ρ * ψ (g z) : ℝ) : EReal)) x := by
    intro w
    rw [hfun, mem_innerLimitingSubdiff_iff, mem_limitingSubdiff_add_coe_iff_of_contDiffAt hf,
      ← hgrad_sl, ← map_sub, mem_innerLimitingSubdiff_iff]
  ext w
  constructor
  · intro hw
    rw [hshift] at hw
    have hsub := innerLimitingSubdiff_add_subset_of_isLocallyLipschitzAt
      (isLocallyLipschitzAt_of_convexOn hϑ x)
      (isLocallyLipschitzAt_mul_comp (isLocallyLipschitzAt_of_convexOn hψ (g x)) hg ρ) hw
    rcases Set.mem_add.1 hsub with ⟨v₁, hv₁, v₂, hv₂, hsum⟩
    have hsmul : innerLimitingSubdiff (fun z ↦ ((ρ * ψ (g z) : ℝ) : EReal)) x =
        ρ • innerLimitingSubdiff (fun z ↦ (ψ (g z) : EReal)) x := by
      simp_rw [EReal.coe_mul]
      exact innerLimitingSubdiff_smul_of_pos hρ
    rw [hsmul] at hv₂
    refine Set.mem_add.2 ⟨gradient f x + v₁, Set.mem_add.2 ⟨gradient f x, rfl, v₁, hv₁, rfl⟩,
      v₂, hv₂, ?_⟩
    rw [add_assoc, hsum, add_sub_cancel]
  · intro hw
    rcases Set.mem_add.1 hw with ⟨s, hs, v₂, hv₂, rfl⟩
    rcases Set.mem_add.1 hs with ⟨gf, hgf, v₁, hv₁, rfl⟩
    rw [mem_singleton_iff] at hgf
    subst hgf
    rw [hshift]
    have hcancel : gradient f x + v₁ + v₂ - gradient f x = v₁ + v₂ := by abel
    rw [hcancel]
    have hv₁_fre : v₁ ∈ innerFrechetSubdiff (fun z ↦ (ϑ z : EReal)) x := by
      rw [innerLimitingSubdiff_coe_eq_subdifferential_of_convexOn hϑ] at hv₁
      rw [mem_innerFrechetSubdiff_iff]
      refine subdifferential_subset_frechetSubdiff ?_
      rw [TauCeti.mem_subdifferential_iff] at hv₁ ⊢
      simpa only [evalPairing_apply, innerSL_apply_apply, innerₗ_apply_apply,
        real_inner_comm] using hv₁
    rcases Set.mem_smul_set.1 hv₂ with ⟨w₂, hw₂, rfl⟩
    rw [innerLimitingSubdiff_convex_comp_eq hψ hg] at hw₂
    rcases hw₂ with ⟨u, hu, rfl⟩
    rw [innerLimitingSubdiff_coe_eq_subdifferential_of_convexOn hψ] at hu
    have hw₂_fre : ContinuousLinearMap.adjoint (fderiv ℝ g x) u ∈
        innerFrechetSubdiff (fun z ↦ (ψ (g z) : EReal)) x :=
      adjoint_mem_innerFrechetSubdiff_convex_comp
        (hg.differentiableAt one_ne_zero).hasFDerivAt hu
    have hρw₂_fre : ρ • ContinuousLinearMap.adjoint (fderiv ℝ g x) u ∈
        innerFrechetSubdiff (fun z ↦ ((ρ * ψ (g z) : ℝ) : EReal)) x :=
      smul_mem_innerFrechetSubdiff_coe hρ hw₂_fre
    have hadd_fre : v₁ + ρ • ContinuousLinearMap.adjoint (fderiv ℝ g x) u ∈
        innerFrechetSubdiff (fun z ↦ ((ϑ z + ρ * ψ (g z) : ℝ) : EReal)) x := by
      rw [mem_innerFrechetSubdiff_iff, map_add]
      have hfun_add : (fun z ↦ ((ϑ z + ρ * ψ (g z) : ℝ) : EReal)) =
          (fun z ↦ (ϑ z : EReal)) + (fun z ↦ ((ρ * ψ (g z) : ℝ) : EReal)) := by
        ext z; exact EReal.coe_add _ _
      rw [hfun_add]
      exact add_mem_frechetSubdiff (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _)
        (mem_innerFrechetSubdiff_iff.1 hv₁_fre) (mem_innerFrechetSubdiff_iff.1 hρw₂_fre)
    exact innerFrechetSubdiff_subset_innerLimitingSubdiff _ _ hadd_fre

end ConvexComposite

/-! ### Non-degenerate witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- The $\ell_1$ seminorm on `EuclideanSpace ℝ (Fin 2)`. -/
def l1SeminormFin2 : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)) where
  toFun y := |y 0| + |y 1|
  map_zero' := by simp
  add_le' x y := by
    have h0 := abs_add_le (x 0) (y 0)
    have h1 := abs_add_le (x 1) (y 1)
    change |x 0 + y 0| + |x 1 + y 1| ≤ (|x 0| + |x 1|) + (|y 0| + |y 1|)
    linarith
  neg' x := by
    change |-x 0| + |-x 1| = |x 0| + |x 1|
    simp
  smul' c x := by
    change |c * x 0| + |c * x 1| = ‖c‖ * (|x 0| + |x 1|)
    rw [abs_mul, abs_mul, Real.norm_eq_abs]
    ring

/-- Defining formula of `VariationalAnalysis.l1SeminormFin2`. -/
theorem l1SeminormFin2_def :
    (l1SeminormFin2 : EuclideanSpace ℝ (Fin 2) → ℝ) = fun y ↦ |y 0| + |y 1| := by
  ext y
  rw [l1SeminormFin2]
  rfl

/-- Evaluation formula of `VariationalAnalysis.l1SeminormFin2`. -/
@[simp, grind =]
theorem l1SeminormFin2_apply (y : EuclideanSpace ℝ (Fin 2)) :
    l1SeminormFin2 y = |y 0| + |y 1| := by
  rw [l1SeminormFin2]
  rfl

/-- The nonnegative orthant in `EuclideanSpace ℝ (Fin 2)`. -/
def nonnegOrthantFin2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | 0 ≤ y 0 ∧ 0 ≤ y 1}

/-- Defining formula of `VariationalAnalysis.nonnegOrthantFin2`. -/
theorem nonnegOrthantFin2_def :
    nonnegOrthantFin2 = {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0 ∧ 0 ≤ y 1} := by
  rw [nonnegOrthantFin2]

/-- `simp`-normal membership characterization of `VariationalAnalysis.nonnegOrthantFin2`. -/
@[simp, grind =]
theorem mem_nonnegOrthantFin2_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ nonnegOrthantFin2 ↔ 0 ≤ y 0 ∧ 0 ≤ y 1 :=
  Iff.rfl

/-- The $\ell_1$ seminorm on `EuclideanSpace ℝ (Fin 2)` is a definite norm. -/
theorem isDefiniteNorm_l1SeminormFin2 : PaperLib.Convex.IsDefiniteNorm l1SeminormFin2 := by
  rw [PaperLib.Convex.isDefiniteNorm_iff]
  intro y hy
  rw [l1SeminormFin2_apply] at hy
  have h0 : y 0 = 0 := abs_eq_zero.1 (by linarith [abs_nonneg (y 0), abs_nonneg (y 1)])
  have h1 : y 1 = 0 := abs_eq_zero.1 (by linarith [abs_nonneg (y 0), abs_nonneg (y 1)])
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- The dual norm of the $\ell_1$ seminorm on `EuclideanSpace ℝ (Fin 2)` is the $\ell_\infty$
norm `max |u 0| |u 1|`. -/
theorem dualNormVal_l1SeminormFin2 (u : EuclideanSpace ℝ (Fin 2)) :
    dualNormVal l1SeminormFin2 u = max |u 0| |u 1| := by
  have hinner : ∀ a b : EuclideanSpace ℝ (Fin 2), ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 := fun a b ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [mul_comm]
  apply le_antisymm
  · rw [dualNormVal_le_iff isDefiniteNorm_l1SeminormFin2]
    intro y hy
    rw [l1SeminormFin2_apply] at hy
    rw [hinner]
    calc u 0 * y 0 + u 1 * y 1
        ≤ |u 0 * y 0| + |u 1 * y 1| := add_le_add (le_abs_self _) (le_abs_self _)
      _ = |u 0| * |y 0| + |u 1| * |y 1| := by rw [abs_mul, abs_mul]
      _ ≤ max |u 0| |u 1| * |y 0| + max |u 0| |u 1| * |y 1| :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
      _ = max |u 0| |u 1| * (|y 0| + |y 1|) := by ring
      _ ≤ max |u 0| |u 1| * 1 :=
          mul_le_mul_of_nonneg_left hy (le_trans (abs_nonneg _) (le_max_left _ _))
      _ = max |u 0| |u 1| := mul_one _
  · refine max_le ?_ ?_
    · let y0 : EuclideanSpace ℝ (Fin 2) :=
        EuclideanSpace.single (0 : Fin 2) (if 0 ≤ u 0 then 1 else -1)
      have hy0 : l1SeminormFin2 y0 ≤ 1 := by
        rw [l1SeminormFin2_apply]
        dsimp only [y0]
        split_ifs <;> simp
      have hle := (dualNormVal_le_iff isDefiniteNorm_l1SeminormFin2 (u := u)).1 le_rfl y0 hy0
      rw [hinner] at hle
      dsimp only [y0] at hle
      split_ifs at hle with h
      · simpa [abs_of_nonneg h] using hle
      · push Not at h
        simpa [abs_of_neg h] using hle
    · let y1 : EuclideanSpace ℝ (Fin 2) :=
        EuclideanSpace.single (1 : Fin 2) (if 0 ≤ u 1 then 1 else -1)
      have hy1 : l1SeminormFin2 y1 ≤ 1 := by
        rw [l1SeminormFin2_apply]
        dsimp only [y1]
        split_ifs <;> simp
      have hle := (dualNormVal_le_iff isDefiniteNorm_l1SeminormFin2 (u := u)).1 le_rfl y1 hy1
      rw [hinner] at hle
      dsimp only [y1] at hle
      split_ifs at hle with h
      · simpa [abs_of_nonneg h] using hle
      · push Not at h
        simpa [abs_of_neg h] using hle

/-- Closed-form formula for the $\ell_1$ distance to the nonnegative orthant in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem normInfDist_l1SeminormFin2_nonnegOrthant (y : EuclideanSpace ℝ (Fin 2)) :
    normInfDist l1SeminormFin2 nonnegOrthantFin2 y = max (-y 0) 0 + max (-y 1) 0 := by
  let zStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![max (y 0) 0, max (y 1) 0]
  have hzStar : zStar ∈ nonnegOrthantFin2 := by
    simp [zStar]
  have hdist_zStar : l1SeminormFin2 (y - zStar) = max (-y 0) 0 + max (-y 1) 0 := by
    rw [l1SeminormFin2_apply]
    have h0 : |y 0 - max (y 0) 0| = max (-y 0) 0 := by
      rcases le_total 0 (y 0) with h | h
      · rw [max_eq_left h, sub_self, abs_zero, max_eq_right (by linarith)]
      · rw [max_eq_right h, sub_zero, abs_of_nonpos h, max_eq_left (by linarith)]
    have h1 : |y 1 - max (y 1) 0| = max (-y 1) 0 := by
      rcases le_total 0 (y 1) with h | h
      · rw [max_eq_left h, sub_self, abs_zero, max_eq_right (by linarith)]
      · rw [max_eq_right h, sub_zero, abs_of_nonpos h, max_eq_left (by linarith)]
    simpa [zStar] using congrArg₂ (· + ·) h0 h1
  apply le_antisymm
  · exact (normInfDist_le_of_mem hzStar).trans_eq hdist_zStar
  · rw [le_normInfDist_iff ⟨0, by simp⟩]
    intro z hz
    rw [mem_nonnegOrthantFin2_iff] at hz
    rw [l1SeminormFin2_apply]
    have h0 : max (-y 0) 0 ≤ |y 0 - z 0| :=
      max_le (by linarith [neg_le_abs (y 0 - z 0)]) (abs_nonneg _)
    have h1 : max (-y 1) 0 ≤ |y 1 - z 1| :=
      max_le (by linarith [neg_le_abs (y 1 - z 1)]) (abs_nonneg _)
    simpa using add_le_add h0 h1

private theorem isClosed_nonnegOrthantFin2 : IsClosed nonnegOrthantFin2 := by
  have h : nonnegOrthantFin2 =
      {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0} ∩ {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 1} := rfl
  rw [h]
  exact (isClosed_le continuous_const ((PiLp.continuous_apply 2 _ 0))).inter
    (isClosed_le continuous_const ((PiLp.continuous_apply 2 _ 1)))

private theorem convex_nonnegOrthantFin2 : Convex ℝ nonnegOrthantFin2 := by
  intro x hx y hy a b ha hb _
  rw [mem_nonnegOrthantFin2_iff] at hx hy ⊢
  exact ⟨by simpa using add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
    by simpa using add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)⟩

/-- Concrete interior, boundary, and exterior subdifferential witness for the $\ell_1$ distance to
the nonnegative orthant in `EuclideanSpace ℝ (Fin 2)`. -/
theorem innerLimitingSubdiff_l1Dist_nonnegOrthant_witness :
    let d := fun y ↦ (normInfDist l1SeminormFin2 nonnegOrthantFin2 y : EReal)
    innerLimitingSubdiff d (WithLp.toLp 2 ![1, 1]) = {0} ∧
    (WithLp.toLp 2 ![-1, 0] ∈ innerLimitingSubdiff d 0 ∧
      WithLp.toLp 2 ![1, 0] ∉ innerLimitingSubdiff d 0) ∧
    (WithLp.toLp 2 ![-1, -1] ∈ innerLimitingSubdiff d (WithLp.toLp 2 ![-1, -1]) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∉ innerLimitingSubdiff d (WithLp.toLp 2 ![-1, -1])) := by
  dsimp only
  have hinner : ∀ a b : EuclideanSpace ℝ (Fin 2), ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 := fun a b ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [mul_comm]
  have hcl := isClosed_nonnegOrthantFin2
  have hconv := convex_nonnegOrthantFin2
  have hdef := isDefiniteNorm_l1SeminormFin2
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hy : WithLp.toLp 2 ![(1 : ℝ), 1] ∈ nonnegOrthantFin2 := by simp
    rw [innerLimitingSubdiff_normInfDist_of_mem hdef hcl hconv hy]
    ext u
    rw [mem_ofPred_eq, mem_innerLimitingNormalCone_iff_of_convex hconv hy, mem_singleton_iff]
    constructor
    · rintro ⟨hnorm, _⟩
      have h0p := hnorm (WithLp.toLp 2 ![2, 1]) (by simp)
      have h0m := hnorm (WithLp.toLp 2 ![0, 1]) (by simp)
      have h1p := hnorm (WithLp.toLp 2 ![1, 2]) (by simp)
      have h1m := hnorm (WithLp.toLp 2 ![1, 0]) (by simp)
      rw [hinner] at h0p h0m h1p h1m
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0p h0m h1p h1m
      ext i
      fin_cases i <;> simp <;> linarith
    · rintro rfl
      simp
  · rw [innerLimitingSubdiff_normInfDist_of_mem hdef hcl hconv (by simp)]
    refine ⟨(mem_innerLimitingNormalCone_iff_of_convex hconv (by simp)).2 fun z hz ↦ ?_, ?_⟩
    · rw [mem_nonnegOrthantFin2_iff] at hz
      rw [hinner]
      simp [hz.1]
    · rw [dualNormVal_l1SeminormFin2]
      norm_num
  · rw [innerLimitingSubdiff_normInfDist_of_mem hdef hcl hconv (by simp)]
    intro hmem
    have hnorm := (mem_innerLimitingNormalCone_iff_of_convex hconv (by simp)).1 hmem.1
      (WithLp.toLp 2 ![1, 0]) (by simp)
    rw [hinner] at hnorm
    norm_num at hnorm
  · rw [innerLimitingSubdiff_normInfDist_of_notMem hdef hcl hconv ⟨0, by simp⟩, mem_iUnion₂]
    refine ⟨0, mem_projSet_iff_normInfDist.2 ⟨by simp, ?_⟩, ⟨WithLp.toLp 2 ![1, 1], ?_, ?_⟩, ?_⟩
    · rw [normInfDist_l1SeminormFin2_nonnegOrthant, l1SeminormFin2_apply]
      norm_num
    · rw [mem_innerLimitingSubdiff_seminorm_iff hdef, dualNormVal_l1SeminormFin2, hinner,
        l1SeminormFin2_apply]
      norm_num
    · ext i; fin_cases i <;> simp
    · rw [mem_innerLimitingNormalCone_iff_of_convex hconv (by simp)]
      intro z hz
      rw [mem_nonnegOrthantFin2_iff] at hz
      rw [hinner]
      simp only [sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
  · intro h0
    have hy_not : WithLp.toLp 2 ![(-1 : ℝ), -1] ∉ nonnegOrthantFin2 := by simp
    have hdu := (dualNormVal_eq_one_and_mem_normalCone_of_mem_subdiff_normInfDist_of_notMem
      hdef hcl hconv ⟨0, by simp⟩ hy_not h0).1
    rw [dualNormVal_zero] at hdu
    norm_num at hdu

end Witness

end VariationalAnalysis
