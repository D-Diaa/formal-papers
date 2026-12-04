/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Nonconvex.WeaklyConvex
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Composite Frank–Wolfe Gap and Analytical Short Step

Foundational analytic and variational definitions for composite Frank–Wolfe (conditional
gradient) optimization $\min_{x \in X} f(x) + h(x)$ on subsets $X$ of real inner product
spaces $E$, building on domain-restricted $L$-smoothness
`PaperLib.Optimization.IsLipschitzGradOn`. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Optimization.compositeFrankWolfeGap`: composite Frank–Wolfe duality gap
  $\sup_{v \in X} (\langle g(x), x - v \rangle + h(x) - h(v))$.
* `Optimization.IsCompositeLMO`: predicate for a composite linear minimization oracle minimizing
  $v \mapsto \langle d, v \rangle + h(v)$ over $X$.
* `Optimization.compositeQuadSurrogate`: quadratic upper surrogate along a chord from $x$ toward
  $v$ with smoothness estimate $L_t$.
* `Optimization.compositeShortStep`: analytical short step size minimizing
  `Optimization.compositeQuadSurrogate` over $[0, 1]$.

## Main results

* `Optimization.exists_isCompositeLMO_of_isCompact`,
  `Optimization.exists_mem_eq_compositeFrankWolfeGap_of_isCompact`: compact lower-semicontinuous
  attainment of the composite LMO and duality gap.
* `Optimization.compositeFrankWolfeGap_eq_zero_iff`, `Optimization.sub_le_compositeFrankWolfeGap`,
  `Optimization.compositeFrankWolfeGap_eq_zero_iff_isMinOn`: variational inequality
  characterization, composite duality-gap suboptimality bound, and convex optimality equivalence.
* `Optimization.compositeQuadSurrogate_compositeShortStep_le`,
  `Optimization.compositeQuadSurrogate_compositeShortStep_le_neg_half_mul`,
  `Optimization.compositeQuadSurrogate_compositeShortStep_le_neg_half_mul_norm_sq`: global
  optimality of the analytical short step on $[0, 1]$ and quadratic-norm decrease bounds.
* `Optimization.mul_norm_compositeShortStep_smul_sq_le`,
  `Optimization.mul_norm_compositeShortStep_smul_mul_norm_le`: squared-displacement and
  displacement-weighted step-length bounds.
* `Optimization.composite_fw_one_step_descent`: one-step composite Frank–Wolfe descent inequality
  for inexact gradients $g$ and approximate smoothness estimates $L_t$.
* `Optimization.exists_compositeFrankWolfeGap_pos_and_zero`,
  `Optimization.exists_compositeQuadSurrogate_shortStep_strict_lt`,
  `Optimization.exists_not_mul_norm_compositeShortStep_smul_le`: nontrivial `[Nontrivial E]`
  separation and sharpness witnesses.

## References

* M. Frank and P. Wolfe, *An algorithm for quadratic programming*, Naval Research Logistics
  Quarterly (1956), `doi:10.1002/nav.3800030109`.
* K. Bredies, D. A. Lorenz, and P. Maass, *A generalized conditional gradient method and its
  connection to an iterative shrinkage method*, Computational Optimization and Applications
  (2007), `doi:10.1007/s10589-007-9083-3`.
* Y. E. Nesterov, *Complexity bounds for primal-dual methods minimizing the model of objective
  function*, Mathematical Programming (2017), `doi:10.1007/s10107-017-1188-6`.
* A. Beck, *First-Order Methods in Optimization*, SIAM, 2017, `doi:10.1137/1.9781611974997`.
-/

public section

noncomputable section

open Metric Set
open PaperLib.Optimization (IsLipschitzGradOn isWeaklyConvexOn_of_convexOn hilbertSubdiffOn
  mem_hilbertSubdiffOn_iff_of_convexOn mem_hilbertSubdiffOn_add_iff_of_hasFDerivAt)
open scoped InnerProductSpace

namespace Optimization

/-! ### Composite Frank–Wolfe gap and linear minimization oracle -/

section CompositeGapAndLMO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The *composite Frank–Wolfe duality gap* at `x` over `X` for smooth gradient `g` and
composite term `h`: `sSup ((fun v ↦ ⟪g x, x - v⟫_ℝ + h x - h v) '' X)`. -/
@[expose] def compositeFrankWolfeGap (X : Set E) (g : E → E) (h : E → ℝ) (x : E) : ℝ :=
  sSup ((fun v ↦ ⟪g x, x - v⟫_ℝ + h x - h v) '' X)

/-- Defining formula for `Optimization.compositeFrankWolfeGap`. -/
theorem compositeFrankWolfeGap_def (X : Set E) (g : E → E) (h : E → ℝ) (x : E) :
    compositeFrankWolfeGap X g h x = sSup ((fun v ↦ ⟪g x, x - v⟫_ℝ + h x - h v) '' X) := rfl

/-- On the singleton `{x}`, the composite Frank–Wolfe gap at `x` vanishes. -/
@[simp, grind =]
theorem compositeFrankWolfeGap_singleton (g : E → E) (h : E → ℝ) (x : E) :
    compositeFrankWolfeGap {x} g h x = 0 := by
  simp [compositeFrankWolfeGap_def]

/-- Any point `v ∈ X` lower-bounds `compositeFrankWolfeGap X g h x` once the gap image is
bounded above. -/
theorem le_compositeFrankWolfeGap {X : Set E} {g : E → E} {h : E → ℝ} {x v : E}
    (hbdd : BddAbove ((fun w ↦ ⟪g x, x - w⟫_ℝ + h x - h w) '' X)) (hv : v ∈ X) :
    ⟪g x, x - v⟫_ℝ + h x - h v ≤ compositeFrankWolfeGap X g h x :=
  le_csSup hbdd (mem_image_of_mem _ hv)

/-- Upper-bound characterization of `compositeFrankWolfeGap` on a nonempty set `X` with
bounded-above image. -/
theorem compositeFrankWolfeGap_le_iff {X : Set E} {g : E → E} {h : E → ℝ} {x : E} {c : ℝ}
    (hX : X.Nonempty) (hbdd : BddAbove ((fun v ↦ ⟪g x, x - v⟫_ℝ + h x - h v) '' X)) :
    compositeFrankWolfeGap X g h x ≤ c ↔ ∀ v ∈ X, ⟪g x, x - v⟫_ℝ + h x - h v ≤ c := by
  rw [compositeFrankWolfeGap_def, csSup_le_iff hbdd (hX.image _), forall_mem_image]

/-- At any feasible point `x ∈ X` with bounded-above image, `compositeFrankWolfeGap` is
nonnegative. -/
theorem compositeFrankWolfeGap_nonneg {X : Set E} {g : E → E} {h : E → ℝ} {x : E}
    (hx : x ∈ X) (hbdd : BddAbove ((fun v ↦ ⟪g x, x - v⟫_ℝ + h x - h v) '' X)) :
    0 ≤ compositeFrankWolfeGap X g h x := by
  simpa using le_compositeFrankWolfeGap hbdd hx

/-- On a metric-bounded set `X` where `h` is bounded below, the composite Frank–Wolfe image
is bounded above. -/
theorem bddAbove_compositeFrankWolfe_image_of_isBounded {X : Set E} {h : E → ℝ}
    (hX : Bornology.IsBounded X) (hh : BddBelow (h '' X)) (g : E → E) (x : E) :
    BddAbove ((fun v ↦ ⟪g x, x - v⟫_ℝ + h x - h v) '' X) := by
  obtain ⟨R, hR⟩ := hX.subset_closedBall x
  obtain ⟨m, hm⟩ := hh
  refine ⟨‖g x‖ * max R 0 + h x - m, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hdist : ‖x - v‖ ≤ max R 0 := by
    have hd : dist v x ≤ R := mem_closedBall.1 (hR hv)
    rw [dist_comm, dist_eq_norm] at hd
    exact hd.trans (le_max_left R 0)
  have hcs : ⟪g x, x - v⟫_ℝ ≤ ‖g x‖ * max R 0 :=
    (real_inner_le_norm (g x) (x - v)).trans (mul_le_mul_of_nonneg_left hdist (norm_nonneg _))
  have hmv : m ≤ h v := hm (mem_image_of_mem h hv)
  linarith

/-- On a compact set `X` with `LowerSemicontinuousOn h X`, the composite Frank–Wolfe image is
bounded above. -/
theorem bddAbove_compositeFrankWolfe_image_of_isCompact {X : Set E} {h : E → ℝ}
    (hcomp : IsCompact X) (hh : LowerSemicontinuousOn h X) (g : E → E) (x : E) :
    BddAbove ((fun v ↦ ⟪g x, x - v⟫_ℝ + h x - h v) '' X) :=
  bddAbove_compositeFrankWolfe_image_of_isBounded hcomp.isBounded
    (hh.bddBelow_of_isCompact hcomp) g x

/-- A *composite linear minimization oracle (LMO)* for `(X, h)` maps every direction `d : E` to a
minimizer `lmo d ∈ X` of `v ↦ ⟪d, v⟫_ℝ + h v` over `X`. -/
@[expose] def IsCompositeLMO (X : Set E) (h : E → ℝ) (lmo : E → E) : Prop :=
  (∀ d, lmo d ∈ X) ∧ ∀ d, ∀ v ∈ X, ⟪d, lmo d⟫_ℝ + h (lmo d) ≤ ⟪d, v⟫_ℝ + h v

/-- Defining formula for `Optimization.IsCompositeLMO`. -/
theorem isCompositeLMO_def (X : Set E) (h : E → ℝ) (lmo : E → E) :
    IsCompositeLMO X h lmo =
      ((∀ d, lmo d ∈ X) ∧ ∀ d, ∀ v ∈ X, ⟪d, lmo d⟫_ℝ + h (lmo d) ≤ ⟪d, v⟫_ℝ + h v) := rfl

/-- Characterization of `Optimization.IsCompositeLMO`. -/
@[simp, grind =]
theorem isCompositeLMO_iff {X : Set E} {h : E → ℝ} {lmo : E → E} :
    IsCompositeLMO X h lmo ↔
      (∀ d, lmo d ∈ X) ∧ ∀ d, ∀ v ∈ X, ⟪d, lmo d⟫_ℝ + h (lmo d) ≤ ⟪d, v⟫_ℝ + h v := Iff.rfl

namespace IsCompositeLMO

/-- Feasibility of the composite LMO output `lmo d ∈ X`. -/
theorem mem {X : Set E} {h : E → ℝ} {lmo : E → E} (hlmo : IsCompositeLMO X h lmo) (d : E) :
    lmo d ∈ X := hlmo.1 d

/-- Minimality of the composite LMO output `lmo d` on `X`. -/
theorem le {X : Set E} {h : E → ℝ} {lmo : E → E} (hlmo : IsCompositeLMO X h lmo)
    (d : E) {v : E} (hv : v ∈ X) : ⟪d, lmo d⟫_ℝ + h (lmo d) ≤ ⟪d, v⟫_ℝ + h v := hlmo.2 d v hv

/-- Existence of a composite LMO implies boundedness above of the composite Frank–Wolfe image. -/
theorem bddAbove_compositeFrankWolfe_image {X : Set E} {h : E → ℝ} {lmo : E → E}
    (hlmo : IsCompositeLMO X h lmo) (g : E → E) (x : E) :
    BddAbove ((fun v ↦ ⟪g x, x - v⟫_ℝ + h x - h v) '' X) := by
  refine ⟨⟪g x, x - lmo (g x)⟫_ℝ + h x - h (lmo (g x)), ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hmin := hlmo.le (g x) hv
  dsimp only
  rw [inner_sub_right, inner_sub_right]
  linarith

end IsCompositeLMO

/-- Exact formula expressing `compositeFrankWolfeGap` via any composite LMO `lmo`. -/
theorem compositeFrankWolfeGap_eq_of_isCompositeLMO {X : Set E} {h : E → ℝ} {lmo : E → E}
    (hlmo : IsCompositeLMO X h lmo) (g : E → E) (x : E) :
    compositeFrankWolfeGap X g h x = ⟪g x, x - lmo (g x)⟫_ℝ + h x - h (lmo (g x)) := by
  have hbdd := hlmo.bddAbove_compositeFrankWolfe_image g x
  have hne : X.Nonempty := ⟨lmo (g x), hlmo.mem (g x)⟩
  refine le_antisymm ?_ (le_compositeFrankWolfeGap hbdd (hlmo.mem (g x)))
  refine (compositeFrankWolfeGap_le_iff hne hbdd).2 fun v hv ↦ ?_
  have hmin := hlmo.le (g x) hv
  rw [inner_sub_right, inner_sub_right]
  linarith

/-- On a nonempty compact set `X` with `LowerSemicontinuousOn h X`, there exists a composite
LMO `lmo : E → E`. -/
theorem exists_isCompositeLMO_of_isCompact {X : Set E} {h : E → ℝ}
    (hcomp : IsCompact X) (hne : X.Nonempty) (hh : LowerSemicontinuousOn h X) :
    ∃ lmo : E → E, IsCompositeLMO X h lmo := by
  classical
  have horacle : ∀ d : E, ∃ v ∈ X, ∀ w ∈ X, ⟪d, v⟫_ℝ + h v ≤ ⟪d, w⟫_ℝ + h w := by
    intro d
    have hcont : ContinuousOn (fun v : E ↦ ⟪d, v⟫_ℝ) X :=
      (continuous_const.inner continuous_id).continuousOn
    have hlsc : LowerSemicontinuousOn (fun v : E ↦ ⟪d, v⟫_ℝ + h v) X :=
      hcont.lowerSemicontinuousOn.add hh
    obtain ⟨v, hvX, hv_min⟩ := LowerSemicontinuousOn.exists_isMinOn hne hcomp hlsc
    exact ⟨v, hvX, fun w hw ↦ hv_min hw⟩
  choose lmo hlmo_mem hlmo_min using horacle
  exact ⟨lmo, hlmo_mem, hlmo_min⟩

/-- Attainment of `compositeFrankWolfeGap` on a nonempty compact set `X` when `h` is lower
semicontinuous on `X`. -/
theorem exists_mem_eq_compositeFrankWolfeGap_of_isCompact {X : Set E} {h : E → ℝ}
    (hcomp : IsCompact X) (hne : X.Nonempty) (hh : LowerSemicontinuousOn h X)
    (g : E → E) (x : E) :
    ∃ v ∈ X, ⟪g x, x - v⟫_ℝ + h x - h v = compositeFrankWolfeGap X g h x := by
  obtain ⟨lmo, hlmo⟩ := exists_isCompositeLMO_of_isCompact hcomp hne hh
  exact ⟨lmo (g x), hlmo.mem (g x), (compositeFrankWolfeGap_eq_of_isCompositeLMO hlmo g x).symm⟩

/-- First-order variational inequality equivalence: for `x ∈ X` with bounded-above composite
Frank–Wolfe image, `compositeFrankWolfeGap X g h x = 0` iff `0 ≤ ⟪g x, v - x⟫_ℝ + h v - h x`
for all `v ∈ X`. -/
theorem compositeFrankWolfeGap_eq_zero_iff {X : Set E} {g : E → E} {h : E → ℝ} {x : E}
    (hx : x ∈ X) (hbdd : BddAbove ((fun v ↦ ⟪g x, x - v⟫_ℝ + h x - h v) '' X)) :
    compositeFrankWolfeGap X g h x = 0 ↔ ∀ v ∈ X, 0 ≤ ⟪g x, v - x⟫_ℝ + h v - h x := by
  have hne : X.Nonempty := ⟨x, hx⟩
  constructor
  · intro h0 v hv
    have hle : ⟪g x, x - v⟫_ℝ + h x - h v ≤ 0 :=
      (compositeFrankWolfeGap_le_iff hne hbdd).1 h0.le v hv
    have hneg : ⟪g x, x - v⟫_ℝ = -⟪g x, v - x⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    linarith
  · intro hall
    refine le_antisymm ((compositeFrankWolfeGap_le_iff hne hbdd).2 fun v hv ↦ ?_)
      (compositeFrankWolfeGap_nonneg hx hbdd)
    have hneg : ⟪g x, x - v⟫_ℝ = -⟪g x, v - x⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    linarith [hall v hv]

/-- **Composite duality-gap certificate from a tangent underestimator:** whenever
`f x + ⟪g x, z - x⟫_ℝ ≤ f z`, `f x + h x - (f z + h z) ≤ compositeFrankWolfeGap X g h x`. -/
theorem sub_le_compositeFrankWolfeGap_of_le {X : Set E} {f : E → ℝ} {g : E → E}
    {h : E → ℝ} {x z : E} (hsupp : f x + ⟪g x, z - x⟫_ℝ ≤ f z)
    (hbdd : BddAbove ((fun v ↦ ⟪g x, x - v⟫_ℝ + h x - h v) '' X)) (hz : z ∈ X) :
    f x + h x - (f z + h z) ≤ compositeFrankWolfeGap X g h x := by
  have hgap := le_compositeFrankWolfeGap hbdd hz
  have hneg : ⟪g x, x - z⟫_ℝ = -⟪g x, z - x⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  linarith

/-- **Composite duality-gap certificate for differentiable convex `f`:** for `ConvexOn ℝ X f`
with `HasFDerivAt f (innerSL ℝ (g x)) x`, `f x + h x - (f z + h z) ≤ compositeFrankWolfeGap X g h x`
for all `x, z ∈ X` whenever the gap image is bounded above. -/
theorem sub_le_compositeFrankWolfeGap {X : Set E} {f : E → ℝ} {g : E → E}
    {h : E → ℝ} {x z : E} (hf : ConvexOn ℝ X f) (hd : HasFDerivAt f (innerSL ℝ (g x)) x)
    (hx : x ∈ X) (hbdd : BddAbove ((fun v ↦ ⟪g x, x - v⟫_ℝ + h x - h v) '' X)) (hz : z ∈ X) :
    f x + h x - (f z + h z) ≤ compositeFrankWolfeGap X g h x := by
  have hsupp : f x + ⟪g x, z - x⟫_ℝ ≤ f z := by
    simpa using (isWeaklyConvexOn_of_convexOn hf).add_inner_sub_half_le_of_hasFDerivAt
      hx hz hd
  exact sub_le_compositeFrankWolfeGap_of_le hsupp hbdd hz

/-- Vanishing composite Frank–Wolfe gap implies optimality of `x ∈ X` for `f + h` when `f` is
convex and differentiable at `x`. -/
theorem isMinOn_add_of_compositeFrankWolfeGap_eq_zero {X : Set E} {f : E → ℝ} {g : E → E}
    {h : E → ℝ} {x : E} (hf : ConvexOn ℝ X f) (hd : HasFDerivAt f (innerSL ℝ (g x)) x)
    (hx : x ∈ X) (hbdd : BddAbove ((fun v ↦ ⟪g x, x - v⟫_ℝ + h x - h v) '' X))
    (hgap : compositeFrankWolfeGap X g h x = 0) :
    IsMinOn (fun z ↦ f z + h z) X x := by
  refine isMinOn_iff.2 fun z hz ↦ ?_
  linarith [sub_le_compositeFrankWolfeGap hf hd hx hbdd hz]

/-- **Composite stationarity equivalence:** when `f` and `h` are convex on `X`, `f` has Fréchet
derivative `innerSL ℝ (g x)` at `x ∈ X`, and the gap image is bounded above,
`compositeFrankWolfeGap X g h x = 0` iff `x` minimizes `f + h` over `X`. -/
theorem compositeFrankWolfeGap_eq_zero_iff_isMinOn {X : Set E} {f : E → ℝ} {g : E → E}
    {h : E → ℝ} {x : E} (hf : ConvexOn ℝ X f) (hh : ConvexOn ℝ X h)
    (hd : HasFDerivAt f (innerSL ℝ (g x)) x) (hx : x ∈ X)
    (hbdd : BddAbove ((fun v ↦ ⟪g x, x - v⟫_ℝ + h x - h v) '' X)) :
    compositeFrankWolfeGap X g h x = 0 ↔ IsMinOn (fun z ↦ f z + h z) X x := by
  refine ⟨isMinOn_add_of_compositeFrankWolfeGap_eq_zero hf hd hx hbdd, fun hmin ↦ ?_⟩
  rw [compositeFrankWolfeGap_eq_zero_iff hx hbdd]
  have hsub0 : (0 : E) ∈ hilbertSubdiffOn (fun z ↦ f z + h z) X x :=
    (mem_hilbertSubdiffOn_iff_of_convexOn (hf.add hh)).2
      ⟨hx, fun y hy ↦ by simpa using isMinOn_iff.1 hmin y hy⟩
  have hsubh : -(g x) ∈ hilbertSubdiffOn h X x := by
    simpa using (mem_hilbertSubdiffOn_add_iff_of_hasFDerivAt hd).1 hsub0
  intro v hv
  have hle := ((mem_hilbertSubdiffOn_iff_of_convexOn hh).1 hsubh).2 v hv
  rw [inner_neg_left] at hle
  linarith

end CompositeGapAndLMO

/-! ### Quadratic surrogate and analytical short step -/

section SurrogateAndShortStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Quadratic composite surrogate for step size `η : ℝ` from `x` toward `v` with smoothness
estimate `L_t` and gradient `g`:
`L_t / 2 * ‖v - x‖ ^ 2 * η ^ 2 + η * (⟪v - x, g⟫_ℝ + h v - h x)`. -/
@[expose] def compositeQuadSurrogate (L_t : ℝ) (x v g : E) (h : E → ℝ) (η : ℝ) : ℝ :=
  L_t / 2 * ‖v - x‖ ^ 2 * η ^ 2 + η * (⟪v - x, g⟫_ℝ + h v - h x)

/-- Defining formula for `Optimization.compositeQuadSurrogate`. -/
theorem compositeQuadSurrogate_def (L_t : ℝ) (x v g : E) (h : E → ℝ) (η : ℝ) :
    compositeQuadSurrogate L_t x v g h η =
      L_t / 2 * ‖v - x‖ ^ 2 * η ^ 2 + η * (⟪v - x, g⟫_ℝ + h v - h x) := rfl

/-- Evaluating `compositeQuadSurrogate` at `η = 0` yields `0`. -/
@[simp, grind =]
theorem compositeQuadSurrogate_zero (L_t : ℝ) (x v g : E) (h : E → ℝ) :
    compositeQuadSurrogate L_t x v g h 0 = 0 := by
  simp [compositeQuadSurrogate_def]

/-- Evaluating `compositeQuadSurrogate` at `v = x` yields `0`. -/
@[simp, grind =]
theorem compositeQuadSurrogate_self (L_t : ℝ) (x g : E) (h : E → ℝ) (η : ℝ) :
    compositeQuadSurrogate L_t x x g h η = 0 := by
  simp [compositeQuadSurrogate_def]

/-- **Composite descent bound via the quadratic surrogate:** if
`IsLipschitzGradOn L_t f g X` and `ConvexOn ℝ X h`, then for any `x, v ∈ X` and
`η ∈ [0, 1]`, `f (x + η • (v - x)) + h (x + η • (v - x))` is bounded above by
`f x + h x + compositeQuadSurrogate L_t x v (g x) h η`. -/
theorem add_add_smul_sub_le_add_compositeQuadSurrogate {L_t : ℝ} {f : E → ℝ} {g : E → E}
    {h : E → ℝ} {X : Set E} (hf : IsLipschitzGradOn L_t f g X) (hh : ConvexOn ℝ X h)
    {x v : E} (hx : x ∈ X) (hv : v ∈ X) {η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) :
    f (x + η • (v - x)) + h (x + η • (v - x)) ≤
      f x + h x + compositeQuadSurrogate L_t x v (g x) h η := by
  have hy : x + η • (v - x) ∈ X := hh.1.add_smul_sub_mem hx hv hη
  have hdesc := hf.apply_le_add_inner_add_div_norm_sq hh.1 hx hy
  have hsub : x + η • (v - x) - x = η • (v - x) := by abel
  rw [hsub, real_inner_smul_right, real_inner_comm (v - x) (g x), norm_smul,
    Real.norm_of_nonneg hη.1, mul_pow] at hdesc
  have hconv := hh.2 hx hv (sub_nonneg.2 hη.2) hη.1 (sub_add_cancel 1 η)
  have hpt : (1 - η) • x + η • v = x + η • (v - x) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  rw [hpt, smul_eq_mul, smul_eq_mul] at hconv
  rw [compositeQuadSurrogate_def]
  linarith

/-- Analytical composite short step:
`min ((h x - h v - ⟪g, v - x⟫_ℝ) / (L_t * ‖v - x‖ ^ 2)) 1`. -/
@[expose] def compositeShortStep (L_t : ℝ) (x v g : E) (h : E → ℝ) : ℝ :=
  min ((h x - h v - ⟪g, v - x⟫_ℝ) / (L_t * ‖v - x‖ ^ 2)) 1

/-- Defining formula for `Optimization.compositeShortStep`. -/
theorem compositeShortStep_def (L_t : ℝ) (x v g : E) (h : E → ℝ) :
    compositeShortStep L_t x v g h =
      min ((h x - h v - ⟪g, v - x⟫_ℝ) / (L_t * ‖v - x‖ ^ 2)) 1 := rfl

/-- Evaluating `compositeShortStep` at `v = x` yields `0`. -/
@[simp, grind =]
theorem compositeShortStep_self (L_t : ℝ) (x g : E) (h : E → ℝ) :
    compositeShortStep L_t x x g h = 0 := by
  simp [compositeShortStep_def]

/-- Nonnegativity of `compositeShortStep` when `0 ≤ L_t` and `⟪g, v - x⟫_ℝ + h v - h x ≤ 0`. -/
theorem compositeShortStep_nonneg {L_t : ℝ} (hL : 0 ≤ L_t) {x v g : E} {h : E → ℝ}
    (hdec : ⟪g, v - x⟫_ℝ + h v - h x ≤ 0) :
    0 ≤ compositeShortStep L_t x v g h := by
  rw [compositeShortStep_def]
  exact le_min (div_nonneg (by linarith) (mul_nonneg hL (sq_nonneg _))) zero_le_one

/-- Unconditional upper bound `compositeShortStep L_t x v g h ≤ 1`. -/
theorem compositeShortStep_le_one (L_t : ℝ) (x v g : E) (h : E → ℝ) :
    compositeShortStep L_t x v g h ≤ 1 :=
  min_le_right _ _

/-- Membership `compositeShortStep L_t x v g h ∈ Set.Icc 0 1` when `0 ≤ L_t` and
`⟪g, v - x⟫_ℝ + h v - h x ≤ 0`. -/
theorem compositeShortStep_mem_Icc {L_t : ℝ} (hL : 0 ≤ L_t) {x v g : E} {h : E → ℝ}
    (hdec : ⟪g, v - x⟫_ℝ + h v - h x ≤ 0) :
    compositeShortStep L_t x v g h ∈ Icc (0 : ℝ) 1 :=
  ⟨compositeShortStep_nonneg hL hdec, compositeShortStep_le_one L_t x v g h⟩

private lemma compositeQuadSurrogate_eq_quad (L_t : ℝ) (x v g : E) (h : E → ℝ) (η : ℝ) :
    compositeQuadSurrogate L_t x v g h η =
      L_t * ‖v - x‖ ^ 2 / 2 * η ^ 2 - (h x - h v - ⟪g, v - x⟫_ℝ) * η := by
  rw [compositeQuadSurrogate_def, real_inner_comm (v - x) g]
  ring

private lemma mul_norm_smul_sq_eq {L_t η : ℝ} (hη : 0 ≤ η) (w : E) :
    L_t * ‖η • w‖ ^ 2 = η * (L_t * ‖η • w‖ * ‖w‖) := by
  rw [norm_smul, Real.norm_of_nonneg hη, mul_pow]
  ring

private lemma mul_le_young_sq {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    a * b ≤ c / 2 * a ^ 2 + b ^ 2 / (2 * c) := by
  have hsq : 0 ≤ (c * a - b) ^ 2 / (2 * c) := div_nonneg (sq_nonneg _) (by positivity)
  have hid : c / 2 * a ^ 2 + b ^ 2 / (2 * c) - a * b = (c * a - b) ^ 2 / (2 * c) := by
    field_simp [hc.ne']
    ring
  linarith

/-- **Surrogate optimality of the analytical short step:** for `0 < L_t` and any descent
direction satisfying `⟪g, v - x⟫_ℝ + h v - h x ≤ 0`, `compositeShortStep` minimizes
`compositeQuadSurrogate L_t x v g h` over all `γ ∈ [0, 1]`. -/
theorem compositeQuadSurrogate_compositeShortStep_le {L_t : ℝ} (hL : 0 < L_t)
    {x v g : E} {h : E → ℝ} (hdec : ⟪g, v - x⟫_ℝ + h v - h x ≤ 0)
    {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    compositeQuadSurrogate L_t x v g h (compositeShortStep L_t x v g h) ≤
      compositeQuadSurrogate L_t x v g h γ := by
  by_cases hvx : v = x
  · subst hvx; simp
  rw [compositeQuadSurrogate_eq_quad, compositeQuadSurrogate_eq_quad]
  set a : ℝ := L_t * ‖v - x‖ ^ 2
  have ha_pos : 0 < a := mul_pos hL (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hvx)))
  set delta : ℝ := h x - h v - ⟪g, v - x⟫_ℝ
  set ηStar : ℝ := compositeShortStep L_t x v g h
  rcases le_total (delta / a) 1 with hle1 | hge1
  · have hη_val : ηStar = delta / a := min_eq_left hle1
    have hdelta_eq : delta = a * ηStar := by rw [hη_val, mul_div_cancel₀ _ ha_pos.ne']
    have hsq : 0 ≤ a / 2 * (γ - ηStar) ^ 2 := by positivity
    rw [hdelta_eq]
    linarith [show a / 2 * γ ^ 2 - a * ηStar * γ - (a / 2 * ηStar ^ 2 - a * ηStar * ηStar) =
      a / 2 * (γ - ηStar) ^ 2 by ring]
  · have hη_val : ηStar = 1 := min_eq_right hge1
    have ha_le : a ≤ delta := by rwa [le_div_iff₀ ha_pos, one_mul] at hge1
    have hfac2 : 0 ≤ delta - a / 2 * (1 + γ) := by
      have hhalf : a / 2 * (1 + γ) ≤ a / 2 * 2 :=
        mul_le_mul_of_nonneg_left (by linarith [hγ.2]) (by positivity)
      linarith
    have hprod : 0 ≤ (1 - γ) * (delta - a / 2 * (1 + γ)) :=
      mul_nonneg (sub_nonneg.2 hγ.2) hfac2
    rw [hη_val]
    linarith [show a / 2 * γ ^ 2 - delta * γ - (a / 2 * 1 ^ 2 - delta * 1) =
      (1 - γ) * (delta - a / 2 * (1 + γ)) by ring]

/-- Nonpositivity of `compositeQuadSurrogate` at `compositeShortStep` for `0 < L_t` and
`⟪g, v - x⟫_ℝ + h v - h x ≤ 0`. -/
theorem compositeQuadSurrogate_compositeShortStep_nonpos {L_t : ℝ} (hL : 0 < L_t)
    {x v g : E} {h : E → ℝ} (hdec : ⟪g, v - x⟫_ℝ + h v - h x ≤ 0) :
    compositeQuadSurrogate L_t x v g h (compositeShortStep L_t x v g h) ≤ 0 := by
  simpa using compositeQuadSurrogate_compositeShortStep_le hL hdec (left_mem_Icc.2 zero_le_one)

/-- Half-linear decrease bound for `compositeQuadSurrogate` at `compositeShortStep`:
`compositeQuadSurrogate L_t x v g h ηStar ≤ -(ηStar * (h x - h v - ⟪g, v - x⟫_ℝ) / 2)`. -/
theorem compositeQuadSurrogate_compositeShortStep_le_neg_half_mul {L_t : ℝ} (hL : 0 < L_t)
    {x v g : E} {h : E → ℝ} (hdec : ⟪g, v - x⟫_ℝ + h v - h x ≤ 0) :
    compositeQuadSurrogate L_t x v g h (compositeShortStep L_t x v g h) ≤
      -(compositeShortStep L_t x v g h * (h x - h v - ⟪g, v - x⟫_ℝ) / 2) := by
  by_cases hvx : v = x
  · subst hvx; simp
  rw [compositeQuadSurrogate_eq_quad]
  set a : ℝ := L_t * ‖v - x‖ ^ 2
  have ha_pos : 0 < a := mul_pos hL (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hvx)))
  set delta : ℝ := h x - h v - ⟪g, v - x⟫_ℝ
  rcases le_total (delta / a) 1 with hle1 | hge1
  · have hη_val : compositeShortStep L_t x v g h = delta / a := min_eq_left hle1
    have hdelta_eq : delta = a * compositeShortStep L_t x v g h := by
      rw [hη_val, mul_div_cancel₀ _ ha_pos.ne']
    rw [hdelta_eq]
    linarith
  · have hη_val : compositeShortStep L_t x v g h = 1 := min_eq_right hge1
    have ha_le : a ≤ delta := by rwa [le_div_iff₀ ha_pos, one_mul] at hge1
    rw [hη_val]
    linarith

/-- Displacement-weighted bound on the short-step step length:
`L_t * ‖compositeShortStep L_t x v g h • (v - x)‖ * ‖v - x‖ ≤ h x - h v - ⟪g, v - x⟫_ℝ`
whenever `0 < L_t` and `0 ≤ h x - h v - ⟪g, v - x⟫_ℝ`. -/
theorem mul_norm_compositeShortStep_smul_mul_norm_le {L_t : ℝ} (hL : 0 < L_t)
    {x v g : E} {h : E → ℝ} (hdec : 0 ≤ h x - h v - ⟪g, v - x⟫_ℝ) :
    L_t * ‖compositeShortStep L_t x v g h • (v - x)‖ * ‖v - x‖ ≤
      h x - h v - ⟪g, v - x⟫_ℝ := by
  by_cases hvx : v = x
  · subst hvx; simp
  have ha_pos : 0 < L_t * ‖v - x‖ ^ 2 :=
    mul_pos hL (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hvx)))
  have hη_nn : 0 ≤ compositeShortStep L_t x v g h :=
    compositeShortStep_nonneg hL.le (by linarith)
  have hη_mul : compositeShortStep L_t x v g h * (L_t * ‖v - x‖ ^ 2) ≤
      h x - h v - ⟪g, v - x⟫_ℝ := (le_div_iff₀ ha_pos).1 (min_le_left _ _)
  have hnorm_eq :
      L_t * ‖compositeShortStep L_t x v g h • (v - x)‖ * ‖v - x‖ =
        compositeShortStep L_t x v g h * (L_t * ‖v - x‖ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg hη_nn]
    ring
  rwa [hnorm_eq]

/-- Squared-displacement bound on the short-step step length:
`L_t * ‖compositeShortStep L_t x v g h • (v - x)‖ ^ 2 ≤ h x - h v - ⟪g, v - x⟫_ℝ` whenever
`0 < L_t` and `0 ≤ h x - h v - ⟪g, v - x⟫_ℝ`. -/
theorem mul_norm_compositeShortStep_smul_sq_le {L_t : ℝ} (hL : 0 < L_t)
    {x v g : E} {h : E → ℝ} (hdec : 0 ≤ h x - h v - ⟪g, v - x⟫_ℝ) :
    L_t * ‖compositeShortStep L_t x v g h • (v - x)‖ ^ 2 ≤ h x - h v - ⟪g, v - x⟫_ℝ := by
  have hη_nn : 0 ≤ compositeShortStep L_t x v g h :=
    compositeShortStep_nonneg hL.le (by linarith)
  rw [mul_norm_smul_sq_eq hη_nn]
  exact (mul_le_mul_of_nonneg_left
      (mul_norm_compositeShortStep_smul_mul_norm_le hL hdec) hη_nn).trans
    (mul_le_of_le_one_left hdec (compositeShortStep_le_one L_t x v g h))

/-- Quadratic-step decrease bound for `compositeQuadSurrogate` at `compositeShortStep`:
`compositeQuadSurrogate L_t x v g h ηStar ≤ -(L_t / 2 * ‖ηStar • (v - x)‖ ^ 2)`. -/
theorem compositeQuadSurrogate_compositeShortStep_le_neg_half_mul_norm_sq {L_t : ℝ} (hL : 0 < L_t)
    {x v g : E} {h : E → ℝ} (hdec : ⟪g, v - x⟫_ℝ + h v - h x ≤ 0) :
    compositeQuadSurrogate L_t x v g h (compositeShortStep L_t x v g h) ≤
      -(L_t / 2 * ‖compositeShortStep L_t x v g h • (v - x)‖ ^ 2) := by
  have hdec' : 0 ≤ h x - h v - ⟪g, v - x⟫_ℝ := by linarith
  have hquad := compositeQuadSurrogate_compositeShortStep_le_neg_half_mul hL hdec
  have hnorm := mul_norm_compositeShortStep_smul_mul_norm_le hL hdec'
  have hη_nn : 0 ≤ compositeShortStep L_t x v g h := compositeShortStep_nonneg hL.le hdec
  have hmul : L_t * ‖compositeShortStep L_t x v g h • (v - x)‖ ^ 2 ≤
      compositeShortStep L_t x v g h * (h x - h v - ⟪g, v - x⟫_ℝ) := by
    rw [mul_norm_smul_sq_eq hη_nn]
    exact mul_le_mul_of_nonneg_left hnorm hη_nn
  linarith

/-- **One-step composite Frank–Wolfe descent inequality:** for `0 < L_t`, `γ ∈ [0, 1]`,
`IsLipschitzGradOn L f gradf X`, `ConvexOn ℝ X h`, diameter bound
`∀ u ∈ X, ∀ w ∈ X, ‖u - w‖ ≤ D`, `x ∈ X`, and an LMO subproblem minimizer `v ∈ X` satisfying
`∀ w ∈ X, ⟪g, v⟫_ℝ + h v ≤ ⟪g, w⟫_ℝ + h w`, letting `η := compositeShortStep L_t x v g h` and
`x' := x + η • (v - x)`, the composite Frank–Wolfe gap and objective change satisfy
`γ * compositeFrankWolfeGap X gradf h x + (f x' + h x') - (f x + h x) +`
`(L_t * ‖x' - x‖) ^ 2 / (4 * L_t) ≤ (L_t * ‖x' - x‖) ^ 2 * L / (2 * L_t ^ 2) +`
`2 * ‖g - gradf x‖ ^ 2 / L_t + γ ^ 2 * L_t * D ^ 2`. -/
theorem composite_fw_one_step_descent {L L_t D γ : ℝ} {f : E → ℝ} {gradf : E → E}
    {h : E → ℝ} {X : Set E} {x v g : E}
    (hf : IsLipschitzGradOn L f gradf X) (hh : ConvexOn ℝ X h)
    (hD : ∀ u ∈ X, ∀ w ∈ X, ‖u - w‖ ≤ D)
    (hLt : 0 < L_t) (hγ : γ ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ X) (hv : v ∈ X) (hv_min : ∀ w ∈ X, ⟪g, v⟫_ℝ + h v ≤ ⟪g, w⟫_ℝ + h w)
    (hbdd : BddAbove ((fun u ↦ ⟪gradf x, x - u⟫_ℝ + h x - h u) '' X)) :
    let η := compositeShortStep L_t x v g h
    let x' := x + η • (v - x)
    γ * compositeFrankWolfeGap X gradf h x + (f x' + h x') - (f x + h x) +
      (L_t * ‖x' - x‖) ^ 2 / (4 * L_t) ≤
      (L_t * ‖x' - x‖) ^ 2 * L / (2 * L_t ^ 2) + 2 * ‖g - gradf x‖ ^ 2 / L_t +
        γ ^ 2 * L_t * D ^ 2 := by
  dsimp only
  set η := compositeShortStep L_t x v g h
  set x' := x + η • (v - x)
  -- Step 1: Decompose the `L`-smooth descent bound around the `(L_t, g)` quadratic surrogate.
  have hdec : ⟪g, v - x⟫_ℝ + h v - h x ≤ 0 := by
    have hmin_x := hv_min x hx
    rw [inner_sub_right]
    linarith
  have hη : η ∈ Icc (0 : ℝ) 1 := compositeShortStep_mem_Icc hLt.le hdec
  have hdesc := add_add_smul_sub_le_add_compositeQuadSurrogate hf hh hx hv hη
  have hdesc_split :
      f x' + h x' ≤
        f x + h x + L / 2 * ‖x' - x‖ ^ 2 - L_t / 2 * ‖x' - x‖ ^ 2 + ⟪x' - x, gradf x - g⟫_ℝ +
          compositeQuadSurrogate L_t x v g h η := by
    have hx' : x' - x = η • (v - x) := by dsimp [x']; abel
    have hnorm_x' : ‖x' - x‖ ^ 2 = ‖v - x‖ ^ 2 * η ^ 2 := by
      rw [hx', norm_smul, Real.norm_of_nonneg hη.1, mul_pow]
      ring
    have hsurr_eq :
        compositeQuadSurrogate L x v (gradf x) h η =
          L / 2 * ‖x' - x‖ ^ 2 - L_t / 2 * ‖x' - x‖ ^ 2 + ⟪x' - x, gradf x - g⟫_ℝ +
            compositeQuadSurrogate L_t x v g h η := by
      rw [hnorm_x', hx', real_inner_smul_left, compositeQuadSurrogate_def,
        compositeQuadSurrogate_def, inner_sub_right]
      ring
    linarith
  -- Step 2: Apply Young's inequality to the gradient error and optimize the surrogate to `γ`.
  have hyoung1 :
      ⟪x' - x, gradf x - g⟫_ℝ ≤
        L_t / 4 * ‖x' - x‖ ^ 2 + ‖g - gradf x‖ ^ 2 / L_t := by
    have hcs : ⟪x' - x, gradf x - g⟫_ℝ ≤ ‖x' - x‖ * ‖g - gradf x‖ := by
      simpa [norm_sub_rev (gradf x) g] using real_inner_le_norm (x' - x) (gradf x - g)
    have hy := mul_le_young_sq (by positivity : 0 < L_t / 2) ‖x' - x‖ ‖g - gradf x‖
    linarith [show L_t / 2 / 2 * ‖x' - x‖ ^ 2 + ‖g - gradf x‖ ^ 2 / (2 * (L_t / 2)) =
      L_t / 4 * ‖x' - x‖ ^ 2 + ‖g - gradf x‖ ^ 2 / L_t by field_simp [hLt.ne']; ring]
  have hopt_surr :
      compositeQuadSurrogate L_t x v g h η ≤ compositeQuadSurrogate L_t x v g h γ :=
    compositeQuadSurrogate_compositeShortStep_le hLt hdec hγ
  have hquad_γ : L_t / 2 * ‖v - x‖ ^ 2 * γ ^ 2 ≤ L_t / 2 * D ^ 2 * γ ^ 2 := by
    have hvx_sq : ‖v - x‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hD v hv x hx) 2
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hvx_sq (by positivity)) (sq_nonneg γ)
  have hyoung2 :
      γ * D * ‖g - gradf x‖ ≤
        ‖g - gradf x‖ ^ 2 / (2 * L_t) + γ ^ 2 * L_t * D ^ 2 / 2 := by
    have hy := mul_le_young_sq hLt (γ * D) ‖g - gradf x‖
    linarith [show L_t / 2 * (γ * D) ^ 2 = γ ^ 2 * L_t * D ^ 2 / 2 by ring]
  -- Step 3: Establish the pointwise bound for every comparator `w ∈ X`.
  have hpointwise :
      ∀ w ∈ X,
        γ * (⟪gradf x, x - w⟫_ℝ + h x - h w) + (f x' + h x') - (f x + h x) +
          (L_t * ‖x' - x‖) ^ 2 / (4 * L_t) ≤
          (L_t * ‖x' - x‖) ^ 2 * L / (2 * L_t ^ 2) + 2 * ‖g - gradf x‖ ^ 2 / L_t +
            γ ^ 2 * L_t * D ^ 2 := by
    intro w hw
    have hw_min := hv_min w hw
    have hlin_w : ⟪v - x, g⟫_ℝ + h v - h x ≤ ⟪w - x, g⟫_ℝ + h w - h x := by
      rw [inner_sub_left, inner_sub_left, ← real_inner_comm v g, ← real_inner_comm w g]
      linarith
    have hlin_split :
        ⟪w - x, g⟫_ℝ + h w - h x =
          -(⟪gradf x, x - w⟫_ℝ + h x - h w) + ⟪w - x, g - gradf x⟫_ℝ := by
      have hcomm : ⟪gradf x, x - w⟫_ℝ = -⟪w - x, gradf x⟫_ℝ := by
        rw [real_inner_comm, ← inner_neg_left, neg_sub]
      rw [hcomm, inner_sub_right]
      ring
    have hcs_w : ⟪w - x, g - gradf x⟫_ℝ ≤ D * ‖g - gradf x‖ :=
      (real_inner_le_norm (w - x) (g - gradf x)).trans
        (mul_le_mul_of_nonneg_right (hD w hw x hx) (norm_nonneg _))
    have hsurr_γ :
        compositeQuadSurrogate L_t x v g h γ ≤
          -γ * (⟪gradf x, x - w⟫_ℝ + h x - h w) +
            ‖g - gradf x‖ ^ 2 / (2 * L_t) + γ ^ 2 * L_t * D ^ 2 := by
      rw [compositeQuadSurrogate_def]
      have hmul_γ :
          γ * (⟪v - x, g⟫_ℝ + h v - h x) ≤
            -γ * (⟪gradf x, x - w⟫_ℝ + h x - h w) + γ * D * ‖g - gradf x‖ := by
        calc γ * (⟪v - x, g⟫_ℝ + h v - h x)
            ≤ γ * (-(⟪gradf x, x - w⟫_ℝ + h x - h w) + D * ‖g - gradf x‖) :=
              mul_le_mul_of_nonneg_left (by linarith) hγ.1
          _ = -γ * (⟪gradf x, x - w⟫_ℝ + h x - h w) + γ * D * ‖g - gradf x‖ := by ring
      linarith
    have hnorm_rel1 : L / 2 * ‖x' - x‖ ^ 2 = (L_t * ‖x' - x‖) ^ 2 * L / (2 * L_t ^ 2) := by
      field_simp [hLt.ne']
    have hnorm_rel2 : L_t / 4 * ‖x' - x‖ ^ 2 = (L_t * ‖x' - x‖) ^ 2 / (4 * L_t) := by
      field_simp [hLt.ne']
    have hs_nonneg : 0 ≤ ‖g - gradf x‖ ^ 2 / (2 * L_t) := by positivity
    have hs_tot :
        ‖g - gradf x‖ ^ 2 / L_t + ‖g - gradf x‖ ^ 2 / (2 * L_t) ≤
          2 * ‖g - gradf x‖ ^ 2 / L_t := by
      have hid :
          2 * ‖g - gradf x‖ ^ 2 / L_t -
            (‖g - gradf x‖ ^ 2 / L_t + ‖g - gradf x‖ ^ 2 / (2 * L_t)) =
            ‖g - gradf x‖ ^ 2 / (2 * L_t) := by
        field_simp [hLt.ne']
        ring
      linarith
    linarith
  -- Step 4: Take the supremum over `w ∈ X` to introduce `compositeFrankWolfeGap`.
  rcases eq_or_lt_of_le hγ.1 with hγ0 | hγ_pos
  · subst hγ0
    simpa using hpointwise x hx
  · set R :=
      (L_t * ‖x' - x‖) ^ 2 * L / (2 * L_t ^ 2) + 2 * ‖g - gradf x‖ ^ 2 / L_t +
        γ ^ 2 * L_t * D ^ 2 - ((f x' + h x') - (f x + h x) + (L_t * ‖x' - x‖) ^ 2 / (4 * L_t))
    have hgap_le : compositeFrankWolfeGap X gradf h x ≤ R / γ := by
      refine (compositeFrankWolfeGap_le_iff ⟨x, hx⟩ hbdd).2 fun w hw ↦ ?_
      rw [le_div_iff₀ hγ_pos, mul_comm]
      have hw_ineq := hpointwise w hw
      dsimp [R]
      linarith
    have hmul_gap : γ * compositeFrankWolfeGap X gradf h x ≤ R := by
      have h1 := mul_le_mul_of_nonneg_left hgap_le hγ_pos.le
      rwa [mul_div_cancel₀ _ hγ_pos.ne'] at h1
    dsimp [R] at hmul_gap
    linarith

end SurrogateAndShortStep

/-! ### `[Nontrivial]` positive and sharpness witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

private lemma exists_unit_vector : ∃ e : E, ‖e‖ = 1 ∧ ⟪e, e⟫_ℝ = 1 := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
  have he : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu_pos.ne']
  exact ⟨‖u‖⁻¹ • u, he, by rw [real_inner_self_eq_norm_sq, he]; norm_num⟩

/-- `[Nontrivial E]` witness exhibiting both zero and strictly positive values of
`compositeFrankWolfeGap` for a nontrivial nonsmooth norm regularizer `h x = ‖x‖ / 2` on a
compact convex segment. -/
theorem exists_compositeFrankWolfeGap_pos_and_zero :
    ∃ (X : Set E) (g : E → E) (h : E → ℝ) (x₀ x₁ : E),
      Convex ℝ X ∧ IsCompact X ∧ LowerSemicontinuousOn h X ∧
        x₀ ∈ X ∧ x₁ ∈ X ∧
        compositeFrankWolfeGap X g h x₀ = 0 ∧ 0 < compositeFrankWolfeGap X g h x₁ := by
  obtain ⟨e, he, hee⟩ := exists_unit_vector (E := E)
  let X : Set E := segment ℝ 0 e
  let g : E → E := fun _ ↦ -e
  let h : E → ℝ := fun x ↦ ‖x‖ / 2
  have hX_conv : Convex ℝ X := convex_segment 0 e
  have hX_comp : IsCompact X := by
    have hseg : X = (fun t : ℝ ↦ t • e) '' Icc (0 : ℝ) 1 := by
      ext x
      simp only [X, segment_eq_image, mem_image, mem_Icc, smul_zero, zero_add]
    rw [hseg]
    exact isCompact_Icc.image (continuous_id.smul continuous_const)
  have hh_lsc : LowerSemicontinuousOn h X :=
    (continuous_norm.div_const 2).continuousOn.lowerSemicontinuousOn
  have h0X : (0 : E) ∈ X := left_mem_segment ℝ 0 e
  have heX : e ∈ X := right_mem_segment ℝ 0 e
  have hbdd_e := bddAbove_compositeFrankWolfe_image_of_isCompact hX_comp hh_lsc g e
  have hbdd_0 := bddAbove_compositeFrankWolfe_image_of_isCompact hX_comp hh_lsc g 0
  refine ⟨X, g, h, e, 0, hX_conv, hX_comp, hh_lsc, heX, h0X, ?_, ?_⟩
  · rw [compositeFrankWolfeGap_eq_zero_iff heX hbdd_e]
    rintro v ⟨a, b, ha, hb, hab, rfl⟩
    have hv_eq : a • (0 : E) + b • e = b • e := by simp
    rw [hv_eq]
    have hnorm_b : ‖b • e‖ = b := by rw [norm_smul, Real.norm_of_nonneg hb, he, mul_one]
    have hsub : b • e - e = (b - 1) • e := by rw [sub_smul, one_smul]
    simp only [g, h, hsub, inner_neg_left, real_inner_smul_right, hee, hnorm_b, he]
    linarith
  · have hle := le_compositeFrankWolfeGap hbdd_0 heX (g := g) (h := h) (x := 0)
    simp only [g, h, zero_sub, inner_neg_left, inner_neg_right, neg_neg, hee, norm_zero,
      zero_div, he] at hle
    linarith

/-- `[Nontrivial E]` witness showing strict improvement of the analytical short step
`compositeShortStep` over the full unit step `η = 1` on `compositeQuadSurrogate` for a concrete
`2`-smooth convex function and nonsmooth norm regularizer. -/
theorem exists_compositeQuadSurrogate_shortStep_strict_lt :
    ∃ (X : Set E) (f : E → ℝ) (g : E → E) (h : E → ℝ) (x v : E),
      Convex ℝ X ∧ x ∈ X ∧ v ∈ X ∧
        IsLipschitzGradOn 2 f g X ∧ ConvexOn ℝ X h ∧
        ⟪g x, v - x⟫_ℝ + h v - h x ≤ 0 ∧
        compositeQuadSurrogate 2 x v (g x) h (compositeShortStep 2 x v (g x) h) <
          compositeQuadSurrogate 2 x v (g x) h 1 := by
  obtain ⟨e, he, hee⟩ := exists_unit_vector (E := E)
  let X : Set E := closedBall (0 : E) 1
  let f : E → ℝ := fun y ↦ ‖y‖ ^ 2 - ⟪e, y⟫_ℝ
  let g : E → E := fun y ↦ (2 : ℝ) • y - e
  let h : E → ℝ := fun y ↦ ‖y‖ / 2
  have hderiv : ∀ y : E, HasFDerivAt f (innerSL ℝ (g y)) y := fun y ↦ by
    have hd1 : HasFDerivAt (fun z : E ↦ ‖z‖ ^ 2) (2 • innerSL ℝ y) y :=
      (hasStrictFDerivAt_norm_sq y).hasFDerivAt
    have hd2 : HasFDerivAt (fun z : E ↦ ⟪e, z⟫_ℝ) (innerSL ℝ e) y := (innerSL ℝ e).hasFDerivAt
    refine (hd1.sub hd2).congr_fderiv ?_
    ext w
    simp [g, nsmul_eq_mul]
  have hsm : IsLipschitzGradOn 2 f g X := by
    refine PaperLib.Optimization.isLipschitzGradOn_iff.2
      ⟨by norm_num, fun y _ ↦ hderiv y, fun y _ z _ ↦ ?_⟩
    have hsub : g y - g z = (2 : ℝ) • (y - z) := by
      dsimp only [g]; rw [smul_sub]; abel
    rw [hsub, norm_smul, Real.norm_eq_abs]
    norm_num
  have hh_conv : ConvexOn ℝ X h := by
    simpa only [h, div_eq_mul_inv, smul_eq_mul, mul_comm] using
      (convexOn_norm (convex_closedBall (0 : E) 1)).smul (c := (2 : ℝ)⁻¹) (by norm_num)
  have h0X : (0 : E) ∈ X := mem_closedBall_self zero_le_one
  have heX : e ∈ X := by simp [X, mem_closedBall, dist_zero_right, he]
  have hg0 : g 0 = -e := by simp [g]
  have hdec : ⟪g 0, e - 0⟫_ℝ + h e - h 0 ≤ 0 := by
    simp only [hg0, h, sub_zero, inner_neg_left, hee, he, norm_zero, zero_div]
    norm_num
  have hstep : compositeShortStep 2 0 e (g 0) h = 1 / 4 := by
    rw [compositeShortStep_def]
    simp only [hg0, h, sub_zero, inner_neg_left, hee, he, norm_zero, zero_div, one_pow, mul_one]
    norm_num
  refine ⟨X, f, g, h, 0, e, convex_closedBall 0 1, h0X, heX, hsm, hh_conv, hdec, ?_⟩
  rw [hstep, compositeQuadSurrogate_def, compositeQuadSurrogate_def]
  simp only [hg0, h, sub_zero, inner_neg_right, hee, he, norm_zero, zero_div, one_pow, mul_one]
  norm_num

/-- Sharpness witness on `[Nontrivial E]` demonstrating that the unsquared bound
`L_t * ‖compositeShortStep L_t x v g h • (v - x)‖ ≤ h x - h v - ⟪g, v - x⟫_ℝ` fails in general
when `‖v - x‖ < 1`. -/
theorem exists_not_mul_norm_compositeShortStep_smul_le :
    ∃ (L_t : ℝ) (x v g : E) (h : E → ℝ),
      0 < L_t ∧ 0 ≤ h x - h v - ⟪g, v - x⟫_ℝ ∧
        h x - h v - ⟪g, v - x⟫_ℝ < L_t * ‖compositeShortStep L_t x v g h • (v - x)‖ := by
  obtain ⟨e, he, hee⟩ := exists_unit_vector (E := E)
  refine ⟨100, 0, (1 / 10 : ℝ) • e, (-10 : ℝ) • e, fun _ ↦ 0, by norm_num, ?_, ?_⟩
  · simp only [sub_zero, real_inner_smul_left, real_inner_smul_right, hee]
    norm_num
  · have hstep :
        compositeShortStep 100 0 ((1 / 10 : ℝ) • e) ((-10 : ℝ) • e) (fun _ ↦ 0) = 1 := by
      rw [compositeShortStep_def]
      simp only [sub_zero, real_inner_smul_left, real_inner_smul_right, hee, norm_smul,
        Real.norm_eq_abs, he, mul_one]
      norm_num
    rw [hstep, one_smul]
    simp only [sub_zero, real_inner_smul_left, real_inner_smul_right, hee, norm_smul,
      Real.norm_eq_abs, he, mul_one]
    norm_num

end Witnesses

end Optimization
