/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.TikhonovSmooth
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.PolyakLojasiewicz
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Gradient Dominance, Differentiable Strong Convexity, and Quadratic Growth

This module develops the Hilbert-space theory of gradient-dominant (Polyak–Łojasiewicz) and
differentiable strongly convex objectives using Mathlib's gradient operator `∇ f` and the
canonical minimizer set `Optimization.argminSet f`.

For an everywhere Fréchet-differentiable objective `f : E → ℝ` on a complete real inner product
space `E`, we define `Optimization.IsGradientDominant α f` (boundedness below together with the
Polyak–Łojasiewicz inequality relative to `sInf (Set.range f)` and `∇ f`) and
`Optimization.IsStronglyConvexDiff α f` (positive modulus `α > 0`, Fréchet differentiability, and
the global first-order tangent paraboloid bound). We establish:

1. Characterization of `Optimization.argminSet f` via `sInf (Set.range f)` for bounded-below
   objectives.
2. Equivalence of `Optimization.IsStronglyConvexDiff α f` with `StrongConvexOn Set.univ α f` for
   differentiable functions, strong convexity implying gradient dominance, unique minimizer
   existence on nonempty closed convex subsets of any Hilbert space (via minimizing Cauchy
   sequences), and quadratic growth on convex sets and at stationary points.
3. Nonemptiness of `Optimization.argminSet f`, global quadratic growth in `Metric.infDist`, and
   existence of a nearest global minimizer achieving quadratic growth in any `[ProperSpace E]`.
4. Preservation of gradient dominance under composition `g ∘ A` of a differentiable strongly convex
   objective `g` with a bounded linear operator `A : E →L[ℝ] F` whose adjoint is bounded below on
   `(LinearMap.range A.toLinearMap).topologicalClosure`, together with a sharpness example showing
   that the quadratic scaling `α * γ ^ 2` cannot be improved.
5. Non-degenerate witnesses for quadratic forms `(α / 2) * ‖x‖ ^ 2` on arbitrary Hilbert spaces and
   a nonconvex gradient-dominant objective on `ℝ`.

All results are proved under standard Lean axioms.

## Main declarations

* `Optimization.mem_argminSet_iff`, `Optimization.argminSet_eq_setOf_eq_sInf`,
  `Optimization.isMinOn_of_mem_argminSet`, `Optimization.mem_argminSet_iff_isMinOn`:
  characterizations of `Optimization.argminSet f` via `sInf (Set.range f)` and `IsMinOn`.
* `Optimization.IsGradientDominant`, `Optimization.isGradientDominant_def`,
  `Optimization.isGradientDominant_iff`, and projection lemmas
  `Optimization.IsGradientDominant.pos`, `.differentiable`, `.bddBelow`, `.isPolyakLojasiewicz`,
  `.le_apply`, `.two_mul_sub_le_norm_sq`, `.apply_eq_sInf_of_gradient_eq_zero`, `.mono`:
  gradient dominance (Polyak–Łojasiewicz) interface for `∇ f`.
* `Optimization.IsStronglyConvexDiff`, `Optimization.isStronglyConvexDiff_def`,
  `Optimization.isStronglyConvexDiff_iff`, `Optimization.isStronglyConvexDiff_iff_strongConvexOn`,
  and projection lemmas `Optimization.IsStronglyConvexDiff.pos`, `.differentiable`, `.tangent_le`,
  `.strongConvexOn`, `.convexOn`, `.bddBelow`, `.mono`:
  differentiable strong convexity interface and equivalence with `StrongConvexOn`.
* `Optimization.IsStronglyConvexDiff.isGradientDominant`,
  `Optimization.IsStronglyConvexDiff.existsUnique_isMinOn_of_closed_convex`,
  `Optimization.IsStronglyConvexDiff.existsUnique_isMinOn_univ`,
  `Optimization.IsStronglyConvexDiff.quadraticGrowth_on_closed_convex`,
  `Optimization.IsStronglyConvexDiff.quadraticGrowth_of_gradient_eq_zero`:
  gradient dominance, unique constrained/unconstrained minimizers, and quadratic growth for
  differentiable strongly convex functions on arbitrary Hilbert spaces.
* `Optimization.IsGradientDominant.nonempty_argminSet`,
  `Optimization.IsGradientDominant.quadraticGrowth_infDist`,
  `Optimization.IsGradientDominant.exists_argmin_quadraticGrowth`:
  minimizer existence and quadratic growth under gradient dominance.
* `Optimization.isGradientDominant_comp_clm`,
  `Optimization.not_isGradientDominant_comp_half_id`,
  `Optimization.isGradientDominant_comp_half_id_sharp`:
  gradient dominance of strongly convex compositions with bounded linear operators and sharpness
  of the `α * γ ^ 2` modulus.
* `Optimization.isStronglyConvexDiff_half_norm_sq`,
  `Optimization.isGradientDominant_nonconvex_witness`:
  canonical quadratic and nonconvex gradient-dominant witnesses.
-/

public section

open Filter Set Topology
open PaperLib.Optimization.FirstOrder
open scoped Gradient InnerProductSpace

namespace Optimization

/-! ### 1. Minimizer set characterizations -/

section ArgminSetBridge

variable {E : Type*}

/-- For a bounded-below objective `f : E → ℝ`, a point belongs to `argminSet f` if and only if
`f x` equals the global infimum `sInf (Set.range f)`. -/
theorem mem_argminSet_iff {f : E → ℝ} (hbdd : BddBelow (Set.range f)) {x : E} :
    x ∈ argminSet f ↔ f x = sInf (Set.range f) := by
  rw [mem_argminSet, isMinOn_univ_iff]
  constructor
  · intro hmin
    refine le_antisymm ?_ (csInf_le hbdd ⟨x, rfl⟩)
    refine le_csInf ⟨f x, x, rfl⟩ ?_
    rintro _ ⟨y, rfl⟩
    exact hmin y
  · intro heq y
    rw [heq]
    exact csInf_le hbdd ⟨y, rfl⟩

/-- For a bounded-below objective `f : E → ℝ`, `argminSet f` coincides with the infimum level set
`{x : E | f x = sInf (Set.range f)}`. -/
theorem argminSet_eq_setOf_eq_sInf {f : E → ℝ} (hbdd : BddBelow (Set.range f)) :
    argminSet f = {x : E | f x = sInf (Set.range f)} :=
  Set.ext fun _ ↦ mem_argminSet_iff hbdd

/-- Every element of `argminSet f` is a global minimizer of `f`. -/
theorem isMinOn_of_mem_argminSet {f : E → ℝ} {x : E} (hx : x ∈ argminSet f) :
    IsMinOn f Set.univ x :=
  mem_argminSet.mp hx

/-- Membership in `argminSet f` is equivalent to global minimality `IsMinOn f Set.univ x`. -/
theorem mem_argminSet_iff_isMinOn {f : E → ℝ} {x : E} :
    x ∈ argminSet f ↔ IsMinOn f Set.univ x :=
  mem_argminSet

end ArgminSetBridge

/-! ### 2. Gradient dominance (Polyak–Łojasiewicz condition for `∇ f`) -/

section GradientDominant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- An objective `f : E → ℝ` is `α`-gradient dominant (Polyak–Łojasiewicz with modulus `α > 0`)
if `f` is everywhere Fréchet differentiable, bounded below, and satisfies
`2 * α * (f x - sInf (Set.range f)) ≤ ‖∇ f x‖ ^ 2` for all `x : E`. -/
def IsGradientDominant (α : ℝ) (f : E → ℝ) : Prop :=
  Differentiable ℝ f ∧ BddBelow (Set.range f) ∧
    TauCeti.IsPolyakLojasiewicz α (sInf (Set.range f)) f (∇ f)

/-- Definitional formula for `Optimization.IsGradientDominant`. -/
theorem isGradientDominant_def (α : ℝ) (f : E → ℝ) :
    IsGradientDominant α f =
      (Differentiable ℝ f ∧ BddBelow (Set.range f) ∧
        TauCeti.IsPolyakLojasiewicz α (sInf (Set.range f)) f (∇ f)) := by
  rfl

/-- Unfolding equivalence for `Optimization.IsGradientDominant`. -/
@[simp, grind =]
theorem isGradientDominant_iff {α : ℝ} {f : E → ℝ} :
    IsGradientDominant α f ↔
      Differentiable ℝ f ∧ BddBelow (Set.range f) ∧
        TauCeti.IsPolyakLojasiewicz α (sInf (Set.range f)) f (∇ f) := by
  rfl

namespace IsGradientDominant

variable {α : ℝ} {f : E → ℝ}

/-- The gradient-dominance modulus `α` is strictly positive. -/
theorem pos (hf : IsGradientDominant α f) : 0 < α :=
  hf.2.2.pos

/-- A gradient-dominant objective is everywhere Fréchet differentiable. -/
theorem differentiable (hf : IsGradientDominant α f) : Differentiable ℝ f :=
  hf.1

/-- A gradient-dominant objective is bounded below on `E`. -/
theorem bddBelow (hf : IsGradientDominant α f) : BddBelow (Set.range f) :=
  hf.2.1

/-- The underlying `TauCeti.IsPolyakLojasiewicz` condition relative to `sInf (Set.range f)` and
`∇ f`. -/
theorem isPolyakLojasiewicz (hf : IsGradientDominant α f) :
    TauCeti.IsPolyakLojasiewicz α (sInf (Set.range f)) f (∇ f) :=
  hf.2.2

/-- Every objective value `f x` dominates `sInf (Set.range f)`. -/
theorem le_apply (hf : IsGradientDominant α f) (x : E) :
    sInf (Set.range f) ≤ f x :=
  hf.isPolyakLojasiewicz.le_apply x

/-- The Polyak–Łojasiewicz inequality `2 * α * (f x - sInf (Set.range f)) ≤ ‖∇ f x‖ ^ 2`. -/
theorem two_mul_sub_le_norm_sq (hf : IsGradientDominant α f) (x : E) :
    2 * α * (f x - sInf (Set.range f)) ≤ ‖∇ f x‖ ^ 2 :=
  hf.isPolyakLojasiewicz.two_mul_sub_le_norm_sq x

/-- Every stationary point of a gradient-dominant objective attains the global infimum. -/
theorem apply_eq_sInf_of_gradient_eq_zero (hf : IsGradientDominant α f) {x : E}
    (hg : ∇ f x = 0) : f x = sInf (Set.range f) :=
  hf.isPolyakLojasiewicz.apply_eq_of_eq_zero hg

/-- Monotonicity of gradient dominance in the modulus `α`: any `0 < α' ≤ α` also works. -/
theorem mono (hf : IsGradientDominant α f) {α' : ℝ} (hα' : 0 < α') (hle : α' ≤ α) :
    IsGradientDominant α' f :=
  ⟨hf.differentiable, hf.bddBelow, hf.isPolyakLojasiewicz.mono hα' hle⟩

private theorem hasFDerivAt_innerSL (hf : IsGradientDominant α f) (x : E) :
    HasFDerivAt f (innerSL ℝ (∇ f x)) x :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf.differentiable x).hasGradientAt

/-- Every gradient-dominant objective on a Hilbert space attains its global infimum, so
`argminSet f` is nonempty. -/
theorem nonempty_argminSet (hf : IsGradientDominant α f) : (argminSet f).Nonempty := by
  rw [argminSet_eq_setOf_eq_sInf hf.bddBelow]
  exact nonempty_argmin_of_isPolyakLojasiewicz hf.isPolyakLojasiewicz hf.hasFDerivAt_innerSL

/-- **Polyak–Łojasiewicz implies quadratic growth:** for every `x : E`,
`(α / 2) * Metric.infDist x (argminSet f) ^ 2 ≤ f x - sInf (Set.range f)`. -/
theorem quadraticGrowth_infDist (hf : IsGradientDominant α f) (x : E) :
    (α / 2) * Metric.infDist x (argminSet f) ^ 2 ≤ f x - sInf (Set.range f) := by
  rw [argminSet_eq_setOf_eq_sInf hf.bddBelow]
  exact quadratic_growth_of_isPolyakLojasiewicz hf.isPolyakLojasiewicz hf.hasFDerivAt_innerSL x

/-- In a proper Hilbert space, every point `x : E` admits a nearest global minimizer
`xStar ∈ argminSet f` achieving the quadratic growth bound
`(α / 2) * ‖x - xStar‖ ^ 2 ≤ f x - sInf (Set.range f)`. -/
theorem exists_argmin_quadraticGrowth [ProperSpace E] (hf : IsGradientDominant α f) (x : E) :
    ∃ xStar ∈ argminSet f,
      (∀ y ∈ argminSet f, ‖x - xStar‖ ≤ ‖x - y‖) ∧
        (α / 2) * ‖x - xStar‖ ^ 2 ≤ f x - sInf (Set.range f) := by
  have hclosed : IsClosed (argminSet f) := isClosed_argminSet hf.differentiable.continuous
  obtain ⟨xStar, hxStar_cl, hdist⟩ :=
    Metric.exists_mem_closure_infDist_eq_dist hf.nonempty_argminSet x
  have hxStar : xStar ∈ argminSet f := hclosed.closure_eq ▸ hxStar_cl
  refine ⟨xStar, hxStar, fun y hy ↦ ?_, ?_⟩
  · calc
      ‖x - xStar‖ = dist x xStar := (dist_eq_norm x xStar).symm
      _ = Metric.infDist x (argminSet f) := hdist.symm
      _ ≤ dist x y := Metric.infDist_le_dist_of_mem hy
      _ = ‖x - y‖ := dist_eq_norm x y
  · have hnorm : ‖x - xStar‖ = Metric.infDist x (argminSet f) := by
      rw [← dist_eq_norm, hdist]
    rw [hnorm]
    exact hf.quadraticGrowth_infDist x

end IsGradientDominant

end GradientDominant

/-! ### 3. Differentiable strong convexity, unique minimizers, and quadratic growth -/

section StronglyConvexDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- An objective `f : E → ℝ` is differentiable `α`-strongly convex if `0 < α`, `f` is everywhere
Fréchet differentiable, and `f x' + ⟪∇ f x', x - x'⟫_ℝ + (α / 2) * ‖x - x'‖ ^ 2 ≤ f x` for all
`x, x' : E`. -/
def IsStronglyConvexDiff (α : ℝ) (f : E → ℝ) : Prop :=
  0 < α ∧ Differentiable ℝ f ∧
    ∀ x x' : E, f x' + ⟪∇ f x', x - x'⟫_ℝ + (α / 2) * ‖x - x'‖ ^ 2 ≤ f x

/-- Definitional formula for `Optimization.IsStronglyConvexDiff`. -/
theorem isStronglyConvexDiff_def (α : ℝ) (f : E → ℝ) :
    IsStronglyConvexDiff α f =
      (0 < α ∧ Differentiable ℝ f ∧
        ∀ x x' : E, f x' + ⟪∇ f x', x - x'⟫_ℝ + (α / 2) * ‖x - x'‖ ^ 2 ≤ f x) := by
  rfl

/-- Unfolding equivalence for `Optimization.IsStronglyConvexDiff`. -/
@[simp, grind =]
theorem isStronglyConvexDiff_iff {α : ℝ} {f : E → ℝ} :
    IsStronglyConvexDiff α f ↔
      0 < α ∧ Differentiable ℝ f ∧
        ∀ x x' : E, f x' + ⟪∇ f x', x - x'⟫_ℝ + (α / 2) * ‖x - x'‖ ^ 2 ≤ f x := by
  rfl

/-- First-order characterization: `IsStronglyConvexDiff α f` holds if and only if `0 < α`, `f` is
everywhere Fréchet differentiable, and `StrongConvexOn Set.univ α f`. -/
theorem isStronglyConvexDiff_iff_strongConvexOn {α : ℝ} {f : E → ℝ} :
    IsStronglyConvexDiff α f ↔ 0 < α ∧ Differentiable ℝ f ∧ StrongConvexOn Set.univ α f := by
  constructor
  · rintro ⟨hα, hdiff, htan⟩
    refine ⟨hα, hdiff, ?_⟩
    rw [strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ
      (fun x _ ↦ (hdiff x).hasGradientAt)]
    intro x _ y _
    exact htan y x
  · rintro ⟨hα, hdiff, hsc⟩
    refine ⟨hα, hdiff, fun x x' ↦ ?_⟩
    rw [strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ
      (fun z _ ↦ (hdiff z).hasGradientAt)] at hsc
    exact hsc x' (mem_univ _) x (mem_univ _)

omit [CompleteSpace E] in
private theorem sub_div_two_mul_le_of_tangent_le {α : ℝ} (hα : 0 < α) {p d : E} {fx fx' : ℝ}
    (htan : fx' + ⟪p, d⟫_ℝ + (α / 2) * ‖d‖ ^ 2 ≤ fx) :
    fx' - ‖p‖ ^ 2 / (2 * α) ≤ fx := by
  have hcs : -(‖p‖ * ‖d‖) ≤ ⟪p, d⟫_ℝ := by
    have h := real_inner_le_norm (-p) d
    rw [inner_neg_left, norm_neg] at h
    linarith
  have hsq : 0 ≤ (α * ‖d‖ - ‖p‖) ^ 2 := sq_nonneg _
  have h2α : 0 < 2 * α := by positivity
  have hmul : 2 * α * (fx' - fx) ≤ ‖p‖ ^ 2 := by
    nlinarith
  rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
  exact (le_div_iff₀' h2α).2 hmul

namespace IsStronglyConvexDiff

variable {α : ℝ} {f : E → ℝ}

/-- The strong convexity modulus `α` is strictly positive. -/
theorem pos (hf : IsStronglyConvexDiff α f) : 0 < α :=
  hf.1

/-- A differentiable strongly convex function is everywhere Fréchet differentiable. -/
theorem differentiable (hf : IsStronglyConvexDiff α f) : Differentiable ℝ f :=
  hf.2.1

/-- The global tangent paraboloid lower bound
`f x' + ⟪∇ f x', x - x'⟫_ℝ + (α / 2) * ‖x - x'‖ ^ 2 ≤ f x`. -/
theorem tangent_le (hf : IsStronglyConvexDiff α f) (x x' : E) :
    f x' + ⟪∇ f x', x - x'⟫_ℝ + (α / 2) * ‖x - x'‖ ^ 2 ≤ f x :=
  hf.2.2 x x'

/-- Every `IsStronglyConvexDiff α f` objective satisfies `StrongConvexOn Set.univ α f`. -/
theorem strongConvexOn (hf : IsStronglyConvexDiff α f) : StrongConvexOn Set.univ α f :=
  (isStronglyConvexDiff_iff_strongConvexOn.mp hf).2.2

/-- Every `IsStronglyConvexDiff α f` objective is convex on `Set.univ`. -/
theorem convexOn (hf : IsStronglyConvexDiff α f) : ConvexOn ℝ Set.univ f :=
  hf.strongConvexOn.convexOn (fun _ ↦ mul_nonneg (div_nonneg hf.pos.le two_pos.le) (sq_nonneg _))

/-- Every differentiable strongly convex objective is bounded below on `E`. -/
theorem bddBelow (hf : IsStronglyConvexDiff α f) : BddBelow (Set.range f) := by
  refine ⟨f 0 - ‖∇ f 0‖ ^ 2 / (2 * α), ?_⟩
  rintro _ ⟨x, rfl⟩
  exact sub_div_two_mul_le_of_tangent_le hf.pos (hf.tangent_le x 0)

/-- Monotonicity of differentiable strong convexity in the modulus `α`. -/
theorem mono (hf : IsStronglyConvexDiff α f) {α' : ℝ} (hα' : 0 < α') (hle : α' ≤ α) :
    IsStronglyConvexDiff α' f := by
  refine ⟨hα', hf.differentiable, fun x x' ↦ ?_⟩
  have h1 : (α' / 2) * ‖x - x'‖ ^ 2 ≤ (α / 2) * ‖x - x'‖ ^ 2 := by
    have hnorm : 0 ≤ ‖x - x'‖ ^ 2 := sq_nonneg _
    nlinarith
  linarith [hf.tangent_le x x']

/-- **Strong convexity implies gradient dominance:** every differentiable `α`-strongly convex
objective is `α`-gradient dominant. -/
theorem isGradientDominant (hf : IsStronglyConvexDiff α f) : IsGradientDominant α f := by
  refine ⟨hf.differentiable, hf.bddBelow, hf.pos, fun x' ↦ ⟨csInf_le hf.bddBelow ⟨x', rfl⟩, ?_⟩⟩
  have hle : f x' - ‖∇ f x'‖ ^ 2 / (2 * α) ≤ sInf (Set.range f) := by
    refine le_csInf ⟨f x', x', rfl⟩ ?_
    rintro _ ⟨x, rfl⟩
    exact sub_div_two_mul_le_of_tangent_le hf.pos (hf.tangent_le x x')
  have h2α : 0 < 2 * α := mul_pos two_pos hf.pos
  have hsub : f x' - sInf (Set.range f) ≤ ‖∇ f x'‖ ^ 2 / (2 * α) := by linarith
  exact (le_div_iff₀' h2α).mp hsub

private theorem midpoint_sub_le (hf : IsStronglyConvexDiff α f) (x y : E) :
    (α / 8) * ‖x - y‖ ^ 2 ≤
      (f x + f y) / 2 - f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := by
  have hconv := hf.strongConvexOn.2 (mem_univ x) (mem_univ y)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  linarith

/-- On any nonempty closed convex subset `Θ` of a Hilbert space, a differentiable strongly convex
objective attains a unique minimizer on `Θ`. -/
theorem existsUnique_isMinOn_of_closed_convex {Θ : Set E} (hne : Θ.Nonempty)
    (hclosed : IsClosed Θ) (hconv : Convex ℝ Θ) (hf : IsStronglyConvexDiff α f) :
    ∃! xStar, xStar ∈ Θ ∧ IsMinOn f Θ xStar := by
  classical
  have himg_ne : (f '' Θ).Nonempty := hne.image f
  have himg_bdd : BddBelow (f '' Θ) := hf.bddBelow.mono (image_subset_range f Θ)
  set m : ℝ := sInf (f '' Θ)
  have hchoose : ∀ n : ℕ, ∃ x ∈ Θ, f x < m + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : m < m + 1 / ((n : ℝ) + 1) := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨_, ⟨x, hx, rfl⟩, hfx⟩ := exists_lt_of_csInf_lt himg_ne hlt
    exact ⟨x, hx, hfx⟩
  choose u hu_mem hu_lt using hchoose
  have hu_ge : ∀ n : ℕ, m ≤ f (u n) := fun n ↦ csInf_le himg_bdd ⟨u n, hu_mem n, rfl⟩
  have hmid : ∀ x ∈ Θ, ∀ y ∈ Θ, (α / 8) * ‖x - y‖ ^ 2 ≤ (f x - m) / 2 + (f y - m) / 2 := by
    intro x hx y hy
    have hz : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ Θ :=
      hconv hx hy (by norm_num) (by norm_num) (by norm_num)
    have hmz : m ≤ f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := csInf_le himg_bdd ⟨_, hz, rfl⟩
    linarith [hf.midpoint_sub_le x y]
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (8 / (α * ε ^ 2))
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    rw [dist_eq_norm]
    have hα : 0 < α := hf.pos
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hi_le : 1 / ((i : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le hN_pos
      exact_mod_cast Nat.add_le_add_right hi 1
    have hj_le : 1 / ((j : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le hN_pos
      exact_mod_cast Nat.add_le_add_right hj 1
    have hsq_lt : (α / 8) * ‖u i - u j‖ ^ 2 < 1 / ((N : ℝ) + 1) := by
      have h1 := hmid (u i) (hu_mem i) (u j) (hu_mem j)
      have h2 := hu_lt i
      have h3 := hu_lt j
      linarith
    have hbound : 1 / ((N : ℝ) + 1) < (α / 8) * ε ^ 2 := by
      have hαε : 0 < α * ε ^ 2 := by positivity
      have hN' : 8 / (α * ε ^ 2) < (N : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ hαε] at hN'
      rw [div_lt_iff₀ hN_pos]
      linarith
    have hnorm_sq : ‖u i - u j‖ ^ 2 < ε ^ 2 := by nlinarith
    nlinarith [norm_nonneg (u i - u j)]
  obtain ⟨xStar, hxStar_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hxStar_mem : xStar ∈ Θ := hclosed.mem_of_tendsto hxStar_lim (Eventually.of_forall hu_mem)
  have hf_lim : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f xStar)) :=
    (hf.differentiable.continuous.tendsto xStar).comp hxStar_lim
  have hf_lim_m : Tendsto (fun n ↦ f (u n)) atTop (𝓝 m) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := m)).add tendsto_one_div_add_atTop_nhds_zero_nat)
      hu_ge (fun n ↦ (hu_lt n).le)
  have hfxStar : f xStar = m := tendsto_nhds_unique hf_lim hf_lim_m
  have hxStar_min : IsMinOn f Θ xStar := by
    intro y hy
    rw [hfxStar]
    exact csInf_le himg_bdd ⟨y, hy, rfl⟩
  refine ⟨xStar, ⟨hxStar_mem, hxStar_min⟩, ?_⟩
  rintro y ⟨hy_mem, hy_min⟩
  have hfy : f y = m :=
    le_antisymm (hfxStar ▸ hy_min hxStar_mem) (csInf_le himg_bdd ⟨y, hy_mem, rfl⟩)
  have hzero := hmid y hy_mem xStar hxStar_mem
  rw [hfy, hfxStar] at hzero
  have hα : 0 < α := hf.pos
  have hnorm_sq : ‖y - xStar‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm : ‖y - xStar‖ = 0 := by
    have : ‖y - xStar‖ ^ 2 = 0 := le_antisymm hnorm_sq (sq_nonneg _)
    exact sq_eq_zero_iff.mp this
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- Every differentiable strongly convex objective on a Hilbert space has a unique global
minimizer. -/
theorem existsUnique_isMinOn_univ (hf : IsStronglyConvexDiff α f) :
    ∃! xStar : E, IsMinOn f Set.univ xStar := by
  obtain ⟨xStar, ⟨_, hmin⟩, huniq⟩ :=
    hf.existsUnique_isMinOn_of_closed_convex Set.univ_nonempty isClosed_univ convex_univ
  exact ⟨xStar, hmin, fun y hy ↦ huniq y ⟨mem_univ y, hy⟩⟩

/-- Quadratic growth of a differentiable strongly convex objective relative to a minimizer on a
convex set `Θ`. -/
theorem quadraticGrowth_on_closed_convex {Θ : Set E} (hconv : Convex ℝ Θ) {xStar : E}
    (hxStar : xStar ∈ Θ) (hmin : IsMinOn f Θ xStar) (hf : IsStronglyConvexDiff α f)
    {x : E} (hx : x ∈ Θ) :
    (α / 2) * ‖x - xStar‖ ^ 2 ≤ f x - f xStar := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (1 - t) * ((α / 2) * ‖x - xStar‖ ^ 2) ≤ f x - f xStar := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hmem : (1 - t) • xStar + t • x ∈ Θ :=
      hconv hxStar hx (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hsc := hf.strongConvexOn.2 (mem_univ xStar) (mem_univ x)
      (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hmin_y : f xStar ≤ f ((1 - t) • xStar + t • x) := hmin hmem
    simp only [smul_eq_mul, norm_sub_rev xStar x] at hsc
    have hmul : t * ((1 - t) * ((α / 2) * ‖x - xStar‖ ^ 2)) ≤ t * (f x - f xStar) := by linarith
    exact le_of_mul_le_mul_left hmul ht.1
  have hlim : Tendsto (fun t : ℝ ↦ (1 - t) * ((α / 2) * ‖x - xStar‖ ^ 2)) (𝓝[>] 0)
      (𝓝 ((1 - 0) * ((α / 2) * ‖x - xStar‖ ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  simpa using le_of_tendsto hlim hev

/-- Quadratic growth of a differentiable strongly convex objective around any stationary point
`∇ f xStar = 0`. -/
theorem quadraticGrowth_of_gradient_eq_zero {xStar : E} (hgrad : ∇ f xStar = 0)
    (hf : IsStronglyConvexDiff α f) (x : E) :
    (α / 2) * ‖x - xStar‖ ^ 2 ≤ f x - f xStar := by
  have htan := hf.tangent_le x xStar
  rw [hgrad, inner_zero_left] at htan
  linarith

end IsStronglyConvexDiff

end StronglyConvexDiff

/-! ### 4. Composition of a strongly convex objective with a bounded linear operator -/

section Composition

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private theorem hasGradientAt_comp_clm {g : F → ℝ} (hg : Differentiable ℝ g)
    (A : E →L[ℝ] F) (x : E) :
    HasGradientAt (g ∘ A) (A.adjoint (∇ g (A x))) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hgf : HasFDerivAt g (innerSL ℝ (∇ g (A x))) (A x) :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg (A x)).hasGradientAt
  have hcomp : HasFDerivAt (g ∘ A) ((innerSL ℝ (∇ g (A x))).comp A) x :=
    hgf.comp x A.hasFDerivAt
  convert hcomp using 1
  ext v
  simp [innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left]

private theorem gradient_comp_clm {g : F → ℝ} (hg : Differentiable ℝ g)
    (A : E →L[ℝ] F) (x : E) :
    ∇ (g ∘ A) x = A.adjoint (∇ g (A x)) :=
  (hasGradientAt_comp_clm hg A x).gradient

/-- **Composition of a strongly convex objective with a bounded linear map:** if `g : F → ℝ` is
differentiable `α`-strongly convex and `A : E →L[ℝ] F` satisfies the adjoint lower bound
`γ * ‖p‖ ≤ ‖A.adjoint p‖` on `(LinearMap.range A.toLinearMap).topologicalClosure` with `γ > 0`,
then `g ∘ A` is `(α * γ ^ 2)`-gradient dominant. -/
theorem isGradientDominant_comp_clm {A : E →L[ℝ] F} {g : F → ℝ} {α γ : ℝ}
    (hg : IsStronglyConvexDiff α g) (hγ : 0 < γ)
    (hA : ∀ p ∈ (LinearMap.range A.toLinearMap).topologicalClosure, γ * ‖p‖ ≤ ‖A.adjoint p‖) :
    IsGradientDominant (α * γ ^ 2) (g ∘ A) := by
  have hdiff : Differentiable ℝ (g ∘ A) := hg.differentiable.comp A.differentiable
  have hbdd : BddBelow (Set.range (g ∘ A)) := hg.bddBelow.mono (range_comp_subset_range A g)
  set R : Submodule ℝ F := (LinearMap.range A.toLinearMap).topologicalClosure
  have hR_closed : IsClosed (R : Set F) :=
    (LinearMap.range A.toLinearMap).isClosed_topologicalClosure
  have : CompleteSpace R := hR_closed.completeSpace_coe
  refine ⟨hdiff, hbdd, mul_pos hg.pos (sq_pos_of_pos hγ), fun x ↦ ⟨csInf_le hbdd ⟨x, rfl⟩, ?_⟩⟩
  obtain ⟨p, hpR, q, hqR, hdecomp⟩ :=
    Submodule.exists_add_mem_mem_orthogonal (K := R) (∇ g (A x))
  have hq_mem : ∀ v : E, ⟪q, A v⟫_ℝ = 0 := by
    intro v
    have hAv : A v ∈ R :=
      Submodule.le_topologicalClosure (LinearMap.range A.toLinearMap) ⟨v, rfl⟩
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal R q).mp hqR (A v) hAv
  have hAq : A.adjoint q = 0 := by
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left, hq_mem v, inner_zero_left]
  have hgrad_eq : ∇ (g ∘ A) x = A.adjoint p := by
    rw [gradient_comp_clm hg.differentiable A x, hdecomp, map_add, hAq, add_zero]
  have hinf_le : g (A x) - ‖p‖ ^ 2 / (2 * α) ≤ sInf (Set.range (g ∘ A)) := by
    refine le_csInf ⟨g (A x), x, rfl⟩ ?_
    rintro _ ⟨y, rfl⟩
    have htan := hg.tangent_le (A y) (A x)
    have hinner : ⟪∇ g (A x), A y - A x⟫_ℝ = ⟪p, A y - A x⟫_ℝ := by
      rw [hdecomp, inner_add_left, ← map_sub A y x, hq_mem (y - x), add_zero]
    rw [hinner] at htan
    exact sub_div_two_mul_le_of_tangent_le hg.pos htan
  have h2α : 0 < 2 * α := mul_pos two_pos hg.pos
  have hsub : g (A x) - sInf (Set.range (g ∘ A)) ≤ ‖p‖ ^ 2 / (2 * α) := by linarith
  have h2α_mul : 2 * α * (g (A x) - sInf (Set.range (g ∘ A))) ≤ ‖p‖ ^ 2 :=
    (le_div_iff₀' h2α).mp hsub
  have hnorm_p : γ * ‖p‖ ≤ ‖∇ (g ∘ A) x‖ := by
    rw [hgrad_eq]
    exact hA p hpR
  have hsq : γ ^ 2 * ‖p‖ ^ 2 ≤ ‖∇ (g ∘ A) x‖ ^ 2 := by
    have hmul_sq : (γ * ‖p‖) ^ 2 ≤ ‖∇ (g ∘ A) x‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hnorm_p 2
    simpa [mul_pow] using hmul_sq
  have hγ2 : 0 ≤ γ ^ 2 := sq_nonneg γ
  calc
    2 * (α * γ ^ 2) * ((g ∘ A) x - sInf (Set.range (g ∘ A)))
        = γ ^ 2 * (2 * α * (g (A x) - sInf (Set.range (g ∘ A)))) := by
          simp only [Function.comp_apply]
          ring
    _ ≤ γ ^ 2 * ‖p‖ ^ 2 := mul_le_mul_of_nonneg_left h2α_mul hγ2
    _ ≤ ‖∇ (g ∘ A) x‖ ^ 2 := hsq

end Composition

/-! ### 5. Non-degenerate witnesses and sharpness of the composition modulus -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The quadratic form `x ↦ (α / 2) * ‖x‖ ^ 2` is differentiable `α`-strongly convex for every
`α > 0` on any Hilbert space `E`. -/
theorem isStronglyConvexDiff_half_norm_sq {α : ℝ} (hα : 0 < α) :
    IsStronglyConvexDiff α (fun x : E ↦ (α / 2) * ‖x‖ ^ 2) := by
  have hgrad : ∀ x : E, HasGradientAt (fun y : E ↦ (α / 2) * ‖y‖ ^ 2) (α • x) x := by
    intro x
    simpa using TauCeti.hasGradientAt_mul_norm_sq_add (E := E) α 0 x
  refine ⟨hα, fun x ↦ (hgrad x).differentiableAt, fun x x' ↦ ?_⟩
  rw [(hgrad x').gradient, norm_sub_sq_real, inner_smul_left, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm x' x]
  simp only [conj_trivial]
  linarith

/-- Sharpness of the `α * γ ^ 2` scaling in `isGradientDominant_comp_clm`: for
`g x = (1 / 2) * ‖x‖ ^ 2` (`α = 1`) and `A = (1 / 2) • id` (`γ = 1 / 2`) on any nontrivial
Hilbert space, `g ∘ A` fails to be `α'`-gradient dominant for every `α' > 1 / 4`. -/
theorem not_isGradientDominant_comp_half_id [Nontrivial E] {α' : ℝ} (hα' : 1 / 4 < α') :
    ¬ IsGradientDominant α'
        ((fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) ∘ ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E)) := by
  intro hgd
  set A : E →L[ℝ] E := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E
  set g : E → ℝ := fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hcomp_eq : (g ∘ A) = fun x : E ↦ ((1 / 4 : ℝ) / 2) * ‖x‖ ^ 2 := by
    ext x
    simp only [Function.comp_apply, g, A, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  have hinf : sInf (Set.range (g ∘ A)) = 0 := by
    refine le_antisymm ?_ ?_
    · have h0 : (g ∘ A) 0 = 0 := by simp [g, A]
      exact h0 ▸ csInf_le hgd.bddBelow ⟨0, rfl⟩
    · refine le_csInf ⟨(g ∘ A) 0, 0, rfl⟩ ?_
      rintro _ ⟨y, rfl⟩
      rw [hcomp_eq]
      positivity
  have hgrad : ∀ x : E, ∇ (g ∘ A) x = (1 / 4 : ℝ) • x := by
    intro x
    rw [hcomp_eq]
    simpa using (TauCeti.hasGradientAt_mul_norm_sq_add (E := E) (1 / 4) 0 x).gradient
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hpl := hgd.two_mul_sub_le_norm_sq v
  rw [hinf, sub_zero, hgrad v, hcomp_eq, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at hpl
  have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  nlinarith

/-- Concrete sharpness witness for `isGradientDominant_comp_clm`: with `g x = (1 / 2) * ‖x‖ ^ 2`
(`α = 1`) and `A = (1 / 2) • id` (`γ = 1 / 2`) on any nontrivial Hilbert space, `g ∘ A` is
`(1 * (1 / 2) ^ 2)`-gradient dominant and not `(1 * (1 / 2))`-gradient dominant. -/
theorem isGradientDominant_comp_half_id_sharp [Nontrivial E] :
    IsGradientDominant (1 * (1 / 2) ^ 2)
        ((fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) ∘ ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E)) ∧
      ¬ IsGradientDominant (1 * (1 / 2))
        ((fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) ∘ ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E)) := by
  refine ⟨?_, not_isGradientDominant_comp_half_id (by norm_num)⟩
  have hg : IsStronglyConvexDiff 1 (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) :=
    isStronglyConvexDiff_half_norm_sq one_pos
  refine isGradientDominant_comp_clm hg (by norm_num : (0 : ℝ) < 1 / 2) ?_
  intro p _
  have hadj : (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E).adjoint) p = (1 / 2 : ℝ) • p := by
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left, smul_apply,
      ContinuousLinearMap.id_apply, inner_smul_right, inner_smul_left]
    simp
  rw [hadj, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- Nonconvex gradient-dominant witness on `ℝ`: `TauCeti.plNonconvexWitness`
(`t ↦ t ^ 2 + 3 * sin t ^ 2`) is `(1 / 32)`-gradient dominant while failing to be convex on
`Set.univ`. -/
theorem isGradientDominant_nonconvex_witness :
    IsGradientDominant (1 / 32) TauCeti.plNonconvexWitness ∧
      ¬ ConvexOn ℝ Set.univ TauCeti.plNonconvexWitness := by
  refine ⟨?_, TauCeti.not_convexOn_plNonconvexWitness⟩
  have hdiff : Differentiable ℝ TauCeti.plNonconvexWitness := fun t ↦
    (TauCeti.hasDerivAt_plNonconvexWitness t).differentiableAt
  have hbdd : BddBelow (Set.range TauCeti.plNonconvexWitness) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact TauCeti.plNonconvexWitness_nonneg t
  have hinf : sInf (Set.range TauCeti.plNonconvexWitness) = 0 := by
    refine le_antisymm ?_ ?_
    · exact TauCeti.plNonconvexWitness_zero ▸ csInf_le hbdd ⟨0, rfl⟩
    · refine le_csInf ⟨TauCeti.plNonconvexWitness 0, 0, rfl⟩ ?_
      rintro _ ⟨t, rfl⟩
      exact TauCeti.plNonconvexWitness_nonneg t
  have hgrad : ∇ TauCeti.plNonconvexWitness = fun t : ℝ ↦ 2 * t + 3 * Real.sin (2 * t) := by
    ext t
    exact (TauCeti.hasDerivAt_plNonconvexWitness t).hasGradientAt'.gradient
  refine ⟨hdiff, hbdd, ?_⟩
  rw [hinf, hgrad]
  exact TauCeti.isPolyakLojasiewicz_plNonconvexWitness

end Witnesses

end Optimization
