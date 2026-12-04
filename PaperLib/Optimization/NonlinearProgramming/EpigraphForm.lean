/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact

/-!
# Epigraph Form and Two-Stage Minimax Reformulations in Nonlinear Programming

Under standard Lean axioms, this module develops the classical epigraph problem reformulation and
two-stage minimax constraint reduction in nonlinear programming: constrained and combined-maximum
epigraph feasible sets, preservation of convexity and closedness, `(x₀, z₀)` pair and fixed-point
constrained optimality equivalences, two-stage `IsLeast` and `sInf` projection identities under
inner attainment or compactness, and a continuous non-attainment minimax gap counterexample.

## Main definitions

* `Optimization.constrainedEpigraphSet`: constrained epigraph feasible set
  `{(x, z) ∈ S × ℝ | h x ≤ 0 ∧ J x ≤ z}`.
* `Optimization.maxEpigraphSet`: combined-maximum epigraph feasible set
  `{(x, z) ∈ S × ℝ | max (h x) (J x - z) ≤ 0}`.

## Main results

* `Optimization.maxEpigraphSet_eq_constrainedEpigraphSet`,
  `Optimization.convex_constrainedEpigraphSet`, `Optimization.convex_maxEpigraphSet`,
  `Optimization.isClosed_constrainedEpigraphSet`, `Optimization.isClosed_maxEpigraphSet`:
  equivalence of the two epigraph sets and preservation of convexity and closedness.
* `Optimization.isMinOn_epigraph_pair_iff`, `Optimization.isMinOn_epigraph_pair_setOf_iff`,
  `Optimization.isMinOn_maxEpigraph_pair_iff`, `Optimization.isMinOn_constrained_iff_epigraph`,
  `Optimization.isMinOn_constrained_iff_epigraph_of_feasible`,
  `Optimization.isMinOn_constrained_iff_max_epigraph`: full `(x₀, z₀)` pair and fixed-point
  equivalences between constrained minimization and epigraph minimization.
* `Optimization.isMinOn_combinedMax_iff_twoStage`,
  `Optimization.twoStage_feasible_eq_sInf_of_attained`,
  `Optimization.twoStage_feasible_eq_sInf_of_isCompact`: joint epigraph to two-stage `IsLeast`
  equivalence and `sInf` projection identities under inner attainment or compactness.
* `Optimization.exists_continuous_minimax_epigraph_gap`: continuous non-attainment minimax gap
  counterexample showing sharpness of the inner-attainment hypothesis.

## References

* S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press (2004), §4.1.3,
  p. 134, ISBN 978-0-521-83378-3, doi:10.1017/cbo9780511804441.
* R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series **28**, Princeton University
  Press (1970), ISBN 0-691-08069-0, doi:10.1515/9781400873173.
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften **317**, Springer (1998), ISBN 3-540-62772-3, doi:10.1007/978-3-642-02431-3.

## Tags

nonlinear programming, epigraph form, constrained optimization, convex optimization, minimax,
two-stage optimization
-/

public section

namespace Optimization

open Function Set

section EpigraphSets

/-- Constrained epigraph feasible set `{(x, z) ∈ S × ℝ | h x ≤ 0 ∧ J x ≤ z}` for minimizing an
objective `J : α → ℝ` subject to `h x ≤ 0` over `S ⊆ α` (Boyd & Vandenberghe 2004, §4.1.3). -/
def constrainedEpigraphSet {α : Type*} (J h : α → ℝ) (S : Set α) : Set (α × ℝ) :=
  {p | p.1 ∈ S ∧ h p.1 ≤ 0 ∧ J p.1 ≤ p.2}

/-- Definitional identity for `Optimization.constrainedEpigraphSet`. -/
theorem constrainedEpigraphSet_def {α : Type*} (J h : α → ℝ) (S : Set α) :
    constrainedEpigraphSet J h S = {p | p.1 ∈ S ∧ h p.1 ≤ 0 ∧ J p.1 ≤ p.2} := by rfl

@[simp, grind =]
theorem mem_constrainedEpigraphSet_iff {α : Type*} {J h : α → ℝ} {S : Set α} {p : α × ℝ} :
    p ∈ constrainedEpigraphSet J h S ↔ p.1 ∈ S ∧ h p.1 ≤ 0 ∧ J p.1 ≤ p.2 := by rfl

/-- Combined-maximum epigraph feasible set `{(x, z) ∈ S × ℝ | max (h x) (J x - z) ≤ 0}` encoding
both feasibility `h x ≤ 0` and the epigraph inequality `J x ≤ z` as a single scalar condition. -/
def maxEpigraphSet {α : Type*} (J h : α → ℝ) (S : Set α) : Set (α × ℝ) :=
  {p | p.1 ∈ S ∧ max (h p.1) (J p.1 - p.2) ≤ 0}

/-- Definitional identity for `Optimization.maxEpigraphSet`. -/
theorem maxEpigraphSet_def {α : Type*} (J h : α → ℝ) (S : Set α) :
    maxEpigraphSet J h S = {p | p.1 ∈ S ∧ max (h p.1) (J p.1 - p.2) ≤ 0} := by rfl

@[simp, grind =]
theorem mem_maxEpigraphSet_iff {α : Type*} {J h : α → ℝ} {S : Set α} {p : α × ℝ} :
    p ∈ maxEpigraphSet J h S ↔ p.1 ∈ S ∧ max (h p.1) (J p.1 - p.2) ≤ 0 := by rfl

private lemma max_sub_le_zero_iff (a b c : ℝ) : max a (b - c) ≤ 0 ↔ a ≤ 0 ∧ b ≤ c := by
  rw [max_le_iff, sub_nonpos]

/-- Set equality identifying `maxEpigraphSet J h S` with `constrainedEpigraphSet J h S`. -/
theorem maxEpigraphSet_eq_constrainedEpigraphSet {α : Type*} (J h : α → ℝ) (S : Set α) :
    maxEpigraphSet J h S = constrainedEpigraphSet J h S := by
  ext p; simp only [mem_maxEpigraphSet_iff, mem_constrainedEpigraphSet_iff, max_sub_le_zero_iff]

/-- If `J` and `h` are convex on `S`, then `constrainedEpigraphSet J h S` is convex in `E × ℝ`. -/
theorem convex_constrainedEpigraphSet {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {J h : E → ℝ} {S : Set E} (hJ : ConvexOn ℝ S J) (hh : ConvexOn ℝ S h) :
    Convex ℝ (constrainedEpigraphSet J h S) := by
  have heq : constrainedEpigraphSet J h S =
      ({x ∈ S | h x ≤ 0} ×ˢ (univ : Set ℝ)) ∩ {p : E × ℝ | p.1 ∈ S ∧ J p.1 ≤ p.2} := by
    ext p
    simp only [mem_constrainedEpigraphSet_iff, mem_inter_iff, mem_prod, mem_ofPred_eq, mem_univ,
      and_true]
    exact ⟨fun ⟨hS, hh', hJ'⟩ ↦ ⟨⟨hS, hh'⟩, hS, hJ'⟩, fun ⟨⟨hS, hh'⟩, _, hJ'⟩ ↦ ⟨hS, hh', hJ'⟩⟩
  exact heq ▸ ((hh.convex_le 0).prod convex_univ).inter hJ.convex_epigraph

/-- If `J` and `h` are convex on `S`, then `maxEpigraphSet J h S` is convex in `E × ℝ`. -/
theorem convex_maxEpigraphSet {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {J h : E → ℝ} {S : Set E} (hJ : ConvexOn ℝ S J) (hh : ConvexOn ℝ S h) :
    Convex ℝ (maxEpigraphSet J h S) :=
  maxEpigraphSet_eq_constrainedEpigraphSet J h S ▸ convex_constrainedEpigraphSet hJ hh

/-- If `S` is closed and `J`, `h` are lower semicontinuous on `S`, then
`constrainedEpigraphSet J h S` is closed in `α × ℝ`. -/
theorem isClosed_constrainedEpigraphSet {α : Type*} [TopologicalSpace α] {J h : α → ℝ}
    {S : Set α} (hS : IsClosed S) (hJ : LowerSemicontinuousOn J S)
    (hh : LowerSemicontinuousOn h S) : IsClosed (constrainedEpigraphSet J h S) := by
  have hepiJ := (lowerSemicontinuousOn_iff_isClosed_epigraph hS).mp hJ
  have hsubH : IsClosed {p : α × ℝ | p.1 ∈ S ∧ h p.1 ≤ 0} :=
    ((lowerSemicontinuousOn_iff_isClosed_epigraph hS).mp hh).preimage
      (continuous_fst.prodMk continuous_const)
  have heq : constrainedEpigraphSet J h S =
      {p : α × ℝ | p.1 ∈ S ∧ h p.1 ≤ 0} ∩ {p : α × ℝ | p.1 ∈ S ∧ J p.1 ≤ p.2} := by
    ext p
    simp only [mem_constrainedEpigraphSet_iff, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨hS, hh', hJ'⟩ ↦ ⟨⟨hS, hh'⟩, hS, hJ'⟩, fun ⟨⟨hS, hh'⟩, _, hJ'⟩ ↦ ⟨hS, hh', hJ'⟩⟩
  exact heq ▸ hsubH.inter hepiJ

/-- If `S` is closed and `J`, `h` are lower semicontinuous on `S`, then `maxEpigraphSet J h S` is
closed in `α × ℝ`. -/
theorem isClosed_maxEpigraphSet {α : Type*} [TopologicalSpace α] {J h : α → ℝ} {S : Set α}
    (hS : IsClosed S) (hJ : LowerSemicontinuousOn J S) (hh : LowerSemicontinuousOn h S) :
    IsClosed (maxEpigraphSet J h S) :=
  maxEpigraphSet_eq_constrainedEpigraphSet J h S ▸ isClosed_constrainedEpigraphSet hS hJ hh

end EpigraphSets

section StaticEpigraph

/-- **Full `(x₀, z₀)` epigraph pair characterization.** For `x₀ ∈ S` and `z₀ : ℝ`, `(x₀, z₀)`
belongs to `constrainedEpigraphSet J h S` and minimizes `Prod.snd` on it if and only if
`z₀ = J x₀`, `h x₀ ≤ 0`, and `x₀` minimizes `J` on `{x ∈ S | h x ≤ 0}`. -/
theorem isMinOn_epigraph_pair_iff {α : Type*} (J h : α → ℝ) (S : Set α) {x₀ : α} (hx₀ : x₀ ∈ S)
    (z₀ : ℝ) :
    ((x₀, z₀) ∈ constrainedEpigraphSet J h S ∧
      IsMinOn Prod.snd (constrainedEpigraphSet J h S) (x₀, z₀)) ↔
    (z₀ = J x₀ ∧ h x₀ ≤ 0 ∧ IsMinOn J {x ∈ S | h x ≤ 0} x₀) := by
  refine ⟨fun ⟨hmem, hmin⟩ ↦ ?_, fun ⟨hz₀, hh₀, hmin⟩ ↦ ?_⟩
  · have hh₀ : h x₀ ≤ 0 := hmem.2.1
    have hmem₀ : (x₀, J x₀) ∈ constrainedEpigraphSet J h S := ⟨hx₀, hh₀, le_rfl⟩
    have hz₀ : z₀ = J x₀ := le_antisymm (hmin hmem₀) hmem.2.2
    exact ⟨hz₀, hh₀, fun x hx ↦ hz₀ ▸ hmin (a := (x, J x)) ⟨hx.1, hx.2, le_rfl⟩⟩
  · subst hz₀
    exact ⟨⟨hx₀, hh₀, le_rfl⟩, fun p hp ↦ (hmin ⟨hp.1, hp.2.1⟩).trans hp.2.2⟩

/-- Set-comprehension form of `Optimization.isMinOn_epigraph_pair_iff` on
`{p : α × ℝ | p.1 ∈ S ∧ h p.1 ≤ 0 ∧ J p.1 ≤ p.2}`. -/
theorem isMinOn_epigraph_pair_setOf_iff {α : Type*} (J h : α → ℝ) (S : Set α) {x₀ : α}
    (hx₀ : x₀ ∈ S) (z₀ : ℝ) :
    ((x₀, z₀) ∈ {p : α × ℝ | p.1 ∈ S ∧ h p.1 ≤ 0 ∧ J p.1 ≤ p.2} ∧
      IsMinOn Prod.snd {p : α × ℝ | p.1 ∈ S ∧ h p.1 ≤ 0 ∧ J p.1 ≤ p.2} (x₀, z₀)) ↔
    (z₀ = J x₀ ∧ h x₀ ≤ 0 ∧ IsMinOn J {x ∈ S | h x ≤ 0} x₀) := by
  rw [← constrainedEpigraphSet_def]
  exact isMinOn_epigraph_pair_iff J h S hx₀ z₀

/-- Full `(x₀, z₀)` pair characterization on `maxEpigraphSet J h S`. -/
theorem isMinOn_maxEpigraph_pair_iff {α : Type*} (J h : α → ℝ) (S : Set α) {x₀ : α}
    (hx₀ : x₀ ∈ S) (z₀ : ℝ) :
    ((x₀, z₀) ∈ maxEpigraphSet J h S ∧ IsMinOn Prod.snd (maxEpigraphSet J h S) (x₀, z₀)) ↔
    (z₀ = J x₀ ∧ h x₀ ≤ 0 ∧ IsMinOn J {x ∈ S | h x ≤ 0} x₀) := by
  rw [maxEpigraphSet_eq_constrainedEpigraphSet]
  exact isMinOn_epigraph_pair_iff J h S hx₀ z₀

/-- **Static constrained optimization epigraph reduction.** For `x₀ ∈ S`, feasibility `h x₀ ≤ 0`
and `IsMinOn J {x ∈ S | h x ≤ 0} x₀` hold iff `(x₀, J x₀)` belongs to and minimizes `Prod.snd` on
`constrainedEpigraphSet J h S`. -/
theorem isMinOn_constrained_iff_epigraph {α : Type*} (J h : α → ℝ) (S : Set α) {x₀ : α}
    (hx₀ : x₀ ∈ S) :
    (h x₀ ≤ 0 ∧ IsMinOn J {x ∈ S | h x ≤ 0} x₀) ↔
      ((x₀, J x₀) ∈ constrainedEpigraphSet J h S ∧
        IsMinOn Prod.snd (constrainedEpigraphSet J h S) (x₀, J x₀)) := by
  rw [isMinOn_epigraph_pair_iff J h S hx₀ (J x₀)]
  simp only [true_and]

/-- Fixed-feasible-point `IsMinOn` equivalence between constrained minimization of `J` on
`{x ∈ S | h x ≤ 0}` at `x₀` and epigraph minimization on `constrainedEpigraphSet J h S`. -/
theorem isMinOn_constrained_iff_epigraph_of_feasible {α : Type*} (J h : α → ℝ) (S : Set α)
    {x₀ : α} (hx₀ : x₀ ∈ S) (hh₀ : h x₀ ≤ 0) :
    IsMinOn J {x ∈ S | h x ≤ 0} x₀ ↔
      IsMinOn Prod.snd (constrainedEpigraphSet J h S) (x₀, J x₀) := by
  have hiff := isMinOn_constrained_iff_epigraph J h S hx₀
  exact ⟨fun hmin ↦ (hiff.mp ⟨hh₀, hmin⟩).2,
    fun hmin ↦ (hiff.mpr ⟨⟨hx₀, hh₀, le_rfl⟩, hmin⟩).2⟩

/-- **Combined-maximum epigraph reduction.** Constrained minimization of `J` on `{x ∈ S | h x ≤ 0}`
at `x₀ ∈ S` is equivalent to `(x₀, J x₀)` belonging to and minimizing `Prod.snd` on
`maxEpigraphSet J h S`. -/
theorem isMinOn_constrained_iff_max_epigraph {α : Type*} (J h : α → ℝ) (S : Set α) {x₀ : α}
    (hx₀ : x₀ ∈ S) :
    (h x₀ ≤ 0 ∧ IsMinOn J {x ∈ S | h x ≤ 0} x₀) ↔
      ((x₀, J x₀) ∈ maxEpigraphSet J h S ∧ IsMinOn Prod.snd (maxEpigraphSet J h S) (x₀, J x₀)) := by
  rw [maxEpigraphSet_eq_constrainedEpigraphSet]
  exact isMinOn_constrained_iff_epigraph J h S hx₀

/-- **Joint epigraph to two-stage minimization equivalence.** For `g : α → ℝ → ℝ`, `(x₀, z₀)` is
feasible in `{p : α × ℝ | p.1 ∈ S ∧ g p.1 p.2 ≤ 0}` and minimizes `Prod.snd` on it if and only if
`x₀ ∈ S`, `g x₀ z₀ ≤ 0`, and `z₀` is the least element of `{z : ℝ | ∃ x ∈ S, g x z ≤ 0}`. -/
theorem isMinOn_combinedMax_iff_twoStage {α : Type*} (g : α → ℝ → ℝ) (S : Set α) (x₀ : α)
    (z₀ : ℝ) :
    (x₀ ∈ S ∧ g x₀ z₀ ≤ 0 ∧ IsMinOn Prod.snd {p : α × ℝ | p.1 ∈ S ∧ g p.1 p.2 ≤ 0} (x₀, z₀)) ↔
    (x₀ ∈ S ∧ g x₀ z₀ ≤ 0 ∧ IsLeast {z : ℝ | ∃ x ∈ S, g x z ≤ 0} z₀) :=
  ⟨fun ⟨hx₀, hg₀, hmin⟩ ↦ ⟨hx₀, hg₀, ⟨x₀, hx₀, hg₀⟩, fun z ⟨x, hx, hgx⟩ ↦
      hmin (a := (x, z)) ⟨hx, hgx⟩⟩,
    fun ⟨hx₀, hg₀, hleast⟩ ↦ ⟨hx₀, hg₀, fun p ⟨hp1, hp2⟩ ↦ hleast.2 ⟨p.1, hp1, hp2⟩⟩⟩

/-- **Inner-attainment projection identity.** If for every `z : ℝ`, `y ↦ g y z` attains its
minimum on `S`, then `{z : ℝ | ∃ x ∈ S, g x z ≤ 0} = {z : ℝ | sInf ((fun x ↦ g x z) '' S) ≤ 0}`. -/
theorem twoStage_feasible_eq_sInf_of_attained {α : Type*} (g : α → ℝ → ℝ) (S : Set α)
    (hatt : ∀ z : ℝ, ∃ x ∈ S, IsMinOn (fun y ↦ g y z) S x) :
    {z : ℝ | ∃ x ∈ S, g x z ≤ 0} = {z : ℝ | sInf ((fun x ↦ g x z) '' S) ≤ 0} := by
  ext z
  obtain ⟨xz, hxz, hmin⟩ := hatt z
  have hinf : sInf ((fun x ↦ g x z) '' S) = g xz z :=
    (hmin.isGLB hxz).csInf_eq ⟨g xz z, mem_image_of_mem _ hxz⟩
  rw [mem_ofPred_eq, mem_ofPred_eq, hinf]
  exact ⟨fun ⟨x, hx, hgx⟩ ↦ (hmin hx).trans hgx, fun hle ↦ ⟨xz, hxz, hle⟩⟩

/-- **Compact-continuous inner-attainment projection identity.** If `S` is compact and nonempty
and `x ↦ g x z` is continuous on `S` for each `z : ℝ`, then
`{z : ℝ | ∃ x ∈ S, g x z ≤ 0} = {z : ℝ | sInf ((fun x ↦ g x z) '' S) ≤ 0}`. -/
theorem twoStage_feasible_eq_sInf_of_isCompact {α : Type*} [TopologicalSpace α]
    (g : α → ℝ → ℝ) {S : Set α} (hS_comp : IsCompact S) (hS_ne : S.Nonempty)
    (hg_cont : ∀ z : ℝ, ContinuousOn (fun x ↦ g x z) S) :
    {z : ℝ | ∃ x ∈ S, g x z ≤ 0} = {z : ℝ | sInf ((fun x ↦ g x z) '' S) ≤ 0} :=
  twoStage_feasible_eq_sInf_of_attained g S fun z ↦ hS_comp.exists_isMinOn hS_ne (hg_cont z)

end StaticEpigraph

section Counterexamples

/-- **Minimax-epigraph gap without inner attainment.** For the jointly continuous function
`g x z := min (Real.exp x + |z|) (x ^ 2 + 1 - z)` on `ℝ × ℝ`, the joint epigraph problem has
unique minimizer `(0, 1)` and optimal value `1`, whereas projecting via `sInf` yields least
element `0 < 1`. -/
theorem exists_continuous_minimax_epigraph_gap :
    let g : ℝ → ℝ → ℝ := fun x z ↦ min (Real.exp x + |z|) (x ^ 2 + 1 - z)
    Continuous (uncurry g) ∧
      IsLeast {z : ℝ | ∃ x : ℝ, g x z ≤ 0} 1 ∧
      (∀ p : ℝ × ℝ,
        (p ∈ {q : ℝ × ℝ | g q.1 q.2 ≤ 0} ∧
          IsMinOn Prod.snd {q : ℝ × ℝ | g q.1 q.2 ≤ 0} p) ↔ p = (0, 1)) ∧
      IsLeast {z : ℝ | sInf (range fun x : ℝ ↦ g x z) ≤ 0} 0 := by
  intro g
  -- Step 1: Verify joint continuity and simplify `g x z ≤ 0` to `x ^ 2 + 1 ≤ z`.
  have hcont : Continuous (uncurry g) := by unfold uncurry g; fun_prop
  have hle_iff : ∀ x z : ℝ, g x z ≤ 0 ↔ x ^ 2 + 1 ≤ z := fun x z ↦ by
    have hexp_pos : 0 < Real.exp x + |z| := add_pos_of_pos_of_nonneg (Real.exp_pos x) (abs_nonneg z)
    simp only [g, min_le_iff, hexp_pos.not_ge, false_or, sub_nonpos]
  have hg01 : g 0 1 ≤ 0 := (hle_iff 0 1).mpr (by norm_num)
  -- Step 2: Show the joint epigraph problem has least value `1` and unique minimizer `(0, 1)`.
  have hleast1 : IsLeast {z : ℝ | ∃ x : ℝ, g x z ≤ 0} 1 :=
    ⟨⟨0, hg01⟩, fun z ⟨x, hgx⟩ ↦ by linarith [(hle_iff x z).mp hgx, sq_nonneg x]⟩
  have huniq : ∀ p : ℝ × ℝ,
      (p ∈ {q : ℝ × ℝ | g q.1 q.2 ≤ 0} ∧
        IsMinOn Prod.snd {q : ℝ × ℝ | g q.1 q.2 ≤ 0} p) ↔ p = (0, 1) := fun p ↦ by
    refine ⟨fun ⟨hp, hmin⟩ ↦ ?_, ?_⟩
    · have hp_le : p.2 ≤ 1 := hmin (a := (0, 1)) hg01
      have hp_ge : p.1 ^ 2 + 1 ≤ p.2 := (hle_iff p.1 p.2).mp hp
      exact Prod.ext (by nlinarith [sq_nonneg p.1, hp_le, hp_ge])
        (by nlinarith [sq_nonneg p.1, hp_le, hp_ge])
    · rintro rfl
      refine ⟨hg01, fun q hq ↦ ?_⟩
      change (1 : ℝ) ≤ q.2
      linarith [(hle_iff q.1 q.2).mp hq, sq_nonneg q.1]
  -- Step 3: Show the `sInf`-projected threshold set has least element `0 < 1`.
  have hleast0 : IsLeast {z : ℝ | sInf (range fun x : ℝ ↦ g x z) ≤ 0} 0 := by
    refine ⟨?_, fun z hz ↦ ?_⟩
    · rw [mem_ofPred_eq]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have hbdd : BddBelow (range fun x : ℝ ↦ g x 0) :=
        ⟨0, forall_mem_range.mpr fun x ↦
          le_min (add_nonneg (Real.exp_pos x).le (abs_nonneg 0)) (by nlinarith [sq_nonneg x])⟩
      have hx_log : g (Real.log (ε / 2)) 0 ≤ ε :=
        (min_le_left _ _).trans (by rw [Real.exp_log (half_pos hε), abs_zero, add_zero]; linarith)
      exact (csInf_le hbdd (mem_range_self (Real.log (ε / 2)))).trans hx_log
    · rw [mem_ofPred_eq] at hz
      by_contra hlt; push Not at hlt
      let c : ℝ := min (-z) (1 - z)
      have hc_pos : 0 < c := lt_min (neg_pos.mpr hlt) (by linarith)
      have hc_le : ∀ x : ℝ, c ≤ g x z := fun x ↦ le_min
        ((min_le_left _ _).trans
          ((abs_of_neg hlt).symm ▸ le_add_of_nonneg_left (Real.exp_pos x).le))
        ((min_le_right _ _).trans (by linarith [sq_nonneg x]))
      exact hc_pos.not_ge ((le_csInf (range_nonempty _) (forall_mem_range.mpr hc_le)).trans hz)
  exact ⟨hcont, hleast1, huniq, hleast0⟩

end Counterexamples

end Optimization
