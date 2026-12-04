module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Basic

import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tight Inner Approximations and Block Coordinate Ascent

This module develops the abstract tight inner-approximation and block coordinate ascent (BCA--SCA)
monotonicity and convergence framework:

- **Tight majorant and minorant families** (`Optimization.IsTightMajorantOn`,
  `Optimization.IsTightMinorantOn`): global upper/lower bounding on a feasible domain `S` coupled
  with exact value agreement at the expansion point `x₀ ∈ S`, negation duality
  (`Optimization.isTightMinorantOn_iff_isTightMajorantOn_neg`), algebraic closure under addition,
  nonnegative scaling, finite sums, and finite extrema, feasibility transfer
  (`Optimization.IsTightMajorantOn.le_of_majorant_le_zero`), anchor self-feasibility
  (`Optimization.IsTightMajorantOn.majorant_self_le_zero`), and convexity of surrogate sublevel
  sets (`Optimization.convex_sublevel_of_convexOn`).
- **Epigraph SCA ascent** (`Optimization.sca_epigraph_anchor_feasible`,
  `Optimization.sca_epigraph_ascent`): anchor self-feasibility for the inner-approximated epigraph
  subproblem and transfer of constraint feasibility and min-objective lower bounds from tight
  surrogates back to the original nonconvex epigraph problem.
- **Multi-block coordinate ascent (BCA)** (`Optimization.bca_two_block_ascent`,
  `Optimization.bca_three_block_ascent`, `Optimization.bca_four_block_ascent`,
  `Optimization.bca_seq_feasible_and_monotone`, `Optimization.bca_seq_tendsto_of_bddAbove`):
  sweep-level feasibility invariance, weak and strict objective ascent across 2-, 3-, and 4-block
  updates, sequence-level feasibility and monotonicity by induction, convergence of bounded-above
  monotone objective sequences to `⨆ i, f i`, and vanishing successive differences.
- **Positive and sharpness witnesses**: concrete quadratic majorant/minorant families, an explicit
  nonconvex epigraph SCA step, a 3-block BCA witness, an untight global majorant demonstrating
  failure of anchor self-feasibility without tightness, and sharpness witnesses for `BddAbove` and
  `Monotone` in sequence convergence.

## Main declarations

- `Optimization.IsTightMajorantOn`, `Optimization.isTightMajorantOn_def`,
  `Optimization.isTightMajorantOn_iff`, `Optimization.IsTightMajorantOn.le`,
  `Optimization.IsTightMajorantOn.self_eq`,
  `Optimization.IsTightMajorantOn.le_of_majorant_le_zero`,
  `Optimization.IsTightMajorantOn.majorant_self_le_zero`,
  `Optimization.convex_sublevel_of_convexOn`.
- `Optimization.IsTightMinorantOn`, `Optimization.isTightMinorantOn_def`,
  `Optimization.isTightMinorantOn_iff`,
  `Optimization.isTightMinorantOn_iff_isTightMajorantOn_neg`,
  `Optimization.IsTightMinorantOn.le`, `Optimization.IsTightMinorantOn.self_eq`,
  `Optimization.IsTightMinorantOn.le_of_le_minorant`,
  `Optimization.IsTightMinorantOn.le_minorant_self`,
  `Optimization.concave_superlevel_of_concaveOn`.
- `Optimization.sca_epigraph_anchor_feasible`, `Optimization.sca_epigraph_ascent`,
  `Optimization.sca_epigraph_ascent_inf'`, `Optimization.sca_epigraph_strict_ascent`.
- `Optimization.bca_two_block_ascent`, `Optimization.bca_three_block_ascent`,
  `Optimization.bca_three_block_strict_ascent`, `Optimization.bca_four_block_ascent`,
  `Optimization.bca_four_block_strict_ascent`, `Optimization.bca_seq_feasible_and_monotone`,
  `Optimization.bca_seq_tendsto_of_bddAbove`, `Optimization.bca_seq_tendsto_of_step`.
- Positive and sharpness witnesses: `Optimization.isTightMajorantOn_neg_sq`,
  `Optimization.isTightMinorantOn_sq`, `Optimization.sca_epigraph_witness`,
  `Optimization.bca_three_block_witness`,
  `Optimization.untight_majorant_anchor_infeasible_witness`,
  `Optimization.not_bddAbove_natCast_tendsto`, `Optimization.not_monotone_alternating_tendsto`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Optimization

/-! ### Tight Majorant and Minorant Families -/

section TightFamilies

/-- A family `gHat : X → X → ℝ` is a tight majorant family for `g : X → ℝ` on `S : Set X` if for
every expansion point `x₀ ∈ S`, `g x ≤ gHat x x₀` for all `x ∈ S` and `gHat x₀ x₀ = g x₀`. -/
def IsTightMajorantOn {X : Type*} (g : X → ℝ) (gHat : X → X → ℝ) (S : Set X) : Prop :=
  ∀ x₀ ∈ S, (∀ x ∈ S, g x ≤ gHat x x₀) ∧ gHat x₀ x₀ = g x₀

/-- Definitional equality for `Optimization.IsTightMajorantOn`. -/
theorem isTightMajorantOn_def {X : Type*} (g : X → ℝ) (gHat : X → X → ℝ) (S : Set X) :
    IsTightMajorantOn g gHat S =
      (∀ x₀ ∈ S, (∀ x ∈ S, g x ≤ gHat x x₀) ∧ gHat x₀ x₀ = g x₀) :=
  rfl

/-- Unfolding characterization for `Optimization.IsTightMajorantOn`. -/
@[simp, grind =]
theorem isTightMajorantOn_iff {X : Type*} {g : X → ℝ} {gHat : X → X → ℝ} {S : Set X} :
    IsTightMajorantOn g gHat S ↔
      ∀ x₀ ∈ S, (∀ x ∈ S, g x ≤ gHat x x₀) ∧ gHat x₀ x₀ = g x₀ :=
  Iff.rfl

/-- A family `hCheck : X → X → ℝ` is a tight minorant family for `h : X → ℝ` on `S : Set X` if for
every expansion point `x₀ ∈ S`, `hCheck x x₀ ≤ h x` for all `x ∈ S` and `hCheck x₀ x₀ = h x₀`. -/
def IsTightMinorantOn {X : Type*} (h : X → ℝ) (hCheck : X → X → ℝ) (S : Set X) : Prop :=
  ∀ x₀ ∈ S, (∀ x ∈ S, hCheck x x₀ ≤ h x) ∧ hCheck x₀ x₀ = h x₀

/-- Definitional equality for `Optimization.IsTightMinorantOn`. -/
theorem isTightMinorantOn_def {X : Type*} (h : X → ℝ) (hCheck : X → X → ℝ) (S : Set X) :
    IsTightMinorantOn h hCheck S =
      (∀ x₀ ∈ S, (∀ x ∈ S, hCheck x x₀ ≤ h x) ∧ hCheck x₀ x₀ = h x₀) :=
  rfl

/-- Unfolding characterization for `Optimization.IsTightMinorantOn`. -/
@[simp, grind =]
theorem isTightMinorantOn_iff {X : Type*} {h : X → ℝ} {hCheck : X → X → ℝ} {S : Set X} :
    IsTightMinorantOn h hCheck S ↔
      ∀ x₀ ∈ S, (∀ x ∈ S, hCheck x x₀ ≤ h x) ∧ hCheck x₀ x₀ = h x₀ :=
  Iff.rfl

/-- Negation duality between tight minorant families and tight majorant families. -/
theorem isTightMinorantOn_iff_isTightMajorantOn_neg {X : Type*}
    {h : X → ℝ} {hCheck : X → X → ℝ} {S : Set X} :
    IsTightMinorantOn h hCheck S ↔
      IsTightMajorantOn (fun x ↦ -h x) (fun x x₀ ↦ -hCheck x x₀) S := by
  simp only [isTightMinorantOn_iff, isTightMajorantOn_iff, neg_le_neg_iff, neg_inj]

/-- Negation duality between tight majorant families and tight minorant families. -/
theorem isTightMajorantOn_iff_isTightMinorantOn_neg {X : Type*}
    {g : X → ℝ} {gHat : X → X → ℝ} {S : Set X} :
    IsTightMajorantOn g gHat S ↔
      IsTightMinorantOn (fun x ↦ -g x) (fun x x₀ ↦ -gHat x x₀) S := by
  simp only [isTightMajorantOn_iff, isTightMinorantOn_iff, neg_le_neg_iff, neg_inj]

namespace IsTightMajorantOn

/-- Global majorization inequality `g x ≤ gHat x x₀` on `S` for any anchor `x₀ ∈ S`. -/
theorem le {X : Type*} {g : X → ℝ} {gHat : X → X → ℝ} {S : Set X}
    (h : IsTightMajorantOn g gHat S) {x₀ x : X} (hx₀ : x₀ ∈ S) (hx : x ∈ S) :
    g x ≤ gHat x x₀ :=
  (h x₀ hx₀).1 x hx

/-- Exact value agreement `gHat x₀ x₀ = g x₀` at any anchor `x₀ ∈ S`. -/
theorem self_eq {X : Type*} {g : X → ℝ} {gHat : X → X → ℝ} {S : Set X}
    (h : IsTightMajorantOn g gHat S) {x₀ : X} (hx₀ : x₀ ∈ S) :
    gHat x₀ x₀ = g x₀ :=
  (h x₀ hx₀).2

private lemma le_of_majorant_le {X : Type*} {g : X → ℝ} {gHat : X → X → ℝ} {S : Set X}
    (h : IsTightMajorantOn g gHat S) {x₀ x : X} (hx₀ : x₀ ∈ S) (hx : x ∈ S) {c : ℝ}
    (hhat : gHat x x₀ ≤ c) : g x ≤ c :=
  (h.le hx₀ hx).trans hhat

/-- Feasibility transfer: if `x₀ ∈ S` and `x ∈ S` satisfies `gHat x x₀ ≤ 0`, then `g x ≤ 0`. -/
theorem le_of_majorant_le_zero {X : Type*} {g : X → ℝ} {gHat : X → X → ℝ} {S : Set X}
    (h : IsTightMajorantOn g gHat S) {x₀ x : X} (hx₀ : x₀ ∈ S) (hx : x ∈ S)
    (hhat : gHat x x₀ ≤ 0) : g x ≤ 0 :=
  h.le_of_majorant_le hx₀ hx hhat

private lemma majorant_self_le {X : Type*} {g : X → ℝ} {gHat : X → X → ℝ} {S : Set X}
    (h : IsTightMajorantOn g gHat S) {x₀ : X} (hx₀ : x₀ ∈ S) {c : ℝ} (hg : g x₀ ≤ c) :
    gHat x₀ x₀ ≤ c :=
  (h.self_eq hx₀).le.trans hg

/-- Anchor self-feasibility: if `x₀ ∈ S` satisfies `g x₀ ≤ 0`, then `gHat x₀ x₀ ≤ 0`. -/
theorem majorant_self_le_zero {X : Type*} {g : X → ℝ} {gHat : X → X → ℝ} {S : Set X}
    (h : IsTightMajorantOn g gHat S) {x₀ : X} (hx₀ : x₀ ∈ S) (hg : g x₀ ≤ 0) :
    gHat x₀ x₀ ≤ 0 :=
  h.majorant_self_le hx₀ hg

/-- Equivalence between anchor majorant feasibility and original feasibility at `x₀ ∈ S`. -/
theorem majorant_self_le_zero_iff {X : Type*} {g : X → ℝ} {gHat : X → X → ℝ} {S : Set X}
    (h : IsTightMajorantOn g gHat S) {x₀ : X} (hx₀ : x₀ ∈ S) :
    gHat x₀ x₀ ≤ 0 ↔ g x₀ ≤ 0 := by
  rw [h.self_eq hx₀]

/-- Exact trivial majorant `fun x _ ↦ g x` is a tight majorant family for `g` on any `S`. -/
theorem refl {X : Type*} (g : X → ℝ) (S : Set X) :
    IsTightMajorantOn g (fun x _ ↦ g x) S :=
  fun _ _ ↦ ⟨fun _ _ ↦ le_rfl, rfl⟩

/-- Restriction of a tight majorant family to a subset `T ⊆ S`. -/
theorem mono {X : Type*} {g : X → ℝ} {gHat : X → X → ℝ} {S T : Set X}
    (h : IsTightMajorantOn g gHat S) (hTS : T ⊆ S) :
    IsTightMajorantOn g gHat T :=
  fun _ hx₀ ↦ ⟨fun _ hx ↦ h.le (hTS hx₀) (hTS hx), h.self_eq (hTS hx₀)⟩

/-- Pointwise sum of two tight majorant families on `S` is a tight majorant family. -/
theorem add {X : Type*} {g₁ g₂ : X → ℝ} {gHat₁ gHat₂ : X → X → ℝ} {S : Set X}
    (h₁ : IsTightMajorantOn g₁ gHat₁ S) (h₂ : IsTightMajorantOn g₂ gHat₂ S) :
    IsTightMajorantOn (fun x ↦ g₁ x + g₂ x) (fun x x₀ ↦ gHat₁ x x₀ + gHat₂ x x₀) S :=
  fun _ hx₀ ↦ ⟨fun _ hx ↦ add_le_add (h₁.le hx₀ hx) (h₂.le hx₀ hx),
    by dsimp only; rw [h₁.self_eq hx₀, h₂.self_eq hx₀]⟩

/-- Scaling a tight majorant family by a nonnegative constant `0 ≤ c` preserves tightness. -/
theorem const_mul_nonneg {X : Type*} {g : X → ℝ} {gHat : X → X → ℝ} {S : Set X}
    {c : ℝ} (hc : 0 ≤ c) (h : IsTightMajorantOn g gHat S) :
    IsTightMajorantOn (fun x ↦ c * g x) (fun x x₀ ↦ c * gHat x x₀) S :=
  fun _ hx₀ ↦ ⟨fun _ hx ↦ mul_le_mul_of_nonneg_left (h.le hx₀ hx) hc,
    by dsimp only; rw [h.self_eq hx₀]⟩

/-- Finite sum of tight majorant families on `S` is a tight majorant family. -/
theorem finset_sum {X ι : Type*} (s : Finset ι) {g : ι → X → ℝ} {gHat : ι → X → X → ℝ}
    {S : Set X} (h : ∀ i ∈ s, IsTightMajorantOn (g i) (gHat i) S) :
    IsTightMajorantOn (fun x ↦ ∑ i ∈ s, g i x) (fun x x₀ ↦ ∑ i ∈ s, gHat i x x₀) S :=
  fun _ hx₀ ↦ ⟨fun _ hx ↦ Finset.sum_le_sum fun i hi ↦ (h i hi).le hx₀ hx,
    Finset.sum_congr rfl fun i hi ↦ (h i hi).self_eq hx₀⟩

/-- Pointwise maximum of two tight majorant families on `S` is a tight majorant family. -/
theorem max {X : Type*} {g₁ g₂ : X → ℝ} {gHat₁ gHat₂ : X → X → ℝ} {S : Set X}
    (h₁ : IsTightMajorantOn g₁ gHat₁ S) (h₂ : IsTightMajorantOn g₂ gHat₂ S) :
    IsTightMajorantOn (fun x ↦ max (g₁ x) (g₂ x))
      (fun x x₀ ↦ max (gHat₁ x x₀) (gHat₂ x x₀)) S :=
  fun _ hx₀ ↦ ⟨fun _ hx ↦ max_le_max (h₁.le hx₀ hx) (h₂.le hx₀ hx),
    by dsimp only; rw [h₁.self_eq hx₀, h₂.self_eq hx₀]⟩

end IsTightMajorantOn

namespace IsTightMinorantOn

/-- Global minorization inequality `hCheck x x₀ ≤ h x` on `S` for any anchor `x₀ ∈ S`. -/
theorem le {X : Type*} {h : X → ℝ} {hCheck : X → X → ℝ} {S : Set X}
    (hh : IsTightMinorantOn h hCheck S) {x₀ x : X} (hx₀ : x₀ ∈ S) (hx : x ∈ S) :
    hCheck x x₀ ≤ h x :=
  (hh x₀ hx₀).1 x hx

/-- Exact value agreement `hCheck x₀ x₀ = h x₀` at any anchor `x₀ ∈ S`. -/
theorem self_eq {X : Type*} {h : X → ℝ} {hCheck : X → X → ℝ} {S : Set X}
    (hh : IsTightMinorantOn h hCheck S) {x₀ : X} (hx₀ : x₀ ∈ S) :
    hCheck x₀ x₀ = h x₀ :=
  (hh x₀ hx₀).2

/-- Lower-bound transfer: if `x₀, x ∈ S` and `τ ≤ hCheck x x₀`, then `τ ≤ h x`. -/
theorem le_of_le_minorant {X : Type*} {h : X → ℝ} {hCheck : X → X → ℝ} {S : Set X}
    (hh : IsTightMinorantOn h hCheck S) {x₀ x : X} (hx₀ : x₀ ∈ S) (hx : x ∈ S) {τ : ℝ}
    (hτ : τ ≤ hCheck x x₀) : τ ≤ h x :=
  hτ.trans (hh.le hx₀ hx)

/-- Anchor lower-bound transfer: if `x₀ ∈ S` and `τ ≤ h x₀`, then `τ ≤ hCheck x₀ x₀`. -/
theorem le_minorant_self {X : Type*} {h : X → ℝ} {hCheck : X → X → ℝ} {S : Set X}
    (hh : IsTightMinorantOn h hCheck S) {x₀ : X} (hx₀ : x₀ ∈ S) {τ : ℝ}
    (hτ : τ ≤ h x₀) : τ ≤ hCheck x₀ x₀ :=
  hτ.trans (hh.self_eq hx₀).symm.le

/-- Equivalence between anchor minorant epigraph feasibility and original epigraph feasibility. -/
theorem le_minorant_self_iff {X : Type*} {h : X → ℝ} {hCheck : X → X → ℝ} {S : Set X}
    (hh : IsTightMinorantOn h hCheck S) {x₀ : X} (hx₀ : x₀ ∈ S) {τ : ℝ} :
    τ ≤ hCheck x₀ x₀ ↔ τ ≤ h x₀ := by
  rw [hh.self_eq hx₀]

/-- Exact trivial minorant `fun x _ ↦ h x` is a tight minorant family for `h` on any `S`. -/
theorem refl {X : Type*} (h : X → ℝ) (S : Set X) :
    IsTightMinorantOn h (fun x _ ↦ h x) S :=
  fun _ _ ↦ ⟨fun _ _ ↦ le_rfl, rfl⟩

/-- Restriction of a tight minorant family to a subset `T ⊆ S`. -/
theorem mono {X : Type*} {h : X → ℝ} {hCheck : X → X → ℝ} {S T : Set X}
    (hh : IsTightMinorantOn h hCheck S) (hTS : T ⊆ S) :
    IsTightMinorantOn h hCheck T :=
  fun _ hx₀ ↦ ⟨fun _ hx ↦ hh.le (hTS hx₀) (hTS hx), hh.self_eq (hTS hx₀)⟩

/-- Pointwise sum of two tight minorant families on `S` is a tight minorant family. -/
theorem add {X : Type*} {h₁ h₂ : X → ℝ} {hCheck₁ hCheck₂ : X → X → ℝ} {S : Set X}
    (hh₁ : IsTightMinorantOn h₁ hCheck₁ S) (hh₂ : IsTightMinorantOn h₂ hCheck₂ S) :
    IsTightMinorantOn (fun x ↦ h₁ x + h₂ x) (fun x x₀ ↦ hCheck₁ x x₀ + hCheck₂ x x₀) S :=
  fun _ hx₀ ↦ ⟨fun _ hx ↦ add_le_add (hh₁.le hx₀ hx) (hh₂.le hx₀ hx),
    by dsimp only; rw [hh₁.self_eq hx₀, hh₂.self_eq hx₀]⟩

/-- Scaling a tight minorant family by a nonnegative constant `0 ≤ c` preserves tightness. -/
theorem const_mul_nonneg {X : Type*} {h : X → ℝ} {hCheck : X → X → ℝ} {S : Set X}
    {c : ℝ} (hc : 0 ≤ c) (hh : IsTightMinorantOn h hCheck S) :
    IsTightMinorantOn (fun x ↦ c * h x) (fun x x₀ ↦ c * hCheck x x₀) S :=
  fun _ hx₀ ↦ ⟨fun _ hx ↦ mul_le_mul_of_nonneg_left (hh.le hx₀ hx) hc,
    by dsimp only; rw [hh.self_eq hx₀]⟩

/-- Finite sum of tight minorant families on `S` is a tight minorant family. -/
theorem finset_sum {X ι : Type*} (s : Finset ι) {h : ι → X → ℝ} {hCheck : ι → X → X → ℝ}
    {S : Set X} (hh : ∀ i ∈ s, IsTightMinorantOn (h i) (hCheck i) S) :
    IsTightMinorantOn (fun x ↦ ∑ i ∈ s, h i x) (fun x x₀ ↦ ∑ i ∈ s, hCheck i x x₀) S :=
  fun _ hx₀ ↦ ⟨fun _ hx ↦ Finset.sum_le_sum fun i hi ↦ (hh i hi).le hx₀ hx,
    Finset.sum_congr rfl fun i hi ↦ (hh i hi).self_eq hx₀⟩

/-- Pointwise minimum of two tight minorant families on `S` is a tight minorant family. -/
theorem min {X : Type*} {h₁ h₂ : X → ℝ} {hCheck₁ hCheck₂ : X → X → ℝ} {S : Set X}
    (hh₁ : IsTightMinorantOn h₁ hCheck₁ S) (hh₂ : IsTightMinorantOn h₂ hCheck₂ S) :
    IsTightMinorantOn (fun x ↦ min (h₁ x) (h₂ x))
      (fun x x₀ ↦ min (hCheck₁ x x₀) (hCheck₂ x x₀)) S :=
  fun _ hx₀ ↦ ⟨fun _ hx ↦ min_le_min (hh₁.le hx₀ hx) (hh₂.le hx₀ hx),
    by dsimp only; rw [hh₁.self_eq hx₀, hh₂.self_eq hx₀]⟩

end IsTightMinorantOn

/-- Convexity of the sublevel set `{x ∈ S | f x ≤ c}` when `f` is convex on `S`. -/
theorem convex_sublevel_of_convexOn {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {f : X → ℝ} {S : Set X} (hconv : ConvexOn ℝ S f) (c : ℝ) :
    Convex ℝ {x ∈ S | f x ≤ c} :=
  hconv.convex_le c

/-- Convexity of the superlevel set `{x ∈ S | τ ≤ f x}` when `f` is concave on `S`. -/
theorem concave_superlevel_of_concaveOn {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {f : X → ℝ} {S : Set X} (hconc : ConcaveOn ℝ S f) (τ : ℝ) :
    Convex ℝ {x ∈ S | τ ≤ f x} :=
  hconc.convex_ge τ

end TightFamilies

/-! ### Epigraph SCA Ascent -/

section EpigraphSCA

/-- Anchor self-feasibility for epigraph SCA: if `x₀ ∈ S` is feasible for the original constraints
`g j x₀ ≤ 0` and `τ₀ := Finset.univ.inf' Finset.univ_nonempty (fun k ↦ h k x₀)`, then `(x₀, τ₀)`
is feasible for the inner-approximated epigraph subproblem anchored at `x₀`. -/
theorem sca_epigraph_anchor_feasible {X J K : Type*} [Fintype K] [Nonempty K]
    {S : Set X} {g : J → X → ℝ} {gHat : J → X → X → ℝ}
    {h : K → X → ℝ} {hCheck : K → X → X → ℝ}
    (hg : ∀ j, IsTightMajorantOn (g j) (gHat j) S)
    (hh : ∀ k, IsTightMinorantOn (h k) (hCheck k) S)
    {x₀ : X} (hx₀ : x₀ ∈ S) (hg₀ : ∀ j, g j x₀ ≤ 0) :
    (∀ j, gHat j x₀ x₀ ≤ 0) ∧
      ∀ k, Finset.univ.inf' Finset.univ_nonempty (fun m ↦ h m x₀) ≤ hCheck k x₀ x₀ := by
  refine ⟨fun j ↦ (hg j).majorant_self_le_zero hx₀ (hg₀ j), fun k ↦ ?_⟩
  exact (hh k).le_minorant_self hx₀ (Finset.inf'_le (fun m ↦ h m x₀) (Finset.mem_univ k))

/-- Anchor self-feasibility for epigraph SCA with an arbitrary epigraph level `τ₀` satisfying
`τ₀ ≤ Finset.univ.inf' Finset.univ_nonempty (fun k ↦ h k x₀)`. -/
theorem sca_epigraph_anchor_feasible_of_le {X J K : Type*} [Fintype K] [Nonempty K]
    {S : Set X} {g : J → X → ℝ} {gHat : J → X → X → ℝ}
    {h : K → X → ℝ} {hCheck : K → X → X → ℝ}
    (hg : ∀ j, IsTightMajorantOn (g j) (gHat j) S)
    (hh : ∀ k, IsTightMinorantOn (h k) (hCheck k) S)
    {x₀ : X} {τ₀ : ℝ} (hx₀ : x₀ ∈ S) (hg₀ : ∀ j, g j x₀ ≤ 0)
    (hτ₀ : τ₀ ≤ Finset.univ.inf' Finset.univ_nonempty (fun k ↦ h k x₀)) :
    (∀ j, gHat j x₀ x₀ ≤ 0) ∧ (∀ k, τ₀ ≤ hCheck k x₀ x₀) := by
  obtain ⟨hg_self, hh_self⟩ := sca_epigraph_anchor_feasible hg hh hx₀ hg₀
  exact ⟨hg_self, fun k ↦ hτ₀.trans (hh_self k)⟩

/-- Epigraph SCA ascent: if `x₀ ∈ S` and `(x₁, τ₁)` satisfies `x₁ ∈ S`, `∀ j, gHat j x₁ x₀ ≤ 0`,
`∀ k, τ₁ ≤ hCheck k x₁ x₀`, and `τ₀ ≤ τ₁`, then `x₁` is feasible for the original constraints
(`∀ j, g j x₁ ≤ 0`), `∀ k, τ₁ ≤ h k x₁`, and
`τ₀ ≤ Finset.univ.inf' Finset.univ_nonempty (fun k ↦ h k x₁)`. -/
theorem sca_epigraph_ascent {X J K : Type*} [Fintype K] [Nonempty K]
    {S : Set X} {g : J → X → ℝ} {gHat : J → X → X → ℝ}
    {h : K → X → ℝ} {hCheck : K → X → X → ℝ}
    (hg : ∀ j, IsTightMajorantOn (g j) (gHat j) S)
    (hh : ∀ k, IsTightMinorantOn (h k) (hCheck k) S)
    {x₀ x₁ : X} {τ₀ τ₁ : ℝ}
    (hx₀ : x₀ ∈ S) (hx₁ : x₁ ∈ S) (hg₁ : ∀ j, gHat j x₁ x₀ ≤ 0)
    (hh₁ : ∀ k, τ₁ ≤ hCheck k x₁ x₀) (hτ : τ₀ ≤ τ₁) :
    (∀ j, g j x₁ ≤ 0) ∧ (∀ k, τ₁ ≤ h k x₁) ∧
      τ₀ ≤ Finset.univ.inf' Finset.univ_nonempty (fun k ↦ h k x₁) := by
  have hg_feas : ∀ j, g j x₁ ≤ 0 :=
    fun j ↦ (hg j).le_of_majorant_le_zero hx₀ hx₁ (hg₁ j)
  have hh_feas : ∀ k, τ₁ ≤ h k x₁ :=
    fun k ↦ (hh k).le_of_le_minorant hx₀ hx₁ (hh₁ k)
  have hinf : τ₀ ≤ Finset.univ.inf' Finset.univ_nonempty (fun k ↦ h k x₁) :=
    Finset.le_inf' Finset.univ_nonempty (fun k ↦ h k x₁) fun k _ ↦ hτ.trans (hh_feas k)
  exact ⟨hg_feas, hh_feas, hinf⟩

/-- Epigraph SCA ascent expressed directly in terms of the minimum objective
`Finset.univ.inf' Finset.univ_nonempty (fun k ↦ h k x₁)`. -/
theorem sca_epigraph_ascent_inf' {X J K : Type*} [Fintype K] [Nonempty K]
    {S : Set X} {g : J → X → ℝ} {gHat : J → X → X → ℝ}
    {h : K → X → ℝ} {hCheck : K → X → X → ℝ}
    (hg : ∀ j, IsTightMajorantOn (g j) (gHat j) S)
    (hh : ∀ k, IsTightMinorantOn (h k) (hCheck k) S)
    {x₀ x₁ : X} {τ₀ τ₁ : ℝ}
    (hx₀ : x₀ ∈ S) (hx₁ : x₁ ∈ S) (hg₁ : ∀ j, gHat j x₁ x₀ ≤ 0)
    (hh₁ : ∀ k, τ₁ ≤ hCheck k x₁ x₀) (hτ : τ₀ ≤ τ₁) :
    (∀ j, g j x₁ ≤ 0) ∧
      τ₁ ≤ Finset.univ.inf' Finset.univ_nonempty (fun k ↦ h k x₁) ∧
      τ₀ ≤ Finset.univ.inf' Finset.univ_nonempty (fun k ↦ h k x₁) := by
  obtain ⟨hg_feas, hh_feas, hinf₀⟩ :=
    sca_epigraph_ascent hg hh hx₀ hx₁ hg₁ hh₁ hτ
  have hinf₁ : τ₁ ≤ Finset.univ.inf' Finset.univ_nonempty (fun k ↦ h k x₁) :=
    Finset.le_inf' Finset.univ_nonempty (fun k ↦ h k x₁) fun k _ ↦ hh_feas k
  exact ⟨hg_feas, hinf₁, hinf₀⟩

/-- Strict epigraph SCA ascent when the surrogate epigraph variable strictly improves
(`τ₀ < τ₁`). -/
theorem sca_epigraph_strict_ascent {X J K : Type*} [Fintype K] [Nonempty K]
    {S : Set X} {g : J → X → ℝ} {gHat : J → X → X → ℝ}
    {h : K → X → ℝ} {hCheck : K → X → X → ℝ}
    (hg : ∀ j, IsTightMajorantOn (g j) (gHat j) S)
    (hh : ∀ k, IsTightMinorantOn (h k) (hCheck k) S)
    {x₀ x₁ : X} {τ₀ τ₁ : ℝ}
    (hx₀ : x₀ ∈ S) (hx₁ : x₁ ∈ S) (hg₁ : ∀ j, gHat j x₁ x₀ ≤ 0)
    (hh₁ : ∀ k, τ₁ ≤ hCheck k x₁ x₀) (hτ : τ₀ < τ₁) :
    (∀ j, g j x₁ ≤ 0) ∧
      τ₀ < Finset.univ.inf' Finset.univ_nonempty (fun k ↦ h k x₁) := by
  obtain ⟨hg_feas, hh_feas, _⟩ :=
    sca_epigraph_ascent hg hh hx₀ hx₁ hg₁ hh₁ hτ.le
  have hinf₁ : τ₁ ≤ Finset.univ.inf' Finset.univ_nonempty (fun k ↦ h k x₁) :=
    Finset.le_inf' Finset.univ_nonempty (fun k ↦ h k x₁) fun k _ ↦ hh_feas k
  exact ⟨hg_feas, hτ.trans_le hinf₁⟩

end EpigraphSCA

/-! ### Multi-Block Coordinate Ascent and Sequence Convergence -/

section BlockCoordinateAscent

/-- Two-block coordinate ascent sweep: sequential feasibility preservation and nondecreasing
objective across updates `(x₀, y₀) ↦ (x₁, y₀) ↦ (x₁, y₁)`. -/
theorem bca_two_block_ascent {X Y : Type*}
    (P : X → Y → Prop) (obj : X → Y → ℝ)
    {x₀ x₁ : X} {y₀ y₁ : Y}
    (h₀ : P x₀ y₀)
    (hx : P x₀ y₀ → P x₁ y₀ ∧ obj x₀ y₀ ≤ obj x₁ y₀)
    (hy : P x₁ y₀ → P x₁ y₁ ∧ obj x₁ y₀ ≤ obj x₁ y₁) :
    P x₁ y₁ ∧ obj x₀ y₀ ≤ obj x₁ y₁ := by
  obtain ⟨h₁, hobj₁⟩ := hx h₀
  obtain ⟨h₂, hobj₂⟩ := hy h₁
  exact ⟨h₂, hobj₁.trans hobj₂⟩

/-- Three-block coordinate ascent sweep: sequential feasibility preservation and nondecreasing
objective across updates `(x₀, y₀, z₀) ↦ (x₁, y₀, z₀) ↦ (x₁, y₁, z₀) ↦ (x₁, y₁, z₁)`. -/
theorem bca_three_block_ascent {X Y Z : Type*}
    (P : X → Y → Z → Prop) (obj : X → Y → Z → ℝ)
    {x₀ x₁ : X} {y₀ y₁ : Y} {z₀ z₁ : Z}
    (h₀ : P x₀ y₀ z₀)
    (hx : P x₀ y₀ z₀ → P x₁ y₀ z₀ ∧ obj x₀ y₀ z₀ ≤ obj x₁ y₀ z₀)
    (hy : P x₁ y₀ z₀ → P x₁ y₁ z₀ ∧ obj x₁ y₀ z₀ ≤ obj x₁ y₁ z₀)
    (hz : P x₁ y₁ z₀ → P x₁ y₁ z₁ ∧ obj x₁ y₁ z₀ ≤ obj x₁ y₁ z₁) :
    P x₁ y₁ z₁ ∧ obj x₀ y₀ z₀ ≤ obj x₁ y₁ z₁ := by
  obtain ⟨h₂, hobj₁₂⟩ :=
    bca_two_block_ascent (fun x y ↦ P x y z₀) (fun x y ↦ obj x y z₀) h₀ hx hy
  obtain ⟨h₃, hobj₃⟩ := hz h₂
  exact ⟨h₃, hobj₁₂.trans hobj₃⟩

/-- Strict three-block coordinate ascent sweep: if every block preserves feasibility and does not
decrease `obj`, and at least one block strictly increases `obj`, then
`obj x₀ y₀ z₀ < obj x₁ y₁ z₁`. -/
theorem bca_three_block_strict_ascent {X Y Z : Type*}
    (P : X → Y → Z → Prop) (obj : X → Y → Z → ℝ)
    {x₀ x₁ : X} {y₀ y₁ : Y} {z₀ z₁ : Z}
    (h₀ : P x₀ y₀ z₀)
    (hx : P x₀ y₀ z₀ → P x₁ y₀ z₀ ∧ obj x₀ y₀ z₀ ≤ obj x₁ y₀ z₀)
    (hy : P x₁ y₀ z₀ → P x₁ y₁ z₀ ∧ obj x₁ y₀ z₀ ≤ obj x₁ y₁ z₀)
    (hz : P x₁ y₁ z₀ → P x₁ y₁ z₁ ∧ obj x₁ y₁ z₀ ≤ obj x₁ y₁ z₁)
    (hstrict : obj x₀ y₀ z₀ < obj x₁ y₀ z₀ ∨ obj x₁ y₀ z₀ < obj x₁ y₁ z₀ ∨
      obj x₁ y₁ z₀ < obj x₁ y₁ z₁) :
    P x₁ y₁ z₁ ∧ obj x₀ y₀ z₀ < obj x₁ y₁ z₁ := by
  obtain ⟨h₁, hobj₁⟩ := hx h₀
  obtain ⟨h₂, hobj₂⟩ := hy h₁
  obtain ⟨h₃, hobj₃⟩ := hz h₂
  refine ⟨h₃, ?_⟩
  rcases hstrict with hlt | hlt | hlt
  · exact hlt.trans_le (hobj₂.trans hobj₃)
  · exact (hobj₁.trans_lt hlt).trans_le hobj₃
  · exact (hobj₁.trans hobj₂).trans_lt hlt

/-- Four-block coordinate ascent sweep: sequential feasibility preservation and nondecreasing
objective across updates `(b₀, w₀, v₀, α₀) ↦ (b₁, w₀, v₀, α₀) ↦ (b₁, w₁, v₀, α₀) ↦
(b₁, w₁, v₁, α₀) ↦ (b₁, w₁, v₁, α₁)`. -/
theorem bca_four_block_ascent {B W V A : Type*}
    (P : B → W → V → A → Prop) (obj : B → W → V → A → ℝ)
    {b₀ b₁ : B} {w₀ w₁ : W} {v₀ v₁ : V} {α₀ α₁ : A}
    (h₀ : P b₀ w₀ v₀ α₀)
    (hb : P b₀ w₀ v₀ α₀ → P b₁ w₀ v₀ α₀ ∧ obj b₀ w₀ v₀ α₀ ≤ obj b₁ w₀ v₀ α₀)
    (hw : P b₁ w₀ v₀ α₀ → P b₁ w₁ v₀ α₀ ∧ obj b₁ w₀ v₀ α₀ ≤ obj b₁ w₁ v₀ α₀)
    (hv : P b₁ w₁ v₀ α₀ → P b₁ w₁ v₁ α₀ ∧ obj b₁ w₁ v₀ α₀ ≤ obj b₁ w₁ v₁ α₀)
    (hα : P b₁ w₁ v₁ α₀ → P b₁ w₁ v₁ α₁ ∧ obj b₁ w₁ v₁ α₀ ≤ obj b₁ w₁ v₁ α₁) :
    P b₁ w₁ v₁ α₁ ∧ obj b₀ w₀ v₀ α₀ ≤ obj b₁ w₁ v₁ α₁ := by
  obtain ⟨h₃, hobj₁₂₃⟩ :=
    bca_three_block_ascent (fun b w v ↦ P b w v α₀) (fun b w v ↦ obj b w v α₀) h₀ hb hw hv
  obtain ⟨h₄, hobj₄⟩ := hα h₃
  exact ⟨h₄, hobj₁₂₃.trans hobj₄⟩

/-- Strict four-block coordinate ascent sweep: if every block preserves feasibility and does not
decrease `obj`, and at least one block strictly increases `obj`, then
`obj b₀ w₀ v₀ α₀ < obj b₁ w₁ v₁ α₁`. -/
theorem bca_four_block_strict_ascent {B W V A : Type*}
    (P : B → W → V → A → Prop) (obj : B → W → V → A → ℝ)
    {b₀ b₁ : B} {w₀ w₁ : W} {v₀ v₁ : V} {α₀ α₁ : A}
    (h₀ : P b₀ w₀ v₀ α₀)
    (hb : P b₀ w₀ v₀ α₀ → P b₁ w₀ v₀ α₀ ∧ obj b₀ w₀ v₀ α₀ ≤ obj b₁ w₀ v₀ α₀)
    (hw : P b₁ w₀ v₀ α₀ → P b₁ w₁ v₀ α₀ ∧ obj b₁ w₀ v₀ α₀ ≤ obj b₁ w₁ v₀ α₀)
    (hv : P b₁ w₁ v₀ α₀ → P b₁ w₁ v₁ α₀ ∧ obj b₁ w₁ v₀ α₀ ≤ obj b₁ w₁ v₁ α₀)
    (hα : P b₁ w₁ v₁ α₀ → P b₁ w₁ v₁ α₁ ∧ obj b₁ w₁ v₁ α₀ ≤ obj b₁ w₁ v₁ α₁)
    (hstrict : obj b₀ w₀ v₀ α₀ < obj b₁ w₀ v₀ α₀ ∨ obj b₁ w₀ v₀ α₀ < obj b₁ w₁ v₀ α₀ ∨
      obj b₁ w₁ v₀ α₀ < obj b₁ w₁ v₁ α₀ ∨ obj b₁ w₁ v₁ α₀ < obj b₁ w₁ v₁ α₁) :
    P b₁ w₁ v₁ α₁ ∧ obj b₀ w₀ v₀ α₀ < obj b₁ w₁ v₁ α₁ := by
  obtain ⟨h₁, hobj₁⟩ := hb h₀
  obtain ⟨h₂, hobj₂⟩ := hw h₁
  obtain ⟨h₃, hobj₃⟩ := hv h₂
  obtain ⟨h₄, hobj₄⟩ := hα h₃
  refine ⟨h₄, ?_⟩
  rcases hstrict with hlt | hlt | hlt | hlt
  · exact hlt.trans_le (hobj₂.trans (hobj₃.trans hobj₄))
  · exact (hobj₁.trans_lt hlt).trans_le (hobj₃.trans hobj₄)
  · exact ((hobj₁.trans hobj₂).trans_lt hlt).trans_le hobj₄
  · exact (hobj₁.trans (hobj₂.trans hobj₃)).trans_lt hlt

/-- Iterative BCA feasibility invariance and objective monotonicity: any sequence `seq : ℕ → State`
starting in `P` whose step preserves `P` and never decreases `obj` remains feasible for all `i` and
yields a monotone sequence `fun i ↦ obj (seq i)`. -/
theorem bca_seq_feasible_and_monotone {State : Type*}
    (P : State → Prop) (obj : State → ℝ) (seq : ℕ → State)
    (h₀ : P (seq 0))
    (hstep : ∀ i, P (seq i) → P (seq (i + 1)) ∧ obj (seq i) ≤ obj (seq (i + 1))) :
    (∀ i, P (seq i)) ∧ Monotone (fun i ↦ obj (seq i)) := by
  have hfeas : ∀ i, P (seq i) := by
    intro i
    induction i with
    | zero => exact h₀
    | succ k ih => exact (hstep k ih).1
  refine ⟨hfeas, monotone_nat_of_le_succ fun i ↦ (hstep i (hfeas i)).2⟩

/-- Monotone sequence convergence and vanishing successive differences: if `f : ℕ → ℝ` is
monotone and bounded above, then `f` converges to `⨆ i, f i` and for every `ε > 0` there exists
`N` such that `f (i + 1) - f i < ε` for all `i ≥ N`. -/
theorem bca_seq_tendsto_of_bddAbove {f : ℕ → ℝ}
    (hmono : Monotone f) (hbdd : BddAbove (Set.range f)) :
    Filter.Tendsto f Filter.atTop (nhds (⨆ i, f i)) ∧
      ∀ ε > 0, ∃ N, ∀ i ≥ N, f (i + 1) - f i < ε := by
  have hlim : Filter.Tendsto f Filter.atTop (nhds (⨆ i, f i)) :=
    tendsto_atTop_ciSup hmono hbdd
  refine ⟨hlim, fun ε hε ↦ ?_⟩
  rcases Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε) with ⟨N, hN⟩
  refine ⟨N, fun i hi ↦ ?_⟩
  have hi1 : f (i + 1) ≤ ⨆ k, f k := le_ciSup hbdd (i + 1)
  have hdist : |f i - ⨆ k, f k| < ε / 2 := by
    simpa [Real.dist_eq] using hN i hi
  have hsub : (⨆ k, f k) - f i < ε / 2 := by
    linarith [neg_abs_le (f i - ⨆ k, f k)]
  linarith

/-- End-to-end BCA sequence convergence from step preservation and boundedness above. -/
theorem bca_seq_tendsto_of_step {State : Type*}
    (P : State → Prop) (obj : State → ℝ) (seq : ℕ → State)
    (h₀ : P (seq 0))
    (hstep : ∀ i, P (seq i) → P (seq (i + 1)) ∧ obj (seq i) ≤ obj (seq (i + 1)))
    (hbdd : BddAbove (Set.range (fun i ↦ obj (seq i)))) :
    (∀ i, P (seq i)) ∧
      Filter.Tendsto (fun i ↦ obj (seq i)) Filter.atTop (nhds (⨆ i, obj (seq i))) ∧
      ∀ ε > 0, ∃ N, ∀ i ≥ N, obj (seq (i + 1)) - obj (seq i) < ε := by
  obtain ⟨hfeas, hmono⟩ := bca_seq_feasible_and_monotone P obj seq h₀ hstep
  obtain ⟨hlim, hdiff⟩ := bca_seq_tendsto_of_bddAbove hmono hbdd
  exact ⟨hfeas, hlim, hdiff⟩

end BlockCoordinateAscent

/-! ### Positive and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: the first-order affine surrogate `-x₀ ^ 2 - 2 * x₀ * (x - x₀)` is a tight
majorant family for `-x ^ 2` on `Set.univ`. -/
theorem isTightMajorantOn_neg_sq :
    IsTightMajorantOn (fun x : ℝ ↦ -x ^ 2)
      (fun x x₀ : ℝ ↦ -x₀ ^ 2 - 2 * x₀ * (x - x₀)) Set.univ := by
  intro x₀ _
  refine ⟨fun x _ ↦ ?_, by ring⟩
  have hsq : 0 ≤ (x - x₀) ^ 2 := sq_nonneg (x - x₀)
  linarith

/-- Positive witness: the first-order tangent surrogate `x₀ ^ 2 + 2 * x₀ * (x - x₀)` is a tight
minorant family for `x ^ 2` on `Set.univ`. -/
theorem isTightMinorantOn_sq :
    IsTightMinorantOn (fun x : ℝ ↦ x ^ 2)
      (fun x x₀ : ℝ ↦ x₀ ^ 2 + 2 * x₀ * (x - x₀)) Set.univ := by
  intro x₀ _
  refine ⟨fun x _ ↦ ?_, by ring⟩
  have hsq : 0 ≤ (x - x₀) ^ 2 := sq_nonneg (x - x₀)
  linarith

/-- Positive witness: non-degenerate epigraph SCA instance on `S = Set.Icc (0 : ℝ) 2` with
nonconvex constraint `g 0 x = 1 - x ^ 2`, linear tight majorant
`gHat 0 x x₀ = 1 - x₀ ^ 2 - 2 * x₀ * (x - x₀)`, and two-term min-objective `min(x, 3 - x)`,
exhibiting anchor self-feasibility at `x₀ = 1` and strict epigraph ascent to `x₁ = 3 / 2`. -/
theorem sca_epigraph_witness :
    let S : Set ℝ := Set.Icc 0 2
    let g : Fin 1 → ℝ → ℝ := fun _ x ↦ 1 - x ^ 2
    let gHat : Fin 1 → ℝ → ℝ → ℝ := fun _ x x₀ ↦ 1 - x₀ ^ 2 - 2 * x₀ * (x - x₀)
    let h : Fin 2 → ℝ → ℝ := ![fun x ↦ x, fun x ↦ 3 - x]
    let hCheck : Fin 2 → ℝ → ℝ → ℝ := ![fun x _ ↦ x, fun x _ ↦ 3 - x]
    (∀ j, IsTightMajorantOn (g j) (gHat j) S) ∧
      (∀ k, IsTightMinorantOn (h k) (hCheck k) S) ∧
      (∀ j, g j (3 / 2) ≤ 0) ∧
      (1 : ℝ) < Finset.univ.inf' Finset.univ_nonempty (fun k ↦ h k (3 / 2)) := by
  intro S g gHat h hCheck
  have hg : ∀ j, IsTightMajorantOn (g j) (gHat j) S := by
    intro j x₀ _
    refine ⟨fun x _ ↦ ?_, by dsimp [g, gHat]; ring⟩
    dsimp [g, gHat]
    linarith [sq_nonneg (x - x₀)]
  have hh : ∀ k, IsTightMinorantOn (h k) (hCheck k) S := by
    intro k x₀ _
    fin_cases k <;> exact ⟨fun _ _ ↦ le_rfl, rfl⟩
  have hx₀ : (1 : ℝ) ∈ S := ⟨by norm_num, by norm_num⟩
  have hx₁ : (3 / 2 : ℝ) ∈ S := ⟨by norm_num, by norm_num⟩
  have hg₁ : ∀ j, gHat j (3 / 2) 1 ≤ 0 := fun _ ↦ by dsimp [gHat]; norm_num
  have hh₁ : ∀ k, (3 / 2 : ℝ) ≤ hCheck k (3 / 2) 1 := by
    intro k
    fin_cases k <;> dsimp [hCheck] <;> norm_num
  have hstep := sca_epigraph_strict_ascent hg hh hx₀ (τ₀ := 1) hx₁ hg₁ hh₁ (by norm_num)
  exact ⟨hg, hh, hstep.1, hstep.2⟩

/-- Positive witness: three-block coordinate ascent sweep on `ℝ × ℝ × ℝ` preserving box
feasibility `0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ 0 ≤ z ∧ z ≤ 1` and strictly increasing `x + y + z`. -/
theorem bca_three_block_witness :
    let P : ℝ → ℝ → ℝ → Prop := fun x y z ↦
      0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ 0 ≤ z ∧ z ≤ 1
    let obj : ℝ → ℝ → ℝ → ℝ := fun x y z ↦ x + y + z
    P (1 / 2) (1 / 3) (1 / 4) ∧ obj 0 0 0 < obj (1 / 2) (1 / 3) (1 / 4) := by
  intro P obj
  refine bca_three_block_strict_ascent P obj ?_ ?_ ?_ ?_ ?_
  · exact ⟨le_rfl, zero_le_one, le_rfl, zero_le_one, le_rfl, zero_le_one⟩
  · rintro ⟨_, _, hy₀, hy₁, hz₀, hz₁⟩
    exact ⟨⟨by norm_num, by norm_num, hy₀, hy₁, hz₀, hz₁⟩, by dsimp [obj]; norm_num⟩
  · rintro ⟨hx₀, hx₁, _, _, hz₀, hz₁⟩
    exact ⟨⟨hx₀, hx₁, by norm_num, by norm_num, hz₀, hz₁⟩, by dsimp [obj]; norm_num⟩
  · rintro ⟨hx₀, hx₁, hy₀, hy₁, _, _⟩
    exact ⟨⟨hx₀, hx₁, hy₀, hy₁, by norm_num, by norm_num⟩, by dsimp [obj]; norm_num⟩
  · exact Or.inl (by dsimp [obj]; norm_num)

/-- Sharpness witness: `gHat x x₀ := x ^ 2` globally majorizes `g x := x ^ 2 - 1` everywhere on
`Set.univ`, yet fails tightness (`gHat x₀ x₀ > g x₀`), causing anchor self-feasibility to fail
at the strictly feasible point `x₀ = 1 / 2`. -/
theorem untight_majorant_anchor_infeasible_witness :
    let g : ℝ → ℝ := fun x ↦ x ^ 2 - 1
    let gHat : ℝ → ℝ → ℝ := fun x _ ↦ x ^ 2
    (∀ x₀ x, g x ≤ gHat x x₀) ∧
      ¬ IsTightMajorantOn g gHat Set.univ ∧
      g (1 / 2) < 0 ∧
      0 < gHat (1 / 2) (1 / 2) := by
  intro g gHat
  refine ⟨fun x₀ x ↦ ?_, fun htight ↦ ?_, by dsimp [g]; norm_num, by dsimp [gHat]; norm_num⟩
  · dsimp [g, gHat]
    linarith
  · have hself := htight.self_eq (Set.mem_univ (0 : ℝ))
    dsimp [g, gHat] at hself
    linarith

/-- Sharpness witness: the unbounded monotone sequence `f i := (i : ℝ)` satisfies `Monotone f`
with unit step differences `f (i + 1) - f i = 1`, showing `BddAbove (Set.range f)` is essential
for convergence and vanishing step differences in `bca_seq_tendsto_of_bddAbove`. -/
theorem not_bddAbove_natCast_tendsto :
    let f : ℕ → ℝ := fun i ↦ (i : ℝ)
    Monotone f ∧
      ¬ BddAbove (Set.range f) ∧
      (∀ i, f (i + 1) - f i = 1) ∧
      ¬ ∃ L : ℝ, Filter.Tendsto f Filter.atTop (nhds L) := by
  intro f
  refine ⟨Nat.mono_cast, ?_, fun i ↦ ?_, ?_⟩
  · rintro ⟨M, hM⟩
    obtain ⟨n, hn⟩ := exists_nat_gt M
    have hle : (n : ℝ) ≤ M := hM ⟨n, rfl⟩
    linarith
  · dsimp [f]
    push_cast
    ring
  · rintro ⟨L, hlim⟩
    rcases Metric.tendsto_atTop.mp hlim 1 one_pos with ⟨N, hN⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (max (N : ℝ) (L + 1))
    have hmN : N ≤ m := by
      have : (N : ℝ) < (m : ℝ) := (le_max_left _ _).trans_lt hm
      exact_mod_cast this.le
    have hdist : |(m : ℝ) - L| < 1 := by simpa [f, Real.dist_eq] using hN m hmN
    have hmL : L + 1 < (m : ℝ) := (le_max_right _ _).trans_lt hm
    linarith [le_abs_self ((m : ℝ) - L)]

/-- Sharpness witness: the bounded alternating sequence `f i := (-1 : ℝ) ^ i` satisfies
`BddAbove (Set.range f)` without `Monotone f`, and fails to converge in `ℝ`. -/
theorem not_monotone_alternating_tendsto :
    let f : ℕ → ℝ := fun i ↦ (-1 : ℝ) ^ i
    BddAbove (Set.range f) ∧
      ¬ Monotone f ∧
      ¬ ∃ L : ℝ, Filter.Tendsto f Filter.atTop (nhds L) := by
  intro f
  refine ⟨⟨1, ?_⟩, fun hmono ↦ ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · simp [f]
    · simp [f, pow_add]
  · have h01 : f 0 ≤ f 1 := hmono (by norm_num)
    dsimp [f] at h01
    norm_num at h01
  · rintro ⟨L, hlim⟩
    rcases Metric.tendsto_atTop.mp hlim (1 / 2) (by norm_num) with ⟨N, hN⟩
    have h2N : |(1 : ℝ) - L| < 1 / 2 := by
      have h := hN (2 * N) (by omega)
      have hev : f (2 * N) = 1 := by simp [f, pow_mul]
      simpa [hev, Real.dist_eq] using h
    have h2N1 : |(-1 : ℝ) - L| < 1 / 2 := by
      have h := hN (2 * N + 1) (by omega)
      have hodd : f (2 * N + 1) = -1 := by simp [f, pow_add, pow_mul]
      simpa [hodd, Real.dist_eq] using h
    linarith [le_abs_self ((1 : ℝ) - L), neg_abs_le ((-1 : ℝ) - L)]

end Witnesses

end Optimization
