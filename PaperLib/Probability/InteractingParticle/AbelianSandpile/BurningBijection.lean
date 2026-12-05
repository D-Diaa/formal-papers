module

public import PaperLib.Probability.InteractingParticle.AbelianSandpile.Basic
public import PaperLib.Probability.RandomWalk.SpanningTreeLaw.Kirchhoff
public import Mathlib.Probability.UniformOn

import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Data.Fintype.Sigma
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.WithBot
import Mathlib.Tactic.FinCases
import TauCeti.Data.Finset.Sort
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Rooted Spanning Trees and the Abelian Sandpile Burning Bijection

Combinatorial and probabilistic theory of the Majumdar–Dhar and Levine–Peres burning bijection on
`PaperLib.ProbabilityTheory.SandpileGraph V` under standard Lean axioms. For any local family of
strict linear orders on incident darts, we construct an explicit bijection between sink-rooted
spanning trees `G.RootedSpanningTree` and Dhar's burning configurations
`{η : G.StableConfig // G.stabilize (fun v ↦ η.1 v + G.mult (some v) none) = η}`, identify the
parallel-wave burning shells of `G.treeSandpile ord T` with level sets of tree distance to the
sink, bridge `G.RootedSpanningTree` to `G.supportGraph.spanningTrees` on unit-multiplicity graphs,
and push forward the uniform law on rooted spanning trees to the uniform law on burning states.

## Main declarations

- `PaperLib.ProbabilityTheory.SandpileGraph.Dart`,
  `PaperLib.ProbabilityTheory.SandpileGraph.RootedSpanningTree`,
  `PaperLib.ProbabilityTheory.SandpileGraph.RootedSpanningTree.treeDist`,
  `PaperLib.ProbabilityTheory.SandpileGraph.RootedSpanningTree.toSupportSpanningTree`,
  `PaperLib.ProbabilityTheory.SandpileGraph.rootedSpanningTreeEquivSpanningTrees`.
- `PaperLib.ProbabilityTheory.SandpileGraph.defaultDartOrder`,
  `PaperLib.ProbabilityTheory.SandpileGraph.RootedSpanningTree.burningExcessA`,
  `PaperLib.ProbabilityTheory.SandpileGraph.RootedSpanningTree.burningExcessB`,
  `PaperLib.ProbabilityTheory.SandpileGraph.treeSandpile`,
  `PaperLib.ProbabilityTheory.SandpileGraph.treeSandpile_eq_deg_sub_one_iff`.
- `PaperLib.ProbabilityTheory.SandpileGraph.burningVisited`,
  `PaperLib.ProbabilityTheory.SandpileGraph.burningShell`,
  `PaperLib.ProbabilityTheory.SandpileGraph.iUnion_burningShell_eq_univ_iff`,
  `PaperLib.ProbabilityTheory.SandpileGraph.burningShell_treeSandpile`,
  `PaperLib.ProbabilityTheory.SandpileGraph.burningEquiv`,
  `PaperLib.ProbabilityTheory.SandpileGraph.map_treeSandpile_uniformOn_univ`,
  `PaperLib.ProbabilityTheory.triangleSandpileGraph_card_rootedSpanningTree`,
  `PaperLib.ProbabilityTheory.triangleChainTree`,
  `PaperLib.ProbabilityTheory.triangleSandpileGraph_treeSandpile_chain`.
-/

public section

open scoped BigOperators Matrix
open Finset MeasureTheory

namespace PaperLib.ProbabilityTheory
namespace SandpileGraph

/-! ### Incident Darts, Rooted Spanning Trees, and Tree Distance -/

section DartsAndTrees
variable {V : Type*}

/-- Incident darts of `G` exiting an interior vertex `x : V`, indexed by endpoint `y : Option V`
and parallel-edge index `Fin (G.mult (some x) y)`. -/
abbrev Dart (G : SandpileGraph V) (x : V) : Type _ := Σ y : Option V, Fin (G.mult (some x) y)

/-- Every interior vertex `x : V` has at least one exiting dart in `G`. -/
theorem nonempty_dart (G : SandpileGraph V) (x : V) : Nonempty (G.Dart x) := by
  obtain ⟨p⟩ := G.supportGraph_connected.preconnected (some x) none
  cases p with | @cons _ y _ hadj _ => exact ⟨⟨y, ⟨0, (G.supportGraph_adj _ _).mp hadj⟩⟩⟩

/-- On a finite vertex set, the number of darts exiting `x : V` equals `G.deg (some x)`. -/
theorem card_dart [Fintype V] (G : SandpileGraph V) (x : V) :
    Fintype.card (G.Dart x) = G.deg (some x) := by rw [Fintype.card_sigma, G.deg_def]; simp

/-- A spanning tree of `G` rooted at the sink `none`, assigning to each interior vertex `x : V`
an outgoing dart `firstDart x : G.Dart x` whose parent iteration reaches `none`. -/
@[ext]
structure RootedSpanningTree (G : SandpileGraph V) where
  /-- Outgoing tree dart at each interior vertex `x : V` directed toward the sink `none`. -/
  firstDart : ∀ x : V, G.Dart x
  /-- Iterating the parent map from any interior vertex reaches `none` in finitely many steps. -/
  reaches_sink : ∀ x : V,
    ∃ k : ℕ, (fun u : Option V ↦ u.elim none fun y ↦ (firstDart y).1)^[k] (some x) = none

/-- Discrete measurable space on `G.RootedSpanningTree`. -/
instance instMeasurableSpaceRootedSpanningTree (G : SandpileGraph V) :
    MeasurableSpace G.RootedSpanningTree := ⊤

/-- Every subset of `G.RootedSpanningTree` is measurable under the discrete measurable space. -/
instance instDiscreteMeasurableSpaceRootedSpanningTree (G : SandpileGraph V) :
    DiscreteMeasurableSpace G.RootedSpanningTree := ⟨fun _ ↦ trivial⟩

namespace RootedSpanningTree
variable {G : SandpileGraph V}

/-- One-step parent map on `Option V` induced by `T`, fixing `none` and sending `some x` to
`(T.firstDart x).1`. -/
def step (T : G.RootedSpanningTree) (u : Option V) : Option V :=
  u.elim none fun x ↦ (T.firstDart x).1

theorem step_def (T : G.RootedSpanningTree) (u : Option V) :
    T.step u = u.elim none fun x ↦ (T.firstDart x).1 := by unfold step; rfl

@[simp, grind =] theorem step_none (T : G.RootedSpanningTree) : T.step none = none := by
  unfold step; rfl

@[simp, grind =] theorem step_some (T : G.RootedSpanningTree) (x : V) :
    T.step (some x) = (T.firstDart x).1 := by unfold step; rfl

@[simp, grind =] theorem step_iterate_none (T : G.RootedSpanningTree) (k : ℕ) :
    T.step^[k] none = none := by
  induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih, step_none]

private lemma reaches_isNone (T : G.RootedSpanningTree) (u : Option V) :
    ∃ k : ℕ, (T.step^[k] u).isNone = true := by
  cases u with
  | none => exact ⟨0, rfl⟩
  | some x =>
    exact (T.reaches_sink x).imp fun _ hk ↦
      Option.isNone_iff_eq_none.mpr (by unfold step; exact hk)

/-- Tree distance in `T` from `u : Option V` to the sink `none`, defined as the minimal number
of parent steps required to reach `none`. -/
def treeDist (T : G.RootedSpanningTree) (u : Option V) : ℕ := Nat.find (reaches_isNone T u)

/-- Iterating `T.step` `T.treeDist u` times from `u` reaches `none`. -/
@[simp, grind =] theorem step_iterate_treeDist (T : G.RootedSpanningTree) (u : Option V) :
    T.step^[T.treeDist u] u = none := by
  unfold treeDist; exact Option.isNone_iff_eq_none.mp (Nat.find_spec (reaches_isNone T u))

/-- Iterating `T.step` `k` times from `u` reaches `none` if and only if `T.treeDist u ≤ k`. -/
theorem step_iterate_eq_none_iff (T : G.RootedSpanningTree) (u : Option V) (k : ℕ) :
    T.step^[k] u = none ↔ T.treeDist u ≤ k := by
  refine ⟨fun hk ↦ ?_, fun hle ↦ ?_⟩
  · unfold treeDist; exact Nat.find_min' (reaches_isNone T u) (Option.isNone_iff_eq_none.mpr hk)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_comm, Function.iterate_add_apply, T.step_iterate_treeDist, T.step_iterate_none]

/-- The sink `none` has tree distance `0`. -/
@[simp, grind =] theorem treeDist_none (T : G.RootedSpanningTree) : T.treeDist none = 0 := by
  have h := (T.step_iterate_eq_none_iff none 0).mp rfl; omega

/-- Tree distance along `T` satisfies `T.treeDist (some x) = T.treeDist (T.firstDart x).1 + 1`. -/
@[simp, grind =] theorem treeDist_some (T : G.RootedSpanningTree) (x : V) :
    T.treeDist (some x) = T.treeDist (T.firstDart x).1 + 1 := by
  apply le_antisymm
  · rw [← T.step_iterate_eq_none_iff, Function.iterate_succ_apply, step_some]
    exact T.step_iterate_treeDist (T.firstDart x).1
  · have hnone := T.step_iterate_treeDist (some x)
    rcases h : T.treeDist (some x) with _ | m
    · rw [h] at hnone; exact absurd hnone (Option.some_ne_none x)
    · rw [h, Function.iterate_succ_apply, step_some, T.step_iterate_eq_none_iff] at hnone; omega

/-- Every interior vertex `x : V` has strictly positive tree distance to `none`. -/
theorem treeDist_some_pos (T : G.RootedSpanningTree) (x : V) : 0 < T.treeDist (some x) := by
  rw [T.treeDist_some]; omega

@[simp, grind =] theorem treeDist_eq_zero_iff (T : G.RootedSpanningTree) (u : Option V) :
    T.treeDist u = 0 ↔ u = none := by
  cases u with
  | none => simp
  | some x => simp only [reduceCtorEq, iff_false]; exact (T.treeDist_some_pos x).ne'

/-- Along the first `k ≤ T.treeDist u` parent steps, tree distance decreases by `1` per step. -/
theorem treeDist_step_iterate (T : G.RootedSpanningTree) (u : Option V) {k : ℕ}
    (hk : k ≤ T.treeDist u) : T.treeDist (T.step^[k] u) = T.treeDist u - k := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    cases u with
    | none => simp at hk
    | some x =>
      rw [T.treeDist_some] at hk ⊢
      rw [Function.iterate_succ_apply, step_some, ih (T.firstDart x).1 (by omega)]; omega
end RootedSpanningTree

/-! ### Finite Enumeration of Rooted Spanning Trees -/

/-- On a finite vertex set `V`, iterating a parent map from `some x` reaches `none` if and only
if the `|V|`-th iterate is `none`. -/
theorem iterate_eq_none_iff_card [Fintype V] (G : SandpileGraph V)
    (f : ∀ x : V, G.Dart x) (x : V) :
    (∃ k : ℕ, (fun u : Option V ↦ u.elim none fun y ↦ (f y).1)^[k] (some x) = none) ↔
      ((fun u : Option V ↦ u.elim none fun y ↦ (f y).1)^[Fintype.card V] (some x)).isNone =
        true := by
  set s : Option V → Option V := fun u ↦ u.elim none fun y ↦ (f y).1
  have hs_none : ∀ k : ℕ, s^[k] none = none := fun k ↦ by
    induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ⟨Fintype.card V, Option.isNone_iff_eq_none.mp h⟩⟩
  have hex : ∃ n : ℕ, (s^[n] (some x)).isNone = true := ⟨k, Option.isNone_iff_eq_none.mpr hk⟩
  set k₀ := Nat.find hex
  have hk₀_none : s^[k₀] (some x) = none := Option.isNone_iff_eq_none.mp (Nat.find_spec hex)
  have hk₀_min : ∀ i < k₀, s^[i] (some x) ≠ none := fun i hi h ↦
    Nat.find_min hex hi (Option.isNone_iff_eq_none.mpr h)
  choose g hg using fun i : Fin k₀ ↦ Option.ne_none_iff_exists'.mp (hk₀_min i.1 i.2)
  have hlt_imp : ∀ i j : Fin k₀, i.1 < j.1 → g i ≠ g j := fun i j hlt hij ↦
    hk₀_min (k₀ - j.1 + i.1) (by omega) (by
      rw [Function.iterate_add_apply, hg i, hij, ← hg j, ← Function.iterate_add_apply,
        Nat.sub_add_cancel j.2.le, hk₀_none])
  have hinj : Function.Injective g := fun i j hij ↦ by
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact (hlt_imp i j hlt hij).elim
    · exact Fin.ext heq
    · exact (hlt_imp j i hgt hij.symm).elim
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (by simpa using Fintype.card_le_of_injective g hinj)
  rw [Option.isNone_iff_eq_none, hr, Nat.add_comm, Function.iterate_add_apply, hk₀_none, hs_none]

/-- Decidable equality on `G.RootedSpanningTree` when `V` is finite with decidable equality. -/
instance instDecidableEqRootedSpanningTree [Fintype V] [DecidableEq V] (G : SandpileGraph V) :
    DecidableEq G.RootedSpanningTree :=
  fun T₁ T₂ ↦ decidable_of_iff (T₁.firstDart = T₂.firstDart) RootedSpanningTree.ext_iff.symm

/-- Finite-type instance on `G.RootedSpanningTree` via bounded `|V|`-step sink reachability. -/
instance instFintypeRootedSpanningTree [Fintype V] [DecidableEq V] (G : SandpileGraph V) :
    Fintype G.RootedSpanningTree :=
  Fintype.ofEquiv
    {f : ∀ x : V, G.Dart x //
      ∀ x : V, ((fun u : Option V ↦ u.elim none fun y ↦ (f y).1)^[Fintype.card V]
        (some x)).isNone = true}
    { toFun := fun f ↦ ⟨f.1, fun x ↦ (G.iterate_eq_none_iff_card f.1 x).mpr (f.2 x)⟩
      invFun := fun T ↦ ⟨T.firstDart, fun x ↦ (G.iterate_eq_none_iff_card T.firstDart x).mp
        (T.reaches_sink x)⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ RootedSpanningTree.ext rfl }

/-- In any rooted spanning tree on a finite vertex set `V`, every vertex has tree distance at most
`Fintype.card V`. -/
theorem RootedSpanningTree.treeDist_le_card [Fintype V] {G : SandpileGraph V}
    (T : G.RootedSpanningTree) (u : Option V) : T.treeDist u ≤ Fintype.card V := by
  rw [← T.step_iterate_eq_none_iff]
  cases u with
  | none => exact T.step_iterate_none (Fintype.card V)
  | some x =>
    unfold RootedSpanningTree.step
    exact Option.isNone_iff_eq_none.mp
      ((G.iterate_eq_none_iff_card T.firstDart x).mp (T.reaches_sink x))

/-! ### Support Spanning Trees and Simple-Graph Bijection -/

namespace RootedSpanningTree
variable {G : SandpileGraph V}

/-- Undirected spanning tree on `Option V` induced by forgetting dart orientations and parallel
indices in `T : G.RootedSpanningTree`. -/
def toSupportSpanningTree (T : G.RootedSpanningTree) : SimpleGraph (Option V) where
  Adj u w := (∃ x : V, u = some x ∧ w = (T.firstDart x).1) ∨
    (∃ x : V, w = some x ∧ u = (T.firstDart x).1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨x, rfl, hx⟩ | ⟨x, rfl, hx⟩ <;>
    · have hpos := Nat.zero_lt_of_lt (T.firstDart x).2.isLt
      rw [← hx, G.loopless] at hpos; exact Nat.lt_irrefl 0 hpos⟩

@[simp, grind =] theorem toSupportSpanningTree_adj (T : G.RootedSpanningTree) (u w : Option V) :
    T.toSupportSpanningTree.Adj u w ↔
      (∃ x : V, u = some x ∧ w = (T.firstDart x).1) ∨
        (∃ x : V, w = some x ∧ u = (T.firstDart x).1) := by unfold toSupportSpanningTree; rfl

/-- `T.toSupportSpanningTree` is a spanning subgraph of `G.supportGraph`. -/
theorem toSupportSpanningTree_le_supportGraph (T : G.RootedSpanningTree) :
    T.toSupportSpanningTree ≤ G.supportGraph := by
  intro u w hadj; rw [toSupportSpanningTree_adj] at hadj; rw [G.supportGraph_adj]
  rcases hadj with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
  · exact Nat.zero_lt_of_lt (T.firstDart x).2.isLt
  · rw [G.mult_comm]; exact Nat.zero_lt_of_lt (T.firstDart x).2.isLt

/-- Canonical directed walk in `T.toSupportSpanningTree` from `u : Option V` to the sink `none`
following `T.firstDart` at every step. -/
def walkToSink (T : G.RootedSpanningTree) : ∀ u : Option V, T.toSupportSpanningTree.Walk u none
  | none => .nil
  | some x =>
    .cons ((T.toSupportSpanningTree_adj (some x) (T.firstDart x).1).mpr (Or.inl ⟨x, rfl, rfl⟩))
      (T.walkToSink (T.firstDart x).1)
termination_by u => T.treeDist u
decreasing_by rw [T.treeDist_some]; omega

@[simp, grind =] theorem walkToSink_none (T : G.RootedSpanningTree) :
    T.walkToSink none = .nil := by rw [walkToSink]

@[simp, grind =] theorem walkToSink_some (T : G.RootedSpanningTree) (x : V) :
    T.walkToSink (some x) =
      .cons ((T.toSupportSpanningTree_adj (some x) (T.firstDart x).1).mpr (Or.inl ⟨x, rfl, rfl⟩))
        (T.walkToSink (T.firstDart x).1) := by rw [walkToSink]

@[grind =] theorem walkToSink_snd_some (T : G.RootedSpanningTree) (x : V) :
    (T.walkToSink (some x)).snd = (T.firstDart x).1 := by
  rw [walkToSink_some, SimpleGraph.Walk.snd_cons]

/-- The length of `T.walkToSink u` equals `T.treeDist u`. -/
@[simp, grind =] theorem walkToSink_length (T : G.RootedSpanningTree) :
    ∀ u : Option V, (T.walkToSink u).length = T.treeDist u
  | none => by simp
  | some x => by
    rw [walkToSink_some, SimpleGraph.Walk.length_cons, T.walkToSink_length (T.firstDart x).1,
      T.treeDist_some]
termination_by u => T.treeDist u
decreasing_by rw [T.treeDist_some]; omega

private lemma treeDist_le_of_mem_walkToSink_support (T : G.RootedSpanningTree) :
    ∀ (u z : Option V), z ∈ (T.walkToSink u).support → T.treeDist z ≤ T.treeDist u
  | none, z, hz => by
    rw [walkToSink_none, SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; subst hz; rfl
  | some x, z, hz => by
    rw [walkToSink_some, SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact le_rfl
    · have hle := treeDist_le_of_mem_walkToSink_support T (T.firstDart x).1 z hz'
      rw [T.treeDist_some]; omega
termination_by u => T.treeDist u
decreasing_by rw [T.treeDist_some]; omega

/-- `T.walkToSink u` is a simple path in `T.toSupportSpanningTree`. -/
theorem walkToSink_isPath (T : G.RootedSpanningTree) : ∀ u : Option V, (T.walkToSink u).IsPath
  | none => by rw [walkToSink_none]; exact SimpleGraph.Walk.IsPath.nil
  | some x => by
    rw [walkToSink_some, SimpleGraph.Walk.cons_isPath_iff]
    refine ⟨T.walkToSink_isPath (T.firstDart x).1, fun hmem ↦ ?_⟩
    have hle := treeDist_le_of_mem_walkToSink_support T (T.firstDart x).1 (some x) hmem
    rw [T.treeDist_some] at hle; omega
termination_by u => T.treeDist u
decreasing_by rw [T.treeDist_some]; omega

private lemma treeDist_step_up_of_adj_ne (T : G.RootedSpanningTree) {u y w : Option V}
    (huy : T.toSupportSpanningTree.Adj u y) (hyw : T.toSupportSpanningTree.Adj y w)
    (huw : u ≠ w) (hlt : T.treeDist u < T.treeDist y) : T.treeDist y < T.treeDist w := by
  rw [toSupportSpanningTree_adj] at huy hyw
  rcases huy with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
  · rw [T.treeDist_some] at hlt; omega
  · rcases hyw with ⟨x', hx', rfl⟩ | ⟨x', rfl, hwx'⟩
    · cases hx'; exact (huw rfl).elim
    · rw [T.treeDist_some x', ← hwx']; omega

private lemma treeDist_le_of_edges_nodup (T : G.RootedSpanningTree) {u y z : Option V}
    (hadj : T.toSupportSpanningTree.Adj u y) (hlt : T.treeDist u < T.treeDist y)
    {p : T.toSupportSpanningTree.Walk y z} (hnodup : p.edges.Nodup)
    (hnotmem : s(u, y) ∉ p.edges) : T.treeDist y ≤ T.treeDist z := by
  induction p generalizing u with
  | nil => exact le_rfl
  | @cons _ w _ hadj₂ p' ih =>
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnotmem
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
    have hlt₂ := treeDist_step_up_of_adj_ne T hadj hadj₂
      (fun h ↦ hnotmem.1 (h ▸ Sym2.eq_swap)) hlt
    exact le_trans hlt₂.le (ih hadj₂ hlt₂ hnodup.2 hnodup.1)

/-- Uniqueness of the tree path to `none`: every simple path from `u` to `none` in
`T.toSupportSpanningTree` equals `T.walkToSink u`. -/
theorem eq_walkToSink_of_isPath (T : G.RootedSpanningTree) {u : Option V}
    {p : T.toSupportSpanningTree.Walk u none} (hp : p.IsPath) : p = T.walkToSink u := by
  induction hn : p.length generalizing u with
  | zero => cases p with | nil => exact T.walkToSink_none.symm | cons _ _ => simp at hn
  | succ n ih =>
    cases p with
    | nil => simp at hn
    | @cons _ y _ hadj r =>
      have hnodup := List.nodup_cons.mp (SimpleGraph.Walk.edges_cons _ _ ▸ hp.isTrail.edges_nodup)
      rcases (T.toSupportSpanningTree_adj _ y).mp hadj with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
      · rw [T.walkToSink_some, ih hp.of_cons (Nat.succ.inj hn)]
      · have hlt : T.treeDist (T.firstDart x).1 < T.treeDist (some x) := by
          rw [T.treeDist_some]; omega
        have hle := treeDist_le_of_edges_nodup T hadj hlt hnodup.2 hnodup.1
        rw [T.treeDist_none] at hle; exact absurd hle (not_le_of_gt (T.treeDist_some_pos x))

/-- For every `T : G.RootedSpanningTree`, `T.toSupportSpanningTree` is a tree on `Option V`. -/
theorem toSupportSpanningTree_isTree (T : G.RootedSpanningTree) :
    T.toSupportSpanningTree.IsTree where
  connected :=
    { preconnected := fun u w ↦ (T.walkToSink u).reachable.trans (T.walkToSink w).reachable.symm
      nonempty := ⟨none⟩ }
  isAcyclic := fun _ c hc ↦ by
    cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ y _ hadj p =>
      have hnodup := List.nodup_cons.mp (SimpleGraph.Walk.edges_cons _ _ ▸ hc.edges_nodup)
      rcases (T.toSupportSpanningTree_adj _ _).mp hadj with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
      · have hlt : T.treeDist (T.firstDart x).1 < T.treeDist (some x) := by
          rw [T.treeDist_some]; omega
        have hle := treeDist_le_of_edges_nodup T hadj.symm hlt
          (by rw [SimpleGraph.Walk.edges_reverse, List.nodup_reverse]; exact hnodup.2)
          (by rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap]; exact hnodup.1)
        omega
      · have hlt : T.treeDist (T.firstDart x).1 < T.treeDist (some x) := by
          rw [T.treeDist_some]; omega
        have hle := treeDist_le_of_edges_nodup T hadj hlt hnodup.2 hnodup.1; omega

/-- When `V` is finite, `T.toSupportSpanningTree` belongs to `G.supportGraph.spanningTrees`. -/
theorem toSupportSpanningTree_mem_spanningTrees [Fintype V] (T : G.RootedSpanningTree) :
    T.toSupportSpanningTree ∈ G.supportGraph.spanningTrees :=
  SimpleGraph.mem_spanningTrees_iff.mpr
    ⟨T.toSupportSpanningTree_le_supportGraph, T.toSupportSpanningTree_isTree⟩
end RootedSpanningTree

private lemma dart_ext_of_mult_le_one {G : SandpileGraph V}
    (hsimple : ∀ u w : Option V, G.mult u w ≤ 1) {x : V} {d₁ d₂ : G.Dart x}
    (h : d₁.1 = d₂.1) : d₁ = d₂ := by
  cases d₁ with | mk y₁ i₁ => cases d₂ with | mk y₂ i₂ =>
    cases h
    exact congrArg (Sigma.mk y₁) ((Fin.subsingleton_iff_le_one.mpr (hsimple _ _)).elim _ _)

private noncomputable def rootedSpanningTreeOfSupportTree (G : SandpileGraph V)
    (H : SimpleGraph (Option V)) (hHG : H ≤ G.supportGraph) (hH : H.IsTree) :
    G.RootedSpanningTree where
  firstDart x :=
    let p := Classical.choose (hH.existsUnique_path (some x) none)
    ⟨p.snd, ⟨0, hHG (p.adj_snd (SimpleGraph.Walk.not_nil_of_ne (Option.some_ne_none x)))⟩⟩
  reaches_sink x := by
    let pOf : ∀ y : V, H.Walk (some y) none := fun y ↦
      Classical.choose (hH.existsUnique_path (some y) none)
    have hp_spec := fun y ↦ Classical.choose_spec (hH.existsUnique_path (some y) none)
    suffices ∀ (n : ℕ) (y : V), (pOf y).length = n →
        ∃ k : ℕ, (fun u : Option V ↦ u.elim none fun z ↦ (pOf z).snd)^[k] (some y) = none from
      this (pOf x).length x rfl
    intro n; induction n with
    | zero =>
      exact fun y hlen ↦
        absurd (SimpleGraph.Walk.eq_of_length_eq_zero hlen) (Option.some_ne_none y)
    | succ n ih =>
      intro y hlen; set p := pOf y; have hp_y : p.IsPath := (hp_spec y).1
      cases hp_eq : p with
      | @cons _ w _ _ q =>
        have hlen_q : q.length = n := by rw [hp_eq, SimpleGraph.Walk.length_cons] at hlen; omega
        have hsnd : (pOf y).snd = w := by change p.snd = w; rw [hp_eq]; simp
        cases w with
        | none => exact ⟨1, by simp [hsnd]⟩
        | some z =>
          have hqz : q = pOf z := (hp_spec z).2 q (hp_eq ▸ hp_y).of_cons
          obtain ⟨k, hk⟩ := ih z (hqz ▸ hlen_q)
          exact ⟨k + 1, by rw [Function.iterate_succ_apply]; simpa [hsnd] using hk⟩

/-- Every `SandpileGraph V` admits at least one sink-rooted spanning tree. -/
instance instNonemptyRootedSpanningTree (G : SandpileGraph V) :
    Nonempty G.RootedSpanningTree :=
  let ⟨H, hHG, hH⟩ := G.supportGraph_connected.exists_isTree_le
  ⟨rootedSpanningTreeOfSupportTree G H hHG hH⟩

/-- When `G` has edge multiplicities at most `1`, `G.RootedSpanningTree` is in canonical
bijection with `{H : SimpleGraph (Option V) // H ∈ G.supportGraph.spanningTrees}`. -/
noncomputable def rootedSpanningTreeEquivSpanningTrees [Fintype V] (G : SandpileGraph V)
    (hsimple : ∀ u w : Option V, G.mult u w ≤ 1) :
    G.RootedSpanningTree ≃ {H : SimpleGraph (Option V) // H ∈ G.supportGraph.spanningTrees} where
  toFun T := ⟨T.toSupportSpanningTree, T.toSupportSpanningTree_mem_spanningTrees⟩
  invFun H :=
    rootedSpanningTreeOfSupportTree G H.1 (SimpleGraph.mem_spanningTrees_iff.mp H.2).1
      (SimpleGraph.mem_spanningTrees_iff.mp H.2).2
  left_inv T := by
    apply RootedSpanningTree.ext; funext x; apply dart_ext_of_mult_le_one hsimple
    set hT := T.toSupportSpanningTree_isTree
    have hp := T.eq_walkToSink_of_isPath
      (Classical.choose_spec (hT.existsUnique_path (some x) none)).1
    change (Classical.choose (hT.existsUnique_path (some x) none)).snd = (T.firstDart x).1
    rw [hp, T.walkToSink_snd_some]
  right_inv H := by
    rcases SimpleGraph.mem_spanningTrees_iff.mp H.2 with ⟨hHG, htree⟩
    set T := rootedSpanningTreeOfSupportTree G H.1 hHG htree
    have hle : T.toSupportSpanningTree ≤ H.1 := fun u w hadj ↦ by
      rcases (RootedSpanningTree.toSupportSpanningTree_adj T u w).mp hadj with
        ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
      · exact (Classical.choose (htree.existsUnique_path (some x) none)).adj_snd
          (SimpleGraph.Walk.not_nil_of_ne (Option.some_ne_none x))
      · exact ((Classical.choose (htree.existsUnique_path (some x) none)).adj_snd
          (SimpleGraph.Walk.not_nil_of_ne (Option.some_ne_none x))).symm
    exact Subtype.ext (le_antisymm hle
      ((SimpleGraph.isTree_iff_minimal_connected.mp htree).2
        T.toSupportSpanningTree_isTree.connected hle))

@[simp, grind =] theorem rootedSpanningTreeEquivSpanningTrees_apply_coe [Fintype V]
    (G : SandpileGraph V) (hsimple : ∀ u w : Option V, G.mult u w ≤ 1)
    (T : G.RootedSpanningTree) :
    (G.rootedSpanningTreeEquivSpanningTrees hsimple T).1 = T.toSupportSpanningTree := by
  unfold rootedSpanningTreeEquivSpanningTrees; rfl

/-- Under `G.rootedSpanningTreeEquivSpanningTrees hsimple`, for every `x : V`, the unique simple
path from `some x` to `none` in `(G.rootedSpanningTreeEquivSpanningTrees hsimple T).1` has length
`T.treeDist (some x)` and first step `(T.firstDart x).1`. -/
theorem rootedSpanningTreeEquivSpanningTrees_unique_path [Fintype V] (G : SandpileGraph V)
    (hsimple : ∀ u w : Option V, G.mult u w ≤ 1) (T : G.RootedSpanningTree) (x : V)
    {p : (G.rootedSpanningTreeEquivSpanningTrees hsimple T).1.Walk (some x) none}
    (hp : p.IsPath) : p.length = T.treeDist (some x) ∧ p.snd = (T.firstDart x).1 := by
  have hle := (G.rootedSpanningTreeEquivSpanningTrees_apply_coe hsimple T).le
  have hq := T.eq_walkToSink_of_isPath (hp.mapLe hle)
  have hlen : (p.mapLe hle).length = p.length := SimpleGraph.Walk.length_map _ _
  have hsnd : (p.mapLe hle).snd = p.snd := by simp
  rw [← hlen, ← hsnd, hq, T.walkToSink_length, T.walkToSink_snd_some]; exact ⟨rfl, rfl⟩
end DartsAndTrees

/-! ### Dart Orders, Excess Counts, and the Burning Sandpile Map -/

section BurningMap
variable {V : Type*}
/-- Canonical family of strict linear orders on `G.Dart x` induced by a `LinearOrder V`, ordering
endpoints via `WithBot V` (`none < some v`) and breaking parallel-edge ties in `Fin`. -/
@[instance_reducible]
def defaultDartOrder (G : SandpileGraph V) [LinearOrder V] (x : V) :
    LinearOrder (G.Dart x) :=
  LinearOrder.lift'
    (fun d : G.Dart x ↦ toLex (d.1.elim (⊥ : WithBot V) (fun v ↦ (v : WithBot V)), d.2.1))
    (fun ⟨y₁, i₁⟩ ⟨y₂, i₂⟩ h ↦ by
      rcases Prod.mk.inj (ofLex.injective.eq_iff.mp (congrArg ofLex h)) with ⟨h1, h2⟩
      have hy : y₁ = y₂ := by cases y₁ <;> cases y₂ <;> simp_all [WithBot.coe_inj]
      subst hy; exact Sigma.ext rfl (heq_of_eq (Fin.ext h2)))

/-- Explicit lexicographic `<` characterization for `G.defaultDartOrder x`. -/
theorem defaultDartOrder_lt_iff (G : SandpileGraph V) [LinearOrder V] (x : V)
    (d₁ d₂ : G.Dart x) :
    @LT.lt (G.Dart x) (G.defaultDartOrder x).toLT d₁ d₂ ↔
      d₁.1.elim (⊥ : WithBot V) (fun v ↦ (v : WithBot V)) <
          d₂.1.elim (⊥ : WithBot V) (fun v ↦ (v : WithBot V)) ∨
        d₁.1 = d₂.1 ∧ d₁.2.1 < d₂.2.1 := by
  unfold defaultDartOrder
  change toLex (d₁.1.elim (⊥ : WithBot V) (fun v ↦ (v : WithBot V)), d₁.2.1) <
      toLex (d₂.1.elim (⊥ : WithBot V) (fun v ↦ (v : WithBot V)), d₂.2.1) ↔ _
  rw [Prod.Lex.lt_iff]; simp only [ofLex_toLex]
  refine or_congr Iff.rfl (and_congr ?_ Iff.rfl); cases d₁.1 <;> cases d₂.1 <;> simp

namespace RootedSpanningTree
variable [Fintype V] {G : SandpileGraph V}
/-- Number of darts exiting `x : V` whose endpoint lies strictly closer to the sink than
`T.treeDist (some x) - 1`. -/
def burningExcessA (T : G.RootedSpanningTree) (x : V) : ℕ :=
  (Finset.univ.filter fun d : G.Dart x ↦ T.treeDist d.1 + 1 < T.treeDist (some x)).card

theorem burningExcessA_def (T : G.RootedSpanningTree) (x : V) :
    T.burningExcessA x =
      (Finset.univ.filter fun d : G.Dart x ↦ T.treeDist d.1 + 1 < T.treeDist (some x)).card := by
  unfold burningExcessA; rfl

/-- `T.burningExcessA x = 0` iff every dart `d : G.Dart x` satisfies
`T.treeDist (some x) ≤ T.treeDist d.1 + 1`. -/
theorem burningExcessA_eq_zero_iff (T : G.RootedSpanningTree) (x : V) :
    T.burningExcessA x = 0 ↔ ∀ d : G.Dart x, T.treeDist (some x) ≤ T.treeDist d.1 + 1 := by
  rw [burningExcessA_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_univ, forall_true_left, not_lt]

/-- Number of darts exiting `x : V` into level `T.treeDist (some x) - 1` that precede
`T.firstDart x` under `ord x`. -/
def burningExcessB (ord : ∀ x : V, LinearOrder (G.Dart x))
    (T : G.RootedSpanningTree) (x : V) : ℕ :=
  (@Finset.filter (G.Dart x)
    (fun d ↦ T.treeDist d.1 + 1 = T.treeDist (some x) ∧
      @LT.lt (G.Dart x) (ord x).toLT d (T.firstDart x))
    (fun d ↦ @instDecidableAnd _ _ inferInstance ((ord x).toDecidableLT d (T.firstDart x)))
    Finset.univ).card

theorem burningExcessB_def (ord : ∀ x : V, LinearOrder (G.Dart x))
    (T : G.RootedSpanningTree) (x : V) :
    T.burningExcessB ord x =
      (@Finset.filter (G.Dart x)
        (fun d ↦ T.treeDist d.1 + 1 = T.treeDist (some x) ∧
          @LT.lt (G.Dart x) (ord x).toLT d (T.firstDart x))
        (fun d ↦ @instDecidableAnd _ _ inferInstance ((ord x).toDecidableLT d (T.firstDart x)))
        Finset.univ).card := by unfold burningExcessB; rfl

/-- `T.burningExcessB ord x = 0` iff no dart into level `T.treeDist (some x) - 1` precedes
`T.firstDart x` under `ord x`. -/
theorem burningExcessB_eq_zero_iff (ord : ∀ x : V, LinearOrder (G.Dart x))
    (T : G.RootedSpanningTree) (x : V) :
    T.burningExcessB ord x = 0 ↔
      ∀ d : G.Dart x, T.treeDist d.1 + 1 = T.treeDist (some x) →
        ¬ @LT.lt (G.Dart x) (ord x).toLT d (T.firstDart x) := by
  rw [burningExcessB_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_univ, forall_true_left, not_and]

private lemma exists_excess_witness_finset (ord : ∀ x : V, LinearOrder (G.Dart x))
    (T : G.RootedSpanningTree) (x : V) :
    ∃ W : Finset (G.Dart x),
      W.card = T.burningExcessA x + T.burningExcessB ord x + 1 ∧
      ∀ d ∈ W, T.treeDist d.1 + 1 ≤ T.treeDist (some x) := by
  let _ : LinearOrder (G.Dart x) := ord x
  set A : Finset (G.Dart x) := Finset.univ.filter fun d ↦ T.treeDist d.1 + 1 < T.treeDist (some x)
  set B : Finset (G.Dart x) :=
    Finset.univ.filter fun d ↦ T.treeDist d.1 + 1 = T.treeDist (some x) ∧ d < T.firstDart x
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun d hdA hdB ↦ by
    rw [Finset.mem_filter] at hdA hdB; omega
  have hnotAB : T.firstDart x ∉ A ∪ B := by
    rw [Finset.mem_union, not_or]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [Finset.mem_filter] at h; have := h.2; rw [T.treeDist_some] at this; omega
    · rw [Finset.mem_filter] at h; exact lt_irrefl (T.firstDart x) h.2.2
  refine ⟨insert (T.firstDart x) (A ∪ B), ?_, fun d hd ↦ ?_⟩
  · rw [Finset.card_insert_of_notMem hnotAB, Finset.card_union_of_disjoint hdisj]
    have hA : A.card = T.burningExcessA x := (T.burningExcessA_def x).symm
    have hB : B.card = T.burningExcessB ord x := by rw [burningExcessB_def]
    omega
  · rcases Finset.mem_insert.mp hd with rfl | hdAB
    · rw [T.treeDist_some]
    · rcases Finset.mem_union.mp hdAB with hdA | hdB <;> (rw [Finset.mem_filter] at *; omega)

/-- Combined excess bound: `T.burningExcessA x + T.burningExcessB ord x + 1 ≤ G.deg (some x)`. -/
theorem burningExcessA_add_burningExcessB_lt_deg (ord : ∀ x : V, LinearOrder (G.Dart x))
    (T : G.RootedSpanningTree) (x : V) :
    T.burningExcessA x + T.burningExcessB ord x + 1 ≤ G.deg (some x) := by
  obtain ⟨W, hW, _⟩ := exists_excess_witness_finset ord T x
  have hle := Finset.card_le_univ W; rwa [hW, G.card_dart x] at hle
end RootedSpanningTree

/-- The Levine–Peres / Majumdar–Dhar sandpile configuration associated to `T` under `ord`. -/
def treeSandpile [Fintype V] (G : SandpileGraph V) (ord : ∀ x : V, LinearOrder (G.Dart x))
    (T : G.RootedSpanningTree) : G.StableConfig :=
  ⟨fun x ↦ G.deg (some x) - 1 - T.burningExcessA x - T.burningExcessB ord x, fun x ↦
    Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (G.deg_some_pos x) Nat.one_pos))⟩

@[simp, grind =] theorem treeSandpile_val_apply [Fintype V] (G : SandpileGraph V)
    (ord : ∀ x : V, LinearOrder (G.Dart x)) (T : G.RootedSpanningTree) (x : V) :
    (G.treeSandpile ord T).1 x =
      G.deg (some x) - 1 - T.burningExcessA x - T.burningExcessB ord x := by
  unfold treeSandpile; rfl

/-- Non-truncated balance identity `(G.treeSandpile ord T).1 x + excessA + excessB + 1 = deg`. -/
theorem treeSandpile_add_excess_eq_deg [Fintype V] (G : SandpileGraph V)
    (ord : ∀ x : V, LinearOrder (G.Dart x)) (T : G.RootedSpanningTree) (x : V) :
    (G.treeSandpile ord T).1 x + T.burningExcessA x + T.burningExcessB ord x + 1 =
      G.deg (some x) := by
  have hbound := T.burningExcessA_add_burningExcessB_lt_deg ord x
  rw [treeSandpile_val_apply]; omega

/-- Maximal height criterion: `(G.treeSandpile ord T).1 x = G.deg (some x) - 1` iff both excess
counts `T.burningExcessA x` and `T.burningExcessB ord x` vanish. -/
theorem treeSandpile_eq_deg_sub_one_iff [Fintype V] (G : SandpileGraph V)
    (ord : ∀ x : V, LinearOrder (G.Dart x)) (T : G.RootedSpanningTree) (x : V) :
    (G.treeSandpile ord T).1 x = G.deg (some x) - 1 ↔
      T.burningExcessA x = 0 ∧ T.burningExcessB ord x = 0 := by
  have hbal := G.treeSandpile_add_excess_eq_deg ord T x; omega
end BurningMap

/-! ### Parallel-Wave Burning Shells and the Burning Bijection -/

section BurningBijection
variable {V : Type*}

/-- The uniform measure on `G.RootedSpanningTree` is a probability measure. -/
instance instIsProbabilityMeasureUniformOnRootedSpanningTree [Finite V] (G : SandpileGraph V) :
    IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set G.RootedSpanningTree)) := by
  have := Fintype.ofFinite V; classical
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

variable [Fintype V] [DecidableEq V]

private lemma card_dart_filter_fst_mem (G : SandpileGraph V) (x : V) (S : Finset (Option V)) :
    (Finset.univ.filter fun d : G.Dart x ↦ d.1 ∈ S).card = ∑ u ∈ S, G.mult (some x) u := by
  have heq : (Finset.univ.filter fun d : G.Dart x ↦ d.1 ∈ S) =
      S.sigma fun u ↦ (Finset.univ : Finset (Fin (G.mult (some x) u))) := by ext ⟨u, i⟩; simp
  rw [heq, Finset.card_sigma]; simp

/-- Cumulative parallel-wave burned vertex finset `B_t ⊆ Option V` up to round `t` starting from
`{none}` on a stable configuration `σ : G.StableConfig`. -/
def burningVisited (G : SandpileGraph V) (σ : G.StableConfig) : ℕ → Finset (Option V)
  | 0 => {none}
  | t + 1 =>
    let B := G.burningVisited σ t
    B ∪ (Finset.univ.filter fun x : V ↦
      some x ∉ B ∧ G.deg (some x) ≤ σ.1 x + ∑ u ∈ B, G.mult (some x) u).image some

/-- Parallel-wave burning shell `S_t ⊆ Option V` at round `t` on `σ : G.StableConfig`. -/
def burningShell (G : SandpileGraph V) (σ : G.StableConfig) : ℕ → Finset (Option V)
  | 0 => {none}
  | t + 1 =>
    let B := G.burningVisited σ t
    (Finset.univ.filter fun x : V ↦
      some x ∉ B ∧ G.deg (some x) ≤ σ.1 x + ∑ u ∈ B, G.mult (some x) u).image some

@[simp, grind =] theorem burningVisited_zero (G : SandpileGraph V) (σ : G.StableConfig) :
    G.burningVisited σ 0 = {none} := by rw [burningVisited]

@[simp, grind =] theorem burningShell_zero (G : SandpileGraph V) (σ : G.StableConfig) :
    G.burningShell σ 0 = {none} := by rw [burningShell]

/-- Step union decomposition `B_{t+1} = B_t ∪ S_{t+1}` for parallel burning sets. -/
theorem burningVisited_succ (G : SandpileGraph V) (σ : G.StableConfig) (t : ℕ) :
    G.burningVisited σ (t + 1) = G.burningVisited σ t ∪ G.burningShell σ (t + 1) := by
  rw [burningVisited, burningShell]

/-- Monotonicity of `G.burningVisited σ` in the round index. -/
theorem burningVisited_mono (G : SandpileGraph V) (σ : G.StableConfig) {s t : ℕ} (hst : s ≤ t) :
    G.burningVisited σ s ⊆ G.burningVisited σ t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst; clear hst
  induction k with
  | zero => exact Finset.Subset.refl _
  | succ k ih => rw [Nat.add_succ, burningVisited_succ]; exact ih.trans Finset.subset_union_left

/-- The sink `none` belongs to `G.burningVisited σ t` for every `t : ℕ`. -/
theorem none_mem_burningVisited (G : SandpileGraph V) (σ : G.StableConfig) (t : ℕ) :
    none ∈ G.burningVisited σ t := G.burningVisited_mono σ (Nat.zero_le t) (by simp)

@[simp] theorem none_notMem_burningShell_succ (G : SandpileGraph V)
    (σ : G.StableConfig) (t : ℕ) : none ∉ G.burningShell σ (t + 1) := by rw [burningShell]; simp

@[simp, grind =] theorem some_mem_burningShell_succ (G : SandpileGraph V) (σ : G.StableConfig)
    (t : ℕ) (x : V) :
    some x ∈ G.burningShell σ (t + 1) ↔
      some x ∉ G.burningVisited σ t ∧
        G.deg (some x) ≤ σ.1 x + ∑ u ∈ G.burningVisited σ t, G.mult (some x) u := by
  rw [burningShell]; simp

/-- Disjointness of the `(t + 1)`-st burning shell from `G.burningVisited σ t`. -/
theorem disjoint_burningVisited_burningShell_succ (G : SandpileGraph V) (σ : G.StableConfig)
    (t : ℕ) : Disjoint (G.burningVisited σ t) (G.burningShell σ (t + 1)) :=
  Finset.disjoint_right.mpr fun u hu ↦ by
    cases u with
    | none => exact absurd hu (G.none_notMem_burningShell_succ σ t)
    | some x => exact ((G.some_mem_burningShell_succ σ t x).mp hu).1

/-- `G.burningVisited σ t` equals the union of the first `t + 1` burning shells. -/
theorem burningVisited_eq_biUnion (G : SandpileGraph V) (σ : G.StableConfig) (t : ℕ) :
    G.burningVisited σ t = (Finset.range (t + 1)).biUnion (G.burningShell σ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    conv_rhs => rw [Finset.range_add_one]
    rw [Finset.biUnion_insert, burningVisited_succ, ih, Finset.union_comm]

/-- Recursive shell formula in terms of `(Finset.range (t + 1)).biUnion (G.burningShell σ)`. -/
theorem burningShell_succ (G : SandpileGraph V) (σ : G.StableConfig) (t : ℕ) :
    G.burningShell σ (t + 1) =
      (Finset.univ.filter fun x : V ↦
        some x ∉ (Finset.range (t + 1)).biUnion (G.burningShell σ) ∧
          G.deg (some x) ≤
            σ.1 x + ∑ u ∈ (Finset.range (t + 1)).biUnion (G.burningShell σ),
              G.mult (some x) u).image some := by
  rw [← burningVisited_eq_biUnion, burningShell]

/-- Every shell `G.burningShell σ t` is contained in `G.burningVisited σ t`. -/
theorem burningShell_subset_burningVisited (G : SandpileGraph V) (σ : G.StableConfig) (t : ℕ) :
    G.burningShell σ t ⊆ G.burningVisited σ t := by
  rw [burningVisited_eq_biUnion]
  exact Finset.subset_biUnion_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self t))

/-- Distinct parallel-wave burning shells are pairwise disjoint. -/
theorem disjoint_burningShell (G : SandpileGraph V) (σ : G.StableConfig) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (G.burningShell σ i) (G.burningShell σ j) := by
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  rcases j with _ | m; (· omega)
  exact Finset.disjoint_of_subset_left ((G.burningShell_subset_burningVisited σ i).trans
    (G.burningVisited_mono σ (Nat.lt_succ_iff.mp hlt)))
    (G.disjoint_burningVisited_burningShell_succ σ m)

private lemma sum_mult_burningVisited_cast (G : SandpileGraph V) (x : V)
    {B : Finset (Option V)} (hnone : none ∈ B) :
    (∑ u ∈ B, (G.mult (some x) u : ℤ)) = (G.mult (some x) none : ℤ) +
      ∑ w : V, (G.mult (some x) (some w) : ℤ) * (if some w ∈ B then 1 else 0) := by
  rw [show (∑ u ∈ B, (G.mult (some x) u : ℤ)) =
      ∑ u : Option V, if u ∈ B then (G.mult (some x) u : ℤ) else 0 by
    rw [← Finset.sum_filter]; congr 1; ext u; simp, Fintype.sum_option]
  simp only [hnone, ↓reduceIte]; congr 1; apply sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

private lemma stabilize_add_mult_none_eq_iff_odometer_eq_one (G : SandpileGraph V)
    (σ : G.StableConfig) :
    G.stabilize (fun v ↦ σ.1 v + G.mult (some v) none) = σ ↔
      G.odometer (fun v ↦ σ.1 v + G.mult (some v) none) = 1 := by
  set σ' : V → ℕ := fun v ↦ σ.1 v + G.mult (some v) none
  refine ⟨fun hstab ↦ ?_, fun hodom ↦ ?_⟩
  · have hinj : G.reducedLapMatrix *ᵥ (fun w ↦ (G.odometer σ' w : ℤ)) =
        G.reducedLapMatrix *ᵥ 1 := by
      ext v; have hcast := G.stabilize_cast_eq σ' v
      rw [hstab] at hcast; rw [G.reducedLapMatrix_mulVec_one]; push_cast [σ'] at hcast; linarith
    ext w; have hw := congrFun (G.reducedLapMatrix_mulVec_injective hinj) w
    simp only [Pi.one_apply] at hw ⊢; exact_mod_cast hw
  · ext v; have hcast := G.stabilize_cast_eq σ' v
    rw [show (fun w ↦ (G.odometer σ' w : ℤ)) = 1 by ext w; simp [congrFun hodom w],
      G.reducedLapMatrix_mulVec_one] at hcast
    push_cast [σ'] at hcast
    exact_mod_cast (by linarith : ((G.stabilize σ').1 v : ℤ) = (σ.1 v : ℤ))

/-- Dhar's parallel burning shell criterion: the union of all parallel-wave burning shells of `σ`
covers `Option V` iff adding the sink-multiplicity vector to `σ` stabilizes back to `σ`. -/
theorem iUnion_burningShell_eq_univ_iff (G : SandpileGraph V) (σ : G.StableConfig) :
    (⋃ t : ℕ, (G.burningShell σ t : Set (Option V))) = Set.univ ↔
      G.stabilize (fun v ↦ σ.1 v + G.mult (some v) none) = σ := by
  rw [stabilize_add_mult_none_eq_iff_odometer_eq_one]
  set σ' : V → ℕ := fun v ↦ σ.1 v + G.mult (some v) none
  have hone_stab : G.IsStabilizing σ' 1 := (G.isStabilizing_iff σ' 1).mpr fun x ↦ by
    rw [show (fun w : V ↦ ((1 : V → ℕ) w : ℤ)) = 1 from rfl, G.reducedLapMatrix_mulVec_one]
    have hlt_σ : (σ.1 x : ℤ) < G.deg (some x) := by exact_mod_cast σ.2 x
    push_cast [σ']; linarith
  have hodom_le_one : ∀ v : V, G.odometer σ' v ≤ 1 := G.odometer_le_of_isStabilizing hone_stab
  refine ⟨fun huniv ↦ ?_, fun hone ↦ ?_⟩
  · have hpos_visited : ∀ t : ℕ, ∀ x : V, some x ∈ G.burningVisited σ t →
        1 ≤ G.odometer σ' x := fun t ↦ by
      induction t with
      | zero => intro x hx; simp at hx
      | succ t ih =>
        intro x hx; rcases Finset.mem_union.mp (G.burningVisited_succ σ t ▸ hx) with hxB | hxS
        · exact ih x hxB
        · by_contra h0
          have hx_zero : G.odometer σ' x = 0 := by omega
          have hxS' := (G.some_mem_burningShell_succ σ t x).mp hxS
          have hstab := (G.isStabilizing_iff _ _).mp (G.odometer_isStabilizing σ') x
          rw [G.reducedLapMatrix_mulVec_apply, hx_zero] at hstab
          have hsum_le : (∑ w : V, (G.mult (some x) (some w) : ℤ) *
              (if some w ∈ G.burningVisited σ t then 1 else 0)) ≤
              ∑ w : V, (G.mult (some x) (some w) : ℤ) * (G.odometer σ' w : ℤ) :=
            Finset.sum_le_sum fun w _ ↦ by
              split_ifs with hw
              · nlinarith [Nat.cast_nonneg (α := ℤ) (G.mult (some x) (some w)),
                  (by exact_mod_cast ih w hw : (1 : ℤ) ≤ G.odometer σ' w)]
              · positivity
          have hsumB := sum_mult_burningVisited_cast G x (G.none_mem_burningVisited σ t)
          have hdeg_le : (G.deg (some x) : ℤ) ≤
              (σ.1 x : ℤ) + ∑ u ∈ G.burningVisited σ t, (G.mult (some x) u : ℤ) := by
            exact_mod_cast hxS'.2
          push_cast [σ'] at hstab; linarith [hdeg_le]
    ext x
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (huniv.symm ▸ Set.mem_univ (some x))
    exact le_antisymm (hodom_le_one x)
      (hpos_visited t x (G.burningShell_subset_burningVisited σ t ht))
  · classical
    let tau : V → ℕ := fun y ↦
      if h : ∃ t : ℕ, some y ∈ G.burningShell σ t then Classical.choose h else 0
    set M := Finset.univ.sup tau
    have hmemM : ∀ y : V, (∃ t : ℕ, some y ∈ G.burningShell σ t) ↔
        some y ∈ G.burningVisited σ M := fun y ↦
      ⟨fun h ↦ G.burningVisited_mono σ (Finset.le_sup (f := tau) (Finset.mem_univ y))
        (G.burningShell_subset_burningVisited σ (tau y)
          (by simp only [tau, h, ↓reduceDIte]; exact Classical.choose_spec h)),
       fun hyM ↦ let ⟨t, _, ht⟩ := Finset.mem_biUnion.mp (G.burningVisited_eq_biUnion σ M ▸ hyM)
        ⟨t, ht⟩⟩
    let w : V → ℕ := fun y ↦ if some y ∈ G.burningVisited σ M then 1 else 0
    have hw_stab : G.IsStabilizing σ' w := (G.isStabilizing_iff σ' w).mpr fun x ↦ by
      rw [G.reducedLapMatrix_mulVec_apply]
      by_cases hx : some x ∈ G.burningVisited σ M
      · have hwx : w x = 1 := by simp only [w, hx, ↓reduceIte]
        have hsum_le : (∑ y : V, (G.mult (some x) (some y) : ℤ) * (w y : ℤ)) ≤
            ∑ y : V, (G.mult (some x) (some y) : ℤ) :=
          Finset.sum_le_sum fun y _ ↦ by
            have hwy : (w y : ℤ) ≤ 1 := by dsimp [w]; split_ifs <;> norm_num
            nlinarith [Nat.cast_nonneg (α := ℤ) (G.mult (some x) (some y))]
        have hdeg_cast : (G.deg (some x) : ℤ) =
            (G.mult (some x) none : ℤ) + ∑ y : V, (G.mult (some x) (some y) : ℤ) := by
          exact_mod_cast G.deg_some_eq_add_sum x
        have hlt_σ : (σ.1 x : ℤ) < (G.deg (some x) : ℤ) := by exact_mod_cast σ.2 x
        rw [hwx]; push_cast [σ']; linarith
      · have hnotS : some x ∉ G.burningShell σ (M + 1) := fun hS ↦ hx ((hmemM x).mp ⟨M + 1, hS⟩)
        rw [G.some_mem_burningShell_succ, not_and, not_le] at hnotS
        have hlt : (σ.1 x : ℤ) + ∑ u ∈ G.burningVisited σ M, (G.mult (some x) u : ℤ) <
            (G.deg (some x) : ℤ) := by exact_mod_cast hnotS hx
        have hsumB := sum_mult_burningVisited_cast G x (G.none_mem_burningVisited σ M)
        have hcast_w : ∀ y : V, (w y : ℤ) = if some y ∈ G.burningVisited σ M then 1 else 0 :=
          fun y ↦ by dsimp [w]; split_ifs <;> rfl
        simp_rw [hcast_w]; simp only [hx, ↓reduceIte]; push_cast [σ']; linarith
    ext u; simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
    cases u with
    | none => exact ⟨0, by simp⟩
    | some x =>
      refine (hmemM x).mpr ?_
      have hle := G.odometer_le_of_isStabilizing hw_stab x
      rw [congrFun hone x, Pi.one_apply] at hle
      by_contra hnot; have hwx : w x = 0 := by simp only [w, hnot, ↓reduceIte]
      omega

/-- Cumulative burning set of `G.treeSandpile ord T` at round `t` consists of all vertices at
tree distance at most `t`. -/
theorem burningVisited_treeSandpile (G : SandpileGraph V)
    (ord : ∀ x : V, LinearOrder (G.Dart x)) (T : G.RootedSpanningTree) :
    ∀ t : ℕ, G.burningVisited (G.treeSandpile ord T) t =
      Finset.univ.filter (fun u : Option V ↦ T.treeDist u ≤ t) ∧
      G.burningShell (G.treeSandpile ord T) t =
        Finset.univ.filter (fun u : Option V ↦ T.treeDist u = t)
  | 0 => by constructor <;> · ext u; cases u <;> simp
  | t + 1 => by
    obtain ⟨ihB, _⟩ := G.burningVisited_treeSandpile ord T t
    set η := G.treeSandpile ord T
    have hS : G.burningShell η (t + 1) =
        Finset.univ.filter (fun u : Option V ↦ T.treeDist u = t + 1) := by
      ext u; cases u with
      | none => simp
      | some x =>
        rw [G.some_mem_burningShell_succ, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
        have hnotB : some x ∉ G.burningVisited η t ↔ t + 1 ≤ T.treeDist (some x) := by
          rw [ihB, Finset.mem_filter]; simp only [Finset.mem_univ, true_and, not_le]; omega
        have hsum : (∑ w ∈ G.burningVisited η t, G.mult (some x) w) =
            (Finset.univ.filter fun d : G.Dart x ↦ T.treeDist d.1 ≤ t).card := by
          rw [← card_dart_filter_fst_mem G x (G.burningVisited η t)]; congr 1; ext d; simp [ihB]
        rw [hnotB, hsum]
        have hbal := G.treeSandpile_add_excess_eq_deg ord T x
        refine ⟨fun ⟨ht_le, hdeg_le⟩ ↦ ?_, fun heq ↦ ⟨by omega, ?_⟩⟩
        · rcases lt_or_eq_of_le ht_le with hlt | heq
          · have hcard_le : (Finset.univ.filter fun d : G.Dart x ↦ T.treeDist d.1 ≤ t).card ≤
                T.burningExcessA x := by
              rw [T.burningExcessA_def]
              exact Finset.card_le_card fun d hd ↦
                Finset.mem_filter.mpr ⟨Finset.mem_univ d, by rw [Finset.mem_filter] at hd; omega⟩
            change G.deg (some x) ≤ η.1 x + _ at hdeg_le
            change η.1 x + _ + _ + 1 = G.deg (some x) at hbal; omega
          · exact heq.symm
        · obtain ⟨W, hW_card, hW_le⟩ := RootedSpanningTree.exists_excess_witness_finset ord T x
          have hcard := Finset.card_le_card (t := Finset.univ.filter fun d : G.Dart x ↦
            T.treeDist d.1 ≤ t) fun d hd ↦
              Finset.mem_filter.mpr ⟨Finset.mem_univ d, by have := hW_le d hd; omega⟩
          rw [hW_card] at hcard; change G.deg (some x) ≤ η.1 x + _
          change η.1 x + _ + _ + 1 = G.deg (some x) at hbal; omega
    refine ⟨?_, hS⟩; rw [G.burningVisited_succ, ihB, hS]
    ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega

/-- The `t`-th parallel burning shell of `G.treeSandpile ord T` is `{u | T.treeDist u = t}`. -/
@[simp, grind =] theorem burningShell_treeSandpile (G : SandpileGraph V)
    (ord : ∀ x : V, LinearOrder (G.Dart x)) (T : G.RootedSpanningTree) (t : ℕ) :
    G.burningShell (G.treeSandpile ord T) t =
      Finset.univ.filter (fun u : Option V ↦ T.treeDist u = t) :=
  (G.burningVisited_treeSandpile ord T t).2

/-- Every sandpile configuration `G.treeSandpile ord T` satisfies Dhar's burning criterion. -/
theorem stabilize_treeSandpile_add_mult_none (G : SandpileGraph V)
    (ord : ∀ x : V, LinearOrder (G.Dart x)) (T : G.RootedSpanningTree) :
    G.stabilize (fun v ↦ (G.treeSandpile ord T).1 v + G.mult (some v) none) =
      G.treeSandpile ord T := by
  rw [← G.iUnion_burningShell_eq_univ_iff]; ext u; simp [G.burningShell_treeSandpile]

private abbrev BurningState (G : SandpileGraph V) : Type _ :=
  {η : G.StableConfig // G.stabilize (fun v ↦ η.1 v + G.mult (some v) none) = η}

private lemma exists_burningShell_of_burning (G : SandpileGraph V) (η : G.BurningState)
    (u : Option V) : ∃ t : ℕ, u ∈ G.burningShell η.1 t := by
  have hu : u ∈ (⋃ t : ℕ, (G.burningShell η.1 t : Set (Option V))) := by
    rw [(G.iUnion_burningShell_eq_univ_iff η.1).mpr η.2]; trivial
  simpa using hu

private def burnTime (G : SandpileGraph V) (η : G.BurningState) (u : Option V) : ℕ :=
  Nat.find (exists_burningShell_of_burning G η u)

private lemma mem_burningShell_iff_burnTime (G : SandpileGraph V) (η : G.BurningState)
    (u : Option V) (t : ℕ) : u ∈ G.burningShell η.1 t ↔ burnTime G η u = t :=
  ⟨fun htu ↦ by
    by_contra hne
    exact Finset.disjoint_left.mp (G.disjoint_burningShell η.1 hne)
      (Nat.find_spec (exists_burningShell_of_burning G η u)) htu,
   by rintro rfl; exact Nat.find_spec (exists_burningShell_of_burning G η u)⟩

private lemma mem_burningVisited_iff_burnTime_le (G : SandpileGraph V) (η : G.BurningState)
    (u : Option V) (t : ℕ) : u ∈ G.burningVisited η.1 t ↔ burnTime G η u ≤ t := by
  rw [G.burningVisited_eq_biUnion, Finset.mem_biUnion]
  simp only [Finset.mem_range, Nat.lt_succ_iff, mem_burningShell_iff_burnTime]
  exact ⟨fun ⟨_, hs, hsu⟩ ↦ hsu ▸ hs, fun hle ↦ ⟨burnTime G η u, hle, rfl⟩⟩

private lemma burnTime_none (G : SandpileGraph V) (η : G.BurningState) :
    burnTime G η none = 0 := (mem_burningShell_iff_burnTime G η none 0).mp (by simp)

private lemma burnTime_some_pos (G : SandpileGraph V) (η : G.BurningState) (x : V) :
    0 < burnTime G η (some x) := by
  by_contra hle
  have hmem := (mem_burningShell_iff_burnTime G η (some x) 0).mpr (by omega); simp at hmem

private def burnExcessA (G : SandpileGraph V) (η : G.BurningState) (x : V) : ℕ :=
  (Finset.univ.filter fun d : G.Dart x ↦ burnTime G η d.1 < burnTime G η (some x) - 1).card

private def burnPredDarts (G : SandpileGraph V) (η : G.BurningState) (x : V) :
    Finset (G.Dart x) :=
  Finset.univ.filter fun d : G.Dart x ↦ burnTime G η d.1 = burnTime G η (some x) - 1

private def burnRank (G : SandpileGraph V) (η : G.BurningState) (x : V) : ℕ :=
  G.deg (some x) - 1 - η.1.1 x - burnExcessA G η x

private lemma burnTime_sandwich (G : SandpileGraph V) (η : G.BurningState) (x : V) :
    η.1.1 x + burnExcessA G η x < G.deg (some x) ∧
      G.deg (some x) ≤ η.1.1 x + burnExcessA G η x + (burnPredDarts G η x).card := by
  set t := burnTime G η (some x) - 1 with ht_def
  have hpos := burnTime_some_pos G η x
  have hmemS := (G.some_mem_burningShell_succ η.1 t x).mp
    ((mem_burningShell_iff_burnTime G η (some x) (t + 1)).mpr (by omega))
  have hsum_t : (∑ u ∈ G.burningVisited η.1 t, G.mult (some x) u) =
      burnExcessA G η x + (burnPredDarts G η x).card := by
    rw [← card_dart_filter_fst_mem G x (G.burningVisited η.1 t), burnExcessA, burnPredDarts,
      ← ht_def, ← Finset.card_union_of_disjoint]
    · congr 1; ext d
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and,
        mem_burningVisited_iff_burnTime_le]; omega
    · exact Finset.disjoint_left.mpr fun d h1 h2 ↦ by rw [Finset.mem_filter] at h1 h2; omega
  refine ⟨?_, by have h2 := hmemS.2; rw [hsum_t, ← add_assoc] at h2; exact h2⟩
  rcases hs_eq : t with _ | s
  · have hemp : burnExcessA G η x = 0 := by
      rw [burnExcessA, ← ht_def, hs_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp
    rw [hemp, add_zero]; exact η.1.2 x
  · have hnotS : some x ∉ G.burningShell η.1 (s + 1) := by
      rw [mem_burningShell_iff_burnTime]; omega
    rw [G.some_mem_burningShell_succ, not_and, not_le] at hnotS
    have hlt := hnotS (by rw [mem_burningVisited_iff_burnTime_le]; omega)
    have hsum_s : (∑ u ∈ G.burningVisited η.1 s, G.mult (some x) u) = burnExcessA G η x := by
      rw [← card_dart_filter_fst_mem G x (G.burningVisited η.1 s), burnExcessA, ← ht_def, hs_eq]
      congr 1; ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_burningVisited_iff_burnTime_le]
      omega
    rwa [← hsum_s]

private lemma burnRank_lt_card (G : SandpileGraph V) (η : G.BurningState) (x : V) :
    burnRank G η x < (burnPredDarts G η x).card := by
  obtain ⟨h1, h2⟩ := burnTime_sandwich G η x; rw [burnRank]; omega

private def burnFirstDart (G : SandpileGraph V) (ord : ∀ x : V, LinearOrder (G.Dart x))
    (η : G.BurningState) (x : V) : G.Dart x :=
  let _ : LinearOrder (G.Dart x) := ord x
  (burnPredDarts G η x).orderEmbOfFin rfl ⟨burnRank G η x, burnRank_lt_card G η x⟩

private lemma burnTime_burnFirstDart (G : SandpileGraph V)
    (ord : ∀ x : V, LinearOrder (G.Dart x)) (η : G.BurningState) (x : V) :
    burnTime G η (burnFirstDart G ord η x).1 = burnTime G η (some x) - 1 := by
  let _ : LinearOrder (G.Dart x) := ord x
  exact (Finset.mem_filter.mp ((burnPredDarts G η x).orderEmbOfFin_mem rfl _)).2

private def treeOfBurning (G : SandpileGraph V) (ord : ∀ x : V, LinearOrder (G.Dart x))
    (η : G.BurningState) : G.RootedSpanningTree where
  firstDart := burnFirstDart G ord η
  reaches_sink x := by
    suffices ∀ u : Option V,
        ∃ k : ℕ, (fun w : Option V ↦ w.elim none fun y ↦ (burnFirstDart G ord η y).1)^[k] u = none
      from this (some x)
    intro u; induction hn : burnTime G η u using Nat.strong_induction_on generalizing u with
    | ind n ih =>
      cases u with
      | none => exact ⟨0, rfl⟩
      | some y =>
        have hpos := burnTime_some_pos G η y
        obtain ⟨k, hk⟩ := ih (n - 1) (by omega) (burnFirstDart G ord η y).1
          (by rw [burnTime_burnFirstDart, hn])
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

private lemma treeDist_treeOfBurning (G : SandpileGraph V) (ord : ∀ x : V, LinearOrder (G.Dart x))
    (η : G.BurningState) (u : Option V) :
    (treeOfBurning G ord η).treeDist u = burnTime G η u := by
  induction hn : burnTime G η u using Nat.strong_induction_on generalizing u with | ind n ih =>
  cases u with
  | none => rw [burnTime_none] at hn; simp [← hn]
  | some x =>
    have hpos := burnTime_some_pos G η x
    rw [(treeOfBurning G ord η).treeDist_some,
      ih (n - 1) (by omega) ((treeOfBurning G ord η).firstDart x).1
        (by change burnTime G η (burnFirstDart G ord η x).1 = _; rw [burnTime_burnFirstDart, hn])]
    omega

private lemma excess_eq_of_burnTime_eq {G : SandpileGraph V}
    {ord : ∀ x : V, LinearOrder (G.Dart x)} {T : G.RootedSpanningTree} {η : G.BurningState}
    (hbt : ∀ u : Option V, burnTime G η u = T.treeDist u) (x : V) :
    burnExcessA G η x = T.burningExcessA x ∧
      (@Finset.filter (G.Dart x) (fun d ↦ @LT.lt (G.Dart x) (ord x).toLT d (T.firstDart x))
        (fun d ↦ (ord x).toDecidableLT d (T.firstDart x)) (burnPredDarts G η x)).card =
        T.burningExcessB ord x := by
  let _ : LinearOrder (G.Dart x) := ord x
  have hpos := T.treeDist_some_pos x
  refine ⟨by rw [burnExcessA, T.burningExcessA_def]; congr 1; ext d
             simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbt]; omega, ?_⟩
  rw [T.burningExcessB_def]; congr 1; ext d
  simp only [burnPredDarts, Finset.mem_filter, Finset.mem_univ, true_and, hbt]
  exact ⟨fun ⟨_, h2⟩ ↦ ⟨by omega, h2⟩, fun ⟨_, h2⟩ ↦ ⟨by omega, h2⟩⟩

/-- The Majumdar–Dhar / Levine–Peres burning bijection between sink-rooted spanning trees
`G.RootedSpanningTree` and Dhar's burning configurations
`{η : G.StableConfig // G.stabilize (fun v ↦ η.1 v + G.mult (some v) none) = η}`. -/
def burningEquiv (G : SandpileGraph V) (ord : ∀ x : V, LinearOrder (G.Dart x)) :
    G.RootedSpanningTree ≃
      {η : G.StableConfig // G.stabilize (fun v ↦ η.1 v + G.mult (some v) none) = η} where
  toFun T := ⟨G.treeSandpile ord T, G.stabilize_treeSandpile_add_mult_none ord T⟩
  invFun η := treeOfBurning G ord η
  left_inv T := by
    apply RootedSpanningTree.ext; funext x
    set η : G.BurningState := ⟨G.treeSandpile ord T, G.stabilize_treeSandpile_add_mult_none ord T⟩
    have hbt : ∀ u : Option V, burnTime G η u = T.treeDist u := fun u ↦
      (mem_burningShell_iff_burnTime G η u (T.treeDist u)).mp
        (by simp [η, G.burningShell_treeSandpile])
    obtain ⟨ha_card, hb_card⟩ := excess_eq_of_burnTime_eq (ord := ord) hbt x
    let _ : LinearOrder (G.Dart x) := ord x
    have hmem_first : T.firstDart x ∈ burnPredDarts G η x := by
      rw [burnPredDarts, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [hbt, hbt, T.treeDist_some]; omega⟩
    obtain ⟨j, hj⟩ : T.firstDart x ∈ Set.range ((burnPredDarts G η x).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr hmem_first
    have hj_card : (j : ℕ) = T.burningExcessB ord x := by
      have hlt_card := Finset.card_filter_lt_orderEmbOfFin (burnPredDarts G η x) rfl j
      rw [hj, hb_card] at hlt_card; exact hlt_card.symm
    have hr_eq : burnRank G η x = (j : ℕ) := by
      have hbal := G.treeSandpile_add_excess_eq_deg ord T x
      rw [burnRank, ha_card, hj_card]
      change G.deg (some x) - 1 - (G.treeSandpile ord T).1 x - T.burningExcessA x = _; omega
    change (burnPredDarts G η x).orderEmbOfFin rfl ⟨burnRank G η x, _⟩ = T.firstDart x
    rw [← hj]; congr 1; exact Fin.ext hr_eq
  right_inv η := by
    apply Subtype.ext; apply Subtype.ext; funext x
    set T := treeOfBurning G ord η
    have hbt : ∀ u : Option V, burnTime G η u = T.treeDist u :=
      fun u ↦ (treeDist_treeOfBurning G ord η u).symm
    obtain ⟨hA, hB⟩ := excess_eq_of_burnTime_eq (ord := ord) hbt x
    let _ : LinearOrder (G.Dart x) := ord x
    have hlt_card := Finset.card_filter_lt_orderEmbOfFin (burnPredDarts G η x) rfl
      ⟨burnRank G η x, burnRank_lt_card G η x⟩
    change #{j ∈ burnPredDarts G η x | j < T.firstDart x} = burnRank G η x at hlt_card
    rw [hB] at hlt_card
    obtain ⟨hsw1, _⟩ := burnTime_sandwich G η x
    rw [G.treeSandpile_val_apply, ← hA, hlt_card, burnRank]; omega

@[simp, grind =] theorem burningEquiv_apply_coe (G : SandpileGraph V)
    (ord : ∀ x : V, LinearOrder (G.Dart x)) (T : G.RootedSpanningTree) :
    (G.burningEquiv ord T).1 = G.treeSandpile ord T := by unfold burningEquiv; rfl

/-- Cardinality of `G.RootedSpanningTree` equals the number of burning configurations of `G`. -/
theorem card_rootedSpanningTree_eq_card_burning (G : SandpileGraph V)
    (ord : ∀ x : V, LinearOrder (G.Dart x)) :
    Fintype.card G.RootedSpanningTree =
      Fintype.card
        {η : G.StableConfig // G.stabilize (fun v ↦ η.1 v + G.mult (some v) none) = η} :=
  Fintype.card_congr (G.burningEquiv ord)

/-- Pushing forward `ProbabilityTheory.uniformOn Set.univ` on `G.RootedSpanningTree` along
`G.treeSandpile ord` yields `ProbabilityTheory.uniformOn` on Dhar's burning configurations. -/
theorem map_treeSandpile_uniformOn_univ (G : SandpileGraph V)
    [MeasurableSpace G.StableConfig] [DiscreteMeasurableSpace G.StableConfig]
    (ord : ∀ x : V, LinearOrder (G.Dart x)) :
    (ProbabilityTheory.uniformOn (Set.univ : Set G.RootedSpanningTree)).map
      (G.treeSandpile ord) =
      ProbabilityTheory.uniformOn
        {η : G.StableConfig | G.stabilize (fun v ↦ η.1 v + G.mult (some v) none) = η} := by
  refine Set.BijOn.map_uniformOn ⟨fun T _ ↦ G.stabilize_treeSandpile_add_mult_none ord T, ?_, ?_⟩
  · intro T₁ _ T₂ _ h; exact (G.burningEquiv ord).injective (Subtype.ext (by simpa using h))
  · intro η hη; refine ⟨(G.burningEquiv ord).symm ⟨η, hη⟩, Set.mem_univ _, ?_⟩
    have happ := congrArg Subtype.val ((G.burningEquiv ord).apply_symm_apply ⟨η, hη⟩)
    rwa [G.burningEquiv_apply_coe] at happ
end BurningBijection
end SandpileGraph

/-! ### Concrete Non-Vacuity Benchmark on `triangleSandpileGraph` -/

section Fin2Benchmark
/-- `triangleSandpileGraph` has exactly `3` sink-rooted spanning trees. -/
theorem triangleSandpileGraph_card_rootedSpanningTree :
    Fintype.card triangleSandpileGraph.RootedSpanningTree = 3 := by decide

/-- Explicit depth-2 chain spanning tree `1 → 0 → none` on `triangleSandpileGraph`. -/
def triangleChainTree : triangleSandpileGraph.RootedSpanningTree where
  firstDart i :=
    if h : i = 0 then ⟨none, ⟨0, by subst h; simp [triangleSandpileGraph_def]⟩⟩
    else ⟨some 0, ⟨0, by fin_cases i <;> simp_all [triangleSandpileGraph_def]⟩⟩
  reaches_sink i := by fin_cases i; (· exact ⟨1, rfl⟩); (· exact ⟨2, rfl⟩)

/-- Explicit evaluation of `treeDist`, `burningExcessA`, and `treeSandpile` on
`triangleChainTree`: vertex `0` has tree distance `1` and height `1`, while vertex `1` has tree
distance `2`, shortcut excess `burningExcessA 1 = 1`, and height `0`. -/
theorem triangleSandpileGraph_treeSandpile_chain :
    triangleChainTree.treeDist (some 0) = 1 ∧
      triangleChainTree.treeDist (some 1) = 2 ∧
      triangleChainTree.burningExcessA 1 = 1 ∧
      (triangleSandpileGraph.treeSandpile triangleSandpileGraph.defaultDartOrder
        triangleChainTree).1 = ![1, 0] := by
  have hd0 : triangleChainTree.treeDist (some 0) = 1 := by
    rw [SandpileGraph.RootedSpanningTree.treeDist_some]; simp [triangleChainTree]
  have hd1 : triangleChainTree.treeDist (some 1) = 2 := by
    rw [SandpileGraph.RootedSpanningTree.treeDist_some,
      show (triangleChainTree.firstDart 1).1 = some 0 from rfl, hd0]
  have htd : ∀ u : Option (Fin 2), triangleChainTree.treeDist u =
      match u with | none => 0 | some 0 => 1 | some 1 => 2 := fun u ↦ by
    cases u with | none => simp | some i => fin_cases i; (· exact hd0); (· exact hd1)
  have hexA : ∀ i : Fin 2, triangleChainTree.burningExcessA i = if i = 0 then 0 else 1 :=
    fun i ↦ by
      fin_cases i <;>
        (rw [SandpileGraph.RootedSpanningTree.burningExcessA_def]; simp_rw [htd]; decide)
  have hexB : ∀ i : Fin 2,
      triangleChainTree.burningExcessB triangleSandpileGraph.defaultDartOrder i = 0 := fun i ↦ by
    fin_cases i <;>
      (rw [SandpileGraph.RootedSpanningTree.burningExcessB_def]; simp_rw [htd]; decide)
  refine ⟨hd0, hd1, hexA 1, ?_⟩
  ext i; fin_cases i <;> simp [SandpileGraph.treeSandpile_val_apply, hexA, hexB]
end Fin2Benchmark
end PaperLib.ProbabilityTheory
