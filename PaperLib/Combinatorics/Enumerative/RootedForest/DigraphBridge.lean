module

public import PaperLib.Combinatorics.Digraph.RootedForest
public import PaperLib.Combinatorics.Enumerative.RootedForest.Basic

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Digraph Bridge for Non-Planar Rooted Trees

This module bridges isomorphism classes of non-planar `Ω`-decorated rooted trees
(`PaperLib.RootedForest.Tree Ω`) from `PaperLib.Combinatorics.Enumerative.RootedForest.Basic` to
concrete finite decorated digraph arborescences (`Digraph.IsRootedTree` from
`PaperLib.Combinatorics.Digraph.RootedForest`):
1. **Digraph rooted-tree helpers and grafting**: canonical root API
   (`PaperLib.Digraph.IsRootedTree.root`), reachable subtree induction
   (`PaperLib.Digraph.subtreeSet`, `PaperLib.Digraph.IsRootedTree.isRootedTree_induce_subtreeSet`),
   disjoint child subtrees, and concrete grafting `PaperLib.Digraph.graftDigraph` preserving
   `Digraph.IsRootedTree`.
2. **Concrete decorated digraph trees (`PaperLib.RootedForest.DigraphTree`)**: label-preserving
   isomorphisms `PaperLib.RootedForest.DigraphTree.Iso`, reindexing, subtree restriction, canonical
   class extraction `PaperLib.RootedForest.DigraphTree.toTree`, grafting
   `PaperLib.RootedForest.DigraphTree.graft`, explicit finite digraph realizations
   `PaperLib.OrderedTree.toDigraphTree` and `PaperLib.RootedForest.Tree.toDigraphTree`, round-trip
   recovery `PaperLib.RootedForest.Tree.toTree_toDigraphTree`, and the isomorphism classification
   theorem `PaperLib.RootedForest.DigraphTree.nonempty_iso_iff_toTree_eq`.

## Main definitions

- `PaperLib.Digraph.IsRootedTree.root`, `PaperLib.Digraph.subtreeSet`,
  `PaperLib.Digraph.graftDigraph`: canonical root, reachable subtree set, and concrete grafting
  on rooted-tree digraphs.
- `PaperLib.RootedForest.DigraphTree`, `PaperLib.RootedForest.DigraphTree.Iso`,
  `PaperLib.RootedForest.DigraphTree.reindex`, `PaperLib.RootedForest.DigraphTree.subtree`,
  `PaperLib.RootedForest.DigraphTree.outNeighborsFinset`,
  `PaperLib.RootedForest.DigraphTree.subtreeToTree`, `PaperLib.RootedForest.DigraphTree.toTree`,
  `PaperLib.RootedForest.DigraphTree.graft`: concrete finite decorated digraph trees, isomorphisms,
  canonical class extraction, and grafting.
- `PaperLib.OrderedTree.toDigraphTree`, `PaperLib.RootedForest.Tree.toDigraphTree`: concrete
  finite digraph realizations of ordered and non-planar rooted trees.

## Main results

- `PaperLib.Digraph.Iso.isRootedTree_iff`,
  `PaperLib.Digraph.IsRootedTree.isRootedTree_induce_subtreeSet`,
  `PaperLib.Digraph.IsRootedTree.disjoint_subtreeSet_of_adj_ne`,
  `PaperLib.Digraph.graftDigraph_isRootedTree`: invariance, subtree restriction, child-subtree
  disjointness, and grafting closure for rooted-tree digraphs.
- `PaperLib.RootedForest.DigraphTree.Iso.toTree_eq`,
  `PaperLib.RootedForest.DigraphTree.toTree_graft`, `PaperLib.OrderedTree.toTree_toDigraphTree`,
  `PaperLib.RootedForest.Tree.toTree_toDigraphTree`: isomorphism invariance, grafting equivariance,
  and round-trip recovery.
- `PaperLib.RootedForest.DigraphTree.nonempty_iso_iff_toTree_eq`: isomorphism classification of
  concrete decorated digraph trees by `PaperLib.RootedForest.Tree Ω`.

## References

- François Bergeron, Gilbert Labelle, and Pierre Leroux, *Combinatorial Species and Tree-like
  Structures*, Cambridge University Press (1997), DOI: `10.1017/cbo9781107325913`.
- Gary Chartrand, Linda Lesniak, and Ping Zhang, *Graphs & Digraphs*, CRC Press (2015),
  DOI: `10.1201/b19731`.
- Alain Connes and Dirk Kreimer, *Hopf Algebras, Renormalization and Noncommutative Geometry*,
  Communications in Mathematical Physics (1998), DOI: `10.1007/s002200050499`.
- Richard Otter, *The Number of Trees*, Annals of Mathematics (1948), DOI: `10.2307/1969046`.
- Tianjie Zhang, Xing Gao, and Li Guo, *Hopf algebras of rooted forests, cocycles, and free
  Rota-Baxter algebras*, Journal of Mathematical Physics (2016), DOI: `10.1063/1.4963727`.
-/

public section
open Finset Function Relation

namespace PaperLib

/-! ### 1. Concrete `Digraph` Rooted-Tree Subtrees and Grafting -/

namespace Digraph
open _root_.Digraph
variable {V : Type*}

/-- Digraph isomorphisms preserve and reflect the rooted-tree predicate `Digraph.IsRootedTree`. -/
theorem Iso.isRootedTree_iff {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsRootedTree ↔ E.IsRootedTree := by
  let gIso : D.toSimpleGraphInclusive ≃g E.toSimpleGraphInclusive :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := fun {u v} ↦ by
        simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
        exact and_congr φ.toEquiv.injective.ne_iff (or_congr φ.map_rel_iff φ.map_rel_iff) }
  rw [_root_.Digraph.isRootedTree_iff (D := D), _root_.Digraph.isRootedTree_iff (D := E),
    isOrientedTree_iff (D := D), isOrientedTree_iff (D := E), φ.isOriented_iff, gIso.isTree_iff]
  refine and_congr_right fun _ ↦ ⟨fun h w x₁ hx₁ x₂ hx₂ ↦ ?_, fun h v u₁ hu₁ u₂ hu₂ ↦ ?_⟩
  · obtain ⟨u₁, rfl⟩ := φ.surjective x₁; obtain ⟨u₂, rfl⟩ := φ.surjective x₂
    obtain ⟨v, rfl⟩ := φ.surjective w
    exact congrArg φ (h v (φ.map_rel_iff.mp hx₁) (φ.map_rel_iff.mp hx₂))
  · exact φ.injective (h (φ v) (φ.map_rel_iff.mpr hu₁) (φ.map_rel_iff.mpr hu₂))

/-- Canonical unique root of a finite nonempty rooted-tree digraph. -/
noncomputable def IsRootedTree.root [Finite V] [Nonempty V] {D : Digraph V}
    (h : D.IsRootedTree) : V := Classical.choose h.existsUnique_root

/-- The canonical root of a finite nonempty rooted-tree digraph is a source. -/
theorem IsRootedTree.isSource_root [Finite V] [Nonempty V] {D : Digraph V}
    (h : D.IsRootedTree) : D.IsSource (IsRootedTree.root h) :=
  (Classical.choose_spec h.existsUnique_root).1.1

/-- Every vertex is reachable from the canonical root along directed arcs. -/
theorem IsRootedTree.reflTransGen_root [Finite V] [Nonempty V] {D : Digraph V}
    (h : D.IsRootedTree) (v : V) : ReflTransGen D.Adj (IsRootedTree.root h) v :=
  (Classical.choose_spec h.existsUnique_root).1.2 v

/-- Any source in a finite nonempty rooted-tree digraph equals its canonical root. -/
theorem IsRootedTree.eq_root_of_isSource [Finite V] [Nonempty V] {D : Digraph V}
    (h : D.IsRootedTree) {s : V} (hs : D.IsSource s) : s = IsRootedTree.root h := by
  have hr : D.IsSource (IsRootedTree.root h) ∧ ∀ v, ReflTransGen D.Adj (IsRootedTree.root h) v :=
    (Classical.choose_spec h.existsUnique_root).1
  rcases reflTransGen_iff_eq_or_transGen.mp (hr.2 s) with hEq | hpos
  · exact hEq
  · obtain ⟨u, _, hus⟩ := TransGen.tail'_iff.mp hpos; exact (hs u hus).elim

/-- Digraph isomorphisms between finite nonempty rooted trees preserve the canonical root. -/
theorem Iso.map_root {W : Type*} [Finite V] [Nonempty V] [Finite W] [Nonempty W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (hD : D.IsRootedTree) (hE : E.IsRootedTree) :
    φ (IsRootedTree.root hD) = IsRootedTree.root hE :=
  IsRootedTree.eq_root_of_isSource hE (φ.isSource_iff.mpr (IsRootedTree.isSource_root hD))

/-- Set of vertices reachable from `u` along directed paths in `D`. -/
def subtreeSet (D : Digraph V) (u : V) : Set V := {v : V | ReflTransGen D.Adj u v}

/-- Definitional characterization of `PaperLib.Digraph.subtreeSet`. -/
theorem subtreeSet_def (D : Digraph V) (u : V) :
    subtreeSet D u = {v : V | ReflTransGen D.Adj u v} := by rfl

@[simp, grind =] theorem mem_subtreeSet_iff {D : Digraph V} {u v : V} :
    v ∈ subtreeSet D u ↔ ReflTransGen D.Adj u v := by rfl

/-- Every vertex belongs to its own reachable subtree set `subtreeSet D u`. -/
theorem self_mem_subtreeSet (D : Digraph V) (u : V) : u ∈ subtreeSet D u :=
  ReflTransGen.refl

/-- Every reachable subtree set `subtreeSet D u` is canonically nonempty via `u`. -/
instance instNonemptySubtreeSet (D : Digraph V) (u : V) : Nonempty (subtreeSet D u) :=
  ⟨⟨u, self_mem_subtreeSet D u⟩⟩

private theorem reflTransGen_induce_subtreeSet {D : Digraph V} {u v : V}
    (hv : ReflTransGen D.Adj u v) :
    ReflTransGen (D.induce (subtreeSet D u)).Adj ⟨u, self_mem_subtreeSet D u⟩ ⟨v, hv⟩ := by
  induction hv with | refl => exact .refl | @tail _ _ _ hwz ih => exact ih.tail (induce_adj.mpr hwz)

private theorem reachable_toSimpleGraphInclusive_of_reflTransGen {E : Digraph V}
    (hloop : E.IsLoopless) {a b : V} (hab : ReflTransGen E.Adj a b) :
    E.toSimpleGraphInclusive.Reachable a b := by
  induction hab with
  | refl => exact SimpleGraph.Reachable.refl a
  | @tail _ _ _ hxy ih =>
    exact ih.trans (SimpleGraph.Adj.reachable ⟨hloop.ne_of_adj hxy, .inl hxy⟩)

/-- Inducing a rooted-tree digraph on the descendant set `subtreeSet D u` produces a rooted tree.
-/
theorem IsRootedTree.isRootedTree_induce_subtreeSet {D : Digraph V} (h : D.IsRootedTree) (u : V) :
    (D.induce (subtreeSet D u)).IsRootedTree := by
  have hori : (D.induce (subtreeSet D u)).IsOriented := h.isRootedForest.isOriented.induce _
  have hconn : (D.induce (subtreeSet D u)).toSimpleGraphInclusive.Connected := ⟨fun x y ↦
    (reachable_toSimpleGraphInclusive_of_reflTransGen hori.isLoopless
      (reflTransGen_induce_subtreeSet x.2)).symm.trans
      (reachable_toSimpleGraphInclusive_of_reflTransGen hori.isLoopless
        (reflTransGen_induce_subtreeSet y.2))⟩
  have hacyc : (D.induce (subtreeSet D u)).toSimpleGraphInclusive.IsAcyclic := by
    have hincl : (D.induce (subtreeSet D u)).toSimpleGraphInclusive ≤
        D.toSimpleGraphInclusive.comap Subtype.val := fun x y hxy ↦ by
      simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, induce_adj] at hxy
      exact ⟨Subtype.ext_iff.not.mp hxy.1, hxy.2⟩
    exact (h.isOrientedTree.2.isAcyclic.of_comap ⟨Subtype.val, Subtype.val_injective⟩).anti hincl
  refine ⟨⟨hori, ⟨hconn, hacyc⟩⟩, fun v _ h₁ _ h₂ ↦
    Subtype.ext (h.isRootedForest.eq_of_adj_right (induce_adj.mp h₁) (induce_adj.mp h₂))⟩

/-- The root `u` is a source of `D.induce (subtreeSet D u)`. -/
theorem IsRootedTree.isSource_induce_subtreeSet {D : Digraph V} (h : D.IsRootedTree) (u : V) :
    (D.induce (subtreeSet D u)).IsSource ⟨u, self_mem_subtreeSet D u⟩ := fun x hx ↦
  h.isAcyclic u (TransGen.tail' x.2 (induce_adj.mp hx))

/-- In a finite rooted tree, the root of `D.induce (subtreeSet D u)` is `⟨u, _⟩`. -/
theorem IsRootedTree.root_induce_subtreeSet [Finite V] {D : Digraph V} (h : D.IsRootedTree)
    (u : V) :
    IsRootedTree.root (IsRootedTree.isRootedTree_induce_subtreeSet h u) =
      ⟨u, self_mem_subtreeSet D u⟩ :=
  (IsRootedTree.eq_root_of_isSource (IsRootedTree.isRootedTree_induce_subtreeSet h u)
    (IsRootedTree.isSource_induce_subtreeSet h u)).symm

/-- In any rooted tree, any two ancestors of a common vertex are comparable under reachability. -/
theorem IsRootedTree.comparable_of_reflTransGen_right {D : Digraph V} (h : D.IsRootedTree)
    {x y z : V} (hxz : ReflTransGen D.Adj x z) (hyz : ReflTransGen D.Adj y z) :
    ReflTransGen D.Adj x y ∨ ReflTransGen D.Adj y x := by
  induction hxz generalizing y with
  | refl => exact .inr hyz
  | @tail _ _ hxw hwz ih =>
    cases hyz with
    | refl => exact .inl (hxw.tail hwz)
    | @tail _ _ hyw hw'z => rw [h.isRootedForest.eq_of_adj_right hw'z hwz] at hyw; exact ih hyw

/-- Distinct direct children of `u` in a rooted tree have disjoint descendant subtrees. -/
theorem IsRootedTree.disjoint_subtreeSet_of_adj_ne {D : Digraph V} (h : D.IsRootedTree)
    {u c₁ c₂ : V} (hc₁ : D.Adj u c₁) (hc₂ : D.Adj u c₂) (hne : c₁ ≠ c₂) :
    Disjoint (subtreeSet D c₁) (subtreeSet D c₂) := by
  rw [Set.disjoint_left]; intro v hv₁ hv₂
  rcases IsRootedTree.comparable_of_reflTransGen_right h hv₁ hv₂ with h12 | h21
  · rcases reflTransGen_iff_eq_or_transGen.mp h12 with rfl | hpos
    · exact hne rfl
    · obtain ⟨p, hcp, hpc₂⟩ := TransGen.tail'_iff.mp hpos
      rw [h.isRootedForest.eq_of_adj_right hpc₂ hc₂] at hcp
      exact h.isAcyclic u (TransGen.head' hc₁ hcp)
  · rcases reflTransGen_iff_eq_or_transGen.mp h21 with rfl | hpos
    · exact hne rfl
    · obtain ⟨p, hcp, hpc₁⟩ := TransGen.tail'_iff.mp hpos
      rw [h.isRootedForest.eq_of_adj_right hpc₁ hc₁] at hcp
      exact h.isAcyclic u (TransGen.head' hc₂ hcp)

/-- Every strict descendant of `u` belongs to the subtree of a unique direct child of `u`. -/
theorem IsRootedTree.mem_subtreeSet_ne_iff {D : Digraph V} (h : D.IsRootedTree) {u v : V} :
    v ∈ subtreeSet D u ∧ v ≠ u ↔ ∃! c : V, D.Adj u c ∧ v ∈ subtreeSet D c := by
  constructor
  · rintro ⟨hv, hne⟩
    rcases ReflTransGen.cases_head hv with rfl | ⟨c, huc, hcv⟩
    · exact (hne rfl).elim
    · refine ⟨c, ⟨huc, hcv⟩, fun c' ⟨huc', hc'v⟩ ↦ ?_⟩
      by_contra hne'
      exact Set.disjoint_left.mp
        (IsRootedTree.disjoint_subtreeSet_of_adj_ne h huc' huc hne') hc'v hcv
  · rintro ⟨c, ⟨huc, hcv⟩, -⟩
    exact ⟨ReflTransGen.head huc hcv, fun hEq ↦ h.isAcyclic u (TransGen.head' huc (hEq ▸ hcv))⟩

/-- For any arc `(u, c)` in a rooted tree, `subtreeSet D c` is a strict subset of `subtreeSet D u`.
-/
theorem IsRootedTree.subtreeSet_ssubset_of_adj {D : Digraph V} (h : D.IsRootedTree) {u c : V}
    (huc : D.Adj u c) : subtreeSet D c ⊂ subtreeSet D u :=
  ⟨fun _ hv ↦ ReflTransGen.head huc hv,
    fun hsub ↦ h.isAcyclic u (TransGen.head' huc (hsub (self_mem_subtreeSet D u)))⟩

/-- Disjoint union of digraphs `D i` with a fresh root `none` having outgoing arcs to `r i`. -/
def graftDigraph {ι : Type*} {V : ι → Type*} (r : ∀ i, V i) (D : ∀ i, Digraph (V i)) :
    Digraph (Option (Σ i, V i)) where
  Adj x y := match x, y with
    | none, some ⟨j, w⟩ => w = r j
    | some ⟨i, u⟩, some ⟨j, w⟩ => ∃ h : i = j, (D i).Adj u (h ▸ w)
    | _, _ => False

/-- No vertex in `PaperLib.Digraph.graftDigraph r D` has an arc into the fresh root `none`. -/
theorem graftDigraph_not_adj_none {ι : Type*} {V : ι → Type*}
    (r : ∀ i, V i) (D : ∀ i, Digraph (V i)) (x : Option (Σ i, V i)) :
    ¬ (graftDigraph r D).Adj x none := by cases x <;> exact id

@[simp] theorem graftDigraph_adj_none_some {ι : Type*} {V : ι → Type*}
    (r : ∀ i, V i) (D : ∀ i, Digraph (V i)) (j : ι) (w : V j) :
    (graftDigraph r D).Adj none (some ⟨j, w⟩) ↔ w = r j := by rfl

theorem graftDigraph_adj_some_some {ι : Type*} {V : ι → Type*}
    (r : ∀ i, V i) (D : ∀ i, Digraph (V i)) (i j : ι) (u : V i) (w : V j) :
    (graftDigraph r D).Adj (some ⟨i, u⟩) (some ⟨j, w⟩) ↔ ∃ h : i = j, (D i).Adj u (h ▸ w) := by rfl

private theorem graftDigraph_reachable {ι : Type*} {V : ι → Type*}
    (r : ∀ i, V i) (D : ∀ i, Digraph (V i)) (hloop : ∀ i, (D i).IsLoopless) (i : ι)
    {u v : V i} (huv : ReflTransGen (D i).Adj u v) :
    (graftDigraph r D).toSimpleGraphInclusive.Reachable (some ⟨i, u⟩) (some ⟨i, v⟩) := by
  induction huv with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail _ _ _ hxy ih =>
    exact ih.trans (SimpleGraph.Adj.reachable ⟨by simp [(hloop i).ne_of_adj hxy], .inl ⟨rfl, hxy⟩⟩)

/-- Grafting rooted trees with roots `r i` yields a rooted tree rooted at `none`. -/
theorem graftDigraph_isRootedTree {ι : Type*} [Finite ι] {V : ι → Type*}
    [∀ i, Finite (V i)] (r : ∀ i, V i) (D : ∀ i, Digraph (V i))
    (hD : ∀ i, (D i).IsRootedTree) (hr : ∀ i, (D i).IsSource (r i))
    (hreach : ∀ i v, ReflTransGen (D i).Adj (r i) v) :
    (graftDigraph r D).IsRootedTree := by
  classical
  let G := graftDigraph r D
  have hori : G.IsOriented := by
    rintro (_ | ⟨i, u⟩) (_ | ⟨j, w⟩) h₁ h₂
    · exact graftDigraph_not_adj_none r D _ h₁
    · exact graftDigraph_not_adj_none r D _ h₂
    · exact graftDigraph_not_adj_none r D _ h₁
    · obtain ⟨rfl, ha⟩ := h₁; obtain ⟨hji, hb⟩ := h₂
      have : hji = rfl := Subsingleton.elim _ _; subst this
      exact (hD i).isRootedForest.isOriented ha hb
  have hsub : ∀ y : Option (Σ i, V i), (G.inNeighborSet y).Subsingleton := by
    rintro (_ | ⟨j, w⟩) x₁ hx₁ x₂ hx₂
    · exact (graftDigraph_not_adj_none r D x₁ hx₁).elim
    · rcases x₁ with _ | ⟨i₁, u₁⟩ <;> rcases x₂ with _ | ⟨i₂, u₂⟩
      · rfl
      · obtain rfl : w = r j := hx₁; obtain ⟨rfl, hu₂⟩ := hx₂; exact (hr i₂ u₂ hu₂).elim
      · obtain rfl : w = r j := hx₂; obtain ⟨rfl, hu₁⟩ := hx₁; exact (hr i₁ u₁ hu₁).elim
      · obtain ⟨rfl, hu₁⟩ := hx₁; obtain ⟨rfl, hu₂⟩ := hx₂
        congr 2; exact (hD _).isRootedForest.eq_of_adj_right hu₁ hu₂
  have hconn : G.toSimpleGraphInclusive.Connected := ⟨fun x y ↦ by
    have h0 : ∀ z, G.toSimpleGraphInclusive.Reachable none z := by
      rintro (_ | ⟨i, v⟩)
      · exact SimpleGraph.Reachable.refl none
      · have hadj : G.toSimpleGraphInclusive.Adj none (some ⟨i, r i⟩) :=
          (SimpleGraph.fromRel_adj _ _ _).mpr ⟨(Option.some_ne_none _).symm, .inl rfl⟩
        exact (SimpleGraph.Adj.reachable hadj).trans (graftDigraph_reachable r D
          (fun k ↦ (hD k).isRootedForest.isOriented.isLoopless) i (hreach i v))
    exact (h0 x).symm.trans (h0 y)⟩
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : ∀ i, Fintype (V i) := fun i ↦ Fintype.ofFinite (V i)
  have hdeg0 : G.inDegree none = 0 := inDegree_eq_zero_iff.mpr (graftDigraph_not_adj_none r D)
  have hdeg1 : ∀ p : (Σ i, V i), G.inDegree (some p) = 1 := fun ⟨i, v⟩ ↦ by
    have hex : ∃ u, G.Adj u (some ⟨i, v⟩) := by
      by_cases hv : v = r i
      · subst hv; exact ⟨none, rfl⟩
      · obtain ⟨u, _, huv⟩ := TransGen.tail'_iff.mp
          ((reflTransGen_iff_eq_or_transGen.mp (hreach i v)).resolve_left hv)
        exact ⟨some ⟨i, u⟩, ⟨rfl, huv⟩⟩
    obtain ⟨u, hu⟩ := hex; rw [inDegree_def, Set.ncard_eq_one]
    exact ⟨u, Set.Subset.antisymm (fun x hx ↦ hsub _ hx hu) (Set.singleton_subset_iff.mpr hu)⟩
  have harc : G.arcCount + 1 = Fintype.card (Option (Σ i, V i)) := by
    rw [← G.sum_inDegree_eq_arcCount, Fintype.sum_option, hdeg0, zero_add]
    simp only [hdeg1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_option]
  have hcard : Nat.card G.toSimpleGraphInclusive.edgeSet + 1 = Nat.card (Option (Σ i, V i)) := by
    have hor : G.IsOrientationOf G.toSimpleGraphInclusive := ⟨hori, rfl⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      ← hor.arcCount_eq_card_edgeFinset]; exact harc
  exact ⟨⟨hori, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩⟩, hsub⟩

end Digraph

/-! ### 2. Decorated Digraph Trees `PaperLib.RootedForest.DigraphTree` and Classification -/

namespace RootedForest

/-- Concrete `Ω`-decorated finite rooted tree realized as a finite nonempty vertex type `V`, a
digraph `digraph : Digraph V` satisfying `Digraph.IsRootedTree`, and a vertex decoration
`label : V → Ω`. -/
@[ext] structure DigraphTree (Ω V : Type*) [Finite V] [Nonempty V] where
  /-- Underlying directed graph on `V`. -/
  digraph : _root_.Digraph V
  /-- Proof that `digraph` is a rooted tree (arborescence). -/
  isRootedTree : digraph.IsRootedTree
  /-- Vertex decoration map into `Ω`. -/
  label : V → Ω

namespace DigraphTree

/-- Label-preserving digraph isomorphism between two concrete decorated digraph rooted trees. -/
structure Iso {Ω V W : Type*} [Finite V] [Nonempty V] [Finite W] [Nonempty W]
    (T₁ : DigraphTree Ω V) (T₂ : DigraphTree Ω W) where
  /-- Underlying digraph isomorphism `T₁.digraph.Iso T₂.digraph`. -/
  toIso : T₁.digraph.Iso T₂.digraph
  /-- Compatibility with vertex decorations. -/
  label_map : ∀ v : V, T₂.label (toIso v) = T₁.label v

/-- View a `PaperLib.RootedForest.DigraphTree.Iso` as a vertex map `V → W`. -/
instance instCoeFunIso {Ω V W : Type*} [Finite V] [Nonempty V] [Finite W] [Nonempty W]
    (T₁ : DigraphTree Ω V) (T₂ : DigraphTree Ω W) :
    CoeFun (T₁.Iso T₂) (fun _ ↦ V → W) where coe φ := φ.toIso

/-- Extensionality for `PaperLib.RootedForest.DigraphTree.Iso`: two isomorphisms are equal iff they
agree pointwise on vertices. -/
@[ext] theorem Iso.ext {Ω V W : Type*} [Finite V] [Nonempty V] [Finite W] [Nonempty W]
    {T₁ : DigraphTree Ω V} {T₂ : DigraphTree Ω W}
    {φ₁ φ₂ : T₁.Iso T₂} (h : ∀ v : V, φ₁ v = φ₂ v) : φ₁ = φ₂ := by
  cases φ₁; cases φ₂; have hi : _ = _ := RelIso.ext h; subst hi; rfl

/-- Identity isomorphism on a `PaperLib.RootedForest.DigraphTree`. -/
def Iso.refl {Ω V : Type*} [Finite V] [Nonempty V] (T : DigraphTree Ω V) : T.Iso T where
  toIso := RelIso.refl T.digraph.Adj
  label_map _ := rfl

/-- Inverse of a `PaperLib.RootedForest.DigraphTree.Iso`. -/
def Iso.symm {Ω V W : Type*} [Finite V] [Nonempty V] [Finite W] [Nonempty W]
    {T₁ : DigraphTree Ω V} {T₂ : DigraphTree Ω W} (φ : T₁.Iso T₂) : T₂.Iso T₁ where
  toIso := φ.toIso.symm
  label_map w := by
    have h := φ.label_map (φ.toIso.symm w); rw [φ.toIso.apply_symm_apply] at h; exact h.symm

/-- Composition of `PaperLib.RootedForest.DigraphTree.Iso`s. -/
def Iso.trans {Ω U V W : Type*} [Finite U] [Nonempty U] [Finite V] [Nonempty V]
    [Finite W] [Nonempty W] {T₁ : DigraphTree Ω U} {T₂ : DigraphTree Ω V}
    {T₃ : DigraphTree Ω W} (φ : T₁.Iso T₂) (ψ : T₂.Iso T₃) : T₁.Iso T₃ where
  toIso := φ.toIso.trans ψ.toIso
  label_map u := by
    change T₃.label (ψ.toIso (φ.toIso u)) = T₁.label u; rw [ψ.label_map, φ.label_map]

/-- Transport a `PaperLib.RootedForest.DigraphTree Ω V` along a vertex bijection `e : V ≃ W`. -/
def reindex {Ω V W : Type*} [Finite V] [Nonempty V] [Finite W] [Nonempty W]
    (T : DigraphTree Ω V) (e : V ≃ W) : DigraphTree Ω W where
  digraph := ⟨fun x y ↦ T.digraph.Adj (e.symm x) (e.symm y)⟩
  isRootedTree :=
    let φ : T.digraph.Iso ⟨fun x y ↦ T.digraph.Adj (e.symm x) (e.symm y)⟩ :=
      { toEquiv := e, map_rel_iff' := by intro u v; simp }
    (Digraph.Iso.isRootedTree_iff φ).mp T.isRootedTree
  label w := T.label (e.symm w)

@[simp] theorem reindex_adj {Ω V W : Type*} [Finite V] [Nonempty V] [Finite W] [Nonempty W]
    (T : DigraphTree Ω V) (e : V ≃ W) (x y : W) :
    (T.reindex e).digraph.Adj x y ↔ T.digraph.Adj (e.symm x) (e.symm y) := by rfl

@[simp] theorem reindex_label {Ω V W : Type*} [Finite V] [Nonempty V] [Finite W] [Nonempty W]
    (T : DigraphTree Ω V) (e : V ≃ W) (w : W) :
    (T.reindex e).label w = T.label (e.symm w) := by rfl

/-- Canonical isomorphism between `T` and `T.reindex e`. -/
def reindexIso {Ω V W : Type*} [Finite V] [Nonempty V] [Finite W] [Nonempty W]
    (T : DigraphTree Ω V) (e : V ≃ W) : T.Iso (T.reindex e) where
  toIso := { toEquiv := e, map_rel_iff' := by intro u v; simp }
  label_map v := by dsimp; simp

@[simp] theorem reindexIso_apply {Ω V W : Type*} [Finite V] [Nonempty V] [Finite W] [Nonempty W]
    (T : DigraphTree Ω V) (e : V ≃ W) (v : V) : T.reindexIso e v = e v := by rfl

/-- Induced decorated subtree rooted at vertex `u : V`. -/
def subtree {Ω V : Type*} [Finite V] [Nonempty V] (T : DigraphTree Ω V) (u : V) :
    DigraphTree Ω (Digraph.subtreeSet T.digraph u) where
  digraph := T.digraph.induce (Digraph.subtreeSet T.digraph u)
  isRootedTree := Digraph.IsRootedTree.isRootedTree_induce_subtreeSet T.isRootedTree u
  label x := T.label x.1

@[simp] theorem subtree_adj {Ω V : Type*} [Finite V] [Nonempty V] (T : DigraphTree Ω V)
    (u : V) (x y : Digraph.subtreeSet T.digraph u) :
    (T.subtree u).digraph.Adj x y ↔ T.digraph.Adj x.1 y.1 := by
  exact _root_.Digraph.induce_adj

@[simp] theorem subtree_label {Ω V : Type*} [Finite V] [Nonempty V] (T : DigraphTree Ω V)
    (u : V) (x : Digraph.subtreeSet T.digraph u) : (T.subtree u).label x = T.label x.1 := by rfl

/-- Finite set of direct out-neighbors of `u` in `D`. -/
noncomputable def outNeighborsFinset {V : Type*} [Finite V] (D : _root_.Digraph V) (u : V) :
    Finset V :=
  (Set.toFinite {c : V | D.Adj u c}).toFinset

/-- Membership characterization for `PaperLib.RootedForest.DigraphTree.outNeighborsFinset`. -/
theorem mem_outNeighborsFinset_iff {V : Type*} [Finite V] {D : _root_.Digraph V} {u c : V} :
    c ∈ outNeighborsFinset D u ↔ D.Adj u c := by
  exact Set.Finite.mem_toFinset _

/-- Recursively extract the `PaperLib.RootedForest.Tree Ω` isomorphism class of the subtree rooted
at `u`. -/
noncomputable def subtreeToTree {Ω V : Type*} [Finite V]
    (D : _root_.Digraph V) (hD : D.IsRootedTree) (label : V → Ω) (u : V) : Tree Ω :=
  Tree.bPlus (label u)
    ((outNeighborsFinset D u).val.attach.map fun c ↦ subtreeToTree D hD label c.1)
termination_by (Digraph.subtreeSet D u).ncard
decreasing_by
  exact Set.ncard_lt_ncard
    (Digraph.IsRootedTree.subtreeSet_ssubset_of_adj hD (mem_outNeighborsFinset_iff.mp c.2))
    (Set.toFinite _)

/-- Recursive unfolding equation for `PaperLib.RootedForest.DigraphTree.subtreeToTree`. -/
theorem subtreeToTree_eq {Ω V : Type*} [Finite V]
    (D : _root_.Digraph V) (hD : D.IsRootedTree) (label : V → Ω) (u : V) :
    subtreeToTree D hD label u =
      Tree.bPlus (label u) ((outNeighborsFinset D u).val.map (subtreeToTree D hD label)) := by
  rw [subtreeToTree]; congr 1
  exact Multiset.attach_map_val' (outNeighborsFinset D u).val (subtreeToTree D hD label)

/-- Embedding invariance for `PaperLib.RootedForest.DigraphTree.subtreeToTree` along an injection
preserving vertex labels and exact out-neighbor fibers. -/
theorem subtreeToTree_eq_of_inj {Ω V W : Type*} [Finite V] [Finite W]
    {D : _root_.Digraph V} {E : _root_.Digraph W} (hD : D.IsRootedTree) (hE : E.IsRootedTree)
    (l₁ : V → Ω) (l₂ : W → Ω) (f : V ↪ W) (hl : ∀ v, l₂ (f v) = l₁ v)
    (hadj : ∀ u w, E.Adj (f u) w ↔ ∃ v, D.Adj u v ∧ f v = w) (u : V) :
    subtreeToTree D hD l₁ u = subtreeToTree E hE l₂ (f u) := by
  induction hn : (Digraph.subtreeSet D u).ncard using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    rw [subtreeToTree_eq, subtreeToTree_eq, hl u]; congr 1
    have himg : (outNeighborsFinset D u).map f = outNeighborsFinset E (f u) := by
      ext w; simp only [Finset.mem_map, mem_outNeighborsFinset_iff, hadj]
    rw [← himg, Finset.map_val, Multiset.map_map]
    refine Multiset.map_congr rfl fun c hc ↦ ?_
    have hlt : (Digraph.subtreeSet D c).ncard < n := hn ▸ Set.ncard_lt_ncard
      (Digraph.IsRootedTree.subtreeSet_ssubset_of_adj hD (mem_outNeighborsFinset_iff.mp hc))
      (Set.toFinite _)
    exact ih _ hlt c rfl

/-- Canonical non-planar rooted tree isomorphism class `PaperLib.RootedForest.Tree Ω` associated to
a finite decorated digraph rooted tree `T`. -/
noncomputable def toTree {Ω V : Type*} [Finite V] [Nonempty V] (T : DigraphTree Ω V) : Tree Ω :=
  subtreeToTree T.digraph T.isRootedTree T.label (Digraph.IsRootedTree.root T.isRootedTree)

/-- Definitional characterization of `PaperLib.RootedForest.DigraphTree.toTree`. -/
theorem toTree_def {Ω V : Type*} [Finite V] [Nonempty V] (T : DigraphTree Ω V) :
    T.toTree =
      subtreeToTree T.digraph T.isRootedTree T.label (Digraph.IsRootedTree.root T.isRootedTree) :=
  by rfl

/-- `toTree` of a `Subsingleton` digraph tree is the single-vertex tree `Tree.bPlus _ 0`. -/
theorem toTree_subsingleton {Ω V : Type*} [Finite V] [Nonempty V] [Subsingleton V]
    (T : DigraphTree Ω V) :
    T.toTree = Tree.bPlus (T.label (Digraph.IsRootedTree.root T.isRootedTree)) 0 := by
  rw [toTree_def, subtreeToTree_eq]
  have hempty : outNeighborsFinset T.digraph (Digraph.IsRootedTree.root T.isRootedTree) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro c hc
    rw [mem_outNeighborsFinset_iff, Subsingleton.elim c (Digraph.IsRootedTree.root T.isRootedTree)]
      at hc
    exact T.isRootedTree.isRootedForest.isOriented.isLoopless _ hc
  rw [hempty]; rfl

/-- Non-planar rooted tree class of an induced subtree `T.subtree u`. -/
theorem subtree_toTree_eq {Ω V : Type*} [Finite V] [Nonempty V]
    (T : DigraphTree Ω V) (u : V) :
    (T.subtree u).toTree = subtreeToTree T.digraph T.isRootedTree T.label u := by
  rw [toTree_def]
  change subtreeToTree (T.digraph.induce (Digraph.subtreeSet T.digraph u))
    (Digraph.IsRootedTree.isRootedTree_induce_subtreeSet T.isRootedTree u) (fun x ↦ T.label x.1)
    (Digraph.IsRootedTree.root
      (Digraph.IsRootedTree.isRootedTree_induce_subtreeSet T.isRootedTree u)) = _
  rw [Digraph.IsRootedTree.root_induce_subtreeSet T.isRootedTree u]
  exact subtreeToTree_eq_of_inj
    (Digraph.IsRootedTree.isRootedTree_induce_subtreeSet T.isRootedTree u)
    T.isRootedTree (fun x ↦ T.label x.1) T.label ⟨Subtype.val, Subtype.val_injective⟩
    (fun _ ↦ rfl) (fun x y ↦ ⟨fun hxy ↦ ⟨⟨y, ReflTransGen.tail x.2 hxy⟩,
      _root_.Digraph.induce_adj.mpr hxy, rfl⟩,
      fun ⟨_, hxv, hvy⟩ ↦ hvy ▸ _root_.Digraph.induce_adj.mp hxv⟩)
    ⟨u, Digraph.self_mem_subtreeSet T.digraph u⟩

/-- Isomorphic decorated digraph rooted trees induce the same `PaperLib.RootedForest.Tree Ω`
class. -/
theorem Iso.toTree_eq {Ω V W : Type*} [Finite V] [Nonempty V] [Finite W] [Nonempty W]
    {T₁ : DigraphTree Ω V} {T₂ : DigraphTree Ω W} (φ : T₁.Iso T₂) : T₁.toTree = T₂.toTree := by
  rw [toTree_def, toTree_def, ← Digraph.Iso.map_root φ.toIso T₁.isRootedTree T₂.isRootedTree]
  exact subtreeToTree_eq_of_inj T₁.isRootedTree T₂.isRootedTree T₁.label T₂.label
    ⟨φ.toIso, φ.toIso.injective⟩ φ.label_map (fun u w ↦ by
      refine ⟨fun huw ↦ ?_, fun ⟨v, huv, hvw⟩ ↦ hvw ▸ φ.toIso.map_rel_iff.mpr huv⟩
      obtain ⟨v, rfl⟩ := φ.toIso.surjective w; exact ⟨v, φ.toIso.map_rel_iff.mp huw, rfl⟩)
    (Digraph.IsRootedTree.root T₁.isRootedTree)

@[simp] theorem toTree_reindex {Ω V W : Type*} [Finite V] [Nonempty V] [Finite W]
    [Nonempty W] (T : DigraphTree Ω V) (e : V ≃ W) : (T.reindex e).toTree = T.toTree :=
  (T.reindexIso e).toTree_eq.symm

/-- Graft a family of finite decorated digraph trees beneath a new root labelled `a`. -/
noncomputable def graft {Ω ι : Type*} [Finite ι] {V : ι → Type*}
    [∀ i, Finite (V i)] [∀ i, Nonempty (V i)] (a : Ω) (T : ∀ i : ι, DigraphTree Ω (V i)) :
    DigraphTree Ω (Option (Σ i, V i)) where
  digraph := Digraph.graftDigraph (fun i ↦ Digraph.IsRootedTree.root (T i).isRootedTree)
    (fun i ↦ (T i).digraph)
  isRootedTree := Digraph.graftDigraph_isRootedTree _ _ (fun i ↦ (T i).isRootedTree)
    (fun i ↦ Digraph.IsRootedTree.isSource_root (T i).isRootedTree)
    (fun i v ↦ Digraph.IsRootedTree.reflTransGen_root (T i).isRootedTree v)
  label | none => a | some ⟨i, u⟩ => (T i).label u

@[simp] theorem graft_digraph {Ω ι : Type*} [Finite ι] {V : ι → Type*}
    [∀ i, Finite (V i)] [∀ i, Nonempty (V i)] (a : Ω) (T : ∀ i : ι, DigraphTree Ω (V i)) :
    (graft a T).digraph =
      Digraph.graftDigraph (fun i ↦ Digraph.IsRootedTree.root (T i).isRootedTree)
        (fun i ↦ (T i).digraph) := by rfl

@[simp] theorem graft_label_none {Ω ι : Type*} [Finite ι] {V : ι → Type*}
    [∀ i, Finite (V i)] [∀ i, Nonempty (V i)] (a : Ω) (T : ∀ i : ι, DigraphTree Ω (V i)) :
    (graft a T).label none = a := by rfl

@[simp] theorem graft_label_some {Ω ι : Type*} [Finite ι] {V : ι → Type*}
    [∀ i, Finite (V i)] [∀ i, Nonempty (V i)] (a : Ω) (T : ∀ i : ι, DigraphTree Ω (V i))
    (i : ι) (u : V i) : (graft a T).label (some ⟨i, u⟩) = (T i).label u := by rfl

@[simp] theorem graft_root {Ω ι : Type*} [Finite ι] {V : ι → Type*}
    [∀ i, Finite (V i)] [∀ i, Nonempty (V i)] (a : Ω) (T : ∀ i : ι, DigraphTree Ω (V i)) :
    Digraph.IsRootedTree.root (graft a T).isRootedTree = none :=
  (Digraph.IsRootedTree.eq_root_of_isSource (graft a T).isRootedTree
    (fun x hx ↦ Digraph.graftDigraph_not_adj_none _ _ x hx)).symm

/-- Non-planar rooted tree class of `PaperLib.RootedForest.DigraphTree.graft a T`. -/
theorem toTree_graft {Ω ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, Finite (V i)] [∀ i, Nonempty (V i)] (a : Ω) (T : ∀ i : ι, DigraphTree Ω (V i)) :
    (graft a T).toTree = Tree.bPlus a (Finset.univ.val.map fun i ↦ (T i).toTree) := by
  let GT := graft a T
  rw [toTree_def, graft_root, subtreeToTree_eq]
  change Tree.bPlus a _ = _; congr 1
  let emb : ι ↪ Option (Σ i, V i) :=
    ⟨fun i ↦ some ⟨i, Digraph.IsRootedTree.root (T i).isRootedTree⟩,
      fun _ _ h ↦ congrArg Sigma.fst (Option.some.inj h)⟩
  have himg : Finset.univ.map emb = outNeighborsFinset GT.digraph none := by
    ext z; simp only [Finset.mem_map, Finset.mem_univ, true_and, mem_outNeighborsFinset_iff]
    constructor
    · rintro ⟨i, hEq⟩; dsimp only [emb] at hEq; subst hEq; rfl
    · intro hz; rcases z with _ | ⟨i, w⟩
      · exact (Digraph.graftDigraph_not_adj_none _ _ _ hz).elim
      · obtain rfl : w = Digraph.IsRootedTree.root (T i).isRootedTree := hz; exact ⟨i, rfl⟩
  rw [← himg, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ ↦ ?_
  let f : V i ↪ Option (Σ j, V j) :=
    ⟨fun c ↦ some ⟨i, c⟩, fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp (Option.some.inj h)).2⟩
  refine (subtreeToTree_eq_of_inj (T i).isRootedTree GT.isRootedTree
    (T i).label GT.label f (fun _ ↦ rfl) (fun u z ↦ ?_)
    (Digraph.IsRootedTree.root (T i).isRootedTree)).symm
  constructor
  · intro hgz; rcases z with _ | ⟨j, c⟩
    · exact (Digraph.graftDigraph_not_adj_none _ _ _ hgz).elim
    · obtain ⟨rfl, huc⟩ := hgz; exact ⟨c, huc, rfl⟩
  · rintro ⟨c, huc, rfl⟩; exact ⟨rfl, huc⟩

end DigraphTree
end RootedForest

namespace OrderedTree
open _root_.OrderedTree
open RootedForest (DigraphTree)

/-- Equivalence between `Fin (node a cs).nodeCount` and `Option (Σ i, Fin cs[i].nodeCount)`. -/
def nodeCountEquivOption {Ω : Type*} (a : Ω) (cs : List (OrderedTree Ω)) :
    Fin (_root_.OrderedTree.node a cs).nodeCount ≃
      Option (Σ i : Fin cs.length, Fin cs[i].nodeCount) :=
  let hsum :
      (_root_.OrderedTree.node a cs).nodeCount = (∑ i : Fin cs.length, cs[i].nodeCount) + 1 := by
    rw [_root_.OrderedTree.nodeCount_node, sum_map_eq_sum_fin, Nat.add_comm]
  (finCongr hsum).trans ((finSuccEquiv _).trans (Equiv.optionCongr finSigmaFinEquiv.symm))

/-- Explicit concrete finite decorated digraph tree on `Fin t.nodeCount` realizing an
`OrderedTree Ω`. -/
noncomputable def toDigraphTree {Ω : Type*} : (t : OrderedTree Ω) → DigraphTree Ω (Fin t.nodeCount)
  | .node a cs =>
    (DigraphTree.graft a fun i : Fin cs.length ↦ toDigraphTree cs[i]).reindex
      (nodeCountEquivOption a cs).symm
termination_by t => t.nodeCount
decreasing_by exact _root_.OrderedTree.nodeCount_child_lt (List.getElem_mem _)

/-- Recursive unfolding equation for `PaperLib.OrderedTree.toDigraphTree` at `.node a cs`. -/
theorem toDigraphTree_node {Ω : Type*} (a : Ω) (cs : List (OrderedTree Ω)) :
    toDigraphTree (_root_.OrderedTree.node a cs) =
      (DigraphTree.graft a fun i : Fin cs.length ↦ toDigraphTree cs[i]).reindex
        (nodeCountEquivOption a cs).symm := by
  rw [toDigraphTree]

/-- Mapping `toDigraphTree t` to `PaperLib.RootedForest.Tree Ω` yields the child-permutation class
of `t`. -/
theorem toTree_toDigraphTree {Ω : Type*} (t : OrderedTree Ω) :
    (toDigraphTree t).toTree = RootedForest.Tree.ofOrdered t := by
  induction t with | node a cs ih =>
    rw [toDigraphTree_node, DigraphTree.toTree_reindex, DigraphTree.toTree_graft]
    have hlist :
        (Finset.univ.val.map fun i : Fin cs.length ↦ (toDigraphTree cs[i]).toTree) =
          (cs.map RootedForest.Tree.ofOrdered : Multiset (RootedForest.Tree Ω)) := by
      have huniv : (Finset.univ : Finset (Fin cs.length)).val =
          (List.finRange cs.length : Multiset (Fin cs.length)) := rfl
      rw [huniv, Multiset.map_coe]; congr 1
      refine List.ext_getElem (by simp only [List.length_map, List.length_finRange])
        fun j hj₁ _ ↦ ?_
      simp only [List.length_map, List.length_finRange] at hj₁
      rw [List.getElem_map, List.getElem_map, List.getElem_finRange]
      exact ih cs[j] (List.getElem_mem _)
    rw [hlist, RootedForest.Tree.bPlus_ofOrdered_list]

end OrderedTree

namespace RootedForest
namespace Tree

/-- Explicit concrete finite decorated digraph tree on `Fin t.vertexCount` realizing a non-planar
rooted tree `t : PaperLib.RootedForest.Tree Ω`. -/
noncomputable def toDigraphTree {Ω : Type*} (t : Tree Ω) : DigraphTree Ω (Fin t.vertexCount) :=
  let t₀ := Quotient.out t
  have hcard : t₀.nodeCount = t.vertexCount := by
    rw [← vertexCount_ofOrdered t₀, ofOrdered_def, Quotient.out_eq]
  (OrderedTree.toDigraphTree t₀).reindex (finCongr hcard)

/-- Round-trip recovery: mapping `t.toDigraphTree` back via
`PaperLib.RootedForest.DigraphTree.toTree` returns `t`. -/
@[simp] theorem toTree_toDigraphTree {Ω : Type*} (t : Tree Ω) :
    t.toDigraphTree.toTree = t := by
  rw [toDigraphTree, DigraphTree.toTree_reindex,
    OrderedTree.toTree_toDigraphTree, ofOrdered_def, Quotient.out_eq]

end Tree

namespace DigraphTree

private def insertEquivOption {α : Type*} [DecidableEq α] {a : α} {s : Finset α}
    (ha : a ∉ s) : {x // x ∈ insert a s} ≃ Option s where
  toFun x := if hx : x.1 = a then none else some ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩
  invFun | none => ⟨a, Finset.mem_insert_self a s⟩ | some x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩
  left_inv := fun ⟨x, _⟩ ↦ by by_cases hxa : x = a <;> simp [hxa]
  right_inv := fun
    | none => by simp
    | some ⟨x, hx⟩ => by have hne : x ≠ a := fun hEq ↦ ha (hEq ▸ hx); simp [hne]

private theorem exists_equiv_of_multiset_map_eq {α β γ : Type*}
    {s₁ : Finset α} {s₂ : Finset β} {f₁ : α → γ} {f₂ : β → γ}
    (h : s₁.val.map f₁ = s₂.val.map f₂) : ∃ σ : s₁ ≃ s₂, ∀ a : s₁, f₁ a.1 = f₂ (σ a).1 := by
  classical
  induction s₁ using Finset.induction generalizing s₂ with
  | empty =>
    have hs₂ : s₂ = ∅ := by
      have hm : (s₂.val.map f₂) = 0 := by simpa using h.symm
      rwa [Multiset.map_eq_zero, Finset.val_eq_zero] at hm
    subst hs₂
    exact ⟨⟨fun a ↦ (Finset.notMem_empty a.1 a.2).elim,
      fun b ↦ (Finset.notMem_empty b.1 b.2).elim,
      fun a ↦ (Finset.notMem_empty a.1 a.2).elim,
      fun b ↦ (Finset.notMem_empty b.1 b.2).elim⟩,
      fun a ↦ (Finset.notMem_empty a.1 a.2).elim⟩
  | @insert a s₁ ha ih =>
    obtain ⟨b, hb, hfab⟩ := Multiset.mem_map.mp
      (h ▸ Multiset.mem_map.mpr ⟨a, Finset.mem_insert_self a s₁, rfl⟩)
    have hers : s₁.val.map f₁ = (s₂.erase b).val.map f₂ := by
      have h1 : (insert a s₁).val.map f₁ = f₁ a ::ₘ s₁.val.map f₁ := by
        rw [Finset.insert_val_of_notMem ha, Multiset.map_cons]
      have h2 : s₂.val.map f₂ = f₂ b ::ₘ (s₂.erase b).val.map f₂ := by
        rw [← Multiset.map_cons, ← Finset.insert_val_of_notMem (Finset.notMem_erase b s₂),
          Finset.insert_erase hb]
      rw [h1, h2, hfab] at h; exact (Multiset.cons_inj_right (f₁ a)).mp h
    obtain ⟨σ, hσ⟩ := ih hers
    let e₁ := insertEquivOption ha
    let e₂ : {y // y ∈ s₂} ≃ Option {y // y ∈ s₂.erase b} :=
      (Equiv.subtypeEquiv (Equiv.refl β) fun y ↦ by
        dsimp only [Equiv.coe_refl, id_eq]; conv_lhs => rw [← Finset.insert_erase hb]).trans
        (insertEquivOption (Finset.notMem_erase b s₂))
    refine ⟨e₁.trans ((Equiv.optionCongr σ).trans e₂.symm), fun ⟨x, hx⟩ ↦ ?_⟩
    by_cases hxa : x = a
    · subst hxa; simp [e₁, e₂, insertEquivOption, hfab]
    · simp only [Equiv.trans_apply, e₁, e₂, insertEquivOption, Equiv.optionCongr_apply,
        Equiv.symm_trans_apply, Equiv.subtypeEquiv_symm, Equiv.subtypeEquiv_apply, hxa,
        Equiv.refl_symm, Equiv.coe_refl, id_eq, Equiv.symm_mk, Equiv.coe_fn_mk, ↓reduceDIte,
        Option.map_some]
      exact hσ ⟨x, (Finset.mem_insert.mp hx).resolve_left hxa⟩

private theorem sigma_subtype_ext {α : Type*} {q : α → Set α} {s : Finset α}
    {a b : s} {x : q a.1} {y : q b.1} (h₁ : a.1 = b.1) (h₂ : x.1 = y.1) :
    (⟨a, x⟩ : Σ c : s, q c.1) = ⟨b, y⟩ := by
  rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
  dsimp only at h₁ h₂; subst h₁ h₂; rfl

private noncomputable def vertexDecompEquiv {Ω V : Type*} [Finite V] [Nonempty V]
    (T : DigraphTree Ω V) :
    V ≃ Unit ⊕ (Σ c : outNeighborsFinset T.digraph (Digraph.IsRootedTree.root T.isRootedTree),
      Digraph.subtreeSet T.digraph c.1) := by
  classical
  let r := Digraph.IsRootedTree.root T.isRootedTree
  have hex : ∀ v : V, v ≠ r →
      ∃! c : V, T.digraph.Adj r c ∧ v ∈ Digraph.subtreeSet T.digraph c :=
    fun v hv ↦ (Digraph.IsRootedTree.mem_subtreeSet_ne_iff T.isRootedTree (u := r) (v := v)).mp
      ⟨Digraph.IsRootedTree.reflTransGen_root T.isRootedTree v, hv⟩
  refine
    { toFun := fun v ↦ if hv : v = r then Sum.inl () else
        let h := hex v hv; Sum.inr ⟨⟨Classical.choose h,
          mem_outNeighborsFinset_iff.mpr (Classical.choose_spec h).1.1⟩,
          ⟨v, (Classical.choose_spec h).1.2⟩⟩
      invFun := fun | Sum.inl () => r | Sum.inr ⟨_, v⟩ => v.1
      left_inv := fun v ↦ by by_cases hv : v = r <;> simp [hv]
      right_inv := fun
        | Sum.inl () => by simp
        | Sum.inr ⟨⟨c, hc⟩, ⟨v, hv⟩⟩ => by
          have hrc : T.digraph.Adj r c := mem_outNeighborsFinset_iff.mp hc
          have hv_ne : v ≠ r :=
            ((Digraph.IsRootedTree.mem_subtreeSet_ne_iff T.isRootedTree (u := r) (v := v)).mpr
              ⟨c, ⟨hrc, hv⟩, fun c' ⟨hrc', hc'v⟩ ↦ by_contra fun hne ↦ Set.disjoint_left.mp
                (Digraph.IsRootedTree.disjoint_subtreeSet_of_adj_ne T.isRootedTree hrc' hrc hne)
                hc'v hv⟩).2
          have hceq : Classical.choose (hex v hv_ne) = c :=
            ((Classical.choose_spec (hex v hv_ne)).2 c ⟨hrc, hv⟩).symm
          simp only [hv_ne, ↓reduceDIte]; exact congrArg Sum.inr (sigma_subtype_ext hceq rfl) }

private theorem eq_child_of_adj_root_of_mem_subtreeSet {V : Type*} [Finite V] [Nonempty V]
    {D : _root_.Digraph V} (h : D.IsRootedTree) {w d : V}
    (hrw : D.Adj (Digraph.IsRootedTree.root h) w) (hrd : D.Adj (Digraph.IsRootedTree.root h) d)
    (hwd : w ∈ Digraph.subtreeSet D d) : w = d := by
  rcases reflTransGen_iff_eq_or_transGen.mp hwd with rfl | hpos
  · rfl
  · obtain ⟨p, hdp, hpw⟩ := TransGen.tail'_iff.mp hpos
    rw [h.isRootedForest.eq_of_adj_right hpw hrw] at hdp
    exact (h.isAcyclic (Digraph.IsRootedTree.root h) (TransGen.head' hrd hdp)).elim

private theorem nonempty_iso_of_toTree_eq_aux {Ω : Type*} :
    ∀ (n : ℕ) {V W : Type*} [Finite V] [Nonempty V] [Finite W] [Nonempty W]
      (T₁ : DigraphTree Ω V) (T₂ : DigraphTree Ω W),
      T₁.toTree.vertexCount ≤ n → T₁.toTree = T₂.toTree → Nonempty (T₁.Iso T₂) := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ T₁ _ hcnt _; have := T₁.toTree.one_le_vertexCount; omega
  | succ n ih =>
    intro V W _ _ _ _ T₁ T₂ hcnt heq
    let r₁ := Digraph.IsRootedTree.root T₁.isRootedTree
    let r₂ := Digraph.IsRootedTree.root T₂.isRootedTree
    let C₁ := outNeighborsFinset T₁.digraph r₁
    let C₂ := outNeighborsFinset T₂.digraph r₂
    have h1 : T₁.toTree = Tree.bPlus (T₁.label r₁)
        (C₁.val.map fun c ↦ (T₁.subtree c).toTree) := by
      rw [toTree_def, subtreeToTree_eq]; congr 1
      exact Multiset.map_congr rfl fun c _ ↦ (subtree_toTree_eq T₁ c).symm
    have h2 : T₂.toTree = Tree.bPlus (T₂.label r₂)
        (C₂.val.map fun c ↦ (T₂.subtree c).toTree) := by
      rw [toTree_def, subtreeToTree_eq]; congr 1
      exact Multiset.map_congr rfl fun c _ ↦ (subtree_toTree_eq T₂ c).symm
    rw [h1, h2, Tree.bPlus_inj] at heq; rcases heq with ⟨hlab, hmap⟩
    obtain ⟨σ, hσ⟩ := exists_equiv_of_multiset_map_eq hmap
    have hsub_iso : ∀ c : C₁, Nonempty ((T₁.subtree c.1).Iso (T₂.subtree (σ c).1)) := fun c ↦ by
      have hc_mem : (T₁.subtree c.1).toTree ∈ T₁.toTree.children := by
        rw [h1, Tree.children_bPlus]; exact Multiset.mem_map.mpr ⟨c.1, c.2, rfl⟩
      exact ih (T₁.subtree c.1) (T₂.subtree (σ c).1)
        (by have := Tree.vertexCount_lt_of_mem_children hc_mem; omega) (hσ c)
    let ψ : ∀ c : C₁, (T₁.subtree c.1).Iso (T₂.subtree (σ c).1) :=
      fun c ↦ Classical.choice (hsub_iso c)
    have hψ_root : ∀ c : C₁, (ψ c ⟨c.1, Digraph.self_mem_subtreeSet _ _⟩).1 = (σ c).1 := fun c ↦ by
      have hr := congrArg Subtype.val (Digraph.Iso.map_root (ψ c).toIso
        (T₁.subtree c.1).isRootedTree (T₂.subtree (σ c).1).isRootedTree)
      change ((ψ c).toIso (Digraph.IsRootedTree.root
        (Digraph.IsRootedTree.isRootedTree_induce_subtreeSet T₁.isRootedTree c.1))).1 =
        (Digraph.IsRootedTree.root
          (Digraph.IsRootedTree.isRootedTree_induce_subtreeSet T₂.isRootedTree (σ c).1)).1 at hr
      simpa [Digraph.IsRootedTree.root_induce_subtreeSet T₁.isRootedTree c.1,
        Digraph.IsRootedTree.root_induce_subtreeSet T₂.isRootedTree (σ c).1] using hr
    let e₁ := vertexDecompEquiv T₁; let e₂ := vertexDecompEquiv T₂
    let mid : (Unit ⊕ (Σ c : C₁, Digraph.subtreeSet T₁.digraph c.1)) ≃
        (Unit ⊕ (Σ c' : C₂, Digraph.subtreeSet T₂.digraph c'.1)) :=
      Equiv.sumCongr (Equiv.refl Unit) (Equiv.sigmaCongr σ fun c ↦ (ψ c).toIso.toEquiv)
    let φEquiv : V ≃ W := e₁.trans (mid.trans e₂.symm)
    have hφ_root : φEquiv r₁ = r₂ := by
      dsimp only [φEquiv, e₁, e₂, mid, vertexDecompEquiv]; simp [r₁, r₂]
    have hφ_sub : ∀ (c : C₁) (x : Digraph.subtreeSet T₁.digraph c.1),
        φEquiv x.1 = (ψ c x).1 := fun c x ↦ by
      have h_inv : e₁.symm (Sum.inr ⟨c, x⟩) = x.1 := rfl
      have h_ev : e₁ x.1 = Sum.inr ⟨c, x⟩ := by rw [← h_inv, e₁.apply_symm_apply]
      simp only [φEquiv, Equiv.trans_apply, h_ev]; rfl
    have hchild_of_ne : ∀ {x : V}, x ≠ r₁ →
        ∃ (c : C₁) (hx : x ∈ Digraph.subtreeSet T₁.digraph c.1),
          φEquiv x = (ψ c ⟨x, hx⟩).1 := fun hx ↦ by
      obtain ⟨c, ⟨hrc, hxc⟩, _⟩ :=
        (Digraph.IsRootedTree.mem_subtreeSet_ne_iff T₁.isRootedTree (u := r₁) (v := _)).mp
          ⟨Digraph.IsRootedTree.reflTransGen_root T₁.isRootedTree _, hx⟩
      exact ⟨⟨c, mem_outNeighborsFinset_iff.mpr hrc⟩, hxc,
        hφ_sub ⟨c, mem_outNeighborsFinset_iff.mpr hrc⟩ ⟨_, hxc⟩⟩
    have hφ_adj : ∀ u v : V, T₁.digraph.Adj u v ↔ T₂.digraph.Adj (φEquiv u) (φEquiv v) := by
      intro u v; rcases eq_or_ne u r₁ with rfl | hu
      · rw [hφ_root]; refine ⟨fun huv ↦ ?_, fun hw ↦ ?_⟩
        · let c : C₁ := ⟨v, mem_outNeighborsFinset_iff.mpr huv⟩
          have hv_eq := hφ_sub c ⟨v, Digraph.self_mem_subtreeSet _ _⟩
          rw [hψ_root c] at hv_eq; exact hv_eq ▸ mem_outNeighborsFinset_iff.mp (σ c).2
        · rcases eq_or_ne v r₁ with rfl | hv_ne
          · rw [hφ_root] at hw
            exact (T₂.isRootedTree.isRootedForest.isOriented.isLoopless r₂ hw).elim
          · obtain ⟨c₁, hvc₁, hφv⟩ := hchild_of_ne hv_ne
            have hc2_adj : T₂.digraph.Adj r₂ (σ c₁).1 := mem_outNeighborsFinset_iff.mp (σ c₁).2
            have heq_sc : φEquiv v = (σ c₁).1 := eq_child_of_adj_root_of_mem_subtreeSet
              T₂.isRootedTree hw hc2_adj (hφv ▸ (ψ c₁ ⟨v, hvc₁⟩).2)
            have heq_v : v = c₁.1 := φEquiv.injective (heq_sc.trans
              (hφ_sub c₁ ⟨c₁.1, Digraph.self_mem_subtreeSet _ _⟩ |>.trans (hψ_root c₁)).symm)
            exact heq_v ▸ mem_outNeighborsFinset_iff.mp c₁.2
      · obtain ⟨c₁, huc₁, hφu⟩ := hchild_of_ne hu
        rcases eq_or_ne v r₁ with rfl | hv
        · rw [hφ_root]
          exact ⟨fun h ↦ (Digraph.IsRootedTree.isSource_root T₁.isRootedTree u h).elim,
            fun h ↦ (Digraph.IsRootedTree.isSource_root T₂.isRootedTree (φEquiv u) h).elim⟩
        · obtain ⟨c₂, hvc₂, hφv⟩ := hchild_of_ne hv
          by_cases hc : c₁ = c₂
          · subst hc; rw [hφu, hφv]
            simpa [subtree] using
              ((ψ c₁).toIso.map_rel_iff (a := ⟨u, huc₁⟩) (b := ⟨v, hvc₂⟩)).symm
          · have hdisj₁ := Digraph.IsRootedTree.disjoint_subtreeSet_of_adj_ne T₁.isRootedTree
              (mem_outNeighborsFinset_iff.mp c₁.2) (mem_outNeighborsFinset_iff.mp c₂.2)
              (fun h ↦ hc (Subtype.ext h))
            have hdisj₂ := Digraph.IsRootedTree.disjoint_subtreeSet_of_adj_ne T₂.isRootedTree
              (mem_outNeighborsFinset_iff.mp (σ c₁).2) (mem_outNeighborsFinset_iff.mp (σ c₂).2)
              (fun h ↦ hc (σ.injective (Subtype.ext h)))
            refine iff_of_false (fun huv ↦ Set.disjoint_left.mp hdisj₁
                (ReflTransGen.tail huc₁ huv) hvc₂) (fun huv ↦ ?_)
            have h2 : φEquiv v ∈ Digraph.subtreeSet T₂.digraph (σ c₁).1 := by
              rw [hφu] at huv; exact ReflTransGen.tail (ψ c₁ ⟨u, huc₁⟩).2 huv
            exact Set.disjoint_left.mp hdisj₂ h2 (hφv ▸ (ψ c₂ ⟨v, hvc₂⟩).2)
    refine ⟨⟨⟨φEquiv, fun {u v} ↦ (hφ_adj u v).symm⟩, fun u ↦ ?_⟩⟩
    change T₂.label (φEquiv u) = T₁.label u
    rcases eq_or_ne u r₁ with rfl | hu
    · rw [hφ_root]; exact hlab.symm
    · obtain ⟨c, huc, hφu⟩ := hchild_of_ne hu; rw [hφu]; exact (ψ c).label_map ⟨u, huc⟩

/-- **Digraph classification theorem**: two finite decorated digraph rooted trees are
label-preserving isomorphic iff they induce the same `PaperLib.RootedForest.Tree Ω` isomorphism
class. -/
theorem nonempty_iso_iff_toTree_eq {Ω V W : Type*} [Finite V] [Nonempty V] [Finite W] [Nonempty W]
    (T₁ : DigraphTree Ω V) (T₂ : DigraphTree Ω W) : Nonempty (T₁.Iso T₂) ↔ T₁.toTree = T₂.toTree :=
  ⟨fun ⟨φ⟩ ↦ φ.toTree_eq,
    fun h ↦ nonempty_iso_of_toTree_eq_aux T₁.toTree.vertexCount T₁ T₂ le_rfl h⟩

/-- Any finite nonempty vertex type and nonempty label type yield a
`PaperLib.RootedForest.DigraphTree`. -/
noncomputable instance instNonempty {Ω V : Type*}
    [Nonempty Ω] [Finite V] [Nonempty V] : Nonempty (DigraphTree Ω V) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let n := Fintype.card V; have hn : 1 ≤ n := Fintype.card_pos
  let e : Fin ((n - 1) + 1) ≃ V := (finCongr (by omega)).trans (Fintype.equivFin V).symm
  exact ⟨(⟨_root_.Digraph.outStar (n - 1), _root_.Digraph.isRootedTree_outStar (n - 1),
    fun _ ↦ Classical.arbitrary Ω⟩ : DigraphTree Ω _).reindex e⟩

end DigraphTree

/-! ### 3. Concrete `Nonempty` and `Nontrivial` Witnesses on `Unit` and `ℕ` -/

example :
    Nonempty (DigraphTree Unit (Fin 1)) ∧
      (∃ T₁ T₂ : DigraphTree Unit (Fin 3), IsEmpty (T₁.Iso T₂)) ∧
      (∃ S₁ S₂ : DigraphTree ℕ (Fin 2), IsEmpty (S₁.Iso S₂)) := by
  let t1 : DigraphTree Unit (Fin 1) :=
    ⟨_root_.Digraph.outStar 0, _root_.Digraph.isRootedTree_outStar 0, fun _ ↦ ()⟩
  let u1 : DigraphTree Unit (Fin 3) :=
    ⟨_root_.Digraph.outStar 2, _root_.Digraph.isRootedTree_outStar 2, fun _ ↦ ()⟩
  let u2 : DigraphTree Unit (Fin 3) :=
    ⟨_root_.Digraph.orientedPath 3, _root_.Digraph.isRootedTree_orientedPath (by omega),
      fun _ ↦ ()⟩
  have hu : IsEmpty (u1.Iso u2) := ⟨fun φ ↦ by
    have hr1 : Digraph.IsRootedTree.root u1.isRootedTree = 0 :=
      (Digraph.IsRootedTree.eq_root_of_isSource u1.isRootedTree fun x hx ↦ hx.2 (by rfl)).symm
    have hr2 : Digraph.IsRootedTree.root u2.isRootedTree = 0 :=
      (Digraph.IsRootedTree.eq_root_of_isSource u2.isRootedTree
        ((_root_.Digraph.isSource_orientedPath_succ_iff 2 0).mpr rfl)).symm
    have hφ0 : φ.toIso 0 = 0 := by
      have hm := Digraph.Iso.map_root φ.toIso u1.isRootedTree u2.isRootedTree
      rwa [hr1, hr2] at hm
    have hadj1 : u2.digraph.Adj 0 (φ.toIso 1) := by
      rw [← hφ0]
      exact φ.toIso.map_rel_iff.mpr ((_root_.Digraph.outStar_adj 2 0 1).mpr ⟨rfl, by decide⟩)
    have hadj2 : u2.digraph.Adj 0 (φ.toIso 2) := by
      rw [← hφ0]
      exact φ.toIso.map_rel_iff.mpr ((_root_.Digraph.outStar_adj 2 0 2).mpr ⟨rfl, by decide⟩)
    have h12 : (φ.toIso 1) = (φ.toIso 2) := by
      change (_root_.Digraph.orientedPath 3).Adj 0 (φ.toIso 1) at hadj1
      change (_root_.Digraph.orientedPath 3).Adj 0 (φ.toIso 2) at hadj2
      rw [_root_.Digraph.orientedPath_adj] at hadj1 hadj2; exact Fin.ext (by omega)
    exact (by decide : (1 : Fin 3) ≠ 2) (φ.toIso.injective h12)⟩
  let s1 : DigraphTree ℕ (Fin 2) :=
    ⟨_root_.Digraph.orientedPath 2, _root_.Digraph.isRootedTree_orientedPath (by omega),
      fun i ↦ i.val⟩
  let s2 : DigraphTree ℕ (Fin 2) :=
    ⟨_root_.Digraph.orientedPath 2, _root_.Digraph.isRootedTree_orientedPath (by omega),
      fun i ↦ i.val + 1⟩
  have hs : s1.toTree ≠ s2.toTree := by
    intro heq
    have hr1 : Digraph.IsRootedTree.root s1.isRootedTree = 0 :=
      (Digraph.IsRootedTree.eq_root_of_isSource s1.isRootedTree
        ((_root_.Digraph.isSource_orientedPath_succ_iff 1 0).mpr rfl)).symm
    have hr2 : Digraph.IsRootedTree.root s2.isRootedTree = 0 :=
      (Digraph.IsRootedTree.eq_root_of_isSource s2.isRootedTree
        ((_root_.Digraph.isSource_orientedPath_succ_iff 1 0).mpr rfl)).symm
    have hl1 : s1.toTree.rootLabel = 0 := by
      rw [DigraphTree.toTree_def, hr1, DigraphTree.subtreeToTree_eq, Tree.rootLabel_bPlus]; rfl
    have hl2 : s2.toTree.rootLabel = 1 := by
      rw [DigraphTree.toTree_def, hr2, DigraphTree.subtreeToTree_eq, Tree.rootLabel_bPlus]; rfl
    have hlab := congrArg Tree.rootLabel heq; omega
  exact ⟨⟨t1⟩, ⟨u1, u2, hu⟩, ⟨s1, s2, ⟨fun φ ↦ hs φ.toTree_eq⟩⟩⟩

end RootedForest

end PaperLib

end
