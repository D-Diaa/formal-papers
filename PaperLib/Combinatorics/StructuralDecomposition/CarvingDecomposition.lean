module

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.RankLayout
public import TauCeti.Combinatorics.Graph.Serre.Basic
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat

/-!
# Carving Decompositions, Edge Cuts, Unlabelled-Leaf Pruning, and Cut Order

This module develops binary trees, undirected edge cuts on Serre graphs, carving decompositions,
carving-width invariants, unlabelled-leaf pruning, minimum-cut linkage, bond decompositions, and
the Seymour--Thomas cut-weight ordering under standard Lean axioms.

## Main declarations

* `SimpleGraph.IsBinaryTree`, `SimpleGraph.isBinaryTree_pathGraph_two`,
  `SimpleGraph.IsBinaryTree.leafSet_nonempty`
* `TauCeti.SerreGraph.cutDarts`, `TauCeti.SerreGraph.cutBetweenCard`,
  `TauCeti.SerreGraph.cutCard`, `TauCeti.SerreGraph.cutCard_inter_add_cutCard_union_add_two_mul`,
  `TauCeti.SerreGraph.isSymmSubmodular_cutCard`, `TauCeti.SerreGraph.induce`
* `TauCeti.SerreGraph.CarvingDecomposition`, `TauCeti.SerreGraph.HasCarvingWidthLe`,
  `TauCeti.SerreGraph.carvingWidth`, `TauCeti.SerreGraph.exists_carvingDecomposition_of_finite`,
  `TauCeti.SerreGraph.exists_isBijective_carvingDecomposition_le_width`
* `TauCeti.SerreGraph.mcut`, `TauCeti.SerreGraph.CarvingDecomposition.IsLinked`,
  `TauCeti.SerreGraph.CarvingDecomposition.IsBond`, `TauCeti.SerreGraph.CutOrderLt`,
  `TauCeti.SerreGraph.wellFounded_cutOrderLt_le_width`
* `TauCeti.SerreGraph.carvingWidth_segment`,
  `TauCeti.SerreGraph.carvingWidth_completeGraph_three`,
  `TauCeti.SerreGraph.exists_isBond_and_not_isLinked`,
  `TauCeti.SerreGraph.exists_isLinked_and_not_isBond`

## Source correspondence

* `\label{def:sd_carving_binary_tree}` — `SimpleGraph.IsBinaryTree`, `isBinaryTree_pathGraph_two`,
  `Iso.isBinaryTree_iff`, `IsBinaryTree.leafSet_nonempty`, `IsBinaryTree.two_le_ncard_leafSet`.
* `\label{def:sd_carving_cuts}`, `\label{thm:sd_carving_cut_identity}` — `cutDarts`,
  `cutBetweenCard`, `cutCard`, `induce`, `cutCard_inter_add_cutCard_union_add_two_mul`,
  `isSymmSubmodular_cutCard`.
* `\label{def:sd_carving_decomp}`, `\label{thm:sd_carving_caterpillar}`,
  `\label{thm:sd_carving_pruning}` — `CarvingDecomposition`, `IsBijective`, `edgeSideVerts`,
  `edgeWidth`, `width`, `HasCarvingWidthLe`, `carvingWidth`,
  `exists_carvingDecomposition_of_finite`, `exists_isBijective_carvingDecomposition_le_width`.
* `\label{def:sd_carving_linked_bond}`, `\label{def:sd_carving_cut_order}`,
  `\label{thm:sd_carving_cut_order}` — `mcut`, `IsLinked`, `IsBond`, `heavyGraph`,
  `heavyEdgeCount`, `heavyCompCount`, `CutOrderLt`, `wellFounded_cutOrderLt_le_width`.
* `\label{ex:sd_carving_witnesses}` — `carvingWidth_segment`, `carvingWidth_completeGraph_three`,
  `exists_isBond_and_not_isLinked`, `exists_isLinked_and_not_isBond`.
-/

public section

universe u v w

namespace SimpleGraph

section BinaryTrees

variable {I J : Type*}

/-- A simple graph `T : SimpleGraph I` is a *binary tree* (cubic tree) if it is a subcubic tree
in which every vertex has degree `1` or `3`. -/
def IsBinaryTree (T : SimpleGraph I) : Prop :=
  T.IsSubcubicTree ∧ ∀ x : I, (T.neighborSet x).ncard = 1 ∨ (T.neighborSet x).ncard = 3

/-- Definitional unfolding of `SimpleGraph.IsBinaryTree`. -/
lemma isBinaryTree_def (T : SimpleGraph I) : T.IsBinaryTree = (T.IsSubcubicTree ∧
    ∀ x : I, (T.neighborSet x).ncard = 1 ∨ (T.neighborSet x).ncard = 3) := (rfl)

/-- Equivalence unfolding `SimpleGraph.IsBinaryTree`. -/
@[grind =] theorem isBinaryTree_iff {T : SimpleGraph I} : T.IsBinaryTree ↔
    T.IsSubcubicTree ∧ ∀ x : I, (T.neighborSet x).ncard = 1 ∨ (T.neighborSet x).ncard = 3 :=
  Iff.rfl

/-- A binary tree is a subcubic tree. -/
theorem IsBinaryTree.isSubcubicTree {T : SimpleGraph I} (hT : T.IsBinaryTree) :
    T.IsSubcubicTree := hT.1

/-- The vertex type of a binary tree is finite. -/
theorem IsBinaryTree.finite {T : SimpleGraph I} (hT : T.IsBinaryTree) : Finite I := hT.1.1

/-- A binary tree is a tree. -/
theorem IsBinaryTree.isTree {T : SimpleGraph I} (hT : T.IsBinaryTree) : T.IsTree := hT.1.2.1

/-- A vertex belongs to `T.leafSet` if and only if its neighborhood has cardinality `1`. -/
theorem mem_leafSet_iff_ncard_eq_one {T : SimpleGraph I} {x : I} :
    x ∈ T.leafSet ↔ (T.neighborSet x).ncard = 1 :=
  mem_leafSet_iff.trans isLeaf_iff_ncard_neighborSet_eq_one

/-- Every binary tree has at least two vertices. -/
theorem IsBinaryTree.nontrivial {T : SimpleGraph I} (hT : T.IsBinaryTree) : Nontrivial I := by
  obtain ⟨x⟩ := hT.isTree.nonempty; obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero
    (s := T.neighborSet x) (by rcases hT.2 x with h | h <;> omega)
  exact ⟨⟨x, y, T.ne_of_adj hy⟩⟩

private lemma mem_leafSet_pathGraph_two (x : Fin 2) : x ∈ (pathGraph 2).leafSet := by
  have h : ∀ i : Fin 2, (pathGraph 2).neighborSet i = {if i = 0 then 1 else 0} :=
    fun i ↦ by ext j; fin_cases i <;> fin_cases j <;> decide
  rw [mem_leafSet_iff_ncard_eq_one, h x, Set.ncard_singleton]

/-- The two-vertex path `pathGraph 2` is a binary tree. -/
theorem isBinaryTree_pathGraph_two : (pathGraph 2).IsBinaryTree :=
  ⟨exists_nontrivial_isSubcubicTree_and_isRankLayout_witness.1,
    fun x ↦ Or.inl (mem_leafSet_iff_ncard_eq_one.mp (mem_leafSet_pathGraph_two x))⟩

private lemma isBinaryTree_of_iso {T₁ : SimpleGraph I} {T₂ : SimpleGraph J} (e : T₁ ≃g T₂)
    (hT₁ : T₁.IsBinaryTree) : T₂.IsBinaryTree := by
  have hnb (x : I) : T₂.neighborSet (e x) = e '' T₁.neighborSet x := Set.ext fun y ↦
    ⟨fun h ↦ ⟨e.symm y, e.map_adj_iff.mp (by simpa using h), e.apply_symm_apply y⟩,
      fun ⟨_, hz, hez⟩ ↦ hez ▸ e.map_adj_iff.mpr hz⟩
  have := hT₁.1.1
  refine ⟨⟨Finite.of_equiv I e.toEquiv, e.isTree_iff.mp hT₁.1.2.1, fun y ↦ ?_⟩, fun y ↦ ?_⟩ <;>
    · obtain ⟨x, rfl⟩ := e.surjective y; rw [hnb, Set.ncard_image_of_injective _ e.injective]
      first | exact hT₁.1.2.2 x | exact hT₁.2 x

/-- Graph isomorphisms preserve the `SimpleGraph.IsBinaryTree` property. -/
theorem Iso.isBinaryTree_iff {T₁ : SimpleGraph I} {T₂ : SimpleGraph J} (e : T₁ ≃g T₂) :
    T₁.IsBinaryTree ↔ T₂.IsBinaryTree := ⟨isBinaryTree_of_iso e, isBinaryTree_of_iso e.symm⟩

/-- Every binary tree has a nonempty leaf set. -/
theorem IsBinaryTree.leafSet_nonempty {T : SimpleGraph I} (hT : T.IsBinaryTree) :
    T.leafSet.Nonempty := by
  classical
  have := hT.finite; let _ := Fintype.ofFinite I; have := hT.nontrivial
  obtain ⟨v, hv⟩ := hT.isTree.exists_vert_degree_one_of_nontrivial
  exact ⟨v, mem_leafSet_iff.mpr (isLeaf_iff_degree_eq_one.mpr hv)⟩

/-- Every binary tree has at least two leaves. -/
theorem IsBinaryTree.two_le_ncard_leafSet {T : SimpleGraph I} (hT : T.IsBinaryTree) :
    2 ≤ T.leafSet.ncard := by
  classical
  have := hT.finite; let _ := Fintype.ofFinite I; have := hT.nontrivial
  obtain ⟨u, v, huv, _, _⟩ := hT.isTree.exists_ne_and_degree_eq_one
  have hsub : ({u, v} : Set I) ⊆ T.leafSet := by
    rintro z (rfl | rfl) <;> exact mem_leafSet_iff.mpr (isLeaf_iff_degree_eq_one.mpr ‹_›)
  simpa [Set.ncard_pair huv] using Set.ncard_le_ncard hsub

end BinaryTrees

end SimpleGraph

namespace TauCeti.SerreGraph

section CutsAndInduce

/-- Directed darts of `Γ` whose source lies in `A` and target lies in `B`. -/
def cutDarts (Γ : SerreGraph.{u, v}) (A B : Set Γ.V) : Set Γ.E :=
  {d : Γ.E | Γ.src d ∈ A ∧ Γ.tgt d ∈ B}

/-- Definitional unfolding of `TauCeti.SerreGraph.cutDarts`. -/
lemma cutDarts_def (Γ : SerreGraph.{u, v}) (A B : Set Γ.V) :
    Γ.cutDarts A B = {d : Γ.E | Γ.src d ∈ A ∧ Γ.tgt d ∈ B} := (rfl)

/-- Membership characterization for `TauCeti.SerreGraph.cutDarts`. -/
@[simp, grind =] theorem mem_cutDarts_iff (Γ : SerreGraph.{u, v}) {A B : Set Γ.V} {d : Γ.E} :
    d ∈ Γ.cutDarts A B ↔ Γ.src d ∈ A ∧ Γ.tgt d ∈ B := Iff.rfl

/-- Number of darts of `Γ` from `A` to `B`. -/
noncomputable def cutBetweenCard (Γ : SerreGraph.{u, v}) (A B : Set Γ.V) : ℕ :=
  (Γ.cutDarts A B).ncard

/-- Definitional unfolding of `TauCeti.SerreGraph.cutBetweenCard`. -/
lemma cutBetweenCard_def (Γ : SerreGraph.{u, v}) (A B : Set Γ.V) :
    Γ.cutBetweenCard A B = (Γ.cutDarts A B).ncard := (rfl)

/-- `cutBetweenCard` equals `Nat.card` on the corresponding dart subtype. -/
theorem cutBetweenCard_eq_natCard (Γ : SerreGraph.{u, v}) (A B : Set Γ.V) :
    Γ.cutBetweenCard A B = Nat.card {d : Γ.E // Γ.src d ∈ A ∧ Γ.tgt d ∈ B} := by
  rw [cutBetweenCard_def, Set.ncard_def, cutDarts_def]; rfl

/-- Size of the undirected edge cut across `(A, Aᶜ)`, counted via darts from `A` to `Aᶜ`. -/
noncomputable def cutCard (Γ : SerreGraph.{u, v}) (A : Set Γ.V) : ℕ := Γ.cutBetweenCard A Aᶜ

/-- Definitional unfolding of `TauCeti.SerreGraph.cutCard`. -/
lemma cutCard_def (Γ : SerreGraph.{u, v}) (A : Set Γ.V) :
    Γ.cutCard A = Γ.cutBetweenCard A Aᶜ := (rfl)

/-- Reversing darts gives `Γ.cutBetweenCard A B = Γ.cutBetweenCard B A`. -/
theorem cutBetweenCard_comm (Γ : SerreGraph.{u, v}) (A B : Set Γ.V) :
    Γ.cutBetweenCard A B = Γ.cutBetweenCard B A := by
  rw [cutBetweenCard_eq_natCard, cutBetweenCard_eq_natCard]
  exact Nat.card_congr ⟨fun ⟨d, h1, h2⟩ ↦ ⟨Γ.rev d, by simpa using h2, by simpa using h1⟩,
    fun ⟨d, h1, h2⟩ ↦ ⟨Γ.rev d, by simpa using h2, by simpa using h1⟩,
    fun _ ↦ Subtype.ext (Γ.rev_rev _), fun _ ↦ Subtype.ext (Γ.rev_rev _)⟩

/-- Complement symmetry of `TauCeti.SerreGraph.cutCard`. -/
@[simp] theorem cutCard_compl (Γ : SerreGraph.{u, v}) (A : Set Γ.V) :
    Γ.cutCard Aᶜ = Γ.cutCard A := by
  rw [cutCard_def, cutCard_def, compl_compl, cutBetweenCard_comm]

/-- The cut across the empty vertex set has size `0`. -/
@[simp] theorem cutCard_empty (Γ : SerreGraph.{u, v}) : Γ.cutCard ∅ = 0 := by
  rw [cutCard_def, cutBetweenCard_def,
    show Γ.cutDarts ∅ (∅ : Set Γ.V)ᶜ = ∅ from by ext; simp, Set.ncard_empty]

/-- The cut across `Set.univ` has size `0`. -/
@[simp] theorem cutCard_univ (Γ : SerreGraph.{u, v}) : Γ.cutCard Set.univ = 0 := by
  rw [← Set.compl_empty, cutCard_compl, cutCard_empty]

/-- No dart between disjoint vertex sets can be a self-loop. -/
theorem src_ne_tgt_of_mem_cutDarts {Γ : SerreGraph.{u, v}} {A B : Set Γ.V}
    (hAB : Disjoint A B) {d : Γ.E} (hd : d ∈ Γ.cutDarts A B) : Γ.src d ≠ Γ.tgt d :=
  fun heq ↦ Set.disjoint_left.mp hAB hd.1 (heq ▸ hd.2)

/-- If every dart of `Γ` is a self-loop, then disjoint sets have `cutBetweenCard` equal to `0`. -/
theorem cutBetweenCard_eq_zero_of_forall_src_eq_tgt {Γ : SerreGraph.{u, v}}
    (hloop : ∀ d : Γ.E, Γ.src d = Γ.tgt d) {A B : Set Γ.V} (hAB : Disjoint A B) :
    Γ.cutBetweenCard A B = 0 := by
  rw [cutBetweenCard_def, Set.eq_empty_of_forall_notMem
    fun d hd ↦ src_ne_tgt_of_mem_cutDarts hAB hd (hloop d), Set.ncard_empty]

/-- If every dart of `Γ` is a self-loop, then every cut has size `0`. -/
theorem cutCard_eq_zero_of_forall_src_eq_tgt {Γ : SerreGraph.{u, v}}
    (hloop : ∀ d : Γ.E, Γ.src d = Γ.tgt d) (A : Set Γ.V) : Γ.cutCard A = 0 :=
  cutBetweenCard_eq_zero_of_forall_src_eq_tgt hloop disjoint_compl_right

private lemma cutBetweenCard_eq_sum_ite (Γ : SerreGraph.{u, v}) [Fintype Γ.E] (A B : Set Γ.V)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    Γ.cutBetweenCard A B = ∑ d : Γ.E, if Γ.src d ∈ A ∧ Γ.tgt d ∈ B then 1 else 0 := by
  classical
  rw [cutBetweenCard_def, Set.ncard_eq_toFinset_card', show (Γ.cutDarts A B).toFinset =
    Finset.univ.filter fun d ↦ Γ.src d ∈ A ∧ Γ.tgt d ∈ B from by ext; simp, Finset.card_filter]

/-- Exact symmetric cut identity on finite Serre graphs. -/
theorem cutCard_inter_add_cutCard_union_add_two_mul (Γ : SerreGraph.{u, v}) [Finite Γ.E]
    (X Y : Set Γ.V) :
    Γ.cutCard (X ∩ Y) + Γ.cutCard (X ∪ Y) + 2 * Γ.cutBetweenCard (X \ Y) (Y \ X) =
      Γ.cutCard X + Γ.cutCard Y := by
  classical
  let _ := Fintype.ofFinite Γ.E
  rw [show 2 * Γ.cutBetweenCard (X \ Y) (Y \ X) = Γ.cutBetweenCard (X \ Y) (Y \ X) +
    Γ.cutBetweenCard (Y \ X) (X \ Y) by rw [two_mul, cutBetweenCard_comm Γ (X \ Y) (Y \ X)]]
  simp only [cutCard_def, cutBetweenCard_eq_sum_ite, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  by_cases h1 : Γ.src d ∈ X <;> by_cases h2 : Γ.src d ∈ Y <;>
    by_cases h3 : Γ.tgt d ∈ X <;> by_cases h4 : Γ.tgt d ∈ Y <;> simp [h1, h2, h3, h4]

/-- Submodularity of `TauCeti.SerreGraph.cutCard` on finite Serre graphs. -/
theorem cutCard_inter_add_cutCard_union_le (Γ : SerreGraph.{u, v}) [Finite Γ.E]
    (X Y : Set Γ.V) : Γ.cutCard (X ∩ Y) + Γ.cutCard (X ∪ Y) ≤ Γ.cutCard X + Γ.cutCard Y :=
  (Γ.cutCard_inter_add_cutCard_union_add_two_mul X Y).le.trans' (Nat.le_add_right _ _)

/-- On a Serre graph with finitely many darts, `Γ.cutCard` is symmetric submodular. -/
theorem isSymmSubmodular_cutCard (Γ : SerreGraph.{u, v}) [Finite Γ.E] :
    TauCeti.IsSymmSubmodular Γ.cutCard where
  symm := Γ.cutCard_compl
  submodular := (TauCeti.isSubmodular_def Γ.cutCard).mpr fun X Y ↦ by
    simpa only [add_comm] using Γ.cutCard_inter_add_cutCard_union_le X Y

/-- The induced Serre subgraph of `Γ` on a vertex subset `U : Set Γ.V`. -/
@[expose] def induce (Γ : SerreGraph.{u, v}) (U : Set Γ.V) : SerreGraph.{u, v} where
  V := U; E := {e : Γ.E // Γ.src e ∈ U ∧ Γ.tgt e ∈ U}; src e := ⟨Γ.src e.1, e.2.1⟩
  rev e := ⟨Γ.rev e.1, by simpa using e.2.2, by simpa using e.2.1⟩
  rev_rev e := Subtype.ext (Γ.rev_rev e.1); rev_ne e he := Γ.rev_ne e.1 (congrArg Subtype.val he)

/-- The source of a dart in `Γ.induce U` has the same underlying vertex as in `Γ`. -/
@[simp] theorem induce_src_val (Γ : SerreGraph.{u, v}) (U : Set Γ.V) (e : (Γ.induce U).E) :
    ((Γ.induce U).src e).1 = Γ.src e.1 := rfl

/-- The reverse of a dart in `Γ.induce U` has the same underlying dart as `Γ.rev`. -/
@[simp] theorem induce_rev_val (Γ : SerreGraph.{u, v}) (U : Set Γ.V) (e : (Γ.induce U).E) :
    ((Γ.induce U).rev e).1 = Γ.rev e.1 := rfl

/-- The target of a dart in `Γ.induce U` has the same underlying vertex as in `Γ`. -/
@[simp] theorem induce_tgt_val (Γ : SerreGraph.{u, v}) (U : Set Γ.V) (e : (Γ.induce U).E) :
    ((Γ.induce U).tgt e).1 = Γ.tgt e.1 := by rw [(Γ.induce U).tgt_def, Γ.tgt_def]; rfl

/-- The induced Serre subgraph on any singleton `{v}` is connected. -/
theorem connected_induce_singleton (Γ : SerreGraph.{u, v}) (v : Γ.V) :
    (Γ.induce {v}).Connected :=
  (Γ.induce {v}).connected_iff.mpr ⟨⟨⟨v, rfl⟩⟩, (Γ.induce {v}).preconnected_iff.mpr fun a b ↦ by
    rcases a with ⟨a, rfl⟩; rcases b with ⟨b, hb⟩; cases hb; exact ⟨Quiver.Path.nil⟩⟩

end CutsAndInduce

section CarvingDecompositions

/-- A *carving decomposition* of a Serre graph `Γ` consists of a finite binary tree `tree` and an
injective map `leafMap` sending every vertex of `Γ` to a leaf of `tree`. Unlabelled leaves of
`tree` are permitted. -/
@[ext] structure CarvingDecomposition (Γ : SerreGraph.{u, v}) (I : Type w) where
  /-- Underlying binary tree. -/
  tree : SimpleGraph I
  /-- Every vertex of `tree` has degree `1` or `3`. -/
  isBinary : tree.IsBinaryTree
  /-- Injection from vertices of `Γ` into the leaves of `tree`. -/
  leafMap : Γ.V → I
  /-- Distinct vertices of `Γ` occupy distinct leaves of `tree`. -/
  injective_leafMap : Function.Injective leafMap
  /-- Every vertex of `Γ` lands in `tree.leafSet`. -/
  mem_leafSet : ∀ v : Γ.V, leafMap v ∈ tree.leafSet

/-- A carving decomposition is *bijective* if every leaf of `D.tree` is in `range D.leafMap`. -/
def CarvingDecomposition.IsBijective {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) : Prop := Set.range D.leafMap = D.tree.leafSet

/-- Definitional unfolding of `CarvingDecomposition.IsBijective`. -/
lemma CarvingDecomposition.isBijective_def {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) : D.IsBijective = (Set.range D.leafMap = D.tree.leafSet) :=
  (rfl)

/-- Equivalence unfolding `CarvingDecomposition.IsBijective`. -/
@[grind =] theorem CarvingDecomposition.isBijective_iff {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) : D.IsBijective ↔ Set.range D.leafMap = D.tree.leafSet :=
  Iff.rfl

/-- `D.IsBijective` iff the corestriction of `D.leafMap` to `D.tree.leafSet` is bijective. -/
theorem CarvingDecomposition.isBijective_iff_bijective {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) : D.IsBijective ↔
    Function.Bijective (fun v : Γ.V ↦ (⟨D.leafMap v, D.mem_leafSet v⟩ : D.tree.leafSet)) :=
  isBijective_def D ▸ ⟨fun h ↦ ⟨fun _ _ hv ↦ D.injective_leafMap (congrArg Subtype.val hv),
      fun ⟨x, hx⟩ ↦ let ⟨v, hv⟩ := (h ▸ hx : x ∈ Set.range D.leafMap); ⟨v, Subtype.ext hv⟩⟩,
    fun hb ↦ Set.Subset.antisymm (fun _ ⟨v, hv⟩ ↦ hv ▸ D.mem_leafSet v) fun x hx ↦
      let ⟨v, hv⟩ := hb.2 ⟨x, hx⟩; ⟨v, congrArg Subtype.val hv⟩⟩

/-- The set of vertices of `Γ` lying on the `s`-side of the edge `{s, t}` in `D.tree`. -/
def CarvingDecomposition.edgeSideVerts {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) (s t : I) : Set Γ.V := D.leafMap ⁻¹' D.tree.treeEdgeSide s t

/-- Definitional unfolding of `CarvingDecomposition.edgeSideVerts`. -/
lemma CarvingDecomposition.edgeSideVerts_def {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) (s t : I) :
    D.edgeSideVerts s t = D.leafMap ⁻¹' D.tree.treeEdgeSide s t := (rfl)

/-- Membership characterization for `CarvingDecomposition.edgeSideVerts`. -/
@[simp, grind =] theorem CarvingDecomposition.mem_edgeSideVerts_iff {Γ : SerreGraph.{u, v}}
    {I : Type w} (D : Γ.CarvingDecomposition I) {s t : I} {v : Γ.V} :
    v ∈ D.edgeSideVerts s t ↔ D.leafMap v ∈ D.tree.treeEdgeSide s t := Iff.rfl

/-- Along any edge of `D.tree`, `edgeSideVerts t s` is the complement of `edgeSideVerts s t`. -/
theorem CarvingDecomposition.compl_edgeSideVerts {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) {s t : I} (hadj : D.tree.Adj s t) :
    (D.edgeSideVerts s t)ᶜ = D.edgeSideVerts t s := by
  rw [edgeSideVerts_def, edgeSideVerts_def, ← Set.preimage_compl,
    D.isBinary.isTree.compl_treeEdgeSide hadj]

/-- Along any edge of `D.tree`, `edgeSideVerts s t` and `edgeSideVerts t s` are disjoint. -/
theorem CarvingDecomposition.disjoint_edgeSideVerts {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) {s t : I} (hadj : D.tree.Adj s t) :
    Disjoint (D.edgeSideVerts s t) (D.edgeSideVerts t s) :=
  (D.isBinary.isTree.disjoint_treeEdgeSide hadj).preimage D.leafMap

/-- The cut weight of `{s, t}` in a carving decomposition `D`. -/
noncomputable def CarvingDecomposition.edgeWidth {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) (s t : I) : ℕ := Γ.cutCard (D.edgeSideVerts s t)

/-- Definitional unfolding of `CarvingDecomposition.edgeWidth`. -/
lemma CarvingDecomposition.edgeWidth_def {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) (s t : I) :
    D.edgeWidth s t = Γ.cutCard (D.edgeSideVerts s t) := (rfl)

/-- Symmetry of `edgeWidth` along an edge of `D.tree`. -/
theorem CarvingDecomposition.edgeWidth_symm {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) {s t : I} (hadj : D.tree.Adj s t) :
    D.edgeWidth s t = D.edgeWidth t s := by
  rw [edgeWidth_def, edgeWidth_def, ← D.compl_edgeSideVerts hadj, cutCard_compl]

/-- Global symmetry of `edgeWidth` for arbitrary pairs `(s, t)`. -/
theorem CarvingDecomposition.edgeWidth_symm_all {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) (s t : I) : D.edgeWidth s t = D.edgeWidth t s := by
  by_cases hadj : D.tree.Adj s t; · exact D.edgeWidth_symm hadj
  · have hs (a b : I) (hn : ¬ D.tree.Adj a b) : D.tree.treeEdgeSide a b = Set.univ := by
      have hd : D.tree.deleteEdges {s(a, b)} = D.tree := by
        ext x y; simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
        exact ⟨And.left, fun hxy ↦ ⟨hxy, by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [hn hxy, hn hxy.symm]⟩⟩
      ext x; simp [SimpleGraph.mem_treeEdgeSide_iff, hd, D.isBinary.isTree.connected a x]
    rw [edgeWidth_def, edgeWidth_def, edgeSideVerts_def, edgeSideVerts_def,
      hs s t hadj, hs t s (fun h ↦ hadj h.symm)]

/-- At `v : Γ.V` and the unique neighbor `t` of `D.leafMap v`, the leaf cut isolates `{v}`. -/
theorem CarvingDecomposition.edgeWidth_singleton_of_leafMap {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) {v : Γ.V} {t : I} (hadj : D.tree.Adj (D.leafMap v) t) :
    D.edgeWidth (D.leafMap v) t = Γ.cutCard {v} := by
  have he : D.tree.neighborSet (D.leafMap v) \ {t} = ∅ := Set.eq_empty_of_forall_notMem
    fun _ hu ↦ hu.2 ((SimpleGraph.mem_leafSet_iff.mp (D.mem_leafSet v)).eq_of_adj hu.1 hadj)
  rw [edgeWidth_def, show D.edgeSideVerts (D.leafMap v) t = {v} from by
    rw [edgeSideVerts_def, D.isBinary.isTree.treeEdgeSide_eq_singleton_union_biUnion hadj, he]
    ext w; simp [D.injective_leafMap.eq_iff]]

/-- The *width* of `D` is the supremum of `D.edgeWidth s t` over all edges `{s, t}` of
`D.tree`. -/
noncomputable def CarvingDecomposition.width {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) : ℕ :=
  sSup {w : ℕ | ∃ s t : I, D.tree.Adj s t ∧ w = D.edgeWidth s t}

/-- Definitional unfolding of `CarvingDecomposition.width`. -/
lemma CarvingDecomposition.width_def {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) :
    D.width = sSup {w : ℕ | ∃ s t : I, D.tree.Adj s t ∧ w = D.edgeWidth s t} := (rfl)

private lemma bddAbove_edgeWidths {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) :
    BddAbove {w : ℕ | ∃ s t : I, D.tree.Adj s t ∧ w = D.edgeWidth s t} := by
  have : Finite I := D.isBinary.finite; let _ := Fintype.ofFinite I
  refine Set.Finite.bddAbove ((Set.Finite.image (fun p : I × I ↦ D.edgeWidth p.1 p.2)
    Set.finite_univ).subset ?_)
  rintro _ ⟨s, t, _, h⟩; exact ⟨(s, t), Set.mem_univ _, h.symm⟩

/-- Every edge width of `D.tree` is at most `D.width`. -/
theorem CarvingDecomposition.edgeWidth_le_width {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) {s t : I} (hadj : D.tree.Adj s t) :
    D.edgeWidth s t ≤ D.width := le_csSup (bddAbove_edgeWidths D) ⟨s, t, hadj, rfl⟩

/-- `D.width ≤ k` if and only if every edge of `D.tree` has width at most `k`. -/
theorem CarvingDecomposition.width_le_iff {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) {k : ℕ} :
    D.width ≤ k ↔ ∀ ⦃s t : I⦄, D.tree.Adj s t → D.edgeWidth s t ≤ k :=
  ⟨fun h _ _ hadj ↦ (D.edgeWidth_le_width hadj).trans h,
    fun h ↦ csSup_le' fun _ ⟨_, _, hadj, h'⟩ ↦ h' ▸ h hadj⟩

/-- On a `Fintype`, `D.width` equals the `Finset.sup` of edge widths over `D.tree.edgeFinset`. -/
theorem CarvingDecomposition.width_eq_sup_edgeFinset {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) [Fintype D.tree.edgeSet] :
    D.width = D.tree.edgeFinset.sup (Sym2.lift ⟨D.edgeWidth, D.edgeWidth_symm_all⟩) :=
  le_antisymm (D.width_le_iff.mpr fun s t hadj ↦ Finset.le_sup
      (f := Sym2.lift ⟨D.edgeWidth, D.edgeWidth_symm_all⟩)
      (by simpa using hadj : s(s, t) ∈ D.tree.edgeFinset))
    (Finset.sup_le fun e he ↦ by
      induction e using Sym2.ind with | _ s t => exact D.edgeWidth_le_width (by simpa using he))

/-- Every carving decomposition has width at least `Γ.cutCard {v}` for every vertex `v`. -/
theorem CarvingDecomposition.cutCard_singleton_le_width {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) (v : Γ.V) : Γ.cutCard {v} ≤ D.width := by
  obtain ⟨t, ht, _⟩ := SimpleGraph.mem_leafSet_iff.mp (D.mem_leafSet v)
  simpa [D.edgeWidth_singleton_of_leafMap ht] using D.edgeWidth_le_width ht

/-- Transport a carving decomposition along a tree isomorphism `e : D.tree ≃g T'`. -/
def CarvingDecomposition.mapIso {Γ : SerreGraph.{u, v}} {I J : Type*}
    (D : Γ.CarvingDecomposition I) {T' : SimpleGraph J} (e : D.tree ≃g T') :
    Γ.CarvingDecomposition J where
  tree := T'; isBinary := e.isBinaryTree_iff.mp D.isBinary; leafMap := e ∘ D.leafMap
  injective_leafMap := e.injective.comp D.injective_leafMap
  mem_leafSet v := e.image_leafSet ▸ ⟨D.leafMap v, D.mem_leafSet v, rfl⟩

/-- Transporting a carving decomposition by an isomorphism preserves `edgeSideVerts`. -/
theorem CarvingDecomposition.edgeSideVerts_mapIso {Γ : SerreGraph.{u, v}} {I J : Type*}
    (D : Γ.CarvingDecomposition I) {T' : SimpleGraph J} (e : D.tree ≃g T') (s t : I) :
    (D.mapIso e).edgeSideVerts (e s) (e t) = D.edgeSideVerts s t := by
  simp only [edgeSideVerts_def, mapIso, e.treeEdgeSide_eq, Set.preimage_comp,
    Set.preimage_image_eq _ e.injective]

/-- Transporting a carving decomposition by an isomorphism preserves `edgeWidth`. -/
theorem CarvingDecomposition.edgeWidth_mapIso {Γ : SerreGraph.{u, v}} {I J : Type*}
    (D : Γ.CarvingDecomposition I) {T' : SimpleGraph J} (e : D.tree ≃g T') (s t : I) :
    (D.mapIso e).edgeWidth (e s) (e t) = D.edgeWidth s t := by
  rw [edgeWidth_def, edgeWidth_def, D.edgeSideVerts_mapIso]

/-- Transporting a carving decomposition by an isomorphism preserves `width`. -/
theorem CarvingDecomposition.width_mapIso {Γ : SerreGraph.{u, v}} {I J : Type*}
    (D : Γ.CarvingDecomposition I) {T' : SimpleGraph J} (e : D.tree ≃g T') :
    (D.mapIso e).width = D.width := by
  refine le_antisymm ?_ ?_ <;> rw [CarvingDecomposition.width_le_iff]
  · intro s' t' hadj; obtain ⟨s, rfl⟩ := e.surjective s'; obtain ⟨t, rfl⟩ := e.surjective t'
    exact (D.edgeWidth_mapIso e s t).trans_le (D.edgeWidth_le_width (e.map_adj_iff.mp hadj))
  · intro s t hadj; rw [← D.edgeWidth_mapIso e s t]
    exact (D.mapIso e).edgeWidth_le_width (e.map_adj_iff.mpr hadj)

/-- Transporting a carving decomposition by an isomorphism preserves `IsBijective`. -/
theorem CarvingDecomposition.isBijective_mapIso_iff {Γ : SerreGraph.{u, v}} {I J : Type*}
    (D : Γ.CarvingDecomposition I) {T' : SimpleGraph J} (e : D.tree ≃g T') :
    (D.mapIso e).IsBijective ↔ D.IsBijective := by
  rw [isBijective_iff, isBijective_iff]
  change Set.range (e ∘ D.leafMap) = T'.leafSet ↔ Set.range D.leafMap = D.tree.leafSet
  rw [Set.range_comp, ← e.image_leafSet]; exact Set.image_eq_image e.injective

/-- `Γ` *has carving-width at most `k`* if it admits a carving decomposition on `Fin n`
of width at most `k`. -/
def HasCarvingWidthLe (Γ : SerreGraph.{u, v}) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (D : Γ.CarvingDecomposition (Fin n)), D.width ≤ k

/-- Definitional unfolding of `TauCeti.SerreGraph.HasCarvingWidthLe`. -/
lemma hasCarvingWidthLe_def (Γ : SerreGraph.{u, v}) (k : ℕ) :
    Γ.HasCarvingWidthLe k = ∃ (n : ℕ) (D : Γ.CarvingDecomposition (Fin n)), D.width ≤ k := (rfl)

/-- Equivalence unfolding `TauCeti.SerreGraph.HasCarvingWidthLe`. -/
@[simp, grind =] theorem hasCarvingWidthLe_iff (Γ : SerreGraph.{u, v}) {k : ℕ} :
    Γ.HasCarvingWidthLe k ↔ ∃ (n : ℕ) (D : Γ.CarvingDecomposition (Fin n)), D.width ≤ k := Iff.rfl

/-- Any carving decomposition on a type `I` (automatically finite) witnesses
`HasCarvingWidthLe`. -/
theorem HasCarvingWidthLe.of_finite {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) {k : ℕ} (hk : D.width ≤ k) : Γ.HasCarvingWidthLe k := by
  have : Finite I := D.isBinary.finite; let _ := Fintype.ofFinite I
  let iso := SimpleGraph.Iso.map (Fintype.equivFin I) D.tree
  exact ⟨Fintype.card I, D.mapIso iso, (D.width_mapIso iso).trans_le hk⟩

/-- Monotonicity of `TauCeti.SerreGraph.HasCarvingWidthLe`. -/
theorem HasCarvingWidthLe.mono {Γ : SerreGraph.{u, v}} {k l : ℕ} (h : Γ.HasCarvingWidthLe k)
    (hkl : k ≤ l) : Γ.HasCarvingWidthLe l := let ⟨n, D, hD⟩ := h; ⟨n, D, hD.trans hkl⟩

/-- The *carving-width* `Γ.carvingWidth` of a Serre graph `Γ`. -/
noncomputable def carvingWidth (Γ : SerreGraph.{u, v}) : ℕ := sInf {k : ℕ | Γ.HasCarvingWidthLe k}

/-- Definitional unfolding of `TauCeti.SerreGraph.carvingWidth`. -/
lemma carvingWidth_def (Γ : SerreGraph.{u, v}) :
    Γ.carvingWidth = sInf {k : ℕ | Γ.HasCarvingWidthLe k} := (rfl)

private abbrev BCV (m : ℕ) := Fin (m + 1) ⊕ (Fin (m + 1) ⊕ Bool)

private def binaryCaterpillar (m : ℕ) : SimpleGraph (BCV m) where
  Adj
    | .inl i, .inl j => (SimpleGraph.pathGraph (m + 1)).Adj i j
    | .inl i, .inr (.inl j) | .inr (.inl j), .inl i => i = j
    | .inl i, .inr (.inr true) | .inr (.inr true), .inl i => i.1 = 0
    | .inl i, .inr (.inr false) | .inr (.inr false), .inl i => i.1 = m
    | _, _ => False
  symm := ⟨fun x y h ↦ by rcases x with _ | (_ | ⟨_ | _⟩) <;> rcases y with _ | (_ | ⟨_ | _⟩) <;>
    first | exact SimpleGraph.Adj.symm h | exact h⟩
  loopless := ⟨fun x h ↦ by rcases x with i | (_ | ⟨_ | _⟩); exacts
    [(SimpleGraph.pathGraph (m + 1)).loopless.irrefl i h, h, h, h]⟩

private lemma binaryCaterpillar_neighborSet_inr_inl (m : ℕ) (j : Fin (m + 1)) :
    (binaryCaterpillar m).neighborSet (.inr (.inl j)) = {.inl j} := by
  ext y; rcases y with _ | (_ | ⟨_ | _⟩) <;> dsimp [binaryCaterpillar] <;> simp [eq_comm]

private lemma binaryCaterpillar_neighborSet_inr_bool (m : ℕ) (b : Bool) :
    (binaryCaterpillar m).neighborSet (.inr (.inr b)) =
      {.inl (if b then ⟨0, Nat.zero_lt_succ m⟩ else ⟨m, Nat.lt_succ_self m⟩)} := by
  ext y; rcases y with j | (_ | _) <;> cases b <;> simp only [SimpleGraph.mem_neighborSet,
    Set.mem_singleton_iff, binaryCaterpillar, ↓reduceIte, Sum.inl.injEq, reduceCtorEq]
  exacts [⟨fun h ↦ Fin.ext h, congrArg Fin.val⟩, ⟨fun h ↦ Fin.ext h, congrArg Fin.val⟩]

private lemma binaryCaterpillar_ncard_inl (m : ℕ) (i : Fin (m + 1)) :
    ((binaryCaterpillar m).neighborSet (.inl i)).ncard = 3 := by
  let u₁ : BCV m := .inr (.inl i)
  let u₂ : BCV m := if 0 < i.1 then .inl ⟨i.1 - 1, by omega⟩ else .inr (.inr true)
  let u₃ : BCV m := if h : i.1 < m then .inl ⟨i.1 + 1, by omega⟩ else .inr (.inr false)
  have h23 : u₂ ≠ u₃ := by
    dsimp [u₂, u₃]; split_ifs
    exacts [fun h ↦ by have := congrArg Fin.val (Sum.inl.inj h); dsimp at this; omega,
      by simp, by simp, by simp]
  have hset : (binaryCaterpillar m).neighborSet (.inl i) = {u₁, u₂, u₃} := by
    ext y; simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases y with j | (j | ⟨_ | _⟩) <;> dsimp [binaryCaterpillar, u₁, u₂, u₃]
    · have hj := j.isLt; rw [SimpleGraph.pathGraph_adj]; split_ifs <;>
        simp only [Sum.inl.injEq, Fin.ext_iff, false_or, or_false, iff_false] <;> omega
    · split_ifs <;> simp [eq_comm]
    all_goals split_ifs <;> simp only [Sum.inr.injEq, reduceCtorEq, Bool.false_eq_true,
      Bool.true_eq_false, false_or, or_false, iff_true, iff_false] <;> omega
  rw [hset, Set.ncard_insert_of_notMem (by dsimp [u₁, u₂, u₃]; split_ifs <;> simp),
    Set.ncard_pair h23]

private lemma isBinaryTree_binaryCaterpillar (m : ℕ) : (binaryCaterpillar m).IsBinaryTree := by
  classical
  have hsp (i : Fin (m + 1)) : (binaryCaterpillar m).Reachable (.inl 0) (.inl i) :=
    ((SimpleGraph.connected_pathGraph_add_one m) 0 i).map ⟨Sum.inl, id⟩
  have hall : ∀ x, (binaryCaterpillar m).Reachable (.inl 0) x
    | .inl i => hsp i | .inr (.inl j) => (hsp j).trans (SimpleGraph.Adj.reachable (rfl : j = j))
    | .inr (.inr b) => (hsp (if b then ⟨0, Nat.zero_lt_succ m⟩ else
        ⟨m, Nat.lt_succ_self m⟩)).trans (SimpleGraph.Adj.reachable (by cases b <;> rfl))
  have hdeg : ∀ x, ((binaryCaterpillar m).neighborSet x).ncard = 1 ∨
      ((binaryCaterpillar m).neighborSet x).ncard = 3
    | .inl i => .inr (binaryCaterpillar_ncard_inl m i)
    | .inr (.inl _) => .inl (by rw [binaryCaterpillar_neighborSet_inr_inl, Set.ncard_singleton])
    | .inr (.inr _) => .inl (by rw [binaryCaterpillar_neighborSet_inr_bool, Set.ncard_singleton])
  have hsum : ∑ v, (binaryCaterpillar m).degree v = 4 * m + 6 := by
    simp [← SimpleGraph.ncard_neighborSet, binaryCaterpillar_ncard_inl,
      binaryCaterpillar_neighborSet_inr_inl, binaryCaterpillar_neighborSet_inr_bool]; omega
  have := (binaryCaterpillar m).sum_degrees_eq_twice_card_edges
  have : Nat.card (BCV m) = 2 * m + 4 := by simp [BCV]; omega
  have : Nat.card ↑(binaryCaterpillar m).edgeSet = (binaryCaterpillar m).edgeFinset.card :=
    Nat.card_eq_fintype_card.trans (Set.toFinset_card _).symm
  refine ⟨⟨inferInstance, SimpleGraph.isTree_iff_connected_and_card.mpr
    ⟨(SimpleGraph.connected_iff _).mpr ⟨fun x y ↦ (hall x).symm.trans (hall y), ⟨.inl 0⟩⟩,
      by omega⟩, fun x ↦ by rcases hdeg x with h | h <;> omega⟩, hdeg⟩

/-- Every finite Serre graph admits a carving decomposition on some `Fin n`. -/
theorem exists_carvingDecomposition_of_finite (Γ : SerreGraph.{u, v}) [Finite Γ.V] :
    ∃ (n : ℕ), Nonempty (Γ.CarvingDecomposition (Fin n)) := by
  let _ := Fintype.ofFinite Γ.V
  by_cases hle : Fintype.card Γ.V ≤ 2
  · exact ⟨2, ⟨⟨SimpleGraph.pathGraph 2, SimpleGraph.isBinaryTree_pathGraph_two,
      fun v ↦ Fin.castLE hle (Fintype.equivFin Γ.V v),
      (Fin.castLE_injective hle).comp (Fintype.equivFin Γ.V).injective,
      fun _ ↦ SimpleGraph.mem_leafSet_pathGraph_two _⟩⟩⟩
  · let m := Fintype.card Γ.V - 3; have hm : Fintype.card Γ.V = m + 3 := by omega
    let eqV : Γ.V ≃ (Fin (m + 1) ⊕ Bool) := (Fintype.equivFin Γ.V).trans
      ((finCongr hm).trans (Fintype.equivFinOfCardEq (by simp)).symm)
    let D0 : Γ.CarvingDecomposition (BCV m) := ⟨binaryCaterpillar m,
      isBinaryTree_binaryCaterpillar m, Sum.inr ∘ eqV, Sum.inr_injective.comp eqV.injective,
      fun v ↦ SimpleGraph.mem_leafSet_iff_ncard_eq_one.mpr <| by
        dsimp; cases eqV v <;> simp [binaryCaterpillar_neighborSet_inr_inl,
          binaryCaterpillar_neighborSet_inr_bool]⟩
    exact ⟨_, ⟨D0.mapIso (SimpleGraph.Iso.map (Fintype.equivFin _) D0.tree)⟩⟩

/-- Every finite Serre graph satisfies `Γ.HasCarvingWidthLe k` for some `k : ℕ`. -/
theorem exists_hasCarvingWidthLe_of_finite (Γ : SerreGraph.{u, v}) [Finite Γ.V] :
    ∃ k : ℕ, Γ.HasCarvingWidthLe k :=
  let ⟨n, ⟨D⟩⟩ := Γ.exists_carvingDecomposition_of_finite; ⟨D.width, n, D, le_rfl⟩

/-- On a finite Serre graph, `Γ.carvingWidth` is attained by a carving decomposition. -/
theorem hasCarvingWidthLe_carvingWidth (Γ : SerreGraph.{u, v}) [Finite Γ.V] :
    Γ.HasCarvingWidthLe Γ.carvingWidth :=
  Nat.sInf_mem (s := {k : ℕ | Γ.HasCarvingWidthLe k}) Γ.exists_hasCarvingWidthLe_of_finite

/-- `Γ.carvingWidth ≤ k` if and only if `Γ.HasCarvingWidthLe k`. -/
@[simp, grind =] theorem carvingWidth_le_iff (Γ : SerreGraph.{u, v}) [Finite Γ.V] {k : ℕ} :
    Γ.carvingWidth ≤ k ↔ Γ.HasCarvingWidthLe k :=
  ⟨fun h ↦ Γ.hasCarvingWidthLe_carvingWidth.mono h, fun h ↦ Nat.sInf_le h⟩

/-- Every finite Serre graph satisfies `Γ.cutCard {v} ≤ Γ.carvingWidth` for all `v : Γ.V`. -/
theorem cutCard_singleton_le_carvingWidth (Γ : SerreGraph.{u, v}) [Finite Γ.V] (v : Γ.V) :
    Γ.cutCard {v} ≤ Γ.carvingWidth :=
  let ⟨_, D, hD⟩ := Γ.hasCarvingWidthLe_carvingWidth; (D.cutCard_singleton_le_width v).trans hD

private lemma sym2_val_eq_iff {α : Type*} {p : α → Prop} (x y u v : Subtype p) :
    s(x.1, y.1) = s(u.1, v.1) ↔ s(x, y) = s(u, v) := by simp only [Sym2.eq_iff, Subtype.ext_iff]

private lemma reachable_deleteEdges_side {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    {e₂ : Sym2 β} {s t b : α} (f : ∀ x ∈ G.treeEdgeSide s t, β)
    (hmap : ∀ ⦃x y⦄ (hx : x ∈ G.treeEdgeSide s t) (hy : y ∈ G.treeEdgeSide s t),
      (G.deleteEdges {s(s, t)}).Adj x y → (H.deleteEdges {e₂}).Adj (f x hx) (f y hy))
    (h : (G.deleteEdges {s(s, t)}).Reachable s b) :
    (H.deleteEdges {e₂}).Reachable (f s (G.self_mem_treeEdgeSide s t)) (f b h) := by
  let rec go : ∀ {a c : α} (ha : a ∈ G.treeEdgeSide s t) (hc : c ∈ G.treeEdgeSide s t),
      (G.deleteEdges {s(s, t)}).Walk a c → (H.deleteEdges {e₂}).Reachable (f a ha) (f c hc)
    | _, _, _, _, .nil => .refl _
    | _, _, ha, hc, .cons hs q =>
      have hy := ha.trans (SimpleGraph.Adj.reachable hs)
      (SimpleGraph.Adj.reachable (hmap ha hy hs)).trans (go hy hc q)
  exact h.elim fun q ↦ go (G.self_mem_treeEdgeSide s t) h q

private lemma prune_step {I : Type w} (Γ : SerreGraph.{u, v}) (hcard : 2 ≤ Nat.card Γ.V)
    (D : Γ.CarvingDecomposition I) (hnot : ¬ D.IsBijective) :
    ∃ (I' : Type w) (D' : Γ.CarvingDecomposition I'),
      Nat.card I' < Nat.card I ∧ D'.width ≤ D.width := by
  classical
  have := D.isBinary.finite; have := Finite.of_injective D.leafMap D.injective_leafMap
  let _ := Fintype.ofFinite I; let _ := Fintype.ofFinite Γ.V; have htree := D.isBinary.isTree
  obtain ⟨ℓ, hℓ_leaf, hℓ_nmem⟩ := Set.exists_of_ssubset (lt_of_le_of_ne
    (Set.range_subset_iff.mpr D.mem_leafSet) fun h ↦ hnot (D.isBijective_iff.mpr h))
  obtain ⟨p, hℓp, hℓ_uniq⟩ := SimpleGraph.mem_leafSet_iff.mp hℓ_leaf
  have hℓp_ne := D.tree.ne_of_adj hℓp
  have hp_deg3 : (D.tree.neighborSet p).ncard = 3 := (D.isBinary.2 p).resolve_left fun hp1 ↦ by
    have hnb : D.tree.neighborSet p = {ℓ} := (Set.eq_of_subset_of_ncard_le
      (Set.singleton_subset_iff.mpr hℓp.symm) (by rw [hp1, Set.ncard_singleton])).symm
    have hstay {x y : I} (w : D.tree.Walk x y) : x = ℓ ∨ x = p → y = ℓ ∨ y = p := by
      induction w with | nil => exact id | @cons _ _ _ h _ ih =>
        rintro (hx | hx); exacts [ih (.inr (hℓ_uniq _ (hx ▸ h))), ih (.inl (hnb.subset (hx ▸ h)))]
    obtain ⟨v₁, v₂, hne⟩ := (Fintype.one_lt_card_iff (α := Γ.V)).mp
      (by rw [← Nat.card_eq_fintype_card]; omega)
    have hfv (v) := (hstay (htree.connected ℓ (D.leafMap v)).some (.inl rfl)).resolve_left
      fun h ↦ hℓ_nmem ⟨v, h⟩
    exact hne (D.injective_leafMap ((hfv v₁).trans (hfv v₂).symm))
  obtain ⟨a, ⟨hpa, haℓ⟩, b, ⟨hpb, hbℓ⟩, hab_ne⟩ := (Set.one_lt_ncard
    (Set.toFinite (D.tree.neighborSet p \ {ℓ}))).mp
      (by rw [Set.ncard_sdiff_singleton_of_mem hℓp.symm, hp_deg3]; decide)
  have hap_ne := D.tree.ne_of_adj hpa.symm; have hbp_ne := D.tree.ne_of_adj hpb.symm
  have hnb_p : D.tree.neighborSet p = {ℓ, a, b} := (Set.eq_of_subset_of_ncard_le
    (fun z hz ↦ by rcases hz with rfl | rfl | rfl <;> [exact hℓp.symm; exact hpa; exact hpb])
    (by rw [hp_deg3, Set.ncard_insert_of_notMem (by simp [Ne.symm haℓ, Ne.symm hbℓ]),
      Set.ncard_pair hab_ne])).symm
  have hab_nadj : ¬ D.tree.Adj a b := fun hab ↦ Set.disjoint_left.mp
    (htree.disjoint_treeEdgeSide hpa.symm) (SimpleGraph.Adj.reachable <|
      SimpleGraph.deleteEdges_adj.mpr
        ⟨hab, fun h ↦ hbp_ne (by simpa [Sym2.eq_iff, hap_ne] using h)⟩)
    (SimpleGraph.Adj.reachable <| SimpleGraph.deleteEdges_adj.mpr
      ⟨hpb, fun h ↦ hab_ne.symm (by simpa [Sym2.eq_iff, hap_ne.symm] using h)⟩)
  let I' := {x : I // x ≠ ℓ ∧ x ≠ p}; let a' : I' := ⟨a, haℓ, hap_ne⟩
  let b' : I' := ⟨b, hbℓ, hbp_ne⟩; have ha'b' : a' ≠ b' := fun h ↦ hab_ne (congrArg Subtype.val h)
  let T' : SimpleGraph I' :=
    { Adj x y := D.tree.Adj x.1 y.1 ∨ (x = a' ∧ y = b') ∨ (x = b' ∧ y = a')
      symm := ⟨fun _ _ h ↦ by
        rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [.inl h.symm, .inr (.inr ⟨rfl, rfl⟩), .inr (.inl ⟨rfl, rfl⟩)]⟩
      loopless := ⟨fun x ↦ by
        rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        exacts [D.tree.loopless.irrefl x h, ha'b' (h1.symm.trans h2),
          ha'b'.symm (h1.symm.trans h2)]⟩ }
  have hT'_conn : T'.Connected := by
    let rep (x : I) : I' := if hx : x ≠ ℓ ∧ x ≠ p then ⟨x, hx⟩ else a'
    have rep_p {z : I} (hz : z ≠ ℓ ∧ z ≠ p) (hzp : D.tree.Adj z p) : T'.Reachable ⟨z, hz⟩ a' := by
      rcases (hnb_p ▸ hzp.symm : z ∈ ({ℓ, a, b} : Set I)) with rfl | rfl | rfl
      exacts [(hz.1 rfl).elim, .refl _, SimpleGraph.Adj.reachable (.inr (.inr ⟨rfl, rfl⟩))]
    have hstep {x y : I} (hxy : D.tree.Adj x y) : T'.Reachable (rep x) (rep y) := by
      dsimp [rep]; split_ifs with hx hy hy; exacts [SimpleGraph.Adj.reachable (.inl hxy),
        if hyℓ : y = ℓ then (hx.2 (hℓ_uniq x (hyℓ ▸ hxy.symm))).elim
        else rep_p hx ((by tauto : y = p) ▸ hxy), if hxℓ : x = ℓ then
          (hy.2 (hℓ_uniq y (hxℓ ▸ hxy))).elim
        else (rep_p hy ((by tauto : x = p) ▸ hxy.symm)).symm, .refl _]
    let rec hwalk : ∀ {x y : I}, D.tree.Walk x y → T'.Reachable (rep x) (rep y)
      | _, _, .nil => .refl _ | _, _, .cons h q => (hstep h).trans (hwalk q)
    exact (SimpleGraph.connected_iff _).mpr ⟨fun u' v' ↦ by
      simpa [rep, u'.2, v'.2] using hwalk (htree.connected u'.1 v'.1).some, ⟨a'⟩⟩
  have hdeg_end (x' y' : I') (hpx : D.tree.Adj p x'.1) (hnxy : ¬ D.tree.Adj x'.1 y'.1)
      (hiff : ∀ z' : I', T'.Adj x' z' ↔ D.tree.Adj x'.1 z'.1 ∨ z' = y') :
      (T'.neighborSet x').ncard = (D.tree.neighborSet x'.1).ncard := by
    have himg : Subtype.val '' T'.neighborSet x' =
        insert y'.1 (D.tree.neighborSet x'.1 \ {p}) := by
      ext z; simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Set.mem_insert_iff,
        Set.mem_sdiff, Set.mem_singleton_iff, Subtype.exists, hiff]
      exact ⟨by rintro ⟨_, hw, (h | rfl), rfl⟩; exacts [.inr ⟨h, hw.2⟩, .inl rfl],
        by rintro (rfl | ⟨h, hp⟩); exacts [⟨y'.1, y'.2, .inr rfl, rfl⟩,
          ⟨z, ⟨fun h' ↦ x'.2.2 (hℓ_uniq x'.1 (h' ▸ h.symm)), hp⟩, .inl h, rfl⟩]⟩
    have := (Set.ncard_pos (Set.toFinite (D.tree.neighborSet x'.1))).mpr ⟨p, hpx.symm⟩
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg,
      Set.ncard_insert_of_notMem (by rintro ⟨h, _⟩; exact hnxy h) (Set.toFinite _),
      Set.ncard_sdiff_singleton_of_mem hpx.symm]; omega
  have hdeg_eq (x' : I') : (T'.neighborSet x').ncard = (D.tree.neighborSet x'.1).ncard := by
    by_cases hxa : x' = a'; · subst hxa; exact hdeg_end a' b' hpa hab_nadj (by simp [T', ha'b'])
    by_cases hxb : x' = b'
    · subst hxb; exact hdeg_end b' a' hpb (hab_nadj ·.symm) (by simp [T', ha'b'.symm])
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective,
      show Subtype.val '' T'.neighborSet x' = D.tree.neighborSet x'.1 from Set.ext fun z ↦ by
        simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Subtype.exists]
        refine ⟨fun ⟨_, _, h, rfl⟩ ↦ ?_, fun hxz ↦ ?_⟩
        · rcases h with h | ⟨h1, _⟩ | ⟨h1, _⟩; exacts [h, (hxa h1).elim, (hxb h1).elim]
        · have hzp : z ≠ p := fun h ↦ by
            rcases (hnb_p ▸ h ▸ hxz.symm : x'.1 ∈ ({ℓ, a, b} : Set I)) with h1 | h1 | h1
            exacts [x'.2.1 h1, hxa (Subtype.ext h1), hxb (Subtype.ext h1)]
          exact ⟨z, ⟨fun h ↦ x'.2.2 (hℓ_uniq x'.1 (h ▸ hxz.symm)), hzp⟩, .inl hxz, rfl⟩]
  let e : I' ⊕ Bool ≃ I := ⟨Sum.elim Subtype.val (if · then ℓ else p),
    fun x ↦ if hx : x ≠ ℓ ∧ x ≠ p then .inl ⟨x, hx⟩ else .inr (decide (x = ℓ)),
    fun | .inl ⟨_, hx⟩ => by simp [hx] | .inr b => by cases b <;> simp [hℓp_ne.symm], fun x ↦ by
      by_cases hx : x ≠ ℓ ∧ x ≠ p; · simp [hx]
      · by_cases hxℓ : x = ℓ; exacts [by simp [hxℓ], by simp [show x = p by tauto, hℓp_ne.symm]]⟩
  let _ := Fintype.ofFinite I'; have hcard_V' : Nat.card I' + 2 = Nat.card I := by
    simpa [Nat.card_eq_fintype_card] using Fintype.card_congr e
  have hT'_tree : T'.IsTree := by
    have hsum_I : ∑ x : I, (D.tree.neighborSet x).ncard =
        (∑ x' : I', (D.tree.neighborSet x'.1).ncard) + 4 := by
      rw [← Fintype.sum_equiv e (fun z ↦ (D.tree.neighborSet (e z)).ncard) _ fun _ ↦ rfl,
        Fintype.sum_sum_type, Fintype.sum_bool]
      dsimp [e]; rw [SimpleGraph.mem_leafSet_iff_ncard_eq_one.mp hℓ_leaf, hp_deg3]
    have ht1 := T'.sum_degrees_eq_twice_card_edges
    have ht2 := D.tree.sum_degrees_eq_twice_card_edges
    simp only [← SimpleGraph.ncard_neighborSet, hdeg_eq] at ht1 ht2
    have := (SimpleGraph.isTree_iff_connected_and_card.mp htree).2
    have : Nat.card ↑T'.edgeSet = T'.edgeFinset.card :=
      Nat.card_eq_fintype_card.trans (Set.toFinset_card _).symm
    have : Nat.card ↑D.tree.edgeSet = D.tree.edgeFinset.card :=
      Nat.card_eq_fintype_card.trans (Set.toFinset_card _).symm
    exact SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hT'_conn, by omega⟩
  have hlv (v : Γ.V) := SimpleGraph.mem_leafSet_iff_ncard_eq_one.mp (D.mem_leafSet v)
  have hleaf_ok (v : Γ.V) : D.leafMap v ≠ ℓ ∧ D.leafMap v ≠ p :=
    ⟨fun h ↦ hℓ_nmem ⟨v, h⟩, fun h ↦ by have h1 := hlv v; rw [h, hp_deg3] at h1; omega⟩
  let D' : Γ.CarvingDecomposition I' :=
    ⟨T', ⟨⟨inferInstance, hT'_tree, fun x' ↦ by rw [hdeg_eq]; exact D.isBinary.1.2.2 x'.1⟩,
      fun x' ↦ by rw [hdeg_eq]; exact D.isBinary.2 x'.1⟩, fun v ↦ ⟨D.leafMap v, hleaf_ok v⟩,
      fun _ _ h ↦ D.injective_leafMap (congrArg Subtype.val h),
      fun v ↦ SimpleGraph.mem_leafSet_iff_ncard_eq_one.mpr (by rw [hdeg_eq]; exact hlv v)⟩
  have hside_ab : D'.edgeSideVerts a' b' = D.edgeSideVerts a p := by
    ext v
    simp only [CarvingDecomposition.mem_edgeSideVerts_iff, SimpleGraph.mem_treeEdgeSide_iff]
    refine ⟨fun ⟨w⟩ ↦ w.reachable.map ⟨Subtype.val, fun {u1 u2} hs ↦ ?_⟩, fun hw ↦ ?_⟩
    · rw [SimpleGraph.deleteEdges_adj] at hs ⊢; rcases hs.1 with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨h, fun heq ↦ (Sym2.eq_iff.mp heq).elim
        (fun ⟨_, h2⟩ ↦ u2.2.2 h2) (fun ⟨h1, _⟩ ↦ u1.2.2 h1)⟩,
        (hs.2 rfl).elim, (hs.2 Sym2.eq_swap).elim]
    · have hstay (u : I) (hu : u ∈ D.tree.treeEdgeSide a p) : u ≠ ℓ ∧ u ≠ p :=
        ⟨fun h ↦ Set.disjoint_left.mp (htree.disjoint_treeEdgeSide hpa.symm) (h ▸ hu)
          (SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr ⟨hℓp.symm, fun heq ↦
            (Sym2.eq_iff.mp heq).elim (fun ⟨_, h2⟩ ↦ haℓ h2.symm) (fun ⟨_, h2⟩ ↦ hℓp_ne h2)⟩)),
          fun h ↦ htree.notMem_treeEdgeSide hpa.symm (h ▸ hu)⟩
      refine reachable_deleteEdges_side (fun u hu ↦ (⟨u, hstay u hu⟩ : I'))
        (fun {_ _} _ _ hs ↦ ?_) hw
      rw [SimpleGraph.deleteEdges_adj] at hs ⊢; refine ⟨.inl hs.1, fun heq ↦ ?_⟩
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rw [Subtype.ext_iff] at h1 h2 <;> dsimp [a', b'] at h1 h2
      exacts [hab_nadj (h1 ▸ h2 ▸ hs.1), hab_nadj (h1 ▸ h2 ▸ hs.1.symm)]
  have hwidth : D'.width ≤ D.width := by
    rw [CarvingDecomposition.width_le_iff]; intro x' y' hxy'
    by_cases he : s(x', y') = s(a', b')
    · have hw : D'.edgeWidth x' y' = D'.edgeWidth a' b' := by
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [rfl, D'.edgeWidth_symm hxy']
      rw [hw, CarvingDecomposition.edgeWidth_def, hside_ab]; exact D.edgeWidth_le_width hpa.symm
    · have hxy : D.tree.Adj x'.1 y'.1 := by
        rcases hxy' with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [h, (he rfl).elim, (he Sym2.eq_swap).elim]
      have hmono {u' v' : I'} (huv : D.tree.Adj u'.1 v'.1)
          (hp_not : p ∉ D.tree.treeEdgeSide u'.1 v'.1) :
          D'.edgeSideVerts u' v' = D.edgeSideVerts u'.1 v'.1 := by
        have hp_other : p ∈ D.tree.treeEdgeSide v'.1 u'.1 := by
          rwa [← htree.compl_treeEdgeSide huv]
        have hbad (z : I) (hpz : D.tree.Adj p z) (hz : z ∈ D.tree.treeEdgeSide u'.1 v'.1) :
            False := Set.disjoint_left.mp (htree.disjoint_treeEdgeSide huv) hz
          (hp_other.trans (SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr ⟨hpz,
            fun heq ↦ (Sym2.eq_iff.mp heq).elim
              (fun ⟨h1, _⟩ ↦ v'.2.2 h1.symm) (fun ⟨h1, _⟩ ↦ u'.2.2 h1.symm)⟩)))
        ext w
        simp only [CarvingDecomposition.mem_edgeSideVerts_iff, SimpleGraph.mem_treeEdgeSide_iff]
        refine ⟨fun ⟨q⟩ ↦ ?_, fun hw ↦ ?_⟩
        · let rec hstay : ∀ {w1 w2 : I'}, (T'.deleteEdges {s(u', v')}).Walk w1 w2 →
              w1.1 ∈ D.tree.treeEdgeSide u'.1 v'.1 → w2.1 ∈ D.tree.treeEdgeSide u'.1 v'.1
            | _, _, .nil, hw1 => hw1
            | _, _, .cons hs r, hw1 => by
              rw [SimpleGraph.deleteEdges_adj] at hs
              rcases hs.1 with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hstay r (hw1.trans (SimpleGraph.Adj.reachable
                  (SimpleGraph.deleteEdges_adj.mpr
                    ⟨h, fun heq ↦ hs.2 ((sym2_val_eq_iff _ _ _ _).mp heq)⟩)))
              exacts [(hbad a hpa hw1).elim, (hbad b hpb hw1).elim]
          exact hstay q (D.tree.self_mem_treeEdgeSide u'.1 v'.1)
        · have hok (z : I) (hz : z ∈ D.tree.treeEdgeSide u'.1 v'.1) : z ≠ ℓ ∧ z ≠ p :=
            ⟨fun h ↦ hbad ℓ hℓp.symm (h ▸ hz), fun h ↦ hp_not (h ▸ hz)⟩
          refine reachable_deleteEdges_side (fun z hz ↦ (⟨z, hok z hz⟩ : I'))
            (fun {y1 y2} hy1 hy2 hs ↦ ?_) hw
          rw [SimpleGraph.deleteEdges_adj] at hs ⊢; exact ⟨.inl hs.1, fun heq ↦
            hs.2 ((sym2_val_eq_iff ⟨y1, hok y1 hy1⟩ ⟨y2, hok y2 hy2⟩ u' v').mpr heq)⟩
      rcases htree.mem_treeEdgeSide_or hxy p with hp | hp
      · rw [D'.edgeWidth_symm hxy', CarvingDecomposition.edgeWidth_def,
          hmono hxy.symm (Set.disjoint_left.mp (htree.disjoint_treeEdgeSide hxy) hp)]
        exact D.edgeWidth_le_width hxy.symm
      · rw [CarvingDecomposition.edgeWidth_def,
          hmono hxy (Set.disjoint_right.mp (htree.disjoint_treeEdgeSide hxy) hp)]
        exact D.edgeWidth_le_width hxy
  exact ⟨I', D', hcard_V' ▸ Nat.lt_add_of_pos_right (by decide), hwidth⟩

/-- **Unlabelled-leaf pruning**: every carving decomposition of a Serre graph with at least `2`
vertices can be pruned into a bijective carving decomposition on `Fin m` of no greater width. -/
theorem exists_isBijective_carvingDecomposition_le_width {I : Type w} (Γ : SerreGraph.{u, v})
    (hcard : 2 ≤ Nat.card Γ.V) (D : Γ.CarvingDecomposition I) :
    ∃ (m : ℕ) (D' : Γ.CarvingDecomposition (Fin m)), D'.IsBijective ∧ D'.width ≤ D.width := by
  suffices h : ∀ (N : ℕ) (I : Type w) (D : Γ.CarvingDecomposition I), Nat.card I = N →
      ∃ (m : ℕ) (D' : Γ.CarvingDecomposition (Fin m)), D'.IsBijective ∧ D'.width ≤ D.width from
    h (Nat.card I) I D rfl
  intro N; induction N using Nat.strong_induction_on with | ind N ih =>
    intro J E hN; by_cases hbij : E.IsBijective
    · have : Finite J := E.isBinary.finite; let _ := Fintype.ofFinite J
      let iso := SimpleGraph.Iso.map (Fintype.equivFin J) E.tree
      exact ⟨_, E.mapIso iso, (E.isBijective_mapIso_iff iso).mpr hbij, (E.width_mapIso iso).le⟩
    · obtain ⟨J', E', hlt, hle⟩ := prune_step Γ hcard E hbij
      obtain ⟨m, E'', hbij'', hle''⟩ := ih _ (hN ▸ hlt) J' E' rfl
      exact ⟨m, E'', hbij'', hle''.trans hle⟩

end CarvingDecompositions

section LinkedBondAndCutOrder

/-- Minimum cut capacity separating `A` from `B` in `Γ`. -/
noncomputable def mcut (Γ : SerreGraph.{u, v}) (A B : Set Γ.V) : ℕ :=
  sInf {k : ℕ | ∃ X : Set Γ.V, A ⊆ X ∧ Disjoint X B ∧ k = Γ.cutCard X}

/-- Definitional unfolding of `TauCeti.SerreGraph.mcut`. -/
lemma mcut_def (Γ : SerreGraph.{u, v}) (A B : Set Γ.V) :
    Γ.mcut A B = sInf {k : ℕ | ∃ X : Set Γ.V, A ⊆ X ∧ Disjoint X B ∧ k = Γ.cutCard X} := (rfl)

/-- Any `(A, B)`-separating vertex cut gives an upper bound on `Γ.mcut A B`. -/
theorem mcut_le_cutCard (Γ : SerreGraph.{u, v}) {A B X : Set Γ.V}
    (hAX : A ⊆ X) (hXB : Disjoint X B) : Γ.mcut A B ≤ Γ.cutCard X :=
  Nat.sInf_le ⟨X, hAX, hXB, rfl⟩

/-- Lower-bound characterization of `Γ.mcut A B` when `A` and `B` are disjoint. -/
theorem le_mcut_iff (Γ : SerreGraph.{u, v}) {A B : Set Γ.V} (hAB : Disjoint A B) {k : ℕ} :
    k ≤ Γ.mcut A B ↔ ∀ X : Set Γ.V, A ⊆ X → Disjoint X B → k ≤ Γ.cutCard X :=
  ⟨fun h _ hAX hXB ↦ h.trans (Nat.sInf_le ⟨_, hAX, hXB, rfl⟩), fun h ↦ le_csInf
    ⟨Γ.cutCard A, A, Set.Subset.rfl, hAB, rfl⟩ (by rintro _ ⟨X, h1, h2, rfl⟩; exact h X h1 h2)⟩

/-- When `A` and `B` are disjoint, `Γ.mcut A B` is attained by an `(A, B)`-separating cut. -/
theorem exists_cutCard_eq_mcut (Γ : SerreGraph.{u, v}) {A B : Set Γ.V} (hAB : Disjoint A B) :
    ∃ X : Set Γ.V, A ⊆ X ∧ Disjoint X B ∧ Γ.cutCard X = Γ.mcut A B :=
  let ⟨X, hAX, hXB, hEq⟩ := Nat.sInf_mem (⟨Γ.cutCard A, A, Set.Subset.rfl, hAB, rfl⟩ :
    {k : ℕ | ∃ X : Set Γ.V, A ⊆ X ∧ Disjoint X B ∧ k = Γ.cutCard X}.Nonempty)
  ⟨X, hAX, hXB, hEq.symm⟩

/-- Symmetry of `TauCeti.SerreGraph.mcut`. -/
theorem mcut_comm (Γ : SerreGraph.{u, v}) (A B : Set Γ.V) : Γ.mcut A B = Γ.mcut B A := by
  have hs (P Q : Set Γ.V) : {k : ℕ | ∃ X, P ⊆ X ∧ Disjoint X Q ∧ k = Γ.cutCard X} ⊆
      {k : ℕ | ∃ X, Q ⊆ X ∧ Disjoint X P ∧ k = Γ.cutCard X} := fun _ ⟨X, h1, h2, h⟩ ↦
    ⟨Xᶜ, h2.subset_compl_left, Set.disjoint_compl_left_iff_subset.mpr h1,
      h ▸ (Γ.cutCard_compl X).symm⟩
  rw [mcut_def, mcut_def, Set.Subset.antisymm (hs A B) (hs B A)]

private lemma walk_avoid_reach {I : Type*} {T : SimpleGraph I} {e : Sym2 I} :
    ∀ {a b : I} (r : T.Walk a b), e ∉ r.edges → (T.deleteEdges {e}).Reachable a b
  | _, _, .nil, _ => .refl _
  | _, _, .cons h r', hr => (SimpleGraph.Adj.reachable <| SimpleGraph.deleteEdges_adj.mpr
      ⟨h, fun h1 ↦ hr (by simp [Set.mem_singleton_iff.mp h1])⟩).trans
      (walk_avoid_reach r' fun h1 ↦ hr (List.mem_cons_of_mem _ h1))

private lemma walk_isPath_split_edge {I : Type*} {T : SimpleGraph I} :
    ∀ {x y : I} (p : T.Walk x y), p.IsPath → ∀ {u v : I}, s(u, v) ∈ p.edges → T.Adj u v ∧
      ((x ∈ T.treeEdgeSide u v ∧ y ∈ T.treeEdgeSide v u) ∨
        (x ∈ T.treeEdgeSide v u ∧ y ∈ T.treeEdgeSide u v))
  | _, _, .nil, _, _, _, huv => by simp at huv
  | x, _, .cons hxz q, hp, u, v, huv => by
    have hnd := (List.nodup_cons.mp hp.isTrail.edges_nodup).1
    rcases List.mem_cons.mp huv with heq | hmem
    · have hq := walk_avoid_reach q (heq ▸ hnd)
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact ⟨by first | exact hxz | exact hxz.symm, by
          first
          | exact .inl ⟨T.self_mem_treeEdgeSide _ _,
              by simpa [SimpleGraph.mem_treeEdgeSide_iff, Sym2.eq_swap] using hq⟩
          | exact .inr ⟨T.self_mem_treeEdgeSide _ _,
              by simpa [SimpleGraph.mem_treeEdgeSide_iff, Sym2.eq_swap] using hq⟩⟩
    · obtain ⟨hadj, hor⟩ := walk_isPath_split_edge q hp.of_cons hmem
      have hst : (T.deleteEdges {s(u, v)}).Adj _ x := SimpleGraph.deleteEdges_adj.mpr ⟨hxz.symm,
        fun h ↦ hnd (by simpa [Sym2.eq_swap.trans (Set.mem_singleton_iff.mp h)] using hmem)⟩
      rcases hor with ⟨hz, hy⟩ | ⟨hz, hy⟩
      exacts [⟨hadj, .inl ⟨hz.trans (SimpleGraph.Adj.reachable hst), hy⟩⟩,
        ⟨hadj, .inr ⟨hz.trans (SimpleGraph.Adj.reachable (Sym2.eq_swap ▸ hst)), hy⟩⟩]

private lemma treeEdgeSide_subset_of_sep {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {s₁ t₁ s₂ u v : I} (h₁ : T.Adj s₁ t₁) (hs₂ : s₂ ∉ T.treeEdgeSide s₁ t₁)
    (huv : T.Adj u v) (hs₁_u : s₁ ∈ T.treeEdgeSide u v) (hs₂_v : s₂ ∈ T.treeEdgeSide v u) :
    T.treeEdgeSide s₁ t₁ ⊆ T.treeEdgeSide u v := by
  by_cases he : s(u, v) = s(s₁, t₁)
  · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Set.Subset.rfl, (hT.notMem_treeEdgeSide h₁.symm hs₁_u).elim]
  have ht₁_u := hs₁_u.trans (SimpleGraph.Adj.reachable <|
    SimpleGraph.deleteEdges_adj.mpr ⟨h₁, fun h ↦ he h.symm⟩)
  have hdisj := hT.disjoint_treeEdgeSide huv
  have hv_n : v ∉ T.treeEdgeSide s₁ t₁ := fun hv ↦ hs₂ (hv.trans <|
    reachable_deleteEdges_side (G := T) (s := v) (t := u) (fun x _ ↦ x) (fun {x _} hx _ hs ↦
      SimpleGraph.deleteEdges_adj.mpr ⟨(SimpleGraph.deleteEdges_adj.mp hs).1, fun hst ↦ by
        rcases Sym2.eq_iff.mp hst with ⟨rfl, _⟩ | ⟨rfl, _⟩
        exacts [Set.disjoint_left.mp hdisj hs₁_u hx, Set.disjoint_left.mp hdisj ht₁_u hx]⟩) hs₂_v)
  have hu_n : u ∉ T.treeEdgeSide s₁ t₁ := fun hu ↦ hv_n (hu.trans <|
    SimpleGraph.Adj.reachable <| SimpleGraph.deleteEdges_adj.mpr ⟨huv, fun h ↦ he h⟩)
  exact fun _ hx ↦ hs₁_u.trans (reachable_deleteEdges_side (G := T) (s := s₁) (t := t₁)
    (fun y _ ↦ y) (fun {a _} ha _ hs ↦ SimpleGraph.deleteEdges_adj.mpr
      ⟨(SimpleGraph.deleteEdges_adj.mp hs).1, fun hst ↦ by
        rcases Sym2.eq_iff.mp hst with ⟨rfl, _⟩ | ⟨rfl, _⟩; exacts [hu_n ha, hv_n ha]⟩) hx)

/-- Every edge along the tree path between two disjoint tree-edge sides bounds `mcut` above. -/
theorem CarvingDecomposition.mcut_edgeSideVerts_le_edgeWidth {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) {s₁ t₁ s₂ t₂ : I}
    (h₁ : D.tree.Adj s₁ t₁) (h₂ : D.tree.Adj s₂ t₂)
    (hdisj : Disjoint (D.tree.treeEdgeSide s₁ t₁) (D.tree.treeEdgeSide s₂ t₂))
    {p : D.tree.Walk s₁ s₂} (hp : p.IsPath) {u v : I} (huv : s(u, v) ∈ p.edges) :
    Γ.mcut (D.edgeSideVerts s₁ t₁) (D.edgeSideVerts s₂ t₂) ≤ D.edgeWidth u v := by
  obtain ⟨hadj, hor⟩ := walk_isPath_split_edge p hp huv
  have go {a b : I} (hab : D.tree.Adj a b) (ha : s₁ ∈ D.tree.treeEdgeSide a b)
      (hb : s₂ ∈ D.tree.treeEdgeSide b a) :
      Γ.mcut (D.edgeSideVerts s₁ t₁) (D.edgeSideVerts s₂ t₂) ≤ D.edgeWidth a b :=
    Γ.mcut_le_cutCard (Set.preimage_mono (treeEdgeSide_subset_of_sep D.isBinary.isTree h₁
      (Set.disjoint_right.mp hdisj (D.tree.self_mem_treeEdgeSide s₂ t₂)) hab ha hb))
      ((D.disjoint_edgeSideVerts hab).mono_right (Set.preimage_mono (treeEdgeSide_subset_of_sep
        D.isBinary.isTree h₂ (Set.disjoint_left.mp hdisj (D.tree.self_mem_treeEdgeSide s₁ t₁))
        hab.symm hb ha)))
  rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
  exacts [go hadj h1 h2, by rw [D.edgeWidth_symm hadj]; exact go hadj.symm h1 h2]

/-- `D` is *linked* if for any edges `{s₁, t₁}`, `{s₂, t₂}` with disjoint outer sides,
`mcut` between those sides equals `edgeWidth` on the `s₁`-`s₂` path. -/
def CarvingDecomposition.IsLinked {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) : Prop :=
  ∀ ⦃s₁ t₁ s₂ t₂ : I⦄, D.tree.Adj s₁ t₁ → D.tree.Adj s₂ t₂ →
    Disjoint (D.tree.treeEdgeSide s₁ t₁) (D.tree.treeEdgeSide s₂ t₂) →
    ∀ p : D.tree.Walk s₁ s₂, p.IsPath → ∃ u v : I, s(u, v) ∈ p.edges ∧
      Γ.mcut (D.edgeSideVerts s₁ t₁) (D.edgeSideVerts s₂ t₂) = D.edgeWidth u v

/-- Definitional unfolding of `CarvingDecomposition.IsLinked`. -/
lemma CarvingDecomposition.isLinked_def {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) :
    D.IsLinked = (∀ ⦃s₁ t₁ s₂ t₂ : I⦄, D.tree.Adj s₁ t₁ → D.tree.Adj s₂ t₂ →
      Disjoint (D.tree.treeEdgeSide s₁ t₁) (D.tree.treeEdgeSide s₂ t₂) →
      ∀ p : D.tree.Walk s₁ s₂, p.IsPath → ∃ u v : I, s(u, v) ∈ p.edges ∧
        Γ.mcut (D.edgeSideVerts s₁ t₁) (D.edgeSideVerts s₂ t₂) = D.edgeWidth u v) := (rfl)

/-- Equivalence unfolding `CarvingDecomposition.IsLinked`. -/
@[grind =] theorem CarvingDecomposition.isLinked_iff {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) :
    D.IsLinked ↔ ∀ ⦃s₁ t₁ s₂ t₂ : I⦄, D.tree.Adj s₁ t₁ → D.tree.Adj s₂ t₂ →
      Disjoint (D.tree.treeEdgeSide s₁ t₁) (D.tree.treeEdgeSide s₂ t₂) →
      ∀ p : D.tree.Walk s₁ s₂, p.IsPath → ∃ u v : I, s(u, v) ∈ p.edges ∧
        Γ.mcut (D.edgeSideVerts s₁ t₁) (D.edgeSideVerts s₂ t₂) = D.edgeWidth u v := Iff.rfl

/-- Lower-bound characterization of `CarvingDecomposition.IsLinked`. -/
theorem CarvingDecomposition.isLinked_iff_exists_le {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) :
    D.IsLinked ↔ ∀ ⦃s₁ t₁ s₂ t₂ : I⦄, D.tree.Adj s₁ t₁ → D.tree.Adj s₂ t₂ →
      Disjoint (D.tree.treeEdgeSide s₁ t₁) (D.tree.treeEdgeSide s₂ t₂) →
      ∀ p : D.tree.Walk s₁ s₂, p.IsPath → ∃ u v : I, s(u, v) ∈ p.edges ∧
        D.edgeWidth u v ≤ Γ.mcut (D.edgeSideVerts s₁ t₁) (D.edgeSideVerts s₂ t₂) :=
  ⟨fun h _ _ _ _ h₁ h₂ hd p hp ↦ let ⟨u, v, huv, heq⟩ := h h₁ h₂ hd p hp; ⟨u, v, huv, heq.ge⟩,
    fun h _ _ _ _ h₁ h₂ hd p hp ↦ let ⟨u, v, huv, hle⟩ := h h₁ h₂ hd p hp
      ⟨u, v, huv, le_antisymm (D.mcut_edgeSideVerts_le_edgeWidth h₁ h₂ hd hp huv) hle⟩⟩

/-- `D` is a *bond* carving if `Γ` is connected and every tree-edge side induces a connected
Serre subgraph of `Γ`. -/
def CarvingDecomposition.IsBond {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) : Prop :=
  Γ.Connected ∧ ∀ ⦃s t : I⦄, D.tree.Adj s t → (Γ.induce (D.edgeSideVerts s t)).Connected

/-- Definitional unfolding of `CarvingDecomposition.IsBond`. -/
lemma CarvingDecomposition.isBond_def {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) : D.IsBond = (Γ.Connected ∧
    ∀ ⦃s t : I⦄, D.tree.Adj s t → (Γ.induce (D.edgeSideVerts s t)).Connected) := (rfl)

/-- Equivalence unfolding `CarvingDecomposition.IsBond`. -/
@[grind =] theorem CarvingDecomposition.isBond_iff {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) : D.IsBond ↔
    Γ.Connected ∧ ∀ ⦃s t : I⦄, D.tree.Adj s t → (Γ.induce (D.edgeSideVerts s t)).Connected :=
  Iff.rfl

/-- Every bond carving decomposition is automatically bijective. -/
theorem CarvingDecomposition.IsBond.isBijective {Γ : SerreGraph.{u, v}} {I : Type w}
    {D : Γ.CarvingDecomposition I} (h : D.IsBond) : D.IsBijective := by
  rw [isBijective_iff]; ext ℓ; refine ⟨fun ⟨v, hv⟩ ↦ hv ▸ D.mem_leafSet v, fun hℓ ↦ ?_⟩
  obtain ⟨p, hℓp, hℓ_uniq⟩ := SimpleGraph.mem_leafSet_iff.mp hℓ
  obtain ⟨⟨v, hv⟩⟩ := ((connected_iff _).mp (h.2 hℓp)).1
  have he : D.tree.neighborSet ℓ \ {p} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hu ↦ hu.2 (hℓ_uniq _ hu.1)
  rw [mem_edgeSideVerts_iff, D.isBinary.isTree.treeEdgeSide_eq_singleton_union_biUnion hℓp,
    he] at hv; exact ⟨v, by simpa using hv⟩

/-- Any graph admitting a bond carving decomposition has at least `2` vertices. -/
theorem CarvingDecomposition.IsBond.two_le_card {Γ : SerreGraph.{u, v}} {I : Type w}
    {D : Γ.CarvingDecomposition I} (h : D.IsBond) : 2 ≤ Nat.card Γ.V := by
  have h2 := D.isBinary.two_le_ncard_leafSet
  rwa [← h.isBijective, Set.ncard_range_of_injective D.injective_leafMap] at h2

/-- Forest of edges of `D.tree` having edge width at least `k`. -/
def CarvingDecomposition.heavyGraph {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) (k : ℕ) : SimpleGraph I where
  Adj s t := D.tree.Adj s t ∧ k ≤ D.edgeWidth s t
  symm := ⟨fun {s t} ⟨hadj, hw⟩ ↦ ⟨hadj.symm, by rwa [D.edgeWidth_symm hadj.symm]⟩⟩
  loopless := ⟨fun s ⟨hadj, _⟩ ↦ D.tree.loopless.irrefl s hadj⟩

/-- Adjacency characterization for `CarvingDecomposition.heavyGraph`. -/
@[simp, grind =] theorem CarvingDecomposition.heavyGraph_adj_iff {Γ : SerreGraph.{u, v}}
    {I : Type w} (D : Γ.CarvingDecomposition I) (k : ℕ) {s t : I} :
    (D.heavyGraph k).Adj s t ↔ D.tree.Adj s t ∧ k ≤ D.edgeWidth s t := Iff.rfl

/-- `D.heavyGraph k` is a spanning subgraph of `D.tree`. -/
theorem CarvingDecomposition.heavyGraph_le {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) (k : ℕ) : D.heavyGraph k ≤ D.tree := fun _ _ h ↦ h.1

/-- `D.heavyGraph k` is acyclic. -/
theorem CarvingDecomposition.isAcyclic_heavyGraph {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) (k : ℕ) : (D.heavyGraph k).IsAcyclic :=
  D.isBinary.isTree.isAcyclic.anti (D.heavyGraph_le k)

/-- Number of edges of `D.tree` with width at least `k`. -/
noncomputable def CarvingDecomposition.heavyEdgeCount {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) (k : ℕ) : ℕ := (D.heavyGraph k).edgeSet.ncard

/-- Definitional unfolding of `CarvingDecomposition.heavyEdgeCount`. -/
lemma CarvingDecomposition.heavyEdgeCount_def {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) (k : ℕ) :
    D.heavyEdgeCount k = (D.heavyGraph k).edgeSet.ncard := (rfl)

/-- Number of connected components of `D.heavyGraph k`. -/
noncomputable def CarvingDecomposition.heavyCompCount {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) (k : ℕ) : ℕ := Nat.card (D.heavyGraph k).ConnectedComponent

/-- Definitional unfolding of `CarvingDecomposition.heavyCompCount`. -/
lemma CarvingDecomposition.heavyCompCount_def {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) (k : ℕ) :
    D.heavyCompCount k = Nat.card (D.heavyGraph k).ConnectedComponent := (rfl)

/-- Forest identity relating `heavyEdgeCount` and `heavyCompCount`. -/
theorem CarvingDecomposition.heavyEdgeCount_add_heavyCompCount {Γ : SerreGraph.{u, v}}
    {I : Type w} (D : Γ.CarvingDecomposition I) (k : ℕ) :
    D.heavyEdgeCount k + D.heavyCompCount k = Nat.card I :=
  have : Finite I := D.isBinary.finite
  (D.isAcyclic_heavyGraph k).ncard_edgeSet_add_card_connectedComponent

/-- Above `D.width`, `heavyEdgeCount` vanishes. -/
theorem CarvingDecomposition.heavyEdgeCount_eq_zero_of_width_lt {Γ : SerreGraph.{u, v}}
    {I : Type w} (D : Γ.CarvingDecomposition I) {k : ℕ} (hk : D.width < k) :
    D.heavyEdgeCount k = 0 := by
  have hem : (D.heavyGraph k).edgeSet = ∅ := Set.eq_empty_of_forall_notMem fun e ↦
    Sym2.ind (fun _ _ he ↦ absurd he.2 (not_le_of_gt ((D.edgeWidth_le_width he.1).trans_lt hk))) e
  rw [heavyEdgeCount_def, hem, Set.ncard_empty]

private lemma exists_edgeWidth_eq_width {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.CarvingDecomposition I) : ∃ s t : I, D.tree.Adj s t ∧ D.edgeWidth s t = D.width := by
  classical
  have := D.isBinary.finite; let _ := Fintype.ofFinite I
  obtain ⟨x, y, hxy⟩ := D.isBinary.nontrivial
  cases (D.isBinary.isTree.connected x y).some with
  | nil => exact (hxy rfl).elim
  | @cons _ z _ hadj _ =>
    obtain ⟨e, he, heq⟩ := Finset.exists_mem_eq_sup D.tree.edgeFinset
      ⟨s(x, z), by simpa using hadj⟩ (Sym2.lift ⟨D.edgeWidth, D.edgeWidth_symm_all⟩)
    rw [← D.width_eq_sup_edgeFinset] at heq
    exact Sym2.ind (fun s t he h ↦ ⟨s, t, by simpa using he, h.symm⟩) e he heq

/-- Seymour--Thomas cut-weight ordering on carving decompositions on `Fin n`. -/
def CutOrderLt (Γ : SerreGraph.{u, v}) (x y : Σ n, Γ.CarvingDecomposition (Fin n)) : Prop :=
  ∃ k : ℕ, x.2.heavyEdgeCount k < y.2.heavyEdgeCount k ∧
    ∀ j, k < j → x.2.heavyEdgeCount j = y.2.heavyEdgeCount j

/-- Definitional unfolding of `TauCeti.SerreGraph.CutOrderLt`. -/
lemma cutOrderLt_def (Γ : SerreGraph.{u, v}) (x y : Σ n, Γ.CarvingDecomposition (Fin n)) :
    Γ.CutOrderLt x y = (∃ k : ℕ, x.2.heavyEdgeCount k < y.2.heavyEdgeCount k ∧
      ∀ j, k < j → x.2.heavyEdgeCount j = y.2.heavyEdgeCount j) := (rfl)

/-- Equivalence unfolding `TauCeti.SerreGraph.CutOrderLt`. -/
@[grind =] theorem cutOrderLt_iff (Γ : SerreGraph.{u, v})
    {x y : Σ n, Γ.CarvingDecomposition (Fin n)} :
    Γ.CutOrderLt x y ↔ ∃ k : ℕ, x.2.heavyEdgeCount k < y.2.heavyEdgeCount k ∧
      ∀ j, k < j → x.2.heavyEdgeCount j = y.2.heavyEdgeCount j := Iff.rfl

/-- `CutOrderLt` is irreflexive. -/
theorem cutOrderLt_irrefl (Γ : SerreGraph.{u, v}) (x : Σ n, Γ.CarvingDecomposition (Fin n)) :
    ¬ Γ.CutOrderLt x x := fun ⟨_, hlt, _⟩ ↦ Nat.lt_irrefl _ hlt

/-- `CutOrderLt` is transitive. -/
theorem cutOrderLt_trans (Γ : SerreGraph.{u, v}) {x y z : Σ n, Γ.CarvingDecomposition (Fin n)}
    (hxy : Γ.CutOrderLt x y) (hyz : Γ.CutOrderLt y z) : Γ.CutOrderLt x z := by
  obtain ⟨k₁, h₁, e₁⟩ := hxy; obtain ⟨k₂, h₂, e₂⟩ := hyz
  rcases lt_trichotomy k₁ k₂ with hk | rfl | hk
  exacts [⟨k₂, (e₁ k₂ hk).symm ▸ h₂, fun j hj ↦ (e₁ j (hk.trans hj)).trans (e₂ j hj)⟩,
    ⟨k₁, h₁.trans h₂, fun j hj ↦ (e₁ j hj).trans (e₂ j hj)⟩,
    ⟨k₁, e₂ k₁ hk ▸ h₁, fun j hj ↦ (e₁ j hj).trans (e₂ j (hk.trans hj))⟩]

/-- `CutOrderLt` is asymmetric. -/
theorem cutOrderLt_asymm (Γ : SerreGraph.{u, v})
    {x y : Σ n, Γ.CarvingDecomposition (Fin n)} (hxy : Γ.CutOrderLt x y) :
    ¬ Γ.CutOrderLt y x := fun hyx ↦ Γ.cutOrderLt_irrefl x (Γ.cutOrderLt_trans hxy hyx)

/-- `CutOrderLt x y` implies `x.2.width ≤ y.2.width`. -/
theorem width_le_of_cutOrderLt (Γ : SerreGraph.{u, v})
    {x y : Σ n, Γ.CarvingDecomposition (Fin n)} (hxy : Γ.CutOrderLt x y) :
    x.2.width ≤ y.2.width := by
  by_contra hnot; have hlt : y.2.width < x.2.width := Nat.lt_of_not_le hnot
  obtain ⟨s, t, hadj, hw⟩ := exists_edgeWidth_eq_width x.2
  have hx_pos : 0 < x.2.heavyEdgeCount x.2.width := CarvingDecomposition.heavyEdgeCount_def _ _ ▸
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨s(s, t), by simp [hadj, hw]⟩
  have hy0 := y.2.heavyEdgeCount_eq_zero_of_width_lt hlt; obtain ⟨k, hlt_k, heq_k⟩ := hxy
  rcases lt_trichotomy k x.2.width with hk | rfl | hk
  exacts [by have := heq_k x.2.width hk; omega, by omega, by
    have := x.2.heavyEdgeCount_eq_zero_of_width_lt hk
    have := y.2.heavyEdgeCount_eq_zero_of_width_lt (hlt.trans hk); omega]

/-- For decompositions of the same tree size, `CutOrderLt` reverses `heavyCompCount`. -/
theorem cutOrderLt_iff_heavyCompCount_of_eq (Γ : SerreGraph.{u, v}) {n : ℕ}
    (D₁ D₂ : Γ.CarvingDecomposition (Fin n)) : Γ.CutOrderLt ⟨n, D₁⟩ ⟨n, D₂⟩ ↔
    ∃ k : ℕ, D₂.heavyCompCount k < D₁.heavyCompCount k ∧
      ∀ j, k < j → D₂.heavyCompCount j = D₁.heavyCompCount j := by
  have heq (r : ℕ) := (D₁.heavyEdgeCount_add_heavyCompCount r).trans
    (D₂.heavyEdgeCount_add_heavyCompCount r).symm
  simp only [cutOrderLt_iff]; constructor <;> rintro ⟨k, h1, h2⟩ <;>
    exact ⟨k, by have := heq k; omega, fun j hj ↦ by have := heq j; have := h2 j hj; omega⟩

private def cutOrderLtFrom (Γ : SerreGraph.{u, v}) (m : ℕ)
    (x y : Σ n, Γ.CarvingDecomposition (Fin n)) : Prop :=
  ∃ k < m, x.2.heavyEdgeCount k < y.2.heavyEdgeCount k ∧
    ∀ j, k < j → j < m → x.2.heavyEdgeCount j = y.2.heavyEdgeCount j

private lemma wellFounded_cutOrderLtFrom (Γ : SerreGraph.{u, v}) :
    ∀ m : ℕ, WellFounded (cutOrderLtFrom Γ m)
  | 0 => ⟨fun a ↦ Acc.intro a fun _ ⟨_, hk, _⟩ ↦ (Nat.not_lt_zero _ hk).elim⟩
  | m + 1 => Subrelation.wf (fun {x y} ⟨k, hk, hlt, heq⟩ ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkm | rfl
      · rw [InvImage, heq m hkm (Nat.lt_succ_self m)]
        exact Prod.Lex.right _ ⟨k, hkm, hlt, fun j hkj hjm ↦ heq j hkj (by omega)⟩
      · exact Prod.Lex.left _ _ hlt) (InvImage.wf
      (fun z : Σ n, Γ.CarvingDecomposition (Fin n) ↦ (z.2.heavyEdgeCount m, z))
      (WellFounded.prod_lex Nat.lt_wfRel.wf (wellFounded_cutOrderLtFrom Γ m)))

/-- On carving decompositions of width at most `W`, `CutOrderLt` is well-founded. -/
theorem wellFounded_cutOrderLt_le_width (Γ : SerreGraph.{u, v}) (W : ℕ) :
    WellFounded (fun x y : {z : Σ n, Γ.CarvingDecomposition (Fin n) // z.2.width ≤ W} ↦
      Γ.CutOrderLt x.1 y.1) :=
  Subrelation.wf (r := InvImage (cutOrderLtFrom Γ (W + 1)) Subtype.val)
    (fun {x y} ⟨k, hk_lt, hk_eq⟩ ↦ ⟨k, by
      by_contra hnot
      have := y.1.2.heavyEdgeCount_eq_zero_of_width_lt (k := k) (by have := y.2; omega); omega,
      hk_lt, fun j hkj _ ↦ hk_eq j hkj⟩)
    (InvImage.wf Subtype.val (wellFounded_cutOrderLtFrom Γ (W + 1)))

end LinkedBondAndCutOrder

section ExamplesAndSeparations

private lemma cutCard_eq_filter {Γ : SerreGraph.{u, v}} {α β : Type*} [DecidableEq α]
    [Fintype β] (eV : Γ.V ≃ α) (eE : β ≃ Γ.E) (src' tgt' : β → α)
    (hs : ∀ b, eV (Γ.src (eE b)) = src' b) (ht : ∀ b, eV (Γ.tgt (eE b)) = tgt' b)
    (U : Set Γ.V) (S : Finset α) (hUS : ∀ v : Γ.V, v ∈ U ↔ eV v ∈ S) :
    Γ.cutCard U = (Finset.univ.filter fun b : β ↦ src' b ∈ S ∧ tgt' b ∉ S).card := by
  have eqv : {d : Γ.E // Γ.src d ∈ eV ⁻¹' (S : Set α) ∧ Γ.tgt d ∈ (eV ⁻¹' (S : Set α))ᶜ} ≃
      {b : β // src' b ∈ S ∧ tgt' b ∉ S} :=
    ⟨fun ⟨d, h1, h2⟩ ↦ ⟨eE.symm d, by simpa [← hs] using h1, by simpa [← ht] using h2⟩,
      fun ⟨b, h1, h2⟩ ↦ ⟨eE b, by simpa [hs] using h1, by simpa [ht] using h2⟩,
      fun _ ↦ Subtype.ext (eE.apply_symm_apply _), fun _ ↦ Subtype.ext (eE.symm_apply_apply _)⟩
  rw [show U = eV ⁻¹' (S : Set α) from Set.ext hUS, Γ.cutCard_def, Γ.cutBetweenCard_eq_natCard,
    Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma cutCard_singleton_eq_filter {Γ : SerreGraph.{u, v}} {α β : Type*} [DecidableEq α]
    [Fintype β] (eV : Γ.V ≃ α) (eE : β ≃ Γ.E) (src' tgt' : β → α)
    (hs : ∀ b, eV (Γ.src (eE b)) = src' b) (ht : ∀ b, eV (Γ.tgt (eE b)) = tgt' b) (v : Γ.V) :
    Γ.cutCard {v} = (Finset.univ.filter fun b : β ↦ src' b = eV v ∧ tgt' b ≠ eV v).card := by
  simpa only [Finset.mem_singleton] using
    cutCard_eq_filter eV eE src' tgt' hs ht {v} {eV v} fun _ ↦ by simp [eV.apply_eq_iff_eq]

/-- The carving-width of the two-vertex segment `TauCeti.SerreGraph.segment` is `1`. -/
theorem carvingWidth_segment : segment.carvingWidth = 1 := by
  let eV : segment.V ≃ Bool := .refl _; let eE : Bool ≃ segment.E := .refl _
  have : Finite segment.V := inferInstanceAs (Finite Bool)
  have hcut (b : segment.V) : segment.cutCard {b} = 1 := by
    rw [cutCard_singleton_eq_filter eV eE id (!·) (fun _ ↦ rfl) (fun _ ↦ rfl) b]
    exact (by decide : ∀ c : Bool,
      (Finset.univ.filter fun d : Bool ↦ id d = c ∧ (!d) ≠ c).card = 1) (eV b)
  let D : segment.CarvingDecomposition (Fin 2) := ⟨SimpleGraph.pathGraph 2,
    SimpleGraph.isBinaryTree_pathGraph_two, fun v ↦ if eV v then 1 else 0,
    fun x y h ↦ eV.injective (by cases hx : eV x <;> cases hy : eV y <;> simp [hx, hy] at h ⊢),
    fun _ ↦ SimpleGraph.mem_leafSet_pathGraph_two _⟩
  have hw : D.width ≤ 1 := D.width_le_iff.mpr fun s t hadj ↦ by
    fin_cases s <;> fin_cases t; exacts [(D.tree.ne_of_adj hadj rfl).elim,
      (D.edgeWidth_singleton_of_leafMap (v := eV.symm false) hadj).trans_le (hcut _).le,
      (D.edgeWidth_singleton_of_leafMap (v := eV.symm true) hadj).trans_le (hcut _).le,
      (D.tree.ne_of_adj hadj rfl).elim]
  exact le_antisymm (segment.carvingWidth_le_iff.mpr ⟨2, D, hw⟩) (by
    simpa [hcut (eV.symm false)] using segment.cutCard_singleton_le_carvingWidth (eV.symm false))

/-- The carving-width of the complete graph `K_3` (viewed as a Serre graph) is `2`. -/
theorem carvingWidth_completeGraph_three :
    (SimpleGraph.completeGraph (Fin 3)).toSerreGraph.carvingWidth = 2 := by
  let G := SimpleGraph.completeGraph (Fin 3)
  have : Finite G.toSerreGraph.V := inferInstanceAs (Finite (Fin 3))
  let eV : G.toSerreGraph.V ≃ Fin 3 := .refl _; let eE : G.Dart ≃ G.toSerreGraph.E := .refl _
  have hcut (v : G.toSerreGraph.V) : G.toSerreGraph.cutCard {v} = 2 := by
    rw [cutCard_singleton_eq_filter eV eE (·.fst) (·.snd) (fun _ ↦ rfl) (fun _ ↦ rfl) v]
    exact (by intro i; fin_cases i <;> decide : ∀ i : Fin 3,
      (Finset.univ.filter fun d : G.Dart ↦ d.fst = i ∧ d.snd ≠ i).card = 2) (eV v)
  let f : Fin 3 → Fin 1 ⊕ (Fin 1 ⊕ Bool)
    | 0 => .inr (.inl 0) | 1 => .inr (.inr true) | 2 => .inr (.inr false)
  let D : G.toSerreGraph.CarvingDecomposition (Fin 1 ⊕ (Fin 1 ⊕ Bool)) :=
    ⟨binaryCaterpillar 0, isBinaryTree_binaryCaterpillar 0, f ∘ eV,
      (by decide : Function.Injective f).comp eV.injective, fun v ↦
        SimpleGraph.mem_leafSet_iff_ncard_eq_one.mpr (by
          rcases (by omega : eV v = 0 ∨ eV v = 1 ∨ eV v = 2) with h | h | h <;> simp [h, f,
            binaryCaterpillar_neighborSet_inr_inl, binaryCaterpillar_neighborSet_inr_bool])⟩
  have hleaf (i : Fin 3) {t} (hadj : D.tree.Adj (f i) t) : D.edgeWidth (f i) t = 2 := by
    have hfi : f i = D.leafMap (eV.symm i) := by simp [D]
    rw [hfi, D.edgeWidth_singleton_of_leafMap (hfi ▸ hadj), hcut]
  have hs {u t} (h : D.tree.Adj (.inr u) t) : D.edgeWidth (.inr u) t = 2 := by
    rcases u with j | b
    · obtain rfl := Fin.eq_zero j; exact hleaf 0 h
    · cases b with | false => exact hleaf 2 h | true => exact hleaf 1 h
  have hw : D.width ≤ 2 := D.width_le_iff.mpr fun s t hadj ↦ by
    rcases s with _ | u
    · rcases t with _ | v
      · simp [D, binaryCaterpillar, SimpleGraph.pathGraph_adj] at hadj
      · exact ((D.edgeWidth_symm hadj).trans (hs hadj.symm)).le
    · exact (hs hadj).le
  exact le_antisymm
    (G.toSerreGraph.carvingWidth_le_iff.mpr (HasCarvingWidthLe.of_finite D hw))
    (by simpa [hcut (eV.symm 0)] using
      G.toSerreGraph.cutCard_singleton_le_carvingWidth (eV.symm 0))

private abbrev DSV := Option (Fin 2) ⊕ Option (Fin 2)

private lemma isBinaryTree_doubleStar_two_two : (SimpleGraph.doubleStar 2 2).IsBinaryTree :=
  have hd : ∀ x, ((SimpleGraph.doubleStar 2 2).neighborSet x).ncard = 1 ∨
      ((SimpleGraph.doubleStar 2 2).neighborSet x).ncard = 3 := fun x ↦ by
    rcases x with (_ | _) | (_ | _) <;> simp [SimpleGraph.ncard_neighborSet,
      SimpleGraph.degree_doubleStar_inl_none, SimpleGraph.degree_doubleStar_inl_some,
      SimpleGraph.degree_doubleStar_inr_none, SimpleGraph.degree_doubleStar_inr_some]
  ⟨⟨inferInstance, SimpleGraph.isTree_doubleStar 2 2,
    fun x ↦ by rcases hd x with h | h <;> omega⟩, hd⟩

private lemma doubleStar_treeEdgeSide_mid_left :
    (SimpleGraph.doubleStar 2 2).treeEdgeSide (.inl none) (.inr none) = {x | x.isLeft} := by
  ext x; rw [SimpleGraph.mem_treeEdgeSide_iff]; refine ⟨fun ⟨w⟩ ↦ ?_, fun hx ↦ ?_⟩
  · suffices ∀ {a b : DSV}, ((SimpleGraph.doubleStar 2 2).deleteEdges
        {s(.inl none, .inr none)}).Walk a b → a.isLeft = b.isLeft by simpa using (this w).symm
    intro _ _ w; induction w with | nil => rfl | @cons u v _ hs _ ih =>
      obtain ⟨h, hne⟩ := SimpleGraph.deleteEdges_adj.mp hs
      rcases u with (_ | _) | (_ | _) <;> rcases v with (_ | _) | (_ | _) <;>
        first | exact ih | exact (hne rfl).elim | exact (hne Sym2.eq_swap).elim | simp at h
  · rcases x with (_ | _) | (_ | _); exacts [.refl _, SimpleGraph.Adj.reachable
      (SimpleGraph.deleteEdges_adj.mpr ⟨by simp, by simp⟩), by simp at hx, by simp at hx]

private lemma doubleStar_treeEdgeSide_mid_right :
    (SimpleGraph.doubleStar 2 2).treeEdgeSide (.inr none) (.inl none) = {x | !x.isLeft} := by
  rw [← (SimpleGraph.isTree_doubleStar 2 2).compl_treeEdgeSide (by simp),
    doubleStar_treeEdgeSide_mid_left]; ext; simp

private lemma doubleStar_treeEdgeSide_leaf {x y : DSV}
    (hx : (SimpleGraph.doubleStar 2 2).IsLeaf x) (hxy : (SimpleGraph.doubleStar 2 2).Adj x y) :
    (SimpleGraph.doubleStar 2 2).treeEdgeSide x y = {x} := by
  have he : (SimpleGraph.doubleStar 2 2).neighborSet x \ {y} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hw ↦ hw.2 (hx.eq_of_adj hw.1 hxy)
  rw [(SimpleGraph.isTree_doubleStar 2 2).treeEdgeSide_eq_singleton_union_biUnion hxy, he]; simp

private def doubleStarLeafMap : Fin 4 → DSV
  | 0 => .inl (some 0) | 1 => .inr (some 0) | 2 => .inr (some 1) | 3 => .inl (some 1)

private lemma doubleStarLeafMap_mem_leafSet (v : Fin 4) :
    doubleStarLeafMap v ∈ (SimpleGraph.doubleStar 2 2).leafSet := by
  fin_cases v <;> exact SimpleGraph.mem_leafSet_iff.mpr (by
    first | exact SimpleGraph.isLeaf_doubleStar_inl_some 2 2 _
          | exact SimpleGraph.isLeaf_doubleStar_inr_some 2 2 _)

private lemma doubleStar_adj_cases {s t : DSV} (h : (SimpleGraph.doubleStar 2 2).Adj s t) :
    (s = .inl none ∧ t = .inr none) ∨ (s = .inr none ∧ t = .inl none) ∨
      (∃ i : Fin 4, (SimpleGraph.doubleStar 2 2).treeEdgeSide s t = {doubleStarLeafMap i}) ∨
      (∃ i : Fin 4, (SimpleGraph.doubleStar 2 2).treeEdgeSide s t = {doubleStarLeafMap i}ᶜ) := by
  have hr {x y} (hy : (SimpleGraph.doubleStar 2 2).IsLeaf y)
      (hxy : (SimpleGraph.doubleStar 2 2).Adj x y) :
      (SimpleGraph.doubleStar 2 2).treeEdgeSide x y = {y}ᶜ := by
    rw [← (SimpleGraph.isTree_doubleStar 2 2).compl_treeEdgeSide hxy.symm,
      doubleStar_treeEdgeSide_leaf hy hxy.symm]
  have hL := SimpleGraph.isLeaf_doubleStar_inl_some 2 2
  have hR := SimpleGraph.isLeaf_doubleStar_inr_some 2 2
  rcases s with (_ | i) | (_ | i) <;> rcases t with (_ | j) | (_ | j) <;> first
    | exact .inl ⟨rfl, rfl⟩ | exact .inr (.inl ⟨rfl, rfl⟩)
    | exact .inr (.inr (.inr ⟨if j = 0 then 0 else 3, by rw [hr (hL _) h]; fin_cases j <;> rfl⟩))
    | exact .inr (.inr (.inl ⟨if i = 0 then 0 else 3,
        by rw [doubleStar_treeEdgeSide_leaf (hL _) h]; fin_cases i <;> rfl⟩))
    | exact .inr (.inr (.inr ⟨if j = 0 then 1 else 2, by rw [hr (hR _) h]; fin_cases j <;> rfl⟩))
    | exact .inr (.inr (.inl ⟨if i = 0 then 1 else 2,
        by rw [doubleStar_treeEdgeSide_leaf (hR _) h]; fin_cases i <;> rfl⟩))
    | simp at h

private def cycLeafMap : Fin 4 → DSV := doubleStarLeafMap ∘ Equiv.swap (2 : Fin 4) 3

private lemma doubleStar_edgeSideVerts_eq {Γ : SerreGraph.{0, 0}} (eV : Γ.V ≃ Fin 4)
    {f : Fin 4 → DSV} (hf : Function.Injective f) (D : Γ.CarvingDecomposition DSV)
    (hL : D.leafMap = f ∘ eV) {s t : DSV} (i : Fin 4) :
    (D.tree.treeEdgeSide s t = {f i} → D.edgeSideVerts s t = {eV.symm i}) ∧
    (D.tree.treeEdgeSide s t = {f i}ᶜ → D.edgeSideVerts s t = {eV.symm i}ᶜ) :=
  ⟨fun h ↦ by ext x; simp [CarvingDecomposition.mem_edgeSideVerts_iff, h, hL, hf.eq_iff,
      eV.eq_symm_apply],
    fun h ↦ by ext x; simp [CarvingDecomposition.mem_edgeSideVerts_iff, h, hL, hf.eq_iff,
      eV.eq_symm_apply]⟩

private def bondEnd : Bool → Fin 6 → Fin 4
  | true, 0 | true, 1 | false, 5 => 0 | true, 2 | false, 0 | false, 1 => 1
  | true, 3 | true, 4 | false, 2 => 2 | _, _ => 3

private def bondGraph : SerreGraph.{0, 0} where
  V := Fin 4; E := Fin 6 × Bool; src e := bondEnd e.2 e.1; rev e := (e.1, !e.2)
  rev_rev := by rintro ⟨_, _ | _⟩ <;> rfl
  rev_ne := by rintro ⟨_, _ | _⟩ h <;> simp at h

private lemma induce_connected_triple {Γ : SerreGraph.{u, v}} {U : Set Γ.V} (d₁ d₂ : Γ.E)
    (hmid : Γ.tgt d₁ = Γ.src d₂) (hU : U = {Γ.src d₁, Γ.tgt d₁, Γ.tgt d₂}) :
    (Γ.induce U).Connected := by
  subst hU; refine (connected_iff _).mpr ⟨⟨⟨Γ.src d₁, by simp⟩⟩,
    preconnected_of_forall_nonempty_path _ ⟨Γ.src d₁, by simp⟩ fun ⟨_, hv⟩ ↦ ?_⟩
  let ep {x y : Γ.V} (hx : x ∈ {Γ.src d₁, Γ.tgt d₁, Γ.tgt d₂})
      (hy : y ∈ {Γ.src d₁, Γ.tgt d₁, Γ.tgt d₂}) (d : Γ.E) (hs : Γ.src d = x) (ht : Γ.tgt d = y) :
      (Γ.induce {Γ.src d₁, Γ.tgt d₁, Γ.tgt d₂}).Path ⟨x, hx⟩ ⟨y, hy⟩ := Quiver.Path.nil.cons
    ⟨⟨d, hs ▸ hx, ht ▸ hy⟩, Subtype.ext hs, Subtype.ext ((Γ.induce_tgt_val _ _).trans ht)⟩
  rcases hv with rfl | rfl | rfl; exacts [⟨.nil⟩, ⟨ep (by simp) (by simp) d₁ rfl rfl⟩,
    ⟨(ep (by simp) (by simp) d₁ rfl rfl).comp (ep (by simp) (by simp) d₂ hmid.symm rfl)⟩]

/-- There exists a bond carving decomposition that is not linked. -/
theorem exists_isBond_and_not_isLinked :
    ∃ (Γ : SerreGraph.{0, 0}) (I : Type) (D : Γ.CarvingDecomposition I),
      D.IsBond ∧ ¬ D.IsLinked := by
  let eV : bondGraph.V ≃ Fin 4 := .refl _; let eE : (Fin 6 × Bool) ≃ bondGraph.E := .refl _
  have hinj : Function.Injective doubleStarLeafMap := by decide
  let D : bondGraph.CarvingDecomposition DSV := ⟨SimpleGraph.doubleStar 2 2,
    isBinaryTree_doubleStar_two_two, doubleStarLeafMap ∘ eV, hinj.comp eV.injective,
    fun _ ↦ doubleStarLeafMap_mem_leafSet _⟩
  have hbs (e : Fin 6 × Bool) : eV (bondGraph.src (eE e)) = bondEnd e.2 e.1 := rfl
  have hbt (e : Fin 6 × Bool) : eV (bondGraph.tgt (eE e)) = bondEnd (!e.2) e.1 := by
    rw [bondGraph.tgt_def]; rcases e with ⟨_, _ | _⟩ <;> rfl
  have htri (j : Fin 4) : (bondGraph.induce {eV.symm j}ᶜ).Connected := by
    have mk (d₁ d₂ : Fin 6 × Bool) (hm : bondEnd (!d₁.2) d₁.1 = bondEnd d₂.2 d₂.1)
        (hs : ∀ i : Fin 4, i ≠ j ↔ i = bondEnd d₁.2 d₁.1 ∨ i = bondEnd (!d₁.2) d₁.1 ∨
          i = bondEnd (!d₂.2) d₂.1) := induce_connected_triple (U := {eV.symm j}ᶜ) (eE d₁)
      (eE d₂) (eV.injective ((hbt d₁).trans hm)) (Set.ext fun x ↦ by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff,
          ← eV.apply_eq_iff_eq, eV.apply_symm_apply, hbs, hbt]; exact hs (eV x))
    fin_cases j
    exacts [mk (2, true) (3, true) rfl (by decide), mk (3, true) (5, true) rfl (by decide),
      mk (5, true) (0, true) rfl (by decide), mk (0, true) (2, true) rfl (by decide)]
  have hbond : D.IsBond := by
    let ep (e : Fin 6 × Bool) : bondGraph.Path (bondGraph.src (eE e)) (bondGraph.tgt (eE e)) :=
      Quiver.Path.nil.cons ⟨eE e, rfl, rfl⟩
    have hreach : ∀ i : Fin 4, Nonempty (bondGraph.Path (eV.symm 0) (eV.symm i))
      | 0 => ⟨.nil⟩ | 1 => ⟨ep (0, true)⟩
      | 2 => ⟨(ep (0, true)).comp (ep (2, true))⟩ | 3 => ⟨ep (5, false)⟩
    have hmid (s t : DSV) (d : Fin 6 × Bool) (P : DSV → Bool)
        (hS : D.tree.treeEdgeSide s t = {x | P x}) (hd : ∀ i : Fin 4,
          P (doubleStarLeafMap i) = true ↔ i = bondEnd d.2 d.1 ∨ i = bondEnd (!d.2) d.1) :=
      induce_connected_triple (eE d) (bondGraph.rev (eE d)) (by simp) (Set.ext fun v ↦ by
        rw [CarvingDecomposition.mem_edgeSideVerts_iff, show D.tree = SimpleGraph.doubleStar 2 2
          from rfl, hS]; dsimp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, tgt_rev,
            ← eV.apply_eq_iff_eq, hbs, hbt]; exact (hd (eV v)).trans (by tauto))
    refine ⟨(bondGraph.connected_iff).mpr ⟨⟨eV.symm 0⟩,
      bondGraph.preconnected_of_forall_nonempty_path (eV.symm 0) fun b ↦ hreach (eV b)⟩,
      fun s t hadj ↦ ?_⟩
    rcases doubleStar_adj_cases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, hside⟩ | ⟨i, hside⟩
    exacts [hmid _ _ (5, true) _ doubleStar_treeEdgeSide_mid_left (by decide),
      hmid _ _ (2, true) _ doubleStar_treeEdgeSide_mid_right (by decide),
      by rw [(doubleStar_edgeSideVerts_eq eV hinj D rfl i).1 hside]
         exact bondGraph.connected_induce_singleton (eV.symm i),
      by rw [(doubleStar_edgeSideVerts_eq eV hinj D rfl i).2 hside]; exact htri i]
  refine ⟨bondGraph, _, D, hbond, fun hlink ↦ ?_⟩
  let s₁ : DSV := .inl (some 0); let t₁ : DSV := .inl none; let s₂ : DSV := .inl (some 1)
  have h1 : D.tree.Adj s₁ t₁ := by simp [D, s₁, t₁]
  have h2 : D.tree.Adj s₂ t₁ := by simp [D, s₂, t₁]
  have hl1 := doubleStar_treeEdgeSide_leaf (SimpleGraph.isLeaf_doubleStar_inl_some 2 2 0) h1
  have hl2 := doubleStar_treeEdgeSide_leaf (SimpleGraph.isLeaf_doubleStar_inl_some 2 2 1) h2
  have side_eq (i : Fin 4) {s} (hl : D.tree.treeEdgeSide s t₁ = {doubleStarLeafMap i}) :
      D.edgeSideVerts s t₁ = {eV.symm i} ∧ D.edgeWidth s t₁ = 3 :=
    let hs := (doubleStar_edgeSideVerts_eq eV hinj D rfl i).1 hl
    ⟨hs, by rw [CarvingDecomposition.edgeWidth_def, hs, cutCard_singleton_eq_filter eV eE
      (fun e ↦ bondEnd e.2 e.1) (fun e ↦ bondEnd (!e.2) e.1) hbs hbt]; fin_cases i <;> decide⟩
  obtain ⟨hs0, hw0⟩ := side_eq 0 hl1; obtain ⟨hs3, hw3'⟩ := side_eq 3 hl2
  obtain ⟨u, v, huv, heq⟩ := hlink h1 h2 (by rw [hl1, hl2]; simp) (.cons h1 (.cons h2.symm .nil))
    (.cons (.cons .nil (by simp [t₁, s₂])) (by simp [s₁, t₁, s₂]))
  have hw3 : D.edgeWidth u v = 3 := by
    rcases (by simpa using huv : s(u, v) = s(s₁, t₁) ∨ s(u, v) = s(t₁, s₂)) with h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hw0, (D.edgeWidth_symm h1.symm).trans hw0,
      (D.edgeWidth_symm h2.symm).trans hw3', hw3']
  let X : Set bondGraph.V := {x | eV x ∈ ({0, 1} : Finset (Fin 4))}
  have hm2 : bondGraph.mcut (D.edgeSideVerts s₁ t₁) (D.edgeSideVerts s₂ t₁) ≤ 2 :=
    (bondGraph.mcut_le_cutCard (X := X) (by rw [hs0]; simp [X]) (by rw [hs3]; simp [X])).trans_eq
      (by rw [cutCard_eq_filter eV eE (fun e ↦ bondEnd e.2 e.1) (fun e ↦ bondEnd (!e.2) e.1)
        hbs hbt X {0, 1} (fun _ ↦ Iff.rfl)]; decide)
  omega

/-- There exists a linked carving decomposition that is not a bond carving decomposition. -/
theorem exists_isLinked_and_not_isBond :
    ∃ (Γ : SerreGraph.{0, 0}) (I : Type) (D : Γ.CarvingDecomposition I),
      D.IsLinked ∧ ¬ D.IsBond := by
  let G4 := SimpleGraph.cycleGraph 4
  let eV : G4.toSerreGraph.V ≃ Fin 4 := .refl _; let eE : G4.Dart ≃ G4.toSerreGraph.E := .refl _
  let D : G4.toSerreGraph.CarvingDecomposition DSV := ⟨SimpleGraph.doubleStar 2 2,
    isBinaryTree_doubleStar_two_two, cycLeafMap,
    (by decide : Function.Injective doubleStarLeafMap).comp (Equiv.swap (2 : Fin 4) 3).injective,
    fun _ ↦ doubleStarLeafMap_mem_leafSet _⟩
  have hmid_mem (v : G4.toSerreGraph.V) :
      v ∈ D.edgeSideVerts (.inl none) (.inr none) ↔ eV v = 0 ∨ eV v = 2 := by
    rw [CarvingDecomposition.mem_edgeSideVerts_iff, show D.tree = SimpleGraph.doubleStar 2 2
      from rfl, doubleStar_treeEdgeSide_mid_left]
    exact (by decide : ∀ i : Fin 4, (cycLeafMap i).isLeft ↔ i = 0 ∨ i = 2) (eV v)
  have hnot_bond : ¬ D.IsBond := fun hb ↦ by
    let H := G4.toSerreGraph.induce (D.edgeSideVerts (.inl none) (.inr none))
    obtain ⟨p⟩ := (preconnected_iff H).mp ((H.connected_iff.mp (hb.2 (by simp [D]))).2)
      ⟨eV.symm 0, (hmid_mem _).mpr (.inl rfl)⟩ ⟨eV.symm 2, (hmid_mem _).mpr (.inr rfl)⟩
    have hloop : ∀ d : H.E, H.src d = H.tgt d := fun ⟨d, hd1, hd2⟩ ↦
      ((by decide : ∀ i j : Fin 4, (i = 0 ∨ i = 2) → (j = 0 ∨ j = 2) → ¬ G4.Adj i j)
        _ _ ((hmid_mem _).mp hd1) ((hmid_mem _).mp hd2) d.adj).elim
    have heq := congrArg (fun x : H.V ↦ (eV x.1).1) (eq_of_path_of_forall_src_eq_tgt H hloop p)
    rw [eV.apply_symm_apply, eV.apply_symm_apply] at heq; dsimp at heq; omega
  refine ⟨G4.toSerreGraph, _, D, ?_, hnot_bond⟩
  have hcut2 (U : Set G4.toSerreGraph.V) (S : Finset (Fin 4)) (hUS : ∀ v, v ∈ U ↔ eV v ∈ S)
      (hne : S.Nonempty) (huniv : S ≠ Finset.univ) : 2 ≤ G4.toSerreGraph.cutCard U := by
    rw [cutCard_eq_filter eV eE (·.fst) (·.snd) (fun _ ↦ rfl) (fun _ ↦ rfl) U S hUS]
    exact (by decide : ∀ T : Finset (Fin 4), T.Nonempty → T ≠ Finset.univ →
      2 ≤ (Finset.univ.filter fun d : G4.Dart ↦ d.fst ∈ T ∧ d.snd ∉ T).card) S hne huniv
  have hcut_v (v : G4.toSerreGraph.V) : G4.toSerreGraph.cutCard {v} = 2 := by
    rw [cutCard_singleton_eq_filter eV eE (·.fst) (·.snd) (fun _ ↦ rfl) (fun _ ↦ rfl) v]
    exact (by intro i; fin_cases i <;> decide : ∀ i : Fin 4,
      (Finset.univ.filter fun d : G4.Dart ↦ d.fst = i ∧ d.snd ≠ i).card = 2) (eV v)
  have hedge_info {s t : DSV} (hadj : D.tree.Adj s t) : (D.edgeSideVerts s t).Nonempty ∧
      (D.edgeWidth s t = 2 ∨ s(s, t) = s(.inl none, .inr none)) := by
    rcases doubleStar_adj_cases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, hside⟩ | ⟨j, hside⟩
    · exact ⟨⟨eV.symm 0, (hmid_mem _).mpr (.inl rfl)⟩, .inr rfl⟩
    · exact ⟨⟨eV.symm 1, by simp [D, doubleStar_treeEdgeSide_mid_right]; rfl⟩, .inr Sym2.eq_swap⟩
    · let i := Equiv.swap (2 : Fin 4) 3 j
      have hsub := (doubleStar_edgeSideVerts_eq eV D.injective_leafMap D rfl i).1
        (by simpa [D, cycLeafMap, i] using hside)
      exact ⟨⟨eV.symm i, by simp [hsub]⟩, .inl (by rw [D.edgeWidth_def, hsub, hcut_v])⟩
    · let i := Equiv.swap (2 : Fin 4) 3 j
      have hsub := (doubleStar_edgeSideVerts_eq eV D.injective_leafMap D rfl i).2
        (by simpa [D, cycLeafMap, i] using hside)
      obtain ⟨k, hk⟩ : ∃ k : Fin 4, k ≠ i := ⟨if i = 0 then 1 else 0,
        (by decide : ∀ x : Fin 4, (if x = 0 then (1 : Fin 4) else 0) ≠ x) i⟩
      exact ⟨⟨eV.symm k, by simp [hsub, hk]⟩,
        .inl (by rw [D.edgeWidth_def, hsub, G4.toSerreGraph.cutCard_compl, hcut_v])⟩
  intro s₁ t₁ s₂ t₂ h₁ h₂ hd p hp
  have hmem1 : s(s₁, t₁) ∈ p.edges := by_contra fun hn ↦
    Set.disjoint_left.mp hd (walk_avoid_reach p hn) (D.tree.self_mem_treeEdgeSide s₂ t₂)
  have hmem2 : s(s₂, t₂) ∈ p.edges := by_contra fun hn ↦ Set.disjoint_left.mp hd
    (D.tree.self_mem_treeEdgeSide s₁ t₁) (walk_avoid_reach p.reverse (by simpa using hn))
  obtain ⟨⟨a, ha⟩, hinfo1⟩ := hedge_info h₁; obtain ⟨⟨b, hb⟩, hinfo2⟩ := hedge_info h₂
  have htwo_le : 2 ≤ G4.toSerreGraph.mcut (D.edgeSideVerts s₁ t₁) (D.edgeSideVerts s₂ t₂) := by
    refine (G4.toSerreGraph.le_mcut_iff (hd.preimage D.leafMap)).mpr fun X hAX hXB ↦ ?_
    classical
    exact hcut2 X (Finset.univ.filter fun i ↦ eV.symm i ∈ X) (fun _ ↦ by simp)
      ⟨eV a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hAX ha⟩⟩ fun hu ↦
        Set.disjoint_left.mp hXB (by simpa using
          (Finset.mem_filter.mp (hu ▸ Finset.mem_univ (eV b))).2) hb
  rcases hinfo1 with hw1 | hmid1
  · have := D.mcut_edgeSideVerts_le_edgeWidth h₁ h₂ hd hp hmem1; exact ⟨s₁, t₁, hmem1, by omega⟩
  · rcases hinfo2 with hw2 | hmid2
    · have := D.mcut_edgeSideVerts_le_edgeWidth h₁ h₂ hd hp hmem2; exact ⟨s₂, t₂, hmem2, by omega⟩
    · rcases Sym2.eq_iff.mp (hmid1.trans hmid2.symm) with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
      · exact (Set.disjoint_left.mp hd (D.tree.self_mem_treeEdgeSide s₁ t₁)
          (D.tree.self_mem_treeEdgeSide s₁ t₂)).elim
      · refine ⟨s₁, t₁, hmem1, le_antisymm (D.mcut_edgeSideVerts_le_edgeWidth h₁ h₂ hd hp hmem1)
          ((G4.toSerreGraph.le_mcut_iff (hd.preimage D.leafMap)).mpr fun X hAX hXB ↦ ?_)⟩
        rw [show X = D.edgeSideVerts s₁ t₁ from Set.Subset.antisymm (fun x hx ↦ by
          rw [← D.edgeSideVerts_def t₁ s₁, ← D.compl_edgeSideVerts h₁] at hXB
          by_contra hxn; exact Set.disjoint_left.mp hXB hx hxn) hAX, D.edgeWidth_def]

end ExamplesAndSeparations

end TauCeti.SerreGraph
