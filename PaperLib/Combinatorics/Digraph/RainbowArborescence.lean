/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Digraph.RootedForest
public import PaperLib.Combinatorics.Digraph.OutForest

/-!
# Rainbow Arborescences, Star and Path Arborescences, and Yokoi's Conjectures

This module develops colored-arc multidigraphs, rainbow and multiplicity-bounded arc sets, rooted
out- and in-arborescences on finite vertex subsets, star and path arborescence characterizations,
and Yokoi's open rainbow arborescence conjectures, all proved under standard Lean axioms:

1. **Colored arcs, subgraphs, rainbow sets, and projections**: `Digraph.ColoredArc`, orientation
   reversal (`Digraph.ColoredArc.reverse`, `Digraph.ColoredArc.reverseEmbedding`), colored
   subgraphs (`Digraph.IsColoredSubgraph`), rainbow and color-bounded sets (`Digraph.IsRainbow`,
   `Digraph.HasColorBound`), and uncolored projections (`Digraph.projDigraph`,
   `Digraph.projSubdigraph`).
2. **Rooted out- and in-arborescences**: `Digraph.IsRootedArborescenceOn`,
   `Digraph.IsArborescenceOn`, `Digraph.IsRootedSpanningArborescence`,
   `Digraph.IsSpanningArborescence`, and `Digraph.IsRootedInArborescenceOn`, together with root
   uniqueness, unique incoming arcs, the counting identity `B.card + 1 = W.card`, connectivity and
   directed-reachability characterizations, a strict potential constructor, leaf/root augmentation,
   boundary-arc lemmas for finite rooted trees, size-`k` pruning, and in-arborescence directed path
   extraction.
3. **Star and path arborescences**: `Digraph.IsRootedStar`, `Digraph.IsStarArborescence`, and
   `Digraph.IsPathArborescence`, with the adjacency characterization of rooted stars on arbitrary
   vertex types and finite characterizations of path arborescences via isomorphism to
   `Digraph.orientedPath` and single-leaf counting (`D.leafCount = 1`).
4. **Yokoi's conjectures, common-root greedy theorem, and sharpness**:
   `Digraph.RainbowArborescenceConjecture`, `Digraph.GeneralizedRainbowArborescenceConjecture`, and
   `Digraph.PartialRainbowArborescenceConjecture`, their universe-polymorphic equivalences over
   arbitrary finite carriers, the unconditional greedy construction for rooted trees sharing a
   common root, root forcedness, and sharpness of the color threshold `|V| - 1 ≤ |ι|`.

## Main definitions

- `Digraph.ColoredArc`, `Digraph.ColoredArc.reverse`, `Digraph.ColoredArc.reverseEmbedding`:
  colored directed arcs and orientation reversal.
- `Digraph.IsColoredSubgraph`, `Digraph.IsRainbow`, `Digraph.HasColorBound`: colored subgraph,
  rainbow, and color-multiplicity predicates.
- `Digraph.projDigraph`, `Digraph.projSubdigraph`: uncolored digraph projections on `V` and finite
  subsets `W : Finset V`.
- `Digraph.IsRootedArborescenceOn`, `Digraph.IsArborescenceOn`,
  `Digraph.IsRootedSpanningArborescence`, `Digraph.IsSpanningArborescence`,
  `Digraph.IsRootedInArborescenceOn`: rooted, spanning, and in-arborescence predicates on colored
  arc sets.
- `Digraph.IsRootedStar`, `Digraph.IsStarArborescence`, `Digraph.IsPathArborescence`: star and
  path arborescence predicates on digraphs.
- `Digraph.RainbowArborescenceConjecture`, `Digraph.GeneralizedRainbowArborescenceConjecture`,
  `Digraph.PartialRainbowArborescenceConjecture`: Yokoi's open rainbow arborescence conjectures.

## Main results

- `Digraph.isRainbow_iff_hasColorBound_one`, `Digraph.IsRainbow.card_le_fintype_card`:
  multiplicity-`1` characterization and color-count upper bound for rainbow arc sets.
- `Digraph.IsRootedArborescenceOn.root_unique`,
  `Digraph.IsRootedArborescenceOn.existsUnique_incoming`,
  `Digraph.IsRootedArborescenceOn.card_add_one_eq`,
  `Digraph.isRootedArborescenceOn_iff_connected`,
  `Digraph.isRootedArborescenceOn_iff_reachable`,
  `Digraph.isRootedArborescenceOn_of_rank`: uniqueness, counting, connectivity, reachability, and
  potential characterizations of rooted arborescences.
- `Digraph.IsRootedArborescenceOn.insert_leaf`, `Digraph.IsRootedArborescenceOn.insert_new_root`,
  `Digraph.IsRootedTree.exists_boundary_arc`, `Digraph.IsRootedArborescenceOn.exists_subset_card`,
  `Digraph.IsRootedInArborescenceOn.exists_directed_path_to_root`: arborescence surgery, boundary
  arcs, pruning, and directed path extraction.
- `Digraph.isRootedStar_iff_adj`, `Digraph.isPathArborescence_iff_nonempty_iso_orientedPath`,
  `Digraph.isPathArborescence_iff_leafCount`: characterizations of star and path arborescences.
- `Digraph.rainbowArborescenceConjecture_iff_forall_fintype`,
  `Digraph.generalizedRainbowArborescenceConjecture_iff_forall_fintype`,
  `Digraph.partialRainbowArborescenceConjecture_iff_forall_fintype`: universe-polymorphic
  finite-carrier equivalences for Yokoi's conjectures.
- `Digraph.exists_rainbow_rootedSpanningArborescence_of_common_root`,
  `Digraph.not_exists_rootedSpanningArborescence_of_ne_common_root`,
  `Digraph.not_exists_rainbow_spanningArborescence_of_card_lt`: common-root greedy theorem, root
  forcedness, and color-count sharpness.

## References

* Y. Yokoi, Oberwolfach Reports **15** (2019), no. 4, 2969–3023 (rainbow arborescence problem).
* R. Aharoni, D. Kotlar, and R. Ziv, Journal of Combinatorial Theory, Series B **118** (2016),
  129–136.
* J. Edmonds, *Optimum branchings*, Journal of Research of the National Bureau of Standards
  Section B **71B** (1967), 233–240, doi:10.6028/jres.071b.032.
* J. Bang-Jensen and G. Gutin, *Classes of Directed Graphs*, Springer, Cham, 2018,
  doi:10.1007/978-3-319-71840-8.
* A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer, Berlin, 2003.

## Tags

digraph, arborescence, rainbow arborescence, rooted tree, star arborescence, path arborescence
-/

public section

open Finset Function Relation

namespace Digraph

/-! ### 1. Colored Arcs, Subgraphs, Rainbow Sets, and Projections -/

section ColoredArcs
variable {ι V : Type*}

/-- A directed arc `(tail, head)` on vertex type `V` labeled by a color in `ι`. -/
@[ext] structure ColoredArc (ι V : Type*) where
  /-- Color index of the arc. -/
  color : ι
  /-- Initial (tail) vertex of the arc. -/
  tail : V
  /-- Terminal (head) vertex of the arc. -/
  head : V
  deriving DecidableEq

/-- Finite colored-arc instance induced by `ι × V × V`. -/
instance instFintypeColoredArc [Fintype ι] [Fintype V] : Fintype (ColoredArc ι V) :=
  Fintype.ofEquiv (ι × V × V)
    ⟨fun p ↦ ⟨p.1, p.2.1, p.2.2⟩, fun e ↦ (e.color, e.tail, e.head),
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩

/-- Reverse the direction of a colored arc while preserving its color. -/
@[expose] def ColoredArc.reverse (e : ColoredArc ι V) : ColoredArc ι V :=
  ⟨e.color, e.head, e.tail⟩

/-- Definitional unfolding of `ColoredArc.reverse`. -/
lemma ColoredArc.reverse_def (e : ColoredArc ι V) :
    e.reverse = ⟨e.color, e.head, e.tail⟩ :=
  rfl

/-- Reversing a colored arc preserves its color. -/
@[simp] theorem ColoredArc.reverse_color (e : ColoredArc ι V) : e.reverse.color = e.color :=
  rfl

/-- The tail of a reversed colored arc is the original head. -/
@[simp] theorem ColoredArc.reverse_tail (e : ColoredArc ι V) : e.reverse.tail = e.head :=
  rfl

/-- The head of a reversed colored arc is the original tail. -/
@[simp] theorem ColoredArc.reverse_head (e : ColoredArc ι V) : e.reverse.head = e.tail :=
  rfl

/-- Reversal of an explicit colored arc `⟨c, u, v⟩`. -/
@[simp] theorem ColoredArc.reverse_mk (c : ι) (u v : V) :
    (ColoredArc.mk c u v).reverse = ⟨c, v, u⟩ :=
  rfl

/-- Reversing a colored arc twice recovers the original arc. -/
@[simp] theorem ColoredArc.reverse_reverse (e : ColoredArc ι V) : e.reverse.reverse = e :=
  rfl

/-- Orientation reversal on colored arcs is involutive. -/
theorem ColoredArc.reverse_involutive : Involutive (ColoredArc.reverse (ι := ι) (V := V)) :=
  ColoredArc.reverse_reverse

/-- Orientation reversal on colored arcs is injective. -/
theorem ColoredArc.reverse_injective : Injective (ColoredArc.reverse (ι := ι) (V := V)) :=
  ColoredArc.reverse_involutive.injective

/-- Embedding of colored arcs given by reversing arc orientation. -/
@[expose] def ColoredArc.reverseEmbedding : ColoredArc ι V ↪ ColoredArc ι V :=
  ⟨ColoredArc.reverse, ColoredArc.reverse_injective⟩

/-- Evaluation of `ColoredArc.reverseEmbedding` on a colored arc. -/
@[simp] theorem ColoredArc.reverseEmbedding_apply (e : ColoredArc ι V) :
    ColoredArc.reverseEmbedding e = e.reverse :=
  rfl

section SubgraphAndRainbow
variable {A : ι → Digraph V} {B B₁ B₂ : Finset (ColoredArc ι V)} {e : ColoredArc ι V} {m : ℕ}

/-- `B` is a colored subgraph of `A` if every `e ∈ B` is an arc of `A e.color`. -/
@[expose] def IsColoredSubgraph (A : ι → Digraph V) (B : Finset (ColoredArc ι V)) : Prop :=
  ∀ e ∈ B, (A e.color).Adj e.tail e.head

/-- Definitional unfolding of `IsColoredSubgraph`. -/
lemma isColoredSubgraph_def (A : ι → Digraph V) (B : Finset (ColoredArc ι V)) :
    IsColoredSubgraph A B = ∀ e ∈ B, (A e.color).Adj e.tail e.head :=
  rfl

/-- Characterization of `IsColoredSubgraph` by membership in each color's digraph. -/
@[grind =] theorem isColoredSubgraph_iff :
    IsColoredSubgraph A B ↔ ∀ e ∈ B, (A e.color).Adj e.tail e.head :=
  .rfl

/-- The empty arc set is a colored subgraph of any digraph family. -/
@[simp] theorem isColoredSubgraph_empty (A : ι → Digraph V) : IsColoredSubgraph A ∅ := by
  simp [isColoredSubgraph_iff]

/-- Any subset of a colored subgraph is a colored subgraph. -/
theorem IsColoredSubgraph.subset (h : IsColoredSubgraph A B₂) (hsub : B₁ ⊆ B₂) :
    IsColoredSubgraph A B₁ :=
  fun e he ↦ h e (hsub he)

/-- Inserting an arc into a colored subgraph preserves the property iff the arc belongs to its
color's digraph. -/
@[simp] theorem isColoredSubgraph_insert_iff [DecidableEq ι] [DecidableEq V] :
    IsColoredSubgraph A (insert e B) ↔
      (A e.color).Adj e.tail e.head ∧ IsColoredSubgraph A B := by
  simp [isColoredSubgraph_iff]

/-- Adjoining a valid colored arc to a colored subgraph yields a colored subgraph. -/
theorem IsColoredSubgraph.insert [DecidableEq ι] [DecidableEq V]
    (he : (A e.color).Adj e.tail e.head) (hB : IsColoredSubgraph A B) :
    IsColoredSubgraph A (insert e B) :=
  isColoredSubgraph_insert_iff.mpr ⟨he, hB⟩

/-- `B` is rainbow if distinct arcs in `B` have distinct colors. -/
@[expose] def IsRainbow (B : Finset (ColoredArc ι V)) : Prop :=
  ∀ e₁ ∈ B, ∀ e₂ ∈ B, e₁.color = e₂.color → e₁ = e₂

/-- Definitional unfolding of `IsRainbow`. -/
lemma isRainbow_def (B : Finset (ColoredArc ι V)) :
    IsRainbow B = ∀ e₁ ∈ B, ∀ e₂ ∈ B, e₁.color = e₂.color → e₁ = e₂ :=
  rfl

/-- Characterization of `IsRainbow` by injectivity of color on `B`. -/
@[grind =] theorem isRainbow_iff :
    IsRainbow B ↔ ∀ e₁ ∈ B, ∀ e₂ ∈ B, e₁.color = e₂.color → e₁ = e₂ :=
  .rfl

/-- The empty colored arc set is rainbow. -/
@[simp] theorem isRainbow_empty : IsRainbow (∅ : Finset (ColoredArc ι V)) := by
  simp [isRainbow_iff]

/-- Every singleton colored arc set is rainbow. -/
@[simp] theorem isRainbow_singleton (e : ColoredArc ι V) :
    IsRainbow ({e} : Finset (ColoredArc ι V)) := by
  simp [isRainbow_iff]

/-- Any subset of a rainbow colored arc set is rainbow. -/
theorem IsRainbow.subset (h : IsRainbow B₂) (hsub : B₁ ⊆ B₂) : IsRainbow B₁ :=
  fun e₁ h₁ e₂ h₂ hc ↦ h e₁ (hsub h₁) e₂ (hsub h₂) hc

/-- Inserting an arc into `B` preserves the rainbow property iff no distinct arc of `B` has the
same color. -/
theorem isRainbow_insert_iff [DecidableEq ι] [DecidableEq V] :
    IsRainbow (insert e B) ↔ (∀ e' ∈ B, e'.color = e.color → e' = e) ∧ IsRainbow B := by
  refine ⟨fun h ↦ ⟨fun e' he' hc ↦ h e' (mem_insert_of_mem he') e (mem_insert_self e B) hc,
    h.subset (subset_insert e B)⟩, fun ⟨he, hB⟩ e₁ h₁ e₂ h₂ hc ↦ ?_⟩
  rcases mem_insert.mp h₁ with rfl | h₁' <;> rcases mem_insert.mp h₂ with rfl | h₂'
  exacts [rfl, (he e₂ h₂' hc.symm).symm, he e₁ h₁' hc, hB e₁ h₁' e₂ h₂' hc]

/-- A rainbow arc set over a finite color set has cardinality at most the number of colors. -/
theorem IsRainbow.card_le_fintype_card [Fintype ι] (h : IsRainbow B) :
    B.card ≤ Fintype.card ι := by
  classical
  rw [← card_univ (α := ι)]
  exact card_le_card_of_injOn ColoredArc.color (fun _ _ ↦ mem_univ _) h

/-- `B` has color bound `m` if each color appears at most `m` times. -/
@[expose] def HasColorBound (m : ℕ) (B : Finset (ColoredArc ι V)) : Prop :=
  ∀ i : ι, ({e : ColoredArc ι V | e ∈ B ∧ e.color = i}).ncard ≤ m

/-- Definitional unfolding of `HasColorBound`. -/
lemma hasColorBound_def (m : ℕ) (B : Finset (ColoredArc ι V)) :
    HasColorBound m B = ∀ i : ι, ({e : ColoredArc ι V | e ∈ B ∧ e.color = i}).ncard ≤ m :=
  rfl

/-- Fiber-cardinality characterization of `HasColorBound`. -/
@[grind =] theorem hasColorBound_iff :
    HasColorBound m B ↔ ∀ i : ι, ({e : ColoredArc ι V | e ∈ B ∧ e.color = i}).ncard ≤ m :=
  .rfl

/-- An arc set is rainbow iff it has color bound `1`. -/
theorem isRainbow_iff_hasColorBound_one : IsRainbow B ↔ HasColorBound 1 B := by
  simp only [isRainbow_iff, hasColorBound_iff]
  have hfin : ∀ i, ({e : ColoredArc ι V | e ∈ B ∧ e.color = i}).Finite :=
    fun _ ↦ B.finite_toSet.subset fun _ he ↦ he.1
  exact ⟨fun h i ↦ (Set.ncard_le_one_iff (hfin i)).mpr
      fun a b ↦ h _ a.1 _ b.1 (a.2.trans b.2.symm),
    fun h e₁ h₁ e₂ h₂ hc ↦ (Set.ncard_le_one_iff (hfin e₂.color)).mp
      (h e₂.color) ⟨h₁, hc⟩ ⟨h₂, rfl⟩⟩

/-- Filtered `Finset.card` characterization of `HasColorBound`. -/
theorem hasColorBound_iff_card_filter_le [DecidableEq ι] :
    HasColorBound m B ↔ ∀ i : ι, (B.filter fun e ↦ e.color = i).card ≤ m := by
  simp only [hasColorBound_iff]
  refine forall_congr' fun i ↦ ?_
  rw [show {e : ColoredArc ι V | e ∈ B ∧ e.color = i} =
    ((B.filter fun e ↦ e.color = i : Finset _) : Set _) by ext; simp, Set.ncard_coe_finset]

end SubgraphAndRainbow

/-- Projection of `B` to an uncolored digraph on `V`. -/
@[expose] def projDigraph (B : Finset (ColoredArc ι V)) : Digraph V :=
  ⟨fun u v ↦ ∃ e ∈ B, e.tail = u ∧ e.head = v⟩

/-- Definitional unfolding of `projDigraph`. -/
lemma projDigraph_def (B : Finset (ColoredArc ι V)) :
    projDigraph B = ⟨fun u v ↦ ∃ e ∈ B, e.tail = u ∧ e.head = v⟩ :=
  rfl

/-- Adjacency characterization for `projDigraph`. -/
@[simp, grind =] theorem projDigraph_adj (B : Finset (ColoredArc ι V)) (u v : V) :
    (projDigraph B).Adj u v ↔ ∃ e ∈ B, e.tail = u ∧ e.head = v :=
  .rfl

/-- Projection of `B` to an uncolored digraph on a vertex `Finset` `W`. -/
@[expose] def projSubdigraph (W : Finset V) (B : Finset (ColoredArc ι V)) : Digraph W :=
  ⟨fun u v ↦ ∃ e ∈ B, e.tail = u.1 ∧ e.head = v.1⟩

/-- Definitional unfolding of `projSubdigraph`. -/
lemma projSubdigraph_def (W : Finset V) (B : Finset (ColoredArc ι V)) :
    projSubdigraph W B = ⟨fun u v : W ↦ ∃ e ∈ B, e.tail = u.1 ∧ e.head = v.1⟩ :=
  rfl

/-- Adjacency characterization for `projSubdigraph`. -/
@[simp, grind =] theorem projSubdigraph_adj (W : Finset V) (B : Finset (ColoredArc ι V))
    (u v : W) : (projSubdigraph W B).Adj u v ↔ ∃ e ∈ B, e.tail = u.1 ∧ e.head = v.1 :=
  .rfl

end ColoredArcs

/-! ### 2. Rooted Out- and In-Arborescences, Characterizations, and Surgery -/

section Arborescences
variable {ι V : Type*}

/-- `B` forms an out-arborescence on `W` rooted at `r`. -/
@[expose] def IsRootedArborescenceOn (W : Finset V) (r : V) (B : Finset (ColoredArc ι V)) : Prop :=
  r ∈ W ∧ (∀ e ∈ B, e.tail ∈ W ∧ e.head ∈ W) ∧ (∀ e ∈ B, e.head ≠ r) ∧
    (∀ e₁ ∈ B, ∀ e₂ ∈ B, e₁.head = e₂.head → e₁ = e₂) ∧ (projSubdigraph W B).IsRootedTree

/-- Definitional unfolding of `IsRootedArborescenceOn`. -/
lemma isRootedArborescenceOn_def (W : Finset V) (r : V) (B : Finset (ColoredArc ι V)) :
    IsRootedArborescenceOn W r B = (r ∈ W ∧ (∀ e ∈ B, e.tail ∈ W ∧ e.head ∈ W) ∧
      (∀ e ∈ B, e.head ≠ r) ∧ (∀ e₁ ∈ B, ∀ e₂ ∈ B, e₁.head = e₂.head → e₁ = e₂) ∧
      (projSubdigraph W B).IsRootedTree) :=
  rfl

/-- `B` forms an arborescence on `W` if it is rooted at some `r ∈ W`. -/
@[expose] def IsArborescenceOn (W : Finset V) (B : Finset (ColoredArc ι V)) : Prop :=
  ∃ r, IsRootedArborescenceOn W r B

/-- Definitional unfolding of `IsArborescenceOn`. -/
lemma isArborescenceOn_def (W : Finset V) (B : Finset (ColoredArc ι V)) :
    IsArborescenceOn W B = ∃ r, IsRootedArborescenceOn W r B :=
  rfl

/-- `B` forms a spanning arborescence on finite `V` rooted at `r`. -/
@[expose] def IsRootedSpanningArborescence [Fintype V] (r : V)
    (B : Finset (ColoredArc ι V)) : Prop :=
  IsRootedArborescenceOn univ r B

/-- Definitional unfolding of `IsRootedSpanningArborescence`. -/
lemma isRootedSpanningArborescence_def [Fintype V] (r : V) (B : Finset (ColoredArc ι V)) :
    IsRootedSpanningArborescence r B = IsRootedArborescenceOn univ r B :=
  rfl

/-- `B` forms a spanning arborescence on finite `V`. -/
@[expose] def IsSpanningArborescence [Fintype V] (B : Finset (ColoredArc ι V)) : Prop :=
  IsArborescenceOn univ B

/-- Definitional unfolding of `IsSpanningArborescence`. -/
lemma isSpanningArborescence_def [Fintype V] (B : Finset (ColoredArc ι V)) :
    IsSpanningArborescence B = IsArborescenceOn univ B :=
  rfl

/-- `B` forms an in-arborescence on `W` rooted at `r` via arc reversal. -/
@[expose] def IsRootedInArborescenceOn (W : Finset V) (r : V)
    (B : Finset (ColoredArc ι V)) : Prop :=
  IsRootedArborescenceOn W r (B.map ColoredArc.reverseEmbedding)

/-- Definitional unfolding of `IsRootedInArborescenceOn`. -/
lemma isRootedInArborescenceOn_def (W : Finset V) (r : V) (B : Finset (ColoredArc ι V)) :
    IsRootedInArborescenceOn W r B =
      IsRootedArborescenceOn W r (B.map ColoredArc.reverseEmbedding) :=
  rfl

section ArborescenceTheory
variable {W : Finset V} {r : V} {B : Finset (ColoredArc ι V)} {e e₁ e₂ : ColoredArc ι V}

/-- Equivalence characterization of `IsRootedArborescenceOn`. -/
@[grind =] theorem isRootedArborescenceOn_iff : IsRootedArborescenceOn W r B ↔
    r ∈ W ∧ (∀ e ∈ B, e.tail ∈ W ∧ e.head ∈ W) ∧ (∀ e ∈ B, e.head ≠ r) ∧
      (∀ e₁ ∈ B, ∀ e₂ ∈ B, e₁.head = e₂.head → e₁ = e₂) ∧
      (projSubdigraph W B).IsRootedTree :=
  .rfl

/-- Equivalence characterization of `IsArborescenceOn`. -/
@[grind =] theorem isArborescenceOn_iff :
    IsArborescenceOn W B ↔ ∃ r, IsRootedArborescenceOn W r B :=
  .rfl

/-- Equivalence characterization of `IsRootedSpanningArborescence`. -/
@[grind =] theorem isRootedSpanningArborescence_iff [Fintype V] :
    IsRootedSpanningArborescence r B ↔ IsRootedArborescenceOn univ r B :=
  .rfl

/-- Equivalence characterization of `IsSpanningArborescence`. -/
@[grind =] theorem isSpanningArborescence_iff [Fintype V] :
    IsSpanningArborescence B ↔ IsArborescenceOn univ B :=
  .rfl

/-- Every rooted spanning arborescence is a spanning arborescence. -/
theorem IsRootedSpanningArborescence.isSpanningArborescence [Fintype V]
    (h : IsRootedSpanningArborescence r B) : IsSpanningArborescence B :=
  ⟨r, h⟩

/-- Equivalence characterization of `IsRootedInArborescenceOn` via reversed arcs. -/
@[grind =] theorem isRootedInArborescenceOn_iff : IsRootedInArborescenceOn W r B ↔
    IsRootedArborescenceOn W r (B.map ColoredArc.reverseEmbedding) :=
  .rfl

/-- The root of a rooted arborescence on `W` belongs to `W`. -/
theorem IsRootedArborescenceOn.mem_root (h : IsRootedArborescenceOn W r B) : r ∈ W :=
  h.1

/-- The tail of every arc in a rooted arborescence on `W` lies in `W`. -/
theorem IsRootedArborescenceOn.tail_mem (h : IsRootedArborescenceOn W r B) (he : e ∈ B) :
    e.tail ∈ W :=
  (h.2.1 e he).1

/-- The head of every arc in a rooted arborescence on `W` lies in `W`. -/
theorem IsRootedArborescenceOn.head_mem (h : IsRootedArborescenceOn W r B) (he : e ∈ B) :
    e.head ∈ W :=
  (h.2.1 e he).2

/-- No arc of a rooted arborescence enters its root `r`. -/
theorem IsRootedArborescenceOn.head_ne_root (h : IsRootedArborescenceOn W r B) (he : e ∈ B) :
    e.head ≠ r :=
  h.2.2.1 e he

/-- Distinct arcs in a rooted arborescence have distinct heads. -/
theorem IsRootedArborescenceOn.eq_of_head_eq (h : IsRootedArborescenceOn W r B) (h₁ : e₁ ∈ B)
    (h₂ : e₂ ∈ B) (hh : e₁.head = e₂.head) : e₁ = e₂ :=
  h.2.2.2.1 e₁ h₁ e₂ h₂ hh

/-- The projected subdigraph of a rooted arborescence on `W` is a rooted tree. -/
theorem IsRootedArborescenceOn.isRootedTree (h : IsRootedArborescenceOn W r B) :
    (projSubdigraph W B).IsRootedTree :=
  h.2.2.2.2

/-- The vertex set of a rooted arborescence is nonempty. -/
theorem IsRootedArborescenceOn.nonempty (h : IsRootedArborescenceOn W r B) :
    W.Nonempty :=
  ⟨r, h.mem_root⟩

/-- Every rooted arborescence on `W` is an arborescence on `W`. -/
theorem IsRootedArborescenceOn.isArborescenceOn (h : IsRootedArborescenceOn W r B) :
    IsArborescenceOn W B :=
  ⟨r, h⟩

/-- The root `r` is a source in the projected subdigraph `projSubdigraph W B`. -/
theorem IsRootedArborescenceOn.isSource_root (h : IsRootedArborescenceOn W r B) :
    (projSubdigraph W B).IsSource ⟨r, h.mem_root⟩ :=
  fun _ ⟨_, he, _, hh⟩ ↦ h.head_ne_root he hh

private lemma IsRootedArborescenceOn.reflTransGen_root (h : IsRootedArborescenceOn W r B)
    (v : W) : ReflTransGen (projSubdigraph W B).Adj ⟨r, h.mem_root⟩ v := by
  have : Nonempty W := ⟨⟨r, h.mem_root⟩⟩
  obtain ⟨r₀, ⟨_, hreach⟩, _⟩ := h.isRootedTree.existsUnique_root
  exact (h.isSource_root.eq_of_reflTransGen (hreach ⟨r, h.mem_root⟩)) ▸ hreach v

private lemma IsRootedArborescenceOn.isSource_iff_eq_root (h : IsRootedArborescenceOn W r B)
    {v : W} : (projSubdigraph W B).IsSource v ↔ v = ⟨r, h.mem_root⟩ :=
  ⟨fun hv ↦ (hv.eq_of_reflTransGen (h.reflTransGen_root v)).symm, fun hv ↦ hv ▸ h.isSource_root⟩

/-- The root of a rooted arborescence on `W` is uniquely determined by `W` and `B`. -/
theorem IsRootedArborescenceOn.root_unique {r₁ r₂ : V} (h₁ : IsRootedArborescenceOn W r₁ B)
    (h₂ : IsRootedArborescenceOn W r₂ B) : r₁ = r₂ :=
  congrArg Subtype.val ((h₁.isSource_iff_eq_root.mp h₂.isSource_root).symm)

/-- Every non-root vertex in a rooted arborescence admits a unique incoming arc in `B`. -/
theorem IsRootedArborescenceOn.existsUnique_incoming (h : IsRootedArborescenceOn W r B) :
    ∀ v ∈ W, v ≠ r → ∃! e, e ∈ B ∧ e.head = v := by
  intro v hv hne
  have hnsrc : ¬ (projSubdigraph W B).IsSource ⟨v, hv⟩ :=
    h.isSource_iff_eq_root.not.mpr fun heq ↦ hne (congrArg Subtype.val heq)
  rw [isSource_iff] at hnsrc
  push Not at hnsrc
  obtain ⟨_, e, heB, -, hh⟩ := hnsrc
  exact ⟨e, ⟨heB, hh⟩, fun e' ⟨he'B, hh'⟩ ↦ h.eq_of_head_eq he'B heB (hh'.trans hh.symm)⟩

private lemma card_add_one_eq_of_incoming (hr : r ∈ W) (hmem : ∀ e ∈ B, e.tail ∈ W ∧ e.head ∈ W)
    (hner : ∀ e ∈ B, e.head ≠ r) (huniq : ∀ v ∈ W, v ≠ r → ∃! e, e ∈ B ∧ e.head = v) :
    B.card + 1 = W.card := by
  classical
  rw [card_bij (fun e (_ : e ∈ B) ↦ e.head)
    (fun e he ↦ mem_erase.mpr ⟨hner e he, (hmem e he).2⟩)
    (fun e₁ h₁ e₂ h₂ hh ↦
      (huniq e₁.head (hmem e₁ h₁).2 (hner e₁ h₁)).unique ⟨h₁, rfl⟩ ⟨h₂, hh.symm⟩)
    (fun v hv ↦
      let ⟨hvr, hvW⟩ := mem_erase.mp hv
      let ⟨e, ⟨heB, hh⟩, _⟩ := huniq v hvW hvr
      ⟨e, heB, hh⟩),
    card_erase_add_one hr]

/-- A rooted arborescence on `W` satisfies `B.card + 1 = W.card`. -/
theorem IsRootedArborescenceOn.card_add_one_eq (h : IsRootedArborescenceOn W r B) :
    B.card + 1 = W.card :=
  card_add_one_eq_of_incoming h.mem_root h.2.1 h.2.2.1 h.existsUnique_incoming

/-- A rooted arborescence on `W` has `W.card - 1` arcs. -/
theorem IsRootedArborescenceOn.card_eq (h : IsRootedArborescenceOn W r B) :
    B.card = W.card - 1 := by
  have := h.card_add_one_eq
  omega

/-- Weak-connectivity characterization of `IsRootedArborescenceOn`: unique incoming arcs on
`W \ {r}` together with connectivity of the underlying simple graph suffice. -/
theorem isRootedArborescenceOn_iff_connected : IsRootedArborescenceOn W r B ↔
    r ∈ W ∧ (∀ e ∈ B, e.tail ∈ W ∧ e.head ∈ W) ∧ (∀ e ∈ B, e.head ≠ r) ∧
      (∀ v ∈ W, v ≠ r → ∃! e, e ∈ B ∧ e.head = v) ∧
      (projSubdigraph W B).toSimpleGraphInclusive.Connected := by
  refine ⟨fun h ↦ ⟨h.mem_root, h.2.1, h.2.2.1, h.existsUnique_incoming,
    h.isRootedTree.1.connected_toSimpleGraphInclusive⟩, fun ⟨hr, hmem, hner, huniq, hconn⟩ ↦ ?_⟩
  classical
  -- Step 1: deduce head injectivity and the arc-count identity `B.card + 1 = W.card`.
  have hhead_inj : ∀ e₁ ∈ B, ∀ e₂ ∈ B, e₁.head = e₂.head → e₁ = e₂ := fun e₁ h₁ e₂ h₂ hh ↦
    (huniq e₁.head (hmem e₁ h₁).2 (hner e₁ h₁)).unique ⟨h₁, rfl⟩ ⟨h₂, hh.symm⟩
  have hBcard := card_add_one_eq_of_incoming hr hmem hner huniq
  -- Step 2: squeeze `|W| ≤ |E(G)| + 1 ≤ |φ(B')| + 1 ≤ |B'| + 1 ≤ |B| + 1 = |W|`.
  let G := (projSubdigraph W B).toSimpleGraphInclusive
  let B' := B.filter fun e ↦ e.tail ≠ e.head
  let φ : ColoredArc ι V → Sym2 V := fun e ↦ s(e.tail, e.head)
  have hsub_edge : G.edgeFinset.image (Sym2.map Subtype.val) ⊆ B'.image φ := by
    rintro _ hx
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hx
    rw [SimpleGraph.mem_edgeFinset] at hm
    refine Sym2.ind (fun u v hm ↦ ?_) m hm
    rcases hm with ⟨huv, ⟨e, he, ht, hh⟩ | ⟨e, he, ht, hh⟩⟩ <;> refine mem_image.mpr
      ⟨e, mem_filter.mpr ⟨he, fun q ↦ huv (Subtype.ext ?_)⟩, by simp [φ, ht, hh, Sym2.eq_swap]⟩
    exacts [ht.symm.trans (q.trans hh), hh.symm.trans (q.symm.trans ht)]
  have hle1 : G.edgeFinset.card ≤ (B'.image φ).card :=
    (card_image_of_injective G.edgeFinset (Sym2.map.injective Subtype.val_injective)) ▸
      card_le_card hsub_edge
  have hle2 : (B'.image φ).card ≤ B'.card := card_image_le
  have hle3 : B'.card ≤ B.card := card_filter_le _ _
  have hconn_card : W.card ≤ G.edgeFinset.card + 1 := by
    have hc := hconn.card_vert_le_card_edgeSet_add_one
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe,
      ← SimpleGraph.edgeFinset_card] at hc
  -- Step 3: conclude no loops, no antiparallel arcs, `G.IsTree`, and unique in-neighbors.
  have heq_B' : B' = B := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have hinj_φ : Set.InjOn φ B := by
    rw [← heq_B', ← card_image_iff]
    omega
  have horient : (projSubdigraph W B).IsOriented := by
    rintro u v ⟨e₁, he₁, ht₁, hh₁⟩ ⟨e₂, he₂, ht₂, hh₂⟩
    have he12 := hinj_φ he₁ he₂ (by simp [φ, ht₁, hh₁, ht₂, hh₂, Sym2.eq_swap])
    exact (mem_filter.mp (heq_B'.symm ▸ he₁ : e₁ ∈ B')).2
      (ht₁.trans (hh₂.symm.trans (congrArg ColoredArc.head he12.symm)))
  have htree : G.IsTree := SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      Fintype.card_coe]
    omega⟩
  refine ⟨hr, hmem, hner, hhead_inj, ⟨horient, htree⟩, ?_⟩
  rintro _ _ ⟨e₁, h₁, t₁, k₁⟩ _ ⟨e₂, h₂, t₂, k₂⟩
  exact Subtype.ext (t₁.symm.trans ((congrArg ColoredArc.tail
    (hhead_inj e₁ h₁ e₂ h₂ (k₁.trans k₂.symm))).trans t₂))

/-- Directed-reachability characterization of `IsRootedArborescenceOn`. -/
theorem isRootedArborescenceOn_iff_reachable : IsRootedArborescenceOn W r B ↔
    ∃ hr : r ∈ W, (∀ e ∈ B, e.tail ∈ W ∧ e.head ∈ W) ∧ (∀ e ∈ B, e.head ≠ r) ∧
      (∀ v ∈ W, v ≠ r → ∃! e, e ∈ B ∧ e.head = v) ∧
      ∀ v (hv : v ∈ W), ReflTransGen (projSubdigraph W B).Adj ⟨r, hr⟩ ⟨v, hv⟩ :=
  ⟨fun h ↦ ⟨h.mem_root, h.2.1, h.2.2.1, h.existsUnique_incoming,
    fun v hv ↦ h.reflTransGen_root ⟨v, hv⟩⟩, fun ⟨hr, hmem, hner, huniq, hreach⟩ ↦
    isRootedArborescenceOn_iff_connected.mpr ⟨hr, hmem, hner, huniq,
      { preconnected := fun u v ↦ (reflTransGen_imp_reachable (hreach u.1 u.2)).symm.trans
          (reflTransGen_imp_reachable (hreach v.1 v.2)),
        nonempty := ⟨⟨r, hr⟩⟩ }⟩⟩

/-- Strict potential constructor for `IsRootedArborescenceOn`: unique incoming arcs on `W \ {r}`
together with a strictly increasing rank function along arcs produce a rooted arborescence. -/
theorem isRootedArborescenceOn_of_rank (hr : r ∈ W) (hmem : ∀ e ∈ B, e.tail ∈ W ∧ e.head ∈ W)
    (hner : ∀ e ∈ B, e.head ≠ r) (huniq : ∀ v ∈ W, v ≠ r → ∃! e, e ∈ B ∧ e.head = v)
    (hrank : ∃ rank : V → ℕ, ∀ e ∈ B, rank e.tail < rank e.head) :
    IsRootedArborescenceOn W r B := by
  obtain ⟨rank, hlt⟩ := hrank
  refine isRootedArborescenceOn_iff_reachable.mpr ⟨hr, hmem, hner, huniq, ?_⟩
  have hgen : ∀ (n : ℕ) (v : V) (hv : v ∈ W), rank v = n →
      ReflTransGen (projSubdigraph W B).Adj ⟨r, hr⟩ ⟨v, hv⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv hrv
      by_cases hvr : v = r
      · subst hvr
        exact .refl
      · obtain ⟨e, ⟨heB, hhead⟩, -⟩ := huniq v hv hvr
        exact (ih (rank e.tail) (by rw [← hrv, ← hhead]; exact hlt e heB) e.tail (hmem e heB).1
          rfl).tail ⟨e, heB, rfl, hhead⟩
  exact fun v hv ↦ hgen (rank v) v hv rfl

private lemma IsRootedArborescenceOn.exists_pos_rank (h : IsRootedArborescenceOn W r B) :
    ∃ rank : V → ℕ, (∀ v, rank v = 0 ↔ v ∉ W) ∧ ∀ e ∈ B, rank e.tail < rank e.head := by
  classical
  let _ : Fintype W := fintypeCoeSort W
  obtain ⟨σ, hσ⟩ := isAcyclic_iff_exists_equiv_fin.mp h.isRootedTree.isAcyclic
  refine ⟨fun v ↦ if hv : v ∈ W then (σ ⟨v, hv⟩).val + 1 else 0,
    fun v ↦ by dsimp only; split_ifs with hv <;> simp [hv], fun e he ↦ ?_⟩
  have ht := h.tail_mem he
  have hh := h.head_mem he
  have := Fin.lt_def.mp (hσ (u := ⟨e.tail, ht⟩) (v := ⟨e.head, hh⟩) ⟨e, he, rfl, rfl⟩)
  simp only [ht, hh, ↓reduceDIte]
  omega

/-- The empty arc set forms a rooted arborescence on the singleton `{r}` at `r`. -/
theorem isRootedArborescenceOn_singleton (r : V) :
    IsRootedArborescenceOn {r} r (∅ : Finset (ColoredArc ι V)) :=
  isRootedArborescenceOn_of_rank (mem_singleton_self r) (by simp) (by simp)
    (fun _ hv hne ↦ (hne (mem_singleton.mp hv)).elim) ⟨fun _ ↦ 0, by simp⟩

/-- Attaching a fresh leaf `v ∉ W` from `u ∈ W` preserves `IsRootedArborescenceOn`. -/
theorem IsRootedArborescenceOn.insert_leaf [DecidableEq ι] [DecidableEq V]
    (h : IsRootedArborescenceOn W r B) (c : ι) {u v : V} (hu : u ∈ W) (hv : v ∉ W) :
    IsRootedArborescenceOn (insert v W) r (insert ⟨c, u, v⟩ B) := by
  obtain ⟨rank, _, hlt⟩ := h.exists_pos_rank
  refine isRootedArborescenceOn_of_rank (mem_insert_of_mem h.mem_root)
    ((forall_mem_insert _ _ _).mpr ⟨⟨mem_insert_of_mem hu, mem_insert_self v W⟩,
      fun e he ↦ ⟨mem_insert_of_mem (h.tail_mem he), mem_insert_of_mem (h.head_mem he)⟩⟩)
    ((forall_mem_insert _ _ _).mpr ⟨fun q ↦ hv (by dsimp only at q; exact q ▸ h.mem_root),
      h.2.2.1⟩) ?_ ⟨fun x ↦ if x = v then rank u + 1 else rank x,
      (forall_mem_insert _ _ _).mpr ⟨by simp [show u ≠ v from fun q ↦ hv (q ▸ hu)], fun e he ↦ by
        simp [show e.tail ≠ v from fun q ↦ hv (q ▸ h.tail_mem he),
          show e.head ≠ v from fun q ↦ hv (q ▸ h.head_mem he), hlt e he]⟩⟩
  intro w hw hwr
  rcases mem_insert.mp hw with rfl | hwW
  · refine ⟨⟨c, u, w⟩, ⟨mem_insert_self _ _, rfl⟩, fun e' ⟨he'B, hh⟩ ↦ ?_⟩
    rcases mem_insert.mp he'B with rfl | he'
    exacts [rfl, (hv (hh ▸ h.head_mem he')).elim]
  · obtain ⟨e, ⟨heB, hh⟩, huniq⟩ := h.existsUnique_incoming w hwW hwr
    refine ⟨e, ⟨mem_insert_of_mem heB, hh⟩, fun e' ⟨he'B, hh'⟩ ↦ ?_⟩
    rcases mem_insert.mp he'B with rfl | he'
    exacts [(hv (by dsimp only at hh'; exact hh' ▸ hwW)).elim, huniq e' ⟨he', hh'⟩]

/-- Prepending a fresh root `v ∉ W` with arc `(c, v, r)` preserves `IsRootedArborescenceOn`. -/
theorem IsRootedArborescenceOn.insert_new_root [DecidableEq ι] [DecidableEq V]
    (h : IsRootedArborescenceOn W r B) (c : ι) {v : V} (hv : v ∉ W) :
    IsRootedArborescenceOn (insert v W) v (insert ⟨c, v, r⟩ B) := by
  obtain ⟨rank, hzero, hlt⟩ := h.exists_pos_rank
  refine isRootedArborescenceOn_of_rank (mem_insert_self v W)
    ((forall_mem_insert _ _ _).mpr ⟨⟨mem_insert_self v W, mem_insert_of_mem h.mem_root⟩,
      fun e he ↦ ⟨mem_insert_of_mem (h.tail_mem he), mem_insert_of_mem (h.head_mem he)⟩⟩)
    ((forall_mem_insert _ _ _).mpr ⟨fun q ↦ hv (by dsimp only at q; exact q ▸ h.mem_root),
      fun e he q ↦ hv (q ▸ h.head_mem he)⟩) ?_
    ⟨rank, (forall_mem_insert _ _ _).mpr ⟨by
      have := (hzero v).mpr hv
      have := mt (hzero r).mp (not_not.mpr h.mem_root)
      dsimp only
      omega, hlt⟩⟩
  intro w hw hwv
  have hwW : w ∈ W := (mem_insert.mp hw).resolve_left hwv
  by_cases hwr : w = r
  · subst hwr
    refine ⟨⟨c, v, w⟩, ⟨mem_insert_self _ _, rfl⟩, fun e' ⟨he'B, hh⟩ ↦ ?_⟩
    rcases mem_insert.mp he'B with rfl | he'
    exacts [rfl, (h.head_ne_root he' hh).elim]
  · obtain ⟨e, ⟨heB, hh⟩, huniq⟩ := h.existsUnique_incoming w hwW hwr
    refine ⟨e, ⟨mem_insert_of_mem heB, hh⟩, fun e' ⟨he'B, hh'⟩ ↦ ?_⟩
    rcases mem_insert.mp he'B with rfl | he'
    exacts [(hwr hh'.symm).elim, huniq e' ⟨he', hh'⟩]

/-- The empty arc set forms a rooted in-arborescence on the singleton `{r}` at `r`. -/
theorem isRootedInArborescenceOn_singleton (r : V) :
    IsRootedInArborescenceOn {r} r (∅ : Finset (ColoredArc ι V)) := by
  simp [IsRootedInArborescenceOn, isRootedArborescenceOn_singleton]

/-- Attaching a fresh vertex `u ∉ W` with arc `(c, u, v)` into `v ∈ W` preserves
`IsRootedInArborescenceOn`. -/
theorem IsRootedInArborescenceOn.insert_in [DecidableEq ι] [DecidableEq V]
    (h : IsRootedInArborescenceOn W r B) (c : ι) {u v : V} (hu : u ∉ W) (hv : v ∈ W) :
    IsRootedInArborescenceOn (insert u W) r (insert ⟨c, u, v⟩ B) := by
  rw [IsRootedInArborescenceOn, map_insert]
  exact h.insert_leaf c hv hu

/-- A rooted in-arborescence on `W` satisfies `B.card + 1 = W.card`. -/
theorem IsRootedInArborescenceOn.card_add_one_eq (h : IsRootedInArborescenceOn W r B) :
    B.card + 1 = W.card := by
  simpa using (IsRootedArborescenceOn.card_add_one_eq h)

/-- A rooted in-arborescence on `W` has `W.card - 1` arcs. -/
theorem IsRootedInArborescenceOn.card_eq (h : IsRootedInArborescenceOn W r B) :
    B.card = W.card - 1 := by
  have := h.card_add_one_eq
  omega

/-- The root of a rooted in-arborescence on `W` belongs to `W`. -/
theorem IsRootedInArborescenceOn.mem_root (h : IsRootedInArborescenceOn W r B) : r ∈ W :=
  IsRootedArborescenceOn.mem_root h

/-- Every vertex of a rooted in-arborescence reaches the root along `projDigraph B`. -/
theorem IsRootedInArborescenceOn.reflTransGen_projDigraph (h : IsRootedInArborescenceOn W r B)
    {u : V} (hu : u ∈ W) : ReflTransGen (projDigraph B).Adj u r := by
  have hgen : ∀ {x y : W},
      ReflTransGen (projSubdigraph W (B.map ColoredArc.reverseEmbedding)).Adj x y →
        ReflTransGen (projDigraph B).Adj y.1 x.1 := by
    intro x y hxy
    induction hxy with
    | refl => exact .refl
    | @tail _ _ _ hab ih =>
      rcases hab with ⟨e', he', ht, hh⟩
      rcases mem_map.mp he' with ⟨e, heB, rfl⟩
      exact ReflTransGen.head ⟨e, heB, hh, ht⟩ ih
  exact hgen (IsRootedArborescenceOn.reflTransGen_root h ⟨u, hu⟩)

/-- In a finite rooted tree with source `r₀ ∈ S` and `v₀ ∉ S`, some arc leaves `S`. -/
theorem IsRootedTree.exists_boundary_arc [Finite V] {D : Digraph V} (hD : D.IsRootedTree)
    {r₀ v₀ : V} {S : Set V} (hr₀ : D.IsSource r₀) (hrS : r₀ ∈ S) (hvS : v₀ ∉ S) :
    ∃ u ∈ S, ∃ v ∉ S, D.Adj u v := by
  have : Nonempty V := ⟨r₀⟩
  obtain ⟨r, ⟨_, hreach⟩, _⟩ := hD.existsUnique_root
  have haux : ∀ {b : V}, ReflTransGen D.Adj r₀ b → b ∉ S → ∃ u ∈ S, ∃ v ∉ S, D.Adj u v := by
    intro b hab hb
    induction hab with
    | refl => exact (hb hrS).elim
    | @tail x y _ hxy ih =>
      by_cases hx : x ∈ S
      exacts [⟨x, hx, y, hb, hxy⟩, ih hx]
  exact haux ((hr₀.eq_of_reflTransGen (hreach r₀)) ▸ hreach v₀) hvS

/-- Dual boundary-arc lemma: if `r₀ ∉ S` and `v₀ ∈ S`, some arc enters `S`. -/
theorem IsRootedTree.exists_boundary_arc_in [Finite V] {D : Digraph V} (hD : D.IsRootedTree)
    {r₀ v₀ : V} {S : Set V} (hr₀ : D.IsSource r₀) (hrS : r₀ ∉ S) (hvS : v₀ ∈ S) :
    ∃ u ∉ S, ∃ v ∈ S, D.Adj u v := by
  obtain ⟨u, hu, v, hv, huv⟩ := hD.exists_boundary_arc (S := Sᶜ) hr₀ hrS (not_not.mpr hvS)
  exact ⟨u, hu, v, not_not.mp hv, huv⟩

/-- Every rooted arborescence of size `|B|` contains a rooted sub-arborescence of any size
`k ≤ |B|` sharing the same root. -/
theorem IsRootedArborescenceOn.exists_subset_card (h : IsRootedArborescenceOn W r B) {k : ℕ}
    (hk : k ≤ B.card) : ∃ W' ⊆ W, ∃ B' ⊆ B, B'.card = k ∧ IsRootedArborescenceOn W' r B' := by
  classical
  induction k with
  | zero =>
    exact ⟨{r}, singleton_subset_iff.mpr h.mem_root, ∅, empty_subset _, rfl,
      isRootedArborescenceOn_singleton r⟩
  | succ m ih =>
    obtain ⟨W', hW', B', hB', hcard', harb'⟩ := ih (by omega)
    obtain ⟨v₀, hv₀W, hv₀_not⟩ := exists_mem_notMem_of_card_lt_card (s := W') (t := W)
      (by have := harb'.card_add_one_eq; have := h.card_add_one_eq; omega)
    obtain ⟨u, huW', v, hvW', e, heB, ht, hh⟩ := h.isRootedTree.exists_boundary_arc
      (v₀ := ⟨v₀, hv₀W⟩) (S := {x : W | x.1 ∈ W'}) h.isSource_root harb'.mem_root hv₀_not
    have he_eq : e = ⟨e.color, u.1, v.1⟩ := ColoredArc.ext rfl ht hh
    have he_not : e ∉ B' := fun he' ↦ hvW' (hh ▸ harb'.head_mem he' : v.1 ∈ W')
    exact ⟨insert v.1 W', insert_subset_iff.mpr ⟨v.2, hW'⟩, insert e B',
      insert_subset_iff.mpr ⟨heB, hB'⟩, card_insert_of_notMem he_not ▸ congrArg (· + 1) hcard',
      he_eq ▸ harb'.insert_leaf e.color huW' hvW'⟩

/-- In a rooted in-arborescence on `W` at `r`, every `u ∈ W` admits a directed sub-path `P ⊆ B`
from `u` to `r` that is simultaneously an out-arborescence at `u` and an in-arborescence at `r`. -/
theorem IsRootedInArborescenceOn.exists_directed_path_to_root (h : IsRootedInArborescenceOn W r B)
    {u : V} (hu : u ∈ W) : ∃ U ⊆ W, ∃ P ⊆ B, u ∈ U ∧ r ∈ U ∧ IsRootedArborescenceOn U u P ∧
      IsRootedInArborescenceOn U r P ∧ ReflTransGen (projDigraph P).Adj u r := by
  classical
  let Drev := projSubdigraph W (B.map ColoredArc.reverseEmbedding)
  have hacyc : Drev.IsAcyclic := (IsRootedArborescenceOn.isRootedTree h).isAcyclic
  have hgen : ∀ {x : W}, ReflTransGen Drev.Adj ⟨r, h.mem_root⟩ x →
      ∃ U ⊆ W, ∃ P ⊆ B, x.1 ∈ U ∧ r ∈ U ∧ (∀ z : W, z.1 ∈ U → ReflTransGen Drev.Adj z x) ∧
        IsRootedArborescenceOn U x.1 P ∧ IsRootedInArborescenceOn U r P := by
    intro x hx
    induction hx with
    | refl =>
      exact ⟨{r}, singleton_subset_iff.mpr h.mem_root, ∅, empty_subset _,
        mem_singleton_self r, mem_singleton_self r, fun z hz ↦ by
          rw [show z = ⟨r, h.mem_root⟩ from Subtype.ext (mem_singleton.mp hz)],
        isRootedArborescenceOn_singleton r, isRootedInArborescenceOn_singleton r⟩
    | @tail y w _ hyw ih =>
      obtain ⟨U, hUW, P, hPB, hyU, hrU, hUreach, hout, hin⟩ := ih
      rcases hyw with ⟨e', he', ht, hh⟩
      rcases mem_map.mp he' with ⟨e, heB, rfl⟩
      have hw : w.1 ∉ U := fun hwU ↦ hacyc w (.tail' (hUreach w hwU) ⟨e.reverse, he', ht, hh⟩)
      have he_eq : e = ⟨e.color, w.1, y.1⟩ := ColoredArc.ext rfl hh ht
      exact ⟨insert w.1 U, insert_subset_iff.mpr ⟨w.2, hUW⟩, insert e P,
        insert_subset_iff.mpr ⟨heB, hPB⟩, mem_insert_self _ _, mem_insert_of_mem hrU,
        fun z hz ↦ (mem_insert.mp hz).elim (fun q ↦ by rw [Subtype.ext q])
          fun hzU ↦ (hUreach z hzU).tail ⟨e.reverse, he', ht, hh⟩,
        he_eq ▸ hout.insert_new_root e.color hw, he_eq ▸ hin.insert_in e.color hw hyU⟩
  obtain ⟨U, hUW, P, hPB, huU, hrU, -, hout, hin⟩ :=
    hgen (IsRootedArborescenceOn.reflTransGen_root h ⟨u, hu⟩)
  exact ⟨U, hUW, P, hPB, huU, hrU, hout, hin, hin.reflTransGen_projDigraph huU⟩

end ArborescenceTheory
end Arborescences

/-! ### 3. Star and Path Arborescences -/

section StarsAndPaths
variable {V : Type*} {D : Digraph V} {r : V}

/-- `D` is a rooted star at `r` if it is a rooted tree with source `r` and sinks `v ≠ r`. -/
@[expose] def IsRootedStar (D : Digraph V) (r : V) : Prop :=
  D.IsRootedTree ∧ D.IsSource r ∧ ∀ v : V, v ≠ r → D.IsSink v

/-- Definitional unfolding of `IsRootedStar`. -/
lemma isRootedStar_def (D : Digraph V) (r : V) :
    D.IsRootedStar r = (D.IsRootedTree ∧ D.IsSource r ∧ ∀ v : V, v ≠ r → D.IsSink v) :=
  rfl

/-- Equivalence characterization of `IsRootedStar`. -/
@[grind =] theorem isRootedStar_iff :
    D.IsRootedStar r ↔ D.IsRootedTree ∧ D.IsSource r ∧ ∀ v : V, v ≠ r → D.IsSink v :=
  .rfl

/-- Adjacency characterization of rooted stars on an arbitrary vertex type: `D` is a rooted star at
`r` iff its arcs are precisely `(r, v)` with `v ≠ r`. -/
theorem isRootedStar_iff_adj : D.IsRootedStar r ↔ ∀ u v : V, D.Adj u v ↔ u = r ∧ v ≠ r := by
  refine ⟨fun ⟨htree, _, hsink⟩ u v ↦ ⟨fun huv ↦ ?_, fun ⟨hur, hvr⟩ ↦ ?_⟩, fun hadj ↦ ?_⟩
  · have hur : u = r := by_contra fun hne ↦ hsink u hne v huv
    exact ⟨hur, fun hvr ↦ htree.1.isOrientedForest.isLoopless _ (hur ▸ hvr ▸ huv)⟩
  · subst hur
    obtain ⟨q⟩ := htree.1.2.connected.preconnected v u
    cases q with
    | nil => exact (hvr rfl).elim
    | @cons _ w _ hvw _ =>
      exact hvw.2.elim (fun h ↦ (hsink _ hvr w h).elim)
        fun h ↦ (by_contra fun hwu ↦ hsink w hwu _ h : w = u) ▸ h
  · have hout : D.IsOutForest := ⟨fun v hvv ↦ by
      obtain ⟨w, hvw, _⟩ := TransGen.head'_iff.mp hvv
      obtain ⟨x, _, hxv⟩ := TransGen.tail'_iff.mp hvv
      exact ((hadj x v).mp hxv).2 ((hadj v w).mp hvw).1,
      fun u₁ u₂ v h₁ h₂ ↦ ((hadj u₁ v).mp h₁).1.trans ((hadj u₂ v).mp h₂).1.symm⟩
    have hr : ∀ x : V, D.toSimpleGraphInclusive.Reachable r x := fun x ↦ by
      by_cases hxr : x = r
      exacts [hxr ▸ .refl _,
        SimpleGraph.Adj.reachable ⟨Ne.symm hxr, .inl ((hadj r x).mpr ⟨rfl, hxr⟩)⟩]
    exact ⟨⟨⟨fun u v h₁ h₂ ↦ ((hadj u v).mp h₁).2 ((hadj v u).mp h₂).1,
      ⟨{ preconnected := fun u v ↦ (hr u).symm.trans (hr v), nonempty := ⟨r⟩ },
        hout.isAcyclic_toSimpleGraphInclusive⟩⟩,
      fun _ _ h₁ _ h₂ ↦ hout.eq_of_adj_right h₁ h₂⟩,
      fun u hu ↦ ((hadj u r).mp hu).2 rfl, fun v hvr w hvw ↦ hvr ((hadj v w).mp hvw).1⟩

/-- A digraph `D` is a star arborescence if it is a rooted star at some vertex `r`. -/
@[expose] def IsStarArborescence (D : Digraph V) : Prop :=
  ∃ r : V, D.IsRootedStar r

/-- Definitional unfolding of `IsStarArborescence`. -/
lemma isStarArborescence_def (D : Digraph V) : D.IsStarArborescence = ∃ r, D.IsRootedStar r :=
  rfl

/-- Equivalence characterization of `IsStarArborescence`. -/
@[grind =] theorem isStarArborescence_iff : D.IsStarArborescence ↔ ∃ r, D.IsRootedStar r :=
  .rfl

/-- The canonical out-star `outStar n` is a rooted star at `0`. -/
@[simp] theorem isRootedStar_outStar (n : ℕ) : (outStar n).IsRootedStar 0 :=
  isRootedStar_iff_adj.mpr (outStar_adj n)

/-- The canonical out-star `outStar n` is a star arborescence. -/
theorem isStarArborescence_outStar (n : ℕ) : (outStar n).IsStarArborescence :=
  ⟨0, isRootedStar_outStar n⟩

/-- A digraph `D` is a path arborescence if it is a rooted tree with unique out-neighbors. -/
@[expose] def IsPathArborescence (D : Digraph V) : Prop :=
  D.IsRootedTree ∧ ∀ u v₁ v₂ : V, D.Adj u v₁ → D.Adj u v₂ → v₁ = v₂

/-- Definitional unfolding of `IsPathArborescence`. -/
lemma isPathArborescence_def (D : Digraph V) : D.IsPathArborescence =
    (D.IsRootedTree ∧ ∀ u v₁ v₂ : V, D.Adj u v₁ → D.Adj u v₂ → v₁ = v₂) :=
  rfl

/-- Equivalence characterization of `IsPathArborescence`. -/
@[grind =] theorem isPathArborescence_iff : D.IsPathArborescence ↔
    D.IsRootedTree ∧ ∀ u v₁ v₂ : V, D.Adj u v₁ → D.Adj u v₂ → v₁ = v₂ :=
  .rfl

/-- Every path arborescence is a rooted tree. -/
theorem IsPathArborescence.isRootedTree (h : D.IsPathArborescence) : D.IsRootedTree :=
  h.1

/-- The canonical oriented path `orientedPath n` (`n ≥ 1`) is a path arborescence. -/
theorem isPathArborescence_orientedPath {n : ℕ} (hn : 1 ≤ n) :
    (orientedPath n).IsPathArborescence :=
  ⟨isRootedTree_orientedPath hn, fun _ _ _ h₁ h₂ ↦
    Fin.ext (by rw [orientedPath_adj] at h₁ h₂; omega)⟩

private def Iso.toSimpleGraphInclusive_iso {W : Type*} {E : Digraph W} (φ : D.Iso E) :
    D.toSimpleGraphInclusive ≃g E.toSimpleGraphInclusive :=
  ⟨φ.toEquiv, by simp [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, φ.map_rel_iff]⟩

private lemma Iso.isRootedTree_mp {W : Type*} {E : Digraph W} (φ : D.Iso E)
    (hD : D.IsRootedTree) : E.IsRootedTree :=
  ⟨⟨fun _ _ hxy hyx ↦ hD.1.1 (φ.symm.map_rel_iff.mpr hxy) (φ.symm.map_rel_iff.mpr hyx),
    (Iso.toSimpleGraphInclusive_iso φ).symm.isTree_iff.mpr hD.1.2⟩, fun y _ hx₁ _ hx₂ ↦
    φ.symm.injective (hD.2 (φ.symm y) (φ.symm.map_rel_iff.mpr hx₁) (φ.symm.map_rel_iff.mpr hx₂))⟩

private lemma Iso.isRootedTree_iff {W : Type*} {E : Digraph W} (φ : D.Iso E) :
    D.IsRootedTree ↔ E.IsRootedTree :=
  ⟨Iso.isRootedTree_mp φ, Iso.isRootedTree_mp φ.symm⟩

/-- Digraph isomorphisms preserve the path-arborescence property. -/
theorem Iso.isPathArborescence_iff {W : Type*} {E : Digraph W} (φ : D.Iso E) :
    D.IsPathArborescence ↔ E.IsPathArborescence :=
  and_congr (Iso.isRootedTree_iff φ)
    ⟨fun h u _ _ h₁ h₂ ↦ φ.symm.injective
      (h (φ.symm u) _ _ (φ.symm.map_rel_iff.mpr h₁) (φ.symm.map_rel_iff.mpr h₂)),
    fun h u _ _ h₁ h₂ ↦ φ.injective (h (φ u) _ _ (φ.map_rel_iff.mpr h₁) (φ.map_rel_iff.mpr h₂))⟩

/-- A finite nonempty digraph `D` is a path arborescence iff it is isomorphic to the canonical
oriented path on `Fintype.card V` vertices. -/
theorem isPathArborescence_iff_nonempty_iso_orientedPath [Fintype V] [Nonempty V] :
    D.IsPathArborescence ↔ Nonempty ((orientedPath (Fintype.card V)).Iso D) := by
  set n := Fintype.card V
  have hn : 1 ≤ n := Fintype.card_pos
  refine ⟨fun h ↦ ?_, fun ⟨φ⟩ ↦ φ.isPathArborescence_iff.mp (isPathArborescence_orientedPath hn)⟩
  -- Step 1: transport `D` along a topological ordering `σ : V ≃ Fin n`.
  obtain ⟨σ, hσ⟩ := isAcyclic_iff_exists_equiv_fin.mp h.isRootedTree.isAcyclic
  let E : Digraph (Fin n) := D.mapEquiv σ
  let φ : D.Iso E := D.isoMapEquiv σ
  have hE : E.IsPathArborescence := φ.isPathArborescence_iff.mp h
  have hlt : ∀ ⦃i j : Fin n⦄, E.Adj i j → i.val < j.val := fun i j hij ↦ by
    have h' := hσ ((D.mapEquiv_adj σ i j).mp hij)
    rw [σ.apply_symm_apply, σ.apply_symm_apply] at h'
    exact Fin.lt_def.mp h'
  -- Step 2: show `0` is the unique root and every step `(m - 1) → m` is present in `E`.
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨r₀, ⟨_, hreach⟩, _⟩ := hE.isRootedTree.existsUnique_root
  have hr₀ : r₀ = ⟨0, hn⟩ :=
    IsSource.eq_of_reflTransGen (fun _ hi ↦ Nat.not_lt_zero _ (hlt hi)) (hreach ⟨0, hn⟩)
  have hstep : ∀ m : ℕ, ∀ hm : m < n, 1 ≤ m → E.Adj ⟨m - 1, by omega⟩ ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm hm1
      have hns : ¬ E.IsSource ⟨m, hm⟩ := fun hs ↦
        Nat.ne_of_gt hm1 (congrArg Fin.val (hs.eq_of_reflTransGen (hr₀ ▸ hreach ⟨m, hm⟩)).symm)
      rw [isSource_iff] at hns
      push Not at hns
      obtain ⟨i, hij⟩ := hns
      have him : i.val < m := hlt hij
      by_cases hlt2 : i.val < m - 1
      · have := Fin.mk.inj (hE.2 i ⟨m, hm⟩ ⟨i.val + 1, by omega⟩ hij
          (ih (i.val + 1) (by omega) (by omega) (by omega)))
        omega
      · exact (Fin.ext (by simp; omega) : i = ⟨m - 1, by omega⟩) ▸ hij
  -- Step 3: unique in-neighbors identify `E` with `orientedPath n`.
  have hE_eq : E = orientedPath n := by
    ext i j
    rw [orientedPath_adj]
    refine ⟨fun hij ↦ ?_, fun hij ↦
      (Fin.ext (by simp; omega) : i = ⟨j.val - 1, by omega⟩) ▸ hstep j.val j.isLt (by omega)⟩
    have := hlt hij
    have hq := congrArg Fin.val
      (hE.1.isRootedForest.eq_of_adj_right hij (hstep j.val j.isLt (by omega)))
    simp only at hq
    omega
  exact ⟨hE_eq ▸ φ.symm⟩

/-- A finite nonempty digraph `D` is a path arborescence iff it is a rooted tree with exactly one
leaf (sink). -/
theorem isPathArborescence_iff_leafCount [Finite V] [Nonempty V] :
    D.IsPathArborescence ↔ D.IsRootedTree ∧ D.leafCount = 1 := by
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨fun h ↦ ⟨h.isRootedTree, ?_⟩, fun ⟨htree, hleaf⟩ ↦ ⟨htree, fun u _ _ h₁ h₂ ↦ ?_⟩⟩
  · obtain ⟨φ⟩ := isPathArborescence_iff_nonempty_iso_orientedPath.mp h
    have : 1 ≤ Fintype.card V := Fintype.card_pos
    have hset : (orientedPath (Fintype.card V)).leafSet = {⟨Fintype.card V - 1, by omega⟩} := by
      ext i
      simp [mem_leafSet_iff, isSink_orientedPath_iff, Fin.ext_iff]
      omega
    rw [φ.leafCount_eq, leafCount_def, hset, Set.ncard_singleton]
  · have hout : D.IsOutForest := ⟨htree.isAcyclic, fun _ _ _ a b ↦ htree.2 _ a b⟩
    exact (Set.ncard_le_one_iff (Set.toFinite _)).mp
      (hleaf ▸ hout.ncard_le_leafCount_of_isAntichain (hout.isAntichain_outNeighborSet u)) h₁ h₂

end StarsAndPaths

/-! ### 4. Yokoi's Rainbow Arborescence Conjectures and Base Cases -/

section Conjectures

private def mapColoredArc {ι κ V W : Type*} (f : ι ↪ κ) (g : V ↪ W) :
    ColoredArc ι V ↪ ColoredArc κ W :=
  ⟨fun e ↦ ⟨f e.color, g e.tail, g e.head⟩, fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by
    simp only [ColoredArc.mk.injEq] at h
    exact ColoredArc.ext (f.injective h.1) (g.injective h.2.1) (g.injective h.2.2)⟩

private lemma transport_arborescence_back {ι κ V W : Type*} (eι : ι ≃ κ) (eV : V ≃ W)
    {A : ι → Digraph V} {S' : Finset W} {B' : Finset (ColoredArc κ W)}
    (hsub' : IsColoredSubgraph (fun j ↦ (A (eι.symm j)).mapEquiv eV) B')
    (hrain' : IsRainbow B') (harb' : IsArborescenceOn S' B') :
    let B := B'.map (mapColoredArc eι.symm.toEmbedding eV.symm.toEmbedding)
    IsColoredSubgraph A B ∧ IsRainbow B ∧ IsArborescenceOn (S'.map eV.symm.toEmbedding) B := by
  intro B
  obtain ⟨r', hr'⟩ := harb'
  obtain ⟨rank, _, hlt⟩ := hr'.exists_pos_rank
  refine ⟨fun e he ↦ ?_, fun e₁ h₁ e₂ h₂ hc ↦ ?_, eV.symm r', isRootedArborescenceOn_of_rank
    (mem_map_of_mem _ hr'.mem_root) (fun e' he' ↦ ?_) (fun e' he' ↦ ?_) (fun v hv hvr ↦ ?_)
    ⟨fun v ↦ rank (eV v), fun e' he' ↦ ?_⟩⟩
  · rcases mem_map.mp he with ⟨e', he'B, rfl⟩
    simpa [mapColoredArc, mapEquiv_adj] using hsub' e' he'B
  · rcases mem_map.mp h₁ with ⟨x₁, hx₁, rfl⟩
    rcases mem_map.mp h₂ with ⟨x₂, hx₂, rfl⟩
    exact congrArg _ (hrain' x₁ hx₁ x₂ hx₂ (eι.symm.injective hc))
  · rcases mem_map.mp he' with ⟨e, heB, rfl⟩
    exact ⟨mem_map_of_mem _ (hr'.tail_mem heB), mem_map_of_mem _ (hr'.head_mem heB)⟩
  · rcases mem_map.mp he' with ⟨e, heB, rfl⟩
    exact eV.symm.injective.ne (hr'.head_ne_root heB)
  · rcases mem_map.mp hv with ⟨w, hwS, rfl⟩
    obtain ⟨e, ⟨heB, hh⟩, huniq⟩ :=
      hr'.existsUnique_incoming w hwS fun q ↦ hvr (congrArg eV.symm q)
    refine ⟨mapColoredArc eι.symm.toEmbedding eV.symm.toEmbedding e,
      ⟨mem_map_of_mem _ heB, congrArg eV.symm hh⟩, fun e' ⟨he'B, hh'⟩ ↦ ?_⟩
    rcases mem_map.mp he'B with ⟨e₀, he₀B, rfl⟩
    exact congrArg _ (huniq e₀ ⟨he₀B, eV.symm.injective hh'⟩)
  · rcases mem_map.mp he' with ⟨e, heB, rfl⟩
    simpa [mapColoredArc] using hlt e heB

private lemma transport_spanning {ι κ V W : Type*} [Fintype V] [Fintype W] (eι : ι ≃ κ)
    (eV : V ≃ W) {A : ι → Digraph V} (hA : ∀ i, (A i).IsRootedTree)
    (h : (∀ j, ((A (eι.symm j)).mapEquiv eV).IsRootedTree) →
      ∃ B', IsColoredSubgraph (fun j ↦ (A (eι.symm j)).mapEquiv eV) B' ∧
        IsRainbow B' ∧ IsSpanningArborescence B') :
    ∃ B, IsColoredSubgraph A B ∧ IsRainbow B ∧ IsSpanningArborescence B := by
  obtain ⟨B', hsub', hrain', harb'⟩ :=
    h fun j ↦ Iso.isRootedTree_mp ((A (eι.symm j)).isoMapEquiv eV) (hA _)
  obtain ⟨hsub, hrain, harb⟩ := transport_arborescence_back eι eV hsub' hrain' harb'
  have huniv : (univ : Finset W).map eV.symm.toEmbedding = univ := by
    ext
    simp
  exact ⟨_, hsub, hrain, by simpa [IsSpanningArborescence, huniv] using harb⟩

private lemma transport_partial {ι κ V W : Type*} (eι : ι ≃ κ) (eV : V ≃ W) {k : ℕ}
    {A : ι → Digraph V} (hA : ∀ i, (A i).IsRootedTree)
    (h : (∀ j, ((A (eι.symm j)).mapEquiv eV).IsRootedTree) →
      ∃ W' B', IsColoredSubgraph (fun j ↦ (A (eι.symm j)).mapEquiv eV) B' ∧
        IsRainbow B' ∧ IsArborescenceOn W' B' ∧ B'.card = k) :
    ∃ S B, IsColoredSubgraph A B ∧ IsRainbow B ∧ IsArborescenceOn S B ∧ B.card = k := by
  obtain ⟨W', B', hsub', hrain', harb', hcard'⟩ :=
    h fun j ↦ Iso.isRootedTree_mp ((A (eι.symm j)).isoMapEquiv eV) (hA _)
  obtain ⟨hsub, hrain, harb⟩ := transport_arborescence_back eι eV hsub' hrain' harb'
  exact ⟨_, _, hsub, hrain, harb, by simpa using hcard'⟩

/-- **Yokoi's Rainbow Arborescence Conjecture** (2019). -/
@[expose] def RainbowArborescenceConjecture : Prop :=
  ∀ n, 2 ≤ n → ∀ A : Fin (n - 1) → Digraph (Fin n), (∀ i, (A i).IsRootedTree) →
    ∃ B, IsColoredSubgraph A B ∧ IsRainbow B ∧ IsSpanningArborescence B

/-- Definitional unfolding of `RainbowArborescenceConjecture`. -/
lemma rainbowArborescenceConjecture_def : RainbowArborescenceConjecture =
    (∀ n, 2 ≤ n → ∀ A : Fin (n - 1) → Digraph (Fin n), (∀ i, (A i).IsRootedTree) →
      ∃ B, IsColoredSubgraph A B ∧ IsRainbow B ∧ IsSpanningArborescence B) :=
  rfl

/-- Equivalence unfolding of `RainbowArborescenceConjecture`. -/
theorem rainbowArborescenceConjecture_iff : RainbowArborescenceConjecture ↔
    ∀ n, 2 ≤ n → ∀ A : Fin (n - 1) → Digraph (Fin n), (∀ i, (A i).IsRootedTree) →
      ∃ B, IsColoredSubgraph A B ∧ IsRainbow B ∧ IsSpanningArborescence B :=
  .rfl

/-- `RainbowArborescenceConjecture` is equivalent to its formulation over arbitrary universe-level
finite color and vertex types. -/
theorem rainbowArborescenceConjecture_iff_forall_fintype.{u, v} :
    RainbowArborescenceConjecture ↔ ∀ (ι : Type u) (V : Type v) [Fintype ι] [Fintype V],
      2 ≤ Fintype.card V → Fintype.card ι = Fintype.card V - 1 →
      ∀ A : ι → Digraph V, (∀ i, (A i).IsRootedTree) →
        ∃ B, IsColoredSubgraph A B ∧ IsRainbow B ∧ IsSpanningArborescence B :=
  ⟨fun hconj _ V _ _ hn hι _ hA ↦ transport_spanning (Fintype.equivFinOfCardEq hι)
    (Fintype.equivFin V) hA (hconj (Fintype.card V) hn _),
    fun h _ hn _ hA ↦ transport_spanning Equiv.ulift.symm Equiv.ulift.symm hA
      (h (ULift.{u} _) (ULift.{v} _) (by simp [hn]) (by simp) _)⟩

/-- **Generalized Rainbow Arborescence Conjecture** (`k ≥ n - 1` colors). -/
@[expose] def GeneralizedRainbowArborescenceConjecture : Prop :=
  ∀ n k, 2 ≤ n → n - 1 ≤ k → ∀ A : Fin k → Digraph (Fin n), (∀ i, (A i).IsRootedTree) →
    ∃ B, IsColoredSubgraph A B ∧ IsRainbow B ∧ IsSpanningArborescence B

/-- Definitional unfolding of `GeneralizedRainbowArborescenceConjecture`. -/
lemma generalizedRainbowArborescenceConjecture_def : GeneralizedRainbowArborescenceConjecture =
    (∀ n k, 2 ≤ n → n - 1 ≤ k → ∀ A : Fin k → Digraph (Fin n), (∀ i, (A i).IsRootedTree) →
      ∃ B, IsColoredSubgraph A B ∧ IsRainbow B ∧ IsSpanningArborescence B) :=
  rfl

/-- Equivalence unfolding of `GeneralizedRainbowArborescenceConjecture`. -/
@[simp] theorem generalizedRainbowArborescenceConjecture_iff :
    GeneralizedRainbowArborescenceConjecture ↔ ∀ n k, 2 ≤ n → n - 1 ≤ k →
      ∀ A : Fin k → Digraph (Fin n), (∀ i, (A i).IsRootedTree) →
        ∃ B, IsColoredSubgraph A B ∧ IsRainbow B ∧ IsSpanningArborescence B :=
  .rfl

/-- `GeneralizedRainbowArborescenceConjecture` is equivalent to its formulation over arbitrary
universe-level finite color and vertex types. -/
theorem generalizedRainbowArborescenceConjecture_iff_forall_fintype.{u, v} :
    GeneralizedRainbowArborescenceConjecture ↔
      ∀ (ι : Type u) (V : Type v) [Fintype ι] [Fintype V],
        2 ≤ Fintype.card V → Fintype.card V - 1 ≤ Fintype.card ι →
        ∀ A : ι → Digraph V, (∀ i, (A i).IsRootedTree) →
          ∃ B, IsColoredSubgraph A B ∧ IsRainbow B ∧ IsSpanningArborescence B :=
  ⟨fun hconj ι V _ _ hn hι _ hA ↦ transport_spanning (Fintype.equivFin ι) (Fintype.equivFin V) hA
    (hconj (Fintype.card V) (Fintype.card ι) hn hι _),
    fun h _ _ hn hnk _ hA ↦ transport_spanning Equiv.ulift.symm Equiv.ulift.symm hA
      (h (ULift.{u} _) (ULift.{v} _) (by simp [hn]) (by simp [hnk]) _)⟩

/-- **Partial Rainbow Arborescence Conjecture** (`k ≤ n - 1` arcs). -/
@[expose] def PartialRainbowArborescenceConjecture : Prop :=
  ∀ n k, 2 ≤ n → k ≤ n - 1 → ∀ A : Fin (n - 1) → Digraph (Fin n), (∀ i, (A i).IsRootedTree) →
    ∃ W B, IsColoredSubgraph A B ∧ IsRainbow B ∧ IsArborescenceOn W B ∧ B.card = k

/-- Definitional unfolding of `PartialRainbowArborescenceConjecture`. -/
lemma partialRainbowArborescenceConjecture_def : PartialRainbowArborescenceConjecture =
    (∀ n k, 2 ≤ n → k ≤ n - 1 → ∀ A : Fin (n - 1) → Digraph (Fin n), (∀ i, (A i).IsRootedTree) →
      ∃ W B, IsColoredSubgraph A B ∧ IsRainbow B ∧ IsArborescenceOn W B ∧ B.card = k) :=
  rfl

/-- Equivalence unfolding of `PartialRainbowArborescenceConjecture`. -/
@[simp] theorem partialRainbowArborescenceConjecture_iff : PartialRainbowArborescenceConjecture ↔
    ∀ n k, 2 ≤ n → k ≤ n - 1 → ∀ A : Fin (n - 1) → Digraph (Fin n), (∀ i, (A i).IsRootedTree) →
      ∃ W B, IsColoredSubgraph A B ∧ IsRainbow B ∧ IsArborescenceOn W B ∧ B.card = k :=
  .rfl

/-- `PartialRainbowArborescenceConjecture` is equivalent to its formulation over arbitrary
universe-level finite color and vertex types. -/
theorem partialRainbowArborescenceConjecture_iff_forall_fintype.{u, v} :
    PartialRainbowArborescenceConjecture ↔
      ∀ (ι : Type u) (V : Type v) [Fintype ι] [Fintype V] (k : ℕ),
        2 ≤ Fintype.card V → k ≤ Fintype.card V - 1 → Fintype.card ι = Fintype.card V - 1 →
        ∀ A : ι → Digraph V, (∀ i, (A i).IsRootedTree) →
          ∃ W B, IsColoredSubgraph A B ∧ IsRainbow B ∧ IsArborescenceOn W B ∧ B.card = k :=
  ⟨fun hconj _ V _ _ k hn hk hι _ hA ↦ transport_partial (Fintype.equivFinOfCardEq hι)
    (Fintype.equivFin V) hA (hconj (Fintype.card V) k hn hk _),
    fun h _ k hn hk _ hA ↦ transport_partial Equiv.ulift.symm Equiv.ulift.symm hA
      (h (ULift.{u} _) (ULift.{v} _) k (by simp [hn]) (by simp [hk]) (by simp) _)⟩

/-- Common-root greedy theorem: any family of at least `|V| - 1` rooted trees sharing a common
root `r` admits a rainbow spanning arborescence rooted at `r`. -/
theorem exists_rainbow_rootedSpanningArborescence_of_common_root {ι V : Type*}
    [Fintype ι] [Fintype V] {r : V} {A : ι → Digraph V}
    (hcard : Fintype.card V - 1 ≤ Fintype.card ι)
    (hA : ∀ i, (A i).IsRootedTree ∧ (A i).IsSource r) :
    ∃ B, IsColoredSubgraph A B ∧ IsRainbow B ∧ IsRootedSpanningArborescence r B := by
  classical
  -- Step 1: grow a rainbow `r`-arborescence one unused color and one boundary vertex at a time.
  have hstep : ∀ m ≤ Fintype.card V - 1, ∃ W B,
      IsColoredSubgraph A B ∧ IsRainbow B ∧ IsRootedArborescenceOn W r B ∧ B.card = m := by
    intro m
    induction m with
    | zero =>
      exact fun _ ↦ ⟨{r}, ∅, isColoredSubgraph_empty A, isRainbow_empty,
        isRootedArborescenceOn_singleton r, rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨W, B, hsub, hrain, harb, hBcard⟩ := ih (by omega)
      obtain ⟨c, -, hc_not⟩ := exists_mem_notMem_of_card_lt_card
        (s := B.image ColoredArc.color) (t := univ)
        (by have := card_image_le (f := ColoredArc.color) (s := B); rw [card_univ]; omega)
      obtain ⟨v₀, -, hv₀_not⟩ := exists_mem_notMem_of_card_lt_card (s := W) (t := univ)
        (by have := harb.card_add_one_eq; rw [card_univ]; omega)
      obtain ⟨u, huW, v, hvW, huv⟩ :=
        (hA c).1.exists_boundary_arc (S := (W : Set V)) (hA c).2 harb.mem_root hv₀_not
      have hc_fresh : ∀ e ∈ B, e.color ≠ c := fun e he q ↦ hc_not (mem_image.mpr ⟨e, he, q⟩)
      have he_not : (⟨c, u, v⟩ : ColoredArc ι V) ∉ B := fun he ↦ hc_fresh _ he rfl
      exact ⟨insert v W, insert ⟨c, u, v⟩ B, hsub.insert huv,
        isRainbow_insert_iff.mpr ⟨fun e' he' hcol ↦ (hc_fresh e' he' hcol).elim, hrain⟩,
        harb.insert_leaf c huW hvW, card_insert_of_notMem he_not ▸ congrArg (· + 1) hBcard⟩
  -- Step 2: at `m = |V| - 1`, cardinality forces `W = univ`.
  obtain ⟨W, B, hsub, hrain, harb, hBcard⟩ := hstep (Fintype.card V - 1) le_rfl
  have : 1 ≤ Fintype.card V := @Fintype.card_pos V _ ⟨r⟩
  have hW : W = univ := eq_univ_of_card W (by have := harb.card_add_one_eq; omega)
  exact ⟨B, hsub, hrain, isRootedSpanningArborescence_iff.mpr (hW ▸ harb)⟩

/-- Root forcedness: if `r` is a common source of every digraph `A i`, no colored subgraph of `A`
forms a spanning arborescence rooted at any `r' ≠ r`. -/
theorem not_exists_rootedSpanningArborescence_of_ne_common_root {ι V : Type*} [Fintype V]
    {r r' : V} {A : ι → Digraph V} (hsrc : ∀ i, (A i).IsSource r) (hne : r' ≠ r) :
    ¬ ∃ B, IsColoredSubgraph A B ∧ IsRootedSpanningArborescence r' B := by
  rintro ⟨B, hsub, harb⟩
  obtain ⟨e, ⟨heB, hhead⟩, -⟩ := harb.existsUnique_incoming r (mem_univ r) hne.symm
  exact hsrc e.color e.tail (hhead ▸ hsub e heB)

/-- Color-count sharpness: fewer than `|V| - 1` colors cannot support a rainbow spanning
arborescence on `V`. -/
theorem not_exists_rainbow_spanningArborescence_of_card_lt {ι V : Type*} [Fintype ι] [Fintype V]
    (hcard : Fintype.card ι < Fintype.card V - 1) :
    ¬ ∃ B : Finset (ColoredArc ι V), IsRainbow B ∧ IsSpanningArborescence B := by
  rintro ⟨B, hrain, _, harb⟩
  have := hrain.card_le_fintype_card
  have heq := harb.card_eq
  rw [card_univ] at heq
  omega

end Conjectures
end Digraph
