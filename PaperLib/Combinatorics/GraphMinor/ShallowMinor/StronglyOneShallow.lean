/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphMinor.ShallowMinor.Defs
public import PaperLib.Combinatorics.SignedGraph.Minors

/-!
# Strongly One-Shallow Graph Minors and Center-Switching Lift to Odd Minors

This module develops rooted star subgraphs and strongly `1`-shallow graph minors on top of
`PaperLib.Combinatorics.GraphMinor.ShallowMinor.Defs` and
`PaperLib.Combinatorics.SignedGraph.Minors`, together with their canonical center-switching lift to
all-negative signed minors and odd clique minors:

1. **Shallow minor characterizations
   (`PaperLib.SimpleGraph.isShallowMinorModel_iff_exists_center`,
   `PaperLib.SimpleGraph.isShallowMinorModel_iff_exists_connected_subgraph`)**:
   equivalence of `PaperLib.SimpleGraph.IsShallowMinorModel H G r B` with central-vertex distance
   bounds and with connected spanning subgraphs `T ≤ G.induce (B x)` of radius at most `r`.
2. **Rooted stars and strongly `1`-shallow minors (`PaperLib.SimpleGraph.RootedStar`,
   `PaperLib.SimpleGraph.StronglyOneShallowBag`,
   `PaperLib.SimpleGraph.IsStronglyOneShallowMinorModel`,
   `PaperLib.SimpleGraph.IsStronglyOneShallowMinor`,
   `PaperLib.SimpleGraph.HasStronglyOneShallowCliqueMinor`)**:
   single-vertex bags and rooted star bags `(c, L)` with leaf-only inter-bag attachment sets,
   isomorphism invariance, downward clique-minor monotonicity, and finite-index builders.
3. **Center-switching lift to odd minors
   (`PaperLib.SimpleGraph.IsStronglyOneShallowMinor.isMinor_toAllNeg`,
   `PaperLib.SimpleGraph.IsStronglyOneShallowMinor.isOddMinor`,
   `PaperLib.SimpleGraph.HasStronglyOneShallowCliqueMinor.hasOddCliqueMinor`,
   `PaperLib.SimpleGraph.HasStronglyOneShallowCliqueMinor.le_oddHadwigerNumber`)**:
   switching `G.toAllNeg` on the union of designated star centers turns every strongly `1`-shallow
   minor model of `H` in `G` into a direct signed minor model of `H.toAllNeg` in
   `G.toAllNeg.switchSet U`, yielding `t ≤ G.oddHadwigerNumber` for strongly `1`-shallow
   `K_t`-minors on finite graphs.
4. **Singleton clique models and separation on `C_4`**: injective adjacency-preserving maps induce
   `0`-shallow and strongly `1`-shallow minor models via singleton bags (yielding
   `G.cliqueNum ≤ G.oddHadwigerNumber` on finite graphs), whereas `cycleGraph 4` contains `K_3` as
   a `1`-shallow minor yet admits no strongly `1`-shallow `K_3`-minor.

## Main definitions

* `PaperLib.SimpleGraph.RootedStar`, `PaperLib.SimpleGraph.RootedStar.bagSet`,
  `PaperLib.SimpleGraph.RootedStar.map`.
* `PaperLib.SimpleGraph.StronglyOneShallowBag`,
  `PaperLib.SimpleGraph.StronglyOneShallowBag.ofFinsetStar`,
  `PaperLib.SimpleGraph.StronglyOneShallowBag.bagSet`,
  `PaperLib.SimpleGraph.StronglyOneShallowBag.attachSet`,
  `PaperLib.SimpleGraph.StronglyOneShallowBag.centerSet`,
  `PaperLib.SimpleGraph.StronglyOneShallowBag.map`.
* `PaperLib.SimpleGraph.IsStronglyOneShallowMinorModel`,
  `PaperLib.SimpleGraph.IsStronglyOneShallowMinor`,
  `PaperLib.SimpleGraph.HasStronglyOneShallowCliqueMinor`.

## Main results

* `PaperLib.SimpleGraph.isShallowMinorModel_iff_exists_center`,
  `PaperLib.SimpleGraph.isShallowMinorModel_iff_exists_connected_subgraph`.
* `PaperLib.SimpleGraph.hasStronglyOneShallowCliqueMinor_of_fintype`,
  `PaperLib.SimpleGraph.hasStronglyOneShallowCliqueMinor_of_fintype_le`.
* `PaperLib.SimpleGraph.IsStronglyOneShallowMinorModel.isShallowMinorModel_one`,
  `PaperLib.SimpleGraph.IsStronglyOneShallowMinorModel.isMinorModel`,
  `PaperLib.SimpleGraph.IsStronglyOneShallowMinor.isShallowMinor_one`,
  `PaperLib.SimpleGraph.IsStronglyOneShallowMinor.isMinor`,
  `PaperLib.SimpleGraph.IsStronglyOneShallowMinorModel.isDirectMinorModel_toAllNeg_switchSet`,
  `PaperLib.SimpleGraph.IsStronglyOneShallowMinor.isMinor_toAllNeg`,
  `PaperLib.SimpleGraph.IsStronglyOneShallowMinor.isOddMinor`,
  `PaperLib.SimpleGraph.HasStronglyOneShallowCliqueMinor.hasOddCliqueMinor`,
  `PaperLib.SimpleGraph.HasStronglyOneShallowCliqueMinor.le_oddHadwigerNumber`.
* `PaperLib.SimpleGraph.IsStronglyOneShallowMinorModel.of_injective`,
  `PaperLib.SimpleGraph.IsStronglyOneShallowMinor.of_injective`,
  `PaperLib.SimpleGraph.IsShallowMinorModel.zero_of_injective`,
  `PaperLib.SimpleGraph.IsClique.hasStronglyOneShallowCliqueMinor`,
  `PaperLib.SimpleGraph.IsNClique.hasStronglyOneShallowCliqueMinor`,
  `PaperLib.SimpleGraph.hasStronglyOneShallowCliqueMinor_cliqueNum`,
  `PaperLib.SimpleGraph.cliqueNum_le_oddHadwigerNumber`,
  `PaperLib.SimpleGraph.isShallowMinor_one_completeGraph_three_cycleGraph_four`,
  `PaperLib.SimpleGraph.not_hasStronglyOneShallowCliqueMinor_three_cycleGraph_four`.

## References

* Jim Geelen, Bert Gerards, Bruce Reed, Paul Seymour, and Adrian Vetta, *On the odd-minor variant
  of Hadwiger's conjecture*, Journal of Combinatorial Theory, Series B 99 (2009), no. 1, 20–29,
  DOI: 10.1016/j.jctb.2008.03.006 (published online 2008).
* Jaroslav Nešetřil and Patrice Ossona de Mendez, *Grad and classes with bounded expansion II.
  Algorithmic aspects*, European Journal of Combinatorics 29 (2008), no. 3, 777–791,
  DOI: 10.1016/j.ejc.2006.07.014 (published online 2007).
* Jaroslav Nešetřil and Patrice Ossona de Mendez, *Sparsity: Graphs, Structures, and Algorithms*,
  Springer, 2012, DOI: 10.1007/978-3-642-27875-4.
* Zdeněk Dvořák and Sergey Norin, *Strongly Sublinear Separators and Polynomial Expansion*,
  SIAM Journal on Discrete Mathematics 30 (2016), no. 2, 1095–1101, DOI: 10.1137/15M1017569.
* Béla Bollobás, *Modern Graph Theory*, Springer, 1998, DOI: 10.1007/978-1-4612-0619-4.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Shallow Minor Characterizations via Centers and Spanning Subgraphs -/

section ShallowCharacterizations

variable {W V : Type*}

private lemma radius_anti_aux {α : Type*} {G₁ G₂ : SimpleGraph α} (h : G₁ ≤ G₂) :
    G₂.radius ≤ G₁.radius :=
  iInf_mono fun _ ↦ iSup_mono fun _ ↦ edist_anti h

/-- Central-vertex characterization of `r`-shallow minor models: `IsShallowMinorModel H G r B`
holds if and only if `B` is an ordinary minor model of `H` in `G` and every bag `B x` contains a
central vertex `c ∈ B x` within extended distance at most `r` of every vertex in `B x`. -/
theorem isShallowMinorModel_iff_exists_center (H : SimpleGraph W) (G : SimpleGraph V) (r : ℕ∞)
    (B : W → Set V) :
    IsShallowMinorModel H G r B ↔
      H.IsMinorModel G B ∧
        ∀ x : W, ∃ c, ∃ hc : c ∈ B x, ∀ v, ∀ hv : v ∈ B x,
          (G.induce (B x)).edist ⟨c, hc⟩ ⟨v, hv⟩ ≤ r := by
  rw [isShallowMinorModel_iff]
  exact and_congr_right fun hB ↦ forall_congr' fun x ↦ radius_induce_le_iff (hB.nonempty x)

/-- Spanning-subgraph characterization of `r`-shallow minor models: `IsShallowMinorModel H G r B`
holds if and only if the bags `B x` are nonempty and pairwise disjoint, every edge of `H` is
witnessed between the corresponding bags in `G`, and each `G.induce (B x)` contains a connected
spanning subgraph `T ≤ G.induce (B x)` of radius at most `r`. -/
theorem isShallowMinorModel_iff_exists_connected_subgraph (H : SimpleGraph W) (G : SimpleGraph V)
    (r : ℕ∞) (B : W → Set V) :
    IsShallowMinorModel H G r B ↔
      (∀ x, (B x).Nonempty) ∧
        (∀ x, ∃ T : SimpleGraph (B x), T ≤ G.induce (B x) ∧ T.Connected ∧ T.radius ≤ r) ∧
        Pairwise (fun x y ↦ Disjoint (B x) (B y)) ∧
        ∀ ⦃x y : W⦄, H.Adj x y → ∃ u ∈ B x, ∃ v ∈ B y, G.Adj u v := by
  rw [isShallowMinorModel_iff, isMinorModel_iff]
  constructor
  · rintro ⟨⟨hne, hconn, hdisj, hadj⟩, hrad⟩
    exact ⟨hne, fun x ↦ ⟨G.induce (B x), le_rfl, hconn x, hrad x⟩, hdisj, hadj⟩
  · rintro ⟨hne, hT, hdisj, hadj⟩
    refine ⟨⟨hne, fun x ↦ ?_, hdisj, hadj⟩, fun x ↦ ?_⟩
    · obtain ⟨T, hTle, hTconn, _⟩ := hT x; exact hTconn.mono hTle
    · obtain ⟨T, hTle, _, hTrad⟩ := hT x; exact (radius_anti_aux hTle).trans hTrad

end ShallowCharacterizations

/-! ### 2. Rooted Star Subgraphs and Strongly `1`-Shallow Minors -/

section StronglyOneShallow

variable {W W' V V' : Type*}

/-- A *rooted star subgraph* `(c, L)` in a simple graph `G` consists of a designated center vertex
`center : V` and a nonempty leaf set `leaves : Set V` avoiding `center` such that `center` is
adjacent in `G` to every vertex of `leaves`. -/
structure RootedStar (G : SimpleGraph V) where
  /-- Designated center vertex of the star. -/
  center : V
  /-- Nonempty set of leaf vertices of the star. -/
  leaves : Set V
  /-- A rooted star has at least one leaf. -/
  leaves_nonempty : leaves.Nonempty
  /-- The center is not a leaf. -/
  center_notMem : center ∉ leaves
  /-- Every leaf is adjacent to the center in `G`. -/
  adj_leaves : ∀ ⦃u : V⦄, u ∈ leaves → G.Adj center u

/-- Two rooted stars in `G` are equal if they have the same center and the same leaf set. -/
@[ext]
theorem RootedStar.ext {G : SimpleGraph V} {S₁ S₂ : RootedStar G}
    (hc : S₁.center = S₂.center) (hl : S₁.leaves = S₂.leaves) : S₁ = S₂ := by
  cases S₁; cases S₂; cases hc; cases hl; rfl

/-- Underlying vertex subset `{center} ∪ leaves` of a rooted star in `G`. -/
@[expose]
def RootedStar.bagSet {G : SimpleGraph V} (S : RootedStar G) : Set V :=
  insert S.center S.leaves

@[grind =]
theorem RootedStar.bagSet_def {G : SimpleGraph V} (S : RootedStar G) :
    S.bagSet = insert S.center S.leaves := rfl

theorem RootedStar.center_mem_bagSet {G : SimpleGraph V} (S : RootedStar G) :
    S.center ∈ S.bagSet := Set.mem_insert S.center S.leaves

theorem RootedStar.leaves_subset_bagSet {G : SimpleGraph V} (S : RootedStar G) :
    S.leaves ⊆ S.bagSet := Set.subset_insert S.center S.leaves

theorem RootedStar.bagSet_nonempty {G : SimpleGraph V} (S : RootedStar G) :
    S.bagSet.Nonempty := ⟨S.center, S.center_mem_bagSet⟩

/-- Image of a rooted star along a graph isomorphism. -/
@[expose]
def RootedStar.map {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') (S : RootedStar G) :
    RootedStar G' where
  center := e S.center
  leaves := e '' S.leaves
  leaves_nonempty := S.leaves_nonempty.image e
  center_notMem := by
    rintro ⟨u, hu, heq⟩; exact S.center_notMem (e.injective heq ▸ hu)
  adj_leaves := by
    rintro _ ⟨u, hu, rfl⟩; exact e.map_rel_iff.mpr (S.adj_leaves hu)

@[simp]
theorem RootedStar.map_center {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G')
    (S : RootedStar G) : (S.map e).center = e S.center := rfl

@[simp]
theorem RootedStar.map_leaves {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G')
    (S : RootedStar G) : (S.map e).leaves = e '' S.leaves := rfl

@[simp]
theorem RootedStar.map_bagSet {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G')
    (S : RootedStar G) : (S.map e).bagSet = e '' S.bagSet := by
  simp [RootedStar.bagSet, Set.image_insert_eq]

/-- A *strongly `1`-shallow bag* in a simple graph `G` is either a single-vertex bag `{v}` (with
attachment set `{v}` and empty center set) or a rooted star bag `(c, L)` (with bag `{c} ∪ L`,
leaf-only attachment set `L`, and center set `{c}`). -/
inductive StronglyOneShallowBag (G : SimpleGraph V) : Type _
  | singleton (v : V) : StronglyOneShallowBag G
  | star (S : RootedStar G) : StronglyOneShallowBag G

/-- Constructor for a star bag in `G` from a center `c : V` and a nonempty `Finset V` of leaves
avoiding `c`. -/
@[expose]
def StronglyOneShallowBag.ofFinsetStar {G : SimpleGraph V} (c : V) (L : Finset V)
    (hne : L.Nonempty) (hc : c ∉ L) (hadj : ∀ u ∈ L, G.Adj c u) : StronglyOneShallowBag G :=
  .star
    { center := c
      leaves := (L : Set V)
      leaves_nonempty := Finset.coe_nonempty.mpr hne
      center_notMem := Finset.mem_coe.not.mpr hc
      adj_leaves := fun u hu ↦ hadj u (Finset.mem_coe.mp hu) }

/-- Underlying bag vertex set `B ⊆ V` of a strongly `1`-shallow bag. -/
@[expose]
def StronglyOneShallowBag.bagSet {G : SimpleGraph V} : StronglyOneShallowBag G → Set V
  | .singleton v => {v}
  | .star S => insert S.center S.leaves

/-- Attachment vertex set `A ⊆ B` of a strongly `1`-shallow bag (`{v}` for a singleton bag and
`S.leaves` for a star bag). -/
@[expose]
def StronglyOneShallowBag.attachSet {G : SimpleGraph V} : StronglyOneShallowBag G → Set V
  | .singleton v => {v}
  | .star S => S.leaves

/-- Center vertex set `C ⊆ B` of a strongly `1`-shallow bag (`∅` for a singleton bag and
`{S.center}` for a star bag). -/
@[expose]
def StronglyOneShallowBag.centerSet {G : SimpleGraph V} : StronglyOneShallowBag G → Set V
  | .singleton _ => ∅
  | .star S => {S.center}

@[simp, grind =]
theorem StronglyOneShallowBag.bagSet_singleton {G : SimpleGraph V} (v : V) :
    (StronglyOneShallowBag.singleton v : StronglyOneShallowBag G).bagSet = {v} := rfl

@[simp, grind =]
theorem StronglyOneShallowBag.bagSet_star {G : SimpleGraph V} (S : RootedStar G) :
    (StronglyOneShallowBag.star S).bagSet = insert S.center S.leaves := rfl

@[simp, grind =]
theorem StronglyOneShallowBag.bagSet_ofFinsetStar {G : SimpleGraph V} (c : V) (L : Finset V)
    (hne : L.Nonempty) (hc : c ∉ L) (hadj : ∀ u ∈ L, G.Adj c u) :
    (StronglyOneShallowBag.ofFinsetStar c L hne hc hadj).bagSet = insert c (L : Set V) := rfl

@[simp, grind =]
theorem StronglyOneShallowBag.attachSet_singleton {G : SimpleGraph V} (v : V) :
    (StronglyOneShallowBag.singleton v : StronglyOneShallowBag G).attachSet = {v} := rfl

@[simp, grind =]
theorem StronglyOneShallowBag.attachSet_star {G : SimpleGraph V} (S : RootedStar G) :
    (StronglyOneShallowBag.star S).attachSet = S.leaves := rfl

@[simp, grind =]
theorem StronglyOneShallowBag.attachSet_ofFinsetStar {G : SimpleGraph V} (c : V) (L : Finset V)
    (hne : L.Nonempty) (hc : c ∉ L) (hadj : ∀ u ∈ L, G.Adj c u) :
    (StronglyOneShallowBag.ofFinsetStar c L hne hc hadj).attachSet = (L : Set V) := rfl

@[simp, grind =]
theorem StronglyOneShallowBag.centerSet_singleton {G : SimpleGraph V} (v : V) :
    (StronglyOneShallowBag.singleton v : StronglyOneShallowBag G).centerSet = ∅ := rfl

@[simp, grind =]
theorem StronglyOneShallowBag.centerSet_star {G : SimpleGraph V} (S : RootedStar G) :
    (StronglyOneShallowBag.star S).centerSet = {S.center} := rfl

@[simp, grind =]
theorem StronglyOneShallowBag.centerSet_ofFinsetStar {G : SimpleGraph V} (c : V) (L : Finset V)
    (hne : L.Nonempty) (hc : c ∉ L) (hadj : ∀ u ∈ L, G.Adj c u) :
    (StronglyOneShallowBag.ofFinsetStar c L hne hc hadj).centerSet = {c} := rfl

/-- Every attachment vertex belongs to the underlying bag. -/
theorem StronglyOneShallowBag.attachSet_subset_bagSet {G : SimpleGraph V}
    (b : StronglyOneShallowBag G) : b.attachSet ⊆ b.bagSet := by
  cases b with
  | singleton _ => exact Set.Subset.rfl
  | star S => exact S.leaves_subset_bagSet

/-- Every designated center vertex belongs to the underlying bag. -/
theorem StronglyOneShallowBag.centerSet_subset_bagSet {G : SimpleGraph V}
    (b : StronglyOneShallowBag G) : b.centerSet ⊆ b.bagSet := by
  cases b with
  | singleton _ => exact Set.empty_subset _
  | star S => exact Set.singleton_subset_iff.mpr S.center_mem_bagSet

/-- The attachment set and center set of a strongly `1`-shallow bag are disjoint. -/
theorem StronglyOneShallowBag.disjoint_attachSet_centerSet {G : SimpleGraph V}
    (b : StronglyOneShallowBag G) : Disjoint b.attachSet b.centerSet := by
  cases b with
  | singleton _ => exact Set.disjoint_empty _
  | star S => exact Set.disjoint_singleton_right.mpr S.center_notMem

/-- The underlying bag of a strongly `1`-shallow bag is the union of its center and attachment
sets. -/
theorem StronglyOneShallowBag.centerSet_union_attachSet {G : SimpleGraph V}
    (b : StronglyOneShallowBag G) : b.centerSet ∪ b.attachSet = b.bagSet := by
  cases b with
  | singleton _ => simp
  | star S => simp [Set.singleton_union]

/-- Every strongly `1`-shallow bag is nonempty. -/
theorem StronglyOneShallowBag.bagSet_nonempty {G : SimpleGraph V}
    (b : StronglyOneShallowBag G) : b.bagSet.Nonempty := by
  cases b with
  | singleton v => exact Set.singleton_nonempty v
  | star S => exact S.bagSet_nonempty

/-- Every strongly `1`-shallow bag has nonempty attachment set. -/
theorem StronglyOneShallowBag.attachSet_nonempty {G : SimpleGraph V}
    (b : StronglyOneShallowBag G) : b.attachSet.Nonempty := by
  cases b with
  | singleton v => exact Set.singleton_nonempty v
  | star S => exact S.leaves_nonempty

/-- Image of a strongly `1`-shallow bag along a graph isomorphism. -/
@[expose]
def StronglyOneShallowBag.map {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') :
    StronglyOneShallowBag G → StronglyOneShallowBag G'
  | .singleton v => .singleton (e v)
  | .star S => .star (S.map e)

@[simp]
theorem StronglyOneShallowBag.map_bagSet {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G')
    (b : StronglyOneShallowBag G) : (b.map e).bagSet = e '' b.bagSet := by
  cases b with
  | singleton v => simp [StronglyOneShallowBag.map]
  | star S => simp [StronglyOneShallowBag.map, Set.image_insert_eq]

@[simp]
theorem StronglyOneShallowBag.map_attachSet {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G')
    (b : StronglyOneShallowBag G) : (b.map e).attachSet = e '' b.attachSet := by
  cases b <;> simp [StronglyOneShallowBag.map]

@[simp]
theorem StronglyOneShallowBag.map_centerSet {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G')
    (b : StronglyOneShallowBag G) : (b.map e).centerSet = e '' b.centerSet := by
  cases b <;> simp [StronglyOneShallowBag.map]

/-- A family `ℬ : W → StronglyOneShallowBag G` is a *strongly `1`-shallow minor model* of `H` in
`G` if the bag vertex sets `(ℬ x).bagSet` are pairwise disjoint and every edge `x ~_H y` is
witnessed by an edge of `G` between `(ℬ x).attachSet` and `(ℬ y).attachSet`. -/
@[expose]
def IsStronglyOneShallowMinorModel (H : SimpleGraph W) (G : SimpleGraph V)
    (ℬ : W → StronglyOneShallowBag G) : Prop :=
  Pairwise (fun x y ↦ Disjoint (ℬ x).bagSet (ℬ y).bagSet) ∧
    ∀ ⦃x y : W⦄, H.Adj x y → ∃ u ∈ (ℬ x).attachSet, ∃ v ∈ (ℬ y).attachSet, G.Adj u v

theorem isStronglyOneShallowMinorModel_def (H : SimpleGraph W) (G : SimpleGraph V)
    (ℬ : W → StronglyOneShallowBag G) :
    IsStronglyOneShallowMinorModel H G ℬ =
      (Pairwise (fun x y ↦ Disjoint (ℬ x).bagSet (ℬ y).bagSet) ∧
        ∀ ⦃x y : W⦄, H.Adj x y → ∃ u ∈ (ℬ x).attachSet, ∃ v ∈ (ℬ y).attachSet, G.Adj u v) := rfl

@[grind =]
theorem isStronglyOneShallowMinorModel_iff (H : SimpleGraph W) (G : SimpleGraph V)
    (ℬ : W → StronglyOneShallowBag G) :
    IsStronglyOneShallowMinorModel H G ℬ ↔
      Pairwise (fun x y ↦ Disjoint (ℬ x).bagSet (ℬ y).bagSet) ∧
        ∀ ⦃x y : W⦄, H.Adj x y → ∃ u ∈ (ℬ x).attachSet, ∃ v ∈ (ℬ y).attachSet, G.Adj u v :=
  Iff.rfl

/-- Distinct pattern vertices have disjoint bags in a strongly `1`-shallow minor model. -/
theorem IsStronglyOneShallowMinorModel.disjoint {H : SimpleGraph W} {G : SimpleGraph V}
    {ℬ : W → StronglyOneShallowBag G} (h : IsStronglyOneShallowMinorModel H G ℬ) {x y : W}
    (hne : x ≠ y) : Disjoint (ℬ x).bagSet (ℬ y).bagSet := h.1 hne

/-- Attachment-edge witness property of a strongly `1`-shallow minor model. -/
theorem IsStronglyOneShallowMinorModel.exists_adj_attachSet {H : SimpleGraph W} {G : SimpleGraph V}
    {ℬ : W → StronglyOneShallowBag G} (h : IsStronglyOneShallowMinorModel H G ℬ) {x y : W}
    (hadj : H.Adj x y) : ∃ u ∈ (ℬ x).attachSet, ∃ v ∈ (ℬ y).attachSet, G.Adj u v := h.2 hadj

/-- A simple graph `H` is a *strongly `1`-shallow minor* of `G` if it admits a strongly
`1`-shallow minor model in `G`. -/
@[expose]
def IsStronglyOneShallowMinor (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ ℬ : W → StronglyOneShallowBag G, IsStronglyOneShallowMinorModel H G ℬ

theorem isStronglyOneShallowMinor_def (H : SimpleGraph W) (G : SimpleGraph V) :
    IsStronglyOneShallowMinor H G =
      ∃ ℬ : W → StronglyOneShallowBag G, IsStronglyOneShallowMinorModel H G ℬ := rfl

@[grind =]
theorem isStronglyOneShallowMinor_iff (H : SimpleGraph W) (G : SimpleGraph V) :
    IsStronglyOneShallowMinor H G ↔
      ∃ ℬ : W → StronglyOneShallowBag G, IsStronglyOneShallowMinorModel H G ℬ := Iff.rfl

/-- A simple graph `G` *contains a strongly `1`-shallow `K_t`-minor* if `completeGraph (Fin t)` is
a strongly `1`-shallow minor of `G`. -/
@[expose]
def HasStronglyOneShallowCliqueMinor (G : SimpleGraph V) (t : ℕ) : Prop :=
  IsStronglyOneShallowMinor (completeGraph (Fin t)) G

theorem hasStronglyOneShallowCliqueMinor_def (G : SimpleGraph V) (t : ℕ) :
    HasStronglyOneShallowCliqueMinor G t =
      IsStronglyOneShallowMinor (completeGraph (Fin t)) G := rfl

@[simp, grind =]
theorem hasStronglyOneShallowCliqueMinor_iff (G : SimpleGraph V) (t : ℕ) :
    HasStronglyOneShallowCliqueMinor G t ↔
      IsStronglyOneShallowMinor (completeGraph (Fin t)) G := Iff.rfl

/-- Every simple graph vacuously contains a strongly `1`-shallow `K_0`-minor. -/
theorem hasStronglyOneShallowCliqueMinor_zero (G : SimpleGraph V) :
    HasStronglyOneShallowCliqueMinor G 0 :=
  ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- Pullback of a strongly `1`-shallow minor model along an injective adjacency-preserving map on
the pattern graph. -/
theorem IsStronglyOneShallowMinorModel.comap {H₁ : SimpleGraph W} {H₂ : SimpleGraph W'}
    {G : SimpleGraph V} {ℬ : W' → StronglyOneShallowBag G}
    (hℬ : IsStronglyOneShallowMinorModel H₂ G ℬ) {f : W → W'} (hf : Function.Injective f)
    (hadj : ∀ ⦃x y : W⦄, H₁.Adj x y → H₂.Adj (f x) (f y)) :
    IsStronglyOneShallowMinorModel H₁ G (fun x ↦ ℬ (f x)) :=
  ⟨fun _ _ hne ↦ hℬ.disjoint (hf.ne hne), fun _ _ hxy ↦ hℬ.exists_adj_attachSet (hadj hxy)⟩

/-- Pushforward of a strongly `1`-shallow minor model along a host graph isomorphism. -/
theorem IsStronglyOneShallowMinorModel.map {H : SimpleGraph W} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {ℬ : W → StronglyOneShallowBag G}
    (hℬ : IsStronglyOneShallowMinorModel H G ℬ) (e : G ≃g G') :
    IsStronglyOneShallowMinorModel H G' (fun x ↦ (ℬ x).map e) := by
  refine ⟨fun x y hne ↦ ?_, fun x y hadj ↦ ?_⟩
  · simp only [StronglyOneShallowBag.map_bagSet]
    exact Set.disjoint_image_of_injective e.injective (hℬ.disjoint hne)
  · obtain ⟨u, hu, v, hv, hadjG⟩ := hℬ.exists_adj_attachSet hadj
    exact ⟨e u, by simpa using Set.mem_image_of_mem e hu,
      e v, by simpa using Set.mem_image_of_mem e hv, e.map_rel_iff.mpr hadjG⟩

/-- Isomorphism invariance of `PaperLib.SimpleGraph.IsStronglyOneShallowMinor` in the pattern
argument. -/
theorem Iso.isStronglyOneShallowMinor_congr_left {H₁ : SimpleGraph W} {H₂ : SimpleGraph W'}
    {G : SimpleGraph V} (e : H₁ ≃g H₂) :
    IsStronglyOneShallowMinor H₁ G ↔ IsStronglyOneShallowMinor H₂ G :=
  ⟨fun ⟨_, hℬ⟩ ↦ ⟨_, hℬ.comap e.symm.injective fun _ _ h ↦ e.symm.map_rel_iff.mpr h⟩,
   fun ⟨_, hℬ⟩ ↦ ⟨_, hℬ.comap e.injective fun _ _ h ↦ e.map_rel_iff.mpr h⟩⟩

/-- Isomorphism invariance of `PaperLib.SimpleGraph.IsStronglyOneShallowMinor` in the host
argument. -/
theorem Iso.isStronglyOneShallowMinor_congr_right {H : SimpleGraph W} {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph V'} (e : G₁ ≃g G₂) :
    IsStronglyOneShallowMinor H G₁ ↔ IsStronglyOneShallowMinor H G₂ :=
  ⟨fun ⟨_, hℬ⟩ ↦ ⟨_, hℬ.map e⟩, fun ⟨_, hℬ⟩ ↦ ⟨_, hℬ.map e.symm⟩⟩

/-- Two-sided graph isomorphism invariance of `PaperLib.SimpleGraph.IsStronglyOneShallowMinor`. -/
theorem Iso.isStronglyOneShallowMinor_congr {H₁ : SimpleGraph W} {H₂ : SimpleGraph W'}
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph V'} (eH : H₁ ≃g H₂) (eG : G₁ ≃g G₂) :
    IsStronglyOneShallowMinor H₁ G₁ ↔ IsStronglyOneShallowMinor H₂ G₂ :=
  (Iso.isStronglyOneShallowMinor_congr_left eH).trans
    (Iso.isStronglyOneShallowMinor_congr_right eG)

/-- Host graph isomorphism invariance of `PaperLib.SimpleGraph.HasStronglyOneShallowCliqueMinor`. -/
theorem Iso.hasStronglyOneShallowCliqueMinor_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph V'}
    (e : G₁ ≃g G₂) {t : ℕ} :
    HasStronglyOneShallowCliqueMinor G₁ t ↔ HasStronglyOneShallowCliqueMinor G₂ t :=
  Iso.isStronglyOneShallowMinor_congr_right e

/-- Downward monotonicity of strongly `1`-shallow clique minors: if `s ≤ t` and `G` contains a
strongly `1`-shallow `K_t`-minor, then `G` contains a strongly `1`-shallow `K_s`-minor. -/
theorem HasStronglyOneShallowCliqueMinor.mono {G : SimpleGraph V} {s t : ℕ} (hst : s ≤ t)
    (h : HasStronglyOneShallowCliqueMinor G t) : HasStronglyOneShallowCliqueMinor G s := by
  rw [hasStronglyOneShallowCliqueMinor_iff, completeGraph_eq_top] at h ⊢
  rcases h with ⟨_, hℬ⟩
  exact ⟨_, hℬ.comap (Fin.castLE_injective hst) fun _ _ hne ↦ (Fin.castLE_injective hst).ne hne⟩

/-- Finite-index builder for `PaperLib.SimpleGraph.HasStronglyOneShallowCliqueMinor`: if
`(⊤ : SimpleGraph ι)` is a strongly `1`-shallow minor of `G` over `[Fintype ι]` and
`t = Fintype.card ι`, then `HasStronglyOneShallowCliqueMinor G t`. -/
theorem hasStronglyOneShallowCliqueMinor_of_fintype {ι : Type*} [Fintype ι] {G : SimpleGraph V}
    {t : ℕ} (h : IsStronglyOneShallowMinor (⊤ : SimpleGraph ι) G) (ht : t = Fintype.card ι) :
    HasStronglyOneShallowCliqueMinor G t := by
  subst ht
  rw [hasStronglyOneShallowCliqueMinor_iff, completeGraph_eq_top]
  let e : (⊤ : SimpleGraph (Fin (Fintype.card ι))) ≃g (⊤ : SimpleGraph ι) :=
    ⟨(Fintype.equivFin ι).symm, by simp⟩
  exact (Iso.isStronglyOneShallowMinor_congr_left e).mpr h

/-- Monotone finite-index builder: if `(⊤ : SimpleGraph ι)` is a strongly `1`-shallow minor of `G`
and `t ≤ Fintype.card ι`, then `HasStronglyOneShallowCliqueMinor G t`. -/
theorem hasStronglyOneShallowCliqueMinor_of_fintype_le {ι : Type*} [Fintype ι] {G : SimpleGraph V}
    {t : ℕ} (h : IsStronglyOneShallowMinor (⊤ : SimpleGraph ι) G) (ht : t ≤ Fintype.card ι) :
    HasStronglyOneShallowCliqueMinor G t :=
  (hasStronglyOneShallowCliqueMinor_of_fintype h rfl).mono ht

end StronglyOneShallow

/-! ### 3. Strongly `1`-Shallow Minors Induce Odd Minors via Center Switching -/

section CenterSwitching

variable {W V : Type*}

/-- Every strongly `1`-shallow bag induces a connected subgraph of `G` of metric radius at most
`1`. -/
theorem StronglyOneShallowBag.connected_and_radius_le_one {G : SimpleGraph V}
    (b : StronglyOneShallowBag G) :
    (G.induce b.bagSet).Connected ∧ (G.induce b.bagSet).radius ≤ 1 := by
  cases b with
  | singleton v =>
    rw [StronglyOneShallowBag.bagSet_singleton]
    refine ⟨{ preconnected := Preconnected.of_subsingleton, nonempty := ⟨⟨v, rfl⟩⟩ },
      (radius_induce_le_iff (Set.singleton_nonempty v)).mpr ⟨v, rfl, fun u hu ↦ ?_⟩⟩
    subst hu; simp
  | star S =>
    rw [StronglyOneShallowBag.bagSet_star, ← S.bagSet_def]
    let c₀ : S.bagSet := ⟨S.center, S.center_mem_bagSet⟩
    have hadj_or_eq : ∀ u : S.bagSet, (G.induce S.bagSet).Adj c₀ u ∨ c₀ = u := by
      rintro ⟨u, rfl | hu⟩
      · exact Or.inr rfl
      · exact Or.inl (S.adj_leaves hu)
    have hconn : (G.induce S.bagSet).Connected :=
      { preconnected := fun x y ↦
          ((hadj_or_eq x).elim Adj.reachable fun h ↦ h ▸ .refl _).symm.trans
            ((hadj_or_eq y).elim Adj.reachable fun h ↦ h ▸ .refl _)
        nonempty := ⟨c₀⟩ }
    refine ⟨hconn, (radius_induce_le_iff S.bagSet_nonempty).mpr
      ⟨S.center, S.center_mem_bagSet, fun u hu ↦ ?_⟩⟩
    exact edist_le_one_iff_adj_or_eq.mpr (hadj_or_eq ⟨u, hu⟩)

/-- Every strongly `1`-shallow minor model `ℬ` induces a `1`-shallow minor model via its underlying
bag family `x ↦ (ℬ x).bagSet`. -/
theorem IsStronglyOneShallowMinorModel.isShallowMinorModel_one {H : SimpleGraph W}
    {G : SimpleGraph V} {ℬ : W → StronglyOneShallowBag G}
    (hℬ : IsStronglyOneShallowMinorModel H G ℬ) :
    IsShallowMinorModel H G 1 (fun x ↦ (ℬ x).bagSet) := by
  rw [isShallowMinorModel_iff, isMinorModel_iff]
  refine ⟨⟨fun x ↦ (ℬ x).bagSet_nonempty,
    fun x ↦ (ℬ x).connected_and_radius_le_one.1,
    fun _ _ hne ↦ hℬ.disjoint hne, fun x y hadj ↦ ?_⟩,
    fun x ↦ (ℬ x).connected_and_radius_le_one.2⟩
  obtain ⟨u, hu, v, hv, hadjG⟩ := hℬ.exists_adj_attachSet hadj
  exact ⟨u, (ℬ x).attachSet_subset_bagSet hu, v, (ℬ y).attachSet_subset_bagSet hv, hadjG⟩

/-- Underlying ordinary minor model of a strongly `1`-shallow minor model. -/
theorem IsStronglyOneShallowMinorModel.isMinorModel {H : SimpleGraph W} {G : SimpleGraph V}
    {ℬ : W → StronglyOneShallowBag G} (hℬ : IsStronglyOneShallowMinorModel H G ℬ) :
    H.IsMinorModel G (fun x ↦ (ℬ x).bagSet) :=
  hℬ.isShallowMinorModel_one.isMinorModel

/-- Every strongly `1`-shallow minor is a `1`-shallow minor. -/
theorem IsStronglyOneShallowMinor.isShallowMinor_one {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsStronglyOneShallowMinor H G) : IsShallowMinor H G 1 := by
  rcases h with ⟨ℬ, hℬ⟩
  exact (isShallowMinor_iff _ _ _).mpr ⟨fun x ↦ (ℬ x).bagSet, hℬ.isShallowMinorModel_one⟩

/-- Every strongly `1`-shallow minor is an ordinary graph minor. -/
theorem IsStronglyOneShallowMinor.isMinor {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsStronglyOneShallowMinor H G) : H.IsMinor G :=
  h.isShallowMinor_one.isMinor

/-- **Center-switching theorem for strongly `1`-shallow minor models**: given a strongly
`1`-shallow minor model `ℬ` of `H` in `G`, switching `G.toAllNeg` on the union of designated star
centers `U = ⋃ x : W, (ℬ x).centerSet` turns `x ↦ (ℬ x).bagSet` into a direct signed minor model
of `H.toAllNeg` in `G.toAllNeg.switchSet U`. -/
theorem IsStronglyOneShallowMinorModel.isDirectMinorModel_toAllNeg_switchSet {H : SimpleGraph W}
    {G : SimpleGraph V} {ℬ : W → StronglyOneShallowBag G}
    (hℬ : IsStronglyOneShallowMinorModel H G ℬ) :
    H.toAllNeg.IsDirectMinorModel (G.toAllNeg.switchSet (⋃ x : W, (ℬ x).centerSet))
      (fun x ↦ (ℬ x).bagSet) := by
  let U : Set V := ⋃ x : W, (ℬ x).centerSet
  have hmem_U : ∀ {x : W} {u : V}, u ∈ (ℬ x).bagSet → (u ∈ U ↔ u ∈ (ℬ x).centerSet) := by
    intro x u hu
    refine ⟨fun huU ↦ ?_, fun huC ↦ Set.mem_iUnion.mpr ⟨x, huC⟩⟩
    rcases Set.mem_iUnion.mp huU with ⟨y, huCy⟩
    exact Classical.byCases (fun hxy : x = y ↦ hxy ▸ huCy) fun hxy ↦
      False.elim (Set.disjoint_left.mp (hℬ.disjoint hxy) hu ((ℬ y).centerSet_subset_bagSet huCy))
  have hattach_notMem : ∀ {x : W} {u : V}, u ∈ (ℬ x).attachSet → u ∉ U := fun {x u} hu hmU ↦
    Set.disjoint_left.mp (ℬ x).disjoint_attachSet_centerSet hu
      ((hmem_U ((ℬ x).attachSet_subset_bagSet hu)).mp hmU)
  rw [SignedGraph.isDirectMinorModel_iff]
  refine ⟨fun x ↦ (ℬ x).bagSet_nonempty, fun x ↦ ?_, fun _ _ hne ↦ hℬ.disjoint hne,
    fun x y hadj ↦ ?_⟩
  · rw [SignedGraph.posGraph_switchSet_toAllNeg]
    cases hbx : ℬ x with
    | singleton v =>
      rw [StronglyOneShallowBag.bagSet_singleton]
      exact { preconnected := Preconnected.of_subsingleton, nonempty := ⟨⟨v, rfl⟩⟩ }
    | star S =>
      rw [StronglyOneShallowBag.bagSet_star, ← S.bagSet_def]
      let c₀ : S.bagSet := ⟨S.center, S.center_mem_bagSet⟩
      have hcU : S.center ∈ U := Set.mem_iUnion.mpr ⟨x, by simp [hbx]⟩
      have hadj_pos : ∀ u : S.bagSet,
          ((G.between U Uᶜ).induce S.bagSet).Adj c₀ u ∨ c₀ = u := by
        rintro ⟨u, rfl | hu⟩
        · exact Or.inr rfl
        · left
          have huA : u ∈ (ℬ x).attachSet := by simp [hbx, hu]
          exact ⟨S.adj_leaves hu, Or.inl ⟨hcU, hattach_notMem huA⟩⟩
      exact
        { preconnected := fun a b ↦
            ((hadj_pos a).elim Adj.reachable fun h ↦ h ▸ .refl _).symm.trans
              ((hadj_pos b).elim Adj.reachable fun h ↦ h ▸ .refl _)
          nonempty := ⟨c₀⟩ }
  · have hadjH : H.Adj x y := hadj
    obtain ⟨u, hu, v, hv, hadjG⟩ := hℬ.exists_adj_attachSet hadjH
    refine ⟨u, (ℬ x).attachSet_subset_bagSet hu, v, (ℬ y).attachSet_subset_bagSet hv, hadjG, ?_⟩
    have hadjG₀ : G.toAllNeg.ground.Adj u v := hadjG
    change (G.toAllNeg.switchSet U).edgeSign hadjG₀ = H.toAllNeg.edgeSign hadjH
    rw [SignedGraph.edgeSign_switchSet_of_notMem_notMem G.toAllNeg
      (hattach_notMem hu) (hattach_notMem hv) hadjG₀,
      show G.toAllNeg.edgeSign hadjG₀ = -1 from SignedGraph.edgeSign_toAllNeg G hadjG,
      SignedGraph.edgeSign_toAllNeg H hadjH]

/-- Every strongly `1`-shallow minor `H` of `G` induces `H.toAllNeg` as a signed minor of
`G.toAllNeg`. -/
theorem IsStronglyOneShallowMinor.isMinor_toAllNeg {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsStronglyOneShallowMinor H G) : H.toAllNeg.IsMinor G.toAllNeg := by
  rcases h with ⟨ℬ, hℬ⟩
  exact (SignedGraph.isMinor_iff_exists_switchSet H.toAllNeg G.toAllNeg).mpr
    ⟨⋃ x : W, (ℬ x).centerSet, fun x ↦ (ℬ x).bagSet, hℬ.isDirectMinorModel_toAllNeg_switchSet⟩

/-- Every strongly `1`-shallow minor `H` of `G` is an odd minor of `G`. -/
theorem IsStronglyOneShallowMinor.isOddMinor {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsStronglyOneShallowMinor H G) : H.IsOddMinor G :=
  (isOddMinor_iff_isMinor_toAllNeg H G).mpr h.isMinor_toAllNeg

/-- Every strongly `1`-shallow `K_t`-minor in `G` induces an odd `K_t`-minor in `G`. -/
theorem HasStronglyOneShallowCliqueMinor.hasOddCliqueMinor {G : SimpleGraph V} {t : ℕ}
    (h : HasStronglyOneShallowCliqueMinor G t) : G.HasOddCliqueMinor t :=
  IsStronglyOneShallowMinor.isOddMinor h

/-- On a finite graph `G`, every strongly `1`-shallow `K_t`-minor yields
`t ≤ G.oddHadwigerNumber`. -/
theorem HasStronglyOneShallowCliqueMinor.le_oddHadwigerNumber [Finite V] {G : SimpleGraph V}
    {t : ℕ} (h : HasStronglyOneShallowCliqueMinor G t) : t ≤ G.oddHadwigerNumber :=
  le_oddHadwigerNumber_iff.mpr h.hasOddCliqueMinor

end CenterSwitching

/-! ### 4. Singleton Clique Models and Separation on `C_4` -/

section Witnesses

variable {W V : Type*}

/-- An injective adjacency-preserving map `f : W → V` induces a strongly `1`-shallow minor model
via singleton bags `x ↦ .singleton (f x)`. -/
theorem IsStronglyOneShallowMinorModel.of_injective {H : SimpleGraph W} {G : SimpleGraph V}
    {f : W → V} (hf : Function.Injective f) (hadj : ∀ ⦃x y : W⦄, H.Adj x y → G.Adj (f x) (f y)) :
    IsStronglyOneShallowMinorModel H G (fun x ↦ .singleton (f x)) :=
  ⟨fun _ _ hne ↦ Set.disjoint_singleton.mpr (hf.ne hne),
   fun x y hxy ↦ ⟨f x, rfl, f y, rfl, hadj hxy⟩⟩

/-- An injective adjacency-preserving map `f : W → V` exhibits `H` as a strongly `1`-shallow minor
of `G`. -/
theorem IsStronglyOneShallowMinor.of_injective {H : SimpleGraph W} {G : SimpleGraph V}
    {f : W → V} (hf : Function.Injective f) (hadj : ∀ ⦃x y : W⦄, H.Adj x y → G.Adj (f x) (f y)) :
    IsStronglyOneShallowMinor H G :=
  ⟨fun x ↦ .singleton (f x), IsStronglyOneShallowMinorModel.of_injective hf hadj⟩

/-- An injective adjacency-preserving map `f : W → V` induces a `0`-shallow minor model via
singleton bags `x ↦ {f x}`. -/
theorem IsShallowMinorModel.zero_of_injective {H : SimpleGraph W} {G : SimpleGraph V}
    {f : W → V} (hf : Function.Injective f) (hadj : ∀ ⦃x y : W⦄, H.Adj x y → G.Adj (f x) (f y)) :
    IsShallowMinorModel H G 0 (fun x ↦ {f x}) := by
  rw [isShallowMinorModel_iff, isMinorModel_iff]
  refine ⟨⟨fun x ↦ Set.singleton_nonempty (f x),
    fun x ↦ { preconnected := Preconnected.of_subsingleton, nonempty := ⟨⟨f x, rfl⟩⟩ },
    fun _ _ hne ↦ Set.disjoint_singleton.mpr (hf.ne hne),
    fun x y hxy ↦ ⟨f x, rfl, f y, rfl, hadj hxy⟩⟩, fun x ↦ ?_⟩
  exact (radius_induce_le_iff (Set.singleton_nonempty (f x))).mpr
    ⟨f x, rfl, fun _ hu ↦ by subst hu; simp⟩

/-- Every finite clique `s : Finset V` of `G` induces a strongly `1`-shallow `K_{|s|}`-minor via
singleton bags. -/
theorem IsClique.hasStronglyOneShallowCliqueMinor {G : SimpleGraph V} {s : Finset V}
    (hs : G.IsClique s) : HasStronglyOneShallowCliqueMinor G s.card := by
  have htop : IsStronglyOneShallowMinor (⊤ : SimpleGraph s) G :=
    IsStronglyOneShallowMinor.of_injective Subtype.val_injective fun x y hne ↦
      hs x.2 y.2 (Subtype.coe_ne_coe.mpr hne)
  exact hasStronglyOneShallowCliqueMinor_of_fintype htop (Fintype.card_coe s).symm

/-- Every `t`-clique in `G` induces a strongly `1`-shallow `K_t`-minor. -/
theorem IsNClique.hasStronglyOneShallowCliqueMinor {G : SimpleGraph V} {t : ℕ} {s : Finset V}
    (hs : G.IsNClique t s) : HasStronglyOneShallowCliqueMinor G t :=
  hs.card_eq ▸ IsClique.hasStronglyOneShallowCliqueMinor hs.isClique

/-- Every graph `G` realizes its clique number `G.cliqueNum` as a strongly `1`-shallow clique minor
order. -/
theorem hasStronglyOneShallowCliqueMinor_cliqueNum (G : SimpleGraph V) :
    HasStronglyOneShallowCliqueMinor G G.cliqueNum :=
  let ⟨_, hs⟩ := G.exists_isNClique_cliqueNum
  IsNClique.hasStronglyOneShallowCliqueMinor hs

/-- On any finite graph `G`, `G.cliqueNum ≤ G.oddHadwigerNumber`. -/
theorem cliqueNum_le_oddHadwigerNumber [Finite V] (G : SimpleGraph V) :
    G.cliqueNum ≤ G.oddHadwigerNumber :=
  (hasStronglyOneShallowCliqueMinor_cliqueNum G).le_oddHadwigerNumber

/-- Positive `1`-shallow witness on `C_4`: `completeGraph (Fin 3)` is a `1`-shallow minor of
`cycleGraph 4`. -/
theorem isShallowMinor_one_completeGraph_three_cycleGraph_four :
    IsShallowMinor (completeGraph (Fin 3)) (cycleGraph 4) 1 := by
  rw [← hasShallowCliqueMinor_iff, ← le_shallowCliqueNum_iff]
  exact shallowCliqueNum_cycleGraph_four_one.ge

/-- Negative witness on `C_4`: `cycleGraph 4` does not contain a strongly `1`-shallow `K_3`-minor
(separating `1`-shallow minors from strongly `1`-shallow minors). -/
theorem not_hasStronglyOneShallowCliqueMinor_three_cycleGraph_four :
    ¬ HasStronglyOneShallowCliqueMinor (cycleGraph 4) 3 := fun h ↦
  hasCliqueMinor_three_and_not_hasOddCliqueMinor_three_cycleGraph_four.2 h.hasOddCliqueMinor

end Witnesses

end PaperLib.SimpleGraph
