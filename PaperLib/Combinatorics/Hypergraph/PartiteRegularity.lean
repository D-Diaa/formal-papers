module

public import PaperLib.Combinatorics.Hypergraph.Uniform

import Mathlib.Algebra.BigOperators.Pi

/-!
# Balanced `k`-Partite Regular Hypergraphs and Partite Complements

This module develops clique and independence predicates for uniform hypergraphs together with the
combinatorial theory of balanced `k`-partite `h`-uniform hypergraphs (`PartiteHypergraph h k α`)
under standard Lean axioms:

- `k`-cliques, clique existence, clique counts, and independent sets on
  `TauCeti.UniformHypergraph` (`PaperLib.UniformHypergraph.IsNClique`, `HasClique`, `cliqueCount`,
  `IsIndependentSet`);
- transversal (`k`-partite) vertex subsets (`PaperLib.IsPartiteSubset`) and balanced `k`-partite
  `h`-uniform hypergraphs (`PaperLib.PartiteHypergraph`);
- partite cliques, partite independent sets, and partite complementation
  (`PaperLib.PartiteHypergraph.compl`) with involution and clique–independent-set duality;
- `(s, λ)`-partite regularity (`PaperLib.PartiteHypergraph.IsPartiteRegular`), codimension-`1`
  regularity (`PaperLib.PartiteHypergraph.IsRegular`), downward regularity propagation via double
  counting (`PaperLib.PartiteHypergraph.IsPartiteRegular.mono_le`), and partite complement
  regularity (`PaperLib.PartiteHypergraph.IsPartiteRegular.compl`).

## Main definitions

- `PaperLib.UniformHypergraph.IsNClique`, `PaperLib.UniformHypergraph.HasClique`,
  `PaperLib.UniformHypergraph.cliqueCount`, `PaperLib.UniformHypergraph.IsIndependentSet`.
- `PaperLib.PartiteHypergraph`, `PaperLib.IsPartiteSubset`,
  `PaperLib.PartiteHypergraph.IsPartiteClique`, `PaperLib.PartiteHypergraph.HasPartiteClique`,
  `PaperLib.PartiteHypergraph.IsPartiteIndependentSet`, `PaperLib.PartiteHypergraph.compl`.
- `PaperLib.PartiteHypergraph.IsPartiteRegular`, `PaperLib.PartiteHypergraph.IsRegular`.

## Main results

- `PaperLib.PartiteHypergraph.isPartiteSubset_of_isNClique`,
  `PaperLib.PartiteHypergraph.isNClique_iff_isPartiteClique`,
  `PaperLib.PartiteHypergraph.compl_compl`,
  `PaperLib.PartiteHypergraph.isPartiteClique_iff_compl_isPartiteIndependentSet`.
- `PaperLib.PartiteHypergraph.IsPartiteRegular.mono_le_fintype`,
  `PaperLib.PartiteHypergraph.IsPartiteRegular.mono_le`,
  `PaperLib.PartiteHypergraph.IsPartiteRegular.compl_fintype`,
  `PaperLib.PartiteHypergraph.IsPartiteRegular.compl`.

## References

- Claude Berge, *Hypergraphs: Combinatorics of Finite Sets*, North-Holland Mathematical Library,
  vol. 45, Elsevier, 1989, ISBN 978-0-444-87489-4.
- Charles J. Colbourn and Jeffrey H. Dinitz (eds.), *Handbook of Combinatorial Designs*, 2nd ed.,
  Chapman & Hall/CRC, 2006, ISBN 978-1-58488-506-1.
-/

public section

open Finset

namespace PaperLib

/-! ### 1. Cliques and Independent Sets on Uniform Hypergraphs -/

namespace UniformHypergraph

section CliquesAndIndep

variable {h : ℕ} {V : Type*}

/-- A finite vertex subset `S : Finset V` is a **`k`-clique** of an `h`-uniform hypergraph `H` if
`#S = k` and every `h`-element subset `e ⊆ S` is a hyperedge of `H`. -/
@[expose] def IsNClique (H : TauCeti.UniformHypergraph h V) (k : ℕ) (S : Finset V) : Prop :=
  S.card = k ∧ ∀ e ⊆ S, e.card = h → e ∈ H.edges

/-- Characterization of `IsNClique H k S`. -/
lemma isNClique_iff {H : TauCeti.UniformHypergraph h V} {k : ℕ} {S : Finset V} :
    IsNClique H k S ↔ S.card = k ∧ ∀ e ⊆ S, e.card = h → e ∈ H.edges := by rfl

instance instDecidablePredIsNClique [DecidableEq V] (H : TauCeti.UniformHypergraph h V) (k : ℕ) :
    DecidablePred (IsNClique H k) := fun S ↦
  decidable_of_iff (S.card = k ∧ ∀ e ∈ S.powersetCard h, e ∈ H.edges)
    ⟨fun ⟨hc, he⟩ ↦ ⟨hc, fun e heS heh ↦ he e (Finset.mem_powersetCard.mpr ⟨heS, heh⟩)⟩,
     fun ⟨hc, he⟩ ↦ ⟨hc, fun e heP ↦
       he e (Finset.mem_powersetCard.mp heP).1 (Finset.mem_powersetCard.mp heP).2⟩⟩

/-- A `k`-clique has cardinality `k`. -/
lemma IsNClique.card_eq {H : TauCeti.UniformHypergraph h V} {k : ℕ} {S : Finset V}
    (hS : IsNClique H k S) : S.card = k := hS.1

/-- Every `h`-element subset of a `k`-clique is a hyperedge of `H`. -/
lemma IsNClique.mem_edges {H : TauCeti.UniformHypergraph h V} {k : ℕ} {S : Finset V}
    (hS : IsNClique H k S) {e : Finset V} (heS : e ⊆ S) (heh : e.card = h) : e ∈ H.edges :=
  hS.2 e heS heh

/-- Monotonicity of `IsNClique` under hyperedge inclusion. -/
lemma IsNClique.mono_edges {H₁ H₂ : TauCeti.UniformHypergraph h V} {k : ℕ} {S : Finset V}
    (hS : IsNClique H₁ k S) (hsub : H₁.edges ⊆ H₂.edges) : IsNClique H₂ k S :=
  ⟨hS.1, fun e heS heh ↦ hsub (hS.2 e heS heh)⟩

/-- Any `m`-element subset of a `k`-clique is an `m`-clique. -/
lemma IsNClique.subset {H : TauCeti.UniformHypergraph h V} {k m : ℕ} {S T : Finset V}
    (hS : IsNClique H k S) (hTS : T ⊆ S) (hTm : T.card = m) : IsNClique H m T :=
  ⟨hTm, fun e heT heh ↦ hS.2 e (heT.trans hTS) heh⟩

/-- In the complete `h`-uniform hypergraph on `[Fintype V]`, `IsNClique` reduces to
`S.card = k`. -/
@[simp] lemma isNClique_complete_iff [Fintype V] {k : ℕ} {S : Finset V} :
    IsNClique (TauCeti.UniformHypergraph.complete h V) k S ↔ S.card = k := by
  simp [IsNClique, TauCeti.UniformHypergraph.mem_edges_complete]

/-- An `h`-uniform hypergraph `H` **contains a `k`-clique** (`HasClique H k`) if there exists a
`k`-clique `S : Finset V` in `H`. -/
@[expose] def HasClique (H : TauCeti.UniformHypergraph h V) (k : ℕ) : Prop :=
  ∃ S : Finset V, IsNClique H k S

/-- Characterization of `HasClique H k`. -/
lemma hasClique_iff {H : TauCeti.UniformHypergraph h V} {k : ℕ} :
    HasClique H k ↔ ∃ S : Finset V, IsNClique H k S := by rfl

instance instDecidableHasClique [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph h V) (k : ℕ) : Decidable (HasClique H k) :=
  inferInstanceAs (Decidable (∃ S : Finset V, IsNClique H k S))

/-- Any `k`-clique witnesses `HasClique H k`. -/
lemma IsNClique.hasClique {H : TauCeti.UniformHypergraph h V} {k : ℕ} {S : Finset V}
    (hS : IsNClique H k S) : HasClique H k := ⟨S, hS⟩

/-- The number `cliqueCount H k` of `k`-cliques in `H` on a finite vertex type `V`. -/
noncomputable def cliqueCount (H : TauCeti.UniformHypergraph h V) [Fintype V] (k : ℕ) : ℕ :=
  #(@Finset.filter (Finset V) (IsNClique H k) (Classical.decPred _) Finset.univ)

/-- Explicit filter cardinality formula for `cliqueCount H k`. -/
lemma cliqueCount_eq_card_filter (H : TauCeti.UniformHypergraph h V) [Fintype V] (k : ℕ) :
    cliqueCount H k =
      #(@Finset.filter (Finset V) (IsNClique H k) (Classical.decPred _) Finset.univ) := by rfl

/-- A hypergraph contains a `k`-clique if and only if its `k`-clique count is positive. -/
lemma cliqueCount_pos_iff_hasClique (H : TauCeti.UniformHypergraph h V) [Fintype V] (k : ℕ) :
    0 < cliqueCount H k ↔ HasClique H k := by
  rw [cliqueCount_eq_card_filter, Finset.card_pos, hasClique_iff]
  exact ⟨fun ⟨S, hS⟩ ↦ ⟨S, ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hS).2⟩,
    fun ⟨S, hS⟩ ↦
      ⟨S, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, hS⟩⟩⟩

/-- In the complete `h`-uniform hypergraph on `[Fintype V]`, `cliqueCount` equals
`(Fintype.card V).choose k`. -/
lemma cliqueCount_complete [Fintype V] (k : ℕ) :
    cliqueCount (TauCeti.UniformHypergraph.complete h V) k = (Fintype.card V).choose k := by
  classical
  rw [cliqueCount_eq_card_filter, ← Finset.card_univ, ← Finset.card_powersetCard]
  congr 1
  ext S
  simp [Finset.mem_powersetCard]

/-- A finite vertex subset `S : Finset V` is an **independent set** of an `h`-uniform hypergraph
`H` if no `h`-element subset `e ⊆ S` is a hyperedge of `H`. -/
@[expose] def IsIndependentSet (H : TauCeti.UniformHypergraph h V) (S : Finset V) : Prop :=
  ∀ e ⊆ S, e.card = h → e ∉ H.edges

/-- Characterization of `IsIndependentSet H S`. -/
lemma isIndependentSet_iff {H : TauCeti.UniformHypergraph h V} {S : Finset V} :
    IsIndependentSet H S ↔ ∀ e ⊆ S, e.card = h → e ∉ H.edges := by rfl

instance instDecidablePredIsIndependentSet [DecidableEq V] (H : TauCeti.UniformHypergraph h V) :
    DecidablePred (IsIndependentSet H) := fun S ↦
  decidable_of_iff (∀ e ∈ S.powersetCard h, e ∉ H.edges)
    ⟨fun he e heS heh ↦ he e (Finset.mem_powersetCard.mpr ⟨heS, heh⟩),
     fun he e heP ↦ he e (Finset.mem_powersetCard.mp heP).1 (Finset.mem_powersetCard.mp heP).2⟩

/-- `IsIndependentSet` coincides with `TauCeti.UniformHypergraph.IsStrongIndep` for `h`-uniform
hypergraphs. -/
lemma isIndependentSet_iff_isStrongIndep {H : TauCeti.UniformHypergraph h V} {S : Finset V} :
    IsIndependentSet H S ↔ H.IsStrongIndep S := by
  rw [isIndependentSet_iff, TauCeti.UniformHypergraph.isStrongIndep_iff]
  exact ⟨fun hInd e heH heS ↦ hInd e heS (H.edge_card e heH) heH,
    fun hStrong e heS _ heH ↦ hStrong e heH heS⟩

/-- Independent sets are closed downwards under subset inclusion. -/
lemma IsIndependentSet.subset {H : TauCeti.UniformHypergraph h V} {S T : Finset V}
    (hT : IsIndependentSet H T) (hST : S ⊆ T) : IsIndependentSet H S :=
  fun e heS heh ↦ hT e (heS.trans hST) heh

end CliquesAndIndep

end UniformHypergraph

/-! ### 2. Balanced `k`-Partite `h`-Uniform Hypergraphs and Regularity -/

section PartiteHypergraph

/-- A **balanced `k`-partite `h`-uniform hypergraph** on `Fin k × α`: an `h`-uniform hypergraph
whose every hyperedge meets each part `{i} × α` in at most one vertex. -/
structure PartiteHypergraph (h k : ℕ) (α : Type*)
    extends TauCeti.UniformHypergraph h (Fin k × α) where
  /-- Every hyperedge has pairwise distinct first coordinates. -/
  partite : ∀ e ∈ edges, ∀ u ∈ e, ∀ v ∈ e, u.1 = v.1 → u = v

/-- Two `PartiteHypergraph`s are equal if and only if they have the same hyperedges. -/
@[ext] theorem PartiteHypergraph.ext {h k : ℕ} {α : Type*} {G₁ G₂ : PartiteHypergraph h k α}
    (h_edges : G₁.edges = G₂.edges) : G₁ = G₂ := by
  cases G₁
  cases G₂
  congr
  exact TauCeti.UniformHypergraph.ext h_edges

/-- A subset `S : Finset (Fin k × α)` is **partite** (transversal) if it contains at most one
vertex from each part `Fin k`. -/
@[expose] def IsPartiteSubset {k : ℕ} {α : Type*} (S : Finset (Fin k × α)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u.1 = v.1 → u = v

/-- Characterization of `IsPartiteSubset S`. -/
lemma isPartiteSubset_iff {k : ℕ} {α : Type*} {S : Finset (Fin k × α)} :
    IsPartiteSubset S ↔ ∀ u ∈ S, ∀ v ∈ S, u.1 = v.1 → u = v := by rfl

instance instDecidablePredIsPartiteSubset {k : ℕ} {α : Type*} [DecidableEq α] :
    DecidablePred (@IsPartiteSubset k α) :=
  fun S ↦ inferInstanceAs (Decidable (∀ u ∈ S, ∀ v ∈ S, u.1 = v.1 → u = v))

/-- Every hyperedge of a `PartiteHypergraph` is a partite subset. -/
lemma PartiteHypergraph.isPartiteSubset_of_mem {h k : ℕ} {α : Type*}
    (G : PartiteHypergraph h k α) {e : Finset (Fin k × α)} (he : e ∈ G.edges) :
    IsPartiteSubset e := G.partite e he

/-- Any subset of a partite subset is partite. -/
lemma IsPartiteSubset.subset {k : ℕ} {α : Type*} {S T : Finset (Fin k × α)}
    (hT : IsPartiteSubset T) (hST : S ⊆ T) : IsPartiteSubset S :=
  fun u hu v hv h1 ↦ hT u (hST hu) v (hST hv) h1

/-- Partiteness is equivalent to injectivity of `Prod.fst` on `S`. -/
lemma isPartiteSubset_iff_injOn {k : ℕ} {α : Type*} {S : Finset (Fin k × α)} :
    IsPartiteSubset S ↔ Set.InjOn Prod.fst (S : Set (Fin k × α)) := by rfl

/-- A partite subset has cardinality equal to the number of parts it hits. -/
lemma IsPartiteSubset.card_image_fst {k : ℕ} {α : Type*} {S : Finset (Fin k × α)}
    (hS : IsPartiteSubset S) : (S.image Prod.fst).card = S.card :=
  Finset.card_image_of_injOn hS

/-- A partite subset of `Fin k × α` has cardinality at most `k`. -/
lemma IsPartiteSubset.card_le {k : ℕ} {α : Type*} {S : Finset (Fin k × α)}
    (hS : IsPartiteSubset S) : S.card ≤ k :=
  hS.card_image_fst ▸ (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)

/-- The empty `k`-partite `h`-uniform hypergraph on `α`. -/
def PartiteHypergraph.empty (h k : ℕ) (α : Type*) : PartiteHypergraph h k α where
  edges := ∅
  edge_card _ he := absurd he (Finset.notMem_empty _)
  partite _ he := absurd he (Finset.notMem_empty _)

instance instInhabitedPartiteHypergraph (h k : ℕ) (α : Type*) :
    Inhabited (PartiteHypergraph h k α) := ⟨.empty h k α⟩

/-- The empty `PartiteHypergraph` has no edges. -/
@[simp] lemma PartiteHypergraph.edges_empty (h k : ℕ) (α : Type*) :
    (PartiteHypergraph.empty h k α).edges = ∅ := by rfl

/-- A **partite `k`-clique** in `G : PartiteHypergraph h k α` is a partite `k`-clique `S` (having
one vertex per part). -/
@[expose] def PartiteHypergraph.IsPartiteClique {h k : ℕ} {α : Type*} (G : PartiteHypergraph h k α)
    (S : Finset (Fin k × α)) : Prop :=
  IsPartiteSubset S ∧ UniformHypergraph.IsNClique G.toUniformHypergraph k S

/-- Characterization of `G.IsPartiteClique S`. -/
lemma PartiteHypergraph.isPartiteClique_iff {h k : ℕ} {α : Type*}
    {G : PartiteHypergraph h k α} {S : Finset (Fin k × α)} :
    G.IsPartiteClique S ↔
      IsPartiteSubset S ∧ UniformHypergraph.IsNClique G.toUniformHypergraph k S := by rfl

/-- `G` **has a partite `k`-clique** if some `S` satisfies `G.IsPartiteClique S`. -/
@[expose] def PartiteHypergraph.HasPartiteClique {h k : ℕ} {α : Type*}
    (G : PartiteHypergraph h k α) : Prop :=
  ∃ S : Finset (Fin k × α), G.IsPartiteClique S

/-- Characterization of `G.HasPartiteClique`. -/
lemma PartiteHypergraph.hasPartiteClique_iff {h k : ℕ} {α : Type*}
    {G : PartiteHypergraph h k α} :
    G.HasPartiteClique ↔ ∃ S : Finset (Fin k × α), G.IsPartiteClique S := by rfl

private lemma exists_pair_subset {γ : Type*} {h k : ℕ} (hh : 2 ≤ h)
    {S : Finset γ} (hS : S.card = k) (hk : h ≤ k) {x y : γ} (hx : x ∈ S) (hy : y ∈ S)
    (hne : x ≠ y) : ∃ e ⊆ S, e.card = h ∧ x ∈ e ∧ y ∈ e := by
  classical
  have hsub : ({x, y} : Finset γ) ⊆ S := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hx
    · rw [Finset.mem_singleton.mp hz]
      exact hy
  have hrest : h - 2 ≤ (S \ {x, y}).card := by
    rw [Finset.card_sdiff_of_subset hsub, hS, Finset.card_pair hne]
    omega
  obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hrest
  have hdisj : Disjoint ({x, y} : Finset γ) R :=
    Finset.disjoint_left.mpr fun z hz hR ↦ (Finset.mem_sdiff.mp (hRsub hR)).2 hz
  refine ⟨{x, y} ∪ R, Finset.union_subset hsub (hRsub.trans Finset.sdiff_subset), ?_,
    Finset.mem_union_left _ (Finset.mem_insert_self x _),
    Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))⟩
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne, hRcard]
  omega

/-- When `2 ≤ h ≤ m`, every `m`-clique in a `k`-partite `h`-uniform hypergraph automatically meets
each part at most once. -/
lemma PartiteHypergraph.isPartiteSubset_of_isNClique {h k m : ℕ} {α : Type*}
    {G : PartiteHypergraph h k α} (hh : 2 ≤ h) (hm : h ≤ m) {S : Finset (Fin k × α)}
    (hS : UniformHypergraph.IsNClique G.toUniformHypergraph m S) : IsPartiteSubset S := by
  classical
  intro u hu v hv h1
  by_contra hne
  obtain ⟨e, heS, hecard, hue, hve⟩ := exists_pair_subset hh hS.1 hm hu hv hne
  exact hne (G.partite e (hS.2 e heS hecard) u hue v hve h1)

/-- When `2 ≤ h ≤ k`, `UniformHypergraph.IsNClique G.toUniformHypergraph k S` is equivalent to
`G.IsPartiteClique S`. -/
lemma PartiteHypergraph.isNClique_iff_isPartiteClique {h k : ℕ} {α : Type*}
    {G : PartiteHypergraph h k α} (hh : 2 ≤ h) (hk : h ≤ k) {S : Finset (Fin k × α)} :
    UniformHypergraph.IsNClique G.toUniformHypergraph k S ↔ G.IsPartiteClique S :=
  ⟨fun hS ↦ ⟨G.isPartiteSubset_of_isNClique hh hk hS, hS⟩, fun hS ↦ hS.2⟩

/-- When `2 ≤ h ≤ k`, `UniformHypergraph.HasClique G.toUniformHypergraph k` is equivalent to
`G.HasPartiteClique`. -/
lemma PartiteHypergraph.hasClique_iff_hasPartiteClique {h k : ℕ} {α : Type*}
    {G : PartiteHypergraph h k α} (hh : 2 ≤ h) (hk : h ≤ k) :
    UniformHypergraph.HasClique G.toUniformHypergraph k ↔ G.HasPartiteClique :=
  exists_congr fun _ ↦ G.isNClique_iff_isPartiteClique hh hk

/-- A **partite independent set** of `G : PartiteHypergraph h k α` is a partite `k`-element
subset (one vertex per part) that contains no hyperedge of `G`. -/
@[expose] def PartiteHypergraph.IsPartiteIndependentSet {h k : ℕ} {α : Type*}
    (G : PartiteHypergraph h k α) (S : Finset (Fin k × α)) : Prop :=
  S.card = k ∧ IsPartiteSubset S ∧ UniformHypergraph.IsIndependentSet G.toUniformHypergraph S

/-- Characterization of `G.IsPartiteIndependentSet S`. -/
lemma PartiteHypergraph.isPartiteIndependentSet_iff {h k : ℕ} {α : Type*}
    {G : PartiteHypergraph h k α} {S : Finset (Fin k × α)} :
    G.IsPartiteIndependentSet S ↔
      S.card = k ∧ IsPartiteSubset S ∧
        UniformHypergraph.IsIndependentSet G.toUniformHypergraph S := by rfl

/-- The **partite complement** `G.compl` of a balanced `k`-partite `h`-uniform hypergraph `G`,
whose edges are all `h`-element partite subsets of `Fin k × α` not in `G.edges`. -/
def PartiteHypergraph.compl {h k : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (G : PartiteHypergraph h k α) : PartiteHypergraph h k α where
  edges := (Finset.univ.powersetCard h).filter fun e ↦ IsPartiteSubset e ∧ e ∉ G.edges
  edge_card _e he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
  partite _e he := (Finset.mem_filter.mp he).2.1

/-- Membership characterization for `(G.compl).edges`. -/
lemma PartiteHypergraph.mem_compl_edges_iff {h k : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] {G : PartiteHypergraph h k α} {e : Finset (Fin k × α)} :
    e ∈ G.compl.edges ↔ e.card = h ∧ IsPartiteSubset e ∧ e ∉ G.edges := by
  simp only [PartiteHypergraph.compl, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_univ, true_and]

/-- Partite complement is an involution: `G.compl.compl = G`. -/
@[simp, grind =] lemma PartiteHypergraph.compl_compl {h k : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (G : PartiteHypergraph h k α) : G.compl.compl = G := by
  ext e
  rw [PartiteHypergraph.mem_compl_edges_iff, PartiteHypergraph.mem_compl_edges_iff]
  exact ⟨fun ⟨hcard, hp, hnot⟩ ↦ by_contra fun hnotG ↦ hnot ⟨hcard, hp, hnotG⟩,
    fun he ↦ ⟨G.edge_card e he, G.partite e he, fun h ↦ h.2.2 he⟩⟩

/-- A partite `k`-element subset `S` is a `k`-clique of `G` if and only if it is a partite
independent set of `G.compl`. -/
theorem PartiteHypergraph.isPartiteClique_iff_compl_isPartiteIndependentSet {h k : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] {G : PartiteHypergraph h k α} {S : Finset (Fin k × α)} :
    G.IsPartiteClique S ↔ G.compl.IsPartiteIndependentSet S := by
  rw [PartiteHypergraph.isPartiteClique_iff, UniformHypergraph.isNClique_iff,
    PartiteHypergraph.isPartiteIndependentSet_iff, UniformHypergraph.isIndependentSet_iff]
  refine ⟨fun ⟨hp, hcard, hclq⟩ ↦ ⟨hcard, hp, fun e heS heh hecompl ↦
      (PartiteHypergraph.mem_compl_edges_iff.mp hecompl).2.2 (hclq e heS heh)⟩,
    fun ⟨hcard, hp, hind⟩ ↦ ⟨hp, hcard, fun e heS heh ↦ by_contra fun heG ↦
      hind e heS heh (PartiteHypergraph.mem_compl_edges_iff.mpr ⟨heh, hp.subset heS, heG⟩)⟩⟩

/-- For any `S` with one vertex per part, `S` is a `k`-clique in `G` if and only if `S` is a
partite independent set in `G.compl`. -/
theorem PartiteHypergraph.isNClique_iff_compl_isPartiteIndependentSet {h k : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] {G : PartiteHypergraph h k α} {S : Finset (Fin k × α)}
    (hS_part : IsPartiteSubset S) :
    UniformHypergraph.IsNClique G.toUniformHypergraph k S ↔ G.compl.IsPartiteIndependentSet S := by
  rw [← G.isPartiteClique_iff_compl_isPartiteIndependentSet, PartiteHypergraph.isPartiteClique_iff]
  exact ⟨fun h ↦ ⟨hS_part, h⟩, fun h ↦ h.2⟩

/-- A balanced `k`-partite `h`-uniform hypergraph `G` is **`(s, lam)`-regular** if every partite
`s`-element vertex subset `S` has codegree `lam` in `G`. -/
@[expose] def PartiteHypergraph.IsPartiteRegular {h k : ℕ} {α : Type*} [DecidableEq α]
    (G : PartiteHypergraph h k α) (s lam : ℕ) : Prop :=
  ∀ S : Finset (Fin k × α), S.card = s → IsPartiteSubset S → G.toUniformHypergraph.codegree S = lam

/-- Characterization of `G.IsPartiteRegular s lam`. -/
lemma PartiteHypergraph.isPartiteRegular_iff {h k : ℕ} {α : Type*} [DecidableEq α]
    {G : PartiteHypergraph h k α} {s lam : ℕ} :
    G.IsPartiteRegular s lam ↔ ∀ S : Finset (Fin k × α),
      S.card = s → IsPartiteSubset S → G.toUniformHypergraph.codegree S = lam := by rfl

/-- A `k`-partite `h`-uniform hypergraph `G` is **`lam`-regular** (`G.IsRegular lam`) if it is
`(h - 1, lam)`-regular. -/
@[expose] def PartiteHypergraph.IsRegular {h k : ℕ} {α : Type*} [DecidableEq α]
    (G : PartiteHypergraph h k α) (lam : ℕ) : Prop :=
  G.IsPartiteRegular (h - 1) lam

/-- Characterization of `G.IsRegular lam`. -/
lemma PartiteHypergraph.isRegular_iff {h k : ℕ} {α : Type*} [DecidableEq α]
    {G : PartiteHypergraph h k α} {lam : ℕ} :
    G.IsRegular lam ↔ G.IsPartiteRegular (h - 1) lam := by rfl

/-! ### Double Counting for Regularity Monotonicity and Complement Regularity -/

private lemma card_partite_extensions {k s' s : ℕ} {α : Type*} [Fintype α]
    (hs : s' ≤ s) {S' : Finset (Fin k × α)} (hS'card : S'.card = s')
    (hS'part : IsPartiteSubset S') :
    #(@Finset.filter (Finset (Fin k × α))
      (fun S ↦ S' ⊆ S ∧ S.card = s ∧ IsPartiteSubset S) (Classical.decPred _) Finset.univ) =
      (k - s').choose (s - s') * (Fintype.card α) ^ (s - s') := by
  classical
  let extSets : Finset (Finset (Fin k × α)) :=
    @Finset.filter (Finset (Fin k × α))
      (fun S ↦ S' ⊆ S ∧ S.card = s ∧ IsPartiteSubset S) (Classical.decPred _) Finset.univ
  let P' : Finset (Fin k) := S'.image Prod.fst
  have hP'card : P'.card = s' := hS'part.card_image_fst.trans hS'card
  let pairs : Finset (Σ I : Finset (Fin k), (I → α)) :=
    ((Finset.univ \ P').powersetCard (s - s')).sigma fun I ↦
      Fintype.piFinset fun _ : I ↦ (Finset.univ : Finset α)
  have hpairs_card : pairs.card = (k - s').choose (s - s') * (Fintype.card α) ^ (s - s') := by
    rw [Finset.card_sigma]
    have hterm : ∀ I ∈ (Finset.univ \ P').powersetCard (s - s'),
        (Fintype.piFinset fun _ : I ↦ (Finset.univ : Finset α)).card =
          (Fintype.card α) ^ (s - s') := fun I hI ↦ by
      rw [Fintype.card_piFinset, Finset.prod_const]
      simp [(Finset.mem_powersetCard.mp hI).2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (Finset.subset_univ P'), Finset.card_univ, Fintype.card_fin,
      hP'card]
  have hdisj_attach : ∀ {I : Finset (Fin k)} (hI : I ⊆ Finset.univ \ P') (f : I → α),
      Disjoint S' (I.attach.image fun i ↦ (i.1, f i)) := fun hI f ↦
    Finset.disjoint_left.mpr fun x hxS' hxT ↦ by
      rcases Finset.mem_image.mp hxT with ⟨i, _, hEq⟩
      exact (Finset.mem_sdiff.mp (hI (hEq ▸ i.2))).2 (Finset.mem_image_of_mem Prod.fst hxS')
  have hfst_attach : ∀ (I : Finset (Fin k)) (f : I → α),
      (I.attach.image fun i ↦ (i.1, f i)).image Prod.fst = I := fun I f ↦ by
    ext i
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨_, ⟨j, hj, rfl⟩, hji⟩ ↦ hji ▸ hj, fun hi ↦ ⟨(i, f ⟨i, hi⟩), ⟨i, hi, rfl⟩, rfl⟩⟩
  rw [← hpairs_card]
  symm
  change pairs.card = extSets.card
  refine Finset.card_bij (fun p _ ↦ S' ∪ p.1.attach.image fun i ↦ (i.1, p.2 i)) ?_ ?_ ?_
  · rintro ⟨I, f⟩ hp
    rcases Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp).1 with ⟨hIsub, hIcard⟩
    have hTcard : (I.attach.image fun i ↦ (i.1, f i)).card = s - s' := by
      rw [Finset.card_image_of_injective _ fun i₁ i₂ h ↦ Subtype.ext (congrArg Prod.fst h)]
      simpa using hIcard
    refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_univ _, Finset.subset_union_left, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint (hdisj_attach hIsub f), hS'card, hTcard]
      omega
    · intro u hu v hv huv
      rcases Finset.mem_union.mp hu with huS' | huT <;>
        rcases Finset.mem_union.mp hv with hvS' | hvT
      · exact hS'part u huS' v hvS' huv
      · rcases Finset.mem_image.mp hvT with ⟨i, _, rfl⟩
        change u.1 = i.1 at huv
        exact absurd (by rw [← huv]; exact Finset.mem_image_of_mem Prod.fst huS')
          (Finset.mem_sdiff.mp (hIsub i.2)).2
      · rcases Finset.mem_image.mp huT with ⟨i, _, rfl⟩
        change i.1 = v.1 at huv
        exact absurd (by rw [huv]; exact Finset.mem_image_of_mem Prod.fst hvS')
          (Finset.mem_sdiff.mp (hIsub i.2)).2
      · rcases Finset.mem_image.mp huT with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.mp hvT with ⟨i₂, _, rfl⟩
        rw [show i₁ = i₂ from Subtype.ext huv]
  · rintro ⟨I₁, f₁⟩ hp₁ ⟨I₂, f₂⟩ hp₂ hEq
    have hI₁ := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp₁).1).1
    have hI₂ := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp₂).1).1
    have hTEq : (I₁.attach.image fun i ↦ (i.1, f₁ i)) =
        I₂.attach.image fun i ↦ (i.1, f₂ i) := by
      have h' := congrArg (· \ S') hEq
      change (S' ∪ I₁.attach.image fun i ↦ (i.1, f₁ i)) \ S' =
        (S' ∪ I₂.attach.image fun i ↦ (i.1, f₂ i)) \ S' at h'
      rwa [Finset.union_sdiff_cancel_left (hdisj_attach hI₁ f₁),
        Finset.union_sdiff_cancel_left (hdisj_attach hI₂ f₂)] at h'
    have hIEq : I₁ = I₂ := by
      have hfst := congrArg (Finset.image Prod.fst) hTEq
      rwa [hfst_attach, hfst_attach] at hfst
    subst hIEq
    congr 1
    funext i
    have hmem : (i.1, f₁ i) ∈ I₁.attach.image fun i ↦ (i.1, f₂ i) := by
      rw [← hTEq]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_attach _ _, rfl⟩
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    rw [show j = i from Subtype.ext (congrArg Prod.fst hj)] at hj
    exact (congrArg Prod.snd hj).symm
  · intro S hS
    rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hS with ⟨_, hS'S, hScard, hSpart⟩
    let T := S \ S'
    let I := T.image Prod.fst
    have hIsub : I ⊆ Finset.univ \ P' := fun i hi ↦ by
      rcases Finset.mem_image.mp hi with ⟨x, hxT, rfl⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxP' ↦ ?_⟩
      rcases Finset.mem_image.mp hxP' with ⟨y, hyS', hy1⟩
      exact (Finset.mem_sdiff.mp hxT).2
        ((hSpart x (Finset.mem_sdiff.mp hxT).1 y (hS'S hyS') hy1.symm) ▸ hyS')
    have hTpart : IsPartiteSubset T := hSpart.subset Finset.sdiff_subset
    have hIcard : I.card = s - s' := by
      rw [Finset.card_image_of_injOn hTpart, Finset.card_sdiff_of_subset hS'S, hScard, hS'card]
    have hpick : ∀ i : I, ∃ a : α, (i.1, a) ∈ T := fun i ↦ by
      rcases Finset.mem_image.mp i.2 with ⟨x, hxT, hxi⟩
      exact ⟨x.2, by simpa [← hxi] using hxT⟩
    refine ⟨⟨I, fun i ↦ (hpick i).choose⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hIsub, hIcard⟩,
        Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_univ _⟩, ?_⟩
    ext x
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    refine ⟨fun hx ↦ hx.elim (hS'S ·) fun ⟨i, hi, hEq⟩ ↦ hEq ▸
        Finset.sdiff_subset (hpick ⟨i, hi⟩).choose_spec,
      fun hxS ↦ by_cases (fun hxS' : x ∈ S' ↦ Or.inl hxS') fun hxS' ↦ Or.inr ?_⟩
    have hxT : x ∈ T := Finset.mem_sdiff.mpr ⟨hxS, hxS'⟩
    have hxI : x.1 ∈ I := Finset.mem_image_of_mem Prod.fst hxT
    exact ⟨x.1, hxI, hTpart _ (hpick ⟨x.1, hxI⟩).choose_spec x hxT rfl⟩

/-- Downward propagation of `(s, lam)`-regularity over any finite part type `α`. -/
theorem PartiteHypergraph.IsPartiteRegular.mono_le_fintype {h k s s' lam : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] {G : PartiteHypergraph h k α} (hs' : s' ≤ s) (hs : s < h)
    (hk : h ≤ k) (hG : G.IsPartiteRegular s lam) :
    (h - s').choose (s - s') ∣
        lam * (k - s').choose (s - s') * (Fintype.card α) ^ (s - s') ∧
      G.IsPartiteRegular s'
        (lam * (k - s').choose (s - s') * (Fintype.card α) ^ (s - s') /
          (h - s').choose (s - s')) := by
  classical
  have hpos_binom : 0 < (h - s').choose (s - s') := Nat.choose_pos (by omega)
  have hdouble : ∀ S' : Finset (Fin k × α), S'.card = s' → IsPartiteSubset S' →
      G.toUniformHypergraph.codegree S' * (h - s').choose (s - s') =
        lam * (k - s').choose (s - s') * (Fintype.card α) ^ (s - s') := by
    intro S' hS'card hS'part
    let extSets : Finset (Finset (Fin k × α)) :=
      @Finset.filter (Finset (Fin k × α))
        (fun S ↦ S' ⊆ S ∧ S.card = s ∧ IsPartiteSubset S) (Classical.decPred _) Finset.univ
    let edgesS' := G.edges.filter (S' ⊆ ·)
    have hcount_edges : ∑ e ∈ edgesS', #(extSets.filter (· ⊆ e)) =
        G.toUniformHypergraph.codegree S' * (h - s').choose (s - s') := by
      have hterm : ∀ e ∈ edgesS', #(extSets.filter (· ⊆ e)) = (h - s').choose (s - s') := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heG, hS'e⟩
        have hbij : #(extSets.filter (· ⊆ e)) = #((e \ S').powersetCard (s - s')) :=
          Finset.card_bij (fun S _ ↦ S \ S')
            (fun S hS ↦ by
              rcases Finset.mem_filter.mp hS with ⟨hSext, hSe⟩
              rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hSext with
                ⟨_, hS'S, hScard, _⟩
              exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hSe Subset.rfl, by
                rw [Finset.card_sdiff_of_subset hS'S, hScard, hS'card]⟩)
            (fun S₁ hS₁ S₂ hS₂ hEq ↦ by
              have h₁ := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp
                (Finset.mem_filter.mp hS₁).1).2.1
              have h₂ := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp
                (Finset.mem_filter.mp hS₂).1).2.1
              rw [← Finset.union_sdiff_of_subset h₁, ← Finset.union_sdiff_of_subset h₂, hEq])
            (fun R hR ↦ by
              rcases Finset.mem_powersetCard.mp hR with ⟨hRsub, hRcard⟩
              have hdisj : Disjoint S' R := Disjoint.mono_right hRsub disjoint_sdiff_self_right
              have hsub_e : S' ∪ R ⊆ e := Finset.union_subset hS'e (hRsub.trans Finset.sdiff_subset)
              refine ⟨S' ∪ R, Finset.mem_filter.mpr
                ⟨(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _,
                  Finset.subset_union_left, ?_, IsPartiteSubset.subset (G.partite e heG) hsub_e⟩,
                  hsub_e⟩, Finset.union_sdiff_cancel_left hdisj⟩
              rw [Finset.card_union_of_disjoint hdisj, hS'card, hRcard]
              omega)
        rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hS'e, G.edge_card e heG,
          hS'card]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
        TauCeti.UniformHypergraph.codegree_def]
    have hcount_sets : ∑ S ∈ extSets, #(edgesS'.filter (S ⊆ ·)) =
        lam * (k - s').choose (s - s') * (Fintype.card α) ^ (s - s') := by
      have hterm : ∀ S ∈ extSets, #(edgesS'.filter (S ⊆ ·)) = lam := fun S hS ↦ by
        rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hS with
          ⟨_, hS'S, hScard, hSpart⟩
        have heq : edgesS'.filter (S ⊆ ·) = G.edges.filter (S ⊆ ·) := by
          ext e
          simp only [edgesS', Finset.mem_filter]
          exact ⟨fun ⟨⟨he, _⟩, hSe⟩ ↦ ⟨he, hSe⟩, fun ⟨he, hSe⟩ ↦ ⟨⟨he, hS'S.trans hSe⟩, hSe⟩⟩
        rw [heq, ← TauCeti.UniformHypergraph.codegree_def]
        exact hG S hScard hSpart
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
        card_partite_extensions hs' hS'card hS'part, mul_comm, mul_assoc]
    have hswap : ∑ e ∈ edgesS', #(extSets.filter (· ⊆ e)) =
        ∑ S ∈ extSets, #(edgesS'.filter (S ⊆ ·)) := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    rw [← hcount_edges, hswap, hcount_sets]
  have hdiv : (h - s').choose (s - s') ∣
      lam * (k - s').choose (s - s') * (Fintype.card α) ^ (s - s') := by
    by_cases hα : IsEmpty α
    · by_cases hsEq : s' = s
      · subst hsEq; simp
      · rw [Fintype.card_eq_zero, zero_pow (by omega), mul_zero]
        exact dvd_zero _
    · rw [not_isEmpty_iff] at hα
      obtain ⟨a₀⟩ := hα
      let S₀ := (Finset.univ.filter fun i : Fin k ↦ i.1 < s').image fun i ↦ (i, a₀)
      have hS₀card : S₀.card = s' := by
        rw [Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.fst h]
        have hbij : (Finset.univ.filter fun i : Fin k ↦ i.1 < s') =
            (Finset.range s').attach.map ⟨fun x ↦ ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩,
              fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun hi ↦ ⟨i.1, hi, Fin.ext rfl⟩, fun ⟨_, hm, hEq⟩ ↦ hEq ▸ hm⟩
        rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
      have hS₀part : IsPartiteSubset S₀ := fun _ hu _ hv h1 ↦ by
        rcases Finset.mem_image.mp hu with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨_, _, rfl⟩
        exact congrArg (·, a₀) h1
      exact ⟨G.toUniformHypergraph.codegree S₀,
        (hdouble S₀ hS₀card hS₀part).symm.trans (mul_comm _ _)⟩
  exact ⟨hdiv, fun S' hS'card hS'part ↦
    Nat.eq_div_of_mul_eq_left hpos_binom.ne' (hdouble S' hS'card hS'part)⟩

/-- Downward propagation of `(s, lam)`-regularity on `Fin k × Fin n`: if `G` is `(s, lam)`-regular
and `s' ≤ s < h ≤ k`, then `(h - s').choose (s - s')` divides
`lam * (k - s').choose (s - s') * n ^ (s - s')` and `G` is
`(s', lam * (k - s').choose (s - s') * n ^ (s - s') / (h - s').choose (s - s'))`-regular. -/
theorem PartiteHypergraph.IsPartiteRegular.mono_le {h k n s s' lam : ℕ}
    {G : PartiteHypergraph h k (Fin n)} (hs' : s' ≤ s) (hs : s < h) (hk : h ≤ k)
    (hG : G.IsPartiteRegular s lam) :
    (h - s').choose (s - s') ∣ lam * (k - s').choose (s - s') * n ^ (s - s') ∧
      G.IsPartiteRegular s'
        (lam * (k - s').choose (s - s') * n ^ (s - s') / (h - s').choose (s - s')) := by
  simpa [Fintype.card_fin] using hG.mono_le_fintype hs' hs hk

/-- Codegree sum identity for a partite `(h - 1)`-subset in `G` and its partite complement
`G.compl` over any finite part type `α`. -/
lemma PartiteHypergraph.codegree_add_compl_codegree_fintype {h k : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (G : PartiteHypergraph h k α) (hh : 1 ≤ h)
    {S : Finset (Fin k × α)} (hScard : S.card = h - 1) (hSpart : IsPartiteSubset S) :
    G.toUniformHypergraph.codegree S + G.compl.toUniformHypergraph.codegree S =
      (k - (h - 1)) * Fintype.card α := by
  classical
  let allExt : Finset (Finset (Fin k × α)) := @Finset.filter (Finset (Fin k × α))
    (fun e ↦ S ⊆ e ∧ e.card = h ∧ IsPartiteSubset e) (Classical.decPred _) Finset.univ
  have hpart_all : allExt.card = (k - (h - 1)) * Fintype.card α := by
    have h1 := card_partite_extensions (α := α) (s' := h - 1) (s := h) (by omega) hScard hSpart
    have hh1 : h - (h - 1) = 1 := by omega
    simpa [allExt, hh1, Nat.choose_one_right, pow_one] using h1
  have hunion : allExt = G.edges.filter (S ⊆ ·) ∪ G.compl.edges.filter (S ⊆ ·) := by
    ext e
    simp only [allExt, Finset.mem_union, Finset.mem_filter,
      @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_univ, true_and,
      PartiteHypergraph.mem_compl_edges_iff]
    exact ⟨fun ⟨hSe, heh, hep⟩ ↦ by_cases (fun h : e ∈ G.edges ↦ Or.inl ⟨h, hSe⟩) fun h ↦
        Or.inr ⟨⟨heh, hep, h⟩, hSe⟩,
      fun h ↦ h.elim (fun ⟨heG, hSe⟩ ↦ ⟨hSe, G.edge_card e heG, G.partite e heG⟩)
        (fun ⟨⟨heh, hep, _⟩, hSe⟩ ↦ ⟨hSe, heh, hep⟩)⟩
  have hdisj : Disjoint (G.edges.filter (S ⊆ ·)) (G.compl.edges.filter (S ⊆ ·)) :=
    Finset.disjoint_left.mpr fun _ he₁ he₂ ↦
      (PartiteHypergraph.mem_compl_edges_iff.mp (Finset.mem_filter.mp he₂).1).2.2
        (Finset.mem_filter.mp he₁).1
  rwa [TauCeti.UniformHypergraph.codegree_def, TauCeti.UniformHypergraph.codegree_def,
    ← Finset.card_union_of_disjoint hdisj, ← hunion]

/-- Partite complement regularity over any finite part type `α`. -/
theorem PartiteHypergraph.IsPartiteRegular.compl_fintype {h k mu : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] {G : PartiteHypergraph h k α} (hh : 2 ≤ h) (hk : h < k)
    (hG : G.IsRegular mu) :
    G.compl.IsRegular ((k - h + 1) * Fintype.card α - mu) := fun S hScard hSpart ↦ by
  have hsum := G.codegree_add_compl_codegree_fintype (by omega) hScard hSpart
  have hGcodeg : G.toUniformHypergraph.codegree S = mu := hG S hScard hSpart
  have hkh : k - (h - 1) = k - h + 1 := by omega
  rw [hGcodeg, hkh] at hsum
  omega

/-- Partite complement regularity and clique–independent-set duality on `Fin k × Fin n`: for
`2 ≤ h < k`, if `G` is `mu`-regular, then `G.compl` is `((k - h + 1) * n - mu)`-regular, and any
partite `k`-element subset `S` is a `k`-clique in `G` if and only if `S` is a partite independent
set in `G.compl`. -/
theorem PartiteHypergraph.IsPartiteRegular.compl {h k n mu : ℕ}
    {G : PartiteHypergraph h k (Fin n)} (hh : 2 ≤ h) (hk : h < k) (hG : G.IsRegular mu) :
    G.compl.IsRegular ((k - h + 1) * n - mu) ∧
      ∀ S : Finset (Fin k × Fin n), S.card = k → IsPartiteSubset S →
        (UniformHypergraph.IsNClique G.toUniformHypergraph k S ↔
          G.compl.IsPartiteIndependentSet S) :=
  ⟨by simpa [Fintype.card_fin] using PartiteHypergraph.IsPartiteRegular.compl_fintype hh hk hG,
   fun _ _ hSpart ↦ G.isNClique_iff_compl_isPartiteIndependentSet hSpart⟩

end PartiteHypergraph

/-! ### Private Non-Vacuity Witness -/

example :
    let K := (PartiteHypergraph.empty 2 3 (Fin 2)).compl
    K.IsRegular 4 ∧ K.IsPartiteRegular 0 12 := by
  have hEmpty : (PartiteHypergraph.empty 2 3 (Fin 2)).IsRegular 0 := fun _ _ _ ↦ by
    simp [TauCeti.UniformHypergraph.codegree_def]
  have hCompl := (PartiteHypergraph.IsPartiteRegular.compl (by decide) (by decide) hEmpty).1
  have hMono := hCompl.mono_le (s' := 0) (by decide) (by decide) (by decide)
  exact ⟨by simpa using hCompl, by simpa using hMono.2⟩

end PaperLib
