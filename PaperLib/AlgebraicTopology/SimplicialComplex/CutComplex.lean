module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.AlgebraicTopology.SimplicialComplex.Basic

import Mathlib.Tactic.FinCases

/-!
# Total Cut Complexes and Cut Complexes of Simple Graphs

This module defines the `k`-total cut complex `SimpleGraph.totalCutComplex G k` and the `k`-cut
complex `SimpleGraph.cutComplex G k` of an arbitrary simple graph `G : SimpleGraph V` on a
universe-polymorphic vertex type `V`, establishes their basic lattice, monotonicity,
isomorphism-invariance, and facet properties, proves the identification
`G.totalCutComplex 2 = G.cutComplex 2`, develops the element-matching characterization on
`G.totalCutComplex 2`, and supplies concrete non-vacuity and separation witnesses on `Fin 3`,
`Fin 4`, and `Fin 5`.

For a simple graph `G` on vertex type `V` and a natural number `k`, a nonempty finite vertex
subset `σ : Finset V` is a face of `G.totalCutComplex k` when `V \ σ` contains an independent
set `U` of cardinality `k`, and a face of `G.cutComplex k` when `V \ σ` contains a `k`-element
subset `U` whose induced subgraph `G.induce (U : Set V)` is disconnected.

## Main declarations

- `SimpleGraph.totalCutComplex`, `SimpleGraph.totalCutComplex_def`,
  `SimpleGraph.mem_totalCutComplex_iff`, `SimpleGraph.mem_totalCutComplex_two_iff`:
  the `k`-total cut precomplex and its membership criteria.
- `SimpleGraph.cutComplex`, `SimpleGraph.cutComplex_def`, `SimpleGraph.mem_cutComplex_iff`,
  `SimpleGraph.totalCutComplex_le_cutComplex`, `SimpleGraph.totalCutComplex_two_eq_cutComplex`:
  the `k`-cut precomplex, comparison with `totalCutComplex`, and equality at `k = 2`.
- `SimpleGraph.totalCutComplex_zero`, `SimpleGraph.totalCutComplex_anti`,
  `SimpleGraph.totalCutComplex_mono_graph`, `SimpleGraph.totalCutComplex_top_eq_bot`,
  `SimpleGraph.mem_totalCutComplex_bot_iff`, `SimpleGraph.totalCutComplex_eq_bot_of_lt`:
  boundary values at `k = 0`, antitonicity in `k` and in `G`, and vanishing on complete or
  small vertex sets.
- `SimpleGraph.mem_totalCutComplex_two_iff_compl`,
  `SimpleGraph.notMem_totalCutComplex_two_iff_isClique_compl`,
  `SimpleGraph.isFacet_totalCutComplex_iff`, `SimpleGraph.isFacet_totalCutComplex_two_iff`:
  finite-complement clique duality at `k = 2` and exact facet characterizations.
- `SimpleGraph.Iso.totalCutComplex_map`, `SimpleGraph.Iso.cutComplex_map`:
  functorial invariance under simple graph isomorphisms.
- `SimpleGraph.TwoCutUnmatched`, `SimpleGraph.twoCutUnmatched_def`,
  `SimpleGraph.twoCutUnmatched_iff_forall_compl`,
  `SimpleGraph.TwoCutUnmatched.insert_of_mem`, `SimpleGraph.TwoCutUnmatched.erase_of_adj`:
  the unmatched-vertex predicate and discrete Morse matching stability for `G.totalCutComplex 2`.
- `SimpleGraph.pathGraphThree`, `SimpleGraph.fiveVertexFourFacetGraph`:
  concrete `Fin 3`, `Fin 4`, and `Fin 5` non-vacuity, facet-count, and separation witnesses.
-/

@[expose] public section

namespace SimpleGraph

private lemma isIndepSet_pair_of_not_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (hnab : ¬ G.Adj u v) : G.IsIndepSet (({u, v} : Finset V) : Set V) := by
  intro x hx y hy hxy
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hxy rfl).elim
  · exact hnab
  · exact fun h ↦ hnab h.symm
  · exact (hxy rfl).elim

section Definitions

variable {V : Type*}

/-- The `k`-total cut complex of a simple graph `G`: a nonempty finite set `σ` of vertices is a
face if and only if there exists a `k`-element independent set `U` of `G` disjoint from `σ`. -/
def totalCutComplex (G : SimpleGraph V) (k : ℕ) : PreAbstractSimplicialComplex V where
  faces := {σ : Finset V | σ.Nonempty ∧
    ∃ U : Finset V, Disjoint σ U ∧ U.card = k ∧ G.IsIndepSet (U : Set V)}
  isRelLowerSet_faces := fun _ ⟨hσ, U, hdis, hcard, hind⟩ ↦
    ⟨hσ, fun _ hτσ hτ ↦ ⟨hτ, U, Disjoint.mono_left hτσ hdis, hcard, hind⟩⟩

/-- Definitional expansion of `SimpleGraph.totalCutComplex`. -/
theorem totalCutComplex_def (G : SimpleGraph V) (k : ℕ) :
    (G.totalCutComplex k).faces = {σ : Finset V | σ.Nonempty ∧
      ∃ U : Finset V, Disjoint σ U ∧ U.card = k ∧ G.IsIndepSet (U : Set V)} :=
  rfl

/-- Membership characterization for `G.totalCutComplex k`. -/
@[simp, grind =]
theorem mem_totalCutComplex_iff {G : SimpleGraph V} {k : ℕ} {σ : Finset V} :
    σ ∈ G.totalCutComplex k ↔
      σ.Nonempty ∧ ∃ U : Finset V, Disjoint σ U ∧ U.card = k ∧ G.IsIndepSet (U : Set V) :=
  Iff.rfl

/-- At `k = 2`, a nonempty finite set `σ` belongs to `G.totalCutComplex 2` if and only if there
exist two distinct non-adjacent vertices `u, v ∉ σ`. -/
theorem mem_totalCutComplex_two_iff {G : SimpleGraph V} {σ : Finset V} :
    σ ∈ G.totalCutComplex 2 ↔
      σ.Nonempty ∧ ∃ u v : V, u ∉ σ ∧ v ∉ σ ∧ u ≠ v ∧ ¬ G.Adj u v := by
  classical
  rw [mem_totalCutComplex_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨U, hdis, hcard, hind⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
    exact ⟨u, v, Finset.disjoint_right.mp hdis (by simp),
      Finset.disjoint_right.mp hdis (by simp), huv, hind (by simp) (by simp) huv⟩
  · rintro ⟨u, v, hu, hv, huv, hnab⟩
    refine ⟨{u, v}, Finset.disjoint_right.mpr fun x hx ↦ ?_,
      Finset.card_pair huv, isIndepSet_pair_of_not_adj hnab⟩
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hu
    · exact Finset.mem_singleton.mp hx' ▸ hv

/-- The `k`-cut complex of a simple graph `G`: a nonempty finite set `σ` of vertices is a face if
and only if there exists a `k`-element subset `U` disjoint from `σ` whose induced subgraph
`G.induce (U : Set V)` is not connected. -/
def cutComplex (G : SimpleGraph V) (k : ℕ) : PreAbstractSimplicialComplex V where
  faces := {σ : Finset V | σ.Nonempty ∧
    ∃ U : Finset V, Disjoint σ U ∧ U.card = k ∧ ¬ (G.induce (U : Set V)).Connected}
  isRelLowerSet_faces := fun _ ⟨hσ, U, hdis, hcard, hconn⟩ ↦
    ⟨hσ, fun _ hτσ hτ ↦ ⟨hτ, U, Disjoint.mono_left hτσ hdis, hcard, hconn⟩⟩

/-- Definitional expansion of `SimpleGraph.cutComplex`. -/
theorem cutComplex_def (G : SimpleGraph V) (k : ℕ) :
    (G.cutComplex k).faces = {σ : Finset V | σ.Nonempty ∧
      ∃ U : Finset V, Disjoint σ U ∧ U.card = k ∧ ¬ (G.induce (U : Set V)).Connected} :=
  rfl

/-- Membership characterization for `G.cutComplex k`. -/
@[simp, grind =]
theorem mem_cutComplex_iff {G : SimpleGraph V} {k : ℕ} {σ : Finset V} :
    σ ∈ G.cutComplex k ↔
      σ.Nonempty ∧ ∃ U : Finset V, Disjoint σ U ∧ U.card = k ∧ ¬ (G.induce (U : Set V)).Connected :=
  Iff.rfl

/-- For every `k ≥ 2`, the `k`-total cut complex is a subcomplex of the `k`-cut complex, because
any independent set of cardinality at least `2` induces a discrete nontrivial graph. -/
theorem totalCutComplex_le_cutComplex (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) :
    G.totalCutComplex k ≤ G.cutComplex k := by
  intro σ hσ
  obtain ⟨hσne, U, hdis, hcard, hind⟩ := mem_totalCutComplex_iff.mp hσ
  refine mem_cutComplex_iff.mpr ⟨hσne, U, hdis, hcard, ?_⟩
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
  have hnt : Nontrivial (U : Set V) := ⟨⟨⟨u, hu⟩, ⟨v, hv⟩, by simpa using huv⟩⟩
  have hbot : G.induce (U : Set V) = ⊥ := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [comap_adj, Function.Embedding.coe_subtype, bot_adj, iff_false]
    intro hxy
    exact hind hx hy hxy.ne hxy
  rw [hbot]
  exact not_connected_bot

/-- At `k = 2`, the `2`-total cut complex and the `2`-cut complex coincide: a `2`-element
induced subgraph is disconnected if and only if its two vertices are non-adjacent. -/
theorem totalCutComplex_two_eq_cutComplex (G : SimpleGraph V) :
    G.totalCutComplex 2 = G.cutComplex 2 := by
  classical
  refine le_antisymm (G.totalCutComplex_le_cutComplex le_rfl) fun σ hσ ↦ ?_
  obtain ⟨hσne, U, hdis, hcard, hnc⟩ := mem_cutComplex_iff.mp hσ
  refine mem_totalCutComplex_iff.mpr ⟨hσne, U, hdis, hcard, ?_⟩
  obtain ⟨u, v, huv, hU⟩ := Finset.card_eq_two.mp hcard
  intro x hx y hy hxy hadj
  apply hnc
  have hx' : x = u ∨ x = v := by
    have : x ∈ ({u, v} : Finset V) := hU ▸ Finset.mem_coe.mp hx
    simpa using this
  have hy' : y = u ∨ y = v := by
    have : y ∈ ({u, v} : Finset V) := hU ▸ Finset.mem_coe.mp hy
    simpa using this
  have hadj_uv : G.Adj u v := by
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact (hxy rfl).elim
    · exact hadj
    · exact hadj.symm
    · exact (hxy rfl).elim
  have huU : u ∈ (U : Set V) := Finset.mem_coe.mpr (hU ▸ by simp)
  have hvU : v ∈ (U : Set V) := Finset.mem_coe.mpr (hU ▸ by simp)
  have hadj_ind : (G.induce (U : Set V)).Adj ⟨u, huU⟩ ⟨v, hvU⟩ := hadj_uv
  have : Nonempty (U : Set V) := ⟨⟨u, huU⟩⟩
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
  have ha' : a = u ∨ a = v := by
    have : a ∈ ({u, v} : Finset V) := hU ▸ Finset.mem_coe.mp ha
    simpa using this
  have hb' : b = u ∨ b = v := by
    have : b ∈ ({u, v} : Finset V) := hU ▸ Finset.mem_coe.mp hb
    simpa using this
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
  · exact Reachable.rfl
  · exact hadj_ind.reachable
  · exact hadj_ind.symm.reachable
  · exact Reachable.rfl

end Definitions

section Properties

variable {V : Type*}

/-- At `k = 0`, every nonempty finite vertex set is a face of `G.totalCutComplex 0`. -/
@[simp]
theorem totalCutComplex_zero (G : SimpleGraph V) : G.totalCutComplex 0 = ⊤ := by
  refine SetLike.ext fun σ ↦ ?_
  simp only [mem_totalCutComplex_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ∅, Finset.disjoint_empty_right σ, Finset.card_empty, by simp⟩⟩

/-- The `k`-total cut complex is antitone in `k`: if `m ≤ n`, then
`G.totalCutComplex n ≤ G.totalCutComplex m`. -/
theorem totalCutComplex_anti (G : SimpleGraph V) : Antitone G.totalCutComplex := by
  intro m n hmn σ hσ
  obtain ⟨hσne, U, hdis, hcard, hind⟩ := mem_totalCutComplex_iff.mp hσ
  obtain ⟨U', hU'U, hU'card⟩ := Finset.exists_subset_card_eq (hcard ▸ hmn)
  exact mem_totalCutComplex_iff.mpr
    ⟨hσne, U', hdis.mono_right hU'U, hU'card, Set.Pairwise.mono (Finset.coe_subset.mpr hU'U) hind⟩

/-- Adding edges shrinks the `k`-total cut complex: if `G ≤ H`, then
`H.totalCutComplex k ≤ G.totalCutComplex k`. -/
theorem totalCutComplex_mono_graph {G H : SimpleGraph V} (hGH : G ≤ H) (k : ℕ) :
    H.totalCutComplex k ≤ G.totalCutComplex k := by
  intro σ hσ
  obtain ⟨hσne, U, hdis, hcard, hind⟩ := mem_totalCutComplex_iff.mp hσ
  exact mem_totalCutComplex_iff.mpr
    ⟨hσne, U, hdis, hcard, fun _ hx _ hy hne hadj ↦ hind hx hy hne (hGH hadj)⟩

/-- For every `k ≥ 2`, the `k`-total cut complex of the complete graph `⊤` is void (`⊥`). -/
theorem totalCutComplex_top_eq_bot {k : ℕ} (hk : 2 ≤ k) :
    (⊤ : SimpleGraph V).totalCutComplex k = ⊥ := by
  rw [eq_bot_iff]
  rintro σ ⟨-, U, -, hcard, hind⟩
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
  exact hind hu hv huv (by simp [huv])

/-- On the edgeless graph `⊥` over a finite vertex type, a finite set `σ` belongs to
`(⊥ : SimpleGraph V).totalCutComplex k` if and only if `σ` is nonempty and `k ≤ (σᶜ).card`. -/
theorem mem_totalCutComplex_bot_iff [Fintype V] [DecidableEq V] {k : ℕ} {σ : Finset V} :
    σ ∈ (⊥ : SimpleGraph V).totalCutComplex k ↔ σ.Nonempty ∧ k ≤ (σᶜ).card := by
  rw [mem_totalCutComplex_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨U, hdis, hcard, -⟩
    rw [← hcard]
    exact Finset.card_le_card (Finset.subset_compl_iff_disjoint_left.mpr hdis)
  · intro hk
    obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hk
    refine ⟨U, Finset.subset_compl_iff_disjoint_left.mp hUsub, hUcard, ?_⟩
    simp [Set.Pairwise]

/-- If `V` is finite and `Fintype.card V ≤ k`, then `G.totalCutComplex k = ⊥`. -/
theorem totalCutComplex_eq_bot_of_lt [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (h : Fintype.card V ≤ k) : G.totalCutComplex k = ⊥ := by
  classical
  rw [eq_bot_iff]
  rintro σ ⟨hσne, U, hdis, hcard, -⟩
  have h1 : 1 ≤ σ.card := Finset.card_pos.mpr hσne
  have h2 : (σ ∪ U).card ≤ Fintype.card V := Finset.card_le_univ (σ ∪ U)
  rw [Finset.card_union_of_disjoint hdis, hcard] at h2
  omega

/-- Over a finite vertex type, `σ` is a face of `G.totalCutComplex 2` if and only if `σ` is
nonempty and its finite complement `σᶜ` is not a clique of `G`. -/
theorem mem_totalCutComplex_two_iff_compl [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {σ : Finset V} :
    σ ∈ G.totalCutComplex 2 ↔ σ.Nonempty ∧ ¬ G.IsClique ((σᶜ : Finset V) : Set V) := by
  rw [mem_totalCutComplex_two_iff, not_isClique_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨u, v, hu, hv, huv, hnab⟩
    have hu' : u ∈ ((σᶜ : Finset V) : Set V) := Finset.mem_coe.mpr (Finset.mem_compl.mpr hu)
    have hv' : v ∈ ((σᶜ : Finset V) : Set V) := Finset.mem_coe.mpr (Finset.mem_compl.mpr hv)
    exact ⟨⟨u, hu'⟩, ⟨v, hv'⟩, by simpa using huv, hnab⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩, huv, hnab⟩
    refine ⟨u, v, Finset.mem_compl.mp (Finset.mem_coe.mp hu),
      Finset.mem_compl.mp (Finset.mem_coe.mp hv), by simpa using huv, hnab⟩

/-- For a nonempty finite vertex set `σ` in a finite graph `G`, `σ` fails to be a face of
`G.totalCutComplex 2` if and only if its finite complement `σᶜ` is a clique of `G`. -/
theorem notMem_totalCutComplex_two_iff_isClique_compl [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {σ : Finset V} (hσ : σ.Nonempty) :
    σ ∉ G.totalCutComplex 2 ↔ G.IsClique ((σᶜ : Finset V) : Set V) := by
  rw [mem_totalCutComplex_two_iff_compl, not_and, not_not]
  exact ⟨fun h ↦ h hσ, fun h _ ↦ h⟩

end Properties

section Facets

variable {V : Type*}

/-- Over a finite vertex type, a finite set `σ` is a facet of `G.totalCutComplex k` if and only if
`σ` is nonempty and its finite complement `σᶜ` is a `k`-element independent set of `G`. -/
theorem isFacet_totalCutComplex_iff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {σ : Finset V} :
    Maximal (· ∈ G.totalCutComplex k) σ ↔
      σ.Nonempty ∧ (σᶜ).card = k ∧ G.IsIndepSet ((σᶜ : Finset V) : Set V) := by
  constructor
  · rintro ⟨hσ, hmax⟩
    obtain ⟨hσne, U, hdis, hcard, hind⟩ := mem_totalCutComplex_iff.mp hσ
    have hUsub : U ⊆ σᶜ := Finset.subset_compl_iff_disjoint_left.mpr hdis
    have hUeq : U = σᶜ := by
      refine Finset.eq_of_subset_of_card_le hUsub ?_
      by_contra! hlt
      obtain ⟨w, hwcompl, hwU⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hwσ : w ∉ σ := Finset.mem_compl.mp hwcompl
      have hins : insert w σ ∈ G.totalCutComplex k := by
        refine mem_totalCutComplex_iff.mpr ⟨Finset.insert_nonempty w σ, U, ?_, hcard, hind⟩
        exact Finset.disjoint_insert_left.mpr ⟨hwU, hdis⟩
      have hsub : insert w σ ⊆ σ := hmax hins (Finset.subset_insert w σ)
      exact hwσ (hsub (Finset.mem_insert_self w σ))
    subst hUeq
    exact ⟨hσne, hcard, hind⟩
  · rintro ⟨hσne, hcard, hind⟩
    refine ⟨mem_totalCutComplex_iff.mpr
      ⟨hσne, σᶜ, disjoint_compl_right, hcard, hind⟩, ?_⟩
    intro τ hτ hστ
    obtain ⟨-, U, hdis, hUcard, -⟩ := mem_totalCutComplex_iff.mp hτ
    have hUsub : U ⊆ σᶜ :=
      Finset.subset_compl_iff_disjoint_left.mpr (Disjoint.mono_left hστ hdis)
    have hUeq : U = σᶜ := Finset.eq_of_subset_of_card_le hUsub (by omega)
    rw [hUeq] at hdis
    have hτsub : τ ⊆ (σᶜ)ᶜ := Finset.subset_compl_iff_disjoint_left.mpr hdis.symm
    simpa [compl_compl] using hτsub

/-- Over a finite vertex type, a finite set `σ` is a facet of `G.totalCutComplex 2` if and only if
`σ` is nonempty and equals the complement `({u, v} : Finset V)ᶜ` of a non-edge `{u, v}` of `G`. -/
theorem isFacet_totalCutComplex_two_iff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {σ : Finset V} :
    Maximal (· ∈ G.totalCutComplex 2) σ ↔
      σ.Nonempty ∧ ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ σ = ({u, v} : Finset V)ᶜ := by
  rw [isFacet_totalCutComplex_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hcard, hind⟩
    obtain ⟨u, v, huv, hcompl⟩ := Finset.card_eq_two.mp hcard
    have hu : u ∈ ((σᶜ : Finset V) : Set V) := Finset.mem_coe.mpr (hcompl ▸ by simp)
    have hv : v ∈ ((σᶜ : Finset V) : Set V) := Finset.mem_coe.mpr (hcompl ▸ by simp)
    have hnab : ¬ G.Adj u v := hind hu hv huv
    refine ⟨u, v, huv, hnab, ?_⟩
    rw [← hcompl, compl_compl]
  · rintro ⟨u, v, huv, hnab, rfl⟩
    rw [compl_compl]
    exact ⟨Finset.card_pair huv, isIndepSet_pair_of_not_adj hnab⟩

end Facets

section Iso

variable {V V' : Type*}

private lemma disjoint_image_of_injective {α β : Type*} [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) {s t : Finset α} (h : Disjoint s t) :
    Disjoint (s.image f) (t.image f) := by
  rw [Finset.disjoint_left]
  intro x hxs hxt
  rcases Finset.mem_image.mp hxs with ⟨a, has, rfl⟩
  rcases Finset.mem_image.mp hxt with ⟨b, hbt, hba⟩
  exact Finset.disjoint_left.mp h has (hf hba ▸ hbt)

private lemma image_symm_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (s : Finset β) : (s.image e.symm).image e = s := by
  ext x
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
    rwa [e.apply_symm_apply]
  · intro hx
    exact ⟨e.symm x, Finset.mem_image_of_mem e.symm hx, e.apply_symm_apply x⟩

/-- Graph isomorphisms induce equality of image and target `k`-total cut complexes. -/
@[simp]
theorem Iso.totalCutComplex_map {G : SimpleGraph V} {G' : SimpleGraph V'}
    [DecidableEq V'] (φ : G ≃g G') (k : ℕ) :
    (G.totalCutComplex k).map φ = G'.totalCutComplex k := by
  classical
  refine SetLike.ext fun τ ↦ ?_
  simp only [PreAbstractSimplicialComplex.mem_map_iff, mem_totalCutComplex_iff]
  constructor
  · rintro ⟨σ, ⟨hσ, U, hdis, hcard, hind⟩, rfl⟩
    refine ⟨Finset.image_nonempty.mpr hσ, U.image φ,
      disjoint_image_of_injective φ.injective hdis,
      (Finset.card_image_of_injective U φ.injective).trans hcard, ?_⟩
    intro x hx y hy hab hadj
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
    exact hind ha hb (fun h ↦ hab (congrArg φ h)) (φ.map_rel_iff.mp hadj)
  · rintro ⟨hτ, U', hdis', hcard', hind'⟩
    refine ⟨τ.image φ.symm, ⟨Finset.image_nonempty.mpr hτ, U'.image φ.symm,
      disjoint_image_of_injective φ.symm.injective hdis',
      (Finset.card_image_of_injective U' φ.symm.injective).trans hcard', ?_⟩,
      image_symm_image φ.toEquiv τ⟩
    intro x hx y hy hab hadj
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
    exact hind' ha hb (fun h ↦ hab (congrArg φ.symm h)) (φ.symm.map_rel_iff.mp hadj)

private def induceIsoImage {G : SimpleGraph V} {G' : SimpleGraph V'} [DecidableEq V']
    (φ : G ≃g G') (U : Finset V) :
    G.induce (U : Set V) ≃g G'.induce ((U.image φ : Finset V') : Set V') where
  toFun x := ⟨φ x.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem φ x.2)⟩
  invFun y := ⟨φ.symm y.1, by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp y.2) with ⟨x, hxU, hxy⟩
    rw [← hxy, φ.symm_apply_apply]; exact hxU⟩
  left_inv x := Subtype.ext (φ.symm_apply_apply x.1)
  right_inv y := Subtype.ext (φ.apply_symm_apply y.1)
  map_rel_iff' := φ.map_rel_iff

/-- Graph isomorphisms induce equality of image and target `k`-cut complexes. -/
@[simp]
theorem Iso.cutComplex_map {G : SimpleGraph V} {G' : SimpleGraph V'}
    [DecidableEq V'] (φ : G ≃g G') (k : ℕ) :
    (G.cutComplex k).map φ = G'.cutComplex k := by
  classical
  refine SetLike.ext fun τ ↦ ?_
  simp only [PreAbstractSimplicialComplex.mem_map_iff, mem_cutComplex_iff]
  constructor
  · rintro ⟨σ, ⟨hσ, U, hdis, hcard, hnc⟩, rfl⟩
    refine ⟨Finset.image_nonempty.mpr hσ, U.image φ,
      disjoint_image_of_injective φ.injective hdis,
      (Finset.card_image_of_injective U φ.injective).trans hcard, ?_⟩
    rwa [← Iso.connected_iff (induceIsoImage φ U)]
  · rintro ⟨hτ, U', hdis', hcard', hnc'⟩
    have hU' : (U'.image φ.symm).image φ = U' := image_symm_image φ.toEquiv U'
    refine ⟨τ.image φ.symm, ⟨Finset.image_nonempty.mpr hτ, U'.image φ.symm,
      disjoint_image_of_injective φ.symm.injective hdis',
      (Finset.card_image_of_injective U' φ.symm.injective).trans hcard', fun hconn ↦ hnc' ?_⟩,
      image_symm_image φ.toEquiv τ⟩
    have hconn' := (Iso.connected_iff (induceIsoImage φ (U'.image φ.symm))).mp hconn
    rwa [hU'] at hconn'

end Iso

section Matching

variable {V : Type*} [DecidableEq V]

/-- A vertex `v` is *unmatched* for a face `σ` of `G.totalCutComplex 2` when `σ` belongs to
`G.totalCutComplex 2` while `insert v σ` does not. -/
def TwoCutUnmatched (G : SimpleGraph V) (v : V) (σ : Finset V) : Prop :=
  σ ∈ G.totalCutComplex 2 ∧ insert v σ ∉ G.totalCutComplex 2

/-- Definitional expansion of `SimpleGraph.TwoCutUnmatched`. -/
theorem twoCutUnmatched_def (G : SimpleGraph V) (v : V) (σ : Finset V) :
    G.TwoCutUnmatched v σ ↔ σ ∈ G.totalCutComplex 2 ∧ insert v σ ∉ G.totalCutComplex 2 :=
  Iff.rfl

/-- For `σ ∈ G.totalCutComplex 2`, `v` is unmatched for `σ` if and only if every pair of distinct
non-adjacent vertices outside `σ` contains `v`. -/
theorem twoCutUnmatched_iff_forall_compl {G : SimpleGraph V} {v : V} {σ : Finset V}
    (hσ : σ ∈ G.totalCutComplex 2) :
    G.TwoCutUnmatched v σ ↔
      ∀ a b : V, a ∉ σ → b ∉ σ → a ≠ b → ¬ G.Adj a b → a = v ∨ b = v := by
  rw [twoCutUnmatched_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨-, hnot⟩ a b ha hb hab hnab
    by_contra! hne
    apply hnot
    rw [mem_totalCutComplex_two_iff]
    refine ⟨Finset.insert_nonempty v σ, a, b, ?_, ?_, hab, hnab⟩ <;> simp [hne.1, hne.2, ha, hb]
  · intro hall
    refine ⟨hσ, ?_⟩
    rw [mem_totalCutComplex_two_iff]
    rintro ⟨-, a, b, ha, hb, hab, hnab⟩
    simp only [Finset.mem_insert, not_or] at ha hb
    rcases hall a b ha.2 hb.2 hab hnab with rfl | rfl
    · exact ha.1 rfl
    · exact hb.1 rfl

/-- Inserting any vertex `u` that keeps `insert u σ` in `G.totalCutComplex 2` preserves the
unmatched status of `v`. -/
theorem TwoCutUnmatched.insert_of_mem {G : SimpleGraph V} {u v : V} {σ : Finset V}
    (h : G.TwoCutUnmatched v σ) (hu : insert u σ ∈ G.totalCutComplex 2) :
    G.TwoCutUnmatched v (insert u σ) := by
  refine ⟨hu, fun hv ↦ h.2 ?_⟩
  have hsub : insert v σ ⊆ insert v (insert u σ) := by
    intro x hx
    simp only [Finset.mem_insert] at hx ⊢
    rcases hx with rfl | hx
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hx)
  exact ((G.totalCutComplex 2).isRelLowerSet_faces hv).2 hsub (Finset.insert_nonempty v σ)

/-- Erasing a vertex `u ≠ v` adjacent to every vertex outside `insert v σ` preserves the
unmatched status of `v`, provided `σ.erase u` remains nonempty. -/
theorem TwoCutUnmatched.erase_of_adj {G : SimpleGraph V} {u v : V} {σ : Finset V}
    (huv : u ≠ v) (h : G.TwoCutUnmatched v σ) (hne : (σ.erase u).Nonempty)
    (hadj : ∀ w : V, w ∉ insert v σ → w ≠ u → G.Adj u w) :
    G.TwoCutUnmatched v (σ.erase u) := by
  refine ⟨((G.totalCutComplex 2).isRelLowerSet_faces h.1).2 (Finset.erase_subset u σ) hne, ?_⟩
  rw [mem_totalCutComplex_two_iff]
  rintro ⟨-, a, b, ha, hb, hab, hnab⟩
  simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and] at ha hb
  by_cases hau : a = u
  · have hbu : b ≠ u := hau ▸ hab.symm
    have hbins : b ∉ insert v σ := by simp [hb.1, fun hm ↦ hb.2 hbu hm]
    exact hnab (hau ▸ hadj b hbins hbu)
  · by_cases hbu : b = u
    · have hains : a ∉ insert v σ := by simp [ha.1, fun hm ↦ ha.2 hau hm]
      exact hnab (hbu ▸ (hadj a hains hau).symm)
    · have haσ : a ∉ σ := fun hm ↦ ha.2 hau hm
      have hbσ : b ∉ σ := fun hm ↦ hb.2 hbu hm
      rcases (twoCutUnmatched_iff_forall_compl h.1).mp h a b haσ hbσ hab hnab with rfl | rfl
      · exact ha.1 rfl
      · exact hb.1 rfl

end Matching

section Witnesses

/-- The path graph $P_3$ on `Fin 3` with edges `{0, 1}` and `{1, 2}`. -/
def pathGraphThree : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩

/-- On `pathGraphThree`, `{1}` is the unique face of `pathGraphThree.totalCutComplex 2`. -/
theorem mem_totalCutComplex_two_pathGraphThree_iff (σ : Finset (Fin 3)) :
    σ ∈ pathGraphThree.totalCutComplex 2 ↔ σ = {1} := by
  rw [mem_totalCutComplex_two_iff]
  constructor
  · rintro ⟨⟨w, hw⟩, u, v, hu, hv, huv, hnab⟩
    have huv_pair : (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by
      fin_cases u <;> fin_cases v <;> simp_all [pathGraphThree]
    ext x
    fin_cases x <;> fin_cases w <;> rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  · rintro rfl
    exact ⟨Finset.singleton_nonempty 1, 0, 2, by decide, by decide, by decide,
      by simp [pathGraphThree]⟩

/-- `pathGraphThree.totalCutComplex 2` is nonvoid on `Fin 3`. -/
theorem totalCutComplex_two_pathGraphThree_ne_bot :
    pathGraphThree.totalCutComplex 2 ≠ ⊥ := by
  intro hbot
  have h1 : ({1} : Finset (Fin 3)) ∈ pathGraphThree.totalCutComplex 2 :=
    (mem_totalCutComplex_two_pathGraphThree_iff {1}).mpr rfl
  rwa [hbot] at h1

/-- On `Fin 4`, the `2`-total cut complex of the complete graph `⊤` is void. -/
theorem totalCutComplex_two_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).totalCutComplex 2 = ⊥ :=
  totalCutComplex_top_eq_bot le_rfl

/-- On `Fin 4`, the `2`-total cut complex of the `4`-cycle `cycleGraph 4` is nonvoid. -/
theorem totalCutComplex_two_cycleGraph_four_ne_bot :
    (cycleGraph 4).totalCutComplex 2 ≠ ⊥ := by
  intro hbot
  have hmem : ({1, 3} : Finset (Fin 4)) ∈ (cycleGraph 4).totalCutComplex 2 :=
    mem_totalCutComplex_two_iff.mpr ⟨by decide, 0, 2, by decide, by decide, by decide, by decide⟩
  rwa [hbot] at hmem

/-- On `Fin 4`, `(cycleGraph 4).totalCutComplex 3` is void because `cycleGraph 4` has no
independent set of size `3`. -/
theorem totalCutComplex_three_cycleGraph_four_eq_bot :
    (cycleGraph 4).totalCutComplex 3 = ⊥ := by
  rw [eq_bot_iff]
  rintro σ hσ
  obtain ⟨-, U, -, hcard, hind⟩ := mem_totalCutComplex_iff.mp hσ
  have hno : ¬ ∃ U : Finset (Fin 4),
      U.card = 3 ∧ ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ¬ (cycleGraph 4).Adj u v := by decide
  exact hno ⟨U, hcard, fun u hu v hv huv ↦ hind hu hv huv⟩

/-- On `cycleGraph 4`, vertex `2` is unmatched for `{1}`, and remains unmatched after inserting
vertex `3`. -/
theorem twoCutUnmatched_cycleGraph_four :
    (cycleGraph 4).TwoCutUnmatched 2 ({1} : Finset (Fin 4)) ∧
      (cycleGraph 4).TwoCutUnmatched 2 ({1, 3} : Finset (Fin 4)) := by
  have h1 : ({1} : Finset (Fin 4)) ∈ (cycleGraph 4).totalCutComplex 2 :=
    mem_totalCutComplex_two_iff.mpr ⟨by decide, 0, 2, by decide, by decide, by decide, by decide⟩
  have hu1 : (cycleGraph 4).TwoCutUnmatched 2 ({1} : Finset (Fin 4)) :=
    (twoCutUnmatched_iff_forall_compl h1).mpr (by decide)
  have h31 : insert (3 : Fin 4) ({1} : Finset (Fin 4)) ∈ (cycleGraph 4).totalCutComplex 2 :=
    mem_totalCutComplex_two_iff.mpr ⟨by decide, 0, 2, by decide, by decide, by decide, by decide⟩
  have heq : insert (3 : Fin 4) ({1} : Finset (Fin 4)) = {1, 3} := by decide
  refine ⟨hu1, ?_⟩
  rw [← heq]
  exact hu1.insert_of_mem h31

/-- The complete bipartite graph $K_{2,3}$ on `Fin 5` with parts `{0, 1}` and `{2, 3, 4}`, which
has `6` edges and `4` non-edges. -/
def fiveVertexFourFacetGraph : SimpleGraph (Fin 5) where
  Adj i j := (i.val < 2 ∧ 2 ≤ j.val) ∨ (2 ≤ i.val ∧ j.val < 2)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun i h ↦ by omega⟩

private instance instDecidableRelFiveVertexFourFacetGraphAdj :
    DecidableRel fiveVertexFourFacetGraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- The facets of `fiveVertexFourFacetGraph.totalCutComplex 2` are precisely the four `3`-element
complements of the four non-edges `{0, 1}`, `{2, 3}`, `{2, 4}`, and `{3, 4}`. -/
theorem isFacet_totalCutComplex_two_fiveVertexFourFacetGraph_iff (σ : Finset (Fin 5)) :
    Maximal (· ∈ fiveVertexFourFacetGraph.totalCutComplex 2) σ ↔
      σ ∈ ({({2, 3, 4} : Finset (Fin 5)), {0, 1, 4}, {0, 1, 3}, {0, 1, 2}} :
        Finset (Finset (Fin 5))) := by
  rw [isFacet_totalCutComplex_two_iff]
  constructor
  · rintro ⟨-, u, v, huv, hnab, rfl⟩
    fin_cases u <;> fin_cases v <;> revert huv hnab <;> decide
  · intro hσ
    fin_cases hσ <;> decide

/-- Every facet of `fiveVertexFourFacetGraph.totalCutComplex 2` has cardinality `3`. -/
theorem card_eq_three_of_isFacet_totalCutComplex_two_fiveVertexFourFacetGraph
    {σ : Finset (Fin 5)} (hσ : Maximal (· ∈ fiveVertexFourFacetGraph.totalCutComplex 2) σ) :
    σ.card = 3 := by
  rw [isFacet_totalCutComplex_two_fiveVertexFourFacetGraph_iff] at hσ
  fin_cases hσ <;> decide

/-- The facet family of `fiveVertexFourFacetGraph.totalCutComplex 2` has cardinality `4`. -/
theorem card_facets_totalCutComplex_two_fiveVertexFourFacetGraph :
    ({({2, 3, 4} : Finset (Fin 5)), {0, 1, 4}, {0, 1, 3}, {0, 1, 2}} :
      Finset (Finset (Fin 5))).card = 4 := by decide

end Witnesses

end SimpleGraph
