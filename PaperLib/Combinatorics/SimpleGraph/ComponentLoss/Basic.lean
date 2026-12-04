module

public import PaperLib.Combinatorics.SimpleGraph.BoxProductIsoperimetry
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases

/-!
# Induced Largest Connected Component Order and Vertex-Deletion Component Loss

Foundational theory of the induced largest connected component order
`PaperLib.SimpleGraph.induceMaxComponentCard` (built on `SimpleGraph.largestComponentOrder`),
together with the single-vertex deletion component loss `PaperLib.SimpleGraph.vertexDeletionLoss`
and total deletion loss `PaperLib.SimpleGraph.totalDeletionLoss`.

## Main definitions

- `PaperLib.SimpleGraph.induceMaxComponentCard`,
  `PaperLib.SimpleGraph.vertexDeletionLoss`,
  `PaperLib.SimpleGraph.totalDeletionLoss`,
  `PaperLib.SimpleGraph.induceSdiffSingletonIso`.

## Main results

- **Largest connected component order extensions**:
  `PaperLib.SimpleGraph.largestComponentOrder_eq_natCard_of_connected`,
  `PaperLib.SimpleGraph.largestComponentOrder_top`,
  `PaperLib.SimpleGraph.induceMaxComponentCard_empty`,
  `PaperLib.SimpleGraph.induceMaxComponentCard_singleton`,
  `PaperLib.SimpleGraph.induceMaxComponentCard_le_ncard`,
  `PaperLib.SimpleGraph.one_le_induceMaxComponentCard`,
  `PaperLib.SimpleGraph.induceMaxComponentCard_eq_ncard_iff`,
  `PaperLib.SimpleGraph.induceMaxComponentCard_mono_set`,
  `PaperLib.SimpleGraph.induceMaxComponentCard_mono_graph`,
  `PaperLib.SimpleGraph.Iso.induceMaxComponentCard_image`.
- **Vertex-deletion and total deletion loss**:
  `PaperLib.SimpleGraph.vertexDeletionLoss_eq_sub_largestComponentOrder`,
  `PaperLib.SimpleGraph.one_le_vertexDeletionLoss`,
  `PaperLib.SimpleGraph.vertexDeletionLoss_le_natCard`,
  `PaperLib.SimpleGraph.vertexDeletionLoss_anti_of_le`,
  `PaperLib.SimpleGraph.totalDeletionLoss_anti_of_le`,
  `PaperLib.SimpleGraph.Iso.vertexDeletionLoss_eq`,
  `PaperLib.SimpleGraph.Iso.totalDeletionLoss_eq`,
  `PaperLib.SimpleGraph.card_le_totalDeletionLoss`,
  `PaperLib.SimpleGraph.vertexDeletionLoss_eq_one_iff`,
  `PaperLib.SimpleGraph.totalDeletionLoss_eq_card_iff`,
  `PaperLib.SimpleGraph.Connected.exists_vertexDeletionLoss_eq_one`,
  `PaperLib.SimpleGraph.induceMaxComponentCard_sdiff_singleton_eq`,
  `PaperLib.SimpleGraph.vertexDeletionLoss_induce_eq`,
  `PaperLib.SimpleGraph.induceMaxComponentCard_sdiff_singleton_eq_sub`,
  `PaperLib.SimpleGraph.vertexDeletionLoss_top`,
  `PaperLib.SimpleGraph.totalDeletionLoss_top`.

## References

- R. Diestel, *Graph Theory*, Graduate Texts in Mathematics 173, Springer, 2025,
  DOI `10.1007/978-3-662-70107-2`.
- C. Jordan, *Sur les assemblages de lignes*, J. Reine Angew. Math. 70 (1869), 185–190,
  DOI `10.1515/crll.1869.70.185`.
- X. Li and Y. Mao, *Generalized Connectivity of Graphs*, Springer, 2016,
  DOI `10.1007/978-3-319-33828-6`.
- W. T. Tutte, *Connectivity in Graphs*, University of Toronto Press, 1966,
  DOI `10.3138/9781487584863`.
- C. St. J. A. Nash-Williams, *Edge-disjoint spanning trees of finite graphs*, J. London Math. Soc.
  36 (1961), 445–450, DOI `10.1112/jlms/s1-36.1.445`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Induced Largest Connected Component Order -/

section MaxComponentCard

/-- A connected simple graph `G` has `G.largestComponentOrder = Nat.card V`. -/
theorem largestComponentOrder_eq_natCard_of_connected {V : Type*} (G : SimpleGraph V)
    (hG : G.Connected) : G.largestComponentOrder = Nat.card V := by
  have : Nonempty V := hG.nonempty
  have hsupp : ∀ c : G.ConnectedComponent, c.supp.ncard = Nat.card V := by
    refine ConnectedComponent.ind fun w ↦ ?_
    have huniv : (G.connectedComponentMk w).supp = Set.univ := by
      refine Set.eq_univ_of_forall fun u ↦ ?_
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
      exact hG.preconnected u w
    rw [huniv, Set.ncard_univ]
  have hset : {m : ℕ | ∃ c : G.ConnectedComponent, m = c.supp.ncard} = {Nat.card V} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨c, hc⟩ ↦ hc.trans (hsupp c),
      fun hn ↦ ⟨G.connectedComponentMk hG.nonempty.some, hn.trans (hsupp _).symm⟩⟩
  rw [largestComponentOrder_def, hset, csSup_singleton]

@[simp] theorem largestComponentOrder_top {V : Type*} :
    (⊤ : SimpleGraph V).largestComponentOrder = Nat.card V := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · exact largestComponentOrder_eq_natCard_of_connected ⊤ connected_top

/-- The largest connected component order of the subgraph of `G` induced by `S : Set V`. -/
noncomputable def induceMaxComponentCard {V : Type*} (G : SimpleGraph V) (S : Set V) : ℕ :=
  (G.induce S).largestComponentOrder

theorem induceMaxComponentCard_def {V : Type*} (G : SimpleGraph V) (S : Set V) :
    induceMaxComponentCard G S = (G.induce S).largestComponentOrder := by rfl

@[simp] theorem induceMaxComponentCard_empty {V : Type*} (G : SimpleGraph V) :
    induceMaxComponentCard G ∅ = 0 := by
  rw [induceMaxComponentCard_def]
  exact (G.induce ∅).largestComponentOrder_of_isEmpty

@[simp] theorem induceMaxComponentCard_singleton {V : Type*} (G : SimpleGraph V) (v : V) :
    induceMaxComponentCard G {v} = 1 := by
  rw [induceMaxComponentCard_def, induce_singleton_eq_top, largestComponentOrder_top,
    Nat.card_coe_set_eq, Set.ncard_singleton]

/-- The largest connected component order of `G.induce S` is at most `S.ncard` when `S` is
finite. -/
theorem induceMaxComponentCard_le_ncard {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : S.Finite) : induceMaxComponentCard G S ≤ S.ncard := by
  have : Finite S := hS.to_subtype
  rw [induceMaxComponentCard_def, ← Nat.card_coe_set_eq]
  exact (G.induce S).largestComponentOrder_le_natCard

/-- Every nonempty finite vertex subset `S` has `1 ≤ induceMaxComponentCard G S`. -/
theorem one_le_induceMaxComponentCard {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : S.Finite) (hne : S.Nonempty) : 1 ≤ induceMaxComponentCard G S := by
  have : Finite S := hS.to_subtype
  have : Nonempty S := hne.to_subtype
  rw [induceMaxComponentCard_def]
  exact (G.induce S).one_le_largestComponentOrder

/-- For a nonempty finite vertex subset `S`, `induceMaxComponentCard G S = S.ncard` if and only
if `G.induce S` is connected. -/
theorem induceMaxComponentCard_eq_ncard_iff {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : S.Finite) (hne : S.Nonempty) :
    induceMaxComponentCard G S = S.ncard ↔ (G.induce S).Connected := by
  have : Finite S := hS.to_subtype
  have : Nonempty S := hne.to_subtype
  rw [induceMaxComponentCard_def, ← Nat.card_coe_set_eq]
  exact (G.induce S).largestComponentOrder_eq_natCard_iff_connected

/-- Passing to a subset `S ⊆ T` with `T` finite cannot increase `induceMaxComponentCard`. -/
@[gcongr]
theorem induceMaxComponentCard_mono_set {V : Type*} {G : SimpleGraph V} {S T : Set V}
    (hST : S ⊆ T) (hT : T.Finite) :
    induceMaxComponentCard G S ≤ induceMaxComponentCard G T := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hS : S.Finite := hT.subset hST
    have : Finite S := hS.to_subtype
    have : Nonempty S := hne.to_subtype
    have : Finite T := hT.to_subtype
    obtain ⟨c, hc⟩ := (G.induce S).exists_connectedComponent_ncard_eq_largestComponentOrder
    obtain ⟨v, rfl⟩ := c.exists_rep
    let φ := G.induceHomOfLE hST
    let cT : (G.induce T).ConnectedComponent := (G.induce T).connectedComponentMk (φ v)
    have hmap : ∀ u ∈ ((G.induce S).connectedComponentMk v).supp, φ u ∈ cT.supp := by
      intro u hu
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hu ⊢
      exact hu.map φ.toHom
    rw [induceMaxComponentCard_def, ← hc, induceMaxComponentCard_def]
    exact (Set.ncard_le_ncard_of_injOn φ hmap φ.injective.injOn (Set.toFinite _)).trans
      ((G.induce T).ncard_supp_le_largestComponentOrder cT)

/-- Adding edges (`H ≤ G`) cannot decrease `induceMaxComponentCard G S` for a finite set `S`. -/
@[gcongr]
theorem induceMaxComponentCard_mono_graph {V : Type*} {H G : SimpleGraph V} (h : H ≤ G)
    {S : Set V} (hS : S.Finite) :
    induceMaxComponentCard H S ≤ induceMaxComponentCard G S := by
  have : Finite S := hS.to_subtype
  exact largestComponentOrder_mono (comap_monotone _ h)

/-- Graph isomorphisms preserve `induceMaxComponentCard` under image of vertex subsets. -/
theorem Iso.induceMaxComponentCard_image {V W : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph W} (e : G ≃g G') (S : Set V) :
    induceMaxComponentCard G' (e '' S) = induceMaxComponentCard G S := by
  let eS : G.induce S ≃g G'.induce (e '' S) :=
    { toEquiv := e.toEquiv.image S
      map_rel_iff' := e.map_rel_iff }
  exact (_root_.SimpleGraph.Iso.largestComponentOrder_eq eS).symm

end MaxComponentCard

/-! ### 2. Vertex-Deletion and Total Deletion Loss -/

section DeletionLoss

/-- The vertex-deletion component loss of `v` in `G`, defined as
`Nat.card V - induceMaxComponentCard G ({v}ᶜ : Set V)`. -/
noncomputable def vertexDeletionLoss {V : Type*} (G : SimpleGraph V) (v : V) : ℕ :=
  Nat.card V - induceMaxComponentCard G ({v}ᶜ : Set V)

theorem vertexDeletionLoss_def {V : Type*} (G : SimpleGraph V) (v : V) :
    vertexDeletionLoss G v = Nat.card V - induceMaxComponentCard G ({v}ᶜ : Set V) := by rfl

/-- The total vertex-deletion component loss of a finite simple graph `G`, defined as
`∑ v : V, vertexDeletionLoss G v`. -/
noncomputable def totalDeletionLoss {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  ∑ v : V, vertexDeletionLoss G v

theorem totalDeletionLoss_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    totalDeletionLoss G = ∑ v : V, vertexDeletionLoss G v := by rfl

/-- Rewrites `vertexDeletionLoss G v` in terms of `(G.induce ({v}ᶜ : Set V)).largestComponentOrder`.
-/
theorem vertexDeletionLoss_eq_sub_largestComponentOrder {V : Type*} (G : SimpleGraph V) (v : V) :
    vertexDeletionLoss G v = Nat.card V - (G.induce ({v}ᶜ : Set V)).largestComponentOrder := by
  rfl

/-- Every vertex of a finite simple graph `G` has `1 ≤ vertexDeletionLoss G v`. -/
theorem one_le_vertexDeletionLoss {V : Type*} [Finite V] (G : SimpleGraph V) (v : V) :
    1 ≤ vertexDeletionLoss G v := by
  rw [vertexDeletionLoss_def]
  have h1 : induceMaxComponentCard G ({v}ᶜ : Set V) ≤ ({v}ᶜ : Set V).ncard :=
    induceMaxComponentCard_le_ncard (Set.toFinite _)
  have h2 : ({v}ᶜ : Set V).ncard = Nat.card V - 1 := by
    rw [Set.ncard_compl ({v} : Set V) (Set.toFinite _), Set.ncard_singleton]
  have hpos : 0 < Nat.card V := @Nat.card_pos V ⟨v⟩ _
  omega

/-- The vertex-deletion component loss of any vertex is at most `Nat.card V`. -/
theorem vertexDeletionLoss_le_natCard {V : Type*} (G : SimpleGraph V) (v : V) :
    vertexDeletionLoss G v ≤ Nat.card V :=
  Nat.sub_le _ _

/-- Adding edges (`H ≤ G`) cannot increase the vertex-deletion component loss of any vertex. -/
@[gcongr]
theorem vertexDeletionLoss_anti_of_le {V : Type*} [Finite V] {H G : SimpleGraph V} (h : H ≤ G)
    (v : V) : vertexDeletionLoss G v ≤ vertexDeletionLoss H v := by
  rw [vertexDeletionLoss_def, vertexDeletionLoss_def]
  exact Nat.sub_le_sub_left (induceMaxComponentCard_mono_graph h (Set.toFinite _)) _

/-- Adding edges (`H ≤ G`) cannot increase the total deletion loss of a finite graph. -/
@[gcongr]
theorem totalDeletionLoss_anti_of_le {V : Type*} [Fintype V] {H G : SimpleGraph V} (h : H ≤ G) :
    totalDeletionLoss G ≤ totalDeletionLoss H := by
  rw [totalDeletionLoss_def, totalDeletionLoss_def]
  exact Finset.sum_le_sum fun v _ ↦ vertexDeletionLoss_anti_of_le h v

/-- Graph isomorphisms preserve vertex-deletion component loss. -/
theorem Iso.vertexDeletionLoss_eq {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (v : V) : vertexDeletionLoss G v = vertexDeletionLoss G' (e v) := by
  have himg : e '' ({v}ᶜ : Set V) = ({e v}ᶜ : Set W) := by
    ext w
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, huv, rfl⟩ h
      exact huv (e.injective h)
    · intro hw
      exact ⟨e.symm w, fun h ↦ hw (e.symm_apply_eq.mp h), e.apply_symm_apply w⟩
  rw [vertexDeletionLoss_def, vertexDeletionLoss_def, Nat.card_congr e.toEquiv,
    ← himg, Iso.induceMaxComponentCard_image e]

/-- Graph isomorphisms preserve total deletion loss. -/
theorem Iso.totalDeletionLoss_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {G' : SimpleGraph W} (e : G ≃g G') : totalDeletionLoss G = totalDeletionLoss G' := by
  rw [totalDeletionLoss_def, totalDeletionLoss_def]
  exact Fintype.sum_equiv e.toEquiv _ _ fun v ↦ Iso.vertexDeletionLoss_eq e v

/-- For any finite simple graph `G`, `Fintype.card V ≤ totalDeletionLoss G`. -/
theorem card_le_totalDeletionLoss {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype.card V ≤ totalDeletionLoss G := by
  have hsum : (∑ _v : V, 1) = Fintype.card V := by simp
  rw [totalDeletionLoss_def, ← hsum]
  exact Finset.sum_le_sum fun v _ ↦ one_le_vertexDeletionLoss G v

/-- In a finite graph on at least `2` vertices, `vertexDeletionLoss G v = 1` if and only if
deleting `v` leaves a connected induced subgraph. -/
theorem vertexDeletionLoss_eq_one_iff {V : Type*} [Finite V] (hcard : 2 ≤ Nat.card V)
    (G : SimpleGraph V) (v : V) :
    vertexDeletionLoss G v = 1 ↔ (G.induce ({v}ᶜ : Set V)).Connected := by
  have hcompl_card : ({v}ᶜ : Set V).ncard = Nat.card V - 1 := by
    rw [Set.ncard_compl ({v} : Set V) (Set.toFinite _), Set.ncard_singleton]
  have hne : ({v}ᶜ : Set V).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hle : induceMaxComponentCard G ({v}ᶜ : Set V) ≤ ({v}ᶜ : Set V).ncard :=
    induceMaxComponentCard_le_ncard (Set.toFinite _)
  rw [vertexDeletionLoss_def, ← induceMaxComponentCard_eq_ncard_iff (Set.toFinite _) hne]
  omega

/-- For a finite simple graph `G` on at least `2` vertices, `totalDeletionLoss G = Fintype.card V`
if and only if every single-vertex deletion `G.induce ({v}ᶜ : Set V)` is connected. -/
theorem totalDeletionLoss_eq_card_iff {V : Type*} [Fintype V] (hcard : 2 ≤ Fintype.card V)
    (G : SimpleGraph V) :
    totalDeletionLoss G = Fintype.card V ↔ ∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected := by
  have hcard' : 2 ≤ Nat.card V := by simpa [Nat.card_eq_fintype_card] using hcard
  have hsum : (∑ _v : V, 1) = Fintype.card V := by simp
  have hloss : totalDeletionLoss G = Fintype.card V ↔ ∀ v : V, vertexDeletionLoss G v = 1 := by
    rw [totalDeletionLoss_def, ← hsum, eq_comm,
      Finset.sum_eq_sum_iff_of_le (fun v _ ↦ one_le_vertexDeletionLoss G v)]
    simp only [Finset.mem_univ, forall_const, eq_comm]
  exact hloss.trans (forall_congr' fun v ↦ vertexDeletionLoss_eq_one_iff hcard' G v)

/-- Every finite connected simple graph has at least one vertex with deletion loss `1`. -/
theorem Connected.exists_vertexDeletionLoss_eq_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) : ∃ v : V, vertexDeletionLoss G v = 1 := by
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · obtain ⟨v⟩ := hG.nonempty
    refine ⟨v, ?_⟩
    have hcompl : ({v}ᶜ : Set V) = ∅ := by
      ext w
      simp [Subsingleton.elim w v]
    have : Unique V := ⟨⟨v⟩, fun w ↦ Subsingleton.elim w v⟩
    rw [vertexDeletionLoss_def, hcompl, induceMaxComponentCard_empty, Nat.card_unique,
      Nat.sub_zero]
  · obtain ⟨v, hv⟩ := hG.exists_connected_induce_compl_singleton_of_finite_nontrivial
    have hcard : 2 ≤ Nat.card V := Finite.one_lt_card
    exact ⟨v, (vertexDeletionLoss_eq_one_iff hcard G v).mpr hv⟩

end DeletionLoss

/-! ### 3. Induced Subset Deletion Bridge -/

section InduceBridge

/-- Canonical graph isomorphism identifying `G.induce (S \ {v} : Set V)` with the single-vertex
deletion `(G.induce S).induce ({⟨v, hv⟩}ᶜ : Set S)` for `v ∈ S`. -/
def induceSdiffSingletonIso {V : Type*} (G : SimpleGraph V) (S : Set V) {v : V} (hv : v ∈ S) :
    G.induce (S \ {v} : Set V) ≃g (G.induce S).induce ({⟨v, hv⟩}ᶜ : Set S) where
  toFun x := ⟨⟨x.1, x.2.1⟩, fun h ↦ x.2.2 (Subtype.ext_iff.mp h)⟩
  invFun y := ⟨y.1.1, y.1.2, fun h ↦ y.2 (Subtype.ext h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp] theorem induceSdiffSingletonIso_apply {V : Type*} (G : SimpleGraph V) (S : Set V)
    {v : V} (hv : v ∈ S) (x : (S \ {v} : Set V)) :
    (induceSdiffSingletonIso G S hv x : S) = ⟨x.1, x.2.1⟩ := by rfl

@[simp] theorem induceSdiffSingletonIso_symm_apply {V : Type*} (G : SimpleGraph V) (S : Set V)
    {v : V} (hv : v ∈ S) (y : ({⟨v, hv⟩}ᶜ : Set S)) :
    ((induceSdiffSingletonIso G S hv).symm y : V) = y.1.1 := by rfl

/-- Rewrites `induceMaxComponentCard G (S \ {v})` as the induced largest connected component order
after deleting `⟨v, hv⟩` from `G.induce S`. -/
theorem induceMaxComponentCard_sdiff_singleton_eq {V : Type*} (G : SimpleGraph V) (S : Set V)
    {v : V} (hv : v ∈ S) :
    induceMaxComponentCard G (S \ {v}) =
      induceMaxComponentCard (G.induce S) ({⟨v, hv⟩}ᶜ : Set S) :=
  _root_.SimpleGraph.Iso.largestComponentOrder_eq (induceSdiffSingletonIso G S hv)

/-- Expresses `vertexDeletionLoss (G.induce S) ⟨v, hv⟩` directly in terms of `S.ncard` and
`induceMaxComponentCard G (S \ {v})`. -/
theorem vertexDeletionLoss_induce_eq {V : Type*} (G : SimpleGraph V) (S : Set V)
    {v : V} (hv : v ∈ S) :
    vertexDeletionLoss (G.induce S) ⟨v, hv⟩ = S.ncard - induceMaxComponentCard G (S \ {v}) := by
  rw [vertexDeletionLoss_def, Nat.card_coe_set_eq,
    induceMaxComponentCard_sdiff_singleton_eq G S hv]

/-- Rewrites `induceMaxComponentCard G (S \ {v})` in terms of `S.ncard` and
`vertexDeletionLoss (G.induce S) ⟨v, hv⟩` when `S` is finite. -/
theorem induceMaxComponentCard_sdiff_singleton_eq_sub {V : Type*} {G : SimpleGraph V}
    {S : Set V} (hS : S.Finite) {v : V} (hv : v ∈ S) :
    induceMaxComponentCard G (S \ {v}) =
      S.ncard - vertexDeletionLoss (G.induce S) ⟨v, hv⟩ := by
  have : Finite S := hS.to_subtype
  rw [vertexDeletionLoss_induce_eq G S hv]
  have hle : induceMaxComponentCard G (S \ {v}) ≤ S.ncard :=
    (induceMaxComponentCard_le_ncard hS.sdiff).trans (Set.ncard_sdiff_singleton_le S v)
  omega

end InduceBridge

/-! ### 4. Complete Graph Evaluation and Private Witnesses -/

section Witnesses

/-- Every vertex of `(⊤ : SimpleGraph V)` on a finite vertex type `V` has deletion loss `1`. -/
theorem vertexDeletionLoss_top {V : Type*} [Finite V] (v : V) :
    vertexDeletionLoss (⊤ : SimpleGraph V) v = 1 := by
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · have hcompl : ({v}ᶜ : Set V) = ∅ := by
      ext w
      simp [Subsingleton.elim w v]
    have : Unique V := ⟨⟨v⟩, fun w ↦ Subsingleton.elim w v⟩
    rw [vertexDeletionLoss_def, hcompl, induceMaxComponentCard_empty, Nat.card_unique,
      Nat.sub_zero]
  · have hcard : 2 ≤ Nat.card V := Finite.one_lt_card
    rw [vertexDeletionLoss_eq_one_iff hcard (⊤ : SimpleGraph V) v, induce_top]
    have hne : Nonempty ({v}ᶜ : Set V) := by
      obtain ⟨w, hw⟩ := exists_ne v
      exact ⟨⟨w, hw⟩⟩
    exact connected_top

/-- The total deletion loss of `(⊤ : SimpleGraph V)` on a finite vertex type `V` equals
`Fintype.card V`. -/
theorem totalDeletionLoss_top {V : Type*} [Fintype V] :
    totalDeletionLoss (⊤ : SimpleGraph V) = Fintype.card V := by
  rw [totalDeletionLoss_def]
  simp [vertexDeletionLoss_top]

private lemma largestComponentOrder_le_of_map {V α : Type*} [Finite V] (G : SimpleGraph V)
    (f : V → α) (hf : ∀ u v : V, G.Adj u v → f u = f v) {k : ℕ}
    (hk : ∀ a : α, {u : V | f u = a}.ncard ≤ k) : G.largestComponentOrder ≤ k := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rw [largestComponentOrder_def]
    obtain ⟨v₀⟩ := hV
    refine csSup_le ⟨_, G.connectedComponentMk v₀, rfl⟩ ?_
    rintro m ⟨c, rfl⟩
    induction c using ConnectedComponent.ind with | h v =>
    have hsub : (G.connectedComponentMk v).supp ⊆ {u : V | f u = f v} := by
      intro u hu
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hu
      obtain ⟨p⟩ := hu
      rw [Set.mem_ofPred_eq]
      exact Walk.rec (motive := fun x y _ ↦ f x = f y) rfl
        (fun hadj _ ih ↦ (hf _ _ hadj).trans ih) p
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hk (f v))

private lemma two_le_induceMaxComponentCard_pair {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : S.Finite) {a b : V} (hab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S) (hadj : G.Adj a b) :
    2 ≤ induceMaxComponentCard G S := by
  have hsub : ({a, b} : Set V) ⊆ S := by
    rintro x (rfl | rfl) <;> assumption
  have hconn : (G.induce ({a, b} : Set V)).Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨a, by simp⟩, fun ⟨y, hy⟩ ↦ ?_⟩
    rcases hy with rfl | rfl
    · exact Reachable.rfl
    · exact Adj.reachable hadj
  have h2 : ({a, b} : Set V).ncard = 2 := Set.ncard_pair hab
  have heq : induceMaxComponentCard G ({a, b} : Set V) = 2 := by
    rw [induceMaxComponentCard_def, largestComponentOrder_eq_natCard_of_connected _ hconn,
      Nat.card_coe_set_eq, h2]
  exact heq ▸ induceMaxComponentCard_mono_set hsub hS

private theorem vertexDeletionLoss_pathGraph_three_one :
    vertexDeletionLoss (pathGraph 3) 1 = 2 := by
  have hbot : (pathGraph 3).induce ({(1 : Fin 3)}ᶜ : Set (Fin 3)) = ⊥ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    have hu1 : u ≠ 1 := hu
    have hv1 : v ≠ 1 := hv
    fin_cases u <;> fin_cases v <;> simp_all [pathGraph_adj]
  have hne : Nonempty ({(1 : Fin 3)}ᶜ : Set (Fin 3)) := ⟨⟨0, by decide⟩⟩
  rw [vertexDeletionLoss_eq_sub_largestComponentOrder, hbot, largestComponentOrder_bot,
    Nat.card_fin]

private lemma vertexDeletionLoss_pathGraph_three_zero :
    vertexDeletionLoss (pathGraph 3) 0 = 1 := by
  rw [vertexDeletionLoss_eq_one_iff (by simp) (pathGraph 3) 0,
    connected_iff_exists_forall_reachable]
  refine ⟨⟨1, by decide⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  fin_cases y
  · exact absurd rfl hy
  · exact Reachable.rfl
  · exact Adj.reachable (by simp [pathGraph_adj])

private lemma vertexDeletionLoss_pathGraph_three_two :
    vertexDeletionLoss (pathGraph 3) 2 = 1 := by
  rw [vertexDeletionLoss_eq_one_iff (by simp) (pathGraph 3) 2,
    connected_iff_exists_forall_reachable]
  refine ⟨⟨0, by decide⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  fin_cases y
  · exact Reachable.rfl
  · exact Adj.reachable (by simp [pathGraph_adj])
  · exact absurd rfl hy

private theorem totalDeletionLoss_pathGraph_three : totalDeletionLoss (pathGraph 3) = 4 := by
  rw [totalDeletionLoss_def, Fin.sum_univ_three, vertexDeletionLoss_pathGraph_three_zero,
    vertexDeletionLoss_pathGraph_three_one, vertexDeletionLoss_pathGraph_three_two]

private lemma vertexDeletionLoss_pathGraph_four_zero :
    vertexDeletionLoss (pathGraph 4) 0 = 1 := by
  rw [vertexDeletionLoss_eq_one_iff (by simp) (pathGraph 4) 0,
    connected_iff_exists_forall_reachable]
  refine ⟨⟨1, by decide⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  fin_cases y
  · exact absurd rfl hy
  · exact Reachable.rfl
  · exact Adj.reachable (by simp [pathGraph_adj])
  · exact Reachable.trans (v := ⟨2, by decide⟩)
      (Adj.reachable (by simp [pathGraph_adj])) (Adj.reachable (by simp [pathGraph_adj]))

private lemma vertexDeletionLoss_pathGraph_four_three :
    vertexDeletionLoss (pathGraph 4) 3 = 1 := by
  rw [vertexDeletionLoss_eq_one_iff (by simp) (pathGraph 4) 3,
    connected_iff_exists_forall_reachable]
  refine ⟨⟨0, by decide⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  fin_cases y
  · exact Reachable.rfl
  · exact Adj.reachable (by simp [pathGraph_adj])
  · exact Reachable.trans (v := ⟨1, by decide⟩)
      (Adj.reachable (by simp [pathGraph_adj])) (Adj.reachable (by simp [pathGraph_adj]))
  · exact absurd rfl hy

private lemma vertexDeletionLoss_pathGraph_four_one :
    vertexDeletionLoss (pathGraph 4) 1 = 2 := by
  let S : Set (Fin 4) := ({(1 : Fin 4)}ᶜ : Set (Fin 4))
  have hle : induceMaxComponentCard (pathGraph 4) S ≤ 2 := by
    refine largestComponentOrder_le_of_map ((pathGraph 4).induce S)
      (fun x : S ↦ decide (x.1.val < 1)) ?_ ?_
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ hadj
      simp only [comap_adj, Function.Embedding.coe_subtype, pathGraph_adj] at hadj
      have hx1 : x.val ≠ 1 := Fin.val_ne_of_ne hx
      have hy1 : y.val ≠ 1 := Fin.val_ne_of_ne hy
      simp only [decide_eq_decide]
      omega
    · intro b
      cases b
      · have hsub : {x : S | decide (x.1.val < 1) = false} ⊆
            ({⟨2, by decide⟩, ⟨3, by decide⟩} : Set S) := by
          rintro ⟨x, hx⟩ hxb
          simp only [Set.mem_ofPred_eq, decide_eq_false_iff_not, not_lt] at hxb
          have hx1 : x ≠ 1 := hx
          fin_cases x <;> simp at hxb hx1 ⊢
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          ((Set.ncard_insert_le _ _).trans (by simp))
      · have hsub : {x : S | decide (x.1.val < 1) = true} ⊆ ({⟨0, by decide⟩} : Set S) := by
          rintro ⟨x, hx⟩ hxb
          simp only [Set.mem_ofPred_eq, decide_eq_true_eq] at hxb
          fin_cases x <;> simp at hxb ⊢
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
  have hge : 2 ≤ induceMaxComponentCard (pathGraph 4) S :=
    two_le_induceMaxComponentCard_pair (Set.toFinite S) (a := 2) (b := 3)
      (by decide) (by decide) (by decide) (by simp [pathGraph_adj])
  have heq : induceMaxComponentCard (pathGraph 4) S = 2 := le_antisymm hle hge
  rw [vertexDeletionLoss_def, heq, Nat.card_fin]

private lemma vertexDeletionLoss_pathGraph_four_two :
    vertexDeletionLoss (pathGraph 4) 2 = 2 := by
  let S : Set (Fin 4) := ({(2 : Fin 4)}ᶜ : Set (Fin 4))
  have hle : induceMaxComponentCard (pathGraph 4) S ≤ 2 := by
    refine largestComponentOrder_le_of_map ((pathGraph 4).induce S)
      (fun x : S ↦ decide (x.1.val < 2)) ?_ ?_
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ hadj
      simp only [comap_adj, Function.Embedding.coe_subtype, pathGraph_adj] at hadj
      have hx2 : x.val ≠ 2 := Fin.val_ne_of_ne hx
      have hy2 : y.val ≠ 2 := Fin.val_ne_of_ne hy
      simp only [decide_eq_decide]
      omega
    · intro b
      cases b
      · have hsub : {x : S | decide (x.1.val < 2) = false} ⊆ ({⟨3, by decide⟩} : Set S) := by
          rintro ⟨x, hx⟩ hxb
          simp only [Set.mem_ofPred_eq, decide_eq_false_iff_not, not_lt] at hxb
          have hx2 : x ≠ 2 := hx
          fin_cases x <;> simp at hxb hx2 ⊢
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
      · have hsub : {x : S | decide (x.1.val < 2) = true} ⊆
            ({⟨0, by decide⟩, ⟨1, by decide⟩} : Set S) := by
          rintro ⟨x, hx⟩ hxb
          simp only [Set.mem_ofPred_eq, decide_eq_true_eq] at hxb
          fin_cases x <;> simp at hxb ⊢
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          ((Set.ncard_insert_le _ _).trans (by simp))
  have hge : 2 ≤ induceMaxComponentCard (pathGraph 4) S :=
    two_le_induceMaxComponentCard_pair (Set.toFinite S) (a := 0) (b := 1)
      (by decide) (by decide) (by decide) (by simp [pathGraph_adj])
  have heq : induceMaxComponentCard (pathGraph 4) S = 2 := le_antisymm hle hge
  rw [vertexDeletionLoss_def, heq, Nat.card_fin]

private theorem totalDeletionLoss_pathGraph_four : totalDeletionLoss (pathGraph 4) = 6 := by
  rw [totalDeletionLoss_def, Fin.sum_univ_four, vertexDeletionLoss_pathGraph_four_zero,
    vertexDeletionLoss_pathGraph_four_one, vertexDeletionLoss_pathGraph_four_two,
    vertexDeletionLoss_pathGraph_four_three]

private theorem vertexDeletionLoss_starGraph_four_zero :
    vertexDeletionLoss (starGraph (0 : Fin 4)) 0 = 3 := by
  have hbot : (starGraph (0 : Fin 4)).induce ({(0 : Fin 4)}ᶜ : Set (Fin 4)) = ⊥ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    have hu0 : u ≠ 0 := hu
    have hv0 : v ≠ 0 := hv
    simp [hu0, hv0]
  have hne : Nonempty ({(0 : Fin 4)}ᶜ : Set (Fin 4)) := ⟨⟨1, by decide⟩⟩
  rw [vertexDeletionLoss_eq_sub_largestComponentOrder, hbot, largestComponentOrder_bot,
    Nat.card_fin]

private lemma vertexDeletionLoss_starGraph_four_ne_zero {v : Fin 4} (hv : v ≠ 0) :
    vertexDeletionLoss (starGraph (0 : Fin 4)) v = 1 := by
  rw [vertexDeletionLoss_eq_one_iff (by simp) (starGraph (0 : Fin 4)) v]
  refine Connected.of_isUniversal (v := ⟨0, hv.symm⟩) fun ⟨u, hu⟩ hne ↦ ?_
  have hu0 : u ≠ 0 := fun h ↦ hne (Subtype.ext h.symm)
  simp [hu0.symm]

private theorem totalDeletionLoss_starGraph_four :
    totalDeletionLoss (starGraph (0 : Fin 4)) = 6 := by
  rw [totalDeletionLoss_def, Fin.sum_univ_four, vertexDeletionLoss_starGraph_four_zero,
    vertexDeletionLoss_starGraph_four_ne_zero (by decide),
    vertexDeletionLoss_starGraph_four_ne_zero (by decide),
    vertexDeletionLoss_starGraph_four_ne_zero (by decide)]

example : ¬ ((pathGraph 3).induce ({(1 : Fin 3)}ᶜ : Set (Fin 3))).Connected := by
  rw [← vertexDeletionLoss_eq_one_iff (by simp) (pathGraph 3) 1,
    vertexDeletionLoss_pathGraph_three_one]
  decide

example : ¬ ((starGraph (0 : Fin 4)).induce ({(0 : Fin 4)}ᶜ : Set (Fin 4))).Connected := by
  rw [← vertexDeletionLoss_eq_one_iff (by simp) (starGraph (0 : Fin 4)) 0,
    vertexDeletionLoss_starGraph_four_zero]
  decide

example : totalDeletionLoss (pathGraph 3) = 4 ∧ totalDeletionLoss (pathGraph 4) = 6 ∧
    totalDeletionLoss (starGraph (0 : Fin 4)) = 6 :=
  ⟨totalDeletionLoss_pathGraph_three, totalDeletionLoss_pathGraph_four,
    totalDeletionLoss_starGraph_four⟩

end Witnesses

end PaperLib.SimpleGraph
