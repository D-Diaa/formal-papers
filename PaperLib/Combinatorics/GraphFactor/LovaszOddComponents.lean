module

public import PaperLib.Combinatorics.GraphFactor.ParityFactor

import PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Tactic.FinCases

/-!
# Cross-Edge Counts, Deleted-Vertex Components, and $(g, f)$-Odd Components

This module develops ordered cross-edge counts (`SimpleGraph.orderedEdgeCount`), ambient vertex
sets and `Finset`s of connected components of $G - U$ (`SimpleGraph.deletedCompVerts`,
`SimpleGraph.deletedCompFinset`), internal handshaking parity congruences, cross-edge degree bounds,
and Lovász's $(g, f)$-odd components (`SimpleGraph.IsLovaszOddComponent`,
`SimpleGraph.lovaszOddComponents`, `SimpleGraph.lovaszOddComponentsCard`), together with the
necessity direction of Lovász's $(g, f)$-factor theorem.

## Main declarations

- `SimpleGraph.orderedEdgeCount`, `SimpleGraph.orderedEdgeCount_def`,
  `SimpleGraph.orderedEdgeCount_comm`, `SimpleGraph.orderedEdgeCount_empty_left`,
  `SimpleGraph.orderedEdgeCount_empty_right`, `SimpleGraph.orderedEdgeCount_union_left`,
  `SimpleGraph.orderedEdgeCount_union_right`, `SimpleGraph.orderedEdgeCount_biUnion_left`,
  `SimpleGraph.orderedEdgeCount_eq_sum_ncard_neighborSet_inter`,
  `SimpleGraph.orderedEdgeCount_eq_sum_card_neighborFinset_inter`,
  `SimpleGraph.orderedEdgeCount_add_orderedEdgeCount_sdiff`,
  `SimpleGraph.even_orderedEdgeCount_self`: ordered adjacent-pair cross-edge counts between vertex
  sets, with symmetry, disjoint additivity, neighborhood-sum expansions, complement-subgraph
  splitting, and diagonal evenness.
- `SimpleGraph.deletedCompVerts`, `SimpleGraph.deletedCompFinset`,
  `SimpleGraph.sum_degree_deletedCompFinset_eq`,
  `SimpleGraph.sum_degree_deletedCompFinset_eq_of_disjoint`,
  `SimpleGraph.sum_degree_deletedCompFinset_modEq_two`,
  `SimpleGraph.sum_degree_deletedCompFinset_modEq_two_of_disjoint`,
  `SimpleGraph.orderedEdgeCount_add_sum_deletedCompVerts_left_le_sum_degree`,
  `SimpleGraph.orderedEdgeCount_add_sum_deletedCompVerts_right_le_sum_degree`: ambient vertex
  projections, pairwise disjointness, internal handshaking parity identities, and cross-edge degree
  bounds for connected components of $G - U$ and $G - (S \cup T)$.
- `SimpleGraph.IsLovaszOddComponent`, `SimpleGraph.lovaszOddComponents`,
  `SimpleGraph.lovaszOddComponentsCard`,
  `SimpleGraph.lovaszOddComponentsCard_self_empty_eq_oddHComponentsCard`: $(g, f)$-odd components
  of $G - (S \cup T)$, their count $q_{G, g, f}(S, T)$, and their reduction to
  `SimpleGraph.oddHComponentsCard` when $g = f$ and $T = \emptyset$.
- `SimpleGraph.isGFFactor_min_degree_iff`, `SimpleGraph.hasGFFactor_min_degree_iff`,
  `SimpleGraph.HasGFFactor.le_degree`,
  `SimpleGraph.HasGFFactor.lovaszOddComponentsCard_add_orderedEdgeCount_le`: truncation to
  $\min(f(v), d_G(v))$ and necessity of Lovász's $(g, f)$-factor condition.
-/

@[expose] public section

namespace SimpleGraph

section Helpers

private theorem even_ncard_of_involutive_aux {α : Type*} {s : Set α} (hs : s.Finite)
    (f : α → α) (hf_mem : ∀ x ∈ s, f x ∈ s) (hf_inv : ∀ x ∈ s, f (f x) = x)
    (hf_ne : ∀ x ∈ s, f x ≠ x) : Even s.ncard := by
  suffices ∀ n : ℕ, ∀ t : Set α, t.Finite → t.ncard = n →
      (∀ x ∈ t, f x ∈ t) → (∀ x ∈ t, f (f x) = x) → (∀ x ∈ t, f x ≠ x) → Even n from
    this s.ncard s hs rfl hf_mem hf_inv hf_ne
  intro n; refine Nat.strongRecOn n fun n ih t ht hcard hmem hinv hne ↦ ?_
  rcases t.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [Set.ncard_empty] at hcard; subst hcard; exact ⟨0, rfl⟩
  · let p : Set α := {x, f x}
    have hp_sub : p ⊆ t := fun y hy ↦ hy.elim (fun h ↦ h ▸ hx) (fun h ↦ h ▸ hmem x hx)
    have hp_card : p.ncard = 2 := Set.ncard_pair (hne x hx).symm
    have hsum : (t \ p).ncard + 2 = n := by
      rw [← hp_card, ← Set.ncard_union_eq Set.disjoint_sdiff_left ht.sdiff (Set.toFinite p),
        Set.sdiff_union_of_subset hp_sub, hcard]
    have ht'_mem : ∀ y ∈ t \ p, f y ∈ t \ p := fun y ⟨hyt, hyp⟩ ↦
      ⟨hmem y hyt, fun hfy ↦ by
        rcases hfy with hfx | hffx
        · exact hyp (Or.inr (by rw [← hinv y hyt, hfx]; rfl))
        · exact hyp (Or.inl (by rw [← hinv y hyt, hffx, hinv x hx]))⟩
    obtain ⟨r, hr⟩ := ih (t \ p).ncard (by omega) (t \ p) ht.sdiff rfl ht'_mem
      (fun y hy ↦ hinv y hy.1) (fun y hy ↦ hne y hy.1)
    exact ⟨r + 1, by omega⟩

private theorem deleteVerts_top_coe_adj_aux {W : Type*} {H : SimpleGraph W} {U : Set W}
    {a b : ((⊤ : H.Subgraph).deleteVerts U).verts} :
    ((⊤ : H.Subgraph).deleteVerts U).coe.Adj a b ↔ H.Adj a.1 b.1 := by
  change ((⊤ : H.Subgraph).deleteVerts U).Adj a.1 b.1 ↔ H.Adj a.1 b.1
  rw [Subgraph.deleteVerts_adj]
  exact ⟨fun ⟨_, _, _, _, hadj⟩ ↦ hadj,
    fun hadj ↦ ⟨Set.mem_univ _, a.2.2, Set.mem_univ _, b.2.2, hadj⟩⟩

end Helpers

section EdgeCountBetween

variable {V : Type*}

/-- The number of ordered adjacent vertex pairs `(u, v) ∈ A × B` in `G`. When `A` and `B` are
disjoint, this equals the number $e_G(A, B)$ of undirected edges of `G` with one endpoint in `A` and
one endpoint in `B`. -/
noncomputable def orderedEdgeCount' (G : SimpleGraph V) (A B : Set V) : ℕ :=
  {p : V × V | p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2}.ncard

theorem orderedEdgeCount_def' (G : SimpleGraph V) (A B : Set V) :
    G.orderedEdgeCount' A B = {p : V × V | p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2}.ncard := rfl

/-- Symmetry of `SimpleGraph.orderedEdgeCount` in its two vertex-set arguments. -/
theorem orderedEdgeCount_comm (G : SimpleGraph V) (A B : Set V) :
    G.orderedEdgeCount' A B = G.orderedEdgeCount' B A := by
  rw [orderedEdgeCount_def', orderedEdgeCount_def',
    ← Set.ncard_image_of_injective _ Prod.swap_injective]
  congr 1; ext ⟨u, v⟩
  simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  exact ⟨fun ⟨_, _, ⟨ha, hb, hab⟩, rfl, rfl⟩ ↦ ⟨hb, ha, hab.symm⟩,
    fun ⟨hu, hv, huv⟩ ↦ ⟨v, u, ⟨hv, hu, huv.symm⟩, rfl, rfl⟩⟩

@[simp]
theorem orderedEdgeCount_empty_left (G : SimpleGraph V) (B : Set V) :
    G.orderedEdgeCount' ∅ B = 0 := by
  have h : {p : V × V | p.1 ∈ (∅ : Set V) ∧ p.2 ∈ B ∧ G.Adj p.1 p.2} = ∅ := by ext; simp
  rw [orderedEdgeCount_def', h, Set.ncard_empty]

@[simp]
theorem orderedEdgeCount_empty_right (G : SimpleGraph V) (A : Set V) :
    G.orderedEdgeCount' A ∅ = 0 := by rw [orderedEdgeCount_comm, orderedEdgeCount_empty_left]

@[local simp]
private
theorem orderedEdgeCount_bot (A B : Set V) : (⊥ : SimpleGraph V).orderedEdgeCount' A B = 0 := by
  have h : {p : V × V | p.1 ∈ A ∧ p.2 ∈ B ∧ (⊥ : SimpleGraph V).Adj p.1 p.2} = ∅ := by ext; simp
  rw [orderedEdgeCount_def', h, Set.ncard_empty]

/-- Cross-edge count from a singleton `{u}` to `B` equals `(G.neighborSet u ∩ B).ncard`. -/
theorem orderedEdgeCount_singleton_left (G : SimpleGraph V) (u : V) (B : Set V) :
    G.orderedEdgeCount' {u} B = (G.neighborSet u ∩ B).ncard := by
  rw [orderedEdgeCount_def',
    ← Set.ncard_image_of_injective (G.neighborSet u ∩ B) (Prod.mk_right_injective u)]
  congr 1; ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_image, Set.mem_inter_iff,
    mem_neighborSet, Prod.mk.injEq]
  exact ⟨fun ⟨hau, hb, hab⟩ ↦ ⟨b, ⟨hau ▸ hab, hb⟩, hau.symm, rfl⟩,
    fun ⟨_, ⟨huc, hc⟩, hua, hcb⟩ ↦ ⟨hua.symm, hcb ▸ hc, hua ▸ hcb ▸ huc⟩⟩

/-- Cross-edge count from `A` to a singleton `{v}` equals `(G.neighborSet v ∩ A).ncard`. -/
theorem orderedEdgeCount_singleton_right (G : SimpleGraph V) (A : Set V) (v : V) :
    G.orderedEdgeCount' A {v} = (G.neighborSet v ∩ A).ncard := by
  rw [orderedEdgeCount_comm, orderedEdgeCount_singleton_left]

/-- Set-inclusion monotonicity of `SimpleGraph.orderedEdgeCount` on a finite vertex type. -/
theorem orderedEdgeCount_mono_set [Finite V] {G : SimpleGraph V} {A₁ A₂ B₁ B₂ : Set V}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) : G.orderedEdgeCount' A₁ B₁ ≤ G.orderedEdgeCount' A₂ B₂ :=
  Set.ncard_le_ncard (fun _ ⟨ha, hb, hadj⟩ ↦ ⟨hA ha, hB hb, hadj⟩) (Set.toFinite _)

/-- Subgraph monotonicity of `SimpleGraph.orderedEdgeCount` on a finite vertex type. -/
theorem orderedEdgeCount_mono_graph [Finite V] {F G : SimpleGraph V} (hFG : F ≤ G)
    (A B : Set V) : F.orderedEdgeCount' A B ≤ G.orderedEdgeCount' A B :=
  Set.ncard_le_ncard (fun _ ⟨ha, hb, hadj⟩ ↦ ⟨ha, hb, hFG hadj⟩) (Set.toFinite _)

/-- Disjoint additivity of `SimpleGraph.orderedEdgeCount` in the left argument. -/
theorem orderedEdgeCount_union_left [Finite V] (G : SimpleGraph V) {A₁ A₂ : Set V}
    (B : Set V) (hA : Disjoint A₁ A₂) :
    G.orderedEdgeCount' (A₁ ∪ A₂) B = G.orderedEdgeCount' A₁ B + G.orderedEdgeCount' A₂ B := by
  let P₁ := {p : V × V | p.1 ∈ A₁ ∧ p.2 ∈ B ∧ G.Adj p.1 p.2}
  let P₂ := {p : V × V | p.1 ∈ A₂ ∧ p.2 ∈ B ∧ G.Adj p.1 p.2}
  have hun : {p : V × V | p.1 ∈ A₁ ∪ A₂ ∧ p.2 ∈ B ∧ G.Adj p.1 p.2} = P₁ ∪ P₂ := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_union, P₁, P₂]; tauto
  have hdisj : Disjoint P₁ P₂ :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ Set.disjoint_left.mp hA h₁.1 h₂.1
  rw [orderedEdgeCount_def', hun, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    ← orderedEdgeCount_def', ← orderedEdgeCount_def']

/-- Disjoint additivity of `SimpleGraph.orderedEdgeCount` in the right argument. -/
theorem orderedEdgeCount_union_right [Finite V] (G : SimpleGraph V) (A : Set V) {B₁ B₂ : Set V}
    (hB : Disjoint B₁ B₂) :
    G.orderedEdgeCount' A (B₁ ∪ B₂) = G.orderedEdgeCount' A B₁ + G.orderedEdgeCount' A B₂ := by
  rw [orderedEdgeCount_comm, orderedEdgeCount_union_left G A hB,
    orderedEdgeCount_comm G B₁ A, orderedEdgeCount_comm G B₂ A]

/-- Finite pairwise-disjoint union expansion of `SimpleGraph.orderedEdgeCount` in the left
argument. -/
theorem orderedEdgeCount_biUnion_left [Finite V] {ι : Type*} (G : SimpleGraph V) (I : Finset ι)
    (A : ι → Set V) (B : Set V) (hdisj : (I : Set ι).PairwiseDisjoint A) :
    G.orderedEdgeCount' (⋃ i ∈ I, A i) B = ∑ i ∈ I, G.orderedEdgeCount' (A i) B := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i₀ s hi₀ ih =>
    have hdisj_i₀ : Disjoint (A i₀) (⋃ i ∈ s, A i) := Set.disjoint_iUnion₂_right.mpr fun j hj ↦
      hdisj (Finset.mem_insert_self i₀ s) (Finset.mem_insert_of_mem hj) (fun h ↦ hi₀ (h ▸ hj))
    rw [Finset.set_biUnion_insert, orderedEdgeCount_union_left G B hdisj_i₀, Finset.sum_insert hi₀,
      ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert i₀ s)))]

/-- Neighborhood-intersection `ncard` sum expansion of `SimpleGraph.orderedEdgeCount`. -/
theorem orderedEdgeCount_eq_sum_ncard_neighborSet_inter [Finite V] (G : SimpleGraph V)
    (A : Finset V) (B : Set V) :
    G.orderedEdgeCount' (A : Set V) B = ∑ u ∈ A, (G.neighborSet u ∩ B).ncard := by
  conv_lhs => rw [show (A : Set V) = ⋃ u ∈ A, ({u} : Set V) from by ext; simp]
  rw [orderedEdgeCount_biUnion_left G A _ B fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne]
  exact Finset.sum_congr rfl fun u _ ↦ orderedEdgeCount_singleton_left G u B

/-- `Finset` neighborhood-intersection sum expansion of `SimpleGraph.orderedEdgeCount` for a locally
finite graph `G`. -/
theorem orderedEdgeCount_eq_sum_card_neighborFinset_inter [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (A B : Finset V) :
    G.orderedEdgeCount' (A : Set V) (B : Set V) = ∑ u ∈ A, (G.neighborFinset u ∩ B).card := by
  let S : Finset (V × V) :=
    A.biUnion fun u ↦ (G.neighborFinset u ∩ B).map ⟨Prod.mk u, Prod.mk_right_injective u⟩
  have hcoe : {p : V × V | p.1 ∈ (A : Set V) ∧ p.2 ∈ (B : Set V) ∧ G.Adj p.1 p.2} =
      (S : Set (V × V)) := by ext ⟨u, v⟩; simp [S, and_left_comm, and_comm]
  rw [orderedEdgeCount_def', hcoe, Set.ncard_coe_finset, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun u _ ↦ Finset.card_map _
  · intro u₁ _ u₂ _ hne; refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hp₁; obtain ⟨_, _, h2⟩ := Finset.mem_map.mp hp₂
    exact (Prod.mk.inj h2).1.symm

/-- Cross-edge count from `(A : Set V)` to `Set.univ` equals `∑ u ∈ A, G.degree u`. -/
theorem orderedEdgeCount_univ_right [Finite V] (G : SimpleGraph V) [G.LocallyFinite]
    (A : Finset V) : G.orderedEdgeCount' (A : Set V) Set.univ = ∑ u ∈ A, G.degree u := by
  rw [orderedEdgeCount_eq_sum_ncard_neighborSet_inter]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [Set.inter_univ, G.ncard_neighborSet]

/-- Cross-edge count from `Set.univ` to `(B : Set V)` equals `∑ v ∈ B, G.degree v`. -/
theorem orderedEdgeCount_univ_left [Finite V] (G : SimpleGraph V) [G.LocallyFinite]
    (B : Finset V) : G.orderedEdgeCount' Set.univ (B : Set V) = ∑ v ∈ B, G.degree v := by
  rw [orderedEdgeCount_comm, orderedEdgeCount_univ_right]

/-- Splitting `G.orderedEdgeCount A B` across a spanning subgraph `F ≤ G` and its complement
`G \ F`. -/
theorem orderedEdgeCount_add_orderedEdgeCount_sdiff [Finite V] {F G : SimpleGraph V}
    (hFG : F ≤ G) (A B : Set V) :
    F.orderedEdgeCount' A B + (G \ F).orderedEdgeCount' A B = G.orderedEdgeCount' A B := by
  classical
  let P₁ := {p : V × V | p.1 ∈ A ∧ p.2 ∈ B ∧ F.Adj p.1 p.2}
  let P₂ := {p : V × V | p.1 ∈ A ∧ p.2 ∈ B ∧ (G \ F).Adj p.1 p.2}
  have hdisj : Disjoint P₁ P₂ :=
    Set.disjoint_left.mpr fun p h₁ h₂ ↦ ((sdiff_adj G F p.1 p.2).mp h₂.2.2).2 h₁.2.2
  have hun : P₁ ∪ P₂ = {p : V × V | p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2} := by
    ext p; simp only [Set.mem_union, Set.mem_ofPred_eq, sdiff_adj, P₁, P₂]
    exact ⟨fun h ↦ h.elim (fun ⟨a, b, f⟩ ↦ ⟨a, b, hFG f⟩) (fun ⟨a, b, g, _⟩ ↦ ⟨a, b, g⟩),
      fun ⟨a, b, g⟩ ↦ if f : F.Adj p.1 p.2 then Or.inl ⟨a, b, f⟩ else Or.inr ⟨a, b, g, f⟩⟩
  rw [orderedEdgeCount_def', orderedEdgeCount_def', orderedEdgeCount_def', ← hun,
    Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]

/-- For any finite vertex type, `G.orderedEdgeCount A A` is even (twice the number of edges induced
on `A`). -/
theorem even_orderedEdgeCount_self [Finite V] (G : SimpleGraph V) (A : Set V) :
    Even (G.orderedEdgeCount' A A) := by
  rw [orderedEdgeCount_def']
  refine even_ncard_of_involutive_aux (Set.toFinite _) Prod.swap ?_ (fun _ _ ↦ Prod.swap_swap _) ?_
  · rintro ⟨u, v⟩ ⟨hu, hv, huv⟩; exact ⟨hv, hu, huv.symm⟩
  · rintro ⟨u, v⟩ ⟨-, -, huv⟩ hswap; exact huv.ne (congrArg Prod.fst hswap).symm

end EdgeCountBetween

section DeletedComponentVerts

variable {V : Type*}

/-- The ambient vertex set `Subtype.val '' C.supp : Set V` of a connected component `C` of
`((⊤ : G.Subgraph).deleteVerts U).coe`. -/
def deletedCompVerts {G : SimpleGraph V} {U : Set V}
    (C : ((⊤ : G.Subgraph).deleteVerts U).coe.ConnectedComponent) : Set V := Subtype.val '' C.supp

theorem deletedCompVerts_def {G : SimpleGraph V} {U : Set V}
    (C : ((⊤ : G.Subgraph).deleteVerts U).coe.ConnectedComponent) :
    deletedCompVerts C = Subtype.val '' C.supp := rfl

@[simp, grind =]
theorem mem_deletedCompVerts_iff {G : SimpleGraph V} {U : Set V}
    {C : ((⊤ : G.Subgraph).deleteVerts U).coe.ConnectedComponent} {v : V} :
    v ∈ deletedCompVerts C ↔
      ∃ h : v ∈ ((⊤ : G.Subgraph).deleteVerts U).verts, ⟨v, h⟩ ∈ C.supp :=
  ⟨fun ⟨⟨_, hu⟩, hmem, rfl⟩ ↦ ⟨hu, hmem⟩, fun ⟨hv, hmem⟩ ↦ ⟨⟨v, hv⟩, hmem, rfl⟩⟩

/-- Every connected component of `G - U` has a nonempty ambient vertex set. -/
theorem deletedCompVerts_nonempty {G : SimpleGraph V} {U : Set V}
    (C : ((⊤ : G.Subgraph).deleteVerts U).coe.ConnectedComponent) : (deletedCompVerts C).Nonempty :=
  let ⟨u, hu⟩ := C.nonempty_supp; ⟨u.1, mem_deletedCompVerts_iff.mpr ⟨u.2, hu⟩⟩

/-- Every vertex in `deletedCompVerts C` lies outside the deleted vertex set `U`. -/
theorem notMem_of_mem_deletedCompVerts {G : SimpleGraph V} {U : Set V}
    {C : ((⊤ : G.Subgraph).deleteVerts U).coe.ConnectedComponent} {v : V}
    (hv : v ∈ deletedCompVerts C) : v ∉ U := (mem_deletedCompVerts_iff.mp hv).choose.2

/-- `deletedCompVerts C` is contained in `Uᶜ`. -/
theorem deletedCompVerts_subset_compl {G : SimpleGraph V} {U : Set V}
    (C : ((⊤ : G.Subgraph).deleteVerts U).coe.ConnectedComponent) : deletedCompVerts C ⊆ Uᶜ :=
  fun _ hv ↦ notMem_of_mem_deletedCompVerts hv

/-- `deletedCompVerts C` is disjoint from the deleted vertex set `U`. -/
theorem disjoint_deletedCompVerts_right {G : SimpleGraph V} {U : Set V}
    (C : ((⊤ : G.Subgraph).deleteVerts U).coe.ConnectedComponent) :
    Disjoint (deletedCompVerts C) U :=
  Set.disjoint_left.mpr fun _ hv ↦ notMem_of_mem_deletedCompVerts hv

/-- Two connected components of `G - U` sharing an ambient vertex are equal. -/
theorem eq_of_mem_deletedCompVerts {G : SimpleGraph V} {U : Set V}
    {C₁ C₂ : ((⊤ : G.Subgraph).deleteVerts U).coe.ConnectedComponent} {v : V}
    (h₁ : v ∈ deletedCompVerts C₁) (h₂ : v ∈ deletedCompVerts C₂) : C₁ = C₂ :=
  ConnectedComponent.eq_of_common_vertex (mem_deletedCompVerts_iff.mp h₁).choose_spec
    (mem_deletedCompVerts_iff.mp h₂).choose_spec

/-- Distinct connected components of `G - U` have disjoint ambient vertex sets. -/
theorem disjoint_deletedCompVerts {G : SimpleGraph V} {U : Set V}
    {C₁ C₂ : ((⊤ : G.Subgraph).deleteVerts U).coe.ConnectedComponent} (hne : C₁ ≠ C₂) :
    Disjoint (deletedCompVerts C₁) (deletedCompVerts C₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (eq_of_mem_deletedCompVerts h₁ h₂)

/-- The family `deletedCompVerts` is pairwise disjoint over all components of `G - U`. -/
theorem pairwiseDisjoint_deletedCompVerts (G : SimpleGraph V) (U : Set V) :
    (Set.univ : Set ((⊤ : G.Subgraph).deleteVerts U).coe.ConnectedComponent).PairwiseDisjoint
      deletedCompVerts := fun _ _ _ _ hne ↦ disjoint_deletedCompVerts hne

/-- `deletedCompVerts C` is closed under `G`-adjacency outside `U`. -/
theorem mem_deletedCompVerts_of_adj {G : SimpleGraph V} {U : Set V}
    {C : ((⊤ : G.Subgraph).deleteVerts U).coe.ConnectedComponent} {u w : V}
    (hu : u ∈ deletedCompVerts C) (hadj : G.Adj u w) (hw : w ∉ U) : w ∈ deletedCompVerts C := by
  obtain ⟨huV, huC⟩ := mem_deletedCompVerts_iff.mp hu
  refine mem_deletedCompVerts_iff.mpr ⟨⟨Set.mem_univ w, hw⟩, ?_⟩
  rw [ConnectedComponent.mem_supp_iff] at huC ⊢
  exact (ConnectedComponent.sound (deleteVerts_top_coe_adj_aux.mpr hadj).reachable).symm.trans huC

/-- The ambient vertex sets of all connected components of `G - U` partition `Uᶜ`. -/
theorem iUnion_deletedCompVerts (G : SimpleGraph V) (U : Set V) :
    (⋃ C : ((⊤ : G.Subgraph).deleteVerts U).coe.ConnectedComponent, deletedCompVerts C) = Uᶜ := by
  ext v; simp only [Set.mem_iUnion, Set.mem_compl_iff]
  exact ⟨fun ⟨_, hv⟩ ↦ notMem_of_mem_deletedCompVerts hv, fun hvU ↦
    let u : ((⊤ : G.Subgraph).deleteVerts U).verts := ⟨v, ⟨Set.mem_univ v, hvU⟩⟩
    ⟨((⊤ : G.Subgraph).deleteVerts U).coe.connectedComponentMk u,
      mem_deletedCompVerts_iff.mpr ⟨u.2, (ConnectedComponent.mem_supp_iff _ u).mpr rfl⟩⟩⟩

/-- For any spanning subgraph `F ≤ G` and component `C` of `G - U`, no `F`-edge connects
`deletedCompVerts C` to `(deletedCompVerts C ∪ U)ᶜ`. -/
theorem orderedEdgeCount_deletedCompVerts_compl_eq_zero {F G : SimpleGraph V} (hFG : F ≤ G)
    {U : Set V} (C : ((⊤ : G.Subgraph).deleteVerts U).coe.ConnectedComponent) :
    F.orderedEdgeCount' (deletedCompVerts C) (deletedCompVerts C ∪ U)ᶜ = 0 := by
  have h : {p : V × V | p.1 ∈ deletedCompVerts C ∧ p.2 ∈ (deletedCompVerts C ∪ U)ᶜ ∧
      F.Adj p.1 p.2} = ∅ := by
    ext ⟨u, w⟩; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union, not_or,
      Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hu hnot hF ↦ hnot.1 (mem_deletedCompVerts_of_adj hu (hFG hF) hnot.2)
  rw [orderedEdgeCount_def', h, Set.ncard_empty]

section FiniteDeletedComponents

variable [Finite V]

/-- The ambient vertex `Finset` of a connected component `C` of `G - U` on a finite vertex type. -/
noncomputable def deletedCompFinset {G : SimpleGraph V} {U : Set V}
    (C : ((⊤ : G.Subgraph).deleteVerts U).coe.ConnectedComponent) : Finset V :=
  (Set.toFinite (deletedCompVerts C)).toFinset

theorem deletedCompFinset_def {G : SimpleGraph V} {U : Set V}
    (C : ((⊤ : G.Subgraph).deleteVerts U).coe.ConnectedComponent) :
    deletedCompFinset C = (Set.toFinite (deletedCompVerts C)).toFinset := rfl

@[simp, grind =]
theorem coe_deletedCompFinset {G : SimpleGraph V} {U : Set V}
    (C : ((⊤ : G.Subgraph).deleteVerts U).coe.ConnectedComponent) :
    (deletedCompFinset C : Set V) = deletedCompVerts C := Set.Finite.coe_toFinset _

@[simp, grind =]
theorem mem_deletedCompFinset_iff {G : SimpleGraph V} {U : Set V}
    {C : ((⊤ : G.Subgraph).deleteVerts U).coe.ConnectedComponent} {v : V} :
    v ∈ deletedCompFinset C ↔ v ∈ deletedCompVerts C := Set.Finite.mem_toFinset _

/-- `(deletedCompFinset C).card` equals `(deletedCompVerts C).ncard`. -/
theorem card_deletedCompFinset {G : SimpleGraph V} {U : Set V}
    (C : ((⊤ : G.Subgraph).deleteVerts U).coe.ConnectedComponent) :
    (deletedCompFinset C).card = (deletedCompVerts C).ncard := (Set.ncard_eq_toFinset_card _ _).symm

/-- `deletedCompFinset C` is nonempty. -/
theorem deletedCompFinset_nonempty {G : SimpleGraph V} {U : Set V}
    (C : ((⊤ : G.Subgraph).deleteVerts U).coe.ConnectedComponent) :
    (deletedCompFinset C).Nonempty :=
  let ⟨v, hv⟩ := deletedCompVerts_nonempty C; ⟨v, mem_deletedCompFinset_iff.mpr hv⟩

/-- Degree sum identity on a connected component `C` of `G - U` for any locally finite spanning
subgraph `F ≤ G`. -/
theorem sum_degree_deletedCompFinset_eq {F G : SimpleGraph V} [F.LocallyFinite] (hFG : F ≤ G)
    {U : Set V} (C : ((⊤ : G.Subgraph).deleteVerts U).coe.ConnectedComponent) :
    (∑ u ∈ deletedCompFinset C, F.degree u) =
      F.orderedEdgeCount' (deletedCompVerts C) (deletedCompVerts C) +
        F.orderedEdgeCount' (deletedCompVerts C) U := by
  rw [← orderedEdgeCount_univ_right F (deletedCompFinset C), coe_deletedCompFinset,
    ← Set.union_compl_self (deletedCompVerts C ∪ U),
    orderedEdgeCount_union_right F _ disjoint_compl_right,
    orderedEdgeCount_deletedCompVerts_compl_eq_zero hFG C, add_zero,
    orderedEdgeCount_union_right F _ (disjoint_deletedCompVerts_right C)]

/-- Degree sum identity on a connected component `C` of `G - (S ∪ T)` for disjoint `S, T` and any
locally finite spanning subgraph `F ≤ G`. -/
theorem sum_degree_deletedCompFinset_eq_of_disjoint {F G : SimpleGraph V} [F.LocallyFinite]
    (hFG : F ≤ G) {S T : Set V} (hST : Disjoint S T)
    (C : ((⊤ : G.Subgraph).deleteVerts (S ∪ T)).coe.ConnectedComponent) :
    (∑ u ∈ deletedCompFinset C, F.degree u) =
      F.orderedEdgeCount' (deletedCompVerts C) (deletedCompVerts C) +
        F.orderedEdgeCount' (deletedCompVerts C) S +
        F.orderedEdgeCount' (deletedCompVerts C) T := by
  rw [sum_degree_deletedCompFinset_eq hFG C, orderedEdgeCount_union_right F _ hST, add_assoc]

/-- Handshaking parity congruence inside a connected component `C` of `G - U` for any locally
finite spanning subgraph `F ≤ G`. -/
theorem sum_degree_deletedCompFinset_modEq_two {F G : SimpleGraph V} [F.LocallyFinite]
    (hFG : F ≤ G) {U : Set V} (C : ((⊤ : G.Subgraph).deleteVerts U).coe.ConnectedComponent) :
    (∑ u ∈ deletedCompFinset C, F.degree u) ≡
      F.orderedEdgeCount' (deletedCompVerts C) U [MOD 2] := by
  rw [sum_degree_deletedCompFinset_eq hFG C]
  obtain ⟨r, hr⟩ := even_orderedEdgeCount_self F (deletedCompVerts C)
  rw [hr, Nat.ModEq]; omega

/-- Handshaking parity congruence inside a connected component `C` of `G - (S ∪ T)` for disjoint
`S, T` and any locally finite spanning subgraph `F ≤ G`. -/
theorem sum_degree_deletedCompFinset_modEq_two_of_disjoint {F G : SimpleGraph V} [F.LocallyFinite]
    (hFG : F ≤ G) {S T : Set V} (hST : Disjoint S T)
    (C : ((⊤ : G.Subgraph).deleteVerts (S ∪ T)).coe.ConnectedComponent) :
    (∑ u ∈ deletedCompFinset C, F.degree u) ≡
      F.orderedEdgeCount' (deletedCompVerts C) S +
        F.orderedEdgeCount' (deletedCompVerts C) T [MOD 2] := by
  rw [← orderedEdgeCount_union_right F _ hST]; exact sum_degree_deletedCompFinset_modEq_two hFG C

/-- For `S, T : Finset V`, any locally finite graph `H` on `V`, and any `Finset` `𝒞` of connected
components of `G - (S ∪ T)`, the cross-edges of `H` between `S` and `T` together with those between
`𝒞` and `S` are bounded by `∑ x ∈ S, H.degree x`. -/
theorem orderedEdgeCount_add_sum_deletedCompVerts_left_le_sum_degree (G H : SimpleGraph V)
    [H.LocallyFinite] {S T : Finset V}
    (𝒞 : Finset
      (((⊤ : G.Subgraph).deleteVerts ((S : Set V) ∪ (T : Set V))).coe.ConnectedComponent)) :
    H.orderedEdgeCount' (S : Set V) (T : Set V) +
      (∑ C ∈ 𝒞, H.orderedEdgeCount' (deletedCompVerts C) (S : Set V)) ≤ ∑ x ∈ S, H.degree x := by
  let U := (S : Set V) ∪ (T : Set V)
  have hdisj_C :
      (𝒞 : Set (((⊤ : G.Subgraph).deleteVerts U).coe.ConnectedComponent)).PairwiseDisjoint
        deletedCompVerts := (pairwiseDisjoint_deletedCompVerts G U).subset (Set.subset_univ _)
  have hdisj_T : Disjoint (T : Set V) (⋃ C ∈ 𝒞, deletedCompVerts C) :=
    Set.disjoint_iUnion₂_right.mpr fun C _ ↦
      ((disjoint_deletedCompVerts_right C).mono_right Set.subset_union_right).symm
  rw [H.orderedEdgeCount_comm (S : Set V) (T : Set V),
    ← H.orderedEdgeCount_biUnion_left 𝒞 deletedCompVerts (S : Set V) hdisj_C,
    ← H.orderedEdgeCount_union_left (S : Set V) hdisj_T, ← H.orderedEdgeCount_univ_left S]
  exact orderedEdgeCount_mono_set (Set.subset_univ _) Set.Subset.rfl

/-- Symmetric bound at `T`: for `S, T : Finset V`, any locally finite graph `H` on `V`, and any
`Finset` `𝒞` of connected components of `G - (S ∪ T)`, the cross-edges of `H` between `S` and `T`
together with those between `𝒞` and `T` are bounded by `∑ y ∈ T, H.degree y`. -/
theorem orderedEdgeCount_add_sum_deletedCompVerts_right_le_sum_degree (G H : SimpleGraph V)
    [H.LocallyFinite] {S T : Finset V}
    (𝒞 : Finset
      (((⊤ : G.Subgraph).deleteVerts ((S : Set V) ∪ (T : Set V))).coe.ConnectedComponent)) :
    H.orderedEdgeCount' (S : Set V) (T : Set V) +
      (∑ C ∈ 𝒞, H.orderedEdgeCount' (deletedCompVerts C) (T : Set V)) ≤ ∑ y ∈ T, H.degree y := by
  let U := (S : Set V) ∪ (T : Set V)
  have hdisj_C :
      (𝒞 : Set (((⊤ : G.Subgraph).deleteVerts U).coe.ConnectedComponent)).PairwiseDisjoint
        deletedCompVerts := (pairwiseDisjoint_deletedCompVerts G U).subset (Set.subset_univ _)
  have hdisj_S : Disjoint (S : Set V) (⋃ C ∈ 𝒞, deletedCompVerts C) :=
    Set.disjoint_iUnion₂_right.mpr fun C _ ↦
      ((disjoint_deletedCompVerts_right C).mono_right Set.subset_union_left).symm
  rw [← H.orderedEdgeCount_biUnion_left 𝒞 deletedCompVerts (T : Set V) hdisj_C,
    ← H.orderedEdgeCount_union_left (T : Set V) hdisj_S, ← H.orderedEdgeCount_univ_left T]
  exact orderedEdgeCount_mono_set (Set.subset_univ _) Set.Subset.rfl

end FiniteDeletedComponents

/-- Bridge between `SimpleGraph.compHSum` and `SimpleGraph.deletedCompFinset` on `[Fintype V]`. -/
theorem compHSum_eq_sum_deletedCompFinset [Fintype V] (G : SimpleGraph V) (h : V → ℕ) {U : Set V}
    (C : ((⊤ : G.Subgraph).deleteVerts U).coe.ConnectedComponent) :
    G.compHSum h C = ∑ u ∈ deletedCompFinset C, h u := by
  classical
  rw [G.compHSum_eq_sum h C]
  have himg : C.supp.toFinset.image Subtype.val = deletedCompFinset C := by
    ext v; simp [mem_deletedCompVerts_iff]
  rw [← himg, Finset.sum_image (fun _ _ _ _ heq ↦ Subtype.ext heq)]

end DeletedComponentVerts

section LovaszOddComponents

variable {V : Type*} [Finite V]

/-- A connected component `C` of `G - (S ∪ T)` is a **`(g, f)`-odd component** with respect to
`(S, T)` if `g u = f u` for every `u ∈ deletedCompVerts C` and
`(∑ u ∈ deletedCompFinset C, f u) + G.orderedEdgeCount (deletedCompVerts C) T` is odd. -/
def IsLovaszOddComponent (G : SimpleGraph V) (g f : V → ℕ) (S T : Set V)
    (C : ((⊤ : G.Subgraph).deleteVerts (S ∪ T)).coe.ConnectedComponent) : Prop :=
  (∀ u ∈ deletedCompVerts C, g u = f u) ∧
    Odd ((∑ u ∈ deletedCompFinset C, f u) + G.orderedEdgeCount' (deletedCompVerts C) T)

theorem isLovaszOddComponent_def (G : SimpleGraph V) (g f : V → ℕ) (S T : Set V)
    (C : ((⊤ : G.Subgraph).deleteVerts (S ∪ T)).coe.ConnectedComponent) :
    G.IsLovaszOddComponent g f S T C = ((∀ u ∈ deletedCompVerts C, g u = f u) ∧
      Odd ((∑ u ∈ deletedCompFinset C, f u) + G.orderedEdgeCount' (deletedCompVerts C) T)) := rfl

@[simp, grind =]
theorem isLovaszOddComponent_iff {G : SimpleGraph V} {g f : V → ℕ} {S T : Set V}
    {C : ((⊤ : G.Subgraph).deleteVerts (S ∪ T)).coe.ConnectedComponent} :
    G.IsLovaszOddComponent g f S T C ↔ (∀ u ∈ deletedCompVerts C, g u = f u) ∧
      Odd ((∑ u ∈ deletedCompFinset C, f u) + G.orderedEdgeCount' (deletedCompVerts C) T) := Iff.rfl

/-- The set of `(g, f)`-odd connected components of `G - (S ∪ T)` with respect to `(S, T)`. -/
def lovaszOddComponents (G : SimpleGraph V) (g f : V → ℕ) (S T : Set V) :
    Set ((⊤ : G.Subgraph).deleteVerts (S ∪ T)).coe.ConnectedComponent :=
  {C | G.IsLovaszOddComponent g f S T C}

theorem lovaszOddComponents_def (G : SimpleGraph V) (g f : V → ℕ) (S T : Set V) :
    G.lovaszOddComponents g f S T = {C | G.IsLovaszOddComponent g f S T C} := rfl

@[simp, grind =]
theorem mem_lovaszOddComponents_iff {G : SimpleGraph V} {g f : V → ℕ} {S T : Set V}
    {C : ((⊤ : G.Subgraph).deleteVerts (S ∪ T)).coe.ConnectedComponent} :
    C ∈ G.lovaszOddComponents g f S T ↔ G.IsLovaszOddComponent g f S T C := Iff.rfl

/-- The number $q_{G, g, f}(S, T)$ of `(g, f)`-odd connected components of `G - (S ∪ T)`. -/
noncomputable def lovaszOddComponentsCard (G : SimpleGraph V) (g f : V → ℕ) (S T : Set V) : ℕ :=
  (G.lovaszOddComponents g f S T).ncard

theorem lovaszOddComponentsCard_def (G : SimpleGraph V) (g f : V → ℕ) (S T : Set V) :
    G.lovaszOddComponentsCard g f S T = (G.lovaszOddComponents g f S T).ncard := rfl

/-- The number of `(g, f)`-odd components of `G - (S ∪ T)` is at most `G.componentsCard (S ∪ T)`. -/
theorem lovaszOddComponentsCard_le_componentsCard (G : SimpleGraph V) (g f : V → ℕ)
    (S T : Set V) : G.lovaszOddComponentsCard g f S T ≤ G.componentsCard (S ∪ T) := by
  have : Finite ((⊤ : G.Subgraph).deleteVerts (S ∪ T)).coe.ConnectedComponent :=
    Finite.of_surjective _ Quot.mk_surjective
  rw [lovaszOddComponentsCard_def, componentsCard_eq_natCard_deleteVerts, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)

end LovaszOddComponents

section LovaszOddHBridge

variable {V : Type*} [Fintype V]

/-- When `g = f` and `T = ∅`, `G.lovaszOddComponentsCard f f S ∅` agrees with
`G.oddHComponentsCard f S`. -/
theorem lovaszOddComponentsCard_self_empty_eq_oddHComponentsCard (G : SimpleGraph V) (f : V → ℕ)
    (S : Set V) : G.lovaszOddComponentsCard f f S ∅ = G.oddHComponentsCard f S := by
  rw [lovaszOddComponentsCard_def, lovaszOddComponents_def]
  have h : ∀ (U : Set V), U = S →
      {C : ((⊤ : G.Subgraph).deleteVerts U).coe.ConnectedComponent |
        (∀ u ∈ deletedCompVerts C, f u = f u) ∧
          Odd ((∑ u ∈ deletedCompFinset C, f u) +
            G.orderedEdgeCount' (deletedCompVerts C) ∅)}.ncard = G.oddHComponentsCard f S := by
    rintro _ rfl; rw [oddHComponentsCard_def]; congr 1; ext C
    simp [compHSum_eq_sum_deletedCompFinset]
  exact h (S ∪ ∅) (Set.union_empty S)

end LovaszOddHBridge

section LovaszNecessity

variable {V : Type*} [Finite V]

/-- Replacing the upper capacity `f v` by `min (f v) (G.degree v)` preserves `IsGFFactor` on any
finite vertex type and locally finite ambient graph `G`. -/
theorem isGFFactor_min_degree_iff {F G : SimpleGraph V} [G.LocallyFinite] {g f : V → ℕ} :
    F.IsGFFactor g (fun v ↦ min (f v) (G.degree v)) G ↔ F.IsGFFactor g f G := by
  simp only [isGFFactor_iff, le_min_iff]
  refine and_congr_right fun hFG ↦ forall_congr' fun v ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by
    rw [← G.ncard_neighborSet v]
    exact Set.ncard_le_ncard (neighborSet_mono hFG v) (Set.toFinite _)⟩⟩

/-- Replacing `f v` by `min (f v) (G.degree v)` preserves `HasGFFactor` on any finite locally
finite graph `G`. -/
theorem hasGFFactor_min_degree_iff {G : SimpleGraph V} [G.LocallyFinite] {g f : V → ℕ} :
    G.HasGFFactor g (fun v ↦ min (f v) (G.degree v)) ↔ G.HasGFFactor g f := by
  simp_rw [hasGFFactor_iff, isGFFactor_min_degree_iff]

/-- Every graph with a `(g, f)`-factor satisfies `g v ≤ G.degree v` at every vertex `v`. -/
theorem HasGFFactor.le_degree {G : SimpleGraph V} [G.LocallyFinite] {g f : V → ℕ}
    (hGF : G.HasGFFactor g f) (v : V) : g v ≤ G.degree v := by
  obtain ⟨F, hF⟩ := hGF; rw [← G.ncard_neighborSet v]
  exact (hF.le_ncard_neighborSet v).trans
    (Set.ncard_le_ncard (neighborSet_mono hF.le v) (Set.toFinite _))

/-- Necessity direction of Lovász's `(g, f)`-factor theorem: if `G` has a `(g, f)`-factor, then
every pair of disjoint subsets `S, T : Finset V` satisfies Lovász's inequality. -/
theorem HasGFFactor.lovaszOddComponentsCard_add_orderedEdgeCount_le
    {G : SimpleGraph V} [G.LocallyFinite] {g f : V → ℕ} (hGF : G.HasGFFactor g f)
    {S T : Finset V} (hST : Disjoint S T) :
    G.lovaszOddComponentsCard g f S T + G.orderedEdgeCount' S T ≤
      (∑ x ∈ S, f x) + ∑ y ∈ T, (G.degree y - g y) := by
  obtain ⟨F, hF⟩ := hGF; let J : SimpleGraph V := G \ F
  have hLF_F : F.LocallyFinite := fun v ↦ Fintype.ofFinite (F.neighborSet v)
  have hLF_J : J.LocallyFinite := fun v ↦ Fintype.ofFinite (J.neighborSet v)
  have hdeg_add : ∀ v : V, F.degree v + J.degree v = G.degree v := fun v ↦ by
    rw [← F.ncard_neighborSet, ← J.ncard_neighborSet, ← G.ncard_neighborSet,
      neighborSet_sdiff, add_comm]
    exact Set.ncard_sdiff_add_ncard_of_subset (neighborSet_mono hF.le v) (Set.toFinite _)
  let 𝒞 := (Set.toFinite (G.lovaszOddComponents g f S T)).toFinset
  have hq : G.lovaszOddComponentsCard g f S T = 𝒞.card :=
    Set.ncard_eq_toFinset_card _ (Set.toFinite _)
  have hcomp_ge_one : ∀ C ∈ 𝒞,
      1 ≤ F.orderedEdgeCount' (deletedCompVerts C) S +
        J.orderedEdgeCount' (deletedCompVerts C) T := fun C hC ↦ by
    obtain ⟨hgf_eq, hodd⟩ := (Set.Finite.mem_toFinset _).mp hC
    have hf_eq_deg : ∑ u ∈ deletedCompFinset C, f u = ∑ u ∈ deletedCompFinset C, F.degree u :=
      Finset.sum_congr rfl fun u hu ↦ by
        have := hgf_eq u (mem_deletedCompFinset_iff.mp hu)
        have h1 := hF.le_ncard_neighborSet u; have h2 := hF.ncard_neighborSet_le u
        rw [F.ncard_neighborSet] at h1 h2; omega
    have hsum_F := sum_degree_deletedCompFinset_eq_of_disjoint hF.le (Finset.disjoint_coe.mpr hST) C
    have hsplit_T : F.orderedEdgeCount' (deletedCompVerts C) T +
        J.orderedEdgeCount' (deletedCompVerts C) T = G.orderedEdgeCount' (deletedCompVerts C) T :=
      orderedEdgeCount_add_orderedEdgeCount_sdiff hF.le (deletedCompVerts C) T
    obtain ⟨r, hr⟩ := even_orderedEdgeCount_self F (deletedCompVerts C)
    obtain ⟨m, hm⟩ := hodd; omega
  have hcard_le : 𝒞.card ≤ ∑ C ∈ 𝒞,
      (F.orderedEdgeCount' (deletedCompVerts C) S +
        J.orderedEdgeCount' (deletedCompVerts C) T) := by simpa using Finset.sum_le_sum hcomp_ge_one
  have hST_split : F.orderedEdgeCount' S T + J.orderedEdgeCount' S T = G.orderedEdgeCount' S T :=
    orderedEdgeCount_add_orderedEdgeCount_sdiff hF.le S T
  have hS_bound := orderedEdgeCount_add_sum_deletedCompVerts_left_le_sum_degree G F 𝒞
  have hT_bound := orderedEdgeCount_add_sum_deletedCompVerts_right_le_sum_degree G J 𝒞
  have hS_f : ∑ x ∈ S, F.degree x ≤ ∑ x ∈ S, f x :=
    Finset.sum_le_sum fun x _ ↦ by simpa [F.ncard_neighborSet] using hF.ncard_neighborSet_le x
  have hT_g : ∑ y ∈ T, J.degree y ≤ ∑ y ∈ T, (G.degree y - g y) := Finset.sum_le_sum fun y _ ↦ by
    have h1 := hF.le_ncard_neighborSet y; rw [F.ncard_neighborSet] at h1; have := hdeg_add y; omega
  rw [← hq, Finset.sum_add_distrib] at hcard_le; omega

end LovaszNecessity

end SimpleGraph
