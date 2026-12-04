/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import TauCeti.Combinatorics.Enumerative.PerfectMatching

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Pairing-Hamiltonian Property of Simple Graphs

This module develops the Pairing-Hamiltonian property (PH-property) for finite simple graphs on
Mathlib's `SimpleGraph` and `Subgraph.IsPerfectMatching`, together with the canonical bridge to
`TauCeti.PerfectMatching` and `TauCeti.orbitCount`.

## Main declarations

* `SimpleGraph.IsHamiltonianCompletion`: predicate that a subgraph `N` of `G` is a perfect matching
  disjoint from a pairing `M` of `K_G` whose union `M ∪ N` is a Hamiltonian cycle.
* `SimpleGraph.IsPairingHamiltonian`: predicate that a finite simple graph `G` has even order at
  least four and every pairing of `K_G` admits a Hamiltonian completion in `G`.
* `SimpleGraph.Subgraph.IsPerfectMatching.toPerfectMatching`,
  `SimpleGraph.matchingSubgraphOfPerm`, `SimpleGraph.matchingSubgraphTop`,
  `SimpleGraph.perfectMatchingSubgraphEquiv`, `SimpleGraph.pairingEquivPerfectMatching`:
  canonical equivalence between spanning-matching subgraphs and fixed-point-free involutions.
* `SimpleGraph.isHamiltonianCompletion_iff_connected`,
  `SimpleGraph.isHamiltonianCompletion_iff_isHamiltonian`,
  `SimpleGraph.isHamiltonianCompletion_iff_walk_completeGraph`,
  `SimpleGraph.isPairingHamiltonian_iff_perfectMatching`: characterizations via connectivity,
  Hamiltonicity, and permutation orbit counts.
* `SimpleGraph.IsPairingHamiltonian.mono`, `SimpleGraph.Iso.isPairingHamiltonian_iff`,
  `SimpleGraph.IsPairingHamiltonian.isHamiltonian`, `SimpleGraph.IsPairingHamiltonian.connected`:
  monotonicity, isomorphism invariance, Hamiltonicity, and connectedness.
* `SimpleGraph.isPairingHamiltonian_completeGraph`,
  `SimpleGraph.isPairingHamiltonian_cycleGraph_four`,
  `SimpleGraph.not_isPairingHamiltonian_completeGraph_fin_two`,
  `SimpleGraph.not_isPairingHamiltonian_cycleGraph_six`: canonical positive and negative witnesses.
-/

public section

open Finset Function
open TauCeti (IsPerfectMatching PerfectMatching)

namespace SimpleGraph

section CoreDefs

variable {V : Type*}

/-- A subgraph `N` of `G` is a *Hamiltonian completion* of a pairing `M` of the complete graph
`completeGraph V` if `N` is a perfect matching of `G`, `M` and `N` are edge-disjoint, and
`M ∪ N` is a Hamiltonian cycle on `V`. -/
def IsHamiltonianCompletion (G : SimpleGraph V) (M : (completeGraph V).Subgraph)
    (N : G.Subgraph) : Prop :=
  N.IsPerfectMatching ∧ Disjoint M.edgeSet N.edgeSet ∧
    ∃ a : V, ∃ p : (M.spanningCoe ⊔ N.spanningCoe).Walk a a,
      p.IsCycle ∧ ∀ v : V, v ∈ p.support

/-- Definitional expansion of `SimpleGraph.IsHamiltonianCompletion`. -/
theorem isHamiltonianCompletion_def (G : SimpleGraph V) (M : (completeGraph V).Subgraph)
    (N : G.Subgraph) :
    IsHamiltonianCompletion G M N =
      (N.IsPerfectMatching ∧ Disjoint M.edgeSet N.edgeSet ∧
        ∃ a : V, ∃ p : (M.spanningCoe ⊔ N.spanningCoe).Walk a a,
          p.IsCycle ∧ ∀ v : V, v ∈ p.support) := by rfl

/-- A Hamiltonian completion is a perfect matching of `G`. -/
theorem IsHamiltonianCompletion.isPerfectMatching {G : SimpleGraph V}
    {M : (completeGraph V).Subgraph} {N : G.Subgraph}
    (h : IsHamiltonianCompletion G M N) : N.IsPerfectMatching := h.1

/-- A Hamiltonian completion is edge-disjoint from the pairing `M`. -/
theorem IsHamiltonianCompletion.disjoint_edgeSet {G : SimpleGraph V}
    {M : (completeGraph V).Subgraph} {N : G.Subgraph}
    (h : IsHamiltonianCompletion G M N) : Disjoint M.edgeSet N.edgeSet := h.2.1

/-- A Hamiltonian completion in a spanning subgraph `G ≤ H` maps to a Hamiltonian completion in
`H` with the same underlying edge set. -/
theorem IsHamiltonianCompletion.mono {G H : SimpleGraph V} (hle : G ≤ H)
    {M : (completeGraph V).Subgraph} {N : G.Subgraph} (h : IsHamiltonianCompletion G M N) :
    IsHamiltonianCompletion H M (N.map (Hom.ofLE hle)) := by
  obtain ⟨hN, hdisj, a, p, hp_cyc, hp_supp⟩ := h
  have hadj : ∀ u v : V, (N.map (Hom.ofLE hle)).Adj u v ↔ N.Adj u v := by
    intro u v
    constructor
    · rintro ⟨_, _, huv, rfl, rfl⟩
      exact huv
    · intro huv
      exact ⟨u, v, huv, rfl, rfl⟩
  have hedge : (N.map (Hom.ofLE hle)).edgeSet = N.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | h u v => exact hadj u v
  have hspan : (N.map (Hom.ofLE hle)).spanningCoe = N.spanningCoe := by
    ext u v
    exact hadj u v
  refine ⟨?_, hedge ▸ hdisj, a, ?_⟩
  · rw [Subgraph.isPerfectMatching_iff]
    intro v
    obtain ⟨w, hw, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hN v
    exact ⟨w, (hadj v w).mpr hw, fun w' hw' ↦ huniq w' ((hadj v w').mp hw')⟩
  · rw [hspan]
    exact ⟨p, hp_cyc, hp_supp⟩

variable [Fintype V]

/-- A finite simple graph `G` has the *Pairing-Hamiltonian property* (`PH`) if `G` has even order
at least four and every perfect matching `M` of `completeGraph V` admits a Hamiltonian completion
`N` in `G`. -/
def IsPairingHamiltonian (G : SimpleGraph V) : Prop :=
  Even (Fintype.card V) ∧ 4 ≤ Fintype.card V ∧
    ∀ M : (completeGraph V).Subgraph, M.IsPerfectMatching →
      ∃ N : G.Subgraph, IsHamiltonianCompletion G M N

/-- Definitional expansion of `SimpleGraph.IsPairingHamiltonian`. -/
theorem isPairingHamiltonian_def (G : SimpleGraph V) :
    G.IsPairingHamiltonian =
      (Even (Fintype.card V) ∧ 4 ≤ Fintype.card V ∧
        ∀ M : (completeGraph V).Subgraph, M.IsPerfectMatching →
          ∃ N : G.Subgraph, IsHamiltonianCompletion G M N) := by rfl

/-- A Pairing-Hamiltonian graph has even vertex cardinality. -/
theorem IsPairingHamiltonian.even_card {G : SimpleGraph V} (hG : G.IsPairingHamiltonian) :
    Even (Fintype.card V) := hG.1

/-- A Pairing-Hamiltonian graph has at least four vertices. -/
theorem IsPairingHamiltonian.four_le_card {G : SimpleGraph V} (hG : G.IsPairingHamiltonian) :
    4 ≤ Fintype.card V := hG.2.1

/-- Every pairing of a Pairing-Hamiltonian graph admits a Hamiltonian completion in `G`. -/
theorem IsPairingHamiltonian.exists_completion {G : SimpleGraph V} (hG : G.IsPairingHamiltonian)
    {M : (completeGraph V).Subgraph} (hM : M.IsPerfectMatching) :
    ∃ N : G.Subgraph, IsHamiltonianCompletion G M N :=
  hG.2.2 M hM

/-- A Pairing-Hamiltonian graph has a nonempty vertex set. -/
theorem IsPairingHamiltonian.nonempty {G : SimpleGraph V} (hG : G.IsPairingHamiltonian) :
    Nonempty V :=
  Fintype.card_pos_iff.mp (by have := hG.four_le_card; omega)

/-- If `G` is not of even order, it is not Pairing-Hamiltonian. -/
theorem not_isPairingHamiltonian_of_not_even {G : SimpleGraph V} (h : ¬Even (Fintype.card V)) :
    ¬G.IsPairingHamiltonian := fun hG ↦ h hG.even_card

/-- A graph on fewer than four vertices is not Pairing-Hamiltonian. -/
theorem not_isPairingHamiltonian_of_card_lt_four {G : SimpleGraph V} (h : Fintype.card V < 4) :
    ¬G.IsPairingHamiltonian := fun hG ↦ by have := hG.four_le_card; omega

end CoreDefs

section InvolutionBridge

variable {V : Type*}

/-- Extract the fixed-point-free involution `Equiv.Perm V` associated with a perfect-matching
subgraph `M : G.Subgraph`. -/
noncomputable def Subgraph.IsPerfectMatching.toPerm {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsPerfectMatching) : Equiv.Perm V where
  toFun v := (Subgraph.isPerfectMatching_iff.mp hM v).choose
  invFun v := (Subgraph.isPerfectMatching_iff.mp hM v).choose
  left_inv v := by
    have hv : M.Adj v (Subgraph.isPerfectMatching_iff.mp hM v).choose :=
      (Subgraph.isPerfectMatching_iff.mp hM v).choose_spec.1
    exact ((Subgraph.isPerfectMatching_iff.mp hM _).choose_spec.2 v hv.symm).symm
  right_inv v := by
    have hv : M.Adj v (Subgraph.isPerfectMatching_iff.mp hM v).choose :=
      (Subgraph.isPerfectMatching_iff.mp hM v).choose_spec.1
    exact ((Subgraph.isPerfectMatching_iff.mp hM _).choose_spec.2 v hv.symm).symm

/-- Characterization of `toPerm` application via subgraph adjacency. -/
@[simp]
theorem Subgraph.IsPerfectMatching.toPerm_apply_eq_iff {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsPerfectMatching) {v w : V} : hM.toPerm v = w ↔ M.Adj v w := by
  change (Subgraph.isPerfectMatching_iff.mp hM v).choose = w ↔ M.Adj v w
  have hspec := (Subgraph.isPerfectMatching_iff.mp hM v).choose_spec
  exact ⟨fun h ↦ h ▸ hspec.1, fun h ↦ (hspec.2 w h).symm⟩

/-- Every vertex is adjacent in `M` to its image under `toPerm`. -/
theorem Subgraph.IsPerfectMatching.adj_toPerm {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsPerfectMatching) (v : V) : M.Adj v (hM.toPerm v) :=
  (hM.toPerm_apply_eq_iff).mp rfl

/-- Every vertex is adjacent in `G` to its image under `toPerm`. -/
theorem Subgraph.IsPerfectMatching.graph_adj_toPerm {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsPerfectMatching) (v : V) : G.Adj v (hM.toPerm v) :=
  M.adj_sub (hM.adj_toPerm v)

/-- Bundle a perfect-matching subgraph `M : G.Subgraph` as a `TauCeti.PerfectMatching V`. -/
noncomputable def Subgraph.IsPerfectMatching.toPerfectMatching {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsPerfectMatching) : PerfectMatching V :=
  ⟨hM.toPerm, TauCeti.isPerfectMatching_iff.mpr
    ⟨fun v ↦ (hM.toPerm_apply_eq_iff).mpr (hM.adj_toPerm v).symm,
     fun v h ↦ M.loopless.irrefl v ((hM.toPerm_apply_eq_iff).mp h)⟩⟩

/-- Evaluation of `toPerfectMatching` matches subgraph adjacency. -/
@[simp]
theorem Subgraph.IsPerfectMatching.toPerfectMatching_apply_eq_iff {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsPerfectMatching) {v w : V} :
    hM.toPerfectMatching.val v = w ↔ M.Adj v w :=
  hM.toPerm_apply_eq_iff

/-- Build the spanning-matching subgraph of `G` induced by a `TauCeti.PerfectMatching V`
satisfying `∀ v, G.Adj v (f.val v)`. -/
def matchingSubgraphOfPerm {G : SimpleGraph V} (f : PerfectMatching V)
    (hf : ∀ v, G.Adj v (f.val v)) : G.Subgraph where
  verts := Set.univ
  Adj v w := f.val v = w
  adj_sub {_ _} h := h ▸ hf _
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h ↦ f.apply_eq_of_apply_eq h⟩

/-- Vertex set of `matchingSubgraphOfPerm`. -/
@[simp, grind =]
theorem matchingSubgraphOfPerm_verts {G : SimpleGraph V} (f : PerfectMatching V)
    (hf : ∀ v, G.Adj v (f.val v)) : (matchingSubgraphOfPerm f hf).verts = Set.univ := by rfl

/-- Adjacency characterization of `matchingSubgraphOfPerm`. -/
@[simp, grind =]
theorem matchingSubgraphOfPerm_adj {G : SimpleGraph V} (f : PerfectMatching V)
    (hf : ∀ v, G.Adj v (f.val v)) {v w : V} :
    (matchingSubgraphOfPerm f hf).Adj v w ↔ f.val v = w := by rfl

/-- `matchingSubgraphOfPerm f hf` is a perfect matching of `G`. -/
theorem isPerfectMatching_matchingSubgraphOfPerm {G : SimpleGraph V} (f : PerfectMatching V)
    (hf : ∀ v, G.Adj v (f.val v)) : (matchingSubgraphOfPerm f hf).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro v
  exact ⟨f.val v, rfl, fun _ (h : f.val v = _) ↦ h.symm⟩

/-- Extracting the `TauCeti.PerfectMatching` of `matchingSubgraphOfPerm f hf` recovers `f`. -/
@[simp]
theorem toPerfectMatching_matchingSubgraphOfPerm {G : SimpleGraph V} (f : PerfectMatching V)
    (hf : ∀ v, G.Adj v (f.val v)) :
    (isPerfectMatching_matchingSubgraphOfPerm f hf).toPerfectMatching = f := by
  apply Subtype.ext
  ext v
  exact (isPerfectMatching_matchingSubgraphOfPerm f hf).toPerfectMatching_apply_eq_iff.mpr rfl

/-- Every `TauCeti.PerfectMatching V` induces a spanning-matching subgraph of `completeGraph V`. -/
def matchingSubgraphTop (f : PerfectMatching V) : (completeGraph V).Subgraph :=
  matchingSubgraphOfPerm f (fun v ↦ (f.apply_ne v).symm)

/-- Vertex set of `matchingSubgraphTop`. -/
@[simp, grind =]
theorem matchingSubgraphTop_verts (f : PerfectMatching V) :
    (matchingSubgraphTop f).verts = Set.univ := by rfl

/-- Adjacency characterization of `matchingSubgraphTop`. -/
@[simp, grind =]
theorem matchingSubgraphTop_adj (f : PerfectMatching V) {v w : V} :
    (matchingSubgraphTop f).Adj v w ↔ f.val v = w := by rfl

/-- `matchingSubgraphTop f` is a perfect matching of `completeGraph V`. -/
theorem isPerfectMatching_matchingSubgraphTop (f : PerfectMatching V) :
    (matchingSubgraphTop f).IsPerfectMatching :=
  isPerfectMatching_matchingSubgraphOfPerm f _

/-- Extracting the `TauCeti.PerfectMatching` of `matchingSubgraphTop f` recovers `f`. -/
@[simp]
theorem toPerfectMatching_matchingSubgraphTop (f : PerfectMatching V) :
    (isPerfectMatching_matchingSubgraphTop f).toPerfectMatching = f :=
  toPerfectMatching_matchingSubgraphOfPerm f _

/-- Equivalence between perfect-matching subgraphs of `G` and `TauCeti.PerfectMatching V`
compatible with `G.Adj`. -/
noncomputable def perfectMatchingSubgraphEquiv (G : SimpleGraph V) :
    {M : G.Subgraph // M.IsPerfectMatching} ≃
      {f : PerfectMatching V // ∀ v, G.Adj v (f.val v)} where
  toFun M := ⟨M.2.toPerfectMatching, M.2.graph_adj_toPerm⟩
  invFun f := ⟨matchingSubgraphOfPerm f.1 f.2, isPerfectMatching_matchingSubgraphOfPerm f.1 f.2⟩
  left_inv M := by
    apply Subtype.ext
    ext v w
    · simp [M.2.2 v]
    · simp
  right_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    ext v
    simp

/-- Evaluation of `perfectMatchingSubgraphEquiv` in the forward direction. -/
@[simp, grind =]
theorem perfectMatchingSubgraphEquiv_apply_val {G : SimpleGraph V}
    (M : {M : G.Subgraph // M.IsPerfectMatching}) (v : V) :
    (perfectMatchingSubgraphEquiv G M).1.val v = M.2.toPerfectMatching.val v := by rfl

/-- Evaluation of `perfectMatchingSubgraphEquiv` in the inverse direction. -/
@[simp, grind =]
theorem perfectMatchingSubgraphEquiv_symm_apply_adj {G : SimpleGraph V}
    (f : {f : PerfectMatching V // ∀ v, G.Adj v (f.val v)}) {v w : V} :
    ((perfectMatchingSubgraphEquiv G).symm f).1.Adj v w ↔ f.1.val v = w := by rfl

/-- Equivalence between pairings of `completeGraph V` and `TauCeti.PerfectMatching V`. -/
noncomputable def pairingEquivPerfectMatching (V : Type*) :
    {M : (completeGraph V).Subgraph // M.IsPerfectMatching} ≃ PerfectMatching V :=
  (perfectMatchingSubgraphEquiv (completeGraph V)).trans
    { toFun := Subtype.val
      invFun := fun f ↦ ⟨f, fun v ↦ (f.apply_ne v).symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Evaluation of `pairingEquivPerfectMatching` in the forward direction. -/
@[simp, grind =]
theorem pairingEquivPerfectMatching_apply_val {V : Type*}
    (M : {M : (completeGraph V).Subgraph // M.IsPerfectMatching}) (v : V) :
    (pairingEquivPerfectMatching V M).val v = M.2.toPerfectMatching.val v := by rfl

/-- Evaluation of `pairingEquivPerfectMatching` in the inverse direction. -/
@[simp, grind =]
theorem pairingEquivPerfectMatching_symm_apply_adj {V : Type*} (f : PerfectMatching V)
    {v w : V} : ((pairingEquivPerfectMatching V).symm f).1.Adj v w ↔ f.val v = w := by rfl

/-- Edge-disjointness of two perfect matchings is equivalent to having no common paired vertex. -/
theorem disjoint_edgeSet_iff_forall_ne {G₁ G₂ : SimpleGraph V} {M₁ : G₁.Subgraph}
    {M₂ : G₂.Subgraph} (h₁ : M₁.IsPerfectMatching) (h₂ : M₂.IsPerfectMatching) :
    Disjoint M₁.edgeSet M₂.edgeSet ↔ ∀ v : V, h₁.toPerfectMatching.val v ≠
      h₂.toPerfectMatching.val v := by
  constructor
  · intro hdisj v heq
    have hm1 : s(v, h₁.toPerfectMatching.val v) ∈ M₁.edgeSet :=
      M₁.mem_edgeSet.mpr (h₁.toPerfectMatching_apply_eq_iff.mp rfl)
    have hm2 : s(v, h₁.toPerfectMatching.val v) ∈ M₂.edgeSet := by
      rw [heq]
      exact M₂.mem_edgeSet.mpr (h₂.toPerfectMatching_apply_eq_iff.mp rfl)
    exact Set.disjoint_left.mp hdisj hm1 hm2
  · intro hne
    rw [Set.disjoint_left]
    intro e he₁ he₂
    induction e using Sym2.ind with
    | h u v =>
      have hu1 : h₁.toPerfectMatching.val u = v := h₁.toPerfectMatching_apply_eq_iff.mpr he₁
      have hu2 : h₂.toPerfectMatching.val u = v := h₂.toPerfectMatching_apply_eq_iff.mpr he₂
      exact hne u (hu1.trans hu2.symm)

/-- If the union of two perfect-matching subgraphs on at least `3` vertices is connected, then the
matchings are automatically edge-disjoint. -/
theorem forall_ne_of_connected_sup_perfectMatching {G₁ G₂ : SimpleGraph V} {M₁ : G₁.Subgraph}
    {M₂ : G₂.Subgraph} (h₁ : M₁.IsPerfectMatching) (h₂ : M₂.IsPerfectMatching)
    (hcard : 3 ≤ Nat.card V) (hconn : (M₁.spanningCoe ⊔ M₂.spanningCoe).Connected) :
    ∀ v : V, h₁.toPerfectMatching.val v ≠ h₂.toPerfectMatching.val v := by
  intro v heq
  let f := h₁.toPerfectMatching
  let g := h₂.toPerfectMatching
  have hS_closed : ∀ x ∈ ({v, f.val v} : Set V), ∀ y : V,
      (M₁.spanningCoe ⊔ M₂.spanningCoe).Adj x y → y ∈ ({v, f.val v} : Set V) := by
    intro x hx y hxy
    rcases hx with hxv | hxf
    · rw [hxv] at hxy
      rcases hxy with hxy₁ | hxy₂
      · exact Or.inr (h₁.toPerfectMatching_apply_eq_iff.mpr hxy₁).symm
      · have hgx : g.val v = y := h₂.toPerfectMatching_apply_eq_iff.mpr hxy₂
        exact Or.inr (Set.mem_singleton_iff.mpr (hgx.symm.trans heq.symm))
    · rw [hxf] at hxy
      rcases hxy with hxy₁ | hxy₂
      · have hfx : f.val (f.val v) = y := h₁.toPerfectMatching_apply_eq_iff.mpr hxy₁
        rw [f.apply_apply] at hfx
        exact Or.inl hfx.symm
      · have hgx : g.val (f.val v) = y := h₂.toPerfectMatching_apply_eq_iff.mpr hxy₂
        have hfv : g.val (g.val v) = y := by rw [← heq]; exact hgx
        rw [g.apply_apply] at hfv
        exact Or.inl hfv.symm
  have hreach_closed : ∀ x y : V, (M₁.spanningCoe ⊔ M₂.spanningCoe).Reachable x y →
      x ∈ ({v, f.val v} : Set V) → y ∈ ({v, f.val v} : Set V) := by
    intro x y ⟨w⟩ hx
    induction w with
    | nil => exact hx
    | cons hadj _ ih => exact ih (hS_closed _ hx _ hadj)
  have hall : ∀ y : V, y ∈ ({v, f.val v} : Set V) := fun y ↦
    hreach_closed v y (hconn.preconnected v y) (Or.inl rfl)
  have hfin : Finite V := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite V
  have hle : Nat.card V ≤ 2 := by
    classical
    have huniv : (Finset.univ : Finset V) ⊆ {v, f.val v} := fun y _ ↦ by simpa using hall y
    calc
      Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
      _ ≤ ({v, f.val v} : Finset V).card := Finset.card_le_card huniv
      _ ≤ 2 := Finset.card_le_two
  omega

/-- The union of two perfect-matching subgraphs is connected if and only if `V` is nonempty and
the equivalence relation generated by their involutions has a single class. -/
theorem connected_sup_iff_subsingleton_quotient {G₁ G₂ : SimpleGraph V} {M₁ : G₁.Subgraph}
    {M₂ : G₂.Subgraph} (h₁ : M₁.IsPerfectMatching) (h₂ : M₂.IsPerfectMatching) :
    (M₁.spanningCoe ⊔ M₂.spanningCoe).Connected ↔
      Nonempty V ∧ Subsingleton (Quotient (Relation.EqvGen.setoid fun a b : V ↦
        b = h₂.toPerfectMatching.val a ∨ b = h₁.toPerfectMatching.val a)) := by
  let r : V → V → Prop := fun a b ↦
    b = h₂.toPerfectMatching.val a ∨ b = h₁.toPerfectMatching.val a
  have hadj_iff : ∀ a b : V, (M₁.spanningCoe ⊔ M₂.spanningCoe).Adj a b ↔
      b = h₂.toPerfectMatching.val a ∨ b = h₁.toPerfectMatching.val a := by
    intro a b
    simp [Subgraph.spanningCoe_adj, ← h₁.toPerfectMatching_apply_eq_iff,
      ← h₂.toPerfectMatching_apply_eq_iff, eq_comm, or_comm]
  have hreach_iff : ∀ a b : V, (M₁.spanningCoe ⊔ M₂.spanningCoe).Reachable a b ↔
      Relation.EqvGen r a b := by
    intro a b
    rw [reachable_iff_reflTransGen]
    constructor
    · intro h
      induction h with
      | refl => exact Relation.EqvGen.refl _
      | tail _ hstep ih =>
        exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ ((hadj_iff _ _).mp hstep))
    · intro h
      induction h with
      | rel _ _ hr => exact Relation.ReflTransGen.single ((hadj_iff _ _).mpr hr)
      | refl => exact Relation.ReflTransGen.refl
      | symm _ _ _ ih =>
        rw [← reachable_iff_reflTransGen] at ih ⊢
        exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  constructor
  · intro hconn
    refine ⟨hconn.nonempty, ⟨fun q₁ q₂ ↦ ?_⟩⟩
    induction q₁ using Quotient.ind with | _ a =>
    induction q₂ using Quotient.ind with | _ b =>
    exact Quotient.sound ((hreach_iff a b).mp (hconn.preconnected a b))
  · rintro ⟨hne, hsub⟩
    refine ⟨fun a b ↦ (hreach_iff a b).mpr ?_⟩
    exact Quotient.exact (Subsingleton.elim (Quotient.mk (Relation.EqvGen.setoid r) a)
      (Quotient.mk (Relation.EqvGen.setoid r) b))

/-- Connectedness of the union of two perfect-matching subgraphs is equivalent to the product of
their involutions having exactly two orbits. -/
theorem connected_sup_iff_orbitCount_eq_two {G₁ G₂ : SimpleGraph V}
    {M₁ : G₁.Subgraph} {M₂ : G₂.Subgraph} (h₁ : M₁.IsPerfectMatching)
    (h₂ : M₂.IsPerfectMatching) :
    (M₁.spanningCoe ⊔ M₂.spanningCoe).Connected ↔
      TauCeti.orbitCount (h₁.toPerfectMatching.val * h₂.toPerfectMatching.val) = 2 := by
  let f := h₁.toPerfectMatching
  let g := h₂.toPerfectMatching
  have htwo := f.prop.two_mul_card_quotient_eqvGen g.prop
  let Q := Quotient (Relation.EqvGen.setoid fun a b : V ↦ b = g.val a ∨ b = f.val a)
  rw [connected_sup_iff_subsingleton_quotient h₁ h₂]
  constructor
  · rintro ⟨⟨v₀⟩, hsub⟩
    have hcard_q : Nat.card Q = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨hsub, ⟨Quotient.mk _ v₀⟩⟩
    change 2 * Nat.card Q = TauCeti.orbitCount (f.val * g.val) at htwo
    rw [hcard_q, mul_one] at htwo
    exact htwo.symm
  · intro horb
    change TauCeti.orbitCount (f.val * g.val) = 2 at horb
    change 2 * Nat.card Q = TauCeti.orbitCount (f.val * g.val) at htwo
    have hcard_q : Nat.card Q = 1 := by omega
    obtain ⟨hsub, ⟨q₀⟩⟩ := Nat.card_eq_one_iff_unique.mp hcard_q
    induction q₀ using Quotient.ind with | _ v₀ =>
    exact ⟨⟨v₀⟩, hsub⟩

end InvolutionBridge

section Characterizations

variable {V : Type*}

/-- Every Hamiltonian completion of a pairing `M` gives a connected union graph `M ∪ N`. -/
theorem IsHamiltonianCompletion.connected {G : SimpleGraph V} {M : (completeGraph V).Subgraph}
    {N : G.Subgraph} (h : IsHamiltonianCompletion G M N) :
    (M.spanningCoe ⊔ N.spanningCoe).Connected := by
  obtain ⟨_, _, a, p, _, hp_supp⟩ := h
  exact
    { preconnected := fun u v ↦ Walk.reachable_of_mem_support (hp_supp u) (hp_supp v)
      nonempty := ⟨a⟩ }

/-- Every Hamiltonian completion of a pairing `M` gives a Hamiltonian cycle `M ∪ N`. -/
theorem IsHamiltonianCompletion.isHamiltonian [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {M : (completeGraph V).Subgraph} {N : G.Subgraph} (h : IsHamiltonianCompletion G M N) :
    (M.spanningCoe ⊔ N.spanningCoe).IsHamiltonian := by
  obtain ⟨_, _, a, p, hp_cyc, hp_supp⟩ := h
  have hcyc : p.IsHamiltonianCycle :=
    Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr ⟨hp_cyc, hp_supp⟩
  exact hcyc.isHamiltonian

/-- For any pairing `M` of `completeGraph V` and subgraph `N` of `G`, `N` is a Hamiltonian
completion of `M` if and only if `N` is a perfect matching disjoint from `M` with
`(M.spanningCoe ⊔ N.spanningCoe).Connected`. -/
theorem isHamiltonianCompletion_iff_connected [Finite V] {G : SimpleGraph V}
    {M : (completeGraph V).Subgraph} (hM : M.IsPerfectMatching) (N : G.Subgraph) :
    IsHamiltonianCompletion G M N ↔
      N.IsPerfectMatching ∧ Disjoint M.edgeSet N.edgeSet ∧
        (M.spanningCoe ⊔ N.spanningCoe).Connected := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, h.connected⟩
  · rintro ⟨hN, hdisj, hconn⟩
    refine ⟨hN, hdisj, ?_⟩
    let U := M.spanningCoe ⊔ N.spanningCoe
    have hdisj_ne : ∀ v : V, hM.toPerfectMatching.val v ≠ hN.toPerfectMatching.val v :=
      (disjoint_edgeSet_iff_forall_ne hM hN).mp hdisj
    have hcyc : U.IsCycles := by
      intro v _
      have hset : U.neighborSet v = {hM.toPerfectMatching.val v, hN.toPerfectMatching.val v} := by
        ext w
        simp only [U, mem_neighborSet, sup_adj, Subgraph.spanningCoe_adj, Set.mem_insert_iff,
          Set.mem_singleton_iff, ← hM.toPerfectMatching_apply_eq_iff,
          ← hN.toPerfectMatching_apply_eq_iff, eq_comm]
      rw [hset, Set.ncard_pair (hdisj_ne v)]
    obtain ⟨v₀⟩ := hconn.nonempty
    let c₀ : U.ConnectedComponent := U.connectedComponentMk v₀
    have hc₀_univ : c₀.supp = Set.univ := by
      ext w
      simp only [ConnectedComponent.mem_supp_iff, c₀, ConnectedComponent.eq]
      exact ⟨fun _ ↦ Set.mem_univ w, fun _ ↦ hconn.preconnected w v₀⟩
    have hn_v₀ : (U.neighborSet v₀).Nonempty :=
      ⟨hM.toPerfectMatching.val v₀, Or.inl (hM.toPerfectMatching_apply_eq_iff.mp rfl)⟩
    obtain ⟨p, hp_cyc, hp_verts⟩ :=
      hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
        (c := c₀) (hc₀_univ ▸ Set.mem_univ v₀) hn_v₀
    refine ⟨v₀, p, hp_cyc, fun w ↦ ?_⟩
    have hw : w ∈ p.toSubgraph.verts := by
      rw [hp_verts, hc₀_univ]
      exact Set.mem_univ w
    exact p.mem_verts_toSubgraph.mp hw

/-- For any pairing `M` and subgraph `N`, `N` is a Hamiltonian completion of `M` if and only if
`N` is a perfect matching disjoint from `M` with `(M.spanningCoe ⊔ N.spanningCoe).IsHamiltonian`. -/
theorem isHamiltonianCompletion_iff_isHamiltonian [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {M : (completeGraph V).Subgraph} (hM : M.IsPerfectMatching) (N : G.Subgraph) :
    IsHamiltonianCompletion G M N ↔
      N.IsPerfectMatching ∧ Disjoint M.edgeSet N.edgeSet ∧
        (M.spanningCoe ⊔ N.spanningCoe).IsHamiltonian := by
  rw [isHamiltonianCompletion_iff_connected hM]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, IsHamiltonianCompletion.isHamiltonian
      ((isHamiltonianCompletion_iff_connected hM N).mpr ⟨h1, h2, h3⟩)⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.connected⟩⟩

/-- Every Hamiltonian completion maps to a Hamiltonian cycle of `completeGraph V` whose edge set is
the union of `M` and `N`. -/
theorem isHamiltonianCompletion_iff_walk_completeGraph {G : SimpleGraph V}
    {M : (completeGraph V).Subgraph} (hM : M.IsPerfectMatching) (N : G.Subgraph) :
    IsHamiltonianCompletion G M N ↔
      N.IsPerfectMatching ∧ Disjoint M.edgeSet N.edgeSet ∧
        ∃ a : V, ∃ p : (completeGraph V).Walk a a,
          p.IsCycle ∧ (∀ v : V, v ∈ p.support) ∧
            p.toSubgraph.spanningCoe = M.spanningCoe ⊔ N.spanningCoe := by
  constructor
  · intro h
    obtain ⟨hN, hdisj, a, p, hp_cyc, hp_supp⟩ := h
    refine ⟨hN, hdisj, a, p.mapLe le_top, hp_cyc.mapLe le_top, fun v ↦ by simpa using hp_supp v,
      ?_⟩
    have hU_cyc : (M.spanningCoe ⊔ N.spanningCoe).IsCycles := by
      intro v _
      have hdisj_ne := (disjoint_edgeSet_iff_forall_ne hM hN).mp hdisj
      have hset : (M.spanningCoe ⊔ N.spanningCoe).neighborSet v =
          {hM.toPerfectMatching.val v, hN.toPerfectMatching.val v} := by
        ext w
        simp only [mem_neighborSet, sup_adj, Subgraph.spanningCoe_adj, Set.mem_insert_iff,
          Set.mem_singleton_iff, ← hM.toPerfectMatching_apply_eq_iff,
          ← hN.toPerfectMatching_apply_eq_iff, eq_comm]
      rw [hset, Set.ncard_pair (hdisj_ne v)]
    have hfin : Finite V :=
      Set.finite_univ_iff.mp (p.support.finite_toSet.subset fun v _ ↦ hp_supp v)
    classical
    have := Fintype.ofFinite V
    ext u w
    have hu_mem : u ∈ p.toSubgraph.verts := p.mem_verts_toSubgraph.mpr (hp_supp u)
    have hmap : (p.mapLe (le_top : M.spanningCoe ⊔ N.spanningCoe ≤ completeGraph V)).toSubgraph.Adj
        u w ↔ p.toSubgraph.Adj u w :=
      Walk.adj_toSubgraph_mapLe le_top
    rw [Subgraph.spanningCoe_adj, hmap]
    exact hp_cyc.adj_toSubgraph_iff_of_isCycles hU_cyc hu_mem w
  · rintro ⟨hN, hdisj, a, p, hp_cyc, hp_supp, hspan⟩
    have htr : ∀ e ∈ p.edges, e ∈ (M.spanningCoe ⊔ N.spanningCoe).edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | h u w =>
        change (M.spanningCoe ⊔ N.spanningCoe).Adj u w
        rw [← hspan, Subgraph.spanningCoe_adj, p.adj_toSubgraph_iff_mem_edges]
        exact he
    refine ⟨hN, hdisj, a, p.transfer (M.spanningCoe ⊔ N.spanningCoe) htr, hp_cyc.transfer htr, ?_⟩
    intro v
    simpa using hp_supp v

variable [Fintype V]

/-- Involution-level characterization of `SimpleGraph.IsPairingHamiltonian`. -/
theorem isPairingHamiltonian_iff_perfectMatching (G : SimpleGraph V) :
    G.IsPairingHamiltonian ↔
      Even (Fintype.card V) ∧ 4 ≤ Fintype.card V ∧
        ∀ m : PerfectMatching V, ∃ n : PerfectMatching V,
          (∀ v, G.Adj v (n.val v)) ∧
            (∀ v, m.val v ≠ n.val v) ∧
              TauCeti.orbitCount (m.val * n.val) = 2 := by
  constructor
  · rintro ⟨heven, h4, hPH⟩
    refine ⟨heven, h4, fun m ↦ ?_⟩
    let M := matchingSubgraphTop m
    have hM := isPerfectMatching_matchingSubgraphTop m
    obtain ⟨N, hcomp⟩ := hPH M hM
    obtain ⟨hN, hdisj, hconn⟩ := (isHamiltonianCompletion_iff_connected hM N).mp hcomp
    let n := hN.toPerfectMatching
    have hmn : hM.toPerfectMatching = m := by
      apply Subtype.ext
      ext v
      exact (hM.toPerfectMatching_apply_eq_iff).mpr rfl
    refine ⟨n, hN.graph_adj_toPerm, ?_, ?_⟩
    · simpa [hmn] using (disjoint_edgeSet_iff_forall_ne hM hN).mp hdisj
    · simpa [hmn] using (connected_sup_iff_orbitCount_eq_two hM hN).mp hconn
  · rintro ⟨heven, h4, hperm⟩
    refine ⟨heven, h4, fun M hM ↦ ?_⟩
    obtain ⟨n, hn_adj, hne, horb⟩ := hperm hM.toPerfectMatching
    let N := matchingSubgraphOfPerm n hn_adj
    have hN := isPerfectMatching_matchingSubgraphOfPerm n hn_adj
    have hn_eq : hN.toPerfectMatching = n := by
      apply Subtype.ext
      ext v
      exact (hN.toPerfectMatching_apply_eq_iff).mpr rfl
    refine ⟨N, (isHamiltonianCompletion_iff_connected hM N).mpr ⟨hN, ?_, ?_⟩⟩
    · exact (disjoint_edgeSet_iff_forall_ne hM hN).mpr (by simpa [hn_eq] using hne)
    · exact (connected_sup_iff_orbitCount_eq_two hM hN).mpr (by simpa [hn_eq] using horb)

/-- A graph containing a spanning Pairing-Hamiltonian subgraph is itself Pairing-Hamiltonian. -/
theorem IsPairingHamiltonian.mono {G H : SimpleGraph V} (hle : G ≤ H)
    (hG : G.IsPairingHamiltonian) : H.IsPairingHamiltonian := by
  rw [isPairingHamiltonian_iff_perfectMatching] at hG ⊢
  refine ⟨hG.1, hG.2.1, fun m ↦ ?_⟩
  obtain ⟨n, hn_adj, hne, horb⟩ := hG.2.2 m
  exact ⟨n, fun v ↦ hle (hn_adj v), hne, horb⟩

/-- The Pairing-Hamiltonian property is invariant under graph isomorphism. -/
theorem Iso.isPairingHamiltonian_iff {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.IsPairingHamiltonian ↔ H.IsPairingHamiltonian := by
  rw [isPairingHamiltonian_iff_perfectMatching, isPairingHamiltonian_iff_perfectMatching]
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  let φ : V ≃ W := e.toEquiv
  constructor
  · rintro ⟨heven, h4, hG⟩
    refine ⟨hcard ▸ heven, hcard ▸ h4, fun m ↦ ?_⟩
    obtain ⟨n, hn_adj, hne, horb⟩ := hG (PerfectMatching.congr φ.symm m)
    refine ⟨PerfectMatching.congr φ n, fun w ↦ ?_, fun w h ↦ ?_, ?_⟩
    · rw [PerfectMatching.congr_val_apply]
      conv_lhs => rw [← φ.apply_symm_apply w]
      exact (e.map_rel_iff).mpr (hn_adj (φ.symm w))
    · apply hne (φ.symm w)
      have h' := congrArg φ.symm h
      rw [PerfectMatching.congr_val_apply, φ.symm_apply_apply] at h'
      rwa [PerfectMatching.congr_val_apply, Equiv.symm_symm, φ.apply_symm_apply]
    · have hmul : m.val * (PerfectMatching.congr φ n).val =
          φ.permCongr ((PerfectMatching.congr φ.symm m).val * n.val) := by
        ext w
        simp [Equiv.permCongr_apply, φ.apply_symm_apply]
      rw [hmul, Equiv.orbitCount_permCongr]
      exact horb
  · rintro ⟨heven, h4, hH⟩
    refine ⟨hcard.symm ▸ heven, hcard.symm ▸ h4, fun m ↦ ?_⟩
    obtain ⟨n, hn_adj, hne, horb⟩ := hH (PerfectMatching.congr φ m)
    refine ⟨PerfectMatching.congr φ.symm n, fun v ↦ ?_, fun v h ↦ ?_, ?_⟩
    · rw [PerfectMatching.congr_val_apply, Equiv.symm_symm]
      refine (e.map_rel_iff).mp ?_
      change H.Adj (φ v) (φ (φ.symm (n.val (φ v))))
      rw [φ.apply_symm_apply]
      exact hn_adj (φ v)
    · apply hne (φ v)
      have h' := congrArg φ h
      rw [PerfectMatching.congr_val_apply, Equiv.symm_symm, φ.apply_symm_apply] at h'
      rwa [PerfectMatching.congr_val_apply, φ.symm_apply_apply]
    · have hmul : m.val * (PerfectMatching.congr φ.symm n).val =
          φ.symm.permCongr ((PerfectMatching.congr φ m).val * n.val) := by
        ext v
        simp [Equiv.permCongr_apply, φ.symm_apply_apply]
      rw [hmul, Equiv.orbitCount_permCongr]
      exact horb

/-- Every Pairing-Hamiltonian graph admits at least one perfect matching. -/
theorem IsPairingHamiltonian.exists_isPerfectMatching {G : SimpleGraph V}
    (hG : G.IsPairingHamiltonian) : ∃ N : G.Subgraph, N.IsPerfectMatching := by
  classical
  have htwo : Fintype.card V = 2 * (Fintype.card V / 2) := by
    obtain ⟨k, hk⟩ := hG.even_card
    omega
  obtain ⟨m⟩ := Fintype.card_pos_iff.mp (by
    rw [TauCeti.card_perfectMatching V htwo]
    exact Nat.doubleFactorial_pos _)
  obtain ⟨N, hN, _⟩ := hG.2.2 (matchingSubgraphTop m) (isPerfectMatching_matchingSubgraphTop m)
  exact ⟨N, hN⟩

/-- Every Pairing-Hamiltonian graph is Hamiltonian: extending any perfect matching `F` of `G` as a
pairing of `K_G` yields a disjoint perfect matching `N ⊆ E(G)` such that `F ∪ N` is a Hamiltonian
cycle of `G`. -/
theorem IsPairingHamiltonian.isHamiltonian [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsPairingHamiltonian) : G.IsHamiltonian := by
  obtain ⟨F, hF⟩ := hG.exists_isPerfectMatching
  let Ftop : (completeGraph V).Subgraph := F.map (Hom.ofLE le_top)
  have hFtop : Ftop.IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]
    intro v
    obtain ⟨w, hw, hwuniq⟩ := Subgraph.isPerfectMatching_iff.mp hF v
    exact ⟨w, ⟨v, w, hw, rfl, rfl⟩, fun w' ⟨_, _, hw', hx, hy⟩ ↦
      hwuniq w' (by subst hx; subst hy; exact hw')⟩
  obtain ⟨N, hN, _, a, p, hp_cyc, hp_supp⟩ := hG.2.2 Ftop hFtop
  have hle : Ftop.spanningCoe ⊔ N.spanningCoe ≤ G := by
    refine sup_le ?_ N.spanningCoe_le
    intro u v ⟨_, _, huv, hu, hv⟩
    subst hu; subst hv
    exact F.adj_sub huv
  have hcyc_G : ((p.mapLe hle).IsHamiltonianCycle) :=
    (Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr ⟨hp_cyc, hp_supp⟩).map
      Function.bijective_id
  exact hcyc_G.isHamiltonian

/-- Every Pairing-Hamiltonian graph is connected. -/
theorem IsPairingHamiltonian.connected {G : SimpleGraph V} (hG : G.IsPairingHamiltonian) :
    G.Connected := by
  classical
  exact hG.isHamiltonian.connected

/-- A non-Hamiltonian finite graph cannot be Pairing-Hamiltonian. -/
theorem not_isPairingHamiltonian_of_not_isHamiltonian [DecidableEq V] {G : SimpleGraph V}
    (h : ¬G.IsHamiltonian) : ¬G.IsPairingHamiltonian :=
  fun hG ↦ h hG.isHamiltonian

end Characterizations

section Witnesses

/-- Every complete graph `completeGraph V` of even order at least four has the
Pairing-Hamiltonian property. -/
theorem isPairingHamiltonian_completeGraph {V : Type*} [Fintype V]
    (heven : Even (Fintype.card V)) (h4 : 4 ≤ Fintype.card V) :
    (completeGraph V).IsPairingHamiltonian := by
  classical
  rw [isPairingHamiltonian_iff_perfectMatching]
  refine ⟨heven, h4, fun m ↦ ?_⟩
  let Q := Quotient (Equiv.Perm.SameCycle.setoid m.val)
  have htwo : 2 * Fintype.card Q = Fintype.card V := by
    simpa [TauCeti.orbitCount_def, Nat.card_eq_fintype_card] using m.prop.two_mul_orbitCount
  let k := Fintype.card Q
  have hk : 2 ≤ k := by omega
  have hne_k : NeZero k := ⟨by omega⟩
  let eQ : Q ≃ Fin k := Fintype.equivFin Q
  let rep : Fin k → V := fun i ↦ Quotient.out (eQ.symm i)
  have hrep_out : ∀ i : Fin k, Quotient.mk (Equiv.Perm.SameCycle.setoid m.val) (rep i) =
      eQ.symm i := fun i ↦ Quotient.out_eq _
  let g : Fin k × Fin 2 → V := fun p ↦ if p.2 = 0 then rep p.1 else m.val (rep p.1)
  have hg_zero : ∀ j : Fin k, g (j, 0) = rep j := fun j ↦ by simp [g]
  have hg_one : ∀ j : Fin k, g (j, 1) = m.val (rep j) := fun j ↦ by simp [g]
  have hmap_fin2 : ∀ v : V, ∃! p : Fin k × Fin 2, g p = v := by
    intro v
    let q := Quotient.mk (Equiv.Perm.SameCycle.setoid m.val) v
    let i := eQ q
    have hqi : eQ.symm i = q := eQ.symm_apply_apply q
    have hsame : m.val.SameCycle (rep i) v :=
      Quotient.exact ((hrep_out i).trans hqi)
    have hinv : Function.Involutive m.val := m.prop.involutive
    have huniq : ∀ j : Fin k, ∀ b : Fin 2, g (j, b) = v → j = i := by
      intro j b hj
      have hjq : Quotient.mk (Equiv.Perm.SameCycle.setoid m.val) (g (j, b)) = q := by rw [hj]
      have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
      rcases hb with rfl | rfl
      · rw [hg_zero, hrep_out] at hjq
        exact eQ.symm.injective (hjq.trans hqi.symm)
      · have hsc : m.val.SameCycle (m.val (rep j)) (rep j) :=
          Equiv.Perm.SameCycle.symm ⟨1, rfl⟩
        have hq' : Quotient.mk (Equiv.Perm.SameCycle.setoid m.val) (m.val (rep j)) =
            eQ.symm j := (Quotient.sound hsc).trans (hrep_out j)
        rw [hg_one, hq'] at hjq
        exact eQ.symm.injective (hjq.trans hqi.symm)
    rcases (hinv.sameCycle_iff (rep i) v).mp hsame with h0 | h1
    · refine ⟨(i, 0), by change g (i, 0) = v; rw [hg_zero, h0], ?_⟩
      rintro ⟨j, b⟩ hj
      have hjb := huniq j b hj
      subst hjb
      have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
      rcases hb with rfl | rfl
      · rfl
      · exfalso
        rw [hg_one] at hj
        exact m.apply_ne (rep i) (hj.trans h0.symm)
    · refine ⟨(i, 1), by change g (i, 1) = v; rw [hg_one, h1, m.apply_apply], ?_⟩
      rintro ⟨j, b⟩ hj
      have hjb := huniq j b hj
      subst hjb
      have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
      rcases hb with rfl | rfl
      · exfalso
        rw [hg_zero] at hj
        exact m.apply_ne (rep i) ((congrArg m.val hj).trans h1.symm)
      · rfl
  have hg_bij : Function.Bijective g := by
    refine ⟨fun p₁ p₂ h ↦ ?_, fun v ↦ ?_⟩
    · obtain ⟨p, _, hp⟩ := hmap_fin2 (g p₁)
      exact (hp p₁ rfl).trans (hp p₂ h.symm).symm
    · obtain ⟨p, hp, _⟩ := hmap_fin2 v
      exact ⟨p, hp⟩
  let e : Fin k × Fin 2 ≃ V := Equiv.ofBijective g hg_bij
  have he_zero : ∀ j : Fin k, e (j, 0) = rep j := fun j ↦ hg_zero j
  have he_one : ∀ j : Fin k, e (j, 1) = m.val (rep j) := fun j ↦ hg_one j
  let n0fun : Fin k × Fin 2 → Fin k × Fin 2 :=
    fun p ↦ if p.2 = 0 then (p.1 - 1, 1) else (p.1 + 1, 0)
  have hn0_inv : Function.Involutive n0fun := fun ⟨i, b⟩ ↦ by
    fin_cases b <;> simp [n0fun]
  let n0 : PerfectMatching (Fin k × Fin 2) :=
    PerfectMatching.ofInvolutive hn0_inv fun ⟨i, b⟩ ↦ by
      fin_cases b <;> simp [n0fun]
  let n : PerfectMatching V := PerfectMatching.congr e n0
  refine ⟨n, fun v ↦ (n.apply_ne v).symm, fun v heq ↦ ?_, ?_⟩
  · obtain ⟨⟨i, b⟩, rfl⟩ : ∃ p : Fin k × Fin 2, e p = v := ⟨e.symm v, e.apply_symm_apply v⟩
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    have hn_e : n.val (e (i, b)) = e (n0.val (i, b)) :=
      PerfectMatching.congr_val_apply_apply e n0 (i, b)
    rcases hb with rfl | rfl
    · have hm_e : m.val (e (i, 0)) = e (i, 1) := by rw [he_zero, he_one]
      rw [hm_e, hn_e] at heq
      have h0 : i = i - 1 := by
        simpa [n0, PerfectMatching.ofInvolutive_apply, n0fun] using
          congrArg Prod.fst (e.injective heq)
      have hlt1 : 1 < k := by omega
      have h1 : (1 : Fin k) = 0 := by
        have := congrArg (· + 1) h0
        simpa using this.symm
      exact absurd (congrArg Fin.val h1) (by simp [Nat.mod_eq_of_lt hlt1])
    · have hm_e : m.val (e (i, 1)) = e (i, 0) := by rw [he_one, he_zero, m.apply_apply]
      rw [hm_e, hn_e] at heq
      have h0 : i = i + 1 := by
        simpa [n0, PerfectMatching.ofInvolutive_apply, n0fun] using
          congrArg Prod.fst (e.injective heq)
      have hlt1 : 1 < k := by omega
      have h1 : (0 : Fin k) = 1 := by simpa using h0
      exact absurd (congrArg Fin.val h1) (by simp [Nat.mod_eq_of_lt hlt1])
  · let M := matchingSubgraphTop m
    let N := matchingSubgraphTop n
    have hM := isPerfectMatching_matchingSubgraphTop m
    have hN := isPerfectMatching_matchingSubgraphTop n
    have hm_eq : hM.toPerfectMatching = m := by
      apply Subtype.ext; ext v; simp
    have hn_eq : hN.toPerfectMatching = n := by
      apply Subtype.ext; ext v; simp
    rw [← hm_eq, ← hn_eq, ← connected_sup_iff_orbitCount_eq_two hM hN]
    have hreach0 : ∀ i : Fin k,
        (M.spanningCoe ⊔ N.spanningCoe).Reachable (e (0, 0)) (e (i, 0)) := by
      intro i
      obtain ⟨t, ht, rfl⟩ : ∃ t : ℕ, ∃ ht : t < k, (⟨t, ht⟩ : Fin k) = i :=
        ⟨i.1, i.2, Fin.ext rfl⟩
      induction t with
      | zero => exact Reachable.refl _
      | succ t ih =>
        have ht_lt : t < k := Nat.lt_of_succ_lt ht
        have step1 : (M.spanningCoe ⊔ N.spanningCoe).Adj
            (e (⟨t, ht_lt⟩, 0)) (e (⟨t, ht_lt⟩, 1)) := by
          left
          rw [Subgraph.spanningCoe_adj, matchingSubgraphTop_adj, he_zero, he_one]
        have step2 : (M.spanningCoe ⊔ N.spanningCoe).Adj
            (e (⟨t, ht_lt⟩, 1)) (e (⟨t + 1, ht⟩, 0)) := by
          right
          rw [Subgraph.spanningCoe_adj, matchingSubgraphTop_adj,
            PerfectMatching.congr_val_apply_apply]
          congr 1
          dsimp only [n0]
          rw [PerfectMatching.ofInvolutive_apply]
          dsimp only [n0fun]
          split_ifs with h0
          · exact absurd h0 (by decide)
          · exact Prod.ext (Fin.ext (by
              dsimp only
              rw [Fin.val_add]
              simp [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt (by omega : 1 < k)])) rfl
        exact (ih ht_lt).trans (step1.reachable.trans step2.reachable)
    have hreach_all : ∀ x : V, (M.spanningCoe ⊔ N.spanningCoe).Reachable (e (0, 0)) x := by
      intro x
      obtain ⟨⟨i, b⟩, rfl⟩ : ∃ p : Fin k × Fin 2, e p = x := ⟨e.symm x, e.apply_symm_apply x⟩
      have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
      rcases hb with rfl | rfl
      · exact hreach0 i
      · have step : (M.spanningCoe ⊔ N.spanningCoe).Adj (e (i, 0)) (e (i, 1)) := by
          left
          rw [Subgraph.spanningCoe_adj, matchingSubgraphTop_adj, he_zero, he_one]
        exact (hreach0 i).trans step.reachable
    exact
      { preconnected := fun u v ↦ (hreach_all u).symm.trans (hreach_all v)
        nonempty := ⟨e (0, 0)⟩ }

private lemma cycleGraph_four_completion_of_ne {m n : PerfectMatching (Fin 4)}
    (hadj : ∀ v, (cycleGraph 4).Adj v (n.val v)) (hne : ∀ v, m.val v ≠ n.val v) :
    (∀ v, (cycleGraph 4).Adj v (n.val v)) ∧
      (∀ v, m.val v ≠ n.val v) ∧ TauCeti.orbitCount (m.val * n.val) = 2 := by
  refine ⟨hadj, hne, (m.prop.orbitCount_mul_fin_four n.prop).trans ?_⟩
  rw [ite_eq_right]
  intro heq
  exact hne 0 (DFunLike.congr_fun heq 0)

/-- The `4`-cycle `cycleGraph 4` has the Pairing-Hamiltonian property. -/
theorem isPairingHamiltonian_cycleGraph_four : (cycleGraph 4).IsPairingHamiltonian := by
  rw [isPairingHamiltonian_iff_perfectMatching]
  refine ⟨⟨2, rfl⟩, by decide, fun m ↦ ?_⟩
  rcases (TauCeti.isPerfectMatching_fin_four_iff m.val).mp m.prop with h | h | h
  · refine ⟨⟨Equiv.swap 0 3 * Equiv.swap 1 2, by decide⟩,
      cycleGraph_four_completion_of_ne (fun v ↦ by fin_cases v <;> decide)
        (fun v ↦ by rw [h]; fin_cases v <;> decide)⟩
  · refine ⟨⟨Equiv.swap 0 1 * Equiv.swap 2 3, by decide⟩,
      cycleGraph_four_completion_of_ne (fun v ↦ by fin_cases v <;> decide)
        (fun v ↦ by rw [h]; fin_cases v <;> decide)⟩
  · refine ⟨⟨Equiv.swap 0 1 * Equiv.swap 2 3, by decide⟩,
      cycleGraph_four_completion_of_ne (fun v ↦ by fin_cases v <;> decide)
        (fun v ↦ by rw [h]; fin_cases v <;> decide)⟩

/-- The complete graph `completeGraph (Fin 2)` on two vertices is not Pairing-Hamiltonian. -/
theorem not_isPairingHamiltonian_completeGraph_fin_two :
    ¬(completeGraph (Fin 2)).IsPairingHamiltonian :=
  not_isPairingHamiltonian_of_card_lt_four (by simp)

/-- The `6`-cycle `cycleGraph 6` is not Pairing-Hamiltonian, witnessed by the pairing
`{0↔3, 1↔2, 4↔5}`. -/
theorem not_isPairingHamiltonian_cycleGraph_six : ¬(cycleGraph 6).IsPairingHamiltonian := by
  rw [isPairingHamiltonian_iff_perfectMatching]
  rintro ⟨_, _, hPH⟩
  let m : PerfectMatching (Fin 6) :=
    ⟨Equiv.swap 0 3 * Equiv.swap 1 2 * Equiv.swap 4 5, by decide⟩
  obtain ⟨n, hn_adj, hne, _⟩ := hPH m
  have h1_ne : n.val 1 ≠ 2 := by
    have h2 : m.val 1 = 2 := by decide
    exact fun h ↦ hne 1 (h2.trans h.symm)
  have h1_opts : n.val 1 = 0 := by
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj (hn_adj 1) with h1 | h1
    · exact absurd h1 h1_ne
    · have : ∀ x : Fin 6, (1 : Fin 6) = x + 1 → x = 0 := by decide
      exact this (n.val 1) h1
  have h5_ne : n.val 5 ≠ 4 := by
    have h4 : m.val 5 = 4 := by decide
    exact fun h ↦ hne 5 (h4.trans h.symm)
  have h5_opts : n.val 5 = 0 := by
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj (hn_adj 5) with h5 | h5
    · exact h5
    · have : ∀ x : Fin 6, (5 : Fin 6) = x + 1 → x = 4 := by decide
      exact absurd (this (n.val 5) h5) h5_ne
  exact absurd (n.val.injective (h1_opts.trans h5_opts.symm)) (by decide)

end Witnesses

end SimpleGraph

