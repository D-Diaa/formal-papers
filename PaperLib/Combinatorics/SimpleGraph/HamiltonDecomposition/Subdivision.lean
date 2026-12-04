module

public import PaperLib.Combinatorics.ExtremalGraphTheory.RootedGraph
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.Regular

/-!
# First Subdivisions of Multigraphs and Biregular Root Graphs

This module defines the first subdivision `PaperLib.Graph.firstSubdivision G'` of a multigraph
`G' : Graph α β` as a `SimpleGraph` on `V(G') ⊕ E(G')`, establishes its bipartiteness, neighborhood
cardinalities, looplessness characterization, connectivity equivalence, non-Hamiltonicity on
`(2 * h)`-regular loopless multigraphs (`2 ≤ h`), and isomorphism functoriality, introduces
`(d₁, d₂)`-biregular simple graphs (`PaperLib.SimpleGraph.IsBipartiteBiregular`) and the canonical
root multigraph (`PaperLib.SimpleGraph.bipartiteRootGraph`) characterizing `(d, 2)`-biregular
simple graphs up to isomorphism as first subdivisions of `d`-regular loopless multigraphs, and
develops the vertex clique partition and adjacency structure of
`(PaperLib.Graph.firstSubdivision G').lineGraph`.

## Main declarations

* `PaperLib.Graph.SubdivVert`, `PaperLib.Graph.firstSubdivision`: vertex carrier `V(G') ⊕ E(G')`
  and first subdivision simple graph of a multigraph `G'`.
* `PaperLib.Graph.firstSubdivision_isBipartiteWith`, `PaperLib.Graph.firstSubdivision_isBipartite`,
  `PaperLib.Graph.encard_neighborSet_firstSubdivision_inl`,
  `PaperLib.Graph.encard_neighborSet_firstSubdivision_inr`,
  `PaperLib.Graph.forall_encard_neighborSet_firstSubdivision_inr_eq_two_iff`,
  `PaperLib.Graph.firstSubdivision_connected_iff`,
  `PaperLib.Graph.not_isHamiltonian_firstSubdivision_of_isRegularOfDegree`: structural properties
  and non-Hamiltonicity of `PaperLib.Graph.firstSubdivision G'`.
* `PaperLib.Graph.Iso.firstSubdivision`, `PaperLib.Graph.firstSubdivisionOfSimpleGraphIso`:
  functoriality and bridge to `SimpleGraph.oneSubdivision`.
* `PaperLib.SimpleGraph.IsBipartiteBiregular`,
  `PaperLib.SimpleGraph.bipartiteBiregular_parts_eq_of_ne`,
  `PaperLib.SimpleGraph.IsBipartiteBiregular.existsUnique_parts_of_ne`,
  `PaperLib.SimpleGraph.bipartiteRootGraph`,
  `PaperLib.SimpleGraph.bipartiteRootGraphFirstSubdivisionIso`,
  `PaperLib.SimpleGraph.isRegularOfDegree_bipartiteRootGraph`,
  `PaperLib.SimpleGraph.isBipartiteBiregular_two_iff_exists_firstSubdivision`:
  `(d₁, d₂)`-biregular simple graphs and root-multigraph reconstruction.
* `PaperLib.Graph.firstSubdivisionEdgeEquiv`, `PaperLib.Graph.firstSubdivisionVertexClique`,
  `PaperLib.Graph.isClique_lineGraph_firstSubdivisionVertexClique`,
  `PaperLib.Graph.encard_firstSubdivisionVertexClique`,
  `PaperLib.Graph.pairwise_disjoint_firstSubdivisionVertexClique`,
  `PaperLib.Graph.iUnion_firstSubdivisionVertexClique_eq_univ`,
  `PaperLib.Graph.lineGraph_firstSubdivision_adj_iff`,
  `PaperLib.Graph.existsUnique_lineGraph_firstSubdivision_adj_notMem`,
  `PaperLib.Graph.bananaBoolFinFourFirstSubdivisionIso`: line-graph anatomy and `K_{2, 4}` witness.
-/

public section

open Set SimpleGraph
open scoped Graph Sym2

universe u v w u₁ v₁ u₂ v₂

/-! ### 1. First Subdivision of a Multigraph -/

namespace PaperLib.Graph

section FirstSubdivision

variable {α : Type u} {β : Type v}

/-- The vertex type `V(G') ⊕ E(G')` of the first subdivision of a multigraph `G'`, consisting of
actual vertices of `G'` on the left and actual edge identities of `G'` on the right. -/
abbrev SubdivVert (G' : Graph α β) : Type (max u v) := V(G') ⊕ E(G')

/-- The first subdivision of a multigraph `G'`, defined as the simple graph on `V(G') ⊕ E(G')` in
which an original vertex `Sum.inl v` and an edge midpoint `Sum.inr e` are adjacent precisely when
`e` is incident with `v` in `G'`. -/
@[expose] def firstSubdivision (G' : Graph α β) : SimpleGraph (SubdivVert G') where
  Adj
    | .inl v, .inr e => G'.Inc e.1 v.1
    | .inr e, .inl v => G'.Inc e.1 v.1
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

/-- Definitional characterization of adjacency in `firstSubdivision G'`. -/
theorem firstSubdivision_def (G' : Graph α β) (x y : SubdivVert G') :
    (firstSubdivision G').Adj x y ↔
      match x, y with
      | .inl v, .inr e => G'.Inc e.1 v.1
      | .inr e, .inl v => G'.Inc e.1 v.1
      | _, _ => False := by
  cases x <;> cases y <;> rfl

/-- An original vertex `Sum.inl v` and an edge midpoint `Sum.inr e` are adjacent in
`firstSubdivision G'` precisely when `G'.Inc e.1 v.1`. -/
@[simp, grind =]
theorem firstSubdivision_adj_inl_inr {G' : Graph α β} {v : V(G')} {e : E(G')} :
    (firstSubdivision G').Adj (.inl v) (.inr e) ↔ G'.Inc e.1 v.1 := Iff.rfl

/-- An edge midpoint `Sum.inr e` and an original vertex `Sum.inl v` are adjacent in
`firstSubdivision G'` precisely when `G'.Inc e.1 v.1`. -/
@[simp, grind =]
theorem firstSubdivision_adj_inr_inl {G' : Graph α β} {e : E(G')} {v : V(G')} :
    (firstSubdivision G').Adj (.inr e) (.inl v) ↔ G'.Inc e.1 v.1 := Iff.rfl

/-- Two original vertices are never adjacent in `firstSubdivision G'`. -/
@[simp]
theorem firstSubdivision_adj_inl_inl {G' : Graph α β} {u v : V(G')} :
    ¬ (firstSubdivision G').Adj (.inl u) (.inl v) := id

/-- Two edge midpoints are never adjacent in `firstSubdivision G'`. -/
@[simp]
theorem firstSubdivision_adj_inr_inr {G' : Graph α β} {e₁ e₂ : E(G')} :
    ¬ (firstSubdivision G').Adj (.inr e₁) (.inr e₂) := id

/-- The first subdivision `firstSubdivision G'` is bipartite with respect to original vertices
`Set.range Sum.inl` and edge midpoints `Set.range Sum.inr`. -/
theorem firstSubdivision_isBipartiteWith (G' : Graph α β) :
    (firstSubdivision G').IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := isCompl_range_inl_range_inr.disjoint
  mem_of_adj x y hadj := by
    rcases x with v | e <;> rcases y with w | f
    · exact False.elim hadj
    · exact Or.inl ⟨⟨v, rfl⟩, ⟨f, rfl⟩⟩
    · exact Or.inr ⟨⟨e, rfl⟩, ⟨w, rfl⟩⟩
    · exact False.elim hadj

/-- Every first subdivision `firstSubdivision G'` is a bipartite simple graph. -/
theorem firstSubdivision_isBipartite (G' : Graph α β) : (firstSubdivision G').IsBipartite :=
  (firstSubdivision_isBipartiteWith G').isBipartite

/-- Equivalence between `G'.incidenceSet v.1` and `(firstSubdivision G').neighborSet (.inl v)`. -/
def incidenceSetEquivNeighborSetFirstSubdivisionInl {G' : Graph α β} (v : V(G')) :
    G'.incidenceSet v.1 ≃ (firstSubdivision G').neighborSet (.inl v) where
  toFun e := ⟨.inr ⟨e.1, e.2.edge_mem⟩, e.2⟩
  invFun := fun ⟨z, hz⟩ ↦ match z, hz with | .inr e, hz => ⟨e.1, hz⟩
  left_inv e := by ext; rfl
  right_inv := by rintro ⟨u | e, hz⟩; exacts [False.elim hz, rfl]

@[simp]
theorem coe_incidenceSetEquivNeighborSetFirstSubdivisionInl_apply {G' : Graph α β} (v : V(G'))
    (e : G'.incidenceSet v.1) :
    (incidenceSetEquivNeighborSetFirstSubdivisionInl v e : SubdivVert G') =
      .inr ⟨e.1, e.2.edge_mem⟩ := by
  unfold incidenceSetEquivNeighborSetFirstSubdivisionInl; rfl

@[simp]
theorem coe_incidenceSetEquivNeighborSetFirstSubdivisionInl_symm_apply {G' : Graph α β}
    (v : V(G')) (e : E(G')) (h : (firstSubdivision G').Adj (.inl v) (.inr e)) :
    ((incidenceSetEquivNeighborSetFirstSubdivisionInl v).symm ⟨.inr e, h⟩ : β) = e.1 := by
  unfold incidenceSetEquivNeighborSetFirstSubdivisionInl; rfl

/-- The extended degree of an original vertex `Sum.inl v` in `firstSubdivision G'` equals the
extended cardinality of its incidence set in `G'`. -/
theorem encard_neighborSet_firstSubdivision_inl {G' : Graph α β} (v : V(G')) :
    ((firstSubdivision G').neighborSet (.inl v)).encard = (G'.incidenceSet v.1).encard :=
  (Set.encard_congr (incidenceSetEquivNeighborSetFirstSubdivisionInl v)).symm

private lemma neighborSet_firstSubdivision_inr_eq_pair {G' : Graph α β} (e : E(G')) {x y : α}
    (hxy : G'.IsLink e.1 x y) :
    (firstSubdivision G').neighborSet (.inr e) =
      {.inl ⟨x, hxy.left_mem⟩, .inl ⟨y, hxy.right_mem⟩} := by
  ext z; rcases z with v | f
  · simp only [mem_neighborSet, firstSubdivision_adj_inr_inl, mem_insert_iff, mem_singleton_iff,
      Sum.inl.injEq, Subtype.ext_iff]
    exact ⟨fun hv ↦ hv.eq_or_eq_of_isLink hxy,
      fun h ↦ h.elim (· ▸ hxy.inc_left) (· ▸ hxy.inc_right)⟩
  · simp

/-- In a loopless multigraph `G'`, every edge midpoint `Sum.inr e` has neighbor set of extended
cardinality `2` in `firstSubdivision G'`. -/
theorem encard_neighborSet_firstSubdivision_inr {G' : Graph α β} [G'.Loopless] (e : E(G')) :
    ((firstSubdivision G').neighborSet (.inr e)).encard = 2 := by
  obtain ⟨x, y, hxy⟩ := G'.exists_isLink_of_mem_edgeSet e.2
  rw [neighborSet_firstSubdivision_inr_eq_pair e hxy]
  exact Set.encard_pair (by simpa [Subtype.ext_iff] using hxy.ne)

/-- Every edge midpoint in `firstSubdivision G'` has extended degree `2` if and only if `G'` is
loopless. -/
theorem forall_encard_neighborSet_firstSubdivision_inr_eq_two_iff {G' : Graph α β} :
    (∀ e : E(G'), ((firstSubdivision G').neighborSet (.inr e)).encard = 2) ↔ G'.Loopless := by
  refine ⟨fun h ↦ ⟨fun e x hex ↦ ?_⟩, fun _ ↦ encard_neighborSet_firstSubdivision_inr⟩
  let e' : E(G') := ⟨e, hex.edge_mem⟩
  have h1 : ((firstSubdivision G').neighborSet (.inr e')).encard = 1 := by
    rw [neighborSet_firstSubdivision_inr_eq_pair e' hex, pair_eq_singleton, Set.encard_singleton]
  have h2 := h e'
  rw [h1] at h2; norm_num at h2

private lemma firstSubdivision_reachable_inl_of_walk {G' : Graph α β} {x y : α}
    (p : G'.Walk x y) (hx : x ∈ V(G')) :
    (firstSubdivision G').Reachable (.inl ⟨x, hx⟩) (.inl ⟨y, p.end_mem_vertexSet hx⟩) := by
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons a b _ e hlink _ ih =>
    have hadj₁ : (firstSubdivision G').Adj (.inl ⟨a, hx⟩) (.inr ⟨e, hlink.edge_mem⟩) :=
      hlink.inc_left
    have hadj₂ : (firstSubdivision G').Adj (.inr ⟨e, hlink.edge_mem⟩) (.inl ⟨b, hlink.right_mem⟩) :=
      hlink.inc_right
    exact (hadj₁.reachable.trans hadj₂.reachable).trans (ih hlink.right_mem)

private def subdivAssoc (G' : Graph α β) : SubdivVert G' → α → Prop
  | .inl v, a => a = v.1
  | .inr e, a => G'.Inc e.1 a

private lemma reachable_of_inc_of_inc {G' : Graph α β} {e : β} {a b : α}
    (ha : G'.Inc e a) (hb : G'.Inc e b) : G'.Reachable a b := by
  obtain ⟨x, y, hxy⟩ := G'.exists_isLink_of_mem_edgeSet ha.edge_mem
  rcases ha.eq_or_eq_of_isLink hxy with rfl | rfl <;>
    rcases hb.eq_or_eq_of_isLink hxy with rfl | rfl
  exacts [.refl hxy.left_mem, hxy.reachable, hxy.symm.reachable, .refl hxy.right_mem]

private lemma reachable_of_firstSubdivision_walk {G' : Graph α β} {z₁ z₂ : SubdivVert G'}
    (p : (firstSubdivision G').Walk z₁ z₂) {a b : α}
    (ha : subdivAssoc G' z₁ a) (hb : subdivAssoc G' z₂ b) : G'.Reachable a b := by
  induction p generalizing a with
  | @nil z =>
    rcases z with v | e
    · change a = v.1 at ha; change b = v.1 at hb; subst ha hb; exact .refl v.2
    · exact reachable_of_inc_of_inc ha hb
  | @cons x y _ hadj _ ih =>
    have hstep : ∃ c, subdivAssoc G' y c ∧ G'.Reachable a c := by
      rcases x with v | e <;> rcases y with w | f
      · exact False.elim hadj
      · subst ha; exact ⟨v.1, hadj, .refl v.2⟩
      · exact ⟨w.1, rfl, reachable_of_inc_of_inc ha hadj⟩
      · exact False.elim hadj
    obtain ⟨c, hc, hac⟩ := hstep
    exact hac.trans (ih hc hb)

/-- The first subdivision `firstSubdivision G'` is connected if and only if the multigraph `G'` is
connected. -/
@[simp]
theorem firstSubdivision_connected_iff {G' : Graph α β} :
    (firstSubdivision G').Connected ↔ G'.Connected := by
  rw [_root_.Graph.connected_iff_forall_reachable]
  constructor
  · intro hconn
    have hne : V(G').Nonempty := by
      obtain ⟨v | e⟩ := hconn.nonempty
      · exact ⟨v.1, v.2⟩
      · obtain ⟨x, _, hxy⟩ := G'.exists_isLink_of_mem_edgeSet e.2; exact ⟨x, hxy.left_mem⟩
    refine ⟨hne, fun x y hx hy ↦ ?_⟩
    obtain ⟨p⟩ := hconn.preconnected (.inl ⟨x, hx⟩) (.inl ⟨y, hy⟩)
    exact reachable_of_firstSubdivision_walk p rfl rfl
  · rintro ⟨⟨x₀, hx₀⟩, hreach⟩
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨.inl ⟨x₀, hx₀⟩, fun z ↦ ?_⟩
    rcases z with v | e
    · obtain ⟨_, ⟨p⟩⟩ := _root_.Graph.reachable_def.mp (hreach hx₀ v.2)
      exact firstSubdivision_reachable_inl_of_walk p hx₀
    · obtain ⟨x, _, hxy⟩ := G'.exists_isLink_of_mem_edgeSet e.2
      obtain ⟨_, ⟨p⟩⟩ := _root_.Graph.reachable_def.mp (hreach hx₀ hxy.left_mem)
      have hadj : (firstSubdivision G').Adj (.inl ⟨x, hxy.left_mem⟩) (.inr e) := hxy.inc_left
      exact (firstSubdivision_reachable_inl_of_walk p hx₀).trans hadj.reachable

private lemma card_edgeSet_eq_mul_of_isRegularOfDegree {G' : Graph α β}
    [Fintype V(G')] [Fintype E(G')] [G'.Loopless] {h : ℕ}
    (hreg : G'.IsRegularOfDegree (2 * h)) :
    Fintype.card E(G') = h * Fintype.card V(G') := by
  classical
  let s : Finset (SubdivVert G') := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let t : Finset (SubdivVert G') := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hbi : (firstSubdivision G').IsBipartiteWith
      (s : Set (SubdivVert G')) (t : Set (SubdivVert G')) :=
    by simpa [s, t] using firstSubdivision_isBipartiteWith G'
  have hsum := SimpleGraph.isBipartiteWith_sum_degrees_eq hbi
  have hdeg_inl : ∀ v : V(G'), (firstSubdivision G').degree (.inl v) = 2 * h := fun v ↦ by
    have henc : ((firstSubdivision G').neighborSet (.inl v)).encard = (2 * h : ℕ) := by
      rw [encard_neighborSet_firstSubdivision_inl,
        _root_.Graph.isRegularOfDegree_def.mp hreg v.1 v.2]
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← ENat.natCast_inj, Set.coe_fintypeCard, henc]
  have hdeg_inr : ∀ e : E(G'), (firstSubdivision G').degree (.inr e) = 2 := fun e ↦ by
    have henc : ((firstSubdivision G').neighborSet (.inr e)).encard = (2 : ℕ) :=
      encard_neighborSet_firstSubdivision_inr e
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← ENat.natCast_inj, Set.coe_fintypeCard, henc]
  have hmul : Fintype.card E(G') * 2 = (h * Fintype.card V(G')) * 2 := by
    have hlhs : ∑ x ∈ s, (firstSubdivision G').degree x = Fintype.card V(G') * (2 * h) := by
      simp [s, hdeg_inl]
    have hrhs : ∑ y ∈ t, (firstSubdivision G').degree y = Fintype.card E(G') * 2 := by
      simp [t, hdeg_inr]
    rw [← hrhs, ← hsum, hlhs]; ring
  exact Nat.eq_of_mul_eq_mul_right Nat.zero_lt_two hmul

/-- For `2 ≤ h`, the first subdivision of a finite `(2 * h)`-regular loopless multigraph is never
Hamiltonian, since its edge-midpoint part strictly outnumbers its original-vertex part whenever the
graph is nonempty. -/
theorem not_isHamiltonian_firstSubdivision_of_isRegularOfDegree (G' : Graph α β)
    [Fintype V(G')] [Fintype E(G')] [DecidableEq (SubdivVert G')] [G'.Loopless]
    {h : ℕ} (hh : 2 ≤ h) (hreg : G'.IsRegularOfDegree (2 * h)) :
    ¬ (firstSubdivision G').IsHamiltonian := by
  intro hham
  have hcardE : Fintype.card E(G') = h * Fintype.card V(G') :=
    card_edgeSet_eq_mul_of_isRegularOfDegree hreg
  have hposSub : 0 < Fintype.card (SubdivVert G') := Fintype.card_pos_iff.mpr hham.nonempty
  have hcardSub : Fintype.card (SubdivVert G') = Fintype.card V(G') + Fintype.card E(G') :=
    Fintype.card_sum
  have hposV : 1 ≤ Fintype.card V(G') := by
    by_contra! h0; have hV0 : Fintype.card V(G') = 0 := by omega
    rw [hV0, mul_zero] at hcardE; omega
  have hltVE : Fintype.card V(G') < Fintype.card E(G') :=
    calc Fintype.card V(G') < 2 * Fintype.card V(G') := by omega
      _ ≤ h * Fintype.card V(G') := Nat.mul_le_mul_right _ hh
      _ = Fintype.card E(G') := hcardE.symm
  clear hcardE
  have hn3 : 3 ≤ Fintype.card (SubdivVert G') := by omega
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card (SubdivVert G') = k + 2 :=
    ⟨Fintype.card (SubdivVert G') - 2, by omega⟩
  have hcont : cycleGraph (k + 2) ⊑ firstSubdivision G' :=
    hk ▸ (SimpleGraph.isHamiltonian_iff_cycleGraph_isContained hn3).mp hham
  obtain ⟨c⟩ := hcont
  let φ : Fin (k + 2) ≃ SubdivVert G' :=
    Equiv.ofBijective c ⟨c.injective,
      c.injective.surjective_of_finite (Fintype.equivFinOfCardEq hk).symm⟩
  have hadj_succ : ∀ i : Fin (k + 2), (firstSubdivision G').Adj (φ i) (φ (i + 1)) := fun i ↦
    c.toHom.map_adj (SimpleGraph.cycleGraph_adj.mpr (Or.inr (add_sub_cancel_left i 1)))
  let L : Finset (Fin (k + 2)) :=
    Finset.univ.map ⟨fun v : V(G') ↦ φ.symm (.inl v), φ.symm.injective.comp Sum.inl_injective⟩
  let R : Finset (Fin (k + 2)) :=
    Finset.univ.map ⟨fun e : E(G') ↦ φ.symm (.inr e), φ.symm.injective.comp Sum.inr_injective⟩
  have hRL : R = L.map ⟨(· + 1), add_left_injective 1⟩ := by
    ext j; simp only [L, R, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
    constructor
    · rintro ⟨e, rfl⟩
      have hadj := hadj_succ (φ.symm (.inr e) - 1)
      rw [sub_add_cancel, φ.apply_symm_apply] at hadj
      rcases hprev : φ (φ.symm (.inr e) - 1) with v | f
      · exact ⟨φ.symm (.inr e) - 1, ⟨v, by rw [← hprev, φ.symm_apply_apply]⟩, sub_add_cancel _ _⟩
      · rw [hprev] at hadj; exact False.elim hadj
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      have hadj := hadj_succ (φ.symm (.inl v))
      rw [φ.apply_symm_apply] at hadj
      rcases hnext : φ (φ.symm (.inl v) + 1) with w | e
      · rw [hnext] at hadj; exact False.elim hadj
      · exact ⟨e, by rw [← hnext, φ.symm_apply_apply]⟩
  have hcards : Fintype.card E(G') = Fintype.card V(G') := by
    simpa [L, R] using congrArg Finset.card hRL
  omega

end FirstSubdivision

section Functoriality

variable {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}

/-- A multigraph isomorphism `G₁.Iso G₂` induces a canonical simple-graph isomorphism between the
first subdivisions `firstSubdivision G₁` and `firstSubdivision G₂`. -/
def Iso.firstSubdivision {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} (f : G₁.Iso G₂) :
    firstSubdivision G₁ ≃g firstSubdivision G₂ where
  toEquiv := Equiv.sumCongr f.vertexEquiv f.edgeEquiv
  map_rel_iff' {x y} := by rcases x with v | e <;> rcases y with w | g <;> simp

@[simp]
theorem Iso.firstSubdivision_apply {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} (f : G₁.Iso G₂)
    (x : SubdivVert G₁) :
    Iso.firstSubdivision f x = Sum.map f.vertexEquiv f.edgeEquiv x := by
  unfold Iso.firstSubdivision; rfl

@[simp]
theorem Iso.firstSubdivision_symm_apply {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} (f : G₁.Iso G₂)
    (y : SubdivVert G₂) :
    (Iso.firstSubdivision f).symm y = Sum.map f.vertexEquiv.symm f.edgeEquiv.symm y := by
  unfold Iso.firstSubdivision; rfl

@[simp]
theorem Iso.firstSubdivision_refl (G' : Graph α₁ β₁) :
    Iso.firstSubdivision (_root_.Graph.Iso.refl G') = SimpleGraph.Iso.refl := by
  ext x; rcases x with v | e <;> simp

@[simp]
theorem Iso.firstSubdivision_trans {α₃ : Type*} {β₃ : Type*}
    {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} {G₃ : Graph α₃ β₃}
    (f : G₁.Iso G₂) (g : G₂.Iso G₃) :
    Iso.firstSubdivision (f.trans g) =
      (Iso.firstSubdivision f).trans (Iso.firstSubdivision g) := by
  ext x; rcases x with v | e <;> simp

@[simp]
theorem Iso.firstSubdivision_symm {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} (f : G₁.Iso G₂) :
    Iso.firstSubdivision f.symm = (Iso.firstSubdivision f).symm := by
  ext y; rcases y with v | e <;> simp

/-- The first subdivision of `Graph.ofSimpleGraph H` is canonically isomorphic to the simple-graph
`1`-subdivision `H.oneSubdivision`. -/
def firstSubdivisionOfSimpleGraphIso {V : Type u} (H : SimpleGraph V) :
    firstSubdivision (_root_.Graph.ofSimpleGraph H) ≃g H.oneSubdivision where
  toFun
    | .inl v => .inl v.1
    | .inr e => .inr ⟨e.1, e.2⟩
  invFun
    | .inl v => .inl ⟨v, Set.mem_univ v⟩
    | .inr e => .inr ⟨e.1, e.2⟩
  left_inv := by rintro (v | e) <;> rfl
  right_inv := by rintro (v | e) <;> rfl
  map_rel_iff' {x y} := by
    rcases x with v | e <;> rcases y with w | f
    · simp
    · simp only [Equiv.coe_fn_mk, oneSubdivision_adj_inl_inr, firstSubdivision_adj_inl_inr,
        _root_.Graph.inc_ofSimpleGraph]
      exact (and_iff_right f.2).symm
    · simp only [Equiv.coe_fn_mk, oneSubdivision_adj_inr_inl, firstSubdivision_adj_inr_inl,
        _root_.Graph.inc_ofSimpleGraph]
      exact (and_iff_right e.2).symm
    · simp

@[simp]
theorem firstSubdivisionOfSimpleGraphIso_apply {V : Type u} (H : SimpleGraph V)
    (x : SubdivVert (_root_.Graph.ofSimpleGraph H)) :
    firstSubdivisionOfSimpleGraphIso H x = Sum.map Subtype.val (fun e ↦ ⟨e.1, e.2⟩) x := by
  rcases x with v | e <;> rfl

@[simp]
theorem firstSubdivisionOfSimpleGraphIso_symm_apply {V : Type u} (H : SimpleGraph V)
    (y : H.OneSubdivVertex) :
    (firstSubdivisionOfSimpleGraphIso H).symm y =
      Sum.map (fun v ↦ ⟨v, Set.mem_univ v⟩) (fun e ↦ ⟨e.1, e.2⟩) y := by
  rcases y with v | e <;> rfl

end Functoriality

end PaperLib.Graph

/-! ### 2. `(d₁, d₂)`-Biregular Simple Graphs and Canonical Root Multigraph -/

namespace PaperLib.SimpleGraph

section Biregular

variable {V : Type u} {W : Type w}

/-- A simple graph `G` on `V` is `(d₁, d₂)`-biregular bipartite if `V` admits a spanning
bipartition `(A, B)` in which every vertex of `A` has extended degree `d₁` and every vertex of `B`
has extended degree `d₂`. -/
def IsBipartiteBiregular (G : SimpleGraph V) (d₁ d₂ : ℕ) : Prop :=
  ∃ A B : Set V, G.IsBipartiteWith A B ∧ A ∪ B = Set.univ ∧
    (∀ u ∈ A, (G.neighborSet u).encard = d₁) ∧ (∀ w ∈ B, (G.neighborSet w).encard = d₂)

/-- Definitional expansion of `PaperLib.SimpleGraph.IsBipartiteBiregular`. -/
theorem isBipartiteBiregular_def (G : SimpleGraph V) (d₁ d₂ : ℕ) :
    IsBipartiteBiregular G d₁ d₂ ↔
      ∃ A B : Set V, G.IsBipartiteWith A B ∧ A ∪ B = Set.univ ∧
        (∀ u ∈ A, (G.neighborSet u).encard = d₁) ∧
        (∀ w ∈ B, (G.neighborSet w).encard = d₂) := Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.IsBipartiteBiregular`. -/
@[grind =]
theorem isBipartiteBiregular_iff {G : SimpleGraph V} {d₁ d₂ : ℕ} :
    IsBipartiteBiregular G d₁ d₂ ↔
      ∃ A B : Set V, G.IsBipartiteWith A B ∧ A ∪ B = Set.univ ∧
        (∀ u ∈ A, (G.neighborSet u).encard = d₁) ∧
        (∀ w ∈ B, (G.neighborSet w).encard = d₂) := Iff.rfl

/-- Swapping the two parts of a `(d₁, d₂)`-biregular bipartite simple graph yields
`(d₂, d₁)`-biregularity. -/
theorem IsBipartiteBiregular.symm {G : SimpleGraph V} {d₁ d₂ : ℕ}
    (h : IsBipartiteBiregular G d₁ d₂) : IsBipartiteBiregular G d₂ d₁ :=
  let ⟨A, B, hbi, hU, hd₁, hd₂⟩ := h
  ⟨B, A, hbi.symm, Set.union_comm A B ▸ hU, hd₂, hd₁⟩

/-- Symmetry equivalence for `PaperLib.SimpleGraph.IsBipartiteBiregular`. -/
theorem isBipartiteBiregular_comm {G : SimpleGraph V} {d₁ d₂ : ℕ} :
    IsBipartiteBiregular G d₁ d₂ ↔ IsBipartiteBiregular G d₂ d₁ :=
  ⟨IsBipartiteBiregular.symm, IsBipartiteBiregular.symm⟩

private lemma isBipartiteWith_image_iso {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G')
    {A B : Set V} (hbi : G.IsBipartiteWith A B) :
    G'.IsBipartiteWith (φ '' A) (φ '' B) where
  disjoint := Set.disjoint_image_of_injective φ.injective hbi.disjoint
  mem_of_adj x y hadj := by
    rcases hbi.mem_of_adj (by simpa using φ.symm.map_rel_iff.mpr hadj) with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨⟨φ.symm x, hx, φ.apply_symm_apply x⟩, ⟨φ.symm y, hy, φ.apply_symm_apply y⟩⟩
    · exact Or.inr ⟨⟨φ.symm x, hx, φ.apply_symm_apply x⟩, ⟨φ.symm y, hy, φ.apply_symm_apply y⟩⟩

private lemma isBipartiteBiregular_of_iso {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G')
    {d₁ d₂ : ℕ} (h : IsBipartiteBiregular G d₁ d₂) : IsBipartiteBiregular G' d₁ d₂ := by
  obtain ⟨A, B, hbi, hU, hd₁, hd₂⟩ := h
  refine ⟨φ '' A, φ '' B, isBipartiteWith_image_iso φ hbi, ?_, ?_, ?_⟩
  · rw [← Set.image_union, hU, Set.image_univ, φ.surjective.range_eq]
  · rintro _ ⟨u, hu, rfl⟩; rw [← Set.encard_congr (φ.mapNeighborSet u), hd₁ u hu]
  · rintro _ ⟨w, hw, rfl⟩; rw [← Set.encard_congr (φ.mapNeighborSet w), hd₂ w hw]

/-- Simple-graph isomorphisms preserve `(d₁, d₂)`-biregular bipartiteness. -/
theorem Iso.isBipartiteBiregular_iff {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G')
    {d₁ d₂ : ℕ} :
    IsBipartiteBiregular G d₁ d₂ ↔ IsBipartiteBiregular G' d₁ d₂ :=
  ⟨isBipartiteBiregular_of_iso φ, isBipartiteBiregular_of_iso φ.symm⟩

/-- For `d₁ ≠ d₂`, any spanning vertex sets `A` and `B` of prescribed extended degrees `d₁` and
`d₂` in `G` coincide with the degree level sets `{u | (G.neighborSet u).encard = d₁}` and
`{w | (G.neighborSet w).encard = d₂}`. -/
theorem bipartiteBiregular_parts_eq_of_ne {G : SimpleGraph V} {A B : Set V} {d₁ d₂ : ℕ}
    (hne : d₁ ≠ d₂) (hU : A ∪ B = Set.univ)
    (hd₁ : ∀ u ∈ A, (G.neighborSet u).encard = d₁)
    (hd₂ : ∀ w ∈ B, (G.neighborSet w).encard = d₂) :
    A = {u : V | (G.neighborSet u).encard = d₁} ∧
      B = {w : V | (G.neighborSet w).encard = d₂} := by
  have hcast_ne : (d₁ : ℕ∞) ≠ (d₂ : ℕ∞) := mod_cast hne
  constructor <;> ext v <;> constructor
  · exact fun hv ↦ hd₁ v hv
  · intro hv; exact (Set.eq_univ_iff_forall.mp hU v).resolve_right
      fun hvB ↦ hcast_ne (hv.symm.trans (hd₂ v hvB))
  · exact fun hv ↦ hd₂ v hv
  · intro hv; exact (Set.eq_univ_iff_forall.mp hU v).resolve_left
      fun hvA ↦ hcast_ne ((hd₁ v hvA).symm.trans hv)

/-- When `d₁ ≠ d₂`, a `(d₁, d₂)`-biregular bipartite simple graph admits a unique spanning
bipartition `(A, B)` witnessing `(d₁, d₂)`-biregularity, given by its degree level sets. -/
theorem IsBipartiteBiregular.existsUnique_parts_of_ne {G : SimpleGraph V} {d₁ d₂ : ℕ}
    (h : IsBipartiteBiregular G d₁ d₂) (hne : d₁ ≠ d₂) :
    ∃! p : Set V × Set V, G.IsBipartiteWith p.1 p.2 ∧ p.1 ∪ p.2 = Set.univ ∧
      (∀ u ∈ p.1, (G.neighborSet u).encard = d₁) ∧
      (∀ w ∈ p.2, (G.neighborSet w).encard = d₂) := by
  obtain ⟨A, B, hbi, hU, hd₁, hd₂⟩ := h
  obtain ⟨rfl, rfl⟩ := bipartiteBiregular_parts_eq_of_ne hne hU hd₁ hd₂
  refine ⟨({u | (G.neighborSet u).encard = d₁}, {w | (G.neighborSet w).encard = d₂}),
    ⟨hbi, hU, hd₁, hd₂⟩, fun ⟨A', B'⟩ ⟨_, hU', hd₁', hd₂'⟩ ↦ ?_⟩
  obtain ⟨hA', hB'⟩ := bipartiteBiregular_parts_eq_of_ne hne hU' hd₁' hd₂'
  exact Prod.ext hA' hB'

end Biregular

end PaperLib.SimpleGraph

namespace PaperLib.Graph

/-- If `G'` is a `d`-regular loopless multigraph, then its first subdivision `firstSubdivision G'`
is `(d, 2)`-biregular bipartite. -/
theorem isBipartiteBiregular_firstSubdivision {α : Type u} {β : Type v} {G' : Graph α β}
    [G'.Loopless] {d : ℕ} (hreg : G'.IsRegularOfDegree d) :
    PaperLib.SimpleGraph.IsBipartiteBiregular (firstSubdivision G') d 2 := by
  refine ⟨Set.range Sum.inl, Set.range Sum.inr, firstSubdivision_isBipartiteWith G',
    Set.range_inl_union_range_inr, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    rw [encard_neighborSet_firstSubdivision_inl,
      _root_.Graph.isRegularOfDegree_def.mp hreg v.1 v.2]
  · rintro _ ⟨e, rfl⟩; exact encard_neighborSet_firstSubdivision_inr e

end PaperLib.Graph

namespace PaperLib.SimpleGraph

section BipartiteRootGraph

variable {V : Type u}

/-- The canonical root multigraph on vertex set `A ⊆ V` associated to a simple graph `G` and vertex
subsets `A, B ⊆ V`: an element `w ∈ B` forms an edge linking distinct vertices `u₁, u₂ ∈ A`
precisely when `G.neighborSet w = {u₁, u₂}`. -/
@[expose] def bipartiteRootGraph (G : SimpleGraph V) (A B : Set V) : Graph V V where
  vertexSet := A
  IsLink w u₁ u₂ := w ∈ B ∧ u₁ ∈ A ∧ u₂ ∈ A ∧ u₁ ≠ u₂ ∧ G.neighborSet w = {u₁, u₂}
  isLink_symm _ _ := ⟨fun u₁ u₂ ⟨hw, hu₁, hu₂, hne, hN⟩ ↦
    ⟨hw, hu₂, hu₁, hne.symm, hN.trans (Set.pair_comm u₁ u₂)⟩⟩
  eq_or_eq_of_isLink_of_isLink _ u₁ u₂ v₁ v₂ h₁ h₂ := by
    have hmem : u₁ ∈ ({v₁, v₂} : Set V) := h₂.2.2.2.2 ▸ h₁.2.2.2.2.symm ▸ Set.mem_insert u₁ {u₂}
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
  left_mem_of_isLink _ _ _ h := h.2.1

@[simp, grind =]
theorem vertexSet_bipartiteRootGraph (G : SimpleGraph V) (A B : Set V) :
    V(bipartiteRootGraph G A B) = A := rfl

/-- Definitional expansion of `IsLink` in `bipartiteRootGraph G A B`. -/
theorem bipartiteRootGraph_isLink_def (G : SimpleGraph V) (A B : Set V) (w u₁ u₂ : V) :
    (bipartiteRootGraph G A B).IsLink w u₁ u₂ ↔
      w ∈ B ∧ u₁ ∈ A ∧ u₂ ∈ A ∧ u₁ ≠ u₂ ∧ G.neighborSet w = {u₁, u₂} := Iff.rfl

/-- The canonical root multigraph `bipartiteRootGraph G A B` is always loopless. -/
instance instLooplessBipartiteRootGraph (G : SimpleGraph V) (A B : Set V) :
    (bipartiteRootGraph G A B).Loopless where
  not_isLoopAt := fun _ _ h ↦ h.2.2.2.1 rfl

/-- Under `G.IsBipartiteWith A B` with every vertex of `B` having extended degree `2`, `w` links
`u₁` and `u₂` in `bipartiteRootGraph G A B` if and only if `w ∈ B`, `u₁ ≠ u₂`, `G.Adj w u₁`, and
`G.Adj w u₂`. -/
theorem bipartiteRootGraph_isLink_iff {G : SimpleGraph V} {A B : Set V}
    (hbi : G.IsBipartiteWith A B) (hd₂ : ∀ w ∈ B, (G.neighborSet w).encard = 2) {w u₁ u₂ : V} :
    (bipartiteRootGraph G A B).IsLink w u₁ u₂ ↔
      w ∈ B ∧ u₁ ≠ u₂ ∧ G.Adj w u₁ ∧ G.Adj w u₂ := by
  rw [bipartiteRootGraph_isLink_def]
  constructor
  · rintro ⟨hw, _, _, hne, hN⟩
    exact ⟨hw, hne, hN.symm.subset (Set.mem_insert u₁ {u₂}),
      hN.symm.subset (Set.mem_insert_of_mem u₁ (Set.mem_singleton u₂))⟩
  · rintro ⟨hw, hne, hadj₁, hadj₂⟩
    have hsub : ({u₁, u₂} : Set V) ⊆ G.neighborSet w := by
      rintro z (rfl | rfl) <;> assumption
    have heq := ((Set.finite_singleton u₂).insert u₁).eq_of_subset_of_encard_le hsub
      (by rw [hd₂ w hw, Set.encard_pair hne])
    exact ⟨hw, hbi.mem_of_mem_adj' hw hadj₁.symm, hbi.mem_of_mem_adj' hw hadj₂.symm, hne, heq.symm⟩

/-- Under `G.IsBipartiteWith A B` with every vertex of `B` having extended degree `2`, the actual
edge set of `bipartiteRootGraph G A B` is `B`. -/
theorem edgeSet_bipartiteRootGraph {G : SimpleGraph V} {A B : Set V}
    (hbi : G.IsBipartiteWith A B) (hd₂ : ∀ w ∈ B, (G.neighborSet w).encard = 2) :
    E(bipartiteRootGraph G A B) = B := by
  ext w; rw [_root_.Graph.edge_mem_iff_exists_isLink]
  refine ⟨fun ⟨_, _, h⟩ ↦ h.1, fun hw ↦ ?_⟩
  obtain ⟨u₁, u₂, hne, hN⟩ := Set.encard_eq_two.mp (hd₂ w hw)
  exact ⟨u₁, u₂, (bipartiteRootGraph_isLink_iff hbi hd₂).mpr
    ⟨hw, hne, hN.symm.subset (Set.mem_insert u₁ {u₂}),
      hN.symm.subset (Set.mem_insert_of_mem u₁ (Set.mem_singleton u₂))⟩⟩

/-- Incidence characterization in `bipartiteRootGraph G A B` under `G.IsBipartiteWith A B` and
extended degree `2` on `B`. -/
theorem bipartiteRootGraph_inc_iff {G : SimpleGraph V} {A B : Set V}
    (hbi : G.IsBipartiteWith A B) (hd₂ : ∀ w ∈ B, (G.neighborSet w).encard = 2) {w u : V} :
    (bipartiteRootGraph G A B).Inc w u ↔ w ∈ B ∧ G.Adj w u := by
  refine ⟨fun ⟨_, hlink⟩ ↦ ?_, fun ⟨hw, hadj⟩ ↦ ?_⟩
  · obtain ⟨hw, _, hadj, _⟩ := (bipartiteRootGraph_isLink_iff hbi hd₂).mp hlink
    exact ⟨hw, hadj⟩
  · obtain ⟨u₁, u₂, hlink⟩ := (bipartiteRootGraph G A B).exists_isLink_of_mem_edgeSet
      ((edgeSet_bipartiteRootGraph hbi hd₂).symm.subset hw)
    rcases (hlink.2.2.2.2 ▸ hadj : u ∈ ({u₁, u₂} : Set V)) with rfl | rfl
    exacts [hlink.inc_left, hlink.inc_right]

/-- For `u ∈ A`, `(bipartiteRootGraph G A B).incidenceSet u` coincides with `G.neighborSet u`. -/
theorem incidenceSet_bipartiteRootGraph {G : SimpleGraph V} {A B : Set V}
    (hbi : G.IsBipartiteWith A B) (hd₂ : ∀ w ∈ B, (G.neighborSet w).encard = 2)
    {u : V} (hu : u ∈ A) :
    (bipartiteRootGraph G A B).incidenceSet u = G.neighborSet u := by
  ext w
  rw [_root_.Graph.mem_incidenceSet, bipartiteRootGraph_inc_iff hbi hd₂, mem_neighborSet, adj_comm]
  exact ⟨fun h ↦ h.2, fun hadj ↦ ⟨hbi.mem_of_mem_adj hu hadj, hadj⟩⟩

/-- When `(A, B)` is a spanning bipartition of `G` and every vertex in `B` has extended degree `2`,
the first subdivision of `bipartiteRootGraph G A B` is canonically isomorphic to `G`. -/
noncomputable def bipartiteRootGraphFirstSubdivisionIso {G : SimpleGraph V} {A B : Set V}
    (hbi : G.IsBipartiteWith A B) (hU : A ∪ B = Set.univ)
    (hd₂ : ∀ w ∈ B, (G.neighborSet w).encard = 2) :
    PaperLib.Graph.firstSubdivision (bipartiteRootGraph G A B) ≃g G where
  toEquiv := Equiv.ofBijective (Sum.elim Subtype.val Subtype.val) (by
    have hE : E(bipartiteRootGraph G A B) = B := edgeSet_bipartiteRootGraph hbi hd₂
    refine ⟨?_, fun v ↦ (Set.eq_univ_iff_forall.mp hU v).elim
      (fun hvA ↦ ⟨.inl ⟨v, hvA⟩, rfl⟩) (fun hvB ↦ ⟨.inr ⟨v, hE.symm.subset hvB⟩, rfl⟩)⟩
    rintro (u₁ | w₁) (u₂ | w₂) heq
    · exact congrArg Sum.inl (Subtype.ext heq)
    · change u₁.1 = w₂.1 at heq
      exact False.elim (Set.disjoint_left.mp hbi.disjoint u₁.2 (heq ▸ hE.subset w₂.2))
    · change w₁.1 = u₂.1 at heq
      exact False.elim (Set.disjoint_left.mp hbi.disjoint u₂.2 (heq.symm ▸ hE.subset w₁.2))
    · exact congrArg Sum.inr (Subtype.ext heq))
  map_rel_iff' {x y} := by
    have hE : E(bipartiteRootGraph G A B) = B := edgeSet_bipartiteRootGraph hbi hd₂
    rcases x with u₁ | w₁ <;> rcases y with u₂ | w₂
    · change G.Adj u₁.1 u₂.1 ↔ _
      simp only [PaperLib.Graph.firstSubdivision_adj_inl_inl, iff_false]
      exact fun hadj ↦ Set.disjoint_left.mp hbi.disjoint u₂.2 (hbi.mem_of_mem_adj u₁.2 hadj)
    · change G.Adj u₁.1 w₂.1 ↔ _
      rw [PaperLib.Graph.firstSubdivision_adj_inl_inr, bipartiteRootGraph_inc_iff hbi hd₂,
        and_iff_right (hE.subset w₂.2), adj_comm]
    · change G.Adj w₁.1 u₂.1 ↔ _
      rw [PaperLib.Graph.firstSubdivision_adj_inr_inl, bipartiteRootGraph_inc_iff hbi hd₂,
        and_iff_right (hE.subset w₁.2)]
    · change G.Adj w₁.1 w₂.1 ↔ _
      simp only [PaperLib.Graph.firstSubdivision_adj_inr_inr, iff_false]
      exact fun hadj ↦
        Set.disjoint_right.mp hbi.disjoint (hE.subset w₁.2)
          (hbi.mem_of_mem_adj' (hE.subset w₂.2) hadj)

@[simp]
theorem bipartiteRootGraphFirstSubdivisionIso_apply {G : SimpleGraph V} {A B : Set V}
    (hbi : G.IsBipartiteWith A B) (hU : A ∪ B = Set.univ)
    (hd₂ : ∀ w ∈ B, (G.neighborSet w).encard = 2)
    (x : PaperLib.Graph.SubdivVert (bipartiteRootGraph G A B)) :
    bipartiteRootGraphFirstSubdivisionIso hbi hU hd₂ x = Sum.elim Subtype.val Subtype.val x := by
  unfold bipartiteRootGraphFirstSubdivisionIso; rfl

/-- Projecting `(bipartiteRootGraphFirstSubdivisionIso hbi hU hd₂).symm v` back to `V` yields
`v`. -/
theorem bipartiteRootGraphFirstSubdivisionIso_symm_apply {G : SimpleGraph V} {A B : Set V}
    (hbi : G.IsBipartiteWith A B) (hU : A ∪ B = Set.univ)
    (hd₂ : ∀ w ∈ B, (G.neighborSet w).encard = 2) (v : V) :
    Sum.elim Subtype.val Subtype.val
      ((bipartiteRootGraphFirstSubdivisionIso hbi hU hd₂).symm v) = v :=
  (bipartiteRootGraphFirstSubdivisionIso hbi hU hd₂).apply_symm_apply v

@[simp]
theorem bipartiteRootGraphFirstSubdivisionIso_symm_apply_of_mem_left
    {G : SimpleGraph V} {A B : Set V}
    (hbi : G.IsBipartiteWith A B) (hU : A ∪ B = Set.univ)
    (hd₂ : ∀ w ∈ B, (G.neighborSet w).encard = 2) {v : V} (hv : v ∈ A) :
    (bipartiteRootGraphFirstSubdivisionIso hbi hU hd₂).symm v = .inl ⟨v, hv⟩ := by
  apply (bipartiteRootGraphFirstSubdivisionIso hbi hU hd₂).injective
  rw [RelIso.apply_symm_apply, bipartiteRootGraphFirstSubdivisionIso_apply, Sum.elim_inl]

@[simp]
theorem bipartiteRootGraphFirstSubdivisionIso_symm_apply_of_mem_right
    {G : SimpleGraph V} {A B : Set V}
    (hbi : G.IsBipartiteWith A B) (hU : A ∪ B = Set.univ)
    (hd₂ : ∀ w ∈ B, (G.neighborSet w).encard = 2) {v : V} (hv : v ∈ B) :
    (bipartiteRootGraphFirstSubdivisionIso hbi hU hd₂).symm v =
      .inr ⟨v, (edgeSet_bipartiteRootGraph hbi hd₂).symm.subset hv⟩ := by
  apply (bipartiteRootGraphFirstSubdivisionIso hbi hU hd₂).injective
  rw [RelIso.apply_symm_apply, bipartiteRootGraphFirstSubdivisionIso_apply, Sum.elim_inr]

/-- If `G.IsBipartiteWith A B`, every vertex of `B` has extended degree `2`, and every vertex of
`A` has extended degree `d`, then `bipartiteRootGraph G A B` is `d`-regular. -/
theorem isRegularOfDegree_bipartiteRootGraph {G : SimpleGraph V} {A B : Set V} {d : ℕ}
    (hbi : G.IsBipartiteWith A B) (hd₂ : ∀ w ∈ B, (G.neighborSet w).encard = 2)
    (hd₁ : ∀ u ∈ A, (G.neighborSet u).encard = d) :
    (bipartiteRootGraph G A B).IsRegularOfDegree d := by
  rw [_root_.Graph.isRegularOfDegree_def]
  intro u hu; rw [incidenceSet_bipartiteRootGraph hbi hd₂ hu]; exact hd₁ u hu

/-- A simple graph `G` on `V : Type u` is `(d, 2)`-biregular bipartite if and only if `G` is
isomorphic to the first subdivision of a `d`-regular loopless multigraph on `Type u`-valued
carriers. -/
theorem isBipartiteBiregular_two_iff_exists_firstSubdivision {G : SimpleGraph V} {d : ℕ} :
    IsBipartiteBiregular G d 2 ↔
      ∃ (α β : Type u) (G' : Graph α β),
        G'.Loopless ∧ G'.IsRegularOfDegree d ∧
          Nonempty (G ≃g PaperLib.Graph.firstSubdivision G') := by
  constructor
  · rintro ⟨A, B, hbi, hU, hd₁, hd₂⟩
    exact ⟨V, V, bipartiteRootGraph G A B, inferInstance,
      isRegularOfDegree_bipartiteRootGraph hbi hd₂ hd₁,
      ⟨(bipartiteRootGraphFirstSubdivisionIso hbi hU hd₂).symm⟩⟩
  · rintro ⟨α, β, G', _, hreg, ⟨φ⟩⟩
    exact (Iso.isBipartiteBiregular_iff φ).mpr
      (PaperLib.Graph.isBipartiteBiregular_firstSubdivision hreg)

end BipartiteRootGraph

end PaperLib.SimpleGraph

/-! ### 3. Line-Graph Anatomy of `PaperLib.Graph.firstSubdivision G'` and Concrete Witness -/

namespace PaperLib.Graph

section LineGraphAnatomy

variable {α : Type u} {β : Type v}

/-- Canonical equivalence between incident vertex-edge pairs `(v, e)` of `G'` and the edges of
`firstSubdivision G'`, sending `⟨(v, e), h⟩` to the unordered pair
`s(Sum.inl v, Sum.inr e)`. -/
def firstSubdivisionEdgeEquiv (G' : Graph α β) :
    {p : V(G') × E(G') // G'.Inc p.2.1 p.1.1} ≃ (firstSubdivision G').edgeSet where
  toFun p := ⟨s(.inl p.1.1, .inr p.1.2), p.2⟩
  invFun ε :=
    let opt : Sym2 (SubdivVert G') → Option (V(G') × E(G')) :=
      Sym2.lift ⟨fun
        | .inl v, .inr e => some (v, e)
        | .inr e, .inl v => some (v, e)
        | _, _ => none, fun x y ↦ by cases x <;> cases y <;> rfl⟩
    have hsome : (opt ε.1).isSome = true := by
      obtain ⟨z, hz⟩ := ε; induction z using Sym2.ind with | _ x y =>
      rcases x with v | e <;> rcases y with w | f <;> first | exact False.elim hz | rfl
    ⟨(opt ε.1).get hsome, by
      obtain ⟨z, hz⟩ := ε; induction z using Sym2.ind with | _ x y =>
      rcases x with v | e <;> rcases y with w | f <;> first | exact False.elim hz | exact hz⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := by
    rintro ⟨z, hz⟩; induction z using Sym2.ind with | _ x y =>
    rcases x with v | e <;> rcases y with w | f
    exacts [False.elim hz, rfl, Subtype.ext Sym2.eq_swap, False.elim hz]

@[simp]
theorem coe_firstSubdivisionEdgeEquiv_apply (G' : Graph α β)
    (p : {p : V(G') × E(G') // G'.Inc p.2.1 p.1.1}) :
    (firstSubdivisionEdgeEquiv G' p : Sym2 (SubdivVert G')) = s(.inl p.1.1, .inr p.1.2) := by
  unfold firstSubdivisionEdgeEquiv; rfl

@[simp]
theorem firstSubdivisionEdgeEquiv_symm_apply_mk_inl_inr (G' : Graph α β)
    (v : V(G')) (e : E(G')) (h : G'.Inc e.1 v.1) :
    (firstSubdivisionEdgeEquiv G').symm ⟨s(.inl v, .inr e), h⟩ = ⟨(v, e), h⟩ := by
  unfold firstSubdivisionEdgeEquiv; rfl

@[simp]
theorem firstSubdivisionEdgeEquiv_symm_apply_mk_inr_inl (G' : Graph α β)
    (e : E(G')) (v : V(G')) (h : G'.Inc e.1 v.1) :
    (firstSubdivisionEdgeEquiv G').symm ⟨s(.inr e, .inl v), h⟩ = ⟨(v, e), h⟩ := by
  unfold firstSubdivisionEdgeEquiv; rfl

/-- The vertex clique in `(firstSubdivision G').edgeSet` attached to an original vertex
`v : V(G')`, consisting of all subdivision edges incident to `Sum.inl v`. -/
def firstSubdivisionVertexClique (G' : Graph α β) (v : V(G')) :
    Set (firstSubdivision G').edgeSet := {ε | .inl v ∈ ε.1}

/-- Definitional expansion of `PaperLib.Graph.firstSubdivisionVertexClique`. -/
theorem firstSubdivisionVertexClique_def (G' : Graph α β) (v : V(G')) :
    firstSubdivisionVertexClique G' v = {ε | .inl v ∈ ε.1} := by
  unfold firstSubdivisionVertexClique; rfl

@[simp, grind =]
theorem mem_firstSubdivisionVertexClique {G' : Graph α β} {v : V(G')}
    {ε : (firstSubdivision G').edgeSet} :
    ε ∈ firstSubdivisionVertexClique G' v ↔ .inl v ∈ ε.1 := Iff.rfl

/-- An edge `firstSubdivisionEdgeEquiv G' p` lies in `firstSubdivisionVertexClique G' v` iff its
vertex component equals `v`. -/
theorem firstSubdivisionEdgeEquiv_mem_firstSubdivisionVertexClique {G' : Graph α β}
    {p : {p : V(G') × E(G') // G'.Inc p.2.1 p.1.1}} {v : V(G')} :
    firstSubdivisionEdgeEquiv G' p ∈ firstSubdivisionVertexClique G' v ↔ p.1.1 = v := by
  simp [eq_comm]

/-- For every `v : V(G')`, `firstSubdivisionVertexClique G' v` is a clique in the line graph
`(firstSubdivision G').lineGraph`. -/
theorem isClique_lineGraph_firstSubdivisionVertexClique (G' : Graph α β) (v : V(G')) :
    (firstSubdivision G').lineGraph.IsClique (firstSubdivisionVertexClique G' v) :=
  fun _ h₁ _ h₂ hne ↦ SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne, .inl v, h₁, h₂⟩

/-- The extended cardinality of the vertex clique `firstSubdivisionVertexClique G' v` equals the
extended cardinality of `G'.incidenceSet v.1`. -/
theorem encard_firstSubdivisionVertexClique (G' : Graph α β) (v : V(G')) :
    (firstSubdivisionVertexClique G' v).encard = (G'.incidenceSet v.1).encard := by
  let f : G'.incidenceSet v.1 → firstSubdivisionVertexClique G' v :=
    fun e ↦ ⟨firstSubdivisionEdgeEquiv G' ⟨(v, ⟨e.1, e.2.edge_mem⟩), e.2⟩, by simp⟩
  refine (Set.encard_congr (Equiv.ofBijective f ⟨fun e₁ e₂ heq ↦ ?_, fun ⟨ε, hε⟩ ↦ ?_⟩)).symm
  · exact Subtype.ext (congrArg (fun q ↦ q.1.2.1)
      ((firstSubdivisionEdgeEquiv G').injective (Subtype.mk.inj heq)))
  · obtain ⟨⟨⟨w, e⟩, hwe⟩, rfl⟩ := (firstSubdivisionEdgeEquiv G').surjective ε
    rw [firstSubdivisionEdgeEquiv_mem_firstSubdivisionVertexClique] at hε
    dsimp at hε; subst hε; exact ⟨⟨e.1, hwe⟩, rfl⟩

/-- Vertex cliques of distinct original vertices of `G'` are disjoint. -/
theorem pairwise_disjoint_firstSubdivisionVertexClique (G' : Graph α β) :
    Pairwise fun v₁ v₂ : V(G') ↦
      Disjoint (firstSubdivisionVertexClique G' v₁) (firstSubdivisionVertexClique G' v₂) := by
  intro v₁ v₂ hne; rw [Set.disjoint_left]; intro ε h₁ h₂
  obtain ⟨p, rfl⟩ := (firstSubdivisionEdgeEquiv G').surjective ε
  rw [firstSubdivisionEdgeEquiv_mem_firstSubdivisionVertexClique] at h₁ h₂
  exact hne (h₁.symm.trans h₂)

/-- The vertex cliques `firstSubdivisionVertexClique G' v` over `v : V(G')` partition the entire
edge set `(firstSubdivision G').edgeSet`. -/
theorem iUnion_firstSubdivisionVertexClique_eq_univ (G' : Graph α β) :
    (⋃ v : V(G'), firstSubdivisionVertexClique G' v) = Set.univ := by
  ext ε; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨p, rfl⟩ := (firstSubdivisionEdgeEquiv G').surjective ε
  exact ⟨p.1.1, by simp⟩

/-- Two subdivision edges `firstSubdivisionEdgeEquiv G' ⟨(v₁, e₁), h₁⟩` and
`firstSubdivisionEdgeEquiv G' ⟨(v₂, e₂), h₂⟩` are adjacent in `(firstSubdivision G').lineGraph` if
and only if either they share the same original vertex (`v₁ = v₂ ∧ e₁ ≠ e₂`) or they are the two
halves of the same subdivided edge (`e₁ = e₂ ∧ v₁ ≠ v₂`). -/
theorem lineGraph_firstSubdivision_adj_iff {G' : Graph α β}
    {v₁ v₂ : V(G')} {e₁ e₂ : E(G')} (h₁ : G'.Inc e₁.1 v₁.1) (h₂ : G'.Inc e₂.1 v₂.1) :
    (firstSubdivision G').lineGraph.Adj
      (firstSubdivisionEdgeEquiv G' ⟨(v₁, e₁), h₁⟩)
      (firstSubdivisionEdgeEquiv G' ⟨(v₂, e₂), h₂⟩) ↔
      (v₁ = v₂ ∧ e₁ ≠ e₂) ∨ (e₁ = e₂ ∧ v₁ ≠ v₂) := by
  rw [SimpleGraph.lineGraph_adj_iff_exists, (firstSubdivisionEdgeEquiv G').injective.ne_iff]
  simp only [coe_firstSubdivisionEdgeEquiv_apply, ne_eq, Subtype.mk.injEq, Prod.mk.injEq, not_and]
  constructor
  · rintro ⟨hne, v | e, hz₁, hz₂⟩
    · simp only [Sym2.mem_iff, Sum.inl.injEq, reduceCtorEq, or_false] at hz₁ hz₂
      subst hz₁ hz₂; exact Or.inl ⟨rfl, hne rfl⟩
    · simp only [Sym2.mem_iff, reduceCtorEq, Sum.inr.injEq, false_or] at hz₁ hz₂
      subst hz₁ hz₂; exact Or.inr ⟨rfl, fun hv ↦ hne hv rfl⟩
  · rintro (⟨rfl, he⟩ | ⟨rfl, hv⟩)
    · exact ⟨fun _ ↦ he, .inl v₁, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    · exact ⟨fun h _ ↦ hv h, .inr e₁, Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩

/-- In a loopless multigraph `G'`, each subdivision edge
`firstSubdivisionEdgeEquiv G' ⟨(v, e), h⟩` has a unique neighbor in
`(firstSubdivision G').lineGraph` outside `firstSubdivisionVertexClique G' v` (namely the opposite
half of the subdivided edge `e`). -/
theorem existsUnique_lineGraph_firstSubdivision_adj_notMem {G' : Graph α β} [G'.Loopless]
    {v : V(G')} {e : E(G')} (h : G'.Inc e.1 v.1) :
    ∃! ε : (firstSubdivision G').edgeSet,
      (firstSubdivision G').lineGraph.Adj (firstSubdivisionEdgeEquiv G' ⟨(v, e), h⟩) ε ∧
        ε ∉ firstSubdivisionVertexClique G' v := by
  obtain ⟨u, huv, hlink⟩ := h.isNonloopAt
  let u' : V(G') := ⟨u, hlink.right_mem⟩
  have hu'v : u' ≠ v := fun heq ↦ huv (congrArg Subtype.val heq)
  refine ⟨firstSubdivisionEdgeEquiv G' ⟨(u', e), hlink.inc_right⟩,
    ⟨(lineGraph_firstSubdivision_adj_iff h hlink.inc_right).mpr (Or.inr ⟨rfl, hu'v.symm⟩),
      by rwa [firstSubdivisionEdgeEquiv_mem_firstSubdivisionVertexClique]⟩, ?_⟩
  intro ε ⟨hadj, hnotmem⟩
  obtain ⟨⟨⟨w, f⟩, hwf⟩, rfl⟩ := (firstSubdivisionEdgeEquiv G').surjective ε
  rw [firstSubdivisionEdgeEquiv_mem_firstSubdivisionVertexClique] at hnotmem
  rcases (lineGraph_firstSubdivision_adj_iff h hwf).mp hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact False.elim (hnotmem rfl)
  · have hwu : w.1 = u := hwf.eq_of_isLink_of_ne_left hlink (Subtype.coe_ne_coe.mpr hnotmem)
    congr 1; ext1; exact Prod.ext (Subtype.ext hwu) rfl

end LineGraphAnatomy

section BananaWitness

/-- A banana multigraph between distinct vertices `u ≠ v` is loopless. -/
theorem loopless_banana {α : Type u} {β : Type v} {u v : α} (huv : u ≠ v) (F : Set β) :
    (_root_.Graph.banana u v F).Loopless where
  not_isLoopAt := fun _ _ h ↦ huv (_root_.Graph.banana_isLoopAt.mp h).2.2

private theorem isRegularOfDegree_banana_aux :
    (_root_.Graph.banana false true (Set.univ : Set (Fin 4))).IsRegularOfDegree 4 := by
  rw [_root_.Graph.isRegularOfDegree_def]
  intro b _
  have hinc :
      (_root_.Graph.banana false true (Set.univ : Set (Fin 4))).incidenceSet b = Set.univ := by
    cases b <;> ext e <;> simp
  rw [hinc, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]

/-- Concrete realization of `K_{2, 4}` (`completeBipartiteGraph Bool (Fin 4)`) as the first
subdivision of the non-simple `4`-regular loopless banana multigraph
`Graph.banana false true (Set.univ : Set (Fin 4))`. -/
def bananaBoolFinFourFirstSubdivisionIso :
    firstSubdivision (_root_.Graph.banana false true (Set.univ : Set (Fin 4))) ≃g
      completeBipartiteGraph Bool (Fin 4) where
  toFun
    | .inl b => .inl b.1
    | .inr i => .inr i.1
  invFun
    | .inl b => .inl ⟨b, by cases b <;> simp⟩
    | .inr i => .inr ⟨i, Set.mem_univ i⟩
  left_inv := by rintro (b | i) <;> rfl
  right_inv := by rintro (b | i) <;> rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨b₁, _⟩ | ⟨i₁, _⟩ <;> rcases y with ⟨b₂, _⟩ | ⟨i₂, _⟩
    · simp
    · cases b₁ <;> simp
    · cases b₂ <;> simp
    · simp

@[simp]
theorem bananaBoolFinFourFirstSubdivisionIso_apply
    (x : SubdivVert (_root_.Graph.banana false true (Set.univ : Set (Fin 4)))) :
    bananaBoolFinFourFirstSubdivisionIso x = Sum.map Subtype.val Subtype.val x := by
  rcases x with b | i <;> rfl

@[simp]
theorem bananaBoolFinFourFirstSubdivisionIso_symm_apply (y : Bool ⊕ Fin 4) :
    bananaBoolFinFourFirstSubdivisionIso.symm y =
      Sum.map (fun b ↦ ⟨b, by cases b <;> simp⟩) (fun i ↦ ⟨i, Set.mem_univ i⟩) y := by
  rcases y with b | i <;> rfl

/-- The complete bipartite graph `K_{2, 4}` (`completeBipartiteGraph Bool (Fin 4)`) is not
Hamiltonian, realized directly as an instance of
`PaperLib.Graph.not_isHamiltonian_firstSubdivision_of_isRegularOfDegree` for `h = 2`. -/
theorem not_isHamiltonian_completeBipartiteGraph_bool_fin_four :
    ¬ (completeBipartiteGraph Bool (Fin 4)).IsHamiltonian := by
  classical
  let G' := _root_.Graph.banana false true (Set.univ : Set (Fin 4))
  have : G'.Loopless := loopless_banana Bool.false_ne_true _
  intro hham
  apply not_isHamiltonian_firstSubdivision_of_isRegularOfDegree G' (h := 2) (by omega)
    isRegularOfDegree_banana_aux
  intro hcard
  obtain ⟨a, p, hp⟩ := hham (bananaBoolFinFourFirstSubdivisionIso.card_eq ▸ hcard)
  exact ⟨bananaBoolFinFourFirstSubdivisionIso.symm a,
    p.map bananaBoolFinFourFirstSubdivisionIso.symm.toHom,
    hp.map bananaBoolFinFourFirstSubdivisionIso.symm.bijective⟩

end BananaWitness

end PaperLib.Graph
