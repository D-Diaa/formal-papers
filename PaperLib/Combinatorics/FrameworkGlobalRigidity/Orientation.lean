module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.GenericRigidity

import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Weak $d$-Orientations, $k$-Core Non-Desert Subgraphs, and Stream Acyclicity

Combinatorial theory of $k$-core (non-desert) subgraphs, desert-vanishing of equilibrium stresses
at general-position configurations, weak $d$-orientations and $d$-orientations on simple graphs,
classification of non-desert edges into sources, streams, and sinks, and stream-cycle elimination
preserving prescribed boundary incidences.

## Main declarations

* `SimpleGraph.coreSubgraph`, `SimpleGraph.coreSubgraph_def`,
  `SimpleGraph.le_coreSubgraph_of_forall_ncard`, `SimpleGraph.ncard_neighborSet_coreSubgraph_ge`,
  `SimpleGraph.coreSubgraph_isInduced`, `SimpleGraph.coreSubgraph_adj_iff`,
  `SimpleGraph.coreSubgraph_eq_bot_of_forall_lt`.
* `EuclideanSpace.InGeneralPosition.linearIndependent_vsub`,
  `EuclideanGeometry.IsEquilibriumStress.eq_zero_of_not_mem_coreSubgraph`.
* `SimpleGraph.streamRel`, `SimpleGraph.IsWeakDOrientation`, `SimpleGraph.IsDOrientation`,
  `SimpleGraph.IsOrientationSource`, `SimpleGraph.IsOrientationStream`,
  `SimpleGraph.IsOrientationSink`, `SimpleGraph.orientationSources`,
  `SimpleGraph.orientationStreams`, `SimpleGraph.orientationSinks`.
* `SimpleGraph.exists_isWeakDOrientation_avoiding_set`,
  `SimpleGraph.exists_isWeakDOrientation_avoiding`, `SimpleGraph.exists_isWeakDOrientation`.
* Witnesses: `SimpleGraph.topFinFourTwoIncoming`,
  `SimpleGraph.isDOrientation_topFinFourTwo`, `SimpleGraph.coreSubgraph_topFinThreeThree`,
  `SimpleGraph.not_exists_isWeakDOrientation_topFinThree_three`.
-/

@[expose] public section

open scoped EuclideanGeometry

namespace SimpleGraph

section CoreSubgraph
variable {V : Type*}

/-- The $k$-core (non-desert) subgraph of a simple graph `G`: the supremum of all subgraphs `H`
in which every vertex of `H` has at least `k` neighbors in `H`. -/
def coreSubgraph (G : SimpleGraph V) (k : ℕ) : G.Subgraph :=
  sSup {H : G.Subgraph | ∀ v ∈ H.verts, k ≤ (H.neighborSet v).ncard}

/-- Definitional unfolding of `SimpleGraph.coreSubgraph`. -/
theorem coreSubgraph_def (G : SimpleGraph V) (k : ℕ) :
    G.coreSubgraph k =
      sSup {H : G.Subgraph | ∀ v ∈ H.verts, k ≤ (H.neighborSet v).ncard} := rfl

/-- Any subgraph of `G` whose vertices all have at least `k` neighbors in the subgraph is
contained in `G.coreSubgraph k`. -/
theorem le_coreSubgraph_of_forall_ncard {G : SimpleGraph V} {k : ℕ} {H : G.Subgraph}
    (hH : ∀ v ∈ H.verts, k ≤ (H.neighborSet v).ncard) : H ≤ G.coreSubgraph k :=
  le_sSup hH

/-- Every vertex of `G.coreSubgraph k` has at least `k` neighbors in `G.coreSubgraph k` when `V`
is finite. -/
theorem ncard_neighborSet_coreSubgraph_ge [Finite V] (G : SimpleGraph V) (k : ℕ) {v : V}
    (hv : v ∈ (G.coreSubgraph k).verts) : k ≤ ((G.coreSubgraph k).neighborSet v).ncard := by
  rw [coreSubgraph_def, Subgraph.verts_sSup, Set.mem_iUnion₂] at hv
  obtain ⟨H, hH, hvH⟩ := hv
  have hle : H ≤ G.coreSubgraph k := le_coreSubgraph_of_forall_ncard hH
  have hsub : H.neighborSet v ⊆ (G.coreSubgraph k).neighborSet v := fun w hw ↦ hle.2 hw
  exact (hH v hvH).trans (Set.ncard_le_ncard hsub (Set.toFinite _))

/-- `G.coreSubgraph k` is an induced subgraph of `G` when `V` is finite. -/
theorem coreSubgraph_isInduced [Finite V] (G : SimpleGraph V) (k : ℕ) :
    (G.coreSubgraph k).IsInduced := by
  intro u hu v hv huv
  let H := (⊤ : G.Subgraph).induce (G.coreSubgraph k).verts
  have hle : G.coreSubgraph k ≤ H := ⟨Set.Subset.rfl, fun {a b} hab ↦
    ⟨hab.fst_mem, hab.snd_mem, hab.adj_sub⟩⟩
  have hH_le : H ≤ G.coreSubgraph k := le_coreSubgraph_of_forall_ncard fun w hw ↦ by
    have hsub : (G.coreSubgraph k).neighborSet w ⊆ H.neighborSet w := fun z hz ↦ hle.2 hz
    exact (G.ncard_neighborSet_coreSubgraph_ge k hw).trans
      (Set.ncard_le_ncard hsub (Set.toFinite _))
  exact hH_le.2 ⟨hu, hv, huv⟩

/-- Adjacency characterization of `G.coreSubgraph k` for finite vertex sets. -/
@[simp, grind =] theorem coreSubgraph_adj_iff [Finite V] (G : SimpleGraph V) (k : ℕ) {u v : V} :
    (G.coreSubgraph k).Adj u v ↔
      G.Adj u v ∧ u ∈ (G.coreSubgraph k).verts ∧ v ∈ (G.coreSubgraph k).verts :=
  ⟨fun h ↦ ⟨h.adj_sub, h.fst_mem, h.snd_mem⟩,
    fun ⟨huv, hu, hv⟩ ↦ G.coreSubgraph_isInduced k hu hv huv⟩

/-- If every vertex of `G` has fewer than `k` neighbors, then `G.coreSubgraph k = ⊥`. -/
theorem coreSubgraph_eq_bot_of_forall_lt [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hlt : ∀ v : V, (G.neighborSet v).ncard < k) : G.coreSubgraph k = ⊥ := by
  rw [Subgraph.eq_bot_iff_verts_eq_empty, Set.eq_empty_iff_forall_notMem]
  intro v hv
  have hge := G.ncard_neighborSet_coreSubgraph_ge k hv
  have hle : ((G.coreSubgraph k).neighborSet v).ncard ≤ (G.neighborSet v).ncard :=
    Set.ncard_le_ncard (Subgraph.neighborSet_subset _ v) (Set.toFinite _)
  have := hlt v
  omega

end CoreSubgraph

end SimpleGraph

namespace EuclideanGeometry

section CoreDesertStress

/-- For a general-position configuration $p \colon V \to \mathbb{R}^d$, any set `T` of at most
`d` vertices not containing `v` has linearly independent difference vectors `p v - p w`. -/
theorem _root_.EuclideanSpace.InGeneralPosition.linearIndependent_vsub {V : Type*} {d : ℕ}
    {p : V → EuclideanSpace ℝ (Fin d)} (hp : EuclideanSpace.InGeneralPosition p)
    {v : V} {T : Finset V} (hvT : v ∉ T) (hcard : T.card ≤ d) :
    LinearIndependent ℝ (fun w : T ↦ p v - p w.1) := by
  classical
  let s : Finset V := insert v T
  have hscard : s.card ≤ d + 1 := by rw [Finset.card_insert_of_notMem hvT]; omega
  have haff : AffineIndependent ℝ (fun x : s ↦ p x.1) := hp s hscard
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ (fun x : s ↦ p x.1)
    ⟨v, Finset.mem_insert_self v T⟩).mp haff
  let emb : T ↪ {x : s // x ≠ ⟨v, Finset.mem_insert_self v T⟩} :=
    ⟨fun w ↦ ⟨⟨w.1, Finset.mem_insert_of_mem w.2⟩, fun h ↦ by
        have hwv : w.1 = v := Subtype.ext_iff.mp h
        exact hvT (hwv ▸ w.2)⟩,
      fun _ _ h ↦ Subtype.ext (by simpa using congrArg (fun z ↦ z.1.1) h)⟩
  have hli_sub := hli.comp emb emb.injective
  rw [Fintype.linearIndependent_iff] at hli_sub ⊢
  intro c hc w
  refine hli_sub c ?_ w
  rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
  convert hc using 2 with x
  change -(c x • (p x.1 - p v)) = c x • (p v - p x.1)
  module

/-- **Desert vanishing lemma**: at a general-position configuration $p \colon V \to \mathbb{R}^d$,
every equilibrium stress $\omega$ of $(G, p)$ vanishes on all desert edges (all edges outside the
$(d + 1)$-core `G.coreSubgraph (d + 1)`). -/
theorem IsEquilibriumStress.eq_zero_of_not_mem_coreSubgraph {V : Type*} [Fintype V] {d : ℕ}
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hp : EuclideanSpace.InGeneralPosition p) {ω : V → V → ℝ}
    (hω : IsEquilibriumStress G p ω) {u v : V}
    (hnot : ¬ (G.coreSubgraph (d + 1)).Adj u v) : ω u v = 0 := by
  classical
  let H := G.coreSubgraph (d + 1)
  let Hverts : Finset V := H.verts.toFinset
  have hpeel : ∀ n : ℕ, ∃ S : Finset V, Hverts ⊆ S ∧
      (∀ a b : V, a ∉ S → ω a b = 0) ∧ (S = Hverts ∨ S.card ≤ Fintype.card V - n) := by
    intro n
    induction n with
    | zero =>
      exact ⟨Finset.univ, Finset.subset_univ _, fun a _ ha ↦ (ha (Finset.mem_univ a)).elim,
        Or.inr (by simp)⟩
    | succ n ih =>
      obtain ⟨S, hsub, hzero, hcard⟩ := ih
      rcases eq_or_ne S Hverts with rfl | hne
      · exact ⟨Hverts, Finset.Subset.rfl, hzero, Or.inl rfl⟩
      · have hS_card : S.card ≤ Fintype.card V - n := by
          rcases hcard with rfl | hc
          · exact (hne rfl).elim
          · exact hc
        let HS : G.Subgraph := (⊤ : G.Subgraph).induce (S : Set V)
        have hnot_core : ¬ (∀ v ∈ HS.verts, d + 1 ≤ (HS.neighborSet v).ncard) := by
          intro hdeg
          have hle : HS ≤ H := G.le_coreSubgraph_of_forall_ncard hdeg
          have hS_sub : S ⊆ Hverts := fun x hx ↦ Set.mem_toFinset.mpr (hle.1 hx)
          exact hne (Finset.Subset.antisymm hS_sub hsub)
        push Not at hnot_core
        obtain ⟨v, hvS, hvdeg⟩ := hnot_core
        have hvS' : v ∈ S := hvS
        have hvnotH : v ∉ Hverts := by
          intro hvH
          have hv_mem : v ∈ H.verts := Set.mem_toFinset.mp hvH
          have hsub_nbr : H.neighborSet v ⊆ HS.neighborSet v := fun w hw ↦ by
            have hw' : H.Adj v w := hw
            exact ⟨hsub (Set.mem_toFinset.mpr hw'.fst_mem),
              hsub (Set.mem_toFinset.mpr hw'.snd_mem), hw'.adj_sub⟩
          have hge := (G.ncard_neighborSet_coreSubgraph_ge (d + 1) hv_mem).trans
            (Set.ncard_le_ncard hsub_nbr (Set.toFinite _))
          omega
        let T : Finset V := S.filter (G.Adj v)
        have hT_eq : (T : Set V) = HS.neighborSet v := by
          ext w
          simp only [Finset.mem_coe, Finset.mem_filter, T, SimpleGraph.Subgraph.mem_neighborSet,
            SimpleGraph.Subgraph.induce_adj, SimpleGraph.Subgraph.top_adj, HS]
          exact ⟨fun ⟨hwS, hvw⟩ ↦ ⟨hvS', hwS, hvw⟩,
            fun ⟨_, hwS, hvw⟩ ↦ ⟨hwS, hvw⟩⟩
        have hT_card : T.card ≤ d := by
          rw [← Set.ncard_coe_finset, hT_eq]
          omega
        have hvT : v ∉ T := fun h ↦ G.loopless.irrefl v (Finset.mem_filter.mp h).2
        have hsum := hω.2 v
        have hsum_T : ∑ w : T, ω v w.1 • (p v - p w.1) = 0 := by
          rw [← hsum, Finset.sum_coe_sort T (fun w ↦ ω v w • (p v - p w))]
          refine Finset.sum_subset (Finset.subset_univ T) fun w _ hwT ↦ ?_
          by_cases hwS : w ∈ S
          · have hnad : ¬ G.Adj v w := fun h ↦ hwT (Finset.mem_filter.mpr ⟨hwS, h⟩)
            rw [hω.1.eq_zero_of_not_adj hnad, zero_smul]
          · rw [hω.1.symm v w, hzero w v hwS, zero_smul]
        have hli := hp.linearIndependent_vsub hvT hT_card
        have hωT : ∀ w : T, ω v w.1 = 0 := Fintype.linearIndependent_iff.mp hli _ hsum_T
        have hωv : ∀ b : V, ω v b = 0 := fun b ↦ by
          by_cases hbT : b ∈ T
          · exact hωT ⟨b, hbT⟩
          · by_cases hbS : b ∈ S
            · exact hω.1.eq_zero_of_not_adj fun h ↦ hbT (Finset.mem_filter.mpr ⟨hbS, h⟩)
            · exact hω.1.symm v b ▸ hzero b v hbS
        refine ⟨S.erase v,
          fun x hx ↦ Finset.mem_erase.mpr ⟨fun hxv ↦ hvnotH (hxv ▸ hx), hsub hx⟩,
          fun a b ha ↦ ?_, Or.inr ?_⟩
        · by_cases hav : a = v
          · subst hav; exact hωv b
          · exact hzero a b (fun haS ↦ ha (Finset.mem_erase.mpr ⟨hav, haS⟩))
        · rw [Finset.card_erase_of_mem hvS']
          have hpos : 0 < S.card := Finset.card_pos.mpr ⟨v, hvS'⟩
          omega
  obtain ⟨S, hsub, hzero, hcard⟩ := hpeel (Fintype.card V)
  have hSeq : S = Hverts := by
    rcases hcard with rfl | hc
    · rfl
    · rw [Nat.sub_self, Nat.le_zero, Finset.card_eq_zero] at hc
      subst hc
      exact (Finset.subset_empty.mp hsub).symm
  subst hSeq
  by_cases hadj : G.Adj u v
  · rw [SimpleGraph.coreSubgraph_adj_iff] at hnot
    by_cases hu : u ∈ H.verts
    · by_cases hv : v ∈ H.verts
      · exact (hnot ⟨hadj, hu, hv⟩).elim
      · exact hω.1.symm u v ▸ hzero v u (fun h ↦ hv (Set.mem_toFinset.mp h))
    · exact hzero u v (fun h ↦ hu (Set.mem_toFinset.mp h))
  · exact hω.1.eq_zero_of_not_adj hadj

end CoreDesertStress

end EuclideanGeometry

namespace SimpleGraph

section WeakDOrientationDefs
variable {V : Type*}

/-- Directed stream relation on vertices induced by a subgraph `H` and an incoming-neighbor
assignment `incoming`: `streamRel H incoming u v` holds when `{u, v}` is an edge of `H` that is
outgoing at `u` (`v ∉ incoming u`) and incoming at `v` (`u ∈ incoming v`). -/
def streamRel {G : SimpleGraph V} (H : G.Subgraph) (incoming : V → Finset V) (u v : V) : Prop :=
  H.Adj u v ∧ v ∉ incoming u ∧ u ∈ incoming v

/-- Definitional unfolding of `SimpleGraph.streamRel`. -/
theorem streamRel_def {G : SimpleGraph V} (H : G.Subgraph) (incoming : V → Finset V) (u v : V) :
    streamRel H incoming u v = (H.Adj u v ∧ v ∉ incoming u ∧ u ∈ incoming v) := rfl

/-- Unfolding characterization of `SimpleGraph.streamRel`. -/
@[simp, grind =] theorem streamRel_iff {G : SimpleGraph V} {H : G.Subgraph}
    {incoming : V → Finset V} {u v : V} :
    streamRel H incoming u v ↔ H.Adj u v ∧ v ∉ incoming u ∧ u ∈ incoming v := Iff.rfl

/-- `streamRel H incoming` is irreflexive. -/
theorem streamRel_irrefl {G : SimpleGraph V} {H : G.Subgraph} {incoming : V → Finset V}
    (u : V) : ¬ streamRel H incoming u u :=
  fun h ↦ H.loopless.irrefl u h.1

/-- `streamRel H incoming` is asymmetric (no directed 2-cycles). -/
theorem streamRel_asymm {G : SimpleGraph V} {H : G.Subgraph} {incoming : V → Finset V}
    {u v : V} (h : streamRel H incoming u v) : ¬ streamRel H incoming v u :=
  fun h' ↦ h'.2.1 h.2.2

/-- A weak $d$-orientation on `(G, H, incoming)` consists of a subgraph `H ≤ G` and an assignment
`incoming : V → Finset V` selecting `d` incoming neighbors in `H` at every vertex of `H`
(and `∅` outside `H`) such that the directed stream relation `streamRel H incoming` is acyclic. -/
def IsWeakDOrientation (G : SimpleGraph V) (d : ℕ) (H : G.Subgraph) (incoming : V → Finset V) :
    Prop :=
  (∀ v ∈ H.verts, (incoming v : Set V) ⊆ H.neighborSet v ∧ (incoming v).card = d) ∧
    (∀ v ∉ H.verts, incoming v = ∅) ∧
    ∀ v : V, ¬ Relation.TransGen (streamRel H incoming) v v

/-- Definitional unfolding of `SimpleGraph.IsWeakDOrientation`. -/
theorem isWeakDOrientation_def (G : SimpleGraph V) (d : ℕ) (H : G.Subgraph)
    (incoming : V → Finset V) :
    IsWeakDOrientation G d H incoming =
      ((∀ v ∈ H.verts, (incoming v : Set V) ⊆ H.neighborSet v ∧ (incoming v).card = d) ∧
        (∀ v ∉ H.verts, incoming v = ∅) ∧
        ∀ v : V, ¬ Relation.TransGen (streamRel H incoming) v v) := rfl

/-- Unfolding characterization of `SimpleGraph.IsWeakDOrientation`. -/
@[grind =] theorem isWeakDOrientation_iff {G : SimpleGraph V} {d : ℕ} {H : G.Subgraph}
    {incoming : V → Finset V} :
    IsWeakDOrientation G d H incoming ↔
      (∀ v ∈ H.verts, (incoming v : Set V) ⊆ H.neighborSet v ∧ (incoming v).card = d) ∧
        (∀ v ∉ H.verts, incoming v = ∅) ∧
        ∀ v : V, ¬ Relation.TransGen (streamRel H incoming) v v := Iff.rfl

/-- Every vertex of a weak $d$-orientation has at least `d` neighbors in `H` when `V` is finite. -/
theorem IsWeakDOrientation.ncard_neighborSet_ge [Finite V] {G : SimpleGraph V} {d : ℕ}
    {H : G.Subgraph} {incoming : V → Finset V} (hΓ : IsWeakDOrientation G d H incoming) {v : V}
    (hv : v ∈ H.verts) : d ≤ (H.neighborSet v).ncard := by
  obtain ⟨hsub, hcard⟩ := hΓ.1 v hv
  rw [← hcard, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

/-- An ordinary $d$-orientation on `(G, H, incoming)` is a weak $d$-orientation on the
non-desert $(d + 1)$-core `H = G.coreSubgraph (d + 1)`. -/
def IsDOrientation (G : SimpleGraph V) (d : ℕ) (H : G.Subgraph)
    (incoming : V → Finset V) : Prop :=
  H = G.coreSubgraph (d + 1) ∧ IsWeakDOrientation G d H incoming

/-- Definitional unfolding of `SimpleGraph.IsDOrientation`. -/
theorem isDOrientation_def (G : SimpleGraph V) (d : ℕ) (H : G.Subgraph)
    (incoming : V → Finset V) :
    IsDOrientation G d H incoming =
      (H = G.coreSubgraph (d + 1) ∧ IsWeakDOrientation G d H incoming) := rfl

/-- Unfolding characterization of `SimpleGraph.IsDOrientation`. -/
@[grind =] theorem isDOrientation_iff {G : SimpleGraph V} {d : ℕ} {H : G.Subgraph}
    {incoming : V → Finset V} :
    IsDOrientation G d H incoming ↔
      H = G.coreSubgraph (d + 1) ∧ IsWeakDOrientation G d H incoming := Iff.rfl

/-- Every $d$-orientation is a weak $d$-orientation. -/
theorem IsDOrientation.isWeakDOrientation {G : SimpleGraph V} {d : ℕ} {H : G.Subgraph}
    {incoming : V → Finset V} (hΓ : IsDOrientation G d H incoming) :
    IsWeakDOrientation G d H incoming := hΓ.2

end WeakDOrientationDefs

section EdgeClassification
variable {V : Type*}

/-- An edge `e` of `H` is a source for `incoming` if it is incoming at both endpoints. -/
def IsOrientationSource {G : SimpleGraph V} (H : G.Subgraph) (incoming : V → Finset V)
    (e : Sym2 V) : Prop :=
  e ∈ H.edgeSet ∧
    Sym2.lift ⟨fun u v ↦ v ∈ incoming u ∧ u ∈ incoming v,
      fun _ _ ↦ propext and_comm⟩ e

/-- Definitional unfolding of `SimpleGraph.IsOrientationSource`. -/
theorem isOrientationSource_def {G : SimpleGraph V} (H : G.Subgraph) (incoming : V → Finset V)
    (e : Sym2 V) :
    IsOrientationSource H incoming e =
      (e ∈ H.edgeSet ∧
        Sym2.lift ⟨fun u v ↦ v ∈ incoming u ∧ u ∈ incoming v,
          fun _ _ ↦ propext and_comm⟩ e) :=
  rfl

/-- Equivalence characterization of `SimpleGraph.IsOrientationSource` on `s(u, v)`. -/
@[simp, grind =] theorem isOrientationSource_mk {G : SimpleGraph V} {H : G.Subgraph}
    {incoming : V → Finset V} {u v : V} :
    IsOrientationSource H incoming s(u, v) ↔
      H.Adj u v ∧ v ∈ incoming u ∧ u ∈ incoming v := by
  simp [isOrientationSource_def, Subgraph.mem_edgeSet]

/-- An edge `e` of `H` is a stream for `incoming` if it is incoming at exactly one endpoint. -/
def IsOrientationStream {G : SimpleGraph V} (H : G.Subgraph) (incoming : V → Finset V)
    (e : Sym2 V) : Prop :=
  e ∈ H.edgeSet ∧
    Sym2.lift ⟨fun u v ↦ (v ∈ incoming u ∧ u ∉ incoming v) ∨
        (u ∈ incoming v ∧ v ∉ incoming u),
      fun _ _ ↦ propext or_comm⟩ e

/-- Definitional unfolding of `SimpleGraph.IsOrientationStream`. -/
theorem isOrientationStream_def {G : SimpleGraph V} (H : G.Subgraph) (incoming : V → Finset V)
    (e : Sym2 V) :
    IsOrientationStream H incoming e =
      (e ∈ H.edgeSet ∧
        Sym2.lift ⟨fun u v ↦ (v ∈ incoming u ∧ u ∉ incoming v) ∨
            (u ∈ incoming v ∧ v ∉ incoming u),
          fun _ _ ↦ propext or_comm⟩ e) := rfl

/-- Equivalence characterization of `SimpleGraph.IsOrientationStream` on `s(u, v)`. -/
@[simp, grind =] theorem isOrientationStream_mk {G : SimpleGraph V} {H : G.Subgraph}
    {incoming : V → Finset V} {u v : V} :
    IsOrientationStream H incoming s(u, v) ↔
      H.Adj u v ∧ ((v ∈ incoming u ∧ u ∉ incoming v) ∨
        (u ∈ incoming v ∧ v ∉ incoming u)) := by
  simp [isOrientationStream_def, Subgraph.mem_edgeSet]

/-- An edge `e` of `H` is a sink for `incoming` if it is incoming at neither endpoint. -/
def IsOrientationSink {G : SimpleGraph V} (H : G.Subgraph) (incoming : V → Finset V)
    (e : Sym2 V) : Prop :=
  e ∈ H.edgeSet ∧
    Sym2.lift ⟨fun u v ↦ v ∉ incoming u ∧ u ∉ incoming v,
      fun _ _ ↦ propext and_comm⟩ e

/-- Definitional unfolding of `SimpleGraph.IsOrientationSink`. -/
theorem isOrientationSink_def {G : SimpleGraph V} (H : G.Subgraph) (incoming : V → Finset V)
    (e : Sym2 V) :
    IsOrientationSink H incoming e =
      (e ∈ H.edgeSet ∧
        Sym2.lift ⟨fun u v ↦ v ∉ incoming u ∧ u ∉ incoming v,
          fun _ _ ↦ propext and_comm⟩ e) :=
  rfl

/-- Equivalence characterization of `SimpleGraph.IsOrientationSink` on `s(u, v)`. -/
@[simp, grind =] theorem isOrientationSink_mk {G : SimpleGraph V} {H : G.Subgraph}
    {incoming : V → Finset V} {u v : V} :
    IsOrientationSink H incoming s(u, v) ↔
      H.Adj u v ∧ v ∉ incoming u ∧ u ∉ incoming v := by
  simp [isOrientationSink_def, Subgraph.mem_edgeSet]

/-- Every edge of `H` is a source, a stream, or a sink. -/
theorem edge_classification_trichotomy {G : SimpleGraph V} {H : G.Subgraph}
    {incoming : V → Finset V} {e : Sym2 V} (he : e ∈ H.edgeSet) :
    IsOrientationSource H incoming e ∨ IsOrientationStream H incoming e ∨
      IsOrientationSink H incoming e := by
  induction e using Sym2.inductionOn with | _ u v =>
  have hadj : H.Adj u v := he
  by_cases h1 : v ∈ incoming u <;> by_cases h2 : u ∈ incoming v
  · exact Or.inl (isOrientationSource_mk.mpr ⟨hadj, h1, h2⟩)
  · exact Or.inr (Or.inl (isOrientationStream_mk.mpr ⟨hadj, Or.inl ⟨h1, h2⟩⟩))
  · exact Or.inr (Or.inl (isOrientationStream_mk.mpr ⟨hadj, Or.inr ⟨h2, h1⟩⟩))
  · exact Or.inr (Or.inr (isOrientationSink_mk.mpr ⟨hadj, h1, h2⟩))

/-- `Finset` of source edges of `(H, incoming)`. -/
noncomputable def orientationSources [Finite V] {G : SimpleGraph V} (H : G.Subgraph)
    (incoming : V → Finset V) : Finset (Sym2 V) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact Finset.univ.filter (IsOrientationSource H incoming)

/-- Membership characterization for `SimpleGraph.orientationSources`. -/
@[simp, grind =] theorem mem_orientationSources [Finite V] {G : SimpleGraph V} {H : G.Subgraph}
    {incoming : V → Finset V} {e : Sym2 V} :
    e ∈ orientationSources H incoming ↔ IsOrientationSource H incoming e := by
  classical
  simp [orientationSources]

/-- `Finset` of stream edges of `(H, incoming)`. -/
noncomputable def orientationStreams [Finite V] {G : SimpleGraph V} (H : G.Subgraph)
    (incoming : V → Finset V) : Finset (Sym2 V) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact Finset.univ.filter (IsOrientationStream H incoming)

/-- Membership characterization for `SimpleGraph.orientationStreams`. -/
@[simp, grind =] theorem mem_orientationStreams [Finite V] {G : SimpleGraph V} {H : G.Subgraph}
    {incoming : V → Finset V} {e : Sym2 V} :
    e ∈ orientationStreams H incoming ↔ IsOrientationStream H incoming e := by
  classical
  simp [orientationStreams]

/-- `Finset` of sink edges of `(H, incoming)`. -/
noncomputable def orientationSinks [Finite V] {G : SimpleGraph V} (H : G.Subgraph)
    (incoming : V → Finset V) : Finset (Sym2 V) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact Finset.univ.filter (IsOrientationSink H incoming)

/-- Membership characterization for `SimpleGraph.orientationSinks`. -/
@[simp, grind =] theorem mem_orientationSinks [Finite V] {G : SimpleGraph V} {H : G.Subgraph}
    {incoming : V → Finset V} {e : Sym2 V} :
    e ∈ orientationSinks H incoming ↔ IsOrientationSink H incoming e := by
  classical
  simp [orientationSinks]

end EdgeClassification

section CycleElimination
variable {V : Type*}

private lemma transGen_cases_head {r : V → V → Prop} {x z : V} (h : Relation.TransGen r x z) :
    r x z ∨ ∃ y, r x y ∧ Relation.TransGen r y z := by
  induction h with
  | single hxz => exact Or.inl hxz
  | @tail b c _ hbc ih =>
    rcases ih with hxb | ⟨y, hxy, hyb⟩
    · exact Or.inr ⟨b, hxb, Relation.TransGen.single hbc⟩
    · exact Or.inr ⟨y, hxy, Relation.TransGen.tail hyb hbc⟩

private lemma exists_cycle_triple_of_not_acyclic {r : V → V → Prop}
    (hirr : ∀ v, ¬ r v v) (hasymm : ∀ u v, r u v → ¬ r v u)
    (hnot : ¬ ∀ v, ¬ Relation.TransGen r v v) :
    ∃ a b c : V,
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ r a b ∧ r b c ∧ Relation.TransGen r c a := by
  push Not at hnot
  obtain ⟨b, hb⟩ := hnot
  rcases transGen_cases_head hb with hbb | ⟨c, hbc, hcb⟩
  · exact (hirr b hbb).elim
  · cases hcb with
    | single hcb1 => exact (hasymm b c hbc hcb1).elim
    | @tail a _ hca hab =>
      have hab_ne : a ≠ b := fun h ↦ hirr b (h ▸ hab)
      have hbc_ne : b ≠ c := fun h ↦ hirr b (h ▸ hbc)
      have hac_ne : a ≠ c := fun h ↦ hasymm a b hab (h ▸ hbc)
      exact ⟨a, b, c, hab_ne, hbc_ne, hac_ne, hab, hbc, hca⟩

private lemma exists_isWeakDOrientation_avoid_set_aux [Finite V] {G : SimpleGraph V} {d : ℕ}
    (H : G.Subgraph) (avoid : Set V) (in₀ : V → Finset V) :
    ∀ n : ℕ, ∀ inc : V → Finset V,
      (∀ v ∈ H.verts, (inc v : Set V) ⊆ H.neighborSet v ∧ (inc v).card = d) →
      (∀ v ∉ H.verts, inc v = ∅) →
      (∀ r ∈ avoid, inc r = in₀ r) →
      (∀ r ∈ avoid, ∀ v, ¬ streamRel H inc r v) →
      (∀ r ∈ avoid, ∀ v ∈ H.neighborSet r, r ∈ inc v ↔ r ∈ in₀ v) →
      (orientationStreams H inc).card ≤ n →
      ∃ incoming : V → Finset V, G.IsWeakDOrientation d H incoming ∧
        (∀ r ∈ avoid, incoming r = in₀ r) ∧
        (∀ r ∈ avoid, ∀ v ∈ H.neighborSet r, r ∈ incoming v ↔ r ∈ in₀ v) := by
  classical
  intro n
  induction n with
  | zero =>
    intro inc hsub hnot hinc0 hno_out hnbr hle0
    have hemp : orientationStreams H inc = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp hle0)
    have hacyc : ∀ x : V, ¬ Relation.TransGen (streamRel H inc) x x := by
      intro x hx
      rcases transGen_cases_head hx with hxx | ⟨y, hxy, _⟩
      · exact streamRel_irrefl x hxx
      · have hmem : s(x, y) ∈ orientationStreams H inc :=
          mem_orientationStreams.mpr
            (isOrientationStream_mk.mpr ⟨hxy.1, Or.inr ⟨hxy.2.2, hxy.2.1⟩⟩)
        rw [hemp] at hmem
        exact Finset.notMem_empty _ hmem
    exact ⟨inc, ⟨hsub, hnot, hacyc⟩, hinc0, hnbr⟩
  | succ n ih =>
    intro inc hsub hnot hinc0 hno_out hnbr hle
    by_cases hacyc : ∀ x : V, ¬ Relation.TransGen (streamRel H inc) x x
    · exact ⟨inc, ⟨hsub, hnot, hacyc⟩, hinc0, hnbr⟩
    · obtain ⟨a, b, c, hab_ne, hbc_ne, hac_ne, hab, hbc, hca⟩ :=
        exists_cycle_triple_of_not_acyclic streamRel_irrefl (fun _ _ ↦ streamRel_asymm) hacyc
      have ha_av : a ∉ avoid := fun h ↦ hno_out a h b hab
      have hb_av : b ∉ avoid := fun h ↦ hno_out b h c hbc
      have hc_av : c ∉ avoid := fun h ↦ by
        rcases transGen_cases_head hca with h1 | ⟨z, hcz, _⟩
        · exact hno_out c h a h1
        · exact hno_out c h z hcz
      let inc' : V → Finset V := Function.update inc b (insert c ((inc b).erase a))
      have hsub' :
          ∀ v ∈ H.verts, (inc' v : Set V) ⊆ H.neighborSet v ∧ (inc' v).card = d := by
        intro v hv
        by_cases hvb : v = b
        · subst hvb
          obtain ⟨hsub_b, hcard_b⟩ := hsub v hv
          refine ⟨?_, ?_⟩
          · intro w hw
            simp only [inc', Function.update_self, Finset.coe_insert, Finset.coe_erase,
              Set.mem_insert_iff, Set.mem_sdiff, Finset.mem_coe] at hw
            rcases hw with rfl | ⟨hw, _⟩
            · exact hbc.1
            · exact hsub_b hw
          · have ha_mem : a ∈ inc v := hab.2.2
            have hc_nmem : c ∉ inc v := hbc.2.1
            have hc_nmem' : c ∉ (inc v).erase a := fun h ↦ hc_nmem (Finset.mem_of_mem_erase h)
            dsimp only [inc']
            rw [Function.update_self, Finset.card_insert_of_notMem hc_nmem',
              Finset.card_erase_of_mem ha_mem]
            have hpos : 0 < (inc v).card := Finset.card_pos.mpr ⟨a, ha_mem⟩
            omega
        · simpa [inc', hvb] using hsub v hv
      have hnot' : ∀ v ∉ H.verts, inc' v = ∅ := fun v hv ↦ by
        have hvb : v ≠ b := fun h ↦ hv (h ▸ hbc.1.fst_mem)
        simpa [inc', hvb] using hnot v hv
      have hinc0' : ∀ r ∈ avoid, inc' r = in₀ r := fun r hr ↦ by
        have hrb : r ≠ b := fun h ↦ hb_av (h ▸ hr)
        simp [inc', hrb, hinc0 r hr]
      have hno_out' : ∀ r ∈ avoid, ∀ v, ¬ streamRel H inc' r v := fun r hr v hv ↦ by
        apply hno_out r hr v
        have hrb : r ≠ b := fun h ↦ hb_av (h ▸ hr)
        have hrc : r ≠ c := fun h ↦ hc_av (h ▸ hr)
        refine ⟨hv.1, ?_, ?_⟩
        · simpa [inc', hrb] using hv.2.1
        · by_cases hvb : v = b
          · subst hvb
            have hmem : r ∈ insert c ((inc v).erase a) := by
              simpa [inc', Function.update_self] using hv.2.2
            rcases Finset.mem_insert.mp hmem with rfl | h_er
            · exact (hrc rfl).elim
            · exact Finset.mem_of_mem_erase h_er
          · simpa [inc', hvb] using hv.2.2
      have hnbr' : ∀ r ∈ avoid, ∀ v ∈ H.neighborSet r, r ∈ inc' v ↔ r ∈ in₀ v := by
        intro r hr v hv
        have hra : r ≠ a := fun h ↦ ha_av (h ▸ hr)
        have hrc : r ≠ c := fun h ↦ hc_av (h ▸ hr)
        by_cases hvb : v = b
        · subst hvb
          simpa [inc', hrc, hra] using hnbr r hr v hv
        · simpa [inc', hvb] using hnbr r hr v hv
      have hnot_ab : ¬ IsOrientationStream H inc' s(a, b) := by
        rw [isOrientationStream_mk]
        have ha_nmem : a ∉ inc' b := by simp [inc', hac_ne]
        have hb_nmem : b ∉ inc' a := by simpa [inc', hab_ne] using hab.2.1
        rintro ⟨_, ⟨hb_mem, _⟩ | ⟨ha_mem, _⟩⟩
        · exact hb_nmem hb_mem
        · exact ha_nmem ha_mem
      have hnot_bc : ¬ IsOrientationStream H inc' s(b, c) := by
        rw [isOrientationStream_mk]
        have hc_mem : c ∈ inc' b := by simp [inc']
        have hb_mem : b ∈ inc' c := by simpa [inc', hbc_ne.symm] using hbc.2.2
        rintro ⟨_, ⟨_, hnb⟩ | ⟨_, hnc⟩⟩
        · exact hnb hb_mem
        · exact hnc hc_mem
      have hstr_sub : orientationStreams H inc' ⊆
          (orientationStreams H inc).erase s(a, b) := by
        intro e he
        rw [mem_orientationStreams] at he
        have he_ne_ab : e ≠ s(a, b) := fun h ↦ hnot_ab (h ▸ he)
        have he_ne_bc : e ≠ s(b, c) := fun h ↦ hnot_bc (h ▸ he)
        refine Finset.mem_erase.mpr ⟨he_ne_ab, mem_orientationStreams.mpr ?_⟩
        induction e using Sym2.inductionOn with | _ x y =>
        rw [isOrientationStream_mk] at he ⊢
        refine ⟨he.1, ?_⟩
        have hmem_x : y ∈ inc' x ↔ y ∈ inc x := by
          by_cases hxb : x = b
          · subst hxb
            have hya : y ≠ a := fun h ↦ he_ne_ab (by simp [h, Sym2.eq_swap])
            have hyc : y ≠ c := fun h ↦ he_ne_bc (by simp [h])
            simp [inc', hyc, hya]
          · simp [inc', hxb]
        have hmem_y : x ∈ inc' y ↔ x ∈ inc y := by
          by_cases hyb : y = b
          · subst hyb
            have hxa : x ≠ a := fun h ↦ he_ne_ab (by simp [h])
            have hxc : x ≠ c := fun h ↦ he_ne_bc (by simp [h, Sym2.eq_swap])
            simp [inc', hxc, hxa]
          · simp [inc', hyb]
        simpa [hmem_x, hmem_y] using he.2
      have hab_mem : s(a, b) ∈ orientationStreams H inc :=
        mem_orientationStreams.mpr
          (isOrientationStream_mk.mpr ⟨hab.1, Or.inr ⟨hab.2.2, hab.2.1⟩⟩)
      have hcard_lt : (orientationStreams H inc').card ≤ n := by
        have := Finset.card_le_card hstr_sub
        rw [Finset.card_erase_of_mem hab_mem] at this
        omega
      exact ih inc' hsub' hnot' hinc0' hno_out' hnbr' hcard_lt

/-- **Prescribed-set acyclic orientation existence**: given a subgraph `H ≤ G`, an avoided vertex
set `avoid : Set V`, and an initial incoming assignment `in₀` of size `d` at every vertex of `H`
such that no vertex in `avoid` has outgoing streams, we can eliminate all stream cycles while
preserving `in₀ r` and the incoming/outgoing status of every edge incident to `r ∈ avoid`. -/
theorem exists_isWeakDOrientation_avoiding_set [Finite V] {G : SimpleGraph V} {d : ℕ}
    (H : G.Subgraph) (avoid : Set V) (in₀ : V → Finset V)
    (hsub : ∀ v ∈ H.verts, (in₀ v : Set V) ⊆ H.neighborSet v ∧ (in₀ v).card = d)
    (hnot : ∀ v ∉ H.verts, in₀ v = ∅) (hno_out : ∀ r ∈ avoid, ∀ v, ¬ streamRel H in₀ r v) :
    ∃ incoming : V → Finset V, G.IsWeakDOrientation d H incoming ∧
      (∀ r ∈ avoid, incoming r = in₀ r) ∧
      ∀ r ∈ avoid, ∀ v ∈ H.neighborSet r, r ∈ incoming v ↔ r ∈ in₀ v := by
  classical
  exact exists_isWeakDOrientation_avoid_set_aux H avoid in₀ (orientationStreams H in₀).card in₀
    hsub hnot (fun _ _ ↦ rfl) hno_out (fun _ _ _ _ ↦ Iff.rfl) le_rfl

/-- **Prescribed-root acyclic orientation existence**: given a subgraph `H ≤ G`, a root
vertex `r₀`, and an initial incoming assignment `in₀` of size `d` at every vertex of `H` such
that `r₀` has no outgoing streams, we can eliminate all stream cycles while preserving
`in₀ r₀` and the incoming/outgoing status of every edge incident to `r₀`. -/
theorem exists_isWeakDOrientation_avoiding [Finite V] {G : SimpleGraph V} {d : ℕ} (H : G.Subgraph)
    (r₀ : V) (in₀ : V → Finset V)
    (hsub : ∀ v ∈ H.verts, (in₀ v : Set V) ⊆ H.neighborSet v ∧ (in₀ v).card = d)
    (hnot : ∀ v ∉ H.verts, in₀ v = ∅) (hno_out : ∀ v, ¬ streamRel H in₀ r₀ v) :
    ∃ incoming : V → Finset V, G.IsWeakDOrientation d H incoming ∧
      incoming r₀ = in₀ r₀ ∧
      ∀ v ∈ H.neighborSet r₀, r₀ ∈ incoming v ↔ r₀ ∈ in₀ v := by
  obtain ⟨incoming, hΓ, hinc, hnbr⟩ :=
    exists_isWeakDOrientation_avoiding_set H {r₀} in₀ hsub hnot (fun _ hr ↦ hr ▸ hno_out)
  exact ⟨incoming, hΓ, hinc r₀ rfl, hnbr r₀ rfl⟩

/-- Every subgraph `H ≤ G` with minimum degree at least `d` admits a weak $d$-orientation. -/
theorem exists_isWeakDOrientation [Finite V] {G : SimpleGraph V} {d : ℕ} (H : G.Subgraph)
    (hdeg : ∀ v ∈ H.verts, d ≤ (H.neighborSet v).ncard) :
    ∃ incoming : V → Finset V, G.IsWeakDOrientation d H incoming := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hin : ∀ v : V, ∃ s : Finset V,
      (v ∈ H.verts → (s : Set V) ⊆ H.neighborSet v ∧ s.card = d) ∧
        (v ∉ H.verts → s = ∅) := by
    intro v
    by_cases hv : v ∈ H.verts
    · let nbr : Finset V := Finset.univ.filter (· ∈ H.neighborSet v)
      have hnbr_coe : (nbr : Set V) = H.neighborSet v := by
        ext w; simp [nbr]
      have hle : d ≤ nbr.card := by
        rw [← Set.ncard_coe_finset, hnbr_coe]
        exact hdeg v hv
      obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hle
      exact ⟨s, fun _ ↦ ⟨fun w hw ↦ (Finset.mem_filter.mp (hs_sub hw)).2, hs_card⟩,
        fun h ↦ (h hv).elim⟩
    · exact ⟨∅, fun h ↦ (hv h).elim, fun _ ↦ rfl⟩
  choose in₀ hin₀ using hin
  obtain ⟨incoming, hΓ, _, _⟩ := exists_isWeakDOrientation_avoiding_set H ∅ in₀
    (fun v hv ↦ (hin₀ v).1 hv) (fun v hv ↦ (hin₀ v).2 hv)
    (fun _ hr ↦ (Set.notMem_empty _ hr).elim)
  exact ⟨incoming, hΓ⟩

end CycleElimination

section Witnesses

/-- Concrete acyclic $2$-orientation assignment on $K_4$ (`Fin 4`), with sink `{0, 3}`,
streams `1 → 0`, `2 → 0`, and sources `{1, 2}`, `{1, 3}`, `{2, 3}`. -/
def topFinFourTwoIncoming : Fin 4 → Finset (Fin 4)
  | 0 => {1, 2}
  | 1 => {2, 3}
  | 2 => {1, 3}
  | 3 => {1, 2}

/-- Positive witness: $K_4$ admits an acyclic $2$-orientation on its $3$-core `⊤`. -/
theorem isDOrientation_topFinFourTwo :
    (⊤ : SimpleGraph (Fin 4)).IsDOrientation 2 ⊤ topFinFourTwoIncoming := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · symm
    refine le_antisymm le_top (le_coreSubgraph_of_forall_ncard fun v _ ↦ ?_)
    have hset : ((⊤ : (⊤ : SimpleGraph (Fin 4)).Subgraph).neighborSet v) =
        ((({v} : Finset (Fin 4))ᶜ : Finset (Fin 4)) : Set (Fin 4)) := by
      ext w; simp [ne_comm]
    rw [hset, Set.ncard_coe_finset, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  · intro v _
    fin_cases v
    · simp [topFinFourTwoIncoming, Set.subset_def]
    · simp [topFinFourTwoIncoming, Set.subset_def]
    · simp [topFinFourTwoIncoming, Set.subset_def]
    · simp [topFinFourTwoIncoming, Set.subset_def]
  · intro v hv; exact (hv trivial).elim
  · have hstr : ∀ u v : Fin 4, streamRel (⊤ : (⊤ : SimpleGraph (Fin 4)).Subgraph)
        topFinFourTwoIncoming u v → v = 0 := by
      intro u v huv
      fin_cases u <;> fin_cases v <;> simp_all [streamRel, topFinFourTwoIncoming]
    have hno0 : ∀ w : Fin 4, ¬ streamRel (⊤ : (⊤ : SimpleGraph (Fin 4)).Subgraph)
        topFinFourTwoIncoming 0 w := by
      intro w hw
      fin_cases w <;> simp_all [streamRel, topFinFourTwoIncoming]
    intro x hx
    have hx0 : x = 0 := by
      cases hx with
      | single hxx => exact hstr x x hxx
      | tail _ hyx => exact hstr _ x hyx
    subst hx0
    rcases transGen_cases_head hx with h00 | ⟨w, h0w, _⟩
    · exact hno0 0 h00
    · exact hno0 w h0w

/-- Negative witness: the $3$-core of $K_3$ is empty (every edge is a desert for $d = 2$). -/
theorem coreSubgraph_topFinThreeThree :
    (⊤ : SimpleGraph (Fin 3)).coreSubgraph 3 = ⊥ := by
  refine coreSubgraph_eq_bot_of_forall_lt fun v ↦ ?_
  have hset : (⊤ : SimpleGraph (Fin 3)).neighborSet v =
      ((({v} : Finset (Fin 3))ᶜ : Finset (Fin 3)) : Set (Fin 3)) := by
    ext w; simp
  rw [hset, Set.ncard_coe_finset, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  decide

/-- Negative witness: $K_3$ admits no weak $3$-orientation on `⊤`. -/
theorem not_exists_isWeakDOrientation_topFinThree_three :
    ¬ ∃ incoming : Fin 3 → Finset (Fin 3),
      (⊤ : SimpleGraph (Fin 3)).IsWeakDOrientation 3 ⊤ incoming := by
  rintro ⟨incoming, hΓ⟩
  have hge := hΓ.ncard_neighborSet_ge (v := 0) trivial
  have hset : ((⊤ : (⊤ : SimpleGraph (Fin 3)).Subgraph).neighborSet 0) =
      ((({0} : Finset (Fin 3))ᶜ : Finset (Fin 3)) : Set (Fin 3)) := by
    ext w; simp
  rw [hset, Set.ncard_coe_finset, Finset.card_compl, Finset.card_singleton, Fintype.card_fin] at hge
  omega

end Witnesses

end SimpleGraph
