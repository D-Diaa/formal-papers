module

public import PaperLib.Combinatorics.MatrixTree.CayleyBound
public import PaperLib.Combinatorics.SimpleGraph.PolymerModel.Basic
public import PaperLib.Combinatorics.SimpleGraph.PolymerModel.Penrose
public import Mathlib.Order.Partition.Finpartition

/-!
# Finite Mayer Identities, Spanning-Tree Bridges, and Incompatibility Graphs

This module bridges the graph Ursell sum `PaperLib.SimpleGraph.ursellSum` (from
`PaperLib.Combinatorics.SimpleGraph.PolymerModel.Basic`) with the edge-subset formulation and
the spanning-tree count `SimpleGraph.spanningTreeCount` (from
`PaperLib.Combinatorics.MatrixTree.CayleyBound`), establishes the finite Mayer partition
identity and the vertex-deletion Mayer recursion for `PaperLib.SimpleGraph.ursellSum` via
`Finpartition`, introduces the incompatibility graph `SimpleGraph.incompatGraph` of a
vertex-multiplicity system together with its induced-subgraph multiplicity transport, and records
concrete witnesses. All proofs use only standard Lean axioms.

## Main declarations

- **Ursell sum bridges**: `SimpleGraph.ursellSum_eq_sum_edgeFinset`,
  `SimpleGraph.card_spanningTreeFinset_eq_spanningTreeCount`,
  `SimpleGraph.natAbs_ursellSum_le_spanningTreeCount`,
  `SimpleGraph.natAbs_ursellSum_le_card_pow`.
- **Finite Mayer identities**: `SimpleGraph.sum_finpartition_prod_ursellSum`,
  `SimpleGraph.ursellSum_delete_vertex`.
- **Incompatibility graphs**: `SimpleGraph.incompatGraph`, `SimpleGraph.incompatGraph_def`,
  `SimpleGraph.incompatGraph_adj`, `SimpleGraph.incompatGraph_eq_bot_iff`,
  `SimpleGraph.incompatGraphInduceIso`, `SimpleGraph.incompatGraphInduceIso_apply_fst`,
  `SimpleGraph.incompatGraphInduceIso_symm_apply_fst`.
- **Concrete witnesses**: `SimpleGraph.sum_finpartition_prod_ursellSum_top_fin_two`,
  `SimpleGraph.sum_finpartition_prod_ursellSum_bot_fin_two`,
  `SimpleGraph.incompatGraph_bot_fin_two_unit`,
  `SimpleGraph.incompatGraph_top_fin_two_unit_ne_bot`.
-/

public section

open scoped BigOperators

namespace SimpleGraph

/-! ### 1. Edge-Subset and Spanning-Tree Bridges for the Ursell Sum -/

section Bridges

/-- Expansion of `PaperLib.SimpleGraph.ursellSum` as an alternating sum over connected spanning
edge subsets of `H.edgeFinsetClassical`. -/
theorem ursellSum_eq_sum_edgeFinset {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidablePred fun A : Finset (Sym2 W) ↦
      (SimpleGraph.fromEdgeSet (A : Set (Sym2 W))).Connected] :
    PaperLib.SimpleGraph.ursellSum H =
      ∑ A ∈ H.edgeFinsetClassical.powerset.filter
          (fun A : Finset (Sym2 W) ↦ (SimpleGraph.fromEdgeSet (A : Set (Sym2 W))).Connected),
        (-1 : ℤ) ^ A.card := by
  classical
  rw [PaperLib.SimpleGraph.ursellSum_def]
  refine Finset.sum_bij (fun F _ ↦ F.edgeFinsetClassical) ?_ ?_ ?_ ?_
  · intro F hF
    rw [PaperLib.SimpleGraph.mem_connectedSpanningSubgraphs] at hF
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun e he ↦ (H.mem_edgeFinsetClassical e).mpr
      (edgeSet_mono hF.1 ((F.mem_edgeFinsetClassical e).mp he)), ?_⟩
    simpa [coe_edgeFinsetClassical] using hF.2
  · intro F₁ _ F₂ _ h
    have hset : F₁.edgeSet = F₂.edgeSet := by
      simpa [coe_edgeFinsetClassical] using
        congrArg (fun S : Finset (Sym2 W) ↦ (S : Set (Sym2 W))) h
    exact edgeSet_inj.mp hset
  · intro A hA
    rw [Finset.mem_filter, Finset.mem_powerset] at hA
    refine ⟨SimpleGraph.fromEdgeSet (A : Set (Sym2 W)), ?_, ?_⟩
    · rw [PaperLib.SimpleGraph.mem_connectedSpanningSubgraphs]
      refine ⟨?_, hA.2⟩
      rw [fromEdgeSet_le]
      exact fun e he ↦ (H.mem_edgeFinsetClassical e).mp (hA.1 he.1)
    · ext e
      rw [mem_edgeFinsetClassical, edgeSet_fromEdgeSet]
      refine ⟨fun h ↦ h.1, fun he ↦ ⟨he, ?_⟩⟩
      exact H.not_isDiag_of_mem_edgeSet ((H.mem_edgeFinsetClassical e).mp (hA.1 he))
  · intro F _
    rw [← coe_edgeFinsetClassical, Set.ncard_coe_finset]

/-- The cardinality of `PaperLib.SimpleGraph.spanningTreeFinset H` agrees with
`H.spanningTreeCount`. -/
theorem card_spanningTreeFinset_eq_spanningTreeCount {V : Type*} [Fintype V]
    (H : SimpleGraph V) :
    (PaperLib.SimpleGraph.spanningTreeFinset H).card = H.spanningTreeCount := by
  classical
  rw [spanningTreeCount_eq_fintype_card, ← Fintype.card_coe]
  let e : {T : SimpleGraph V // T ∈ PaperLib.SimpleGraph.spanningTreeFinset H} ≃
      H.SpanningTree :=
    (Equiv.subtypeEquivRight fun T ↦ PaperLib.SimpleGraph.mem_spanningTreeFinset).trans
      H.spanningTreeEquivSubtype.symm
  exact Fintype.card_congr e

/-- The magnitude of `PaperLib.SimpleGraph.ursellSum H` is bounded above by the spanning-tree
count `H.spanningTreeCount`. -/
theorem natAbs_ursellSum_le_spanningTreeCount {V : Type*} [Fintype V] (H : SimpleGraph V) :
    (PaperLib.SimpleGraph.ursellSum H).natAbs ≤ H.spanningTreeCount :=
  H.card_spanningTreeFinset_eq_spanningTreeCount ▸
    PaperLib.SimpleGraph.natAbs_ursellSum_le_card_spanningTreeFinset H

/-- Cayley-type upper bound on `PaperLib.SimpleGraph.ursellSum H`: for every finite simple graph
`H` on at least two vertices, `(PaperLib.SimpleGraph.ursellSum H).natAbs ≤ |V| ^ (|V| - 2)`. -/
theorem natAbs_ursellSum_le_card_pow {V : Type*} [Fintype V] (H : SimpleGraph V)
    (hV : 2 ≤ Fintype.card V) :
    (PaperLib.SimpleGraph.ursellSum H).natAbs ≤ (Fintype.card V) ^ (Fintype.card V - 2) :=
  (H.natAbs_ursellSum_le_spanningTreeCount).trans (H.spanningTreeCount_le_card_pow hV)

end Bridges

/-! ### 2. Finite Mayer Partition and Vertex-Deletion Identities -/

section Mayer

variable {W : Type*}

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (S : Finset α) :
    ∑ A ∈ S.powerset, (-1 : ℤ) ^ A.card = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha _ =>
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro A hA hAimg
      obtain ⟨B, -, rfl⟩ := Finset.mem_image.mp hAimg
      exact ha (Finset.mem_powerset.mp hA (Finset.mem_insert_self a B))
    rw [Finset.powerset_insert, Finset.sum_union hdisj]
    have hinj : ∀ B₁ ∈ s.powerset, ∀ B₂ ∈ s.powerset, insert a B₁ = insert a B₂ → B₁ = B₂ := by
      intro B₁ hB₁ B₂ hB₂ heq
      ext x
      have hx := Finset.ext_iff.mp heq x
      by_cases hxa : x = a
      · rcases hxa with rfl
        have h1 : x ∉ B₁ := fun h ↦ ha (Finset.mem_powerset.mp hB₁ h)
        have h2 : x ∉ B₂ := fun h ↦ ha (Finset.mem_powerset.mp hB₂ h)
        simp [h1, h2]
      · simpa [Finset.mem_insert, hxa] using hx
    rw [Finset.sum_image hinj]
    have hneg : ∑ B ∈ s.powerset, (-1 : ℤ) ^ (insert a B).card =
        -∑ B ∈ s.powerset, (-1 : ℤ) ^ B.card := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      rw [Finset.card_insert_of_notMem fun h ↦ ha (Finset.mem_powerset.mp hB h), pow_succ]
      ring
    rw [hneg, add_neg_cancel, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.insert_ne_empty a s)]

private lemma sum_powerset_nonempty_neg_one_pow {α : Type*} (S : Finset α) :
    ∑ A ∈ S.powerset.filter Finset.Nonempty, (-1 : ℤ) ^ A.card =
      if S.Nonempty then (-1 : ℤ) else 0 := by
  classical
  have hsplit : S.powerset = insert ∅ (S.powerset.filter Finset.Nonempty) := by
    ext A
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_powerset,
      Finset.nonempty_iff_ne_empty]
    constructor
    · intro hA
      by_cases h0 : A = ∅
      · exact Or.inl h0
      · exact Or.inr ⟨hA, h0⟩
    · rintro (rfl | ⟨hA, _⟩)
      · exact Finset.empty_subset S
      · exact hA
  have hnotmem : (∅ : Finset α) ∉ S.powerset.filter Finset.Nonempty := by
    simp
  have htot := sum_powerset_neg_one_pow S
  rw [hsplit, Finset.sum_insert hnotmem] at htot
  simp only [Finset.card_empty, pow_zero] at htot
  by_cases hne : S.Nonempty
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne.ne_empty] at htot
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h]
    omega
  · have h0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h] at htot
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    omega

private noncomputable def edgesOn [Fintype W] (H : SimpleGraph W) (s : Finset W) :
    Finset (Sym2 W) := by
  classical
  exact H.edgeFinsetClassical.filter fun e ↦ ∀ v ∈ e, v ∈ s

private lemma mem_edgesOn [Fintype W] (H : SimpleGraph W) (s : Finset W) (u v : W) :
    s(u, v) ∈ edgesOn H s ↔ s(u, v) ∈ H.edgeFinsetClassical ∧ u ∈ s ∧ v ∈ s := by
  classical
  simp only [edgesOn, Finset.mem_filter]
  constructor
  · rintro ⟨he, hv⟩
    exact ⟨he, hv u (Sym2.mem_mk_left u v), hv v (Sym2.mem_mk_right u v)⟩
  · rintro ⟨he, hu, hv⟩
    refine ⟨he, fun w hw ↦ ?_⟩
    rw [Sym2.mem_iff] at hw
    rcases hw with rfl | rfl <;> assumption

private lemma edgesOn_mono [Fintype W] (H : SimpleGraph W) {s t : Finset W} (h : s ⊆ t) :
    edgesOn H s ⊆ edgesOn H t := by
  intro e he
  rcases e with ⟨u, v⟩
  rw [mem_edgesOn] at he ⊢
  exact ⟨he.1, h he.2.1, h he.2.2⟩

private lemma edgesOn_disjoint [Fintype W] (H : SimpleGraph W) {s t : Finset W}
    (h : Disjoint s t) : Disjoint (edgesOn H s) (edgesOn H t) := by
  rw [Finset.disjoint_left]
  intro e hs ht
  rcases e with ⟨u, v⟩
  rw [mem_edgesOn] at hs ht
  exact (Finset.disjoint_left.mp h) hs.2.1 ht.2.1

private lemma edgesOn_univ [Fintype W] (H : SimpleGraph W) :
    edgesOn H Finset.univ = H.edgeFinsetClassical := by
  ext e
  rcases e with ⟨u, v⟩
  simp [mem_edgesOn]

private lemma ursellSum_induce_eq [Fintype W] (H : SimpleGraph W) (B : Finset W)
    [DecidablePred fun A : Finset (Sym2 W) ↦
      ((SimpleGraph.fromEdgeSet (A : Set (Sym2 W))).induce (B : Set W)).Connected] :
    PaperLib.SimpleGraph.ursellSum (H.induce (B : Set W)) =
      ∑ A ∈ (edgesOn H B).powerset.filter (fun A : Finset (Sym2 W) ↦
          ((SimpleGraph.fromEdgeSet (A : Set (Sym2 W))).induce (B : Set W)).Connected),
        (-1 : ℤ) ^ A.card := by
  classical
  rw [ursellSum_eq_sum_edgeFinset]
  have hiso : ∀ A : Finset (Sym2 ↥(B : Set W)),
      SimpleGraph.fromEdgeSet (A : Set (Sym2 ↥(B : Set W))) ≃g
        (SimpleGraph.fromEdgeSet ((A.image (Sym2.map Subtype.val) : Finset (Sym2 W)) :
          Set (Sym2 W))).induce (B : Set W) := fun A ↦
    { toEquiv := Equiv.refl _
      map_rel_iff' := by
        intro u v
        simp only [Equiv.refl_apply, induce_adj, fromEdgeSet_adj, Finset.coe_image,
          Set.mem_image, Finset.mem_coe, ne_eq]
        constructor
        · rintro ⟨⟨y, hy, hy_eq⟩, huv⟩
          rw [← Sym2.map_mk Subtype.val u v] at hy_eq
          have hinj := Sym2.map.injective (Subtype.val_injective (p := (· ∈ (B : Set W))))
          exact ⟨hinj hy_eq ▸ hy, fun h ↦ huv (congrArg Subtype.val h)⟩
        · rintro ⟨huv, hne⟩
          exact ⟨⟨s(u, v), huv, rfl⟩, fun h ↦ hne (Subtype.ext h)⟩ }
  have hinj : Function.Injective (Sym2.map (Subtype.val : ↥(B : Set W) → W)) :=
    Sym2.map.injective Subtype.val_injective
  refine Finset.sum_bij (fun A _ ↦ A.image (Sym2.map Subtype.val)) ?_ ?_ ?_ ?_
  · intro A hA
    rw [Finset.mem_filter, Finset.mem_powerset] at hA ⊢
    refine ⟨?_, (hiso A).connected_iff.mp hA.2⟩
    intro e he
    rw [Finset.mem_image] at he
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := he
    have he' := hA.1 huv
    rw [mem_edgeFinsetClassical, mem_edgeSet, induce_adj] at he'
    exact (mem_edgesOn H B u.1 v.1).mpr ⟨(H.mem_edgeFinsetClassical _).mpr he', u.2, v.2⟩
  · intro A₁ _ A₂ _ heq
    ext e
    simpa [Finset.mem_image, hinj.eq_iff] using Finset.ext_iff.mp heq (Sym2.map Subtype.val e)
  · intro A' hA'
    rw [Finset.mem_filter, Finset.mem_powerset] at hA'
    let A := (H.induce (B : Set W)).edgeFinsetClassical.filter fun e ↦
      Sym2.map Subtype.val e ∈ A'
    have himg : A.image (Sym2.map Subtype.val) = A' := by
      ext e
      simp only [Finset.mem_image, Finset.mem_filter, A]
      constructor
      · rintro ⟨y, ⟨_, hy⟩, rfl⟩; exact hy
      · intro he
        rcases e with ⟨u, v⟩
        have hmem := (mem_edgesOn H B u v).mp (hA'.1 he)
        refine ⟨s(⟨u, hmem.2.1⟩, ⟨v, hmem.2.2⟩), ⟨?_, he⟩, rfl⟩
        rw [mem_edgeFinsetClassical, mem_edgeSet, induce_adj]
        exact (H.mem_edgeFinsetClassical _).mp hmem.1
    refine ⟨A, ?_, himg⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    exact (hiso A).connected_iff.mpr (himg.symm ▸ hA'.2)
  · intro A _
    rw [Finset.card_image_of_injective _ hinj]

private noncomputable def reachPart [DecidableEq W] (s : Finset W) (A : Finset (Sym2 W)) :
    Finpartition s := by
  classical
  exact Finpartition.ofSetSetoid
    (SimpleGraph.fromEdgeSet (A : Set (Sym2 W))).reachableSetoid s

private lemma mem_reachPart_part_iff [DecidableEq W] (s : Finset W) (A : Finset (Sym2 W))
    (a b : W) :
    b ∈ (reachPart s A).part a ↔
      a ∈ s ∧ b ∈ s ∧ (SimpleGraph.fromEdgeSet (A : Set (Sym2 W))).Reachable a b := by
  classical
  exact Finpartition.mem_part_ofSetSetoid_iff_rel s

private lemma induce_connected_of_mem_reachPart [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    {s : Finset W} {A : Finset (Sym2 W)} (hA : A ⊆ edgesOn H s)
    {B : Finset W} (hB : B ∈ (reachPart s A).parts) :
    ((SimpleGraph.fromEdgeSet ((A ∩ edgesOn H B : Finset (Sym2 W)) : Set (Sym2 W))).induce
      (B : Set W)).Connected := by
  obtain ⟨b₀, hb₀⟩ := (reachPart s A).nonempty_of_mem_parts hB
  have : Nonempty ↥(B : Set W) := ⟨⟨b₀, hb₀⟩⟩
  refine Connected.mk fun u v ↦ ?_
  have huB : u.1 ∈ B := u.2
  have hvB : v.1 ∈ B := v.2
  have hpart : (reachPart s A).part u.1 = B := (reachPart s A).part_eq_of_mem hB huB
  have hvpart : v.1 ∈ (reachPart s A).part u.1 := hpart.symm ▸ hvB
  obtain ⟨hreach⟩ := ((mem_reachPart_part_iff s A u.1 v.1).mp hvpart).2.2
  suffices hwalk : ∀ {x y : W}, (SimpleGraph.fromEdgeSet (A : Set (Sym2 W))).Walk x y →
      ∀ (hx : x ∈ B),
      ∃ hy : y ∈ B,
        Nonempty (((SimpleGraph.fromEdgeSet ((A ∩ edgesOn H B : Finset (Sym2 W)) :
          Set (Sym2 W))).induce (B : Set W)).Walk ⟨x, hx⟩ ⟨y, hy⟩) by
    obtain ⟨_, hq⟩ := hwalk hreach huB
    exact hq
  intro x y q hx
  induction q with
  | nil => exact ⟨hx, ⟨Walk.nil⟩⟩
  | @cons a b c hab _ ih =>
    have haB : a ∈ (reachPart s A).part u.1 := hpart.symm ▸ hx
    have hareach := (mem_reachPart_part_iff s A u.1 a).mp haB
    have he_mem := (mem_edgesOn H s a b).mp (hA hab.1)
    have hb_part : b ∈ (reachPart s A).part u.1 :=
      (mem_reachPart_part_iff s A u.1 b).mpr
        ⟨hareach.1, he_mem.2.2, hareach.2.2.trans hab.reachable⟩
    have hbB : b ∈ B := hpart ▸ hb_part
    obtain ⟨hcB, ⟨wq⟩⟩ := ih hbB
    have he_in : s(a, b) ∈ A ∩ edgesOn H B :=
      Finset.mem_inter.mpr ⟨hab.1, (mem_edgesOn H B a b).mpr ⟨he_mem.1, hx, hbB⟩⟩
    have hadj : ((SimpleGraph.fromEdgeSet ((A ∩ edgesOn H B : Finset (Sym2 W)) :
        Set (Sym2 W))).induce (B : Set W)).Adj ⟨a, hx⟩ ⟨b, hbB⟩ :=
      ⟨he_in, hab.ne⟩
    exact ⟨hcB, ⟨Walk.cons hadj wq⟩⟩

private lemma reachPart_biUnion_eq [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    {s : Finset W} {A : Finset (Sym2 W)} (hA : A ⊆ edgesOn H s) :
    (reachPart s A).parts.biUnion (fun B ↦ A ∩ edgesOn H B) = A := by
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_inter]
  constructor
  · rintro ⟨B, _, heA, _⟩; exact heA
  · intro heA
    rcases e with ⟨u, v⟩
    have hm := (mem_edgesOn H s u v).mp (hA heA)
    have huv : u ≠ v := H.ne_of_adj ((H.mem_edgeFinsetClassical _).mp hm.1)
    have hadj : (SimpleGraph.fromEdgeSet (A : Set (Sym2 W))).Adj u v := ⟨heA, huv⟩
    refine ⟨(reachPart s A).part u, (reachPart s A).part_mem.mpr hm.2.1, heA, ?_⟩
    rw [mem_edgesOn]
    refine ⟨hm.1, (reachPart s A).mem_part_self.mpr hm.2.1, ?_⟩
    exact (mem_reachPart_part_iff s A u v).mpr ⟨hm.2.1, hm.2.2, hadj.reachable⟩

private lemma reachPart_eq_of_connected [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    {s : Finset W} (P : Finpartition s)
    (p : (B : Finset W) → B ∈ P.parts → Finset (Sym2 W))
    (hp_sub : ∀ (B : Finset W) (hB : B ∈ P.parts), p B hB ⊆ edgesOn H B)
    (hp_conn : ∀ (B : Finset W) (hB : B ∈ P.parts),
      ((SimpleGraph.fromEdgeSet ((p B hB : Finset (Sym2 W)) : Set (Sym2 W))).induce
        (B : Set W)).Connected) :
    let A := P.parts.attach.biUnion fun B ↦ p B.1 B.2
    A ⊆ edgesOn H s ∧ reachPart s A = P ∧
      ∀ (B : Finset W) (hB : B ∈ P.parts), A ∩ edgesOn H B = p B hB := by
  intro A
  have hA_sub : A ⊆ edgesOn H s := by
    intro e he
    rw [Finset.mem_biUnion] at he
    obtain ⟨⟨B, hB⟩, _, heB⟩ := he
    exact edgesOn_mono H (P.le hB) (hp_sub B hB heB)
  have hinter : ∀ (B : Finset W) (hB : B ∈ P.parts), A ∩ edgesOn H B = p B hB := by
    intro B hB
    ext e
    simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, A]
    constructor
    · rintro ⟨⟨B', hB', heB'⟩, heB⟩
      by_cases hBB' : B' = B
      · subst hBB'
        exact heB'
      · exact absurd heB (Finset.disjoint_left.mp
          (edgesOn_disjoint H (P.disjoint hB' hB hBB')) (hp_sub B' hB' heB'))
    · intro he
      exact ⟨⟨B, hB, he⟩, hp_sub B hB he⟩
  have hpart_eq : ∀ a ∈ s, (reachPart s A).part a = P.part a := by
    intro a ha
    let B := P.part a
    have hB : B ∈ P.parts := P.part_mem.mpr ha
    have haB : a ∈ B := P.mem_part_self.mpr ha
    have hstay : ∀ {x y : W},
        (SimpleGraph.fromEdgeSet (A : Set (Sym2 W))).Walk x y → x ∈ B → y ∈ B := by
      intro x y q hx
      induction q with
      | nil => exact hx
      | @cons u v w huv _ ih =>
        have hmemA : s(u, v) ∈ A := huv.1
        rw [Finset.mem_biUnion] at hmemA
        obtain ⟨⟨B', hB'⟩, _, heB'⟩ := hmemA
        have hm := (mem_edgesOn H B' u v).mp (hp_sub B' hB' heB')
        have hBB' : B = B' := by
          by_contra hne
          exact Finset.disjoint_left.mp (P.disjoint hB hB' hne) hx hm.2.1
        exact ih (hBB' ▸ hm.2.2)
    ext b
    rw [mem_reachPart_part_iff]
    constructor
    · rintro ⟨_, _, ⟨q⟩⟩
      exact hstay q haB
    · intro hbB
      let hhom : ((SimpleGraph.fromEdgeSet ((p B hB : Finset (Sym2 W)) : Set (Sym2 W))).induce
          (B : Set W)) →g SimpleGraph.fromEdgeSet (A : Set (Sym2 W)) :=
        { toFun := Subtype.val
          map_rel' := by
            intro x y hxy
            exact ⟨Finset.mem_biUnion.mpr ⟨⟨B, hB⟩, Finset.mem_attach _ _, hxy.1⟩, hxy.2⟩ }
      exact ⟨ha, P.le hB hbB, (hp_conn B hB ⟨a, haB⟩ ⟨b, hbB⟩).map hhom⟩
  have hP_eq : reachPart s A = P := by
    apply Finpartition.ext
    ext B
    constructor
    · intro hB
      obtain ⟨a, haB⟩ := (reachPart s A).nonempty_of_mem_parts hB
      have ha : a ∈ s := (reachPart s A).le hB haB
      have hpa : (reachPart s A).part a = B := (reachPart s A).part_eq_of_mem hB haB
      rw [← hpa, hpart_eq a ha]
      exact P.part_mem.mpr ha
    · intro hB
      obtain ⟨a, haB⟩ := P.nonempty_of_mem_parts hB
      have ha : a ∈ s := P.le hB haB
      have hpa : P.part a = B := P.part_eq_of_mem hB haB
      rw [← hpa, ← hpart_eq a ha]
      exact (reachPart s A).part_mem.mpr ha
  exact ⟨hA_sub, hP_eq, hinter⟩

private lemma prod_ursellSum_eq_sum_reachPart [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    {s : Finset W} (P : Finpartition s) :
    ∏ B ∈ P.parts, PaperLib.SimpleGraph.ursellSum (H.induce (B : Set W)) =
      ∑ A ∈ (edgesOn H s).powerset.filter (fun A ↦ reachPart s A = P), (-1 : ℤ) ^ A.card := by
  classical
  let 𝒞 : Finset W → Finset (Finset (Sym2 W)) := fun B ↦
    (edgesOn H B).powerset.filter fun E : Finset (Sym2 W) ↦
      ((SimpleGraph.fromEdgeSet (E : Set (Sym2 W))).induce (B : Set W)).Connected
  have hprod : ∏ B ∈ P.parts, PaperLib.SimpleGraph.ursellSum (H.induce (B : Set W)) =
      ∑ p ∈ P.parts.pi 𝒞, ∏ B ∈ P.parts.attach, (-1 : ℤ) ^ (p B.1 B.2).card := by
    calc ∏ B ∈ P.parts, PaperLib.SimpleGraph.ursellSum (H.induce (B : Set W))
        = ∏ B ∈ P.parts, ∑ E ∈ 𝒞 B, (-1 : ℤ) ^ E.card :=
          Finset.prod_congr rfl fun B _ ↦ ursellSum_induce_eq H B
      _ = ∑ p ∈ P.parts.pi 𝒞, ∏ B ∈ P.parts.attach, (-1 : ℤ) ^ (p B.1 B.2).card :=
          Finset.prod_sum P.parts 𝒞 (fun _ E ↦ (-1 : ℤ) ^ E.card)
  rw [hprod]
  refine Finset.sum_bij
    (fun p _ ↦ P.parts.attach.biUnion fun B ↦ p B.1 B.2) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_pi] at hp
    have hsub : ∀ (B : Finset W) (hB : B ∈ P.parts), p B hB ⊆ edgesOn H B := fun B hB ↦
      Finset.mem_powerset.mp (Finset.mem_filter.mp (hp B hB)).1
    have hconn : ∀ (B : Finset W) (hB : B ∈ P.parts),
        ((SimpleGraph.fromEdgeSet ((p B hB : Finset (Sym2 W)) : Set (Sym2 W))).induce
          (B : Set W)).Connected := fun B hB ↦ (Finset.mem_filter.mp (hp B hB)).2
    have hrec := reachPart_eq_of_connected H P p hsub hconn
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hrec.1, hrec.2.1⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_pi] at hp₁ hp₂
    have hrec₁ := reachPart_eq_of_connected H P p₁
      (fun B hB ↦ Finset.mem_powerset.mp (Finset.mem_filter.mp (hp₁ B hB)).1)
      (fun B hB ↦ (Finset.mem_filter.mp (hp₁ B hB)).2)
    have hrec₂ := reachPart_eq_of_connected H P p₂
      (fun B hB ↦ Finset.mem_powerset.mp (Finset.mem_filter.mp (hp₂ B hB)).1)
      (fun B hB ↦ (Finset.mem_filter.mp (hp₂ B hB)).2)
    funext B hB
    rw [← hrec₁.2.2 B hB, ← hrec₂.2.2 B hB, heq]
  · intro A hA
    rw [Finset.mem_filter, Finset.mem_powerset] at hA
    rcases hA with ⟨hA_sub, hP_eq⟩
    refine ⟨fun B _ ↦ A ∩ edgesOn H B, ?_, ?_⟩
    · rw [Finset.mem_pi]
      intro B hB
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
      exact induce_connected_of_mem_reachPart H hA_sub (hP_eq.symm ▸ hB)
    · calc P.parts.attach.biUnion (fun B ↦ A ∩ edgesOn H B.1)
          = P.parts.biUnion (fun B ↦ A ∩ edgesOn H B) := by
            ext e
            simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
            exact ⟨fun ⟨B, hB, h⟩ ↦ ⟨B, hB, h⟩, fun ⟨B, hB, h⟩ ↦ ⟨B, hB, h⟩⟩
        _ = (reachPart s A).parts.biUnion (fun B ↦ A ∩ edgesOn H B) := by rw [hP_eq]
        _ = A := reachPart_biUnion_eq H hA_sub
  · intro p hp
    rw [Finset.mem_pi] at hp
    have hdisj : Set.PairwiseDisjoint (P.parts.attach : Set {B // B ∈ P.parts})
        (fun B ↦ p B.1 B.2) := by
      intro B₁ _ B₂ _ hne
      have hne' : B₁.1 ≠ B₂.1 := fun h ↦ hne (Subtype.ext h)
      have h1 : p B₁.1 B₁.2 ⊆ edgesOn H B₁.1 :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp (hp B₁.1 B₁.2)).1
      have h2 : p B₂.1 B₂.2 ⊆ edgesOn H B₂.1 :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp (hp B₂.1 B₂.2)).1
      exact (edgesOn_disjoint H (P.disjoint B₁.2 B₂.2 hne')).mono h1 h2
    rw [Finset.card_biUnion hdisj, Finset.prod_pow_eq_pow_sum]

private lemma sum_finpartition_mul_prod_ursellSum [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    (s : Finset W) (g : Finpartition s → ℤ) :
    ∑ P : Finpartition s,
        g P * ∏ B ∈ P.parts, PaperLib.SimpleGraph.ursellSum (H.induce (B : Set W)) =
      ∑ A ∈ (edgesOn H s).powerset, g (reachPart s A) * (-1 : ℤ) ^ A.card := by
  classical
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (edgesOn H s).powerset)
    (t := (Finset.univ : Finset (Finpartition s)))
    (g := reachPart s) (fun _ _ ↦ Finset.mem_univ _)
    (fun A ↦ g (reachPart s A) * (-1 : ℤ) ^ A.card)
  rw [← hfib]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [prod_ursellSum_eq_sum_reachPart H P, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [(Finset.mem_filter.mp hA).2]

/-- Finite Mayer partition identity: summing `∏ B ∈ P.parts, PaperLib.SimpleGraph.ursellSum (H[B])`
over all partitions `P` of the vertex set yields `1` when `H = ⊥` and `0` otherwise. -/
theorem sum_finpartition_prod_ursellSum {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [Decidable (H = ⊥)] :
    ∑ P : Finpartition (Finset.univ : Finset W),
        ∏ B ∈ P.parts, PaperLib.SimpleGraph.ursellSum (H.induce (B : Set W)) =
      if H = ⊥ then (1 : ℤ) else 0 := by
  classical
  have h := sum_finpartition_mul_prod_ursellSum H Finset.univ (fun _ ↦ 1)
  simp only [one_mul, edgesOn_univ] at h
  rw [h, sum_powerset_neg_one_pow]
  have hbot : H.edgeFinsetClassical = ∅ ↔ H = ⊥ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro hemp
      ext u v
      simp only [bot_adj, iff_false]
      intro huv
      exact hemp s(u, v) ((H.mem_edgeFinsetClassical _).mpr huv)
    · rintro rfl e he
      rcases e with ⟨u, v⟩
      rw [mem_edgeFinsetClassical, mem_edgeSet] at he
      exact he
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hbot.mp h1) h2
  · exact absurd (hbot.mpr h2) h1
  · rfl

private noncomputable def incEdges [Fintype W] (H : SimpleGraph W) (x₀ : W) : Finset (Sym2 W) := by
  classical
  exact H.edgeFinsetClassical.filter fun e ↦ x₀ ∈ e

private lemma mem_incEdges [Fintype W] (H : SimpleGraph W) (x₀ : W) (e : Sym2 W) :
    e ∈ incEdges H x₀ ↔ e ∈ H.edgeFinsetClassical ∧ x₀ ∈ e := by
  classical
  simp [incEdges]

private noncomputable def incOn [Fintype W] (H : SimpleGraph W) (x₀ : W) (B : Finset W) :
    Finset (Sym2 W) := by
  classical
  exact (incEdges H x₀).filter fun e ↦ ∃ w ∈ B, e = s(x₀, w)

private lemma mem_incOn [Fintype W] (H : SimpleGraph W) (x₀ : W) (B : Finset W) (e : Sym2 W) :
    e ∈ incOn H x₀ B ↔ e ∈ H.edgeFinsetClassical ∧ ∃ w ∈ B, e = s(x₀, w) := by
  classical
  simp only [incOn, Finset.mem_filter, mem_incEdges]
  constructor
  · rintro ⟨⟨he, _⟩, hw⟩
    exact ⟨he, hw⟩
  · rintro ⟨he, w, hw, rfl⟩
    exact ⟨⟨he, Sym2.mem_mk_left x₀ w⟩, ⟨w, hw, rfl⟩⟩

private lemma disjoint_edgesOn_incEdges [Fintype W] [DecidableEq W] (H : SimpleGraph W) (x₀ : W) :
    Disjoint (edgesOn H (Finset.univ.erase x₀)) (incEdges H x₀) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  rcases e with ⟨u, v⟩
  have h1 := (mem_edgesOn H (Finset.univ.erase x₀) u v).mp he1
  have h2 := ((mem_incEdges H x₀ s(u, v)).mp he2).2
  rw [Sym2.mem_iff] at h2
  rcases h2 with rfl | rfl
  · exact (Finset.mem_erase.mp h1.2.1).1 rfl
  · exact (Finset.mem_erase.mp h1.2.2).1 rfl

private lemma union_edgesOn_incEdges [Fintype W] [DecidableEq W] (H : SimpleGraph W) (x₀ : W) :
    edgesOn H (Finset.univ.erase x₀) ∪ incEdges H x₀ = H.edgeFinsetClassical := by
  ext e
  rcases e with ⟨u, v⟩
  simp only [Finset.mem_union, mem_edgesOn, mem_incEdges, Finset.mem_erase, Finset.mem_univ,
    and_true, Sym2.mem_iff]
  constructor
  · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  · intro he
    by_cases hu : u = x₀
    · exact Or.inr ⟨he, Or.inl hu.symm⟩
    · by_cases hv : v = x₀
      · exact Or.inr ⟨he, Or.inr hv.symm⟩
      · exact Or.inl ⟨he, hu, hv⟩

private lemma incOn_disjoint [Fintype W] [DecidableEq W] (H : SimpleGraph W) (x₀ : W)
    {B₁ B₂ : Finset W} (hB₁ : B₁ ⊆ Finset.univ.erase x₀) (hdisj : Disjoint B₁ B₂) :
    Disjoint (incOn H x₀ B₁) (incOn H x₀ B₂) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  obtain ⟨_, w₁, hw₁, rfl⟩ := (mem_incOn H x₀ B₁ e).mp h1
  obtain ⟨_, w₂, hw₂, heq⟩ := (mem_incOn H x₀ B₂ s(x₀, w₁)).mp h2
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨_, rfl⟩ | ⟨_, hwx⟩
  · exact Finset.disjoint_left.mp hdisj hw₁ hw₂
  · exact (Finset.mem_erase.mp (hB₁ hw₁)).1 hwx

private lemma incOn_biUnion_eq [Fintype W] [DecidableEq W] (H : SimpleGraph W) (x₀ : W)
    (P : Finpartition (Finset.univ.erase x₀)) :
    P.parts.biUnion (incOn H x₀) = incEdges H x₀ := by
  ext e
  simp only [Finset.mem_biUnion, mem_incOn, mem_incEdges]
  constructor
  · rintro ⟨B, _, he, w, _, rfl⟩
    exact ⟨he, Sym2.mem_mk_left x₀ w⟩
  · rintro ⟨he, hx₀⟩
    rcases e with ⟨u, v⟩
    have huv : u ≠ v := H.ne_of_adj ((H.mem_edgeFinsetClassical _).mp he)
    rw [Sym2.mem_iff] at hx₀
    rcases hx₀ with rfl | rfl
    · have hv : v ∈ Finset.univ.erase x₀ := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
      exact ⟨P.part v, P.part_mem.mpr hv, he, v, P.mem_part_self.mpr hv, rfl⟩
    · have hu : u ∈ Finset.univ.erase x₀ := Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩
      exact ⟨P.part u, P.part_mem.mpr hu, he, u, P.mem_part_self.mpr hu, Sym2.eq_swap⟩

private lemma incOn_nonempty_iff [Fintype W] (H : SimpleGraph W) (x₀ : W) (B : Finset W) :
    (incOn H x₀ B).Nonempty ↔ ∃ w ∈ B, H.Adj x₀ w := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨heH, w, hw, rfl⟩ := (mem_incOn H x₀ B e).mp he
    exact ⟨w, hw, (H.mem_edgeFinsetClassical _).mp heH⟩
  · rintro ⟨w, hw, hadj⟩
    exact ⟨s(x₀, w), (mem_incOn H x₀ B s(x₀, w)).mpr
      ⟨(H.mem_edgeFinsetClassical _).mpr hadj, w, hw, rfl⟩⟩

private lemma connected_union_iff_reachPart_incOn [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    (x₀ : W) {A' A₀ : Finset (Sym2 W)}
    (hA' : A' ⊆ edgesOn H (Finset.univ.erase x₀)) (hA₀ : A₀ ⊆ incEdges H x₀) :
    (SimpleGraph.fromEdgeSet ((A' ∪ A₀ : Finset (Sym2 W)) : Set (Sym2 W))).Connected ↔
      ∀ B ∈ (reachPart (Finset.univ.erase x₀) A').parts, (A₀ ∩ incOn H x₀ B).Nonempty := by
  let s := Finset.univ.erase x₀
  constructor
  · intro hconn B hB
    obtain ⟨b, hbB⟩ := (reachPart s A').nonempty_of_mem_parts hB
    obtain ⟨q⟩ := hconn b x₀
    have hcross : ∀ {u v : W},
        (SimpleGraph.fromEdgeSet ((A' ∪ A₀ : Finset (Sym2 W)) : Set (Sym2 W))).Walk u v →
        u ∈ B → v ∉ B → (A₀ ∩ incOn H x₀ B).Nonempty := by
      intro u v w hu hv
      induction w with
      | nil => exact absurd hu hv
      | @cons a c d hac _ ih =>
        have hmem : s(a, c) ∈ A' ∪ A₀ := hac.1
        rcases Finset.mem_union.mp hmem with h1 | h2
        · have hm := (mem_edgesOn H s a c).mp (hA' h1)
          have hpart : (reachPart s A').part a = B := (reachPart s A').part_eq_of_mem hB hu
          have hadj' : (SimpleGraph.fromEdgeSet (A' : Set (Sym2 W))).Adj a c := ⟨h1, hac.ne⟩
          have hc_part : c ∈ (reachPart s A').part a :=
            (mem_reachPart_part_iff s A' a c).mpr ⟨hm.2.1, hm.2.2, hadj'.reachable⟩
          exact ih (hpart ▸ hc_part) hv
        · have hm := (mem_incEdges H x₀ s(a, c)).mp (hA₀ h2)
          have ha_ne : a ≠ x₀ := (Finset.mem_erase.mp ((reachPart s A').le hB hu)).1
          have hc_eq : c = x₀ := by
            rw [Sym2.mem_iff] at hm
            rcases hm.2 with rfl | hcx
            · exact absurd rfl ha_ne
            · exact hcx.symm
          rcases hc_eq with rfl
          refine ⟨s(a, c), Finset.mem_inter.mpr ⟨h2, (mem_incOn H c B s(a, c)).mpr ?_⟩⟩
          exact ⟨hm.1, a, hu, Sym2.eq_swap⟩
    have hx₀_not : x₀ ∉ B := fun h ↦ (Finset.mem_erase.mp ((reachPart s A').le hB h)).1 rfl
    exact hcross q hbB hx₀_not
  · intro hmeet
    rw [connected_iff_exists_forall_reachable]
    refine ⟨x₀, fun v ↦ ?_⟩
    by_cases hv : v = x₀
    · subst hv; exact Reachable.rfl
    · have hvs : v ∈ s := Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩
      let B := (reachPart s A').part v
      have hB : B ∈ (reachPart s A').parts := (reachPart s A').part_mem.mpr hvs
      obtain ⟨e, he⟩ := hmeet B hB
      have he₀ : e ∈ A₀ := (Finset.mem_inter.mp he).1
      obtain ⟨heH, w, hwB, rfl⟩ := (mem_incOn H x₀ B e).mp (Finset.mem_inter.mp he).2
      have hne_xw : x₀ ≠ w := H.ne_of_adj ((H.mem_edgeFinsetClassical _).mp heH)
      have hadj_xw : (SimpleGraph.fromEdgeSet ((A' ∪ A₀ : Finset (Sym2 W)) : Set (Sym2 W))).Adj
          x₀ w := ⟨Finset.mem_union_right A' he₀, hne_xw⟩
      have hreach_vw : (SimpleGraph.fromEdgeSet (A' : Set (Sym2 W))).Reachable v w :=
        ((mem_reachPart_part_iff s A' v w).mp hwB).2.2
      have hle : SimpleGraph.fromEdgeSet (A' : Set (Sym2 W)) ≤
          SimpleGraph.fromEdgeSet ((A' ∪ A₀ : Finset (Sym2 W)) : Set (Sym2 W)) := fun a b hab ↦
        ⟨Finset.mem_union_left A₀ hab.1, hab.2⟩
      exact hadj_xw.reachable.trans (hreach_vw.symm.mono hle)

private lemma sum_incEdges_nonempty [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (x₀ : W) (P : Finpartition (Finset.univ.erase x₀)) :
    (∑ A₀ ∈ (incEdges H x₀).powerset.filter
        (fun A₀ ↦ ∀ B ∈ P.parts, (A₀ ∩ incOn H x₀ B).Nonempty),
      (-1 : ℤ) ^ A₀.card) =
    if ∀ B ∈ P.parts, ∃ w ∈ B, H.Adj x₀ w then (-1 : ℤ) ^ P.parts.card else 0 := by
  classical
  let ℱ : Finset W → Finset (Finset (Sym2 W)) := fun B ↦
    (incOn H x₀ B).powerset.filter Finset.Nonempty
  have hprod :
      (∏ B ∈ P.parts, ∑ E ∈ ℱ B, (-1 : ℤ) ^ E.card) =
        ∑ A₀ ∈ (incEdges H x₀).powerset.filter
            (fun A₀ ↦ ∀ B ∈ P.parts, (A₀ ∩ incOn H x₀ B).Nonempty),
          (-1 : ℤ) ^ A₀.card := by
    rw [Finset.prod_sum]
    refine Finset.sum_bij
      (fun f _ ↦ P.parts.attach.biUnion fun B ↦ f B.1 B.2) ?_ ?_ ?_ ?_
    · intro f hf
      rw [Finset.mem_pi] at hf
      have hsub_inc : ∀ B ∈ P.parts, incOn H x₀ B ⊆ incEdges H x₀ := by
        intro B _ e he
        obtain ⟨heH, w, _, rfl⟩ := (mem_incOn H x₀ B e).mp he
        exact (mem_incEdges H x₀ s(x₀, w)).mpr ⟨heH, Sym2.mem_mk_left x₀ w⟩
      have hinter : ∀ (B : Finset W) (hB : B ∈ P.parts),
          (P.parts.attach.biUnion fun B' ↦ f B'.1 B'.2) ∩ incOn H x₀ B = f B hB := by
        intro B hB
        ext e
        simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_attach, true_and,
          Subtype.exists]
        constructor
        · rintro ⟨⟨B', hB', heB'⟩, heB⟩
          by_cases hBB' : B' = B
          · subst hBB'; exact heB'
          · have h1 : e ∈ incOn H x₀ B' :=
              Finset.mem_powerset.mp (Finset.mem_filter.mp (hf B' hB')).1 heB'
            exact absurd heB
              (Finset.disjoint_left.mp (incOn_disjoint H x₀ (P.le hB') (P.disjoint hB' hB hBB')) h1)
        · intro he
          exact ⟨⟨B, hB, he⟩, Finset.mem_powerset.mp (Finset.mem_filter.mp (hf B hB)).1 he⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, fun B hB ↦ ?_⟩
      · intro e he
        rw [Finset.mem_biUnion] at he
        obtain ⟨⟨B, hB⟩, _, heB⟩ := he
        exact hsub_inc B hB (Finset.mem_powerset.mp (Finset.mem_filter.mp (hf B hB)).1 heB)
      · rw [hinter B hB]
        exact (Finset.mem_filter.mp (hf B hB)).2
    · intro f₁ hf₁ f₂ hf₂ heq
      rw [Finset.mem_pi] at hf₁ hf₂
      have hinter : ∀ (f : (B : Finset W) → B ∈ P.parts → Finset (Sym2 W)),
          (∀ B (hB : B ∈ P.parts), f B hB ∈ ℱ B) →
          ∀ (B : Finset W) (hB : B ∈ P.parts),
            (P.parts.attach.biUnion fun B' ↦ f B'.1 B'.2) ∩ incOn H x₀ B = f B hB := by
        intro f hf B hB
        ext e
        simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_attach, true_and,
          Subtype.exists]
        constructor
        · rintro ⟨⟨B', hB', heB'⟩, heB⟩
          by_cases hBB' : B' = B
          · subst hBB'; exact heB'
          · have h1 : e ∈ incOn H x₀ B' :=
              Finset.mem_powerset.mp (Finset.mem_filter.mp (hf B' hB')).1 heB'
            exact absurd heB
              (Finset.disjoint_left.mp (incOn_disjoint H x₀ (P.le hB') (P.disjoint hB' hB hBB')) h1)
        · intro he
          exact ⟨⟨B, hB, he⟩, Finset.mem_powerset.mp (Finset.mem_filter.mp (hf B hB)).1 he⟩
      funext B hB
      rw [← hinter f₁ hf₁ B hB, ← hinter f₂ hf₂ B hB, heq]
    · intro A₀ hA₀
      rw [Finset.mem_filter, Finset.mem_powerset] at hA₀
      refine ⟨fun B _ ↦ A₀ ∩ incOn H x₀ B, ?_, ?_⟩
      · rw [Finset.mem_pi]
        intro B hB
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hA₀.2 B hB⟩
      · ext e
        simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
          Finset.mem_inter]
        constructor
        · rintro ⟨B, _, heA₀, _⟩; exact heA₀
        · intro heA₀
          have he_inc : e ∈ P.parts.biUnion (incOn H x₀) :=
            (incOn_biUnion_eq H x₀ P).symm ▸ hA₀.1 heA₀
          obtain ⟨B, hB, heB⟩ := Finset.mem_biUnion.mp he_inc
          exact ⟨B, hB, heA₀, heB⟩
    · intro f hf
      rw [Finset.mem_pi] at hf
      have hdisj : Set.PairwiseDisjoint (P.parts.attach : Set {B // B ∈ P.parts})
          (fun B ↦ f B.1 B.2) := by
        intro B₁ _ B₂ _ hne
        have hne' : B₁.1 ≠ B₂.1 := fun h ↦ hne (Subtype.ext h)
        have h1 : f B₁.1 B₁.2 ⊆ incOn H x₀ B₁.1 :=
          Finset.mem_powerset.mp (Finset.mem_filter.mp (hf B₁.1 B₁.2)).1
        have h2 : f B₂.1 B₂.2 ⊆ incOn H x₀ B₂.1 :=
          Finset.mem_powerset.mp (Finset.mem_filter.mp (hf B₂.1 B₂.2)).1
        exact (incOn_disjoint H x₀ (P.le B₁.2) (P.disjoint B₁.2 B₂.2 hne')).mono h1 h2
      rw [Finset.card_biUnion hdisj, Finset.prod_pow_eq_pow_sum]
  rw [← hprod]
  have hfac : ∀ B ∈ P.parts,
      ∑ E ∈ ℱ B, (-1 : ℤ) ^ E.card = if ∃ w ∈ B, H.Adj x₀ w then (-1 : ℤ) else 0 := by
    intro B _
    rw [sum_powerset_nonempty_neg_one_pow]
    simp only [incOn_nonempty_iff]
  rw [Finset.prod_congr rfl hfac]
  by_cases hall : ∀ B ∈ P.parts, ∃ w ∈ B, H.Adj x₀ w
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]
    calc ∏ B ∈ P.parts, (if ∃ w ∈ B, H.Adj x₀ w then (-1 : ℤ) else 0)
        = ∏ _B ∈ P.parts, (-1 : ℤ) :=
          Finset.prod_congr rfl fun B hB ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hall B hB) h
      _ = (-1 : ℤ) ^ P.parts.card := Finset.prod_const _
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall]
    push Not at hall
    obtain ⟨B, hB, hno⟩ := hall
    refine Finset.prod_eq_zero hB ?_
    exact ite_eq_right_iff.mpr fun h ↦ by
      obtain ⟨w, hw, hadj⟩ := h
      exact (hno w hw hadj).elim

/-- Vertex-deletion Mayer recursion for the Ursell sum: deleting a vertex `x₀` expands
`PaperLib.SimpleGraph.ursellSum H` as a signed sum over partitions `P` of `W \ {x₀}` whose parts
are each adjacent to `x₀` in `H`. -/
theorem ursellSum_delete_vertex {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (x₀ : W) :
    PaperLib.SimpleGraph.ursellSum H =
      ∑ P : Finpartition (Finset.univ.erase x₀) with ∀ B ∈ P.parts, ∃ w ∈ B, H.Adj x₀ w,
        (-1 : ℤ) ^ P.parts.card *
          ∏ B ∈ P.parts, PaperLib.SimpleGraph.ursellSum (H.induce (B : Set W)) := by
  classical
  let s : Finset W := Finset.univ.erase x₀
  let g : Finpartition s → ℤ := fun P ↦
    if ∀ B ∈ P.parts, ∃ w ∈ B, H.Adj x₀ w then (-1 : ℤ) ^ P.parts.card else 0
  have hrhs :
      (∑ P : Finpartition s with ∀ B ∈ P.parts, ∃ w ∈ B, H.Adj x₀ w,
          (-1 : ℤ) ^ P.parts.card *
            ∏ B ∈ P.parts, PaperLib.SimpleGraph.ursellSum (H.induce (B : Set W))) =
        ∑ A' ∈ (edgesOn H s).powerset, g (reachPart s A') * (-1 : ℤ) ^ A'.card := by
    rw [← sum_finpartition_mul_prod_ursellSum H s g, Finset.sum_filter]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    dsimp only [g]
    split_ifs <;> simp
  rw [hrhs, ursellSum_eq_sum_edgeFinset]
  have hbij :
      (∑ A ∈ H.edgeFinsetClassical.powerset.filter
          (fun A : Finset (Sym2 W) ↦ (SimpleGraph.fromEdgeSet (A : Set (Sym2 W))).Connected),
        (-1 : ℤ) ^ A.card) =
      ∑ p ∈ ((edgesOn H s).powerset ×ˢ (incEdges H x₀).powerset).filter
          (fun p : Finset (Sym2 W) × Finset (Sym2 W) ↦
            ∀ B ∈ (reachPart s p.1).parts, (p.2 ∩ incOn H x₀ B).Nonempty),
        (-1 : ℤ) ^ p.2.card * (-1 : ℤ) ^ p.1.card := by
    refine Finset.sum_bij (fun A _ ↦ (A ∩ edgesOn H s, A ∩ incEdges H x₀)) ?_ ?_ ?_ ?_
    · intro A hA
      rw [Finset.mem_filter, Finset.mem_powerset] at hA
      have hunion : A ∩ edgesOn H s ∪ A ∩ incEdges H x₀ = A := by
        rw [← Finset.inter_union_distrib_left, union_edgesOn_incEdges H x₀]
        exact Finset.inter_eq_left.mpr hA.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
         Finset.mem_powerset.mpr Finset.inter_subset_right⟩, ?_⟩
      exact (connected_union_iff_reachPart_incOn H x₀ Finset.inter_subset_right
        Finset.inter_subset_right).mp (hunion.symm ▸ hA.2)
    · intro A₁ hA₁ A₂ hA₂ heq
      have h1 := (Finset.mem_powerset.mp (Finset.mem_filter.mp hA₁).1)
      have h2 := (Finset.mem_powerset.mp (Finset.mem_filter.mp hA₂).1)
      have hu₁ : A₁ ∩ edgesOn H s ∪ A₁ ∩ incEdges H x₀ = A₁ := by
        rw [← Finset.inter_union_distrib_left, union_edgesOn_incEdges H x₀]
        exact Finset.inter_eq_left.mpr h1
      have hu₂ : A₂ ∩ edgesOn H s ∪ A₂ ∩ incEdges H x₀ = A₂ := by
        rw [← Finset.inter_union_distrib_left, union_edgesOn_incEdges H x₀]
        exact Finset.inter_eq_left.mpr h2
      have hfst : A₁ ∩ edgesOn H s = A₂ ∩ edgesOn H s := congrArg Prod.fst heq
      have hsnd : A₁ ∩ incEdges H x₀ = A₂ ∩ incEdges H x₀ := congrArg Prod.snd heq
      rw [← hu₁, ← hu₂, hfst, hsnd]
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
      rcases hp with ⟨⟨h1, h2⟩, hmeet⟩
      refine ⟨p.1 ∪ p.2, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
        · rw [← union_edgesOn_incEdges H x₀]
          exact Finset.union_subset_union h1 h2
        · exact (connected_union_iff_reachPart_incOn H x₀ h1 h2).mpr hmeet
      · have hdisj := disjoint_edgesOn_incEdges H x₀
        ext <;> simp only [Finset.mem_inter, Finset.mem_union]
        · constructor
          · rintro ⟨hp1 | hp2, he⟩
            · exact hp1
            · exact absurd (h2 hp2) (Finset.disjoint_left.mp hdisj he)
          · intro hp1; exact ⟨Or.inl hp1, h1 hp1⟩
        · constructor
          · rintro ⟨hp1 | hp2, he⟩
            · exact absurd he (Finset.disjoint_left.mp hdisj (h1 hp1))
            · exact hp2
          · intro hp2; exact ⟨Or.inr hp2, h2 hp2⟩
    · intro A hA
      have hA_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
      have hunion : A ∩ edgesOn H s ∪ A ∩ incEdges H x₀ = A := by
        rw [← Finset.inter_union_distrib_left, union_edgesOn_incEdges H x₀]
        exact Finset.inter_eq_left.mpr hA_sub
      have hdisj : Disjoint (A ∩ edgesOn H s) (A ∩ incEdges H x₀) :=
        (disjoint_edgesOn_incEdges H x₀).mono Finset.inter_subset_right Finset.inter_subset_right
      dsimp only
      conv_lhs => rw [← hunion]
      rw [Finset.card_union_of_disjoint hdisj, pow_add, mul_comm]
  rw [hbij, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun A' _ ↦ ?_
  have hinner :
      (∑ A₀ ∈ (incEdges H x₀).powerset,
          if ∀ B ∈ (reachPart s A').parts, (A₀ ∩ incOn H x₀ B).Nonempty
          then (-1 : ℤ) ^ A₀.card * (-1 : ℤ) ^ A'.card else 0) =
        (∑ A₀ ∈ (incEdges H x₀).powerset.filter
            (fun A₀ ↦ ∀ B ∈ (reachPart s A').parts, (A₀ ∩ incOn H x₀ B).Nonempty),
          (-1 : ℤ) ^ A₀.card) * (-1 : ℤ) ^ A'.card := by
    rw [Finset.sum_mul, Finset.sum_filter]
  rw [hinner, sum_incEdges_nonempty H x₀ (reachPart s A')]

end Mayer

/-! ### 3. Incompatibility Graphs and Induced-Subgraph Multiplicity Transport -/

section Incompat

/-- The incompatibility graph of a vertex-multiplicity system `(G, m)` on `Σ v : V, Fin (m v)`:
two distinct elements `⟨v, i⟩` and `⟨w, j⟩` are adjacent iff `v = w` or `G.Adj v w`. -/
def incompatGraph {V : Type*} (G : SimpleGraph V) (m : V → ℕ) :
    SimpleGraph (Σ v : V, Fin (m v)) where
  Adj a b := a ≠ b ∧ (a.1 = b.1 ∨ G.Adj a.1 b.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Eq.symm SimpleGraph.Adj.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional equality for `SimpleGraph.incompatGraph`. -/
theorem incompatGraph_def {V : Type*} (G : SimpleGraph V) (m : V → ℕ) :
    G.incompatGraph m =
      { Adj := fun a b ↦ a ≠ b ∧ (a.1 = b.1 ∨ G.Adj a.1 b.1)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Eq.symm SimpleGraph.Adj.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
  rfl

/-- Adjacency characterization for `SimpleGraph.incompatGraph`. -/
@[simp]
theorem incompatGraph_adj {V : Type*} (G : SimpleGraph V) (m : V → ℕ)
    (a b : Σ v : V, Fin (m v)) :
    (G.incompatGraph m).Adj a b ↔ a ≠ b ∧ (a.1 = b.1 ∨ G.Adj a.1 b.1) := by
  rfl

/-- Characterization of when `G.incompatGraph m` is edgeless: every vertex has multiplicity at
most `1`, and no edge of `G` joins two vertices of positive multiplicity. -/
theorem incompatGraph_eq_bot_iff {V : Type*} (G : SimpleGraph V) (m : V → ℕ) :
    G.incompatGraph m = ⊥ ↔
      (∀ v : V, m v ≤ 1) ∧ ∀ u v : V, G.Adj u v → m u = 0 ∨ m v = 0 := by
  constructor
  · intro hbot
    refine ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩
    · by_contra hgt
      have _h2 : 2 ≤ m v := by omega
      have hadj : (G.incompatGraph m).Adj ⟨v, ⟨0, by omega⟩⟩ ⟨v, ⟨1, by omega⟩⟩ := by
        rw [incompatGraph_adj]
        refine ⟨?_, Or.inl rfl⟩
        intro heq
        have h01 : (0 : ℕ) = 1 := congrArg (fun x : Σ w, Fin (m w) ↦ x.2.val) heq
        omega
      rw [hbot] at hadj
      exact hadj
    · by_contra hne
      push Not at hne
      have hu : 0 < m u := Nat.pos_of_ne_zero hne.1
      have hv : 0 < m v := Nat.pos_of_ne_zero hne.2
      have hadj : (G.incompatGraph m).Adj ⟨u, ⟨0, hu⟩⟩ ⟨v, ⟨0, hv⟩⟩ := by
        rw [incompatGraph_adj]
        refine ⟨?_, Or.inr huv⟩
        intro heq
        exact huv.ne (congrArg Sigma.fst heq)
      rw [hbot] at hadj
      exact hadj
  · rintro ⟨hle, hedge⟩
    ext a b
    simp only [bot_adj, incompatGraph_adj, iff_false, not_and]
    intro hne hrel
    rcases hrel with hfst | hadj
    · rcases a with ⟨v, i⟩
      rcases b with ⟨w, j⟩
      dsimp only at hfst
      subst hfst
      have hm := hle v
      have hij : i = j := Fin.ext (by omega)
      exact hne (congrArg (Sigma.mk v) hij)
    · rcases hedge a.1 b.1 hadj with ha0 | hb0
      · have := a.2.isLt; omega
      · have := b.2.isLt; omega

private def incompatFiber {V : Type*} [DecidableEq V] (m : V → ℕ)
    (B : Finset (Σ v : V, Fin (m v))) (v : V) : Finset (Fin (m v)) :=
  Finset.univ.filter fun i : Fin (m v) ↦ (⟨v, i⟩ : Σ w : V, Fin (m w)) ∈ B

private lemma incompatFiber_card {V : Type*} [DecidableEq V] (m : V → ℕ)
    (B : Finset (Σ v : V, Fin (m v))) (v : V) :
    (incompatFiber m B v).card = (B.filter (·.1 = v)).card := by
  refine Finset.card_bij (fun i _ ↦ ⟨v, i⟩) ?_ ?_ ?_
  · intro i hi
    simp only [incompatFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_filter.mpr ⟨hi, rfl⟩
  · intro i₁ _ i₂ _ h
    cases h
    rfl
  · rintro ⟨w, j⟩ hw
    rw [Finset.mem_filter] at hw
    rcases hw with ⟨hwB, rfl⟩
    exact ⟨j, by simpa [incompatFiber] using hwB, rfl⟩

private def isoIncompatEquiv {V : Type*} [DecidableEq V] (m : V → ℕ)
    (B : Finset (Σ v : V, Fin (m v))) :
    ↥(B : Set (Σ v : V, Fin (m v))) ≃ Σ v : V, Fin ((B.filter (·.1 = v)).card) where
  toFun a :=
    ⟨a.1.1, Fin.cast (incompatFiber_card m B a.1.1)
      (((incompatFiber m B a.1.1).orderIsoOfFin rfl).symm
        ⟨a.1.2, by simp [incompatFiber]⟩)⟩
  invFun b :=
    let i := (incompatFiber m B b.1).orderIsoOfFin rfl
      (Fin.cast (incompatFiber_card m B b.1).symm b.2)
    ⟨⟨b.1, i.1⟩, by
      have hi := i.2
      simpa [incompatFiber] using hi⟩
  left_inv a := by
    rcases a with ⟨⟨v, i⟩, ha⟩
    apply Subtype.ext
    dsimp only
    congr 1
    have h1 := ((incompatFiber m B v).orderIsoOfFin rfl).apply_symm_apply
      ⟨i, by simpa [incompatFiber] using ha⟩
    exact congrArg Subtype.val h1
  right_inv b := by
    rcases b with ⟨v, j⟩
    dsimp only
    congr 1
    ext
    simp only [Fin.val_cast]
    have h1 := ((incompatFiber m B v).orderIsoOfFin rfl).symm_apply_apply
      (Fin.cast (incompatFiber_card m B v).symm j)
    exact congrArg Fin.val h1

/-- Induced subgraph of `G.incompatGraph m` on a finite subset `B` is isomorphic to
`G.incompatGraph` with multiplicities given by the fiber cardinalities of `B`. -/
def incompatGraphInduceIso {V : Type*} [DecidableEq V] (G : SimpleGraph V) (m : V → ℕ)
    (B : Finset (Σ v : V, Fin (m v))) :
    (G.incompatGraph m).induce (B : Set (Σ v : V, Fin (m v))) ≃g
      G.incompatGraph (fun v ↦ (B.filter (·.1 = v)).card) where
  toEquiv := isoIncompatEquiv m B
  map_rel_iff' {a b} := by
    simp only [induce_adj, incompatGraph_adj, ne_eq]
    have hfst : ∀ x : ↥(B : Set (Σ v : V, Fin (m v))), (isoIncompatEquiv m B x).1 = x.1.1 :=
      fun _ ↦ rfl
    rw [hfst a, hfst b]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro hne hab
      exact hne (congrArg (isoIncompatEquiv m B) (Subtype.ext hab))
    · intro hne heq
      exact hne (congrArg Subtype.val ((isoIncompatEquiv m B).injective heq))

/-- The first coordinate of `incompatGraphInduceIso` preserves the base vertex. -/
theorem incompatGraphInduceIso_apply_fst {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (m : V → ℕ) (B : Finset (Σ v : V, Fin (m v))) (a : ↥(B : Set (Σ v : V, Fin (m v)))) :
    (incompatGraphInduceIso G m B a).1 = a.1.1 := by
  rfl

/-- The inverse of `incompatGraphInduceIso` preserves the base vertex. -/
theorem incompatGraphInduceIso_symm_apply_fst {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (m : V → ℕ) (B : Finset (Σ v : V, Fin (m v)))
    (b : Σ v : V, Fin ((B.filter (·.1 = v)).card)) :
    ((incompatGraphInduceIso G m B).symm b).1.1 = b.1 := by
  rfl

end Incompat

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- Concrete witness: the Mayer partition sum of the complete graph on `Fin 2` is `0`. -/
theorem sum_finpartition_prod_ursellSum_top_fin_two :
    ∑ P : Finpartition (Finset.univ : Finset (Fin 2)),
      ∏ B ∈ P.parts,
        PaperLib.SimpleGraph.ursellSum ((⊤ : SimpleGraph (Fin 2)).induce (B : Set (Fin 2))) =
      0 := by
  classical
  rw [sum_finpartition_prod_ursellSum]
  have hne : (⊤ : SimpleGraph (Fin 2)) ≠ ⊥ := by
    intro h
    have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    rw [h] at hadj
    exact hadj
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hne

/-- Concrete witness: the Mayer partition sum of the empty graph on `Fin 2` is `1`. -/
theorem sum_finpartition_prod_ursellSum_bot_fin_two :
    ∑ P : Finpartition (Finset.univ : Finset (Fin 2)),
      ∏ B ∈ P.parts,
        PaperLib.SimpleGraph.ursellSum ((⊥ : SimpleGraph (Fin 2)).induce (B : Set (Fin 2))) =
      1 := by
  classical
  rw [sum_finpartition_prod_ursellSum]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Concrete witness: the incompatibility graph of the empty graph on `Fin 2` with unit
multiplicities is edgeless. -/
theorem incompatGraph_bot_fin_two_unit :
    (⊥ : SimpleGraph (Fin 2)).incompatGraph (fun _ ↦ 1) = ⊥ := by
  rw [incompatGraph_eq_bot_iff]
  exact ⟨fun _ ↦ le_rfl, fun _ _ h ↦ h.elim⟩

/-- Concrete witness: the incompatibility graph of the complete graph on `Fin 2` with unit
multiplicities is not edgeless. -/
theorem incompatGraph_top_fin_two_unit_ne_bot :
    (⊤ : SimpleGraph (Fin 2)).incompatGraph (fun _ ↦ 1) ≠ ⊥ := by
  rw [ne_eq, incompatGraph_eq_bot_iff]
  rintro ⟨_, hedge⟩
  have h := hedge (0 : Fin 2) (1 : Fin 2) (by decide)
  omega

end Witnesses

end SimpleGraph
