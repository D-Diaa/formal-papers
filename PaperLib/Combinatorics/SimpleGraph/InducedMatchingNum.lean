module

public import PaperLib.Combinatorics.SimpleGraph.InducedMatching

import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Induced Matching Number of Simple Graphs

Reusable simple-graph theory for finite `n`-edge induced matchings
(`SimpleGraph.IsNInducedMatching`) and the **induced matching number**
`SimpleGraph.inducedMatchingNum` of a simple graph:
cardinality bounds (`2 * ν_I(G) ≤ |V|`), attainment and extremality characterizations, exact
evaluations on edgeless, subsingleton, and complete graphs, embedding monotonicity and induced
subgraph monotonicity, isomorphism invariance on arbitrary vertex types, exact additivity over
disjoint sums `G ⊕g H`, closed-neighborhood and leaf-deletion lower bounds, the exact path-graph
formula `ν_I(P_n) = ⌊(n + 1) / 3⌋`, and concrete separation witnesses.

## Main declarations

- **Finite `n`-edge induced matchings and `inducedMatchingNum`**:
  `SimpleGraph.IsNInducedMatching`, `SimpleGraph.isNInducedMatching_def`,
  `SimpleGraph.isNInducedMatching_iff`, `SimpleGraph.IsNInducedMatching.isInducedMatching`,
  `SimpleGraph.IsNInducedMatching.card_eq`, `SimpleGraph.isNInducedMatching_empty`,
  `SimpleGraph.IsNInducedMatching.of_embedding`, `SimpleGraph.Embedding.isInducedMatching_iff`,
  `SimpleGraph.inducedMatchingNum`, `SimpleGraph.inducedMatchingNum_def`,
  `SimpleGraph.two_mul_card_le_natCard_of_isInducedMatching`,
  `SimpleGraph.bddAbove_isNInducedMatching`,
  `SimpleGraph.IsInducedMatching.card_le_inducedMatchingNum`,
  `SimpleGraph.exists_isNInducedMatching_inducedMatchingNum`,
  `SimpleGraph.le_inducedMatchingNum_iff`, `SimpleGraph.inducedMatchingNum_le_iff`,
  `SimpleGraph.two_mul_inducedMatchingNum_le_natCard`.
- **Evaluations, monotonicity, and isomorphism invariance**:
  `SimpleGraph.inducedMatchingNum_bot`, `SimpleGraph.inducedMatchingNum_of_subsingleton`,
  `SimpleGraph.inducedMatchingNum_of_isEmpty`, `SimpleGraph.inducedMatchingNum_eq_zero_iff`,
  `SimpleGraph.inducedMatchingNum_top_of_two_le`, `SimpleGraph.inducedMatchingNum_mono_embedding`,
  `SimpleGraph.inducedMatchingNum_induce_le`, `SimpleGraph.Iso.inducedMatchingNum_eq`.
- **Disjoint sums, neighborhood deletion bounds, and path graphs**:
  `SimpleGraph.inducedMatchingNum_sum`, `SimpleGraph.inducedMatchingNum_sum_bot`,
  `SimpleGraph.inducedMatchingNum_bot_sum`,
  `SimpleGraph.succ_inducedMatchingNum_induce_compl_union_le`,
  `SimpleGraph.succ_inducedMatchingNum_induce_compl_closedNeighbor_le`,
  `SimpleGraph.inducedMatchingNum_pathGraph`.
- **Concrete non-vacuity and sharpness witnesses**:
  `SimpleGraph.inducedMatchingNum_pathGraph_four`,
  `SimpleGraph.inducedMatchingNum_pathGraph_five`,
  `SimpleGraph.inducedMatchingNum_cycleGraph_four`,
  `SimpleGraph.exists_nontrivial_inducedMatchingNum_pos`,
  `SimpleGraph.exists_nontrivial_inducedMatchingNum_eq_zero`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Finite `n`-Edge Induced Matchings and the Induced Matching Number -/

section CoreAPI

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A finite edge set `M : Finset (Sym2 V)` is an **`n`-edge induced matching** of `G` if `M` is
an induced matching of `G` and `M.card = n`. -/
def IsNInducedMatching (G : SimpleGraph V) (n : ℕ) (M : Finset (Sym2 V)) : Prop :=
  G.IsInducedMatching (M : Set (Sym2 V)) ∧ M.card = n

/-- Definitional expansion of `SimpleGraph.IsNInducedMatching`. -/
lemma isNInducedMatching_def (G : SimpleGraph V) (n : ℕ) (M : Finset (Sym2 V)) :
    G.IsNInducedMatching n M = (G.IsInducedMatching (M : Set (Sym2 V)) ∧ M.card = n) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsNInducedMatching`. -/
@[simp, grind =]
theorem isNInducedMatching_iff {n : ℕ} {M : Finset (Sym2 V)} :
    G.IsNInducedMatching n M ↔ G.IsInducedMatching (M : Set (Sym2 V)) ∧ M.card = n :=
  Iff.rfl

/-- Extract the underlying `SimpleGraph.IsInducedMatching` predicate from
`SimpleGraph.IsNInducedMatching`. -/
theorem IsNInducedMatching.isInducedMatching {n : ℕ} {M : Finset (Sym2 V)}
    (h : G.IsNInducedMatching n M) : G.IsInducedMatching (M : Set (Sym2 V)) :=
  h.1

/-- Extract the cardinality equality from `SimpleGraph.IsNInducedMatching`. -/
theorem IsNInducedMatching.card_eq {n : ℕ} {M : Finset (Sym2 V)}
    (h : G.IsNInducedMatching n M) : M.card = n :=
  h.2

/-- The empty finset is always a `0`-edge induced matching. -/
theorem isNInducedMatching_empty (G : SimpleGraph V) : G.IsNInducedMatching 0 ∅ :=
  ⟨by simp, Finset.card_empty⟩

/-- Induced embeddings push `n`-edge induced matchings forward while preserving cardinality. -/
theorem IsNInducedMatching.of_embedding {n : ℕ} {M : Finset (Sym2 V)}
    (h : G.IsNInducedMatching n M) (f : G ↪g H) :
    H.IsNInducedMatching n (M.map f.toEmbedding.sym2Map) := by
  refine ⟨?_, by simp [h.card_eq]⟩
  rw [Finset.coe_map]
  exact h.isInducedMatching.of_embedding f

/-- An induced embedding preserves and reflects the induced-matching property of edge sets. -/
theorem Embedding.isInducedMatching_iff (f : G ↪g H) {M : Set (Sym2 V)} :
    G.IsInducedMatching M ↔ H.IsInducedMatching (Sym2.map f '' M) := by
  refine ⟨fun h ↦ h.of_embedding f, fun h ↦ ?_⟩
  rw [SimpleGraph.isInducedMatching_iff]
  refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne u hu v hv ↦ ?_⟩
  · exact f.map_mem_edgeSet_iff.mp (h.subset_edgeSet ⟨e, he, rfl⟩)
  · have hne' : Sym2.map f e₁ ≠ Sym2.map f e₂ := (Sym2.map.injective f.injective).ne hne
    obtain ⟨huv, hnadj⟩ := h.2 ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, rfl⟩ hne'
      (Sym2.mem_map.mpr ⟨u, hu, rfl⟩) (Sym2.mem_map.mpr ⟨v, hv, rfl⟩)
    exact ⟨fun heq ↦ huv (congrArg f heq), fun hadj ↦ hnadj (f.map_adj_iff.mpr hadj)⟩

/-- The **induced matching number** of a simple graph `G`, defined as the supremum of cardinalities
of finite induced matchings of `G`. -/
noncomputable def inducedMatchingNum (G : SimpleGraph V) : ℕ :=
  sSup {n | ∃ M : Finset (Sym2 V), G.IsNInducedMatching n M}

/-- Definitional expansion of `SimpleGraph.inducedMatchingNum`. -/
lemma inducedMatchingNum_def (G : SimpleGraph V) :
    G.inducedMatchingNum = sSup {n | ∃ M : Finset (Sym2 V), G.IsNInducedMatching n M} :=
  rfl

/-- Any finite induced matching `M` of a graph on a finite vertex type covers `2 * M.card` distinct
vertices, so `2 * M.card ≤ Nat.card V`. -/
theorem two_mul_card_le_natCard_of_isInducedMatching [Finite V] {M : Finset (Sym2 V)}
    (hM : G.IsInducedMatching (M : Set (Sym2 V))) : 2 * M.card ≤ Nat.card V := by
  classical
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  have hdisj : (M : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [Sym2.mem_toFinset] at hv₁ hv₂
    exact hM.not_mem_of_ne he₁ he₂ hne hv₁ hv₂
  have hcard : ∀ e ∈ M, e.toFinset.card = 2 := fun e he ↦
    Sym2.card_toFinset_of_not_isDiag e
      (G.not_isDiag_of_mem_edgeSet (hM.subset_edgeSet he))
  calc 2 * M.card
      = ∑ _e ∈ M, 2 := by simp [Nat.mul_comm]
    _ = ∑ e ∈ M, e.toFinset.card := Finset.sum_congr rfl fun e he ↦ (hcard e he).symm
    _ = (M.biUnion Sym2.toFinset).card := (Finset.card_biUnion hdisj).symm
    _ ≤ Finset.univ.card := Finset.card_le_univ _
    _ = Fintype.card V := Finset.card_univ

/-- On a finite vertex type, the set of sizes of induced matchings of `G` is bounded above. -/
theorem bddAbove_isNInducedMatching [Finite V] (G : SimpleGraph V) :
    BddAbove {n | ∃ M : Finset (Sym2 V), G.IsNInducedMatching n M} := by
  refine ⟨Nat.card V, ?_⟩
  rintro n ⟨M, hM⟩
  have h2 := two_mul_card_le_natCard_of_isInducedMatching hM.isInducedMatching
  have hc := hM.card_eq
  omega

/-- On a finite vertex type, every finite induced matching has cardinality at most
`G.inducedMatchingNum`. -/
theorem IsInducedMatching.card_le_inducedMatchingNum [Finite V] {M : Finset (Sym2 V)}
    (hM : G.IsInducedMatching (M : Set (Sym2 V))) : M.card ≤ G.inducedMatchingNum :=
  le_csSup G.bddAbove_isNInducedMatching ⟨M, hM, rfl⟩

/-- Every graph on a finite vertex type admits an induced matching attaining
`G.inducedMatchingNum`. -/
theorem exists_isNInducedMatching_inducedMatchingNum [Finite V] (G : SimpleGraph V) :
    ∃ M : Finset (Sym2 V), G.IsNInducedMatching G.inducedMatchingNum M := by
  have hne : {n | ∃ M : Finset (Sym2 V), G.IsNInducedMatching n M}.Nonempty :=
    ⟨0, ∅, G.isNInducedMatching_empty⟩
  exact Nat.sSup_mem hne G.bddAbove_isNInducedMatching

/-- On a finite vertex type, `n ≤ G.inducedMatchingNum` if and only if `G` admits an `n`-edge
induced matching. -/
theorem le_inducedMatchingNum_iff [Finite V] {n : ℕ} :
    n ≤ G.inducedMatchingNum ↔ ∃ M : Finset (Sym2 V), G.IsNInducedMatching n M := by
  refine ⟨fun hn ↦ ?_, fun ⟨M, hM⟩ ↦ hM.card_eq ▸ hM.isInducedMatching.card_le_inducedMatchingNum⟩
  obtain ⟨M, hM⟩ := G.exists_isNInducedMatching_inducedMatchingNum
  obtain ⟨M', hM'sub, hM'card⟩ := Finset.exists_subset_card_eq (hn.trans_eq hM.card_eq.symm)
  exact ⟨M', hM.isInducedMatching.mono_subset hM'sub, hM'card⟩

/-- On a finite vertex type, `G.inducedMatchingNum ≤ n` if and only if every finite induced
matching of `G` has cardinality at most `n`. -/
theorem inducedMatchingNum_le_iff [Finite V] {n : ℕ} :
    G.inducedMatchingNum ≤ n ↔
      ∀ M : Finset (Sym2 V), G.IsInducedMatching (M : Set (Sym2 V)) → M.card ≤ n := by
  refine ⟨fun h M hM ↦ hM.card_le_inducedMatchingNum.trans h, fun h ↦ ?_⟩
  obtain ⟨M, hM⟩ := G.exists_isNInducedMatching_inducedMatchingNum
  exact hM.card_eq ▸ h M hM.isInducedMatching

/-- On a finite vertex type, `2 * G.inducedMatchingNum ≤ Nat.card V`. -/
theorem two_mul_inducedMatchingNum_le_natCard [Finite V] (G : SimpleGraph V) :
    2 * G.inducedMatchingNum ≤ Nat.card V := by
  obtain ⟨M, hM⟩ := G.exists_isNInducedMatching_inducedMatchingNum
  exact hM.card_eq ▸ two_mul_card_le_natCard_of_isInducedMatching hM.isInducedMatching

end CoreAPI

/-! ### 2. Evaluations, Monotonicity, and Isomorphism Invariance -/

section EvaluationsAndInvariance

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The edgeless graph has induced matching number `0`. -/
@[simp]
theorem inducedMatchingNum_bot : (⊥ : SimpleGraph V).inducedMatchingNum = 0 := by
  rw [inducedMatchingNum_def]
  refine Nat.le_zero.mp (csSup_le' fun n ⟨M, hM, hn⟩ ↦ ?_)
  have hM0 : M = ∅ := Finset.eq_empty_of_forall_notMem fun e he ↦ by
    have := hM.subset_edgeSet he
    simp at this
  simp [← hn, hM0]

/-- Any graph on a subsingleton vertex type has induced matching number `0`. -/
theorem inducedMatchingNum_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.inducedMatchingNum = 0 := by
  rw [Subsingleton.elim G ⊥, inducedMatchingNum_bot]

/-- Any graph on an empty vertex type has induced matching number `0`. -/
theorem inducedMatchingNum_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.inducedMatchingNum = 0 :=
  G.inducedMatchingNum_of_subsingleton

/-- On a finite vertex type, a graph has induced matching number `0` if and only if it is
edgeless. -/
theorem inducedMatchingNum_eq_zero_iff [Finite V] (G : SimpleGraph V) :
    G.inducedMatchingNum = 0 ↔ G = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ inducedMatchingNum_bot⟩
  by_contra hne
  obtain ⟨u, v, huv⟩ := ne_bot_iff_exists_adj.mp hne
  have hM : G.IsInducedMatching (({s(u, v)} : Finset (Sym2 V)) : Set (Sym2 V)) := by
    simpa [isInducedMatching_singleton_iff] using huv
  have hle : 1 ≤ G.inducedMatchingNum := by simpa using hM.card_le_inducedMatchingNum
  omega

/-- Any finite complete graph on at least `2` vertices has induced matching number `1`. -/
theorem inducedMatchingNum_top_of_two_le [Finite V] (hV : 2 ≤ Nat.card V) :
    (⊤ : SimpleGraph V).inducedMatchingNum = 1 := by
  refine le_antisymm ?_ ?_
  · rw [inducedMatchingNum_le_iff]
    intro M hM
    by_contra! hgt
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp hgt
    obtain ⟨hne_v, hnadj⟩ := hM.2 he₁ he₂ hne e₁.out_fst_mem e₂.out_fst_mem
    exact hnadj ((top_adj _ _).mpr hne_v)
  · have := Fintype.ofFinite V
    rw [Nat.card_eq_fintype_card] at hV
    obtain ⟨u, v, huv⟩ := (Fintype.one_lt_card_iff (α := V)).mp (by omega)
    have hM : (⊤ : SimpleGraph V).IsInducedMatching
        (({s(u, v)} : Finset (Sym2 V)) : Set (Sym2 V)) := by
      simpa [isInducedMatching_singleton_iff] using huv
    simpa using hM.card_le_inducedMatchingNum

/-- Induced embeddings are monotone with respect to `SimpleGraph.inducedMatchingNum`. -/
theorem inducedMatchingNum_mono_embedding [Finite V] [Finite W] (f : G ↪g H) :
    G.inducedMatchingNum ≤ H.inducedMatchingNum := by
  obtain ⟨M, hM⟩ := G.exists_isNInducedMatching_inducedMatchingNum
  exact (hM.of_embedding f).card_eq ▸
    (hM.of_embedding f).isInducedMatching.card_le_inducedMatchingNum

/-- Passing to an induced subgraph cannot increase the induced matching number. -/
theorem inducedMatchingNum_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) :
    (G.induce S).inducedMatchingNum ≤ G.inducedMatchingNum :=
  inducedMatchingNum_mono_embedding (Embedding.induce S)

/-- Graph isomorphisms preserve the induced matching number (without finiteness hypotheses). -/
theorem Iso.inducedMatchingNum_eq (e : G ≃g H) :
    G.inducedMatchingNum = H.inducedMatchingNum := by
  rw [inducedMatchingNum_def, inducedMatchingNum_def]
  congr 1
  ext n
  constructor
  · rintro ⟨M, hM, rfl⟩
    refine ⟨M.map e.toEquiv.toEmbedding.sym2Map, ?_, Finset.card_map _⟩
    rw [Finset.coe_map]
    exact hM.of_iso e
  · rintro ⟨M, hM, rfl⟩
    refine ⟨M.map e.symm.toEquiv.toEmbedding.sym2Map, ?_, Finset.card_map _⟩
    rw [Finset.coe_map]
    exact hM.of_iso e.symm

end EvaluationsAndInvariance

/-! ### 3. Disjoint Sums, Neighborhood Deletion Bounds, and Path Graphs -/

section SumDeletionAndPath

variable {V W : Type*}

private lemma disjoint_map_sum_inl_inr (M₁ : Finset (Sym2 V)) (M₂ : Finset (Sym2 W)) :
    Disjoint (M₁.map Function.Embedding.inl.sym2Map)
      (M₂.map Function.Embedding.inr.sym2Map) := by
  rw [Finset.disjoint_left]
  rintro e he₁ he₂
  rw [Finset.mem_map] at he₁ he₂
  obtain ⟨e₁, _, rfl⟩ := he₁
  obtain ⟨e₂, _, heq⟩ := he₂
  have hmem : (Sum.inl e₁.out.1 : V ⊕ W) ∈ (Function.Embedding.inl (β := W)).sym2Map e₁ :=
    Sym2.mem_map.mpr ⟨e₁.out.1, e₁.out_fst_mem, rfl⟩
  rw [← heq] at hmem
  obtain ⟨w, _, hw⟩ := Sym2.mem_map.mp hmem
  exact Sum.inr_ne_inl hw

private lemma sum_isInducedMatching_decomp {G : SimpleGraph V} {H : SimpleGraph W}
    {M : Finset (Sym2 (V ⊕ W))} (hM : (G ⊕g H).IsInducedMatching (M : Set (Sym2 (V ⊕ W)))) :
    ∃ (M₁ : Finset (Sym2 V)) (M₂ : Finset (Sym2 W)),
      G.IsInducedMatching (M₁ : Set (Sym2 V)) ∧
      H.IsInducedMatching (M₂ : Set (Sym2 W)) ∧
      M.card = M₁.card + M₂.card := by
  classical
  let fL : Sym2 V ↪ Sym2 (V ⊕ W) := Function.Embedding.inl.sym2Map
  let fR : Sym2 W ↪ Sym2 (V ⊕ W) := Function.Embedding.inr.sym2Map
  let M₁ : Finset (Sym2 V) := M.preimage fL fL.injective.injOn
  let M₂ : Finset (Sym2 W) := M.preimage fR fR.injective.injOn
  have hdisj := disjoint_map_sum_inl_inr M₁ M₂
  have hunion : M₁.map fL ∪ M₂.map fR = M := by
    ext e
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_preimage, M₁, M₂]
    constructor
    · rintro (⟨e₁, he₁, rfl⟩ | ⟨e₂, he₂, rfl⟩)
      · exact he₁
      · exact he₂
    · intro heM
      have heE : e ∈ (G ⊕g H).edgeSet := hM.subset_edgeSet heM
      have hsym : edgeSetSumEquiv.symm (edgeSetSumEquiv ⟨e, heE⟩) = ⟨e, heE⟩ :=
        Equiv.symm_apply_apply _ _
      cases hval : edgeSetSumEquiv ⟨e, heE⟩ with
      | inl e₁ =>
        have hcoe : e = fL (e₁ : Sym2 V) := by
          have := congrArg Subtype.val hsym
          rw [hval, coe_edgeSetSumEquiv_symm_inl] at this
          exact this.symm
        exact Or.inl ⟨e₁.1, hcoe ▸ heM, hcoe.symm⟩
      | inr e₂ =>
        have hcoe : e = fR (e₂ : Sym2 W) := by
          have := congrArg Subtype.val hsym
          rw [hval, coe_edgeSetSumEquiv_symm_inr] at this
          exact this.symm
        exact Or.inr ⟨e₂.1, hcoe ▸ heM, hcoe.symm⟩
  have hM₁ : G.IsInducedMatching (M₁ : Set (Sym2 V)) := by
    rw [Embedding.isInducedMatching_iff Embedding.sumInl]
    refine hM.mono_subset ?_
    rintro _ ⟨e₁, he₁, rfl⟩
    exact Finset.mem_preimage.mp he₁
  have hM₂ : H.IsInducedMatching (M₂ : Set (Sym2 W)) := by
    rw [Embedding.isInducedMatching_iff Embedding.sumInr]
    refine hM.mono_subset ?_
    rintro _ ⟨e₂, he₂, rfl⟩
    exact Finset.mem_preimage.mp he₂
  refine ⟨M₁, M₂, hM₁, hM₂, ?_⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

private lemma sum_isInducedMatching_union {G : SimpleGraph V} {H : SimpleGraph W}
    {M₁ : Finset (Sym2 V)} {M₂ : Finset (Sym2 W)}
    (hM₁ : G.IsInducedMatching (M₁ : Set (Sym2 V)))
    (hM₂ : H.IsInducedMatching (M₂ : Set (Sym2 W))) :
    ∃ M : Finset (Sym2 (V ⊕ W)),
      (G ⊕g H).IsInducedMatching (M : Set (Sym2 (V ⊕ W))) ∧ M.card = M₁.card + M₂.card := by
  classical
  let fL : Sym2 V ↪ Sym2 (V ⊕ W) := Function.Embedding.inl.sym2Map
  let fR : Sym2 W ↪ Sym2 (V ⊕ W) := Function.Embedding.inr.sym2Map
  have hdisj := disjoint_map_sum_inl_inr M₁ M₂
  have hL : (G ⊕g H).IsInducedMatching ((M₁.map fL : Finset _) : Set (Sym2 (V ⊕ W))) := by
    rw [Finset.coe_map]
    exact hM₁.of_embedding Embedding.sumInl
  have hR : (G ⊕g H).IsInducedMatching ((M₂.map fR : Finset _) : Set (Sym2 (V ⊕ W))) := by
    rw [Finset.coe_map]
    exact hM₂.of_embedding Embedding.sumInr
  refine ⟨M₁.map fL ∪ M₂.map fR, ⟨?_, ?_⟩, ?_⟩
  · intro e he
    rw [Finset.mem_coe, Finset.mem_union] at he
    rcases he with he | he
    · exact hL.subset_edgeSet he
    · exact hR.subset_edgeSet he
  · intro e₁ he₁ e₂ he₂ hne u hu v hv
    rw [Finset.mem_coe, Finset.mem_union] at he₁ he₂
    rcases he₁ with he₁ | he₁ <;> rcases he₂ with he₂ | he₂
    · exact hL.2 he₁ he₂ hne hu hv
    · rw [Finset.mem_map] at he₁ he₂
      obtain ⟨e₁', _, rfl⟩ := he₁
      obtain ⟨e₂', _, rfl⟩ := he₂
      obtain ⟨a, _, rfl⟩ := Sym2.mem_map.mp hu
      obtain ⟨b, _, rfl⟩ := Sym2.mem_map.mp hv
      exact ⟨Sum.inl_ne_inr, by simp⟩
    · rw [Finset.mem_map] at he₁ he₂
      obtain ⟨e₁', _, rfl⟩ := he₁
      obtain ⟨e₂', _, rfl⟩ := he₂
      obtain ⟨a, _, rfl⟩ := Sym2.mem_map.mp hu
      obtain ⟨b, _, rfl⟩ := Sym2.mem_map.mp hv
      exact ⟨Sum.inr_ne_inl, by simp⟩
    · exact hR.2 he₁ he₂ hne hu hv
  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

/-- Additivity of the induced matching number over disjoint sums of finite graphs. -/
theorem inducedMatchingNum_sum [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).inducedMatchingNum = G.inducedMatchingNum + H.inducedMatchingNum := by
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM⟩ := (G ⊕g H).exists_isNInducedMatching_inducedMatchingNum
    obtain ⟨M₁, M₂, hM₁, hM₂, hcard⟩ := sum_isInducedMatching_decomp hM.isInducedMatching
    rw [← hM.card_eq, hcard]
    exact Nat.add_le_add hM₁.card_le_inducedMatchingNum hM₂.card_le_inducedMatchingNum
  · obtain ⟨M₁, hM₁⟩ := G.exists_isNInducedMatching_inducedMatchingNum
    obtain ⟨M₂, hM₂⟩ := H.exists_isNInducedMatching_inducedMatchingNum
    obtain ⟨M, hU, hcard⟩ := sum_isInducedMatching_union hM₁.isInducedMatching hM₂.isInducedMatching
    rw [← hM₁.card_eq, ← hM₂.card_eq, ← hcard]
    exact hU.card_le_inducedMatchingNum

/-- Taking the disjoint sum with an edgeless graph on an arbitrary vertex type preserves the
induced matching number. -/
@[simp]
theorem inducedMatchingNum_sum_bot [Finite V] (G : SimpleGraph V) (W : Type*) :
    (G ⊕g (⊥ : SimpleGraph W)).inducedMatchingNum = G.inducedMatchingNum := by
  have hle_bound : ∀ n ∈ {n | ∃ N : Finset (Sym2 (V ⊕ W)),
      (G ⊕g (⊥ : SimpleGraph W)).IsNInducedMatching n N}, n ≤ G.inducedMatchingNum := by
    rintro n ⟨N, hN, hn⟩
    obtain ⟨N₁, N₂, hN₁, hN₂, hcard⟩ := sum_isInducedMatching_decomp hN
    have hN₂0 : N₂ = ∅ := Finset.eq_empty_of_forall_notMem fun e he ↦ by
      have := hN₂.subset_edgeSet he
      simp at this
    rw [← hn, hcard, hN₂0, Finset.card_empty, Nat.add_zero]
    exact hN₁.card_le_inducedMatchingNum
  refine le_antisymm ?_ ?_
  · rw [inducedMatchingNum_def]
    exact csSup_le' hle_bound
  · obtain ⟨M₁, hM₁⟩ := G.exists_isNInducedMatching_inducedMatchingNum
    let M : Finset (Sym2 (V ⊕ W)) := M₁.map Function.Embedding.inl.sym2Map
    have hM : (G ⊕g (⊥ : SimpleGraph W)).IsInducedMatching (M : Set (Sym2 (V ⊕ W))) := by
      rw [Finset.coe_map]
      exact hM₁.isInducedMatching.of_embedding Embedding.sumInl
    have hbdd : BddAbove {n | ∃ N : Finset (Sym2 (V ⊕ W)),
        (G ⊕g (⊥ : SimpleGraph W)).IsNInducedMatching n N} :=
      ⟨G.inducedMatchingNum, hle_bound⟩
    rw [← hM₁.card_eq, inducedMatchingNum_def]
    exact le_csSup hbdd ⟨M, hM, Finset.card_map _⟩

/-- Taking the disjoint sum on the left with an edgeless graph on an arbitrary vertex type
preserves the induced matching number. -/
@[simp]
theorem inducedMatchingNum_bot_sum [Finite W] (V : Type*) (H : SimpleGraph W) :
    ((⊥ : SimpleGraph V) ⊕g H).inducedMatchingNum = H.inducedMatchingNum := by
  rw [(Iso.sumComm (G := (⊥ : SimpleGraph V)) (H := H)).inducedMatchingNum_eq,
    inducedMatchingNum_sum_bot]

/-- Deleting the closed union of neighborhoods `N(u) ∪ N(v)` of an edge `{u, v}` decreases the
induced matching number by at least `1`. -/
theorem succ_inducedMatchingNum_induce_compl_union_le [Finite V] {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) :
    (G.induce (G.neighborSet u ∪ G.neighborSet v)ᶜ).inducedMatchingNum + 1 ≤
      G.inducedMatchingNum := by
  classical
  let S : Set V := (G.neighborSet u ∪ G.neighborSet v)ᶜ
  obtain ⟨M₀, hM₀⟩ := (G.induce S).exists_isNInducedMatching_inducedMatchingNum
  let M' : Finset (Sym2 V) := M₀.map (Embedding.induce (G := G) S).toEmbedding.sym2Map
  have hM' : G.IsInducedMatching (M' : Set (Sym2 V)) := by
    rw [Finset.coe_map]
    exact hM₀.isInducedMatching.of_embedding (Embedding.induce (G := G) S)
  have hS_spec : ∀ w ∈ S, w ≠ u ∧ w ≠ v ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w := fun w hw ↦ by
    have hnu : ¬ G.Adj u w := fun hadj ↦ hw (Or.inl hadj)
    have hnv : ¬ G.Adj v w := fun hadj ↦ hw (Or.inr hadj)
    refine ⟨fun hwu ↦ hnv (hwu ▸ huv.symm), fun hwv ↦ hnu (hwv ▸ huv), hnu, hnv⟩
  have hM'_mem : ∀ e ∈ M', ∀ w ∈ e, w ∈ S := fun e he w hw ↦ by
    obtain ⟨e₀, _, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨x, _, rfl⟩ := Sym2.mem_map.mp hw
    exact x.2
  have huv_not_mem : s(u, v) ∉ M' := fun hmem ↦
    (hS_spec u (hM'_mem s(u, v) hmem u (Sym2.mem_mk_left u v))).1 rfl
  let M : Finset (Sym2 V) := insert s(u, v) M'
  have hM : G.IsInducedMatching (M : Set (Sym2 V)) := by
    refine ⟨?_, ?_⟩
    · intro e he
      rw [Finset.coe_insert, Set.mem_insert_iff] at he
      rcases he with rfl | he
      · exact huv
      · exact hM'.subset_edgeSet he
    · intro e₁ he₁ e₂ he₂ hne x hx y hy
      rw [Finset.coe_insert, Set.mem_insert_iff] at he₁ he₂
      rcases he₁ with rfl | he₁ <;> rcases he₂ with rfl | he₂
      · exact absurd rfl hne
      · have hyS := hS_spec y (hM'_mem e₂ he₂ y hy)
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact ⟨hyS.1.symm, hyS.2.2.1⟩
        · exact ⟨hyS.2.1.symm, hyS.2.2.2⟩
      · have hxS := hS_spec x (hM'_mem e₁ he₁ x hx)
        rcases Sym2.mem_iff.mp hy with rfl | rfl
        · exact ⟨hxS.1, fun hadj ↦ hxS.2.2.1 hadj.symm⟩
        · exact ⟨hxS.2.1, fun hadj ↦ hxS.2.2.2 hadj.symm⟩
      · exact hM'.2 he₁ he₂ hne hx hy
  have hcard : M.card = (G.induce S).inducedMatchingNum + 1 := by
    rw [Finset.card_insert_of_notMem huv_not_mem, Finset.card_map, hM₀.card_eq]
  exact hcard ▸ hM.card_le_inducedMatchingNum

/-- Leaf / closed-neighborhood deletion bound: if `u` is a leaf adjacent to `v`
(`G.neighborSet u = {v}`), then deleting `{v} ∪ N(v)` decreases the induced matching number by at
least `1`. -/
theorem succ_inducedMatchingNum_induce_compl_closedNeighbor_le [Finite V] {G : SimpleGraph V}
    {u v : V} (huv : G.Adj u v) (hleaf : G.neighborSet u = {v}) :
    (G.induce (insert v (G.neighborSet v))ᶜ).inducedMatchingNum + 1 ≤
      G.inducedMatchingNum := by
  rw [← Set.singleton_union, ← hleaf]
  exact succ_inducedMatchingNum_induce_compl_union_le huv

/-- Exact induced matching number of the `n`-vertex path graph:
`(pathGraph n).inducedMatchingNum = (n + 1) / 3`. -/
theorem inducedMatchingNum_pathGraph (n : ℕ) :
    (pathGraph n).inducedMatchingNum = (n + 1) / 3 := by
  classical
  refine le_antisymm ?_ ?_
  · rw [inducedMatchingNum_le_iff]
    intro M hM
    let bucket : Sym2 (Fin n) → ℕ :=
      Sym2.lift ⟨fun u v ↦ min u.val v.val / 3, fun u v ↦ by dsimp only; rw [min_comm]⟩
    have hsub : M.image bucket ⊆ Finset.range ((n + 1) / 3) := by
      intro k hk
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hk
      rw [Finset.mem_range]
      induction e using Sym2.ind with
      | _ u v =>
        have huv : (pathGraph n).Adj u v := hM.subset_edgeSet he
        rw [pathGraph_adj] at huv
        change min u.val v.val / 3 < (n + 1) / 3
        omega
    have hinj : (M : Set (Sym2 (Fin n))).InjOn bucket := by
      intro e₁ he₁ e₂ he₂ heq
      by_contra hne
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          have h1 : (pathGraph n).Adj u₁ v₁ := hM.subset_edgeSet he₁
          have h2 : (pathGraph n).Adj u₂ v₂ := hM.subset_edgeSet he₂
          rw [pathGraph_adj] at h1 h2
          let a₁ := min u₁.val v₁.val
          let a₂ := min u₂.val v₂.val
          let x₁ : Fin n := ⟨a₁, by omega⟩
          let y₁ : Fin n := ⟨a₁ + 1, by omega⟩
          let x₂ : Fin n := ⟨a₂, by omega⟩
          let y₂ : Fin n := ⟨a₂ + 1, by omega⟩
          have hx₁ : x₁ ∈ s(u₁, v₁) := by
            rcases h1 with h1 | h1
            · exact Sym2.mem_iff.mpr (Or.inl (Fin.ext (by simp [a₁, x₁]; omega)))
            · exact Sym2.mem_iff.mpr (Or.inr (Fin.ext (by simp [a₁, x₁]; omega)))
          have hy₁ : y₁ ∈ s(u₁, v₁) := by
            rcases h1 with h1 | h1
            · exact Sym2.mem_iff.mpr (Or.inr (Fin.ext (by simp [a₁, y₁]; omega)))
            · exact Sym2.mem_iff.mpr (Or.inl (Fin.ext (by simp [a₁, y₁]; omega)))
          have hx₂ : x₂ ∈ s(u₂, v₂) := by
            rcases h2 with h2 | h2
            · exact Sym2.mem_iff.mpr (Or.inl (Fin.ext (by simp [a₂, x₂]; omega)))
            · exact Sym2.mem_iff.mpr (Or.inr (Fin.ext (by simp [a₂, x₂]; omega)))
          have hy₂ : y₂ ∈ s(u₂, v₂) := by
            rcases h2 with h2 | h2
            · exact Sym2.mem_iff.mpr (Or.inr (Fin.ext (by simp [a₂, y₂]; omega)))
            · exact Sym2.mem_iff.mpr (Or.inl (Fin.ext (by simp [a₂, y₂]; omega)))
          obtain ⟨hne_xx, _⟩ := hM.2 he₁ he₂ hne hx₁ hx₂
          obtain ⟨hne_yx, hnadj_yx⟩ := hM.2 he₁ he₂ hne hy₁ hx₂
          obtain ⟨hne_xy, hnadj_xy⟩ := hM.2 he₁ he₂ hne hx₁ hy₂
          have ha_xx : a₁ ≠ a₂ := fun h ↦ hne_xx (Fin.ext h)
          have ha_yx : a₁ + 1 ≠ a₂ := fun h ↦ hne_yx (Fin.ext h)
          have ha_xy : a₁ ≠ a₂ + 1 := fun h ↦ hne_xy (Fin.ext h)
          have hadj_yx : a₁ + 2 ≠ a₂ := fun h ↦
            hnadj_yx (pathGraph_adj.mpr (Or.inl (by simp [y₁, x₂, h])))
          have hadj_xy : a₂ + 2 ≠ a₁ := fun h ↦
            hnadj_xy (pathGraph_adj.mpr (Or.inr (by simp [x₁, y₂, h])))
          change a₁ / 3 = a₂ / 3 at heq
          omega
    calc M.card
        = (M.image bucket).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range ((n + 1) / 3)).card := Finset.card_le_card hsub
      _ = (n + 1) / 3 := Finset.card_range _
  · let f : Fin ((n + 1) / 3) → Sym2 (Fin n) := fun i ↦
      s(⟨3 * i.val, by omega⟩, ⟨3 * i.val + 1, by omega⟩)
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      dsimp only [f] at hij
      rw [Sym2.eq_iff] at hij
      rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.ext (by have := congrArg Fin.val h1; dsimp at this; omega)
      · exfalso
        have hv1 := congrArg Fin.val h1
        have hv2 := congrArg Fin.val h2
        dsimp at hv1 hv2
        omega
    let M : Finset (Sym2 (Fin n)) := Finset.univ.image f
    have hM : (pathGraph n).IsInducedMatching (M : Set (Sym2 (Fin n))) := by
      refine ⟨?_, ?_⟩
      · intro e he
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
        exact pathGraph_adj.mpr (Or.inl rfl)
      · intro e₁ he₁ e₂ he₂ hne u hu v hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₁)
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₂)
        have hij : i ≠ j := fun h ↦ hne (congrArg f h)
        dsimp only [f] at hu hv
        rw [Sym2.mem_iff] at hu hv
        have hgap : u.val + 1 < v.val ∨ v.val + 1 < u.val := by
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
            dsimp <;> have := Fin.val_ne_of_ne hij <;> omega
        refine ⟨fun h ↦ by subst h; omega, fun hadj ↦ ?_⟩
        rw [pathGraph_adj] at hadj
        omega
    have hcard : M.card = (n + 1) / 3 := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    exact hcard ▸ hM.card_le_inducedMatchingNum

end SumDeletionAndPath

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The `4`-vertex path `P₄` has induced matching number `1`. -/
theorem inducedMatchingNum_pathGraph_four : (pathGraph 4).inducedMatchingNum = 1 := by
  rw [inducedMatchingNum_pathGraph]

/-- The `5`-vertex path `P₅` has induced matching number `2`. -/
theorem inducedMatchingNum_pathGraph_five : (pathGraph 5).inducedMatchingNum = 2 := by
  rw [inducedMatchingNum_pathGraph]

/-- The `4`-cycle `C₄` has induced matching number `1`. -/
theorem inducedMatchingNum_cycleGraph_four : (cycleGraph 4).inducedMatchingNum = 1 := by
  refine le_antisymm ?_ ?_
  · rw [inducedMatchingNum_le_iff]
    intro M hM
    by_contra! hgt
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp hgt
    have h2 : (cycleGraph 4).IsInducedMatching {e₁, e₂} := hM.mono_subset fun e he ↦ by
      rcases Set.mem_insert_iff.mp he with rfl | he
      · exact he₁
      · exact (Set.mem_singleton_iff.mp he) ▸ he₂
    obtain ⟨a, b, c, d, hab_ne, hac_ne, had_ne, hbc_ne, hbd_ne, hcd_ne,
      _, _, hac, had, _, _⟩ := exists_isInducedMatching_card_two_iff.mp ⟨e₁, e₂, hne, h2⟩
    have huniv : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      have h1 : c ∉ ({d} : Finset (Fin 4)) := by simp [hcd_ne]
      have h2' : b ∉ ({c, d} : Finset (Fin 4)) := by simp [hbc_ne, hbd_ne]
      have h3 : a ∉ ({b, c, d} : Finset (Fin 4)) := by simp [hab_ne, hac_ne, had_ne]
      rw [Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h2',
        Finset.card_insert_of_notMem h1, Finset.card_singleton]
      exact (Fintype.card_fin 4).symm
    have hsub : (cycleGraph 4).neighborFinset a ⊆ {b} := by
      intro x hx
      rw [mem_neighborFinset] at hx
      have hx' : x ∈ ({a, b, c, d} : Finset (Fin 4)) := huniv ▸ Finset.mem_univ x
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with rfl | rfl | rfl | rfl
      · exact absurd hx ((cycleGraph 4).irrefl)
      · exact Finset.mem_singleton_self _
      · exact absurd hx hac
      · exact absurd hx had
    have hdeg := Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree, cycleGraph_degree_three_le, Finset.card_singleton] at hdeg
    omega
  · have hM : (cycleGraph 4).IsInducedMatching
        (({s((0 : Fin 4), (1 : Fin 4))} : Finset (Sym2 (Fin 4))) : Set (Sym2 (Fin 4))) := by
      simpa [isInducedMatching_singleton_iff] using (by decide : (cycleGraph 4).Adj 0 1)
    simpa using hM.card_le_inducedMatchingNum

/-- Non-vacuity witness: there exists a finite graph on a nontrivial vertex type with positive
induced matching number. -/
theorem exists_nontrivial_inducedMatchingNum_pos :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V), 0 < G.inducedMatchingNum :=
  ⟨Fin 5, inferInstance, pathGraph 5, by simp [inducedMatchingNum_pathGraph_five]⟩

/-- Zero witness on a nontrivial vertex type: the edgeless graph on `Fin 2` has induced matching
number `0`. -/
theorem exists_nontrivial_inducedMatchingNum_eq_zero :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V), G.inducedMatchingNum = 0 :=
  ⟨Fin 2, inferInstance, ⊥, inducedMatchingNum_bot⟩

end Witnesses

end SimpleGraph
