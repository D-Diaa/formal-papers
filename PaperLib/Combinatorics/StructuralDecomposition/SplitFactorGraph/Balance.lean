module

public import PaperLib.Combinatorics.StructuralDecomposition.SplitFactorGraph.CycleBound
public import PaperLib.Combinatorics.StructuralDecomposition.SplitFactorGraph.Defs

/-!
# Split-Graph Balance, Swing Vertices, Active Indecomposability, and Factor-Graph Cycles

Balanced split partitions, swing vertices, active split graphs, universal vertices, Tyshkevich
indecomposability from connected factor graphs, and induced-cycle bounds on `splitFactorGraph` on
canonical `SimpleGraph` carriers:

1. **Balanced split graphs and swing vertices**: `SimpleGraph.IsSplitBalanced`,
   `SimpleGraph.swingVertices`, `SimpleGraph.subsingleton_inter_clique_indep`,
   `SimpleGraph.IsSplit.cliqueNum_add_indepNum_eq_or_eq`,
   `SimpleGraph.IsSplitPartition.isSplitBalanced_iff`,
   `SimpleGraph.IsSplit.isSplitBalanced_iff_existsUnique_isSplitPartition`,
   `SimpleGraph.IsSplitPartition.not_isSplitBalanced_iff_ncard_add_one`,
   `SimpleGraph.IsSplit.isSplitBalanced_iff_swingVertices_eq_empty`,
   `SimpleGraph.IsSplitPartition.exists_swing_mem_indep_of_ncard_lt_cliqueNum`,
   `SimpleGraph.IsSplitPartition.exists_not_adj_indep_of_ncard_lt_indepNum`, and
   `SimpleGraph.isSplitBalanced_of_union_neighborSet_eq_of_forall_not_isolated`.
2. **Active split graphs and Tyshkevich indecomposability**:
   `SimpleGraph.IsSplitPartition.not_isActiveVertex_of_clique_disjoint_indep`,
   `SimpleGraph.IsSplitPartition.not_isActiveVertex_of_mem_swingVertices`,
   `SimpleGraph.IsSplit.isSplitBalanced_of_isActiveGraph`,
   `IsSplitPartition.isUniversalVertex_of_not_isActiveVertex_of_complete_splitFactorGraph`,
   `IsSplitPartition.isActiveGraph_of_isSplitBalanced_of_complete_splitFactorGraph_of_no_universal`,
   and `SimpleGraph.IsSplitPartition.isTyshkevichIndecomposable_of_isActiveGraph_of_connected`.
3. **Incomparability-graph cycle bound for `splitFactorGraph`**:
   `SimpleGraph.splitFactorGraph_eq_incomparabilityGraph`,
   `SimpleGraph.not_hasInducedCycle_splitFactorGraph_of_five_le`,
   `SimpleGraph.eq_three_or_four_of_hasInducedCycle_splitFactorGraph`, and
   `SimpleGraph.length_eq_three_or_four_of_isCycle_isChordless_splitFactorGraph`.
4. **Concrete `[Nontrivial]` witnesses on `Fin 4`**:
   `SimpleGraph.isSplitBalanced_pathGraph_four`,
   `SimpleGraph.connected_splitFactorGraph_pathGraph_four`,
   `SimpleGraph.not_isSplitBalanced_diamondGraph`, and
   `SimpleGraph.not_connected_splitFactorGraph_diamondGraph`.

## Main declarations

- `SimpleGraph.IsSplitBalanced`, `SimpleGraph.swingVertices`,
  `SimpleGraph.subsingleton_inter_clique_indep`, `SimpleGraph.ncard_inter_clique_indep_le_one`,
  `SimpleGraph.IsSplitPartition.ncard_le_cliqueNum`,
  `SimpleGraph.IsSplitPartition.ncard_le_indepNum`,
  `SimpleGraph.IsSplit.cliqueNum_add_indepNum_eq_or_eq`,
  `SimpleGraph.IsSplitPartition.isSplitBalanced_iff`,
  `SimpleGraph.IsSplit.isSplitBalanced_iff_existsUnique_isSplitPartition`,
  `SimpleGraph.IsSplitPartition.not_isSplitBalanced_iff_ncard_add_one`,
  `SimpleGraph.IsSplit.isSplitBalanced_iff_swingVertices_eq_empty`,
  `SimpleGraph.IsSplitPartition.exists_swing_mem_indep_of_ncard_lt_cliqueNum`,
  `SimpleGraph.IsSplitPartition.exists_swing_mem_indep_degree_of_ncard_lt_cliqueNum`,
  `SimpleGraph.IsSplitPartition.exists_not_adj_indep_of_ncard_lt_indepNum`,
  `SimpleGraph.isSplitBalanced_of_union_neighborSet_eq_of_forall_not_isolated`
- `SimpleGraph.IsSplitPartition.not_isActiveVertex_of_clique_disjoint_indep`,
  `SimpleGraph.IsSplitPartition.not_isActiveVertex_of_mem_swingVertices`,
  `SimpleGraph.IsSplit.isSplitBalanced_of_isActiveGraph`,
  `IsSplitPartition.isUniversalVertex_of_not_isActiveVertex_of_complete_splitFactorGraph`,
  `IsSplitPartition.isActiveGraph_of_isSplitBalanced_of_complete_splitFactorGraph_of_no_universal`,
  `SimpleGraph.IsSplitPartition.isTyshkevichIndecomposable_of_isActiveGraph_of_connected`
- `SimpleGraph.splitFactorGraph_eq_incomparabilityGraph`,
  `SimpleGraph.not_hasInducedCycle_splitFactorGraph_of_five_le`,
  `SimpleGraph.eq_three_or_four_of_hasInducedCycle_splitFactorGraph`,
  `SimpleGraph.length_eq_three_or_four_of_isCycle_isChordless_splitFactorGraph`
- `SimpleGraph.isSplitBalanced_pathGraph_four`,
  `SimpleGraph.connected_splitFactorGraph_pathGraph_four`,
  `SimpleGraph.not_isSplitBalanced_diamondGraph`,
  `SimpleGraph.not_connected_splitFactorGraph_diamondGraph`
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Balanced split graphs and swing vertices -/

section Balance

variable {V : Type*} {G : SimpleGraph V}

/-- A simple graph `G` is *split-balanced* if it admits a split partition `(K, I)` in which
`K.ncard = G.cliqueNum` and `I.ncard = G.indepNum`. -/
def IsSplitBalanced (G : SimpleGraph V) : Prop :=
  ∃ K I : Set V, G.IsSplitPartition K I ∧ K.ncard = G.cliqueNum ∧ I.ncard = G.indepNum

/-- Definitional expansion of `SimpleGraph.IsSplitBalanced`. -/
lemma isSplitBalanced_def (G : SimpleGraph V) :
    G.IsSplitBalanced =
      (∃ K I : Set V, G.IsSplitPartition K I ∧ K.ncard = G.cliqueNum ∧ I.ncard = G.indepNum) :=
  rfl

-- `@[simp]` omitted on `isSplitBalanced_iff` so `isSplitBalanced_compl_iff` stays in `simpNF`.
/-- Logical characterization of `SimpleGraph.IsSplitBalanced`. -/
@[grind =]
theorem isSplitBalanced_iff :
    G.IsSplitBalanced ↔
      ∃ K I : Set V, G.IsSplitPartition K I ∧ K.ncard = G.cliqueNum ∧ I.ncard = G.indepNum :=
  Iff.rfl

/-- Complementing a split-balanced graph preserves `SimpleGraph.IsSplitBalanced`. -/
theorem IsSplitBalanced.compl (h : G.IsSplitBalanced) : Gᶜ.IsSplitBalanced := by
  rcases h with ⟨K, I, hKI, hK, hI⟩
  exact ⟨I, K, hKI.compl, by simpa only [cliqueNum_compl] using hI,
    by simpa only [indepNum_compl] using hK⟩

/-- `Gᶜ` is split-balanced if and only if `G` is split-balanced. -/
@[simp]
theorem isSplitBalanced_compl_iff : Gᶜ.IsSplitBalanced ↔ G.IsSplitBalanced :=
  ⟨fun h ↦ compl_compl G ▸ h.compl, IsSplitBalanced.compl⟩

/-- Every split-balanced graph is a split graph. -/
theorem IsSplitBalanced.isSplit (h : G.IsSplitBalanced) : G.IsSplit :=
  let ⟨K, I, hKI, _⟩ := h; ⟨K, I, hKI⟩

/-- The set of *swing vertices* of `G`: vertices belonging to the clique part `K` of some split
partition `(K, I)` and to the independent part `I'` of some split partition `(K', I')`. -/
def swingVertices (G : SimpleGraph V) : Set V :=
  {w | ∃ K I K' I' : Set V,
    G.IsSplitPartition K I ∧ G.IsSplitPartition K' I' ∧ w ∈ K ∧ w ∈ I'}

/-- Definitional expansion of `SimpleGraph.swingVertices`. -/
lemma swingVertices_def (G : SimpleGraph V) :
    G.swingVertices =
      {w | ∃ K I K' I' : Set V,
        G.IsSplitPartition K I ∧ G.IsSplitPartition K' I' ∧ w ∈ K ∧ w ∈ I'} := rfl

/-- Membership characterization of `SimpleGraph.swingVertices`. -/
@[simp, grind =]
theorem mem_swingVertices_iff {w : V} :
    w ∈ G.swingVertices ↔
      ∃ K I K' I' : Set V,
        G.IsSplitPartition K I ∧ G.IsSplitPartition K' I' ∧ w ∈ K ∧ w ∈ I' := Iff.rfl

/-- Complementing `G` preserves `SimpleGraph.swingVertices`. -/
@[simp]
theorem swingVertices_compl : Gᶜ.swingVertices = G.swingVertices := by
  ext w
  simp only [mem_swingVertices_iff, isSplitPartition_compl_iff]
  constructor
  · rintro ⟨K, I, K', I', hKI, hK'I', hwK, hwI'⟩
    exact ⟨I', K', I, K, hK'I', hKI, hwI', hwK⟩
  · rintro ⟨K, I, K', I', hKI, hK'I', hwK, hwI'⟩
    exact ⟨I', K', I, K, hK'I', hKI, hwI', hwK⟩

/-- Any clique `K` and independent set `I` in `G` intersect in at most one vertex. -/
theorem subsingleton_inter_clique_indep {K I : Set V}
    (hK : G.IsClique K) (hI : G.IsIndepSet I) : (K ∩ I).Subsingleton := by
  intro x hx y hy
  by_contra hne
  exact hI hx.2 hy.2 hne (hK hx.1 hy.1 hne)

/-- The intersection of any clique `K` and independent set `I` in `G` has cardinality at most
`1`. -/
theorem ncard_inter_clique_indep_le_one {K I : Set V}
    (hK : G.IsClique K) (hI : G.IsIndepSet I) : (K ∩ I).ncard ≤ 1 := by
  rcases (subsingleton_inter_clique_indep hK hI).eq_empty_or_singleton with h | ⟨x, h⟩ <;>
    simp [h]

/-- In any split partition `(K, I)` of a finite graph `G`, `K.ncard ≤ G.cliqueNum`. -/
theorem IsSplitPartition.ncard_le_cliqueNum [Finite V] {K I : Set V}
    (hKI : G.IsSplitPartition K I) : K.ncard ≤ G.cliqueNum := by
  have hfin : K.Finite := K.toFinite
  have hcl : G.IsClique (hfin.toFinset : Set V) := by
    simpa only [Set.Finite.coe_toFinset] using hKI.isClique
  simpa only [Set.ncard_eq_toFinset_card K hfin] using hcl.card_le_cliqueNum

/-- In any split partition `(K, I)` of a finite graph `G`, `I.ncard ≤ G.indepNum`. -/
theorem IsSplitPartition.ncard_le_indepNum [Finite V] {K I : Set V}
    (hKI : G.IsSplitPartition K I) : I.ncard ≤ G.indepNum := by
  simpa only [cliqueNum_compl] using hKI.compl.ncard_le_cliqueNum

private lemma IsSplitPartition.ncard_add_ncard [Fintype V] {K I : Set V}
    (hKI : G.IsSplitPartition K I) : K.ncard + I.ncard = Fintype.card V := by
  rw [hKI.eq_compl_right, Set.ncard_add_ncard_compl K, Nat.card_eq_fintype_card]

/-- For any finite split graph `G`, `G.cliqueNum + G.indepNum` equals either `Fintype.card V` or
`Fintype.card V + 1`. -/
theorem IsSplit.cliqueNum_add_indepNum_eq_or_eq [Fintype V] (hG : G.IsSplit) :
    G.cliqueNum + G.indepNum = Fintype.card V ∨
      G.cliqueNum + G.indepNum = Fintype.card V + 1 := by
  classical
  rcases hG with ⟨K, I, hKI⟩
  obtain ⟨K', hK'⟩ := G.exists_isNClique_cliqueNum
  obtain ⟨I', hI'⟩ := G.exists_isNIndepSet_indepNum
  have hlo : Fintype.card V ≤ G.cliqueNum + G.indepNum := by
    rw [← hKI.ncard_add_ncard]
    exact Nat.add_le_add hKI.ncard_le_cliqueNum hKI.ncard_le_indepNum
  have hinter : (K' ∩ I').card ≤ 1 := by
    rw [← Set.ncard_coe_finset (K' ∩ I'), Finset.coe_inter]
    exact ncard_inter_clique_indep_le_one hK'.isClique hI'.isIndepSet
  have hunion : (K' ∪ I').card ≤ Fintype.card V := Finset.card_le_univ _
  have hsum : K'.card + I'.card = (K' ∩ I').card + (K' ∪ I').card :=
    (Finset.card_inter_add_card_union K' I').symm
  rw [hK'.card_eq, hI'.card_eq] at hsum
  omega

/-- For any split partition `(K, I)` of a finite graph `G`, `G` is split-balanced if and only if
`K.ncard = G.cliqueNum` and `I.ncard = G.indepNum`. -/
theorem IsSplitPartition.isSplitBalanced_iff [Finite V] {K I : Set V}
    (hKI : G.IsSplitPartition K I) :
    G.IsSplitBalanced ↔ K.ncard = G.cliqueNum ∧ I.ncard = G.indepNum := by
  cases nonempty_fintype V
  refine ⟨?_, fun ⟨hK, hI⟩ ↦ ⟨K, I, hKI, hK, hI⟩⟩
  rintro ⟨K', I', hK'I', hK', hI'⟩
  have hsum : K.ncard + I.ncard = G.cliqueNum + G.indepNum := by
    rw [hKI.ncard_add_ncard, ← hK', ← hI', hK'I'.ncard_add_ncard]
  have hKle := hKI.ncard_le_cliqueNum
  have hIle := hKI.ncard_le_indepNum
  omega

/-- For any split partition `(K, I)` of a finite graph `G`, `G` fails to be split-balanced if and
only if either `K.ncard + 1 = G.cliqueNum` with `I.ncard = G.indepNum`, or
`K.ncard = G.cliqueNum` with `I.ncard + 1 = G.indepNum`. -/
theorem IsSplitPartition.not_isSplitBalanced_iff_ncard_add_one [Finite V] {K I : Set V}
    (hKI : G.IsSplitPartition K I) :
    ¬ G.IsSplitBalanced ↔
      (K.ncard + 1 = G.cliqueNum ∧ I.ncard = G.indepNum) ∨
        (K.ncard = G.cliqueNum ∧ I.ncard + 1 = G.indepNum) := by
  cases nonempty_fintype V
  rw [hKI.isSplitBalanced_iff]
  have hsum := hKI.ncard_add_ncard
  have hKle := hKI.ncard_le_cliqueNum
  have hIle := hKI.ncard_le_indepNum
  rcases IsSplit.cliqueNum_add_indepNum_eq_or_eq ⟨K, I, hKI⟩ with h | h <;> omega

/-- If `K.ncard < G.cliqueNum` in a split partition `(K, I)` of a finite graph `G`, then there
exists a swing vertex `w ∈ I` whose neighborhood in `G` is `K` and has size `G.cliqueNum - 1`. -/
theorem IsSplitPartition.exists_swing_mem_indep_of_ncard_lt_cliqueNum [Finite V] {K I : Set V}
    (hKI : G.IsSplitPartition K I) (hlt : K.ncard < G.cliqueNum) :
    ∃ w ∈ I, w ∈ G.swingVertices ∧ G.neighborSet w = K ∧
      (G.neighborSet w).ncard = G.cliqueNum - 1 := by
  classical
  obtain ⟨K', hK'⟩ := G.exists_isNClique_cliqueNum
  have hinter_ne : ((K' : Set V) ∩ I).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : (K' : Set V) ⊆ K := fun x hx ↦
      (hKI.mem_or_mem x).resolve_right fun hxI ↦
        Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hx, hxI⟩
    have hle : (K' : Set V).ncard ≤ K.ncard := Set.ncard_le_ncard hsub
    rw [Set.ncard_coe_finset, hK'.card_eq] at hle
    omega
  obtain ⟨w, hwK', hwI⟩ := hinter_ne
  have hinter_eq : (K' : Set V) ∩ I = {w} :=
    (subsingleton_inter_clique_indep hK'.isClique hKI.isIndepSet).eq_singleton_of_mem ⟨hwK', hwI⟩
  have hsubK : (K' : Set V) \ {w} ⊆ K := fun x hx ↦
    (hKI.mem_or_mem x).resolve_right fun hxI ↦
      hx.2 (hinter_eq.subset ⟨hx.1, hxI⟩)
  have hdiff_ncard : ((K' : Set V) \ {w}).ncard = G.cliqueNum - 1 := by
    rw [Set.ncard_sdiff_singleton_of_mem hwK', Set.ncard_coe_finset, hK'.card_eq]
  have hle_K : ((K' : Set V) \ {w}).ncard ≤ K.ncard := Set.ncard_le_ncard hsubK
  have hK_eq_sub : (K' : Set V) \ {w} = K := Set.eq_of_subset_of_ncard_le hsubK (by omega)
  have hK'_eq : (K' : Set V) = insert w K := by
    rw [← hK_eq_sub, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hwK']
  have hN_eq : G.neighborSet w = K := by
    ext v
    simp only [mem_neighborSet]
    constructor
    · intro hadj
      exact (hKI.mem_or_mem v).resolve_right fun hvI ↦ hKI.isIndepSet hwI hvI hadj.ne hadj
    · intro hvK
      have hvK' : v ∈ (K' : Set V) := hK'_eq ▸ Or.inr hvK
      have hne : w ≠ v := fun heq ↦ Set.disjoint_left.mp hKI.disjoint (heq ▸ hvK) hwI
      exact hK'.isClique hwK' hvK' hne
  have hpart' : G.IsSplitPartition (insert w K) (I \ {w}) := by
    refine isSplitPartition_iff.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [Set.disjoint_insert_left]
      exact ⟨fun h ↦ h.2 rfl, hKI.disjoint.mono_right Set.sdiff_subset⟩
    · refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
      by_cases hv : v = w
      · exact Or.inl (hv ▸ Set.mem_insert w K)
      · rcases hKI.mem_or_mem v with hvK | hvI
        · exact Or.inl (Or.inr hvK)
        · exact Or.inr ⟨hvI, hv⟩
    · exact hK'_eq ▸ hK'.isClique
    · exact hKI.isIndepSet.mono Set.sdiff_subset
  refine ⟨w, hwI, ⟨insert w K, I \ {w}, K, I, hpart', hKI, Or.inl rfl, hwI⟩, hN_eq, ?_⟩
  rw [hN_eq, ← hK_eq_sub, hdiff_ncard]

/-- Degree form of `SimpleGraph.IsSplitPartition.exists_swing_mem_indep_of_ncard_lt_cliqueNum`
for `[Fintype V]` and `[DecidableRel G.Adj]`. -/
theorem IsSplitPartition.exists_swing_mem_indep_degree_of_ncard_lt_cliqueNum [Fintype V]
    [DecidableRel G.Adj] {K I : Set V} (hKI : G.IsSplitPartition K I)
    (hlt : K.ncard < G.cliqueNum) :
    ∃ w ∈ I, w ∈ G.swingVertices ∧ G.neighborSet w = K ∧ G.degree w = G.cliqueNum - 1 := by
  obtain ⟨w, hwI, hwsw, hN, hcard⟩ := hKI.exists_swing_mem_indep_of_ncard_lt_cliqueNum hlt
  exact ⟨w, hwI, hwsw, hN, by simpa only [← ncard_neighborSet] using hcard⟩

/-- If `I.ncard < G.indepNum` in a split partition `(K, I)` of a finite graph `G`, then some
vertex `x ∈ K` has no neighbors in `I`. -/
theorem IsSplitPartition.exists_not_adj_indep_of_ncard_lt_indepNum [Finite V] {K I : Set V}
    (hKI : G.IsSplitPartition K I) (hlt : I.ncard < G.indepNum) :
    ∃ x ∈ K, ∀ v ∈ I, ¬ G.Adj x v := by
  obtain ⟨x, hxK, _, hN, _⟩ := hKI.compl.exists_swing_mem_indep_of_ncard_lt_cliqueNum
    (by simpa only [cliqueNum_compl] using hlt)
  refine ⟨x, hxK, fun v hvI hadj ↦ ?_⟩
  rw [← hN, mem_neighborSet] at hvI
  exact hvI.2 hadj

/-- A finite split graph `G` is split-balanced if and only if it admits a unique split partition
`(K, I)`. -/
theorem IsSplit.isSplitBalanced_iff_existsUnique_isSplitPartition [Finite V] (hG : G.IsSplit) :
    G.IsSplitBalanced ↔ ∃! p : Set V × Set V, G.IsSplitPartition p.1 p.2 := by
  constructor
  · intro hbal
    rcases hG with ⟨K, I, hKI⟩
    refine ⟨(K, I), hKI, ?_⟩
    rintro ⟨K', I'⟩ hK'I'
    dsimp only at hK'I'
    have hbal1 := hKI.isSplitBalanced_iff.mp hbal
    have hbal2 := hK'I'.isSplitBalanced_iff.mp hbal
    suffices hK_eq : K' = K by
      ext1 <;> [exact hK_eq; exact hK'I'.eq_compl_right.trans (hK_eq ▸ hKI.eq_compl_right.symm)]
    by_contra hne
    have hdiff_ne : (K' \ K).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
      exact hne (Set.eq_of_subset_of_ncard_le hemp (by omega))
    obtain ⟨w, hwK', hwnK⟩ := hdiff_ne
    have hwI : w ∈ I := (hKI.mem_or_mem w).resolve_left hwnK
    have hinter1 : K' ∩ I = {w} :=
      (subsingleton_inter_clique_indep hK'I'.isClique hKI.isIndepSet).eq_singleton_of_mem
        ⟨hwK', hwI⟩
    have hK'diff : K' \ K = {w} := by rwa [Set.sdiff_eq, ← hKI.eq_compl_right]
    have hcard1 : (K' ∩ K).ncard + (K' \ K).ncard = K'.ncard :=
      Set.ncard_inter_add_ncard_sdiff_eq_ncard K' K
    have hcard2 : (K ∩ K').ncard + (K \ K').ncard = K.ncard :=
      Set.ncard_inter_add_ncard_sdiff_eq_ncard K K'
    rw [hK'diff, Set.ncard_singleton] at hcard1
    rw [Set.inter_comm] at hcard2
    have hKdiff_ncard : (K \ K').ncard = 1 := by omega
    obtain ⟨u, hu_eq⟩ := Set.ncard_eq_one.mp hKdiff_ncard
    have hu_mem : u ∈ K \ K' := by rw [hu_eq]; exact Set.mem_singleton u
    have huK : u ∈ K := hu_mem.1
    have huI' : u ∈ I' := (hK'I'.mem_or_mem u).resolve_left hu_mem.2
    by_cases hadj : G.Adj w u
    · have hcl : G.IsClique (insert w K) := by
        refine hKI.isClique.insert fun x hx hne ↦ ?_
        by_cases hxu : x = u
        · exact hxu ▸ hadj
        · have hxK' : x ∈ K' := by
            by_contra hxnK'
            exact hxu (by rw [← Set.mem_singleton_iff, ← hu_eq]; exact ⟨hx, hxnK'⟩)
          exact hK'I'.isClique hwK' hxK' hne
      have hfin : (insert w K).Finite := (insert w K).toFinite
      have hcl' : G.IsClique (hfin.toFinset : Set V) := by
        simpa only [Set.Finite.coe_toFinset] using hcl
      have hle : (insert w K).ncard ≤ G.cliqueNum := by
        simpa only [Set.ncard_eq_toFinset_card _ hfin] using hcl'.card_le_cliqueNum
      rw [Set.ncard_insert_of_notMem hwnK] at hle
      omega
    · have hind : G.IsIndepSet (insert u I) := by
        intro x hx y hy hne hadj_xy
        rcases hx with rfl | hxI <;> rcases hy with rfl | hyI
        · exact hne rfl
        · by_cases hyw : y = w
          · exact hadj (hyw ▸ hadj_xy.symm)
          · have hyI' : y ∈ I' := by
              have hynK : y ∉ K := Set.disjoint_right.mp hKI.disjoint hyI
              have hynK' : y ∉ K' := fun hyK' ↦
                hyw (by rw [← Set.mem_singleton_iff, ← hK'diff]; exact ⟨hyK', hynK⟩)
              exact (hK'I'.mem_or_mem y).resolve_left hynK'
            exact hK'I'.isIndepSet huI' hyI' hne hadj_xy
        · by_cases hxw : x = w
          · exact hadj (hxw ▸ hadj_xy)
          · have hxI' : x ∈ I' := by
              have hxnK : x ∉ K := Set.disjoint_right.mp hKI.disjoint hxI
              have hxnK' : x ∉ K' := fun hxK' ↦
                hxw (by rw [← Set.mem_singleton_iff, ← hK'diff]; exact ⟨hxK', hxnK⟩)
              exact (hK'I'.mem_or_mem x).resolve_left hxnK'
            exact hK'I'.isIndepSet hxI' huI' hne hadj_xy
        · exact hKI.isIndepSet hxI hyI hne hadj_xy
      have hfin : (insert u I).Finite := (insert u I).toFinite
      have hind' : G.IsIndepSet (hfin.toFinset : Set V) := by
        simpa only [Set.Finite.coe_toFinset] using hind
      have hle : (insert u I).ncard ≤ G.indepNum := by
        simpa only [Set.ncard_eq_toFinset_card _ hfin] using hind'.card_le_indepNum
      rw [Set.ncard_insert_of_notMem (Set.disjoint_left.mp hKI.disjoint huK)] at hle
      omega
  · rintro ⟨⟨K, I⟩, hKI, huniq⟩
    dsimp only at hKI huniq
    by_contra hnot
    rcases hKI.not_isSplitBalanced_iff_ncard_add_one.mp hnot with ⟨hK, _⟩ | ⟨_, hI⟩
    · obtain ⟨w, hwI, _, hN, _⟩ := hKI.exists_swing_mem_indep_of_ncard_lt_cliqueNum (by omega)
      have hpart' : G.IsSplitPartition (insert w K) (I \ {w}) := by
        refine isSplitPartition_iff.mpr ⟨?_, ?_, ?_, ?_⟩
        · rw [Set.disjoint_insert_left]
          exact ⟨fun h ↦ h.2 rfl, hKI.disjoint.mono_right Set.sdiff_subset⟩
        · refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
          by_cases hv : v = w
          · exact Or.inl (hv ▸ Set.mem_insert w K)
          · rcases hKI.mem_or_mem v with hvK | hvI
            · exact Or.inl (Or.inr hvK)
            · exact Or.inr ⟨hvI, hv⟩
        · exact hKI.isClique.insert fun x hx _ ↦ (mem_neighborSet G w x).mp (hN.symm ▸ hx)
        · exact hKI.isIndepSet.mono Set.sdiff_subset
      have heq : (insert w K, I \ {w}) = (K, I) := huniq _ hpart'
      have hKeq : insert w K = K := congrArg Prod.fst heq
      have hwK : w ∈ K := hKeq ▸ Set.mem_insert w K
      exact Set.disjoint_left.mp hKI.disjoint hwK hwI
    · obtain ⟨x, hxK, hdisj⟩ := hKI.exists_not_adj_indep_of_ncard_lt_indepNum (by omega)
      have hpart' : G.IsSplitPartition (K \ {x}) (insert x I) := by
        refine isSplitPartition_iff.mpr ⟨?_, ?_, ?_, ?_⟩
        · rw [Set.disjoint_insert_right]
          exact ⟨fun h ↦ h.2 rfl, hKI.disjoint.mono_left Set.sdiff_subset⟩
        · refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
          by_cases hv : v = x
          · exact Or.inr (hv ▸ Set.mem_insert x I)
          · rcases hKI.mem_or_mem v with hvK | hvI
            · exact Or.inl ⟨hvK, hv⟩
            · exact Or.inr (Or.inr hvI)
        · exact fun a ha b hb hne ↦ hKI.isClique ha.1 hb.1 hne
        · refine fun a ha b hb hne hadj ↦ ?_
          rcases ha with rfl | haI <;> rcases hb with rfl | hbI
          · exact hne rfl
          · exact hdisj b hbI hadj
          · exact hdisj a haI hadj.symm
          · exact hKI.isIndepSet haI hbI hne hadj
      have heq : (K \ {x}, insert x I) = (K, I) := huniq _ hpart'
      have hIeq : insert x I = I := congrArg Prod.snd heq
      have hxI : x ∈ I := hIeq ▸ Set.mem_insert x I
      exact Set.disjoint_left.mp hKI.disjoint hxK hxI

/-- A finite split graph `G` is split-balanced if and only if its set of swing vertices is
empty. -/
theorem IsSplit.isSplitBalanced_iff_swingVertices_eq_empty [Finite V] (hG : G.IsSplit) :
    G.IsSplitBalanced ↔ G.swingVertices = ∅ := by
  constructor
  · intro hbal
    obtain ⟨p, _, huniq⟩ := hG.isSplitBalanced_iff_existsUnique_isSplitPartition.mp hbal
    rw [Set.eq_empty_iff_forall_notMem]
    rintro w ⟨K, I, K', I', hKI, hK'I', hwK, hwI'⟩
    have h1 : (K, I) = p := huniq (K, I) hKI
    have h2 : (K', I') = p := huniq (K', I') hK'I'
    have hIeq : I' = I := congrArg Prod.snd (h2.trans h1.symm)
    exact Set.disjoint_left.mp hKI.disjoint hwK (hIeq ▸ hwI')
  · intro hemp
    by_contra hnot
    rcases hG with ⟨K, I, hKI⟩
    rcases hKI.not_isSplitBalanced_iff_ncard_add_one.mp hnot with ⟨hK, _⟩ | ⟨_, hI⟩
    · obtain ⟨w, _, hwsw, _⟩ := hKI.exists_swing_mem_indep_of_ncard_lt_cliqueNum (by omega)
      exact Set.eq_empty_iff_forall_notMem.mp hemp w hwsw
    · obtain ⟨x, _, hxsw, _⟩ :=
        hKI.compl.exists_swing_mem_indep_of_ncard_lt_cliqueNum
          (by simpa only [cliqueNum_compl] using (by omega : I.ncard < G.indepNum))
      rw [swingVertices_compl] at hxsw
      exact Set.eq_empty_iff_forall_notMem.mp hemp x hxsw

/-- If `(K, I)` is a split partition of a finite graph `G` such that `⋃ v ∈ I, G.neighborSet v = K`
and `G.splitFactorGraph I` has no isolated vertices, then `G` is split-balanced. -/
theorem isSplitBalanced_of_union_neighborSet_eq_of_forall_not_isolated [Finite V] {K I : Set V}
    (hKI : G.IsSplitPartition K I) (hcov : (⋃ v ∈ I, G.neighborSet v) = K)
    (hnoiso : ∀ v : ↥I, ∃ u : ↥I, (G.splitFactorGraph I).Adj v u) : G.IsSplitBalanced := by
  by_contra hnot
  rcases hKI.not_isSplitBalanced_iff_ncard_add_one.mp hnot with ⟨hK, _⟩ | ⟨_, hI⟩
  · obtain ⟨w, hwI, _, hNw, _⟩ := hKI.exists_swing_mem_indep_of_ncard_lt_cliqueNum (by omega)
    obtain ⟨u, hu⟩ := hnoiso ⟨w, hwI⟩
    rw [splitFactorGraph_adj_iff_not_subset] at hu
    apply hu.2
    intro x hx
    rw [hNw, ← hcov]
    exact Set.mem_biUnion u.2 hx
  · obtain ⟨x, hxK, hdisj⟩ := hKI.exists_not_adj_indep_of_ncard_lt_indepNum (by omega)
    rw [← hcov] at hxK
    obtain ⟨v, hvI, hvx⟩ := Set.mem_iUnion₂.mp hxK
    exact hdisj v hvI hvx.symm

end Balance

/-! ### 2. Active split graphs, universal vertices, and Tyshkevich indecomposability -/

section ActiveIndecomposable

variable {V : Type*} {G : SimpleGraph V}

/-- In any split partition `(K, I)` of `G`, a vertex `w ∈ K` with no neighbors in `I` is
inactive. -/
theorem IsSplitPartition.not_isActiveVertex_of_clique_disjoint_indep {K I : Set V}
    (hKI : G.IsSplitPartition K I) {w : V} (hwK : w ∈ K) (hdisj : ∀ v ∈ I, ¬ G.Adj w v) :
    ¬ G.IsActiveVertex w := by
  rintro ⟨a, b, x, y, hq, hmem⟩
  rcases hKI.two_mem_indep_of_isTwoSwitchQuad hq with
    ⟨haI, hyI, _, _⟩ | ⟨hbI, hxI, _, _⟩
  · rcases hmem with rfl | rfl | rfl | rfl
    · exact Set.disjoint_left.mp hKI.disjoint hwK haI
    · exact hdisj a haI hq.adj_ab.symm
    · exact hdisj y hyI hq.adj_xy
    · exact Set.disjoint_left.mp hKI.disjoint hwK hyI
  · rcases hmem with rfl | rfl | rfl | rfl
    · exact hdisj b hbI hq.adj_ab
    · exact Set.disjoint_left.mp hKI.disjoint hwK hbI
    · exact Set.disjoint_left.mp hKI.disjoint hwK hxI
    · exact hdisj x hxI hq.adj_xy.symm

private lemma not_mem_quad_fst_of_mem_clique_mem_indep {K I K' I' : Set V}
    (hKI : G.IsSplitPartition K I) (hK'I' : G.IsSplitPartition K' I')
    {a b x y : V} (hq : G.IsTwoSwitchQuad a b x y) (haK : a ∈ K) (haI' : a ∈ I') : False := by
  have h1 := hKI.two_mem_indep_of_isTwoSwitchQuad hq
  have h2 := hK'I'.two_mem_indep_of_isTwoSwitchQuad hq
  rcases h1 with ⟨haI, _⟩ | ⟨hbI, hxI, _, _⟩
  · exact Set.disjoint_left.mp hKI.disjoint haK haI
  · rcases h2 with ⟨_, _, hbK', hxK'⟩ | ⟨_, _, haK', _⟩
    · exact hKI.isIndepSet hbI hxI hq.ne_bx (hK'I'.isClique hbK' hxK' hq.ne_bx)
    · exact Set.disjoint_left.mp hK'I'.disjoint haK' haI'

/-- Every swing vertex of `G` is inactive. -/
theorem IsSplitPartition.not_isActiveVertex_of_mem_swingVertices {w : V}
    (hw : w ∈ G.swingVertices) : ¬ G.IsActiveVertex w := by
  rintro ⟨a, b, x, y, hq, hmem⟩
  obtain ⟨K, I, K', I', hKI, hK'I', hwK, hwI'⟩ := hw
  rcases hmem with rfl | rfl | rfl | rfl
  · exact not_mem_quad_fst_of_mem_clique_mem_indep hKI hK'I' hq hwK hwI'
  · exact not_mem_quad_fst_of_mem_clique_mem_indep hKI hK'I' hq.flip_edges hwK hwI'
  · exact not_mem_quad_fst_of_mem_clique_mem_indep hKI hK'I' hq.swap_edges hwK hwI'
  · exact not_mem_quad_fst_of_mem_clique_mem_indep hKI hK'I' hq.rev hwK hwI'

/-- Every finite active split graph is split-balanced. -/
theorem IsSplit.isSplitBalanced_of_isActiveGraph [Finite V] (hG : G.IsSplit)
    (hact : G.IsActiveGraph) : G.IsSplitBalanced := by
  rw [hG.isSplitBalanced_iff_swingVertices_eq_empty, Set.eq_empty_iff_forall_notMem]
  intro w hw
  exact IsSplitPartition.not_isActiveVertex_of_mem_swingVertices hw (hact w)

/-- If `(K, I)` is a split partition of a finite split-balanced graph `G` with `2 ≤ I.ncard` and
complete factor graph `G.splitFactorGraph I`, then every inactive vertex `x` is universal in `G`.
-/
theorem
    IsSplitPartition.isUniversalVertex_of_not_isActiveVertex_of_complete_splitFactorGraph
    [Finite V] {K I : Set V} (hKI : G.IsSplitPartition K I) (hbal : G.IsSplitBalanced)
    (hI2 : 2 ≤ I.ncard) (hcomp : ∀ u v : ↥I, u ≠ v → (G.splitFactorGraph I).Adj u v)
    {x : V} (hx : ¬ G.IsActiveVertex x) : G.IsUniversalVertex x := by
  classical
  by_cases hxI : x ∈ I
  · exfalso
    obtain ⟨y, hyI, hyx⟩ : ∃ y ∈ I, y ≠ x := by
      by_contra hnone
      push Not at hnone
      have hsub : I ⊆ {x} := fun y hy ↦ hnone y hy
      have hle : I.ncard ≤ 1 := by
        simpa only [Set.ncard_singleton] using Set.ncard_le_ncard hsub
      omega
    have hadj : (G.splitFactorGraph I).Adj ⟨x, hxI⟩ ⟨y, hyI⟩ :=
      hcomp ⟨x, hxI⟩ ⟨y, hyI⟩ (fun h ↦ hyx (congrArg Subtype.val h).symm)
    obtain ⟨hk1, hk2⟩ := splitFactorMult_pos_iff.mp (splitFactorGraph_adj.mp hadj).2
    obtain ⟨k₁, hk₁⟩ := hk1
    obtain ⟨k₂, hk₂⟩ := hk2
    exact hx ⟨x, k₁, k₂, y, hKI.isTwoSwitchQuad_of_mem_sdiff hxI hyI hyx.symm hk₁ hk₂,
      Or.inl rfl⟩
  · have hxK : x ∈ K := (hKI.mem_or_mem x).resolve_right hxI
    intro w hwx
    by_cases hwK : w ∈ K
    · exact hKI.isClique hxK hwK hwx.symm
    · have hwI : w ∈ I := (hKI.mem_or_mem w).resolve_left hwK
      by_contra hnadj
      have ⟨u, huI, hxu⟩ : ∃ u ∈ I, G.Adj x u := by
        by_contra hno
        push Not at hno
        have hind : G.IsIndepSet (insert x I) := by
          intro a ha b hb hne hadj
          rcases ha with rfl | haI <;> rcases hb with rfl | hbI
          · exact hne rfl
          · exact hno b hbI hadj
          · exact hno a haI hadj.symm
          · exact hKI.isIndepSet haI hbI hne hadj
        have hfin : (insert x I).Finite := (insert x I).toFinite
        have hind' : G.IsIndepSet (hfin.toFinset : Set V) := by
          simpa only [Set.Finite.coe_toFinset] using hind
        have hle : (insert x I).ncard ≤ G.indepNum := by
          simpa only [Set.ncard_eq_toFinset_card _ hfin] using hind'.card_le_indepNum
        rw [Set.ncard_insert_of_notMem hxI, (hKI.isSplitBalanced_iff.mp hbal).2] at hle
        omega
      have huw : u ≠ w := fun heq ↦ hnadj (heq ▸ hxu)
      have hadj : (G.splitFactorGraph I).Adj ⟨u, huI⟩ ⟨w, hwI⟩ :=
        hcomp ⟨u, huI⟩ ⟨w, hwI⟩ (fun h ↦ huw (congrArg Subtype.val h))
      obtain ⟨_, hk2⟩ := splitFactorMult_pos_iff.mp (splitFactorGraph_adj.mp hadj).2
      obtain ⟨k₂, hk₂⟩ := hk2
      have hx_sdiff : x ∈ G.neighborSet u \ G.neighborSet w :=
        ⟨hxu.symm, fun h ↦ hnadj h.symm⟩
      exact hx ⟨u, x, k₂, w, hKI.isTwoSwitchQuad_of_mem_sdiff huI hwI huw hx_sdiff hk₂,
        Or.inr (Or.inl rfl)⟩

/-- If `(K, I)` is a split partition of a finite split-balanced graph `G` with `2 ≤ I.ncard`,
complete factor graph `G.splitFactorGraph I`, and no universal vertex, then `G` is active. -/
theorem
    IsSplitPartition.isActiveGraph_of_isSplitBalanced_of_complete_splitFactorGraph_of_no_universal
    [Finite V] {K I : Set V} (hKI : G.IsSplitPartition K I) (hbal : G.IsSplitBalanced)
    (hI2 : 2 ≤ I.ncard) (hcomp : ∀ u v : ↥I, u ≠ v → (G.splitFactorGraph I).Adj u v)
    (hnouniv : ∀ x, ¬ G.IsUniversalVertex x) : G.IsActiveGraph := by
  intro x
  by_contra hx
  exact hnouniv x (hKI.isUniversalVertex_of_not_isActiveVertex_of_complete_splitFactorGraph
    hbal hI2 hcomp hx)

/-- If `(K, I)` is a split partition of a finite active graph `G` whose factor graph
`G.splitFactorGraph I` is connected, then `G` is Tyshkevich indecomposable. -/
theorem IsSplitPartition.isTyshkevichIndecomposable_of_isActiveGraph_of_connected
    {V : Type*} [Finite V] {G : SimpleGraph V} {K I : Set V}
    (hKI : G.IsSplitPartition K I) (hact : G.IsActiveGraph)
    (hconn : (G.splitFactorGraph I).Connected) : G.IsTyshkevichIndecomposable := by
  rintro ⟨V₁, V₂, ⟨v₁₀⟩, ⟨v₂₀⟩, Sp, K₁, I₁, H, hSp, ⟨e⟩⟩
  let J := Sp.tyshkevichJoin K₁ H
  let fInr : H ↪g J :=
    { toFun := Sum.inr
      inj' := Sum.inr_injective
      map_rel_iff' := tyshkevichJoin_adj_inr_inr }
  have hJsplit : J.IsSplit := (e.isSplit_iff).mp ⟨K, I, hKI⟩
  obtain ⟨K₂, I₂, hH⟩ := fInr.isSplit hJsplit
  have hJoin := hSp.tyshkevichJoin hH
  have hactJ : J.IsActiveGraph := e.isActiveGraph_iff.mp hact
  have hI₁ne : I₁.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hK₁univ : K₁ = Set.univ := by rw [hSp.eq_compl_left, hemp, Set.compl_empty]
    have huniv : J.IsUniversalVertex (.inl v₁₀) := by
      rintro (u | w) hne
      · have huv : v₁₀ ≠ u := fun h ↦ hne (congrArg Sum.inl h.symm)
        exact tyshkevichJoin_adj_inl_inl.mpr
          (hSp.isClique (hK₁univ ▸ Set.mem_univ _) (hK₁univ ▸ Set.mem_univ _) huv)
      · exact tyshkevichJoin_adj_inl_inr.mpr (hK₁univ ▸ Set.mem_univ _)
    exact huniv.not_isActiveVertex (hactJ (.inl v₁₀))
  have hI₂ne : I₂.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hK₂univ : K₂ = Set.univ := by rw [hH.eq_compl_left, hemp, Set.compl_empty]
    have hv₂K' : Sum.inr v₂₀ ∈ Sum.inl '' K₁ ∪ Sum.inr '' K₂ :=
      Or.inr ⟨v₂₀, hK₂univ ▸ Set.mem_univ _, rfl⟩
    have hdisj : ∀ z ∈ Sum.inl '' I₁ ∪ Sum.inr '' I₂, ¬ J.Adj (.inr v₂₀) z := by
      rintro z (⟨u, huI₁, rfl⟩ | ⟨w, hwI₂, _⟩)
      · exact fun hadj ↦ Set.disjoint_left.mp hSp.disjoint
          (tyshkevichJoin_adj_inr_inl.mp hadj) huI₁
      · rw [hemp] at hwI₂; exact False.elim hwI₂
    exact hJoin.not_isActiveVertex_of_clique_disjoint_indep hv₂K' hdisj (hactJ (.inr v₂₀))
  have hbal : G.IsSplitBalanced := IsSplit.isSplitBalanced_of_isActiveGraph ⟨K, I, hKI⟩ hact
  obtain ⟨p, _, huniq⟩ :=
    (IsSplit.isSplitBalanced_iff_existsUnique_isSplitPartition ⟨K, I, hKI⟩).mp hbal
  have hpre : G.IsSplitPartition
      (e ⁻¹' (Sum.inl '' K₁ ∪ Sum.inr '' K₂)) (e ⁻¹' (Sum.inl '' I₁ ∪ Sum.inr '' I₂)) :=
    e.toEmbedding.isSplitPartition hJoin
  have h1 :
      (e ⁻¹' (Sum.inl '' K₁ ∪ Sum.inr '' K₂), e ⁻¹' (Sum.inl '' I₁ ∪ Sum.inr '' I₂)) = p :=
    huniq _ hpre
  have h2 : (K, I) = p := huniq _ hKI
  have hI_eq : e ⁻¹' (Sum.inl '' I₁ ∪ Sum.inr '' I₂) = I :=
    congrArg Prod.snd (h1.trans h2.symm)
  obtain ⟨u₁₀, hu₁₀⟩ := hI₁ne
  obtain ⟨w₂₀, hw₂₀⟩ := hI₂ne
  have ha₀I : e.symm (.inl u₁₀) ∈ I := by
    rw [← hI_eq, Set.mem_preimage, e.apply_symm_apply]
    exact Or.inl ⟨u₁₀, hu₁₀, rfl⟩
  have hb₀I : e.symm (.inr w₂₀) ∈ I := by
    rw [← hI_eq, Set.mem_preimage, e.apply_symm_apply]
    exact Or.inr ⟨w₂₀, hw₂₀, rfl⟩
  let S : Set ↥I := {a : ↥I | ∃ u ∈ I₁, e a.1 = .inl u}
  have ha₀S : (⟨e.symm (.inl u₁₀), ha₀I⟩ : ↥I) ∈ S := ⟨u₁₀, hu₁₀, e.apply_symm_apply _⟩
  have hb₀S : (⟨e.symm (.inr w₂₀), hb₀I⟩ : ↥I) ∉ S := by
    rintro ⟨u, _, h⟩; rw [e.apply_symm_apply] at h; exact Sum.inr_ne_inl h
  obtain ⟨pwalk⟩ := hconn.preconnected ⟨_, ha₀I⟩ ⟨_, hb₀I⟩
  obtain ⟨d, _, haS, hbS⟩ := pwalk.exists_boundary_dart S ha₀S hb₀S
  obtain ⟨u, huI₁, heu⟩ := haS
  have hmem : e d.toProd.2.1 ∈ Sum.inl '' I₁ ∪ Sum.inr '' I₂ := hI_eq ▸ d.toProd.2.2
  rcases hmem with ⟨u', hu', heu'⟩ | ⟨w, _, hew⟩
  · exact absurd ⟨u', hu', heu'.symm⟩ hbS
  · apply (splitFactorGraph_adj_iff_not_subset.mp d.adj).1
    intro z hz
    have hadjJ : J.Adj (.inl u) (e z) := heu ▸ e.map_adj_iff.mpr hz
    cases hez : e z with
    | inl v =>
      rw [hez] at hadjJ
      have hadjSp : Sp.Adj u v := tyshkevichJoin_adj_inl_inl.mp hadjJ
      have hvK₁ : v ∈ K₁ := (hSp.mem_or_mem v).resolve_right fun hvI₁ ↦
        hSp.isIndepSet huI₁ hvI₁ hadjSp.ne hadjSp
      have hadjJ' : J.Adj (.inr w) (.inl v) := tyshkevichJoin_adj_inr_inl.mpr hvK₁
      rw [hew, ← hez] at hadjJ'
      exact e.map_adj_iff.mp hadjJ'
    | inr w' =>
      rw [hez] at hadjJ
      exact absurd (tyshkevichJoin_adj_inl_inr.mp hadjJ)
        (Set.disjoint_right.mp hSp.disjoint huI₁)

end ActiveIndecomposable

/-! ### 3. Incomparability-graph cycle bound for `splitFactorGraph` -/

section CycleBound

variable {V : Type*}

/-- On a finite vertex type, `G.splitFactorGraph I` is the incomparability graph of the
neighborhood-inclusion preorder `u ↦ G.neighborSet u.1 ⊆ G.neighborSet v.1` on `↥I`. -/
theorem splitFactorGraph_eq_incomparabilityGraph [Finite V] (G : SimpleGraph V) (I : Set V) :
    G.splitFactorGraph I =
      incomparabilityGraph (fun u v : ↥I ↦ G.neighborSet u.1 ⊆ G.neighborSet v.1) := by
  ext u v
  rw [splitFactorGraph_adj_iff_not_subset,
    incomparabilityGraph_adj_iff_of_refl
      (r := fun u v : ↥I ↦ G.neighborSet u.1 ⊆ G.neighborSet v.1) fun _ ↦ Set.Subset.rfl]

/-- For any finite graph `G`, `I : Set V`, and `m ≥ 5`, `G.splitFactorGraph I` contains no
induced `m`-cycle. -/
theorem not_hasInducedCycle_splitFactorGraph_of_five_le [Finite V] (G : SimpleGraph V)
    (I : Set V) {m : ℕ} (hm : 5 ≤ m) : ¬ (G.splitFactorGraph I).HasInducedCycle m := by
  rw [splitFactorGraph_eq_incomparabilityGraph]
  exact not_hasInducedCycle_incomparabilityGraph_of_five_le
    (r := fun u v : ↥I ↦ G.neighborSet u.1 ⊆ G.neighborSet v.1)
    (fun _ ↦ Set.Subset.rfl) (fun _ _ _ h1 h2 ↦ Set.Subset.trans h1 h2) hm

/-- On a finite graph `G`, every induced cycle of length `m ≥ 3` in `G.splitFactorGraph I` has
length `3` or `4`. -/
theorem eq_three_or_four_of_hasInducedCycle_splitFactorGraph [Finite V] {G : SimpleGraph V}
    {I : Set V} {m : ℕ} (hm : 3 ≤ m) (hcyc : (G.splitFactorGraph I).HasInducedCycle m) :
    m = 3 ∨ m = 4 := by
  rw [splitFactorGraph_eq_incomparabilityGraph] at hcyc
  exact eq_three_or_four_of_hasInducedCycle_incomparabilityGraph
    (r := fun u v : ↥I ↦ G.neighborSet u.1 ⊆ G.neighborSet v.1)
    (fun _ ↦ Set.Subset.rfl) (fun _ _ _ h1 h2 ↦ Set.Subset.trans h1 h2) hm hcyc

/-- On a finite graph `G`, every chordless simple cycle `c` in `G.splitFactorGraph I` has length
`3` or `4`. -/
theorem length_eq_three_or_four_of_isCycle_isChordless_splitFactorGraph [Finite V]
    {G : SimpleGraph V} {I : Set V} {u : ↥I} {c : (G.splitFactorGraph I).Walk u u}
    (hc : c.IsCycle) (hcl : c.IsChordless) : c.length = 3 ∨ c.length = 4 :=
  eq_three_or_four_of_hasInducedCycle_splitFactorGraph hc.three_le_length
    (HasInducedCycle.of_isCycle_isChordless hc hcl)

end CycleBound

/-! ### 4. Concrete `[Nontrivial]` witnesses on `Fin 4` -/

section Witnesses

/-- Concrete `[Nontrivial]` witness on `Fin 4`: `pathGraph 4` is split-balanced. -/
theorem isSplitBalanced_pathGraph_four : (pathGraph 4).IsSplitBalanced := by
  refine isSplitBalanced_of_union_neighborSet_eq_of_forall_not_isolated
    isSplitPartition_pathGraph_four ?_ ?_
  · ext w
    simp only [Set.mem_iUnion, mem_neighborSet, exists_prop, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    fin_cases w <;> decide
  · rintro ⟨v, hv⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact ⟨⟨3, by simp⟩, splitFactorGraph_adj_pathGraph_four⟩
    · exact ⟨⟨0, by simp⟩, splitFactorGraph_adj_pathGraph_four.symm⟩

/-- Concrete `[Nontrivial]` witness on `Fin 4`: `(pathGraph 4).splitFactorGraph {0, 3}` is
connected. -/
theorem connected_splitFactorGraph_pathGraph_four :
    ((pathGraph 4).splitFactorGraph ({0, 3} : Set (Fin 4))).Connected := by
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact Reachable.refl _
  · exact splitFactorGraph_adj_pathGraph_four.reachable
  · exact splitFactorGraph_adj_pathGraph_four.symm.reachable
  · exact Reachable.refl _

/-- Concrete `[Nontrivial]` negative witness on `Fin 4`: `diamondGraph` is not split-balanced.
-/
theorem not_isSplitBalanced_diamondGraph : ¬ diamondGraph.IsSplitBalanced := by
  rw [isSplitPartition_diamondGraph.isSplitBalanced_iff]
  intro ⟨hK, _⟩
  have hcl : diamondGraph.IsNClique 3 ({0, 1, 2} : Finset (Fin 4)) := by
    refine ⟨?_, by decide⟩
    intro x hx y hy hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hne | decide
  have hle : 3 ≤ diamondGraph.cliqueNum := by
    simpa only [hcl.card_eq] using hcl.isClique.card_le_cliqueNum
  have hcard : ({1, 2} : Set (Fin 4)).ncard = 2 := Set.ncard_pair (by decide)
  omega

/-- Concrete `[Nontrivial]` negative witness on `Fin 4`:
`diamondGraph.splitFactorGraph {0, 3}` is not connected. -/
theorem not_connected_splitFactorGraph_diamondGraph :
    ¬ (diamondGraph.splitFactorGraph ({0, 3} : Set (Fin 4))).Connected := by
  intro hconn
  let u₀ : ↥({0, 3} : Set (Fin 4)) := ⟨0, by simp⟩
  let u₃ : ↥({0, 3} : Set (Fin 4)) := ⟨3, by simp⟩
  obtain ⟨p⟩ := hconn.preconnected u₀ u₃
  obtain ⟨d, _, ha, hb⟩ := p.exists_boundary_dart ({u₀} : Set _) rfl
    (fun h ↦ by cases congrArg Subtype.val h)
  have ha0 : d.toProd.1 = u₀ := ha
  have hb3 : d.toProd.2 = u₃ := by
    rcases d.toProd.2.2 with h0 | h3
    · exact absurd (Subtype.ext h0) hb
    · exact Subtype.ext h3
  have hadj : (diamondGraph.splitFactorGraph ({0, 3} : Set (Fin 4))).Adj u₀ u₃ := by
    simpa only [← ha0, ← hb3] using d.adj
  exact not_splitFactorGraph_adj_diamondGraph hadj

end Witnesses

end SimpleGraph
