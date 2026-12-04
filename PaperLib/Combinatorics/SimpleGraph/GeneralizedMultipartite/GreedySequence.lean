module

public import PaperLib.Combinatorics.SimpleGraph.GeneralizedMultipartite.DeltaSet

/-!
# Prefix Clique Sequences, Greedy Sequences, and Khadzhiivanov--Nenov Bounds

This module develops prefix clique sequences, locally greedy $\alpha$-sequences, globally greedy
$\beta$-sequences, telescoping common-neighborhood partitions, greedy $\alpha$-sequence extension
proving the universal bound $\varphi(G) \le \omega(G)$, and the Khadzhiivanov--Nenov degree-sum
and redistribution theorems for $\beta$-sequences on canonical Mathlib `SimpleGraph` carriers.

## Main definitions

- `PaperLib.SimpleGraph.IsPrefixCliqueSeq`: vertex tuples where each entry lies in the common
  neighborhood of all preceding entries.
- `PaperLib.SimpleGraph.IsAlphaSeq`: nonempty prefix clique sequences where each entry maximizes
  induced degree inside the preceding common neighborhood.
- `PaperLib.SimpleGraph.IsBetaSeq`: nonempty prefix clique sequences where each entry maximizes
  ambient degree inside the preceding common neighborhood.
- `PaperLib.SimpleGraph.prefixTelescopingPart`: telescoping common-neighborhood shell partition
  associated to a vertex tuple.

## Main results

- `PaperLib.SimpleGraph.IsPrefixCliqueSeq.le_cliqueNum`,
  `PaperLib.SimpleGraph.IsPrefixCliqueSeq.prefixCommonNeighbors_eq_empty_iff_not_exists_isNClique`,
  `PaperLib.SimpleGraph.IsPrefixCliqueSeq.snoc`.
- `PaperLib.SimpleGraph.isBetaSeq_iff_isAlphaSeq_of_le_one`.
- `PaperLib.SimpleGraph.IsAlphaSeq.prefixTelescopingPart_isDeltaSet`,
  `PaperLib.SimpleGraph.IsAlphaSeq.isGeneralizedPartition_prefixTelescopingPart`,
  `PaperLib.SimpleGraph.IsAlphaSeq.genPartiteNum_le_of_isDeltaSet`.
- `PaperLib.SimpleGraph.IsAlphaSeq.exists_extension_prefixCommonNeighbors_eq_empty`,
  `PaperLib.SimpleGraph.genPartiteNum_le_cliqueNum`.
- `PaperLib.SimpleGraph.IsBetaSeq.prefixTelescopingPart_isDeltaSet`,
  `PaperLib.SimpleGraph.IsBetaSeq.sum_ncard_neighborSet_le_of_isDeltaSet`,
  `PaperLib.SimpleGraph.sum_ncard_neighborSet_le_of_prefixCommonNeighbors_eq_empty`,
  `PaperLib.SimpleGraph.IsBetaSeq.exists_isGeneralizedPartition_mem_of_sum_ncard_neighborSet_le`,
  `PaperLib.SimpleGraph.IsBetaSeq.isGeneralizedRPartite_of_sum_ncard_neighborSet_le`,
  `PaperLib.SimpleGraph.IsBetaSeq.genPartiteNum_le_of_not_exists_isNClique`.

## References

- B. Bollobás, *Combinatorics: Set Systems, Hypergraphs, Families of Vectors and Combinatorial
  Probability*, Cambridge University Press, 1986.
- P. Erdős, *On an extremal problem in graph theory*, Colloq. Math. (1964),
  DOI 10.4064/cm-13-2-251-254.
- P. Erdős and A. Hajnal, *On decomposition of graphs*, Acta Math. Acad. Sci. Hungar. (1967),
  DOI 10.1007/bf02280296.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section PrefixCliqueSeq

variable {V W : Type*}

/-! ### Prefix clique sequences -/

/-- A vertex tuple `v : Fin r → V` is a prefix clique sequence in `G` if each vertex `v i` lies
in the common neighborhood of the preceding prefix `{v j | j < i}`. -/
@[expose]
def IsPrefixCliqueSeq (G : SimpleGraph V) {r : ℕ} (v : Fin r → V) : Prop :=
  ∀ i : Fin r, v i ∈ prefixCommonNeighbors G v i.1

/-- Definitional expansion of `PaperLib.SimpleGraph.IsPrefixCliqueSeq`. -/
lemma isPrefixCliqueSeq_def (G : SimpleGraph V) {r : ℕ} (v : Fin r → V) :
    IsPrefixCliqueSeq G v = (∀ i : Fin r, v i ∈ prefixCommonNeighbors G v i.1) := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsPrefixCliqueSeq`. -/
@[grind =]
theorem isPrefixCliqueSeq_iff {G : SimpleGraph V} {r : ℕ} {v : Fin r → V} :
    IsPrefixCliqueSeq G v ↔ ∀ i : Fin r, v i ∈ prefixCommonNeighbors G v i.1 :=
  Iff.rfl

/-- Every empty tuple `v : Fin 0 → V` is vacuously a prefix clique sequence. -/
@[simp]
theorem isPrefixCliqueSeq_zero (G : SimpleGraph V) (v : Fin 0 → V) :
    IsPrefixCliqueSeq G v :=
  fun i ↦ Fin.elim0 i

/-- Every entry `v i` of a prefix clique sequence belongs to
`prefixCommonNeighbors G v i.1`. -/
theorem IsPrefixCliqueSeq.mem_prefixCommonNeighbors {G : SimpleGraph V} {r : ℕ} {v : Fin r → V}
    (hv : IsPrefixCliqueSeq G v) (i : Fin r) :
    v i ∈ prefixCommonNeighbors G v i.1 :=
  hv i

/-- In a prefix clique sequence `v`, distinct indices `i < j` give adjacent vertices
`G.Adj (v i) (v j)`. -/
theorem IsPrefixCliqueSeq.adj_of_lt {G : SimpleGraph V} {r : ℕ} {v : Fin r → V}
    (hv : IsPrefixCliqueSeq G v) {i j : Fin r} (hij : i < j) :
    G.Adj (v i) (v j) :=
  (PaperLib.SimpleGraph.mem_prefixCommonNeighbors.mp (hv j)) i hij

/-- In a prefix clique sequence `v`, distinct indices `i ≠ j` give adjacent vertices
`G.Adj (v i) (v j)`. -/
theorem IsPrefixCliqueSeq.adj_of_ne {G : SimpleGraph V} {r : ℕ} {v : Fin r → V}
    (hv : IsPrefixCliqueSeq G v) {i j : Fin r} (hij : i ≠ j) :
    G.Adj (v i) (v j) := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact hv.adj_of_lt h
  · exact (hv.adj_of_lt h).symm

/-- A prefix clique sequence `v : Fin r → V` is injective. -/
theorem IsPrefixCliqueSeq.injective {G : SimpleGraph V} {r : ℕ} {v : Fin r → V}
    (hv : IsPrefixCliqueSeq G v) : Function.Injective v := by
  intro i j hij
  by_contra hne
  exact G.ne_of_adj (hv.adj_of_ne hne) hij

/-- The range of a prefix clique sequence is a clique in `G`. -/
theorem IsPrefixCliqueSeq.isClique_range {G : SimpleGraph V} {r : ℕ} {v : Fin r → V}
    (hv : IsPrefixCliqueSeq G v) : G.IsClique (Set.range v) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  exact hv.adj_of_ne (fun h ↦ hne (congrArg v h))

/-- Under decidable vertex equality, the image `Finset.univ.image v` of a prefix clique sequence
`v : Fin r → V` is an `r`-clique in `G`. -/
theorem IsPrefixCliqueSeq.isNClique_rangeFinset [DecidableEq V] {G : SimpleGraph V} {r : ℕ}
    {v : Fin r → V} (hv : IsPrefixCliqueSeq G v) :
    G.IsNClique r (Finset.univ.image v) := by
  refine ⟨?_, ?_⟩
  · simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hv.isClique_range
  · rw [Finset.card_image_of_injective _ hv.injective, Finset.card_fin]

/-- On a finite vertex type, the length of any prefix clique sequence is at most `G.cliqueNum`. -/
theorem IsPrefixCliqueSeq.le_cliqueNum [Finite V] {G : SimpleGraph V} {r : ℕ} {v : Fin r → V}
    (hv : IsPrefixCliqueSeq G v) : r ≤ G.cliqueNum := by
  classical
  have hclique := hv.isNClique_rangeFinset
  exact hclique.card_eq ▸ hclique.isClique.card_le_cliqueNum

/-- A prefix clique sequence `v : Fin r → V` has empty common neighborhood
`prefixCommonNeighbors G v r = ∅` if and only if `Set.range v` is not contained in any
`(r + 1)`-clique of `G`. -/
theorem IsPrefixCliqueSeq.prefixCommonNeighbors_eq_empty_iff_not_exists_isNClique
    {G : SimpleGraph V} {r : ℕ} {v : Fin r → V} (hv : IsPrefixCliqueSeq G v) :
    prefixCommonNeighbors G v r = ∅ ↔
      ¬ ∃ K : Finset V, G.IsNClique (r + 1) K ∧ Set.range v ⊆ (K : Set V) := by
  classical
  refine ⟨fun hempty ⟨K, hK, hsub⟩ ↦ ?_,
    fun hmax ↦ Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_⟩
  · let S : Finset V := Finset.univ.image v
    have hSK : S ⊆ K := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
      exact hsub ⟨i, rfl⟩
    have hcard : S.card < K.card := by
      rw [hv.isNClique_rangeFinset.card_eq, hK.card_eq]
      exact Nat.lt_succ_self r
    have hdiff : (K \ S).Nonempty := Finset.sdiff_nonempty.mpr fun hKS ↦
      hcard.not_ge (Finset.card_le_card hKS)
    obtain ⟨w, hw⟩ := hdiff
    rcases Finset.mem_sdiff.mp hw with ⟨hwK, hwS⟩
    have hw_prefix : w ∈ prefixCommonNeighbors G v r := by
      rw [PaperLib.SimpleGraph.mem_prefixCommonNeighbors]
      intro j _
      have hjS : v j ∈ S := Finset.mem_image_of_mem v (Finset.mem_univ j)
      exact hK.isClique (hSK hjS) hwK (fun heq ↦ hwS (heq ▸ hjS))
    rw [hempty] at hw_prefix
    exact hw_prefix
  · refine hmax ⟨insert w (Finset.univ.image v), ?_, ?_⟩
    · refine hv.isNClique_rangeFinset.insert fun u hu ↦ ?_
      rcases Finset.mem_image.mp hu with ⟨j, -, rfl⟩
      exact (PaperLib.SimpleGraph.mem_prefixCommonNeighbors.mp hw j j.isLt).symm
    · intro u hu
      rcases hu with ⟨j, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem v
        (Finset.mem_univ j)))

/-- If `Finset.univ.image v` is not contained in any `(r + 1)`-clique of `G`, then
`prefixCommonNeighbors G v r = ∅`. -/
theorem IsPrefixCliqueSeq.prefixCommonNeighbors_eq_empty_of_not_exists_isNClique [DecidableEq V]
    {G : SimpleGraph V} {r : ℕ} {v : Fin r → V} (hv : IsPrefixCliqueSeq G v)
    (hmax : ¬ ∃ K : Finset V, G.IsNClique (r + 1) K ∧ Finset.univ.image v ⊆ K) :
    prefixCommonNeighbors G v r = ∅ := by
  refine hv.prefixCommonNeighbors_eq_empty_iff_not_exists_isNClique.mpr fun ⟨K, hK, hsub⟩ ↦ ?_
  refine hmax ⟨K, hK, ?_⟩
  simpa only [← Finset.coe_subset, Finset.coe_image, Finset.coe_univ, Set.image_univ] using hsub

/-- Appending an element to `v : Fin r → V` leaves `prefixCommonNeighbors` unchanged on prefixes
of length `k ≤ r`. -/
theorem prefixCommonNeighbors_snoc_of_le (G : SimpleGraph V) {r : ℕ} (v : Fin r → V) (w : V)
    {k : ℕ} (hk : k ≤ r) :
    prefixCommonNeighbors G (Fin.snoc v w) k = prefixCommonNeighbors G v k := by
  ext u
  simp only [mem_prefixCommonNeighbors]
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · simpa only [Fin.snoc_castSucc] using h j.castSucc (by simpa only [Fin.val_castSucc] using hj)
  · have hjr : j.1 < r := lt_of_lt_of_le hj hk
    have hsnoc : (Fin.snoc v w : Fin (r + 1) → V) j = v ⟨j.1, hjr⟩ :=
      (congrArg (Fin.snoc v w) (Fin.ext rfl : j = (⟨j.1, hjr⟩ : Fin r).castSucc)).trans
        (by rw [Fin.snoc_castSucc])
    rw [hsnoc]
    exact h ⟨j.1, hjr⟩ hj

/-- Appending `w` to `v : Fin r → V` intersects `prefixCommonNeighbors G v r` with
`G.neighborSet w`. -/
theorem prefixCommonNeighbors_snoc_succ (G : SimpleGraph V) {r : ℕ} (v : Fin r → V) (w : V) :
    prefixCommonNeighbors G (Fin.snoc v w) (r + 1) =
      prefixCommonNeighbors G v r ∩ G.neighborSet w := by
  rw [prefixCommonNeighbors_succ _ _ (Nat.lt_succ_self r),
    prefixCommonNeighbors_snoc_of_le G v w le_rfl]
  have hlast : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = Fin.last r := rfl
  rw [hlast, Fin.snoc_last]

/-- Appending a common neighbor `w ∈ prefixCommonNeighbors G v r` to a prefix clique sequence `v`
yields a prefix clique sequence `Fin.snoc v w`. -/
theorem IsPrefixCliqueSeq.snoc {G : SimpleGraph V} {r : ℕ} {v : Fin r → V}
    (hv : IsPrefixCliqueSeq G v) {w : V} (hw : w ∈ prefixCommonNeighbors G v r) :
    IsPrefixCliqueSeq G (Fin.snoc v w) := by
  rw [isPrefixCliqueSeq_iff]
  refine Fin.lastCases ?_ ?_
  · simpa only [Fin.snoc_last, Fin.val_last, prefixCommonNeighbors_snoc_of_le G v w le_rfl]
      using hw
  · intro j
    rw [Fin.snoc_castSucc, Fin.val_castSucc,
      prefixCommonNeighbors_snoc_of_le G v w (Nat.le_of_lt j.isLt)]
    exact hv.mem_prefixCommonNeighbors j

/-- Graph isomorphisms preserve and reflect prefix clique sequences under composition. -/
@[simp]
theorem Iso.isPrefixCliqueSeq_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {r : ℕ} (v : Fin r → V) :
    IsPrefixCliqueSeq H (e ∘ v) ↔ IsPrefixCliqueSeq G v := by
  rw [PaperLib.SimpleGraph.isPrefixCliqueSeq_iff, PaperLib.SimpleGraph.isPrefixCliqueSeq_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Function.comp_apply, Iso.prefixCommonNeighbors_comp e, e.injective.mem_set_image]

/-- Positive witness: `id : Fin 3 → Fin 3` is a prefix clique sequence in `⊤`. -/
theorem isPrefixCliqueSeq_top_fin_three_id :
    IsPrefixCliqueSeq (⊤ : SimpleGraph (Fin 3)) id := by
  intro i j hij
  exact Fin.ne_of_lt hij

/-- Negative witness: `id : Fin 3 → Fin 3` is not a prefix clique sequence in `⊥`. -/
theorem not_isPrefixCliqueSeq_bot_fin_three_id :
    ¬ IsPrefixCliqueSeq (⊥ : SimpleGraph (Fin 3)) id := by
  intro h
  exact (mem_prefixCommonNeighbors.mp (h.mem_prefixCommonNeighbors 1) 0 (by decide)).elim

end PrefixCliqueSeq

section AlphaBetaDefs

/-! ### $\alpha$-sequences and $\beta$-sequences -/

section Core

/-- A vertex tuple `v : Fin r → V` is an $\alpha$-sequence in `G` if `0 < r`, `v` is a prefix
clique sequence, and each `v i` maximizes induced degree within
`prefixCommonNeighbors G v i.1`. -/
@[expose]
def IsAlphaSeq {V : Type*} [Finite V] (G : SimpleGraph V) {r : ℕ} (v : Fin r → V) : Prop :=
  0 < r ∧ IsPrefixCliqueSeq G v ∧
    ∀ (i : Fin r) (u : V), u ∈ prefixCommonNeighbors G v i.1 →
      (Set.toFinite
        (inducedNeighborSet G (prefixCommonNeighbors G v i.1) u)).toFinset.card ≤
        (Set.toFinite
          (inducedNeighborSet G (prefixCommonNeighbors G v i.1) (v i))).toFinset.card

/-- A vertex tuple `v : Fin r → V` is a $\beta$-sequence in `G` if `0 < r`, `v` is a prefix
clique sequence, and each `v i` maximizes ambient neighbor count `(G.neighborSet ·).ncard`
on `prefixCommonNeighbors G v i.1`. -/
@[expose]
def IsBetaSeq {V : Type*} [Finite V] (G : SimpleGraph V) {r : ℕ} (v : Fin r → V) : Prop :=
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  0 < r ∧ IsPrefixCliqueSeq G v ∧
    ∀ (i : Fin r) (u : V), u ∈ prefixCommonNeighbors G v i.1 →
      G.degree u ≤ G.degree (v i)

variable {V : Type*} [Finite V]

/-- Definitional expansion of `PaperLib.SimpleGraph.IsAlphaSeq`. -/
lemma isAlphaSeq_def (G : SimpleGraph V) {r : ℕ} (v : Fin r → V) :
    IsAlphaSeq G v =
      (0 < r ∧ IsPrefixCliqueSeq G v ∧
        ∀ (i : Fin r) (u : V), u ∈ prefixCommonNeighbors G v i.1 →
          (inducedNeighborSet G (prefixCommonNeighbors G v i.1) u).ncard ≤
            (inducedNeighborSet G (prefixCommonNeighbors G v i.1) (v i)).ncard) := by
  have hcard (s : Set V) : (Set.toFinite s).toFinset.card = s.ncard :=
    (Set.ncard_eq_toFinset_card s (Set.toFinite s)).symm
  simp only [IsAlphaSeq, hcard]

/-- Logical characterization of `PaperLib.SimpleGraph.IsAlphaSeq`. -/
@[grind =]
theorem isAlphaSeq_iff {G : SimpleGraph V} {r : ℕ} {v : Fin r → V} :
    IsAlphaSeq G v ↔
      0 < r ∧ IsPrefixCliqueSeq G v ∧
        ∀ (i : Fin r) (u : V), u ∈ prefixCommonNeighbors G v i.1 →
          (inducedNeighborSet G (prefixCommonNeighbors G v i.1) u).ncard ≤
            (inducedNeighborSet G (prefixCommonNeighbors G v i.1) (v i)).ncard := by
  rw [isAlphaSeq_def]

/-- An $\alpha$-sequence has positive length `0 < r`. -/
theorem IsAlphaSeq.pos {G : SimpleGraph V} {r : ℕ} {v : Fin r → V} (hv : IsAlphaSeq G v) :
    0 < r :=
  (isAlphaSeq_iff.mp hv).1

/-- Every $\alpha$-sequence is a prefix clique sequence. -/
theorem IsAlphaSeq.isPrefixCliqueSeq {G : SimpleGraph V} {r : ℕ} {v : Fin r → V}
    (hv : IsAlphaSeq G v) : IsPrefixCliqueSeq G v :=
  (isAlphaSeq_iff.mp hv).2.1

/-- Every entry `v i` of an $\alpha$-sequence belongs to `prefixCommonNeighbors G v i.1`. -/
theorem IsAlphaSeq.mem_prefixCommonNeighbors {G : SimpleGraph V} {r : ℕ} {v : Fin r → V}
    (hv : IsAlphaSeq G v) (i : Fin r) :
    v i ∈ prefixCommonNeighbors G v i.1 :=
  hv.isPrefixCliqueSeq.mem_prefixCommonNeighbors i

/-- In an $\alpha$-sequence, `v i` maximizes the induced neighbor count on
`prefixCommonNeighbors G v i.1`. -/
theorem IsAlphaSeq.ncard_inducedNeighborSet_le {G : SimpleGraph V} {r : ℕ} {v : Fin r → V}
    (hv : IsAlphaSeq G v) (i : Fin r) {u : V} (hu : u ∈ prefixCommonNeighbors G v i.1) :
    (inducedNeighborSet G (prefixCommonNeighbors G v i.1) u).ncard ≤
      (inducedNeighborSet G (prefixCommonNeighbors G v i.1) (v i)).ncard :=
  (isAlphaSeq_iff.mp hv).2.2 i u hu

/-- The initial vertex of an $\alpha$-sequence maximizes `(G.neighborSet ·).ncard` over all
vertices `u : V`. -/
theorem IsAlphaSeq.ncard_neighborSet_le_zero {G : SimpleGraph V} {r : ℕ} {v : Fin r → V}
    (hv : IsAlphaSeq G v) (u : V) :
    (G.neighborSet u).ncard ≤ (G.neighborSet (v ⟨0, hv.pos⟩)).ncard := by
  have hle := hv.ncard_inducedNeighborSet_le ⟨0, hv.pos⟩
    (by simp only [prefixCommonNeighbors_zero, Set.mem_univ] : u ∈ prefixCommonNeighbors G v 0)
  simpa only [prefixCommonNeighbors_zero, inducedNeighborSet_univ] using hle

/-- The length of any $\alpha$-sequence is at most `G.cliqueNum`. -/
theorem IsAlphaSeq.le_cliqueNum {G : SimpleGraph V} {r : ℕ} {v : Fin r → V}
    (hv : IsAlphaSeq G v) : r ≤ G.cliqueNum :=
  hv.isPrefixCliqueSeq.le_cliqueNum

/-- Extending an $\alpha$-sequence `v` by a vertex `w ∈ prefixCommonNeighbors G v r` maximizing
the induced neighbor count on `prefixCommonNeighbors G v r` yields an $\alpha$-sequence
`Fin.snoc v w`. -/
theorem IsAlphaSeq.snoc {G : SimpleGraph V} {r : ℕ} {v : Fin r → V} (hv : IsAlphaSeq G v)
    {w : V} (hw : w ∈ prefixCommonNeighbors G v r)
    (hmax : ∀ u ∈ prefixCommonNeighbors G v r,
      (inducedNeighborSet G (prefixCommonNeighbors G v r) u).ncard ≤
        (inducedNeighborSet G (prefixCommonNeighbors G v r) w).ncard) :
    IsAlphaSeq G (Fin.snoc v w) := by
  rw [isAlphaSeq_iff]
  refine ⟨Nat.succ_pos r, hv.isPrefixCliqueSeq.snoc hw, ?_⟩
  refine Fin.lastCases ?_ ?_
  · intro u hu
    rw [Fin.val_last, prefixCommonNeighbors_snoc_of_le G v w le_rfl] at hu ⊢
    simpa only [Fin.snoc_last] using hmax u hu
  · intro j u hu
    rw [Fin.val_castSucc, prefixCommonNeighbors_snoc_of_le G v w (Nat.le_of_lt j.isLt)] at hu ⊢
    simpa only [Fin.snoc_castSucc] using hv.ncard_inducedNeighborSet_le j hu

/-- Definitional expansion of `PaperLib.SimpleGraph.IsBetaSeq`. -/
lemma isBetaSeq_def (G : SimpleGraph V) {r : ℕ} (v : Fin r → V) :
    IsBetaSeq G v =
      (0 < r ∧ IsPrefixCliqueSeq G v ∧
        ∀ (i : Fin r) (u : V), u ∈ prefixCommonNeighbors G v i.1 →
          (G.neighborSet u).ncard ≤ (G.neighborSet (v i)).ncard) := by
  simp only [IsBetaSeq, ← ncard_neighborSet]

/-- Logical characterization of `PaperLib.SimpleGraph.IsBetaSeq`. -/
@[grind =]
theorem isBetaSeq_iff {G : SimpleGraph V} {r : ℕ} {v : Fin r → V} :
    IsBetaSeq G v ↔
      0 < r ∧ IsPrefixCliqueSeq G v ∧
        ∀ (i : Fin r) (u : V), u ∈ prefixCommonNeighbors G v i.1 →
          (G.neighborSet u).ncard ≤ (G.neighborSet (v i)).ncard := by
  rw [isBetaSeq_def]

/-- A $\beta$-sequence has positive length `0 < r`. -/
theorem IsBetaSeq.pos {G : SimpleGraph V} {r : ℕ} {v : Fin r → V} (hv : IsBetaSeq G v) :
    0 < r :=
  (isBetaSeq_iff.mp hv).1

/-- Every $\beta$-sequence is a prefix clique sequence. -/
theorem IsBetaSeq.isPrefixCliqueSeq {G : SimpleGraph V} {r : ℕ} {v : Fin r → V}
    (hv : IsBetaSeq G v) : IsPrefixCliqueSeq G v :=
  (isBetaSeq_iff.mp hv).2.1

/-- Every entry `v i` of a $\beta$-sequence belongs to `prefixCommonNeighbors G v i.1`. -/
theorem IsBetaSeq.mem_prefixCommonNeighbors {G : SimpleGraph V} {r : ℕ} {v : Fin r → V}
    (hv : IsBetaSeq G v) (i : Fin r) :
    v i ∈ prefixCommonNeighbors G v i.1 :=
  hv.isPrefixCliqueSeq.mem_prefixCommonNeighbors i

/-- In a $\beta$-sequence, `v i` maximizes `(G.neighborSet ·).ncard` over
`prefixCommonNeighbors G v i.1`. -/
theorem IsBetaSeq.ncard_neighborSet_le {G : SimpleGraph V} {r : ℕ} {v : Fin r → V}
    (hv : IsBetaSeq G v) (i : Fin r) {u : V} (hu : u ∈ prefixCommonNeighbors G v i.1) :
    (G.neighborSet u).ncard ≤ (G.neighborSet (v i)).ncard :=
  (isBetaSeq_iff.mp hv).2.2 i u hu

/-- The initial vertex of a $\beta$-sequence maximizes `(G.neighborSet ·).ncard` over all
vertices `u : V`. -/
theorem IsBetaSeq.ncard_neighborSet_le_zero {G : SimpleGraph V} {r : ℕ} {v : Fin r → V}
    (hv : IsBetaSeq G v) (u : V) :
    (G.neighborSet u).ncard ≤ (G.neighborSet (v ⟨0, hv.pos⟩)).ncard :=
  hv.ncard_neighborSet_le ⟨0, hv.pos⟩ (by simp only [prefixCommonNeighbors_zero, Set.mem_univ])

/-- Every vertex `u` in the penultimate common neighborhood `prefixCommonNeighbors G v (r - 1)`
of a $\beta$-sequence has at most as many neighbors as any `v i`. -/
theorem IsBetaSeq.ncard_neighborSet_le_of_mem_prefixCommonNeighbors_pred
    {G : SimpleGraph V} {r : ℕ} {v : Fin r → V} (hv : IsBetaSeq G v) (i : Fin r) {u : V}
    (hu : u ∈ prefixCommonNeighbors G v (r - 1)) :
    (G.neighborSet u).ncard ≤ (G.neighborSet (v i)).ncard :=
  hv.ncard_neighborSet_le i (prefixCommonNeighbors_anti v (Nat.le_sub_one_of_lt i.isLt) hu)

/-- Along a $\beta$-sequence `v`, the vertex degrees `(G.neighborSet (v i)).ncard` are
antitone in `i`. -/
theorem IsBetaSeq.antitone_ncard_neighborSet {G : SimpleGraph V} {r : ℕ} {v : Fin r → V}
    (hv : IsBetaSeq G v) :
    Antitone (fun i : Fin r ↦ (G.neighborSet (v i)).ncard) := by
  intro i j hij
  exact hv.ncard_neighborSet_le i
    (prefixCommonNeighbors_anti v hij (hv.mem_prefixCommonNeighbors j))

/-- The length of any $\beta$-sequence is at most `G.cliqueNum`. -/
theorem IsBetaSeq.le_cliqueNum {G : SimpleGraph V} {r : ℕ} {v : Fin r → V}
    (hv : IsBetaSeq G v) : r ≤ G.cliqueNum :=
  hv.isPrefixCliqueSeq.le_cliqueNum

/-- For length `r ≤ 1`, $\beta$-sequences and $\alpha$-sequences coincide. -/
theorem isBetaSeq_iff_isAlphaSeq_of_le_one {G : SimpleGraph V} {r : ℕ} (hr : r ≤ 1)
    {v : Fin r → V} :
    IsBetaSeq G v ↔ IsAlphaSeq G v := by
  rcases Nat.eq_zero_or_pos r with rfl | hpos
  · simp only [isBetaSeq_iff, isAlphaSeq_iff, Nat.lt_irrefl, false_and]
  · have hr1 : r = 1 := le_antisymm hr hpos
    subst hr1
    simp only [isBetaSeq_iff, isAlphaSeq_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    refine forall_congr' fun i ↦ ?_
    have hi : i.1 = 0 := by omega
    simp only [hi, prefixCommonNeighbors_zero, inducedNeighborSet_univ]

end Core

section Degree

variable {V : Type*}

/-- Under decidable adjacency on a `Fintype`, every entry `v i` of a prefix clique sequence
belongs to `prefixCommonNeighborsFinset G v i.1`. -/
theorem IsPrefixCliqueSeq.mem_prefixCommonNeighborsFinset [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} {v : Fin r → V} (hv : IsPrefixCliqueSeq G v) (i : Fin r) :
    v i ∈ prefixCommonNeighborsFinset G v i.1 := by
  rw [← Finset.mem_coe, coe_prefixCommonNeighborsFinset]
  exact hv.mem_prefixCommonNeighbors i

/-- The initial vertex of an $\alpha$-sequence maximizes `G.degree` over all vertices `u : V`. -/
theorem IsAlphaSeq.degree_le_zero [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {v : Fin r → V} (hv : IsAlphaSeq G v) (u : V) :
    G.degree u ≤ G.degree (v ⟨0, hv.pos⟩) := by
  simpa only [ncard_neighborSet] using hv.ncard_neighborSet_le_zero u

/-- In an $\alpha$-sequence, `v i` maximizes degree in the induced graph on
`prefixCommonNeighborsFinset G v i.1`. -/
theorem IsAlphaSeq.inducedDegree_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {v : Fin r → V} (hv : IsAlphaSeq G v) (i : Fin r) {u : V}
    (hu : u ∈ prefixCommonNeighborsFinset G v i.1) :
    (G.induce (prefixCommonNeighborsFinset G v i.1 : Set V)).degree
        ⟨u, Finset.mem_coe.mpr hu⟩ ≤
      (G.induce (prefixCommonNeighborsFinset G v i.1 : Set V)).degree
        ⟨v i, Finset.mem_coe.mpr (hv.isPrefixCliqueSeq.mem_prefixCommonNeighborsFinset i)⟩ := by
  have hu' : u ∈ prefixCommonNeighbors G v i.1 := by
    simpa only [← coe_prefixCommonNeighborsFinset, Finset.mem_coe] using hu
  rw [← ncard_inducedNeighborSet_eq_degree_induce,
    ← ncard_inducedNeighborSet_eq_degree_induce]
  dsimp only
  rw [coe_prefixCommonNeighborsFinset]
  exact hv.ncard_inducedNeighborSet_le i hu'

/-- In a $\beta$-sequence, `v i` maximizes `G.degree` on `prefixCommonNeighbors G v i.1`. -/
theorem IsBetaSeq.degree_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {v : Fin r → V} (hv : IsBetaSeq G v) (i : Fin r) {u : V}
    (hu : u ∈ prefixCommonNeighbors G v i.1) :
    G.degree u ≤ G.degree (v i) := by
  simpa only [ncard_neighborSet] using hv.ncard_neighborSet_le i hu

/-- The initial vertex of a $\beta$-sequence maximizes `G.degree` over all vertices `u : V`. -/
theorem IsBetaSeq.degree_le_zero [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {v : Fin r → V} (hv : IsBetaSeq G v) (u : V) :
    G.degree u ≤ G.degree (v ⟨0, hv.pos⟩) := by
  simpa only [ncard_neighborSet] using hv.ncard_neighborSet_le_zero u

end Degree

section IsoAndWitnesses

variable {V W : Type*}

/-- Graph isomorphisms preserve and reflect $\alpha$-sequences under composition. -/
@[simp]
theorem Iso.isAlphaSeq_iff [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {r : ℕ} (v : Fin r → V) :
    IsAlphaSeq H (e ∘ v) ↔ IsAlphaSeq G v := by
  rw [PaperLib.SimpleGraph.isAlphaSeq_iff, PaperLib.SimpleGraph.isAlphaSeq_iff,
    Iso.isPrefixCliqueSeq_iff e]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  simp only [Iso.prefixCommonNeighbors_comp e, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Function.comp_apply, Iso.inducedNeighborSet_image e,
    Set.ncard_image_of_injective _ e.injective]

/-- Graph isomorphisms preserve and reflect $\beta$-sequences under composition. -/
@[simp]
theorem Iso.isBetaSeq_iff [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {r : ℕ} (v : Fin r → V) :
    IsBetaSeq H (e ∘ v) ↔ IsBetaSeq G v := by
  rw [PaperLib.SimpleGraph.isBetaSeq_iff, PaperLib.SimpleGraph.isBetaSeq_iff,
    Iso.isPrefixCliqueSeq_iff e]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  simp only [Iso.prefixCommonNeighbors_comp e, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Function.comp_apply, ← e.image_neighborSet,
    Set.ncard_image_of_injective _ e.injective]

/-- Positive witness: `id : Fin 3 → Fin 3` is an $\alpha$-sequence in `⊤`. -/
theorem isAlphaSeq_top_fin_three_id :
    IsAlphaSeq (⊤ : SimpleGraph (Fin 3)) id := by
  rw [isAlphaSeq_iff]
  refine ⟨by decide, isPrefixCliqueSeq_top_fin_three_id, fun i u hu ↦ ?_⟩
  have hind : ∀ x : Fin 3,
      inducedNeighborSet (⊤ : SimpleGraph (Fin 3))
          (prefixCommonNeighbors (⊤ : SimpleGraph (Fin 3)) id i.1) x =
        prefixCommonNeighbors (⊤ : SimpleGraph (Fin 3)) id i.1 \ {x} := by
    intro x
    ext y
    simp only [mem_inducedNeighborSet, top_adj, Set.mem_sdiff, Set.mem_singleton_iff]
    tauto
  rw [hind u, hind (id i), Set.ncard_sdiff_singleton_of_mem hu,
    Set.ncard_sdiff_singleton_of_mem (isPrefixCliqueSeq_top_fin_three_id i)]

/-- Negative witness: `id : Fin 3 → Fin 3` is not an $\alpha$-sequence in `⊥`. -/
theorem not_isAlphaSeq_bot_fin_three_id :
    ¬ IsAlphaSeq (⊥ : SimpleGraph (Fin 3)) id :=
  fun h ↦ not_isPrefixCliqueSeq_bot_fin_three_id h.isPrefixCliqueSeq

/-- Positive witness: `id : Fin 3 → Fin 3` is a $\beta$-sequence in `⊤`. -/
theorem isBetaSeq_top_fin_three_id :
    IsBetaSeq (⊤ : SimpleGraph (Fin 3)) id := by
  rw [isBetaSeq_iff]
  refine ⟨by decide, isPrefixCliqueSeq_top_fin_three_id, fun i u _ ↦ ?_⟩
  rw [neighborSet_top, neighborSet_top, Set.ncard_compl, Set.ncard_compl,
    Set.ncard_singleton, Set.ncard_singleton]

/-- Negative witness: `id : Fin 3 → Fin 3` is not a $\beta$-sequence in `⊥`. -/
theorem not_isBetaSeq_bot_fin_three_id :
    ¬ IsBetaSeq (⊥ : SimpleGraph (Fin 3)) id :=
  fun h ↦ not_isPrefixCliqueSeq_bot_fin_three_id h.isPrefixCliqueSeq

end IsoAndWitnesses

end AlphaBetaDefs

section Telescoping

open Function

/-! ### Telescoping common-neighborhood partition -/

section Core

variable {V : Type*}

/-- The `i`-th telescoping shell associated to a tuple `v : Fin r → V`:
`C_i \ C_{i+1}` for `i.1 + 1 < r`, and `C_{r-1}` at the final index `i.1 + 1 = r`. -/
@[expose]
def prefixTelescopingPart (G : SimpleGraph V) {r : ℕ} (v : Fin r → V) (i : Fin r) : Set V :=
  if i.1 + 1 < r then prefixCommonNeighbors G v i.1 \ prefixCommonNeighbors G v (i.1 + 1)
  else prefixCommonNeighbors G v (r - 1)

/-- Definitional expansion of `PaperLib.SimpleGraph.prefixTelescopingPart`. -/
lemma prefixTelescopingPart_def (G : SimpleGraph V) {r : ℕ} (v : Fin r → V) (i : Fin r) :
    prefixTelescopingPart G v i =
      if i.1 + 1 < r then prefixCommonNeighbors G v i.1 \ prefixCommonNeighbors G v (i.1 + 1)
      else prefixCommonNeighbors G v (r - 1) := rfl

/-- Evaluation of `prefixTelescopingPart` at non-final indices `i.1 + 1 < r`. -/
theorem prefixTelescopingPart_of_lt (G : SimpleGraph V) {r : ℕ} (v : Fin r → V)
    {i : Fin r} (hi : i.1 + 1 < r) :
    prefixTelescopingPart G v i =
      prefixCommonNeighbors G v i.1 \ prefixCommonNeighbors G v (i.1 + 1) := by
  simp only [prefixTelescopingPart_def, hi, ↓reduceIte]

/-- Evaluation of `prefixTelescopingPart` at the final index `¬ i.1 + 1 < r`. -/
theorem prefixTelescopingPart_of_not_lt (G : SimpleGraph V) {r : ℕ} (v : Fin r → V)
    {i : Fin r} (hi : ¬ i.1 + 1 < r) :
    prefixTelescopingPart G v i = prefixCommonNeighbors G v (r - 1) := by
  simp only [prefixTelescopingPart_def, hi, ↓reduceIte]

/-- Evaluation of `prefixTelescopingPart` at `Fin.last r`. -/
@[simp]
theorem prefixTelescopingPart_last (G : SimpleGraph V) {r : ℕ} (v : Fin (r + 1) → V) :
    prefixTelescopingPart G v (Fin.last r) = prefixCommonNeighbors G v r := by
  simp only [prefixTelescopingPart, Fin.val_last, Nat.lt_irrefl, ↓reduceIte,
    Nat.add_sub_cancel]

/-- Every telescoping part `prefixTelescopingPart G v i` is contained in
`prefixCommonNeighbors G v i.1`. -/
theorem prefixTelescopingPart_subset_prefixCommonNeighbors (G : SimpleGraph V) {r : ℕ}
    (v : Fin r → V) (i : Fin r) :
    prefixTelescopingPart G v i ⊆ prefixCommonNeighbors G v i.1 := by
  by_cases hi : i.1 + 1 < r
  · rw [prefixTelescopingPart_of_lt G v hi]
    exact Set.sdiff_subset
  · rw [prefixTelescopingPart_of_not_lt G v hi]
    have hieq : r - 1 = i.1 := by omega
    rw [hieq]

/-- For every non-final index `i.1 + 1 < r`, `prefixTelescopingPart G v i` is disjoint from
`G.neighborSet (v i)`. -/
theorem prefixTelescopingPart_subset_compl_neighborSet (G : SimpleGraph V) {r : ℕ}
    (v : Fin r → V) {i : Fin r} (hi : i.1 + 1 < r) :
    prefixTelescopingPart G v i ⊆ (G.neighborSet (v i))ᶜ := by
  rw [prefixTelescopingPart_of_lt G v hi,
    prefixCommonNeighbors_succ G v (lt_trans (Nat.lt_succ_self i.1) hi)]
  intro u hu hadj
  exact hu.2 ⟨hu.1, hadj⟩

/-- In a prefix clique sequence, every vertex `v i` lies in its own telescoping part
`prefixTelescopingPart G v i`. -/
theorem mem_prefixTelescopingPart_self {G : SimpleGraph V} {r : ℕ} {v : Fin r → V}
    (hv : IsPrefixCliqueSeq G v) (i : Fin r) :
    v i ∈ prefixTelescopingPart G v i := by
  by_cases hi : i.1 + 1 < r
  · rw [prefixTelescopingPart_of_lt G v hi]
    refine ⟨hv.mem_prefixCommonNeighbors i, fun hmem ↦ ?_⟩
    exact G.loopless.irrefl (v i)
      (PaperLib.SimpleGraph.mem_prefixCommonNeighbors.mp hmem i (Nat.lt_succ_self i.1))
  · rw [prefixTelescopingPart_of_not_lt G v hi]
    have hieq : r - 1 = i.1 := by omega
    rw [hieq]
    exact hv.mem_prefixCommonNeighbors i

/-- The telescoping parts `prefixTelescopingPart G v` are pairwise disjoint. -/
theorem pairwise_disjoint_prefixTelescopingPart (G : SimpleGraph V) {r : ℕ} (v : Fin r → V) :
    Pairwise (Disjoint on prefixTelescopingPart G v) := by
  have hlt : ∀ {a b : Fin r}, a < b →
      Disjoint (prefixTelescopingPart G v a) (prefixTelescopingPart G v b) := by
    intro a b hab
    have ha : a.1 + 1 < r := lt_of_le_of_lt hab b.isLt
    rw [prefixTelescopingPart_of_lt G v ha, Set.disjoint_left]
    intro u huA huB
    exact huA.2 (prefixCommonNeighbors_anti v hab
      (prefixTelescopingPart_subset_prefixCommonNeighbors G v b huB))
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt h
  · exact (hlt h).symm

/-- For `0 < r`, the telescoping parts `prefixTelescopingPart G v i` cover `Set.univ`. -/
theorem iUnion_prefixTelescopingPart (G : SimpleGraph V) {r : ℕ} (v : Fin r → V) (hr : 0 < r) :
    (⋃ i : Fin r, prefixTelescopingPart G v i) = Set.univ := by
  classical
  refine Set.eq_univ_iff_forall.mpr fun u ↦ ?_
  let s : Finset (Fin r) := Finset.univ.filter (fun i : Fin r ↦ u ∈ prefixCommonNeighbors G v i.1)
  have hs : s.Nonempty := ⟨⟨0, hr⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simp only [prefixCommonNeighbors_zero, Set.mem_univ]⟩⟩
  let m : Fin r := s.max' hs
  have hm : u ∈ prefixCommonNeighbors G v m.1 := (Finset.mem_filter.mp (s.max'_mem hs)).2
  refine Set.mem_iUnion.mpr ⟨m, ?_⟩
  by_cases hlt : m.1 + 1 < r
  · rw [prefixTelescopingPart_of_lt G v hlt]
    refine ⟨hm, fun hsucc ↦ ?_⟩
    have hmem_succ : ⟨m.1 + 1, hlt⟩ ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsucc⟩
    have hle : (⟨m.1 + 1, hlt⟩ : Fin r) ≤ m := s.le_max' _ hmem_succ
    exact (Nat.lt_succ_self m.1).not_ge hle
  · rw [prefixTelescopingPart_of_not_lt G v hlt]
    have hmeq : r - 1 = m.1 := by omega
    rwa [hmeq]

end Core

section Finite

variable {V : Type*} [Finite V]

/-- For every non-final index `i.1 + 1 < r`, `(G.neighborSet (v i)).ncard` is at most
`Nat.card V - (prefixTelescopingPart G v i).ncard`. -/
theorem ncard_neighborSet_le_card_sub_ncard_prefixTelescopingPart (G : SimpleGraph V) {r : ℕ}
    (v : Fin r → V) {i : Fin r} (hi : i.1 + 1 < r) :
    (G.neighborSet (v i)).ncard ≤ Nat.card V - (prefixTelescopingPart G v i).ncard := by
  have hsub : prefixTelescopingPart G v i ⊆ (G.neighborSet (v i))ᶜ :=
    prefixTelescopingPart_subset_compl_neighborSet G v hi
  have hle : (prefixTelescopingPart G v i).ncard ≤ (G.neighborSet (v i))ᶜ.ncard :=
    Set.ncard_le_ncard hsub
  rw [Set.ncard_compl] at hle
  have hdeg : (G.neighborSet (v i)).ncard ≤ Nat.card V := Set.ncard_le_card (G.neighborSet (v i))
  omega

/-- Every non-final telescoping part `prefixTelescopingPart G v i` (`i.1 + 1 < r`) of an
$\alpha$-sequence is a $\delta$-set in `G`. -/
theorem IsAlphaSeq.prefixTelescopingPart_isDeltaSet {G : SimpleGraph V} {r : ℕ}
    {v : Fin r → V} (hv : IsAlphaSeq G v) {i : Fin r} (hi : i.1 + 1 < r) :
    IsDeltaSet G (prefixTelescopingPart G v i) := by
  rw [prefixTelescopingPart_of_lt G v hi, isDeltaSet_iff]
  set A := prefixCommonNeighbors G v i.1
  set B := prefixCommonNeighbors G v (i.1 + 1)
  have hBA : B ⊆ A := prefixCommonNeighbors_anti v (Nat.le_succ i.1)
  have hB_eq : inducedNeighborSet G A (v i) = B := by
    rw [inducedNeighborSet_def, Set.inter_comm]
    exact (prefixCommonNeighbors_succ G v (lt_trans (Nat.lt_succ_self i.1) hi)).symm
  have hsdiff : (A \ B).ncard = A.ncard - B.ncard := Set.ncard_sdiff hBA
  have hleBA : B.ncard ≤ A.ncard := Set.ncard_le_ncard hBA
  have hleAV : A.ncard ≤ Nat.card V := Set.ncard_le_card A
  rw [hsdiff]
  intro u hu
  have huA : u ∈ A := hu.1
  have hind : (inducedNeighborSet G A u).ncard ≤ (inducedNeighborSet G A (v i)).ncard :=
    hv.ncard_inducedNeighborSet_le i huA
  rw [hB_eq] at hind
  have hout_sub : G.neighborSet u \ A ⊆ Aᶜ := fun _ hx ↦ hx.2
  have hout : (G.neighborSet u \ A).ncard ≤ Nat.card V - A.ncard := by
    have hcard := Set.ncard_le_ncard hout_sub
    rwa [Set.ncard_compl] at hcard
  have hsplit := ncard_inducedNeighborSet_add_ncard_sdiff_eq G A u
  have hsub_le : A.ncard - B.ncard ≤ Nat.card V := (Nat.sub_le _ _).trans hleAV
  omega

/-- If the final common neighborhood `prefixCommonNeighbors G v (r - 1)` of an $\alpha$-sequence
`v` is a $\delta$-set in `G`, then `prefixTelescopingPart G v` is a generalized partition of `G`. -/
theorem IsAlphaSeq.isGeneralizedPartition_prefixTelescopingPart {G : SimpleGraph V} {r : ℕ}
    {v : Fin r → V} (hv : IsAlphaSeq G v)
    (hlast : IsDeltaSet G (prefixCommonNeighbors G v (r - 1))) :
    IsGeneralizedPartition G (prefixTelescopingPart G v) := by
  refine ⟨fun i ↦ ?_, pairwise_disjoint_prefixTelescopingPart G v,
    iUnion_prefixTelescopingPart G v hv.pos⟩
  by_cases hi : i.1 + 1 < r
  · exact hv.prefixTelescopingPart_isDeltaSet hi
  · rwa [prefixTelescopingPart_of_not_lt G v hi]

/-- An $\alpha$-sequence `v : Fin r → V` whose final common neighborhood
`prefixCommonNeighbors G v (r - 1)` is a $\delta$-set witnesses that `G` is generalized
`r`-partite. -/
theorem IsAlphaSeq.isGeneralizedRPartite_of_isDeltaSet {G : SimpleGraph V} {r : ℕ}
    {v : Fin r → V} (hv : IsAlphaSeq G v)
    (hlast : IsDeltaSet G (prefixCommonNeighbors G v (r - 1))) :
    IsGeneralizedRPartite G r :=
  ⟨prefixTelescopingPart G v, hv.isGeneralizedPartition_prefixTelescopingPart hlast⟩

/-- An $\alpha$-sequence `v : Fin r → V` whose final common neighborhood
`prefixCommonNeighbors G v (r - 1)` is a $\delta$-set yields `genPartiteNum G ≤ r`. -/
theorem IsAlphaSeq.genPartiteNum_le_of_isDeltaSet {G : SimpleGraph V} {r : ℕ}
    {v : Fin r → V} (hv : IsAlphaSeq G v)
    (hlast : IsDeltaSet G (prefixCommonNeighbors G v (r - 1))) :
    genPartiteNum G ≤ r :=
  genPartiteNum_le_of_isGeneralizedRPartite (hv.isGeneralizedRPartite_of_isDeltaSet hlast)

end Finite

end Telescoping

section AlphaExtension

variable {V : Type*} [Finite V]

/-! ### Greedy extension of $\alpha$-sequences and $\varphi(G) \le \omega(G)$ -/

/-- Every graph on a nonempty finite vertex type admits an $\alpha$-sequence of length `1`. -/
theorem exists_isAlphaSeq_one [Nonempty V] (G : SimpleGraph V) :
    ∃ v : Fin 1 → V, IsAlphaSeq G v := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨x, -, hx⟩ := Finset.exists_max_image (Finset.univ : Finset V)
    (fun u ↦ (G.neighborSet u).ncard) Finset.univ_nonempty
  refine ⟨fun _ ↦ x, isAlphaSeq_iff.mpr ⟨Nat.one_pos, fun i j hij ↦ by omega, fun i u _ ↦ ?_⟩⟩
  have hi : i.1 = 0 := by omega
  simpa only [hi, prefixCommonNeighbors_zero, inducedNeighborSet_univ]
    using hx u (Finset.mem_univ u)

/-- Every $\alpha$-sequence `v : Fin s → V` extends to an $\alpha$-sequence `w : Fin r → V`
(`s ≤ r`) with empty final common neighborhood `prefixCommonNeighbors G w r = ∅`. -/
theorem IsAlphaSeq.exists_extension_prefixCommonNeighbors_eq_empty {G : SimpleGraph V} {s : ℕ}
    {v : Fin s → V} (hv : IsAlphaSeq G v) :
    ∃ (r : ℕ) (hr : s ≤ r) (w : Fin r → V),
      IsAlphaSeq G w ∧ prefixCommonNeighbors G w r = ∅ ∧
        (∀ i : Fin s, w (Fin.castLE hr i) = v i) := by
  classical
  let _ := Fintype.ofFinite V
  suffices hrec : ∀ (n s : ℕ) (v : Fin s → V),
      (prefixCommonNeighbors G v s).ncard = n → IsAlphaSeq G v →
        ∃ (r : ℕ) (hr : s ≤ r) (w : Fin r → V),
          IsAlphaSeq G w ∧ prefixCommonNeighbors G w r = ∅ ∧
            (∀ i : Fin s, w (Fin.castLE hr i) = v i) from
    hrec (prefixCommonNeighbors G v s).ncard s v rfl hv
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s v hn hv
    rcases Set.eq_empty_or_nonempty (prefixCommonNeighbors G v s) with hempty | hne
    · exact ⟨s, le_rfl, v, hv, hempty, fun i ↦ rfl⟩
    · let S : Finset V := Finset.univ.filter (· ∈ prefixCommonNeighbors G v s)
      have hSne : S.Nonempty := by
        obtain ⟨x, hx⟩ := hne
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
      obtain ⟨x, hxS, hxmax⟩ := Finset.exists_max_image S
        (fun u ↦ (inducedNeighborSet G (prefixCommonNeighbors G v s) u).ncard) hSne
      have hx : x ∈ prefixCommonNeighbors G v s := (Finset.mem_filter.mp hxS).2
      have hmax : ∀ u ∈ prefixCommonNeighbors G v s,
          (inducedNeighborSet G (prefixCommonNeighbors G v s) u).ncard ≤
            (inducedNeighborSet G (prefixCommonNeighbors G v s) x).ncard :=
        fun u hu ↦ hxmax u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)
      have hv' : IsAlphaSeq G (Fin.snoc v x) := hv.snoc hx hmax
      have hssub :
          prefixCommonNeighbors G (Fin.snoc v x) (s + 1) ⊂ prefixCommonNeighbors G v s := by
        rw [prefixCommonNeighbors_snoc_succ]
        refine Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_left, fun heq ↦ ?_⟩
        rw [← heq] at hx
        exact G.loopless.irrefl x hx.2
      have hlt : (prefixCommonNeighbors G (Fin.snoc v x) (s + 1)).ncard < n :=
        hn ▸ Set.ncard_lt_ncard hssub
      obtain ⟨r, hr', w, hw, hempty, hprefix⟩ :=
        ih _ hlt (s + 1) (Fin.snoc v x) rfl hv'
      refine ⟨r, Nat.le_of_succ_le hr', w, hw, hempty, fun i ↦ ?_⟩
      have hcast : Fin.castLE (Nat.le_of_succ_le hr') i = Fin.castLE hr' i.castSucc :=
        Fin.ext rfl
      rw [hcast, hprefix i.castSucc, Fin.snoc_castSucc]

/-- If `v : Fin r → V` is an $\alpha$-sequence with `prefixCommonNeighbors G v r = ∅`, then
`prefixCommonNeighbors G v (r - 1)` is an independent set in `G`. -/
theorem IsAlphaSeq.isIndepSet_prefixCommonNeighbors_pred_of_eq_empty {G : SimpleGraph V}
    {r : ℕ} {v : Fin r → V} (hv : IsAlphaSeq G v)
    (hempty : prefixCommonNeighbors G v r = ∅) :
    G.IsIndepSet (prefixCommonNeighbors G v (r - 1)) := by
  have hlast : r - 1 < r := Nat.sub_lt hv.pos Nat.one_pos
  have hsucc : prefixCommonNeighbors G v (r - 1) ∩ G.neighborSet (v ⟨r - 1, hlast⟩) = ∅ := by
    have hpred : r - 1 + 1 = r := Nat.sub_add_cancel hv.pos
    rw [← prefixCommonNeighbors_succ G v hlast, hpred, hempty]
  have hind_last : (inducedNeighborSet G (prefixCommonNeighbors G v (r - 1))
      (v ⟨r - 1, hlast⟩)).ncard = 0 := by
    rw [inducedNeighborSet_def, Set.inter_comm, hsucc, Set.ncard_empty]
  intro u hu w hw _ hadj
  have hle := hv.ncard_inducedNeighborSet_le ⟨r - 1, hlast⟩ hu
  rw [hind_last, Nat.le_zero, Set.ncard_eq_zero (Set.toFinite _)] at hle
  have hmem : w ∈ inducedNeighborSet G (prefixCommonNeighbors G v (r - 1)) u := ⟨hadj, hw⟩
  rw [hle] at hmem
  exact hmem

/-- If `v : Fin r → V` is an $\alpha$-sequence with `prefixCommonNeighbors G v r = ∅`, then
`prefixCommonNeighbors G v (r - 1)` is a $\delta$-set in `G`. -/
theorem IsAlphaSeq.isDeltaSet_prefixCommonNeighbors_pred_of_eq_empty {G : SimpleGraph V}
    {r : ℕ} {v : Fin r → V} (hv : IsAlphaSeq G v)
    (hempty : prefixCommonNeighbors G v r = ∅) :
    IsDeltaSet G (prefixCommonNeighbors G v (r - 1)) :=
  IsIndepSet.isDeltaSet (hv.isIndepSet_prefixCommonNeighbors_pred_of_eq_empty hempty)

/-- If an $\alpha$-sequence `v : Fin r → V` cannot be extended to an `(r + 1)`-clique, then
`prefixCommonNeighbors G v (r - 1)` is an independent set in `G`. -/
theorem IsAlphaSeq.isIndepSet_prefixCommonNeighbors_pred_of_not_exists_isNClique
    {G : SimpleGraph V} {r : ℕ} {v : Fin r → V} (hv : IsAlphaSeq G v)
    (hmax : ¬ ∃ K : Finset V, G.IsNClique (r + 1) K ∧ Set.range v ⊆ (K : Set V)) :
    G.IsIndepSet (prefixCommonNeighbors G v (r - 1)) :=
  hv.isIndepSet_prefixCommonNeighbors_pred_of_eq_empty
    (hv.isPrefixCliqueSeq.prefixCommonNeighbors_eq_empty_iff_not_exists_isNClique.mpr hmax)

/-- If an $\alpha$-sequence `v : Fin r → V` cannot be extended to an `(r + 1)`-clique, then
`prefixCommonNeighbors G v (r - 1)` is a $\delta$-set in `G`. -/
theorem IsAlphaSeq.isDeltaSet_prefixCommonNeighbors_pred_of_not_exists_isNClique
    {G : SimpleGraph V} {r : ℕ} {v : Fin r → V} (hv : IsAlphaSeq G v)
    (hmax : ¬ ∃ K : Finset V, G.IsNClique (r + 1) K ∧ Set.range v ⊆ (K : Set V)) :
    IsDeltaSet G (prefixCommonNeighbors G v (r - 1)) :=
  IsIndepSet.isDeltaSet (hv.isIndepSet_prefixCommonNeighbors_pred_of_not_exists_isNClique hmax)

/-- Every $\alpha$-sequence `v : Fin s → V` extends to an $\alpha$-sequence `w : Fin r → V`
(`s ≤ r`) whose penultimate common neighborhood `prefixCommonNeighbors G w (r - 1)` is a
$\delta$-set in `G`. -/
theorem IsAlphaSeq.exists_extension_isDeltaSet {G : SimpleGraph V} {s : ℕ} {v : Fin s → V}
    (hv : IsAlphaSeq G v) :
    ∃ (r : ℕ) (hr : s ≤ r) (w : Fin r → V),
      IsAlphaSeq G w ∧ IsDeltaSet G (prefixCommonNeighbors G w (r - 1)) ∧
        (∀ i : Fin s, w (Fin.castLE hr i) = v i) := by
  obtain ⟨r, hr, w, hw, hempty, hprefix⟩ := hv.exists_extension_prefixCommonNeighbors_eq_empty
  exact ⟨r, hr, w, hw, hw.isDeltaSet_prefixCommonNeighbors_pred_of_eq_empty hempty, hprefix⟩

/-- Every graph on a nonempty finite vertex type admits a maximal $\alpha$-sequence `w : Fin r → V`
with `prefixCommonNeighbors G w r = ∅`. -/
theorem exists_isAlphaSeq_prefixCommonNeighbors_eq_empty [Nonempty V] (G : SimpleGraph V) :
    ∃ (r : ℕ) (w : Fin r → V), IsAlphaSeq G w ∧ prefixCommonNeighbors G w r = ∅ := by
  obtain ⟨v₀, hv₀⟩ := exists_isAlphaSeq_one G
  obtain ⟨r, -, w, hw, hempty, -⟩ := hv₀.exists_extension_prefixCommonNeighbors_eq_empty
  exact ⟨r, w, hw, hempty⟩

/-- Every graph on a nonempty finite vertex type admits an $\alpha$-sequence `w : Fin r → V`
whose penultimate common neighborhood `prefixCommonNeighbors G w (r - 1)` is a $\delta$-set. -/
theorem exists_isAlphaSeq_isDeltaSet [Nonempty V] (G : SimpleGraph V) :
    ∃ (r : ℕ) (w : Fin r → V),
      IsAlphaSeq G w ∧ IsDeltaSet G (prefixCommonNeighbors G w (r - 1)) := by
  obtain ⟨r, w, hw, hempty⟩ := exists_isAlphaSeq_prefixCommonNeighbors_eq_empty G
  exact ⟨r, w, hw, hw.isDeltaSet_prefixCommonNeighbors_pred_of_eq_empty hempty⟩

/-- For every finite simple graph `G`, the generalized partition number is at most the clique
number: `genPartiteNum G ≤ G.cliqueNum`. -/
theorem genPartiteNum_le_cliqueNum (G : SimpleGraph V) : genPartiteNum G ≤ G.cliqueNum := by
  by_cases hV : Nonempty V
  · obtain ⟨r, w, hw, hdelta⟩ := exists_isAlphaSeq_isDeltaSet G
    exact (hw.genPartiteNum_le_of_isDeltaSet hdelta).trans hw.le_cliqueNum
  · have hEmpty : IsEmpty V := not_nonempty_iff.mp hV
    rw [genPartiteNum_of_isEmpty G, cliqueNum_of_isEmpty G]

end AlphaExtension

section BetaTheorems

open Function

/-! ### Khadzhiivanov--Nenov $\beta$-sequence theorems -/

section Helpers

private lemma sum_ncard_eq_card_of_partition {V ι : Type*} [Finite V] [Fintype ι]
    (P : ι → Set V) (hdisj : Pairwise (Disjoint on P)) (hunion : (⋃ i, P i) = Set.univ) :
    ∑ i : ι, (P i).ncard = Nat.card V := by
  classical
  have hsum : ∀ s : Finset ι, (⋃ i ∈ s, P i).ncard = ∑ i ∈ s, (P i).ncard := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert has, Set.ncard_union_eq, ih]
      refine Set.disjoint_iUnion₂_right.mpr fun b hbs ↦ hdisj ?_
      rintro rfl
      exact has hbs
  have huniv : (⋃ i ∈ (Finset.univ : Finset ι), P i) = Set.univ := by
    simpa only [Finset.mem_univ, Set.iUnion_true] using hunion
  rw [← hsum Finset.univ, huniv, Set.ncard_univ]

private lemma exists_partition_subset_of_ncard_le_sum {V ι : Type*} [Finite V]
    (s : Finset ι) (R : Set V) (a : ι → ℕ) (hR : R.ncard ≤ ∑ i ∈ s, a i) :
    ∃ f : ι → Set V,
      (∀ i, f i ⊆ R) ∧
      (∀ i, (f i).ncard ≤ a i) ∧
      Pairwise (Disjoint on f) ∧
      (⋃ i ∈ s, f i) = R ∧
      (∀ i ∉ s, f i = ∅) := by
  classical
  induction s using Finset.induction_on generalizing R with
  | empty =>
    rw [Finset.sum_empty, Nat.le_zero, Set.ncard_eq_zero] at hR
    subst hR
    exact ⟨fun _ ↦ ∅, fun _ ↦ Set.Subset.rfl, fun _ ↦ by simp,
      fun _ _ _ ↦ disjoint_bot_left, by simp, fun _ _ ↦ rfl⟩
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj] at hR
    obtain ⟨B, hBR, hBcard⟩ := Set.exists_subset_card_eq (min_le_right (a j) R.ncard)
    have hrem : (R \ B).ncard ≤ ∑ i ∈ s, a i := by
      rw [Set.ncard_sdiff hBR, hBcard]
      omega
    obtain ⟨f', hf'sub, hf'card, hf'disj, hf'union, hf'out⟩ := ih (R \ B) hrem
    refine ⟨fun i ↦ if i = j then B else f' i, fun i ↦ ?_, fun i ↦ ?_, ?_, ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact hBR
      · exact (hf'sub i).trans Set.sdiff_subset
    · dsimp only
      split_ifs with hij
      · subst hij
        rw [hBcard]
        exact min_le_left _ _
      · exact hf'card i
    · intro i₁ i₂ hne
      by_cases h1 : i₁ = j
      · subst h1
        have h2 : i₂ ≠ i₁ := hne.symm
        simp only [↓reduceIte, h2, Function.onFun]
        exact Set.disjoint_left.mpr fun x hxB hxf ↦ (hf'sub i₂ hxf).2 hxB
      · by_cases h2 : i₂ = j
        · subst h2
          simp only [h1, ↓reduceIte, Function.onFun]
          exact Set.disjoint_right.mpr fun x hxB hxf ↦ (hf'sub i₁ hxf).2 hxB
        · simp only [h1, h2, ↓reduceIte, Function.onFun]
          exact hf'disj hne
    · have hun : (⋃ i ∈ s, (if i = j then B else f' i)) = ⋃ i ∈ s, f' i := by
        refine Set.iUnion₂_congr fun i hi ↦ ?_
        have hij : i ≠ j := fun heq ↦ hj (heq ▸ hi)
        simp only [hij, ↓reduceIte]
      simp only [Finset.set_biUnion_insert, ↓reduceIte, hun, hf'union, Set.union_sdiff_cancel hBR]
    · intro i hi
      have hij : i ≠ j := fun heq ↦ hi (heq ▸ Finset.mem_insert_self j s)
      have his : i ∉ s := fun hmem ↦ hi (Finset.mem_insert_of_mem hmem)
      simp only [hij, ↓reduceIte, hf'out i his]

end Helpers

section Core

variable {V : Type*} [Finite V]

/-- Every non-final telescoping part `prefixTelescopingPart G v i` (`i.1 + 1 < r`) of a
$\beta$-sequence is a $\delta$-set in `G`. -/
theorem IsBetaSeq.prefixTelescopingPart_isDeltaSet {G : SimpleGraph V} {r : ℕ}
    {v : Fin r → V} (hv : IsBetaSeq G v) {i : Fin r} (hi : i.1 + 1 < r) :
    IsDeltaSet G (prefixTelescopingPart G v i) := by
  rw [isDeltaSet_iff]
  intro u hu
  have hu_prefix : u ∈ prefixCommonNeighbors G v i.1 :=
    prefixTelescopingPart_subset_prefixCommonNeighbors G v i hu
  exact (hv.ncard_neighborSet_le i hu_prefix).trans
    (ncard_neighborSet_le_card_sub_ncard_prefixTelescopingPart G v hi)

/-- If the final common neighborhood `prefixCommonNeighbors G v (r - 1)` of a $\beta$-sequence
`v` is a $\delta$-set in `G`, then `prefixTelescopingPart G v` is a generalized partition of `G`. -/
theorem IsBetaSeq.isGeneralizedPartition_prefixTelescopingPart {G : SimpleGraph V} {r : ℕ}
    {v : Fin r → V} (hv : IsBetaSeq G v)
    (hlast : IsDeltaSet G (prefixCommonNeighbors G v (r - 1))) :
    IsGeneralizedPartition G (prefixTelescopingPart G v) := by
  refine ⟨fun i ↦ ?_, pairwise_disjoint_prefixTelescopingPart G v,
    iUnion_prefixTelescopingPart G v hv.pos⟩
  by_cases hi : i.1 + 1 < r
  · exact hv.prefixTelescopingPart_isDeltaSet hi
  · rwa [prefixTelescopingPart_of_not_lt G v hi]

/-- If the final common neighborhood `prefixCommonNeighbors G v (r - 1)` of a $\beta$-sequence
`v` is a $\delta$-set in `G`, then `G` admits a generalized `r`-partition `P` with `v i ∈ P i`
for all `i : Fin r`. -/
theorem IsBetaSeq.exists_isGeneralizedPartition_mem_of_isDeltaSet {G : SimpleGraph V} {r : ℕ}
    {v : Fin r → V} (hv : IsBetaSeq G v)
    (hlast : IsDeltaSet G (prefixCommonNeighbors G v (r - 1))) :
    ∃ P : Fin r → Set V, IsGeneralizedPartition G P ∧ ∀ i : Fin r, v i ∈ P i :=
  ⟨prefixTelescopingPart G v, hv.isGeneralizedPartition_prefixTelescopingPart hlast,
    fun i ↦ mem_prefixTelescopingPart_self hv.isPrefixCliqueSeq i⟩

/-- If the final common neighborhood `prefixCommonNeighbors G v (r - 1)` of a $\beta$-sequence
`v` is a $\delta$-set in `G`, then
`∑ i : Fin r, (G.neighborSet (v i)).ncard ≤ (r - 1) * Nat.card V`. -/
theorem IsBetaSeq.sum_ncard_neighborSet_le_of_isDeltaSet {G : SimpleGraph V} {r : ℕ}
    {v : Fin r → V} (hv : IsBetaSeq G v)
    (hlast : IsDeltaSet G (prefixCommonNeighbors G v (r - 1))) :
    (∑ i : Fin r, (G.neighborSet (v i)).ncard) ≤ (r - 1) * Nat.card V := by
  have hP := hv.isGeneralizedPartition_prefixTelescopingPart hlast
  have hle : ∀ i : Fin r,
      (G.neighborSet (v i)).ncard + (prefixTelescopingPart G v i).ncard ≤ Nat.card V := fun i ↦
    isDeltaSet_iff_ncard_add.mp (hP.isDeltaSet i) (v i)
      (mem_prefixTelescopingPart_self hv.isPrefixCliqueSeq i)
  have hsum : (∑ i : Fin r, (G.neighborSet (v i)).ncard) +
      (∑ i : Fin r, (prefixTelescopingPart G v i).ncard) ≤ r * Nat.card V := by
    calc
      (∑ i : Fin r, (G.neighborSet (v i)).ncard) +
          (∑ i : Fin r, (prefixTelescopingPart G v i).ncard)
        = ∑ i : Fin r, ((G.neighborSet (v i)).ncard + (prefixTelescopingPart G v i).ncard) :=
          Finset.sum_add_distrib.symm
      _ ≤ ∑ _i : Fin r, Nat.card V := Finset.sum_le_sum fun i _ ↦ hle i
      _ = r * Nat.card V := by simp
  rw [hP.sum_ncard_eq] at hsum
  have hmul : (r - 1) * Nat.card V + Nat.card V = r * Nat.card V := by
    have hadd : (r - 1) + 1 = r := Nat.sub_add_cancel hv.pos
    calc
      (r - 1) * Nat.card V + Nat.card V = ((r - 1) + 1) * Nat.card V := by rw [Nat.add_one_mul]
      _ = r * Nat.card V := by rw [hadd]
  omega

/-- Double-counting bound: if `v : Fin r → V` satisfies `prefixCommonNeighbors G v r = ∅`, then
`∑ i : Fin r, (G.neighborSet (v i)).ncard ≤ (r - 1) * Nat.card V`. -/
theorem sum_ncard_neighborSet_le_of_prefixCommonNeighbors_eq_empty (G : SimpleGraph V) {r : ℕ}
    (v : Fin r → V) (hempty : prefixCommonNeighbors G v r = ∅) :
    (∑ i : Fin r, (G.neighborSet (v i)).ncard) ≤ (r - 1) * Nat.card V := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | _hr
  · have hEmpty : IsEmpty V := by
      refine ⟨fun u ↦ ?_⟩
      have hu : u ∈ prefixCommonNeighbors G v 0 := by
        simp only [prefixCommonNeighbors_zero, Set.mem_univ]
      rw [hempty] at hu
      exact hu
    simp [Nat.card_of_isEmpty]
  · let _ := Fintype.ofFinite V
    have hncard_sum : ∀ i : Fin r,
        (G.neighborSet (v i)).ncard = ∑ u : V, if G.Adj (v i) u then 1 else 0 := by
      intro i
      rw [ncard_neighborSet, _root_.SimpleGraph.degree,
        _root_.SimpleGraph.neighborFinset_eq_filter, Finset.card_filter]
    have hrow : ∀ u : V, (∑ i : Fin r, if G.Adj (v i) u then 1 else 0) ≤ r - 1 := by
      intro u
      have hu : u ∉ prefixCommonNeighbors G v r := by
        rw [hempty]
        exact Set.notMem_empty u
      rw [mem_prefixCommonNeighbors] at hu
      push Not at hu
      obtain ⟨i₀, -, hi₀⟩ := hu
      have hsub : Finset.univ.filter (fun i : Fin r ↦ G.Adj (v i) u) ⊆ Finset.univ.erase i₀ := by
        intro i hi
        refine Finset.mem_erase.mpr ⟨fun heq ↦ hi₀ (heq ▸ (Finset.mem_filter.mp hi).2),
          Finset.mem_univ i⟩
      calc
        (∑ i : Fin r, if G.Adj (v i) u then 1 else 0)
          = (Finset.univ.filter (fun i : Fin r ↦ G.Adj (v i) u)).card :=
            (Finset.card_filter _ _).symm
        _ ≤ (Finset.univ.erase i₀).card := Finset.card_le_card hsub
        _ = r - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ i₀)]
    calc
      ∑ i : Fin r, (G.neighborSet (v i)).ncard
        = ∑ i : Fin r, ∑ u : V, if G.Adj (v i) u then 1 else 0 :=
          Finset.sum_congr rfl fun i _ ↦ hncard_sum i
      _ = ∑ u : V, ∑ i : Fin r, if G.Adj (v i) u then 1 else 0 := Finset.sum_comm
      _ ≤ ∑ _u : V, (r - 1) := Finset.sum_le_sum fun u _ ↦ hrow u
      _ = (r - 1) * Nat.card V := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card]

/-- If a prefix clique sequence `v : Fin r → V` is not contained in any `(r + 1)`-clique of `G`,
then `∑ i : Fin r, (G.neighborSet (v i)).ncard ≤ (r - 1) * Nat.card V`. -/
theorem IsPrefixCliqueSeq.sum_ncard_neighborSet_le_of_not_exists_isNClique {G : SimpleGraph V}
    {r : ℕ} {v : Fin r → V} (hv : IsPrefixCliqueSeq G v)
    (hmax : ¬ ∃ K : Finset V, G.IsNClique (r + 1) K ∧ Set.range v ⊆ (K : Set V)) :
    (∑ i : Fin r, (G.neighborSet (v i)).ncard) ≤ (r - 1) * Nat.card V :=
  sum_ncard_neighborSet_le_of_prefixCommonNeighbors_eq_empty G v
    (hv.prefixCommonNeighbors_eq_empty_iff_not_exists_isNClique.mpr hmax)

/-- Khadzhiivanov--Nenov redistribution theorem: if a $\beta$-sequence `v : Fin r → V` satisfies
`∑ i : Fin r, (G.neighborSet (v i)).ncard ≤ (r - 1) * Nat.card V`, then `G` admits a generalized
`r`-partition `U` with `v i ∈ U i` for every `i : Fin r`. -/
theorem IsBetaSeq.exists_isGeneralizedPartition_mem_of_sum_ncard_neighborSet_le
    {G : SimpleGraph V} {r : ℕ} {v : Fin r → V} (hv : IsBetaSeq G v)
    (hsum : (∑ i : Fin r, (G.neighborSet (v i)).ncard) ≤ (r - 1) * Nat.card V) :
    ∃ U : Fin r → Set V, IsGeneralizedPartition G U ∧ ∀ i : Fin r, v i ∈ U i := by
  let last : Fin r := ⟨r - 1, Nat.sub_lt hv.pos Nat.one_pos⟩
  let P : Fin r → Set V := prefixTelescopingPart G v
  let c : Fin r → ℕ := fun i ↦ Nat.card V - (G.neighborSet (v i)).ncard
  have hdisjP : Pairwise (Disjoint on P) := pairwise_disjoint_prefixTelescopingPart G v
  have hunionP : (⋃ i, P i) = Set.univ := iUnion_prefixTelescopingPart G v hv.pos
  have hsumP : ∑ i : Fin r, (P i).ncard = Nat.card V :=
    sum_ncard_eq_card_of_partition P hdisjP hunionP
  have hdeg_lt : ∀ i : Fin r, (G.neighborSet (v i)).ncard < Nat.card V := by
    intro i
    have hsub : G.neighborSet (v i) ⊆ ({v i}ᶜ : Set V) := fun _ hadj ↦ hadj.ne'
    have hle : (G.neighborSet (v i)).ncard ≤ Nat.card V - 1 := by
      have hcard := Set.ncard_le_ncard hsub
      rwa [Set.ncard_compl, Set.ncard_singleton] at hcard
    have hpos : 0 < Nat.card V := Nat.card_pos_iff.mpr ⟨⟨v i⟩, inferInstance⟩
    omega
  have hc_pos : ∀ i : Fin r, 1 ≤ c i := fun i ↦ by dsimp [c]; have := hdeg_lt i; omega
  have hc_add : ∀ i : Fin r, (G.neighborSet (v i)).ncard + c i = Nat.card V := fun i ↦ by
    dsimp [c]; have := hdeg_lt i; omega
  have hne_last_lt : ∀ i : Fin r, i ≠ last → i.1 + 1 < r := fun i hi ↦ by
    have hne : i.1 ≠ r - 1 := fun heq ↦ hi (Fin.ext heq)
    omega
  have hV_le_c : ∀ i : Fin r, i ≠ last → (P i).ncard ≤ c i := fun i hi ↦ by
    have hlt := hne_last_lt i hi
    have hnc := ncard_neighborSet_le_card_sub_ncard_prefixTelescopingPart G v hlt
    have hPc : (P i).ncard ≤ Nat.card V := Set.ncard_le_card (P i)
    dsimp [P, c] at hPc ⊢
    omega
  by_cases hlast_le : (P last).ncard ≤ c last
  · refine ⟨P, ⟨fun i ↦ ?_, hdisjP, hunionP⟩, fun i ↦
        mem_prefixTelescopingPart_self hv.isPrefixCliqueSeq i⟩
    by_cases hi : i = last
    · subst hi
      rw [isDeltaSet_iff_ncard_add]
      intro u hu
      have hu' : u ∈ prefixCommonNeighbors G v (r - 1) :=
        prefixTelescopingPart_subset_prefixCommonNeighbors G v last hu
      have hdu := hv.ncard_neighborSet_le last hu'
      have hadd := hc_add last
      omega
    · exact hv.prefixTelescopingPart_isDeltaSet (hne_last_lt i hi)
  · have hlast_gt : c last < (P last).ncard := Nat.lt_of_not_ge hlast_le
    have hv_last : v last ∈ P last := mem_prefixTelescopingPart_self hv.isPrefixCliqueSeq last
    obtain ⟨U_last, hvU, hUsub, hUcard⟩ := Set.exists_subsuperset_card_eq
      (Set.singleton_subset_iff.mpr hv_last) (by simpa only [Set.ncard_singleton] using hc_pos last)
      hlast_gt.le
    let R : Set V := P last \ U_last
    have hRcard : R.ncard = (P last).ncard - c last := by
      rw [Set.ncard_sdiff hUsub, hUcard]
    have hsum_c : Nat.card V ≤ ∑ i : Fin r, c i := by
      have htot : (∑ i : Fin r, (G.neighborSet (v i)).ncard) + (∑ i : Fin r, c i) =
          r * Nat.card V := by
        rw [← Finset.sum_add_distrib]
        simp only [hc_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hmul : Nat.card V + (r - 1) * Nat.card V = r * Nat.card V := by
        have hadd : 1 + (r - 1) = r := by
          have := hv.pos
          omega
        calc
          Nat.card V + (r - 1) * Nat.card V = (1 + (r - 1)) * Nat.card V := by
            rw [Nat.add_mul, one_mul]
          _ = r * Nat.card V := by rw [hadd]
      omega
    let s : Finset (Fin r) := Finset.univ.erase last
    have hR_le_sum : R.ncard ≤ ∑ i ∈ s, (c i - (P i).ncard) := by
      have hP_split : (P last).ncard + ∑ i ∈ s, (P i).ncard = Nat.card V := by
        rw [← hsumP, Finset.add_sum_erase Finset.univ (fun i ↦ (P i).ncard) (Finset.mem_univ last)]
      have hc_split : c last + ∑ i ∈ s, c i = ∑ i : Fin r, c i :=
        Finset.add_sum_erase Finset.univ c (Finset.mem_univ last)
      have hdiff_sum : (∑ i ∈ s, (c i - (P i).ncard)) + ∑ i ∈ s, (P i).ncard = ∑ i ∈ s, c i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        exact Nat.sub_add_cancel (hV_le_c i (Finset.mem_erase.mp hi).1)
      have _hcle : c last ≤ (P last).ncard := hlast_gt.le
      rw [hRcard]
      omega
    obtain ⟨R_part, hRsub, hRpart_card, hRdisj, hRunion, _hRout⟩ :=
      exists_partition_subset_of_ncard_le_sum s R (fun i ↦ c i - (P i).ncard) hR_le_sum
    have hR_in_Plast : ∀ i : Fin r, R_part i ⊆ P last := fun i ↦ (hRsub i).trans Set.sdiff_subset
    let U : Fin r → Set V := fun i ↦ if i = last then U_last else P i ∪ R_part i
    refine ⟨U, ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩, fun i ↦ ?_⟩
    · by_cases hi : i = last
      · subst hi
        simp only [U, ↓reduceIte, isDeltaSet_iff_ncard_add, hUcard]
        intro u hu
        have hu' : u ∈ prefixCommonNeighbors G v (r - 1) :=
          prefixTelescopingPart_subset_prefixCommonNeighbors G v last (hUsub hu)
        exact Nat.add_le_add_right (hv.ncard_neighborSet_le last hu') (c last) |>.trans_eq
          (hc_add last)
      · simp only [U, hi, ↓reduceIte, isDeltaSet_iff_ncard_add]
        intro u hu
        have hdisjPR : Disjoint (P i) (R_part i) :=
          (hdisjP hi).mono_right (hR_in_Plast i)
        have hUcard_i : (P i ∪ R_part i).ncard ≤ c i := by
          rw [Set.ncard_union_eq hdisjPR]
          have hle := hRpart_card i
          have hPc := hV_le_c i hi
          omega
        have hu_prefix : u ∈ prefixCommonNeighbors G v i.1 := by
          rcases hu with huP | huR
          · exact prefixTelescopingPart_subset_prefixCommonNeighbors G v i huP
          · have huPlast : u ∈ prefixCommonNeighbors G v last.1 :=
              prefixTelescopingPart_subset_prefixCommonNeighbors G v last (hR_in_Plast i huR)
            exact prefixCommonNeighbors_anti v (Nat.le_sub_one_of_lt i.isLt) huPlast
        exact (Nat.add_le_add (hv.ncard_neighborSet_le i hu_prefix) hUcard_i).trans_eq (hc_add i)
    · by_cases hi : i = last
      · subst hi
        have hj : j ≠ last := hij.symm
        simp only [U, ↓reduceIte, hj, Function.onFun]
        refine Disjoint.union_right ?_ ?_
        · exact (hdisjP hj.symm).mono_left hUsub
        · exact Set.disjoint_right.mpr fun x hxR hxU ↦ (hRsub j hxR).2 hxU
      · by_cases hj : j = last
        · subst hj
          simp only [U, hi, ↓reduceIte, Function.onFun]
          refine Disjoint.union_left ?_ ?_
          · exact (hdisjP hi).mono_right hUsub
          · exact Set.disjoint_left.mpr fun x hxR hxU ↦ (hRsub i hxR).2 hxU
        · simp only [U, hi, hj, ↓reduceIte, Function.onFun]
          refine Disjoint.union_left (Disjoint.union_right (hdisjP hij) ?_)
            (Disjoint.union_right ?_ (hRdisj hij))
          · exact (hdisjP hi).mono_right (hR_in_Plast j)
          · exact (hdisjP hj).symm.mono_left (hR_in_Plast i)
    · refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
      have hx : x ∈ ⋃ i : Fin r, P i := hunionP ▸ Set.mem_univ x
      rcases Set.mem_iUnion.mp hx with ⟨i, hiP⟩
      by_cases hi : i = last
      · subst hi
        by_cases hxU : x ∈ U_last
        · exact Set.mem_iUnion.mpr ⟨last, by simp only [U, ↓reduceIte, hxU]⟩
        · have hxR : x ∈ R := ⟨hiP, hxU⟩
          rw [← hRunion] at hxR
          rcases Set.mem_iUnion₂.mp hxR with ⟨j, hj_s, hjR⟩
          have hj_ne : j ≠ last := (Finset.mem_erase.mp hj_s).1
          exact Set.mem_iUnion.mpr ⟨j, by simp only [U, hj_ne, ↓reduceIte, Set.mem_union, hjR,
            or_true]⟩
      · exact Set.mem_iUnion.mpr ⟨i, by simp only [U, hi, ↓reduceIte, Set.mem_union, hiP,
          true_or]⟩
    · by_cases hi : i = last
      · subst hi
        simpa only [U, ↓reduceIte] using hvU (Set.mem_singleton (v last))
      · simp only [U, hi, ↓reduceIte, Set.mem_union]
        exact Or.inl (mem_prefixTelescopingPart_self hv.isPrefixCliqueSeq i)

/-- Under the Khadzhiivanov--Nenov degree-sum threshold
`∑ i : Fin r, (G.neighborSet (v i)).ncard ≤ (r - 1) * Nat.card V`, any $\beta$-sequence
`v : Fin r → V` witnesses that `G` is generalized `r`-partite. -/
theorem IsBetaSeq.isGeneralizedRPartite_of_sum_ncard_neighborSet_le {G : SimpleGraph V} {r : ℕ}
    {v : Fin r → V} (hv : IsBetaSeq G v)
    (hsum : (∑ i : Fin r, (G.neighborSet (v i)).ncard) ≤ (r - 1) * Nat.card V) :
    IsGeneralizedRPartite G r :=
  let ⟨U, hU, _⟩ := hv.exists_isGeneralizedPartition_mem_of_sum_ncard_neighborSet_le hsum
  ⟨U, hU⟩

/-- Under the Khadzhiivanov--Nenov degree-sum threshold
`∑ i : Fin r, (G.neighborSet (v i)).ncard ≤ (r - 1) * Nat.card V`, any $\beta$-sequence
`v : Fin r → V` yields `genPartiteNum G ≤ r`. -/
theorem IsBetaSeq.genPartiteNum_le_of_sum_ncard_neighborSet_le {G : SimpleGraph V} {r : ℕ}
    {v : Fin r → V} (hv : IsBetaSeq G v)
    (hsum : (∑ i : Fin r, (G.neighborSet (v i)).ncard) ≤ (r - 1) * Nat.card V) :
    genPartiteNum G ≤ r :=
  genPartiteNum_le_of_isGeneralizedRPartite
    (hv.isGeneralizedRPartite_of_sum_ncard_neighborSet_le hsum)

/-- Any maximal $\beta$-sequence `v : Fin r → V` (`prefixCommonNeighbors G v r = ∅`) yields
`genPartiteNum G ≤ r`. -/
theorem IsBetaSeq.genPartiteNum_le_of_prefixCommonNeighbors_eq_empty {G : SimpleGraph V} {r : ℕ}
    {v : Fin r → V} (hv : IsBetaSeq G v) (hempty : prefixCommonNeighbors G v r = ∅) :
    genPartiteNum G ≤ r :=
  hv.genPartiteNum_le_of_sum_ncard_neighborSet_le
    (sum_ncard_neighborSet_le_of_prefixCommonNeighbors_eq_empty G v hempty)

/-- Any $\beta$-sequence `v : Fin r → V` not contained in any `(r + 1)`-clique of `G` yields
`genPartiteNum G ≤ r`. -/
theorem IsBetaSeq.genPartiteNum_le_of_not_exists_isNClique {G : SimpleGraph V} {r : ℕ}
    {v : Fin r → V} (hv : IsBetaSeq G v)
    (hmax : ¬ ∃ K : Finset V, G.IsNClique (r + 1) K ∧ Set.range v ⊆ (K : Set V)) :
    genPartiteNum G ≤ r :=
  hv.genPartiteNum_le_of_sum_ncard_neighborSet_le
    (hv.isPrefixCliqueSeq.sum_ncard_neighborSet_le_of_not_exists_isNClique hmax)

end Core

section Degree

variable {V : Type*}

/-- Degree version of the $\delta$-set degree-sum bound for $\beta$-sequences. -/
theorem IsBetaSeq.sum_degree_le_of_isDeltaSet [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {v : Fin r → V} (hv : IsBetaSeq G v)
    (hlast : IsDeltaSet G (prefixCommonNeighbors G v (r - 1))) :
    (∑ i : Fin r, G.degree (v i)) ≤ (r - 1) * Fintype.card V := by
  simpa only [← ncard_neighborSet, ← Nat.card_eq_fintype_card] using
    hv.sum_ncard_neighborSet_le_of_isDeltaSet hlast

/-- Degree version of the non-extendable prefix clique sequence degree-sum bound. -/
theorem IsPrefixCliqueSeq.sum_degree_le_of_not_exists_isNClique [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} {v : Fin r → V} (hv : IsPrefixCliqueSeq G v)
    (hmax : ¬ ∃ K : Finset V, G.IsNClique (r + 1) K ∧ Set.range v ⊆ (K : Set V)) :
    (∑ i : Fin r, G.degree (v i)) ≤ (r - 1) * Fintype.card V := by
  simpa only [← ncard_neighborSet, ← Nat.card_eq_fintype_card] using
    hv.sum_ncard_neighborSet_le_of_not_exists_isNClique hmax

/-- Degree version of the Khadzhiivanov--Nenov redistribution theorem: if a $\beta$-sequence
`v : Fin r → V` satisfies `∑ i : Fin r, G.degree (v i) ≤ (r - 1) * Fintype.card V`, then `G` is
generalized `r`-partite. -/
theorem IsBetaSeq.isGeneralizedRPartite_of_sum_degree_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} {v : Fin r → V} (hv : IsBetaSeq G v)
    (hsum : (∑ i : Fin r, G.degree (v i)) ≤ (r - 1) * Fintype.card V) :
    IsGeneralizedRPartite G r := by
  refine hv.isGeneralizedRPartite_of_sum_ncard_neighborSet_le ?_
  simpa only [ncard_neighborSet, Nat.card_eq_fintype_card] using hsum

/-- Degree version of the Khadzhiivanov--Nenov bound `genPartiteNum G ≤ r` for
$\beta$-sequences. -/
theorem IsBetaSeq.genPartiteNum_le_of_sum_degree_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} {v : Fin r → V} (hv : IsBetaSeq G v)
    (hsum : (∑ i : Fin r, G.degree (v i)) ≤ (r - 1) * Fintype.card V) :
    genPartiteNum G ≤ r :=
  genPartiteNum_le_of_isGeneralizedRPartite (hv.isGeneralizedRPartite_of_sum_degree_le hsum)

end Degree

end BetaTheorems

end PaperLib.SimpleGraph
