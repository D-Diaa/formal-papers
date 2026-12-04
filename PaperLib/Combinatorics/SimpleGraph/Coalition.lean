module

public import PaperLib.Combinatorics.Domination.Basic

/-!
# Total $k$-Domination, $k$-Tuple Domination, and Coalition Partitions

Reusable foundations for total $k$-domination, $k$-tuple (closed-neighborhood) domination,
total $k$-domatic partitions and numbers, total $k$-coalition partitions, graphs, and numbers,
and double coalition partitions, graphs, and numbers on canonical Mathlib `SimpleGraph` carriers.

## Main declarations

- **Finite set-partition helpers**: `PaperLib.SimpleGraph.finpartitionSetEquiv`,
  `PaperLib.SimpleGraph.card_finpartitionSetEquiv`,
  `PaperLib.SimpleGraph.exists_mem_part_of_finpartition`,
  `PaperLib.SimpleGraph.eq_of_mem_finpartition_parts`,
  `PaperLib.SimpleGraph.sum_ncard_inter_parts`, `PaperLib.SimpleGraph.sum_ncard_parts`,
  `PaperLib.SimpleGraph.card_parts_le_natCard_of_finpartition`,
  `PaperLib.SimpleGraph.card_parts_le_card_of_finpartition`.
- **Total $k$-domination and $k$-tuple domination**:
  - `PaperLib.SimpleGraph.IsTotalKDominating`, `PaperLib.SimpleGraph.isTotalKDominating_def`,
    `PaperLib.SimpleGraph.isTotalKDominating_iff_ncard`,
    `PaperLib.SimpleGraph.isTotalKDominating_coe_iff_card`,
    `PaperLib.SimpleGraph.IsTotalKDominating.mono`,
    `PaperLib.SimpleGraph.IsTotalKDominating.of_le_k`,
    `PaperLib.SimpleGraph.IsTotalKDominating.of_graph_le`,
    `PaperLib.SimpleGraph.isTotalKDominating_univ_of_minDegree_ge`,
    `PaperLib.SimpleGraph.not_isTotalKDominating_empty`,
    `PaperLib.SimpleGraph.IsTotalKDominating.le_ncard`,
    `PaperLib.SimpleGraph.Iso.isTotalKDominating_image_iff`,
    `PaperLib.SimpleGraph.IsMinimalTotalKDominating`,
    `PaperLib.SimpleGraph.isMinimalTotalKDominating_iff`,
    `PaperLib.SimpleGraph.exists_minimal_isTotalKDominating`.
  - `PaperLib.SimpleGraph.IsKTupleDominating`, `PaperLib.SimpleGraph.isKTupleDominating_def`,
    `PaperLib.SimpleGraph.isKTupleDominating_iff_ncard`,
    `PaperLib.SimpleGraph.isKTupleDominating_coe_iff_card`,
    `PaperLib.SimpleGraph.IsKTupleDominating.mono`,
    `PaperLib.SimpleGraph.isKTupleDominating_univ_of_minDegree_ge`,
    `PaperLib.SimpleGraph.not_isKTupleDominating_empty`,
    `PaperLib.SimpleGraph.IsKTupleDominating.le_ncard`,
    `PaperLib.SimpleGraph.Iso.isKTupleDominating_image_iff`,
    `PaperLib.SimpleGraph.IsDoubleDominating`, `PaperLib.SimpleGraph.isDoubleDominating_def`,
    `PaperLib.SimpleGraph.isDoubleDominating_iff_ncard`,
    `PaperLib.SimpleGraph.isDoubleDominating_coe_iff_card`,
    `PaperLib.SimpleGraph.IsDoubleDominating.mono`,
    `PaperLib.SimpleGraph.IsDoubleDominating.le_ncard`,
    `PaperLib.SimpleGraph.isDoubleDominating_univ_of_minDegree_ge`,
    `PaperLib.SimpleGraph.Iso.isDoubleDominating_image_iff`,
    `PaperLib.SimpleGraph.IsMinimalDoubleDominating`,
    `PaperLib.SimpleGraph.isMinimalDoubleDominating_iff`,
    `PaperLib.SimpleGraph.exists_minimal_isDoubleDominating`.
- **Total $k$-domatic partitions and number**:
  - `PaperLib.SimpleGraph.IsTotalKDomaticPartition`,
    `PaperLib.SimpleGraph.isTotalKDomaticPartition_iff`,
    `PaperLib.SimpleGraph.totalKDomaticNum`, `PaperLib.SimpleGraph.totalKDomaticNum_def`,
    `PaperLib.SimpleGraph.card_le_totalKDomaticNum`,
    `PaperLib.SimpleGraph.exists_isTotalKDomaticPartition_card_eq`,
    `PaperLib.SimpleGraph.one_le_totalKDomaticNum`, `PaperLib.SimpleGraph.Iso.totalKDomaticNum_eq`.
- **Total $k$-coalitions, partitions, graphs, and number**:
  - `PaperLib.SimpleGraph.IsTotalKCoalition`, `PaperLib.SimpleGraph.isTotalKCoalition_iff`,
    `PaperLib.SimpleGraph.IsTotalKCoalition.symm`, `PaperLib.SimpleGraph.IsTotalKCoalition.ne`,
    `PaperLib.SimpleGraph.IsTotalKCoalition.card_union_ge`,
    `PaperLib.SimpleGraph.IsTotalKCoalitionPartition`,
    `PaperLib.SimpleGraph.isTotalKCoalitionPartition_iff`,
    `PaperLib.SimpleGraph.IsTotalKCoalitionPartition.two_le_card`,
    `PaperLib.SimpleGraph.totalKCoalitionGraph`, `PaperLib.SimpleGraph.totalKCoalitionGraph_adj`,
    `PaperLib.SimpleGraph.totalKCoalitionNum`, `PaperLib.SimpleGraph.totalKCoalitionNum_def`,
    `PaperLib.SimpleGraph.card_le_totalKCoalitionNum`,
    `PaperLib.SimpleGraph.totalKCoalitionNum_le_iff`,
    `PaperLib.SimpleGraph.exists_isTotalKCoalitionPartition_card_eq`,
    `PaperLib.SimpleGraph.exists_isTotalKCoalitionPartition_of_pos`,
    `PaperLib.SimpleGraph.Iso.totalKCoalitionNum_eq`.
- **Double coalitions, partitions, graphs, and number**:
  - `PaperLib.SimpleGraph.IsDoubleCoalition`, `PaperLib.SimpleGraph.isDoubleCoalition_iff`,
    `PaperLib.SimpleGraph.IsDoubleCoalition.symm`, `PaperLib.SimpleGraph.IsDoubleCoalition.ne`,
    `PaperLib.SimpleGraph.IsDoubleCoalition.card_union_ge`,
    `PaperLib.SimpleGraph.IsDoubleCoalitionPartition`,
    `PaperLib.SimpleGraph.isDoubleCoalitionPartition_iff`,
    `PaperLib.SimpleGraph.IsDoubleCoalitionPartition.two_le_card`,
    `PaperLib.SimpleGraph.doubleCoalitionGraph`, `PaperLib.SimpleGraph.doubleCoalitionGraph_adj`,
    `PaperLib.SimpleGraph.doubleCoalitionNum`, `PaperLib.SimpleGraph.doubleCoalitionNum_def`,
    `PaperLib.SimpleGraph.card_le_doubleCoalitionNum`,
    `PaperLib.SimpleGraph.doubleCoalitionNum_le_iff`,
    `PaperLib.SimpleGraph.exists_isDoubleCoalitionPartition_card_eq`,
    `PaperLib.SimpleGraph.exists_isDoubleCoalitionPartition_of_pos`,
    `PaperLib.SimpleGraph.Iso.doubleCoalitionNum_eq`.
- **Nontrivial intended-domain sanity checks**:
  - `PaperLib.SimpleGraph.isTotalKDominating_top_fin_four`,
    `PaperLib.SimpleGraph.isTotalKCoalitionPartition_top_fin_four`,
    `PaperLib.SimpleGraph.isDoubleCoalitionPartition_top_fin_four`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Finite Set-Partition Helpers -/

section PartitionHelpers

variable {V W : Type*}

/-- Every vertex belongs to at least one part of a finite partition of `Set.univ`. -/
lemma exists_mem_part_of_finpartition (Ω : Finpartition (Set.univ : Set V)) (v : V) :
    ∃ A ∈ Ω.parts, v ∈ A := by
  have hmem : v ∈ Ω.parts.sup id := by rw [Ω.sup_parts]; trivial
  rw [Finset.sup_eq_iSup] at hmem
  simpa [Set.iSup_eq_iUnion, Set.mem_iUnion] using hmem

/-- Every part of a finite partition of `Set.univ` is nonempty. -/
private lemma nonempty_of_mem_finpartition_parts (Ω : Finpartition (Set.univ : Set V)) {A : Set V}
    (hA : A ∈ Ω.parts) : A.Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun h ↦ Ω.bot_notMem (by rwa [Set.bot_eq_empty, ← h])

/-- Two parts of a finite partition of `Set.univ` sharing a vertex must be equal. -/
lemma eq_of_mem_finpartition_parts (Ω : Finpartition (Set.univ : Set V)) {A B : Set V}
    (hA : A ∈ Ω.parts) (hB : B ∈ Ω.parts) {v : V} (hvA : v ∈ A) (hvB : v ∈ B) : A = B := by
  by_contra hne
  exact Set.disjoint_left.mp (Ω.disjoint hA hB hne) hvA hvB

/-- The sum of `ncard` of intersections of `S` with the parts of a `Finpartition` of `Set.univ`
equals `S.ncard`. -/
theorem sum_ncard_inter_parts [Finite V] (Ω : Finpartition (Set.univ : Set V)) (S : Set V) :
    ∑ A ∈ Ω.parts, (S ∩ A).ncard = S.ncard := by
  classical
  have hbiUnion : (⋃ A ∈ Ω.parts, S ∩ A) = S := by
    ext v
    simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
    refine ⟨fun ⟨_, _, hvS, _⟩ ↦ hvS, fun hvS ↦ ?_⟩
    obtain ⟨A, hA, hvA⟩ := exists_mem_part_of_finpartition Ω v
    exact ⟨A, hA, hvS, hvA⟩
  have hdisj : (Ω.parts : Set (Set V)).PairwiseDisjoint (fun A ↦ S ∩ A) := by
    intro A hA B hB hne
    exact (Ω.disjoint hA hB hne).mono Set.inter_subset_right Set.inter_subset_right
  have hcard : ∀ (s : Finset (Set V)),
      (s : Set (Set V)).PairwiseDisjoint (fun A ↦ S ∩ A) →
        ∑ A ∈ s, (S ∩ A).ncard = (⋃ A ∈ s, S ∩ A).ncard := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert A s hAs ih =>
      intro hpd
      rw [Finset.sum_insert hAs]
      have hpd_s : (s : Set (Set V)).PairwiseDisjoint (fun B ↦ S ∩ B) :=
        hpd.subset (by simp)
      rw [ih hpd_s]
      have hunion : (⋃ B ∈ insert A s, S ∩ B) = (S ∩ A) ∪ (⋃ B ∈ s, S ∩ B) := by
        ext x; simp
      rw [hunion, Set.ncard_union_eq]
      refine Set.disjoint_iUnion_right.mpr fun B ↦ Set.disjoint_iUnion_right.mpr fun hBs ↦ ?_
      have hne : A ≠ B := fun h ↦ hAs (h ▸ hBs)
      exact hpd (Finset.mem_coe.mpr (Finset.mem_insert_self A s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hBs)) hne
  rw [hcard Ω.parts hdisj, hbiUnion]

/-- The sum of `ncard` of all parts of a `Finpartition` of `Set.univ` equals `Nat.card V`. -/
theorem sum_ncard_parts [Finite V] (Ω : Finpartition (Set.univ : Set V)) :
    ∑ A ∈ Ω.parts, A.ncard = Nat.card V := by
  have h := sum_ncard_inter_parts Ω (Set.univ : Set V)
  simpa [Set.ncard_univ] using h

/-- The number of parts of a `Finpartition` of `Set.univ` is at most `Nat.card V`. -/
theorem card_parts_le_natCard_of_finpartition [Finite V] (Ω : Finpartition (Set.univ : Set V)) :
    Ω.parts.card ≤ Nat.card V := by
  calc Ω.parts.card
      = ∑ _A ∈ Ω.parts, 1 := by simp
    _ ≤ ∑ A ∈ Ω.parts, A.ncard := by
        refine Finset.sum_le_sum fun A hA ↦ ?_
        exact (Set.ncard_pos (Set.toFinite A)).mpr (nonempty_of_mem_finpartition_parts Ω hA)
    _ = Nat.card V := sum_ncard_parts Ω

/-- The number of parts of a `Finpartition` of `Set.univ` is at most `Fintype.card V`. -/
theorem card_parts_le_card_of_finpartition [Fintype V] (Ω : Finpartition (Set.univ : Set V)) :
    Ω.parts.card ≤ Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using card_parts_le_natCard_of_finpartition Ω

/-- Push a `Finpartition` of `Set.univ : Set V` along an equivalence `e : V ≃ W`. -/
noncomputable def finpartitionSetEquiv (e : V ≃ W)
    (Ω : Finpartition (Set.univ : Set V)) :
    Finpartition (Set.univ : Set W) := by
  classical
  refine
    { parts := Ω.parts.map ⟨Set.image e, Set.image_injective.mpr e.injective⟩
      supIndep := ?_
      sup_parts := ?_
      bot_notMem := ?_ }
  · rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro X hX Y hY hXY
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe,
      Function.Embedding.coeFn_mk] at hX hY
    obtain ⟨A, hA, rfl⟩ := hX
    obtain ⟨B, hB, rfl⟩ := hY
    have hAB : A ≠ B := fun h ↦ hXY (by simp [h])
    exact Set.disjoint_image_of_injective e.injective (Ω.disjoint hA hB hAB)
  · ext w
    simp only [Set.mem_univ, iff_true]
    rw [Finset.sup_eq_iSup]
    simp only [Set.iSup_eq_iUnion, Set.mem_iUnion, Finset.mem_map, Function.Embedding.coeFn_mk,
      id_eq, exists_prop]
    obtain ⟨A, hA, hvA⟩ := exists_mem_part_of_finpartition Ω (e.symm w)
    exact ⟨e '' A, ⟨A, hA, rfl⟩, e.symm w, hvA, e.apply_symm_apply w⟩
  · simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro A hA hbot
    apply Ω.bot_notMem
    have hAe : A = ∅ := by
      ext v
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hv
      have : e v ∈ (⊥ : Set W) := hbot ▸ ⟨v, hv, rfl⟩
      exact this
    rwa [Set.bot_eq_empty, ← hAe]

@[simp]
lemma mem_finpartitionSetEquiv_parts (e : V ≃ W) (Ω : Finpartition (Set.univ : Set V))
    (B : Set W) :
    B ∈ (finpartitionSetEquiv e Ω).parts ↔ ∃ A ∈ Ω.parts, e '' A = B := by
  classical
  simp [finpartitionSetEquiv]

@[simp]
lemma card_finpartitionSetEquiv (e : V ≃ W) (Ω : Finpartition (Set.univ : Set V)) :
    (finpartitionSetEquiv e Ω).parts.card = Ω.parts.card := by
  classical
  simp [finpartitionSetEquiv]

private lemma card_le_sSup_finpartition [Finite V] (P : Finpartition (Set.univ : Set V) → Prop)
    {Ω : Finpartition (Set.univ : Set V)} (hΩ : P Ω) :
    Ω.parts.card ≤ sSup {m : ℕ | ∃ Ω' : Finpartition (Set.univ : Set V),
      P Ω' ∧ Ω'.parts.card = m} :=
  le_csSup ⟨Nat.card V, by rintro m ⟨Ω', _, rfl⟩; exact card_parts_le_natCard_of_finpartition Ω'⟩
    ⟨Ω, hΩ, rfl⟩

private lemma exists_finpartition_card_eq_sSup [Finite V]
    (P : Finpartition (Set.univ : Set V) → Prop)
    (hex : ∃ Ω : Finpartition (Set.univ : Set V), P Ω) :
    ∃ Ω : Finpartition (Set.univ : Set V), P Ω ∧
      Ω.parts.card = sSup {m : ℕ | ∃ Ω' : Finpartition (Set.univ : Set V),
        P Ω' ∧ Ω'.parts.card = m} :=
  Nat.sSup_mem (s := {m : ℕ | ∃ Ω : Finpartition (Set.univ : Set V), P Ω ∧ Ω.parts.card = m})
    (let ⟨Ω, hΩ⟩ := hex; ⟨Ω.parts.card, Ω, hΩ, rfl⟩)
    ⟨Nat.card V, by rintro m ⟨Ω', _, rfl⟩; exact card_parts_le_natCard_of_finpartition Ω'⟩

end PartitionHelpers

/-! ### 2. Total $k$-Domination and $k$-Tuple Domination -/

section KDomination

variable {V W : Type*}

/-- A vertex set `S` is a **total $k$-dominating set** of `G` if every vertex `v` has at least
`k` neighbors in `S`, i.e., $|N_G(v) \cap S| \ge k$. -/
def IsTotalKDominating (G : SimpleGraph V) (k : ℕ) (S : Set V) : Prop :=
  ∀ v : V, (k : ℕ∞) ≤ (G.neighborSet v ∩ S).encard

lemma isTotalKDominating_def (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    IsTotalKDominating G k S ↔ ∀ v : V, (k : ℕ∞) ≤ (G.neighborSet v ∩ S).encard := Iff.rfl

@[simp, grind =]
lemma isTotalKDominating_iff_ncard [Finite V] (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    IsTotalKDominating G k S ↔ ∀ v : V, k ≤ (G.neighborSet v ∩ S).ncard := by
  refine forall_congr' fun v ↦ ?_
  rw [← (Set.toFinite (G.neighborSet v ∩ S)).cast_ncard_eq, Nat.cast_le]

lemma isTotalKDominating_coe_iff_card [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (S : Finset V) :
    IsTotalKDominating G k (S : Set V) ↔ ∀ v : V, k ≤ (G.neighborFinset v ∩ S).card := by
  rw [isTotalKDominating_iff_ncard]
  refine forall_congr' fun v ↦ ?_
  have heq : G.neighborSet v ∩ (S : Set V) = ((G.neighborFinset v ∩ S : Finset V) : Set V) := by
    ext x; simp
  rw [heq, Set.ncard_coe_finset]

lemma IsTotalKDominating.mono {G : SimpleGraph V} {k : ℕ} {S T : Set V}
    (hS : IsTotalKDominating G k S) (hST : S ⊆ T) : IsTotalKDominating G k T :=
  fun v ↦ (hS v).trans (Set.encard_le_encard (Set.inter_subset_inter_right _ hST))

lemma IsTotalKDominating.of_le_k {G : SimpleGraph V} {k₁ k₂ : ℕ} {S : Set V}
    (hS : IsTotalKDominating G k₂ S) (hk : k₁ ≤ k₂) : IsTotalKDominating G k₁ S :=
  fun v ↦ (Nat.cast_le.mpr hk).trans (hS v)

lemma IsTotalKDominating.of_graph_le {G H : SimpleGraph V} {k : ℕ} {S : Set V}
    (hS : IsTotalKDominating G k S) (hGH : G ≤ H) : IsTotalKDominating H k S :=
  fun v ↦ (hS v).trans (Set.encard_le_encard (Set.inter_subset_inter_left S fun _ hw ↦ hGH hw))

lemma isTotalKDominating_univ_of_minDegree_ge [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hδ : k ≤ G.minDegree) : IsTotalKDominating G k Set.univ := by
  rw [isTotalKDominating_iff_ncard]
  intro v
  rw [Set.inter_univ, ← coe_neighborFinset, Set.ncard_coe_finset, card_neighborFinset_eq_degree]
  exact hδ.trans (G.minDegree_le_degree v)

@[simp]
lemma isTotalKDominating_zero (G : SimpleGraph V) (S : Set V) :
    IsTotalKDominating G 0 S := fun _ ↦ by simp

lemma not_isTotalKDominating_empty [Nonempty V] (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsTotalKDominating G k ∅ := by
  intro h
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv := h v
  simp only [Set.inter_empty, Set.encard_empty, nonpos_iff_eq_zero, Nat.cast_eq_zero] at hv
  omega

/-- Every total $k$-dominating set of a finite nonempty graph has cardinality at least `k + 1`
whenever `k ≥ 1`. -/
lemma IsTotalKDominating.le_ncard [Finite V] [Nonempty V] {G : SimpleGraph V} {k : ℕ} {S : Set V}
    (hS : IsTotalKDominating G k S) (hk : 1 ≤ k) : k + 1 ≤ S.ncard := by
  have hne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦
    not_isTotalKDominating_empty G hk (h ▸ hS)
  obtain ⟨u, hu⟩ := hne
  have hsub : G.neighborSet u ∩ S ⊆ S \ {u} := by
    intro w hw
    exact ⟨hw.2, (G.ne_of_adj hw.1).symm⟩
  have h1 : k ≤ (S \ {u}).ncard :=
    ((isTotalKDominating_iff_ncard G k S).mp hS u).trans
      (Set.ncard_le_ncard hsub (Set.toFinite _))
  have h2 : (S \ {u}).ncard + 1 = S.ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem hu]
    have hpos : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr ⟨u, hu⟩
    omega
  omega

lemma Iso.isTotalKDominating_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) (S : Set V) :
    IsTotalKDominating H k (e '' S) ↔ IsTotalKDominating G k S := by
  have hmap : ∀ v : V, e '' (G.neighborSet v ∩ S) = H.neighborSet (e v) ∩ (e '' S) := by
    intro v
    ext w
    simp only [Set.mem_image, Set.mem_inter_iff, mem_neighborSet]
    constructor
    · rintro ⟨x, ⟨hadj, hx⟩, rfl⟩
      exact ⟨e.map_adj_iff.mpr hadj, x, hx, rfl⟩
    · rintro ⟨hadj, x, hx, rfl⟩
      exact ⟨x, ⟨e.map_adj_iff.mp hadj, hx⟩, rfl⟩
  constructor
  · intro h v
    have hv := h (e v)
    rw [← hmap v, e.injective.encard_image] at hv
    exact hv
  · intro h w
    have hv := h (e.symm w)
    rw [← e.injective.encard_image, hmap (e.symm w), e.apply_symm_apply w] at hv
    exact hv

/-- A subset `S` is a **minimal total $k$-dominating set** if `S` is total $k$-dominating and no
proper subset of `S` is total $k$-dominating. -/
def IsMinimalTotalKDominating (G : SimpleGraph V) (k : ℕ) (S : Set V) : Prop :=
  IsTotalKDominating G k S ∧ ∀ T ⊂ S, ¬ IsTotalKDominating G k T

lemma isMinimalTotalKDominating_iff (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    IsMinimalTotalKDominating G k S ↔
      IsTotalKDominating G k S ∧ ∀ T ⊂ S, ¬ IsTotalKDominating G k T := Iff.rfl

private lemma exists_minimal_subset [Finite V] (P : Set V → Prop) {S : Set V} (hS : P S) :
    ∃ T ⊆ S, P T ∧ ∀ U ⊂ T, ¬ P U := by
  induction hn : S.ncard using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hmin : ∀ U ⊂ S, ¬ P U
    · exact ⟨S, Set.Subset.rfl, hS, hmin⟩
    · push Not at hmin
      obtain ⟨T, hTS, hTP⟩ := hmin
      have hcard : T.ncard < n := hn ▸ Set.ncard_lt_ncard hTS (Set.toFinite S)
      obtain ⟨U, hUT, hUP, hUmin⟩ := ih T.ncard hcard hTP rfl
      exact ⟨U, hUT.trans hTS.subset, hUP, hUmin⟩

/-- Every total $k$-dominating set in a finite graph contains a minimal total $k$-dominating
set. -/
theorem exists_minimal_isTotalKDominating [Finite V] {G : SimpleGraph V} {k : ℕ} {S : Set V}
    (hS : IsTotalKDominating G k S) : ∃ T ⊆ S, IsMinimalTotalKDominating G k T :=
  exists_minimal_subset (IsTotalKDominating G k) hS

/-- A vertex set `S` is a **$k$-tuple dominating set** of `G` if every vertex `v` satisfies
$|N_G[v] \cap S| \ge k$. -/
def IsKTupleDominating (G : SimpleGraph V) (k : ℕ) (S : Set V) : Prop :=
  ∀ v : V, (k : ℕ∞) ≤ (G.closedNeighborSet v ∩ S).encard

lemma isKTupleDominating_def (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    IsKTupleDominating G k S ↔ ∀ v : V, (k : ℕ∞) ≤ (G.closedNeighborSet v ∩ S).encard := Iff.rfl

@[simp, grind =]
lemma isKTupleDominating_iff_ncard [Finite V] (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    IsKTupleDominating G k S ↔ ∀ v : V, k ≤ (G.closedNeighborSet v ∩ S).ncard := by
  refine forall_congr' fun v ↦ ?_
  rw [← (Set.toFinite (G.closedNeighborSet v ∩ S)).cast_ncard_eq, Nat.cast_le]

lemma isKTupleDominating_coe_iff_card [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) (S : Finset V) :
    IsKTupleDominating G k (S : Set V) ↔ ∀ v : V, k ≤ (G.closedNeighborFinset v ∩ S).card := by
  rw [isKTupleDominating_iff_ncard]
  refine forall_congr' fun v ↦ ?_
  rw [← coe_closedNeighborFinset, ← Finset.coe_inter, Set.ncard_coe_finset]

lemma IsKTupleDominating.mono {G : SimpleGraph V} {k : ℕ} {S T : Set V}
    (hS : IsKTupleDominating G k S) (hST : S ⊆ T) : IsKTupleDominating G k T :=
  fun v ↦ (hS v).trans (Set.encard_le_encard (Set.inter_subset_inter_right _ hST))

lemma isKTupleDominating_univ_of_minDegree_ge [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hδ : k ≤ G.minDegree + 1) : IsKTupleDominating G k Set.univ := by
  classical
  rw [isKTupleDominating_iff_ncard]
  intro v
  rw [Set.inter_univ, ← coe_closedNeighborFinset, Set.ncard_coe_finset,
    closedNeighborFinset_def, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
    card_neighborFinset_eq_degree]
  exact hδ.trans (Nat.add_le_add_right (G.minDegree_le_degree v) 1)

lemma not_isKTupleDominating_empty [Nonempty V] (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsKTupleDominating G k ∅ := by
  intro h
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv := h v
  simp only [Set.inter_empty, Set.encard_empty, nonpos_iff_eq_zero, Nat.cast_eq_zero] at hv
  omega

/-- Every $k$-tuple dominating set of a finite nonempty graph has cardinality at least `k`. -/
lemma IsKTupleDominating.le_ncard [Finite V] [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    {S : Set V} (hS : IsKTupleDominating G k S) : k ≤ S.ncard := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv := (isKTupleDominating_iff_ncard G k S).mp hS v
  exact hv.trans (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite S))

lemma Iso.isKTupleDominating_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) (S : Set V) :
    IsKTupleDominating H k (e '' S) ↔ IsKTupleDominating G k S := by
  have hmap : ∀ v : V, e '' (G.closedNeighborSet v ∩ S) = H.closedNeighborSet (e v) ∩ (e '' S) := by
    intro v
    rw [Set.image_inter e.injective, e.image_closedNeighborSet v]
  constructor
  · intro h v
    have hv := h (e v)
    rw [← hmap v, e.injective.encard_image] at hv
    exact hv
  · intro h w
    have hv := h (e.symm w)
    rw [← e.injective.encard_image, hmap (e.symm w), e.apply_symm_apply w] at hv
    exact hv

/-- A vertex set `S` is a **double dominating set** of `G` if every vertex `v` satisfies
$|N_G[v] \cap S| \ge 2$ (equivalently, `IsKTupleDominating G 2 S`). -/
def IsDoubleDominating (G : SimpleGraph V) (S : Set V) : Prop :=
  IsKTupleDominating G 2 S

lemma isDoubleDominating_def (G : SimpleGraph V) (S : Set V) :
    IsDoubleDominating G S ↔ IsKTupleDominating G 2 S := Iff.rfl

@[simp, grind =]
lemma isDoubleDominating_iff_ncard [Finite V] (G : SimpleGraph V) (S : Set V) :
    IsDoubleDominating G S ↔ ∀ v : V, 2 ≤ (G.closedNeighborSet v ∩ S).ncard :=
  isKTupleDominating_iff_ncard G 2 S

lemma isDoubleDominating_coe_iff_card [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) :
    IsDoubleDominating G (S : Set V) ↔ ∀ v : V, 2 ≤ (G.closedNeighborFinset v ∩ S).card :=
  isKTupleDominating_coe_iff_card G 2 S

lemma IsDoubleDominating.mono {G : SimpleGraph V} {S T : Set V}
    (hS : IsDoubleDominating G S) (hST : S ⊆ T) : IsDoubleDominating G T :=
  IsKTupleDominating.mono hS hST

/-- Every double dominating set of a finite nonempty graph has cardinality at least `2`. -/
lemma IsDoubleDominating.le_ncard [Finite V] [Nonempty V] {G : SimpleGraph V} {S : Set V}
    (hS : IsDoubleDominating G S) : 2 ≤ S.ncard :=
  ((isDoubleDominating_def G S).mp hS).le_ncard

/-- In a finite graph with minimum degree at least `1`, `Set.univ` is double dominating. -/
lemma isDoubleDominating_univ_of_minDegree_ge [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree) : IsDoubleDominating G Set.univ :=
  (isDoubleDominating_def G Set.univ).mpr
    (isKTupleDominating_univ_of_minDegree_ge G (k := 2) (by omega))

lemma Iso.isDoubleDominating_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    IsDoubleDominating H (e '' S) ↔ IsDoubleDominating G S :=
  Iso.isKTupleDominating_image_iff e 2 S

/-- A subset `S` is a **minimal double dominating set** if `S` is double dominating and no
proper subset of `S` is double dominating. -/
def IsMinimalDoubleDominating (G : SimpleGraph V) (S : Set V) : Prop :=
  IsDoubleDominating G S ∧ ∀ T ⊂ S, ¬ IsDoubleDominating G T

lemma isMinimalDoubleDominating_iff (G : SimpleGraph V) (S : Set V) :
    IsMinimalDoubleDominating G S ↔
      IsDoubleDominating G S ∧ ∀ T ⊂ S, ¬ IsDoubleDominating G T := Iff.rfl

/-- Every double dominating set in a finite graph contains a minimal double dominating set. -/
theorem exists_minimal_isDoubleDominating [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : IsDoubleDominating G S) : ∃ T ⊆ S, IsMinimalDoubleDominating G T :=
  exists_minimal_subset (IsDoubleDominating G) hS

end KDomination

/-! ### 3. Total $k$-Domatic Partitions and Total $k$-Domatic Number -/

section TotalKDomatic

variable {V W : Type*}

/-- A vertex partition `Ω` of `G` is a **total $k$-domatic partition** if every part in `Ω` is a
total $k$-dominating set of `G`. -/
def IsTotalKDomaticPartition (G : SimpleGraph V) (k : ℕ)
    (Ω : Finpartition (Set.univ : Set V)) : Prop :=
  ∀ A ∈ Ω.parts, IsTotalKDominating G k A

@[grind =]
lemma isTotalKDomaticPartition_iff (G : SimpleGraph V) (k : ℕ)
    (Ω : Finpartition (Set.univ : Set V)) :
    IsTotalKDomaticPartition G k Ω ↔ ∀ A ∈ Ω.parts, IsTotalKDominating G k A := Iff.rfl

/-- The **total $k$-domatic number** $d_{\times k, t}(G)$: the maximum number of parts in a total
$k$-domatic partition of `G` (and `0` if none exists). -/
noncomputable def totalKDomaticNum (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ Ω : Finpartition (Set.univ : Set V),
    IsTotalKDomaticPartition G k Ω ∧ Ω.parts.card = m}

lemma totalKDomaticNum_def (G : SimpleGraph V) (k : ℕ) :
    totalKDomaticNum G k = sSup {m : ℕ | ∃ Ω : Finpartition (Set.univ : Set V),
      IsTotalKDomaticPartition G k Ω ∧ Ω.parts.card = m} := by rfl

lemma card_le_totalKDomaticNum [Finite V] {G : SimpleGraph V} {k : ℕ}
    {Ω : Finpartition (Set.univ : Set V)} (hΩ : IsTotalKDomaticPartition G k Ω) :
    Ω.parts.card ≤ totalKDomaticNum G k :=
  card_le_sSup_finpartition (IsTotalKDomaticPartition G k) hΩ

lemma exists_isTotalKDomaticPartition_card_eq [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hex : ∃ Ω : Finpartition (Set.univ : Set V), IsTotalKDomaticPartition G k Ω) :
    ∃ Ω : Finpartition (Set.univ : Set V),
      IsTotalKDomaticPartition G k Ω ∧ Ω.parts.card = totalKDomaticNum G k :=
  exists_finpartition_card_eq_sSup (IsTotalKDomaticPartition G k) hex

lemma one_le_totalKDomaticNum [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hδ : k ≤ G.minDegree) : 1 ≤ totalKDomaticNum G k := by
  have hne : (Set.univ : Set V) ≠ ⊥ := Set.univ_nonempty.ne_empty
  let Ω : Finpartition (Set.univ : Set V) := Finpartition.indiscrete hne
  have hΩ : IsTotalKDomaticPartition G k Ω := by
    intro A hA
    simp only [Ω, Finpartition.indiscrete_parts, Finset.mem_singleton] at hA
    subst hA
    exact isTotalKDominating_univ_of_minDegree_ge G hδ
  have hle := card_le_totalKDomaticNum hΩ
  simpa [Ω] using hle

lemma Iso.totalKDomaticNum_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : totalKDomaticNum G k = totalKDomaticNum H k := by
  rw [totalKDomaticNum_def, totalKDomaticNum_def]
  congr 1; ext m
  refine ⟨fun ⟨Ω, hΩ, hc⟩ ↦ ⟨finpartitionSetEquiv e.toEquiv Ω, ?_, by simpa using hc⟩,
    fun ⟨Ω, hΩ, hc⟩ ↦ ⟨finpartitionSetEquiv e.symm.toEquiv Ω, ?_, by simpa using hc⟩⟩
  · intro B hB
    rw [mem_finpartitionSetEquiv_parts] at hB
    obtain ⟨A, hA, rfl⟩ := hB
    exact (Iso.isTotalKDominating_image_iff e k A).mpr (hΩ A hA)
  · intro A hA
    rw [mem_finpartitionSetEquiv_parts] at hA
    obtain ⟨B, hB, rfl⟩ := hA
    exact (Iso.isTotalKDominating_image_iff e.symm k B).mpr (hΩ B hB)

end TotalKDomatic

/-! ### 4. Total $k$-Coalitions, Coalition Partitions, and Coalition Graphs -/

section TotalKCoalition

variable {V W : Type*}

/-- Two vertex sets `A, B : Set V` form a **total $k$-coalition** in `G` if they are disjoint,
neither is a total $k$-dominating set, and their union `A ∪ B` is a total $k$-dominating set. -/
def IsTotalKCoalition (G : SimpleGraph V) (k : ℕ) (A B : Set V) : Prop :=
  Disjoint A B ∧ ¬ IsTotalKDominating G k A ∧ ¬ IsTotalKDominating G k B ∧
    IsTotalKDominating G k (A ∪ B)

@[grind =]
lemma isTotalKCoalition_iff (G : SimpleGraph V) (k : ℕ) (A B : Set V) :
    IsTotalKCoalition G k A B ↔
      Disjoint A B ∧ ¬ IsTotalKDominating G k A ∧ ¬ IsTotalKDominating G k B ∧
        IsTotalKDominating G k (A ∪ B) := Iff.rfl

lemma IsTotalKCoalition.symm {G : SimpleGraph V} {k : ℕ} {A B : Set V}
    (h : IsTotalKCoalition G k A B) : IsTotalKCoalition G k B A :=
  ⟨h.1.symm, h.2.2.1, h.2.1, by simpa [Set.union_comm] using h.2.2.2⟩

lemma IsTotalKCoalition.ne {G : SimpleGraph V} {k : ℕ} {A B : Set V}
    (h : IsTotalKCoalition G k A B) : A ≠ B := by
  intro heq
  subst heq
  exact h.2.1 (by simpa using h.2.2.2)

/-- The union of a total $k$-coalition in a finite nonempty graph has cardinality at least `k + 1`
for `k ≥ 1`. -/
lemma IsTotalKCoalition.card_union_ge [Finite V] [Nonempty V] {G : SimpleGraph V}
    {k : ℕ} {A B : Set V} (h : IsTotalKCoalition G k A B) (hk : 1 ≤ k) :
    k + 1 ≤ (A ∪ B).ncard :=
  h.2.2.2.le_ncard hk

lemma Iso.isTotalKCoalition_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) (A B : Set V) :
    IsTotalKCoalition H k (e '' A) (e '' B) ↔ IsTotalKCoalition G k A B := by
  rw [isTotalKCoalition_iff, isTotalKCoalition_iff, Set.disjoint_image_iff e.injective,
    ← Set.image_union, Iso.isTotalKDominating_image_iff e, Iso.isTotalKDominating_image_iff e,
    Iso.isTotalKDominating_image_iff e]

/-- A vertex partition `Ω` of `G` is a **total $k$-coalition partition** if every part `A ∈ Ω`
forms a total $k$-coalition with some part `B ∈ Ω`. -/
def IsTotalKCoalitionPartition (G : SimpleGraph V) (k : ℕ)
    (Ω : Finpartition (Set.univ : Set V)) : Prop :=
  ∀ A ∈ Ω.parts, ∃ B ∈ Ω.parts, IsTotalKCoalition G k A B

@[grind =]
lemma isTotalKCoalitionPartition_iff (G : SimpleGraph V) (k : ℕ)
    (Ω : Finpartition (Set.univ : Set V)) :
    IsTotalKCoalitionPartition G k Ω ↔
      ∀ A ∈ Ω.parts, ∃ B ∈ Ω.parts, IsTotalKCoalition G k A B := Iff.rfl

/-- Every total $k$-coalition partition of a nonempty graph has at least two parts. -/
lemma IsTotalKCoalitionPartition.two_le_card [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    {Ω : Finpartition (Set.univ : Set V)} (hΩ : IsTotalKCoalitionPartition G k Ω) :
    2 ≤ Ω.parts.card := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨A, hA, _⟩ := exists_mem_part_of_finpartition Ω v
  obtain ⟨B, hB, hAB⟩ := hΩ A hA
  exact Finset.one_lt_card.mpr ⟨A, hA, B, hB, hAB.ne⟩

/-- The **total $k$-coalition graph** $\mathrm{TC}_k\mathrm{G}(G, \Omega)$ on the parts of `Ω`,
where two parts are adjacent iff they form a total $k$-coalition in `G`. -/
def totalKCoalitionGraph (G : SimpleGraph V) (k : ℕ)
    (Ω : Finpartition (Set.univ : Set V)) : SimpleGraph Ω.parts where
  Adj A B := IsTotalKCoalition G k A.1 B.1
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := h.ne rfl

@[simp, grind =]
lemma totalKCoalitionGraph_adj (G : SimpleGraph V) (k : ℕ)
    (Ω : Finpartition (Set.univ : Set V)) (A B : Ω.parts) :
    (totalKCoalitionGraph G k Ω).Adj A B ↔ IsTotalKCoalition G k A.1 B.1 := Iff.rfl

/-- The **total $k$-coalition number** $\mathrm{TC}_k(G)$: the maximum cardinality of a total
$k$-coalition partition of `G` (and `0` if none exists). -/
noncomputable def totalKCoalitionNum (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ Ω : Finpartition (Set.univ : Set V),
    IsTotalKCoalitionPartition G k Ω ∧ Ω.parts.card = m}

lemma totalKCoalitionNum_def (G : SimpleGraph V) (k : ℕ) :
    totalKCoalitionNum G k = sSup {m : ℕ | ∃ Ω : Finpartition (Set.univ : Set V),
      IsTotalKCoalitionPartition G k Ω ∧ Ω.parts.card = m} := by rfl

lemma card_le_totalKCoalitionNum [Finite V] {G : SimpleGraph V} {k : ℕ}
    {Ω : Finpartition (Set.univ : Set V)} (hΩ : IsTotalKCoalitionPartition G k Ω) :
    Ω.parts.card ≤ totalKCoalitionNum G k :=
  card_le_sSup_finpartition (IsTotalKCoalitionPartition G k) hΩ

/-- Upper-bound characterization of $\mathrm{TC}_k(G) \le m$. -/
lemma totalKCoalitionNum_le_iff [Finite V] {G : SimpleGraph V} {k m : ℕ} :
    totalKCoalitionNum G k ≤ m ↔
      ∀ Ω : Finpartition (Set.univ : Set V),
        IsTotalKCoalitionPartition G k Ω → Ω.parts.card ≤ m := by
  refine ⟨fun h Ω hΩ ↦ (card_le_totalKCoalitionNum hΩ).trans h, fun h ↦ ?_⟩
  rw [totalKCoalitionNum_def]
  exact csSup_le' fun n ⟨Ω, hΩ, hc⟩ ↦ hc ▸ h Ω hΩ

lemma exists_isTotalKCoalitionPartition_card_eq [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hex : ∃ Ω : Finpartition (Set.univ : Set V), IsTotalKCoalitionPartition G k Ω) :
    ∃ Ω : Finpartition (Set.univ : Set V),
      IsTotalKCoalitionPartition G k Ω ∧ Ω.parts.card = totalKCoalitionNum G k :=
  exists_finpartition_card_eq_sSup (IsTotalKCoalitionPartition G k) hex

/-- Whenever $\mathrm{TC}_k(G) > 0$ on a finite graph, a total $k$-coalition partition attains
$\mathrm{TC}_k(G)$. -/
lemma exists_isTotalKCoalitionPartition_of_pos [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : 0 < totalKCoalitionNum G k) :
    ∃ Ω : Finpartition (Set.univ : Set V),
      IsTotalKCoalitionPartition G k Ω ∧ Ω.parts.card = totalKCoalitionNum G k := by
  refine exists_isTotalKCoalitionPartition_card_eq ?_
  by_contra hex
  have hzero : totalKCoalitionNum G k ≤ 0 :=
    totalKCoalitionNum_le_iff.mpr fun Ω hΩ ↦ absurd ⟨Ω, hΩ⟩ hex
  omega

lemma Iso.totalKCoalitionNum_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : totalKCoalitionNum G k = totalKCoalitionNum H k := by
  rw [totalKCoalitionNum_def, totalKCoalitionNum_def]
  congr 1; ext m
  refine ⟨fun ⟨Ω, hΩ, hc⟩ ↦ ⟨finpartitionSetEquiv e.toEquiv Ω, ?_, by simpa using hc⟩,
    fun ⟨Ω, hΩ, hc⟩ ↦ ⟨finpartitionSetEquiv e.symm.toEquiv Ω, ?_, by simpa using hc⟩⟩
  · intro A' hA'
    rw [mem_finpartitionSetEquiv_parts] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    obtain ⟨B, hB, hAB⟩ := hΩ A hA
    refine ⟨e '' B, (mem_finpartitionSetEquiv_parts _ _ _).mpr ⟨B, hB, rfl⟩,
      (Iso.isTotalKCoalition_image_iff e k A B).mpr hAB⟩
  · intro A' hA'
    rw [mem_finpartitionSetEquiv_parts] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    obtain ⟨B, hB, hAB⟩ := hΩ A hA
    refine ⟨e.symm '' B, (mem_finpartitionSetEquiv_parts _ _ _).mpr ⟨B, hB, rfl⟩,
      (Iso.isTotalKCoalition_image_iff e.symm k A B).mpr hAB⟩

end TotalKCoalition

/-! ### 5. Double Coalitions, Coalition Partitions, and Coalition Graphs -/

section DoubleCoalition

variable {V W : Type*}

/-- Two vertex sets `A, B : Set V` form a **double coalition** in `G` if they are disjoint,
neither is a double dominating set, and their union `A ∪ B` is a double dominating set. -/
def IsDoubleCoalition (G : SimpleGraph V) (A B : Set V) : Prop :=
  Disjoint A B ∧ ¬ IsDoubleDominating G A ∧ ¬ IsDoubleDominating G B ∧
    IsDoubleDominating G (A ∪ B)

@[grind =]
lemma isDoubleCoalition_iff (G : SimpleGraph V) (A B : Set V) :
    IsDoubleCoalition G A B ↔
      Disjoint A B ∧ ¬ IsDoubleDominating G A ∧ ¬ IsDoubleDominating G B ∧
        IsDoubleDominating G (A ∪ B) := Iff.rfl

lemma IsDoubleCoalition.symm {G : SimpleGraph V} {A B : Set V}
    (h : IsDoubleCoalition G A B) : IsDoubleCoalition G B A :=
  ⟨h.1.symm, h.2.2.1, h.2.1, by simpa [Set.union_comm] using h.2.2.2⟩

lemma IsDoubleCoalition.ne {G : SimpleGraph V} {A B : Set V}
    (h : IsDoubleCoalition G A B) : A ≠ B := by
  intro heq
  subst heq
  exact h.2.1 (by simpa using h.2.2.2)

/-- The union of a double coalition in a finite nonempty graph has cardinality at least `2`. -/
lemma IsDoubleCoalition.card_union_ge [Finite V] [Nonempty V] {G : SimpleGraph V}
    {A B : Set V} (h : IsDoubleCoalition G A B) : 2 ≤ (A ∪ B).ncard :=
  h.2.2.2.le_ncard

lemma Iso.isDoubleCoalition_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (A B : Set V) :
    IsDoubleCoalition H (e '' A) (e '' B) ↔ IsDoubleCoalition G A B := by
  rw [isDoubleCoalition_iff, isDoubleCoalition_iff, Set.disjoint_image_iff e.injective,
    ← Set.image_union, Iso.isDoubleDominating_image_iff e, Iso.isDoubleDominating_image_iff e,
    Iso.isDoubleDominating_image_iff e]

/-- A vertex partition `Ω` of `G` is a **double coalition partition** if every part `A ∈ Ω` forms
a double coalition with some part `B ∈ Ω`. -/
def IsDoubleCoalitionPartition (G : SimpleGraph V)
    (Ω : Finpartition (Set.univ : Set V)) : Prop :=
  ∀ A ∈ Ω.parts, ∃ B ∈ Ω.parts, IsDoubleCoalition G A B

@[grind =]
lemma isDoubleCoalitionPartition_iff (G : SimpleGraph V)
    (Ω : Finpartition (Set.univ : Set V)) :
    IsDoubleCoalitionPartition G Ω ↔ ∀ A ∈ Ω.parts, ∃ B ∈ Ω.parts, IsDoubleCoalition G A B :=
  Iff.rfl

/-- Every double coalition partition of a nonempty graph has at least two parts. -/
lemma IsDoubleCoalitionPartition.two_le_card [Nonempty V] {G : SimpleGraph V}
    {Ω : Finpartition (Set.univ : Set V)} (hΩ : IsDoubleCoalitionPartition G Ω) :
    2 ≤ Ω.parts.card := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨A, hA, _⟩ := exists_mem_part_of_finpartition Ω v
  obtain ⟨B, hB, hAB⟩ := hΩ A hA
  exact Finset.one_lt_card.mpr ⟨A, hA, B, hB, hAB.ne⟩

/-- The **double coalition graph** $\mathrm{DCG}(G, \Omega)$ on the parts of `Ω`, where two parts
are adjacent iff they form a double coalition in `G`. -/
def doubleCoalitionGraph (G : SimpleGraph V)
    (Ω : Finpartition (Set.univ : Set V)) : SimpleGraph Ω.parts where
  Adj A B := IsDoubleCoalition G A.1 B.1
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := h.ne rfl

@[simp, grind =]
lemma doubleCoalitionGraph_adj (G : SimpleGraph V)
    (Ω : Finpartition (Set.univ : Set V)) (A B : Ω.parts) :
    (doubleCoalitionGraph G Ω).Adj A B ↔ IsDoubleCoalition G A.1 B.1 := Iff.rfl

/-- The **double coalition number** $\mathrm{DC}(G)$: the maximum cardinality of a double
coalition partition of `G` (and `0` if none exists). -/
noncomputable def doubleCoalitionNum (G : SimpleGraph V) : ℕ :=
  sSup {m : ℕ | ∃ Ω : Finpartition (Set.univ : Set V),
    IsDoubleCoalitionPartition G Ω ∧ Ω.parts.card = m}

lemma doubleCoalitionNum_def (G : SimpleGraph V) :
    doubleCoalitionNum G = sSup {m : ℕ | ∃ Ω : Finpartition (Set.univ : Set V),
      IsDoubleCoalitionPartition G Ω ∧ Ω.parts.card = m} := by rfl

lemma card_le_doubleCoalitionNum [Finite V] {G : SimpleGraph V}
    {Ω : Finpartition (Set.univ : Set V)} (hΩ : IsDoubleCoalitionPartition G Ω) :
    Ω.parts.card ≤ doubleCoalitionNum G :=
  card_le_sSup_finpartition (IsDoubleCoalitionPartition G) hΩ

/-- Upper-bound characterization of $\mathrm{DC}(G) \le m$. -/
lemma doubleCoalitionNum_le_iff [Finite V] {G : SimpleGraph V} {m : ℕ} :
    doubleCoalitionNum G ≤ m ↔
      ∀ Ω : Finpartition (Set.univ : Set V),
        IsDoubleCoalitionPartition G Ω → Ω.parts.card ≤ m := by
  refine ⟨fun h Ω hΩ ↦ (card_le_doubleCoalitionNum hΩ).trans h, fun h ↦ ?_⟩
  rw [doubleCoalitionNum_def]
  exact csSup_le' fun n ⟨Ω, hΩ, hc⟩ ↦ hc ▸ h Ω hΩ

lemma exists_isDoubleCoalitionPartition_card_eq [Finite V] {G : SimpleGraph V}
    (hex : ∃ Ω : Finpartition (Set.univ : Set V), IsDoubleCoalitionPartition G Ω) :
    ∃ Ω : Finpartition (Set.univ : Set V),
      IsDoubleCoalitionPartition G Ω ∧ Ω.parts.card = doubleCoalitionNum G :=
  exists_finpartition_card_eq_sSup (IsDoubleCoalitionPartition G) hex

/-- Whenever $\mathrm{DC}(G) > 0$ on a finite graph, a double coalition partition attains
$\mathrm{DC}(G)$. -/
lemma exists_isDoubleCoalitionPartition_of_pos [Finite V] {G : SimpleGraph V}
    (h : 0 < doubleCoalitionNum G) :
    ∃ Ω : Finpartition (Set.univ : Set V),
      IsDoubleCoalitionPartition G Ω ∧ Ω.parts.card = doubleCoalitionNum G := by
  refine exists_isDoubleCoalitionPartition_card_eq ?_
  by_contra hex
  have hzero : doubleCoalitionNum G ≤ 0 :=
    doubleCoalitionNum_le_iff.mpr fun Ω hΩ ↦ absurd ⟨Ω, hΩ⟩ hex
  omega

lemma Iso.doubleCoalitionNum_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : doubleCoalitionNum G = doubleCoalitionNum H := by
  rw [doubleCoalitionNum_def, doubleCoalitionNum_def]
  congr 1; ext m
  refine ⟨fun ⟨Ω, hΩ, hc⟩ ↦ ⟨finpartitionSetEquiv e.toEquiv Ω, ?_, by simpa using hc⟩,
    fun ⟨Ω, hΩ, hc⟩ ↦ ⟨finpartitionSetEquiv e.symm.toEquiv Ω, ?_, by simpa using hc⟩⟩
  · intro A' hA'
    rw [mem_finpartitionSetEquiv_parts] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    obtain ⟨B, hB, hAB⟩ := hΩ A hA
    refine ⟨e '' B, (mem_finpartitionSetEquiv_parts _ _ _).mpr ⟨B, hB, rfl⟩,
      (Iso.isDoubleCoalition_image_iff e A B).mpr hAB⟩
  · intro A' hA'
    rw [mem_finpartitionSetEquiv_parts] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    obtain ⟨B, hB, hAB⟩ := hΩ A hA
    refine ⟨e.symm '' B, (mem_finpartitionSetEquiv_parts _ _ _).mpr ⟨B, hB, rfl⟩,
      (Iso.isDoubleCoalition_image_iff e.symm A B).mpr hAB⟩

end DoubleCoalition

/-! ### 6. Nontrivial Intended-Domain Sanity Checks -/

section SanityChecks

/-- In $K_4$, a 3-vertex subset is total 2-dominating whereas a 2-vertex subset is not. -/
theorem isTotalKDominating_top_fin_four :
    IsTotalKDominating (⊤ : SimpleGraph (Fin 4)) 2 ({0, 1, 2} : Set (Fin 4)) ∧
      ¬ IsTotalKDominating (⊤ : SimpleGraph (Fin 4)) 2 ({0, 1} : Set (Fin 4)) := by
  have h1 : (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) = {0, 1, 2} := by
    ext x; simp
  have h2 : (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) = {0, 1} := by
    ext x; simp
  rw [← h1, ← h2, isTotalKDominating_coe_iff_card, isTotalKDominating_coe_iff_card]
  constructor
  · intro v
    fin_cases v <;> decide
  · intro h
    have h0 := h 0
    revert h0
    decide

/-- $K_4$ admits a 3-part total 2-coalition partition `{{0, 1}, {2}, {3}}`, witnessing
$\mathrm{TC}_2(K_4) \ge 3$. -/
theorem isTotalKCoalitionPartition_top_fin_four :
    ∃ Ω : Finpartition (Set.univ : Set (Fin 4)),
      IsTotalKCoalitionPartition (⊤ : SimpleGraph (Fin 4)) 2 Ω ∧ Ω.parts.card = 3 := by
  classical
  let A : Set (Fin 4) := ({0, 1} : Finset (Fin 4))
  let B : Set (Fin 4) := ({2} : Finset (Fin 4))
  let C : Set (Fin 4) := ({3} : Finset (Fin 4))
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_left]; intro x hxA hxB
    simp [A, B] at hxA hxB; omega
  have hAC_disj : Disjoint A C := by
    rw [Set.disjoint_left]; intro x hxA hxC
    simp [A, C] at hxA hxC; omega
  have hBC_disj : Disjoint B C := by
    rw [Set.disjoint_left]; intro x hxB hxC
    simp [B, C] at hxB hxC; omega
  have hAB_ne : A ≠ B := fun h ↦ by
    have : (0 : Fin 4) ∈ B := h ▸ (by simp [A])
    simp [B] at this
  have hAC_ne : A ≠ C := fun h ↦ by
    have : (0 : Fin 4) ∈ C := h ▸ (by simp [A])
    simp [C] at this
  have hBC_ne : B ≠ C := fun h ↦ by
    have : (2 : Fin 4) ∈ C := h ▸ (by simp [B])
    simp [C] at this
  let Ω : Finpartition (Set.univ : Set (Fin 4)) :=
    { parts := {A, B, C}
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro X hX Y hY hXY
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hX hY
        rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
        all_goals first | exact absurd rfl hXY | exact hAB_disj | exact hAB_disj.symm |
          exact hAC_disj | exact hAC_disj.symm | exact hBC_disj | exact hBC_disj.symm
      sup_parts := by
        ext x
        simp only [Set.mem_univ, iff_true]
        rw [Finset.sup_eq_iSup]
        simp only [Set.iSup_eq_iUnion, Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton,
          id_eq, exists_prop]
        fin_cases x
        · exact ⟨A, Or.inl rfl, by simp [A]⟩
        · exact ⟨A, Or.inl rfl, by simp [A]⟩
        · exact ⟨B, Or.inr (Or.inl rfl), by simp [B]⟩
        · exact ⟨C, Or.inr (Or.inr rfl), by simp [C]⟩
      bot_notMem := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_, ?_⟩
        · intro h; have : (0 : Fin 4) ∈ (⊥ : Set (Fin 4)) := h ▸ (by simp [A]); exact this
        · intro h; have : (2 : Fin 4) ∈ (⊥ : Set (Fin 4)) := h ▸ (by simp [B]); exact this
        · intro h; have : (3 : Fin 4) ∈ (⊥ : Set (Fin 4)) := h ▸ (by simp [C]); exact this }
  have hnotA : ¬ IsTotalKDominating (⊤ : SimpleGraph (Fin 4)) 2 A := by
    rw [isTotalKDominating_coe_iff_card]; intro h; have := h 0; revert this; decide
  have hnotB : ¬ IsTotalKDominating (⊤ : SimpleGraph (Fin 4)) 2 B := by
    rw [isTotalKDominating_coe_iff_card]; intro h; have := h 0; revert this; decide
  have hnotC : ¬ IsTotalKDominating (⊤ : SimpleGraph (Fin 4)) 2 C := by
    rw [isTotalKDominating_coe_iff_card]; intro h; have := h 0; revert this; decide
  have hAB : IsTotalKCoalition (⊤ : SimpleGraph (Fin 4)) 2 A B := by
    refine ⟨hAB_disj, hnotA, hnotB, ?_⟩
    have hunion : A ∪ B = (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      ext x; simp [A, B]; tauto
    rw [hunion, isTotalKDominating_coe_iff_card]; intro v; fin_cases v <;> decide
  have hAC : IsTotalKCoalition (⊤ : SimpleGraph (Fin 4)) 2 A C := by
    refine ⟨hAC_disj, hnotA, hnotC, ?_⟩
    have hunion : A ∪ C = (({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
      ext x; simp [A, C]; tauto
    rw [hunion, isTotalKDominating_coe_iff_card]; intro v; fin_cases v <;> decide
  refine ⟨Ω, ?_, ?_⟩
  · intro X hX
    simp only [Ω, Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl
    · exact ⟨B, by simp [Ω], hAB⟩
    · exact ⟨A, by simp [Ω], hAB.symm⟩
    · exact ⟨A, by simp [Ω], hAC.symm⟩
  · simp [Ω, hAB_ne, hAC_ne, hBC_ne]

/-- $K_4$ admits the 4-part singleton double coalition partition, witnessing
$\mathrm{DC}(K_4) \ge 4$. -/
theorem isDoubleCoalitionPartition_top_fin_four :
    ∃ Ω : Finpartition (Set.univ : Set (Fin 4)),
      IsDoubleCoalitionPartition (⊤ : SimpleGraph (Fin 4)) Ω ∧ Ω.parts.card = 4 := by
  classical
  let f : Fin 4 ↪ Set (Fin 4) :=
    ⟨fun x ↦ ({x} : Set (Fin 4)), fun _ _ h ↦ Set.singleton_eq_singleton_iff.mp h⟩
  let Ω : Finpartition (Set.univ : Set (Fin 4)) :=
    { parts := Finset.univ.map f
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro X hX Y hY hXY
        simp only [Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range] at hX hY
        obtain ⟨x, rfl⟩ := hX
        obtain ⟨y, rfl⟩ := hY
        have hxy : x ≠ y := fun h ↦ hXY (by simp [h])
        exact Set.disjoint_singleton.mpr hxy
      sup_parts := by
        ext x
        simp only [Set.mem_univ, iff_true]
        rw [Finset.sup_eq_iSup]
        simp only [Set.iSup_eq_iUnion, Set.mem_iUnion, Finset.mem_map, Finset.mem_univ, true_and,
          id_eq, exists_prop]
        exact ⟨f x, ⟨x, rfl⟩, rfl⟩
      bot_notMem := by
        simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
        intro x
        exact Set.singleton_ne_empty x }
  refine ⟨Ω, ?_, by simp [Ω]⟩
  intro X hX
  simp only [Ω, Finset.mem_map, Finset.mem_univ, true_and] at hX
  obtain ⟨x, rfl⟩ := hX
  let y : Fin 4 := if x = 0 then 1 else 0
  have hxy : x ≠ y := by fin_cases x <;> decide
  refine ⟨f y, ?_, ?_⟩
  · simp only [Ω, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨y, rfl⟩
  · refine ⟨Set.disjoint_singleton.mpr hxy, ?_, ?_, ?_⟩
    · rw [isDoubleDominating_iff_ncard]; intro h
      have h0 := h x
      change 2 ≤ ((⊤ : SimpleGraph (Fin 4)).closedNeighborSet x ∩ {x}).ncard at h0
      simp [closedNeighborSet_top] at h0
    · rw [isDoubleDominating_iff_ncard]; intro h
      have h0 := h y
      change 2 ≤ ((⊤ : SimpleGraph (Fin 4)).closedNeighborSet y ∩ {y}).ncard at h0
      simp [closedNeighborSet_top] at h0
    · rw [isDoubleDominating_iff_ncard]; intro v
      change 2 ≤ ((⊤ : SimpleGraph (Fin 4)).closedNeighborSet v ∩ ({x} ∪ {y})).ncard
      rw [closedNeighborSet_top, Set.univ_inter, Set.singleton_union, Set.ncard_pair hxy]

end SanityChecks

end PaperLib.SimpleGraph
