module

public import PaperLib.Combinatorics.StructuralDecomposition.TrigraphQuotient
public import PaperLib.Combinatorics.StructuralDecomposition.TwinWidth

/-!
# Partition Coarsenings, Twin-Width Unification, and Contraction Sequences

This module connects `PaperLib.Combinatorics.StructuralDecomposition.TwinWidth`
(`SimpleGraph.HasTwinWidthLe`, `SimpleGraph.twinWidth`),
`PaperLib.Combinatorics.StructuralDecomposition.TwinWidth.Basic` (`Trigraph.HasContractionSeq`,
`SimpleGraph.HasTrigraphTwwLe`, `SimpleGraph.trigraphTww`), and partition coarsening sequences on
`Trigraph` quotients under standard Lean axioms:

1. **Quotient coarsening characterization (`\label{lem:sd_trigraph_dseq_invariance}`)**:
   `Trigraph.IsRedDegBounded.red_eq_bot`, `Trigraph.isRedDegBounded_zero_iff`,
   `Trigraph.quotient_hasContractionSeq_iff`, `Trigraph.hasContractionSeq_iff_exists_partition_seq`,
   and multi-part merge decomposition `Trigraph.exists_mergeSeq_sUnion_of_subset`.
2. **Trace restriction of partitions (`\label{def:sd_trace_partition}`,
   `\label{lem:sd_trace_partition}`)**:
   `Trigraph.tracePartition`, partition preservation `Trigraph.isPartition_tracePartition`,
   discrete and subsingleton transport, and elementary merge stuttering
   `Trigraph.IsMergeStep.tracePartition`.
3. **Partition coarsening `d`-sequences, stutter compression, and `HasTwinWidthLe` /
   `HasTrigraphTwwLe` unification (`\label{def:sd_twinwidth}`, `\label{thm:sd_partition_equiv}`)**:
   `SimpleGraph.IsPartitionDSequence`, `SimpleGraph.IsWeakPartitionDSequence`,
   `SimpleGraph.IsWeakPartitionDSequence.exists_isPartitionDSequence`, the exact bridge
   `SimpleGraph.hasTwinWidthLe_iff_isEmpty_or_hasTrigraphTwwLe` (and
   `SimpleGraph.hasTwinWidthLe_iff_hasTrigraphTwwLe`, `SimpleGraph.twinWidth_eq_trigraphTww` on
   nonempty vertex types), partition sequence equivalences, exact length and part counts, and finite
   threshold laws (`SimpleGraph.twinWidth_le_natCard_sub_two`).

## Main declarations

* `Trigraph.quotient_hasContractionSeq_iff`, `Trigraph.hasContractionSeq_iff_exists_partition_seq`,
  `Trigraph.exists_mergeSeq_sUnion_of_subset`
* `Trigraph.tracePartition`, `Trigraph.isPartition_tracePartition`,
  `Trigraph.IsMergeStep.tracePartition`
* `SimpleGraph.IsPartitionDSequence`, `SimpleGraph.IsWeakPartitionDSequence`,
  `SimpleGraph.IsWeakPartitionDSequence.exists_isPartitionDSequence`
* `SimpleGraph.hasTwinWidthLe_iff_isEmpty_or_hasTrigraphTwwLe`,
  `SimpleGraph.hasTwinWidthLe_iff_hasTrigraphTwwLe`, `SimpleGraph.twinWidth_eq_trigraphTww`,
  `SimpleGraph.hasTwinWidthLe_iff_exists_isPartitionDSequence`,
  `SimpleGraph.hasTwinWidthLe_iff_exists_isWeakPartitionDSequence`
-/

public section

universe u

namespace Trigraph

open scoped Trigraph

/-! ### 1. Red-degree zero, quotient coarsening characterization, and multi-part merges -/
section QuotientsAndMerges

variable {V : Type u}

/-- A trigraph has red degree at most `0` only if its red graph is edgeless (`⊥`). -/
theorem IsRedDegBounded.red_eq_bot {T : Trigraph V} (h : T.IsRedDegBounded 0) :
    T.redGraph = ⊥ := by
  ext u v; simp only [redGraph_adj, SimpleGraph.bot_adj, iff_false]; intro hadj
  obtain ⟨hfin, hle⟩ := h u
  have h1 : 1 ≤ (T.redNeighborSet u).ncard := by
    simpa using Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hadj) hfin
  omega

/-- A trigraph `T` satisfies `T.IsRedDegBounded 0` if and only if `T.redGraph = ⊥`. -/
theorem isRedDegBounded_zero_iff {T : Trigraph V} : T.IsRedDegBounded 0 ↔ T.redGraph = ⊥ :=
  ⟨IsRedDegBounded.red_eq_bot, fun h v ↦ by
    have hemp : T.redNeighborSet v = ∅ := Set.eq_empty_of_forall_notMem fun w hw ↦ by
      have : T.redGraph.Adj v w := hw
      rw [h] at this; exact this
    simp [hemp]⟩

private lemma exists_partition_seq_of_quotient_hasContractionSeq {T : Trigraph V} {d : ℕ} :
    ∀ n : ℕ, ∀ {parts : Set (Set V)}, Setoid.IsPartition parts → parts.Finite →
      parts.Nonempty → parts.ncard = n → (T.quotient parts).HasContractionSeq d →
      ∃ (m : ℕ) (P : Fin (m + 1) → Set (Set V)),
        P 0 = parts ∧ (P (Fin.last m)).Subsingleton ∧
          (∀ i : Fin m, IsMergeStep (P i.castSucc) (P i.succ)) ∧
          (∀ i : Fin (m + 1), (T.quotient (P i)).IsRedDegBounded d)
  | 0, _, _, hPf, hPne, hn, _ => absurd ((Set.ncard_eq_zero hPf).mp hn) hPne.ne_empty
  | n + 1, parts, hP, hPf, hPne, hn, hseq => by
    by_cases hsub : parts.Subsingleton
    · exact ⟨0, fun _ ↦ parts, rfl, hsub, fun i ↦ Fin.elim0 i, fun _ ↦ hseq.isRedDegBounded⟩
    · cases hseq with
      | single _ _ =>
        refine (hsub fun A hA B hB ↦ ?_).elim
        exact congrArg Subtype.val (Subsingleton.elim (⟨A, hA⟩ : parts) ⟨B, hB⟩)
      | @step _ _ _ hred P₀ Q₀ hne hnext =>
        have hP' : Setoid.IsPartition (mergeParts parts P₀.1 Q₀.1) :=
          isPartition_mergeParts hP P₀.2 Q₀.2
        have hseq' : (T.quotient (mergeParts parts P₀.1 Q₀.1)).HasContractionSeq d :=
          (T.quotientMergeIso hP hne).hasContractionSeq_iff.mp hnext
        have hfin' : Finite (mergeParts parts P₀.1 Q₀.1) := hseq'.finite_nonempty.1
        have hP'ne : (mergeParts parts P₀.1 Q₀.1).Nonempty :=
          ⟨P₀.1 ∪ Q₀.1, mem_mergeParts_iff.mpr (Or.inl rfl)⟩
        have hn' : (mergeParts parts P₀.1 Q₀.1).ncard = n := by
          have := ncard_mergeParts hP P₀.2 Q₀.2 (Subtype.ext_iff.not.mp hne) hPf; omega
        obtain ⟨m', P', hP'0, hP'last, hP'step, hP'red⟩ :=
          exists_partition_seq_of_quotient_hasContractionSeq n hP' (Set.toFinite _) hP'ne hn' hseq'
        refine ⟨m' + 1, Fin.cons parts P', rfl, ?_, ?_, fun i ↦ Fin.cases hred (fun j ↦ hP'red j) i⟩
        · rw [show Fin.last (m' + 1) = (Fin.last m').succ from rfl, Fin.cons_succ]; exact hP'last
        · refine fun i ↦ Fin.cases ?_ (fun j ↦ by simpa using hP'step j) i
          simpa [hP'0] using
            (isMergeStep_iff.mpr ⟨P₀.1, P₀.2, Q₀.1, Q₀.2, Subtype.ext_iff.not.mp hne, rfl⟩)

private lemma quotient_hasContractionSeq_of_partition_seq {T : Trigraph V} {d : ℕ} :
    ∀ (m : ℕ) {parts : Set (Set V)}, Setoid.IsPartition parts → parts.Nonempty →
      ∀ P : Fin (m + 1) → Set (Set V), P 0 = parts → (P (Fin.last m)).Subsingleton →
        (∀ i : Fin m, IsMergeStep (P i.castSucc) (P i.succ)) →
        (∀ i : Fin (m + 1), (T.quotient (P i)).IsRedDegBounded d) →
        (T.quotient parts).HasContractionSeq d
  | 0, parts, _, hPne, _, hP0, hsub, _, _ => by
    have hsubP : parts.Subsingleton := hP0 ▸ hsub
    have : Nonempty parts := hPne.to_subtype
    have : Subsingleton parts := ⟨fun A B ↦ Subtype.ext (hsubP A.2 B.2)⟩
    exact .single (T.quotient parts) d
  | m + 1, parts, hP, _, P, hP0, hlast, hstep, hred => by
    obtain ⟨A, hAm, B, hBm, hAB, hP1⟩ := isMergeStep_iff.mp (hP0 ▸ hstep 0)
    have hP' : Setoid.IsPartition (mergeParts parts A B) := isPartition_mergeParts hP hAm hBm
    have hP'ne : (mergeParts parts A B).Nonempty :=
      ⟨A ∪ B, mem_mergeParts_iff.mpr (Or.inl rfl)⟩
    have hseq' : (T.quotient (mergeParts parts A B)).HasContractionSeq d :=
      quotient_hasContractionSeq_of_partition_seq m hP' hP'ne (fun i ↦ P i.succ) hP1 hlast
        (fun i ↦ hstep i.succ) (fun i ↦ hred i.succ)
    have hne : (⟨A, hAm⟩ : parts) ≠ ⟨B, hBm⟩ := fun h ↦ hAB (congrArg Subtype.val h)
    exact .step (hP0 ▸ hred 0) hne ((T.quotientMergeIso hP hne).hasContractionSeq_iff.mpr hseq')

/-- For any nonempty partition `parts` of `V`, `T.quotient parts` admits a contraction
`d`-sequence iff `parts` coarsens to a subsingleton partition by elementary merge steps of quotient
red degree at most `d`. -/
theorem quotient_hasContractionSeq_iff {T : Trigraph V} {parts : Set (Set V)}
    (hP : Setoid.IsPartition parts) (hPne : parts.Nonempty) {d : ℕ} :
    (T.quotient parts).HasContractionSeq d ↔
      ∃ (m : ℕ) (P : Fin (m + 1) → Set (Set V)),
        P 0 = parts ∧ (P (Fin.last m)).Subsingleton ∧
          (∀ i : Fin m, IsMergeStep (P i.castSucc) (P i.succ)) ∧
          (∀ i : Fin (m + 1), (T.quotient (P i)).IsRedDegBounded d) := by
  refine ⟨fun hseq ↦ ?_, fun ⟨m, P, h0, hlast, hstep, hred⟩ ↦
    quotient_hasContractionSeq_of_partition_seq m hP hPne P h0 hlast hstep hred⟩
  have : Finite parts := hseq.finite_nonempty.1
  exact exists_partition_seq_of_quotient_hasContractionSeq parts.ncard hP (Set.toFinite parts) hPne
    rfl hseq

/-- A trigraph `T` on a nonempty vertex type `V` admits a contraction `d`-sequence iff
`discretePartition V` coarsens to a subsingleton partition by elementary merge steps of quotient red
degree at most `d`. -/
theorem hasContractionSeq_iff_exists_partition_seq [Nonempty V] {T : Trigraph V} {d : ℕ} :
    T.HasContractionSeq d ↔
      ∃ (m : ℕ) (P : Fin (m + 1) → Set (Set V)),
        P 0 = discretePartition V ∧ (P (Fin.last m)).Subsingleton ∧
          (∀ i : Fin m, IsMergeStep (P i.castSucc) (P i.succ)) ∧
          (∀ i : Fin (m + 1), (T.quotient (P i)).IsRedDegBounded d) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact T.quotientDiscreteIso.symm.hasContractionSeq_iff.trans
    (quotient_hasContractionSeq_iff (isPartition_discretePartition V)
      ⟨{v}, mem_discretePartition_iff.mpr ⟨v, rfl⟩⟩)

private lemma exists_mergeSeq_sUnion_aux {parts : Set (Set V)} (hP : Setoid.IsPartition parts) :
    ∀ n : ℕ, ∀ {U : Set (Set V)}, U ⊆ parts → U.Finite → U.Nonempty → U.ncard = n →
      ∃ (r : ℕ) (Q : Fin (r + 1) → Set (Set V)),
        Q 0 = parts ∧ Q (Fin.last r) = insert (⋃₀ U) (parts \ U) ∧
          (∀ j : Fin r, IsMergeStep (Q j.castSucc) (Q j.succ)) ∧
          (∀ j : Fin (r + 1), ∃ U₀ ⊆ U, U₀.Nonempty ∧ Q j = insert (⋃₀ U₀) (parts \ U₀))
  | 0, _, _, hUf, hUne, hn => absurd ((Set.ncard_eq_zero hUf).mp hn) hUne.ne_empty
  | n + 1, U, hU, hUf, hUne, hn => by
    by_cases hsub : U.Subsingleton
    · rcases hUne with ⟨A, hAU⟩
      have hUeq : U = {A} := Set.eq_singleton_iff_unique_mem.mpr ⟨hAU, fun B hBU ↦ hsub hBU hAU⟩
      have hins : insert (⋃₀ U) (parts \ U) = parts := by
        rw [hUeq, Set.sUnion_singleton, Set.insert_sdiff_singleton, Set.insert_eq_of_mem (hU hAU)]
      exact ⟨0, fun _ ↦ parts, rfl, hins.symm, fun j ↦ Fin.elim0 j,
        fun _ ↦ ⟨U, Set.Subset.rfl, ⟨A, hAU⟩, hins.symm⟩⟩
    · obtain ⟨A, hAU, B, hBU, hAB⟩ := Set.not_subsingleton_iff.mp hsub
      have hAU' : A ∈ U \ {B} := ⟨hAU, hAB⟩
      have hU'sub : U \ {B} ⊆ U := Set.sdiff_subset
      have hn' : (U \ {B}).ncard = n := by
        have := Set.ncard_sdiff_singleton_add_one hBU hUf; omega
      obtain ⟨r', Q', hQ'0, hQ'last, hQ'step, hQ'form⟩ :=
        exists_mergeSeq_sUnion_aux hP n (hU'sub.trans hU) hUf.sdiff ⟨A, hAU'⟩ hn'
      let Qend : Set (Set V) := insert (⋃₀ U) (parts \ U)
      have hm_end : IsMergeStep (insert (⋃₀ (U \ {B})) (parts \ (U \ {B}))) Qend := by
        have hBm : B ∈ insert (⋃₀ (U \ {B})) (parts \ (U \ {B})) :=
          Set.mem_insert_iff.mpr (Or.inr ⟨hU hBU, fun h ↦ h.2 rfl⟩)
        obtain ⟨x, hxA⟩ := nonempty_of_mem_partition hP (hU hAU)
        have hxU' : x ∈ ⋃₀ (U \ {B}) := Set.mem_sUnion.mpr ⟨A, hAU', hxA⟩
        have hdisjAB := disjoint_of_mem_partition hP (hU hAU) (hU hBU) hAB
        have hU'neB : ⋃₀ (U \ {B}) ≠ B := fun heq ↦ Set.disjoint_left.mp hdisjAB hxA (heq ▸ hxU')
        have hU'notMem : ⋃₀ (U \ {B}) ∉ parts \ (U \ {B}) := fun ⟨hD, hnotU'⟩ ↦
          hnotU' (((hP.2 x).unique ⟨hD, hxU'⟩ ⟨hU hAU, hxA⟩) ▸ hAU')
        have hU_eq : (⋃₀ (U \ {B})) ∪ B = ⋃₀ U := by
          rw [Set.union_comm, ← Set.sUnion_insert, Set.insert_sdiff_singleton,
            Set.insert_eq_of_mem hBU]
        refine isMergeStep_iff.mpr ⟨⋃₀ (U \ {B}), Set.mem_insert _ _, B, hBm, hU'neB, ?_⟩
        ext S; rw [mem_mergeParts_iff, hU_eq, Set.mem_insert_iff, Set.mem_insert_iff]
        refine ⟨?_, ?_⟩
        · rintro (rfl | ⟨hSp, hSU⟩)
          · exact Or.inl rfl
          · have hSU' : S ∉ U \ {B} := fun h ↦ hSU (hU'sub h)
            exact Or.inr ⟨Or.inr ⟨hSp, hSU'⟩, fun h ↦ hU'notMem (h ▸ ⟨hSp, hSU'⟩),
              fun h ↦ hSU (h ▸ hBU)⟩
        · rintro (rfl | ⟨rfl | ⟨hSp, hSU'⟩, hne1, hne2⟩)
          · exact Or.inl rfl
          · exact (hne1 rfl).elim
          · exact Or.inr ⟨hSp, fun hSU ↦ hSU' ⟨hSU, hne2⟩⟩
      refine ⟨r' + 1, Fin.snoc Q' Qend, by simp [hQ'0], by simp [Qend], ?_, ?_⟩
      · refine fun j ↦ Fin.lastCases (by simpa [hQ'last] using hm_end) (fun i ↦ ?_) j
        rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]; exact hQ'step i
      · refine fun j ↦ Fin.lastCases ⟨U, Set.Subset.rfl, hUne, by simp [Qend]⟩
          (fun i ↦ ?_) j
        obtain ⟨U₀, hU₀sub, hU₀ne, hQi⟩ := hQ'form i
        exact ⟨U₀, hU₀sub.trans hU'sub, hU₀ne, by simpa using hQi⟩

/-- Merging any nonempty finite subfamily `U ⊆ parts` of a partition `parts` into `⋃₀ U`
decomposes into elementary `IsMergeStep` transitions through partitions of the form
`insert (⋃₀ U₀) (parts \ U₀)` for nonempty `U₀ ⊆ U`. -/
theorem exists_mergeSeq_sUnion_of_subset {parts : Set (Set V)} (hP : Setoid.IsPartition parts)
    {U : Set (Set V)} (hU : U ⊆ parts) (hUf : U.Finite) (hUne : U.Nonempty) :
    ∃ (r : ℕ) (Q : Fin (r + 1) → Set (Set V)),
      Q 0 = parts ∧ Q (Fin.last r) = insert (⋃₀ U) (parts \ U) ∧
        (∀ j : Fin r, IsMergeStep (Q j.castSucc) (Q j.succ)) ∧
        (∀ j : Fin (r + 1), ∃ U₀ ⊆ U, U₀.Nonempty ∧ Q j = insert (⋃₀ U₀) (parts \ U₀)) :=
  exists_mergeSeq_sUnion_aux hP U.ncard hU hUf hUne rfl

end QuotientsAndMerges

/-! ### 2. Trace restriction of partitions to vertex subsets -/
section TracePartition

variable {V : Type u}

/-- The *trace restriction* of `parts : Set (Set V)` to `S : Set V`, keeping the nonempty preimages
`Subtype.val ⁻¹' A` of parts `A ∈ parts`. -/
def tracePartition (S : Set V) (parts : Set (Set V)) : Set (Set S) :=
  {Q : Set S | Q.Nonempty ∧ ∃ A ∈ parts, Q = Subtype.val ⁻¹' A}

/-- Definitional unfolding of `Trigraph.tracePartition`. -/
lemma tracePartition_def (S : Set V) (parts : Set (Set V)) :
    tracePartition S parts = {Q : Set S | Q.Nonempty ∧ ∃ A ∈ parts, Q = Subtype.val ⁻¹' A} := by
  rfl

/-- Membership characterization for `Trigraph.tracePartition`. -/
@[simp, grind =] theorem mem_tracePartition_iff {S : Set V} {parts : Set (Set V)} {Q : Set S} :
    Q ∈ tracePartition S parts ↔ Q.Nonempty ∧ ∃ A ∈ parts, Q = Subtype.val ⁻¹' A := by
  rfl

/-- Two parts of a partition `parts` whose preimages in `S` have nonempty intersection are
equal. -/
theorem eq_of_mem_partition_of_preimage_inter_nonempty {parts : Set (Set V)}
    (hP : Setoid.IsPartition parts) {S : Set V} {A B : Set V} (hA : A ∈ parts) (hB : B ∈ parts)
    (hne : ((Subtype.val ⁻¹' A : Set S) ∩ (Subtype.val ⁻¹' B)).Nonempty) : A = B := by
  obtain ⟨x, hxA, hxB⟩ := hne; exact (hP.2 x.1).unique ⟨hA, hxA⟩ ⟨hB, hxB⟩

/-- Restricting a `Setoid.IsPartition` of `V` to `S` yields a `Setoid.IsPartition` of `S`. -/
theorem isPartition_tracePartition (S : Set V) {parts : Set (Set V)}
    (hP : Setoid.IsPartition parts) : Setoid.IsPartition (tracePartition S parts) := by
  refine Set.PairwiseDisjoint.isPartition_of_exists_of_ne_empty ?_ ?_ ?_
  · rintro _ ⟨_, A, hA, rfl⟩ _ ⟨_, B, hB, rfl⟩ hne
    change Disjoint (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B); rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne_emp
    exact hne (congrArg _ (eq_of_mem_partition_of_preimage_inter_nonempty hP hA hB
      (Set.nonempty_iff_ne_empty.mpr hne_emp)))
  · intro x; obtain ⟨A, ⟨hA, hxA⟩, _⟩ := hP.2 x.1
    exact ⟨Subtype.val ⁻¹' A, ⟨⟨x, hxA⟩, A, hA, rfl⟩, hxA⟩
  · exact fun ⟨hQne, _⟩ ↦ hQne.ne_empty rfl

/-- Restricting `discretePartition V` to `S : Set V` gives `discretePartition S`. -/
@[simp] theorem tracePartition_discretePartition (S : Set V) :
    tracePartition S (discretePartition V) = discretePartition S := by
  ext Q; simp only [mem_tracePartition_iff, mem_discretePartition_iff]
  refine ⟨?_, fun ⟨x, hx⟩ ↦ ⟨hx ▸ Set.singleton_nonempty x, {x.1}, ⟨x.1, rfl⟩,
    hx ▸ by ext y; simp [Subtype.ext_iff]⟩⟩
  rintro ⟨⟨x, hx⟩, _, ⟨v, rfl⟩, rfl⟩
  have hxv : x.1 = v := hx
  exact ⟨x, by ext y; simp [Subtype.ext_iff, hxv]⟩

/-- Trace restriction preserves subsingleton part families. -/
theorem tracePartition_subsingleton (S : Set V) {parts : Set (Set V)} (h : parts.Subsingleton) :
    (tracePartition S parts).Subsingleton := by
  rintro _ ⟨_, A, hA, rfl⟩ _ ⟨_, B, hB, rfl⟩; rw [h hA hB]

private lemma tracePartition_mergeParts_eq_of_not_nonempty_right {S : Set V} {parts : Set (Set V)}
    {A B : Set V} (hA : A ∈ parts) (hBempty : ¬ (Subtype.val ⁻¹' B : Set S).Nonempty) :
    tracePartition S (mergeParts parts A B) = tracePartition S parts := by
  have hBeq : (Subtype.val ⁻¹' B : Set S) = ∅ := Set.not_nonempty_iff_eq_empty.mp hBempty
  ext Q; simp only [mem_tracePartition_iff, mem_mergeParts_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hQne, C, rfl | ⟨hC, _, _⟩, rfl⟩
    · exact ⟨hQne, A, hA, by rw [Set.preimage_union, hBeq, Set.union_empty]⟩
    · exact ⟨hQne, C, hC, rfl⟩
  · rintro ⟨hQne, C, hC, rfl⟩
    have hCB : C ≠ B := fun h ↦ hBempty (h ▸ hQne)
    by_cases hCA : C = A
    · subst hCA; exact ⟨hQne, C ∪ B, Or.inl rfl, by rw [Set.preimage_union, hBeq, Set.union_empty]⟩
    · exact ⟨hQne, C, Or.inr ⟨hC, hCA, hCB⟩, rfl⟩

/-- An elementary merge step on a partition `parts` induces either a stutter step or an elementary
merge step on `tracePartition S parts`. -/
theorem IsMergeStep.tracePartition (S : Set V) {parts parts' : Set (Set V)}
    (hP : Setoid.IsPartition parts) (hm : IsMergeStep parts parts') :
    tracePartition S parts' = tracePartition S parts ∨
      IsMergeStep (tracePartition S parts) (tracePartition S parts') := by
  obtain ⟨A, hA, B, hB, hAB, rfl⟩ := isMergeStep_iff.mp hm
  let QA : Set S := Subtype.val ⁻¹' A
  let QB : Set S := Subtype.val ⁻¹' B
  by_cases hQB : QB.Nonempty
  · by_cases hQA : QA.Nonempty
    · right
      have hQAB_ne : QA ≠ QB := fun heq ↦ hAB <|
        eq_of_mem_partition_of_preimage_inter_nonempty hP hA hB
          (by change (QA ∩ QB).Nonempty; rwa [← heq, Set.inter_self])
      refine isMergeStep_iff.mpr ⟨QA, ⟨hQA, A, hA, rfl⟩, QB, ⟨hQB, B, hB, rfl⟩, hQAB_ne, ?_⟩
      ext Q; simp only [mem_tracePartition_iff, mem_mergeParts_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨hQne, C, rfl | ⟨hC, hCA, hCB⟩, rfl⟩
        · exact Or.inl Set.preimage_union
        · refine Or.inr ⟨⟨hQne, C, hC, rfl⟩, fun heq ↦ hCA ?_, fun heq ↦ hCB ?_⟩
          · exact eq_of_mem_partition_of_preimage_inter_nonempty hP hC hA
              (by change (_ ∩ QA).Nonempty; rwa [← heq, Set.inter_self])
          · exact eq_of_mem_partition_of_preimage_inter_nonempty hP hC hB
              (by change (_ ∩ QB).Nonempty; rwa [← heq, Set.inter_self])
      · rintro (rfl | ⟨⟨hQne, C, hC, rfl⟩, hneA, hneB⟩)
        · exact ⟨hQA.mono Set.subset_union_left, A ∪ B, Or.inl rfl, Set.preimage_union.symm⟩
        · exact ⟨hQne, C, Or.inr ⟨hC, fun h ↦ hneA (congrArg _ h), fun h ↦ hneB (congrArg _ h)⟩,
            rfl⟩
    · exact Or.inl (mergeParts_comm parts A B ▸
        tracePartition_mergeParts_eq_of_not_nonempty_right hB hQA)
  · exact Or.inl (tracePartition_mergeParts_eq_of_not_nonempty_right hA hQB)

end TracePartition

end Trigraph

namespace SimpleGraph

/-! ### 3. Partition coarsening `d`-sequences, stutter compression,
  and `TwinWidth.Basic` unification -/
section PartitionDSequences

variable {V : Type u}

/-- A *strict partition coarsening `d`-sequence* for `G : SimpleGraph V` is a finite sequence of
set families `P : Fin (m + 1) → Set (Set V)` starting at `Trigraph.discretePartition V`, ending at a
subsingleton family, advancing by `Trigraph.IsMergeStep` at each transition, and keeping quotient
red degree at most `d` at every step. -/
def IsPartitionDSequence (G : SimpleGraph V) (d : ℕ) {m : ℕ}
    (P : Fin (m + 1) → Set (Set V)) : Prop :=
  P 0 = Trigraph.discretePartition V ∧ (P (Fin.last m)).Subsingleton ∧
    (∀ i : Fin m, Trigraph.IsMergeStep (P i.castSucc) (P i.succ)) ∧
    (∀ i : Fin (m + 1), (G.quotientTrigraph (P i)).IsRedDegBounded d)

/-- Definitional unfolding of `SimpleGraph.IsPartitionDSequence`. -/
lemma isPartitionDSequence_def (G : SimpleGraph V) (d : ℕ) {m : ℕ}
    (P : Fin (m + 1) → Set (Set V)) :
    G.IsPartitionDSequence d P =
      (P 0 = Trigraph.discretePartition V ∧ (P (Fin.last m)).Subsingleton ∧
        (∀ i : Fin m, Trigraph.IsMergeStep (P i.castSucc) (P i.succ)) ∧
        (∀ i : Fin (m + 1), (G.quotientTrigraph (P i)).IsRedDegBounded d)) := by
  rfl

/-- Equivalence unfolding `SimpleGraph.IsPartitionDSequence`. -/
@[grind =] theorem isPartitionDSequence_iff {G : SimpleGraph V} {d m : ℕ}
    {P : Fin (m + 1) → Set (Set V)} :
    G.IsPartitionDSequence d P ↔
      P 0 = Trigraph.discretePartition V ∧ (P (Fin.last m)).Subsingleton ∧
        (∀ i : Fin m, Trigraph.IsMergeStep (P i.castSucc) (P i.succ)) ∧
        (∀ i : Fin (m + 1), (G.quotientTrigraph (P i)).IsRedDegBounded d) := by
  rfl

/-- A *weak (stuttering) partition `d`-sequence* for `G : SimpleGraph V` relaxes
`SimpleGraph.IsPartitionDSequence` by allowing stutter steps `P i.succ = P i.castSucc` alongside
elementary partition merges. -/
def IsWeakPartitionDSequence (G : SimpleGraph V) (d : ℕ) {m : ℕ}
    (P : Fin (m + 1) → Set (Set V)) : Prop :=
  P 0 = Trigraph.discretePartition V ∧ (P (Fin.last m)).Subsingleton ∧
    (∀ i : Fin m, P i.succ = P i.castSucc ∨ Trigraph.IsMergeStep (P i.castSucc) (P i.succ)) ∧
    (∀ i : Fin (m + 1), (G.quotientTrigraph (P i)).IsRedDegBounded d)

/-- Definitional unfolding of `SimpleGraph.IsWeakPartitionDSequence`. -/
lemma isWeakPartitionDSequence_def (G : SimpleGraph V) (d : ℕ) {m : ℕ}
    (P : Fin (m + 1) → Set (Set V)) :
    G.IsWeakPartitionDSequence d P =
      (P 0 = Trigraph.discretePartition V ∧ (P (Fin.last m)).Subsingleton ∧
        (∀ i : Fin m, P i.succ = P i.castSucc ∨ Trigraph.IsMergeStep (P i.castSucc) (P i.succ)) ∧
        (∀ i : Fin (m + 1), (G.quotientTrigraph (P i)).IsRedDegBounded d)) := by
  rfl

/-- Equivalence unfolding `SimpleGraph.IsWeakPartitionDSequence`. -/
@[grind =] theorem isWeakPartitionDSequence_iff {G : SimpleGraph V} {d m : ℕ}
    {P : Fin (m + 1) → Set (Set V)} :
    G.IsWeakPartitionDSequence d P ↔
      P 0 = Trigraph.discretePartition V ∧ (P (Fin.last m)).Subsingleton ∧
        (∀ i : Fin m, P i.succ = P i.castSucc ∨ Trigraph.IsMergeStep (P i.castSucc) (P i.succ)) ∧
        (∀ i : Fin (m + 1), (G.quotientTrigraph (P i)).IsRedDegBounded d) := by
  rfl

/-- Every term `P i` of a strict partition `d`-sequence is a `Setoid.IsPartition` of `V`. -/
theorem IsPartitionDSequence.isPartition {G : SimpleGraph V} {d m : ℕ}
    {P : Fin (m + 1) → Set (Set V)} (h : G.IsPartitionDSequence d P) (i : Fin (m + 1)) :
    Setoid.IsPartition (P i) :=
  Fin.induction (h.1 ▸ Trigraph.isPartition_discretePartition V)
    (fun j ih ↦ (h.2.2.1 j).isPartition ih) i

/-- Every strict partition `d`-sequence is a weak partition `d`-sequence. -/
theorem IsPartitionDSequence.isWeakPartitionDSequence {G : SimpleGraph V} {d m : ℕ}
    {P : Fin (m + 1) → Set (Set V)} (h : G.IsPartitionDSequence d P) :
    G.IsWeakPartitionDSequence d P :=
  ⟨h.1, h.2.1, fun i ↦ Or.inr (h.2.2.1 i), h.2.2.2⟩

/-- Every term `P i` of a weak partition `d`-sequence is a `Setoid.IsPartition` of `V`. -/
theorem IsWeakPartitionDSequence.isPartition {G : SimpleGraph V} {d m : ℕ}
    {P : Fin (m + 1) → Set (Set V)} (h : G.IsWeakPartitionDSequence d P) (i : Fin (m + 1)) :
    Setoid.IsPartition (P i) :=
  Fin.induction (h.1 ▸ Trigraph.isPartition_discretePartition V)
    (fun j ih ↦ (h.2.2.1 j).elim (fun hstut ↦ hstut ▸ ih) (fun hm ↦ hm.isPartition ih)) i

private lemma compress_weak_seq {G : SimpleGraph V} {d : ℕ} :
    ∀ (m : ℕ) {P₀ : Set (Set V)} (P : Fin (m + 1) → Set (Set V)),
      P 0 = P₀ → (P (Fin.last m)).Subsingleton →
      (∀ i : Fin m, P i.succ = P i.castSucc ∨ Trigraph.IsMergeStep (P i.castSucc) (P i.succ)) →
      (∀ i : Fin (m + 1), (G.quotientTrigraph (P i)).IsRedDegBounded d) →
      ∃ (r : ℕ) (Q : Fin (r + 1) → Set (Set V)),
        r ≤ m ∧ Set.range Q ⊆ Set.range P ∧ Q 0 = P₀ ∧ (Q (Fin.last r)).Subsingleton ∧
          (∀ i : Fin r, Trigraph.IsMergeStep (Q i.castSucc) (Q i.succ)) ∧
          (∀ i : Fin (r + 1), (G.quotientTrigraph (Q i)).IsRedDegBounded d)
  | 0, _, P, h0, hlast, _, hred =>
    ⟨0, P, le_rfl, Set.Subset.rfl, h0, hlast, fun i ↦ Fin.elim0 i, hred⟩
  | m + 1, P₀, P, h0, hlast, hstep, hred => by
    let P' : Fin (m + 1) → Set (Set V) := fun i ↦ P i.succ
    have hrange' : Set.range P' ⊆ Set.range P := fun _ ⟨i, hi⟩ ↦ ⟨i.succ, hi⟩
    rcases hstep 0 with hstut | hmerge
    · obtain ⟨r, Q, hrm, hQR, hQ0, hQlast, hQstep, hQred⟩ :=
        compress_weak_seq m P' (by simpa [P', h0] using hstut) hlast
          (fun i ↦ hstep i.succ) (fun i ↦ hred i.succ)
      exact ⟨r, Q, Nat.le_succ_of_le hrm, hQR.trans hrange', hQ0, hQlast, hQstep, hQred⟩
    · obtain ⟨r', Q', hr'm, hQ'R, hQ'0, hQ'last, hQ'step, hQ'red⟩ :=
        compress_weak_seq m P' rfl hlast (fun i ↦ hstep i.succ) (fun i ↦ hred i.succ)
      refine ⟨r' + 1, Fin.cons (P 0) Q', Nat.succ_le_succ hr'm, ?_, h0, ?_, ?_,
        fun i ↦ Fin.cases (hred 0) (fun j ↦ hQ'red j) i⟩
      · rintro _ ⟨i, rfl⟩; exact Fin.cases ⟨0, rfl⟩ (fun j ↦ hrange' (hQ'R ⟨j, rfl⟩)) i
      · rw [show Fin.last (r' + 1) = (Fin.last r').succ from rfl, Fin.cons_succ]; exact hQ'last
      · refine fun i ↦ Fin.cases ?_ (fun j ↦ by simpa using hQ'step j) i
        simpa [hQ'0, P'] using hmerge

/-- Every weak partition `d`-sequence `P` of length `m` compresses to a strict partition
`d`-sequence `Q` of length `r ≤ m` with `Set.range Q ⊆ Set.range P`. -/
theorem IsWeakPartitionDSequence.exists_isPartitionDSequence_subset {G : SimpleGraph V} {d m : ℕ}
    {P : Fin (m + 1) → Set (Set V)} (h : G.IsWeakPartitionDSequence d P) :
    ∃ (r : ℕ) (Q : Fin (r + 1) → Set (Set V)),
      r ≤ m ∧ Set.range Q ⊆ Set.range P ∧ G.IsPartitionDSequence d Q := by
  obtain ⟨r, Q, hrm, hsub, h0, hlast, hstep, hred⟩ :=
    compress_weak_seq m P h.1 h.2.1 h.2.2.1 h.2.2.2
  exact ⟨r, Q, hrm, hsub, h0, hlast, hstep, hred⟩

/-- Every weak partition `d`-sequence compresses to a strict partition `d`-sequence. -/
theorem IsWeakPartitionDSequence.exists_isPartitionDSequence {G : SimpleGraph V} {d m : ℕ}
    {P : Fin (m + 1) → Set (Set V)} (h : G.IsWeakPartitionDSequence d P) :
    ∃ (r : ℕ) (Q : Fin (r + 1) → Set (Set V)), G.IsPartitionDSequence d Q := by
  obtain ⟨r, Q, _, _, hQ⟩ := h.exists_isPartitionDSequence_subset; exact ⟨r, Q, hQ⟩

/-- Existence of a weak partition `d`-sequence is equivalent to existence of a strict partition
`d`-sequence. -/
theorem exists_isWeakPartitionDSequence_iff {G : SimpleGraph V} {d : ℕ} :
    (∃ (m : ℕ) (P : Fin (m + 1) → Set (Set V)), G.IsWeakPartitionDSequence d P) ↔
      ∃ (m : ℕ) (P : Fin (m + 1) → Set (Set V)), G.IsPartitionDSequence d P :=
  ⟨fun ⟨_, _, h⟩ ↦ h.exists_isPartitionDSequence,
    fun ⟨m, P, h⟩ ↦ ⟨m, P, h.isWeakPartitionDSequence⟩⟩

private def coeParts (P : Finset (Finset V)) : Set (Set V) :=
  (SetLike.coe : Finset V → Set V) '' (P : Set (Finset V))

private lemma coeParts_singletons [Fintype V] [DecidableEq V] :
    coeParts (Finset.univ.image (fun v : V ↦ ({v} : Finset V))) =
      Trigraph.discretePartition V := by
  ext A
  simp only [coeParts, Set.mem_image, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and,
    Trigraph.mem_discretePartition_iff]
  refine ⟨fun ⟨_, ⟨v, hvX⟩, hXA⟩ ↦ ⟨v, by rw [← hXA, ← hvX]; simp⟩,
    fun ⟨v, hv⟩ ↦ ⟨{v}, ⟨v, rfl⟩, ?_⟩⟩
  ext x; simp [← hv]

private lemma subsingleton_coeParts_iff {P : Finset (Finset V)} :
    (coeParts P).Subsingleton ↔ P.card ≤ 1 := by
  refine ⟨fun h ↦ Finset.card_le_one.mpr fun X hX Y hY ↦
    Finset.coe_injective (h ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩),
    fun h ↦ ?_⟩
  rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
  rw [Finset.card_le_one.mp h X hX Y hY]

private lemma isMergeStep_coeParts [DecidableEq V] {P P' : Finset (Finset V)}
    (h : IsContractionStep P P') : Trigraph.IsMergeStep (coeParts P) (coeParts P') := by
  obtain ⟨X, hX, Y, hY, hne, hmem⟩ := h
  refine Trigraph.isMergeStep_iff.mpr
    ⟨(X : Set V), ⟨X, hX, rfl⟩, (Y : Set V), ⟨Y, hY, rfl⟩,
      fun hXY ↦ hne (Finset.coe_injective hXY), ?_⟩
  ext A
  simp only [coeParts, Set.mem_image, Finset.mem_coe, Trigraph.mem_mergeParts_iff, hmem]
  refine ⟨?_, ?_⟩
  · rintro ⟨Z, rfl | ⟨hZP, hZX, hZY⟩, rfl⟩
    · exact Or.inl (Finset.coe_union X Y)
    · exact Or.inr ⟨⟨Z, hZP, rfl⟩,
        fun h ↦ hZX (Finset.coe_injective h), fun h ↦ hZY (Finset.coe_injective h)⟩
  · rintro (rfl | ⟨⟨Z, hZP, rfl⟩, hZX, hZY⟩)
    · exact ⟨X ∪ Y, Or.inl rfl, Finset.coe_union X Y⟩
    · exact ⟨Z, Or.inr ⟨hZP,
        fun h ↦ hZX (congrArg SetLike.coe h), fun h ↦ hZY (congrArg SetLike.coe h)⟩, rfl⟩

private lemma partitionWidth_le_iff_isRedDegBounded
    (G : SimpleGraph V) (P : Finset (Finset V)) (d : ℕ) :
    G.partitionWidth P ≤ d ↔ (G.quotientTrigraph (coeParts P)).IsRedDegBounded d := by
  have : Finite (coeParts P) := (P.finite_toSet.image SetLike.coe).to_subtype
  rw [partitionWidth_le_iff, Trigraph.isRedDegBounded_iff_ncard_le]
  have hdeg : ∀ (X : Finset V) (hX : X ∈ P),
      ((G.quotientTrigraph (coeParts P)).redNeighborSet
        ⟨(X : Set V), ⟨X, hX, rfl⟩⟩).ncard = G.partitionMixedDegree P X := by
    intro X hX
    let pX : coeParts P := ⟨(X : Set V), ⟨X, hX, rfl⟩⟩
    let NR := (G.quotientTrigraph (coeParts P)).redNeighborSet pX
    let φ : G.partitionMixedNeighbors P X → NR := fun Y ↦
      ⟨⟨(Y.1 : Set V), ⟨Y.1, (G.mem_partitionMixedNeighbors.mp Y.2).1, rfl⟩⟩, by
        rw [Trigraph.mem_redNeighborSet, quotientTrigraph_red_iff]
        obtain ⟨_, hYX, hmix⟩ := G.mem_partitionMixedNeighbors.mp Y.2
        exact ⟨fun h ↦ hYX (Finset.coe_injective (congrArg Subtype.val h).symm),
          isMixedPair_iff.mp hmix⟩⟩
    have hbij : Function.Bijective φ := by
      refine ⟨fun Y₁ Y₂ h ↦ Subtype.ext (Finset.coe_injective (congrArg Subtype.val
        (congrArg Subtype.val h))), ?_⟩
      rintro ⟨⟨B, Y, hYP, rfl⟩, hB⟩
      rw [Trigraph.mem_redNeighborSet, quotientTrigraph_red_iff] at hB
      obtain ⟨hne, h1, h2⟩ := hB
      have hYX : Y ≠ X := fun h ↦ hne (Subtype.ext (congrArg SetLike.coe h.symm))
      exact ⟨⟨Y, G.mem_partitionMixedNeighbors.mpr ⟨hYP, hYX, isMixedPair_iff.mpr ⟨h1, h2⟩⟩⟩, rfl⟩
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective φ hbij),
      Nat.card_eq_fintype_card, Fintype.card_coe]
    rfl
  refine ⟨fun hw ⟨A, X, hX, hXA⟩ ↦ ?_,
    fun hred X hX ↦ (hdeg X hX) ▸ hred ⟨(X : Set V), ⟨X, hX, rfl⟩⟩⟩
  subst hXA; exact (hdeg X hX).symm ▸ hw X hX

private lemma exists_partitionDSeq_of_contractionSeq [DecidableEq V]
    {G : SimpleGraph V} {d : ℕ} :
    ∀ (rest : List (Finset (Finset V))) (P₀ : Finset (Finset V)),
      IsContractionChain (P₀ :: rest) →
      (∀ Q ∈ (P₀ :: rest).getLast?, Q.card ≤ 1) →
      G.contractionSeqWidth (P₀ :: rest) ≤ d →
      ∃ (m : ℕ) (P : Fin (m + 1) → Set (Set V)),
        P 0 = coeParts P₀ ∧ (P (Fin.last m)).Subsingleton ∧
          (∀ i : Fin m, Trigraph.IsMergeStep (P i.castSucc) (P i.succ)) ∧
          (∀ i : Fin (m + 1), (G.quotientTrigraph (P i)).IsRedDegBounded d)
  | [], P₀, _, hlast, hw => by
    have hcard : P₀.card ≤ 1 := hlast P₀ (by simp)
    have hred : (G.quotientTrigraph (coeParts P₀)).IsRedDegBounded d :=
      (partitionWidth_le_iff_isRedDegBounded G P₀ d).mp
        (contractionSeqWidth_le_iff.mp hw P₀ (List.mem_cons_self ..))
    exact ⟨0, fun _ ↦ coeParts P₀, rfl, subsingleton_coeParts_iff.mpr hcard,
      fun i ↦ Fin.elim0 i, fun _ ↦ hred⟩
  | P₁ :: tl, P₀, hchain, hlast, hw => by
    have hlast' : ∀ Q ∈ (P₁ :: tl).getLast?, Q.card ≤ 1 := by
      simpa [List.getLast?_cons_cons] using hlast
    have hw' : G.contractionSeqWidth (P₁ :: tl) ≤ d :=
      contractionSeqWidth_le_iff.mpr fun P hP ↦
        contractionSeqWidth_le_iff.mp hw P (List.mem_cons_of_mem _ hP)
    obtain ⟨m', P', hP'0, hP'last, hP'step, hP'red⟩ :=
      exists_partitionDSeq_of_contractionSeq tl P₁ hchain.2 hlast' hw'
    have hstep0 : Trigraph.IsMergeStep (coeParts P₀) (P' 0) :=
      hP'0 ▸ isMergeStep_coeParts hchain.1
    have hred0 : (G.quotientTrigraph (coeParts P₀)).IsRedDegBounded d :=
      (partitionWidth_le_iff_isRedDegBounded G P₀ d).mp
        (contractionSeqWidth_le_iff.mp hw P₀ (List.mem_cons_self ..))
    refine ⟨m' + 1, Fin.cons (coeParts P₀) P', rfl, ?_, ?_,
      fun i ↦ Fin.cases hred0 (fun j ↦ hP'red j) i⟩
    · rw [show Fin.last (m' + 1) = (Fin.last m').succ from rfl, Fin.cons_succ]; exact hP'last
    · exact fun i ↦ Fin.cases hstep0 (fun j ↦ by simpa using hP'step j) i

private noncomputable def toFinsetPart [Fintype V] (Q : Set (Set V)) :
    Finset (Finset V) := by
  classical exact Finset.univ.filter (fun X : Finset V ↦ (X : Set V) ∈ Q)

private lemma coeParts_toFinsetPart [Fintype V] (Q : Set (Set V)) :
    coeParts (toFinsetPart Q) = Q := by
  classical
  ext A
  simp only [coeParts, toFinsetPart, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
    Finset.mem_univ, true_and]
  refine ⟨fun ⟨_, hX, hXA⟩ ↦ hXA ▸ hX, fun hA ↦ ?_⟩
  have hcoe : ((Finset.univ.filter (· ∈ A) : Finset V) : Set V) = A := by ext v; simp
  exact ⟨Finset.univ.filter (· ∈ A), by rw [hcoe]; exact hA, hcoe⟩

private lemma isFinsetPartition_toFinsetPart [Fintype V] [DecidableEq V]
    {Q : Set (Set V)} (hQ : Setoid.IsPartition Q) :
    IsFinsetPartition (toFinsetPart Q) := by
  classical
  refine ⟨fun X hX ↦ ?_, fun X hX Y hY hne ↦ ?_, ?_⟩
  · simp only [toFinsetPart, Finset.mem_filter, Finset.mem_univ, true_and] at hX
    exact Finset.coe_nonempty.mp (Trigraph.nonempty_of_mem_partition hQ hX)
  · simp only [toFinsetPart, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hX hY
    exact Finset.disjoint_coe.mp
      (Trigraph.disjoint_of_mem_partition hQ hX hY (fun h ↦ hne (Finset.coe_injective h)))
  · ext v
    simp only [toFinsetPart, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      id_eq, iff_true]
    obtain ⟨A, ⟨hAQ, hvA⟩, _⟩ := hQ.2 v
    have hcoe : ((Finset.univ.filter (· ∈ A) : Finset V) : Set V) = A := by ext x; simp
    exact ⟨Finset.univ.filter (· ∈ A), by rw [hcoe]; exact hAQ, by simpa using hvA⟩

private lemma isContractionStep_toFinsetPart [Fintype V] [DecidableEq V]
    {Q Q' : Set (Set V)} (hm : Trigraph.IsMergeStep Q Q') :
    IsContractionStep (toFinsetPart Q) (toFinsetPart Q') := by
  classical
  obtain ⟨A, hAQ, B, hBQ, hAB, rfl⟩ := Trigraph.isMergeStep_iff.mp hm
  let X : Finset V := Finset.univ.filter (· ∈ A)
  let Y : Finset V := Finset.univ.filter (· ∈ B)
  have hXA : (X : Set V) = A := by ext v; simp [X]
  have hYB : (Y : Set V) = B := by ext v; simp [Y]
  refine ⟨X, ?_, Y, ?_, fun h ↦ hAB (hXA ▸ hYB ▸ congrArg SetLike.coe h), fun Z ↦ ?_⟩
  · simpa [toFinsetPart, hXA] using hAQ
  · simpa [toFinsetPart, hYB] using hBQ
  · simp only [toFinsetPart, Finset.mem_filter, Finset.mem_univ, true_and,
      Trigraph.mem_mergeParts_iff, ← hXA, ← hYB, ← Finset.coe_union]
    exact or_congr Finset.coe_inj
      (and_congr Iff.rfl (and_congr Finset.coe_inj.ne Finset.coe_inj.ne))

private lemma isContractionChain_ofFn [DecidableEq V] :
    ∀ (m : ℕ) (F : Fin (m + 1) → Finset (Finset V)),
      (∀ i : Fin m, IsContractionStep (F i.castSucc) (F i.succ)) →
      IsContractionChain (List.ofFn F)
  | 0, F, _ => by simp [List.ofFn_succ]
  | m + 1, F, hstep => by
    rw [List.ofFn_succ, List.ofFn_succ]
    refine ⟨hstep 0, ?_⟩
    simpa [List.ofFn_succ] using
      isContractionChain_ofFn m (fun i ↦ F i.succ) (fun i ↦ hstep i.succ)

private lemma ofFn_ne_nil {α : Type*} (m : ℕ) (F : Fin (m + 1) → α) : List.ofFn F ≠ [] := by
  rw [List.ofFn_succ]
  exact List.cons_ne_nil _ _

private lemma getLast?_ofFn {α : Type*} :
    ∀ (m : ℕ) (F : Fin (m + 1) → α), (List.ofFn F).getLast? = some (F (Fin.last m))
  | 0, F => by simp [List.ofFn_succ]
  | m + 1, F => by
    rw [List.ofFn_succ, List.getLast?_cons_of_ne_nil (ofFn_ne_nil m (fun i ↦ F i.succ))]
    simpa [Fin.last] using getLast?_ofFn m (fun i ↦ F i.succ)

private lemma isPartitionDSequence_finite_of_nonempty [Nonempty V] {G : SimpleGraph V} {d m : ℕ}
    {P : Fin (m + 1) → Set (Set V)} (h : G.IsPartitionDSequence d P) : Finite V := by
  have hseq := (Trigraph.hasContractionSeq_iff_exists_partition_seq (T := G.toTrigraph)).mpr
    ⟨m, P, h⟩
  exact hseq.finite_nonempty.1

private lemma isPartitionDSequence_finite {G : SimpleGraph V} {d m : ℕ}
    {P : Fin (m + 1) → Set (Set V)} (h : G.IsPartitionDSequence d P) : Finite V := by
  rcases isEmpty_or_nonempty V with hE | _
  · infer_instance
  · exact isPartitionDSequence_finite_of_nonempty h

/-- Equivalence of `SimpleGraph.HasTwinWidthLe` and strict partition coarsening `d`-sequences. -/
@[grind =] theorem hasTwinWidthLe_iff_exists_isPartitionDSequence {G : SimpleGraph V} {d : ℕ} :
    G.HasTwinWidthLe d ↔
      ∃ (m : ℕ) (P : Fin (m + 1) → Set (Set V)), G.IsPartitionDSequence d P := by
  refine ⟨fun hG ↦ ?_, fun ⟨m, P, hP⟩ ↦ ?_⟩
  · obtain ⟨instF, instD, seq, hseq, hw⟩ := hG
    have hseq' : IsContractionSeq seq := by convert hseq
    obtain ⟨hne, hhead, _, hchain, hlast⟩ := hseq'
    cases seq with
    | nil => exact absurd rfl hne
    | cons P₀ rest =>
      rw [List.head_cons] at hhead
      obtain ⟨m, P, hP0, hPlast, hPstep, hPred⟩ :=
        exists_partitionDSeq_of_contractionSeq rest P₀ hchain hlast hw
      exact ⟨m, P, hP0.trans (hhead.symm ▸ coeParts_singletons), hPlast, hPstep, hPred⟩
  · have : Finite V := isPartitionDSequence_finite hP
    let instF : Fintype V := Fintype.ofFinite V
    let instD : DecidableEq V := Classical.decEq V
    let F : Fin (m + 1) → Finset (Finset V) := fun i ↦ toFinsetPart (P i)
    refine (hasTwinWidthLe_iff_of_fintype instF instD).mpr ⟨List.ofFn F, ?_, ?_⟩
    · refine ⟨ofFn_ne_nil m F, ?_, ?_, isContractionChain_ofFn m F
        (fun i ↦ isContractionStep_toFinsetPart (hP.2.2.1 i)), ?_⟩
      · rw [List.head_ofFn]
        have h0 : coeParts (F ⟨0, Nat.zero_lt_succ m⟩) =
            coeParts (Finset.univ.image (fun v : V ↦ ({v} : Finset V))) := by
          rw [coeParts_toFinsetPart, coeParts_singletons]
          exact hP.1
        exact Finset.coe_inj.mp (Set.image_injective.mpr Finset.coe_injective h0)
      · intro Q hQ
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hQ
        exact isFinsetPartition_toFinsetPart (hP.isPartition i)
      · intro Q hQ
        rw [getLast?_ofFn m F] at hQ
        obtain rfl : Q = F (Fin.last m) := Option.some.inj hQ.symm
        rw [← subsingleton_coeParts_iff, coeParts_toFinsetPart]
        exact hP.2.1
    · rw [contractionSeqWidth_le_iff]
      intro Q hQ
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hQ
      rw [partitionWidth_le_iff_isRedDegBounded, coeParts_toFinsetPart]
      exact hP.2.2.2 i

/-- Equivalence of contraction `d`-sequences and weak partition `d`-sequences. -/
theorem hasTwinWidthLe_iff_exists_isWeakPartitionDSequence {G : SimpleGraph V} {d : ℕ} :
    G.HasTwinWidthLe d ↔
      ∃ (m : ℕ) (P : Fin (m + 1) → Set (Set V)), G.IsWeakPartitionDSequence d P :=
  hasTwinWidthLe_iff_exists_isPartitionDSequence.trans exists_isWeakPartitionDSequence_iff.symm

/-- Construct `G.HasTwinWidthLe d` from a strict partition `d`-sequence. -/
theorem hasTwinWidthLe_of_isPartitionDSequence {G : SimpleGraph V} {d m : ℕ}
    {P : Fin (m + 1) → Set (Set V)} (h : G.IsPartitionDSequence d P) : G.HasTwinWidthLe d :=
  hasTwinWidthLe_iff_exists_isPartitionDSequence.mpr ⟨m, P, h⟩

/-- Construct `G.HasTwinWidthLe d` from a weak (stuttering) partition `d`-sequence. -/
theorem hasTwinWidthLe_of_isWeakPartitionDSequence {G : SimpleGraph V} {d m : ℕ}
    {P : Fin (m + 1) → Set (Set V)} (h : G.IsWeakPartitionDSequence d P) : G.HasTwinWidthLe d :=
  hasTwinWidthLe_iff_exists_isWeakPartitionDSequence.mpr ⟨m, P, h⟩

/-- Every simple graph on a `Subsingleton` vertex type has twin-width at most `d` for all `d`. -/
theorem hasTwinWidthLe_of_subsingleton [Subsingleton V] (G : SimpleGraph V) (d : ℕ) :
    G.HasTwinWidthLe d := by
  refine hasTwinWidthLe_of_isPartitionDSequence (m := 0)
    (P := fun _ ↦ Trigraph.discretePartition V) ⟨rfl, ?_, fun i ↦ Fin.elim0 i, fun _ ↦ ?_⟩
  · exact Trigraph.subsingleton_discretePartition_iff.mpr inferInstance
  · have : Subsingleton (Trigraph.discretePartition V) :=
      ⟨fun A B ↦ Subtype.ext ((Trigraph.subsingleton_discretePartition_iff.mpr ‹_›) A.2 B.2)⟩
    exact Trigraph.isRedDegBounded_of_subsingleton _ d

/-- Exact unification between `SimpleGraph.HasTwinWidthLe` (`TwinWidth`) and
`SimpleGraph.HasTrigraphTwwLe` (`TwinWidth.Basic`): `G.HasTwinWidthLe d` holds iff `V` is empty or
`G.HasTrigraphTwwLe d`. -/
@[grind =] theorem hasTwinWidthLe_iff_isEmpty_or_hasTrigraphTwwLe {G : SimpleGraph V} {d : ℕ} :
    G.HasTwinWidthLe d ↔ IsEmpty V ∨ G.HasTrigraphTwwLe d := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp only [hE, true_or, iff_true]
    exact G.hasTwinWidthLe_of_subsingleton d
  · simp only [not_isEmpty_iff.mpr hNE, false_or]
    exact hasTwinWidthLe_iff_exists_isPartitionDSequence.trans
      (Trigraph.hasContractionSeq_iff_exists_partition_seq (T := G.toTrigraph)).symm

/-- On a nonempty vertex type `V`, `G.HasTwinWidthLe d` is equivalent to `G.HasTrigraphTwwLe d`. -/
theorem hasTwinWidthLe_iff_hasTrigraphTwwLe [Nonempty V] {G : SimpleGraph V} {d : ℕ} :
    G.HasTwinWidthLe d ↔ G.HasTrigraphTwwLe d := by
  simp [hasTwinWidthLe_iff_isEmpty_or_hasTrigraphTwwLe]

/-- On a finite nonempty vertex type `V`, `G.twinWidth = G.trigraphTww`. -/
theorem twinWidth_eq_trigraphTww [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.twinWidth = G.trigraphTww :=
  le_antisymm
    (twinWidth_le_iff_of_finite.mpr
      (hasTwinWidthLe_iff_hasTrigraphTwwLe.mpr G.hasTrigraphTwwLe_trigraphTww))
    (G.trigraphTww_le_iff.mpr
      (hasTwinWidthLe_iff_hasTrigraphTwwLe.mp (twinWidth_le_iff_of_finite.mp le_rfl)))

/-- Admitting a strict partition `d`-sequence forces `V` to be finite. -/
theorem IsPartitionDSequence.finite {G : SimpleGraph V} {d m : ℕ}
    {P : Fin (m + 1) → Set (Set V)} (h : G.IsPartitionDSequence d P) : Finite V :=
  isPartitionDSequence_finite h

/-- Along any strict partition `d`-sequence `P`, `(P i).ncard + i.1 = Nat.card V` for all `i`. -/
theorem IsPartitionDSequence.ncard_add_eq {G : SimpleGraph V} {d m : ℕ}
    {P : Fin (m + 1) → Set (Set V)} (h : G.IsPartitionDSequence d P) (i : Fin (m + 1)) :
    (P i).ncard + i.1 = Nat.card V := by
  have : Finite V := h.finite
  refine Fin.induction ?_ (fun j ih ↦ ?_) i
  · rw [h.1, Fin.val_zero, add_zero, Trigraph.ncard_discretePartition]
  · have hstep := (h.2.2.1 j).ncard_add_one (h.isPartition j.castSucc) (Set.toFinite _)
    rw [Fin.val_castSucc] at ih; rw [Fin.val_succ]; omega

/-- On a nonempty vertex type `V`, every strict partition `d`-sequence of length `m` has exact
length `m = Nat.card V - 1`. -/
theorem IsPartitionDSequence.length_eq [Nonempty V] {G : SimpleGraph V} {d m : ℕ}
    {P : Fin (m + 1) → Set (Set V)} (h : G.IsPartitionDSequence d P) :
    m = Nat.card V - 1 := by
  have hlast := h.ncard_add_eq (Fin.last m)
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨A, ⟨hAm, _⟩, _⟩ := (h.isPartition (Fin.last m)).2 v
  have hlast_eq : P (Fin.last m) = {A} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨hAm, fun B hBm ↦ h.2.1 hBm hAm⟩
  rw [hlast_eq, Set.ncard_singleton, Fin.val_last] at hlast; omega

/-- Bounded twin-width `G.HasTwinWidthLe d` forces the vertex type `V` to be finite. -/
theorem HasTwinWidthLe.finite {G : SimpleGraph V} {d : ℕ} (h : G.HasTwinWidthLe d) : Finite V := by
  rcases hasTwinWidthLe_iff_isEmpty_or_hasTrigraphTwwLe.mp h with hE | hT
  · have : Subsingleton V := ⟨fun x ↦ hE.elim x⟩
    exact Finite.of_subsingleton
  · exact hT.finite_nonempty.1

/-- Universal finite bound: every simple graph `G` on a finite vertex type `V` satisfies
`G.HasTwinWidthLe (Nat.card V - 2)`. -/
theorem hasTwinWidthLe_natCard_sub_two [Finite V] (G : SimpleGraph V) :
    G.HasTwinWidthLe (Nat.card V - 2) := by
  rcases isEmpty_or_nonempty V with hE | _
  · exact G.hasTwinWidthLe_of_subsingleton _
  · by_cases hsub : Subsingleton V
    · exact G.hasTwinWidthLe_of_subsingleton _
    · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
      obtain ⟨u, v, huv⟩ := exists_pair_ne V
      have hne' : Nonempty {x : V // x ≠ v} := ⟨⟨u, huv⟩⟩
      have hcard_lt : Nat.card {x : V // x ≠ v} ≤ (Nat.card V - 2) + 1 := by
        let _ := Fintype.ofFinite V; classical
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
          Nat.card_eq_fintype_card]
        have h1lt : 1 < Fintype.card V := Fintype.one_lt_card
        omega
      exact hasTwinWidthLe_iff_hasTrigraphTwwLe.mpr
        (.step (Trigraph.isRedDegBounded_toTrigraph G _) huv
          (Trigraph.hasContractionSeq_of_card_le_add_one (G.toTrigraph.contract huv) hcard_lt))

/-- Every simple graph `G` on a finite vertex type `V` satisfies
`G.HasTwinWidthLe (Nat.card V - 1)`. -/
theorem hasTwinWidthLe_natCard_sub_one [Finite V] (G : SimpleGraph V) :
    G.HasTwinWidthLe (Nat.card V - 1) :=
  G.hasTwinWidthLe_natCard_sub_two.mono (by omega)

/-- Every finite simple graph `G` attains its twin-width: `G.HasTwinWidthLe G.twinWidth`. -/
theorem hasTwinWidthLe_twinWidth [Finite V] (G : SimpleGraph V) : G.HasTwinWidthLe G.twinWidth :=
  Nat.sInf_mem (s := {d : ℕ | G.HasTwinWidthLe d})
    ⟨Nat.card V - 2, G.hasTwinWidthLe_natCard_sub_two⟩

/-- Universal upper bound `G.twinWidth ≤ Nat.card V - 2` on finite vertex types. -/
theorem twinWidth_le_natCard_sub_two [Finite V] (G : SimpleGraph V) :
    G.twinWidth ≤ Nat.card V - 2 :=
  twinWidth_le_iff_of_finite.mpr G.hasTwinWidthLe_natCard_sub_two

/-- Universal upper bound `G.twinWidth ≤ Nat.card V - 1` on finite vertex types. -/
theorem twinWidth_le_natCard_sub_one [Finite V] (G : SimpleGraph V) :
    G.twinWidth ≤ Nat.card V - 1 :=
  twinWidth_le_iff_of_finite.mpr G.hasTwinWidthLe_natCard_sub_one

/-- Every simple graph on a `Subsingleton` vertex type has twin-width `0`. -/
@[simp] theorem twinWidth_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.twinWidth = 0 :=
  Nat.eq_zero_of_le_zero (twinWidth_le_iff_of_finite.mpr (G.hasTwinWidthLe_of_subsingleton 0))

/-- Every simple graph on at most `2` vertices has twin-width `0`. -/
theorem twinWidth_eq_zero_of_natCard_le_two [Finite V] (G : SimpleGraph V) (h : Nat.card V ≤ 2) :
    G.twinWidth = 0 := by
  have hle := G.twinWidth_le_natCard_sub_two
  omega

end PartitionDSequences

end SimpleGraph
