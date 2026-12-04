module

public import PaperLib.Combinatorics.BoardTiling.Counting
public import PaperLib.Combinatorics.Enumerative.QFibonomial.Basic

/-!
# Zeckendorf Strip Tilings and $q$-Fibonacci Weights

This module develops the bijection between $\{1, 2\}$-board tilings of $[1, L]$ and
non-consecutive subsets of $[2, L]$, the Zeckendorf sum bijection onto
$\{0, \dots, F_{L + 1} - 1\}$, and the weighted strip identity
$\sum_{\sigma \in \mathcal{S}_L} w_t(\sigma) = [F_{L + 1}]_t$ over any semiring $A$.

## Main declarations

- `PaperLib.QFibonomial.IsZeckendorfSubset`, `PaperLib.QFibonomial.zeckendorfSubsets`:
  non-consecutive subsets $I \subseteq [2, L]$ ($i \in I \implies i + 1 \notin I$).
- `PaperLib.QFibonomial.stripDominoEndpoints`,
  `PaperLib.QFibonomial.boardTilingOfZeckendorfSubset`,
  `PaperLib.QFibonomial.stripTilingEquivZeckendorfSubset`: canonical equivalence between
  $\{1, 2\}$-board tilings of $[1, L]$ and `PaperLib.QFibonomial.IsZeckendorfSubset L`.
- `PaperLib.QFibonomial.zeckendorfSubsetSum`, `PaperLib.QFibonomial.natToZeckendorfSubset`,
  `PaperLib.QFibonomial.zeckendorfSubsetEquivFin`: Zeckendorf bijection between
  non-consecutive subsets of $[2, L]$ and `Fin (Nat.fib (L + 1))`.
- `PaperLib.QFibonomial.stripWeight`, `PaperLib.QFibonomial.stripWeight_eq_prod`,
  `PaperLib.QFibonomial.sum_stripWeight_eq_qInt`: weighted strip sum
  $\sum_{\sigma \in \mathcal{S}_L} w_t(\sigma) = [F_{L + 1}]_t$.

## References

- B. E. Sagan and C. D. Savage, *Combinatorial interpretations of binomial coefficient analogues
  related to Lucas sequences*, Integers 10 (2010), A52.
- N. Bergeron, C. Ceballos, and J. Küstner, *Elliptic and $q$-analogs of the Fibonomial numbers*,
  SIGMA 16 (2020), 076.
-/

public section

namespace PaperLib.QFibonomial

open _root_.QAnalogue

section ZeckendorfSubsets

/-- A finite set `I : Finset ℕ` is a Zeckendorf subset of `[2, L]` if every element lies in
`[2, L]` and `I` contains no two consecutive integers. -/
def IsZeckendorfSubset (L : ℕ) (I : Finset ℕ) : Prop :=
  (∀ i ∈ I, 2 ≤ i ∧ i ≤ L) ∧ ∀ i ∈ I, i + 1 ∉ I

/-- Definitional unfolding of `PaperLib.QFibonomial.IsZeckendorfSubset`. -/
lemma isZeckendorfSubset_def (L : ℕ) (I : Finset ℕ) :
    IsZeckendorfSubset L I = ((∀ i ∈ I, 2 ≤ i ∧ i ≤ L) ∧ ∀ i ∈ I, i + 1 ∉ I) := by rfl

/-- Unfolding equivalence for `PaperLib.QFibonomial.IsZeckendorfSubset`. -/
@[grind =] lemma isZeckendorfSubset_iff (L : ℕ) (I : Finset ℕ) :
    IsZeckendorfSubset L I ↔ (∀ i ∈ I, 2 ≤ i ∧ i ≤ L) ∧ ∀ i ∈ I, i + 1 ∉ I := by exact Iff.rfl

/-- Decidability of `PaperLib.QFibonomial.IsZeckendorfSubset`. -/
instance instDecidablePredIsZeckendorfSubset (L : ℕ) :
    DecidablePred (IsZeckendorfSubset L) := fun I ↦
  inferInstanceAs (Decidable ((∀ i ∈ I, 2 ≤ i ∧ i ≤ L) ∧ ∀ i ∈ I, i + 1 ∉ I))

/-- The empty set is a Zeckendorf subset of `[2, L]` for every `L`. -/
lemma isZeckendorfSubset_empty (L : ℕ) : IsZeckendorfSubset L ∅ := by
  simp [isZeckendorfSubset_iff]

/-- Monotonicity of `PaperLib.QFibonomial.IsZeckendorfSubset` in the upper bound `L`. -/
lemma IsZeckendorfSubset.mono {L₁ L₂ : ℕ} {I : Finset ℕ} (hI : IsZeckendorfSubset L₁ I)
    (hL : L₁ ≤ L₂) : IsZeckendorfSubset L₂ I :=
  ⟨fun i hi ↦ ⟨(hI.1 i hi).1, le_trans (hI.1 i hi).2 hL⟩, hI.2⟩

/-- Erasing an element preserves `PaperLib.QFibonomial.IsZeckendorfSubset`. -/
lemma IsZeckendorfSubset.erase {L : ℕ} {I : Finset ℕ} (hI : IsZeckendorfSubset L I) (k : ℕ) :
    IsZeckendorfSubset L (I.erase k) :=
  ⟨fun i hi ↦ hI.1 i (Finset.mem_of_mem_erase hi),
    fun i hi hsucc ↦ hI.2 i (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hsucc)⟩

/-- Inserting `L + 2` into a Zeckendorf subset of `[2, L]` yields a Zeckendorf subset of
`[2, L + 2]`. -/
lemma IsZeckendorfSubset.insert_add_two {L : ℕ} {I : Finset ℕ} (hI : IsZeckendorfSubset L I) :
    IsZeckendorfSubset (L + 2) (insert (L + 2) I) := by
  refine ⟨fun i hi ↦ ?_, fun i hi hsucc ↦ ?_⟩
  · rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨by omega, le_rfl⟩
    · have hb := hI.1 i hi
      omega
  · rcases Finset.mem_insert.mp hi with rfl | hi
    · rcases Finset.mem_insert.mp hsucc with h | h
      · omega
      · have hb := hI.1 _ h
        omega
    · rcases Finset.mem_insert.mp hsucc with h | h
      · have hb := hI.1 i hi
        omega
      · exact hI.2 i hi h

/-- The finite collection of all Zeckendorf subsets of `[2, L]`. -/
def zeckendorfSubsets (L : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 2 L).powerset.filter fun I ↦ ∀ i ∈ I, i + 1 ∉ I

/-- Definitional unfolding of `PaperLib.QFibonomial.zeckendorfSubsets`. -/
lemma zeckendorfSubsets_def (L : ℕ) :
    zeckendorfSubsets L = (Finset.Icc 2 L).powerset.filter fun I ↦ ∀ i ∈ I, i + 1 ∉ I := by rfl

/-- Membership characterization for `PaperLib.QFibonomial.zeckendorfSubsets`. -/
@[simp, grind =] lemma mem_zeckendorfSubsets {L : ℕ} {I : Finset ℕ} :
    I ∈ zeckendorfSubsets L ↔ IsZeckendorfSubset L I := by
  simp only [zeckendorfSubsets_def, Finset.mem_filter, Finset.mem_powerset,
    Finset.subset_iff, Finset.mem_Icc, isZeckendorfSubset_iff]

end ZeckendorfSubsets

section StripTilingBijection

/-- Right endpoints `i ∈ [2, L]` of length-2 dominoes `{i - 1, i}` in a partition `σ` of
`Finset.Icc 1 L`. -/
def stripDominoEndpoints {L : ℕ} (σ : Finpartition (Finset.Icc 1 L)) : Finset ℕ :=
  (Finset.Icc 2 L).filter fun i ↦ ({i - 1, i} : Finset ℕ) ∈ σ.parts

/-- Definitional unfolding of `PaperLib.QFibonomial.stripDominoEndpoints`. -/
lemma stripDominoEndpoints_def {L : ℕ} (σ : Finpartition (Finset.Icc 1 L)) :
    stripDominoEndpoints σ =
      (Finset.Icc 2 L).filter fun i ↦ ({i - 1, i} : Finset ℕ) ∈ σ.parts := by rfl

/-- Membership characterization for `PaperLib.QFibonomial.stripDominoEndpoints`. -/
@[simp, grind =] lemma mem_stripDominoEndpoints {L : ℕ} {σ : Finpartition (Finset.Icc 1 L)}
    {i : ℕ} :
    i ∈ stripDominoEndpoints σ ↔ 2 ≤ i ∧ i ≤ L ∧ ({i - 1, i} : Finset ℕ) ∈ σ.parts := by
  simp only [stripDominoEndpoints_def, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- The domino endpoints of any partition of `Finset.Icc 1 L` form a Zeckendorf subset of
`[2, L]`. -/
theorem isZeckendorfSubset_stripDominoEndpoints {L : ℕ} (σ : Finpartition (Finset.Icc 1 L)) :
    IsZeckendorfSubset L (stripDominoEndpoints σ) := by
  refine ⟨fun i hi ↦ ?_, fun i hi hsucc ↦ ?_⟩
  · rcases mem_stripDominoEndpoints.mp hi with ⟨hi2, hiL, _⟩
    exact ⟨hi2, hiL⟩
  · rcases mem_stripDominoEndpoints.mp hi with ⟨hi2, _, hpi⟩
    rcases mem_stripDominoEndpoints.mp hsucc with ⟨_, _, hps⟩
    rw [show i + 1 - 1 = i by omega] at hps
    have hEq := σ.eq_of_mem_parts hpi hps
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self i)) (Finset.mem_insert_self i _)
    have hmem : i - 1 ∈ ({i, i + 1} : Finset ℕ) := by
      rw [← hEq]
      exact Finset.mem_insert_self (i - 1) {i}
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    omega

/-- Discrete singleton partition `⊥` has no domino endpoints. -/
@[simp, grind =] lemma stripDominoEndpoints_bot (L : ℕ) :
    stripDominoEndpoints (⊥ : Finpartition (Finset.Icc 1 L)) = ∅ := by
  ext i
  simp only [mem_stripDominoEndpoints, Finset.notMem_empty, iff_false, not_and]
  intro hi2 _ hmem
  rcases Finpartition.mem_bot_iff.mp hmem with ⟨a, _, ha⟩
  have hcard := congrArg Finset.card ha
  rw [Finset.card_pair (by omega), Finset.card_singleton] at hcard
  omega

/-- The $\{1, 2\}$-board tiling of `[1, L]` associated to a subset `I : Finset ℕ` (totalized as
`⊥` when `¬ IsZeckendorfSubset L I`). -/
def boardTilingOfZeckendorfSubset (L : ℕ) (I : Finset ℕ) : Finpartition (Finset.Icc 1 L) :=
  if hI : IsZeckendorfSubset L I then
    { parts :=
        (I.image fun i ↦ ({i - 1, i} : Finset ℕ)) ∪
          ((Finset.Icc 1 L \ I.biUnion fun i ↦ ({i - 1, i} : Finset ℕ)).image fun k ↦
            ({k} : Finset ℕ))
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro A hA B hB hne
        change Disjoint A B
        rw [Finset.disjoint_left]
        intro x hxA hxB
        simp only [Finset.mem_coe, Finset.mem_union] at hA hB
        rcases hA with hA | hA <;> rcases hB with hB | hB
        · rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩
          rcases Finset.mem_image.mp hB with ⟨j, hj, rfl⟩
          have hij : i ≠ j := fun h ↦ hne (by rw [h])
          have hi2 := (hI.1 i hi).1
          have hj2 := (hI.1 j hj).1
          have hne_s1 : i + 1 ≠ j := fun h ↦ hI.2 i hi (h ▸ hj)
          have hne_s2 : j + 1 ≠ i := fun h ↦ hI.2 j hj (h ▸ hi)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxA hxB
          omega
        · rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩
          rcases Finset.mem_image.mp hB with ⟨k, hk, rfl⟩
          rw [Finset.mem_sdiff, Finset.mem_biUnion] at hk
          rw [Finset.mem_singleton] at hxB
          subst hxB
          exact hk.2 ⟨i, hi, hxA⟩
        · rcases Finset.mem_image.mp hA with ⟨k, hk, rfl⟩
          rcases Finset.mem_image.mp hB with ⟨i, hi, rfl⟩
          rw [Finset.mem_sdiff, Finset.mem_biUnion] at hk
          rw [Finset.mem_singleton] at hxA
          subst hxA
          exact hk.2 ⟨i, hi, hxB⟩
        · rcases Finset.mem_image.mp hA with ⟨k₁, _, rfl⟩
          rcases Finset.mem_image.mp hB with ⟨k₂, _, rfl⟩
          rw [Finset.mem_singleton] at hxA hxB
          exact hne (by rw [← hxA, ← hxB])
      sup_parts := by
        rw [Finset.sup_eq_biUnion]
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_union, id_eq, Finset.mem_Icc]
        refine ⟨fun ⟨D, hD, hx⟩ ↦ ?_, fun hx ↦ ?_⟩
        · rcases hD with hD | hD
          · rcases Finset.mem_image.mp hD with ⟨i, hi, rfl⟩
            have hb := hI.1 i hi
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            omega
          · rcases Finset.mem_image.mp hD with ⟨k, hk, rfl⟩
            rw [Finset.mem_sdiff, Finset.mem_Icc] at hk
            rw [Finset.mem_singleton] at hx
            subst hx
            exact hk.1
        · by_cases hcov : x ∈ I.biUnion fun i ↦ ({i - 1, i} : Finset ℕ)
          · rw [Finset.mem_biUnion] at hcov
            rcases hcov with ⟨i, hi, hxi⟩
            exact ⟨{i - 1, i}, Or.inl (Finset.mem_image_of_mem _ hi), hxi⟩
          · exact ⟨{x}, Or.inr (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr
              ⟨Finset.mem_Icc.mpr hx, hcov⟩)), Finset.mem_singleton_self x⟩
      bot_notMem := fun hbot ↦ by
        rw [Finset.mem_union] at hbot
        rcases hbot with hbot | hbot
        · rcases Finset.mem_image.mp hbot with ⟨i, _, hi⟩
          exact (Finset.insert_nonempty (i - 1) {i}).ne_empty (Finset.bot_eq_empty ▸ hi)
        · rcases Finset.mem_image.mp hbot with ⟨k, _, hk⟩
          exact (Finset.singleton_nonempty k).ne_empty (Finset.bot_eq_empty ▸ hk) }
  else ⊥

/-- Characterization of `parts` of `PaperLib.QFibonomial.boardTilingOfZeckendorfSubset` when
`IsZeckendorfSubset L I`. -/
lemma parts_boardTilingOfZeckendorfSubset_of_isZeckendorfSubset {L : ℕ} {I : Finset ℕ}
    (hI : IsZeckendorfSubset L I) :
    (boardTilingOfZeckendorfSubset L I).parts =
      (I.image fun i ↦ ({i - 1, i} : Finset ℕ)) ∪
        ((Finset.Icc 1 L \ I.biUnion fun i ↦ ({i - 1, i} : Finset ℕ)).image fun k ↦
          ({k} : Finset ℕ)) := by
  rw [boardTilingOfZeckendorfSubset, dite_eq_left hI]

/-- Every `PaperLib.QFibonomial.boardTilingOfZeckendorfSubset L I` is a $\{1, 2\}$-board tiling
of `[1, L]`. -/
theorem isBoardTiling_boardTilingOfZeckendorfSubset (L : ℕ) (I : Finset ℕ) :
    (boardTilingOfZeckendorfSubset L I).IsBoardTiling ({1, 2} : Set ℕ) := by
  by_cases hI : IsZeckendorfSubset L I
  · rw [Finpartition.isBoardTiling_iff]
    intro D hD
    rw [parts_boardTilingOfZeckendorfSubset_of_isZeckendorfSubset hI, Finset.mem_union] at hD
    rcases hD with hD | hD
    · rcases Finset.mem_image.mp hD with ⟨i, hi, rfl⟩
      have hb := hI.1 i hi
      have hIcc : ({i - 1, i} : Finset ℕ) = Finset.Icc (i - 1) i := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
        omega
      rw [hIcc]
      refine ⟨Finpartition.isContiguousInterval_Icc (by omega) (by omega), ?_⟩
      rw [Nat.card_Icc]
      simp [show i + 1 - (i - 1) = 2 by omega]
    · rcases Finset.mem_image.mp hD with ⟨k, hk, rfl⟩
      have hk1 := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hk).1).1
      exact ⟨Finpartition.isContiguousInterval_singleton hk1, by simp⟩
  · rw [boardTilingOfZeckendorfSubset, dite_eq_right hI]
    exact Finpartition.isBoardTiling_bot_iff.mpr (Or.inl (by simp))

/-- Pair membership in `PaperLib.QFibonomial.boardTilingOfZeckendorfSubset L I` for
`IsZeckendorfSubset L I` and `2 ≤ i`. -/
theorem pair_mem_parts_boardTilingOfZeckendorfSubset_iff {L : ℕ} {I : Finset ℕ}
    (hI : IsZeckendorfSubset L I) {i : ℕ} (hi : 2 ≤ i) :
    ({i - 1, i} : Finset ℕ) ∈ (boardTilingOfZeckendorfSubset L I).parts ↔ i ∈ I := by
  rw [parts_boardTilingOfZeckendorfSubset_of_isZeckendorfSubset hI, Finset.mem_union]
  constructor
  · intro hmem
    rcases hmem with hmem | hmem
    · rcases Finset.mem_image.mp hmem with ⟨j, hj, hEq⟩
      have hj2 := (hI.1 j hj).1
      have h1 : j ∈ ({i - 1, i} : Finset ℕ) :=
        hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
      have h2 : j - 1 ∈ ({i - 1, i} : Finset ℕ) :=
        hEq ▸ Finset.mem_insert_self (j - 1) {j}
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rwa [show i = j by omega]
    · rcases Finset.mem_image.mp hmem with ⟨k, _, hEq⟩
      have hcard := congrArg Finset.card hEq
      rw [Finset.card_singleton, Finset.card_pair (by omega)] at hcard
      omega
  · intro hiI
    exact Or.inl (Finset.mem_image_of_mem _ hiI)

/-- Recovering `I` from `PaperLib.QFibonomial.boardTilingOfZeckendorfSubset L I`. -/
theorem stripDominoEndpoints_boardTilingOfZeckendorfSubset {L : ℕ} {I : Finset ℕ}
    (hI : IsZeckendorfSubset L I) :
    stripDominoEndpoints (boardTilingOfZeckendorfSubset L I) = I := by
  ext i
  rw [mem_stripDominoEndpoints]
  constructor
  · intro ⟨hi2, _, hmem⟩
    exact (pair_mem_parts_boardTilingOfZeckendorfSubset_iff hI hi2).mp hmem
  · intro hiI
    have hb := hI.1 i hiI
    exact ⟨hb.1, hb.2, (pair_mem_parts_boardTilingOfZeckendorfSubset_iff hI hb.1).mpr hiI⟩

private lemma eq_of_parts_subset_Icc {L : ℕ}
    {P Q : Finpartition (Finset.Icc 1 L)} (hPQ : P.parts ⊆ Q.parts) : P = Q := by
  ext I
  refine ⟨fun hI ↦ hPQ hI, fun hI ↦ ?_⟩
  rcases Q.nonempty_of_mem_parts hI with ⟨x, hx⟩
  rcases P.exists_mem (Q.subset hI hx) with ⟨J, hJ, hxJ⟩
  exact Q.eq_of_mem_parts (hPQ hJ) hI hxJ hx ▸ hJ

private lemma mem_parts_one_two_cases {L : ℕ} {σ : Finpartition (Finset.Icc 1 L)}
    (hσ : σ.IsBoardTiling ({1, 2} : Set ℕ)) {D : Finset ℕ} (hD : D ∈ σ.parts) :
    (∃ k, 1 ≤ k ∧ k ≤ L ∧ D = {k}) ∨ (∃ i, 2 ≤ i ∧ i ≤ L ∧ D = {i - 1, i}) := by
  rcases (Finpartition.isBoardTiling_iff.mp hσ) D hD with ⟨hcont, hcard⟩
  rcases Finpartition.isContiguousInterval_iff.mp hcont with ⟨a, b, ha, hab, rfl⟩
  have hbL : b ≤ L :=
    (Finset.mem_Icc.mp (σ.subset hD (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩))).2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Nat.card_Icc] at hcard
  rcases hcard with h1 | h2
  · exact Or.inl ⟨a, ha, by omega, by rw [show b = a by omega, Finset.Icc_self]⟩
  · refine Or.inr ⟨b, by omega, hbL, ?_⟩
    rw [show a = b - 1 by omega]
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega

/-- Reconstructing a $\{1, 2\}$-board tiling `σ` from its domino endpoints. -/
theorem boardTilingOfZeckendorfSubset_stripDominoEndpoints {L : ℕ}
    {σ : Finpartition (Finset.Icc 1 L)} (hσ : σ.IsBoardTiling ({1, 2} : Set ℕ)) :
    boardTilingOfZeckendorfSubset L (stripDominoEndpoints σ) = σ := by
  have hI := isZeckendorfSubset_stripDominoEndpoints σ
  symm
  refine eq_of_parts_subset_Icc fun D hD ↦ ?_
  rcases mem_parts_one_two_cases hσ hD with ⟨k, hk1, hkL, rfl⟩ | ⟨i, hi2, hiL, rfl⟩
  · rw [parts_boardTilingOfZeckendorfSubset_of_isZeckendorfSubset hI, Finset.mem_union]
    refine Or.inr (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr
      ⟨Finset.mem_Icc.mpr ⟨hk1, hkL⟩, ?_⟩))
    rw [Finset.mem_biUnion]
    rintro ⟨i, hi, hki⟩
    rcases mem_stripDominoEndpoints.mp hi with ⟨hi2, _, hpair⟩
    have hEq := σ.eq_of_mem_parts hD hpair (Finset.mem_singleton_self k) hki
    have hcard := congrArg Finset.card hEq
    rw [Finset.card_singleton, Finset.card_pair (by omega)] at hcard
    omega
  · exact (pair_mem_parts_boardTilingOfZeckendorfSubset_iff hI hi2).mpr
      (mem_stripDominoEndpoints.mpr ⟨hi2, hiL, hD⟩)

/-- Canonical equivalence between $\{1, 2\}$-board tilings of `[1, L]` and Zeckendorf subsets of
`[2, L]`. -/
def stripTilingEquivZeckendorfSubset (L : ℕ) :
    {σ : Finpartition (Finset.Icc 1 L) // σ.IsBoardTiling ({1, 2} : Set ℕ)} ≃
      {I : Finset ℕ // IsZeckendorfSubset L I} where
  toFun σ := ⟨stripDominoEndpoints σ.1, isZeckendorfSubset_stripDominoEndpoints σ.1⟩
  invFun I := ⟨boardTilingOfZeckendorfSubset L I.1,
    isBoardTiling_boardTilingOfZeckendorfSubset L I.1⟩
  left_inv σ := Subtype.ext (boardTilingOfZeckendorfSubset_stripDominoEndpoints σ.2)
  right_inv I := Subtype.ext (stripDominoEndpoints_boardTilingOfZeckendorfSubset I.2)

/-- Forward action of `PaperLib.QFibonomial.stripTilingEquivZeckendorfSubset`. -/
@[simp, grind =] lemma coe_stripTilingEquivZeckendorfSubset_apply {L : ℕ}
    (σ : {σ : Finpartition (Finset.Icc 1 L) // σ.IsBoardTiling ({1, 2} : Set ℕ)}) :
    (stripTilingEquivZeckendorfSubset L σ : Finset ℕ) = stripDominoEndpoints σ.1 := by rfl

/-- Inverse action of `PaperLib.QFibonomial.stripTilingEquivZeckendorfSubset`. -/
@[simp, grind =] lemma coe_stripTilingEquivZeckendorfSubset_symm_apply {L : ℕ}
    (I : {I : Finset ℕ // IsZeckendorfSubset L I}) :
    ((stripTilingEquivZeckendorfSubset L).symm I : Finpartition (Finset.Icc 1 L)) =
      boardTilingOfZeckendorfSubset L I.1 := by rfl

end StripTilingBijection

section ZeckendorfSumBijection

/-- The Fibonacci sum $\zeta_L(I) = \sum_{i \in I} F_i$ of a subset `I : Finset ℕ`. -/
def zeckendorfSubsetSum (I : Finset ℕ) : ℕ :=
  ∑ i ∈ I, Nat.fib i

/-- Definitional unfolding of `PaperLib.QFibonomial.zeckendorfSubsetSum`. -/
lemma zeckendorfSubsetSum_def (I : Finset ℕ) :
    zeckendorfSubsetSum I = ∑ i ∈ I, Nat.fib i := by rfl

/-- Base value of `PaperLib.QFibonomial.zeckendorfSubsetSum` at `∅`. -/
@[simp, grind =] lemma zeckendorfSubsetSum_empty : zeckendorfSubsetSum ∅ = 0 := by
  simp [zeckendorfSubsetSum_def]

/-- Every Zeckendorf subset `I` of `[2, L]` satisfies $\sum_{i \in I} F_i < F_{L + 1}$. -/
theorem zeckendorfSubsetSum_lt_fib_succ :
    ∀ {L : ℕ} {I : Finset ℕ}, IsZeckendorfSubset L I → zeckendorfSubsetSum I < Nat.fib (L + 1)
  | 0, I, hI => by
    have hE : I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
      have hb := hI.1 i hi; omega
    subst hE
    simp
  | 1, I, hI => by
    have hE : I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
      have hb := hI.1 i hi; omega
    subst hE
    simp
  | L + 2, I, hI => by
    by_cases hmem : L + 2 ∈ I
    · have hnot : L + 1 ∉ I := fun h1 ↦ hI.2 (L + 1) h1 hmem
      have hI' : IsZeckendorfSubset L (I.erase (L + 2)) := by
        refine ⟨fun i hi ↦ ?_, (hI.erase (L + 2)).2⟩
        have hb := hI.1 i (Finset.mem_of_mem_erase hi)
        have hne1 : i ≠ L + 1 := fun heq ↦ hnot (heq ▸ Finset.mem_of_mem_erase hi)
        have hne2 : i ≠ L + 2 := Finset.ne_of_mem_erase hi
        omega
      have ih := zeckendorfSubsetSum_lt_fib_succ hI'
      have hsum : zeckendorfSubsetSum I =
          zeckendorfSubsetSum (I.erase (L + 2)) + Nat.fib (L + 2) := by
        rw [zeckendorfSubsetSum_def, zeckendorfSubsetSum_def, add_comm,
          ← Finset.add_sum_erase I Nat.fib hmem]
      have hfib : Nat.fib (L + 3) = Nat.fib (L + 1) + Nat.fib (L + 2) := Nat.fib_add_two
      rw [hsum, show L + 2 + 1 = L + 3 by rfl, hfib]
      omega
    · have hI' : IsZeckendorfSubset (L + 1) I := by
        refine ⟨fun i hi ↦ ?_, hI.2⟩
        have hb := hI.1 i hi
        have hne : i ≠ L + 2 := fun heq ↦ hmem (heq ▸ hi)
        omega
      have ih := zeckendorfSubsetSum_lt_fib_succ hI'
      have hfib : Nat.fib (L + 3) = Nat.fib (L + 1) + Nat.fib (L + 2) := Nat.fib_add_two
      have hpos : 0 < Nat.fib (L + 1) := Nat.fib_pos.mpr (Nat.succ_pos L)
      rw [show L + 2 + 1 = L + 3 by rfl, hfib]
      have hle_fib : Nat.fib (L + 1 + 1) = Nat.fib (L + 2) := rfl
      omega

/-- Recursive inverse of `PaperLib.QFibonomial.zeckendorfSubsetSum` sending $k < F_{L + 1}$ to
its Zeckendorf subset of `[2, L]`. -/
def natToZeckendorfSubset : ℕ → ℕ → Finset ℕ
  | 0, _ => ∅
  | 1, _ => ∅
  | L + 2, k =>
    if k < Nat.fib (L + 2) then natToZeckendorfSubset (L + 1) k
    else insert (L + 2) (natToZeckendorfSubset L (k - Nat.fib (L + 2)))

/-- `PaperLib.QFibonomial.natToZeckendorfSubset L k` is always a Zeckendorf subset of
`[2, L]`. -/
theorem isZeckendorfSubset_natToZeckendorfSubset :
    ∀ (L k : ℕ), IsZeckendorfSubset L (natToZeckendorfSubset L k)
  | 0, _ => by simp [natToZeckendorfSubset, isZeckendorfSubset_iff]
  | 1, _ => by simp [natToZeckendorfSubset, isZeckendorfSubset_iff]
  | L + 2, k => by
    rw [natToZeckendorfSubset]
    split_ifs
    · exact (isZeckendorfSubset_natToZeckendorfSubset (L + 1) k).mono (by omega)
    · exact (isZeckendorfSubset_natToZeckendorfSubset L (k - Nat.fib (L + 2))).insert_add_two

/-- Left inverse on `[0, F_{L + 1})`: `zeckendorfSubsetSum (natToZeckendorfSubset L k) = k`. -/
theorem zeckendorfSubsetSum_natToZeckendorfSubset :
    ∀ {L k : ℕ}, k < Nat.fib (L + 1) → zeckendorfSubsetSum (natToZeckendorfSubset L k) = k
  | 0, k, hk => by
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    simp [natToZeckendorfSubset]
  | 1, k, hk => by
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    simp [natToZeckendorfSubset]
  | L + 2, k, hk => by
    rw [natToZeckendorfSubset]
    split_ifs with hlt
    · exact zeckendorfSubsetSum_natToZeckendorfSubset hlt
    · have hfib : Nat.fib (L + 3) = Nat.fib (L + 1) + Nat.fib (L + 2) := Nat.fib_add_two
      have hk_sub : k - Nat.fib (L + 2) < Nat.fib (L + 1) := by
        rw [show L + 2 + 1 = L + 3 by rfl, hfib] at hk
        omega
      have ih := zeckendorfSubsetSum_natToZeckendorfSubset hk_sub
      have hnot : L + 2 ∉ natToZeckendorfSubset L (k - Nat.fib (L + 2)) := fun hmem ↦ by
        have hb := (isZeckendorfSubset_natToZeckendorfSubset L (k - Nat.fib (L + 2))).1 _ hmem
        omega
      rw [zeckendorfSubsetSum_def, Finset.sum_insert hnot, ← zeckendorfSubsetSum_def, ih]
      omega

/-- Right inverse on Zeckendorf subsets of `[2, L]`:
`natToZeckendorfSubset L (zeckendorfSubsetSum I) = I`. -/
theorem natToZeckendorfSubset_zeckendorfSubsetSum :
    ∀ {L : ℕ} {I : Finset ℕ}, IsZeckendorfSubset L I →
      natToZeckendorfSubset L (zeckendorfSubsetSum I) = I
  | 0, I, hI => by
    have hE : I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
      have hb := hI.1 i hi; omega
    subst hE
    simp [natToZeckendorfSubset]
  | 1, I, hI => by
    have hE : I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
      have hb := hI.1 i hi; omega
    subst hE
    simp [natToZeckendorfSubset]
  | L + 2, I, hI => by
    rw [natToZeckendorfSubset]
    by_cases hmem : L + 2 ∈ I
    · have hnot : L + 1 ∉ I := fun h1 ↦ hI.2 (L + 1) h1 hmem
      have hI' : IsZeckendorfSubset L (I.erase (L + 2)) := by
        refine ⟨fun i hi ↦ ?_, (hI.erase (L + 2)).2⟩
        have hb := hI.1 i (Finset.mem_of_mem_erase hi)
        have hne1 : i ≠ L + 1 := fun heq ↦ hnot (heq ▸ Finset.mem_of_mem_erase hi)
        have hne2 : i ≠ L + 2 := Finset.ne_of_mem_erase hi
        omega
      have hsum : zeckendorfSubsetSum I =
          zeckendorfSubsetSum (I.erase (L + 2)) + Nat.fib (L + 2) := by
        rw [zeckendorfSubsetSum_def, zeckendorfSubsetSum_def, add_comm,
          ← Finset.add_sum_erase I Nat.fib hmem]
      have hge : ¬ zeckendorfSubsetSum I < Nat.fib (L + 2) := by omega
      rw [ite_eq_right hge, hsum, Nat.add_sub_cancel, natToZeckendorfSubset_zeckendorfSubsetSum hI',
        Finset.insert_erase hmem]
    · have hI' : IsZeckendorfSubset (L + 1) I := by
        refine ⟨fun i hi ↦ ?_, hI.2⟩
        have hb := hI.1 i hi
        have hne : i ≠ L + 2 := fun heq ↦ hmem (heq ▸ hi)
        omega
      have hlt : zeckendorfSubsetSum I < Nat.fib (L + 2) :=
        zeckendorfSubsetSum_lt_fib_succ hI'
      rw [ite_eq_left hlt]
      exact natToZeckendorfSubset_zeckendorfSubsetSum hI'

/-- Canonical Zeckendorf bijection between non-consecutive subsets of `[2, L]` and
`Fin (Nat.fib (L + 1))`. -/
def zeckendorfSubsetEquivFin (L : ℕ) :
    {I : Finset ℕ // IsZeckendorfSubset L I} ≃ Fin (Nat.fib (L + 1)) where
  toFun I := ⟨zeckendorfSubsetSum I.1, zeckendorfSubsetSum_lt_fib_succ I.2⟩
  invFun k := ⟨natToZeckendorfSubset L k.1, isZeckendorfSubset_natToZeckendorfSubset L k.1⟩
  left_inv I := Subtype.ext (natToZeckendorfSubset_zeckendorfSubsetSum I.2)
  right_inv k := Fin.ext (zeckendorfSubsetSum_natToZeckendorfSubset k.2)

/-- Forward evaluation of `PaperLib.QFibonomial.zeckendorfSubsetEquivFin`. -/
@[simp, grind =] lemma val_zeckendorfSubsetEquivFin_apply (L : ℕ)
    (I : {I : Finset ℕ // IsZeckendorfSubset L I}) :
    (zeckendorfSubsetEquivFin L I : ℕ) = zeckendorfSubsetSum I.1 := by rfl

/-- Inverse evaluation of `PaperLib.QFibonomial.zeckendorfSubsetEquivFin`. -/
@[simp, grind =] lemma coe_zeckendorfSubsetEquivFin_symm_apply (L : ℕ)
    (k : Fin (Nat.fib (L + 1))) :
    ((zeckendorfSubsetEquivFin L).symm k : Finset ℕ) = natToZeckendorfSubset L k.1 := by rfl

/-- Bounded Zeckendorf existence and uniqueness: every $k < F_{L + 1}$ has a unique non-consecutive
subset $I \subseteq [2, L]$ with $\sum_{i \in I} F_i = k$. -/
theorem existsUnique_zeckendorfSubset {L k : ℕ} (hk : k < Nat.fib (L + 1)) :
    ∃! I : Finset ℕ, IsZeckendorfSubset L I ∧ zeckendorfSubsetSum I = k := by
  refine ⟨natToZeckendorfSubset L k,
    ⟨isZeckendorfSubset_natToZeckendorfSubset L k,
      zeckendorfSubsetSum_natToZeckendorfSubset hk⟩,
    fun I ⟨hI, hsum⟩ ↦ ?_⟩
  rw [← hsum]
  exact (natToZeckendorfSubset_zeckendorfSubsetSum hI).symm

/-- Global Zeckendorf existence and uniqueness: every natural number $n$ has a unique
non-consecutive finite set $I \subseteq \mathbb{N}_{\ge 2}$ with $\sum_{i \in I} F_i = n$. -/
theorem existsUnique_zeckendorf_finset (n : ℕ) :
    ∃! I : Finset ℕ, (∀ i ∈ I, 2 ≤ i) ∧ (∀ i ∈ I, i + 1 ∉ I) ∧ zeckendorfSubsetSum I = n := by
  have hn : n < Nat.fib ((n + 1) + 1) := by
    have hle := succ_le_fib_add_two n
    change n + 1 ≤ Nat.fib ((n + 1) + 1) at hle
    omega
  refine ⟨natToZeckendorfSubset (n + 1) n, ?_, fun I ⟨hge2, hnc, hsum⟩ ↦ ?_⟩
  · have hI := isZeckendorfSubset_natToZeckendorfSubset (n + 1) n
    exact ⟨fun i hi ↦ (hI.1 i hi).1, hI.2, zeckendorfSubsetSum_natToZeckendorfSubset hn⟩
  · have hI : IsZeckendorfSubset (n + 1) I := by
      refine ⟨fun i hi ↦ ⟨hge2 i hi, ?_⟩, hnc⟩
      have hi2 := hge2 i hi
      have hfib_le : Nat.fib i ≤ zeckendorfSubsetSum I :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      have hgrow := succ_le_fib_add_two (i - 2)
      rw [show i - 2 + 2 = i by omega] at hgrow
      omega
    subst hsum
    exact (natToZeckendorfSubset_zeckendorfSubsetSum hI).symm

end ZeckendorfSumBijection

section StripWeight

/-- The $t$-weight $w_t(\sigma) = t^{\zeta_L(I(\sigma))}$ of a strip partition $\sigma$ of
`[1, L]` in a semiring `A`. -/
def stripWeight {A : Type*} [Semiring A] (t : A) {L : ℕ}
    (σ : Finpartition (Finset.Icc 1 L)) : A :=
  t ^ zeckendorfSubsetSum (stripDominoEndpoints σ)

/-- Definitional unfolding of `PaperLib.QFibonomial.stripWeight`. -/
lemma stripWeight_def {A : Type*} [Semiring A] (t : A) {L : ℕ}
    (σ : Finpartition (Finset.Icc 1 L)) :
    stripWeight t σ = t ^ zeckendorfSubsetSum (stripDominoEndpoints σ) := by rfl

/-- Multiplicative tile-product form $w_t(\sigma) = \prod_{i \in I(\sigma)} t^{F_i}$. -/
theorem stripWeight_eq_prod {A : Type*} [CommSemiring A] (t : A) {L : ℕ}
    (σ : Finpartition (Finset.Icc 1 L)) :
    stripWeight t σ = ∏ i ∈ stripDominoEndpoints σ, t ^ Nat.fib i := by
  rw [stripWeight_def, zeckendorfSubsetSum_def, Finset.prod_pow_eq_pow_sum]

/-- **Zeckendorf Strip-Tiling Identity**: for every semiring `A`, $t \in A$, and $L \in \mathbb{N}$,
$\sum_{\sigma \in \mathcal{S}_L} w_t(\sigma) = [F_{L + 1}]_t$. -/
theorem sum_stripWeight_eq_qInt (A : Type*) [Semiring A] (t : A) (L : ℕ) :
    ∑ σ ∈ Finpartition.boardTilings ({1, 2} : Set ℕ) L, stripWeight t σ =
      qInt t (Nat.fib (L + 1)) := by
  rw [qInt_def, ← Fin.sum_univ_eq_sum_range (fun k ↦ t ^ k)]
  refine Finset.sum_bij
    (fun σ hσ ↦
      zeckendorfSubsetEquivFin L
        (stripTilingEquivZeckendorfSubset L ⟨σ, Finpartition.mem_boardTilings.mp hσ⟩))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro σ₁ hσ₁ σ₂ hσ₂ hEq
    have hsub := (stripTilingEquivZeckendorfSubset L).injective
      ((zeckendorfSubsetEquivFin L).injective hEq)
    exact congrArg Subtype.val hsub
  · intro k _
    let σsub := (stripTilingEquivZeckendorfSubset L).symm ((zeckendorfSubsetEquivFin L).symm k)
    refine ⟨σsub.1, Finpartition.mem_boardTilings.mpr σsub.2, ?_⟩
    have h1 := (stripTilingEquivZeckendorfSubset L).apply_symm_apply
      ((zeckendorfSubsetEquivFin L).symm k)
    have h2 := (zeckendorfSubsetEquivFin L).apply_symm_apply k
    exact (congrArg (zeckendorfSubsetEquivFin L) h1).trans h2
  · intro σ _
    rfl

end StripWeight

section StripWitnesses

/-- Positive witness: `[1, 3]` admits a $\{1, 2\}$-board tiling with domino endpoint `2` and
strip weight `t ^ F_2 = t`. -/
theorem exists_stripTiling_three_weight (A : Type*) [Semiring A] (t : A) :
    ∃ σ ∈ Finpartition.boardTilings ({1, 2} : Set ℕ) 3,
      stripDominoEndpoints σ = {2} ∧ stripWeight t σ = t := by
  have hI : IsZeckendorfSubset 3 ({2} : Finset ℕ) := by
    simp [isZeckendorfSubset_iff]
  refine ⟨boardTilingOfZeckendorfSubset 3 {2},
    Finpartition.mem_boardTilings.mpr (isBoardTiling_boardTilingOfZeckendorfSubset 3 {2}),
    stripDominoEndpoints_boardTilingOfZeckendorfSubset hI, ?_⟩
  rw [stripWeight_def, stripDominoEndpoints_boardTilingOfZeckendorfSubset hI,
    zeckendorfSubsetSum_def, Finset.sum_singleton, Nat.fib_two, pow_one]

/-- Negative witness: `{2, 3}` is not a Zeckendorf subset of `[2, 3]` (consecutive elements). -/
theorem not_isZeckendorfSubset_two_three :
    ¬ IsZeckendorfSubset 3 ({2, 3} : Finset ℕ) := by
  decide

end StripWitnesses

end PaperLib.QFibonomial
