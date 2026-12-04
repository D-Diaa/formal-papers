module

public import PaperLib.Combinatorics.Words.EditDistance
public import PaperLib.Combinatorics.Words.Bifix
public import PaperLib.Combinatorics.Words.PrefixOrder

/-!
# Levenshtein, Condensed, and Super-Condensed Word Neighborhoods

This module formalizes finite Levenshtein edit balls `List.editBall` ($N(W, d)$), condensed
(prefix-free) edit balls `List.condensedEditBall` ($CN(W, d)$), and super-condensed (infix-free)
edit balls `List.superCondensedEditBall` ($SCN(W, d)$) over a finite alphabet, proves their
inclusion hierarchy, radius-$0$ and empty-word boundary collapses, prefix-freeness and
infix-freeness, and establishes exact closed-form characterizations of `List.editDist`,
`List.editBall`, `List.condensedEditBall`, and `List.superCondensedEditBall` for unary words
`List.replicate w σ`, together with concrete separation witnesses over `Fin 2`.

## Main declarations

- `List.wordsLengthLe`, `List.mem_wordsLengthLe_iff`, `List.card_wordsLengthLe`:
  the finite set of all words of length at most $n$ over a finite alphabet $\alpha$, and its
  exact cardinality $\sum_{i=0}^{n} |\alpha|^i$.
- `List.length_le_editDist_add_length`, `List.length_sub_le_editDist`,
  `List.abs_length_sub_le_editDist`: length-difference lower bounds for `List.editDist`.
- `List.editBall`, `List.condensedEditBall`, `List.superCondensedEditBall`:
  Levenshtein, condensed, and super-condensed edit neighborhoods $N(W, d)$, $CN(W, d)$, and
  $SCN(W, d)$, with inclusion chain $SCN(W, d) \subseteq CN(W, d) \subseteq N(W, d)$, prefix-free
  and infix-free properties, and boundary characterizations for $d = 0$ and $|W| \le d$.
- `List.editDist_replicate_right`, `List.mem_editBall_replicate_iff`,
  `List.mem_condensedEditBall_replicate_iff`, `List.mem_superCondensedEditBall_replicate_iff`:
  exact Levenshtein distance to unary words `List.replicate w σ` and exact characterizations of
  $N(\sigma^w, d)$, $CN(\sigma^w, d)$, and $SCN(\sigma^w, d)$.
-/

@[expose] public section

namespace List

section WordsLengthLe

variable (α : Type*) [Fintype α] [DecidableEq α]

/-- The finite set of all words of length at most `n` over a finite alphabet `α`. -/
def wordsLengthLe (n : ℕ) : Finset (List α) :=
  (Finset.range (n + 1)).biUnion (wordsOfLength α)

/-- Definitional unfolding of `List.wordsLengthLe`. -/
lemma wordsLengthLe_def (n : ℕ) :
    wordsLengthLe α n = (Finset.range (n + 1)).biUnion (wordsOfLength α) := rfl

variable {α}

/-- A word `w` lies in `wordsLengthLe α n` if and only if `w.length ≤ n`. -/
@[simp, grind =] lemma mem_wordsLengthLe_iff {n : ℕ} {w : List α} :
    w ∈ wordsLengthLe α n ↔ w.length ≤ n := by
  rw [wordsLengthLe_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨k, hk, hw⟩
    rw [Finset.mem_range] at hk
    rw [mem_wordsOfLength] at hw
    omega
  · intro hle
    exact ⟨w.length, Finset.mem_range.mpr (by omega), mem_wordsOfLength.mpr rfl⟩

/-- Words of exact length `k ≤ n` are contained in `wordsLengthLe α n`. -/
lemma wordsOfLength_subset_wordsLengthLe {k n : ℕ} (h : k ≤ n) :
    wordsOfLength α k ⊆ wordsLengthLe α n := by
  intro w hw
  rw [mem_wordsOfLength] at hw
  exact mem_wordsLengthLe_iff.mpr (hw ▸ h)

/-- Monotonicity of `wordsLengthLe` in the length bound `n`. -/
lemma wordsLengthLe_mono {m n : ℕ} (h : m ≤ n) :
    wordsLengthLe α m ⊆ wordsLengthLe α n := by
  intro w hw
  exact mem_wordsLengthLe_iff.mpr ((mem_wordsLengthLe_iff.mp hw).trans h)

/-- The set of words of length at most `0` is `{[]}`. -/
@[simp] lemma wordsLengthLe_zero : wordsLengthLe α 0 = {[]} := by
  ext w
  simp [length_eq_zero_iff]

/-- Decomposition of `wordsLengthLe α (n + 1)` into `wordsLengthLe α n` and
`wordsOfLength α (n + 1)`. -/
lemma wordsLengthLe_succ (n : ℕ) :
    wordsLengthLe α (n + 1) = wordsLengthLe α n ∪ wordsOfLength α (n + 1) := by
  ext w
  simp only [mem_wordsLengthLe_iff, Finset.mem_union, mem_wordsOfLength]
  omega

/-- Distinct length fibers `wordsOfLength α i` are pairwise disjoint. -/
lemma pairwiseDisjoint_wordsOfLength (s : Set ℕ) :
    s.PairwiseDisjoint (wordsOfLength α) := by
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro w hwi hwj
  rw [mem_wordsOfLength] at hwi hwj
  exact hij (hwi.symm.trans hwj)

variable (α)

/-- Exact cardinality of `wordsLengthLe α n`: $\sum_{i=0}^{n} |\alpha|^i$. -/
@[simp, grind =] lemma card_wordsLengthLe (n : ℕ) :
    (wordsLengthLe α n).card = ∑ i ∈ Finset.range (n + 1), Fintype.card α ^ i := by
  rw [wordsLengthLe_def, Finset.card_biUnion (pairwiseDisjoint_wordsOfLength _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact card_wordsOfLength α i

/-- Cardinality recurrence for `wordsLengthLe α (n + 1)`. -/
lemma card_wordsLengthLe_succ (n : ℕ) :
    (wordsLengthLe α (n + 1)).card = (wordsLengthLe α n).card + Fintype.card α ^ (n + 1) := by
  rw [card_wordsLengthLe, card_wordsLengthLe, Finset.sum_range_succ]

end WordsLengthLe

section EditDistanceLengthBounds

variable {α : Type*} [DecidableEq α]

/-- The length of `u` is at most `editDist u v + v.length`. -/
theorem length_le_editDist_add_length (u v : List α) :
    u.length ≤ editDist u v + v.length := by
  have h := (hasEditSeq_editDist v u).length_le_add
  rw [editDist_comm] at h
  omega

/-- The length of `v` is at most `u.length + editDist u v`. -/
theorem length_le_length_add_editDist (u v : List α) :
    v.length ≤ u.length + editDist u v :=
  (hasEditSeq_editDist u v).length_le_add

/-- Truncated length difference `u.length - v.length` is bounded above by `editDist u v`. -/
theorem length_sub_le_editDist (u v : List α) : u.length - v.length ≤ editDist u v := by
  have h := length_le_editDist_add_length u v
  omega

/-- Natural absolute length difference between `u` and `v` is bounded above by `editDist u v`. -/
theorem natAbs_length_sub_le_editDist (u v : List α) :
    Int.natAbs ((u.length : ℤ) - (v.length : ℤ)) ≤ editDist u v := by
  have h1 := length_le_editDist_add_length u v
  have h2 := length_le_length_add_editDist u v
  omega

/-- Integer absolute length difference `|(u.length : ℤ) - (v.length : ℤ)|` is at most
`(editDist u v : ℤ)`. -/
theorem abs_length_sub_le_editDist (u v : List α) :
    |(u.length : ℤ) - (v.length : ℤ)| ≤ (editDist u v : ℤ) := by
  have h1 := length_le_editDist_add_length u v
  have h2 := length_le_length_add_editDist u v
  rw [abs_le]
  omega

/-- Words of different lengths have strictly positive edit distance. -/
lemma editDist_pos_of_length_ne {u v : List α} (h : u.length ≠ v.length) :
    0 < editDist u v := by
  have h1 := length_le_editDist_add_length u v
  have h2 := length_le_length_add_editDist u v
  omega

end EditDistanceLengthBounds

section EditNeighborhoodDefs

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The Levenshtein edit ball $N(W, d)$ consisting of all words $U \in \alpha^*$ with
$\mathrm{ED}(U, W) \le d$. -/
def editBall (W : List α) (d : ℕ) : Finset (List α) :=
  (wordsLengthLe α (d + W.length)).filter (fun U ↦ editDist U W ≤ d)

/-- Definitional unfolding of `List.editBall`. -/
lemma editBall_def (W : List α) (d : ℕ) :
    editBall W d = (wordsLengthLe α (d + W.length)).filter (fun U ↦ editDist U W ≤ d) := rfl

/-- Membership characterization of `List.editBall`: `U ∈ editBall W d ↔ editDist U W ≤ d`. -/
@[simp, grind =] lemma mem_editBall_iff {W U : List α} {d : ℕ} :
    U ∈ editBall W d ↔ editDist U W ≤ d := by
  rw [editBall_def, Finset.mem_filter, mem_wordsLengthLe_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  exact (length_le_editDist_add_length U W).trans (Nat.add_le_add_right h W.length)

/-- The condensed edit ball $CN(W, d) := N(W, d) \setminus N(W, d)\alpha^+$, consisting of words
in $N(W, d)$ having no strict prefix in $N(W, d)$. -/
def condensedEditBall (W : List α) (d : ℕ) : Finset (List α) :=
  (editBall W d).filter (fun U ↦ ∀ i < U.length, ¬ editDist (U.take i) W ≤ d)

/-- Definitional unfolding of `List.condensedEditBall`. -/
lemma condensedEditBall_def (W : List α) (d : ℕ) :
    condensedEditBall W d =
      (editBall W d).filter (fun U ↦ ∀ i < U.length, ¬ editDist (U.take i) W ≤ d) :=
  rfl

/-- Bounded-index prefix characterization of `List.condensedEditBall`. -/
lemma mem_condensedEditBall_iff_take {W U : List α} {d : ℕ} :
    U ∈ condensedEditBall W d ↔
      U ∈ editBall W d ∧ ∀ i < U.length, U.take i ∉ editBall W d := by
  simp only [condensedEditBall_def, Finset.mem_filter, mem_editBall_iff]

/-- Membership characterization of `List.condensedEditBall`. -/
@[simp, grind =] lemma mem_condensedEditBall_iff {W U : List α} {d : ℕ} :
    U ∈ condensedEditBall W d ↔
      U ∈ editBall W d ∧ ∀ P : List α, StrictPrefix P U → P ∉ editBall W d := by
  rw [mem_condensedEditBall_iff_take]
  refine and_congr_right fun _ ↦ ⟨fun h P hsp ↦ ?_, fun h i hi ↦ ?_⟩
  · have hlen := hsp.length_lt
    have htake : U.take P.length = P := (prefix_iff_eq_take.mp hsp.isPrefix).symm
    rw [← htake]
    exact h P.length hlen
  · exact h (U.take i) (strictPrefix_iff_isPrefix_and_length_lt.mpr
      ⟨take_prefix i U, by simp [hi]⟩)

/-- `wordPrefixes`-based characterization of `List.condensedEditBall`. -/
lemma mem_condensedEditBall_iff_wordPrefixes {W U : List α} {d : ℕ} :
    U ∈ condensedEditBall W d ↔
      U ∈ editBall W d ∧ ∀ P ∈ wordPrefixes U, StrictPrefix P U → P ∉ editBall W d := by
  rw [mem_condensedEditBall_iff]
  refine and_congr_right fun _ ↦ ⟨fun h P _ hsp ↦ h P hsp, fun h P hsp ↦ ?_⟩
  exact h P (mem_wordPrefixes_iff.mpr hsp.isPrefix) hsp

/-- Append characterization matching $N(W, d) \setminus N(W, d)\alpha^+$:
`U ∈ condensedEditBall W d` iff `U ∈ editBall W d` and `U` is not `P ++ T` for any
`P ∈ editBall W d` and nonempty `T`. -/
lemma mem_condensedEditBall_iff_not_exists_append {W U : List α} {d : ℕ} :
    U ∈ condensedEditBall W d ↔
      U ∈ editBall W d ∧ ¬ ∃ P ∈ editBall W d, ∃ T : List α, T ≠ [] ∧ U = P ++ T := by
  rw [mem_condensedEditBall_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro h ⟨P, hP, T, hT, rfl⟩
    have hsp : StrictPrefix P (P ++ T) :=
      ⟨prefix_append P T, fun heq ↦ by
        have hlen := congrArg length heq
        simp only [length_append] at hlen
        exact hT (length_eq_zero_iff.mp (by omega))⟩
    exact h P hsp hP
  · intro h P hsp hP
    rcases hsp.isPrefix with ⟨T, hPT⟩
    have hT : T ≠ [] := by
      intro hnil
      rw [hnil, append_nil] at hPT
      exact hsp.ne hPT
    exact h ⟨P, hP, T, hT, hPT.symm⟩

private lemma forall_slice_notMem_iff_forall_infix {W U : List α} {d : ℕ} :
    (∀ i ≤ U.length, ∀ j ≤ U.length - i,
      (0 < i ∨ i + j < U.length) → ¬ editDist ((U.drop i).take j) W ≤ d) ↔
      ∀ X S Y : List α, X ++ S ++ Y = U → (X ≠ [] ∨ Y ≠ []) → S ∉ editBall W d := by
  constructor
  · intro h X S Y hU hXY hSed
    have hlen : U.length = X.length + S.length + Y.length := by
      simpa only [length_append] using (congrArg length hU).symm
    have hS : (U.drop X.length).take S.length = S := by
      rw [← hU, append_assoc, drop_left, take_left]
    refine h X.length (by omega) S.length (by omega) ?_ ?_
    · rcases hXY with hX | hY
      · exact Or.inl (length_pos_of_ne_nil hX)
      · have := length_pos_of_ne_nil hY
        exact Or.inr (by omega)
    · rw [hS]
      exact mem_editBall_iff.mp hSed
  · intro h i hi j hj hij hslice
    refine h (U.take i) ((U.drop i).take j) ((U.drop i).drop j) ?_ ?_
      (mem_editBall_iff.mpr hslice)
    · rw [append_assoc, take_append_drop, take_append_drop]
    · rcases hij with hi_pos | hij_lt
      · left
        exact ne_nil_of_length_pos (by rw [length_take]; omega)
      · right
        exact ne_nil_of_length_pos (by simp only [length_drop]; omega)

/-- The super-condensed edit ball $SCN(W, d)$, consisting of words in $N(W, d)$ admitting no
proper contiguous subword (infix) in $N(W, d)$. -/
def superCondensedEditBall (W : List α) (d : ℕ) : Finset (List α) :=
  (editBall W d).filter (fun U ↦
    ∀ i ≤ U.length, ∀ j ≤ U.length - i,
      (0 < i ∨ i + j < U.length) → ¬ editDist ((U.drop i).take j) W ≤ d)

/-- Definitional unfolding of `List.superCondensedEditBall`. -/
lemma superCondensedEditBall_def (W : List α) (d : ℕ) :
    superCondensedEditBall W d =
      (editBall W d).filter (fun U ↦
        ∀ i ≤ U.length, ∀ j ≤ U.length - i,
          (0 < i ∨ i + j < U.length) → ¬ editDist ((U.drop i).take j) W ≤ d) := rfl

/-- Membership characterization of `List.superCondensedEditBall`. -/
@[simp, grind =] lemma mem_superCondensedEditBall_iff {W U : List α} {d : ℕ} :
    U ∈ superCondensedEditBall W d ↔
      U ∈ editBall W d ∧
        ∀ X S Y : List α, X ++ S ++ Y = U → (X ≠ [] ∨ Y ≠ []) → S ∉ editBall W d := by
  rw [superCondensedEditBall_def, Finset.mem_filter, forall_slice_notMem_iff_forall_infix]

/-- Proper-infix characterization of `List.superCondensedEditBall`. -/
lemma mem_superCondensedEditBall_iff_isInfix {W U : List α} {d : ℕ} :
    U ∈ superCondensedEditBall W d ↔
      U ∈ editBall W d ∧ ∀ S : List α, S <:+: U → S ≠ U → S ∉ editBall W d := by
  rw [mem_superCondensedEditBall_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro h S ⟨X, Y, hU⟩ hne
    have hXY : X ≠ [] ∨ Y ≠ [] := by
      by_contra hnot
      rw [not_or, not_ne_iff, not_ne_iff] at hnot
      rw [hnot.1, hnot.2, nil_append, append_nil] at hU
      exact hne hU
    exact h X S Y hU hXY
  · intro h X S Y hU hXY
    refine h S ⟨X, Y, hU⟩ ?_
    intro hSU
    have hlen := congrArg length hU
    rw [hSU] at hlen
    simp only [length_append] at hlen
    rcases hXY with hX | hY
    · exact hX (length_eq_zero_iff.mp (by omega))
    · exact hY (length_eq_zero_iff.mp (by omega))

end EditNeighborhoodDefs

section EditNeighborhoodProperties

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Every center word belongs to its own edit ball. -/
lemma self_mem_editBall (W : List α) (d : ℕ) : W ∈ editBall W d := by
  simp

/-- Every edit ball is nonempty. -/
lemma editBall_nonempty (W : List α) (d : ℕ) : (editBall W d).Nonempty :=
  ⟨W, self_mem_editBall W d⟩

/-- Monotonicity of `List.editBall` with respect to radius `d`. -/
lemma editBall_mono {W : List α} {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    editBall W d₁ ⊆ editBall W d₂ := by
  intro U hU
  rw [mem_editBall_iff] at hU ⊢
  exact hU.trans h

/-- Every word in `editBall W d` has length at most `d + W.length`. -/
lemma length_le_of_mem_editBall {W U : List α} {d : ℕ} (h : U ∈ editBall W d) :
    U.length ≤ d + W.length :=
  (length_le_editDist_add_length U W).trans (Nat.add_le_add_right (mem_editBall_iff.mp h) W.length)

/-- Every word `U ∈ editBall W d` satisfies `W.length ≤ d + U.length`. -/
lemma length_le_add_of_mem_editBall {W U : List α} {d : ℕ} (h : U ∈ editBall W d) :
    W.length ≤ d + U.length := by
  have h1 := length_le_length_add_editDist U W
  have h2 := mem_editBall_iff.mp h
  omega

/-- The empty word belongs to `editBall W d` if and only if `W.length ≤ d`. -/
@[grind =] lemma nil_mem_editBall_iff {W : List α} {d : ℕ} :
    [] ∈ editBall W d ↔ W.length ≤ d := by
  simp

/-- The radius-`0` edit ball around `W` is the singleton `{W}`. -/
@[simp] lemma editBall_zero (W : List α) : editBall W 0 = {W} := by
  ext U
  simp

/-- The super-condensed edit ball is contained in the condensed edit ball:
$SCN(W, d) \subseteq CN(W, d)$. -/
theorem superCondensedEditBall_subset_condensedEditBall (W : List α) (d : ℕ) :
    superCondensedEditBall W d ⊆ condensedEditBall W d := by
  intro U hU
  rw [mem_superCondensedEditBall_iff] at hU
  rw [mem_condensedEditBall_iff_not_exists_append]
  refine ⟨hU.1, ?_⟩
  rintro ⟨P, hP, T, hT, rfl⟩
  exact hU.2 [] P T rfl (Or.inr hT) hP

/-- Cardinality bound $|SCN(W, d)| \le |CN(W, d)|$. -/
theorem card_superCondensedEditBall_le_card_condensedEditBall (W : List α) (d : ℕ) :
    (superCondensedEditBall W d).card ≤ (condensedEditBall W d).card :=
  Finset.card_le_card (superCondensedEditBall_subset_condensedEditBall W d)

/-- The condensed edit ball is contained in the edit ball: $CN(W, d) \subseteq N(W, d)$. -/
theorem condensedEditBall_subset_editBall (W : List α) (d : ℕ) :
    condensedEditBall W d ⊆ editBall W d :=
  Finset.filter_subset _ _

/-- Cardinality bound $|CN(W, d)| \le |N(W, d)|$. -/
theorem card_condensedEditBall_le_card_editBall (W : List α) (d : ℕ) :
    (condensedEditBall W d).card ≤ (editBall W d).card :=
  Finset.card_le_card (condensedEditBall_subset_editBall W d)

/-- The super-condensed edit ball is contained in the edit ball: $SCN(W, d) \subseteq N(W, d)$. -/
theorem superCondensedEditBall_subset_editBall (W : List α) (d : ℕ) :
    superCondensedEditBall W d ⊆ editBall W d :=
  (superCondensedEditBall_subset_condensedEditBall W d).trans
    (condensedEditBall_subset_editBall W d)

/-- Cardinality bound $|SCN(W, d)| \le |N(W, d)|$. -/
theorem card_superCondensedEditBall_le_card_editBall (W : List α) (d : ℕ) :
    (superCondensedEditBall W d).card ≤ (editBall W d).card :=
  Finset.card_le_card (superCondensedEditBall_subset_editBall W d)

/-- The radius-`0` condensed edit ball around `W` is `{W}`. -/
@[simp] lemma condensedEditBall_zero (W : List α) : condensedEditBall W 0 = {W} := by
  ext U
  rw [mem_condensedEditBall_iff, Finset.mem_singleton]
  constructor
  · intro h
    rw [mem_editBall_iff, Nat.le_zero, editDist_eq_zero] at h
    exact h.1
  · rintro rfl
    refine ⟨self_mem_editBall _ 0, fun P hsp hPW ↦ ?_⟩
    rw [mem_editBall_iff, Nat.le_zero, editDist_eq_zero] at hPW
    exact hsp.ne hPW

/-- The radius-`0` super-condensed edit ball around `W` is `{W}`. -/
@[simp] lemma superCondensedEditBall_zero (W : List α) : superCondensedEditBall W 0 = {W} := by
  ext U
  rw [mem_superCondensedEditBall_iff_isInfix, Finset.mem_singleton]
  constructor
  · intro h
    rw [mem_editBall_iff, Nat.le_zero, editDist_eq_zero] at h
    exact h.1
  · rintro rfl
    refine ⟨self_mem_editBall _ 0, fun S _ hne hSW ↦ ?_⟩
    rw [mem_editBall_iff, Nat.le_zero, editDist_eq_zero] at hSW
    exact hne hSW

/-- The empty word belongs to `condensedEditBall W d` if and only if `W.length ≤ d`. -/
@[grind =] lemma nil_mem_condensedEditBall_iff {W : List α} {d : ℕ} :
    [] ∈ condensedEditBall W d ↔ W.length ≤ d := by
  rw [mem_condensedEditBall_iff, nil_mem_editBall_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun P hsp ↦ absurd hsp (not_strictPrefix_nil_right P)⟩⟩

/-- The empty word belongs to `superCondensedEditBall W d` if and only if `W.length ≤ d`. -/
@[grind =] lemma nil_mem_superCondensedEditBall_iff {W : List α} {d : ℕ} :
    [] ∈ superCondensedEditBall W d ↔ W.length ≤ d := by
  rw [mem_superCondensedEditBall_iff, nil_mem_editBall_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun X S Y hU hXY ↦ ?_⟩⟩
  have hnil : X = [] ∧ S = [] ∧ Y = [] := by
    rcases X with _ | ⟨_, _⟩ <;> rcases S with _ | ⟨_, _⟩ <;> rcases Y with _ | ⟨_, _⟩ <;>
      simp_all
  rcases hXY with hX | hY
  · exact absurd hnil.1 hX
  · exact absurd hnil.2.2 hY

/-- When `W.length ≤ d`, the condensed edit ball collapses to `{[]}`. -/
theorem condensedEditBall_eq_singleton_nil_of_le {W : List α} {d : ℕ} (h : W.length ≤ d) :
    condensedEditBall W d = {[]} := by
  ext U
  rw [Finset.mem_singleton]
  constructor
  · intro hU
    by_contra hne
    rw [mem_condensedEditBall_iff] at hU
    exact hU.2 [] (strictPrefix_nil_left hne) (nil_mem_editBall_iff.mpr h)
  · rintro rfl
    exact nil_mem_condensedEditBall_iff.mpr h

/-- When `W.length ≤ d`, the super-condensed edit ball collapses to `{[]}`. -/
theorem superCondensedEditBall_eq_singleton_nil_of_le {W : List α} {d : ℕ} (h : W.length ≤ d) :
    superCondensedEditBall W d = {[]} := by
  ext U
  rw [Finset.mem_singleton]
  constructor
  · intro hU
    have hU' := superCondensedEditBall_subset_condensedEditBall W d hU
    rw [condensedEditBall_eq_singleton_nil_of_le h, Finset.mem_singleton] at hU'
    exact hU'
  · rintro rfl
    exact nil_mem_superCondensedEditBall_iff.mpr h

/-- When `d < W.length`, every word in `condensedEditBall W d` is nonempty. -/
theorem ne_nil_of_mem_condensedEditBall {W U : List α} {d : ℕ} (hd : d < W.length)
    (hU : U ∈ condensedEditBall W d) : U ≠ [] := by
  rintro rfl
  rw [nil_mem_condensedEditBall_iff] at hU
  omega

/-- When `d < W.length`, every word in `superCondensedEditBall W d` is nonempty. -/
theorem ne_nil_of_mem_superCondensedEditBall {W U : List α} {d : ℕ} (hd : d < W.length)
    (hU : U ∈ superCondensedEditBall W d) : U ≠ [] :=
  ne_nil_of_mem_condensedEditBall hd (superCondensedEditBall_subset_condensedEditBall W d hU)

/-- Every word `U ∈ editBall W d` admits a prefix belonging to `condensedEditBall W d`. -/
theorem exists_prefix_mem_condensedEditBall_of_mem_editBall {W U : List α} {d : ℕ}
    (hU : U ∈ editBall W d) : ∃ P ∈ condensedEditBall W d, P <+: U := by
  classical
  have hex : ∃ n : ℕ, ∃ P : List α, P.length = n ∧ P <+: U ∧ P ∈ editBall W d :=
    ⟨U.length, U, rfl, prefix_rfl, hU⟩
  obtain ⟨P, hlen, hPU, hPed⟩ := Nat.find_spec hex
  refine ⟨P, mem_condensedEditBall_iff.mpr ⟨hPed, fun Q hQP hQed ↦ ?_⟩, hPU⟩
  exact Nat.find_min hex (hlen ▸ hQP.length_lt) ⟨Q, rfl, hQP.isPrefix.trans hPU, hQed⟩

/-- Every condensed edit ball is nonempty. -/
lemma condensedEditBall_nonempty (W : List α) (d : ℕ) : (condensedEditBall W d).Nonempty :=
  let ⟨P, hP, _⟩ := exists_prefix_mem_condensedEditBall_of_mem_editBall (self_mem_editBall W d)
  ⟨P, hP⟩

/-- Every word `U ∈ editBall W d` admits an infix belonging to `superCondensedEditBall W d`. -/
theorem exists_infix_mem_superCondensedEditBall_of_mem_editBall {W U : List α} {d : ℕ}
    (hU : U ∈ editBall W d) : ∃ S ∈ superCondensedEditBall W d, S <:+: U := by
  classical
  have hex : ∃ n : ℕ, ∃ S : List α, S.length = n ∧ S <:+: U ∧ S ∈ editBall W d :=
    ⟨U.length, U, rfl, infix_rfl, hU⟩
  obtain ⟨S, hlen, hSU, hSed⟩ := Nat.find_spec hex
  refine ⟨S, mem_superCondensedEditBall_iff_isInfix.mpr ⟨hSed, fun T hTS hne hTed ↦ ?_⟩, hSU⟩
  have hlt : T.length < S.length := by
    rcases hTS with ⟨X, Y, hS⟩
    have hlenS := congrArg length hS
    simp only [length_append] at hlenS
    have hXY : X ≠ [] ∨ Y ≠ [] := by
      by_contra hnot
      rw [not_or, not_ne_iff, not_ne_iff] at hnot
      rw [hnot.1, hnot.2, nil_append, append_nil] at hS
      exact hne hS
    rcases hXY with hX | hY
    · have := length_pos_of_ne_nil hX; omega
    · have := length_pos_of_ne_nil hY; omega
  exact Nat.find_min hex (hlen ▸ hlt) ⟨T, rfl, hTS.trans hSU, hTed⟩

/-- Every super-condensed edit ball is nonempty. -/
lemma superCondensedEditBall_nonempty (W : List α) (d : ℕ) :
    (superCondensedEditBall W d).Nonempty :=
  let ⟨S, hS, _⟩ := exists_infix_mem_superCondensedEditBall_of_mem_editBall (self_mem_editBall W d)
  ⟨S, hS⟩

/-- `condensedEditBall W d` is prefix-free: no member is a strict prefix of another member. -/
theorem not_strictPrefix_of_mem_condensedEditBall {W P U : List α} {d : ℕ}
    (hP : P ∈ condensedEditBall W d) (hU : U ∈ condensedEditBall W d) : ¬ StrictPrefix P U :=
  fun hsp ↦ (mem_condensedEditBall_iff.mp hU).2 P hsp (condensedEditBall_subset_editBall W d hP)

/-- `superCondensedEditBall W d` is infix-free: no member is a proper infix of another member. -/
theorem not_proper_infix_of_mem_superCondensedEditBall {W S U : List α} {d : ℕ}
    (hS : S ∈ superCondensedEditBall W d) (hU : U ∈ superCondensedEditBall W d)
    (hin : S <:+: U) : S = U := by
  by_contra hne
  exact (mem_superCondensedEditBall_iff_isInfix.mp hU).2 S hin hne
    (superCondensedEditBall_subset_editBall W d hS)

/-- Appending any nonempty suffix `T` to a word `U ∈ condensedEditBall W d` yields a word outside
`condensedEditBall W d`. -/
lemma append_notMem_condensedEditBall {W U T : List α} {d : ℕ}
    (hU : U ∈ condensedEditBall W d) (hT : T ≠ []) : U ++ T ∉ condensedEditBall W d := by
  intro hUT
  rw [mem_condensedEditBall_iff_not_exists_append] at hUT
  exact hUT.2 ⟨U, condensedEditBall_subset_editBall W d hU, T, hT, rfl⟩

end EditNeighborhoodProperties

section UnaryEditDistance

variable {α : Type*} [DecidableEq α]

/-- Exact Levenshtein edit distance from any word `u` to the unary word `List.replicate w σ`:
$\mathrm{ED}(u, \sigma^w) = \max(|u|, w) - \min(|u|_\sigma, w)$. -/
theorem editDist_replicate_right (u : List α) (w : ℕ) (σ : α) :
    editDist u (replicate w σ) = max u.length w - min (u.count σ) w := by
  induction u generalizing w with
  | nil => simp
  | cons a u ih_u =>
    induction w with
    | zero => simp
    | succ w ih_w =>
      have h1 := ih_u (w + 1)
      have h2 := ih_w
      have h3 := ih_u w
      have hcn : u.count σ ≤ u.length := count_le_length
      have hcons_rep : replicate (w + 1) σ = σ :: replicate w σ := replicate_succ
      have hlen_a : (a :: u).length = u.length + 1 := length_cons
      rw [hcons_rep, editDist_cons_cons]
      rw [← hcons_rep, h1]
      rw [h2]
      rw [h3]
      by_cases ha : a = σ
      · subst ha
        have hcnt : (a :: u).count a = u.count a + 1 := count_cons_self
        rw [hcnt, hlen_a]
        simp only [↓reduceIte, add_zero]
        rcases le_total u.length w with hlen | hlen <;>
          rcases le_total (u.count a) w with hcu | hcu <;> omega
      · have hcnt : (a :: u).count σ = u.count σ := by simp [ha]
        rw [hcnt, hlen_a]
        simp only [ha, ↓reduceIte]
        rcases le_total u.length w with hlen | hlen <;>
          rcases le_total (u.count σ) w with hcu | hcu <;> omega

/-- Exact Levenshtein edit distance from `List.replicate w σ` to any word `u`. -/
theorem editDist_replicate_left (w : ℕ) (σ : α) (u : List α) :
    editDist (replicate w σ) u = max w u.length - min w (u.count σ) := by
  rw [editDist_comm, editDist_replicate_right, max_comm, min_comm]

/-- Exact Levenshtein edit distance between two unary words `replicate m a` and `replicate n b`. -/
theorem editDist_replicate_replicate (m n : ℕ) (a b : α) :
    editDist (replicate m a) (replicate n b) = if a = b then max m n - min m n else max m n := by
  rw [editDist_replicate_right, length_replicate, count_replicate]
  by_cases hab : a = b
  · subst hab
    simp [↓reduceIte]
  · simp [hab, beq_false_of_ne hab]

/-- Unpacking of the unary edit-distance bound `max u.length w - min (u.count σ) w ≤ d` into
three linear inequalities on `u.length`, `u.count σ`, `w`, and `d`. -/
lemma max_length_sub_min_count_le_iff {u : List α} {w d : ℕ} {σ : α} :
    max u.length w - min (u.count σ) w ≤ d ↔
      u.length ≤ d + u.count σ ∧ u.length ≤ d + w ∧ w ≤ d + u.count σ := by
  have hcn : u.count σ ≤ u.length := count_le_length
  omega

end UnaryEditDistance

section UnaryEditNeighborhood

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Exact membership criterion for `editBall (replicate w σ) d`. -/
theorem mem_editBall_replicate_iff {u : List α} {w d : ℕ} {σ : α} :
    u ∈ editBall (replicate w σ) d ↔ max u.length w - min (u.count σ) w ≤ d := by
  rw [mem_editBall_iff, editDist_replicate_right]

/-- Linear-inequality membership criterion for `editBall (replicate w σ) d`. -/
lemma mem_editBall_replicate_iff_bounds {u : List α} {w d : ℕ} {σ : α} :
    u ∈ editBall (replicate w σ) d ↔
      u.length ≤ d + u.count σ ∧ u.length ≤ d + w ∧ w ≤ d + u.count σ :=
  mem_editBall_replicate_iff.trans max_length_sub_min_count_le_iff

/-- Exact characterization of `condensedEditBall (replicate w σ) d` for `d ≤ w`. -/
theorem mem_condensedEditBall_replicate_iff {u : List α} {w d : ℕ} {σ : α} (hdw : d ≤ w) :
    u ∈ condensedEditBall (replicate w σ) d ↔
      w - d ≤ u.length ∧ u.length ≤ w ∧ u.count σ = w - d ∧
        ∀ h : u ≠ [], u.getLast h = σ := by
  constructor
  · intro hu
    rcases eq_or_lt_of_le hdw with hdw_eq | hlt
    · subst hdw_eq
      have hnil : u = [] := by
        have hcol : condensedEditBall (replicate d σ) d = {[]} :=
          condensedEditBall_eq_singleton_nil_of_le (by simp)
        rw [hcol, Finset.mem_singleton] at hu
        exact hu
      subst hnil
      simp
    · have hne : u ≠ [] := ne_nil_of_mem_condensedEditBall (by simpa using hlt) hu
      have hlast_eq : u = u.dropLast ++ [u.getLast hne] := (dropLast_append_getLast hne).symm
      set p := u.dropLast
      set a := u.getLast hne
      have hu_mem := mem_condensedEditBall_iff.mp hu
      have hbounds := mem_editBall_replicate_iff_bounds.mp hu_mem.1
      have hsp : StrictPrefix p u := by
        rw [strictPrefix_iff_exists_cons_append]
        exact ⟨a, [], hlast_eq⟩
      have hp_notMem := hu_mem.2 p hsp
      rw [mem_editBall_replicate_iff_bounds] at hp_notMem
      have hlen_u : u.length = p.length + 1 := by
        simpa [length_append, length_singleton] using congrArg length hlast_eq
      have hcnt_u : u.count σ = p.count σ + if a = σ then 1 else 0 := by
        have hca := congrArg (List.count σ) hlast_eq
        rw [count_append, count_singleton] at hca
        by_cases ha : a = σ
        · subst ha; simpa using hca
        · simpa [beq_false_of_ne ha, ha] using hca
      have hite_le : (if a = σ then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have hp_le1 : p.length ≤ d + p.count σ := by omega
      have hp_le2 : p.length ≤ d + w := by omega
      have hp_not3 : ¬ w ≤ d + p.count σ := fun h3 ↦ hp_notMem ⟨hp_le1, hp_le2, h3⟩
      have ha : a = σ := by
        by_contra hane
        simp only [hane, ↓reduceIte, add_zero] at hcnt_u
        omega
      simp only [ha, ↓reduceIte] at hcnt_u
      have hcnt_eq : u.count σ = w - d := by omega
      have hlen_le : u.length ≤ w := by omega
      have hlen_ge : w - d ≤ u.length := count_le_length.trans' hcnt_eq.ge
      exact ⟨hlen_ge, hlen_le, hcnt_eq, fun _ ↦ ha⟩
  · rintro ⟨_, hlen_le, hcnt_eq, hlast⟩
    have hmem : u ∈ editBall (replicate w σ) d := by
      rw [mem_editBall_replicate_iff_bounds]
      omega
    rw [mem_condensedEditBall_iff]
    refine ⟨hmem, fun P hsp hP ↦ ?_⟩
    have hne : u ≠ [] := ne_nil_of_length_pos (Nat.zero_lt_of_lt hsp.length_lt)
    have hlast_eq : u = u.dropLast ++ [σ] := by
      simpa [hlast hne] using (dropLast_append_getLast hne).symm
    have hPp : P <+: u.dropLast := by
      have hp' : P <+: u.dropLast ++ [σ] := hlast_eq ▸ hsp.isPrefix
      rcases prefix_append_singleton_iff.mp hp' with hPp | hPu
      · exact hPp
      · exact absurd (hPu.trans hlast_eq.symm) hsp.ne
    have hPcnt : P.count σ ≤ u.dropLast.count σ := hPp.sublist.count_le σ
    have hucnt : u.count σ = u.dropLast.count σ + 1 := by
      have hca := congrArg (List.count σ) hlast_eq
      simpa [count_append, count_singleton] using hca
    have hP_bounds := mem_editBall_replicate_iff_bounds.mp hP
    omega

/-- Snoc characterization of `condensedEditBall (replicate w σ) d` for strict radius `d < w`. -/
theorem mem_condensedEditBall_replicate_iff_snoc {u : List α} {w d : ℕ} {σ : α} (hdw : d < w) :
    u ∈ condensedEditBall (replicate w σ) d ↔
      u.length ≤ w ∧ u.count σ = w - d ∧ ∃ p : List α, u = p ++ [σ] := by
  rw [mem_condensedEditBall_replicate_iff hdw.le]
  constructor
  · rintro ⟨_, hlen, hcnt, hlast⟩
    have hne : u ≠ [] := by
      intro hnil
      rw [hnil, count_nil] at hcnt
      omega
    exact ⟨hlen, hcnt, u.dropLast, by simpa [hlast hne] using (dropLast_append_getLast hne).symm⟩
  · rintro ⟨hlen, hcnt, p, rfl⟩
    refine ⟨count_le_length.trans' hcnt.ge, hlen, hcnt, fun _ ↦ ?_⟩
    simp

/-- Exact characterization of `superCondensedEditBall (replicate w σ) d` for `d < w`. -/
theorem mem_superCondensedEditBall_replicate_iff {u : List α} {w d : ℕ} {σ : α} (hdw : d < w) :
    u ∈ superCondensedEditBall (replicate w σ) d ↔
      w - d ≤ u.length ∧ u.length ≤ w ∧ u.count σ = w - d ∧
        (u = [σ] ∨ ∃ v : List α, u = [σ] ++ v ++ [σ]) := by
  constructor
  · intro hu
    have hcon := (mem_condensedEditBall_replicate_iff_snoc hdw).mp
      (superCondensedEditBall_subset_condensedEditBall _ _ hu)
    rcases hcon with ⟨hlen, hcnt, p, rfl⟩
    have hu_mem := mem_superCondensedEditBall_iff.mp hu
    rcases p with _ | ⟨a, r⟩
    · have hcnt' : 1 = w - d := by
        simpa [nil_append, count_singleton] using hcnt
      exact ⟨by simp only [nil_append, length_singleton]; omega, hlen, hcnt, Or.inl rfl⟩
    · have ha : a = σ := by
        by_contra hane
        have htail_not : r ++ [σ] ∉ editBall (replicate w σ) d :=
          hu_mem.2 [a] (r ++ [σ]) [] (by simp) (Or.inl (cons_ne_nil a []))
        rw [mem_editBall_replicate_iff_bounds] at htail_not
        have hcnt_tail : (r ++ [σ]).count σ = ((a :: r) ++ [σ]).count σ := by
          simp [cons_append, hane]
        have hlen_tail : (r ++ [σ]).length + 1 = ((a :: r) ++ [σ]).length := by
          simp [length_append]
        omega
      subst ha
      exact ⟨count_le_length.trans' hcnt.ge, hlen, hcnt, Or.inr ⟨r, by simp⟩⟩
  · rintro ⟨hlen_ge, hlen_le, hcnt, hu_form⟩
    have hcon : u ∈ condensedEditBall (replicate w σ) d := by
      rw [mem_condensedEditBall_replicate_iff_snoc hdw]
      rcases hu_form with rfl | ⟨v, rfl⟩
      · exact ⟨hlen_le, hcnt, [], rfl⟩
      · exact ⟨hlen_le, hcnt, [σ] ++ v, by rw [append_assoc]⟩
    rw [mem_superCondensedEditBall_iff]
    refine ⟨condensedEditBall_subset_editBall _ _ hcon, fun X S Y hU hXY hS ↦ ?_⟩
    have hS_bounds := mem_editBall_replicate_iff_bounds.mp hS
    rcases hu_form with rfl | ⟨v, rfl⟩
    · have hlen := congrArg length hU
      simp only [length_append, length_singleton] at hlen
      rcases hXY with hX | hY
      · have := length_pos_of_ne_nil hX
        have hSnil : S = [] := length_eq_zero_iff.mp (by omega)
        rw [hSnil, count_nil] at hS_bounds
        omega
      · have := length_pos_of_ne_nil hY
        have hSnil : S = [] := length_eq_zero_iff.mp (by omega)
        rw [hSnil, count_nil] at hS_bounds
        omega
    · have hcnt_sum : X.count σ + S.count σ + Y.count σ = w - d := by
        have h := congrArg (List.count σ) hU
        simpa only [count_append] using h.trans hcnt
      rcases hXY with hX | hY
      · have hX_head : 1 ≤ X.count σ := by
          rcases X with _ | ⟨x, X'⟩
          · exact absurd rfl hX
          · simp only [cons_append] at hU
            have hx : x = σ := (cons.inj hU).1
            subst hx
            simp [count_cons_self]
        omega
      · have hY_last : 1 ≤ Y.count σ := by
          have hY_eq := (dropLast_append_getLast hY).symm
          set Y' := Y.dropLast
          set y := Y.getLast hY
          have hU' : (X ++ S ++ Y') ++ [y] = ([σ] ++ v) ++ [σ] := by
            simpa [append_assoc, ← hY_eq] using hU
          have hy : y = σ := (cons.inj (by simpa using congrArg List.reverse hU')).1
          have hcnt_Y : Y.count σ = Y'.count σ + [y].count σ := by
            have := congrArg (List.count σ) hY_eq
            simpa [count_append] using this
          subst hy
          simp [hcnt_Y]
        omega

/-- When `w = d + 1`, the super-condensed edit ball collapses to the singleton `{[σ]}`. -/
theorem superCondensedEditBall_replicate_eq_singleton_of_succ (d : ℕ) (σ : α) :
    superCondensedEditBall (replicate (d + 1) σ) d = {[σ]} := by
  ext u
  rw [mem_superCondensedEditBall_replicate_iff (Nat.lt_succ_self d), Finset.mem_singleton]
  constructor
  · rintro ⟨_, _, hcnt, rfl | ⟨v, rfl⟩⟩
    · rfl
    · have h2 : 2 ≤ ([σ] ++ v ++ [σ]).count σ := by simp [count_append]
      omega
  · rintro rfl
    simp

/-- Exact characterization of `superCondensedEditBall (replicate w σ) d` when `d + 2 ≤ w`. -/
theorem mem_superCondensedEditBall_replicate_iff_of_add_two_le {u : List α} {w d : ℕ} {σ : α}
    (hdw : d + 2 ≤ w) :
    u ∈ superCondensedEditBall (replicate w σ) d ↔
      u.length ≤ w ∧ u.count σ = w - d ∧ ∃ v : List α, u = [σ] ++ v ++ [σ] := by
  rw [mem_superCondensedEditBall_replicate_iff (by omega)]
  constructor
  · rintro ⟨_, hlen, hcnt, rfl | ⟨v, rfl⟩⟩
    · simp only [count_singleton, beq_self_eq_true, ↓reduceIte] at hcnt
      omega
    · exact ⟨hlen, hcnt, v, rfl⟩
  · rintro ⟨hlen, hcnt, v, rfl⟩
    exact ⟨count_le_length.trans' hcnt.ge, hlen, hcnt, Or.inr ⟨v, rfl⟩⟩

end UnaryEditNeighborhood

section EditNeighborhoodWitnesses

private lemma fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨_ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

/-- Positive witnesses for `editBall ([0, 0] : List (Fin 2)) 1`. -/
theorem mem_editBall_zero_zero_one_witness :
    ([0] : List (Fin 2)) ∈ editBall [0, 0] 1 ∧
      ([0, 1, 0] : List (Fin 2)) ∈ editBall [0, 0] 1 := by
  change ([0] : List (Fin 2)) ∈ editBall (replicate 2 (0 : Fin 2)) 1 ∧
    ([0, 1, 0] : List (Fin 2)) ∈ editBall (replicate 2 (0 : Fin 2)) 1
  rw [mem_editBall_replicate_iff_bounds, mem_editBall_replicate_iff_bounds]
  decide

/-- Negative witnesses for `editBall ([0, 0] : List (Fin 2)) 1`. -/
theorem notMem_editBall_zero_zero_one_witness :
    ([1, 1] : List (Fin 2)) ∉ editBall [0, 0] 1 ∧
      ([1] : List (Fin 2)) ∉ editBall [0, 0] 1 := by
  change ([1, 1] : List (Fin 2)) ∉ editBall (replicate 2 (0 : Fin 2)) 1 ∧
    ([1] : List (Fin 2)) ∉ editBall (replicate 2 (0 : Fin 2)) 1
  rw [mem_editBall_replicate_iff_bounds, mem_editBall_replicate_iff_bounds]
  decide

/-- Exact enumeration witness: `editBall ([0, 0] : List (Fin 2)) 1` consists of the $8$ words
`[0]`, `[0, 0]`, `[0, 1]`, `[1, 0]`, `[0, 0, 0]`, `[0, 0, 1]`, `[0, 1, 0]`, `[1, 0, 0]`. -/
theorem editBall_zero_zero_one :
    editBall ([0, 0] : List (Fin 2)) 1 =
      {[0], [0, 0], [0, 1], [1, 0], [0, 0, 0], [0, 0, 1], [0, 1, 0], [1, 0, 0]} := by
  ext u
  change u ∈ editBall (replicate 2 (0 : Fin 2)) 1 ↔ _
  rw [mem_editBall_replicate_iff_bounds]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  · decide
  · rcases fin2_eq_zero_or_one a with rfl | rfl <;> decide
  · rcases fin2_eq_zero_or_one a with rfl | rfl <;>
      rcases fin2_eq_zero_or_one b with rfl | rfl <;> decide
  · rcases fin2_eq_zero_or_one a with rfl | rfl <;>
      rcases fin2_eq_zero_or_one b with rfl | rfl <;>
      rcases fin2_eq_zero_or_one c with rfl | rfl <;> decide
  · refine ⟨fun h ↦ False.elim ?_, fun h ↦ False.elim ?_⟩
    · have hlen := h.2.1
      simp only [length_cons] at hlen
      omega
    · rcases h with h | h | h | h | h | h | h | h <;> simp at h

/-- Exact cardinality witness: `editBall ([0, 0] : List (Fin 2)) 1` has $8$ words. -/
theorem card_editBall_zero_zero_one :
    (editBall ([0, 0] : List (Fin 2)) 1).card = 8 := by
  rw [editBall_zero_zero_one]
  decide

/-- Exact enumeration witness: `condensedEditBall ([0, 0] : List (Fin 2)) 1 = {[0], [1, 0]}`. -/
theorem condensedEditBall_zero_zero_one :
    condensedEditBall ([0, 0] : List (Fin 2)) 1 = {[0], [1, 0]} := by
  ext u
  change u ∈ condensedEditBall (replicate 2 (0 : Fin 2)) 1 ↔ _
  rw [mem_condensedEditBall_replicate_iff_snoc (by decide : 1 < 2)]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hlen, hcnt, p, rfl⟩
    rcases p with _ | ⟨a, _ | ⟨b, t⟩⟩
    · left; rfl
    · rcases fin2_eq_zero_or_one a with rfl | rfl
      · simp at hcnt
      · right; rfl
    · simp only [length_append, length_cons] at hlen
      omega
  · rintro (rfl | rfl)
    · exact ⟨by decide, by decide, [], rfl⟩
    · exact ⟨by decide, by decide, [1], rfl⟩

/-- Strict-inclusion witness separating `condensedEditBall` from `editBall`: `[0, 0]` belongs
to `editBall [0, 0] 1` but not to `condensedEditBall [0, 0] 1`. -/
theorem mem_editBall_and_notMem_condensedEditBall_zero_zero_one :
    ([0, 0] : List (Fin 2)) ∈ editBall [0, 0] 1 ∧
      ([0, 0] : List (Fin 2)) ∉ condensedEditBall [0, 0] 1 := by
  rw [editBall_zero_zero_one, condensedEditBall_zero_zero_one]
  decide

/-- Exact enumeration witness: `superCondensedEditBall ([0, 0] : List (Fin 2)) 1 = {[0]}`. -/
theorem superCondensedEditBall_zero_zero_one :
    superCondensedEditBall ([0, 0] : List (Fin 2)) 1 = {[0]} :=
  superCondensedEditBall_replicate_eq_singleton_of_succ 1 (0 : Fin 2)

/-- Strict-inclusion witness separating `superCondensedEditBall` from `condensedEditBall`:
`[1, 0]` belongs to `condensedEditBall [0, 0] 1` but not to
`superCondensedEditBall [0, 0] 1`. -/
theorem mem_condensedEditBall_and_notMem_superCondensedEditBall_zero_zero_one :
    ([1, 0] : List (Fin 2)) ∈ condensedEditBall [0, 0] 1 ∧
      ([1, 0] : List (Fin 2)) ∉ superCondensedEditBall [0, 0] 1 := by
  rw [condensedEditBall_zero_zero_one, superCondensedEditBall_zero_zero_one]
  decide

/-- Boundary witness (`W.length ≤ d`): `condensedEditBall ([0] : List (Fin 2)) 1 = {[]}`. -/
theorem condensedEditBall_zero_one :
    condensedEditBall ([0] : List (Fin 2)) 1 = {[]} :=
  condensedEditBall_eq_singleton_nil_of_le (by decide)

/-- Boundary witness (`W.length ≤ d`): `superCondensedEditBall ([0] : List (Fin 2)) 1 = {[]}`. -/
theorem superCondensedEditBall_zero_one :
    superCondensedEditBall ([0] : List (Fin 2)) 1 = {[]} :=
  superCondensedEditBall_eq_singleton_nil_of_le (by decide)

/-- Non-singleton `superCondensedEditBall` witness over `Fin 2`:
`superCondensedEditBall [0, 0, 0] 1 = {[0, 0], [0, 1, 0]}`. -/
theorem superCondensedEditBall_zero_zero_zero_one :
    superCondensedEditBall ([0, 0, 0] : List (Fin 2)) 1 = {[0, 0], [0, 1, 0]} := by
  ext u
  change u ∈ superCondensedEditBall (replicate 3 (0 : Fin 2)) 1 ↔ _
  rw [mem_superCondensedEditBall_replicate_iff_of_add_two_le (by decide : 1 + 2 ≤ 3)]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hlen, hcnt, v, rfl⟩
    rcases v with _ | ⟨a, _ | ⟨b, t⟩⟩
    · left; rfl
    · rcases fin2_eq_zero_or_one a with rfl | rfl
      · simp at hcnt
      · right; rfl
    · simp only [length_append, length_cons] at hlen
      omega
  · rintro (rfl | rfl)
    · exact ⟨by decide, by decide, [], rfl⟩
    · exact ⟨by decide, by decide, [1], rfl⟩

/-- Length-$3$ separation witness: `[1, 0, 0]` belongs to `condensedEditBall [0, 0, 0] 1`
but not to `superCondensedEditBall [0, 0, 0] 1`. -/
theorem mem_condensedEditBall_and_notMem_superCondensedEditBall_zero_zero_zero_one :
    ([1, 0, 0] : List (Fin 2)) ∈ condensedEditBall [0, 0, 0] 1 ∧
      ([1, 0, 0] : List (Fin 2)) ∉ superCondensedEditBall [0, 0, 0] 1 := by
  rw [superCondensedEditBall_zero_zero_zero_one]
  refine ⟨?_, by decide⟩
  change ([1, 0, 0] : List (Fin 2)) ∈ condensedEditBall (replicate 3 (0 : Fin 2)) 1
  rw [mem_condensedEditBall_replicate_iff_snoc (by decide : 1 < 3)]
  exact ⟨by decide, by decide, [1, 0], rfl⟩

end EditNeighborhoodWitnesses

end List
