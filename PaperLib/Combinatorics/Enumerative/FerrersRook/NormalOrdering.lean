module

public import PaperLib.Combinatorics.Enumerative.FerrersRook.Basic
public import PaperLib.RingTheory.WeylAlgebra.QWeylAlgebra.Basic

/-!
# Celeste--Gonzales--Corcino Normal Ordering and Word Rook Boards

This module connects word normal ordering in generalized $q$-Weyl algebras
(`PaperLib.QWeylAlgebra`) with finite-board $q$-file and Garsia--Remmel $q$-rook numbers
(`PaperLib.RookBoard`), formalizing Identity 3 of Celeste, Gonzales, and Corcino (2017) alongside
its Dyck-word, doubled-word (`PaperLib.RookBoard.doubleUWord`, corresponding to $x \mapsto x^2$),
and classical staircase specializations over arbitrary commutative semirings.

## Main declarations

- **Word column heights and word boards**: `PaperLib.RookBoard.wordColHeights`,
  `PaperLib.RookBoard.wordBoard`, `PaperLib.RookBoard.pairwise_wordColHeights`,
  `PaperLib.RookBoard.isRightFlushedOn_wordBoard`,
  `PaperLib.RookBoard.wordColHeights_getElem_le_of_suffix`,
  `PaperLib.RookBoard.wordColHeights_getElem_le_dyck`, `PaperLib.RookBoard.doubleUWord`,
  `PaperLib.RookBoard.wordColHeights_doubleUWord`, `PaperLib.RookBoard.staircaseWord`,
  `PaperLib.RookBoard.staircaseDyckWord`.
- **Celeste--Gonzales--Corcino normal-ordering theorem**:
  `PaperLib.QWeylAlgebra.qShiftNormalCoeff_eq_qFileNumber`,
  `PaperLib.QWeylAlgebra.shiftNormalCoeff_eq_fileNumber`,
  `PaperLib.QWeylAlgebra.qWeylNormalCoeff_eq_qRookNumber`,
  `PaperLib.QWeylAlgebra.weylNormalCoeff_eq_rookNumber`,
  `PaperLib.QWeylAlgebra.evalWord_qShift_eq_sum_qFileNumber`,
  `PaperLib.QWeylAlgebra.evalWord_qWeyl_eq_mul_sum_qRookNumber`.
- **Dyck-word, doubled-word, and staircase specializations**:
  `PaperLib.QWeylAlgebra.evalWord_qShift_dyck_eq_sum_qFileNumber`,
  `PaperLib.QWeylAlgebra.evalWord_qWeyl_doubleUWord_dyck_eq_mul_sum_qRookNumber`,
  `PaperLib.QWeylAlgebra.shiftNormalCoeff_staircaseWord`,
  `PaperLib.QWeylAlgebra.weylNormalCoeff_staircaseWord`,
  `PaperLib.QWeylAlgebra.weylNormalCoeff_doubleUWord_staircaseWord`.
- **Concrete $\mathbb{Z}[X]$ evaluation examples**:
  `PaperLib.QWeylAlgebra.qFileNumber_wordBoard_DUDU_polyInt`,
  `PaperLib.QWeylAlgebra.qRookNumber_wordBoard_DUDU_polyInt`.

## References

- A. M. Navon, *Combinatorics and fermion algebra*, *Il Nuovo Cimento B* (1973),
  DOI `10.1007/bf02828687`.
- A. M. Garsia and J. B. Remmel, *Q-counting rook configurations and a formula of Frobenius*,
  *Journal of Combinatorial Theory, Series A* (1986), DOI `10.1016/0097-3165(86)90083-x`.
- R. P. Stanley, *Enumerative Combinatorics*, Cambridge University Press, 1997,
  DOI `10.1017/cbo9780511805967`.
- A. Varvak, *Rook numbers and the normal ordering problem*,
  *Journal of Combinatorial Theory, Series A* (2005), DOI `10.1016/j.jcta.2005.07.012`.
- T. Mansour and M. Schork, *Commutation Relations, Normal Ordering, and Stirling Numbers*,
  Chapman and Hall/CRC, Boca Raton, FL, 2015, DOI `10.1201/b18869`.
- R. O. Celeste, K. J. M. Gonzales, and R. B. Corcino, *Two approaches to normal order
  coefficients*, *Journal of Integer Sequences* 20 (2017), Article 17.3.5.
-/

public section

namespace PaperLib.RookBoard

open Finset

/-! ### 1. Word column heights, word boards, and doubled words -/

section WordBoards

/-- The right-to-left column-height list of a word `w : List DyckStep`: for the `i`-th `.D`
from the right, entry `i` equals the number of `.U` steps lying strictly to its right in `w`. -/
def wordColHeights : List DyckStep → List ℕ
  | [] => []
  | .U :: w => wordColHeights w
  | .D :: w => wordColHeights w ++ [w.count .U]

lemma wordColHeights_def (w : List DyckStep) :
    wordColHeights w =
      match w with
      | [] => []
      | .U :: w' => wordColHeights w'
      | .D :: w' => wordColHeights w' ++ [w'.count .U] := by
  cases w with
  | nil => rfl
  | cons st w' => cases st <;> rfl

@[simp, grind =] lemma wordColHeights_nil : wordColHeights [] = [] := by rfl

@[simp, grind =] lemma wordColHeights_cons_U (w : List DyckStep) :
    wordColHeights (.U :: w) = wordColHeights w := by rfl

@[simp, grind =] lemma wordColHeights_cons_D (w : List DyckStep) :
    wordColHeights (.D :: w) = wordColHeights w ++ [w.count .U] := by rfl

/-- The length of `wordColHeights w` equals the number of `.D` steps in `w`. -/
@[simp, grind =] lemma length_wordColHeights (w : List DyckStep) :
    (wordColHeights w).length = w.count .D := by
  induction w with
  | nil => simp
  | cons st w ih =>
    cases st <;> simp [ih]

/-- Every column height of `wordColHeights w` is at most `w.count .U`. -/
theorem mem_wordColHeights_le (w : List DyckStep) {x : ℕ} (hx : x ∈ wordColHeights w) :
    x ≤ w.count .U := by
  induction w with
  | nil => simp at hx
  | cons st w ih =>
    cases st with
    | U =>
      simp only [wordColHeights_cons_U] at hx
      exact (ih hx).trans (by simp)
    | D =>
      simp only [wordColHeights_cons_D, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx' | rfl
      · exact (ih hx').trans (by simp)
      · simp

/-- For every word `w : List DyckStep`, `wordColHeights w` is weakly increasing. -/
theorem pairwise_wordColHeights (w : List DyckStep) : (wordColHeights w).Pairwise (· ≤ ·) := by
  induction w with
  | nil => simp
  | cons st w ih =>
    cases st with
    | U => simpa using ih
    | D =>
      rw [wordColHeights_cons_D, List.pairwise_append]
      exact ⟨ih, by simp, fun x hx _ hmem ↦
        (List.mem_singleton.mp hmem) ▸ mem_wordColHeights_le w hx⟩

/-- Concatenation formula for `wordColHeights`: `wordColHeights (w₁ ++ w₂)` places the columns of
`w₂` first and shifts every column height of `w₁` upward by `w₂.count .U`. -/
theorem wordColHeights_append (w₁ w₂ : List DyckStep) :
    wordColHeights (w₁ ++ w₂) =
      wordColHeights w₂ ++ (wordColHeights w₁).map (· + w₂.count .U) := by
  induction w₁ with
  | nil => simp
  | cons st w₁ ih =>
    cases st with
    | U => simp [ih]
    | D => simp [ih, List.count_append]

/-- Left `.U`-padding preserves `wordColHeights`. -/
@[simp, grind =] theorem wordColHeights_replicate_U_append (a : ℕ) (w : List DyckStep) :
    wordColHeights (List.replicate a .U ++ w) = wordColHeights w := by
  induction a with
  | zero => rfl
  | succ a ih => rw [List.replicate_succ, List.cons_append, wordColHeights_cons_U, ih]

private lemma wordColHeights_replicate_D (b : ℕ) :
    wordColHeights (List.replicate b .D) = List.replicate b 0 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [List.replicate_succ, wordColHeights_cons_D, ih, List.count_replicate]
    simp [List.replicate_succ']

/-- Right `.D`-padding prepends `b` zero-height columns to `wordColHeights w`. -/
@[simp, grind =] theorem wordColHeights_append_replicate_D (w : List DyckStep) (b : ℕ) :
    wordColHeights (w ++ List.replicate b .D) = List.replicate b 0 ++ wordColHeights w := by
  rw [wordColHeights_append, wordColHeights_replicate_D, List.count_replicate]
  simp

/-- Suffix diagonal bound: if every suffix of `w` has at least as many `.D` steps as `.U` steps,
then `(wordColHeights w)[i] ≤ i` for all `i < (wordColHeights w).length`. -/
theorem wordColHeights_getElem_le_of_suffix (w : List DyckStep)
    (hsuf : ∀ k : ℕ, (w.drop k).count .U ≤ (w.drop k).count .D) :
    ∀ (i : ℕ) (hi : i < (wordColHeights w).length), (wordColHeights w)[i] ≤ i := by
  induction w with
  | nil => intro i hi; simp at hi
  | cons st w ih =>
    have hsuf' : ∀ k : ℕ, (w.drop k).count .U ≤ (w.drop k).count .D := fun k ↦ by
      simpa [List.drop_succ_cons] using hsuf (k + 1)
    cases st with
    | U =>
      intro i hi
      simpa using ih hsuf' i (by simpa using hi)
    | D =>
      intro i hi
      simp only [wordColHeights_cons_D, List.length_append, List.length_singleton] at hi ⊢
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · rw [List.getElem_append_left hlt]
        exact ih hsuf' i hlt
      · subst heq
        rw [List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_singleton]
        simpa [length_wordColHeights] using hsuf' 0

/-- For any `DyckWord p`, every suffix of `p.toList` has at most as many `.U` steps as `.D` steps.
-/
theorem dyck_suffix_count_U_le_count_D (p : DyckWord) (k : ℕ) :
    (p.toList.drop k).count .U ≤ (p.toList.drop k).count .D := by
  have htot := p.count_U_eq_count_D
  have hpre := p.count_D_le_count_U k
  rw [← List.take_append_drop k p.toList, List.count_append, List.count_append] at htot
  omega

/-- For any `DyckWord p`, `(wordColHeights p.toList)[i] ≤ i` for every column index `i`. -/
theorem wordColHeights_getElem_le_dyck (p : DyckWord) (i : ℕ)
    (hi : i < (wordColHeights p.toList).length) : (wordColHeights p.toList)[i] ≤ i :=
  wordColHeights_getElem_le_of_suffix p.toList (dyck_suffix_count_U_le_count_D p) i hi

/-- The column-height skyline board `wordBoard w := columnBoard (wordColHeights w)` associated
with a word `w : List DyckStep` (the board $B(w)$ of cells above the lattice path of `w`). -/
def wordBoard (w : List DyckStep) : Finset (ℕ × ℕ) :=
  columnBoard (wordColHeights w)

lemma wordBoard_def (w : List DyckStep) :
    wordBoard w = columnBoard (wordColHeights w) := by rfl

@[simp, grind =] lemma wordBoard_nil : wordBoard [] = ∅ := by simp [wordBoard_def]

@[simp, grind =] lemma wordBoard_cons_U (w : List DyckStep) :
    wordBoard (.U :: w) = wordBoard w := by simp [wordBoard_def]

lemma wordBoard_cons_D (w : List DyckStep) :
    wordBoard (.D :: w) =
      wordBoard w ∪ (Finset.range (w.count .U)).image fun j ↦ (w.count .D, j) := by
  rw [wordBoard_def, wordColHeights_cons_D, columnBoard_concat, length_wordColHeights,
    wordBoard_def]

@[simp] lemma colCount_wordBoard (w : List DyckStep) (i : ℕ) :
    colCount (wordBoard w) i = (wordColHeights w).getD i 0 := by
  rw [wordBoard_def, colCount_columnBoard]

/-- Membership characterization for `PaperLib.RookBoard.wordBoard`. -/
theorem mem_wordBoard {w : List DyckStep} {c : ℕ × ℕ} :
    c ∈ wordBoard w ↔ ∃ hi : c.1 < (wordColHeights w).length, c.2 < (wordColHeights w)[c.1] := by
  rw [wordBoard_def, mem_columnBoard]

/-- For every word `w : List DyckStep`, `wordBoard w` is right-flushed on `w.count .D` columns. -/
theorem isRightFlushedOn_wordBoard (w : List DyckStep) :
    IsRightFlushedOn (w.count .D) (wordBoard w) := by
  rw [← length_wordColHeights w, wordBoard_def]
  exact isRightFlushedOn_columnBoard (pairwise_wordColHeights w)

/-- For any `DyckWord p`, every cell `(i, j) ∈ wordBoard p.toList` lies strictly above the
northeast diagonal (`j < i`). -/
theorem mem_wordBoard_snd_lt_fst_of_dyck (p : DyckWord) {c : ℕ × ℕ}
    (hc : c ∈ wordBoard p.toList) : c.2 < c.1 := by
  obtain ⟨hi, hj⟩ := mem_wordBoard.mp hc
  exact lt_of_lt_of_le hj (wordColHeights_getElem_le_dyck p c.1 hi)

/-- Doubles every `.U` step in a word (`[U] ↦ [U, U]`, `[D] ↦ [D]`), corresponding to the
substitution $x \mapsto x^2$ ($\mathcal{X}(w)$). -/
def doubleUWord : List DyckStep → List DyckStep
  | [] => []
  | .U :: w => .U :: .U :: doubleUWord w
  | .D :: w => .D :: doubleUWord w

lemma doubleUWord_def (w : List DyckStep) :
    doubleUWord w =
      match w with
      | [] => []
      | .U :: w' => .U :: .U :: doubleUWord w'
      | .D :: w' => .D :: doubleUWord w' := by
  cases w with
  | nil => rfl
  | cons st w' => cases st <;> rfl

@[simp, grind =] lemma doubleUWord_nil : doubleUWord [] = [] := by rfl

@[simp, grind =] lemma doubleUWord_cons_U (w : List DyckStep) :
    doubleUWord (.U :: w) = .U :: .U :: doubleUWord w := by rfl

@[simp, grind =] lemma doubleUWord_cons_D (w : List DyckStep) :
    doubleUWord (.D :: w) = .D :: doubleUWord w := by rfl

@[simp, grind =] lemma doubleUWord_append (w₁ w₂ : List DyckStep) :
    doubleUWord (w₁ ++ w₂) = doubleUWord w₁ ++ doubleUWord w₂ := by
  induction w₁ with
  | nil => simp
  | cons st w₁ ih => cases st <;> simp [ih]

/-- Doubling `.U` steps doubles the `.U`-count of `w`. -/
@[simp, grind =] lemma count_U_doubleUWord (w : List DyckStep) :
    (doubleUWord w).count .U = 2 * w.count .U := by
  induction w with
  | nil => simp
  | cons st w ih =>
    cases st with
    | U => simp [ih]; omega
    | D => simp [ih]

/-- Doubling `.U` steps preserves the `.D`-count of `w`. -/
@[simp, grind =] lemma count_D_doubleUWord (w : List DyckStep) :
    (doubleUWord w).count .D = w.count .D := by
  induction w with
  | nil => simp
  | cons st w ih => cases st <;> simp [ih]

/-- Doubling `.U` steps multiplies every column height in `wordColHeights w` by `2`. -/
@[simp, grind =] theorem wordColHeights_doubleUWord (w : List DyckStep) :
    wordColHeights (doubleUWord w) = (wordColHeights w).map (2 * ·) := by
  induction w with
  | nil => simp
  | cons st w ih =>
    cases st with
    | U => simp [ih]
    | D => simp [ih]

/-- The classical staircase word `(U D)^n`. -/
def staircaseWord : ℕ → List DyckStep
  | 0 => []
  | n + 1 => .U :: .D :: staircaseWord n

lemma staircaseWord_def (n : ℕ) :
    staircaseWord n =
      match n with
      | 0 => []
      | n + 1 => .U :: .D :: staircaseWord n := by
  cases n <;> rfl

@[simp, grind =] lemma staircaseWord_zero : staircaseWord 0 = [] := by rfl

@[simp, grind =] lemma staircaseWord_succ (n : ℕ) :
    staircaseWord (n + 1) = .U :: .D :: staircaseWord n := by rfl

@[simp, grind =] lemma count_U_staircaseWord (n : ℕ) : (staircaseWord n).count .U = n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

@[simp, grind =] lemma count_D_staircaseWord (n : ℕ) : (staircaseWord n).count .D = n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

/-- The staircase word `(U D)^n` as a `DyckWord` of semilength `n`. -/
def staircaseDyckWord (n : ℕ) : DyckWord where
  toList := staircaseWord n
  count_U_eq_count_D := by simp
  count_D_le_count_U k := by
    induction n generalizing k with
    | zero => simp
    | succ n ih =>
      rcases k with _ | _ | k
      · simp
      · simp
      · simpa [staircaseWord_succ, List.count_cons] using ih k

@[simp, grind =] lemma toList_staircaseDyckWord (n : ℕ) :
    (staircaseDyckWord n).toList = staircaseWord n := by rfl

@[simp, grind =] lemma semilength_staircaseDyckWord (n : ℕ) :
    (staircaseDyckWord n).semilength = n := by
  rw [DyckWord.semilength, toList_staircaseDyckWord, count_U_staircaseWord]

/-- The column heights of `(U D)^n` are `[0, 1, ..., n - 1]` (`staircaseCols n`). -/
@[simp, grind =] theorem wordColHeights_staircaseWord (n : ℕ) :
    wordColHeights (staircaseWord n) = staircaseCols n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [staircaseWord_succ, wordColHeights_cons_U, wordColHeights_cons_D, ih,
      count_U_staircaseWord, staircaseCols_succ]

/-- The column heights of `doubleUWord (staircaseWord n)` are `doubledStaircaseCols n`. -/
theorem wordColHeights_doubleUWord_staircaseWord (n : ℕ) :
    wordColHeights (doubleUWord (staircaseWord n)) = doubledStaircaseCols n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [staircaseWord_succ, doubleUWord_cons_U, doubleUWord_cons_D, wordColHeights_cons_U,
      wordColHeights_cons_U, wordColHeights_cons_D, ih, count_U_doubleUWord,
      count_U_staircaseWord, doubledStaircaseCols_succ]

end WordBoards

end PaperLib.RookBoard

namespace PaperLib.QWeylAlgebra

open Finset

private lemma filePlacementsOfCard_columnBoard_eq_empty_of_lt {b : List ℕ} {k : ℕ}
    (hk : b.length < k) : RookBoard.filePlacementsOfCard (RookBoard.columnBoard b) k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro φ hφ
  rcases RookBoard.mem_filePlacementsOfCard.mp hφ with ⟨hfile, hcard⟩
  rcases RookBoard.isFilePlacement_iff.mp hfile with ⟨hsubφ, hcolφ⟩
  have hinj : Set.InjOn Prod.fst φ := fun c₁ hc₁ c₂ hc₂ hfst ↦ hcolφ c₁ hc₁ c₂ hc₂ hfst
  have hsub : φ.image Prod.fst ⊆ Finset.range b.length := fun i hi ↦ by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (RookBoard.mem_columnBoard.mp (hsubφ hc)).1
  have hle : #φ ≤ b.length := by
    calc #φ = #(φ.image Prod.fst) := (Finset.card_image_of_injOn hinj).symm
      _ ≤ #(Finset.range b.length) := Finset.card_le_card hsub
      _ = b.length := Finset.card_range b.length
  omega

private lemma qFileNumber_columnBoard_eq_zero_of_lt {R : Type*} [Semiring R] (q : R)
    {b : List ℕ} {k : ℕ} (hk : b.length < k) :
    RookBoard.qFileNumber q (RookBoard.columnBoard b) k = 0 := by
  rw [RookBoard.qFileNumber_def, filePlacementsOfCard_columnBoard_eq_empty_of_lt hk,
    Finset.sum_empty]

private lemma rookPlacementsOfCard_columnBoard_eq_empty_of_length_lt {b : List ℕ} {k : ℕ}
    (hk : b.length < k) : RookBoard.rookPlacementsOfCard (RookBoard.columnBoard b) k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro ψ hψ
  rcases RookBoard.mem_rookPlacementsOfCard.mp hψ with ⟨hrook, hcard⟩
  have hmem := RookBoard.mem_filePlacementsOfCard.mpr ⟨hrook.isFilePlacement, hcard⟩
  rw [filePlacementsOfCard_columnBoard_eq_empty_of_lt hk] at hmem
  exact Finset.notMem_empty ψ hmem

private lemma qRookNumber_columnBoard_eq_zero_of_length_lt {R : Type*} [Semiring R] (q : R)
    {b : List ℕ} {k : ℕ} (hk : b.length < k) :
    RookBoard.qRookNumber q (RookBoard.columnBoard b) k = 0 := by
  rw [RookBoard.qRookNumber_def, rookPlacementsOfCard_columnBoard_eq_empty_of_length_lt hk,
    Finset.sum_empty]

/-! ### 2. Celeste--Gonzales--Corcino Identity 3: normal ordering and rook/file numbers -/

section NormalOrderingBridge

/-- **Celeste--Gonzales--Corcino Identity 3 ($q$-shift algebra)**: for every commutative semiring
`R`, element `q : R`, word `w : List DyckStep`, and `k ≤ w.count .D`, the `k`-th normal-order
coefficient of `w` in `QWeylAlgebra R q 1 1` equals the `(w.count .D - k)`-th $q$-file number of
`PaperLib.RookBoard.wordBoard w`. -/
theorem qShiftNormalCoeff_eq_qFileNumber {R : Type*} [CommSemiring R] (q : R)
    (w : List DyckStep) {k : ℕ} (hk : k ≤ w.count .D) :
    qShiftNormalCoeff R q w k =
      RookBoard.qFileNumber q (RookBoard.wordBoard w) (w.count .D - k) := by
  induction w generalizing k with
  | nil =>
    simp only [List.count_nil, Nat.le_zero] at hk
    subst hk
    simp
  | cons st w ih =>
    cases st with
    | U =>
      have hk' : k ≤ w.count .D := by simpa [List.count_cons] using hk
      simpa [qShiftNormalCoeff_cons_U, RookBoard.wordBoard_cons_U, List.count_cons] using ih hk'
    | D =>
      have hk' : k ≤ w.count .D + 1 := by simpa [List.count_cons] using hk
      have hcnt : (.D :: w).count .D = w.count .D + 1 := by simp
      rw [hcnt]
      rcases Nat.lt_or_eq_of_le hk' with hklt | rfl
      · have hk_le : k ≤ w.count .D := Nat.lt_succ_iff.mp hklt
        rw [qShiftNormalCoeff_cons_D, RookBoard.wordBoard_def, RookBoard.wordColHeights_cons_D]
        cases k with
        | zero =>
          have hzero :
              RookBoard.qFileNumber q (RookBoard.columnBoard (RookBoard.wordColHeights w))
                (w.count .D + 1) = 0 :=
            qFileNumber_columnBoard_eq_zero_of_lt q (by
              rw [RookBoard.length_wordColHeights]; exact Nat.lt_succ_self _)
          rw [Nat.sub_zero, RookBoard.qFileNumber_columnBoard_concat_succ, hzero, mul_zero,
            zero_add, ← RookBoard.wordBoard_def]
          have hih0 := ih (Nat.zero_le _)
          rw [Nat.sub_zero] at hih0
          simp [hih0]
        | succ k' =>
          have hsub1 : w.count .D + 1 - (k' + 1) = (w.count .D - (k' + 1)) + 1 := by omega
          have hsub2 : w.count .D - k' = (w.count .D - (k' + 1)) + 1 := by omega
          rw [hsub1, RookBoard.qFileNumber_columnBoard_concat_succ, ← RookBoard.wordBoard_def,
            ← ih hk_le, ← hsub2, ← ih (Nat.le_of_succ_le hk_le)]
          simp
      · have hih_self := ih le_rfl
        rw [Nat.sub_self] at hih_self
        rw [Nat.sub_self, qShiftNormalCoeff_cons_D,
          qShiftNormalCoeff_of_lt q w (Nat.lt_succ_self _), mul_zero, add_zero,
          RookBoard.wordBoard_def, RookBoard.wordColHeights_cons_D,
          RookBoard.qFileNumber_columnBoard_concat_zero, ← RookBoard.wordBoard_def, ← hih_self]
        simp

/-- **Classical ($q = 1$) file-number normal-ordering identity**: over `ℕ`, the normal-order
coefficient of `w` under $D X = X D + X$ equals `PaperLib.RookBoard.fileNumber
(PaperLib.RookBoard.wordBoard w) (w.count .D - k)`. -/
theorem shiftNormalCoeff_eq_fileNumber (w : List DyckStep) {k : ℕ} (hk : k ≤ w.count .D) :
    qShiftNormalCoeff ℕ 1 w k =
      RookBoard.fileNumber (RookBoard.wordBoard w) (w.count .D - k) := by
  simpa using (qShiftNormalCoeff_eq_qFileNumber (1 : ℕ) w hk).trans (RookBoard.qFileNumber_one _ _)

/-- **Celeste--Gonzales--Corcino Identity 3 ($q$-Weyl algebra)**: for every commutative semiring
`R`, element `q : R`, word `w : List DyckStep`, and `k ≤ w.count .D`, the `k`-th normal-order
coefficient of `w` in `QWeylAlgebra R q 1 0` equals the `(w.count .D - k)`-th Garsia--Remmel
$q$-rook number of `PaperLib.RookBoard.wordBoard w`. -/
theorem qWeylNormalCoeff_eq_qRookNumber {R : Type*} [CommSemiring R] (q : R)
    (w : List DyckStep) {k : ℕ} (hk : k ≤ w.count .D) :
    qWeylNormalCoeff R q w k =
      RookBoard.qRookNumber q (RookBoard.wordBoard w) (w.count .D - k) := by
  induction w generalizing k with
  | nil =>
    simp only [List.count_nil, Nat.le_zero] at hk
    subst hk
    simp
  | cons st w ih =>
    cases st with
    | U =>
      have hk' : k ≤ w.count .D := by simpa [List.count_cons] using hk
      simpa [qWeylNormalCoeff_cons_U, RookBoard.wordBoard_cons_U, List.count_cons] using ih hk'
    | D =>
      have hk' : k ≤ w.count .D + 1 := by simpa [List.count_cons] using hk
      have hcnt : (.D :: w).count .D = w.count .D + 1 := by simp
      have hferr : ∀ x ∈ RookBoard.wordColHeights w, x ≤ w.count .U :=
        fun _ hx ↦ RookBoard.mem_wordColHeights_le w hx
      have hferr_ext : ∀ x ∈ RookBoard.wordColHeights w ++ [w.count .U], x ≤ w.count .U :=
        fun x hx ↦ by
          rcases List.mem_append.mp hx with h1 | h2
          · exact hferr x h1
          · exact (List.mem_singleton.mp h2).le
      rw [hcnt]
      rcases Nat.lt_or_eq_of_le hk' with hklt | rfl
      · have hk_le : k ≤ w.count .D := Nat.lt_succ_iff.mp hklt
        rw [qWeylNormalCoeff_cons_D, RookBoard.wordBoard_def, RookBoard.wordColHeights_cons_D]
        by_cases hbound : w.count .U + k < w.count .D + 1
        · have hlt_m : w.count .U < w.count .D + 1 - k := by omega
          simp only [hbound, ↓reduceIte,
            RookBoard.qRookNumber_columnBoard_eq_zero_of_lt q hferr_ext hlt_m]
        · have hge_m : w.count .D + 1 ≤ w.count .U + k := Nat.le_of_not_lt hbound
          simp only [hbound, ↓reduceIte]
          cases k with
          | zero =>
            have hzero :
                RookBoard.qRookNumber q (RookBoard.columnBoard (RookBoard.wordColHeights w))
                  (w.count .D + 1) = 0 :=
              qRookNumber_columnBoard_eq_zero_of_length_lt q (by
                rw [RookBoard.length_wordColHeights]; exact Nat.lt_succ_self _)
            have hih0 := ih (Nat.zero_le _)
            rw [Nat.sub_zero] at hih0
            rw [Nat.sub_zero, RookBoard.qRookNumber_columnBoard_concat_succ q hferr, hzero,
              mul_zero, zero_add, ← RookBoard.wordBoard_def, ← hih0]
            simp
          | succ k' =>
            have hsub1 : w.count .D + 1 - (k' + 1) = (w.count .D - (k' + 1)) + 1 := by omega
            have hsub2 : w.count .D - k' = (w.count .D - (k' + 1)) + 1 := by omega
            have hq1 : w.count .U + (k' + 1) - (w.count .D + 1) =
                w.count .U - ((w.count .D - (k' + 1)) + 1) := by omega
            have hq2 : w.count .U + (k' + 1) - w.count .D =
                w.count .U - (w.count .D - (k' + 1)) := by omega
            have hih1 := ih (Nat.le_of_succ_le hk_le)
            rw [hsub2] at hih1
            rw [hsub1, RookBoard.qRookNumber_columnBoard_concat_succ q hferr,
              ← RookBoard.wordBoard_def, ← ih hk_le, ← hih1, hq1, hq2]
            simp
      · have hnb : ¬ (w.count .U + (w.count .D + 1) < w.count .D + 1) := by omega
        have hih_self := ih le_rfl
        rw [Nat.sub_self] at hih_self
        rw [Nat.sub_self, qWeylNormalCoeff_cons_D]
        simp only [hnb, ↓reduceIte]
        rw [qWeylNormalCoeff_of_lt q w (Nat.lt_succ_self _), mul_zero, add_zero,
          RookBoard.wordBoard_def, RookBoard.wordColHeights_cons_D,
          RookBoard.qRookNumber_columnBoard_concat_zero, ← RookBoard.wordBoard_def, ← hih_self]
        simp

/-- **Classical ($q = 1$) rook-number normal-ordering identity**: over `ℕ`, the normal-order
coefficient of `w` under $D X = X D + 1$ equals `PaperLib.RookBoard.rookNumber
(PaperLib.RookBoard.wordBoard w) (w.count .D - k)`. -/
theorem weylNormalCoeff_eq_rookNumber (w : List DyckStep) {k : ℕ} (hk : k ≤ w.count .D) :
    qWeylNormalCoeff ℕ 1 w k =
      RookBoard.rookNumber (RookBoard.wordBoard w) (w.count .D - k) := by
  simpa using (qWeylNormalCoeff_eq_qRookNumber (1 : ℕ) w hk).trans (RookBoard.qRookNumber_one _ _)

/-- Full $q$-shift normal-ordering expansion expressed in terms of
`PaperLib.RookBoard.qFileNumber`. -/
theorem evalWord_qShift_eq_sum_qFileNumber {R : Type*} [CommSemiring R] (q : R)
    (w : List DyckStep) :
    evalWord R q 1 1 w =
      X R q 1 1 ^ w.count .U *
        ∑ k ∈ Finset.range (w.count .D + 1),
          RookBoard.qFileNumber q (RookBoard.wordBoard w) (w.count .D - k) • D R q 1 1 ^ k := by
  rw [evalWord_qShift_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [qShiftNormalCoeff_eq_qFileNumber q w (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- Full $q$-Weyl normal-ordering expansion (when `w.count .D ≤ w.count .U`) expressed in terms of
`PaperLib.RookBoard.qRookNumber`. -/
theorem evalWord_qWeyl_eq_mul_sum_qRookNumber {R : Type*} [CommSemiring R] (q : R)
    {w : List DyckStep} (hw : w.count .D ≤ w.count .U) :
    evalWord R q 1 0 w =
      X R q 1 0 ^ (w.count .U - w.count .D) *
        ∑ k ∈ Finset.range (w.count .D + 1),
          RookBoard.qRookNumber q (RookBoard.wordBoard w) (w.count .D - k) •
            (X R q 1 0 ^ k * D R q 1 0 ^ k) := by
  rw [evalWord_qWeyl_eq_mul_sum hw]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [qWeylNormalCoeff_eq_qRookNumber q w (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

end NormalOrderingBridge

/-! ### 3. Dyck-word, doubled-word, and staircase specializations -/

section Specializations

/-- $q$-Shift normal-ordering expansion for any `DyckWord p` of semilength `p.semilength`. -/
theorem evalWord_qShift_dyck_eq_sum_qFileNumber {R : Type*} [CommSemiring R] (q : R)
    (p : DyckWord) :
    evalWord R q 1 1 p.toList =
      X R q 1 1 ^ p.semilength *
        ∑ k ∈ Finset.range (p.semilength + 1),
          RookBoard.qFileNumber q (RookBoard.wordBoard p.toList) (p.semilength - k) •
            D R q 1 1 ^ k := by
  simpa [DyckWord.semilength, ← DyckWord.semilength_eq_count_D] using
    evalWord_qShift_eq_sum_qFileNumber q p.toList

/-- $q$-Weyl normal-ordering expansion for the doubled word
`PaperLib.RookBoard.doubleUWord p.toList` ($x \mapsto x^2$) of any `DyckWord p` of semilength
`p.semilength`. -/
theorem evalWord_qWeyl_doubleUWord_dyck_eq_mul_sum_qRookNumber {R : Type*} [CommSemiring R]
    (q : R) (p : DyckWord) :
    evalWord R q 1 0 (RookBoard.doubleUWord p.toList) =
      X R q 1 0 ^ p.semilength *
        ∑ k ∈ Finset.range (p.semilength + 1),
          RookBoard.qRookNumber q (RookBoard.wordBoard (RookBoard.doubleUWord p.toList))
              (p.semilength - k) •
            (X R q 1 0 ^ k * D R q 1 0 ^ k) := by
  have hle : (RookBoard.doubleUWord p.toList).count .D ≤
      (RookBoard.doubleUWord p.toList).count .U := by
    rw [RookBoard.count_D_doubleUWord, RookBoard.count_U_doubleUWord,
      ← p.count_U_eq_count_D]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hcntD : (RookBoard.doubleUWord p.toList).count .D = p.semilength := by
    rw [RookBoard.count_D_doubleUWord, ← p.count_U_eq_count_D]; rfl
  have hdiff : (RookBoard.doubleUWord p.toList).count .U -
      (RookBoard.doubleUWord p.toList).count .D = p.semilength := by
    rw [RookBoard.count_D_doubleUWord, RookBoard.count_U_doubleUWord,
      ← p.count_U_eq_count_D, two_mul, Nat.add_sub_cancel]; rfl
  rw [evalWord_qWeyl_eq_mul_sum_qRookNumber q hle, hdiff, hcntD]

/-- Classical specialization: normal ordering $(V U)^n$ in `QWeylAlgebra ℕ 1 1 1` yields the
unsigned Stirling numbers of the first kind `n.stirlingFirst k`. -/
theorem shiftNormalCoeff_staircaseWord {n k : ℕ} (hk : k ≤ n) :
    qShiftNormalCoeff ℕ 1 (RookBoard.staircaseWord n) k = n.stirlingFirst k := by
  have hk' : k ≤ (RookBoard.staircaseWord n).count .D := by simpa using hk
  rw [shiftNormalCoeff_eq_fileNumber _ hk', RookBoard.count_D_staircaseWord,
    RookBoard.wordBoard_def, RookBoard.wordColHeights_staircaseWord]
  exact RookBoard.fileNumber_columnBoard_staircaseCols hk

/-- Classical specialization: normal ordering $(x D)^n$ in `QWeylAlgebra ℕ 1 1 0` yields the
Stirling numbers of the second kind `n.stirlingSecond k`. -/
theorem weylNormalCoeff_staircaseWord {n k : ℕ} (hk : k ≤ n) :
    qWeylNormalCoeff ℕ 1 (RookBoard.staircaseWord n) k = n.stirlingSecond k := by
  have hk' : k ≤ (RookBoard.staircaseWord n).count .D := by simpa using hk
  rw [weylNormalCoeff_eq_rookNumber _ hk', RookBoard.count_D_staircaseWord,
    RookBoard.wordBoard_def, RookBoard.wordColHeights_staircaseWord]
  exact RookBoard.rookNumber_columnBoard_staircaseCols hk

/-- Classical specialization: normal ordering $(x^2 D)^n$ in `QWeylAlgebra ℕ 1 1 0` yields the
unsigned Lah numbers `Nat.lahNumber n k`. -/
theorem weylNormalCoeff_doubleUWord_staircaseWord {n k : ℕ} (hk : k ≤ n) :
    qWeylNormalCoeff ℕ 1 (RookBoard.doubleUWord (RookBoard.staircaseWord n)) k =
      Nat.lahNumber n k := by
  have hk' : k ≤ (RookBoard.doubleUWord (RookBoard.staircaseWord n)).count .D := by simpa using hk
  rw [weylNormalCoeff_eq_rookNumber _ hk', RookBoard.count_D_doubleUWord,
    RookBoard.count_D_staircaseWord, RookBoard.wordBoard_def,
    RookBoard.wordColHeights_doubleUWord_staircaseWord]
  exact RookBoard.rookNumber_columnBoard_doubledStaircaseCols hk

end Specializations

/-! ### 4. Concrete $\mathbb{Z}[X]$ evaluation examples -/

section Examples

/-- Concrete $\mathbb{Z}[X]$ evaluation matching `PaperLib.RookBoard.qFileNumber` on
`wordBoard [.D, .U, .D, .U]` against `PaperLib.QWeylAlgebra.qShiftNormalCoeff_DUDU_polyInt`. -/
theorem qFileNumber_wordBoard_DUDU_polyInt :
    RookBoard.qFileNumber (Polynomial.X : Polynomial ℤ)
        (RookBoard.wordBoard [.D, .U, .D, .U]) 2 = 1 + Polynomial.X ∧
      RookBoard.qFileNumber (Polynomial.X : Polynomial ℤ)
        (RookBoard.wordBoard [.D, .U, .D, .U]) 1 =
          Polynomial.X + 2 * Polynomial.X ^ 2 ∧
      RookBoard.qFileNumber (Polynomial.X : Polynomial ℤ)
        (RookBoard.wordBoard [.D, .U, .D, .U]) 0 = Polynomial.X ^ 3 := by
  have h0 := (qShiftNormalCoeff_eq_qFileNumber (Polynomial.X : Polynomial ℤ)
    [.D, .U, .D, .U] (k := 0) (by decide)).symm
  have h1 := (qShiftNormalCoeff_eq_qFileNumber (Polynomial.X : Polynomial ℤ)
    [.D, .U, .D, .U] (k := 1) (by decide)).symm
  have h2 := (qShiftNormalCoeff_eq_qFileNumber (Polynomial.X : Polynomial ℤ)
    [.D, .U, .D, .U] (k := 2) (by decide)).symm
  have hcnt : ([.D, .U, .D, .U] : List DyckStep).count .D = 2 := by decide
  rw [hcnt] at h0 h1 h2
  obtain ⟨hc0, hc1, hc2⟩ := qShiftNormalCoeff_DUDU_polyInt
  exact ⟨h0.trans hc0, h1.trans hc1, h2.trans hc2⟩

/-- Concrete $\mathbb{Z}[X]$ evaluation matching `PaperLib.RookBoard.qRookNumber` on
`wordBoard [.D, .U, .D, .U]` against `PaperLib.QWeylAlgebra.qWeylNormalCoeff_DUDU_polyInt`. -/
theorem qRookNumber_wordBoard_DUDU_polyInt :
    RookBoard.qRookNumber (Polynomial.X : Polynomial ℤ)
        (RookBoard.wordBoard [.D, .U, .D, .U]) 2 = 1 ∧
      RookBoard.qRookNumber (Polynomial.X : Polynomial ℤ)
        (RookBoard.wordBoard [.D, .U, .D, .U]) 1 =
          2 * Polynomial.X + Polynomial.X ^ 2 ∧
      RookBoard.qRookNumber (Polynomial.X : Polynomial ℤ)
        (RookBoard.wordBoard [.D, .U, .D, .U]) 0 = Polynomial.X ^ 3 := by
  have h0 := (qWeylNormalCoeff_eq_qRookNumber (Polynomial.X : Polynomial ℤ)
    [.D, .U, .D, .U] (k := 0) (by decide)).symm
  have h1 := (qWeylNormalCoeff_eq_qRookNumber (Polynomial.X : Polynomial ℤ)
    [.D, .U, .D, .U] (k := 1) (by decide)).symm
  have h2 := (qWeylNormalCoeff_eq_qRookNumber (Polynomial.X : Polynomial ℤ)
    [.D, .U, .D, .U] (k := 2) (by decide)).symm
  have hcnt : ([.D, .U, .D, .U] : List DyckStep).count .D = 2 := by decide
  rw [hcnt] at h0 h1 h2
  obtain ⟨hc0, hc1, hc2⟩ := qWeylNormalCoeff_DUDU_polyInt
  exact ⟨h0.trans hc0, h1.trans hc1, h2.trans hc2⟩

end Examples

end PaperLib.QWeylAlgebra
