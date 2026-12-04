module

public import PaperLib.LowDimTopology.Plumbing.HirzebruchJung

/-!
# Christophersen–Stevens Zero Minus Continued Fractions

This module develops (under standard Lean axioms) the foundational combinatorial theory of
**Christophersen–Stevens zero minus continued fractions** $K_m$, building on the Hirzebruch–Jung
minus continuant and transfer-matrix machinery in
`PaperLib.LowDimTopology.Plumbing.HirzebruchJung`:

1. **Partial minus continued fraction evaluation, continuant matrix transposition, and the
   `q`-sequence**: partial rational evaluation `evalMinusCF : List ℤ → Option ℚ` guarding against
   intermediate zero denominators, the sign-conjugation matrix `hjSignMatrix` satisfying
   `(hjMatrix k.reverse).transpose = hjSignMatrix * hjMatrix k * hjSignMatrix`, column-vector
   evaluation of `hjMatrix k` and `hjMatrix k.reverse` on `![1, 0]`, the sharp equivalence
   `evalMinusCF_isSome_iff` characterizing definedness by nonvanishing of proper suffix minus
   continuants, agreement with `hjFraction`, and the associated integer `q`-sequence `zeroCFQSeq k`
   satisfying `zeroCFQSeq k (i + 1) = minusContinuant (k.take i)` and adjacent coprimality
   `IsCoprime (zeroCFQSeq k i) (zeroCFQSeq k (i + 1))`.
2. **Zero continued fractions (`K_m`), reversal symmetry, and elementary blowdowns/blowups**: the
   predicate `IsZeroContinuedFraction`, equivalence `isZeroContinuedFraction_iff_qSeq` with the
   vanishing of `zeroCFQSeq k (k.length + 1)`, penultimate normalization
   `zeroCFQSeq k k.length = 1`, tail continuant identification
   `minusContinuant (k.drop j) = zeroCFQSeq k j`, reversal invariance, positivity of all entries
   and existence of a `1`-entry for length `≥ 2`, classification in lengths `1` and `2`, and the
   inverse elementary surgeries `blowdownAt` and `blowupAt` preserving `IsZeroContinuedFraction`.

## Main definitions

- `PaperLib.CyclicQuotient.evalMinusCF`: partial rational evaluation of a minus continued fraction.
- `PaperLib.CyclicQuotient.hjSignMatrix`: `2 × 2` involutive diagonal sign conjugation matrix
  `diag(1, -1)`.
- `PaperLib.CyclicQuotient.zeroCFQSeq`: 0-indexed Christophersen–Stevens `q`-sequence of an
  integer list.
- `PaperLib.CyclicQuotient.IsZeroContinuedFraction`: predicate defining Christophersen–Stevens
  zero continued fractions $K_m$.
- `PaperLib.CyclicQuotient.blowdownAt`, `PaperLib.CyclicQuotient.blowupAt`: inverse elementary
  blowdown and blowup operations on integer continued-fraction lists.

## Main results

- `PaperLib.CyclicQuotient.evalMinusCF_eq_some_imp`,
  `PaperLib.CyclicQuotient.evalMinusCF_drop_of_isSome`,
  `PaperLib.CyclicQuotient.evalMinusCF_eq_some_of_minusContinuant_ne_zero`,
  `PaperLib.CyclicQuotient.evalMinusCF_isSome_iff`,
  `PaperLib.CyclicQuotient.evalMinusCF_eq_some_hjFraction`:
  partial minus continued fraction evaluation, suffix evaluation, and sharp definedness criterion.
- `PaperLib.CyclicQuotient.hjSignMatrix_mul_self`,
  `PaperLib.CyclicQuotient.hjSignMatrix_transpose`,
  `PaperLib.CyclicQuotient.hjMatrix_reverse_transpose`,
  `PaperLib.CyclicQuotient.hjMatrix_mulVec_e0`,
  `PaperLib.CyclicQuotient.hjMatrix_reverse_mulVec_e0`,
  `PaperLib.CyclicQuotient.zeroCFQSeq_last_eq_minusContinuant`,
  `PaperLib.CyclicQuotient.zeroCFQSeq_eq_minusContinuant`,
  `PaperLib.CyclicQuotient.isCoprime_zeroCFQSeq_succ`:
  transfer-matrix transposition, column evaluations, `q`-sequence continuant identity, and adjacent
  coprimality.
- `PaperLib.CyclicQuotient.isZeroContinuedFraction_iff_qSeq`,
  `PaperLib.CyclicQuotient.zeroCFQSeq_penultimate_eq_one`,
  `PaperLib.CyclicQuotient.zeroCFQSeq_last_eq_zero`,
  `PaperLib.CyclicQuotient.minusContinuant_drop_eq_zeroCFQSeq`,
  `PaperLib.CyclicQuotient.zeroCFQSeq_reverse_of_isZeroContinuedFraction`,
  `PaperLib.CyclicQuotient.isZeroContinuedFraction_reverse`,
  `PaperLib.CyclicQuotient.one_le_of_mem_isZeroContinuedFraction`,
  `PaperLib.CyclicQuotient.exists_eq_one_of_isZeroContinuedFraction`,
  `PaperLib.CyclicQuotient.isZeroContinuedFraction_length_one_iff`,
  `PaperLib.CyclicQuotient.isZeroContinuedFraction_length_two_iff`:
  characterization, symmetries, entry bounds, `1`-entry existence, and small-length classification.
- `PaperLib.CyclicQuotient.blowdownAt_length`, `PaperLib.CyclicQuotient.blowdownAt_sum`,
  `PaperLib.CyclicQuotient.zeroCFQSeq_blowdownAt`,
  `PaperLib.CyclicQuotient.isZeroContinuedFraction_blowdownAt`,
  `PaperLib.CyclicQuotient.blowupAt_nil`, `PaperLib.CyclicQuotient.blowupAt_zero`,
  `PaperLib.CyclicQuotient.blowupAt_length`, `PaperLib.CyclicQuotient.blowupAt_getElem_self`,
  `PaperLib.CyclicQuotient.blowdownAt_blowupAt`, `PaperLib.CyclicQuotient.zeroCFQSeq_blowupAt`,
  `PaperLib.CyclicQuotient.isZeroContinuedFraction_blowupAt`:
  elementary blowdowns and blowups on zero continued fractions and their `q`-sequences.

## References

- D. A. Cox, J. B. Little, and H. K. Schenck, *Toric Varieties*, Amer. Math. Soc., Providence,
  RI, 2011, doi:10.1090/gsm/124.
- T. Oda, *Convex Bodies and Algebraic Geometry*, Springer-Verlag, Berlin, 1987,
  doi:10.1007/978-3-642-72547-0.
- O. Riemenschneider, *Deformationen von Quotientensingularitäten (nach zyklischen Gruppen)*,
  Math. Ann. (1974), doi:10.1007/bf01351850.
- J. A. Christophersen, *On the components and discriminant of the versal base space of cyclic
  quotient singularities*, in *Singularity Theory and its Applications, Part I*,
  Springer-Verlag, Berlin, 1991, doi:10.1007/bfb0086376.
- J. Stevens, *On the versal deformation of cyclic quotient singularities*, in *Singularity Theory
  and its Applications, Part I*, Springer-Verlag, Berlin, 1991, doi:10.1007/bfb0086390.

## Tags

continued fractions, zero continued fractions, Hirzebruch–Jung, cyclic quotient singularities
-/

public section

namespace PaperLib.CyclicQuotient

open TauCeti

private lemma getD_zero_eq_getElem {k : List ℤ} {i : ℕ} (hi : i < k.length) :
    k.getD i 0 = k[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-! ### Part 1: Partial Evaluation, Matrix Transposition, and the `q`-Sequence -/

/-- Partial evaluation of a minus continued fraction `[c₁, ..., cₘ]⁻` in `ℚ`, returning `none`
on the empty list or whenever an intermediate denominator vanishes. -/
def evalMinusCF : List ℤ → Option ℚ
  | [] => none
  | [c] => some (c : ℚ)
  | c :: d :: rest =>
    match evalMinusCF (d :: rest) with
    | none => none
    | some v => if v = 0 then none else some ((c : ℚ) - v⁻¹)

/-- The empty list has no minus continued fraction value. -/
@[simp, grind =]
theorem evalMinusCF_nil : evalMinusCF [] = none := by rfl

/-- A singleton list `[c]` evaluates under `evalMinusCF` to `some (c : ℚ)`. -/
@[simp, grind =]
theorem evalMinusCF_singleton (c : ℤ) : evalMinusCF [c] = some (c : ℚ) := by rfl

/-- Recursive evaluation equation for `evalMinusCF` on lists of length at least `2`. -/
@[simp, grind =]
theorem evalMinusCF_cons_cons (c d : ℤ) (rest : List ℤ) :
    evalMinusCF (c :: d :: rest) =
      match evalMinusCF (d :: rest) with
      | none => none
      | some v => if v = 0 then none else some ((c : ℚ) - v⁻¹) := by rfl

/-- Whenever `evalMinusCF l = some v`, the tail minus continuant `minusContinuant l.tail` is
nonzero and `v` equals the Hirzebruch–Jung fraction `hjFraction l`. -/
theorem evalMinusCF_eq_some_imp :
    ∀ {l : List ℤ} {v : ℚ}, evalMinusCF l = some v →
      minusContinuant l.tail ≠ 0 ∧ v = hjFraction l
  | [], _, h => by simp at h
  | [c], v, h => by
    simp only [evalMinusCF_singleton, Option.some.injEq] at h
    subst h
    exact ⟨by simp, by simp⟩
  | c :: d :: rest, v, h => by
    simp only [evalMinusCF_cons_cons] at h
    cases htail : evalMinusCF (d :: rest) with
    | none => simp [htail] at h
    | some w =>
      simp only [htail] at h
      by_cases hw : w = 0
      · simp [hw] at h
      · simp only [hw, ↓reduceIte, Option.some.injEq] at h
        obtain ⟨_, hw_eq⟩ := evalMinusCF_eq_some_imp htail
        have hnum_ne : minusContinuant (d :: rest) ≠ 0 := by
          intro h0
          apply hw
          rw [hw_eq, hjFraction_def, List.tail_cons, h0, Int.cast_zero, zero_div]
        refine ⟨by simpa using hnum_ne, ?_⟩
        rw [← h, hw_eq, hjFraction_def, hjFraction_def, List.tail_cons, List.tail_cons,
          minusContinuant_cons_cons]
        have hnum_q : (minusContinuant (d :: rest) : ℚ) ≠ 0 := by exact_mod_cast hnum_ne
        push_cast
        rw [sub_div, mul_div_cancel_right₀ _ hnum_q, inv_div]

/-- Whenever `evalMinusCF l = some v`, every suffix `l.drop j` (`j < l.length`) has nonzero
tail minus continuant `minusContinuant (l.drop (j + 1))` and evaluates under `evalMinusCF` to
`some (hjFraction (l.drop j))`. -/
theorem evalMinusCF_drop_of_isSome :
    ∀ {l : List ℤ} {v : ℚ}, evalMinusCF l = some v → ∀ {j : ℕ}, j < l.length →
      minusContinuant (l.drop (j + 1)) ≠ 0 ∧
        evalMinusCF (l.drop j) = some (hjFraction (l.drop j))
  | [], _, h, _, _ => by simp at h
  | [c], _, _, j, hj => by
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    exact ⟨by simp, by simp⟩
  | c :: d :: rest, v, h, 0, _ => by
    obtain ⟨hden, hv⟩ := evalMinusCF_eq_some_imp h
    exact ⟨by simpa using hden, by simpa [hv] using h⟩
  | c :: d :: rest, v, h, j + 1, hj => by
    simp only [evalMinusCF_cons_cons] at h
    cases htail : evalMinusCF (d :: rest) with
    | none => simp [htail] at h
    | some w =>
      have hj' : j < (d :: rest).length := by simp at hj ⊢; omega
      simpa [List.drop_succ_cons] using evalMinusCF_drop_of_isSome htail hj'

/-- **Sharp converse for partial minus continued fraction evaluation**: if `l` is nonempty and
every proper suffix `l.drop j` (`1 ≤ j < l.length`) has nonzero minus continuant, then
`evalMinusCF l` is defined and equals `some (hjFraction l)`. -/
theorem evalMinusCF_eq_some_of_minusContinuant_ne_zero :
    ∀ {l : List ℤ}, l ≠ [] →
      (∀ j, 1 ≤ j → j < l.length → minusContinuant (l.drop j) ≠ 0) →
      evalMinusCF l = some (hjFraction l)
  | [], hne, _ => absurd rfl hne
  | [c], _, _ => by simp
  | c :: d :: rest, _, h => by
    have htail_ne : ∀ j, 1 ≤ j → j < (d :: rest).length →
        minusContinuant ((d :: rest).drop j) ≠ 0 := fun j hj1 hj2 ↦ by
      simpa [List.drop_succ_cons] using h (j + 1) (by omega) (by simp at hj2 ⊢; omega)
    have hih := evalMinusCF_eq_some_of_minusContinuant_ne_zero (List.cons_ne_nil d rest) htail_ne
    have hnum_ne : minusContinuant (d :: rest) ≠ 0 := by simpa using h 1 le_rfl (by simp)
    have hden_ne : minusContinuant rest ≠ 0 := by
      cases rest with
      | nil => simp
      | cons e tail => simpa using h 2 (by omega) (by simp)
    have hfrac_ne : hjFraction (d :: rest) ≠ 0 := by
      rw [hjFraction_def, List.tail_cons]
      exact div_ne_zero (by exact_mod_cast hnum_ne) (by exact_mod_cast hden_ne)
    rw [evalMinusCF_cons_cons, hih]
    dsimp only
    rw [ite_eq_right hfrac_ne]
    congr 1
    rw [hjFraction_def, hjFraction_def, List.tail_cons, List.tail_cons, minusContinuant_cons_cons]
    have hnum_q : (minusContinuant (d :: rest) : ℚ) ≠ 0 := by exact_mod_cast hnum_ne
    push_cast
    rw [sub_div, mul_div_cancel_right₀ _ hnum_q, inv_div]

/-- **Sharp definedness criterion for `evalMinusCF`**: on a nonempty list `l`, `evalMinusCF l` is
defined if and only if every proper suffix `l.drop j` (`1 ≤ j < l.length`) has nonzero minus
continuant. -/
theorem evalMinusCF_isSome_iff {l : List ℤ} (hne : l ≠ []) :
    (evalMinusCF l).isSome ↔ ∀ j, 1 ≤ j → j < l.length → minusContinuant (l.drop j) ≠ 0 := by
  constructor
  · intro hs j hj1 hj2
    rcases Option.isSome_iff_exists.mp hs with ⟨v, hv⟩
    have hdrop := (evalMinusCF_drop_of_isSome hv (j := j - 1) (by omega)).1
    rwa [show j - 1 + 1 = j by omega] at hdrop
  · intro h
    rw [evalMinusCF_eq_some_of_minusContinuant_ne_zero hne h]
    rfl

/-- On every nonempty list of integers `≥ 2`, `evalMinusCF` succeeds and equals
`some (hjFraction l)`. -/
theorem evalMinusCF_eq_some_hjFraction {l : List ℤ} (hne : l ≠ []) (h : ∀ x ∈ l, 2 ≤ x) :
    evalMinusCF l = some (hjFraction l) :=
  evalMinusCF_eq_some_of_minusContinuant_ne_zero hne fun _ _ _ ↦
    (minusContinuant_pos fun x hx ↦ h x (List.mem_of_mem_drop hx)).ne'

/-- The `2 × 2` involutive diagonal sign matrix `diag(1, -1)` conjugating Hirzebruch–Jung transfer
matrices to their transposes. -/
def hjSignMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => -1

/-- Defining formula for `hjSignMatrix`. -/
theorem hjSignMatrix_def :
    hjSignMatrix = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1
      | 0, 1 => 0
      | 1, 0 => 0
      | 1, 1 => -1 := by rfl

/-- The `(0, 0)` entry of `hjSignMatrix` is `1`. -/
@[simp, grind =] theorem hjSignMatrix_zero_zero : hjSignMatrix 0 0 = 1 := by rfl

/-- The `(0, 1)` entry of `hjSignMatrix` is `0`. -/
@[simp, grind =] theorem hjSignMatrix_zero_one : hjSignMatrix 0 1 = 0 := by rfl

/-- The `(1, 0)` entry of `hjSignMatrix` is `0`. -/
@[simp, grind =] theorem hjSignMatrix_one_zero : hjSignMatrix 1 0 = 0 := by rfl

/-- The `(1, 1)` entry of `hjSignMatrix` is `-1`. -/
@[simp, grind =] theorem hjSignMatrix_one_one : hjSignMatrix 1 1 = -1 := by rfl

/-- `hjSignMatrix` is an involution: `hjSignMatrix * hjSignMatrix = 1`. -/
@[simp]
theorem hjSignMatrix_mul_self : hjSignMatrix * hjSignMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `hjSignMatrix` is symmetric: `hjSignMatrix.transpose = hjSignMatrix`. -/
@[simp]
theorem hjSignMatrix_transpose : hjSignMatrix.transpose = hjSignMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **Transfer-matrix reversal transposition**: reversing `k` transposes `hjMatrix k` up to
conjugation by `hjSignMatrix = diag(1, -1)`. -/
theorem hjMatrix_reverse_transpose (k : List ℤ) :
    (hjMatrix k.reverse).transpose = hjSignMatrix * hjMatrix k * hjSignMatrix := by
  have hstep : ∀ a : ℤ,
      (hjStepMatrix a).transpose = hjSignMatrix * hjStepMatrix a * hjSignMatrix := fun a ↦ by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  induction k with
  | nil => simp
  | cons a rest ih =>
    rw [List.reverse_cons, hjMatrix_append, hjMatrix_singleton, Matrix.transpose_mul, ih,
      hstep a, hjMatrix_cons]
    calc
      hjSignMatrix * hjStepMatrix a * hjSignMatrix *
          (hjSignMatrix * hjMatrix rest * hjSignMatrix)
        = hjSignMatrix * hjStepMatrix a * (hjSignMatrix * hjSignMatrix) *
            hjMatrix rest * hjSignMatrix := by simp only [Matrix.mul_assoc]
      _ = hjSignMatrix * (hjStepMatrix a * hjMatrix rest) * hjSignMatrix := by
            rw [hjSignMatrix_mul_self, Matrix.mul_one]
            simp only [Matrix.mul_assoc]

/-- The **Christophersen–Stevens `q`-sequence** associated to `k : List ℤ`, 0-indexed so that
`zeroCFQSeq k 0 = 0`, `zeroCFQSeq k 1 = 1`, and
`zeroCFQSeq k (i + 2) = k.getD i 0 * zeroCFQSeq k (i + 1) - zeroCFQSeq k i`. -/
def zeroCFQSeq (k : List ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | i + 2 => k.getD i 0 * zeroCFQSeq k (i + 1) - zeroCFQSeq k i

/-- The `0`-th term of `zeroCFQSeq k` is `0`. -/
@[simp, grind =]
theorem zeroCFQSeq_zero (k : List ℤ) : zeroCFQSeq k 0 = 0 := by rfl

/-- The `1`-st term of `zeroCFQSeq k` is `1`. -/
@[simp, grind =]
theorem zeroCFQSeq_one (k : List ℤ) : zeroCFQSeq k 1 = 1 := by rfl

/-- Two-term linear recurrence for `zeroCFQSeq k`. -/
@[simp, grind =]
theorem zeroCFQSeq_add_two (k : List ℤ) (i : ℕ) :
    zeroCFQSeq k (i + 2) = k.getD i 0 * zeroCFQSeq k (i + 1) - zeroCFQSeq k i := by rfl

private lemma zeroCFQSeq_take_eq (k : List ℤ) (n : ℕ) :
    ∀ {j : ℕ}, j ≤ n + 1 → zeroCFQSeq (k.take n) j = zeroCFQSeq k j
  | 0, _ => rfl
  | 1, _ => rfl
  | j + 2, hj => by
    rw [zeroCFQSeq_add_two, zeroCFQSeq_add_two,
      zeroCFQSeq_take_eq k n (by omega), zeroCFQSeq_take_eq k n (by omega)]
    have hget : (k.take n).getD j 0 = k.getD j 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show j < n by omega)]
    rw [hget]

/-- For any nonempty integer list `k`, the first column `(hjMatrix k).mulVec ![1, 0]` of the
Hirzebruch–Jung transfer matrix equals `![minusContinuant k, minusContinuant k.tail]`. -/
theorem hjMatrix_mulVec_e0 {k : List ℤ} (hne : k ≠ []) :
    (hjMatrix k).mulVec ![1, 0] = ![minusContinuant k, minusContinuant k.tail] := by
  cases k with
  | nil => exact absurd rfl hne
  | cons a rest =>
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- For every integer list `k`, the first column `(hjMatrix k.reverse).mulVec ![1, 0]` of the
reversed transfer matrix equals `![zeroCFQSeq k (k.length + 1), zeroCFQSeq k k.length]`. -/
theorem hjMatrix_reverse_mulVec_e0 (k : List ℤ) :
    (hjMatrix k.reverse).mulVec ![1, 0] =
      ![zeroCFQSeq k (k.length + 1), zeroCFQSeq k k.length] := by
  induction k using List.reverseRecOn with
  | nil =>
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  | append_singleton l a ih =>
    have htake : (l ++ [a]).take l.length = l := by simp
    have hq_len : zeroCFQSeq (l ++ [a]) l.length = zeroCFQSeq l l.length := by
      have h := zeroCFQSeq_take_eq (l ++ [a]) l.length (j := l.length) (by omega)
      rw [htake] at h
      exact h.symm
    have hq_succ : zeroCFQSeq (l ++ [a]) (l.length + 1) = zeroCFQSeq l (l.length + 1) := by
      have h := zeroCFQSeq_take_eq (l ++ [a]) l.length (j := l.length + 1) le_rfl
      rw [htake] at h
      exact h.symm
    have hget : (l ++ [a]).getD l.length 0 = a := by
      rw [getD_zero_eq_getElem (by simp)]; simp
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, hjMatrix_cons,
      ← Matrix.mulVec_mulVec, ih]
    ext i
    fin_cases i
    · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, List.length_append,
        List.length_singleton, zeroCFQSeq_add_two, hget, hq_succ, hq_len, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, hjStepMatrix_zero_zero, hjStepMatrix_zero_one,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        List.length_append, List.length_singleton, hq_succ, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, hjStepMatrix_one_zero, hjStepMatrix_one_one, Matrix.cons_val_zero]
      ring

/-- The terminal `q`-sequence entry `zeroCFQSeq k (k.length + 1)` equals `minusContinuant k`. -/
theorem zeroCFQSeq_last_eq_minusContinuant (k : List ℤ) :
    zeroCFQSeq k (k.length + 1) = minusContinuant k := by
  have h0 : ((hjMatrix k.reverse).mulVec ![1, 0]) 0 = zeroCFQSeq k (k.length + 1) := by
    rw [hjMatrix_reverse_mulVec_e0]; simp
  have h1 : ((hjMatrix k.reverse).mulVec ![1, 0]) 0 = (hjMatrix k.reverse).transpose 0 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [← h0, h1, hjMatrix_reverse_transpose]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- For `i ≤ k.length`, `zeroCFQSeq k (i + 1)` equals the prefix minus continuant
`minusContinuant (k.take i)`. -/
theorem zeroCFQSeq_eq_minusContinuant (k : List ℤ) {i : ℕ} (hi : i ≤ k.length) :
    zeroCFQSeq k (i + 1) = minusContinuant (k.take i) := by
  have h := zeroCFQSeq_last_eq_minusContinuant (k.take i)
  rw [List.length_take_of_le hi] at h
  rw [← zeroCFQSeq_take_eq k i le_rfl, h]

/-- Adjacent terms of `zeroCFQSeq k` are always coprime in `ℤ`. -/
theorem isCoprime_zeroCFQSeq_succ (k : List ℤ) :
    ∀ i : ℕ, IsCoprime (zeroCFQSeq k i) (zeroCFQSeq k (i + 1))
  | 0 => ⟨0, 1, by simp⟩
  | i + 1 => by
    obtain ⟨a, b, hab⟩ := isCoprime_zeroCFQSeq_succ k i
    refine ⟨b + a * k.getD i 0, -a, ?_⟩
    rw [zeroCFQSeq_add_two]
    linarith

/-! ### Part 2: Zero Continued Fractions `IsZeroContinuedFraction` (`K_m`), Blowdown, and Blowup -/

/-- A list of integers `k` is a **Christophersen–Stevens zero minus continued fraction** (element
of $K_m$ for `m = k.length`) if it is nonempty, evaluates under `evalMinusCF` to `some 0`, and has
strictly positive interior `q`-sequence terms `zeroCFQSeq k i` for `1 ≤ i ≤ k.length`. -/
def IsZeroContinuedFraction (k : List ℤ) : Prop :=
  1 ≤ k.length ∧ evalMinusCF k = some 0 ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ k.length → 0 < zeroCFQSeq k i

/-- Defining equivalence for `IsZeroContinuedFraction`. -/
theorem isZeroContinuedFraction_def (k : List ℤ) :
    IsZeroContinuedFraction k ↔
      1 ≤ k.length ∧ evalMinusCF k = some 0 ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ k.length → 0 < zeroCFQSeq k i := Iff.rfl

private lemma zeroCFQSeq_penultimate_eq_one_of_qSeq {k : List ℤ}
    (hlen : 1 ≤ k.length) (hlast : zeroCFQSeq k (k.length + 1) = 0)
    (hpos : ∀ i : ℕ, 1 ≤ i → i ≤ k.length → 0 < zeroCFQSeq k i) :
    zeroCFQSeq k k.length = 1 := by
  have hcop := isCoprime_zeroCFQSeq_succ k k.length
  rw [hlast] at hcop
  have hu : IsUnit (zeroCFQSeq k k.length) := isCoprime_zero_right.mp hcop
  have hp : 0 < zeroCFQSeq k k.length := hpos k.length hlen le_rfl
  rcases Int.isUnit_iff.mp hu with h1 | hm1
  · exact h1
  · omega

private lemma minusContinuant_drop_eq_zeroCFQSeq_of_qSeq {k : List ℤ}
    (hlen : 1 ≤ k.length) (hlast : zeroCFQSeq k (k.length + 1) = 0)
    (hpos : ∀ i : ℕ, 1 ≤ i → i ≤ k.length → 0 < zeroCFQSeq k i) :
    ∀ {j : ℕ}, j ≤ k.length → minusContinuant (k.drop j) = zeroCFQSeq k j := by
  have hpen := zeroCFQSeq_penultimate_eq_one_of_qSeq hlen hlast hpos
  have haux : ∀ t : ℕ, t ≤ k.length →
      minusContinuant (k.drop (k.length - t)) = zeroCFQSeq k (k.length - t) := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro ht
      match t with
      | 0 => simp only [Nat.sub_zero, List.drop_length, minusContinuant_nil, hpen]
      | 1 =>
        have hm1 : k.length - 1 < k.length := by omega
        have hdrop : k.drop (k.length - 1) = [k[k.length - 1]] := by
          rw [List.drop_eq_getElem_cons hm1, List.drop_eq_nil_of_le (by omega)]
        have hrec : zeroCFQSeq k (k.length + 1) =
            k[k.length - 1] * zeroCFQSeq k k.length - zeroCFQSeq k (k.length - 1) := by
          rw [show k.length + 1 = k.length - 1 + 2 by omega, zeroCFQSeq_add_two,
            show k.length - 1 + 1 = k.length by omega, getD_zero_eq_getElem hm1]
        rw [hdrop, minusContinuant_singleton]
        rw [hlast, hpen] at hrec; linarith
      | t + 2 =>
        set j := k.length - (t + 2)
        have hj_lt : j < k.length := by omega
        have hj1_lt : j + 1 < k.length := by omega
        have ih1 := ih (t + 1) (by omega) (by omega)
        have ih0 := ih t (by omega) (by omega)
        rw [show k.length - (t + 1) = j + 1 by omega] at ih1
        rw [show k.length - t = j + 2 by omega] at ih0
        have hdrop : k.drop j = k[j] :: k[j + 1] :: k.drop (j + 2) := by
          rw [List.drop_eq_getElem_cons hj_lt, List.drop_eq_getElem_cons hj1_lt]
        have hdrop1 : k.drop (j + 1) = k[j + 1] :: k.drop (j + 2) :=
          List.drop_eq_getElem_cons hj1_lt
        rw [hdrop, minusContinuant_cons_cons, ← hdrop1, ih1, ih0]
        have hrec : zeroCFQSeq k (j + 2) = k[j] * zeroCFQSeq k (j + 1) - zeroCFQSeq k j := by
          rw [zeroCFQSeq_add_two, getD_zero_eq_getElem hj_lt]
        linarith
  intro j hj
  have := haux (k.length - j) (by omega)
  rwa [Nat.sub_sub_self hj] at this

/-- **Characterization of zero continued fractions via the `q`-sequence**: `k` lies in $K_m$ if
and only if `1 ≤ k.length`, `zeroCFQSeq k (k.length + 1) = 0`, and `0 < zeroCFQSeq k i` for all
`1 ≤ i ≤ k.length`. -/
theorem isZeroContinuedFraction_iff_qSeq (k : List ℤ) :
    IsZeroContinuedFraction k ↔
      1 ≤ k.length ∧ zeroCFQSeq k (k.length + 1) = 0 ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ k.length → 0 < zeroCFQSeq k i := by
  constructor
  · rintro ⟨hlen, heval, hpos⟩
    refine ⟨hlen, ?_, hpos⟩
    obtain ⟨hden, h0⟩ := evalMinusCF_eq_some_imp heval
    rw [hjFraction_def] at h0
    have hden_q : (minusContinuant k.tail : ℚ) ≠ 0 := by exact_mod_cast hden
    have hK_q : (minusContinuant k : ℚ) = 0 :=
      (div_eq_zero_iff.mp h0.symm).resolve_right hden_q
    have hK : minusContinuant k = 0 := by exact_mod_cast hK_q
    rw [zeroCFQSeq_last_eq_minusContinuant, hK]
  · rintro ⟨hlen, hlast, hpos⟩
    refine ⟨hlen, ?_, hpos⟩
    have hne : k ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hdrop : ∀ j, 1 ≤ j → j < k.length → minusContinuant (k.drop j) ≠ 0 := fun j hj1 hj2 ↦ by
      rw [minusContinuant_drop_eq_zeroCFQSeq_of_qSeq hlen hlast hpos (by omega)]
      exact (hpos j hj1 (by omega)).ne'
    rw [evalMinusCF_eq_some_of_minusContinuant_ne_zero hne hdrop, hjFraction_def,
      ← zeroCFQSeq_last_eq_minusContinuant, hlast]
    simp

/-- For any zero continued fraction `k`, the penultimate `q`-sequence entry
`zeroCFQSeq k k.length` equals `1`. -/
theorem zeroCFQSeq_penultimate_eq_one {k : List ℤ} (hk : IsZeroContinuedFraction k) :
    zeroCFQSeq k k.length = 1 := by
  obtain ⟨hlen, hlast, hpos⟩ := (isZeroContinuedFraction_iff_qSeq k).mp hk
  exact zeroCFQSeq_penultimate_eq_one_of_qSeq hlen hlast hpos

/-- For any zero continued fraction `k`, the terminal `q`-sequence entry
`zeroCFQSeq k (k.length + 1)` equals `0`. -/
theorem zeroCFQSeq_last_eq_zero {k : List ℤ} (hk : IsZeroContinuedFraction k) :
    zeroCFQSeq k (k.length + 1) = 0 :=
  ((isZeroContinuedFraction_iff_qSeq k).mp hk).2.1

/-- For any zero continued fraction `k` and `j ≤ k.length`, the suffix minus continuant
`minusContinuant (k.drop j)` equals `zeroCFQSeq k j`. -/
theorem minusContinuant_drop_eq_zeroCFQSeq {k : List ℤ} (hk : IsZeroContinuedFraction k)
    {j : ℕ} (hj : j ≤ k.length) : minusContinuant (k.drop j) = zeroCFQSeq k j := by
  obtain ⟨hlen, hlast, hpos⟩ := (isZeroContinuedFraction_iff_qSeq k).mp hk
  exact minusContinuant_drop_eq_zeroCFQSeq_of_qSeq hlen hlast hpos hj

private lemma reverse_take_eq_drop_reverse (k : List ℤ) {i : ℕ} (hi : i ≤ k.length) :
    k.reverse.take i = (k.drop (k.length - i)).reverse := by
  have hlen : (k.reverse.take i).length = (k.drop (k.length - i)).reverse.length := by
    simp; omega
  refine List.ext_getElem hlen fun j hj1 hj2 ↦ ?_
  have hj_lt : j < i := by simp at hj1; omega
  simp only [List.getElem_take, List.getElem_reverse, List.getElem_drop]
  congr 1
  simp only [List.length_drop]
  omega

/-- Reversing a zero continued fraction reverses its `q`-sequence: for `i ≤ k.length`,
`zeroCFQSeq k.reverse (i + 1) = zeroCFQSeq k (k.length - i)`. -/
theorem zeroCFQSeq_reverse_of_isZeroContinuedFraction {k : List ℤ}
    (hk : IsZeroContinuedFraction k) {i : ℕ} (hi : i ≤ k.length) :
    zeroCFQSeq k.reverse (i + 1) = zeroCFQSeq k (k.length - i) := by
  rw [zeroCFQSeq_eq_minusContinuant k.reverse (by simpa using hi),
    reverse_take_eq_drop_reverse k hi, minusContinuant_reverse,
    minusContinuant_drop_eq_zeroCFQSeq hk (Nat.sub_le k.length i)]

/-- **Reversal invariance of zero continued fractions**: `k.reverse` is a zero continued fraction
if and only if `k` is. -/
theorem isZeroContinuedFraction_reverse (k : List ℤ) :
    IsZeroContinuedFraction k.reverse ↔ IsZeroContinuedFraction k := by
  have hmp : ∀ l : List ℤ, IsZeroContinuedFraction l → IsZeroContinuedFraction l.reverse := by
    intro l hl
    obtain ⟨hlen, _, hpos⟩ := (isZeroContinuedFraction_iff_qSeq l).mp hl
    rw [isZeroContinuedFraction_iff_qSeq]
    refine ⟨by simpa using hlen, ?_, ?_⟩
    · simp only [List.length_reverse]
      rw [zeroCFQSeq_reverse_of_isZeroContinuedFraction hl le_rfl, Nat.sub_self, zeroCFQSeq_zero]
    · intro j hj1 hjm
      simp only [List.length_reverse] at hjm
      rw [show j = (j - 1) + 1 by omega,
        zeroCFQSeq_reverse_of_isZeroContinuedFraction hl (by omega)]
      exact hpos (l.length - (j - 1)) (by omega) (by omega)
  exact ⟨fun h ↦ List.reverse_reverse k ▸ hmp k.reverse h, hmp k⟩

/-- Every entry of a zero continued fraction of length at least `2` is a positive integer (`≥ 1`).
-/
theorem one_le_of_mem_isZeroContinuedFraction {k : List ℤ} (hk : IsZeroContinuedFraction k)
    (hlen : 2 ≤ k.length) {x : ℤ} (hx : x ∈ k) : 1 ≤ x := by
  obtain ⟨_, hlast, hpos⟩ := (isZeroContinuedFraction_iff_qSeq k).mp hk
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hrec : zeroCFQSeq k (i + 2) = k[i] * zeroCFQSeq k (i + 1) - zeroCFQSeq k i := by
    rw [zeroCFQSeq_add_two, getD_zero_eq_getElem hi]
  have hq1 : 0 < zeroCFQSeq k (i + 1) := hpos (i + 1) (by omega) (by omega)
  have hsum_pos : 0 < zeroCFQSeq k (i + 2) + zeroCFQSeq k i := by
    by_cases hi0 : i = 0
    · subst hi0
      have hq2 : 0 < zeroCFQSeq k 2 := hpos 2 (by omega) hlen
      rw [zeroCFQSeq_zero]
      linarith
    · have hqi : 0 < zeroCFQSeq k i := hpos i (by omega) (by omega)
      have hq2_nn : 0 ≤ zeroCFQSeq k (i + 2) := by
        by_cases hilast : i + 1 = k.length
        · rw [show i + 2 = k.length + 1 by omega, hlast]
        · exact (hpos (i + 2) (by omega) (by omega)).le
      omega
  have hk_pos : 0 < k[i] := by nlinarith
  omega

/-- Every zero continued fraction of length at least `2` contains at least one entry equal to `1`.
-/
theorem exists_eq_one_of_isZeroContinuedFraction {k : List ℤ} (hk : IsZeroContinuedFraction k)
    (hlen : 2 ≤ k.length) : ∃ (i : ℕ) (hi : i < k.length), k[i]'hi = 1 := by
  by_contra hno
  have htwo : ∀ x ∈ k, 2 ≤ x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hge1 : 1 ≤ k[i] := one_le_of_mem_isZeroContinuedFraction hk hlen hx
    have hne1 : k[i] ≠ 1 := fun h1 ↦ hno ⟨i, hi, h1⟩
    omega
  have hpos : 1 ≤ minusContinuant k := one_le_minusContinuant htwo
  have hzero : minusContinuant k = 0 := by
    rw [← zeroCFQSeq_last_eq_minusContinuant, zeroCFQSeq_last_eq_zero hk]
  omega

/-- Classification of zero continued fractions of length `1`: `k = [0]`. -/
theorem isZeroContinuedFraction_length_one_iff {k : List ℤ} (hlen : k.length = 1) :
    IsZeroContinuedFraction k ↔ k = [0] := by
  rcases k with _ | ⟨a, _ | _⟩
  · simp at hlen
  · rw [isZeroContinuedFraction_iff_qSeq]
    constructor
    · rintro ⟨_, hlast, _⟩
      have ha : a = 0 := by simpa using hlast
      rw [ha]
    · intro h
      have ha : a = 0 := (List.cons.inj h).1
      subst ha
      refine ⟨le_rfl, by simp, fun i hi1 hi2 ↦ ?_⟩
      simp [show i = 1 by simp at hi2; omega]
  · simp at hlen

/-- Classification of zero continued fractions of length `2`: `k = [1, 1]`. -/
theorem isZeroContinuedFraction_length_two_iff {k : List ℤ} (hlen : k.length = 2) :
    IsZeroContinuedFraction k ↔ k = [1, 1] := by
  rcases k with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · simp at hlen
  · simp at hlen
  · rw [isZeroContinuedFraction_iff_qSeq]
    constructor
    · rintro ⟨_, hlast, hpos⟩
      have ha_pos : 0 < a := by simpa using hpos 2 (by omega) (by simp)
      have hab : b * a = 1 := by
        have h1 : b * a - 1 = 0 := by simpa using hlast
        linarith
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hab with ⟨hb1, ha1⟩ | ⟨_, ha1⟩
      · rw [ha1, hb1]
      · omega
    · intro h
      have h1 : a = 1 := (List.cons.inj h).1
      have h2 : b = 1 := (List.cons.inj (List.cons.inj h).2).1
      subst h1; subst h2
      refine ⟨by simp, by simp, fun i hi1 hi2 ↦ ?_⟩
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hi2
      rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl <;> simp
  · simp at hlen

private lemma length_modify_ite (p : Prop) [Decidable p] (l : List ℤ) (i : ℕ) (f : ℤ → ℤ) :
    (if p then l.modify i f else l).length = l.length := by
  split_ifs <;> simp

private lemma getElem_modify_eq (l : List ℤ) (j t : ℕ) (f : ℤ → ℤ) (ht : t < l.length) :
    (l.modify j f)[t]'(by simpa using ht) = if t = j then f l[t] else l[t] := by
  induction l generalizing j t with
  | nil => simp at ht
  | cons a rest ih =>
    cases j with
    | zero => cases t <;> simp
    | succ j' =>
      cases t with
      | zero => simp
      | succ t' =>
        simp only [List.length_cons] at ht
        simp [ih j' t' (by omega)]

private lemma getElem_modify_ite (p : Prop) [Decidable p] (l : List ℤ) (i t : ℕ) (f : ℤ → ℤ)
    (ht : t < l.length) :
    (if p then l.modify i f else l)[t]'(by rw [length_modify_ite]; exact ht) =
      if p ∧ t = i then f l[t] else l[t] := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte, true_and]
    exact getElem_modify_eq l i t f ht
  · simp [hp]

private lemma sum_modify_sub_one :
    ∀ (l : List ℤ) (j : ℕ), j < l.length → (l.modify j (· - 1)).sum = l.sum - 1
  | [], _, hj => by simp at hj
  | a :: rest, 0, _ => by simp [List.modify]; ring
  | a :: rest, j + 1, hj => by
    simp only [List.length_cons] at hj
    have ih := sum_modify_sub_one rest j (by omega)
    change (a :: rest.modify j (· - 1)).sum = (a :: rest).sum - 1
    simp only [List.sum_cons, ih]
    ring

private lemma sum_eraseIdx_add :
    ∀ (l : List ℤ) (i : ℕ) (hi : i < l.length), (l.eraseIdx i).sum + l[i] = l.sum
  | [], _, hi => by simp at hi
  | a :: rest, 0, _ => by simp; ring
  | a :: rest, i + 1, hi => by
    simp only [List.length_cons] at hi
    have ih := sum_eraseIdx_add rest i (by omega)
    simp only [List.eraseIdx_cons_succ, List.sum_cons, List.getElem_cons_succ]
    linarith

/-- **Elementary blowdown at index `i`** on a continued fraction list `k`: decrements the existing
neighbors `i - 1` (if `0 < i`) and `i + 1` (if `i + 1 < k.length`) by `1` and deletes entry `i`. -/
def blowdownAt (k : List ℤ) (i : ℕ) : List ℤ :=
  let k₁ := if 0 < i then k.modify (i - 1) (· - 1) else k
  let k₂ := if i + 1 < k.length then k₁.modify (i + 1) (· - 1) else k₁
  k₂.eraseIdx i

/-- Defining formula for `blowdownAt`. -/
theorem blowdownAt_def (k : List ℤ) (i : ℕ) :
    blowdownAt k i =
      let k₁ := if 0 < i then k.modify (i - 1) (· - 1) else k
      let k₂ := if i + 1 < k.length then k₁.modify (i + 1) (· - 1) else k₁
      k₂.eraseIdx i := by rfl

/-- Blowing down at an index `i < k.length` decreases list length by `1`. -/
theorem blowdownAt_length {k : List ℤ} {i : ℕ} (hi : i < k.length) :
    (blowdownAt k i).length = k.length - 1 := by
  rw [blowdownAt_def]
  dsimp only
  rw [List.length_eraseIdx_of_lt (by rw [length_modify_ite, length_modify_ite]; exact hi),
    length_modify_ite, length_modify_ite]

private lemma getElem_blowdownAt {k : List ℤ} {i t : ℕ}
    (hi : i < k.length) (ht : t < k.length - 1) :
    (blowdownAt k i)[t]'(by rw [blowdownAt_length hi]; exact ht) =
      if t < i then
        if t + 1 = i then k[t] - 1 else k[t]
      else
        if t = i then k[t + 1] - 1 else k[t + 1] := by
  let k₁ := if 0 < i then k.modify (i - 1) (· - 1) else k
  let k₂ := if i + 1 < k.length then k₁.modify (i + 1) (· - 1) else k₁
  have hlen1 : k₁.length = k.length := length_modify_ite ..
  have hlen2 : k₂.length = k.length := by rw [length_modify_ite, hlen1]
  have herase : (k₂.eraseIdx i)[t]'(by rw [List.length_eraseIdx_of_lt (by omega)]; omega) =
      if hti : t < i then k₂[t]'(by omega) else k₂[t + 1]'(by omega) :=
    List.getElem_eraseIdx (by rw [List.length_eraseIdx_of_lt (by omega)]; omega)
  change (k₂.eraseIdx i)[t]'(by rw [List.length_eraseIdx_of_lt (by omega)]; omega) = _
  rw [herase]
  by_cases hti : t < i
  · rw [dite_eq_left hti, ite_eq_left hti,
      getElem_modify_ite (i + 1 < k.length) k₁ (i + 1) t (· - 1) (by omega),
      ite_eq_right (by omega), getElem_modify_ite (0 < i) k (i - 1) t (· - 1) (by omega)]
    split_ifs <;> omega
  · rw [dite_eq_right hti, ite_eq_right hti]
    have h1 : k₁[t + 1]'(by omega) = k[t + 1]'(by omega) := by
      rw [getElem_modify_ite (0 < i) k (i - 1) (t + 1) (· - 1) (by omega), ite_eq_right (by omega)]
    rw [getElem_modify_ite (i + 1 < k.length) k₁ (i + 1) (t + 1) (· - 1) (by omega), h1]
    split_ifs <;> omega

/-- Sum formula for `blowdownAt`: blowing down at an index `i < k.length` with `k[i] = 1`
decreases the entry sum by `1` plus the number of existing neighbors of `i`. -/
theorem blowdownAt_sum {k : List ℤ} {i : ℕ} (hi : i < k.length) (hki : k[i] = 1) :
    (blowdownAt k i).sum =
      k.sum - 1 - (if 0 < i then 1 else 0) - (if i + 1 < k.length then 1 else 0) := by
  let k₁ := if 0 < i then k.modify (i - 1) (· - 1) else k
  let k₂ := if i + 1 < k.length then k₁.modify (i + 1) (· - 1) else k₁
  have hlen1 : k₁.length = k.length := length_modify_ite ..
  have hlen2 : k₂.length = k.length := by rw [length_modify_ite, hlen1]
  have hs1 : k₁.sum = k.sum - (if 0 < i then 1 else 0) := by
    dsimp [k₁]; split_ifs with h0
    · exact sum_modify_sub_one k (i - 1) (by omega)
    · ring
  have hs2 : k₂.sum = k₁.sum - (if i + 1 < k.length then 1 else 0) := by
    dsimp [k₂]; split_ifs with hlt
    · exact sum_modify_sub_one k₁ (i + 1) (by omega)
    · ring
  have hk2_i : k₂[i]'(by omega) = 1 := by
    rw [getElem_modify_ite (i + 1 < k.length) k₁ (i + 1) i (· - 1) (by omega),
      ite_eq_right (by omega), getElem_modify_ite (0 < i) k (i - 1) i (· - 1) hi,
      ite_eq_right (by omega), hki]
  have hs3 := sum_eraseIdx_add k₂ i (by omega)
  change (k₂.eraseIdx i).sum = _
  linarith

/-- Blowing down at an index `i < k.length` with `k[i] = 1` deletes the single term
`zeroCFQSeq k (i + 1)` from the `q`-sequence: for all `j ≤ k.length`,
`zeroCFQSeq (blowdownAt k i) j = if j ≤ i then zeroCFQSeq k j else zeroCFQSeq k (j + 1)`. -/
theorem zeroCFQSeq_blowdownAt {k : List ℤ} {i : ℕ} (hi : i < k.length) (hki : k[i] = 1) :
    ∀ {j : ℕ}, j ≤ k.length →
      zeroCFQSeq (blowdownAt k i) j =
        if j ≤ i then zeroCFQSeq k j else zeroCFQSeq k (j + 1)
  | 0, _ => by simp
  | 1, _ => by
    split_ifs with h1
    · simp
    · have hi0 : i = 0 := by omega
      subst hi0
      rw [zeroCFQSeq_one, zeroCFQSeq_add_two, getD_zero_eq_getElem hi, hki]; simp
  | j + 2, hj => by
    have hj_lt : j < k.length - 1 := by omega
    have hlen' : (blowdownAt k i).length = k.length - 1 := blowdownAt_length hi
    have ih1 := zeroCFQSeq_blowdownAt hi hki (j := j + 1) (by omega)
    have ih0 := zeroCFQSeq_blowdownAt hi hki (j := j) (by omega)
    rw [zeroCFQSeq_add_two, getD_zero_eq_getElem (by omega), getElem_blowdownAt hi hj_lt,
      ih1, ih0]
    have hrec_i : zeroCFQSeq k (i + 2) = zeroCFQSeq k (i + 1) - zeroCFQSeq k i := by
      rw [zeroCFQSeq_add_two, getD_zero_eq_getElem hi, hki, one_mul]
    split_ifs <;> first
      | omega
      | (have hi_eq : i = j + 1 := by omega
         have hrec_j : zeroCFQSeq k (j + 2) = k[j] * zeroCFQSeq k (j + 1) - zeroCFQSeq k j := by
           rw [zeroCFQSeq_add_two, getD_zero_eq_getElem (by omega)]
         subst hi_eq; linarith)
      | (have hi_eq : i = j := by omega
         have hrec_j1 : zeroCFQSeq k (j + 3) =
             k[j + 1] * zeroCFQSeq k (j + 2) - zeroCFQSeq k (j + 1) := by
           rw [zeroCFQSeq_add_two, getD_zero_eq_getElem (by omega)]
         subst hi_eq; linarith)
      | (symm; rw [zeroCFQSeq_add_two, getD_zero_eq_getElem (by omega)])

/-- Blowing down a zero continued fraction of length at least `2` at any entry `k[i] = 1`
produces a zero continued fraction of length `k.length - 1`. -/
theorem isZeroContinuedFraction_blowdownAt {k : List ℤ} (hk : IsZeroContinuedFraction k)
    (hlen : 2 ≤ k.length) {i : ℕ} (hi : i < k.length) (hki : k[i] = 1) :
    IsZeroContinuedFraction (blowdownAt k i) := by
  obtain ⟨_, hlast, hpos⟩ := (isZeroContinuedFraction_iff_qSeq k).mp hk
  rw [isZeroContinuedFraction_iff_qSeq]
  have hlen' := blowdownAt_length hi
  refine ⟨by omega, ?_, ?_⟩
  · have hidx : (blowdownAt k i).length + 1 = k.length := by omega
    rw [hidx, zeroCFQSeq_blowdownAt hi hki le_rfl, ite_eq_right (by omega), hlast]
  · intro j hj1 hj2
    rw [zeroCFQSeq_blowdownAt hi hki (by omega)]
    split_ifs
    · exact hpos j hj1 (by omega)
    · exact hpos (j + 1) (by omega) (by omega)

/-- **Elementary blowup at position `j`** on a nonempty continued fraction list `c` (`0 ≤ j ≤
c.length`): inserts `1` at position `j` and increments its existing adjacent entry/entries by `1`
(returning `c` unchanged if `c = []` or `j > c.length`). -/
def blowupAt (c : List ℤ) (j : ℕ) : List ℤ :=
  if c.isEmpty ∨ c.length < j then c
  else
    let c₁ := if 0 < j then c.modify (j - 1) (· + 1) else c
    let c₂ := if j < c.length then c₁.modify j (· + 1) else c₁
    c₂.insertIdx j 1

/-- Defining formula for `blowupAt`. -/
theorem blowupAt_def (c : List ℤ) (j : ℕ) :
    blowupAt c j =
      if c.isEmpty ∨ c.length < j then c
      else
        let c₁ := if 0 < j then c.modify (j - 1) (· + 1) else c
        let c₂ := if j < c.length then c₁.modify j (· + 1) else c₁
        c₂.insertIdx j 1 := by rfl

/-- Blowing up the empty list returns `[]`. -/
@[simp]
theorem blowupAt_nil (j : ℕ) : blowupAt [] j = [] := by
  rw [blowupAt_def]; simp

/-- Left elementary blowup at position `0`: `blowupAt (x :: xs) 0 = 1 :: (x + 1) :: xs`. -/
@[simp]
theorem blowupAt_zero (x : ℤ) (xs : List ℤ) :
    blowupAt (x :: xs) 0 = 1 :: (x + 1) :: xs := by
  rw [blowupAt_def]; simp [List.modify]

/-- Blowing up a nonempty list `c` at `j ≤ c.length` increases list length by `1`. -/
theorem blowupAt_length {c : List ℤ} (hne : c ≠ []) {j : ℕ} (hj : j ≤ c.length) :
    (blowupAt c j).length = c.length + 1 := by
  rw [blowupAt_def, ite_eq_right (by simp [List.isEmpty_iff, hne, Nat.not_lt.mpr hj])]
  dsimp only
  rw [List.length_insertIdx_of_le_length (by rw [length_modify_ite, length_modify_ite]; exact hj),
    length_modify_ite, length_modify_ite]

private lemma getElem_blowupAt {c : List ℤ} (hne : c ≠ []) {j t : ℕ}
    (hj : j ≤ c.length) (ht : t < c.length + 1) :
    (blowupAt c j)[t]'(by rw [blowupAt_length hne hj]; exact ht) =
      if htj : t < j then
        if t + 1 = j then c[t]'(by omega) + 1 else c[t]'(by omega)
      else if heq : t = j then 1
      else
        if t = j + 1 then c[t - 1]'(by omega) + 1 else c[t - 1]'(by omega) := by
  let c₁ := if 0 < j then c.modify (j - 1) (· + 1) else c
  let c₂ := if j < c.length then c₁.modify j (· + 1) else c₁
  have hlen1 : c₁.length = c.length := length_modify_ite ..
  have hlen2 : c₂.length = c.length := by rw [length_modify_ite, hlen1]
  have hdef : blowupAt c j = c₂.insertIdx j 1 := by
    rw [blowupAt_def, ite_eq_right (by simp [List.isEmpty_iff, hne, Nat.not_lt.mpr hj])]
  have hLHS : (blowupAt c j)[t]'(by rw [blowupAt_length hne hj]; exact ht) =
      (c₂.insertIdx j 1)[t]'(by rw [List.length_insertIdx_of_le_length (by omega)]; omega) := by
    simp [hdef]
  rw [hLHS]
  by_cases htj : t < j
  · rw [dite_eq_left htj, List.getElem_insertIdx_of_lt htj,
      getElem_modify_ite (j < c.length) c₁ j t (· + 1) (by omega), ite_eq_right (by omega),
      getElem_modify_ite (0 < j) c (j - 1) t (· + 1) (by omega)]
    split_ifs <;> omega
  · rw [dite_eq_right htj]
    by_cases heq : t = j
    · subst heq; rw [dite_eq_left rfl, List.getElem_insertIdx_self]
    · rw [dite_eq_right heq, List.getElem_insertIdx_of_gt (by omega)]
      have h1 : c₁[t - 1]'(by omega) = c[t - 1]'(by omega) := by
        rw [getElem_modify_ite (0 < j) c (j - 1) (t - 1) (· + 1) (by omega),
          ite_eq_right (by omega)]
      rw [getElem_modify_ite (j < c.length) c₁ j (t - 1) (· + 1) (by omega), h1]
      split_ifs <;> omega

/-- The newly inserted entry of `blowupAt c j` at index `j` equals `1`. -/
theorem blowupAt_getElem_self {c : List ℤ} (hne : c ≠ []) {j : ℕ} (hj : j ≤ c.length) :
    (blowupAt c j)[j]'(by rw [blowupAt_length hne hj]; omega) = 1 := by
  rw [getElem_blowupAt hne hj (by omega)]; simp

/-- **Blowdown–blowup inverse identity**: blowing down `blowupAt c j` at the inserted index `j`
recovers `c`. -/
theorem blowdownAt_blowupAt {c : List ℤ} (hne : c ≠ []) {j : ℕ} (hj : j ≤ c.length) :
    blowdownAt (blowupAt c j) j = c := by
  have hlen_up : (blowupAt c j).length = c.length + 1 := blowupAt_length hne hj
  have hlen_dn : (blowdownAt (blowupAt c j) j).length = c.length := by
    rw [blowdownAt_length (by omega), hlen_up]; omega
  refine List.ext_getElem hlen_dn fun t ht1 ht2 ↦ ?_
  have h1 := getElem_blowdownAt (k := blowupAt c j) (i := j) (t := t) (by omega) (by omega)
  have hLHS : (blowdownAt (blowupAt c j) j)[t]'ht1 =
      (blowdownAt (blowupAt c j) j)[t]'(by rw [blowdownAt_length (by omega)]; omega) := rfl
  rw [hLHS, h1]
  by_cases htj : t < j
  · rw [ite_eq_left htj, getElem_blowupAt hne hj (by omega), dite_eq_left htj]
    split_ifs <;> omega
  · rw [ite_eq_right htj, getElem_blowupAt hne hj (by omega),
      dite_eq_right (by omega : ¬ (t + 1 < j)), dite_eq_right (by omega : ¬ (t + 1 = j))]
    split_ifs <;> simp only [Nat.add_sub_cancel] <;> omega

/-- Explicit `q`-sequence formula for an elementary blowup `blowupAt c j`: blowing up inserts
`zeroCFQSeq c j + zeroCFQSeq c (j + 1)` at index `j + 1` and shifts all subsequent entries by `1`.
-/
theorem zeroCFQSeq_blowupAt {c : List ℤ} (hne : c ≠ []) {j : ℕ} (hj : j ≤ c.length)
    {t : ℕ} (ht : t ≤ c.length + 2) :
    zeroCFQSeq (blowupAt c j) t =
      if t ≤ j then zeroCFQSeq c t
      else if t = j + 1 then zeroCFQSeq c j + zeroCFQSeq c (j + 1)
      else zeroCFQSeq c (t - 1) := by
  have hlen_up : (blowupAt c j).length = c.length + 1 := blowupAt_length hne hj
  have hj_lt : j < (blowupAt c j).length := by omega
  have hself : (blowupAt c j)[j]'hj_lt = 1 := blowupAt_getElem_self hne hj
  have hdn : ∀ u : ℕ, u ≤ c.length + 1 →
      zeroCFQSeq c u =
        if u ≤ j then zeroCFQSeq (blowupAt c j) u
        else zeroCFQSeq (blowupAt c j) (u + 1) := fun u hu ↦ by
    have h := zeroCFQSeq_blowdownAt (k := blowupAt c j) (i := j) hj_lt hself (j := u) (by omega)
    rwa [blowdownAt_blowupAt hne hj] at h
  by_cases hle : t ≤ j
  · have h := hdn t (by omega); rw [ite_eq_left hle] at h ⊢; exact h.symm
  · rw [ite_eq_right hle]
    by_cases heq : t = j + 1
    · rw [ite_eq_left heq]
      have hrec : zeroCFQSeq (blowupAt c j) (j + 2) =
          zeroCFQSeq (blowupAt c j) (j + 1) - zeroCFQSeq (blowupAt c j) j := by
        rw [zeroCFQSeq_add_two, getD_zero_eq_getElem hj_lt, hself, one_mul]
      have hj0 := hdn j (by omega)
      have hj1 := hdn (j + 1) (by omega)
      rw [ite_eq_left le_rfl] at hj0
      rw [ite_eq_right (by omega : ¬ (j + 1 ≤ j))] at hj1
      subst heq; linarith
    · have h := hdn (t - 1) (by omega)
      rw [ite_eq_right (by omega : ¬ (t - 1 ≤ j)), show t - 1 + 1 = t by omega] at h
      rw [ite_eq_right heq]; exact h.symm

/-- **Elementary blowups preserve `IsZeroContinuedFraction`**: for any zero continued fraction `c`
and any position `0 ≤ j ≤ c.length`, `blowupAt c j` is a zero continued fraction of length
`c.length + 1`. -/
theorem isZeroContinuedFraction_blowupAt {c : List ℤ} (hc : IsZeroContinuedFraction c)
    {j : ℕ} (hj : j ≤ c.length) :
    IsZeroContinuedFraction (blowupAt c j) := by
  obtain ⟨hlen, hlast, hpos⟩ := (isZeroContinuedFraction_iff_qSeq c).mp hc
  have hne : c ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlen_up : (blowupAt c j).length = c.length + 1 := blowupAt_length hne hj
  rw [isZeroContinuedFraction_iff_qSeq, hlen_up]
  refine ⟨by omega, ?_, ?_⟩
  · rw [zeroCFQSeq_blowupAt hne hj le_rfl, ite_eq_right (by omega), ite_eq_right (by omega)]
    simpa using hlast
  · intro t ht1 ht2
    rw [zeroCFQSeq_blowupAt hne hj (by omega)]
    split_ifs with h1 h2
    · exact hpos t ht1 (by omega)
    · by_cases hj0 : j = 0
      · subst hj0; simp
      · by_cases hjm : j = c.length
        · subst hjm
          rw [hlast, add_zero]
          exact hpos c.length hlen le_rfl
        · have hqj : 0 < zeroCFQSeq c j := hpos j (by omega) (by omega)
          have hqj1 : 0 < zeroCFQSeq c (j + 1) := hpos (j + 1) (by omega) (by omega)
          omega
    · exact hpos (t - 1) (by omega) (by omega)

/-! ### Part 3: Concrete Witnesses -/

/-- Concrete left-blowup witness: blowing up `[0]` at position `0` gives `[1, 1]`. -/
private theorem blowupAt_witness_zero : blowupAt [0] 0 = [1, 1] := by
  simp

/-- Concrete interior-blowup witness: blowing up `[1, 1]` at position `1` gives `[2, 1, 2]`. -/
private theorem blowupAt_witness_interior : blowupAt [1, 1] 1 = [2, 1, 2] := by
  rfl

/-- Exact partial evaluation witness: `evalMinusCF [2, 3, 1, 2] = some 1`. -/
private theorem evalMinusCF_witness : evalMinusCF [2, 3, 1, 2] = some 1 := by
  norm_num [evalMinusCF_cons_cons, evalMinusCF_singleton]

/-- Negative non-tautology witness: `[2, 3, 1, 2]` is not a zero continued fraction. -/
private theorem not_isZeroContinuedFraction_witness :
    ¬ IsZeroContinuedFraction [2, 3, 1, 2] := by
  intro h
  have heval : evalMinusCF [2, 3, 1, 2] = some 0 := h.2.1
  rw [evalMinusCF_witness] at heval
  norm_num at heval

end PaperLib.CyclicQuotient
