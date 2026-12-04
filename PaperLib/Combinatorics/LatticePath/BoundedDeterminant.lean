/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Enumerative.NoncrossingPartition.BoxedConvolution
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Bounded Monotone Height Sequences, Krattenthaler's Determinant, and Fuss–Catalan Enumeration

This module develops the enumerative combinatorics of integer and natural-number monotone height
sequences constrained by lower and upper boundary profiles:

* **Combinatorial integer binomials**: `Combinatorics.intBinom` (`0` outside `0 ≤ m ∧ 0 ≤ k`),
  boundary evaluations, integer Pascal's identity `Combinatorics.intBinom_add_one_add_one`, and the
  matrix row-step identity `Combinatorics.intBinom_row_step`.
* **Bounded monotone height sequences and Krattenthaler's determinant**:
  `Combinatorics.BoundedHeightSeq`, translation `Combinatorics.BoundedHeightSeq.shiftEquiv`,
  the path matrix `Combinatorics.boundedPathMatrix`, and Krattenthaler's determinant formula
  `Combinatorics.card_boundedHeightSeq_eq_det`.
* **Galois box reflection and block-staircase duality**: `Combinatorics.boxReflect`, threshold
  equivalence `Combinatorics.le_boxReflect_iff`, involutivity `Combinatorics.boxReflect_boxReflect`,
  and block-staircase transposition `Combinatorics.staircaseBoundedHeightSeqEquiv`.
* **Slope-bounded sequences and Fuss–Catalan enumeration**: `Combinatorics.SlopeBoundedSeq`, step
  recurrences, `Combinatorics.card_slopeBoundedSeq_eq_coeff_fussCatalanSeries_pow`,
  Raney closed identity `Combinatorics.mul_card_slopeBoundedSeq_eq_mul_choose`, and Fuss–Catalan
  specializations `Combinatorics.card_slopeBoundedSeq_self` and
  `Combinatorics.card_staircaseBoundedHeightSeq_one`.

## Main declarations

- `Combinatorics.intBinom`, `Combinatorics.intBinom_add_one_add_one`,
  `Combinatorics.intBinom_row_step`: combinatorial integer binomial coefficient and row-step Pascal
  relations.
- `Combinatorics.BoundedHeightSeq`, `Combinatorics.BoundedHeightSeq.shiftEquiv`,
  `Combinatorics.boundedPathMatrix`, `Combinatorics.card_boundedHeightSeq_eq_det`: bounded monotone
  height sequences and Krattenthaler's determinant formula.
- `Combinatorics.boxReflect`, `Combinatorics.le_boxReflect_iff`,
  `Combinatorics.boxReflect_le_iff`, `Combinatorics.boxReflect_boxReflect`,
  `Combinatorics.staircaseUpperBound`, `Combinatorics.staircaseBoundedHeightSeqEquiv`,
  `Combinatorics.card_staircaseBoundedHeightSeq_comm`: Galois box reflection and block-staircase
  duality.
- `Combinatorics.SlopeBoundedSeq`, `Combinatorics.SlopeBoundedSeq.toBoundedHeightSeqEquiv`,
  `Combinatorics.card_slopeBoundedSeq_zero`, `Combinatorics.card_slopeBoundedSeq_succ_zero`,
  `Combinatorics.card_slopeBoundedSeq_succ_succ`,
  `Combinatorics.card_slopeBoundedSeq_eq_coeff_fussCatalanSeries_pow`,
  `Combinatorics.mul_card_slopeBoundedSeq_eq_mul_choose`,
  `Combinatorics.card_slopeBoundedSeq_self`,
  `Combinatorics.staircaseBoundedHeightSeqOneEquiv`,
  `Combinatorics.card_staircaseBoundedHeightSeq_one`: slope-bounded Fuss–Catalan recurrences,
  generating series, and closed formulas.
-/

@[expose] public section

open scoped PowerSeries

namespace Combinatorics

/-! ### Combinatorial integer binomial coefficients -/

/-- Combinatorial integer binomial coefficient: `(m.toNat.choose k.toNat : ℤ)` when `0 ≤ m` and
`0 ≤ k`, and `0` otherwise. -/
def intBinom (m k : ℤ) : ℤ :=
  if 0 ≤ m ∧ 0 ≤ k then (m.toNat.choose k.toNat : ℤ) else 0

/-- Definitional formula for `Combinatorics.intBinom`. -/
theorem intBinom_def (m k : ℤ) :
    intBinom m k = if 0 ≤ m ∧ 0 ≤ k then (m.toNat.choose k.toNat : ℤ) else 0 := rfl

@[simp, grind =]
theorem intBinom_of_neg_left {m : ℤ} (hm : m < 0) (k : ℤ) : intBinom m k = 0 := by
  rw [intBinom_def]; split_ifs with h; · omega
  rfl

@[simp, grind =]
theorem intBinom_of_neg_right (m : ℤ) {k : ℤ} (hk : k < 0) : intBinom m k = 0 := by
  rw [intBinom_def]; split_ifs with h; · omega
  rfl

@[simp, grind =]
theorem intBinom_natCast_natCast (n k : ℕ) : intBinom n k = (n.choose k : ℤ) := by
  simp [intBinom_def]

@[simp, grind =]
theorem intBinom_zero_right_of_nonneg {m : ℤ} (hm : 0 ≤ m) : intBinom m 0 = 1 := by
  rw [intBinom_def]; split_ifs with h; · simp
  omega

@[simp, grind =]
theorem intBinom_one_right_of_nonneg {m : ℤ} (hm : 0 ≤ m) : intBinom m 1 = m := by
  rw [intBinom_def]; split_ifs with h; · simp [Int.toNat_of_nonneg hm]
  omega

/-- `intBinom m k` vanishes whenever `0 ≤ k` and `m < k`. -/
theorem intBinom_eq_zero_of_lt {m k : ℤ} (hk : 0 ≤ k) (hmk : m < k) : intBinom m k = 0 := by
  rw [intBinom_def]; split_ifs with h
  · exact Nat.cast_eq_zero.mpr (Nat.choose_eq_zero_of_lt (by omega))
  · rfl

private lemma intBinom_add_one_add_one_of_ne {m k : ℤ} (hne : ¬ (m = -1 ∧ k = -1)) :
    intBinom (m + 1) (k + 1) = intBinom m (k + 1) + intBinom m k := by
  by_cases hm : 0 ≤ m
  · by_cases hk : 0 ≤ k
    · lift m to ℕ using hm
      lift k to ℕ using hk
      rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; rfl,
          show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl,
          intBinom_natCast_natCast, intBinom_natCast_natCast, intBinom_natCast_natCast]
      push_cast [Nat.choose_succ_succ]
      ring
    · by_cases hk1 : k = -1
      · subst hk1
        simp [intBinom_zero_right_of_nonneg hm,
          intBinom_zero_right_of_nonneg (by omega : 0 ≤ m + 1)]
      · rw [intBinom_of_neg_right _ (by omega), intBinom_of_neg_right _ (by omega),
          intBinom_of_neg_right _ (by omega), add_zero]
  · by_cases hm1 : m = -1
    · subst hm1
      have hk_ne : k ≠ -1 := fun hk1 ↦ hne ⟨rfl, hk1⟩
      by_cases hk : 0 ≤ k
      · rw [show (-1 : ℤ) + 1 = 0 by ring, intBinom_eq_zero_of_lt (by omega) (by omega),
          intBinom_of_neg_left (by omega), intBinom_of_neg_left (by omega), add_zero]
      · rw [intBinom_of_neg_right _ (by omega), intBinom_of_neg_left (by omega),
          intBinom_of_neg_left (by omega), add_zero]
    · rw [intBinom_of_neg_left (by omega), intBinom_of_neg_left (by omega),
        intBinom_of_neg_left (by omega), add_zero]

/-- Integer Pascal recurrence for `intBinom` when `0 ≤ m` and `k ∈ ℤ` is arbitrary. -/
theorem intBinom_add_one_add_one {m : ℤ} (hm : 0 ≤ m) (k : ℤ) :
    intBinom (m + 1) (k + 1) = intBinom m (k + 1) + intBinom m k :=
  intBinom_add_one_add_one_of_ne (by omega)

/-- Row-step Pascal identity for entries of `boundedPathMatrix`: if `i.val + 1 = i1.val` and
`b j ≤ c` for all `j ≤ i1`, then the `(c + 1)`-entry in row `i` splits as the sum of the `c`-entries
in rows `i` and `i1` across every column `j : Fin m`. -/
theorem intBinom_row_step {m : ℕ} (b : Fin m → ℤ) (c : ℤ) {i i1 : Fin m}
    (hi : i.val + 1 = i1.val) (hb : ∀ j : Fin m, j ≤ i1 → b j ≤ c) (j : Fin m) :
    intBinom ((c + 1) - b j + 1) ((j : ℤ) - (i : ℤ) + 1) =
      intBinom (c - b j + 1) ((j : ℤ) - (i : ℤ) + 1) +
        intBinom (c - b j + 1) ((j : ℤ) - (i1 : ℤ) + 1) := by
  have h1 : (c + 1) - b j + 1 = (c - b j + 1) + 1 := by ring
  have h2 : (j : ℤ) - (i : ℤ) + 1 = ((j : ℤ) - (i1 : ℤ) + 1) + 1 := by omega
  rw [h1, h2]
  refine intBinom_add_one_add_one_of_ne fun ⟨hm_eq, hk_eq⟩ ↦ ?_
  have hbc : b j ≤ c := hb j (Fin.le_def.mpr (by omega))
  omega

/-! ### Bounded monotone height sequences and Krattenthaler's determinant -/

/-- A **bounded monotone height sequence** of length `m` between lower bounds `b` and upper bounds
`a`: a weakly increasing tuple `y : Fin m → ℤ` satisfying `b i ≤ y i ≤ a i` for all `i : Fin m`. -/
@[ext]
structure BoundedHeightSeq {m : ℕ} (a b : Fin m → ℤ) : Type where
  /-- Underlying integer height tuple. -/
  val : Fin m → ℤ
  /-- Weak monotonicity `i ≤ j → val i ≤ val j`. -/
  mono : Monotone val
  /-- Pointwise lower bound `b i ≤ val i`. -/
  lower : ∀ i : Fin m, b i ≤ val i
  /-- Pointwise upper bound `val i ≤ a i`. -/
  upper : ∀ i : Fin m, val i ≤ a i

namespace BoundedHeightSeq

/-- Coercion of a `BoundedHeightSeq` to its underlying function `Fin m → ℤ`. -/
instance instCoeFun {m : ℕ} (a b : Fin m → ℤ) :
    CoeFun (BoundedHeightSeq a b) (fun _ ↦ Fin m → ℤ) :=
  ⟨BoundedHeightSeq.val⟩

/-- Decidable equality on `BoundedHeightSeq a b` induced by `BoundedHeightSeq.val`. -/
instance instDecidableEq {m : ℕ} (a b : Fin m → ℤ) : DecidableEq (BoundedHeightSeq a b) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) BoundedHeightSeq.ext_iff.symm

/-- Computable `Fintype` instance on `BoundedHeightSeq a b` via filtering `Fintype.piFinset` of the
closed integer intervals `Finset.Icc (b i) (a i)`. -/
instance instFintype {m : ℕ} (a b : Fin m → ℤ) : Fintype (BoundedHeightSeq a b) where
  elems := ((Fintype.piFinset fun i ↦ Finset.Icc (b i) (a i)).filter Monotone).attach.map
    ⟨fun ⟨y, hy⟩ ↦
      have hy' := Finset.mem_filter.mp hy
      have hbox := Fintype.mem_piFinset.mp hy'.1
      ⟨y, hy'.2, fun i ↦ (Finset.mem_Icc.mp (hbox i)).1,
        fun i ↦ (Finset.mem_Icc.mp (hbox i)).2⟩,
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (congrArg BoundedHeightSeq.val h)⟩
  complete y := by
    simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨y.val, Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ⟨y.lower i, y.upper i⟩, y.mono⟩, rfl⟩

/-- Uniform vertical translation of a bounded monotone height sequence by `c : ℤ`. -/
def shift {m : ℕ} {a b : Fin m → ℤ} (c : ℤ) (y : BoundedHeightSeq a b) :
    BoundedHeightSeq (fun i ↦ a i + c) (fun i ↦ b i + c) where
  val i := y i + c
  mono _ _ hij := add_le_add (y.mono hij) le_rfl
  lower i := add_le_add (y.lower i) le_rfl
  upper i := add_le_add (y.upper i) le_rfl

@[simp, grind =]
theorem shift_apply {m : ℕ} {a b : Fin m → ℤ} (c : ℤ) (y : BoundedHeightSeq a b) (i : Fin m) :
    y.shift c i = y i + c := rfl

/-- Equivalence of bounded monotone height sequences induced by uniform shift by `c : ℤ`. -/
def shiftEquiv {m : ℕ} (a b : Fin m → ℤ) (c : ℤ) :
    BoundedHeightSeq a b ≃ BoundedHeightSeq (fun i ↦ a i + c) (fun i ↦ b i + c) where
  toFun := shift c
  invFun z :=
    { val := fun i ↦ z i - c
      mono := fun _ _ hij ↦ sub_le_sub_right (z.mono hij) c
      lower := fun i ↦ le_sub_iff_add_le.mpr (z.lower i)
      upper := fun i ↦ sub_le_iff_le_add.mpr (z.upper i) }
  left_inv y := by ext i; exact add_sub_cancel_right (y i) c
  right_inv z := by ext i; exact sub_add_cancel (z i) c

@[simp, grind =]
theorem shiftEquiv_apply {m : ℕ} (a b : Fin m → ℤ) (c : ℤ) (y : BoundedHeightSeq a b)
    (i : Fin m) :
    shiftEquiv a b c y i = y i + c := rfl

@[simp, grind =]
theorem shiftEquiv_symm_apply {m : ℕ} (a b : Fin m → ℤ) (c : ℤ)
    (z : BoundedHeightSeq (fun i ↦ a i + c) (fun i ↦ b i + c)) (i : Fin m) :
    (shiftEquiv a b c).symm z i = z i - c := rfl

end BoundedHeightSeq

/-- The `m × m` integer matrix `M(a, b)_{i, j} = intBinom (a i - b j + 1) (j - i + 1)` governing
Krattenthaler's determinant formula for `BoundedHeightSeq a b`. -/
def boundedPathMatrix {m : ℕ} (a b : Fin m → ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j ↦ intBinom (a i - b j + 1) ((j : ℤ) - (i : ℤ) + 1)

/-- Definitional formula for `Combinatorics.boundedPathMatrix`. -/
theorem boundedPathMatrix_def {m : ℕ} (a b : Fin m → ℤ) :
    boundedPathMatrix a b =
      Matrix.of fun i j ↦ intBinom (a i - b j + 1) ((j : ℤ) - (i : ℤ) + 1) := rfl

@[simp, grind =]
theorem boundedPathMatrix_apply {m : ℕ} (a b : Fin m → ℤ) (i j : Fin m) :
    boundedPathMatrix a b i j = intBinom (a i - b j + 1) ((j : ℤ) - (i : ℤ) + 1) := rfl

section KrattenthalerHelpers

private def topLastEquiv {n : ℕ} {a b : Fin (n + 1) → ℤ} (ha : Monotone a)
    (hba : b (Fin.last n) ≤ a (Fin.last n)) :
    {y : BoundedHeightSeq a b // y (Fin.last n) = a (Fin.last n)} ≃
      BoundedHeightSeq (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) where
  toFun y :=
    { val := y.1.val ∘ Fin.castSucc
      mono := fun _ _ hij ↦ y.1.mono (Fin.castSucc_le_castSucc_iff.mpr hij)
      lower := fun i ↦ y.1.lower i.castSucc
      upper := fun i ↦ y.1.upper i.castSucc }
  invFun z :=
    ⟨{ val := Fin.snoc z.val (a (Fin.last n))
       mono := by
         intro i j
         refine Fin.lastCases ?_ (fun j' ↦ ?_) j
         · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
           · intro _; simp
           · intro _; simp only [Fin.snoc_last, Fin.snoc_castSucc]
             exact (z.upper i').trans (ha (Fin.le_last i'.castSucc))
         · intro hij
           have hi_lt : i < Fin.last n := lt_of_le_of_lt hij j'.castSucc_lt_last
           obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last hi_lt.ne
           simp only [Fin.snoc_castSucc]
           exact z.mono (Fin.castSucc_le_castSucc_iff.mp hij)
       lower := fun i ↦ Fin.lastCases (by simpa using hba) (fun i' ↦ by simpa using z.lower i') i
       upper := fun i ↦ Fin.lastCases (by simp) (fun i' ↦ by simpa using z.upper i') i },
     by simp⟩
  left_inv y := by
    ext i; exact Fin.lastCases (by simpa using y.2.symm) (fun _ ↦ by simp) i
  right_inv z := by ext i; simp

private def neTopLastEquiv {n : ℕ} {a b : Fin (n + 1) → ℤ} (c : ℤ)
    (hc : a (Fin.last n) = c + 1) :
    {y : BoundedHeightSeq a b // y (Fin.last n) ≠ a (Fin.last n)} ≃
      BoundedHeightSeq (fun i ↦ min (a i) c) b where
  toFun y :=
    have hlast_le : y.1 (Fin.last n) ≤ c := by
      have := y.1.upper (Fin.last n); have := y.2; omega
    { val := y.1.val
      mono := y.1.mono
      lower := y.1.lower
      upper := fun i ↦ le_min (y.1.upper i) ((y.1.mono (Fin.le_last i)).trans hlast_le) }
  invFun z :=
    ⟨{ val := z.val
       mono := z.mono
       lower := z.lower
       upper := fun i ↦ (z.upper i).trans (min_le_left _ _) },
     by dsimp only; have := (z.upper (Fin.last n)).trans (min_le_right _ _); omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma submatrix_castSucc_boundedPathMatrix {n : ℕ} (a b : Fin (n + 1) → ℤ) :
    (boundedPathMatrix a b).submatrix Fin.castSucc Fin.castSucc =
      boundedPathMatrix (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) := by ext i j; simp

private lemma det_boundedPathMatrix_of_last_eq {n : ℕ} (a b : Fin (n + 1) → ℤ)
    (ha : Monotone a) (hab : a (Fin.last n) = b (Fin.last n)) :
    (boundedPathMatrix a b).det =
      (boundedPathMatrix (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)).det := by
  rw [Matrix.det_succ_column (boundedPathMatrix a b) (Fin.last n)]
  rw [Finset.sum_eq_single (Fin.last n)]
  · have hpow : (-1 : ℤ) ^ ((Fin.last n : ℕ) + (Fin.last n : ℕ)) = 1 :=
      Even.neg_one_pow ⟨n, rfl⟩
    have hentry : boundedPathMatrix a b (Fin.last n) (Fin.last n) = 1 := by
      simp [hab]
    rw [hpow, hentry, one_mul, one_mul, Fin.succAbove_last, submatrix_castSucc_boundedPathMatrix]
  · intro i _ hi_ne
    have hi_lt : i.val < n := Fin.val_lt_last hi_ne
    have hai : a i ≤ b (Fin.last n) := hab ▸ ha (Fin.le_last i)
    have hzero : boundedPathMatrix a b i (Fin.last n) = 0 := by
      rw [boundedPathMatrix_apply, Fin.val_last]
      exact intBinom_eq_zero_of_lt (by omega) (by omega)
    rw [hzero, mul_zero, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ (Fin.last n)) hmem

private lemma det_boundedPathMatrix_split_last {n : ℕ} (a b : Fin (n + 1) → ℤ) (c : ℤ)
    (hc : a (Fin.last n) = c + 1) (hbc : ∀ j : Fin (n + 1), b j ≤ c) :
    (boundedPathMatrix a b).det =
      (boundedPathMatrix (Function.update a (Fin.last n) c) b).det +
        (boundedPathMatrix (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)).det := by
  let M := boundedPathMatrix a b
  let M' := boundedPathMatrix (Function.update a (Fin.last n) c) b
  have hrow : M (Fin.last n) = M' (Fin.last n) + Pi.single (Fin.last n) 1 := by
    ext j
    simp only [M, M', Pi.add_apply, boundedPathMatrix_apply, Function.update_self, Fin.val_last]
    by_cases hj : j = Fin.last n
    · subst hj
      have hb_le := hbc (Fin.last n)
      simp only [Fin.val_last, Pi.single_eq_same, sub_self, zero_add]
      rw [intBinom_one_right_of_nonneg (by omega), intBinom_one_right_of_nonneg (by omega)]
      omega
    · have hj_lt : j.val < n := Fin.val_lt_last hj
      rw [Pi.single_eq_of_ne hj, add_zero]
      by_cases hj1 : j.val + 1 = n
      · have hk0 : (j : ℤ) - (n : ℤ) + 1 = 0 := by omega
        have hb_le := hbc j
        rw [hk0, intBinom_zero_right_of_nonneg (by omega),
          intBinom_zero_right_of_nonneg (by omega)]
      · have hk_neg : (j : ℤ) - (n : ℤ) + 1 < 0 := by omega
        rw [intBinom_of_neg_right _ hk_neg, intBinom_of_neg_right _ hk_neg]
  have hM_eq : M = M.updateRow (Fin.last n) (M' (Fin.last n) + Pi.single (Fin.last n) 1) := by
    rw [← hrow, Matrix.updateRow_eq_self]
  have hM'_eq : M.updateRow (Fin.last n) (M' (Fin.last n)) = M' := by
    ext i j
    by_cases hi : i = Fin.last n
    · subst hi; simp
    · simp [M, M', hi]
  have hUnit : (M.updateRow (Fin.last n) (Pi.single (Fin.last n) 1)).det =
      (boundedPathMatrix (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)).det := by
    rw [Matrix.det_succ_row _ (Fin.last n), Finset.sum_eq_single (Fin.last n)]
    · have hpow : (-1 : ℤ) ^ ((Fin.last n : ℕ) + (Fin.last n : ℕ)) = 1 :=
        Even.neg_one_pow ⟨n, rfl⟩
      rw [hpow, one_mul, Matrix.updateRow_self, Pi.single_eq_same, one_mul, Fin.succAbove_last]
      have hsub : (M.updateRow (Fin.last n) (Pi.single (Fin.last n) 1)).submatrix
          Fin.castSucc Fin.castSucc = M.submatrix Fin.castSucc Fin.castSucc := by
        ext i j; simp
      rw [hsub, submatrix_castSucc_boundedPathMatrix]
    · intro j _ hj_ne
      rw [Matrix.updateRow_self, Pi.single_eq_of_ne hj_ne, mul_zero, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ (Fin.last n)) hmem
  change M.det = M'.det + _
  rw [hM_eq, Matrix.det_updateRow_add, hM'_eq, hUnit]

private def capAbove {m : ℕ} (a : Fin m → ℤ) (c : ℤ) (k : ℕ) : Fin m → ℤ :=
  fun i ↦ if k ≤ i.val then min (a i) c else a i

private lemma det_boundedPathMatrix_capAbove_step {n : ℕ} (a b : Fin (n + 1) → ℤ) (c : ℤ)
    (ha : Monotone a) (hc : a (Fin.last n) = c + 1) (hbc : ∀ j : Fin (n + 1), b j ≤ c)
    {k : ℕ} (hk : k < n) :
    (boundedPathMatrix (capAbove a c (k + 1)) b).det =
      (boundedPathMatrix (capAbove a c k) b).det := by
  let i0 : Fin (n + 1) := ⟨k, by omega⟩
  let i1 : Fin (n + 1) := ⟨k + 1, by omega⟩
  by_cases ha_le : a i0 ≤ c
  · have hcap_eq : capAbove a c (k + 1) = capAbove a c k := by
      ext r; simp only [capAbove]
      by_cases hr : r.val = k
      · have hr' : r = i0 := Fin.ext hr; subst hr'; simp [i0, min_eq_left ha_le]
      · split_ifs <;> omega
    rw [hcap_eq]
  · have hai0 : a i0 = c + 1 := by
      have := hc ▸ ha (Fin.le_last i0); omega
    have hai1 : a i1 = c + 1 := by
      have : a i0 ≤ a i1 := ha (Fin.le_def.mpr (by simp [i0, i1]))
      have := hc ▸ ha (Fin.le_last i1); omega
    let Mk := boundedPathMatrix (capAbove a c k) b
    have hupd : boundedPathMatrix (capAbove a c (k + 1)) b =
        Mk.updateRow i0 (Mk i0 + Mk i1) := by
      ext r j; by_cases hr : r = i0
      · subst hr
        simp only [Matrix.updateRow_self, Pi.add_apply, Mk, boundedPathMatrix_apply, capAbove]
        have hk0 : i0.val = k := rfl
        have hk1 : i1.val = k + 1 := rfl
        have h1 : ¬ (k + 1 ≤ i0.val) := by omega
        have h2 : k ≤ i0.val := by omega
        have h3 : k ≤ i1.val := by omega
        simp only [h1, h2, h3, ↓reduceIte, hai0, hai1, min_eq_right (by omega : c ≤ c + 1)]
        exact intBinom_row_step b c (i := i0) (i1 := i1) rfl (fun j _ ↦ hbc j) j
      · have hr_val : r.val ≠ k := fun hv ↦ hr (Fin.ext hv)
        simp only [Matrix.updateRow_ne hr, Mk, boundedPathMatrix_apply, capAbove]
        have hiff : (k + 1 ≤ r.val) ↔ (k ≤ r.val) := by omega
        simp [hiff]
    rw [hupd]
    exact Matrix.det_updateRow_add_self Mk (by simp [Fin.ext_iff, i0, i1])

private lemma det_boundedPathMatrix_update_last_eq_min {n : ℕ} (a b : Fin (n + 1) → ℤ) (c : ℤ)
    (ha : Monotone a) (hc : a (Fin.last n) = c + 1) (hbc : ∀ j : Fin (n + 1), b j ≤ c) :
    (boundedPathMatrix (Function.update a (Fin.last n) c) b).det =
      (boundedPathMatrix (fun i ↦ min (a i) c) b).det := by
  have hstep_all : ∀ k ≤ n, (boundedPathMatrix (capAbove a c k) b).det =
      (boundedPathMatrix (capAbove a c 0) b).det := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
      rw [det_boundedPathMatrix_capAbove_step a b c ha hc hbc (by omega), ih (by omega)]
  have hcap_n : capAbove a c n = Function.update a (Fin.last n) c := by
    ext i; simp only [capAbove]; by_cases hi : i = Fin.last n
    · subst hi; simp [hc]
    · have hi_lt : i.val < n := Fin.val_lt_last hi
      have hn_not : ¬ (n ≤ i.val) := by omega
      simp [hn_not, Function.update_of_ne hi]
  have hcap_0 : capAbove a c 0 = fun i ↦ min (a i) c := by ext i; simp [capAbove]
  rw [← hcap_n, ← hcap_0]
  exact hstep_all n le_rfl

end KrattenthalerHelpers

/-- **Krattenthaler's Bounded-Height Determinant Theorem**: for weakly increasing integer profiles
`a, b : Fin m → ℤ` satisfying `b i ≤ a i` for all `i : Fin m`, the number of bounded monotone
height sequences `BoundedHeightSeq a b` equals `(boundedPathMatrix a b).det`. -/
theorem card_boundedHeightSeq_eq_det {m : ℕ} (a b : Fin m → ℤ)
    (ha : Monotone a) (hb : Monotone b) (hba : ∀ i, b i ≤ a i) :
    (Fintype.card (BoundedHeightSeq a b) : ℤ) = (boundedPathMatrix a b).det := by
  induction m with
  | zero =>
    have huniq : Unique (BoundedHeightSeq a b) :=
      ⟨⟨⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩,
       fun y ↦ BoundedHeightSeq.ext (funext fun i ↦ i.elim0)⟩
    rw [Fintype.card_unique, Nat.cast_one, Matrix.det_fin_zero]
  | succ n ihm =>
    suffices hstrong : ∀ (d : ℕ) (a : Fin (n + 1) → ℤ),
        Monotone a → (∀ i, b i ≤ a i) →
        (a (Fin.last n) - b (Fin.last n)).toNat = d →
        (Fintype.card (BoundedHeightSeq a b) : ℤ) = (boundedPathMatrix a b).det from
      hstrong _ a ha hba rfl
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ihd =>
      intro a ha hba hd
      have hdiff_nonneg : 0 ≤ a (Fin.last n) - b (Fin.last n) := sub_nonneg.mpr (hba (Fin.last n))
      by_cases hd0 : d = 0
      · subst hd0
        have hab_last : a (Fin.last n) = b (Fin.last n) := by omega
        have heq_all : ∀ y : BoundedHeightSeq a b, y (Fin.last n) = a (Fin.last n) := fun y ↦
          le_antisymm (y.upper (Fin.last n)) (hab_last ▸ y.lower (Fin.last n))
        have hequiv : BoundedHeightSeq a b ≃
            BoundedHeightSeq (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) :=
          (Equiv.subtypeUnivEquiv heq_all).symm.trans (topLastEquiv ha (hba (Fin.last n)))
        rw [Fintype.card_congr hequiv, det_boundedPathMatrix_of_last_eq a b ha hab_last]
        exact ihm (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)
          (fun _ _ hij ↦ ha (Fin.castSucc_le_castSucc_iff.mpr hij))
          (fun _ _ hij ↦ hb (Fin.castSucc_le_castSucc_iff.mpr hij))
          (fun i ↦ hba i.castSucc)
      · let c : ℤ := a (Fin.last n) - 1
        have hc : a (Fin.last n) = c + 1 := by omega
        have hbc : ∀ j : Fin (n + 1), b j ≤ c := fun j ↦ by
          have hbj : b j ≤ b (Fin.last n) := hb (Fin.le_last j)
          omega
        let a' : Fin (n + 1) → ℤ := fun i ↦ min (a i) c
        have ha'_mono : Monotone a' := fun _ _ hij ↦ min_le_min_right c (ha hij)
        have hba' : ∀ i, b i ≤ a' i := fun i ↦ le_min (hba i) (hbc i)
        have hd' : (a' (Fin.last n) - b (Fin.last n)).toNat = d - 1 := by
          have ha'_last : a' (Fin.last n) = c := by simp [a', hc]
          omega
        have hcard_split : Fintype.card (BoundedHeightSeq a b) =
            Fintype.card (BoundedHeightSeq (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)) +
              Fintype.card (BoundedHeightSeq a' b) := by
          rw [← Fintype.card_sum]
          refine Fintype.card_congr ((Equiv.sumCompl
            (fun y : BoundedHeightSeq a b ↦ y (Fin.last n) = a (Fin.last n))).symm.trans ?_)
          exact Equiv.sumCongr (topLastEquiv ha (hba (Fin.last n))) (neTopLastEquiv c hc)
        rw [hcard_split, Nat.cast_add, det_boundedPathMatrix_split_last a b c hc hbc,
          det_boundedPathMatrix_update_last_eq_min a b c ha hc hbc]
        rw [ihm (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)
              (fun _ _ hij ↦ ha (Fin.castSucc_le_castSucc_iff.mpr hij))
              (fun _ _ hij ↦ hb (Fin.castSucc_le_castSucc_iff.mpr hij))
              (fun i ↦ hba i.castSucc),
            ihd (d - 1) (by omega) a' ha'_mono hba' hd', add_comm]

/-! ### Galois box reflection and block-staircase duality -/

/-- **Box reflection** of a height tuple `y : Fin A → ℕ` inside an `A × B` rectangle: for each
`j : Fin B`, `boxReflect A B y j` counts indices `i : Fin A` with `B - j.val ≤ y i`. -/
def boxReflect (A B : ℕ) (y : Fin A → ℕ) : Fin B → ℕ :=
  fun j ↦ (Finset.univ.filter fun i : Fin A ↦ B - j.val ≤ y i).card

/-- Definitional formula for `Combinatorics.boxReflect`. -/
theorem boxReflect_def (A B : ℕ) (y : Fin A → ℕ) :
    boxReflect A B y = fun j ↦ (Finset.univ.filter fun i : Fin A ↦ B - j.val ≤ y i).card := rfl

theorem boxReflect_apply (A B : ℕ) (y : Fin A → ℕ) (j : Fin B) :
    boxReflect A B y j = (Finset.univ.filter fun i : Fin A ↦ B - j.val ≤ y i).card := rfl

/-- `boxReflect A B y` is always weakly increasing on `Fin B`. -/
theorem boxReflect_mono (A B : ℕ) (y : Fin A → ℕ) : Monotone (boxReflect A B y) := by
  intro j₁ j₂ hj; rw [boxReflect_apply, boxReflect_apply]
  refine Finset.card_le_card fun i hi ↦ ?_
  have := (Finset.mem_filter.mp hi).2; have := Fin.le_def.mp hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩

/-- Every entry of `boxReflect A B y` is bounded above by `A`. -/
theorem boxReflect_le (A B : ℕ) (y : Fin A → ℕ) (j : Fin B) : boxReflect A B y j ≤ A :=
  (Finset.card_filter_le _ _).trans (by simp)

private lemma card_filter_ge_fin {A : ℕ} (i : Fin A) :
    (Finset.univ.filter fun k : Fin A ↦ i ≤ k).card = A - i.val := by
  rw [← Nat.card_Ico i.val A]
  refine Finset.card_bij (fun k _ ↦ k.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
  · intro k hk; exact Finset.mem_Ico.mpr ⟨Fin.le_def.mp (Finset.mem_filter.mp hk).2, k.isLt⟩
  · intro m hm; rcases Finset.mem_Ico.mp hm with ⟨him, hmA⟩
    exact ⟨⟨m, hmA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr him⟩, rfl⟩

private lemma card_filter_gt_fin {A : ℕ} (i : Fin A) :
    (Finset.univ.filter fun k : Fin A ↦ i < k).card = A - 1 - i.val := by
  have hsub : A - (i.val + 1) = A - 1 - i.val := by omega
  rw [← hsub, ← Nat.card_Ico (i.val + 1) A]
  refine Finset.card_bij (fun k _ ↦ k.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
  · intro k hk; exact Finset.mem_Ico.mpr ⟨Fin.lt_def.mp (Finset.mem_filter.mp hk).2, k.isLt⟩
  · intro m hm; rcases Finset.mem_Ico.mp hm with ⟨him, hmA⟩
    exact ⟨⟨m, hmA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr him⟩, rfl⟩

/-- **Galois threshold correspondence for `boxReflect`**: for any weakly increasing sequence
`y : Fin A → ℕ`, `A - i.val ≤ boxReflect A B y j ↔ B - j.val ≤ y i`. -/
theorem le_boxReflect_iff {A B : ℕ} {y : Fin A → ℕ} (hy : Monotone y) (i : Fin A) (j : Fin B) :
    A - i.val ≤ boxReflect A B y j ↔ B - j.val ≤ y i := by
  constructor
  · intro hle; by_contra hnot
    have hsub : (Finset.univ.filter fun k : Fin A ↦ B - j.val ≤ y k) ⊆
        (Finset.univ.filter fun k : Fin A ↦ i < k) := fun k hk ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_not_ge fun hki ↦ hnot (((Finset.mem_filter.mp hk).2).trans (hy hki))⟩
    have hcard := (Finset.card_le_card hsub).trans_eq (card_filter_gt_fin i)
    rw [← boxReflect_apply] at hcard; have := i.isLt; omega
  · intro hle; rw [boxReflect_apply, ← card_filter_ge_fin i]
    exact Finset.card_le_card fun k hk ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle.trans (hy (Finset.mem_filter.mp hk).2)⟩

/-- Upper-bound Galois dual of `le_boxReflect_iff`: for weakly increasing `y : Fin A → ℕ`,
`boxReflect A B y j ≤ A - 1 - i.val ↔ y i ≤ B - 1 - j.val`. -/
theorem boxReflect_le_iff {A B : ℕ} {y : Fin A → ℕ} (hy : Monotone y) (i : Fin A) (j : Fin B) :
    boxReflect A B y j ≤ A - 1 - i.val ↔ y i ≤ B - 1 - j.val := by
  have := i.isLt; have := j.isLt; have := (le_boxReflect_iff hy i j).not; omega

/-- **Box-reflection involution**: on weakly increasing sequences `y : Fin A → ℕ` bounded above by
`B`, applying `boxReflect` twice recovers `y`. -/
@[simp, grind =]
theorem boxReflect_boxReflect {A B : ℕ} {y : Fin A → ℕ} (hy : Monotone y) (hB : ∀ i, y i ≤ B) :
    boxReflect B A (boxReflect A B y) = y := by
  ext i; rw [boxReflect_apply, Finset.filter_congr fun j _ ↦ le_boxReflect_iff hy i j]
  refine (Finset.card_bij (s := Finset.univ.filter fun j : Fin B ↦ B - j.val ≤ y i)
      (t := Finset.Ico 1 (y i + 1)) (fun j _ ↦ B - j.val) ?_ ?_ ?_).trans (by simp)
  · intro j hj; have := (Finset.mem_filter.mp hj).2; have := j.isLt
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro j₁ _ j₂ _ h; have := j₁.isLt; have := j₂.isLt; exact Fin.ext (by omega)
  · intro m hm; rcases Finset.mem_Ico.mp hm with ⟨hm1, hmy⟩
    have hmB : m ≤ B := (Nat.lt_succ_iff.mp hmy).trans (hB i)
    refine ⟨⟨B - m, by omega⟩, ?_, Nat.sub_sub_self hmB⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩

/-- Block-staircase upper bound `σ_{p, t, u}(i) = ((i / t + 1) * u : ℤ)` on `Fin (p * t)`. -/
def staircaseUpperBound (p t u : ℕ) (i : Fin (p * t)) : ℤ := (((i.val / t + 1) * u : ℕ) : ℤ)

/-- Definitional formula for `Combinatorics.staircaseUpperBound`. -/
theorem staircaseUpperBound_def (p t u : ℕ) (i : Fin (p * t)) :
    staircaseUpperBound p t u i = (((i.val / t + 1) * u : ℕ) : ℤ) := rfl

@[simp, grind =]
theorem staircaseUpperBound_apply (p t u : ℕ) (i : Fin (p * t)) :
    staircaseUpperBound p t u i = (((i.val / t + 1) * u : ℕ) : ℤ) := rfl

/-- `staircaseUpperBound p t u` is weakly increasing. -/
theorem staircaseUpperBound_mono (p t u : ℕ) : Monotone (staircaseUpperBound p t u) := by
  intro i₁ i₂ hij
  simp only [staircaseUpperBound_apply, Nat.cast_le]
  exact Nat.mul_le_mul_right u (Nat.succ_le_succ (Nat.div_le_div_right (Fin.le_def.mp hij)))

/-- Box-reflection map sending a block-staircase bounded monotone sequence in
`BoundedHeightSeq (staircaseUpperBound p t u) 0` to `BoundedHeightSeq (staircaseUpperBound p u t) 0`
for `0 < t` and `0 < u`. -/
def staircaseReflect (p : ℕ) {t u : ℕ} (ht : 0 < t) (hu : 0 < u)
    (y : BoundedHeightSeq (staircaseUpperBound p t u) 0) :
    BoundedHeightSeq (staircaseUpperBound p u t) 0 :=
  let yn : Fin (p * t) → ℕ := fun i ↦ (y i).toNat
  have hyn_mono : Monotone yn := fun _ _ hij ↦ Int.toNat_le_toNat (y.mono hij)
  have hyn_step : ∀ i : Fin (p * t), yn i ≤ (i.val / t + 1) * u := fun i ↦
    Int.toNat_le.mpr (y.upper i)
  { val := fun j ↦ (boxReflect (p * t) (p * u) yn j : ℤ)
    mono := fun _ _ hj ↦ Nat.cast_le.mpr (boxReflect_mono (p * t) (p * u) yn hj)
    lower := fun _ ↦ Nat.cast_nonneg _
    upper := fun j ↦ by
      rw [staircaseUpperBound_apply, Nat.cast_le]
      let q := j.val / u
      have hq_lt : q < p := (Nat.div_lt_iff_lt_mul hu).mpr j.isLt
      by_cases hqp : q + 1 = p
      · calc
          boxReflect (p * t) (p * u) yn j ≤ p * t := boxReflect_le _ _ yn j
          _ = (q + 1) * t := by rw [hqp]
      · have hq1_lt : q + 1 < p := by omega
        let k := p - 2 - q
        have hkp : k + 1 + (q + 1) = p := by omega
        let iv := (t - 1) + k * t
        have hiv_sum : iv + (q + 1) * t + 1 = p * t := by
          have ht1 : (t - 1) + 1 = t := by omega
          calc
            (t - 1) + k * t + (q + 1) * t + 1 = ((t - 1) + 1) + k * t + (q + 1) * t := by ring
            _ = t + k * t + (q + 1) * t := by rw [ht1]
            _ = (k + 1 + (q + 1)) * t := by ring
            _ = p * t := by rw [hkp]
        have hiv_lt : iv < p * t := by omega
        let i : Fin (p * t) := ⟨iv, hiv_lt⟩
        have hiv_div : iv / t = k := by
          rw [Nat.add_mul_div_right (t - 1) k ht, Nat.div_eq_of_lt (by omega : t - 1 < t),
            zero_add]
        have hyi_le : yn i ≤ (k + 1) * u := by
          simpa [i, hiv_div] using hyn_step i
        have hj_lt_qu : j.val < (q + 1) * u :=
          calc
            j.val = u * q + j.val % u := (Nat.div_add_mod j.val u).symm
            _ < u * q + u := Nat.add_lt_add_left (Nat.mod_lt j.val hu) _
            _ = (q + 1) * u := by ring
        have hku_pu : (k + 1) * u + (q + 1) * u = p * u := by
          calc
            (k + 1) * u + (q + 1) * u = (k + 1 + (q + 1)) * u := by ring
            _ = p * u := by rw [hkp]
        have hyi_bound : yn i ≤ p * u - 1 - j.val := by omega
        have hrefl := (boxReflect_le_iff hyn_mono i j).mpr hyi_bound
        have hA_sub : p * t - 1 - iv = (q + 1) * t := by omega
        simpa [i, hA_sub] using hrefl }

/-- `staircaseReflect` is involutive upon swapping `(t, u)`. -/
@[simp, grind =]
theorem staircaseReflect_involutive (p : ℕ) {t u : ℕ} (ht : 0 < t) (hu : 0 < u)
    (y : BoundedHeightSeq (staircaseUpperBound p t u) 0) :
    staircaseReflect p hu ht (staircaseReflect p ht hu y) = y := by
  let yn : Fin (p * t) → ℕ := fun i ↦ (y i).toNat
  have hyn_coe : ∀ i, (yn i : ℤ) = y i := fun i ↦ Int.toNat_of_nonneg (y.lower i)
  have hyn_mono : Monotone yn := fun _ _ hij ↦ Int.toNat_le_toNat (y.mono hij)
  have hyn_B : ∀ i : Fin (p * t), yn i ≤ p * u := fun i ↦ by
    have hup : yn i ≤ (i.val / t + 1) * u := Int.toNat_le.mpr (y.upper i)
    have hdiv : i.val / t < p := (Nat.div_lt_iff_lt_mul ht).mpr i.isLt
    exact hup.trans (Nat.mul_le_mul_right u (by omega))
  ext i
  change (boxReflect (p * u) (p * t)
    (fun j ↦ ((boxReflect (p * t) (p * u) yn j : ℤ)).toNat) i : ℤ) = y i
  have htoNat : (fun j ↦ ((boxReflect (p * t) (p * u) yn j : ℤ)).toNat) =
      boxReflect (p * t) (p * u) yn := by
    ext j; exact Int.toNat_natCast _
  rw [htoNat, boxReflect_boxReflect hyn_mono hyn_B, hyn_coe]

/-- **Block-staircase box-reflection equivalence**: when `0 < t` and `0 < u`, `boxReflect`
identifies `BoundedHeightSeq (staircaseUpperBound p t u) 0` bijectively with
`BoundedHeightSeq (staircaseUpperBound p u t) 0`. -/
def staircaseBoundedHeightSeqEquiv (p : ℕ) {t u : ℕ} (ht : 0 < t) (hu : 0 < u) :
    BoundedHeightSeq (staircaseUpperBound p t u) 0 ≃
      BoundedHeightSeq (staircaseUpperBound p u t) 0 where
  toFun := staircaseReflect p ht hu
  invFun := staircaseReflect p hu ht
  left_inv := staircaseReflect_involutive p ht hu
  right_inv := staircaseReflect_involutive p hu ht

/-- Symmetry in `(t, u)` of the cardinality of block-staircase bounded monotone sequences for
`0 < t` and `0 < u`. -/
theorem card_staircaseBoundedHeightSeq_comm (p : ℕ) {t u : ℕ} (ht : 0 < t) (hu : 0 < u) :
    Fintype.card (BoundedHeightSeq (staircaseUpperBound p t u) 0) =
      Fintype.card (BoundedHeightSeq (staircaseUpperBound p u t) 0) :=
  Fintype.card_congr (staircaseBoundedHeightSeqEquiv p ht hu)

/-! ### Slope-bounded monotone sequences and Fuss–Catalan enumeration -/

/-- A **slope-bounded monotone sequence** of slope `s`, length `m`, and initial offset `r`: a
weakly increasing sequence `y : Fin m → ℕ` satisfying `y i ≤ i.val * s + r` for all `i : Fin m`. -/
@[ext]
structure SlopeBoundedSeq (s m r : ℕ) : Type where
  /-- Underlying natural-number height tuple. -/
  val : Fin m → ℕ
  /-- Weak monotonicity `i ≤ j → val i ≤ val j`. -/
  mono : Monotone val
  /-- Affine slope upper bound `val i ≤ i.val * s + r`. -/
  upper : ∀ i : Fin m, val i ≤ i.val * s + r

namespace SlopeBoundedSeq

/-- Coercion of a `SlopeBoundedSeq s m r` to `Fin m → ℕ`. -/
instance instCoeFun (s m r : ℕ) : CoeFun (SlopeBoundedSeq s m r) (fun _ ↦ Fin m → ℕ) :=
  ⟨SlopeBoundedSeq.val⟩

/-- Decidable equality on `SlopeBoundedSeq s m r` induced by `SlopeBoundedSeq.val`. -/
instance instDecidableEq (s m r : ℕ) : DecidableEq (SlopeBoundedSeq s m r) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) SlopeBoundedSeq.ext_iff.symm

/-- Canonical equivalence between `SlopeBoundedSeq s m r` and integer `BoundedHeightSeq` with lower
bound `0` and upper bound `i ↦ (i.val * s + r : ℤ)`. -/
def toBoundedHeightSeqEquiv (s m r : ℕ) :
    SlopeBoundedSeq s m r ≃
      BoundedHeightSeq (fun i : Fin m ↦ ((i.val * s + r : ℕ) : ℤ)) 0 where
  toFun y :=
    { val := fun i ↦ (y i : ℤ)
      mono := fun _ _ hij ↦ Nat.cast_le.mpr (y.mono hij)
      lower := fun _ ↦ Nat.cast_nonneg _
      upper := fun i ↦ Nat.cast_le.mpr (y.upper i) }
  invFun z :=
    { val := fun i ↦ (z i).toNat
      mono := fun _ _ hij ↦ Int.toNat_le_toNat (z.mono hij)
      upper := fun i ↦ Int.toNat_le.mpr (z.upper i) }
  left_inv y := by ext i; exact Int.toNat_natCast (y i)
  right_inv z := by ext i; exact Int.toNat_of_nonneg (z.lower i)

@[simp, grind =]
theorem toBoundedHeightSeqEquiv_apply (s m r : ℕ) (y : SlopeBoundedSeq s m r) (i : Fin m) :
    toBoundedHeightSeqEquiv s m r y i = (y i : ℤ) := rfl

@[simp, grind =]
theorem toBoundedHeightSeqEquiv_symm_apply (s m r : ℕ)
    (z : BoundedHeightSeq (fun i : Fin m ↦ ((i.val * s + r : ℕ) : ℤ)) 0) (i : Fin m) :
    (toBoundedHeightSeqEquiv s m r).symm z i = (z i).toNat := rfl

/-- Computable `Fintype` instance on `SlopeBoundedSeq s m r` transported from `BoundedHeightSeq`. -/
instance instFintype (s m r : ℕ) : Fintype (SlopeBoundedSeq s m r) :=
  Fintype.ofEquiv _ (toBoundedHeightSeqEquiv s m r).symm

/-- Dropping the forced initial zero `y 0 = 0` identifies `SlopeBoundedSeq s (m + 1) 0` with
`SlopeBoundedSeq s m s`. -/
def equivSuccZero (s m : ℕ) : SlopeBoundedSeq s (m + 1) 0 ≃ SlopeBoundedSeq s m s where
  toFun y :=
    { val := fun j ↦ y j.succ
      mono := fun _ _ hij ↦ y.mono (Fin.succ_le_succ_iff.mpr hij)
      upper := fun j ↦ by
        have h := y.upper j.succ
        simpa [Nat.succ_mul] using h }
  invFun z :=
    { val := Fin.cons 0 z.val
      mono := fun i j ↦ Fin.cases (fun _ ↦ by simp) (fun i' ↦ Fin.cases
        (fun hij ↦ absurd hij (not_le_of_gt (Fin.succ_pos i')))
        (fun _ hij ↦ by simpa using z.mono (Fin.succ_le_succ_iff.mp hij)) j) i
      upper := fun i ↦ Fin.cases (by simp) (fun j ↦ by simpa [Nat.succ_mul] using z.upper j) i }
  left_inv y := by
    ext i; refine Fin.cases ?_ (fun _ ↦ rfl) i
    have h0 := y.upper 0
    simp only [Fin.val_zero, zero_mul, add_zero, nonpos_iff_eq_zero] at h0
    exact h0.symm
  right_inv _ := by ext _; rfl

/-- Partitioning `SlopeBoundedSeq s (m + 1) (r + 1)` by whether `y 0 ≥ 1` (decrementing all entries
by `1`) or `y 0 = 0` (dropping `y 0`) decomposes it as
`SlopeBoundedSeq s (m + 1) r ⊕ SlopeBoundedSeq s m (r + 1 + s)`. -/
def equivSuccSucc (s m r : ℕ) :
    SlopeBoundedSeq s (m + 1) (r + 1) ≃
      SlopeBoundedSeq s (m + 1) r ⊕ SlopeBoundedSeq s m (r + 1 + s) where
  toFun y :=
    if hy0 : y 0 = 0 then
      Sum.inr
        { val := fun j ↦ y j.succ
          mono := fun _ _ hij ↦ y.mono (Fin.succ_le_succ_iff.mpr hij)
          upper := fun j ↦ by
            have h := y.upper j.succ; simp only [Fin.val_succ, Nat.succ_mul] at h; omega }
    else
      Sum.inl
        { val := fun i ↦ y i - 1
          mono := fun _ _ hij ↦ Nat.sub_le_sub_right (y.mono hij) 1
          upper := fun i ↦ by have := y.upper i; omega }
  invFun x :=
    match x with
    | Sum.inl z =>
      { val := fun i ↦ z i + 1
        mono := fun _ _ hij ↦ Nat.add_le_add (z.mono hij) le_rfl
        upper := fun i ↦ by have := z.upper i; omega }
    | Sum.inr w =>
      { val := Fin.cons 0 w.val
        mono := fun i j ↦ Fin.cases (fun _ ↦ by simp) (fun i' ↦ Fin.cases
          (fun hij ↦ absurd hij (not_le_of_gt (Fin.succ_pos i')))
          (fun _ hij ↦ by simpa using w.mono (Fin.succ_le_succ_iff.mp hij)) j) i
        upper := fun i ↦ Fin.cases (by simp) (fun j ↦ by
          have := w.upper j; simp only [Fin.cons_succ, Fin.val_succ, Nat.succ_mul]; omega) i }
  left_inv y := by
    dsimp only; split_ifs with hy0
    · ext i; exact Fin.cases hy0.symm (fun _ ↦ rfl) i
    · ext i
      exact Nat.sub_add_cancel ((Nat.one_le_iff_ne_zero.mpr hy0).trans (y.mono (Fin.zero_le i)))
  right_inv x := by rcases x with z | w <;> simp

end SlopeBoundedSeq

/-- At length `0`, `SlopeBoundedSeq s 0 r` contains a single element. -/
@[simp, grind =]
theorem card_slopeBoundedSeq_zero (s r : ℕ) : Fintype.card (SlopeBoundedSeq s 0 r) = 1 := by
  have huniq : Unique (SlopeBoundedSeq s 0 r) :=
    ⟨⟨⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩,
     fun y ↦ SlopeBoundedSeq.ext (funext fun i ↦ i.elim0)⟩
  exact Fintype.card_unique

/-- Zero-offset step recurrence: `|SlopeBoundedSeq s (m + 1) 0| = |SlopeBoundedSeq s m s|`. -/
theorem card_slopeBoundedSeq_succ_zero (s m : ℕ) :
    Fintype.card (SlopeBoundedSeq s (m + 1) 0) = Fintype.card (SlopeBoundedSeq s m s) :=
  Fintype.card_congr (SlopeBoundedSeq.equivSuccZero s m)

/-- Positive-offset step recurrence:
`|SlopeBoundedSeq s (m + 1) (r + 1)| =
  |SlopeBoundedSeq s (m + 1) r| + |SlopeBoundedSeq s m (r + 1 + s)|`. -/
theorem card_slopeBoundedSeq_succ_succ (s m r : ℕ) :
    Fintype.card (SlopeBoundedSeq s (m + 1) (r + 1)) =
      Fintype.card (SlopeBoundedSeq s (m + 1) r) +
        Fintype.card (SlopeBoundedSeq s m (r + 1 + s)) := by
  rw [Fintype.card_congr (SlopeBoundedSeq.equivSuccSucc s m r), Fintype.card_sum]

/-- **Power-series generating identity for `SlopeBoundedSeq`**: `|SlopeBoundedSeq s m r|` equals
the degree-`m` coefficient of `(PaperLib.PowerSeries.fussCatalanSeries s : ℕ⟦X⟧) ^ (r + 1)`. -/
theorem card_slopeBoundedSeq_eq_coeff_fussCatalanSeries_pow (s m r : ℕ) :
    Fintype.card (SlopeBoundedSeq s m r) =
      PowerSeries.coeff m ((PaperLib.PowerSeries.fussCatalanSeries s : ℕ⟦X⟧) ^ (r + 1)) := by
  let F : ℕ⟦X⟧ := PaperLib.PowerSeries.fussCatalanSeries s
  have hF : F = 1 + PowerSeries.X * F ^ (s + 1) :=
    PaperLib.PowerSeries.fussCatalanSeries_eq_one_add_X_mul_pow s
  change Fintype.card (SlopeBoundedSeq s m r) = PowerSeries.coeff m (F ^ (r + 1))
  induction m generalizing r with
  | zero =>
    simp [F, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ m ihm =>
    induction r with
    | zero =>
      rw [card_slopeBoundedSeq_succ_zero, ihm s, pow_one]
      conv_rhs => rw [hF]
      simp [PowerSeries.coeff_succ_X_mul]
    | succ r ihr =>
      have hpow : F ^ (r + 2) = F ^ (r + 1) + PowerSeries.X * F ^ (r + 1 + s + 1) := by
        calc
          F ^ (r + 2) = F ^ (r + 1) * F := pow_succ F (r + 1)
          _ = F ^ (r + 1) * (1 + PowerSeries.X * F ^ (s + 1)) := by rw [← hF]
          _ = F ^ (r + 1) + PowerSeries.X * (F ^ (r + 1) * F ^ (s + 1)) := by ring
          _ = F ^ (r + 1) + PowerSeries.X * F ^ (r + 1 + s + 1) := by
            rw [← pow_add, show r + 1 + (s + 1) = r + 1 + s + 1 by omega]
      rw [card_slopeBoundedSeq_succ_succ, ihr, ihm (r + 1 + s), hpow, map_add,
        PowerSeries.coeff_succ_X_mul]

/-- Semiring-polymorphic version of `card_slopeBoundedSeq_eq_coeff_fussCatalanSeries_pow` over any
commutative semiring `R`. -/
theorem natCast_card_slopeBoundedSeq_eq_coeff_fussCatalanSeries_pow {R : Type*} [CommSemiring R]
    (s m r : ℕ) :
    (Fintype.card (SlopeBoundedSeq s m r) : R) =
      PowerSeries.coeff m ((PaperLib.PowerSeries.fussCatalanSeries s : R⟦X⟧) ^ (r + 1)) := by
  rw [card_slopeBoundedSeq_eq_coeff_fussCatalanSeries_pow,
    ← PaperLib.PowerSeries.map_fussCatalanSeries (Nat.castRingHom R) s, ← map_pow,
    PowerSeries.coeff_map, Nat.coe_castRingHom]

/-- **Raney closed formula for `SlopeBoundedSeq`**:
`(s * m + m + r + 1) * |SlopeBoundedSeq s m r| = (r + 1) * (s * m + m + r + 1).choose m`. -/
theorem mul_card_slopeBoundedSeq_eq_mul_choose (s m r : ℕ) :
    (s * m + m + r + 1) * Fintype.card (SlopeBoundedSeq s m r) =
      (r + 1) * (s * m + m + r + 1).choose m := by
  have hF : (PaperLib.PowerSeries.fussCatalanSeries s : ℚ⟦X⟧) =
      1 + PowerSeries.X * (PaperLib.PowerSeries.fussCatalanSeries s : ℚ⟦X⟧) ^ (s + 1) :=
    PaperLib.PowerSeries.fussCatalanSeries_eq_one_add_X_mul_pow s
  have hq := PaperLib.PowerSeries.mul_coeff_pow_eq_mul_choose_of_eq_one_add_X_mul_pow
    (Nat.succ_pos s) hF m (r + 1)
  rw [← natCast_card_slopeBoundedSeq_eq_coeff_fussCatalanSeries_pow (R := ℚ) s m r] at hq
  have hidx : (s + 1) * m + (r + 1) = s * m + m + r + 1 := by ring
  rw [hidx] at hq; exact_mod_cast hq

/-- **Fuss–Catalan specialization**:
`|SlopeBoundedSeq s m s| = PaperLib.Nat.fussCatalan s (m + 1)`. -/
theorem card_slopeBoundedSeq_self (s m : ℕ) :
    Fintype.card (SlopeBoundedSeq s m s) = PaperLib.Nat.fussCatalan s (m + 1) := by
  rw [← card_slopeBoundedSeq_succ_zero, card_slopeBoundedSeq_eq_coeff_fussCatalanSeries_pow,
    pow_one, PaperLib.PowerSeries.coeff_fussCatalanSeries, Nat.cast_id]

/-- Equivalence identifying `BoundedHeightSeq (staircaseUpperBound p 1 u) 0` at step width `t = 1`
with `SlopeBoundedSeq u p u`. -/
def staircaseBoundedHeightSeqOneEquiv (p u : ℕ) :
    BoundedHeightSeq (staircaseUpperBound p 1 u) 0 ≃ SlopeBoundedSeq u p u where
  toFun y :=
    { val := fun i ↦ (y ⟨i.val, by simp [i.isLt]⟩).toNat
      mono := fun _ _ hij ↦ Int.toNat_le_toNat (y.mono (Fin.le_def.mpr (Fin.le_def.mp hij)))
      upper := fun i ↦ by
        let i' : Fin (p * 1) := ⟨i.val, by simp [i.isLt]⟩
        have hup := y.upper i'; rw [staircaseUpperBound_apply] at hup
        have hdiv : i'.val / 1 = i.val := Nat.div_one i.val
        rw [hdiv, Nat.succ_mul] at hup; exact Int.toNat_le.mpr hup }
  invFun z :=
    { val := fun i ↦ (z ⟨i.val, by simpa using i.isLt⟩ : ℤ)
      mono := fun _ _ hij ↦ Nat.cast_le.mpr (z.mono (Fin.le_def.mpr (Fin.le_def.mp hij)))
      lower := fun _ ↦ Nat.cast_nonneg _
      upper := fun i ↦ by
        rw [staircaseUpperBound_apply, Nat.cast_le, Nat.div_one, Nat.succ_mul]
        exact z.upper ⟨i.val, by simpa using i.isLt⟩ }
  left_inv y := by ext i; exact Int.toNat_of_nonneg (y.lower i)
  right_inv z := by ext i; exact Int.toNat_natCast (z i)

/-- At step width `t = 1`, the number of block-staircase bounded monotone sequences of length `p`
and step height `u` equals the Fuss–Catalan number `PaperLib.Nat.fussCatalan u (p + 1)`. -/
theorem card_staircaseBoundedHeightSeq_one (p u : ℕ) :
    Fintype.card (BoundedHeightSeq (staircaseUpperBound p 1 u) 0) =
      PaperLib.Nat.fussCatalan u (p + 1) := by
  rw [Fintype.card_congr (staircaseBoundedHeightSeqOneEquiv p u), card_slopeBoundedSeq_self]

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuous witness for `card_boundedHeightSeq_eq_det` with strictly positive lower bounds
`a = ![3, 4]` and `b = ![1, 2]`, realizing `8` bounded monotone sequences and determinant `8`. -/
theorem card_boundedHeightSeq_fin_two_witness :
    Monotone (![3, 4] : Fin 2 → ℤ) ∧
      Monotone (![1, 2] : Fin 2 → ℤ) ∧
      (∀ i : Fin 2, (1 : ℤ) ≤ (![1, 2] : Fin 2 → ℤ) i) ∧
      (∀ i : Fin 2, (![1, 2] : Fin 2 → ℤ) i ≤ (![3, 4] : Fin 2 → ℤ) i) ∧
      Fintype.card (BoundedHeightSeq (![3, 4] : Fin 2 → ℤ) (![1, 2] : Fin 2 → ℤ)) = 8 ∧
      (boundedPathMatrix (![3, 4] : Fin 2 → ℤ) (![1, 2] : Fin 2 → ℤ)).det = 8 := by
  have ha : Monotone (![3, 4] : Fin 2 → ℤ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hb : Monotone (![1, 2] : Fin 2 → ℤ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hb_pos : ∀ i : Fin 2, (1 : ℤ) ≤ (![1, 2] : Fin 2 → ℤ) i := fun i ↦ by fin_cases i <;> simp
  have hba : ∀ i : Fin 2, (![1, 2] : Fin 2 → ℤ) i ≤ (![3, 4] : Fin 2 → ℤ) i := fun i ↦ by
    fin_cases i <;> simp
  have hdet : (boundedPathMatrix (![3, 4] : Fin 2 → ℤ) (![1, 2] : Fin 2 → ℤ)).det = 8 := by
    rw [Matrix.det_fin_two]; decide
  have hcard : Fintype.card (BoundedHeightSeq (![3, 4] : Fin 2 → ℤ) (![1, 2] : Fin 2 → ℤ)) = 8 := by
    have h := card_boundedHeightSeq_eq_det (![3, 4] : Fin 2 → ℤ) (![1, 2] : Fin 2 → ℤ) ha hb hba
    rw [hdet] at h; exact_mod_cast h
  exact ⟨ha, hb, hb_pos, hba, hcard, hdet⟩

/-- Hypothesis-sharpness witness for `card_boundedHeightSeq_eq_det`: dropping `Monotone a` at
`a = ![2, 0]`, `b = ![0, 0]` yields `1` bounded monotone sequence whereas the path-matrix
determinant vanishes. -/
theorem exists_not_monotone_card_boundedHeightSeq_ne_det :
    ∃ a b : Fin 2 → ℤ,
      ¬ Monotone a ∧ Monotone b ∧ (∀ i, b i ≤ a i) ∧
      Fintype.card (BoundedHeightSeq a b) = 1 ∧
      (boundedPathMatrix a b).det = 0 ∧
      (Fintype.card (BoundedHeightSeq a b) : ℤ) ≠ (boundedPathMatrix a b).det := by
  refine ⟨![2, 0], ![0, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ha
    have h := ha (Fin.zero_le (1 : Fin 2))
    norm_num at h
  · intro i j _; fin_cases i <;> fin_cases j <;> simp
  · intro i; fin_cases i <;> simp
  · have huniq : Unique (BoundedHeightSeq (![2, 0] : Fin 2 → ℤ) (![0, 0] : Fin 2 → ℤ)) :=
      { default :=
          { val := ![0, 0]
            mono := fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp
            lower := fun i ↦ by fin_cases i <;> simp
            upper := fun i ↦ by fin_cases i <;> simp }
        uniq := fun y ↦ by
          have hy0_lo := y.lower 0
          have hy1_up := y.upper 1
          have hy01 := y.mono (Fin.zero_le (1 : Fin 2))
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hy0_lo hy1_up
          ext i; fin_cases i <;> [change y 0 = 0; change y 1 = 0] <;> omega }
    exact Fintype.card_unique
  · rw [Matrix.det_fin_two]; decide
  · rw [Matrix.det_fin_two]; decide

/-- Concrete Fuss–Catalan evaluation `|SlopeBoundedSeq 2 3 2| = 55`. -/
theorem card_slopeBoundedSeq_two_three_two : Fintype.card (SlopeBoundedSeq 2 3 2) = 55 := by
  rw [card_slopeBoundedSeq_self, PaperLib.Nat.fussCatalan_def]
  decide

end Witnesses

end Combinatorics
