module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binomial Convolutions and Unimodality Criteria

This module develops the binomial convolution transform
$$F(n, \ell) = \sum_{j = 0}^{n} \binom{n - j}{\ell} f(j)$$
for real sequences $f : \mathbb{N} \to \mathbb{R}$, together with its Pascal recurrence,
first-difference identity, constant-sequence evaluation, and a sufficient growth criterion for
strict unimodality along diagonals.

## Main definitions

- `PaperLib.Combinatorics.binomConv`: binomial convolution
  `∑ j ∈ Finset.range (n + 1), ((n - j).choose l : ℝ) * f j`.
- `PaperLib.Combinatorics.IsBinomConvUnimodal`: unimodality predicate for binomial convolutions
  with adjacent-step peak index $K(n) \le n$.

## Main results

- `PaperLib.Combinatorics.binomConv_def`, `PaperLib.Combinatorics.binomConv_zero_left`,
  `PaperLib.Combinatorics.binomConv_eq_zero_of_lt`, `PaperLib.Combinatorics.binomConv_self`,
  `PaperLib.Combinatorics.binomConv_zero_right`, `PaperLib.Combinatorics.binomConv_succ_zero`,
  `PaperLib.Combinatorics.binomConv_nonneg`, `PaperLib.Combinatorics.binomConv_pos`: boundary
  evaluations and sign properties.
- `PaperLib.Combinatorics.binomConv_succ_left`, `PaperLib.Combinatorics.binomConv_succ_diff`,
  `PaperLib.Combinatorics.binomConv_const_one`: Pascal recurrence, first-difference identity, and
  constant-sequence evaluation.
- `PaperLib.Combinatorics.isBinomConvUnimodal_def`,
  `PaperLib.Combinatorics.isBinomConvUnimodal_iff`,
  `PaperLib.Combinatorics.isBinomConvUnimodal_of_pos_of_lt_sum`: positivity and sub-partial-sum
  growth criterion ensuring `PaperLib.Combinatorics.IsBinomConvUnimodal f` without assuming
  monotonicity of $f$.
- `PaperLib.Combinatorics.isBinomConvUnimodal_const_one`,
  `PaperLib.Combinatorics.not_isBinomConvUnimodal_jump_four`: positive and negative unimodality
  witnesses.
- `PaperLib.Combinatorics.choose_le_pow`,
  `PaperLib.Combinatorics.sum_choose_antisymm_eq_telescoped`,
  `PaperLib.Combinatorics.sum_antidiag_choose_eq`: polynomial bound on binomial coefficients,
  Pascal telescoping for antisymmetric binomial sums, and antidiagonal binomial convolution.

## References

- Richard P. Stanley, *Log-Concave and Unimodal Sequences in Algebra, Combinatorics, and
  Geometry*, Annals of the New York Academy of Sciences (1989),
  DOI `10.1111/j.1749-6632.1989.tb16434.x`.
- Francesco Brenti, *Unimodal, log-concave and Pólya frequency sequences in combinatorics*,
  Memoirs of the American Mathematical Society (1989), DOI `10.1090/memo/0413`.
- Louis Comtet, *Advanced Combinatorics*, D. Reidel Publishing Company (1974),
  ISBN `9789401021982`, DOI `10.1007/978-94-010-2196-8`.
- Richard P. Stanley, *Enumerative Combinatorics*, Cambridge University Press (1997),
  ISBN `9780521553094`, DOI `10.1017/cbo9780511805967`.
-/

public section

namespace PaperLib.Combinatorics

/-- The binomial convolution of a sequence $f : \mathbb{N} \to \mathbb{R}$, defined by
$$F(n, \ell) = \sum_{j = 0}^{n} \binom{n - j}{\ell} f(j).$$ -/
noncomputable def binomConv (f : ℕ → ℝ) (n l : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), ((n - j).choose l : ℝ) * f j

/-- Definitional unfolding of `PaperLib.Combinatorics.binomConv`. -/
theorem binomConv_def (f : ℕ → ℝ) (n l : ℕ) :
    binomConv f n l = ∑ j ∈ Finset.range (n + 1), ((n - j).choose l : ℝ) * f j := by
  rfl

/-- At `n = 0`, `binomConv f 0 l` equals `f 0` for `l = 0` and `0` for `l ≠ 0`. -/
@[simp]
theorem binomConv_zero_left (f : ℕ → ℝ) (l : ℕ) :
    binomConv f 0 l = if l = 0 then f 0 else 0 := by
  rw [binomConv_def, Finset.sum_range_one, Nat.sub_zero]
  cases l <;> simp

/-- `binomConv f n l` vanishes whenever `n < l`. -/
theorem binomConv_eq_zero_of_lt {f : ℕ → ℝ} {n l : ℕ} (h : n < l) :
    binomConv f n l = 0 := by
  rw [binomConv_def]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  simp

/-- Along the diagonal `l = n`, `binomConv f n n` extracts the leading term `f 0`. -/
@[simp]
theorem binomConv_self (f : ℕ → ℝ) (n : ℕ) :
    binomConv f n n = f 0 := by
  rw [binomConv_def, Finset.sum_range_succ', Nat.sub_zero, Nat.choose_self, Nat.cast_one,
    one_mul]
  have hzero : ∑ j ∈ Finset.range n, ((n - (j + 1)).choose n : ℝ) * f (j + 1) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  rw [hzero, zero_add]

/-- At `l = 0`, `binomConv f n 0` is the partial sum `∑ j ∈ Finset.range (n + 1), f j`. -/
@[simp]
theorem binomConv_zero_right (f : ℕ → ℝ) (n : ℕ) :
    binomConv f n 0 = ∑ j ∈ Finset.range (n + 1), f j := by
  simp [binomConv_def]

/-- Adding one step at `l = 0` appends `f (n + 1)`. -/
theorem binomConv_succ_zero (f : ℕ → ℝ) (n : ℕ) :
    binomConv f (n + 1) 0 = binomConv f n 0 + f (n + 1) := by
  simp [Finset.sum_range_succ]

/-- Nonnegativity of `binomConv f n l` when `f j ≥ 0` for all `j ≤ n`. -/
theorem binomConv_nonneg {f : ℕ → ℝ} {n : ℕ} (hf : ∀ j ≤ n, 0 ≤ f j) (l : ℕ) :
    0 ≤ binomConv f n l := by
  rw [binomConv_def]
  refine Finset.sum_nonneg fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  exact mul_nonneg (Nat.cast_nonneg _) (hf j (by omega))

/-- Strict positivity of `binomConv f n l` when `l ≤ n` and `f j > 0` for all `j ≤ n`. -/
theorem binomConv_pos {f : ℕ → ℝ} {n l : ℕ} (hf : ∀ j ≤ n, 0 < f j) (hln : l ≤ n) :
    0 < binomConv f n l := by
  rw [binomConv_def, Finset.sum_range_succ', Nat.sub_zero]
  have h0 : 0 < ((n.choose l : ℕ) : ℝ) * f 0 :=
    mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hln)) (hf 0 (Nat.zero_le n))
  have htail : 0 ≤ ∑ j ∈ Finset.range n, ((n - (j + 1)).choose l : ℝ) * f (j + 1) := by
    refine Finset.sum_nonneg fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    exact mul_nonneg (Nat.cast_nonneg _) (hf (j + 1) (by omega)).le
  linarith

/-- Pascal recurrence in the first index: for `1 ≤ l`,
`binomConv f (n + 1) l = binomConv f n l + binomConv f n (l - 1)`. -/
theorem binomConv_succ_left (f : ℕ → ℝ) (n : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    binomConv f (n + 1) l = binomConv f n l + binomConv f n (l - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  simp only [binomConv_def, Nat.add_one_sub_one]
  rw [Finset.sum_range_succ _ (n + 1), Nat.sub_self, Nat.choose_zero_succ, Nat.cast_zero,
    zero_mul, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hsub : n + 1 - j = (n - j) + 1 := by omega
  rw [hsub, Nat.choose_succ_succ', Nat.cast_add]
  ring

/-- First-difference identity for binomial convolutions: for `1 ≤ l`,
`binomConv f (n + 1) (l + 1) - binomConv f (n + 1) l =
  binomConv f n (l + 1) - binomConv f n (l - 1)`. -/
theorem binomConv_succ_diff (f : ℕ → ℝ) (n : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    binomConv f (n + 1) (l + 1) - binomConv f (n + 1) l =
      binomConv f n (l + 1) - binomConv f n (l - 1) := by
  rw [binomConv_succ_left f n (by omega : 1 ≤ l + 1), binomConv_succ_left f n hl]
  simp only [Nat.add_one_sub_one]
  ring

/-- Closed form of the binomial convolution of the constant sequence `1`:
`binomConv (fun _ ↦ 1) n l = ((n + 1).choose (l + 1) : ℝ)`. -/
theorem binomConv_const_one (n l : ℕ) :
    binomConv (fun _ ↦ 1) n l = ((n + 1).choose (l + 1) : ℝ) := by
  rw [binomConv_def]
  simp_rw [mul_one]
  have hnat : (∑ j ∈ Finset.range (n + 1), (n - j).choose l) = (n + 1).choose (l + 1) := by
    have hrefl : ∀ m, (∑ j ∈ Finset.range (m + 1), (m - j).choose l) =
        ∑ k ∈ Finset.range (m + 1), k.choose l := fun m ↦ by
      simpa [Nat.add_one_sub_one] using
        Finset.sum_range_reflect (fun k ↦ k.choose l) (m + 1)
    rw [hrefl]
    clear hrefl
    induction n with
    | zero =>
      rw [Finset.sum_range_one]
      cases l with
      | zero => simp
      | succ l => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < l + 2)]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ' (n + 1) l, add_comm]
  calc
    (∑ j ∈ Finset.range (n + 1), ((n - j).choose l : ℝ))
      = ((∑ j ∈ Finset.range (n + 1), (n - j).choose l : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
    _ = ((n + 1).choose (l + 1) : ℝ) := by rw [hnat]

/-- A sequence $f : \mathbb{N} \to \mathbb{R}$ has *unimodal binomial convolution* if there is a
peak-index sequence $K : \mathbb{N} \to \mathbb{N}$ with $K(n) \le n$ and
$K(n) \le K(n + 1) \le K(n) + 1$ such that along each row $n$, $F(n, \cdot)$ increases strictly on
$[0, K(n) - 1]$, satisfies $F(n, K(n) - 1) \le F(n, K(n))$ when $K(n) \ge 1$, and decreases
strictly on $[K(n), n + 1]$. -/
def IsBinomConvUnimodal (f : ℕ → ℝ) : Prop :=
  ∃ K : ℕ → ℕ,
    (∀ n, K n ≤ n) ∧
    (∀ n, K n ≤ K (n + 1) ∧ K (n + 1) ≤ K n + 1) ∧
    (∀ n l, l + 1 < K n → binomConv f n l < binomConv f n (l + 1)) ∧
    (∀ n, 1 ≤ K n → binomConv f n (K n - 1) ≤ binomConv f n (K n)) ∧
    (∀ n l, K n ≤ l → l ≤ n → binomConv f n (l + 1) < binomConv f n l)

/-- Definitional unfolding of `PaperLib.Combinatorics.IsBinomConvUnimodal`. -/
theorem isBinomConvUnimodal_def (f : ℕ → ℝ) :
    IsBinomConvUnimodal f =
      (∃ K : ℕ → ℕ,
        (∀ n, K n ≤ n) ∧
        (∀ n, K n ≤ K (n + 1) ∧ K (n + 1) ≤ K n + 1) ∧
        (∀ n l, l + 1 < K n → binomConv f n l < binomConv f n (l + 1)) ∧
        (∀ n, 1 ≤ K n → binomConv f n (K n - 1) ≤ binomConv f n (K n)) ∧
        (∀ n l, K n ≤ l → l ≤ n → binomConv f n (l + 1) < binomConv f n l)) := by
  rfl

/-- Logical characterization of `PaperLib.Combinatorics.IsBinomConvUnimodal`. -/
theorem isBinomConvUnimodal_iff (f : ℕ → ℝ) :
    IsBinomConvUnimodal f ↔
      ∃ K : ℕ → ℕ,
        (∀ n, K n ≤ n) ∧
        (∀ n, K n ≤ K (n + 1) ∧ K (n + 1) ≤ K n + 1) ∧
        (∀ n l, l + 1 < K n → binomConv f n l < binomConv f n (l + 1)) ∧
        (∀ n, 1 ≤ K n → binomConv f n (K n - 1) ≤ binomConv f n (K n)) ∧
        (∀ n l, K n ≤ l → l ≤ n → binomConv f n (l + 1) < binomConv f n l) :=
  Iff.rfl

private noncomputable def unimodalPeak (f : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => @ite _ (binomConv f 2 0 ≤ binomConv f 2 1) (Classical.propDecidable _) 1 0
  | 3 => 1
  | n + 4 =>
    let k := unimodalPeak f (n + 3)
    @ite _ (binomConv f (n + 4) k ≤ binomConv f (n + 4) (k + 1)) (Classical.propDecidable _)
      (k + 1) k

private lemma binomConv_one_eval (f : ℕ → ℝ) :
    binomConv f 1 0 = f 0 + f 1 ∧ binomConv f 1 1 = f 0 := by
  refine ⟨?_, binomConv_self f 1⟩
  rw [binomConv_zero_right, Finset.sum_range_succ, Finset.sum_range_one]

private lemma binomConv_two_eval (f : ℕ → ℝ) :
    binomConv f 2 0 = f 0 + f 1 + f 2 ∧
      binomConv f 2 1 = 2 * f 0 + f 1 ∧
      binomConv f 2 2 = f 0 := by
  refine ⟨?_, ?_, binomConv_self f 2⟩
  · rw [binomConv_zero_right, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  · rw [binomConv_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.reduceSub, Nat.choose_self, Nat.cast_one, one_mul,
      Nat.choose_zero_succ, Nat.cast_zero, zero_mul, add_zero]
    norm_num

private lemma binomConv_three_eval (f : ℕ → ℝ) :
    binomConv f 3 0 = f 0 + f 1 + f 2 + f 3 ∧
      binomConv f 3 1 = 3 * f 0 + 2 * f 1 + f 2 ∧
      binomConv f 3 2 = 3 * f 0 + f 1 ∧
      binomConv f 3 3 = f 0 := by
  refine ⟨?_, ?_, ?_, binomConv_self f 3⟩
  · rw [binomConv_zero_right, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
  · rw [binomConv_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.reduceSub, Nat.choose_one_right, Nat.cast_zero, zero_mul,
      add_zero]
    norm_num
  · rw [binomConv_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    have h32 : (3 : ℕ).choose 2 = 3 := by decide
    simp only [Nat.sub_zero, Nat.reduceSub, h32, Nat.choose_self, Nat.cast_one, one_mul,
      Nat.choose_zero_succ, Nat.cast_zero, zero_mul, add_zero]
    norm_num

private def RowUnimodalAt (f : ℕ → ℝ) (n k : ℕ) : Prop :=
  k ≤ n ∧
  (∀ l, l + 1 < k → binomConv f n l < binomConv f n (l + 1)) ∧
  (1 ≤ k → binomConv f n (k - 1) ≤ binomConv f n k) ∧
  (∀ l, k ≤ l → l ≤ n → binomConv f n (l + 1) < binomConv f n l)

private lemma rowUnimodalAt_zero {f : ℕ → ℝ} (hf0 : 0 < f 0) :
    RowUnimodalAt f 0 0 := by
  refine ⟨le_rfl, fun _ h ↦ by omega, fun h ↦ by omega, fun l hl0 hl1 ↦ ?_⟩
  have hle : l = 0 := by omega
  subst hle
  rw [binomConv_eq_zero_of_lt (by omega : 0 < 1), binomConv_self]
  exact hf0

private lemma rowUnimodalAt_one {f : ℕ → ℝ} (hf0 : 0 < f 0) (hf1 : 0 < f 1) :
    RowUnimodalAt f 1 0 := by
  obtain ⟨h10, h11⟩ := binomConv_one_eval f
  refine ⟨Nat.zero_le 1, fun _ h ↦ by omega, fun h ↦ by omega, fun l _ hl ↦ ?_⟩
  rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl
  · linarith
  · rw [binomConv_eq_zero_of_lt (by omega : 1 < 2), h11]
    exact hf0

private lemma rowUnimodalAt_two {f : ℕ → ℝ} (hf0 : 0 < f 0) (hf1 : 0 < f 1) :
    RowUnimodalAt f 2 (unimodalPeak f 2) := by
  classical
  obtain ⟨_, h21, h22⟩ := binomConv_two_eval f
  change RowUnimodalAt f 2 (if binomConv f 2 0 ≤ binomConv f 2 1 then 1 else 0)
  split_ifs with hcmp
  · refine ⟨by omega, fun _ h ↦ by omega, fun _ ↦ hcmp, fun l hl0 hl1 ↦ ?_⟩
    rcases (by omega : l = 1 ∨ l = 2) with rfl | rfl
    · linarith
    · rw [binomConv_eq_zero_of_lt (by omega : 2 < 3), h22]
      exact hf0
  · push Not at hcmp
    refine ⟨by omega, fun _ h ↦ by omega, fun h ↦ by omega, fun l _ hl1 ↦ ?_⟩
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
    · exact hcmp
    · linarith
    · rw [binomConv_eq_zero_of_lt (by omega : 2 < 3), h22]
      exact hf0

private lemma rowUnimodalAt_three {f : ℕ → ℝ}
    (hf0 : 0 < f 0) (hf1 : 0 < f 1) (hf2 : 0 < f 2) (hf3 : f 3 ≤ 2 * f 0 + f 1) :
    RowUnimodalAt f 3 1 := by
  obtain ⟨h30, h31, h32, h33⟩ := binomConv_three_eval f
  refine ⟨by omega, fun _ h ↦ by omega, fun _ ↦ ?_, fun l hl0 hl1 ↦ ?_⟩
  · linarith
  · rcases (by omega : l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl
    · linarith
    · linarith
    · rw [binomConv_eq_zero_of_lt (by omega : 3 < 4), h33]
      exact hf0

private lemma rowUnimodalAt_step {f : ℕ → ℝ} {m k : ℕ}
    (hf0 : 0 < f 0) (hfsum : f (m + 1) < ∑ j ∈ Finset.range (m + 1), f j)
    (hkpos : 1 ≤ k) (hrow : RowUnimodalAt f m k) :
    RowUnimodalAt f (m + 1)
      (@ite _ (binomConv f (m + 1) k ≤ binomConv f (m + 1) (k + 1)) (Classical.propDecidable _)
        (k + 1) k) := by
  classical
  rcases hrow with ⟨hk_le, h_inc, h_top, h_dec⟩
  have h01 : binomConv f (m + 1) 0 < binomConv f (m + 1) 1 := by
    have h0le1 : binomConv f m 0 ≤ binomConv f m 1 := by
      rcases eq_or_lt_of_le hkpos with hk1 | hk1
      · simpa [← hk1] using h_top hkpos
      · exact (h_inc 0 (by omega)).le
    have h1 := binomConv_succ_left f m (le_refl 1)
    simp only [Nat.sub_self] at h1
    have h0 := binomConv_succ_zero f m
    have hsum0 : binomConv f m 0 = ∑ j ∈ Finset.range (m + 1), f j := binomConv_zero_right f m
    linarith
  have h_inc_prev : ∀ l, l + 1 < k → binomConv f (m + 1) l < binomConv f (m + 1) (l + 1) := by
    intro l hl
    rcases Nat.eq_zero_or_pos l with rfl | hlpos
    · exact h01
    · have hdiff := binomConv_succ_diff f m hlpos
      have h1 : binomConv f m (l - 1) < binomConv f m l := by
        simpa [show l - 1 + 1 = l by omega] using h_inc (l - 1) (by omega)
      have h2 : binomConv f m l < binomConv f m (l + 1) := h_inc l hl
      linarith
  have h_edge_left : 2 ≤ k → binomConv f (m + 1) (k - 1) < binomConv f (m + 1) k := by
    intro hk2
    have hdiff := binomConv_succ_diff f m (by omega : 1 ≤ k - 1)
    have hsub : k - 1 + 1 = k := by omega
    rw [hsub] at hdiff
    have h1 : binomConv f m (k - 1 - 1) < binomConv f m (k - 1) := by
        simpa [show k - 1 - 1 + 1 = k - 1 by omega] using h_inc (k - 1 - 1) (by omega)
    have h2 : binomConv f m (k - 1) ≤ binomConv f m k := h_top hkpos
    linarith
  have h_dec_above : ∀ l, k + 1 ≤ l → l ≤ m + 1 →
      binomConv f (m + 1) (l + 1) < binomConv f (m + 1) l := by
    intro l hl0 hl1
    rcases eq_or_lt_of_le hl1 with rfl | hlt
    · rw [binomConv_eq_zero_of_lt (by omega : m + 1 < m + 2), binomConv_self]
      exact hf0
    · have hlpos : 1 ≤ l := by omega
      have hdiff := binomConv_succ_diff f m hlpos
      have h1 : binomConv f m l < binomConv f m (l - 1) := by
        simpa [show l - 1 + 1 = l by omega] using h_dec (l - 1) (by omega) (by omega)
      have h2 : binomConv f m (l + 1) < binomConv f m l := h_dec l (by omega) (by omega)
      linarith
  split_ifs with hcmp
  · refine ⟨by omega, fun l hl ↦ ?_, fun _ ↦ hcmp, h_dec_above⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hl) with hl' | hl'
    · exact h_inc_prev l hl'
    · rcases eq_or_lt_of_le hkpos with hk1 | hk2
      · have : l = 0 := by omega
        subst this
        exact h01
      · have : l = k - 1 := by omega
        subst this
        simpa [show k - 1 + 1 = k by omega] using h_edge_left hk2
  · push Not at hcmp
    refine ⟨by omega, h_inc_prev, fun _ ↦ ?_, fun l hl0 hl1 ↦ ?_⟩
    · rcases eq_or_lt_of_le hkpos with hk1 | hk2
      · have hk0 : k - 1 = 0 := by omega
        rw [hk0, ← hk1]
        exact h01.le
      · simpa [show k - 1 + 1 = k by omega] using (h_edge_left hk2).le
    · rcases eq_or_lt_of_le hl0 with rfl | hlt
      · exact hcmp
      · exact h_dec_above l hlt hl1

/-- **Unimodality criterion for binomial convolutions**: if $f(n) > 0$ for all $n$,
$f(3) \le 2 f(0) + f(1)$, and $f(n) < \sum_{j = 0}^{n - 1} f(j)$ for all $n \ge 3$, then the
binomial convolution of $f$ is unimodal (with no monotonicity assumption on $f$). -/
theorem isBinomConvUnimodal_of_pos_of_lt_sum {f : ℕ → ℝ}
    (hfpos : ∀ n, 0 < f n)
    (hf3 : f 3 ≤ 2 * f 0 + f 1)
    (hfsum : ∀ n, 3 ≤ n → f n < ∑ j ∈ Finset.range n, f j) :
    IsBinomConvUnimodal f := by
  classical
  have hge3 : ∀ m, 1 ≤ unimodalPeak f (m + 3) ∧
      RowUnimodalAt f (m + 3) (unimodalPeak f (m + 3)) := by
    intro m
    induction m with
    | zero =>
      refine ⟨le_rfl, ?_⟩
      simpa [unimodalPeak] using rowUnimodalAt_three (hfpos 0) (hfpos 1) (hfpos 2) hf3
    | succ m ih =>
      have hnext : unimodalPeak f (m + 4) =
          @ite _ (binomConv f (m + 4) (unimodalPeak f (m + 3)) ≤
            binomConv f (m + 4) (unimodalPeak f (m + 3) + 1)) (Classical.propDecidable _)
            (unimodalPeak f (m + 3) + 1) (unimodalPeak f (m + 3)) := by
        simp [unimodalPeak]
      have hkpos' : 1 ≤ unimodalPeak f (m + 4) := by
        rw [hnext]
        split_ifs <;> omega
      refine ⟨hkpos', ?_⟩
      rw [hnext]
      exact rowUnimodalAt_step (hfpos 0) (hfsum (m + 4) (by omega)) ih.1 ih.2
  have hrow : ∀ n, RowUnimodalAt f n (unimodalPeak f n) := by
    intro n
    rcases n with _ | _ | _ | m
    · exact rowUnimodalAt_zero (hfpos 0)
    · exact rowUnimodalAt_one (hfpos 0) (hfpos 1)
    · exact rowUnimodalAt_two (hfpos 0) (hfpos 1)
    · exact (hge3 m).2
  refine ⟨unimodalPeak f, fun n ↦ (hrow n).1, fun n ↦ ?_,
    fun n l hl ↦ (hrow n).2.1 l hl, fun n hn ↦ (hrow n).2.2.1 hn,
    fun n l hl0 hl1 ↦ (hrow n).2.2.2 l hl0 hl1⟩
  rcases n with _ | _ | _ | m
  · simp [unimodalPeak]
  · simp only [unimodalPeak]
    split_ifs <;> omega
  · simp only [unimodalPeak]
    split_ifs <;> omega
  · have h3eq : m + 1 + 1 + 1 = m + 3 := by omega
    have h4eq : m + 1 + 1 + 1 + 1 = m + 4 := by omega
    have hnext : unimodalPeak f (m + 4) =
        if binomConv f (m + 4) (unimodalPeak f (m + 3)) ≤
          binomConv f (m + 4) (unimodalPeak f (m + 3) + 1)
        then unimodalPeak f (m + 3) + 1 else unimodalPeak f (m + 3) := by
      simp [unimodalPeak]
    rw [h3eq, h4eq, hnext]
    split_ifs <;> omega

/-- Positive witness: the constant sequence `1` has unimodal binomial convolution
$F(n, \ell) = \binom{n + 1}{\ell + 1}$. -/
theorem isBinomConvUnimodal_const_one : IsBinomConvUnimodal (fun _ ↦ 1) := by
  refine isBinomConvUnimodal_of_pos_of_lt_sum (fun _ ↦ zero_lt_one) (by norm_num) fun n hn ↦ ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact_mod_cast (by omega : 1 < n)

/-- Negative witness: a sequence with a large jump at $n = 4$ fails binomial-convolution
unimodality because $F(4, 0) = 104 > 10 = F(4, 1) = F(4, 2)$. -/
theorem not_isBinomConvUnimodal_jump_four :
    ¬ IsBinomConvUnimodal (fun n ↦ if n = 4 then (100 : ℝ) else 1) := by
  let f : ℕ → ℝ := fun n ↦ if n = 4 then 100 else 1
  rintro ⟨K, _, _, hinc, htop, hdec⟩
  have h40 : binomConv f 4 0 = 104 := by
    rw [binomConv_zero_right]
    norm_num [f, Finset.sum_range_succ]
  have h41 : binomConv f 4 1 = 10 := by
    rw [binomConv_def]
    norm_num [f, Finset.sum_range_succ]
  have h42 : binomConv f 4 2 = 10 := by
    have hc42 : (4 : ℕ).choose 2 = 6 := by decide
    have hc32 : (3 : ℕ).choose 2 = 3 := by decide
    have hc22 : (2 : ℕ).choose 2 = 1 := by decide
    have hc12 : (1 : ℕ).choose 2 = 0 := by decide
    have hc02 : (0 : ℕ).choose 2 = 0 := by decide
    rw [binomConv_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
      Nat.reduceSub, hc42, hc32, hc22, hc12, hc02]
    norm_num [f]
  rcases (by omega : K 4 = 0 ∨ K 4 = 1 ∨ 1 < K 4) with hK0 | hK1 | hK2
  · have hlt := hdec 4 1 (by omega) (by omega)
    change binomConv f 4 2 < binomConv f 4 1 at hlt
    linarith
  · have hle := htop 4 (by omega)
    rw [hK1] at hle
    change binomConv f 4 0 ≤ binomConv f 4 1 at hle
    linarith
  · have hlt := hinc 4 0 hK2
    change binomConv f 4 0 < binomConv f 4 1 at hlt
    linarith

/-- Polynomial upper bound for binomial coefficients in any ordered semiring:
`(Nat.choose y d : R) ≤ ((y : R) + 1) ^ d`. -/
theorem choose_le_pow {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (y d : ℕ) : (Nat.choose y d : R) ≤ ((y : R) + 1) ^ d := by
  have hnat : Nat.choose y d ≤ (y + 1) ^ d := by
    calc Nat.choose y d
      _ ≤ Nat.choose y d * Nat.factorial d :=
          Nat.le_mul_of_pos_right _ (Nat.factorial_pos d)
      _ = y.descFactorial d := by
          rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
      _ ≤ y ^ d := Nat.descFactorial_le_pow y d
      _ ≤ (y + 1) ^ d := Nat.pow_le_pow_left (Nat.le_succ y) d
  simpa using Nat.mono_cast (α := R) hnat

/-- Pascal telescoping identity for antisymmetric binomial convolution sums over
`u ∈ Finset.Ico (s / 2 + 1) (s + 1)` when `q < p`. -/
theorem sum_choose_antisymm_eq_telescoped {R : Type*} [CommRing R]
    (p q s : ℕ) (hq : q < p) :
    (∑ u ∈ Finset.Ico (s / 2 + 1) (s + 1),
      ((Nat.choose u p : R) * (Nat.choose (s - u) q : R) -
       (Nat.choose u q : R) * (Nat.choose (s - u) p : R))) =
    ∑ j ∈ Finset.Icc (q + 1) p,
      (Nat.choose (s / 2 + 1) j : R) * (Nat.choose ((s + 1) / 2) (p + q + 1 - j) : R) := by
  let F : ℕ → R := fun u ↦ ∑ j ∈ Finset.Icc (q + 1) p,
    (Nat.choose u j : R) * (Nat.choose (s + 1 - u) (p + q + 1 - j) : R)
  have hstep : ∀ u ∈ Finset.Ico (s / 2 + 1) (s + 1),
      (Nat.choose u p : R) * (Nat.choose (s - u) q : R) -
        (Nat.choose u q : R) * (Nat.choose (s - u) p : R) = F u - F (u + 1) := by
    intro u hu
    rw [Finset.mem_Ico] at hu
    have hIcc : Finset.Icc (q + 1) p = Finset.Ico (q + 1) (p + 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    have hFu : F u =
        (∑ j ∈ Finset.Ico (q + 1) (p + 1),
          (Nat.choose u j : R) * (Nat.choose (s - u) (p + q + 1 - j) : R)) +
        ∑ j ∈ Finset.Ico (q + 1) (p + 1),
          (Nat.choose u j : R) * (Nat.choose (s - u) (p + q - j) : R) := by
      dsimp only [F]
      rw [hIcc, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      have hsub1 : s + 1 - u = (s - u) + 1 := by omega
      have hsub2 : p + q + 1 - j = (p + q - j) + 1 := by omega
      rw [hsub1, hsub2, Nat.choose_succ_succ', Nat.cast_add]
      ring
    have hFu1 : F (u + 1) =
        (∑ j ∈ Finset.Ico (q + 1) (p + 1),
          (Nat.choose u j : R) * (Nat.choose (s - u) (p + q + 1 - j) : R)) +
        ∑ j ∈ Finset.Ico q p,
          (Nat.choose u j : R) * (Nat.choose (s - u) (p + q - j) : R) := by
      dsimp only [F]
      have hshift :
          (∑ j ∈ Finset.Ico (q + 1) (p + 1),
            (Nat.choose u (j - 1) : R) *
              (Nat.choose (s - u) (p + q + 1 - j) : R)) =
          ∑ j ∈ Finset.Ico q p,
            (Nat.choose u j : R) * (Nat.choose (s - u) (p + q - j) : R) := by
        rw [← Finset.sum_Ico_add' (fun j ↦
          (Nat.choose u (j - 1) : R) *
            (Nat.choose (s - u) (p + q + 1 - j) : R)) q p 1]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Nat.add_sub_cancel]
        have hsub3 : p + q + 1 - (j + 1) = p + q - j := by omega
        rw [hsub3]
      rw [hIcc, ← hshift, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      have hsu : s + 1 - (u + 1) = s - u := by omega
      have hc : (u + 1).choose j = u.choose (j - 1) + u.choose j := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ j)
        rw [Nat.add_sub_cancel, Nat.choose_succ_succ']
      rw [hsu, hc, Nat.cast_add]
      ring
    have hsplit1 :
        (∑ j ∈ Finset.Ico (q + 1) (p + 1),
          (Nat.choose u j : R) * (Nat.choose (s - u) (p + q - j) : R)) =
        (∑ j ∈ Finset.Ico (q + 1) p,
          (Nat.choose u j : R) * (Nat.choose (s - u) (p + q - j) : R)) +
        (Nat.choose u p : R) * (Nat.choose (s - u) q : R) := by
      rw [Finset.sum_Ico_succ_top (by omega : q + 1 ≤ p)]
      have hpq : p + q - p = q := by omega
      rw [hpq]
    have hsplit2 :
        (∑ j ∈ Finset.Ico q p,
          (Nat.choose u j : R) * (Nat.choose (s - u) (p + q - j) : R)) =
        (Nat.choose u q : R) * (Nat.choose (s - u) p : R) +
        ∑ j ∈ Finset.Ico (q + 1) p,
          (Nat.choose u j : R) * (Nat.choose (s - u) (p + q - j) : R) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot hq]
      have hpq : p + q - q = p := by omega
      rw [hpq]
    rw [hFu, hFu1, hsplit1, hsplit2]
    ring
  rw [Finset.sum_congr rfl hstep]
  have htel :
      (∑ u ∈ Finset.Ico (s / 2 + 1) (s + 1), (F u - F (u + 1))) =
        F (s / 2 + 1) - F (s + 1) := by
    have hneg :
        (∑ u ∈ Finset.Ico (s / 2 + 1) (s + 1), (F u - F (u + 1))) =
        - ∑ u ∈ Finset.Ico (s / 2 + 1) (s + 1), (F (u + 1) - F u) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ by ring
    rw [hneg, Finset.sum_Ico_sub F (by omega : s / 2 + 1 ≤ s + 1)]
    ring
  have hFs1 : F (s + 1) = 0 := by
    dsimp only [F]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [Nat.sub_self, Nat.choose_eq_zero_of_lt (by omega : 0 < p + q + 1 - j),
      Nat.cast_zero, mul_zero]
  rw [htel, hFs1, sub_zero]
  dsimp only [F]
  have hdiv : s + 1 - (s / 2 + 1) = (s + 1) / 2 := by omega
  rw [hdiv]

private theorem sum_range_choose_eq (D k : ℕ) :
    (∑ s ∈ Finset.range (k + 1), Nat.choose s D) = Nat.choose (k + 1) (D + 1) := by
  induction k with
  | zero =>
    rw [Finset.sum_range_one]
    cases D <;> simp [Nat.choose_eq_zero_of_lt]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, add_comm, ← Nat.choose_succ_succ']

/-- Antidiagonal binomial convolution (double hockey-stick) identity on `ℕ`:
`∑ s ∈ Finset.range (k + 1), Nat.choose s D₁ * Nat.choose (k - s) D₂ =
  Nat.choose (k + 1) (D₁ + D₂ + 1)`. -/
theorem sum_antidiag_choose_eq (D₁ D₂ k : ℕ) :
    (∑ s ∈ Finset.range (k + 1), Nat.choose s D₁ * Nat.choose (k - s) D₂) =
      Nat.choose (k + 1) (D₁ + D₂ + 1) := by
  induction k generalizing D₂ with
  | zero =>
    rw [Finset.sum_range_one, Nat.sub_zero]
    cases D₁ <;> cases D₂ <;> simp [Nat.choose_eq_zero_of_lt]
  | succ k ih =>
    cases D₂ with
    | zero =>
      simp only [Nat.choose_zero_right, mul_one, add_zero]
      exact sum_range_choose_eq D₁ (k + 1)
    | succ d =>
      rw [Finset.sum_range_succ, Nat.sub_self, Nat.choose_zero_succ, mul_zero, add_zero]
      have hsplit :
          (∑ s ∈ Finset.range (k + 1), Nat.choose s D₁ * Nat.choose (k + 1 - s) (d + 1)) =
          (∑ s ∈ Finset.range (k + 1), Nat.choose s D₁ * Nat.choose (k - s) d) +
          ∑ s ∈ Finset.range (k + 1), Nat.choose s D₁ * Nat.choose (k - s) (d + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [Finset.mem_range] at hs
        have hsub : k + 1 - s = (k - s) + 1 := by omega
        rw [hsub, Nat.choose_succ_succ', mul_add]
      rw [hsplit, ih d, ih (d + 1)]
      have hidx : D₁ + (d + 1) + 1 = (D₁ + d + 1) + 1 := by omega
      rw [hidx, Nat.choose_succ_succ' (k + 1)]

end PaperLib.Combinatorics
