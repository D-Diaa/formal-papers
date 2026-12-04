module

public import PaperLib.Combinatorics.Krawtchouk.Orthogonality

/-!
# Real Binary Krawtchouk Polynomials: Foundations, Orthogonality, and Recurrence

This module develops the foundational real-variable polynomial theory of normalized binary
Krawtchouk polynomials $\mathcal{K}_k^{(n)}(x)$ over `ℝ`, bridging `Krawtchouk.coeff` and
`TauCeti.krawtchouk` to discrete $L^2$ orthogonality and the symmetric three-term recurrence:

1. **Falling real binomials (`realBinom`, `realBinomPoly`)**: falling factorials divided by
   `j!`, their polynomial realization `realBinomPoly j`, and specialization to `Nat.choose`.
2. **Normalized binary Krawtchouk polynomials (`realPoly`, `realEval`)**: endpoint values,
   natural-number evaluations, and bridges to `Krawtchouk.coeff 1 1 1` and
   `TauCeti.krawtchouk 2`.
3. **Degree, symmetry, reflection, and orthogonality**: exact degree `k`, nonvanishing, and
   leading coefficient `(-2)^k / (C(n, k) * k!)` for `k ≤ n`, symmetry `k ↔ x`, reflection
   `x ↦ n - x`, and weighted `L²` orthogonality from `Krawtchouk.binomialInner_coeff`.
4. **Three-term recurrence**: formal ODE on $(1 + X)^{n - j}(1 - X)^j$ lifted to
   `Polynomial ℝ` for `k + 1 ≤ n`.

## Main declarations

- `Krawtchouk.realBinom`, `Krawtchouk.realBinomPoly`, `Krawtchouk.realPoly`, `Krawtchouk.realEval`
- `Krawtchouk.realBinom_nat`, `Krawtchouk.eval_realBinomPoly`,
  `Krawtchouk.natDegree_realBinomPoly`, `Krawtchouk.leadingCoeff_realBinomPoly`
- `Krawtchouk.realPoly_eval`, `Krawtchouk.realEval_at_zero`, `Krawtchouk.realEval_at_nat_len`,
  `Krawtchouk.realEval_eq_coeff`, `Krawtchouk.realEval_eq_tauCeti`
- `Krawtchouk.coeff_natDegree_realPoly`, `Krawtchouk.natDegree_realPoly`,
  `Krawtchouk.realPoly_ne_zero`, `Krawtchouk.leadingCoeff_realPoly`
- `Krawtchouk.realEval_symm`, `Krawtchouk.realPoly_comp_sub`, `Krawtchouk.realEval_sub`
- `Krawtchouk.sum_choose_mul_realEval`,
  `Krawtchouk.sum_choose_mul_realEval_mul_poly_eval_eq_zero`,
  `Krawtchouk.sum_choose_mul_realEval_mul_poly_eval_eq_zero_of_natDegree`
- `Krawtchouk.realPoly_three_term_recurrence`, `Krawtchouk.realEval_three_term_recurrence`
-/

@[expose] public section

namespace Krawtchouk

open Finset Nat Polynomial

/-! ### Part 1: Falling Real Binomials -/

section RealBinom

/-- The falling real binomial `(∏ i ∈ range j, (x - i)) / j!` for `x : ℝ` and `j : ℕ`. -/
noncomputable def realBinom (x : ℝ) (j : ℕ) : ℝ :=
  (∏ i ∈ Finset.range j, (x - (i : ℝ))) / (j.factorial : ℝ)

/-- Definitional expansion of `Krawtchouk.realBinom`. -/
theorem realBinom_def (x : ℝ) (j : ℕ) :
    realBinom x j = (∏ i ∈ Finset.range j, (x - (i : ℝ))) / (j.factorial : ℝ) := rfl

/-- At `j = 0`, `realBinom x 0 = 1`. -/
@[simp, grind =]
theorem realBinom_zero (x : ℝ) : realBinom x 0 = 1 := by simp [realBinom_def]

/-- At `j = 1`, `realBinom x 1 = x`. -/
theorem realBinom_one (x : ℝ) : realBinom x 1 = x := by simp [realBinom_def]

/-- One-step multiplicative recurrence for `realBinom`. -/
theorem realBinom_succ (x : ℝ) (j : ℕ) :
    realBinom x (j + 1) = realBinom x j * (x - (j : ℝ)) / ((j + 1 : ℕ) : ℝ) := by
  rw [realBinom_def, realBinom_def, Finset.prod_range_succ, Nat.factorial_succ]
  have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  push_cast
  field_simp [hj1, hfac]

/-- At a natural number `m`, `realBinom (m : ℝ) j` agrees with `m.choose j`. -/
theorem realBinom_nat (m j : ℕ) : realBinom (m : ℝ) j = (m.choose j : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [realBinom_succ, ih]
    by_cases hjm : j < m
    · have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      have hcast : ((m.choose j * (m - j) : ℕ) : ℝ) =
          ((m.choose (j + 1) * (j + 1) : ℕ) : ℝ) := by
        exact_mod_cast (Nat.choose_succ_right_eq m j).symm
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hjm.le] at hcast
      rw [hcast, mul_div_cancel_right₀ _ hj1]
    · rcases eq_or_lt_of_le (Nat.not_lt.mp hjm) with rfl | hmj
      · rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _), sub_self]; simp
      · rw [Nat.choose_eq_zero_of_lt hmj,
          Nat.choose_eq_zero_of_lt (hmj.trans (Nat.lt_succ_self j))]; simp

/-- At `x = 0`, `realBinom 0 j` equals `1` if `j = 0` and `0` otherwise. -/
theorem realBinom_zero_left (j : ℕ) : realBinom 0 j = if j = 0 then 1 else 0 := by
  rcases j with _ | j
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [← Nat.cast_zero, realBinom_nat, Nat.choose_zero_succ, Nat.cast_zero]

/-- The polynomial `(j!)⁻¹ * ∏ i ∈ range j, (X - C i)` in `Polynomial ℝ`. -/
noncomputable def realBinomPoly (j : ℕ) : Polynomial ℝ :=
  Polynomial.C ((j.factorial : ℝ)⁻¹) *
    ∏ i ∈ Finset.range j, (Polynomial.X - Polynomial.C (i : ℝ))

/-- Definitional expansion of `Krawtchouk.realBinomPoly`. -/
theorem realBinomPoly_def (j : ℕ) :
    realBinomPoly j =
      Polynomial.C ((j.factorial : ℝ)⁻¹) *
        ∏ i ∈ Finset.range j, (Polynomial.X - Polynomial.C (i : ℝ)) := rfl

/-- At `j = 0`, `realBinomPoly 0 = 1`. -/
@[simp, grind =]
theorem realBinomPoly_zero : realBinomPoly 0 = 1 := by simp [realBinomPoly_def]

/-- At `j = 1`, `realBinomPoly 1 = Polynomial.X`. -/
theorem realBinomPoly_one : realBinomPoly 1 = Polynomial.X := by simp [realBinomPoly_def]

/-- Evaluation of `realBinomPoly j` at `x : ℝ` equals `realBinom x j`. -/
@[simp]
theorem eval_realBinomPoly (j : ℕ) (x : ℝ) : (realBinomPoly j).eval x = realBinom x j := by
  rw [realBinomPoly_def, realBinom_def, eval_mul, eval_C, eval_prod, div_eq_inv_mul]
  exact congrArg _ (Finset.prod_congr rfl fun i _ ↦ by simp)

private lemma monic_prod_X_sub_nat (j : ℕ) :
    (∏ i ∈ Finset.range j, (Polynomial.X - Polynomial.C (i : ℝ))).Monic :=
  monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (i : ℝ)

/-- Leading coefficient of `realBinomPoly j` is `(j.factorial : ℝ)⁻¹`. -/
@[simp]
theorem leadingCoeff_realBinomPoly (j : ℕ) :
    (realBinomPoly j).leadingCoeff = (j.factorial : ℝ)⁻¹ := by
  rw [realBinomPoly_def, leadingCoeff_mul_monic (monic_prod_X_sub_nat j), leadingCoeff_C]

/-- Every `realBinomPoly j` is nonzero. -/
@[simp]
theorem realBinomPoly_ne_zero (j : ℕ) : realBinomPoly j ≠ 0 := by
  intro h
  have hlc := leadingCoeff_realBinomPoly j
  rw [h, leadingCoeff_zero] at hlc
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)) hlc.symm

/-- Exact natural degree `(realBinomPoly j).natDegree = j`. -/
@[simp]
theorem natDegree_realBinomPoly (j : ℕ) : (realBinomPoly j).natDegree = j := by
  have hc : Polynomial.C ((j.factorial : ℝ)⁻¹) ≠ 0 :=
    C_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)))
  rw [realBinomPoly_def, natDegree_mul hc (monic_prod_X_sub_nat j).ne_zero, natDegree_C,
    zero_add, natDegree_prod_of_monic (Finset.range j)
      (fun i : ℕ ↦ Polynomial.X - Polynomial.C (i : ℝ)) fun i _ ↦ monic_X_sub_C (i : ℝ)]
  simp_rw [natDegree_X_sub_C]
  simp

end RealBinom

/-! ### Part 2: Normalized Binary Krawtchouk Polynomials and Bridges -/

section RealPolyDefs

/-- Normalized binary Krawtchouk polynomial in `Polynomial ℝ`.
When `n < k`, `(n.choose k : ℝ)⁻¹ = 0`, so the polynomial is `0`. -/
noncomputable def realPoly (n k : ℕ) : Polynomial ℝ :=
  Polynomial.C ((n.choose k : ℝ)⁻¹) *
    ∑ j ∈ Finset.range (k + 1),
      Polynomial.C ((-1 : ℝ) ^ j) * realBinomPoly j *
        (realBinomPoly (k - j)).comp (Polynomial.C (n : ℝ) - Polynomial.X)

/-- Definitional expansion of `Krawtchouk.realPoly`. -/
theorem realPoly_def (n k : ℕ) :
    realPoly n k =
      Polynomial.C ((n.choose k : ℝ)⁻¹) *
        ∑ j ∈ Finset.range (k + 1),
          Polynomial.C ((-1 : ℝ) ^ j) * realBinomPoly j *
            (realBinomPoly (k - j)).comp (Polynomial.C (n : ℝ) - Polynomial.X) := rfl

/-- Normalized real binary Krawtchouk evaluation at `x : ℝ`. -/
noncomputable def realEval (n k : ℕ) (x : ℝ) : ℝ :=
  ((n.choose k : ℝ)⁻¹) *
    ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * realBinom x j * realBinom ((n : ℝ) - x) (k - j)

/-- Definitional expansion of `Krawtchouk.realEval`. -/
theorem realEval_def (n k : ℕ) (x : ℝ) :
    realEval n k x =
      ((n.choose k : ℝ)⁻¹) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ j * realBinom x j * realBinom ((n : ℝ) - x) (k - j) := rfl

/-- Simp expansion of `Krawtchouk.realEval`. -/
@[simp, grind =]
theorem realEval_eq_sum (n k : ℕ) (x : ℝ) :
    realEval n k x =
      ((n.choose k : ℝ)⁻¹) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ j * realBinom x j * realBinom ((n : ℝ) - x) (k - j) := rfl

/-- Evaluating `realPoly n k` at `x : ℝ` gives `realEval n k x`. -/
theorem realPoly_eval (n k : ℕ) (x : ℝ) : (realPoly n k).eval x = realEval n k x := by
  rw [realPoly_def, realEval_def, eval_mul, eval_C, eval_finsetSum]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
    simp only [eval_mul, eval_C, eval_realBinomPoly, eval_comp, eval_sub, eval_X])

/-- At degree `k = 0`, `realPoly n 0 = 1`. -/
@[simp, grind =]
theorem realPoly_zero (n : ℕ) : realPoly n 0 = 1 := by simp [realPoly_def]

/-- At degree `k = 0`, `realEval n 0 x = 1`. -/
theorem realEval_zero (n : ℕ) (x : ℝ) : realEval n 0 x = 1 := by simp

/-- At degree `k = 1` and `0 < n`, `realPoly n 1 = 1 - C (2 / n) * X`. -/
theorem realPoly_one {n : ℕ} (hn : 0 < n) :
    realPoly n 1 = 1 - Polynomial.C (2 / (n : ℝ)) * Polynomial.X := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [realPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_one_right, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one,
    realBinomPoly_zero, realBinomPoly_one, one_comp, X_comp, C_1, mul_one, one_mul, C_neg, neg_mul]
  rw [mul_add, mul_sub, ← C_mul, inv_mul_cancel₀ hn0, C_1, mul_neg,
    show Polynomial.C (2 / (n : ℝ)) = 2 * Polynomial.C ((n : ℝ)⁻¹) by
      rw [div_eq_mul_inv, C_mul, C_ofNat]]
  ring

/-- At degree `k = 1` and `0 < n`, `realEval n 1 x = 1 - 2 * x / n`. -/
theorem realEval_one {n : ℕ} (hn : 0 < n) (x : ℝ) : realEval n 1 x = 1 - 2 * x / (n : ℝ) := by
  rw [← realPoly_eval, realPoly_one hn, eval_sub, eval_one, eval_mul, eval_C, eval_X]
  ring

/-- When `n < k`, `realPoly n k = 0`. -/
theorem realPoly_eq_zero_of_lt {n k : ℕ} (hk : n < k) : realPoly n k = 0 := by
  rw [realPoly_def, Nat.choose_eq_zero_of_lt hk]; simp

/-- When `n < k`, `realEval n k x = 0`. -/
theorem realEval_eq_zero_of_lt {n k : ℕ} (hk : n < k) (x : ℝ) : realEval n k x = 0 := by
  rw [← realPoly_eval, realPoly_eq_zero_of_lt hk, eval_zero]

/-- At `x = 0` and `k ≤ n`, `realEval n k 0 = 1`. -/
theorem realEval_at_zero {n k : ℕ} (hk : k ≤ n) : realEval n k 0 = 1 := by
  rw [realEval_def, Finset.sum_eq_single 0]
  · simp only [pow_zero, realBinom_zero, Nat.sub_zero, sub_zero, realBinom_nat, mul_one, one_mul]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')
  · intro j _ hj0; simp [realBinom_zero_left j, hj0]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h0

/-- At `x = n` and `k ≤ n`, `realEval n k n = (-1) ^ k`. -/
theorem realEval_at_nat_len {n k : ℕ} (hk : k ≤ n) :
    realEval n k (n : ℝ) = (-1 : ℝ) ^ k := by
  rw [realEval_def, sub_self, Finset.sum_eq_single k]
  · simp only [Nat.sub_self, realBinom_zero, realBinom_nat, mul_one]
    rw [mul_left_comm, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'), mul_one]
  · intro j hj hjk
    have hkj : k - j ≠ 0 := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega
    simp [realBinom_zero_left (k - j), hkj]
  · intro hkmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hkmem

/-- Natural-number evaluation of `realEval` for `x ≤ n` in terms of `Nat.choose`. -/
theorem realEval_at_nat {n k x : ℕ} (hx : x ≤ n) :
    realEval n k (x : ℝ) =
      ((n.choose k : ℝ)⁻¹) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ j * (x.choose j : ℝ) * ((n - x).choose (k - j) : ℝ) := by
  rw [realEval_def]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
    rw [realBinom_nat, ← Nat.cast_sub hx, realBinom_nat])

/-- Bridge between `realEval` and `Krawtchouk.coeff 1 1 1` at natural `x ≤ n`. -/
theorem realEval_eq_coeff {n k x : ℕ} (hx : x ≤ n) :
    realEval n k (x : ℝ) = ((n.choose k : ℝ)⁻¹) * coeff (1 : ℝ) 1 1 k x n := by
  rw [realEval_at_nat hx, coeff_def]
  simp only [one_pow, one_mul, mul_one]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by ring)

/-- Bridge between `realEval` and `TauCeti.krawtchouk 2` at natural `x ≤ n`. -/
theorem realEval_eq_tauCeti {n k x : ℕ} (hx : x ≤ n) :
    realEval n k (x : ℝ) = ((n.choose k : ℝ)⁻¹) * (TauCeti.krawtchouk 2 n k x : ℝ) := by
  rw [realEval_eq_coeff hx, coeff_one_one_one_eq_tauCeti_two]

end RealPolyDefs

/-! ### Part 3: Degree, Leading Coefficient, Symmetry, Reflection, and Orthogonality -/

section DegreeSymmOrtho

private noncomputable def realPolyTerm (n k j : ℕ) : Polynomial ℝ :=
  Polynomial.C ((-1 : ℝ) ^ j) * realBinomPoly j *
    (realBinomPoly (k - j)).comp (Polynomial.C (n : ℝ) - Polynomial.X)

private lemma natDegree_C_sub_X (n : ℕ) : (Polynomial.C (n : ℝ) - Polynomial.X).natDegree = 1 := by
  rw [show Polynomial.C (n : ℝ) - Polynomial.X = -(Polynomial.X - Polynomial.C (n : ℝ)) by ring,
    natDegree_neg, natDegree_X_sub_C]

private lemma leadingCoeff_C_sub_X (n : ℕ) :
    (Polynomial.C (n : ℝ) - Polynomial.X).leadingCoeff = -1 := by
  rw [show Polynomial.C (n : ℝ) - Polynomial.X = -(Polynomial.X - Polynomial.C (n : ℝ)) by ring,
    leadingCoeff_neg, leadingCoeff_X_sub_C]

private lemma natDegree_realPolyTerm {n k j : ℕ} (hj : j ≤ k) :
    (realPolyTerm n k j).natDegree = k := by
  have hc : Polynomial.C ((-1 : ℝ) ^ j) ≠ 0 := C_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  have hcomp_lc :
      ((realBinomPoly (k - j)).comp (Polynomial.C (n : ℝ) - Polynomial.X)).leadingCoeff =
        ((k - j).factorial : ℝ)⁻¹ * (-1 : ℝ) ^ (k - j) := by
    rw [leadingCoeff_comp (by rw [natDegree_C_sub_X]; exact one_ne_zero),
      leadingCoeff_realBinomPoly, leadingCoeff_C_sub_X, natDegree_realBinomPoly]
  have hcomp_ne : (realBinomPoly (k - j)).comp (Polynomial.C (n : ℝ) - Polynomial.X) ≠ 0 := by
    intro h; rw [h, leadingCoeff_zero] at hcomp_lc
    exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
      (pow_ne_zero _ (by norm_num)) hcomp_lc.symm
  rw [realPolyTerm, natDegree_mul (mul_ne_zero hc (realBinomPoly_ne_zero j)) hcomp_ne,
    natDegree_mul hc (realBinomPoly_ne_zero j), natDegree_C, zero_add, natDegree_realBinomPoly,
    natDegree_comp, natDegree_realBinomPoly, natDegree_C_sub_X, mul_one, Nat.add_sub_of_le hj]

private lemma coeff_realPolyTerm {n k j : ℕ} (hj : j ≤ k) :
    (realPolyTerm n k j).coeff k =
      (-1 : ℝ) ^ k * ((j.factorial : ℝ)⁻¹ * ((k - j).factorial : ℝ)⁻¹) := by
  have hlc : (realPolyTerm n k j).coeff k = (realPolyTerm n k j).leadingCoeff := by
    conv_rhs => rw [Polynomial.leadingCoeff, natDegree_realPolyTerm (n := n) hj]
  rw [hlc, realPolyTerm, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C,
    leadingCoeff_realBinomPoly,
    leadingCoeff_comp (by rw [natDegree_C_sub_X]; exact one_ne_zero), leadingCoeff_realBinomPoly,
    leadingCoeff_C_sub_X, natDegree_realBinomPoly]
  have hsgn : (-1 : ℝ) ^ (k - j) * (-1 : ℝ) ^ j = (-1 : ℝ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  rw [show ((-1 : ℝ) ^ j * (j.factorial : ℝ)⁻¹) *
        (((k - j).factorial : ℝ)⁻¹ * (-1 : ℝ) ^ (k - j)) =
      ((-1 : ℝ) ^ (k - j) * (-1 : ℝ) ^ j) *
        ((j.factorial : ℝ)⁻¹ * ((k - j).factorial : ℝ)⁻¹) by ring, hsgn]

private lemma coeff_k_sum_realPolyTerm (n k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), realPolyTerm n k j).coeff k =
      (-2 : ℝ) ^ k / (k.factorial : ℝ) := by
  rw [finsetSum_coeff]
  have hsum : ∑ j ∈ Finset.range (k + 1), (realPolyTerm n k j).coeff k =
      (-1 : ℝ) ^ k * (k.factorial : ℝ)⁻¹ * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [coeff_realPolyTerm hjk]
    have hch : (k.choose j : ℝ) * (j.factorial : ℝ) * ((k - j).factorial : ℝ) =
        (k.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
    have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hkjf : ((k - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hchk : (k.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjk).ne'
    rw [← hch]
    field_simp [hjf, hkjf, hkf, hchk]
  rw [hsum, show ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) = (2 : ℝ) ^ k by
    exact_mod_cast Nat.sum_range_choose k, div_eq_inv_mul,
    show (-2 : ℝ) ^ k = (-1 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; ring]
  ring

/-- The coefficient of `X^k` in `realPoly n k` is `(-2)^k / (C(n, k) * k!)`. -/
theorem coeff_natDegree_realPoly (n k : ℕ) :
    (realPoly n k).coeff k = (-2 : ℝ) ^ k / ((n.choose k : ℝ) * (k.factorial : ℝ)) := by
  rw [realPoly_def]
  change (Polynomial.C ((n.choose k : ℝ)⁻¹) *
    ∑ j ∈ Finset.range (k + 1), realPolyTerm n k j).coeff k = _
  rw [coeff_C_mul, coeff_k_sum_realPolyTerm]
  ring

/-- Exact natural degree `(realPoly n k).natDegree = k` for `k ≤ n`. -/
theorem natDegree_realPoly {n k : ℕ} (hk : k ≤ n) : (realPoly n k).natDegree = k := by
  have hle : (realPoly n k).natDegree ≤ k := by
    rw [realPoly_def]
    exact (natDegree_C_mul_le _ _).trans ((natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦
      (natDegree_realPolyTerm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).le))
  have hcne : (realPoly n k).coeff k ≠ 0 := by
    rw [coeff_natDegree_realPoly]
    exact div_ne_zero (pow_ne_zero _ (by norm_num))
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
  exact natDegree_eq_of_le_of_coeff_ne_zero hle hcne

/-- Nonvanishing `realPoly n k ≠ 0` for `k ≤ n`. -/
theorem realPoly_ne_zero {n k : ℕ} (hk : k ≤ n) : realPoly n k ≠ 0 := by
  intro h
  have h0 : (realPoly n k).coeff k = 0 := by rw [h, Polynomial.coeff_zero]
  rw [coeff_natDegree_realPoly] at h0
  exact div_ne_zero (pow_ne_zero _ (by norm_num))
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))) h0

/-- Leading coefficient of `realPoly n k` for `k ≤ n` is `(-2)^k / (C(n, k) * k!)`. -/
theorem leadingCoeff_realPoly {n k : ℕ} (hk : k ≤ n) :
    (realPoly n k).leadingCoeff = (-2 : ℝ) ^ k / ((n.choose k : ℝ) * (k.factorial : ℝ)) := by
  rw [leadingCoeff, natDegree_realPoly hk, coeff_natDegree_realPoly]

private lemma choose_triple_symm {n k x j : ℕ} (hk : k ≤ n) (hx : x ≤ n)
    (hjk : j ≤ k) (hjx : j ≤ x) :
    n.choose x * x.choose j * (n - x).choose (k - j) =
      n.choose k * k.choose j * (n - k).choose (x - j) := by
  rw [Nat.choose_mul hjx, Nat.choose_mul hjk, mul_assoc, mul_assoc]
  congr 1
  by_cases hkx : k - j ≤ n - x
  · have h1 := Nat.choose_mul (n := n - j) (k := x - j + (k - j)) (s := x - j)
      (Nat.le_add_right _ _)
    have h2 := Nat.choose_mul (n := n - j) (k := k - j + (x - j)) (s := k - j)
      (Nat.le_add_right _ _)
    rw [Nat.add_sub_cancel_left, show n - j - (x - j) = n - x by omega] at h1
    rw [Nat.add_sub_cancel_left, show n - j - (k - j) = n - k by omega] at h2
    rw [← h1, ← h2, add_comm (x - j) (k - j), Nat.choose_symm_add (a := k - j) (b := x - j)]
  · have hlt1 : n - x < k - j := by omega
    have hlt2 : n - k < x - j := by omega
    rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2, mul_zero, mul_zero]

/-- Symmetry `realEval n k x = realEval n x k` for `k ≤ n` and `x ≤ n`. -/
theorem realEval_symm {n k x : ℕ} (hk : k ≤ n) (hx : x ≤ n) :
    realEval n k (x : ℝ) = realEval n x (k : ℝ) := by
  have hnk : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have hnx : (n.choose x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hx).ne'
  rw [realEval_at_nat hx, realEval_at_nat hk]
  have hmin : ∀ a b : ℕ,
      ∑ j ∈ Finset.range (a + 1), (-1 : ℝ) ^ j * (b.choose j : ℝ) * ((n - b).choose (a - j) : ℝ) =
        ∑ j ∈ Finset.range (min a b + 1),
          (-1 : ℝ) ^ j * (b.choose j : ℝ) * ((n - b).choose (a - j) : ℝ) := fun a b ↦ by
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.min_le_left a b)))
      fun j hj hnot ↦ ?_
    simp only [Finset.mem_range] at hj hnot
    simp [Nat.choose_eq_zero_of_lt (by omega : b < j)]
  rw [hmin k x, hmin x k, min_comm x k]
  set S1 := ∑ j ∈ Finset.range (min k x + 1),
    (-1 : ℝ) ^ j * (x.choose j : ℝ) * ((n - x).choose (k - j) : ℝ)
  set S2 := ∑ j ∈ Finset.range (min k x + 1),
    (-1 : ℝ) ^ j * (k.choose j : ℝ) * ((n - k).choose (x - j) : ℝ)
  have h12 : (n.choose x : ℝ) * S1 = (n.choose k : ℝ) * S2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ min k x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hnat : ((n.choose x * x.choose j * (n - x).choose (k - j) : ℕ) : ℝ) =
        ((n.choose k * k.choose j * (n - k).choose (x - j) : ℕ) : ℝ) := by
      exact_mod_cast choose_triple_symm hk hx (hjm.trans (Nat.min_le_left k x))
        (hjm.trans (Nat.min_le_right k x))
    push_cast at hnat; linear_combination (-1 : ℝ) ^ j * hnat
  calc (n.choose k : ℝ)⁻¹ * S1
      = ((n.choose k : ℝ)⁻¹ * (n.choose x : ℝ)⁻¹) * ((n.choose x : ℝ) * S1) := by
          field_simp [hnk, hnx]
    _ = ((n.choose k : ℝ)⁻¹ * (n.choose x : ℝ)⁻¹) * ((n.choose k : ℝ) * S2) := by rw [h12]
    _ = (n.choose x : ℝ)⁻¹ * S2 := by field_simp [hnk, hnx]

/-- Reflection symmetry `(realPoly n k).comp (C n - X) = (-1) ^ k • realPoly n k`. -/
theorem realPoly_comp_sub (n k : ℕ) :
    (realPoly n k).comp (Polynomial.C (n : ℝ) - Polynomial.X) = (-1 : ℝ) ^ k • realPoly n k := by
  have hsub : (Polynomial.C (n : ℝ) - Polynomial.X).comp
      (Polynomial.C (n : ℝ) - Polynomial.X) = Polynomial.X := by simp [sub_comp, X_comp]
  rw [realPoly_def, mul_comp, C_comp, Polynomial.sum_comp, smul_eq_C_mul, mul_left_comm]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show k + 1 - 1 - j = k - j by omega]
  simp only [mul_comp, C_comp, comp_assoc, hsub, comp_X, Nat.sub_sub_self hjk]
  have hsgn : (-1 : ℝ) ^ (k - j) = (-1 : ℝ) ^ k * (-1 : ℝ) ^ j := by
    calc (-1 : ℝ) ^ (k - j) = (-1 : ℝ) ^ (k - j) * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
      _ = (-1 : ℝ) ^ k * (-1 : ℝ) ^ j := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hjk]
  rw [hsgn, C_mul]
  ring

/-- Pointwise reflection symmetry `realEval n k (n - x) = (-1) ^ k * realEval n k x`. -/
theorem realEval_sub (n k : ℕ) (x : ℝ) :
    realEval n k ((n : ℝ) - x) = (-1 : ℝ) ^ k * realEval n k x := by
  have h := congrArg (fun P : Polynomial ℝ ↦ P.eval x) (realPoly_comp_sub n k)
  simpa [eval_comp, realPoly_eval, smul_eq_C_mul] using h

private lemma coeff_two_half_half_eq (k j n : ℕ) :
    coeff (2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) k j n = coeff (1 : ℝ) 1 1 k j n := by
  rw [coeff_def, coeff_def, one_pow, one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [one_pow, mul_one]
  have hhalf : (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ (k - i) = (1 / 2 : ℝ) ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hik]
  calc (2 : ℝ) ^ k * (((n - j).choose (k - i) : ℝ) * (j.choose i : ℝ) * (-1 : ℝ) ^ i *
          (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ (k - i))
      = ((2 : ℝ) * (1 / 2 : ℝ)) ^ k *
          (((n - j).choose (k - i) : ℝ) * (j.choose i : ℝ) * (-1 : ℝ) ^ i) := by
          rw [mul_pow, ← hhalf]; ring
    _ = ((n - j).choose (k - i) : ℝ) * (j.choose i : ℝ) * (-1 : ℝ) ^ i := by norm_num

/-- Discrete binomial orthogonality of `realEval` over `{0, ..., n}` for `k, m ≤ n`:
`∑ j ≤ n, C(n, j) * realEval n k j * realEval n m j = if k = m then 2^n / C(n, k) else 0`. -/
theorem sum_choose_mul_realEval {n k m : ℕ} (hk : k ≤ n) (hm : m ≤ n) :
    ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * realEval n k (j : ℝ) * realEval n m (j : ℝ) =
      if k = m then (2 : ℝ) ^ n / (n.choose k : ℝ) else 0 := by
  have horth := binomialInner_coeff (2 : ℝ) ⟨k, Nat.lt_succ_of_le hk⟩
    ⟨m, Nat.lt_succ_of_le hm⟩ (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [binomialInner_def, binomialExpectation_def,
    show bernoulliVar (2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) = 1 by rw [bernoulliVar_eq]; norm_num,
    one_pow, mul_one] at horth
  have hlhs :
      (1 / 2 : ℝ) ^ n * ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * coeff (1 : ℝ) 1 1 k j n * coeff (1 : ℝ) 1 1 m j n =
        if k = m then (n.choose k : ℝ) else 0 := by
    rw [Finset.mul_sum]
    have heq :
        ∑ j ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ n *
            ((n.choose j : ℝ) * coeff (1 : ℝ) 1 1 k j n * coeff (1 : ℝ) 1 1 m j n) =
          ∑ x : Fin (n + 1), (n.choose (x : ℕ) : ℝ) *
            (coeff (2 : ℝ) (1 / 2) (1 / 2) k (x : ℕ) n *
              coeff (2 : ℝ) (1 / 2) (1 / 2) m (x : ℕ) n) *
            (1 / 2 : ℝ) ^ (n - (x : ℕ)) * (1 / 2 : ℝ) ^ (x : ℕ) := by
      rw [Fin.sum_univ_eq_sum_range (n := n + 1) (f := fun x : ℕ ↦
        (n.choose x : ℝ) * (coeff (2 : ℝ) (1 / 2) (1 / 2) k x n *
          coeff (2 : ℝ) (1 / 2) (1 / 2) m x n) * (1 / 2 : ℝ) ^ (n - x) * (1 / 2 : ℝ) ^ x)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [coeff_two_half_half_eq, coeff_two_half_half_eq, mul_assoc _ ((1 / 2 : ℝ) ^ (n - j)),
        ← pow_add, Nat.sub_add_cancel hjn]
      ring
    rw [heq, horth]
    by_cases hkm : k = m
    · subst hkm; simp
    · have hne : (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) ≠ ⟨m, Nat.lt_succ_of_le hm⟩ :=
        fun h ↦ hkm (congrArg Fin.val h)
      simp [hkm, hne]
  have h2 := congrArg ((2 : ℝ) ^ n * ·) hlhs
  rw [← mul_assoc, ← mul_pow, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_pow,
    one_mul] at h2
  have hrew :
      ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * realEval n k (j : ℝ) * realEval n m (j : ℝ) =
        ((n.choose k : ℝ)⁻¹ * (n.choose m : ℝ)⁻¹) *
          ∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) * coeff (1 : ℝ) 1 1 k j n * coeff (1 : ℝ) 1 1 m j n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [realEval_eq_coeff hjle, realEval_eq_coeff hjle]
    ring
  rw [hrew, h2]
  split_ifs with hkm
  · subst hkm
    have hnk : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
    field_simp [hnk]
  · simp

private lemma exists_sum_C_mul_realPoly_of_degree_lt {n k : ℕ} (hk : k ≤ n) :
    ∀ {m : ℕ}, m ≤ k → ∀ {Q : Polynomial ℝ}, Q.degree < (m : WithBot ℕ) →
      ∃ α : ℕ → ℝ, Q = ∑ i ∈ Finset.range m, Polynomial.C (α i) * realPoly n i := by
  intro m
  induction m with
  | zero =>
    intro _ Q hQ
    refine ⟨fun _ ↦ 0, ?_⟩
    rw [Finset.sum_range_zero]
    by_contra hne
    rw [degree_eq_natDegree hne] at hQ
    exact Nat.not_lt_zero _ (WithBot.coe_lt_coe.mp hQ)
  | succ m ih =>
    intro hm Q hQ
    have hmn : m ≤ n := (Nat.le_of_succ_le hm).trans hk
    have hPne := realPoly_ne_zero hmn
    have hPdeg := natDegree_realPoly hmn
    let c : ℝ := Q.coeff m / (realPoly n m).leadingCoeff
    let R : Polynomial ℝ := Q - Polynomial.C c * realPoly n m
    have hRdeg : R.degree < (m : WithBot ℕ) := by
      by_contra hge; push Not at hge
      have hRne : R ≠ 0 := degree_ne_bot.mp (ne_of_gt ((WithBot.bot_lt_coe m).trans_le hge))
      have hRm : m ≤ R.natDegree := by
        rw [degree_eq_natDegree hRne] at hge; exact WithBot.coe_le_coe.mp hge
      have hQle : Q.natDegree ≤ m := by
        by_cases hQ0 : Q = 0
        · simp [hQ0]
        · rw [degree_eq_natDegree hQ0] at hQ; exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hQ)
      have hRlt : R.natDegree ≤ m :=
        (natDegree_sub_le _ _).trans (max_le hQle ((natDegree_C_mul_le _ _).trans hPdeg.le))
      have hRlc : R.leadingCoeff = 0 := by
        rw [Polynomial.leadingCoeff, le_antisymm hRlt hRm]
        dsimp only [R, c]
        have hpc : (realPoly n m).coeff m = (realPoly n m).leadingCoeff := by
          conv_rhs => rw [Polynomial.leadingCoeff, hPdeg]
        rw [coeff_sub, coeff_C_mul, hpc,
          div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hPne), sub_self]
      exact leadingCoeff_ne_zero.mpr hRne hRlc
    obtain ⟨α, hα⟩ := ih (Nat.le_of_succ_le hm) hRdeg
    refine ⟨fun i ↦ if i < m then α i else c, ?_⟩
    rw [Finset.sum_range_succ]; dsimp only
    rw [show (if m < m then α m else c) = c by simp]
    have hsum : ∑ i ∈ Finset.range m, Polynomial.C (if i < m then α i else c) * realPoly n i = R :=
      (Finset.sum_congr rfl fun i hi ↦ by simp [Finset.mem_range.mp hi]).trans hα.symm
    rw [hsum]
    exact (sub_add_cancel Q (Polynomial.C c * realPoly n m)).symm

/-- Orthogonality of `realEval n k` (`k ≤ n`) against any polynomial `Q` of degree `< k`. -/
theorem sum_choose_mul_realEval_mul_poly_eval_eq_zero {n k : ℕ} (hk : k ≤ n)
    {Q : Polynomial ℝ} (hQ : Q.degree < (k : WithBot ℕ)) :
    ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * Q.eval (j : ℝ) * realEval n k (j : ℝ) = 0 := by
  obtain ⟨α, hα⟩ := exists_sum_C_mul_realPoly_of_degree_lt hk le_rfl hQ
  have hsum :
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * Q.eval (j : ℝ) * realEval n k (j : ℝ) =
        ∑ i ∈ Finset.range k, α i * ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * realEval n i (j : ℝ) * realEval n k (j : ℝ) := by
    calc ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * Q.eval (j : ℝ) * realEval n k (j : ℝ)
        = ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range k,
            α i * ((n.choose j : ℝ) * realEval n i (j : ℝ) * realEval n k (j : ℝ)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hα, eval_finsetSum, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [eval_mul, eval_C, realPoly_eval]; ring
      _ = ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range (n + 1),
            α i * ((n.choose j : ℝ) * realEval n i (j : ℝ) * realEval n k (j : ℝ)) :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hsum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hik : i < k := Finset.mem_range.mp hi
  rw [sum_choose_mul_realEval (hik.le.trans hk) hk,
    show (if i = k then (2 : ℝ) ^ n / (n.choose i : ℝ) else 0) = 0 by simp [hik.ne], mul_zero]

/-- Orthogonality of `realEval n k` (`k ≤ n`) against any polynomial `Q` with `Q.natDegree < k`. -/
theorem sum_choose_mul_realEval_mul_poly_eval_eq_zero_of_natDegree {n k : ℕ} (hk : k ≤ n)
    {Q : Polynomial ℝ} (hQ : Q.natDegree < k) :
    ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * Q.eval (j : ℝ) * realEval n k (j : ℝ) = 0 :=
  sum_choose_mul_realEval_mul_poly_eval_eq_zero hk <| by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · rw [degree_eq_natDegree hQ0]; exact WithBot.coe_lt_coe.mpr hQ

end DegreeSymmOrtho

/-! ### Part 4: Three-Term Recurrence -/

section ThreeTermRecurrence

private lemma genFun_ode {n j : ℕ} (hj : j ≤ n) :
    (1 - Polynomial.X ^ 2) *
        (genFun (1 : Polynomial ℝ) 1 1 Polynomial.X j n).derivative =
      (Polynomial.C ((n : ℝ) - 2 * (j : ℝ)) - Polynomial.C (n : ℝ) * Polynomial.X) *
        genFun (1 : Polynomial ℝ) 1 1 Polynomial.X j n := by
  rw [genFun_def]
  simp only [one_mul, mul_one]
  set A : Polynomial ℝ := 1 + Polynomial.X
  set B : Polynomial ℝ := 1 - Polynomial.X
  have hAB : (1 - Polynomial.X ^ 2) = A * B := by simp [A, B]; ring
  rw [derivative_mul, derivative_pow, derivative_pow,
    show A.derivative = 1 by simp [A], show B.derivative = -1 by simp [B],
    mul_one, mul_neg_one, mul_add]
  have h1 : (1 - Polynomial.X ^ 2) *
      (Polynomial.C ((n - j : ℕ) : ℝ) * A ^ (n - j - 1) * B ^ j) =
      Polynomial.C ((n - j : ℕ) : ℝ) * B * (A ^ (n - j) * B ^ j) := by
    by_cases hnj : n - j = 0
    · simp [hnj]
    · have hpow : A * A ^ (n - j - 1) = A ^ (n - j) := by
        rw [← _root_.pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hnj)]
      rw [hAB]; linear_combination Polynomial.C ((n - j : ℕ) : ℝ) * B * B ^ j * hpow
  have h2 : (1 - Polynomial.X ^ 2) *
      (A ^ (n - j) * -(Polynomial.C (j : ℝ) * B ^ (j - 1))) =
      -(Polynomial.C (j : ℝ) * A * (A ^ (n - j) * B ^ j)) := by
    by_cases hj0 : j = 0
    · simp [hj0]
    · have hpow : B * B ^ (j - 1) = B ^ j := by
        rw [← _root_.pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)]
      rw [hAB]; linear_combination -Polynomial.C (j : ℝ) * A * A ^ (n - j) * hpow
  rw [h1, h2, ← sub_eq_add_neg, ← sub_mul]
  congr 1
  have hcast : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub hj
  rw [hcast]
  simp only [A, B, C_sub, C_mul, C_ofNat]
  ring

private lemma coeff_three_term_at_nat {n k j : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) (hj : j ≤ n) :
    ((n : ℝ) - 2 * (j : ℝ)) * coeff (1 : ℝ) 1 1 k j n =
      ((k + 1 : ℕ) : ℝ) * coeff (1 : ℝ) 1 1 (k + 1) j n +
        ((n - k + 1 : ℕ) : ℝ) * coeff (1 : ℝ) 1 1 (k - 1) j n := by
  set G : Polynomial ℝ := genFun (1 : Polynomial ℝ) 1 1 Polynomial.X j n
  have hGsum : G = ∑ m ∈ Finset.range (n + 1),
      Polynomial.X ^ m * Polynomial.C (coeff (1 : ℝ) 1 1 m j n) := by
    dsimp only [G]
    rw [genFun_eq_sum (1 : Polynomial ℝ) 1 1 Polynomial.X hj]
    exact Finset.sum_congr rfl fun m _ ↦ by
      have hm := map_coeff (Polynomial.C : ℝ →+* Polynomial ℝ) 1 1 1 m j n
      simpa using congrArg (Polynomial.X ^ m * ·) hm.symm
  have hGcoeff : ∀ m ≤ n, G.coeff m = coeff (1 : ℝ) 1 1 m j n := fun m hm ↦ by
    rw [hGsum, finsetSum_coeff, Finset.sum_eq_single m]
    · rw [mul_comm, coeff_C_mul, coeff_X_pow_self, mul_one]
    · intro i _ him
      rw [mul_comm, coeff_C_mul, coeff_X_pow]
      simp [him.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hnot
  have hode := congrArg (fun P : Polynomial ℝ ↦ P.coeff k) (genFun_ode hj)
  have hlhs : ((1 - Polynomial.X ^ 2) * G.derivative).coeff k =
      ((k + 1 : ℕ) : ℝ) * G.coeff (k + 1) - ((k - 1 : ℕ) : ℝ) * G.coeff (k - 1) := by
    rw [sub_mul, one_mul, coeff_sub, coeff_derivative]
    have hX2 : (Polynomial.X ^ 2 * G.derivative).coeff k =
        ((k - 1 : ℕ) : ℝ) * G.coeff (k - 1) := by
      rcases lt_or_ge k 2 with hk2 | hk2
      · obtain rfl : k = 1 := by omega
        simp [coeff_X_pow_mul']
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        rw [coeff_X_pow_mul, coeff_derivative]; simp; ring
    rw [hX2]; push_cast; ring
  have hrhs : ((Polynomial.C ((n : ℝ) - 2 * (j : ℝ)) - Polynomial.C (n : ℝ) * Polynomial.X) *
      G).coeff k =
      ((n : ℝ) - 2 * (j : ℝ)) * G.coeff k - (n : ℝ) * G.coeff (k - 1) := by
    rw [sub_mul, coeff_sub, coeff_C_mul, mul_assoc, coeff_C_mul]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp
  rw [hlhs, hrhs, hGcoeff (k + 1) hkn, hGcoeff (k - 1) (by omega), hGcoeff k (by omega)] at hode
  have hnk : ((n - k + 1 : ℕ) : ℝ) = (n : ℝ) - ((k - 1 : ℕ) : ℝ) := by
    rw [← Nat.cast_sub (by omega : k - 1 ≤ n)]; congr 1; omega
  rw [hnk]; linarith

private lemma realEval_three_term_at_nat {n k j : ℕ} (hkn : k + 1 ≤ n) (hj : j ≤ n) :
    ((n : ℝ) - 2 * (j : ℝ)) * realEval n k (j : ℝ) =
      ((n : ℝ) - (k : ℝ)) * realEval n (k + 1) (j : ℝ) +
        (k : ℝ) * realEval n (k - 1) (j : ℝ) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hn0 : 0 < n := by omega
    rw [Nat.zero_sub, Nat.cast_zero, zero_mul, add_zero, sub_zero, realEval_zero,
      realEval_one hn0, mul_one]
    field_simp [Nat.cast_ne_zero.mpr hn0.ne']
  · have hrec := coeff_three_term_at_nat (Nat.one_le_iff_ne_zero.mpr hk0) hkn hj
    have hch1 : ((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) =
        ((n : ℝ) - (k : ℝ)) * (n.choose k : ℝ) := by
      have hc : (((k + 1) * n.choose (k + 1) : ℕ) : ℝ) = (((n - k) * n.choose k : ℕ) : ℝ) := by
        exact_mod_cast (by rw [mul_comm, Nat.choose_succ_right_eq, mul_comm] :
          (k + 1) * n.choose (k + 1) = (n - k) * n.choose k)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ n)] at hc
      exact hc
    have hch2 : ((n - k + 1 : ℕ) : ℝ) * (n.choose (k - 1) : ℝ) =
        (k : ℝ) * (n.choose k : ℝ) := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hn2 : (m + 1) * n.choose (m + 1) = (n - m) * n.choose m := by
        rw [mul_comm, Nat.choose_succ_right_eq, mul_comm]
      rw [show n - (m + 1) + 1 = n - m by omega, Nat.add_sub_cancel]
      exact_mod_cast hn2.symm
    have hck : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hck1 : (n.choose (k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
    have hck0 : (n.choose (k - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    rw [realEval_eq_coeff hj, realEval_eq_coeff hj, realEval_eq_coeff hj]
    field_simp [hck, hck1, hck0]
    linear_combination (n.choose (k + 1) : ℝ) * (n.choose (k - 1) : ℝ) * hrec +
      coeff (1 : ℝ) 1 1 (k + 1) j n * (n.choose (k - 1) : ℝ) * hch1 +
      coeff (1 : ℝ) 1 1 (k - 1) j n * (n.choose (k + 1) : ℝ) * hch2

/-- Three-term recurrence for `realPoly` when `k + 1 ≤ n`. -/
theorem realPoly_three_term_recurrence {n k : ℕ} (hk : k + 1 ≤ n) :
    (Polynomial.C (n : ℝ) - 2 * Polynomial.X) * realPoly n k =
      ((n : ℝ) - (k : ℝ)) • realPoly n (k + 1) + (k : ℝ) • realPoly n (k - 1) := by
  let L : Polynomial ℝ := (Polynomial.C (n : ℝ) - 2 * Polynomial.X) * realPoly n k
  let R : Polynomial ℝ :=
    ((n : ℝ) - (k : ℝ)) • realPoly n (k + 1) + (k : ℝ) • realPoly n (k - 1)
  have hLdeg : L.natDegree ≤ n := by
    have h1 : (Polynomial.C (n : ℝ) - 2 * Polynomial.X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    exact natDegree_mul_le.trans (by rw [natDegree_realPoly (by omega)]; omega)
  have hRdeg : R.natDegree ≤ n := (natDegree_add_le _ _).trans
    (max_le ((natDegree_smul_le _ _).trans ((natDegree_realPoly hk).le.trans hk))
      ((natDegree_smul_le _ _).trans ((natDegree_realPoly (by omega)).le.trans (by omega))))
  let s : Finset ℝ := (Finset.range (n + 1)).image (Nat.cast : ℕ → ℝ)
  have hs : ∀ x ∈ s, L.eval x = R.eval x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    simp only [L, R, eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_ofNat,
      eval_smul, smul_eq_mul, realPoly_eval]
    exact realEval_three_term_at_nat hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hcard : n < s.card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_self n
  by_contra hne
  have hsub : L - R ≠ 0 := sub_ne_zero.mpr hne
  have hle : s.card ≤ (L - R).natDegree := card_le_degree_of_subset_roots fun x hx ↦
    (mem_roots hsub).mpr (by simpa [IsRoot, sub_eq_zero] using hs x (Finset.mem_def.mpr hx))
  have hdeg : (L - R).natDegree ≤ max L.natDegree R.natDegree := natDegree_sub_le L R
  omega

/-- Pointwise three-term recurrence for `realEval` when `k + 1 ≤ n`. -/
theorem realEval_three_term_recurrence {n k : ℕ} (hk : k + 1 ≤ n) (x : ℝ) :
    ((n : ℝ) - 2 * x) * realEval n k x =
      ((n : ℝ) - (k : ℝ)) * realEval n (k + 1) x + (k : ℝ) * realEval n (k - 1) x := by
  have h := congrArg (fun P : Polynomial ℝ ↦ P.eval x) (realPoly_three_term_recurrence hk)
  simpa [realPoly_eval, smul_eq_C_mul] using h

end ThreeTermRecurrence

end Krawtchouk
