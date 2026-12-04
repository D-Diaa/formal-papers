module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Taylor--Logarithm Approximation for Zero-Free Polynomials

Formal logarithmic derivatives at `0` (`Polynomial.logDerivAtZero`), the degree-$\le m$
Taylor--logarithm polynomial (`Polynomial.logTaylorPoly`), a computable $O(m^2)$ dynamic
programming reconstruction (`Polynomial.logTaylorCoeffsFromDerivs`) from `[p(0), ..., p^{(m)}(0)]`,
and quantitative exponential approximation bounds for complex polynomials zero-free on an open disk
centered at `0`.

## Main declarations

- `Polynomial.logDerivAtZero`, `Polynomial.logDerivAtZero_def`, `Polynomial.logDerivAtZero_zero`,
  `Polynomial.logDerivAtZero_succ`, `Polynomial.logDerivAtZero_one`,
  `Polynomial.eval_zero_mul_logDerivAtZero_add_sum`,
  `Polynomial.sum_choose_logDerivAtZero_mul_eval_zero`,
  `Polynomial.eq_logDerivAtZero_of_recurrence`, `Polynomial.logDerivAtZero_C`,
  `Polynomial.logDerivAtZero_zero_left`, `Polynomial.logDerivAtZero_one_left`,
  `Polynomial.logDerivAtZero_C_mul`, `Polynomial.logDerivAtZero_mul`,
  `Polynomial.logDerivAtZero_multiset_prod`, `Polynomial.logDerivAtZero_finset_prod`,
  `Polynomial.logDerivAtZero_one_sub_C_mul_X`,
  `Polynomial.Splits.eq_eval_zero_mul_prod_one_sub_inv_mul_X`,
  `Polynomial.Splits.logDerivAtZero_eq_neg_factorial_mul_sum_roots`,
  `Polynomial.logDerivAtZero_eq_neg_factorial_mul_sum_roots`.
- `Polynomial.logTaylorPoly`, `Polynomial.logTaylorPoly_def`, `Polynomial.logTaylorPoly_zero`,
  `Polynomial.logTaylorPoly_succ`, `Polynomial.eval_logTaylorPoly`,
  `Polynomial.eval_logTaylorPoly_zero`, `Polynomial.coeff_logTaylorPoly`,
  `Polynomial.degree_logTaylorPoly_le`, `Polynomial.natDegree_logTaylorPoly_le`,
  `Polynomial.logTaylorPoly_C_mul`, `Polynomial.logTaylorPoly_mul`,
  `Polynomial.eval_logTaylorPoly_one_sub_C_mul_X_eq_logTaylor`,
  `Polynomial.eval_logTaylorPoly_eq_sum_logTaylor`.
- `Polynomial.logTaylorCoeffsFromDerivs`, `Polynomial.logTaylorCoeffsFromDerivs_def`,
  `Polynomial.length_logTaylorCoeffsFromDerivs`, `Polynomial.logTaylorCoeffsFromDerivs_ofFn`,
  `Polynomial.getElem_logTaylorCoeffsFromDerivs_ofFn`,
  `Polynomial.logTaylorPoly_eq_sum_logTaylorCoeffsFromDerivs`, `Polynomial.logTaylorOpCount`,
  `Polynomial.logTaylorOpCount_def`, `Polynomial.logTaylorOpCount_eq`,
  `Polynomial.logTaylorOpCount_le_sq`, `Polynomial.logTaylorOpCount_eq_foldl`.
- `Polynomial.logTaylorOrder`, `Polynomial.logTaylorOrder_def`, `Polynomial.logTaylorOrder_pos`,
  `Polynomial.logTaylorOrder_mono_left`, `Polynomial.logTaylorOrder_le`,
  `Polynomial.logTaylorOrder_le_div_delta`,
  `Polynomial.exists_exp_eq_eval_and_norm_sub_logTaylorPoly_le`,
  `Polynomial.norm_exp_logTaylorPoly_sub_le_of_le`, `Polynomial.norm_exp_logTaylorPoly_sub_le`,
  `Polynomial.norm_exp_log_sub_one_le`.
- `Polynomial.norm_exp_logTaylorPoly_sub_C_eq_zero`, `Polynomial.norm_exp_logTaylorPoly_C_sub_le`,
  `Polynomial.eval_one_sub_two_X_ne_zero_of_norm_lt_half`,
  `Polynomial.eval_one_sub_two_X_half_eq_zero`,
  `Polynomial.not_norm_exp_logTaylorPoly_sub_le_one_sub_two_X_at_half`,
  `Polynomial.one_lt_norm_exp_logTaylorPoly_sub_one_sub_two_X_at_one`,
  `Polynomial.not_norm_exp_logTaylorPoly_sub_le_one_sub_two_X_at_one`.
-/

@[expose] public section

namespace Polynomial

section LogDerivAtZero

variable {K : Type*} [Field K]

/-- Formal $k$-th logarithmic derivative $(\log p)^{(k)}(0)$ of a polynomial $p \in K[X]$ at $0$,
defined recursively by $L_0(p) = 0$ and the Leibniz recurrence for $k \ge 1$ (returning $0$ when
$p(0) = 0$ via totalized field inversion). -/
noncomputable def logDerivAtZero (p : K[X]) : ℕ → K
  | 0 => 0
  | m + 1 =>
    (p.eval 0)⁻¹ * (eval 0 (derivative^[m + 1] p) -
      ∑ j : Fin m, ((m.choose j : K) * logDerivAtZero p (j + 1) *
        eval 0 (derivative^[m - j] p)))
decreasing_by exact Nat.succ_lt_succ j.isLt

/-- Value of `Polynomial.logDerivAtZero` at index `0`. -/
@[simp, grind =]
theorem logDerivAtZero_zero (p : K[X]) : logDerivAtZero p 0 = 0 := by rw [logDerivAtZero]

/-- Recursive step formula for `Polynomial.logDerivAtZero` at `m + 1`. -/
theorem logDerivAtZero_succ (p : K[X]) (m : ℕ) :
    logDerivAtZero p (m + 1) = (p.eval 0)⁻¹ * (eval 0 (derivative^[m + 1] p) -
      ∑ j ∈ Finset.range m, ((m.choose j : K) * logDerivAtZero p (j + 1) *
        eval 0 (derivative^[m - j] p))) := by
  rw [logDerivAtZero]; congr 2
  exact Fin.sum_univ_eq_sum_range (fun j ↦
    (m.choose j : K) * logDerivAtZero p (j + 1) * eval 0 (derivative^[m - j] p)) m

/-- Unfolding equation for `Polynomial.logDerivAtZero` for all `k : ℕ`. -/
theorem logDerivAtZero_def (p : K[X]) (k : ℕ) :
    logDerivAtZero p k = if k = 0 then 0 else (p.eval 0)⁻¹ * (eval 0 (derivative^[k] p) -
      ∑ j ∈ Finset.range (k - 1), (((k - 1).choose j : K) * logDerivAtZero p (j + 1) *
        eval 0 (derivative^[k - 1 - j] p))) := by
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    exact logDerivAtZero_succ p m

/-- First logarithmic derivative of `p` at `0`: `(p.eval 0)⁻¹ * p.derivative.eval 0`. -/
@[simp, grind =]
theorem logDerivAtZero_one (p : K[X]) :
    logDerivAtZero p 1 = (p.eval 0)⁻¹ * eval 0 p.derivative := by rw [logDerivAtZero_succ]; simp

/-- Defining Leibniz recurrence for `Polynomial.logDerivAtZero` when `p.eval 0 ≠ 0`. -/
theorem eval_zero_mul_logDerivAtZero_add_sum {p : K[X]} (hp0 : p.eval 0 ≠ 0) (m : ℕ) :
    p.eval 0 * logDerivAtZero p (m + 1) + ∑ j ∈ Finset.range m, ((m.choose j : K) *
      logDerivAtZero p (j + 1) * eval 0 (derivative^[m - j] p)) =
      eval 0 (derivative^[m + 1] p) := by
  rw [logDerivAtZero_succ, mul_inv_cancel_left₀ hp0, sub_add_cancel]

/-- Combined Leibniz recurrence sum over `Finset.range (m + 1)` for `Polynomial.logDerivAtZero`
when `p.eval 0 ≠ 0`. -/
theorem sum_choose_logDerivAtZero_mul_eval_zero {p : K[X]} (hp0 : p.eval 0 ≠ 0) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), ((m.choose j : K) * logDerivAtZero p (j + 1) *
      eval 0 (derivative^[m - j] p)) = eval 0 (derivative^[m + 1] p) := by
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
    Function.iterate_zero_apply, mul_comm (logDerivAtZero p (m + 1)) (p.eval 0), add_comm]
  exact eval_zero_mul_logDerivAtZero_add_sum hp0 m

/-- Uniqueness principle for `Polynomial.logDerivAtZero`: any sequence vanishing at `0` and
satisfying the defining Leibniz recurrence agrees identically with `logDerivAtZero p`. -/
theorem eq_logDerivAtZero_of_recurrence {p : K[X]} (hp0 : p.eval 0 ≠ 0) {a : ℕ → K}
    (ha0 : a 0 = 0) (hrec : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), ((m.choose j : K) * a (j + 1) *
      eval 0 (derivative^[m - j] p)) = eval 0 (derivative^[m + 1] p)) (k : ℕ) :
    a k = logDerivAtZero p k := by
  cases k with
  | zero => simp [ha0]
  | succ m =>
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      have hm := hrec m
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
        Function.iterate_zero_apply, mul_comm (a (m + 1)) (p.eval 0), add_comm] at hm
      have hsum : ∑ j ∈ Finset.range m, ((m.choose j : K) * a (j + 1) *
            eval 0 (derivative^[m - j] p)) = ∑ j ∈ Finset.range m, ((m.choose j : K) *
            logDerivAtZero p (j + 1) * eval 0 (derivative^[m - j] p)) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [ih j (Finset.mem_range.mp hj)]
      rw [hsum] at hm
      exact mul_left_cancel₀ hp0 (eq_of_sub_eq_zero (by
        linear_combination hm - eval_zero_mul_logDerivAtZero_add_sum hp0 m))

/-- Constant polynomials have zero formal logarithmic derivatives at `0`. -/
@[simp, grind =]
theorem logDerivAtZero_C (c : K) (k : ℕ) : logDerivAtZero (C c) k = 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ m =>
      rw [logDerivAtZero_succ, iterate_derivative_C (Nat.succ_pos m), eval_zero,
        Finset.sum_eq_zero (fun j hj ↦ by
          rw [ih (j + 1) (Nat.succ_lt_succ (Finset.mem_range.mp hj)), mul_zero, zero_mul]),
        sub_zero, mul_zero]

/-- The zero polynomial has zero formal logarithmic derivatives at `0`. -/
@[simp, grind =]
theorem logDerivAtZero_zero_left (k : ℕ) : logDerivAtZero (0 : K[X]) k = 0 := by
  simpa using logDerivAtZero_C (0 : K) k

/-- The unit polynomial `1` has zero formal logarithmic derivatives at `0`. -/
@[simp, grind =]
theorem logDerivAtZero_one_left (k : ℕ) : logDerivAtZero (1 : K[X]) k = 0 := by
  simpa using logDerivAtZero_C (1 : K) k

/-- Invariance of `Polynomial.logDerivAtZero` under nonzero constant scaling. -/
theorem logDerivAtZero_C_mul {c : K} (hc : c ≠ 0) (p : K[X]) (k : ℕ) :
    logDerivAtZero (C c * p) k = logDerivAtZero p k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ m =>
      rw [logDerivAtZero_succ, logDerivAtZero_succ]
      simp only [eval_mul, eval_C, iterate_derivative_C_mul]
      have hsum : ∑ j ∈ Finset.range m, ((m.choose j : K) * logDerivAtZero (C c * p) (j + 1) *
            (c * eval 0 (derivative^[m - j] p))) =
          c * ∑ j ∈ Finset.range m, ((m.choose j : K) * logDerivAtZero p (j + 1) *
            eval 0 (derivative^[m - j] p)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj ↦ by
          rw [ih (j + 1) (Nat.succ_lt_succ (Finset.mem_range.mp hj))]; ring
      rw [hsum, ← mul_sub, mul_inv_rev, mul_assoc, ← mul_assoc c⁻¹ c, inv_mul_cancel₀ hc, one_mul]

/-- Additivity of `Polynomial.logDerivAtZero` under multiplication when neither factor vanishes
at `0`. -/
theorem logDerivAtZero_mul {p q : K[X]} (hp : p.eval 0 ≠ 0) (hq : q.eval 0 ≠ 0) (k : ℕ) :
    logDerivAtZero (p * q) k = logDerivAtZero p k + logDerivAtZero q k := by
  have hpq : (p * q).eval 0 ≠ 0 := by simp only [eval_mul]; exact mul_ne_zero hp hq
  refine (eq_logDerivAtZero_of_recurrence (a := fun r ↦ logDerivAtZero p r + logDerivAtZero q r)
    hpq (by simp) (fun m ↦ ?_) k).symm
  have hpart (u v : K[X]) (hu : u.eval 0 ≠ 0) :
      ∑ j ∈ Finset.range (m + 1), (m.choose j : K) * logDerivAtZero u (j + 1) *
        eval 0 (derivative^[m - j] (u * v)) =
      ∑ i ∈ Finset.range (m + 1), (m.choose i : K) * eval 0 (derivative^[m + 1 - i] u) *
        eval 0 (derivative^[i] v) := by
    have hexp : ∑ j ∈ Finset.range (m + 1), (m.choose j : K) * logDerivAtZero u (j + 1) *
          eval 0 (derivative^[m - j] (u * v)) =
        ∑ j ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m + 1), if j + i ≤ m then
          (m.choose j : K) * ((m - j).choose i : K) * logDerivAtZero u (j + 1) *
            eval 0 (derivative^[m - j - i] u) * eval 0 (derivative^[i] v) else 0 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [iterate_derivative_mul, eval_finsetSum, Finset.mul_sum,
        ← Finset.sum_subset (Finset.range_mono (by omega : m - j + 1 ≤ m + 1))]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have himj : j + i ≤ m := by have := Finset.mem_range.mp hi; omega
        simp only [himj, ↓reduceIte, nsmul_eq_mul, eval_mul, eval_natCast]; ring
      · intro i hi hn; simp [show ¬ j + i ≤ m by rw [Finset.mem_range] at hi hn; omega]
    rw [hexp, Finset.sum_comm]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : (∑ j ∈ Finset.range (m + 1), if j + i ≤ m then (m.choose j : K) *
          ((m - j).choose i : K) * logDerivAtZero u (j + 1) * eval 0 (derivative^[m - j - i] u) *
          eval 0 (derivative^[i] v) else 0) = ∑ j ∈ Finset.range (m - i + 1),
          ((m.choose i : K) * eval 0 (derivative^[i] v)) * (((m - i).choose j : K) *
            logDerivAtZero u (j + 1) * eval 0 (derivative^[(m - i) - j] u)) := by
      rw [← Finset.sum_subset (Finset.range_mono (by omega : m - i + 1 ≤ m + 1))]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j + i ≤ m := by have := Finset.mem_range.mp hj; omega
        have hch : m.choose j * (m - j).choose i = m.choose i * (m - i).choose j := by
          have h1 := Nat.choose_mul (n := m) (k := m - j) (s := i) (by omega)
          rw [Nat.choose_symm (by omega : j ≤ m)] at h1
          have h2 : (m - i).choose (m - j - i) = (m - i).choose j := by
            rw [← Nat.choose_symm (by omega : j ≤ m - i)]; congr 1; omega
          simpa [h2] using h1
        have hchK : (m.choose j : K) * ((m - j).choose i : K) =
            (m.choose i : K) * ((m - i).choose j : K) := by
          simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → K) hch
        simp only [hji, ↓reduceIte, show m - j - i = m - i - j by omega]
        linear_combination (logDerivAtZero u (j + 1) * eval 0 (derivative^[m - i - j] u) *
          eval 0 (derivative^[i] v)) * hchK
      · intro j hj hn; simp [show ¬ j + i ≤ m by rw [Finset.mem_range] at hj hn; omega]
    rw [hsub, ← Finset.mul_sum, sum_choose_logDerivAtZero_mul_eval_zero hu (m - i),
      show m - i + 1 = m + 1 - i by omega]; ring
  have hq_refl : (∑ i ∈ Finset.range (m + 1), (m.choose i : K) *
        eval 0 (derivative^[m + 1 - i] q) * eval 0 (derivative^[i] p)) =
      ∑ r ∈ Finset.range (m + 1), (m.choose r : K) * eval 0 (derivative^[m - r] p) *
        eval 0 (derivative^[r + 1] q) := by
    rw [← Finset.sum_range_reflect (fun r ↦ (m.choose r : K) * eval 0 (derivative^[m - r] p) *
      eval 0 (derivative^[r + 1] q)) (m + 1)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [Nat.add_sub_cancel]
    rw [Nat.choose_symm him, Nat.sub_sub_self him, show m - i + 1 = m + 1 - i by omega]; ring
  have hsplit : ∑ j ∈ Finset.range (m + 1), (m.choose j : K) * (logDerivAtZero p (j + 1) +
        logDerivAtZero q (j + 1)) * eval 0 (derivative^[m - j] (p * q)) =
      (∑ j ∈ Finset.range (m + 1), (m.choose j : K) * logDerivAtZero p (j + 1) *
        eval 0 (derivative^[m - j] (p * q))) + (∑ j ∈ Finset.range (m + 1), (m.choose j : K) *
        logDerivAtZero q (j + 1) * eval 0 (derivative^[m - j] (p * q))) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hp_term := hpart p q hp; have hq_term := hpart q p hq; rw [mul_comm q p] at hq_term
  rw [hsplit, hp_term, hq_term, hq_refl, Finset.sum_range_succ', Finset.sum_range_succ,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, one_mul, tsub_zero,
    Nat.sub_self, Function.iterate_zero_apply, iterate_derivative_mul, eval_finsetSum,
    Finset.sum_range_succ', Finset.sum_range_succ]
  simp only [Nat.choose_zero_right, Nat.choose_self, one_smul, tsub_zero, Nat.sub_self,
    Function.iterate_zero_apply, eval_mul, nsmul_eq_mul, eval_natCast]
  have hcomb : (∑ j ∈ Finset.range m, (m.choose (j + 1) : K) *
        eval 0 (derivative^[m + 1 - (j + 1)] p) * eval 0 (derivative^[j + 1] q)) +
      (∑ j ∈ Finset.range m, (m.choose j : K) * eval 0 (derivative^[m - j] p) *
        eval 0 (derivative^[j + 1] q)) = ∑ j ∈ Finset.range m, ((m + 1).choose (j + 1) : K) *
        (eval 0 (derivative^[m + 1 - (j + 1)] p) * eval 0 (derivative^[j + 1] q)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Nat.choose_succ_succ m j, Nat.cast_add, Nat.succ_sub_succ_eq_sub]; ring
  calc (∑ k ∈ Finset.range m, (m.choose (k + 1) : K) * eval 0 (derivative^[m + 1 - (k + 1)] p) *
        eval 0 (derivative^[k + 1] q)) + eval 0 (derivative^[m + 1] p) * eval 0 q +
      ((∑ x ∈ Finset.range m, (m.choose x : K) * eval 0 (derivative^[m - x] p) *
        eval 0 (derivative^[x + 1] q)) + eval 0 p * eval 0 (derivative^[m + 1] q))
      = ((∑ j ∈ Finset.range m, (m.choose (j + 1) : K) *
          eval 0 (derivative^[m + 1 - (j + 1)] p) * eval 0 (derivative^[j + 1] q)) +
        (∑ j ∈ Finset.range m, (m.choose j : K) * eval 0 (derivative^[m - j] p) *
          eval 0 (derivative^[j + 1] q))) + eval 0 (derivative^[m + 1] p) * eval 0 q +
        eval 0 p * eval 0 (derivative^[m + 1] q) := by ring
    _ = _ := by rw [hcomb]; ring

private lemma eval_zero_multiset_prod_ne_zero {s : Multiset K[X]} (hs : ∀ q ∈ s, q.eval 0 ≠ 0) :
    s.prod.eval 0 ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons q s ih =>
    rw [Multiset.prod_cons, eval_mul]
    exact mul_ne_zero (hs q (Multiset.mem_cons_self q s))
      (ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr))

/-- Additivity of `Polynomial.logDerivAtZero` over a multiset product of polynomials nonvanishing
at `0`. -/
theorem logDerivAtZero_multiset_prod {s : Multiset K[X]} (hs : ∀ q ∈ s, q.eval 0 ≠ 0) (k : ℕ) :
    logDerivAtZero s.prod k = (s.map (logDerivAtZero · k)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons q s ih =>
    have hs' : ∀ r ∈ s, r.eval 0 ≠ 0 := fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      logDerivAtZero_mul (hs q (Multiset.mem_cons_self q s))
        (eval_zero_multiset_prod_ne_zero hs'), ih hs']

/-- Additivity of `Polynomial.logDerivAtZero` over a finset product of polynomials nonvanishing
at `0`. -/
theorem logDerivAtZero_finset_prod {ι : Type*} {s : Finset ι} {f : ι → K[X]}
    (hf : ∀ i ∈ s, (f i).eval 0 ≠ 0) (k : ℕ) :
    logDerivAtZero (∏ i ∈ s, f i) k = ∑ i ∈ s, logDerivAtZero (f i) k := by
  simpa [Finset.prod_val, Finset.sum_val] using
    logDerivAtZero_multiset_prod (s := s.val.map f) (fun q hq ↦ by
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hq; exact hf i hi) k

private lemma eval_zero_iterate_derivative_one_sub_C_mul_X (c : K) (r : ℕ) :
    eval 0 (derivative^[r] (1 - C c * X)) = if r = 0 then 1 else if r = 1 then -c else 0 := by
  rcases r with _ | _ | r
  · simp
  · simp [derivative_sub]
  · have hdeg : (1 - C c * X : K[X]).natDegree < r + 2 := by
      have : (1 - C c * X : K[X]).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
      omega
    simp [iterate_derivative_eq_zero hdeg]

/-- Explicit logarithmic derivative of `1 - C c * X` at index `m + 1`. -/
theorem logDerivAtZero_one_sub_C_mul_X_succ (c : K) (m : ℕ) :
    logDerivAtZero (1 - C c * X) (m + 1) = -((m.factorial : K) * c ^ (m + 1)) := by
  let a : ℕ → K := fun k ↦ if k = 0 then 0 else -(((k - 1).factorial : K) * c ^ k)
  have hrec : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), ((n.choose j : K) * a (j + 1) *
        eval 0 (derivative^[n - j] (1 - C c * X))) =
      eval 0 (derivative^[n + 1] (1 - C c * X)) := fun n ↦ by
    rw [eval_zero_iterate_derivative_one_sub_C_mul_X]
    cases n with
    | zero => simp [a]
    | succ d =>
      rw [ite_eq_right (by omega), ite_eq_right (by omega), Finset.sum_range_succ,
        Finset.sum_range_succ]
      have hlow : ∑ j ∈ Finset.range d, (((d + 1).choose j : K) * a (j + 1) *
            eval 0 (derivative^[d + 1 - j] (1 - C c * X))) = 0 := Finset.sum_eq_zero fun j hj ↦ by
        have hjd : j < d := Finset.mem_range.mp hj
        rw [eval_zero_iterate_derivative_one_sub_C_mul_X,
          ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]
      rw [hlow, zero_add, Nat.sub_self, show d + 1 - d = 1 by omega,
        eval_zero_iterate_derivative_one_sub_C_mul_X, eval_zero_iterate_derivative_one_sub_C_mul_X]
      simp only [one_ne_zero, ↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul,
        Nat.choose_succ_self_right, Nat.factorial_succ, Nat.cast_mul, a, Nat.add_eq_zero_iff,
        and_false, Nat.add_sub_cancel, pow_succ]; ring
  simpa [a] using (eq_logDerivAtZero_of_recurrence (by simp) (by simp [a]) hrec (m + 1)).symm

/-- Explicit logarithmic derivative of `1 - C c * X` for `k ≥ 1`. -/
theorem logDerivAtZero_one_sub_C_mul_X (c : K) {k : ℕ} (hk : 1 ≤ k) :
    logDerivAtZero (1 - C c * X) k = -(((k - 1).factorial : K) * c ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa using logDerivAtZero_one_sub_C_mul_X_succ c m

/-- Factorization of a split polynomial nonvanishing at `0` as `C (p.eval 0)` times the product
of normalized linear factors `1 - C r⁻¹ * X` over its roots. -/
theorem Splits.eq_eval_zero_mul_prod_one_sub_inv_mul_X {p : K[X]} (hp : p.Splits)
    (hp0 : p.eval 0 ≠ 0) : p = C (p.eval 0) * (p.roots.map fun r ↦ 1 - C r⁻¹ * X).prod := by
  have hp_ne : p ≠ 0 := fun h ↦ by simp [h] at hp0
  have hfac : p.roots.map (fun r ↦ X - C r) =
      p.roots.map (fun r ↦ C (-r) * (1 - C r⁻¹ * X)) := Multiset.map_congr rfl fun r hr ↦ by
    have hr0 : r ≠ 0 := by rintro rfl; exact hp0 ((mem_roots hp_ne).mp hr)
    simp [mul_sub, ← mul_assoc, ← C_mul, hr0]; ring
  have hCprod : (p.roots.map fun r ↦ C (-r)).prod = C (p.roots.map (-·)).prod := by
    rw [show (p.roots.map fun r ↦ C (-r)) = (p.roots.map (-·)).map C by
      rw [Multiset.map_map]; rfl, map_multiset_prod C]
  have heq : p = C (p.leadingCoeff * (p.roots.map (-·)).prod) *
      (p.roots.map fun r ↦ 1 - C r⁻¹ * X).prod := by
    conv_lhs => rw [hp.eq_prod_roots, hfac, Multiset.prod_map_mul, hCprod]
    rw [C_mul, mul_assoc]
  have hc : p.leadingCoeff * (p.roots.map (-·)).prod = p.eval 0 := by
    have hprod1 : (p.roots.map fun r ↦ 1 - C r⁻¹ * X).prod.eval 0 = 1 := by
      rw [eval_multiset_prod, Multiset.map_map, Multiset.map_congr rfl
        (f := eval 0 ∘ fun r ↦ 1 - C r⁻¹ * X) (g := fun _ ↦ (1 : K)) (fun _ _ ↦ by simp),
        Multiset.prod_map_one]
    simpa [eval_mul, eval_C, hprod1] using (congrArg (eval 0) heq).symm
  rwa [hc] at heq

/-- Root power-sum formula for `Polynomial.logDerivAtZero` when `p : K[X]` splits and
`p.eval 0 ≠ 0`. -/
theorem Splits.logDerivAtZero_eq_neg_factorial_mul_sum_roots {p : K[X]} (hp : p.Splits)
    (hp0 : p.eval 0 ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    logDerivAtZero p k = -((k - 1).factorial : K) * (p.roots.map fun r ↦ r⁻¹ ^ k).sum := by
  conv_lhs => rw [hp.eq_eval_zero_mul_prod_one_sub_inv_mul_X hp0]
  rw [logDerivAtZero_C_mul hp0,
    logDerivAtZero_multiset_prod (s := p.roots.map fun r ↦ 1 - C r⁻¹ * X) (fun q hq ↦ by
      obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hq; simp), Multiset.map_map]
  have hmap : (p.roots.map fun r ↦ logDerivAtZero (1 - C r⁻¹ * X) k) =
      p.roots.map (fun r ↦ (-((k - 1).factorial : K)) * r⁻¹ ^ k) :=
    Multiset.map_congr rfl fun r _ ↦ by rw [logDerivAtZero_one_sub_C_mul_X r⁻¹ hk, neg_mul]
  change (p.roots.map fun r ↦ logDerivAtZero (1 - C r⁻¹ * X) k).sum = _
  rw [hmap, Multiset.sum_map_mul_left]

/-- Root power-sum formula for `Polynomial.logDerivAtZero` over `ℂ` when `p.eval 0 ≠ 0`. -/
theorem logDerivAtZero_eq_neg_factorial_mul_sum_roots {p : ℂ[X]} (hp0 : p.eval 0 ≠ 0) {k : ℕ}
    (hk : 1 ≤ k) :
    logDerivAtZero p k = -((k - 1).factorial : ℂ) * (p.roots.map fun r ↦ r⁻¹ ^ k).sum :=
  (IsAlgClosed.splits p).logDerivAtZero_eq_neg_factorial_mul_sum_roots hp0 hk

end LogDerivAtZero

section LogTaylorPoly

variable {K : Type*} [Field K]

/-- Order-`m` Taylor--logarithm polynomial of `p : K[X]` at `0`. -/
noncomputable def logTaylorPoly (p : K[X]) (m : ℕ) : K[X] :=
  ∑ k ∈ Finset.Icc 1 m, C (logDerivAtZero p k / (k.factorial : K)) * X ^ k

/-- Unfolding equation for `Polynomial.logTaylorPoly`. -/
theorem logTaylorPoly_def (p : K[X]) (m : ℕ) :
    logTaylorPoly p m =
      ∑ k ∈ Finset.Icc 1 m, C (logDerivAtZero p k / (k.factorial : K)) * X ^ k := rfl

/-- Order-`0` Taylor--logarithm polynomial vanishes identically. -/
@[simp, grind =] theorem logTaylorPoly_zero (p : K[X]) : logTaylorPoly p 0 = 0 := by
  simp [logTaylorPoly]

/-- Inductive step for `Polynomial.logTaylorPoly` from order `m` to `m + 1`. -/
theorem logTaylorPoly_succ (p : K[X]) (m : ℕ) :
    logTaylorPoly p (m + 1) =
      logTaylorPoly p m + C (logDerivAtZero p (m + 1) / ((m + 1).factorial : K)) * X ^ (m + 1) := by
  simp only [logTaylorPoly]
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), add_comm]

/-- Evaluation formula for `Polynomial.logTaylorPoly`. -/
@[grind =] theorem eval_logTaylorPoly (p : K[X]) (m : ℕ) (z : K) :
    (logTaylorPoly p m).eval z =
      ∑ k ∈ Finset.Icc 1 m, logDerivAtZero p k / (k.factorial : K) * z ^ k := by
  simp [logTaylorPoly, eval_finsetSum]

/-- Evaluation of `Polynomial.logTaylorPoly` at `0` vanishes. -/
@[simp, grind =] theorem eval_logTaylorPoly_zero (p : K[X]) (m : ℕ) :
    (logTaylorPoly p m).eval 0 = 0 := by
  rw [eval_logTaylorPoly]; exact Finset.sum_eq_zero fun k hk ↦ by
    rw [zero_pow (by have := Finset.mem_Icc.mp hk; omega), mul_zero]

/-- Coefficient formula for `Polynomial.logTaylorPoly`. -/
theorem coeff_logTaylorPoly (p : K[X]) (m k : ℕ) : (logTaylorPoly p m).coeff k =
    if 1 ≤ k ∧ k ≤ m then logDerivAtZero p k / (k.factorial : K) else 0 := by
  simp only [logTaylorPoly, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hmem : k ∈ Finset.Icc 1 m
  · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm]) (fun hn ↦ (hn hmem).elim)]
    simp [Finset.mem_Icc.mp hmem]
  · rw [Finset.sum_eq_zero (fun j hj ↦ by simp [show k ≠ j from fun h ↦ hmem (h ▸ hj)])]
    simp [show ¬ (1 ≤ k ∧ k ≤ m) from by simpa [Finset.mem_Icc] using hmem]

/-- Constant coefficient of `Polynomial.logTaylorPoly` vanishes. -/
@[simp, grind =] theorem coeff_logTaylorPoly_zero (p : K[X]) (m : ℕ) :
    (logTaylorPoly p m).coeff 0 = 0 := by simp [coeff_logTaylorPoly]

/-- `Polynomial.logTaylorPoly p m` has degree at most `m`. -/
theorem degree_logTaylorPoly_le (p : K[X]) (m : ℕ) : (logTaylorPoly p m).degree ≤ m :=
  (degree_sum_le _ _).trans (Finset.sup_le fun _ hk ↦
    (degree_C_mul_X_pow_le _ _).trans (WithBot.coe_le_coe.mpr (Finset.mem_Icc.mp hk).2))

/-- `Polynomial.logTaylorPoly p m` has natural degree at most `m`. -/
theorem natDegree_logTaylorPoly_le (p : K[X]) (m : ℕ) : (logTaylorPoly p m).natDegree ≤ m :=
  natDegree_le_of_degree_le (degree_logTaylorPoly_le p m)

/-- Constant polynomials have zero Taylor--logarithm polynomials. -/
@[simp, grind =] theorem logTaylorPoly_C (c : K) (m : ℕ) : logTaylorPoly (C c) m = 0 := by
  simp [logTaylorPoly]

/-- The zero polynomial has zero Taylor--logarithm polynomials. -/
@[simp, grind =] theorem logTaylorPoly_zero_left (m : ℕ) :
    logTaylorPoly (0 : K[X]) m = 0 := by simp [logTaylorPoly]

/-- The unit polynomial `1` has zero Taylor--logarithm polynomials. -/
@[simp, grind =] theorem logTaylorPoly_one_left (m : ℕ) :
    logTaylorPoly (1 : K[X]) m = 0 := by simp [logTaylorPoly]

/-- Invariance of `Polynomial.logTaylorPoly` under nonzero constant scaling. -/
theorem logTaylorPoly_C_mul {c : K} (hc : c ≠ 0) (p : K[X]) (m : ℕ) :
    logTaylorPoly (C c * p) m = logTaylorPoly p m := by
  simp only [logTaylorPoly]; exact Finset.sum_congr rfl fun k _ ↦ by rw [logDerivAtZero_C_mul hc]

/-- Additivity of `Polynomial.logTaylorPoly` under multiplication when neither factor vanishes
at `0`. -/
theorem logTaylorPoly_mul {p q : K[X]} (hp : p.eval 0 ≠ 0) (hq : q.eval 0 ≠ 0) (m : ℕ) :
    logTaylorPoly (p * q) m = logTaylorPoly p m + logTaylorPoly q m := by
  simp only [logTaylorPoly, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [logDerivAtZero_mul hp hq, add_div, map_add, add_mul]

/-- Additivity of `Polynomial.logTaylorPoly` over a multiset product of polynomials nonvanishing
at `0`. -/
theorem logTaylorPoly_multiset_prod {s : Multiset K[X]} (hs : ∀ q ∈ s, q.eval 0 ≠ 0) (m : ℕ) :
    logTaylorPoly s.prod m = (s.map (logTaylorPoly · m)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons q s ih =>
    have hs' : ∀ r ∈ s, r.eval 0 ≠ 0 := fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      logTaylorPoly_mul (hs q (Multiset.mem_cons_self q s))
        (eval_zero_multiset_prod_ne_zero hs'), ih hs']

/-- Evaluation of `Polynomial.logTaylorPoly (1 - C c * X) m` over a characteristic-zero field. -/
theorem eval_logTaylorPoly_one_sub_C_mul_X [CharZero K] (c : K) (m : ℕ) (z : K) :
    (logTaylorPoly (1 - C c * X) m).eval z = - ∑ k ∈ Finset.Icc 1 m, (c * z) ^ k / (k : K) := by
  rw [eval_logTaylorPoly, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1; rw [logDerivAtZero_one_sub_C_mul_X c hk1]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_pow]
  field_simp [Nat.cast_ne_zero.mpr j.factorial_ne_zero, Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)]

/-- Over `ℂ`, evaluating `Polynomial.logTaylorPoly (1 - C r⁻¹ * X) m` at `z` equals
`Complex.logTaylor (m + 1) (-z / r)`. -/
theorem eval_logTaylorPoly_one_sub_C_mul_X_eq_logTaylor (r z : ℂ) (m : ℕ) :
    (logTaylorPoly (1 - C r⁻¹ * X) m).eval z = Complex.logTaylor (m + 1) (-z / r) := by
  rw [eval_logTaylorPoly_one_sub_C_mul_X, Complex.logTaylor, Finset.sum_range_succ',
    Nat.cast_zero, div_zero, add_zero, ← Finset.sum_neg_distrib]
  have hIcc : Finset.Icc 1 m = (Finset.range m).image Nat.succ := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, hm⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨j, hj, hjk⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [hIcc, Finset.sum_image (fun a _ b _ h ↦ Nat.succ.inj h)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
  have hsign : (-1 : ℂ) ^ (j + 1 + 1) * (-1 : ℂ) ^ (j + 1) = -1 := by
    rw [← pow_add, show j + 1 + 1 + (j + 1) = 2 * (j + 1) + 1 by omega, pow_add, pow_mul,
      neg_one_sq, one_pow, one_mul, pow_one]
  rw [show -z / r = (-1 : ℂ) * (r⁻¹ * z) by ring, mul_pow, mul_pow, mul_pow]
  calc -(r⁻¹ ^ (j + 1) * z ^ (j + 1) / ((j : ℂ) + 1))
      = ((-1 : ℂ) ^ (j + 1 + 1) * (-1 : ℂ) ^ (j + 1)) * (r⁻¹ ^ (j + 1) * z ^ (j + 1)) /
          ((j : ℂ) + 1) := by rw [hsign]; ring
    _ = _ := by ring

/-- Over `ℂ`, evaluating `Polynomial.logTaylorPoly p m` at `z` when `p.eval 0 ≠ 0` equals the
sum of `Complex.logTaylor (m + 1) (-z / r)` over the roots `r` of `p` counted with multiplicity. -/
theorem eval_logTaylorPoly_eq_sum_logTaylor {p : ℂ[X]} (hp0 : p.eval 0 ≠ 0) (m : ℕ) (z : ℂ) :
    (logTaylorPoly p m).eval z = (p.roots.map fun r ↦ Complex.logTaylor (m + 1) (-z / r)).sum := by
  have hfac := (IsAlgClosed.splits p).eq_eval_zero_mul_prod_one_sub_inv_mul_X hp0
  conv_lhs => rw [hfac]
  rw [logTaylorPoly_C_mul hp0, logTaylorPoly_multiset_prod
      (s := p.roots.map fun r ↦ 1 - C r⁻¹ * X) (fun q hq ↦ by
        obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hq; simp),
    eval_multisetSum, Multiset.map_map, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun r _ ↦ eval_logTaylorPoly_one_sub_C_mul_X_eq_logTaylor r z m

end LogTaylorPoly

section DynamicProgramming

variable {K : Type*} [Field K]

/-- Computable $O(m^2)$ dynamic-programming algorithm reconstructing the Taylor--logarithm
coefficients `[0, (log g)'(0)/1!, ..., (log g)^{(m)}(0)/m!]` from `[g(0), ..., g^{(m)}(0)]`. -/
def logTaylorCoeffsFromDerivs (derivs : List K) : List K :=
  match derivs with
  | [] => []
  | _ :: ds =>
    let a := (derivs.foldl (fun (st : ℕ × K × Array K) d ↦
      (st.1 + 1, st.2.1 * (st.1 + 1 : K), st.2.2.push (d / st.2.1))) (0, 1, #[])).2.2
    ((List.range ds.length).foldl (fun (cb : Array K × Array K) j ↦
      let s := (List.range j).foldl (fun acc r ↦ acc + cb.1.getD (r + 1) 0 * a.getD (j - r) 0) 0
      let ck := (a.getD 0 0)⁻¹ * (((j + 1 : ℕ) : K) * a.getD (j + 1) 0 - s)
      (cb.1.push ck, cb.2.push (ck / ((j + 1 : ℕ) : K)))) (#[0], #[0])).2.toList

/-- Full unfolding equation for `Polynomial.logTaylorCoeffsFromDerivs`. -/
theorem logTaylorCoeffsFromDerivs_def (derivs : List K) :
    logTaylorCoeffsFromDerivs derivs =
      match derivs with
      | [] => []
      | _ :: ds =>
        let a := (derivs.foldl (fun (st : ℕ × K × Array K) d ↦
          (st.1 + 1, st.2.1 * (st.1 + 1 : K), st.2.2.push (d / st.2.1))) (0, 1, #[])).2.2
        ((List.range ds.length).foldl (fun (cb : Array K × Array K) j ↦
          let s := (List.range j).foldl (fun acc r ↦
            acc + cb.1.getD (r + 1) 0 * a.getD (j - r) 0) 0
          let ck := (a.getD 0 0)⁻¹ * (((j + 1 : ℕ) : K) * a.getD (j + 1) 0 - s)
          (cb.1.push ck, cb.2.push (ck / ((j + 1 : ℕ) : K)))) (#[0], #[0])).2.toList := rfl

/-- Value of `Polynomial.logTaylorCoeffsFromDerivs` on the empty list. -/
@[simp, grind =]
theorem logTaylorCoeffsFromDerivs_nil : logTaylorCoeffsFromDerivs ([] : List K) = [] := rfl

/-- Value of `Polynomial.logTaylorCoeffsFromDerivs` on a singleton derivative list `[d]`. -/
@[simp, grind =]
theorem logTaylorCoeffsFromDerivs_singleton (d : K) : logTaylorCoeffsFromDerivs [d] = [0] := by
  simp [logTaylorCoeffsFromDerivs]

private lemma array_getD_eq {α : Type*} (a : Array α) (d : α) {i : ℕ} (hi : i < a.size) :
    a.getD i d = a[i] := by simp [Array.getD, hi]

private lemma foldl_scaled_spec (xs : List K) (k : ℕ) (acc : Array K) (hsize : acc.size = k) :
    let res := xs.foldl (fun (st : ℕ × K × Array K) d ↦
      (st.1 + 1, st.2.1 * (st.1 + 1 : K), st.2.2.push (d / st.2.1))) (k, (k.factorial : K), acc)
    res.2.2.size = acc.size + xs.length ∧
      (∀ i (hi : i < acc.size), res.2.2.getD i 0 = acc[i]) ∧
      (∀ j (hj : j < xs.length),
        res.2.2.getD (k + j) 0 = xs[j] / (((k + j).factorial : ℕ) : K)) := by
  induction xs generalizing k acc with
  | nil => exact ⟨rfl, fun i hi ↦ array_getD_eq _ _ (by simp [hi]), fun j hj ↦ by simp at hj⟩
  | cons d ds ih =>
    have hfact : (k.factorial : K) * (k + 1 : K) = ((k + 1).factorial : K) := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_comm]; push_cast; rfl
    have hnext := ih (k + 1) (acc.push (d / (k.factorial : K))) (by simp [hsize])
    simp only [List.foldl_cons, List.length_cons]; rw [hfact]
    refine ⟨by rw [hnext.1, Array.size_push]; omega, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · rw [hnext.2.1 i (by simp; omega), Array.getElem_push_lt hi]
    · cases j with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero]
        have h1 := hnext.2.1 acc.size (by simp); rw [Array.getElem_push_eq] at h1
        simpa [hsize] using h1
      | succ j' =>
        simpa only [List.getElem_cons_succ, show k + (j' + 1) = k + 1 + j' by omega] using
          hnext.2.2 j' (by simpa using hj)

private lemma foldl_range_add_eq_sum (f : ℕ → K) (n : ℕ) :
    (List.range n).foldl (fun acc r ↦ acc + f r) 0 = ∑ r ∈ Finset.range n, f r := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_concat, ih, Finset.sum_range_succ]

private lemma foldl_dp_size (a : Array K) (n : ℕ) (c b : Array K) :
    let res := (List.range n).foldl (fun (cb : Array K × Array K) j ↦
      let s := (List.range j).foldl (fun acc r ↦ acc + cb.1.getD (r + 1) 0 * a.getD (j - r) 0) 0
      let ck := (a.getD 0 0)⁻¹ * (((j + 1 : ℕ) : K) * a.getD (j + 1) 0 - s)
      (cb.1.push ck, cb.2.push (ck / ((j + 1 : ℕ) : K)))) (c, b)
    res.1.size = c.size + n ∧ res.2.size = b.size + n := by
  induction n generalizing c b with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.foldl_concat, Array.size_push]
    exact ⟨by rw [(ih c b).1]; omega, by rw [(ih c b).2]; omega⟩

/-- Length preservation for `Polynomial.logTaylorCoeffsFromDerivs`. -/
@[simp, grind =] theorem length_logTaylorCoeffsFromDerivs (derivs : List K) :
    (logTaylorCoeffsFromDerivs derivs).length = derivs.length := by
  cases derivs with
  | nil => simp
  | cons d ds =>
    rw [logTaylorCoeffsFromDerivs_def]; dsimp only
    rw [Array.length_toList, (foldl_dp_size _ ds.length #[0] #[0]).2]
    simp only [List.size_toArray, List.length_cons, List.length_nil]; omega

private lemma foldl_dp_spec [CharZero K] (p : K[X]) (m : ℕ) (a : Array K)
    (ha_size : a.size = m + 1)
    (ha : ∀ i (hi : i < a.size), a[i] = eval 0 (derivative^[i] p) / (i.factorial : K))
    (t : ℕ) (ht : t ≤ m) :
    let res := (List.range t).foldl (fun (cb : Array K × Array K) j ↦
      let s := (List.range j).foldl (fun acc r ↦ acc + cb.1.getD (r + 1) 0 * a.getD (j - r) 0) 0
      let ck := (a.getD 0 0)⁻¹ * (((j + 1 : ℕ) : K) * a.getD (j + 1) 0 - s)
      (cb.1.push ck, cb.2.push (ck / ((j + 1 : ℕ) : K)))) (#[0], #[0])
    res.1.size = t + 1 ∧ res.2.size = t + 1 ∧
      (∀ s, 1 ≤ s → s ≤ t → res.1.getD s 0 = logDerivAtZero p s / ((s - 1).factorial : K)) ∧
      (∀ i, i ≤ t → res.2.getD i 0 = logDerivAtZero p i / (i.factorial : K)) := by
  induction t with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, List.size_toArray, zero_add]
    refine ⟨rfl, rfl, fun s hs1 hst ↦ by omega, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    simp [Array.getD]
  | succ t ih =>
    have ih' := ih (by omega); simp only [List.range_succ, List.foldl_concat]
    generalize hprev_eq : (List.range t).foldl (fun (cb : Array K × Array K) j ↦
      let s := (List.range j).foldl (fun acc r ↦ acc + cb.1.getD (r + 1) 0 * a.getD (j - r) 0) 0
      let ck := (a.getD 0 0)⁻¹ * (((j + 1 : ℕ) : K) * a.getD (j + 1) 0 - s)
      (cb.1.push ck, cb.2.push (ck / ((j + 1 : ℕ) : K)))) (#[0], #[0]) = prev at ih' ⊢
    rcases ih' with ⟨hp1, hp2, hprev1, hprev2⟩
    set inner := (List.range t).foldl (fun acc r ↦ acc + prev.1.getD (r + 1) 0 * a.getD (t - r) 0) 0
    set ck := (a.getD 0 0)⁻¹ * (((t + 1 : ℕ) : K) * a.getD (t + 1) 0 - inner)
    have hck : ck = logDerivAtZero p (t + 1) / (t.factorial : K) := by
      dsimp only [ck]
      rw [array_getD_eq _ _ (by omega), ha 0 (by omega), array_getD_eq _ _ (by omega),
        ha (t + 1) (by omega), Nat.factorial_zero, Nat.cast_one, div_one,
        Function.iterate_zero_apply]
      by_cases hp0 : p.eval 0 = 0
      · rw [logDerivAtZero_succ]; simp [hp0]
      · have hinner : inner = ∑ j ∈ Finset.range t, (logDerivAtZero p (j + 1) / (j.factorial : K)) *
            (eval 0 (derivative^[t - j] p) / ((t - j).factorial : K)) := by
          dsimp only [inner]; rw [foldl_range_add_eq_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjt : j < t := Finset.mem_range.mp hj
          rw [hprev1 (j + 1) (by omega) (by omega), array_getD_eq _ _ (by omega),
            ha (t - j) (by omega), Nat.add_sub_cancel]
        have hfact_t : (t.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr t.factorial_ne_zero
        have hmul_inner : (t.factorial : K) * inner = ∑ j ∈ Finset.range t,
            ((t.choose j : K) * logDerivAtZero p (j + 1) * eval 0 (derivative^[t - j] p)) := by
          rw [hinner, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hch : (t.factorial : K) = (t.choose j : K) * (j.factorial : K) *
              ((t - j).factorial : K) := by
            exact_mod_cast (Nat.choose_mul_factorial_mul_factorial
              (Nat.le_of_lt (Finset.mem_range.mp hj))).symm
          rw [hch]; field_simp [Nat.cast_ne_zero.mpr j.factorial_ne_zero,
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (t - j))]
        have hmul_at : (t.factorial : K) * (((t + 1 : ℕ) : K) *
            (eval 0 (derivative^[t + 1] p) / ((t + 1).factorial : K))) =
            eval 0 (derivative^[t + 1] p) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
          field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero t), hfact_t]
        rw [logDerivAtZero_succ]; refine mul_right_cancel₀ hfact_t ?_
        calc ((p.eval 0)⁻¹ * (((t + 1 : ℕ) : K) *
              (eval 0 (derivative^[t + 1] p) / ((t + 1).factorial : K)) - inner)) *
              (t.factorial : K)
            = (p.eval 0)⁻¹ * ((t.factorial : K) * (((t + 1 : ℕ) : K) *
                (eval 0 (derivative^[t + 1] p) / ((t + 1).factorial : K))) -
                (t.factorial : K) * inner) := by ring
          _ = (p.eval 0)⁻¹ * (eval 0 (derivative^[t + 1] p) - ∑ j ∈ Finset.range t,
                ((t.choose j : K) * logDerivAtZero p (j + 1) *
                  eval 0 (derivative^[t - j] p))) := by
              rw [hmul_at, hmul_inner]
          _ = _ := by field_simp [hfact_t]
    have hbk : ck / ((t + 1 : ℕ) : K) = logDerivAtZero p (t + 1) / ((t + 1).factorial : K) := by
      rw [hck, div_div, Nat.factorial_succ, Nat.cast_mul, mul_comm (t.factorial : K)]
    refine ⟨by simp [hp1], by simp [hp2], fun s hs1 hst ↦ ?_, fun i hi ↦ ?_⟩
    · rw [array_getD_eq _ _ (by simp [hp1]; omega), Array.getElem_push]; split_ifs with hlt
      · rw [← array_getD_eq _ _ hlt]; exact hprev1 s hs1 (by omega)
      · obtain rfl : s = t + 1 := by omega
        simpa [Nat.add_sub_cancel] using hck
    · rw [array_getD_eq _ _ (by simp [hp2]; omega), Array.getElem_push]; split_ifs with hlt
      · rw [← array_getD_eq _ _ hlt]; exact hprev2 i (by omega)
      · obtain rfl : i = t + 1 := by omega
        simpa only using hbk

/-- Exact correctness of `Polynomial.logTaylorCoeffsFromDerivs` on `[p(0), p'(0), ..., p^{(m)}(0)]`
over any field of characteristic zero. -/
theorem logTaylorCoeffsFromDerivs_ofFn [CharZero K] (p : K[X]) (m : ℕ) :
    logTaylorCoeffsFromDerivs (List.ofFn (fun i : Fin (m + 1) ↦ eval 0 (derivative^[i] p))) =
      List.ofFn (fun i : Fin (m + 1) ↦ logDerivAtZero p i / ((i : ℕ).factorial : K)) := by
  set derivs : List K := List.ofFn (fun i : Fin (m + 1) ↦ eval 0 (derivative^[i] p))
  have hlen_d : derivs.length = m + 1 := List.length_ofFn
  obtain ⟨d, ds, hdd⟩ : ∃ d ds, derivs = d :: ds := by
    cases h : derivs with | nil => simp [h] at hlen_d | cons d ds => exact ⟨d, ds, rfl⟩
  have hds : ds.length = m := by have : (d :: ds).length = m + 1 := hdd ▸ hlen_d; simpa using this
  have ha_spec := foldl_scaled_spec derivs 0 #[] rfl
  simp only [Nat.factorial_zero, Nat.cast_one, List.size_toArray, List.length_nil,
    zero_add] at ha_spec
  set a := (derivs.foldl (fun (st : ℕ × K × Array K) x ↦
    (st.1 + 1, st.2.1 * (st.1 + 1 : K), st.2.2.push (x / st.2.1))) (0, 1, #[])).2.2
  have ha_size : a.size = m + 1 := by rw [ha_spec.1, hlen_d]
  have ha_eval : ∀ i (hi : i < a.size),
      a[i] = eval 0 (derivative^[i] p) / (i.factorial : K) := fun i hi ↦ by
    have hi' : i < derivs.length := by rw [← ha_spec.1]; exact hi
    have h1 := ha_spec.2.2 i hi'
    have hget : derivs[i]'hi' = eval 0 (derivative^[i] p) := by
      simp only [derivs, List.getElem_ofFn]
    rw [array_getD_eq _ _ hi] at h1; simpa only [a, hget] using h1
  have hdp := foldl_dp_spec p m a ha_size ha_eval m le_rfl
  rw [hdd, logTaylorCoeffsFromDerivs_def]; dsimp only; rw [← hdd, hds]
  refine List.ext_getElem (by rw [Array.length_toList, hdp.2.1, List.length_ofFn]) fun i _ hi2 ↦ ?_
  have him : i ≤ m := by rw [List.length_ofFn] at hi2; omega
  rw [Array.getElem_toList, List.getElem_ofFn, ← array_getD_eq _ 0 (by rw [hdp.2.1]; omega)]
  exact hdp.2.2.2 i him

/-- Elementwise correctness of `Polynomial.logTaylorCoeffsFromDerivs` at index `k ≤ m`. -/
theorem getElem_logTaylorCoeffsFromDerivs_ofFn [CharZero K] (p : K[X]) (m k : ℕ) (hk : k ≤ m) :
    (logTaylorCoeffsFromDerivs (List.ofFn (fun i : Fin (m + 1) ↦ eval 0 (derivative^[i] p))))[k]'(by
      simp [Nat.lt_succ_of_le hk]) = logDerivAtZero p k / (k.factorial : K) := by
  have h := congrArg (fun xs : List K ↦ xs[k]?) (logTaylorCoeffsFromDerivs_ofFn p m)
  rw [List.getElem?_eq_getElem (by simp [Nat.lt_succ_of_le hk]),
    List.getElem?_eq_getElem (by simp [Nat.lt_succ_of_le hk])] at h
  have hlt : k < (List.ofFn (fun i : Fin (m + 1) ↦
      logDerivAtZero p i / ((i : ℕ).factorial : K))).length := by simp [Nat.lt_succ_of_le hk]
  rw [← List.getElem_ofFn (h := hlt)]; exact Option.some.inj h

/-- Reconstructing `Polynomial.logTaylorPoly p m` from
`Polynomial.logTaylorCoeffsFromDerivs`. -/
theorem logTaylorPoly_eq_sum_logTaylorCoeffsFromDerivs [CharZero K] (p : K[X]) (m : ℕ) :
    logTaylorPoly p m =
      let coeffs := logTaylorCoeffsFromDerivs
        (List.ofFn (fun i : Fin (m + 1) ↦ eval 0 (derivative^[i] p)))
      ∑ k ∈ Finset.Icc 1 m, C (coeffs.getD k 0) * X ^ k := by
  rw [logTaylorPoly_def]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
  have hlt : k < (logTaylorCoeffsFromDerivs
      (List.ofFn (fun i : Fin (m + 1) ↦ eval 0 (derivative^[i] p)))).length := by
    simp [Nat.lt_succ_of_le hkm]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    getElem_logTaylorCoeffsFromDerivs_ofFn p m k hkm]

end DynamicProgramming

section OpCount

/-- Arithmetic step count of `Polynomial.logTaylorCoeffsFromDerivs` up to order `m`: stage `j`
(`k = j + 1`, `1 ≤ k ≤ m`) performs `j` inner steps plus `1` outer update, totaling `k` steps. -/
def logTaylorOpCount (m : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 m, k

/-- Unfolding equation for `Polynomial.logTaylorOpCount`. -/
theorem logTaylorOpCount_def (m : ℕ) : logTaylorOpCount m = ∑ k ∈ Finset.Icc 1 m, k := rfl

/-- Step count at order `0`. -/
theorem logTaylorOpCount_zero : logTaylorOpCount 0 = 0 := by simp [logTaylorOpCount]

/-- Recurrence relation for `Polynomial.logTaylorOpCount`. -/
theorem logTaylorOpCount_succ (m : ℕ) :
    logTaylorOpCount (m + 1) = logTaylorOpCount m + (m + 1) := by
  simp only [logTaylorOpCount]
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), add_comm]

/-- Closed-form triangular formula `m * (m + 1) / 2` for `Polynomial.logTaylorOpCount m`. -/
@[simp, grind =] theorem logTaylorOpCount_eq (m : ℕ) : logTaylorOpCount m = m * (m + 1) / 2 := by
  induction m with
  | zero => exact logTaylorOpCount_zero
  | succ m ih =>
    rw [logTaylorOpCount_succ, ih, ← Nat.mul_right_inj (by norm_num : 2 ≠ 0), Nat.mul_add,
      Nat.mul_div_cancel' (Even.two_dvd (Nat.even_mul_succ_self m)),
      Nat.mul_div_cancel' (Even.two_dvd (Nat.even_mul_succ_self (m + 1)))]; ring

/-- Quadratic upper bound `logTaylorOpCount m ≤ m ^ 2`. -/
theorem logTaylorOpCount_le_sq (m : ℕ) : logTaylorOpCount m ≤ m ^ 2 := by
  rw [logTaylorOpCount_eq]
  cases m with | zero => simp | succ m => exact Nat.div_le_of_le_mul (by nlinarith)

/-- Match between `Polynomial.logTaylorOpCount m` and the `foldl` operation accumulator. -/
theorem logTaylorOpCount_eq_foldl (m : ℕ) :
    (List.range m).foldl (fun ops j ↦ ops + (j + 1)) 0 = logTaylorOpCount m := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.foldl_concat, ih, logTaylorOpCount_succ]

end OpCount

section ComplexApprox

private lemma exp_multiset_sum (s : Multiset ℂ) :
    Complex.exp s.sum = (s.map Complex.exp).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Complex.exp_add, ih, Multiset.map_cons, Multiset.prod_cons]

private lemma multiset_sum_sub_sum {α : Type*} (s : Multiset α) (f g : α → ℂ) :
    (s.map f).sum - (s.map g).sum = (s.map fun r ↦ f r - g r).sum := by
  induction s using Multiset.induction_on with
  | empty => simp | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons]; rw [← ih]; ring

private lemma norm_multiset_sum_map_le {α : Type*} (s : Multiset α) (f : α → ℂ) :
    ‖(s.map f).sum‖ ≤ (s.map fun r ↦ ‖f r‖).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add_right ih _)

private lemma multiset_sum_map_le {α : Type*} (s : Multiset α) {f g : α → ℝ}
    (h : ∀ x ∈ s, f x ≤ g x) : (s.map f).sum ≤ (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact add_le_add (h a (Multiset.mem_cons_self a s))
      (ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx))

/-- Explicit Taylor-order threshold `⌈log(4(n+1)/(δε)) / (-log(1 - δ))⌉` ensuring relative
error `ε` on the closed unit disk for degree-`≤ n` polynomials zero-free on `‖z‖ < (1 - δ)⁻¹`. -/
noncomputable def logTaylorOrder (n : ℕ) (δ ε : ℝ) : ℕ :=
  Nat.ceil (Real.log (4 * ((n : ℝ) + 1) / (δ * ε)) / (-Real.log (1 - δ)))

/-- Unfolding equation for `Polynomial.logTaylorOrder`. -/
theorem logTaylorOrder_def (n : ℕ) (δ ε : ℝ) : logTaylorOrder n δ ε =
    Nat.ceil (Real.log (4 * ((n : ℝ) + 1) / (δ * ε)) / (-Real.log (1 - δ))) := rfl

private lemma log_ratio_pos (n : ℕ) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) : 0 < Real.log (4 * ((n : ℝ) + 1) / (δ * ε)) / (-Real.log (1 - δ)) := by
  have hden : 0 < -Real.log (1 - δ) :=
    neg_pos.mpr (Real.log_neg (sub_pos.mpr hδ1) (sub_lt_self 1 hδ0))
  have hδε_le : δ * ε ≤ 1 := (mul_le_mul hδ1.le hε1 hε0.le zero_le_one).trans_eq (one_mul 1)
  have h4 : 1 < 4 * ((n : ℝ) + 1) / (δ * ε) := by
    rw [one_lt_div (mul_pos hδ0 hε0)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  exact div_pos (Real.log_pos h4) hden

/-- Positivity of `Polynomial.logTaylorOrder` for `0 < δ < 1` and `0 < ε ≤ 1`. -/
theorem logTaylorOrder_pos (n : ℕ) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) : 0 < logTaylorOrder n δ ε := by
  rw [logTaylorOrder_def, Nat.ceil_pos]; exact log_ratio_pos n hδ0 hδ1 hε0 hε1

/-- Monotonicity of `Polynomial.logTaylorOrder` in the degree bound `n`. -/
theorem logTaylorOrder_mono_left {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) {δ ε : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hε0 : 0 < ε) : logTaylorOrder n₁ δ ε ≤ logTaylorOrder n₂ δ ε := by
  simp only [logTaylorOrder_def]
  have hden : 0 < -Real.log (1 - δ) :=
    neg_pos.mpr (Real.log_neg (sub_pos.mpr hδ1) (sub_lt_self 1 hδ0))
  exact Nat.ceil_mono
    (div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by gcongr)) hden.le)

/-- Logarithmic upper bound on `Polynomial.logTaylorOrder` in terms of `log(n + 1) - log ε`. -/
theorem logTaylorOrder_le (n : ℕ) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) : (logTaylorOrder n δ ε : ℝ) <
      (Real.log ((n : ℝ) + 1) - Real.log ε + Real.log (4 / δ)) / (-Real.log (1 - δ)) + 1 := by
  rw [logTaylorOrder_def]
  refine (Nat.ceil_lt_add_one (log_ratio_pos n hδ0 hδ1 hε0 hε1).le).trans_eq ?_
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [show 4 * ((n : ℝ) + 1) / (δ * ε) = ((n : ℝ) + 1) * (4 / δ) / ε by ring,
    Real.log_div (by positivity) hε0.ne', Real.log_mul hn1.ne' (by positivity)]; ring

/-- Explicit `1 / δ` upper bound on `Polynomial.logTaylorOrder` using `-log(1 - δ) ≥ δ`. -/
theorem logTaylorOrder_le_div_delta (n : ℕ) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) : (logTaylorOrder n δ ε : ℝ) <
      (Real.log ((n : ℝ) + 1) - Real.log ε + Real.log (4 / δ)) / δ + 1 := by
  refine (logTaylorOrder_le n hδ0 hδ1 hε0 hε1).trans_le ?_
  have hlog_le : Real.log (1 - δ) ≤ -δ :=
    (Real.log_le_log (sub_pos.mpr hδ1) (by linarith [Real.add_one_le_exp (-δ)])).trans_eq
      (Real.log_exp (-δ))
  have hnum_nonneg : 0 ≤ Real.log ((n : ℝ) + 1) - Real.log ε + Real.log (4 / δ) := by
    have hlog1 : 0 ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hlog2 : Real.log ε ≤ 0 := Real.log_nonpos hε0.le hε1
    have hlog3 : 0 ≤ Real.log (4 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
    linarith
  linarith [div_le_div_of_nonneg_left hnum_nonneg hδ0 (by linarith : δ ≤ -Real.log (1 - δ))]

/-- Logarithmic branch approximation witness on the open disk `‖z‖ < R`. -/
theorem exists_exp_eq_eval_and_norm_sub_logTaylorPoly_le {p : ℂ[X]} {R : ℝ} (hR : 0 < R)
    (hp : ∀ w : ℂ, ‖w‖ < R → p.eval w ≠ 0) (m : ℕ) {z : ℂ} (hz : ‖z‖ < R) :
    ∃ L : ℂ, Complex.exp L = p.eval z ∧
      ‖L - (Complex.log (p.eval 0) + (logTaylorPoly p m).eval z)‖ ≤
        (p.natDegree : ℝ) * (‖z‖ / R) ^ (m + 1) / (((m : ℝ) + 1) * (1 - ‖z‖ / R)) := by
  have hp0 : p.eval 0 ≠ 0 := hp 0 (by simpa using hR)
  have hp_ne : p ≠ 0 := fun h ↦ by simp [h] at hp0
  have hspl : p.Splits := IsAlgClosed.splits p
  have hfac := hspl.eq_eval_zero_mul_prod_one_sub_inv_mul_X hp0
  have hroot_norm : ∀ r ∈ p.roots, R ≤ ‖r‖ := fun r hr ↦ by
    by_contra! hlt; exact hp r hlt ((mem_roots hp_ne).mp hr)
  have hnorm_lt : ∀ r ∈ p.roots, ‖-z / r‖ < 1 := fun r hr ↦ by
    rw [norm_div, norm_neg]
    exact (div_le_div_of_nonneg_left (norm_nonneg z) hR (hroot_norm r hr)).trans_lt
      ((div_lt_one hR).mpr hz)
  refine ⟨Complex.log (p.eval 0) + (p.roots.map fun r ↦ Complex.log (1 + (-z / r))).sum, ?_, ?_⟩
  · rw [Complex.exp_add, Complex.exp_log hp0, exp_multiset_sum, Multiset.map_map]
    have hmap_exp : (p.roots.map (Complex.exp ∘ fun r ↦ Complex.log (1 + (-z / r)))) =
        p.roots.map (fun r ↦ 1 - r⁻¹ * z) := Multiset.map_congr rfl fun r hr ↦ by
      rw [Function.comp_apply, Complex.exp_log
        (Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one (hnorm_lt r hr)))]; ring
    rw [hmap_exp]; conv_rhs => rw [hfac]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    congr 2; exact Multiset.map_congr rfl fun r _ ↦ by simp
  · rw [add_sub_add_left_eq_sub, eval_logTaylorPoly_eq_sum_logTaylor hp0 m z, multiset_sum_sub_sum]
    refine (norm_multiset_sum_map_le p.roots _).trans ?_
    have h1zR_pos : 0 < 1 - ‖z‖ / R := sub_pos.mpr ((div_lt_one hR).mpr hz)
    have hterm : ∀ r ∈ p.roots, ‖Complex.log (1 + (-z / r)) -
        Complex.logTaylor (m + 1) (-z / r)‖ ≤
        (‖z‖ / R) ^ (m + 1) / (((m : ℝ) + 1) * (1 - ‖z‖ / R)) := fun r hr ↦ by
      have hzr_le : ‖-z / r‖ ≤ ‖z‖ / R := by
        rw [norm_div, norm_neg]
        exact div_le_div_of_nonneg_left (norm_nonneg z) hR (hroot_norm r hr)
      refine (Complex.norm_log_sub_logTaylor_le m (hnorm_lt r hr)).trans ?_
      rw [show (‖z‖ / R) ^ (m + 1) / (((m : ℝ) + 1) * (1 - ‖z‖ / R)) =
          (‖z‖ / R) ^ (m + 1) * (1 - ‖z‖ / R)⁻¹ / ((m : ℝ) + 1) by
        field_simp [h1zR_pos.ne', (show (m : ℝ) + 1 ≠ 0 by positivity)]]
      exact div_le_div_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hzr_le _)
        (inv_anti₀ h1zR_pos (sub_le_sub_left hzr_le 1))
        (inv_nonneg.mpr (sub_pos.mpr (hnorm_lt r hr)).le) (by positivity)) (by positivity)
    refine (multiset_sum_map_le p.roots hterm).trans_eq ?_
    rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, hspl.natDegree_eq_card_roots,
      mul_div_assoc']

/-- Degree-bounded version of `Polynomial.exists_exp_eq_eval_and_norm_sub_logTaylorPoly_le`. -/
theorem exists_exp_eq_eval_and_norm_sub_logTaylorPoly_le_of_natDegree_le {p : ℂ[X]} {n m : ℕ}
    {R : ℝ} (hR : 0 < R) (hdeg : p.natDegree ≤ n) (hp : ∀ w : ℂ, ‖w‖ < R → p.eval w ≠ 0)
    {z : ℂ} (hz : ‖z‖ < R) : ∃ L : ℂ, Complex.exp L = p.eval z ∧
      ‖L - (Complex.log (p.eval 0) + (logTaylorPoly p m).eval z)‖ ≤
        (n : ℝ) * (‖z‖ / R) ^ (m + 1) / (((m : ℝ) + 1) * (1 - ‖z‖ / R)) := by
  obtain ⟨L, hLexp, hLbd⟩ := exists_exp_eq_eval_and_norm_sub_logTaylorPoly_le hR hp m hz
  have h1zR : 0 < 1 - ‖z‖ / R := sub_pos.mpr ((div_lt_one hR).mpr hz)
  exact ⟨L, hLexp, hLbd.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdeg) (by positivity)) (by positivity))⟩

/-- General exponential relative-error transfer from the Taylor--logarithm remainder bound. -/
theorem norm_exp_logTaylorPoly_sub_le_of_le {p : ℂ[X]} {R η : ℝ} (hR : 0 < R)
    (hp : ∀ w : ℂ, ‖w‖ < R → p.eval w ≠ 0) (m : ℕ) {z : ℂ} (hz : ‖z‖ < R)
    (hη : (p.natDegree : ℝ) * (‖z‖ / R) ^ (m + 1) / (((m : ℝ) + 1) * (1 - ‖z‖ / R)) ≤ η)
    (hη1 : η ≤ 1) : ‖Complex.exp (Complex.log (p.eval 0) + (logTaylorPoly p m).eval z) -
      p.eval z‖ ≤ 2 * η * ‖p.eval z‖ := by
  set Lm : ℂ := Complex.log (p.eval 0) + (logTaylorPoly p m).eval z
  obtain ⟨L, hLexp, hLbd⟩ := exists_exp_eq_eval_and_norm_sub_logTaylorPoly_le hR hp m hz
  have hdiff : ‖Lm - L‖ ≤ η := by rw [norm_sub_rev]; exact hLbd.trans hη
  rw [show Complex.exp Lm - p.eval z = p.eval z * (Complex.exp (Lm - L) - 1) by
    rw [← hLexp, mul_sub, mul_one, ← Complex.exp_add, add_sub_cancel], norm_mul]
  calc ‖p.eval z‖ * ‖Complex.exp (Lm - L) - 1‖
      ≤ ‖p.eval z‖ * (2 * ‖Lm - L‖) :=
        mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le (hdiff.trans hη1)) (norm_nonneg _)
    _ ≤ ‖p.eval z‖ * (2 * η) := by gcongr
    _ = 2 * η * ‖p.eval z‖ := by ring

/-- **Zero-free polynomial Taylor--logarithm approximation theorem**: if `p : ℂ[X]` has degree at
most `n`, has no zeros in the open disk `‖w‖ < (1 - δ)⁻¹`, and `m ≥ logTaylorOrder n δ ε`, then
`exp (log (p.eval 0) + (logTaylorPoly p m).eval z)` approximates `p.eval z` within relative error
`ε` on the closed unit disk `‖z‖ ≤ 1`. -/
theorem norm_exp_logTaylorPoly_sub_le {p : ℂ[X]} {n m : ℕ} {δ ε : ℝ} {z : ℂ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hdeg : p.natDegree ≤ n)
    (hp : ∀ w : ℂ, ‖w‖ < (1 - δ)⁻¹ → p.eval w ≠ 0) (hz : ‖z‖ ≤ 1)
    (hm : logTaylorOrder n δ ε ≤ m) :
    ‖Complex.exp (Complex.log (p.eval 0) + (logTaylorPoly p m).eval z) - p.eval z‖ ≤
      ε * ‖p.eval z‖ := by
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1; have h1δ_lt : 1 - δ < 1 := sub_lt_self 1 hδ0
  set R : ℝ := (1 - δ)⁻¹; have hR_pos : 0 < R := inv_pos.mpr h1δ_pos
  have hzR : ‖z‖ < R := hz.trans_lt (one_lt_inv₀ h1δ_pos |>.mpr h1δ_lt)
  have hzR_le : ‖z‖ / R ≤ 1 - δ := by rw [div_inv_eq_mul]; exact mul_le_of_le_one_left h1δ_pos.le hz
  have hm_mul : Real.log (4 * ((n : ℝ) + 1) / (δ * ε)) ≤ (m : ℝ) * (-Real.log (1 - δ)) :=
    (div_le_iff₀ (neg_pos.mpr (Real.log_neg h1δ_pos h1δ_lt))).mp
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hm))
  have hpow_m : (1 - δ) ^ m ≤ δ * ε / (4 * ((n : ℝ) + 1)) := by
    have hexp_le := Real.exp_le_exp.mpr (by
      linarith : (m : ℝ) * Real.log (1 - δ) ≤ -Real.log (4 * ((n : ℝ) + 1) / (δ * ε)))
    rwa [← Real.log_pow, Real.exp_log (pow_pos h1δ_pos m), Real.exp_neg,
      Real.exp_log (by positivity), inv_div] at hexp_le
  have hpow_succ : (‖z‖ / R) ^ (m + 1) ≤ (1 - δ) ^ m := by
    calc (‖z‖ / R) ^ (m + 1) ≤ (1 - δ) ^ (m + 1) :=
          pow_le_pow_left₀ (div_nonneg (norm_nonneg z) hR_pos.le) hzR_le (m + 1)
      _ = (1 - δ) ^ m * (1 - δ) := pow_succ (1 - δ) m
      _ ≤ (1 - δ) ^ m * 1 := mul_le_mul_of_nonneg_left h1δ_lt.le (pow_nonneg h1δ_pos.le m)
      _ = (1 - δ) ^ m := mul_one _
  have hden_ge : δ ≤ ((m : ℝ) + 1) * (1 - ‖z‖ / R) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    calc δ ≤ 1 - ‖z‖ / R := by linarith
      _ = 1 * (1 - ‖z‖ / R) := (one_mul _).symm
      _ ≤ ((m : ℝ) + 1) * (1 - ‖z‖ / R) := mul_le_mul_of_nonneg_right hm1 (by linarith)
  have hrem_le :
      (p.natDegree : ℝ) * (‖z‖ / R) ^ (m + 1) / (((m : ℝ) + 1) * (1 - ‖z‖ / R)) ≤ ε / 2 := by
    calc (p.natDegree : ℝ) * (‖z‖ / R) ^ (m + 1) / (((m : ℝ) + 1) * (1 - ‖z‖ / R))
        ≤ (n : ℝ) * (1 - δ) ^ m / δ := div_le_div₀ (by positivity)
            (mul_le_mul (Nat.cast_le.mpr hdeg) hpow_succ (by positivity) (Nat.cast_nonneg n))
            hδ0 hden_ge
      _ ≤ (n : ℝ) * (δ * ε / (4 * ((n : ℝ) + 1))) / δ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_m (Nat.cast_nonneg n)) hδ0.le
      _ = ((n : ℝ) / ((n : ℝ) + 1)) * (ε / 4) := by
          field_simp [hδ0.ne', (show (n : ℝ) + 1 ≠ 0 by positivity)]
      _ ≤ 1 * (ε / 4) := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
      _ ≤ ε / 2 := by linarith
  simpa only [show 2 * (ε / 2) = ε by ring] using
    norm_exp_logTaylorPoly_sub_le_of_le hR_pos hp m hzR hrem_le (by linarith)

/-- Quotient form of `Polynomial.norm_exp_logTaylorPoly_sub_le` on `‖z‖ ≤ 1`. -/
theorem norm_exp_log_sub_one_le {p : ℂ[X]} {n m : ℕ} {δ ε : ℝ} {z : ℂ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hdeg : p.natDegree ≤ n)
    (hp : ∀ w : ℂ, ‖w‖ < (1 - δ)⁻¹ → p.eval w ≠ 0) (hz : ‖z‖ ≤ 1)
    (hm : logTaylorOrder n δ ε ≤ m) :
    ‖Complex.exp (Complex.log (p.eval 0) + (logTaylorPoly p m).eval z) / p.eval z - 1‖ ≤ ε := by
  have hpz : p.eval z ≠ 0 :=
    hp z (hz.trans_lt (one_lt_inv₀ (sub_pos.mpr hδ1) |>.mpr (sub_lt_self 1 hδ0)))
  rw [show Complex.exp (Complex.log (p.eval 0) + (logTaylorPoly p m).eval z) / p.eval z - 1 =
      (Complex.exp (Complex.log (p.eval 0) + (logTaylorPoly p m).eval z) - p.eval z) / p.eval z by
    field_simp [hpz], norm_div, div_le_iff₀ (norm_pos_iff.mpr hpz)]
  exact norm_exp_logTaylorPoly_sub_le hδ0 hδ1 hε0 hε1 hdeg hp hz hm

end ComplexApprox

section Witnesses

/-- Base case (`n = 0`): for nonzero `C c`, the Taylor--logarithm approximation is exact. -/
theorem norm_exp_logTaylorPoly_sub_C_eq_zero {c : ℂ} (hc : c ≠ 0) (m : ℕ) (z : ℂ) :
    ‖Complex.exp (Complex.log ((C c).eval 0) + (logTaylorPoly (C c) m).eval z) -
        (C c).eval z‖ = 0 := by simp [Complex.exp_log hc]

/-- Base-case relative-error bound for a nonzero constant polynomial `C c`. -/
theorem norm_exp_logTaylorPoly_C_sub_le {c : ℂ} (hc : c ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) (m : ℕ) (z : ℂ) :
    ‖Complex.exp (Complex.log ((C c).eval 0) + (logTaylorPoly (C c) m).eval z) -
      (C c).eval z‖ ≤ ε * ‖(C c).eval z‖ := by
  rw [norm_exp_logTaylorPoly_sub_C_eq_zero hc m z]; exact mul_nonneg hε (norm_nonneg _)

/-- Sharpness witness setup: `1 - 2 * X` is zero-free on the smaller open disk `‖z‖ < 1 / 2`. -/
theorem eval_one_sub_two_X_ne_zero_of_norm_lt_half {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    (1 - (2 : ℂ[X]) * X).eval z ≠ 0 := fun hev ↦ by
  have hz_eq : z = 1 / 2 := by
    simp only [eval_sub, eval_one, eval_mul, eval_ofNat, eval_X] at hev; linear_combination -hev / 2
  rw [hz_eq] at hz; norm_num at hz

/-- Sharpness witness root: `1 - 2 * X` vanishes at `z = 1 / 2` inside `‖z‖ ≤ 1`. -/
theorem eval_one_sub_two_X_half_eq_zero :
    (1 - (2 : ℂ[X]) * X).eval (1 / 2 : ℂ) = 0 ∧ ‖(1 / 2 : ℂ)‖ ≤ 1 := ⟨by simp, by norm_num⟩

/-- Sharpness witness failure at `z = 1 / 2`: for `1 - 2 * X`, the relative-error bound at
`z = 1 / 2` fails for every `m : ℕ` and `ε : ℝ`. -/
theorem not_norm_exp_logTaylorPoly_sub_le_one_sub_two_X_at_half (m : ℕ) (ε : ℝ) :
    ¬ ‖Complex.exp (Complex.log ((1 - (2 : ℂ[X]) * X).eval 0) +
        (logTaylorPoly (1 - (2 : ℂ[X]) * X) m).eval (1 / 2)) -
        (1 - (2 : ℂ[X]) * X).eval (1 / 2)‖ ≤ ε * ‖(1 - (2 : ℂ[X]) * X).eval (1 / 2)‖ := by
  rw [eval_one_sub_two_X_half_eq_zero.1, sub_zero, norm_zero, mul_zero, not_le, norm_pos_iff]
  exact Complex.exp_ne_zero _

/-- Sharpness witness sign-flip lower bound at `z = 1`: at `z = 1`, the approximation error for
`1 - 2 * X` strictly exceeds `1 = ‖(1 - 2 * X).eval 1‖` for every `m : ℕ`. -/
theorem one_lt_norm_exp_logTaylorPoly_sub_one_sub_two_X_at_one (m : ℕ) :
    1 < ‖Complex.exp (Complex.log ((1 - (2 : ℂ[X]) * X).eval 0) +
        (logTaylorPoly (1 - (2 : ℂ[X]) * X) m).eval 1) - (1 - (2 : ℂ[X]) * X).eval 1‖ := by
  have hev0 : (1 - (2 : ℂ[X]) * X).eval 0 = 1 := by simp
  have hev1 : (1 - (2 : ℂ[X]) * X).eval 1 = -1 := by
    simp only [eval_sub, eval_one, eval_mul, eval_ofNat, eval_X]; norm_num
  have hlogt : (logTaylorPoly (1 - (2 : ℂ[X]) * X) m).eval 1 =
      ((-∑ k ∈ Finset.Icc 1 m, (2 : ℝ) ^ k / (k : ℝ) : ℝ) : ℂ) := by
    rw [show (1 - (2 : ℂ[X]) * X : ℂ[X]) = 1 - C (2 : ℂ) * X by simp [C_ofNat],
      eval_logTaylorPoly_one_sub_C_mul_X]; push_cast; simp
  rw [hev0, Complex.log_one, zero_add, hlogt, hev1, ← Complex.ofReal_exp, sub_neg_eq_add,
    ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  linarith [Real.exp_pos (-∑ k ∈ Finset.Icc 1 m, (2 : ℝ) ^ k / (k : ℝ))]

/-- Sharpness failure at `z = 1`: for `1 - 2 * X` and any `ε ≤ 1`, the relative-error bound at
`z = 1` (`‖z‖ = 1`) fails for every `m : ℕ`. -/
theorem not_norm_exp_logTaylorPoly_sub_le_one_sub_two_X_at_one (m : ℕ) {ε : ℝ} (hε : ε ≤ 1) :
    ¬ ‖Complex.exp (Complex.log ((1 - (2 : ℂ[X]) * X).eval 0) +
        (logTaylorPoly (1 - (2 : ℂ[X]) * X) m).eval 1) - (1 - (2 : ℂ[X]) * X).eval 1‖ ≤
      ε * ‖(1 - (2 : ℂ[X]) * X).eval 1‖ := by
  have hev1 : ‖(1 - (2 : ℂ[X]) * X).eval 1‖ = 1 := by
    simp only [eval_sub, eval_one, eval_mul, eval_ofNat, eval_X]; norm_num
  rw [hev1, mul_one, not_le]
  exact hε.trans_lt (one_lt_norm_exp_logTaylorPoly_sub_one_sub_two_X_at_one m)

end Witnesses

end Polynomial
