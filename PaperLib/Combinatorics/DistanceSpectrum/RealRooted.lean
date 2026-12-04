module

public import PaperLib.Algebra.Polynomial.DerivativeSplits
public import PaperLib.Combinatorics.MatroidHodge.LogConcave
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic

import Mathlib.FieldTheory.IsRealClosed.Real

/-!
# Newton–Rolle Log-Concavity and Unimodality of Real-Rooted Polynomials

This module establishes, under standard Lean axioms, the unconditional Newton–Rolle log-concavity
inequalities for polynomials splitting over `ℝ` and the unimodality and local mode characterization
of strictly positive log-concave finite sequences over strictly ordered commutative semirings:

1. **Reversal closure of real-rooted polynomials**: polynomial reversal
   (`Polynomial.Splits.reverse`) preserves `Polynomial.Splits` over `ℝ` (complementing
   `Polynomial.Splits.derivative` and `Polynomial.Splits.iterate_derivative` from
   `PaperLib.Algebra.Polynomial.DerivativeSplits`).
2. **Quadratic discriminant and unconditional Newton–Rolle log-concavity**: nonnegativity of the
   quadratic discriminant (`Polynomial.Splits.four_mul_coeff_two_mul_coeff_zero_le_sq`), the
   cleared-denominator Newton inequality (`Polynomial.Splits.mul_coeff_mul_coeff_le_sq`), strict
   adjacent log-concavity when `a_{j-1} a_{j+1} > 0`
   (`Polynomial.Splits.coeff_mul_coeff_lt_sq_of_mul_pos`), unconditional adjacent log-concavity
   without sign restrictions (`Polynomial.Splits.coeff_mul_coeff_le_sq`,
   `Polynomial.Splits.coeff_mul_coeff_add_two_le_sq`), and finite-slice `IsLogConcaveFin` closure
   (`Polynomial.Splits.isLogConcaveFin_coeff`, `Polynomial.Splits.isLogConcaveFin_neg_coeff`,
   `Polynomial.Splits.isLogConcaveFin_coeff_shift`,
   `Polynomial.Splits.isLogConcaveFin_neg_coeff_shift`).
3. **Positive log-concave unimodality, local mode criterion, and sharpness witnesses**:
   unimodality (`IsLogConcaveFin.isUnimodalFin_of_pos`,
   `IsLogConcaveFin.isUnimodalFin_succ_of_pos`) and two-step local mode characterization
   (`IsLogConcaveFin.isModeOfFin_iff_of_pos`) for strictly positive log-concave sequences, with
   real-rooted specializations and mixed-sign (`(X - 1)(X + 2)`), valley (`(X - 1)^2`), and
   non-real-rooted (`X^2 + 1`) sharpness witnesses.

## Main declarations

- `Polynomial.Splits.reverse`.
- `Polynomial.Splits.four_mul_coeff_two_mul_coeff_zero_le_sq`,
  `Polynomial.Splits.mul_coeff_mul_coeff_le_sq`,
  `Polynomial.Splits.coeff_mul_coeff_lt_sq_of_mul_pos`,
  `Polynomial.Splits.coeff_mul_coeff_add_two_lt_sq_of_mul_pos`,
  `Polynomial.Splits.coeff_mul_coeff_le_sq`,
  `Polynomial.Splits.coeff_mul_coeff_add_two_le_sq`.
- `Polynomial.Splits.isLogConcaveFin_coeff`, `Polynomial.Splits.isLogConcaveFin_neg_coeff`,
  `Polynomial.Splits.isLogConcaveFin_coeff_shift`,
  `Polynomial.Splits.isLogConcaveFin_neg_coeff_shift`.
- `IsLogConcaveFin.isUnimodalFin_of_pos`, `IsLogConcaveFin.isUnimodalFin_succ_of_pos`,
  `IsLogConcaveFin.isModeOfFin_iff_of_pos`,
  `Polynomial.Splits.isUnimodalFin_coeff_of_pos`,
  `Polynomial.Splits.isUnimodalFin_neg_coeff_of_neg`,
  `Polynomial.Splits.isUnimodalFin_coeff_shift_of_pos`,
  `Polynomial.Splits.isUnimodalFin_neg_coeff_shift_of_neg`.
- `Polynomial.splits_X_sub_one_mul_X_add_two`,
  `Polynomial.coeff_zero_X_sub_one_mul_X_add_two`,
  `Polynomial.isLogConcaveFin_coeff_X_sub_one_mul_X_add_two`,
  `Polynomial.not_isUnimodalFin_coeff_X_sub_one_sq`,
  `Polynomial.not_splits_X_sq_add_one`,
  `Polynomial.not_isLogConcaveFin_coeff_X_sq_add_one`,
  `Polynomial.exists_nontrivial_splits_neg_coeff_isLogConcaveFin`,
  `Polynomial.exists_nontrivial_splits_pos_coeff_isUnimodalFin`.
-/

public section

/-! ### 1. Reversal Closure of Real-Rooted Polynomials -/

namespace Polynomial

private lemma coeff_iterate_derivative_top_ne_zero {p : Polynomial ℝ} (hp0 : p ≠ 0) {k : ℕ}
    (hk : k ≤ p.natDegree) :
    (Polynomial.derivative^[k] p).coeff (p.natDegree - k) ≠ 0 := by
  rw [coeff_iterate_derivative, Nat.sub_add_cancel hk, nsmul_eq_mul]
  have hdesc : (0 : ℝ) < (p.natDegree.descFactorial k : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hk
  exact mul_ne_zero hdesc.ne' (leadingCoeff_ne_zero.mpr hp0)

private lemma natDegree_iterate_derivative_eq_sub {p : Polynomial ℝ} (hp0 : p ≠ 0) {k : ℕ}
    (hk : k ≤ p.natDegree) :
    (Polynomial.derivative^[k] p).natDegree = p.natDegree - k :=
  le_antisymm (natDegree_iterate_derivative p k)
    (le_natDegree_of_ne_zero (coeff_iterate_derivative_top_ne_zero hp0 hk))

/-- Polynomial reversal preserves real-rootedness: if $p \in \mathbb{R}[X]$ splits over
$\mathbb{R}$, then its reciprocal polynomial $\mathrm{reverse}\, p \in \mathbb{R}[X]$ also splits
over $\mathbb{R}$. -/
theorem Splits.reverse {p : Polynomial ℝ} (hp : p.Splits) : p.reverse.Splits := by
  refine Submonoid.closure_induction ?_ (by rw [← C_1, reverse_C]; exact Splits.C 1)
    (fun f g _ _ hf hg ↦ (reverse_mul_of_domain f g).symm ▸ hf.mul hg) hp
  rintro f (⟨a, rfl⟩ | ⟨a, rfl⟩)
  · rw [reverse_C]; exact Splits.C a
  · exact Splits.of_natDegree_le_one ((reverse_natDegree_le _).trans (natDegree_X_add_C a).le)

/-! ### 2. Unconditional Newton–Rolle Inequalities and Log-Concavity -/

private lemma descFactorial_succ_self (t : ℕ) :
    (t + 1).descFactorial t = (t + 1) * Nat.factorial t := by
  have h := Nat.factorial_mul_descFactorial (n := t + 1) (k := t) (Nat.le_succ t)
  rw [Nat.add_sub_cancel_left, Nat.factorial_one, one_mul, Nat.factorial_succ] at h
  exact h

private lemma two_mul_descFactorial_add_two_self (t : ℕ) :
    2 * (t + 2).descFactorial t = (t + 2) * (t + 1) * Nat.factorial t := by
  have h := Nat.factorial_mul_descFactorial (n := t + 2) (k := t) (Nat.le_add_right t 2)
  rw [Nat.add_sub_cancel_left, show Nat.factorial 2 = 2 from rfl,
    Nat.factorial_succ (t + 1), Nat.factorial_succ t] at h
  linarith

/-- **Quadratic Real-Rooted Discriminant Inequality**: if $q \in \mathbb{R}[X]$ splits over
$\mathbb{R}$ and has natural degree $2$, then $4 q_2 q_0 \le q_1^2$. -/
theorem Splits.four_mul_coeff_two_mul_coeff_zero_le_sq {q : Polynomial ℝ} (hq : q.Splits)
    (hdeg : q.natDegree = 2) :
    4 * q.coeff 2 * q.coeff 0 ≤ q.coeff 1 ^ 2 := by
  obtain ⟨x, hx⟩ := hq.exists_eval_eq_zero
    (degree_ne_of_natDegree_ne (by rw [hdeg]; exact two_ne_zero))
  rw [eval_eq_sum_range' (n := 3) (by omega), Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one, mul_one] at hx
  have hid : q.coeff 1 ^ 2 - 4 * q.coeff 2 * q.coeff 0 =
      (2 * q.coeff 2 * x + q.coeff 1) ^ 2 -
        4 * q.coeff 2 * (q.coeff 0 + q.coeff 1 * x + q.coeff 2 * x ^ 2) := by ring
  rw [hx, mul_zero, sub_zero] at hid
  linarith [sq_nonneg (2 * q.coeff 2 * x + q.coeff 1), hid]

/-- **Quantitative Newton–Rolle Inequality**: for a polynomial $p \in \mathbb{R}[X]$ splitting over
$\mathbb{R}$ and an index $j \ge 1$ with $j + 1 \le \mathrm{natDegree}\, p$,
$(\mathrm{natDegree}\, p - (j - 1))(j + 1) p_{j - 1} p_{j + 1} \le
(\mathrm{natDegree}\, p - j) j p_j^2$. -/
theorem Splits.mul_coeff_mul_coeff_le_sq {p : Polynomial ℝ} (hp : p.Splits) {j : ℕ}
    (hj : 1 ≤ j) (hdeg : j + 1 ≤ p.natDegree) :
    ((p.natDegree - (j - 1) : ℕ) : ℝ) * (j + 1 : ℝ) * (p.coeff (j - 1) * p.coeff (j + 1)) ≤
      ((p.natDegree - j : ℕ) : ℝ) * (j : ℝ) * p.coeff j ^ 2 := by
  rcases le_or_gt (p.coeff (j - 1) * p.coeff (j + 1)) 0 with hnonpos | hmul_pos
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnonpos) (by positivity)
  have hp0 : p ≠ 0 := fun h ↦ by
    rw [h, coeff_zero, zero_mul] at hmul_pos; exact lt_irrefl 0 hmul_pos
  have ha_prev : p.coeff (j - 1) ≠ 0 := fun h ↦ by
    rw [h, zero_mul] at hmul_pos; exact lt_irrefl 0 hmul_pos
  set t := j - 1
  have hj_eq : j = t + 1 := (Nat.sub_add_cancel hj).symm
  set q := Polynomial.derivative^[t] p
  have hq_splits : q.Splits := hp.iterate_derivative t
  have hq_deg : q.natDegree = p.natDegree - t :=
    natDegree_iterate_derivative_eq_sub hp0 (by omega)
  set s := p.natDegree - (t + 2)
  have hm_eq : q.natDegree = s + 2 := by omega
  have hq0_val : q.coeff 0 = (Nat.factorial t : ℝ) * p.coeff t := by
    simp only [q, coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul]
  have hq1_val : q.coeff 1 = ((t + 1 : ℝ) * Nat.factorial t) * p.coeff (t + 1) := by
    have h := coeff_iterate_derivative (k := t) p 1
    rw [show 1 + t = t + 1 by omega, descFactorial_succ_self t, nsmul_eq_mul] at h
    simpa only [q, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using h
  have hq2_val : 2 * q.coeff 2 =
      ((t + 2 : ℝ) * (t + 1) * Nat.factorial t) * p.coeff (t + 2) := by
    have h := congrArg (2 * ·) (coeff_iterate_derivative (k := t) p 2)
    rw [show 2 + t = t + 2 by omega, nsmul_eq_mul, ← mul_assoc] at h
    have hcast : (2 : ℝ) * ((t + 2).descFactorial t : ℝ) =
        (t + 2 : ℝ) * (t + 1) * Nat.factorial t := by
      exact_mod_cast two_mul_descFactorial_add_two_self t
    rw [hcast] at h
    exact h
  have hq0_ne : q.coeff 0 ≠ 0 := by
    rw [hq0_val]
    exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero t) ha_prev
  have hq_ne : q ≠ 0 := fun h ↦ hq0_ne (by rw [h, coeff_zero])
  have hrev_splits : q.reverse.Splits := hq_splits.reverse
  have hrev_ne : q.reverse ≠ 0 := mt reverse_eq_zero.mp hq_ne
  have hrev_deg : q.reverse.natDegree = s + 2 := by
    rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (.inr hq0_ne), Nat.sub_zero, hm_eq]
  set rPoly := Polynomial.derivative^[s] q.reverse
  have hr_splits : rPoly.Splits := hrev_splits.iterate_derivative s
  have hr_deg : rPoly.natDegree = 2 := by
    rw [natDegree_iterate_derivative_eq_sub hrev_ne (by omega), hrev_deg]; omega
  have hdisc := hr_splits.four_mul_coeff_two_mul_coeff_zero_le_sq hr_deg
  have hr2_val : 2 * rPoly.coeff 2 =
      ((s + 2 : ℝ) * (s + 1) * Nat.factorial s) * q.coeff 0 := by
    have h := congrArg (2 * ·) (coeff_iterate_derivative (k := s) q.reverse 2)
    rw [show 2 + s = s + 2 by omega, nsmul_eq_mul, ← mul_assoc, coeff_reverse, hm_eq,
      revAt_le le_rfl, Nat.sub_self] at h
    have hcast : (2 : ℝ) * ((s + 2).descFactorial s : ℝ) =
        (s + 2 : ℝ) * (s + 1) * Nat.factorial s := by
      exact_mod_cast two_mul_descFactorial_add_two_self s
    rw [hcast] at h
    exact h
  have hr1_val : rPoly.coeff 1 = ((s + 1 : ℝ) * Nat.factorial s) * q.coeff 1 := by
    have h := coeff_iterate_derivative (k := s) q.reverse 1
    rw [show 1 + s = s + 1 by omega, descFactorial_succ_self s, nsmul_eq_mul,
      coeff_reverse, hm_eq, revAt_le (by omega), show s + 2 - (s + 1) = 1 by omega] at h
    simpa only [rPoly, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using h
  have hr0_val : 2 * rPoly.coeff 0 = (Nat.factorial s : ℝ) * (2 * q.coeff 2) := by
    have h := coeff_iterate_derivative (k := s) q.reverse 0
    rw [zero_add, Nat.descFactorial_self, nsmul_eq_mul, coeff_reverse, hm_eq,
      revAt_le (by omega), show s + 2 - s = 2 by omega] at h
    dsimp only [rPoly]
    rw [h]
    ring
  have hfact_pos : (0 : ℝ) < ((Nat.factorial s : ℝ) * Nat.factorial t) ^ 2 *
      ((s + 1 : ℝ) * (t + 1 : ℝ)) := by
    have hs_pos : (0 : ℝ) < Nat.factorial s := by exact_mod_cast Nat.factorial_pos s
    have ht_pos : (0 : ℝ) < Nat.factorial t := by exact_mod_cast Nat.factorial_pos t
    positivity
  have hscaled :
      (((Nat.factorial s : ℝ) * Nat.factorial t) ^ 2 * ((s + 1 : ℝ) * (t + 1 : ℝ))) *
        (((s + 2 : ℝ) * (t + 2 : ℝ)) * (p.coeff t * p.coeff (t + 2))) ≤
      (((Nat.factorial s : ℝ) * Nat.factorial t) ^ 2 * ((s + 1 : ℝ) * (t + 1 : ℝ))) *
        (((s + 1 : ℝ) * (t + 1 : ℝ)) * p.coeff (t + 1) ^ 2) := by
    calc (((Nat.factorial s : ℝ) * Nat.factorial t) ^ 2 * ((s + 1 : ℝ) * (t + 1 : ℝ))) *
            (((s + 2 : ℝ) * (t + 2 : ℝ)) * (p.coeff t * p.coeff (t + 2)))
        = (2 * rPoly.coeff 2) * (2 * rPoly.coeff 0) := by
            rw [hr2_val, hr0_val, hq0_val, hq2_val]; ring
      _ = 4 * rPoly.coeff 2 * rPoly.coeff 0 := by ring
      _ ≤ rPoly.coeff 1 ^ 2 := hdisc
      _ = (((Nat.factorial s : ℝ) * Nat.factorial t) ^ 2 * ((s + 1 : ℝ) * (t + 1 : ℝ))) *
            (((s + 1 : ℝ) * (t + 1 : ℝ)) * p.coeff (t + 1) ^ 2) := by
            rw [hr1_val, hq1_val]; ring
  have hcore := le_of_mul_le_mul_left hscaled hfact_pos
  have hs2 : ((p.natDegree - t : ℕ) : ℝ) = (s + 2 : ℝ) := by
    rw [show p.natDegree - t = s + 2 by omega]; push_cast; ring
  have hs1 : ((p.natDegree - j : ℕ) : ℝ) = (s + 1 : ℝ) := by
    rw [show p.natDegree - j = s + 1 by omega]; push_cast; ring
  have hj1 : (j : ℝ) = (t + 1 : ℝ) := by rw [hj_eq]; push_cast; ring
  have hj2 : (j + 1 : ℝ) = (t + 2 : ℝ) := by rw [hj_eq]; push_cast; ring
  rw [hs2, hs1, hj2, hj1, show j + 1 = t + 2 by omega, hj_eq]
  exact hcore

/-- **Strict Newton–Rolle Inequality**: if $p \in \mathbb{R}[X]$ splits over $\mathbb{R}$ and
$p_{j - 1} p_{j + 1} > 0$ for some $j \ge 1$, then $p_{j - 1} p_{j + 1} < p_j^2$. -/
theorem Splits.coeff_mul_coeff_lt_sq_of_mul_pos {p : Polynomial ℝ} (hp : p.Splits) {j : ℕ}
    (hj : 1 ≤ j) (hmul : 0 < p.coeff (j - 1) * p.coeff (j + 1)) :
    p.coeff (j - 1) * p.coeff (j + 1) < p.coeff j ^ 2 := by
  have ha_next : p.coeff (j + 1) ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at hmul; exact lt_irrefl 0 hmul
  have hdeg : j + 1 ≤ p.natDegree := le_natDegree_of_ne_zero ha_next
  have hquant := hp.mul_coeff_mul_coeff_le_sq hj hdeg
  have hm_lt : ((p.natDegree - j : ℕ) : ℝ) < ((p.natDegree - (j - 1) : ℕ) : ℝ) := by
    exact_mod_cast (show p.natDegree - j < p.natDegree - (j - 1) by omega)
  have hj_lt : (j : ℝ) < (j + 1 : ℝ) := lt_add_one (j : ℝ)
  have hmj_pos : (0 : ℝ) < ((p.natDegree - j : ℕ) : ℝ) * (j : ℝ) := by
    have h1 : (0 : ℝ) < ((p.natDegree - j : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < p.natDegree - j by omega)
    have h2 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    exact mul_pos h1 h2
  have hcoef_lt : ((p.natDegree - j : ℕ) : ℝ) * (j : ℝ) <
      ((p.natDegree - (j - 1) : ℕ) : ℝ) * (j + 1 : ℝ) := by
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    nlinarith
  exact lt_of_mul_lt_mul_left
    ((mul_lt_mul_of_pos_right hcoef_lt hmul).trans_le hquant) hmj_pos.le

/-- Shifted strict Newton–Rolle inequality: if $p \in \mathbb{R}[X]$ splits over $\mathbb{R}$ and
$p_k p_{k + 2} > 0$, then $p_k p_{k + 2} < p_{k + 1}^2$. -/
theorem Splits.coeff_mul_coeff_add_two_lt_sq_of_mul_pos {p : Polynomial ℝ} (hp : p.Splits)
    {k : ℕ} (hmul : 0 < p.coeff k * p.coeff (k + 2)) :
    p.coeff k * p.coeff (k + 2) < p.coeff (k + 1) ^ 2 :=
  hp.coeff_mul_coeff_lt_sq_of_mul_pos (j := k + 1) (Nat.le_add_left 1 k) hmul

/-- **Unconditional Newton–Rolle Inequality**: for every polynomial $p \in \mathbb{R}[X]$ splitting
over $\mathbb{R}$ (including constant polynomials and $0$) and every $j \ge 1$,
$p_{j - 1} p_{j + 1} \le p_j^2$, without any sign assumption on roots or coefficients. -/
theorem Splits.coeff_mul_coeff_le_sq {p : Polynomial ℝ} (hp : p.Splits) (j : ℕ) (hj : 1 ≤ j) :
    p.coeff (j - 1) * p.coeff (j + 1) ≤ p.coeff j ^ 2 := by
  rcases le_or_gt (p.coeff (j - 1) * p.coeff (j + 1)) 0 with hle | hpos
  · exact hle.trans (sq_nonneg (p.coeff j))
  · exact (hp.coeff_mul_coeff_lt_sq_of_mul_pos hj hpos).le

/-- Index-shifted unconditional Newton–Rolle inequality: for every polynomial $p \in \mathbb{R}[X]$
splitting over $\mathbb{R}$ and every $k \in \mathbb{N}$, $p_k p_{k + 2} \le p_{k + 1}^2$. -/
theorem Splits.coeff_mul_coeff_add_two_le_sq {p : Polynomial ℝ} (hp : p.Splits) (k : ℕ) :
    p.coeff k * p.coeff (k + 2) ≤ p.coeff (k + 1) ^ 2 :=
  hp.coeff_mul_coeff_le_sq (k + 1) (Nat.le_add_left 1 k)

/-- **Unconditional Log-Concavity of Real-Rooted Polynomial Coefficients**: for any
$p \in \mathbb{R}[X]$ splitting over $\mathbb{R}$ and any length $n \in \mathbb{N}$, the finite
coefficient prefix $(p_0, \dots, p_{n - 1}) : \mathrm{Fin}\, n \to \mathbb{R}$ satisfies
`IsLogConcaveFin`. -/
theorem Splits.isLogConcaveFin_coeff {p : Polynomial ℝ} (hp : p.Splits) (n : ℕ) :
    IsLogConcaveFin (fun i : Fin n ↦ p.coeff i.1) := by
  rw [isLogConcaveFin_iff]
  intro k _
  exact hp.coeff_mul_coeff_add_two_le_sq k

/-- Negated coefficient prefixes $(-p_0, \dots, -p_{n - 1}) : \mathrm{Fin}\, n \to \mathbb{R}$ of a
real-rooted polynomial $p \in \mathbb{R}[X]$ satisfy `IsLogConcaveFin`. -/
theorem Splits.isLogConcaveFin_neg_coeff {p : Polynomial ℝ} (hp : p.Splits) (n : ℕ) :
    IsLogConcaveFin (fun i : Fin n ↦ -p.coeff i.1) := by
  simpa only [coeff_neg] using hp.neg.isLogConcaveFin_coeff n

/-- Contiguous shifted coefficient slices $i \mapsto p_{s + i}$ on $\mathrm{Fin}\, n$ of a
real-rooted polynomial $p \in \mathbb{R}[X]$ satisfy `IsLogConcaveFin`. -/
theorem Splits.isLogConcaveFin_coeff_shift {p : Polynomial ℝ} (hp : p.Splits) (s n : ℕ) :
    IsLogConcaveFin (fun i : Fin n ↦ p.coeff (s + i.1)) := by
  rw [isLogConcaveFin_iff]
  intro k _
  dsimp only
  rw [show s + (k + 1) = (s + k) + 1 by omega, show s + (k + 2) = (s + k) + 2 by omega]
  exact hp.coeff_mul_coeff_add_two_le_sq (s + k)

/-- Negated contiguous shifted coefficient slices $i \mapsto -p_{s + i}$ on $\mathrm{Fin}\, n$ of a
real-rooted polynomial $p \in \mathbb{R}[X]$ satisfy `IsLogConcaveFin`. -/
theorem Splits.isLogConcaveFin_neg_coeff_shift {p : Polynomial ℝ} (hp : p.Splits) (s n : ℕ) :
    IsLogConcaveFin (fun i : Fin n ↦ -p.coeff (s + i.1)) := by
  simpa only [coeff_neg] using hp.neg.isLogConcaveFin_coeff_shift s n

end Polynomial

/-! ### 3. Unimodality of Positive Log-Concave Sequences -/

section PositiveLogConcaveUnimodal

/-- **Unimodality of Strictly Positive Log-Concave Sequences**: on a nonempty finite index type
$\mathrm{Fin}\, n$ over a linearly ordered commutative semiring with strict multiplication order,
every strictly positive log-concave sequence is unimodal. -/
theorem IsLogConcaveFin.isUnimodalFin_of_pos {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} [NeZero n] {a : Fin n → R} (hpos : ∀ i, 0 < a i)
    (hlc : IsLogConcaveFin a) : IsUnimodalFin a := by
  rw [isLogConcaveFin_iff] at hlc
  have hn : 0 < n := NeZero.pos n
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨k, -, hk_max⟩ := Finset.exists_max_image Finset.univ a hne
  have hle_k : ∀ i : Fin n, a i ≤ a k := fun i ↦ hk_max i (Finset.mem_univ i)
  refine ⟨k, IsModeOfFin.of_adjacent (fun i hi hik ↦ ?_) (fun j hj hkj ↦ ?_)⟩
  · by_contra hnot
    have hlt : a ⟨i.1 + 1, hi⟩ < a i := not_le.mp hnot
    have hprop : ∀ r : ℕ, i.1 ≤ r → (hr : r + 1 < n) →
        a ⟨r + 1, hr⟩ < a ⟨r, by omega⟩ ∧ a ⟨r + 1, hr⟩ < a i := by
      intro r hir
      induction r, hir using Nat.le_induction with
      | base => exact fun _ ↦ ⟨hlt, hlt⟩
      | succ m _ ih =>
        intro hm2
        obtain ⟨ih_adj, ih_top⟩ := ih (by omega)
        have hmul_lt : a ⟨m + 1, by omega⟩ * a ⟨m + 2, hm2⟩ <
            a ⟨m, by omega⟩ * a ⟨m + 2, hm2⟩ :=
          mul_lt_mul_of_pos_right ih_adj (hpos ⟨m + 2, hm2⟩)
        have hlc_step : a ⟨m, by omega⟩ * a ⟨m + 2, hm2⟩ ≤
            a ⟨m + 1, by omega⟩ * a ⟨m + 1, by omega⟩ := by
          simpa only [sq] using hlc m hm2
        have hnext : a ⟨m + 2, hm2⟩ < a ⟨m + 1, by omega⟩ :=
          lt_of_mul_lt_mul_left (hmul_lt.trans_le hlc_step) (hpos ⟨m + 1, by omega⟩).le
        exact ⟨hnext, hnext.trans ih_top⟩
    have hk_lt : a ⟨k.1 - 1 + 1, by omega⟩ < a i :=
      (hprop (k.1 - 1) (by omega) (by omega)).2
    rw [show (⟨k.1 - 1 + 1, by omega⟩ : Fin n) = k from Fin.ext (by simp only; omega)] at hk_lt
    exact (hk_lt.trans_le (hle_k i)).false
  · have hanti : ∀ r : ℕ, k.1 ≤ r → (hr : r + 1 < n) →
        a ⟨r + 1, hr⟩ ≤ a ⟨r, by omega⟩ := by
      intro r hkr
      induction r, hkr using Nat.le_induction with
      | base => exact fun hk1 ↦ hle_k ⟨k.1 + 1, hk1⟩
      | succ m _ ih =>
        intro hm2
        have hprev : a ⟨m + 1, by omega⟩ ≤ a ⟨m, by omega⟩ := ih (by omega)
        have hmul_le : a ⟨m + 1, by omega⟩ * a ⟨m + 2, hm2⟩ ≤
            a ⟨m, by omega⟩ * a ⟨m + 2, hm2⟩ :=
          mul_le_mul_of_nonneg_right hprev (hpos ⟨m + 2, hm2⟩).le
        have hlc_step : a ⟨m, by omega⟩ * a ⟨m + 2, hm2⟩ ≤
            a ⟨m + 1, by omega⟩ * a ⟨m + 1, by omega⟩ := by
          simpa only [sq] using hlc m hm2
        exact le_of_mul_le_mul_left (hmul_le.trans hlc_step) (hpos ⟨m + 1, by omega⟩)
    exact hanti j.1 hkj hj

/-- Unimodality of strictly positive log-concave sequences $(a_0, \dots, a_n)$ indexed by
$\mathrm{Fin}\, (n + 1)$. -/
theorem IsLogConcaveFin.isUnimodalFin_succ_of_pos {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {a : Fin (n + 1) → R} (hpos : ∀ i, 0 < a i)
    (hlc : IsLogConcaveFin a) : IsUnimodalFin a :=
  hlc.isUnimodalFin_of_pos hpos


/-- On a strictly positive log-concave finite sequence `a : Fin n → R`, an index `k : Fin n` is a
mode of `a` if and only if `a` does not decrease at the single step immediately preceding `k` and
does not increase at the single step immediately following `k`. -/
theorem IsLogConcaveFin.isModeOfFin_iff_of_pos {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {a : Fin n → R} (hpos : ∀ i, 0 < a i)
    (hlc : IsLogConcaveFin a) (k : Fin n) :
    IsModeOfFin a k ↔
      (∀ hk : 0 < k.1, a ⟨k.1 - 1, by omega⟩ ≤ a k) ∧
        (∀ hk : k.1 + 1 < n, a ⟨k.1 + 1, hk⟩ ≤ a k) := by
  rw [isLogConcaveFin_iff] at hlc
  refine ⟨fun h ↦ ⟨fun hk ↦ h.mono_left (Fin.mk_le_mk.mpr (by omega)) le_rfl,
      fun hk ↦ h.anti_right le_rfl (Fin.mk_le_mk.mpr (by omega))⟩,
    fun ⟨hleft, hright⟩ ↦ IsModeOfFin.of_adjacent (fun i hi hik ↦ ?_) (fun j hj hkj ↦ ?_)⟩
  · by_contra hnot
    have hlt : a ⟨i.1 + 1, hi⟩ < a i := not_le.mp hnot
    have hprop : ∀ r : ℕ, i.1 ≤ r → (hr : r + 1 < n) → a ⟨r + 1, hr⟩ < a ⟨r, by omega⟩ := by
      intro r hir
      induction r, hir using Nat.le_induction with
      | base => exact fun _ ↦ hlt
      | succ m _ ih =>
        intro hm2
        have hmul_lt := mul_lt_mul_of_pos_right (ih (by omega)) (hpos ⟨m + 2, hm2⟩)
        have hlc_step : a ⟨m, by omega⟩ * a ⟨m + 2, hm2⟩ ≤
            a ⟨m + 1, by omega⟩ * a ⟨m + 1, by omega⟩ := by simpa only [sq] using hlc m hm2
        exact lt_of_mul_lt_mul_left (hmul_lt.trans_le hlc_step) (hpos ⟨m + 1, by omega⟩).le
    have hik_val : i.1 < k.1 := hik
    have hk_lt := hprop (k.1 - 1) (by omega) (by omega)
    rw [show (⟨k.1 - 1 + 1, by omega⟩ : Fin n) = k from Fin.ext (by simp only; omega)] at hk_lt
    exact (hk_lt.trans_le (hleft (by omega))).false
  · have hkj_val : k.1 ≤ j.1 := hkj
    have hanti : ∀ r : ℕ, k.1 ≤ r → (hr : r + 1 < n) → a ⟨r + 1, hr⟩ ≤ a ⟨r, by omega⟩ := by
      intro r hkr
      induction r, hkr using Nat.le_induction with
      | base => exact fun hk1 ↦ hright hk1
      | succ m _ ih =>
        intro hm2
        have hmul_le := mul_le_mul_of_nonneg_right (ih (by omega)) (hpos ⟨m + 2, hm2⟩).le
        have hlc_step : a ⟨m, by omega⟩ * a ⟨m + 2, hm2⟩ ≤
            a ⟨m + 1, by omega⟩ * a ⟨m + 1, by omega⟩ := by simpa only [sq] using hlc m hm2
        exact le_of_mul_le_mul_left (hmul_le.trans hlc_step) (hpos ⟨m + 1, by omega⟩)
    exact hanti j.1 hkj_val hj

end PositiveLogConcaveUnimodal

namespace Polynomial

/-- If a polynomial $p \in \mathbb{R}[X]$ splits over $\mathbb{R}$ and its coefficients
$p_0, \dots, p_{n - 1}$ are strictly positive on a nonempty $\mathrm{Fin}\, n$, then
$(p_0, \dots, p_{n - 1})$ is unimodal. -/
theorem Splits.isUnimodalFin_coeff_of_pos {p : Polynomial ℝ} (hp : p.Splits) {n : ℕ} [NeZero n]
    (hpos : ∀ i : Fin n, 0 < p.coeff i.1) :
    IsUnimodalFin (fun i : Fin n ↦ p.coeff i.1) :=
  (hp.isLogConcaveFin_coeff n).isUnimodalFin_of_pos hpos

/-- If a polynomial $p \in \mathbb{R}[X]$ splits over $\mathbb{R}$ and its coefficients
$p_0, \dots, p_{n - 1}$ are strictly negative on a nonempty $\mathrm{Fin}\, n$, then the negated
sequence $(-p_0, \dots, -p_{n - 1})$ is unimodal. -/
theorem Splits.isUnimodalFin_neg_coeff_of_neg {p : Polynomial ℝ} (hp : p.Splits) {n : ℕ} [NeZero n]
    (hneg : ∀ i : Fin n, p.coeff i.1 < 0) :
    IsUnimodalFin (fun i : Fin n ↦ -p.coeff i.1) :=
  (hp.isLogConcaveFin_neg_coeff n).isUnimodalFin_of_pos fun i ↦ neg_pos.mpr (hneg i)

/-- If a polynomial $p \in \mathbb{R}[X]$ splits over $\mathbb{R}$ and a nonempty shifted slice
$i \mapsto p_{s + i}$ on $\mathrm{Fin}\, n$ is strictly positive, then that slice is unimodal. -/
theorem Splits.isUnimodalFin_coeff_shift_of_pos {p : Polynomial ℝ} (hp : p.Splits) {s n : ℕ}
    [NeZero n] (hpos : ∀ i : Fin n, 0 < p.coeff (s + i.1)) :
    IsUnimodalFin (fun i : Fin n ↦ p.coeff (s + i.1)) :=
  (hp.isLogConcaveFin_coeff_shift s n).isUnimodalFin_of_pos hpos

/-- If a polynomial $p \in \mathbb{R}[X]$ splits over $\mathbb{R}$ and a nonempty shifted slice
$i \mapsto p_{s + i}$ on $\mathrm{Fin}\, n$ is strictly negative, then the negated slice
$i \mapsto -p_{s + i}$ is unimodal. -/
theorem Splits.isUnimodalFin_neg_coeff_shift_of_neg {p : Polynomial ℝ} (hp : p.Splits) {s n : ℕ}
    [NeZero n] (hneg : ∀ i : Fin n, p.coeff (s + i.1) < 0) :
    IsUnimodalFin (fun i : Fin n ↦ -p.coeff (s + i.1)) :=
  (hp.isLogConcaveFin_neg_coeff_shift s n).isUnimodalFin_of_pos fun i ↦ neg_pos.mpr (hneg i)

/-! ### 4. Mixed-Sign, Positivity-Sharpness, and Non-Real-Rootedness Witnesses -/

/-- Mixed-sign real-rooted witness: $(X - 1)(X + 2) \in \mathbb{R}[X]$ splits into linear factors
over $\mathbb{R}$. -/
theorem splits_X_sub_one_mul_X_add_two :
    ((X - 1) * (X + 2) : Polynomial ℝ).Splits := by
  rw [← C_1, ← map_ofNat C 2]
  exact (Splits.X_sub_C 1).mul (Splits.X_add_C 2)

/-- Mixed-sign real-rooted witness: $(X - 1)(X + 2) \in \mathbb{R}[X]$ has negative constant
coefficient $-2$. -/
theorem coeff_zero_X_sub_one_mul_X_add_two :
    ((X - 1) * (X + 2) : Polynomial ℝ).coeff 0 = -2 := by
  rw [coeff_zero_eq_eval_zero]; norm_num

/-- Mixed-sign real-rooted witness: although $(X - 1)(X + 2) \in \mathbb{R}[X]$ has negative
constant coefficient $-2$, every finite coefficient prefix $(p_0, \dots, p_{n - 1})$ satisfies
`IsLogConcaveFin`. -/
theorem isLogConcaveFin_coeff_X_sub_one_mul_X_add_two (n : ℕ) :
    IsLogConcaveFin (fun i : Fin n ↦ ((X - 1) * (X + 2) : Polynomial ℝ).coeff i.1) :=
  splits_X_sub_one_mul_X_add_two.isLogConcaveFin_coeff n

/-- Positivity-sharpness witness for `IsLogConcaveFin.isUnimodalFin_of_pos`: the real-rooted
polynomial $(X - 1)^2 = X^2 - 2X + 1 \in \mathbb{R}[X]$ splits over $\mathbb{R}$ and has
log-concave coefficients $(1, -2, 1)$ on $\mathrm{Fin}\, 3$, yet $(1, -2, 1)$ is not unimodal. -/
theorem not_isUnimodalFin_coeff_X_sub_one_sq :
    ((X - 1) ^ 2 : Polynomial ℝ).Splits ∧
      IsLogConcaveFin (fun i : Fin 3 ↦ ((X - 1) ^ 2 : Polynomial ℝ).coeff i.1) ∧
      ¬ IsUnimodalFin (fun i : Fin 3 ↦ ((X - 1) ^ 2 : Polynomial ℝ).coeff i.1) := by
  have hsp : ((X - 1) ^ 2 : Polynomial ℝ).Splits := by
    rw [← C_1]
    exact (Splits.X_sub_C 1).pow 2
  refine ⟨hsp, hsp.isLogConcaveFin_coeff 3, ?_⟩
  have hpoly : ((X - 1) ^ 2 : Polynomial ℝ) = X ^ 2 - C 2 * X + C 1 := by
    rw [map_ofNat C 2, C_1]; ring
  have hc0 : ((X - 1) ^ 2 : Polynomial ℝ).coeff 0 = 1 := by
    rw [hpoly]; norm_num [coeff_one, coeff_X_pow, coeff_X]
  have hc1 : ((X - 1) ^ 2 : Polynomial ℝ).coeff 1 = -2 := by
    rw [hpoly]; norm_num [coeff_one, coeff_X_pow, coeff_X]
  have hc2 : ((X - 1) ^ 2 : Polynomial ℝ).coeff 2 = 1 := by
    rw [hpoly]; norm_num [coeff_one, coeff_X_pow, coeff_X]
  rw [isUnimodalFin_iff]
  rintro ⟨k, hk⟩
  rw [isModeOfFin_iff] at hk
  rcases k with ⟨_ | _ | _ | k, hk_lt⟩
  · have h := hk.2 ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
      (Fin.mk_le_mk.mpr (by omega))
    dsimp only at h; linarith [hc1, hc2]
  · have h := hk.1 ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
      (Fin.mk_le_mk.mpr (by omega))
    dsimp only at h; linarith [hc0, hc1]
  · have h := hk.1 ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
      (Fin.mk_le_mk.mpr (by omega))
    dsimp only at h; linarith [hc0, hc1]
  · omega

/-- Real-rootedness sharpness counterexample: $X^2 + 1 \in \mathbb{R}[X]$ does not split over
$\mathbb{R}$. -/
theorem not_splits_X_sq_add_one : ¬ (X ^ 2 + 1 : Polynomial ℝ).Splits := by
  intro hsp
  have hdeg : (X ^ 2 + 1 : Polynomial ℝ).natDegree = 2 := by
    rw [← C_1]
    exact natDegree_X_pow_add_C
  obtain ⟨x, hx⟩ := hsp.exists_eval_eq_zero
    (degree_ne_of_natDegree_ne (by rw [hdeg]; exact two_ne_zero))
  simp only [eval_add, eval_pow, eval_X, eval_one] at hx
  nlinarith [sq_nonneg x]

/-- Real-rootedness sharpness counterexample: the coefficient sequence $(1, 0, 1)$ of
$X^2 + 1 \in \mathbb{R}[X]$ on $\mathrm{Fin}\, 3$ fails `IsLogConcaveFin`. -/
theorem not_isLogConcaveFin_coeff_X_sq_add_one :
    ¬ IsLogConcaveFin (fun i : Fin 3 ↦ (X ^ 2 + 1 : Polynomial ℝ).coeff i.1) := by
  rw [isLogConcaveFin_iff]
  intro hlc
  have h0 := hlc 0 (by omega)
  dsimp only at h0
  have hc0 : (X ^ 2 + 1 : Polynomial ℝ).coeff 0 = 1 := by
    norm_num [coeff_one, coeff_X_pow]
  have hc1 : (X ^ 2 + 1 : Polynomial ℝ).coeff 1 = 0 := by
    norm_num [coeff_one, coeff_X_pow]
  have hc2 : (X ^ 2 + 1 : Polynomial ℝ).coeff 2 = 1 := by
    norm_num [coeff_one, coeff_X_pow]
  rw [hc0, hc1, hc2] at h0
  norm_num at h0

/-- Nontrivial mixed-sign intended-domain witness: there exists a polynomial $p \in \mathbb{R}[X]$
splitting over $\mathbb{R}$ with $p_0 < 0$ whose coefficients on a nontrivial $\mathrm{Fin}\, n$
satisfy `IsLogConcaveFin`. -/
theorem exists_nontrivial_splits_neg_coeff_isLogConcaveFin :
    ∃ (n : ℕ) (p : Polynomial ℝ), Nontrivial (Fin n) ∧ p.Splits ∧ p.coeff 0 < 0 ∧
      IsLogConcaveFin (fun i : Fin n ↦ p.coeff i.1) :=
  ⟨3, (X - 1) * (X + 2), inferInstance, splits_X_sub_one_mul_X_add_two,
    by rw [coeff_zero_X_sub_one_mul_X_add_two]; norm_num,
    isLogConcaveFin_coeff_X_sub_one_mul_X_add_two 3⟩

/-- Nontrivial joint intended-domain witness for real-rooted positive log-concave unimodality:
$(X + 1)(X + 2) = X^2 + 3X + 2 \in \mathbb{R}[X]$ splits over $\mathbb{R}$ and has strictly
positive, log-concave, unimodal coefficients $(2, 3, 1)$ on $\mathrm{Fin}\, 3$. -/
theorem exists_nontrivial_splits_pos_coeff_isUnimodalFin :
    ∃ (n : ℕ) (_ : NeZero n) (p : Polynomial ℝ),
      Nontrivial (Fin n) ∧ p.Splits ∧ (∀ i : Fin n, 0 < p.coeff i.1) ∧
        IsLogConcaveFin (fun i : Fin n ↦ p.coeff i.1) ∧
        IsUnimodalFin (fun i : Fin n ↦ p.coeff i.1) := by
  have hsp : ((X + 1) * (X + 2) : Polynomial ℝ).Splits := by
    rw [← C_1, ← map_ofNat C 2]
    exact (Splits.X_add_C 1).mul (Splits.X_add_C 2)
  have hpoly : ((X + 1) * (X + 2) : Polynomial ℝ) = X ^ 2 + C 3 * X + C 2 := by
    rw [map_ofNat C 3, map_ofNat C 2]; ring
  have hpos : ∀ i : Fin 3, 0 < ((X + 1) * (X + 2) : Polynomial ℝ).coeff i.1 := by
    rintro ⟨_ | _ | _ | i, hi⟩
    · dsimp only; rw [hpoly]; norm_num [coeff_X_pow, coeff_X]
    · dsimp only; rw [hpoly]; norm_num [coeff_X_pow, coeff_X]
    · dsimp only; rw [hpoly]; norm_num [coeff_X_pow, coeff_X]
    · omega
  exact ⟨3, inferInstance, (X + 1) * (X + 2), inferInstance, hsp, hpos,
    hsp.isLogConcaveFin_coeff 3, hsp.isUnimodalFin_coeff_of_pos hpos⟩

end Polynomial
