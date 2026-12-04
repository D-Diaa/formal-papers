module

public import PaperLib.Probability.Combinatorics.ConfigurationModel.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Analytic and Combinatorial Foundations for Regular Configuration Colorings

Provides self-contained Stirling bounds for factorials and double factorials, a single-variable
entropy-quadratic inequality, the finite KL inequality, exact multinomial fiber counts, and exact
counts of pairings with prescribed symmetric zero-diagonal block-intersection matrices.

All theorems in this module are proved strictly under standard Lean axioms.

## Main declarations

- `config_two_le_exp_one`, `config_exp_one_le_four`: elementary numerical bounds on `Real.exp 1`
  reused across the configuration-model chromatic asymptotics modules.
- `stirling_factorial_lower`, `stirling_factorial_upper`, `doubleFactorial_two_mul_bounds`,
  `entropy_quad_le`, `kl_div_nonneg`, `card_fiber_balanced_eq`, `card_pairings_with_matrix_eq`.

## References

- A. M. Frieze and T. Łuczak, *On the independence and chromatic numbers of random regular
  graphs*, J. Combin. Theory Ser. B **54** (1992), 123–132,
  doi:10.1016/0095-8956(92)90070-E.
- C. Cooper, A. M. Frieze, B. Reed, and O. Riordan, *Random regular graphs of non-constant
  degree: independence and chromatic number*, Combin. Probab. Comput. **11** (2002), 323–341,
  doi:10.1017/S0963548302005254.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal Finset Nat ProbabilityTheory

namespace PaperLib.SimpleGraph

/-! ### 1. Elementary Stirling Bounds and Entropy-Quadratic Inequality -/

section ExponentialHelpers

/-- Lower bound `2 ≤ exp 1`. -/
theorem config_two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

/-- Upper bound `exp 1 ≤ 4`. -/
theorem config_exp_one_le_four : Real.exp 1 ≤ 4 := by
  linarith [Real.exp_one_lt_d9]

/-- Elementary Stirling lower bound `(k / e) ^ k ≤ k!` for every `k : ℕ`. -/
theorem config_pow_div_exp_le_factorial (k : ℕ) :
    ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
  have hterm : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    exact (Finset.single_le_sum (f := fun i ↦ (k : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ ↦ by positivity) hmem).trans hsum
  have hexp : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at hterm
  rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) k)]
  linarith

end ExponentialHelpers

section AnalyticBounds

private lemma factorial_le_exp_mul_self_mul {k : ℕ} (hk : 1 ≤ k) :
    (k.factorial : ℝ) ≤ Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [zero_add, Nat.factorial_one, Nat.cast_one, mul_one, pow_one, one_div]
      rw [mul_inv_cancel₀ (Real.exp_pos 1).ne']
    · have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      have hm1_r : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hlog : (1 : ℝ) / ((m : ℝ) + 1) ≤ Real.log (((m : ℝ) + 1) / (m : ℝ)) := by
        have hsub : 1 - 1 / ((m : ℝ) + 1) = (m : ℝ) / ((m : ℝ) + 1) := by
          field_simp [hm1_r.ne']; ring
        have hle := Real.log_le_sub_one_of_pos (div_pos hm_r hm1_r)
        have hinv : Real.log (((m : ℝ) + 1) / (m : ℝ)) = -Real.log ((m : ℝ) / ((m : ℝ) + 1)) := by
          rw [← Real.log_inv, inv_div]
        linarith
      have hexp_le : Real.exp 1 ≤ (((m : ℝ) + 1) / (m : ℝ)) ^ (m + 1) := by
        have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) * Real.log (((m : ℝ) + 1) / (m : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hlog hm1_r.le
          rwa [mul_one_div_cancel hm1_r.ne'] at this
        calc Real.exp 1
            ≤ Real.exp (((m + 1 : ℕ) : ℝ) * Real.log (((m : ℝ) + 1) / (m : ℝ))) := by
              rw [Nat.cast_add, Nat.cast_one]; exact Real.exp_le_exp.mpr h1
          _ = (((m : ℝ) + 1) / (m : ℝ)) ^ (m + 1) := by
              rw [Real.exp_nat_mul, Real.exp_log (div_pos hm1_r hm_r)]
      have hpow_step :
          Real.exp 1 * (m : ℝ) ^ (m + 1) ≤ ((m : ℝ) + 1) ^ (m + 1) := by
        have := mul_le_mul_of_nonneg_right hexp_le (pow_nonneg hm_r.le (m + 1))
        rwa [div_pow, div_mul_cancel₀ _ (pow_pos hm_r (m + 1)).ne'] at this
      have ih' := ih hm_pos
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hrewrite :
          ((m : ℝ) + 1) * (Real.exp 1 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) ≤
            Real.exp 1 * ((m : ℝ) + 1) * (((m : ℝ) + 1) / Real.exp 1) ^ (m + 1) := by
        rw [div_pow, div_pow, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc,
          div_le_div_iff₀ (pow_pos (Real.exp_pos 1) m) (pow_pos (Real.exp_pos 1) (m + 1))]
        have hlhs :
            ((m : ℝ) + 1) * (Real.exp 1 * (m : ℝ) * (m : ℝ) ^ m) * Real.exp 1 ^ (m + 1) =
              ((m : ℝ) + 1) * Real.exp 1 ^ (m + 1) * (Real.exp 1 * (m : ℝ) ^ (m + 1)) := by
          rw [pow_succ (m : ℝ) m]; ring
        have hrhs :
            Real.exp 1 * ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ (m + 1) * Real.exp 1 ^ m =
              ((m : ℝ) + 1) * Real.exp 1 ^ (m + 1) * ((m : ℝ) + 1) ^ (m + 1) := by
          rw [pow_succ (Real.exp 1) m]; ring
        rw [hlhs, hrhs]
        exact mul_le_mul_of_nonneg_left hpow_step (by positivity)
      exact (mul_le_mul_of_nonneg_left ih' hm1_r.le).trans hrewrite

/-- Non-asymptotic Stirling upper bound `k! ≤ e * (k + 1) * (k / e) ^ k` valid for all `k : ℕ`. -/
theorem factorial_le_exp_mul_succ_mul (k : ℕ) :
    (k.factorial : ℝ) ≤ Real.exp 1 * ((k : ℝ) + 1) * ((k : ℝ) / Real.exp 1) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_add, mul_one, zero_div,
      pow_zero]
    linarith [config_two_le_exp_one]
  · refine (factorial_le_exp_mul_self_mul hk).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 1).le) (by positivity)

private lemma two_mul_factorial_eq (h : ℕ) :
    (2 * h).factorial = 2 ^ h * h.factorial * ∏ j ∈ Finset.range h, (2 * j + 1) := by
  induction h with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
      Finset.prod_range_succ, Nat.factorial_succ, pow_succ, ih]
    ring

/-- Two-sided non-asymptotic Stirling bounds on `#(pairingFinset α)` for a finite type `α` of even
cardinality `2 * h` (`h ≥ 1`). -/
theorem card_pairingFinset_bounds {α : Type*} [Fintype α] [DecidableEq α] {h : ℕ}
    (hh : 1 ≤ h) (hcard : Fintype.card α = 2 * h) :
    (Real.exp 1 * ((2 * h : ℕ) : ℝ))⁻¹ * (((2 * h : ℕ) : ℝ) / Real.exp 1) ^ h ≤
      (#(_root_.SimpleGraph.pairingFinset α) : ℝ) ∧
    (#(_root_.SimpleGraph.pairingFinset α) : ℝ) ≤
      Real.exp 1 * ((2 * h : ℕ) : ℝ) * (((2 * h : ℕ) : ℝ) / Real.exp 1) ^ h := by
  have hprod : #(_root_.SimpleGraph.pairingFinset α) = ∏ j ∈ Finset.range h, (2 * j + 1) :=
    _root_.SimpleGraph.card_pairingFinset_eq_prod hcard
  have hfac_nat : (2 * h).factorial =
      2 ^ h * h.factorial * #(_root_.SimpleGraph.pairingFinset α) := by
    rw [hprod]; exact two_mul_factorial_eq h
  have hfac_R : ((2 * h).factorial : ℝ) =
      (2 : ℝ) ^ h * (h.factorial : ℝ) * (#(_root_.SimpleGraph.pairingFinset α) : ℝ) := by
    exact_mod_cast hfac_nat
  have h2h_pos : (0 : ℝ) < ((2 * h : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * h)
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hpow_id :
      (((2 * h : ℕ) : ℝ) / Real.exp 1) ^ (2 * h) =
        (2 : ℝ) ^ h * ((h : ℝ) / Real.exp 1) ^ h * (((2 * h : ℕ) : ℝ) / Real.exp 1) ^ h := by
    have hsplit : (((2 * h : ℕ) : ℝ) / Real.exp 1) ^ h =
        (2 : ℝ) ^ h * ((h : ℝ) / Real.exp 1) ^ h := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, mul_pow]
    have hsq : ∀ x : ℝ, x ^ (2 * h) = x ^ h * x ^ h := fun x ↦ by rw [two_mul, pow_add]
    rw [hsq, hsplit]
  constructor
  · have hlo_2h := config_pow_div_exp_le_factorial (2 * h)
    have hhi_h := factorial_le_exp_mul_self_mul hh
    have h1 : (((2 * h : ℕ) : ℝ) / Real.exp 1) ^ (2 * h) ≤
        (2 : ℝ) ^ h * (Real.exp 1 * (h : ℝ) * ((h : ℝ) / Real.exp 1) ^ h) *
          (#(_root_.SimpleGraph.pairingFinset α) : ℝ) := by
      calc (((2 * h : ℕ) : ℝ) / Real.exp 1) ^ (2 * h) ≤ ((2 * h).factorial : ℝ) := hlo_2h
        _ = (2 : ℝ) ^ h * (h.factorial : ℝ) * (#(_root_.SimpleGraph.pairingFinset α) : ℝ) := hfac_R
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hhi_h (by positivity)) (Nat.cast_nonneg _)
    rw [hpow_id] at h1
    have hcancel_pos : (0 : ℝ) < (2 : ℝ) ^ h * ((h : ℝ) / Real.exp 1) ^ h := by positivity
    have h2 : (((2 * h : ℕ) : ℝ) / Real.exp 1) ^ h ≤
        Real.exp 1 * (h : ℝ) * (#(_root_.SimpleGraph.pairingFinset α) : ℝ) := by
      refine le_of_mul_le_mul_left ?_ hcancel_pos
      linarith [show (2 : ℝ) ^ h * ((h : ℝ) / Real.exp 1) ^ h *
            (Real.exp 1 * (h : ℝ) * (#(_root_.SimpleGraph.pairingFinset α) : ℝ)) =
          (2 : ℝ) ^ h * (Real.exp 1 * (h : ℝ) * ((h : ℝ) / Real.exp 1) ^ h) *
            (#(_root_.SimpleGraph.pairingFinset α) : ℝ) by ring]
    have h3 : Real.exp 1 * (h : ℝ) ≤ Real.exp 1 * ((2 * h : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]; nlinarith
    have h4 : (((2 * h : ℕ) : ℝ) / Real.exp 1) ^ h ≤
        Real.exp 1 * ((2 * h : ℕ) : ℝ) * (#(_root_.SimpleGraph.pairingFinset α) : ℝ) :=
      h2.trans (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _))
    rw [inv_mul_eq_div, div_le_iff₀ (mul_pos he_pos h2h_pos)]
    linarith
  · have hhi_2h := factorial_le_exp_mul_self_mul (by omega : 1 ≤ 2 * h)
    have hlo_h := config_pow_div_exp_le_factorial h
    have h1 : (2 : ℝ) ^ h * ((h : ℝ) / Real.exp 1) ^ h *
        (#(_root_.SimpleGraph.pairingFinset α) : ℝ) ≤
        Real.exp 1 * ((2 * h : ℕ) : ℝ) * (((2 * h : ℕ) : ℝ) / Real.exp 1) ^ (2 * h) := by
      calc (2 : ℝ) ^ h * ((h : ℝ) / Real.exp 1) ^ h * (#(_root_.SimpleGraph.pairingFinset α) : ℝ)
          ≤ (2 : ℝ) ^ h * (h.factorial : ℝ) * (#(_root_.SimpleGraph.pairingFinset α) : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlo_h (by positivity)) (Nat.cast_nonneg _)
        _ = ((2 * h).factorial : ℝ) := hfac_R.symm
        _ ≤ Real.exp 1 * ((2 * h : ℕ) : ℝ) * (((2 * h : ℕ) : ℝ) / Real.exp 1) ^ (2 * h) := hhi_2h
    rw [hpow_id] at h1
    have hcancel_pos : (0 : ℝ) < (2 : ℝ) ^ h * ((h : ℝ) / Real.exp 1) ^ h := by positivity
    refine le_of_mul_le_mul_left ?_ hcancel_pos
    linarith [show (2 : ℝ) ^ h * ((h : ℝ) / Real.exp 1) ^ h *
          (Real.exp 1 * ((2 * h : ℕ) : ℝ) * (((2 * h : ℕ) : ℝ) / Real.exp 1) ^ h) =
        Real.exp 1 * ((2 * h : ℕ) : ℝ) *
          ((2 : ℝ) ^ h * ((h : ℝ) / Real.exp 1) ^ h * (((2 * h : ℕ) : ℝ) / Real.exp 1) ^ h) by
      ring]

/-- Single-variable entropy-quadratic inequality: for `q ≥ 2` and `A > 0` with `2 * A < q` and
`A + 1 ≤ Real.log q`, every `x ∈ [0, 1]` satisfies
`0 ≤ x * Real.log (q * x) - (1 - 2 * A / q) * (x - 1 / q) - A * (x ^ 2 - 1 / q ^ 2)`. -/
theorem single_var_entropy_quad_nonneg {q A : ℝ} (hq : 2 ≤ q) (hA : 0 < A)
    (h2A : 2 * A < q) (hlog : A + 1 ≤ Real.log q) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ x * Real.log (q * x) - (1 - 2 * A / q) * (x - 1 / q) - A * (x ^ 2 - 1 / q ^ 2) := by
  have hq_pos : 0 < q := by linarith
  let f : ℝ → ℝ := fun t ↦
    t * Real.log (q * t) - (1 - 2 * A / q) * (t - 1 / q) - A * (t ^ 2 - 1 / q ^ 2)
  let f' : ℝ → ℝ := fun t ↦ Real.log (q * t) + 2 * A / q - 2 * A * t
  change 0 ≤ f x
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp only [f, mul_zero, Real.log_zero, zero_sub, mul_neg, sq, sub_neg_eq_add, zero_add]
    have hAq : A / q < 1 := (div_lt_one hq_pos).mpr (by linarith)
    have hrew : (1 - 2 * A / q) * (1 / q) + A * (1 / (q * q)) = (1 - A / q) / q := by
      field_simp [hq_pos.ne']; ring
    rw [hrew]; exact div_nonneg (by linarith) hq_pos.le
  have hf_deriv : ∀ t : ℝ, 0 < t → HasDerivAt f (f' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s ↦ s * Real.log (q * s)) (Real.log (q * t) + 1) t := by
      have hlog_d : HasDerivAt (fun s ↦ Real.log (q * s)) (t⁻¹) t := by
        have hmul := (hasDerivAt_id t).const_mul q
        have hcomp := (Real.hasDerivAt_log (mul_pos hq_pos ht).ne').comp t hmul
        refine hcomp.congr_deriv ?_
        field_simp [hq_pos.ne', ht.ne']
      have hprod := (hasDerivAt_id t).mul hlog_d
      refine hprod.congr_deriv ?_
      simp only [id_eq]
      field_simp [ht.ne']
    have h2 : HasDerivAt (fun s ↦ (1 - 2 * A / q) * (s - 1 / q)) (1 - 2 * A / q) t := by
      simpa using (((hasDerivAt_id t).sub_const (1 / q)).const_mul (1 - 2 * A / q))
    have h3 : HasDerivAt (fun s ↦ A * (s ^ 2 - 1 / q ^ 2)) (2 * A * t) t := by
      have hp := ((hasDerivAt_pow 2 t).sub_const (1 / q ^ 2)).const_mul A
      refine hp.congr_deriv ?_; ring
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    dsimp only [f']; ring
  have hf'_deriv : ∀ t : ℝ, 0 < t → HasDerivAt f' (t⁻¹ - 2 * A) t := by
    intro t ht
    have hlog_d : HasDerivAt (fun s ↦ Real.log (q * s)) (t⁻¹) t := by
      have hmul := (hasDerivAt_id t).const_mul q
      have hcomp := (Real.hasDerivAt_log (mul_pos hq_pos ht).ne').comp t hmul
      refine hcomp.congr_deriv ?_
      field_simp [hq_pos.ne', ht.ne']
    have hlin : HasDerivAt (fun s ↦ 2 * A * s) (2 * A) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * A)
    exact (hlog_d.add_const (2 * A / q)).sub hlin
  have hf_invq : f (1 / q) = 0 := by
    dsimp only [f]
    rw [mul_one_div_cancel hq_pos.ne', Real.log_one, mul_zero, sub_self, mul_zero, sub_zero,
      one_div_pow, sub_self, mul_zero, sub_zero]
  have hf'_invq : f' (1 / q) = 0 := by
    dsimp only [f']
    rw [mul_one_div_cancel hq_pos.ne', Real.log_one, zero_add]
    ring
  have hf_cont : ∀ {a b : ℝ}, 0 < a → a ≤ b → ContinuousOn f (Set.Icc a b) := fun ha _ t ht ↦
    (hf_deriv t (ha.trans_le ht.1)).continuousAt.continuousWithinAt
  have hf'_cont : ∀ {a b : ℝ}, 0 < a → a ≤ b → ContinuousOn f' (Set.Icc a b) := fun ha _ t ht ↦
    (hf'_deriv t (ha.trans_le ht.1)).continuousAt.continuousWithinAt
  set x₀ : ℝ := (2 * A)⁻¹
  have hx₀_pos : 0 < x₀ := by positivity
  have hinvq_lt_x₀ : 1 / q < x₀ := by
    rw [one_div]
    exact inv_strictAnti₀ (by positivity) h2A
  have hf_le_x₀ : ∀ y : ℝ, 0 < y → y ≤ x₀ → 0 ≤ f y := by
    intro y hy_pos hy_le
    rcases lt_trichotomy y (1 / q) with hlt | rfl | hgt
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
        (hf_cont hy_pos hlt.le) (fun t ht ↦ hf_deriv t (hy_pos.trans ht.1))
      have hc_pos : 0 < c := hy_pos.trans hc.1
      have hc_lt_x₀ : c < x₀ := hc.2.trans hinvq_lt_x₀
      obtain ⟨d, hd, hslope'⟩ := exists_hasDerivAt_eq_slope f' (fun t ↦ t⁻¹ - 2 * A) hc.2
        (hf'_cont hc_pos hc.2.le) (fun t ht ↦ hf'_deriv t (hc_pos.trans ht.1))
      have hd_pos : 0 < d := hc_pos.trans hd.1
      have hd_le_x₀ : d ≤ x₀ := hd.2.le.trans hinvq_lt_x₀.le
      have hderiv_nn : 0 ≤ d⁻¹ - 2 * A := by
        have hinv : 2 * A ≤ d⁻¹ := by
          rw [le_inv_comm₀ (by positivity) hd_pos]
          exact hd_le_x₀
        linarith
      have hf'c_le : f' c ≤ 0 := by
        have hpos : 0 < 1 / q - c := sub_pos.mpr hc.2
        have hmul := (eq_div_iff hpos.ne').mp hslope'
        rw [hf'_invq, zero_sub] at hmul
        nlinarith
      have hpos : 0 < 1 / q - y := sub_pos.mpr hlt
      have hmul := (eq_div_iff hpos.ne').mp hslope
      rw [hf_invq, zero_sub] at hmul
      nlinarith
    · exact hf_invq.ge
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt
        (hf_cont (by positivity) hgt.le)
        (fun t ht ↦ hf_deriv t ((by positivity : (0 : ℝ) < 1 / q).trans ht.1))
      have hc_pos : 0 < c := (by positivity : (0 : ℝ) < 1 / q).trans hc.1
      obtain ⟨d, hd, hslope'⟩ := exists_hasDerivAt_eq_slope f' (fun t ↦ t⁻¹ - 2 * A) hc.1
        (hf'_cont (by positivity) hc.1.le)
        (fun t ht ↦ hf'_deriv t ((by positivity : (0 : ℝ) < 1 / q).trans ht.1))
      have hd_pos : 0 < d := (by positivity : (0 : ℝ) < 1 / q).trans hd.1
      have hd_le_x₀ : d ≤ x₀ := (hd.2.trans hc.2).le.trans hy_le
      have hderiv_nn : 0 ≤ d⁻¹ - 2 * A := by
        have hinv : 2 * A ≤ d⁻¹ := by
          rw [le_inv_comm₀ (by positivity) hd_pos]
          exact hd_le_x₀
        linarith
      have hf'c_ge : 0 ≤ f' c := by
        have hpos : 0 < c - 1 / q := sub_pos.mpr hc.1
        have hmul := (eq_div_iff hpos.ne').mp hslope'
        rw [hf'_invq, sub_zero] at hmul
        nlinarith
      have hpos : 0 < y - 1 / q := sub_pos.mpr hgt
      have hmul := (eq_div_iff hpos.ne').mp hslope
      rw [hf_invq, sub_zero] at hmul
      nlinarith
  by_cases hx_le : x ≤ x₀
  · exact hf_le_x₀ x hx_pos hx_le
  · push Not at hx_le
    rcases eq_or_lt_of_le hx1 with rfl | hx_lt1
    · dsimp only [f]
      rw [mul_one, one_mul, one_pow]
      have hrew : Real.log q - (1 - 2 * A / q) * (1 - 1 / q) - A * (1 - 1 / q ^ 2) =
          (Real.log q - 1 - A) + 1 / q + (A / q) * (2 - 1 / q) := by
        field_simp [hq_pos.ne']; ring
      rw [hrew]
      have h1q : 1 / q ≤ 1 := div_le_one_of_le₀ (by linarith) hq_pos.le
      have hterm : 0 ≤ 1 / q + (A / q) * (2 - 1 / q) := by
        have : 0 ≤ 2 - 1 / q := by linarith
        positivity
      linarith
    · by_contra hneg
      push Not at hneg
      have hfx₀ : 0 ≤ f x₀ := hf_le_x₀ x₀ hx₀_pos le_rfl
      have hf1 : 0 ≤ f 1 := by
        dsimp only [f]
        rw [mul_one, one_mul, one_pow]
        have hrew : Real.log q - (1 - 2 * A / q) * (1 - 1 / q) - A * (1 - 1 / q ^ 2) =
            (Real.log q - 1 - A) + 1 / q + (A / q) * (2 - 1 / q) := by
          field_simp [hq_pos.ne']; ring
        rw [hrew]
        have h1q : 1 / q ≤ 1 := div_le_one_of_le₀ (by linarith) hq_pos.le
        have hterm : 0 ≤ 1 / q + (A / q) * (2 - 1 / q) := by
          have : 0 ≤ 2 - 1 / q := by linarith
          positivity
        linarith
      obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope f f' hx_le
        (hf_cont hx₀_pos hx_le.le) (fun t ht ↦ hf_deriv t (hx₀_pos.trans ht.1))
      obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope f f' hx_lt1
        (hf_cont hx_pos hx_lt1.le) (fun t ht ↦ hf_deriv t (hx_pos.trans ht.1))
      have hf'c₁_neg : f' c₁ < 0 := by
        rw [hs₁]
        exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hx_le)
      have hf'c₂_pos : 0 < f' c₂ := by
        rw [hs₂]
        exact div_pos (by linarith) (sub_pos.mpr hx_lt1)
      have hc₁_lt_c₂ : c₁ < c₂ := hc₁.2.trans hc₂.1
      have hc₁_pos : 0 < c₁ := hx₀_pos.trans hc₁.1
      obtain ⟨d, hd, hsd⟩ := exists_hasDerivAt_eq_slope f' (fun t ↦ t⁻¹ - 2 * A) hc₁_lt_c₂
        (hf'_cont hc₁_pos hc₁_lt_c₂.le) (fun t ht ↦ hf'_deriv t (hc₁_pos.trans ht.1))
      have hd_gt_x₀ : x₀ < d := hc₁.1.trans hd.1
      have hderiv_le : d⁻¹ - 2 * A ≤ 0 := by
        have hinv : d⁻¹ ≤ 2 * A := by
          rw [inv_le_comm₀ (hx₀_pos.trans hd_gt_x₀) (by positivity)]
          exact hd_gt_x₀.le
        linarith
      have hpos_diff : 0 < f' c₂ - f' c₁ := by linarith
      have hslope_pos : 0 < (f' c₂ - f' c₁) / (c₂ - c₁) :=
        div_pos hpos_diff (sub_pos.mpr hc₁_lt_c₂)
      linarith

/-- Jensen/KL inequality for nonnegative weights on a finite set. -/
theorem kl_sum_le_log_sum {ι : Type*} (E : Finset ι)
    (Q P : ι → ℝ) (hQ_nn : ∀ e ∈ E, 0 ≤ Q e) (hQ_sum : ∑ e ∈ E, Q e = 1)
    (hP_nn : ∀ e ∈ E, 0 ≤ P e) (hP_pos : ∀ e ∈ E, 0 < Q e → 0 < P e)
    (hS_pos : 0 < ∑ e ∈ E, P e) :
    ∑ e ∈ E, Q e * Real.log (P e / Q e) ≤ Real.log (∑ e ∈ E, P e) := by
  set S : ℝ := ∑ e ∈ E, P e
  have hterm : ∀ e ∈ E, Q e * Real.log (P e / (Q e * S)) ≤ P e / S - Q e := by
    intro e he
    rcases eq_or_lt_of_le (hQ_nn e he) with hQ0 | hQ_pos
    · rw [← hQ0, zero_mul, sub_zero]
      exact div_nonneg (hP_nn e he) hS_pos.le
    · have hPe_pos : 0 < P e := hP_pos e he hQ_pos
      have hy_pos : 0 < P e / (Q e * S) := div_pos hPe_pos (mul_pos hQ_pos hS_pos)
      have hlog := Real.log_le_sub_one_of_pos hy_pos
      have hmul := mul_le_mul_of_nonneg_left hlog hQ_pos.le
      refine hmul.trans_eq ?_
      field_simp [hQ_pos.ne', hS_pos.ne']
  have hsum_le : ∑ e ∈ E, Q e * Real.log (P e / (Q e * S)) ≤ 0 := by
    calc ∑ e ∈ E, Q e * Real.log (P e / (Q e * S))
        ≤ ∑ e ∈ E, (P e / S - Q e) := Finset.sum_le_sum hterm
      _ = (∑ e ∈ E, P e) / S - ∑ e ∈ E, Q e := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_div]
      _ = 0 := by rw [div_self hS_pos.ne', hQ_sum, sub_self]
  have hsplit : ∑ e ∈ E, Q e * Real.log (P e / (Q e * S)) =
      (∑ e ∈ E, Q e * Real.log (P e / Q e)) - Real.log S := by
    have hcongr : ∀ e ∈ E, Q e * Real.log (P e / (Q e * S)) =
        Q e * Real.log (P e / Q e) - Q e * Real.log S := by
      intro e he
      rcases eq_or_lt_of_le (hQ_nn e he) with hQ0 | hQ_pos
      · simp [← hQ0]
      · have hPe_pos : 0 < P e := hP_pos e he hQ_pos
        rw [div_mul_eq_div_div, Real.log_div (div_pos hPe_pos hQ_pos).ne' hS_pos.ne']
        ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, ← Finset.sum_mul, hQ_sum, one_mul]
  linarith

end AnalyticBounds

/-! ### 2. Exact Combinatorial Counts for Balanced Colorings and Block-Matrix Pairings -/

section CombinatorialCounts

/-- Exact multinomial count of functions with prescribed fiber sizes. -/
theorem card_fun_fiber_eq {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (t : ι → ℕ) (ht : ∑ i, t i = Fintype.card α) :
    #(Finset.univ.filter fun f : α → ι ↦
        ∀ i : ι, #(Finset.univ.filter fun x : α ↦ f x = i) = t i) *
      ∏ i : ι, (t i).factorial = (Fintype.card α).factorial := by
  let F : Finset (α → ι) := Finset.univ.filter fun f : α → ι ↦
    ∀ i : ι, #(Finset.univ.filter fun x : α ↦ f x = i) = t i
  have hcard_sigma : Fintype.card (Σ i : ι, Fin (t i)) = Fintype.card α := by
    simp [Fintype.card_sigma, ht]
  let e₀ : α ≃ Σ i : ι, Fin (t i) := Fintype.equivOfCardEq hcard_sigma.symm
  let f₀ : α → ι := fun x ↦ (e₀ x).1
  have hf₀_mem : f₀ ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩
    rw [← Fintype.card_subtype]
    have hbij : {x : α // f₀ x = i} ≃ Fin (t i) :=
      { toFun := fun ⟨x, hx⟩ ↦ hx ▸ (e₀ x).2
        invFun := fun j ↦ ⟨e₀.symm ⟨i, j⟩, by simp [f₀]⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
          have hpair : ∀ (p : Σ i' : ι, Fin (t i')) (hp : p.1 = i),
              (⟨i, hp ▸ p.2⟩ : Σ i' : ι, Fin (t i')) = p := fun ⟨_, _⟩ hp ↦ by cases hp; rfl
          change e₀.symm ⟨i, hx ▸ (e₀ x).2⟩ = x
          rw [hpair (e₀ x) hx, e₀.symm_apply_apply]
        right_inv := fun j ↦ by
          have hcast : ∀ (p : Σ i' : ι, Fin (t i')) (hp : p = ⟨i, j⟩) (h1 : p.1 = i),
              h1 ▸ p.2 = j := fun _ hp _ ↦ by subst hp; rfl
          exact hcast (e₀ (e₀.symm ⟨i, j⟩)) (e₀.apply_symm_apply ⟨i, j⟩) _ }
    rw [Fintype.card_congr hbij, Fintype.card_fin]
  let Φ : Equiv.Perm α → (α → ι) := fun π ↦ f₀ ∘ π
  have hΦ_maps : Set.MapsTo Φ (Finset.univ : Finset (Equiv.Perm α)) F := by
    intro π _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩
    have hcard_eq : #(Finset.univ.filter fun x : α ↦ f₀ (π x) = i) =
        #(Finset.univ.filter fun y : α ↦ f₀ y = i) := by
      refine Finset.card_bij (fun x _ ↦ π x)
        (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h ↦ π.injective h)
        (fun y hy ↦ ⟨π.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.mp hy).2⟩, π.apply_symm_apply y⟩)
    exact hcard_eq.trans ((Finset.mem_filter.mp hf₀_mem).2 i)
  have hstab_card : #(Finset.univ.filter fun τ : Equiv.Perm α ↦ f₀ ∘ τ = f₀) =
      ∏ i : ι, (t i).factorial := by
    rw [← Fintype.card_subtype]
    let eStab : {τ : Equiv.Perm α // f₀ ∘ τ = f₀} ≃
        ∀ i : ι, Equiv.Perm {x : α // f₀ x = i} :=
      { toFun := fun ⟨τ, hτ⟩ i ↦
          { toFun := fun ⟨x, hx⟩ ↦ ⟨τ x, (congrFun hτ x).trans hx⟩
            invFun := fun ⟨y, hy⟩ ↦ ⟨τ.symm y, by
              have h1 : f₀ (τ (τ.symm y)) = f₀ (τ.symm y) := congrFun hτ (τ.symm y)
              rw [τ.apply_symm_apply] at h1
              exact h1.symm.trans hy⟩
            left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (τ.symm_apply_apply x)
            right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (τ.apply_symm_apply y) }
        invFun := fun σ ↦
          let toF : α → α := fun x ↦ (σ (f₀ x) ⟨x, rfl⟩).1
          let invF : α → α := fun x ↦ ((σ (f₀ x)).symm ⟨x, rfl⟩).1
          have hto_f : ∀ x, f₀ (toF x) = f₀ x := fun x ↦ (σ (f₀ x) ⟨x, rfl⟩).2
          have hinv_f : ∀ x, f₀ (invF x) = f₀ x := fun x ↦ ((σ (f₀ x)).symm ⟨x, rfl⟩).2
          have hcast_symm : ∀ {a b : ι} (h : a = b) (y : α) (hy : f₀ y = a),
              ((σ b).symm ⟨y, hy.trans h⟩).1 = ((σ a).symm ⟨y, hy⟩).1 := fun h _ _ ↦ by
            cases h; rfl
          have hcast_to : ∀ {a b : ι} (h : a = b) (y : α) (hy : f₀ y = a),
              (σ b ⟨y, hy.trans h⟩).1 = (σ a ⟨y, hy⟩).1 := fun h _ _ ↦ by
            cases h; rfl
          have hli : Function.LeftInverse invF toF := fun x ↦ by
            have h1 : (⟨toF x, hto_f x⟩ : {y : α // f₀ y = f₀ x}) = σ (f₀ x) ⟨x, rfl⟩ :=
              Subtype.ext rfl
            have h2 : invF (toF x) = ((σ (f₀ x)).symm ⟨toF x, hto_f x⟩).1 :=
              (hcast_symm (hto_f x) (toF x) rfl).symm
            rw [h2, h1, Equiv.symm_apply_apply]
          have hri : Function.RightInverse invF toF := fun x ↦ by
            have h1 : (⟨invF x, hinv_f x⟩ : {y : α // f₀ y = f₀ x}) =
                (σ (f₀ x)).symm ⟨x, rfl⟩ := Subtype.ext rfl
            have h2 : toF (invF x) = (σ (f₀ x) ⟨invF x, hinv_f x⟩).1 :=
              (hcast_to (hinv_f x) (invF x) rfl).symm
            rw [h2, h1, Equiv.apply_symm_apply]
          ⟨⟨toF, invF, hli, hri⟩, funext hto_f⟩
        left_inv := fun ⟨τ, hτ⟩ ↦ Subtype.ext (Equiv.ext fun x ↦ rfl)
        right_inv := fun σ ↦ funext fun i ↦ Equiv.ext fun ⟨x, hx⟩ ↦ Subtype.ext <| by
          subst hx; rfl }
    rw [Fintype.card_congr eStab, Fintype.card_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fintype.card_perm, Fintype.card_subtype, (Finset.mem_filter.mp hf₀_mem).2 i]
  have hfib_card : ∀ f ∈ F, #(Finset.univ.filter fun π : Equiv.Perm α ↦ Φ π = f) =
      ∏ i : ι, (t i).factorial := by
    intro f hf
    have hcard_fib : ∀ i : ι, Fintype.card {x : α // f x = i} = Fintype.card {x : α // f₀ x = i} :=
      fun i ↦ by
        rw [Fintype.card_subtype, Fintype.card_subtype, (Finset.mem_filter.mp hf).2 i,
          (Finset.mem_filter.mp hf₀_mem).2 i]
    let eFib : ∀ i : ι, {x : α // f x = i} ≃ {x : α // f₀ x = i} :=
      fun i ↦ Fintype.equivOfCardEq (hcard_fib i)
    let π₀ : Equiv.Perm α :=
      ((Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight eFib)).trans
        (Equiv.sigmaFiberEquiv f₀)
    have hπ₀ : Φ π₀ = f := funext fun x ↦ (eFib (f x) ⟨x, rfl⟩).2
    rw [← hstab_card]
    refine Finset.card_bij (fun π _ ↦ π₀.symm.trans π) (fun π hπ ↦ ?_)
      (fun π₁ _ π₂ _ h ↦ by
        have := congrArg (fun τ : Equiv.Perm α ↦ π₀.trans τ) h
        simpa [← Equiv.trans_assoc] using this)
      (fun τ hτ ↦ ⟨π₀.trans τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun x ↦ by
        have h1 : f₀ (τ (π₀ x)) = f₀ (π₀ x) := congrFun (Finset.mem_filter.mp hτ).2 (π₀ x)
        have h2 : f₀ (π₀ x) = f x := congrFun hπ₀ x
        exact h1.trans h2⟩, by ext x; simp⟩)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun y ↦ ?_⟩
    have h1 : f₀ (π (π₀.symm y)) = f (π₀.symm y) := congrFun (Finset.mem_filter.mp hπ).2 (π₀.symm y)
    have h2 : f₀ (π₀ (π₀.symm y)) = f (π₀.symm y) := congrFun hπ₀ (π₀.symm y)
    rw [π₀.apply_symm_apply] at h2
    exact h1.trans h2.symm
  have htot := Finset.card_eq_sum_card_fiberwise (f := Φ) (s := Finset.univ) (t := F) hΦ_maps
  rw [Finset.card_univ, Fintype.card_perm] at htot
  rw [htot, Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul]

/-- Exact count of pairings with prescribed symmetric zero-diagonal block matrix. -/
theorem card_pairingFinset_matrix_eq {α : Type*} [Fintype α] [DecidableEq α]
    {K : ℕ} (g : α → Fin K) (b : Fin K → Fin K → ℕ)
    (hdiag : ∀ u, b u u = 0) (hsym : ∀ u v, b u v = b v u)
    (hrow : ∀ u, ∑ v : Fin K, b u v = #(Finset.univ.filter fun x : α ↦ g x = u)) :
    #((_root_.SimpleGraph.pairingFinset α).filter fun σ ↦
        ∀ u v : Fin K, #(Finset.univ.filter fun x : α ↦ g x = u ∧ g (σ x) = v) = b u v) *
      (∏ p ∈ Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 < p.2), (b p.1 p.2).factorial) =
    ∏ u : Fin K, (#(Finset.univ.filter fun x : α ↦ g x = u)).factorial := by
  let P : Finset (Equiv.Perm α) := (_root_.SimpleGraph.pairingFinset α).filter fun σ ↦
    ∀ u v : Fin K, #(Finset.univ.filter fun x : α ↦ g x = u ∧ g (σ x) = v) = b u v
  let B : Fin K → Type _ := fun u ↦ {x : α // g x = u}
  let F : ∀ u : Fin K, Finset (B u → Fin K) := fun u ↦
    Finset.univ.filter fun f : B u → Fin K ↦
      ∀ v : Fin K, #(Finset.univ.filter fun x : B u ↦ f x = v) = b u v
  let Pairs := {p : Fin K × Fin K // p.1 < p.2}
  let T := Σ (f : ∀ u : Fin K, F u),
    ∀ p : Pairs, {x : B p.1.1 // (f p.1.1).1 x = p.1.2} ≃ {y : B p.1.2 // (f p.1.2).1 y = p.1.1}
  have hFu_ne_self : ∀ (u : Fin K) (f : F u) (x : B u), f.1 x ≠ u := by
    intro u f x hEq
    have hpos : 0 < #(Finset.univ.filter fun y : B u ↦ f.1 y = u) :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩⟩
    rw [(Finset.mem_filter.mp f.2).2 u, hdiag u] at hpos
    omega
  let toT : P → T := fun ⟨σ, hσ⟩ ↦
    have hσP : _root_.SimpleGraph.IsPairing σ :=
      _root_.SimpleGraph.mem_pairingFinset.mp (Finset.mem_filter.mp hσ).1
    have hσb : ∀ u v : Fin K,
        #(Finset.univ.filter fun x : α ↦ g x = u ∧ g (σ x) = v) = b u v :=
      (Finset.mem_filter.mp hσ).2
    let f : ∀ u : Fin K, F u := fun u ↦
      ⟨fun x ↦ g (σ x.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v ↦ by
        rw [← hσb u v]
        refine Finset.card_bij (fun x _ ↦ x.1)
          (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun y hy ↦ ⟨⟨y, (Finset.mem_filter.mp hy).2.1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.2⟩, rfl⟩)⟩⟩
    let φ : ∀ p : Pairs,
        {x : B p.1.1 // (f p.1.1).1 x = p.1.2} ≃ {y : B p.1.2 // (f p.1.2).1 y = p.1.1} :=
      fun p ↦
        { toFun := fun ⟨⟨x, hxu⟩, hxv⟩ ↦ ⟨⟨σ x, hxv⟩, by
            change g (σ (σ x)) = p.1.1; rw [hσP.1 x]; exact hxu⟩
          invFun := fun ⟨⟨y, hyv⟩, hyu⟩ ↦ ⟨⟨σ y, hyu⟩, by
            change g (σ (σ y)) = p.1.2; rw [hσP.1 y]; exact hyv⟩
          left_inv := fun ⟨⟨x, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext (hσP.1 x))
          right_inv := fun ⟨⟨y, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext (hσP.1 y)) }
    ⟨f, φ⟩
  let ofT_fun : T → α → α := fun ⟨f, φ⟩ x ↦
    let u := g x
    let v := (f u).1 ⟨x, rfl⟩
    if h : u < v then
      (φ ⟨(u, v), h⟩ ⟨⟨x, rfl⟩, rfl⟩).1.1
    else
      have hlt : v < u := lt_of_le_of_ne (le_of_not_gt h) (hFu_ne_self u (f u) ⟨x, rfl⟩)
      ((φ ⟨(v, u), hlt⟩).symm ⟨⟨x, rfl⟩, rfl⟩).1.1
  have hcast_f : ∀ (f : ∀ u : Fin K, F u) {u v : Fin K} (h : u = v) (y : α) (hy : g y = u),
      (f v).1 ⟨y, hy.trans h⟩ = (f u).1 ⟨y, hy⟩ := by
    intro f u v h y hy; subst h; rfl
  have hofT_g : ∀ (t : T) (x : α), g (ofT_fun t x) = (t.1 (g x)).1 ⟨x, rfl⟩ := by
    rintro ⟨f, φ⟩ x
    dsimp only [ofT_fun]
    split_ifs with h
    · exact (φ ⟨(g x, (f (g x)).1 ⟨x, rfl⟩), h⟩ ⟨⟨x, rfl⟩, rfl⟩).1.2
    · exact ((φ ⟨((f (g x)).1 ⟨x, rfl⟩, g x),
        lt_of_le_of_ne (le_of_not_gt h) (hFu_ne_self (g x) (f (g x)) ⟨x, rfl⟩)⟩).symm
        ⟨⟨x, rfl⟩, rfl⟩).1.2
  have hofT_f : ∀ (t : T) (x : α),
      (t.1 (g (ofT_fun t x))).1 ⟨ofT_fun t x, rfl⟩ = g x := by
    rintro ⟨f, φ⟩ x
    by_cases h : g x < (f (g x)).1 ⟨x, rfl⟩
    · set y := φ ⟨(g x, (f (g x)).1 ⟨x, rfl⟩), h⟩ ⟨⟨x, rfl⟩, rfl⟩
      have hof : ofT_fun ⟨f, φ⟩ x = y.1.1 := by simp only [ofT_fun, h, ↓reduceDIte, y]
      have hcast_y : ∀ (z : α) (hz : z = y.1.1),
          (f (g z)).1 ⟨z, rfl⟩ = (f (g y.1.1)).1 ⟨y.1.1, rfl⟩ := fun _ hz ↦ by subst hz; rfl
      exact (hcast_y _ hof).trans ((hcast_f f y.1.2 y.1.1 rfl).symm.trans y.2)
    · set hlt : (f (g x)).1 ⟨x, rfl⟩ < g x :=
        lt_of_le_of_ne (le_of_not_gt h) (hFu_ne_self (g x) (f (g x)) ⟨x, rfl⟩)
      set y := (φ ⟨((f (g x)).1 ⟨x, rfl⟩, g x), hlt⟩).symm ⟨⟨x, rfl⟩, rfl⟩
      have hof : ofT_fun ⟨f, φ⟩ x = y.1.1 := by simp only [ofT_fun, h, ↓reduceDIte, y]
      have hcast_y : ∀ (z : α) (hz : z = y.1.1),
          (f (g z)).1 ⟨z, rfl⟩ = (f (g y.1.1)).1 ⟨y.1.1, rfl⟩ := fun _ hz ↦ by subst hz; rfl
      exact (hcast_y _ hof).trans ((hcast_f f y.1.2 y.1.1 rfl).symm.trans y.2)
  have hofT_invol : ∀ (t : T), Function.Involutive (ofT_fun t) := by
    rintro ⟨f, φ⟩ x
    set y := ofT_fun ⟨f, φ⟩ x
    have hgy : g y = (f (g x)).1 ⟨x, rfl⟩ := hofT_g ⟨f, φ⟩ x
    have hfy : (f (g y)).1 ⟨y, rfl⟩ = g x := hofT_f ⟨f, φ⟩ x
    have hne : g x ≠ (f (g x)).1 ⟨x, rfl⟩ := (hFu_ne_self (g x) (f (g x)) ⟨x, rfl⟩).symm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hy_eq : y = (φ ⟨(g x, (f (g x)).1 ⟨x, rfl⟩), hlt⟩ ⟨⟨x, rfl⟩, rfl⟩).1.1 := by
        simp only [y, ofT_fun, hlt, ↓reduceDIte]
      have hnot : ¬ g y < (f (g y)).1 ⟨y, rfl⟩ := by
        intro hlt'
        rw [hfy, hgy] at hlt'
        exact not_lt_of_gt hlt hlt'
      have hstep : ofT_fun ⟨f, φ⟩ y =
          ((φ ⟨((f (g y)).1 ⟨y, rfl⟩, g y),
            lt_of_le_of_ne (le_of_not_gt hnot) (hFu_ne_self (g y) (f (g y)) ⟨y, rfl⟩)⟩).symm
            ⟨⟨y, rfl⟩, rfl⟩).1.1 := by
        simp only [ofT_fun, hnot, ↓reduceDIte]
      rw [hstep]
      have hcast : ∀ (u v : Fin K) (hu : g y = v) (hv : (f (g y)).1 ⟨y, rfl⟩ = u)
          (h1 : u < v) (h2 : (f (g y)).1 ⟨y, rfl⟩ < g y),
          ((φ ⟨((f (g y)).1 ⟨y, rfl⟩, g y), h2⟩).symm ⟨⟨y, rfl⟩, rfl⟩).1.1 =
          ((φ ⟨(u, v), h1⟩).symm ⟨⟨y, hu⟩, (hcast_f f hu y rfl).trans hv⟩).1.1 := by
        intro u v hu hv h1 h2; subst hu; subst hv; rfl
      rw [hcast (g x) ((f (g x)).1 ⟨x, rfl⟩) hgy hfy hlt]
      have harg : (⟨⟨y, hgy⟩, (hcast_f f hgy y rfl).trans hfy⟩ :
          {z : B ((f (g x)).1 ⟨x, rfl⟩) // (f ((f (g x)).1 ⟨x, rfl⟩)).1 z = g x}) =
          φ ⟨(g x, (f (g x)).1 ⟨x, rfl⟩), hlt⟩ ⟨⟨x, rfl⟩, rfl⟩ :=
        Subtype.ext (Subtype.ext hy_eq)
      rw [harg, Equiv.symm_apply_apply]
    · have hnot : ¬ g x < (f (g x)).1 ⟨x, rfl⟩ := not_lt_of_gt hgt
      have hy_eq : y = ((φ ⟨((f (g x)).1 ⟨x, rfl⟩, g x), hgt⟩).symm ⟨⟨x, rfl⟩, rfl⟩).1.1 := by
        simp only [y, ofT_fun, hnot, ↓reduceDIte]
      have hlt' : g y < (f (g y)).1 ⟨y, rfl⟩ := by
        rw [hfy]; exact hgy.symm ▸ hgt
      have hstep : ofT_fun ⟨f, φ⟩ y =
          (φ ⟨(g y, (f (g y)).1 ⟨y, rfl⟩), hlt'⟩ ⟨⟨y, rfl⟩, rfl⟩).1.1 := by
        simp only [ofT_fun, hlt', ↓reduceDIte]
      rw [hstep]
      have hcast : ∀ (u v : Fin K) (hu : g y = u) (hv : (f (g y)).1 ⟨y, rfl⟩ = v)
          (h1 : u < v) (h2 : g y < (f (g y)).1 ⟨y, rfl⟩),
          (φ ⟨(g y, (f (g y)).1 ⟨y, rfl⟩), h2⟩ ⟨⟨y, rfl⟩, rfl⟩).1.1 =
          (φ ⟨(u, v), h1⟩ ⟨⟨y, hu⟩, (hcast_f f hu y rfl).trans hv⟩).1.1 := by
        intro u v hu hv h1 h2; subst hu; subst hv; rfl
      rw [hcast ((f (g x)).1 ⟨x, rfl⟩) (g x) hgy hfy hgt]
      have harg : (⟨⟨y, hgy⟩, (hcast_f f hgy y rfl).trans hfy⟩ :
          {z : B ((f (g x)).1 ⟨x, rfl⟩) // (f ((f (g x)).1 ⟨x, rfl⟩)).1 z = g x}) =
          (φ ⟨((f (g x)).1 ⟨x, rfl⟩, g x), hgt⟩).symm ⟨⟨x, rfl⟩, rfl⟩ :=
        Subtype.ext (Subtype.ext hy_eq)
      rw [harg, Equiv.apply_symm_apply]
  let ofT : T → P := fun t ↦
    let σ : Equiv.Perm α := (hofT_invol t).toPerm
    have hσP : _root_.SimpleGraph.IsPairing σ :=
      ⟨hofT_invol t, fun x hEq ↦ hFu_ne_self (g x) (t.1 (g x)) ⟨x, rfl⟩
        ((hofT_g t x).symm.trans (congrArg g hEq))⟩
    have hσb : ∀ u v : Fin K,
        #(Finset.univ.filter fun x : α ↦ g x = u ∧ g (σ x) = v) = b u v := by
      intro u v
      rw [← (Finset.mem_filter.mp (t.1 u).2).2 v]
      refine Finset.card_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2.1⟩)
        (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hg := hofT_g t x
          have h1 : g x = u := (Finset.mem_filter.mp hx).2.1
          have h2 : g (ofT_fun t x) = v := (Finset.mem_filter.mp hx).2.2
          exact (hcast_f t.1 h1 x rfl).trans (hg.symm.trans h2)⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun y hy ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2, by
          have hg := hofT_g t y.1
          have h2 : (t.1 u).1 y = v := (Finset.mem_filter.mp hy).2
          change g (ofT_fun t y.1) = v
          exact hg.trans ((hcast_f t.1 y.2 y.1 rfl).symm.trans h2)⟩, rfl⟩)
    ⟨σ, Finset.mem_filter.mpr ⟨_root_.SimpleGraph.mem_pairingFinset.mpr hσP, hσb⟩⟩
  have hbij : P ≃ T :=
    { toFun := toT
      invFun := ofT
      left_inv := fun ⟨σ, hσ⟩ ↦ Subtype.ext (Equiv.ext fun x ↦ by
        change ofT_fun (toT ⟨σ, hσ⟩) x = σ x
        dsimp only [ofT_fun, toT]
        split_ifs <;> rfl)
      right_inv := fun ⟨f, φ⟩ ↦ by
        have hf_eq : (toT (ofT ⟨f, φ⟩)).1 = f := funext fun u ↦ Subtype.ext (funext fun ⟨x, hx⟩ ↦ by
          change g (ofT_fun ⟨f, φ⟩ x) = (f u).1 ⟨x, hx⟩
          exact (hofT_g ⟨f, φ⟩ x).trans (hcast_f f hx x rfl).symm)
        refine Sigma.ext hf_eq ?_
        have hgeneral : ∀ (f' : ∀ u : Fin K, F u) (hf' : f' = f)
            (φ' : ∀ p : Pairs,
              {x : B p.1.1 // (f' p.1.1).1 x = p.1.2} ≃ {y : B p.1.2 // (f' p.1.2).1 y = p.1.1}),
            (∀ (p : Pairs) (x : B p.1.1) (hx' : (f' p.1.1).1 x = p.1.2)
              (hx : (f p.1.1).1 x = p.1.2), (φ' p ⟨x, hx'⟩).1.1 = (φ p ⟨x, hx⟩).1.1) →
            HEq φ' φ := by
          intro f' hf' φ' hpt
          subst hf'
          refine heq_of_eq (funext fun p ↦ Equiv.ext fun ⟨x, hx⟩ ↦
            Subtype.ext (Subtype.ext (hpt p x hx hx)))
        refine hgeneral _ hf_eq _ fun p ⟨x, hxu⟩ hx' hx ↦ ?_
        change ofT_fun ⟨f, φ⟩ x = (φ p ⟨⟨x, hxu⟩, hx⟩).1.1
        dsimp only [ofT_fun]
        have hv : (f (g x)).1 ⟨x, rfl⟩ = p.1.2 := (hcast_f f hxu x rfl).symm.trans hx
        have hlt : g x < (f (g x)).1 ⟨x, rfl⟩ := by
          rw [hv]; exact hxu.symm ▸ p.2
        rw [dite_eq_left hlt]
        have hcast : ∀ (u v : Fin K) (hu : g x = u) (hv : (f (g x)).1 ⟨x, rfl⟩ = v)
            (h1 : u < v) (h2 : g x < (f (g x)).1 ⟨x, rfl⟩),
            (φ ⟨(g x, (f (g x)).1 ⟨x, rfl⟩), h2⟩ ⟨⟨x, rfl⟩, rfl⟩).1.1 =
            (φ ⟨(u, v), h1⟩ ⟨⟨x, hu⟩, (hcast_f f hu x rfl).trans hv⟩).1.1 := by
          intro u v hu hv h1 h2; subst hu; subst hv; rfl
        exact hcast p.1.1 p.1.2 hxu hv p.2 hlt }
  have hPcard : #P = (∏ u : Fin K, #(F u)) *
      ∏ p ∈ Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 < p.2), (b p.1 p.2).factorial := by
    rw [← Fintype.card_coe P, Fintype.card_congr hbij, Fintype.card_sigma]
    have hfiber : ∀ f : (∀ u : Fin K, F u),
        Fintype.card (∀ p : Pairs,
          {x : B p.1.1 // (f p.1.1).1 x = p.1.2} ≃ {y : B p.1.2 // (f p.1.2).1 y = p.1.1}) =
        ∏ p ∈ Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 < p.2), (b p.1 p.2).factorial := by
      intro f
      rw [Fintype.card_pi,
        ← Finset.prod_coe_sort (Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 < p.2)]
      refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun p ↦ by simp) _ _ fun p ↦ ?_
      have hc1 : Fintype.card {x : B p.1.1 // (f p.1.1).1 x = p.1.2} = b p.1.1 p.1.2 := by
        rw [Fintype.card_subtype]; exact (Finset.mem_filter.mp (f p.1.1).2).2 p.1.2
      have hc2 : Fintype.card {y : B p.1.2 // (f p.1.2).1 y = p.1.1} = b p.1.1 p.1.2 := by
        rw [Fintype.card_subtype, (Finset.mem_filter.mp (f p.1.2).2).2 p.1.1, hsym]
      rw [Fintype.card_congr (Equiv.equivCongr (Fintype.equivFinOfCardEq hc1)
        (Fintype.equivFinOfCardEq hc2)), Fintype.card_perm, Fintype.card_fin]
      rfl
    simp_rw [hfiber]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, smul_eq_mul]
    simp_rw [Fintype.card_coe]
  set Qfac : ℕ :=
    ∏ p ∈ Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 < p.2), (b p.1 p.2).factorial
  have hQfac_pos : 0 < Qfac := Finset.prod_pos fun p _ ↦ Nat.factorial_pos _
  have hprod_all : (∏ u : Fin K, ∏ v : Fin K, (b u v).factorial) = Qfac * Qfac := by
    rw [← Fintype.prod_prod_type']
    let Slt := Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 < p.2)
    let Sgt := Finset.univ.filter (fun p : Fin K × Fin K ↦ p.2 < p.1)
    let Seq := Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 = p.2)
    have hdisj1 : Disjoint Slt Sgt :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
    have hdisj2 : Disjoint (Slt ∪ Sgt) Seq :=
      Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
        have heq : p.1 = p.2 := (Finset.mem_filter.mp hp2).2
        rcases Finset.mem_union.mp hp1 with h1 | h2
        · exact (ne_of_lt (Finset.mem_filter.mp h1).2) heq
        · exact (ne_of_gt (Finset.mem_filter.mp h2).2) heq
    have hunion : (Finset.univ : Finset (Fin K × Fin K)) = (Slt ∪ Sgt) ∪ Seq := by
      ext ⟨u, v⟩
      simp only [Slt, Sgt, Seq, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
        true_iff]
      rcases lt_trichotomy u v with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    have hSeq_prod : ∏ p ∈ Seq, (b p.1 p.2).factorial = 1 :=
      Finset.prod_eq_one fun p hp ↦ by
        rw [(Finset.mem_filter.mp hp).2, hdiag, Nat.factorial_zero]
    have hSgt_prod : ∏ p ∈ Sgt, (b p.1 p.2).factorial = Qfac := by
      refine Finset.prod_bij (fun p _ ↦ (p.2, p.1))
        (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
        (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun q hq ↦ ⟨(q.2, q.1),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩,
          Prod.ext rfl rfl⟩)
        (fun p _ ↦ by rw [hsym])
    rw [hunion, Finset.prod_union hdisj2, Finset.prod_union hdisj1, hSeq_prod, mul_one, hSgt_prod]
  have hF_prod : (∏ u : Fin K, #(F u)) * (∏ u : Fin K, ∏ v : Fin K, (b u v).factorial) =
      ∏ u : Fin K, (#(Finset.univ.filter fun x : α ↦ g x = u)).factorial := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    have hcard_Bu : Fintype.card (B u) = #(Finset.univ.filter fun x : α ↦ g x = u) :=
      Fintype.card_subtype _
    have hsum_u : ∑ v : Fin K, b u v = Fintype.card (B u) := (hrow u).trans hcard_Bu.symm
    have hEq := card_fun_fiber_eq (α := B u) (b u) hsum_u
    rw [hcard_Bu] at hEq
    dsimp only [F]
    convert hEq
  have hmul : (#P * Qfac) * Qfac =
      (∏ u : Fin K, (#(Finset.univ.filter fun x : α ↦ g x = u)).factorial) * Qfac := by
    calc (#P * Qfac) * Qfac
        = ((∏ u : Fin K, #(F u)) * Qfac * Qfac) * Qfac := by rw [hPcard]
      _ = ((∏ u : Fin K, #(F u)) * (Qfac * Qfac)) * Qfac := by ring
      _ = ((∏ u : Fin K, #(F u)) * (∏ u : Fin K, ∏ v : Fin K, (b u v).factorial)) * Qfac := by
          rw [hprod_all]
      _ = (∏ u : Fin K, (#(Finset.univ.filter fun x : α ↦ g x = u)).factorial) * Qfac := by
          rw [hF_prod]
  exact Nat.eq_of_mul_eq_mul_right hQfac_pos hmul

end CombinatorialCounts

/-! ### 3. Paley--Zygmund Second-Moment Lower Bound in the Configuration Model -/

section BalancedSecondMoment

private lemma prod_Ico_two_mul_add_one_le {a b M : ℕ} (hb : 2 * b ≤ M) :
    ∏ j ∈ Finset.Ico a b, (2 * j + 1) ≤ M ^ (b - a) := by
  calc ∏ j ∈ Finset.Ico a b, (2 * j + 1)
      ≤ ∏ _j ∈ Finset.Ico a b, M :=
        Finset.prod_le_prod fun j hj ↦ by
          have hjb : j < b := (Finset.mem_Ico.mp hj).2
          omega
    _ = M ^ (b - a) := by rw [Finset.prod_const, Nat.card_Ico]

/-- Upper bound on the ratio of pairing counts for even cardinalities `2 * h' ≤ 2 * h`. -/
theorem card_pairingFinset_div_le_pow {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {h h' : ℕ}
    (hα : Fintype.card α = 2 * h) (hβ : Fintype.card β = 2 * h') (hle : h' ≤ h) :
    #(_root_.SimpleGraph.pairingFinset α) ≤
      #(_root_.SimpleGraph.pairingFinset β) * (2 * h) ^ (h - h') := by
  rw [_root_.SimpleGraph.card_pairingFinset_eq_prod hα,
    _root_.SimpleGraph.card_pairingFinset_eq_prod hβ]
  have hsplit : Finset.range h = Finset.range h' ∪ Finset.Ico h' h := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range h') (Finset.Ico h' h) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      have := Finset.mem_range.mp hj1; have := (Finset.mem_Ico.mp hj2).1; omega
  rw [hsplit, Finset.prod_union hdisj]
  exact Nat.mul_le_mul_left _ (prod_Ico_two_mul_add_one_le le_rfl)


end BalancedSecondMoment

end PaperLib.SimpleGraph
