module

public import PaperLib.NumberTheory.NumberField.SimplestCubic.Basic
public import PaperLib.NumberTheory.NumberField.SimplestCubic.Order

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Fundamental Units for Simplest Cubic Orders

This module proves **Thomas's Fundamental Unit Theorem (1979)** for Shanks's simplest cubic
order $\mathcal{O}_n = \mathbb{Z}[\lambda_0]$ ($n \ge 2$), showing that
$\mathcal{O}_n^\times = \{\pm \lambda_0^a \lambda_2^b : a, b \in \mathbb{Z}\}$ with unique
exponents $(a, b) \in \mathbb{Z}^2$, and deduces the $\mathbb{Q}$-linear independence of
$\log \lambda_0$ and $\log |\lambda_2|$.

## Main declarations

* `PaperLib.NumberField.exists_unique_simplestCubicOrder_unit_zpow`,
  `PaperLib.NumberField.exists_simplestCubicOrder_unit_zpow`,
  `PaperLib.NumberField.simplestCubicOrder_unit_zpow_inj`: Thomas's fundamental unit theorem for
  $\mathcal{O}_n^\times$ ($n \ge 2$).
* `PaperLib.NumberField.log_simplestCubicRoot_int_linearIndependent`,
  `PaperLib.NumberField.log_simplestCubicRoot_rat_linearIndependent`: $\mathbb{Z}$- and
  $\mathbb{Q}$-linear independence of $\log \lambda_0$ and $\log |\lambda_2|$ for $n \ge 2$.
-/

public section

open Polynomial

namespace PaperLib.NumberField

private lemma simplestCubicRoot₀_add_one_ne_zero {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicRoot₀ n + 1 ≠ 0 := by
  linarith [simplestCubicRoot₀_pos hn]

private lemma simplestCubicRoot₁_neg {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicRoot₁ n < 0 := by
  have hn0 : (0 : ℝ) < n := Int.cast_pos.mpr (by omega)
  have hid : -1 / ((n : ℝ) + 2) = -(1 / ((n : ℝ) + 2)) := neg_div _ _
  linarith [simplestCubicRoot₁_lt hn, one_div_pos.mpr (by linarith : (0 : ℝ) < (n : ℝ) + 2)]

private lemma simplestCubicRoot₂_lt_neg_one {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicRoot₂ n < -1 := by
  have hn0 : (0 : ℝ) < n := Int.cast_pos.mpr (by omega)
  linarith [simplestCubicRoot₂_lt hn, one_div_pos.mpr (by linarith : (0 : ℝ) < (n : ℝ) + 1)]

private lemma simplestCubicRoot₀_inv_eq {n : ℤ} (hn : 2 ≤ n) :
    (simplestCubicRoot₀ n)⁻¹ = -1 - simplestCubicRoot₂ n := by
  have hr0 : simplestCubicRoot₀ n ≠ 0 := (simplestCubicRoot₀_pos hn).ne'
  rw [simplestCubicRoot₂_def]
  field_simp
  ring

private lemma coe_units_inv {n : ℤ} (u : (simplestCubicOrder n)ˣ) :
    (((u⁻¹ : (simplestCubicOrder n)ˣ) : simplestCubicOrder n) : ℝ) = (u : ℝ)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, OneMemClass.coe_one]

@[simp]
private lemma coe_units_zpow {n : ℤ} (u : (simplestCubicOrder n)ˣ) (k : ℤ) :
    (((u ^ k : (simplestCubicOrder n)ˣ) : simplestCubicOrder n) : ℝ) = (u : ℝ) ^ k := by
  rcases k with k | k
  · rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val,
      Subring.coe_pow]
  · rw [zpow_negSucc, zpow_negSucc, coe_units_inv, Units.val_pow_eq_pow_val, Subring.coe_pow]

private lemma simplestCubicConj₁_units_inv {n : ℤ} (hn : 2 ≤ n)
    (u : (simplestCubicOrder n)ˣ) :
    simplestCubicConj₁ hn (u⁻¹ : (simplestCubicOrder n)ˣ) = (simplestCubicConj₁ hn u)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]

@[simp]
private lemma simplestCubicConj₁_units_zpow {n : ℤ} (hn : 2 ≤ n)
    (u : (simplestCubicOrder n)ˣ) (k : ℤ) :
    simplestCubicConj₁ hn (u ^ k : (simplestCubicOrder n)ˣ) = (simplestCubicConj₁ hn u) ^ k := by
  rcases k with k | k
  · rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, map_pow]
  · rw [zpow_negSucc, zpow_negSucc, simplestCubicConj₁_units_inv, Units.val_pow_eq_pow_val,
      map_pow]

private lemma aeval_simplestCubic_rat (n : ℤ) (x : ℝ) :
    Polynomial.aeval x ((Polynomial.simplestCubic n).map (Int.castRingHom ℚ)) =
      ((Polynomial.simplestCubic n).map (Int.castRingHom ℝ)).eval x := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval_map]
  exact congrArg (fun f : ℤ →+* ℝ ↦ Polynomial.eval₂ f x (Polynomial.simplestCubic n))
    (Subsingleton.elim _ _)

/-! ### 1. Thomas's fundamental unit theorem and logarithmic independence -/

private lemma regulator_det_pos {n : ℤ} (hn : 2 ≤ n) :
    0 < Real.log (simplestCubicRoot₀ n) ^ 2 -
      Real.log |simplestCubicRoot₁ n| * Real.log |simplestCubicRoot₂ n| := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0_gt : (1 : ℝ) < simplestCubicRoot₀ n := by
    have h1 : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    linarith [simplestCubicRoot₀_gt hn]
  have hlog0 : 0 < Real.log (simplestCubicRoot₀ n) := Real.log_pos h0_gt
  have h1_neg : simplestCubicRoot₁ n < 0 := simplestCubicRoot₁_neg hn
  have h1_abs_lt : |simplestCubicRoot₁ n| < 1 := by
    rw [abs_of_neg h1_neg]
    have hid : -1 / ((n : ℝ) + 1) = -(1 / ((n : ℝ) + 1)) := neg_div _ _
    have hlt1 : 1 / ((n : ℝ) + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith [simplestCubicRoot₁_gt hn]
  have hlog1 : Real.log |simplestCubicRoot₁ n| < 0 :=
    Real.log_neg (abs_pos.mpr h1_neg.ne) h1_abs_lt
  have h2_abs_gt : (1 : ℝ) < |simplestCubicRoot₂ n| := by
    have h2 : simplestCubicRoot₂ n < -1 := simplestCubicRoot₂_lt_neg_one hn
    rw [abs_of_neg (by linarith)]
    linarith
  have hlog2 : 0 < Real.log |simplestCubicRoot₂ n| := Real.log_pos h2_abs_gt
  have hmul_nonpos : Real.log |simplestCubicRoot₁ n| * Real.log |simplestCubicRoot₂ n| ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hlog1.le hlog2.le
  nlinarith

/-- Uniqueness of signed power representations `ε * λ₀ ^ a * λ₂ ^ b` (`ε ∈ {1, -1}`) in
`simplestCubicOrder n` for `n ≥ 2`. -/
theorem simplestCubicOrder_unit_zpow_inj {n : ℤ} (hn : 2 ≤ n)
    {ε₁ ε₂ : ℤ} (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    {a₁ b₁ a₂ b₂ : ℤ}
    (h : (ε₁ : ℝ) * simplestCubicRoot₀ n ^ a₁ * simplestCubicRoot₂ n ^ b₁ =
      (ε₂ : ℝ) * simplestCubicRoot₀ n ^ a₂ * simplestCubicRoot₂ n ^ b₂) :
    ε₁ = ε₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  have hr0 : simplestCubicRoot₀ n ≠ 0 := (simplestCubicRoot₀_pos hn).ne'
  have hr1 : simplestCubicRoot₁ n ≠ 0 := (simplestCubicRoot₁_neg hn).ne
  have hr2 : simplestCubicRoot₂ n ≠ 0 := by linarith [simplestCubicRoot₂_lt_neg_one hn]
  let a : ℤ := a₁ - a₂
  let b : ℤ := b₁ - b₂
  let w : simplestCubicOrder n :=
    ((simplestCubicUnit₀ n hn ^ a * simplestCubicUnit₂ n hn ^ b :
      (simplestCubicOrder n)ˣ) : simplestCubicOrder n)
  have hw_real : (w : ℝ) = simplestCubicRoot₀ n ^ a * simplestCubicRoot₂ n ^ b := by
    simp only [w, Units.val_mul, Subring.coe_mul, coe_units_zpow, coe_simplestCubicUnit₀,
      coe_simplestCubicUnit₂]
  have hw_eq : (w : ℝ) = ((ε₁ * ε₂ : ℤ) : ℝ) := by
    rw [hw_real, zpow_sub₀ hr0, zpow_sub₀ hr2]
    have h1 : simplestCubicRoot₀ n ^ a₁ * simplestCubicRoot₂ n ^ b₁ =
        (ε₁ : ℝ) * (ε₂ : ℝ) * (simplestCubicRoot₀ n ^ a₂ * simplestCubicRoot₂ n ^ b₂) := by
      rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> push_cast
      · linear_combination h
      · linear_combination h
      · linear_combination -h
      · linear_combination -h
    push_cast
    rw [div_mul_div_comm, h1]
    field_simp [zpow_ne_zero a₂ hr0, zpow_ne_zero b₂ hr2]
  have hw_sub : w = ((ε₁ * ε₂ : ℤ) : simplestCubicOrder n) := Subtype.ext hw_eq
  have habs_eps : |((ε₁ * ε₂ : ℤ) : ℝ)| = 1 := by
    rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> norm_num
  have hconj0 : simplestCubicConj₀ hn w = simplestCubicRoot₀ n ^ a * simplestCubicRoot₂ n ^ b := by
    rw [simplestCubicConj₀_apply, hw_real]
  have hconj1 : simplestCubicConj₁ hn w = simplestCubicRoot₁ n ^ a * simplestCubicRoot₀ n ^ b := by
    have h0' : (simplestCubicUnit₀ n hn : simplestCubicOrder n) =
        ⟨simplestCubicRoot₀ n, simplestCubicRoot₀_mem_order hn⟩ :=
      Subtype.ext (coe_simplestCubicUnit₀ n hn)
    have h2' : (simplestCubicUnit₂ n hn : simplestCubicOrder n) =
        ⟨simplestCubicRoot₂ n, simplestCubicRoot₂_mem_order hn⟩ :=
      Subtype.ext (coe_simplestCubicUnit₂ n hn)
    simp only [w, Units.val_mul, map_mul, simplestCubicConj₁_units_zpow, h0', h2',
      simplestCubicConj₁_root₀ hn, simplestCubicConj₁_root₂ hn]
  have heq0 : (a : ℝ) * Real.log (simplestCubicRoot₀ n) +
      (b : ℝ) * Real.log |simplestCubicRoot₂ n| = 0 := by
    have h1 : |simplestCubicRoot₀ n ^ a * simplestCubicRoot₂ n ^ b| = 1 := by
      rw [← hconj0, hw_sub, map_intCast, habs_eps]
    rw [abs_mul, abs_zpow, abs_zpow, abs_of_pos (simplestCubicRoot₀_pos hn)] at h1
    have hlog := congrArg Real.log h1
    rw [Real.log_mul (zpow_ne_zero a (simplestCubicRoot₀_pos hn).ne')
      (zpow_ne_zero b (abs_pos.mpr hr2).ne'), Real.log_zpow, Real.log_zpow, Real.log_one] at hlog
    exact hlog
  have heq1 : (a : ℝ) * Real.log |simplestCubicRoot₁ n| +
      (b : ℝ) * Real.log (simplestCubicRoot₀ n) = 0 := by
    have h1 : |simplestCubicRoot₁ n ^ a * simplestCubicRoot₀ n ^ b| = 1 := by
      rw [← hconj1, hw_sub, map_intCast, habs_eps]
    rw [abs_mul, abs_zpow, abs_zpow, abs_of_pos (simplestCubicRoot₀_pos hn)] at h1
    have hlog := congrArg Real.log h1
    rw [Real.log_mul (zpow_ne_zero a (abs_pos.mpr hr1).ne')
      (zpow_ne_zero b (simplestCubicRoot₀_pos hn).ne'), Real.log_zpow, Real.log_zpow,
      Real.log_one] at hlog
    exact hlog
  have hdet := regulator_det_pos hn
  have ha0 : (a : ℝ) = 0 := by
    have hmul : (a : ℝ) * (Real.log (simplestCubicRoot₀ n) ^ 2 -
        Real.log |simplestCubicRoot₁ n| * Real.log |simplestCubicRoot₂ n|) = 0 := by
      linear_combination Real.log (simplestCubicRoot₀ n) * heq0 -
        Real.log |simplestCubicRoot₂ n| * heq1
    exact (mul_eq_zero.mp hmul).resolve_right hdet.ne'
  have ha_eq : a₁ = a₂ := sub_eq_zero.mp (Int.cast_eq_zero.mp ha0)
  have hlog0_ne : Real.log (simplestCubicRoot₀ n) ≠ 0 := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h0_gt : (1 : ℝ) < simplestCubicRoot₀ n := by
      have h1 : (0 : ℝ) < 1 / (n : ℝ) := by positivity
      linarith [simplestCubicRoot₀_gt hn]
    exact (Real.log_pos h0_gt).ne'
  have hb0 : (b : ℝ) = 0 := by
    rw [ha0, zero_mul, zero_add] at heq1
    exact (mul_eq_zero.mp heq1).resolve_right hlog0_ne
  have hb_eq : b₁ = b₂ := sub_eq_zero.mp (Int.cast_eq_zero.mp hb0)
  subst ha_eq hb_eq
  have hne : simplestCubicRoot₀ n ^ a₁ * simplestCubicRoot₂ n ^ b₁ ≠ 0 :=
    mul_ne_zero (zpow_ne_zero a₁ hr0) (zpow_ne_zero b₁ hr2)
  have hε_real : (ε₁ : ℝ) = (ε₂ : ℝ) := by
    have h' : (ε₁ : ℝ) * (simplestCubicRoot₀ n ^ a₁ * simplestCubicRoot₂ n ^ b₁) =
        (ε₂ : ℝ) * (simplestCubicRoot₀ n ^ a₁ * simplestCubicRoot₂ n ^ b₁) := by linarith [h]
    exact mul_right_cancel₀ hne h'
  exact ⟨Int.cast_injective hε_real, rfl, rfl⟩

private lemma rpow_le_max_sqrt {x t : ℝ} (hx : 0 < x) (ht1 : -1 / 2 ≤ t) (ht2 : t ≤ 1 / 2) :
    x ^ t ≤ max (Real.sqrt x) (1 / Real.sqrt x) := by
  rcases le_total 1 x with hx1 | hx1
  · rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hx1 ht2).trans (le_max_left _ _)
  · refine (Real.rpow_le_rpow_of_exponent_ge hx hx1 ht1).trans ?_
    have hneg : (-1 / 2 : ℝ) = -(1 / 2) := by ring
    rw [hneg, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, ← one_div]
    exact le_max_right _ _

private lemma rpow_ge_inv_sqrt_of_one_lt {x t : ℝ} (hx : 1 < x) (ht1 : -1 / 2 ≤ t) :
    1 / Real.sqrt x ≤ x ^ t := by
  have hle : (-(1 / 2 : ℝ)) ≤ t := by linarith
  rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg (zero_lt_one.trans hx).le]
  exact Real.rpow_le_rpow_of_exponent_le hx.le hle

private lemma div_sq_le_of_le {L r₀ A : ℝ} (hL2 : 2 ≤ L) (hLr : L ≤ r₀) (hA : 0 < A)
    (hle : L / (L + 1) ^ 2 ≤ A ^ 2) :
    Real.sqrt r₀ / (r₀ + 1) ≤ A := by
  have hr₀_pos : 0 < r₀ := by linarith
  rw [div_le_iff₀ (by positivity)]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt hr₀_pos.le, ← div_le_iff₀ (by positivity)]
  have hmono : r₀ / (r₀ + 1) ^ 2 ≤ L / (L + 1) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h : 0 ≤ (r₀ - L) * (L * r₀ - 1) := mul_nonneg (by linarith) (by nlinarith)
    linarith
  exact hmono.trans hle

private lemma prod_sqrt_div_le_of_le {L r₀ A : ℝ} (_hL2 : 2 ≤ L) (hLr : L ≤ r₀) (hA : 0 < A)
    (hle : (L + 2) / (L * (L + 1) ^ 2) ≤ A ^ 2) :
    Real.sqrt (r₀ + 2) * Real.sqrt r₀ / (r₀ * (r₀ + 1)) ≤ A := by
  have hr₀_pos : 0 < r₀ := by linarith
  rw [div_le_iff₀ (by positivity)]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hr₀_pos.le,
    ← div_le_iff₀ (by positivity)]
  have hmono : (r₀ + 2) * r₀ / (r₀ * (r₀ + 1)) ^ 2 ≤ (L + 2) / (L * (L + 1) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (r₀ + 2) * L ≤ (L + 2) * r₀ := by linarith
    have h2 : (L + 1) ^ 2 ≤ (r₀ + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h12 : (r₀ + 2) * L * (L + 1) ^ 2 ≤ (L + 2) * r₀ * (r₀ + 1) ^ 2 :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left h12 hr₀_pos.le
    linarith [hmul]
  exact hmono.trans hle

private lemma sqrt_add_two_div_le_of_le {L r₀ A : ℝ} (hL2 : 2 ≤ L) (hLr : L ≤ r₀) (hA : 0 < A)
    (hle : (L + 2) / L ^ 2 ≤ A ^ 2) :
    Real.sqrt (r₀ + 2) / r₀ ≤ A := by
  have hr₀_pos : 0 < r₀ := by linarith
  rw [div_le_iff₀ hr₀_pos]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), ← div_le_iff₀ (by positivity)]
  have hmono : (r₀ + 2) / r₀ ^ 2 ≤ (L + 2) / L ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h : 0 ≤ (r₀ - L) * (L * r₀ + 2 * r₀ + 2 * L) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  exact hmono.trans hle

private lemma sqrt_div_mul_le_of_le {L r₀ B : ℝ} (hL2 : 2 ≤ L) (hLr : L ≤ r₀) (hB : 0 < B)
    (hle : 1 / (L * (L + 1) ^ 2) ≤ B ^ 2) :
    Real.sqrt r₀ / (r₀ * (r₀ + 1)) ≤ B := by
  have hr₀_pos : 0 < r₀ := by linarith
  rw [div_le_iff₀ (by positivity)]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt hr₀_pos.le, ← div_le_iff₀ (by positivity)]
  have hmono : r₀ / (r₀ * (r₀ + 1)) ^ 2 ≤ 1 / (L * (L + 1) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : (L + 1) ^ 2 ≤ (r₀ + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h12 : L * (L + 1) ^ 2 ≤ r₀ * (r₀ + 1) ^ 2 :=
      mul_le_mul hLr h2 (by positivity) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left h12 hr₀_pos.le
    linarith [hmul]
  exact hmono.trans hle

private lemma prod_sqrt_div_self_le_of_le {L r₀ B : ℝ} (hL2 : 2 ≤ L) (hLr : L ≤ r₀) (hB : 0 < B)
    (hle : (L + 2) / L ≤ B ^ 2) :
    Real.sqrt (r₀ + 2) * Real.sqrt r₀ / r₀ ≤ B := by
  have hr₀_pos : 0 < r₀ := by linarith
  rw [div_le_iff₀ hr₀_pos]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hr₀_pos.le,
    ← div_le_iff₀ (by positivity)]
  have hmono : (r₀ + 2) * r₀ / r₀ ^ 2 ≤ (L + 2) / L := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hL2, hLr]
  exact hmono.trans hle

private lemma sqrt_add_two_div_succ_le_of_le {L r₀ B : ℝ} (hL2 : 2 ≤ L) (hLr : L ≤ r₀) (hB : 0 < B)
    (hle : (L + 2) / (L + 1) ^ 2 ≤ B ^ 2) :
    Real.sqrt (r₀ + 2) / (r₀ + 1) ≤ B := by
  have hr₀_pos : 0 < r₀ := by linarith
  rw [div_le_iff₀ (by positivity)]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), ← div_le_iff₀ (by positivity)]
  have hmono : (r₀ + 2) / (r₀ + 1) ^ 2 ≤ (L + 2) / (L + 1) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h : 0 ≤ (r₀ - L) * (L * r₀ + 2 * L + 2 * r₀ + 3) :=
      mul_nonneg (by linarith) (by nlinarith)
    have _hid : (L + 2) * (r₀ + 1) ^ 2 - (r₀ + 2) * (L + 1) ^ 2 =
        (r₀ - L) * (L * r₀ + 2 * L + 2 * r₀ + 3) := by ring
    linarith
  exact hmono.trans hle

private lemma box_term_lt {c q d w u v k X : ℝ}
    (hc_pos : 0 < c) (_hq_pos : 0 < q) (_hd_pos : 0 < d) (hu_pos : 0 < u) (hk_pos : 0 < k)
    (hc_lt : c < q ^ 2 / d) (hw_le : |w| ≤ u * v) (hu_le : u / d ≤ X) (hv_le : v ≤ k) :
    c * |w| < q ^ 2 * (k * X) := by
  have h1 : c * |w| ≤ c * (u * k) :=
    mul_le_mul_of_nonneg_left (hw_le.trans (mul_le_mul_of_nonneg_left hv_le hu_pos.le)) hc_pos.le
  have h2 : c * (u * k) < (q ^ 2 / d) * (u * k) :=
    mul_lt_mul_of_pos_right hc_lt (mul_pos hu_pos hk_pos)
  have h3 : (q ^ 2 / d) * (u * k) = q ^ 2 * (k * (u / d)) := by ring
  have h4 : q ^ 2 * (k * (u / d)) ≤ q ^ 2 * (k * X) := by gcongr
  linarith

private lemma fundamental_domain_box_bound
    {r₀ a₂ y z w₀ w₁ w₂ : ℝ} (L R q A₁ A₂ A₃ B₁ B₂ B₃ : ℝ)
    (hLr : L ≤ r₀) (hrR : r₀ ≤ R)
    (hQ : (R * (R + 1)) / (R * (R + 1) + 1) < q)
    (ha₂ : Real.sqrt a₂ < 31 / 25)
    (hw₀ : |w₀| ≤ Real.sqrt r₀ * Real.sqrt a₂)
    (hw₁ : |w₁| ≤ Real.sqrt (r₀ + 2) * Real.sqrt r₀)
    (hw₂ : |w₂| ≤ Real.sqrt (r₀ + 2) * Real.sqrt a₂)
    (hy_eq : y = (r₀ ^ 2 * (r₀ + 1) / (r₀ ^ 2 + r₀ + 1) ^ 2) * w₀ +
      (r₀ * (r₀ + 1) / (r₀ ^ 2 + r₀ + 1) ^ 2) * w₁ -
      (r₀ * (r₀ + 1) ^ 2 / (r₀ ^ 2 + r₀ + 1) ^ 2) * w₂)
    (hz_eq : z = -(r₀ * (r₀ + 1) / (r₀ ^ 2 + r₀ + 1) ^ 2) * w₀ +
      (r₀ * (r₀ + 1) ^ 2 / (r₀ ^ 2 + r₀ + 1) ^ 2) * w₁ -
      (r₀ ^ 2 * (r₀ + 1) / (r₀ ^ 2 + r₀ + 1) ^ 2) * w₂)
    (hL2 : 2 ≤ L := by norm_num) (hq : 0 < q := by norm_num)
    (hA₁_pos : 0 < A₁ := by norm_num) (hA₂_pos : 0 < A₂ := by norm_num)
    (hA₃_pos : 0 < A₃ := by norm_num) (hB₁_pos : 0 < B₁ := by norm_num)
    (hB₂_pos : 0 < B₂ := by norm_num) (hB₃_pos : 0 < B₃ := by norm_num)
    (hA₁ : L / (L + 1) ^ 2 ≤ A₁ ^ 2 := by norm_num)
    (hA₂ : (L + 2) / (L * (L + 1) ^ 2) ≤ A₂ ^ 2 := by norm_num)
    (hA₃ : (L + 2) / L ^ 2 ≤ A₃ ^ 2 := by norm_num)
    (hB₁ : 1 / (L * (L + 1) ^ 2) ≤ B₁ ^ 2 := by norm_num)
    (hB₂ : (L + 2) / L ≤ B₂ ^ 2 := by norm_num)
    (hB₃ : (L + 2) / (L + 1) ^ 2 ≤ B₃ ^ 2 := by norm_num)
    (hy_sum : q ^ 2 * ((31 / 25) * A₁ + 1 * A₂ + (31 / 25) * A₃) ≤ 2 := by norm_num)
    (hz_sum : q ^ 2 * ((31 / 25) * B₁ + 1 * B₂ + (31 / 25) * B₃) ≤ 2 := by norm_num) :
    |y| < 2 ∧ |z| < 2 := by
  have hr₀_pos : 0 < r₀ := by linarith
  have hR_pos : 0 < R := by linarith
  set Q : ℝ := r₀ ^ 2 + r₀ + 1
  have hQ_pos : 0 < Q := by positivity
  have hden : 0 < R * (R + 1) + 1 := by positivity
  have hprod_le : r₀ * (r₀ + 1) ≤ R * (R + 1) := by nlinarith
  have hq_gt : r₀ * (r₀ + 1) < q * Q := by
    have h1 : (R * (R + 1)) / (R * (R + 1) + 1) * Q < q * Q :=
      mul_lt_mul_of_pos_right hQ hQ_pos
    have h2 : r₀ * (r₀ + 1) ≤ (R * (R + 1)) / (R * (R + 1) + 1) * Q := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hden]
      have _hid : (R * (R + 1)) * Q - r₀ * (r₀ + 1) * (R * (R + 1) + 1) =
          R * (R + 1) - r₀ * (r₀ + 1) := by dsimp only [Q]; ring
      linarith
    linarith
  have hQ2 : r₀ ^ 2 * (r₀ + 1) ^ 2 < q ^ 2 * Q ^ 2 := by
    have hsq := pow_lt_pow_left₀ hq_gt (by positivity) two_ne_zero
    have _hid : (r₀ * (r₀ + 1)) ^ 2 = r₀ ^ 2 * (r₀ + 1) ^ 2 := by ring
    linarith [show (q * Q) ^ 2 = q ^ 2 * Q ^ 2 by ring]
  set c₀ : ℝ := r₀ ^ 2 * (r₀ + 1) / Q ^ 2
  set c₁ : ℝ := r₀ * (r₀ + 1) / Q ^ 2
  set c₂ : ℝ := r₀ * (r₀ + 1) ^ 2 / Q ^ 2
  have hc₀_pos : 0 < c₀ := by positivity
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₂_pos : 0 < c₂ := by positivity
  have hc₀_lt : c₀ < q ^ 2 / (r₀ + 1) := by
    rw [div_lt_div_iff₀ (pow_pos hQ_pos 2) (by positivity)]
    calc r₀ ^ 2 * (r₀ + 1) * (r₀ + 1) = r₀ ^ 2 * (r₀ + 1) ^ 2 := by ring
      _ < q ^ 2 * Q ^ 2 := hQ2
  have hc₁_lt : c₁ < q ^ 2 / (r₀ * (r₀ + 1)) := by
    rw [div_lt_div_iff₀ (pow_pos hQ_pos 2) (by positivity)]
    calc r₀ * (r₀ + 1) * (r₀ * (r₀ + 1)) = r₀ ^ 2 * (r₀ + 1) ^ 2 := by ring
      _ < q ^ 2 * Q ^ 2 := hQ2
  have hc₂_lt : c₂ < q ^ 2 / r₀ := by
    rw [div_lt_div_iff₀ (pow_pos hQ_pos 2) hr₀_pos]
    calc r₀ * (r₀ + 1) ^ 2 * r₀ = r₀ ^ 2 * (r₀ + 1) ^ 2 := by ring
      _ < q ^ 2 * Q ^ 2 := hQ2
  have hf₁ := div_sq_le_of_le hL2 hLr hA₁_pos hA₁
  have hf₂ := prod_sqrt_div_le_of_le hL2 hLr hA₂_pos hA₂
  have hf₃ := sqrt_add_two_div_le_of_le hL2 hLr hA₃_pos hA₃
  have hg₁ := sqrt_div_mul_le_of_le hL2 hLr hB₁_pos hB₁
  have hg₂ := prod_sqrt_div_self_le_of_le hL2 hLr hB₂_pos hB₂
  have hg₃ := sqrt_add_two_div_succ_le_of_le hL2 hLr hB₃_pos hB₃
  have hs0 : 0 < Real.sqrt r₀ := Real.sqrt_pos.mpr hr₀_pos
  have hs2 : 0 < Real.sqrt (r₀ + 2) := Real.sqrt_pos.mpr (by positivity)
  have hs02 : 0 < Real.sqrt (r₀ + 2) * Real.sqrt r₀ := mul_pos hs2 hs0
  have hw₁_le : |w₁| ≤ (Real.sqrt (r₀ + 2) * Real.sqrt r₀) * 1 := by simpa using hw₁
  have ht_y1 := box_term_lt hc₀_pos hq (by positivity) hs0 (by norm_num) hc₀_lt hw₀ hf₁ ha₂.le
  have ht_y2 :=
    box_term_lt hc₁_pos hq (by positivity) hs02 (by norm_num) hc₁_lt hw₁_le hf₂ le_rfl
  have ht_y3 := box_term_lt hc₂_pos hq hr₀_pos hs2 (by norm_num) hc₂_lt hw₂ hf₃ ha₂.le
  have ht_z1 := box_term_lt hc₁_pos hq (by positivity) hs0 (by norm_num) hc₁_lt hw₀ hg₁ ha₂.le
  have ht_z2 :=
    box_term_lt hc₂_pos hq hr₀_pos hs02 (by norm_num) hc₂_lt hw₁_le hg₂ le_rfl
  have ht_z3 := box_term_lt hc₀_pos hq (by positivity) hs2 (by norm_num) hc₀_lt hw₂ hg₃ ha₂.le
  have hy_tri : |y| ≤ c₀ * |w₀| + c₁ * |w₁| + c₂ * |w₂| := by
    rw [hy_eq]
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
    · rw [abs_mul, abs_mul, abs_of_pos hc₀_pos, abs_of_pos hc₁_pos]
    · rw [abs_mul, abs_of_pos hc₂_pos]
  have hz_tri : |z| ≤ c₁ * |w₀| + c₂ * |w₁| + c₀ * |w₂| := by
    rw [hz_eq]
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
    · rw [abs_mul, abs_neg, abs_mul, abs_of_pos hc₁_pos, abs_of_pos hc₂_pos]
    · rw [abs_mul, abs_of_pos hc₀_pos]
  exact ⟨by linarith, by linarith⟩

private lemma fundamental_domain_abs_bound
    {N r₀ a₁ a₂ y z w₀ w₁ w₂ : ℝ}
    (hN2 : 2 ≤ N) (hr₀_gtN : N < r₀)
    (ha₁_pos : 0 < a₁) (_ha₁_lt : a₁ < 1) (ha₁_inv : 1 / (N + 2) < a₁)
    (_ha₂_gt : 1 < a₂) (ha₂_lt : a₂ < 1 + 1 / N)
    (hw₀ : |w₀| ≤ Real.sqrt r₀ * Real.sqrt a₂)
    (hw₁ : |w₁| ≤ (1 / Real.sqrt a₁) * Real.sqrt r₀)
    (hw₂ : |w₂| ≤ Real.sqrt a₂ * (1 / Real.sqrt a₁))
    (hy_eq : y = (r₀ ^ 2 * (r₀ + 1) / (r₀ ^ 2 + r₀ + 1) ^ 2) * w₀ +
      (r₀ * (r₀ + 1) / (r₀ ^ 2 + r₀ + 1) ^ 2) * w₁ -
      (r₀ * (r₀ + 1) ^ 2 / (r₀ ^ 2 + r₀ + 1) ^ 2) * w₂)
    (hz_eq : z = -(r₀ * (r₀ + 1) / (r₀ ^ 2 + r₀ + 1) ^ 2) * w₀ +
      (r₀ * (r₀ + 1) ^ 2 / (r₀ ^ 2 + r₀ + 1) ^ 2) * w₁ -
      (r₀ ^ 2 * (r₀ + 1) / (r₀ ^ 2 + r₀ + 1) ^ 2) * w₂) :
    |y| < 2 ∧ |z| < 2 := by
  have hr₀_pos : 0 < r₀ := by linarith
  have hr₀_gt2 : 2 < r₀ := by linarith
  have ha₂_lt31 : Real.sqrt a₂ < 31 / 25 := by
    rw [Real.sqrt_lt' (by norm_num)]
    have hle : 1 / N ≤ 1 / 2 := one_div_le_one_div_of_le (by positivity) hN2
    linarith only [ha₂_lt, hle]
  have hinv_sqrt1_lt0 : 1 / Real.sqrt a₁ < Real.sqrt (r₀ + 2) := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr ha₁_pos), ← Real.sqrt_mul (by positivity)]
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [one_pow]
    have hmul : 1 < (N + 2) * a₁ := by
      calc (1 : ℝ) = (N + 2) * (1 / (N + 2)) := by field_simp
        _ < (N + 2) * a₁ := mul_lt_mul_of_pos_left ha₁_inv (by positivity)
    have hlt : (N + 2) * a₁ < (r₀ + 2) * a₁ := mul_lt_mul_of_pos_right (by linarith) ha₁_pos
    linarith
  have hw₁' : |w₁| ≤ Real.sqrt (r₀ + 2) * Real.sqrt r₀ :=
    hw₁.trans (mul_le_mul_of_nonneg_right hinv_sqrt1_lt0.le (Real.sqrt_nonneg r₀))
  have hw₂' : |w₂| ≤ Real.sqrt (r₀ + 2) * Real.sqrt a₂ := by
    rw [mul_comm (Real.sqrt (r₀ + 2))]
    exact hw₂.trans (mul_le_mul_of_nonneg_left hinv_sqrt1_lt0.le (Real.sqrt_nonneg a₂))
  rcases le_or_gt r₀ (9 / 4) with hr1 | hr1
  · exact fundamental_domain_box_bound 2 (9 / 4) (59 / 67) (1 / 2) (1 / 2) 1 (1 / 4) (17 / 12)
      (2 / 3) hr₀_gt2.le hr1 (by norm_num) ha₂_lt31 hw₀ hw₁' hw₂' hy_eq hz_eq
  · rcases le_or_gt r₀ (5 / 2) with hr2 | hr2
    · exact fundamental_domain_box_bound (9 / 4) (5 / 2) (9 / 10)
        (1 / 2) (1 / 2) 1 (9 / 40) (11 / 8) (7 / 11)
        hr1.le hr2 (by norm_num) ha₂_lt31 hw₀ hw₁' hw₂' hy_eq hz_eq
    · rcases le_or_gt r₀ (11 / 4) with hr3 | hr3
      · exact fundamental_domain_box_bound (5 / 2) (11 / 4) (83 / 91)
          (1 / 2) (1 / 2) 1 (1 / 5) (27 / 20) (5 / 8)
          hr2.le hr3 (by norm_num) ha₂_lt31 hw₀ hw₁' hw₂' hy_eq hz_eq
      · rcases le_or_gt r₀ 3 with hr4 | hr4
        · exact fundamental_domain_box_bound (11 / 4) 3 (25 / 27)
            (1 / 2) (1 / 2) (4 / 5) (1 / 5) (4 / 3) (3 / 5)
            hr3.le hr4 (by norm_num) ha₂_lt31 hw₀ hw₁' hw₂' hy_eq hz_eq
        · rcases le_or_gt r₀ 4 with hr5 | hr5
          · exact fundamental_domain_box_bound 3 4 (41 / 43)
              (1 / 2) (1 / 2) (4 / 5) (1 / 6) (22 / 17) (9 / 16)
              hr4.le hr5 (by norm_num) ha₂_lt31 hw₀ hw₁' hw₂' hy_eq hz_eq
          · have hQr₀ : (r₀ * (r₀ + 1)) / (r₀ * (r₀ + 1) + 1) < 1 :=
              (div_lt_one (by positivity)).mpr (lt_add_one _)
            exact fundamental_domain_box_bound 4 r₀ 1
              (1 / 2) (1 / 4) (4 / 5) (1 / 10) (5 / 4) (1 / 2)
              hr5.le le_rfl hQr₀ ha₂_lt31 hw₀ hw₁' hw₂' hy_eq hz_eq

private lemma fundamental_domain_coords_small {n : ℤ} (hn : 2 ≤ n)
    (w : (simplestCubicOrder n)ˣ) {r s : ℝ}
    (hr1 : -1 / 2 ≤ r) (hr2 : r ≤ 1 / 2) (hs1 : -1 / 2 ≤ s) (hs2 : s ≤ 1 / 2)
    (hw0 : simplestCubicConj₀ hn w = simplestCubicRoot₀ n ^ r * |simplestCubicRoot₂ n| ^ s)
    (hw1 : |simplestCubicConj₁ hn w| = |simplestCubicRoot₁ n| ^ r * simplestCubicRoot₀ n ^ s)
    (hw2 : |simplestCubicConj₂ hn w| = |simplestCubicRoot₂ n| ^ r * |simplestCubicRoot₁ n| ^ s)
    {x y z : ℤ}
    (hw : (w : ℝ) = (x : ℝ) + (y : ℝ) * simplestCubicRoot₀ n + (z : ℝ) * simplestCubicRoot₂ n) :
    (y = -1 ∨ y = 0 ∨ y = 1) ∧ (z = -1 ∨ z = 0 ∨ z = 1) := by
  have hr0_pos : 0 < simplestCubicRoot₀ n := simplestCubicRoot₀_pos hn
  have hr0_ne : simplestCubicRoot₀ n ≠ 0 := hr0_pos.ne'
  have hr1_ne : simplestCubicRoot₀ n + 1 ≠ 0 := simplestCubicRoot₀_add_one_ne_zero hn
  have hr0_gt2 : 2 < simplestCubicRoot₀ n := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    linarith [simplestCubicRoot₀_gt hn]
  have _hQ_pos : 0 < simplestCubicRoot₀ n ^ 2 + simplestCubicRoot₀ n + 1 := by positivity
  obtain ⟨hc0, hc1, hc2⟩ := simplestCubicConj_eq_of_basis hn w hw
  have hy_eq : (y : ℝ) =
      (simplestCubicRoot₀ n ^ 2 * (simplestCubicRoot₀ n + 1) /
          (simplestCubicRoot₀ n ^ 2 + simplestCubicRoot₀ n + 1) ^ 2) * simplestCubicConj₀ hn w +
        (simplestCubicRoot₀ n * (simplestCubicRoot₀ n + 1) /
          (simplestCubicRoot₀ n ^ 2 + simplestCubicRoot₀ n + 1) ^ 2) * simplestCubicConj₁ hn w -
        (simplestCubicRoot₀ n * (simplestCubicRoot₀ n + 1) ^ 2 /
          (simplestCubicRoot₀ n ^ 2 + simplestCubicRoot₀ n + 1) ^ 2) *
          simplestCubicConj₂ hn w := by
    rw [hc0, hc1, hc2, simplestCubicRoot₁_def, simplestCubicRoot₂_def]
    field_simp; ring
  have hz_eq : (z : ℝ) =
      -(simplestCubicRoot₀ n * (simplestCubicRoot₀ n + 1) /
          (simplestCubicRoot₀ n ^ 2 + simplestCubicRoot₀ n + 1) ^ 2) * simplestCubicConj₀ hn w +
        (simplestCubicRoot₀ n * (simplestCubicRoot₀ n + 1) ^ 2 /
          (simplestCubicRoot₀ n ^ 2 + simplestCubicRoot₀ n + 1) ^ 2) * simplestCubicConj₁ hn w -
        (simplestCubicRoot₀ n ^ 2 * (simplestCubicRoot₀ n + 1) /
          (simplestCubicRoot₀ n ^ 2 + simplestCubicRoot₀ n + 1) ^ 2) *
          simplestCubicConj₂ hn w := by
    rw [hc0, hc1, hc2, simplestCubicRoot₁_def, simplestCubicRoot₂_def]
    field_simp; ring
  have hr1_abs_pos : 0 < |simplestCubicRoot₁ n| := abs_pos.mpr (simplestCubicRoot₁_neg hn).ne
  have hr1_abs_lt1 : |simplestCubicRoot₁ n| < 1 := by
    rw [abs_of_neg (simplestCubicRoot₁_neg hn)]
    have hid : -1 / ((n : ℝ) + 1) = -(1 / ((n : ℝ) + 1)) := neg_div _ _
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hlt1 : 1 / ((n : ℝ) + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith [simplestCubicRoot₁_gt hn]
  have hr2_abs_gt1 : 1 < |simplestCubicRoot₂ n| := by
    have h2 := simplestCubicRoot₂_lt_neg_one hn
    rw [abs_of_neg (by linarith)]; linarith
  have hrpow0_le (t : ℝ) (ht1 : -1 / 2 ≤ t) (ht2 : t ≤ 1 / 2) :
      simplestCubicRoot₀ n ^ t ≤ Real.sqrt (simplestCubicRoot₀ n) := by
    have h := rpow_le_max_sqrt hr0_pos ht1 ht2
    have h1 : 1 / Real.sqrt (simplestCubicRoot₀ n) ≤ Real.sqrt (simplestCubicRoot₀ n) := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hr0_pos), ← Real.sqrt_mul hr0_pos.le,
        Real.sqrt_mul_self hr0_pos.le]
      linarith
    rwa [max_eq_left h1] at h
  have hrpow2_le (t : ℝ) (ht1 : -1 / 2 ≤ t) (ht2 : t ≤ 1 / 2) :
      |simplestCubicRoot₂ n| ^ t ≤ Real.sqrt |simplestCubicRoot₂ n| := by
    have h := rpow_le_max_sqrt (zero_lt_one.trans hr2_abs_gt1) ht1 ht2
    have h1 : 1 / Real.sqrt |simplestCubicRoot₂ n| ≤ Real.sqrt |simplestCubicRoot₂ n| := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (zero_lt_one.trans hr2_abs_gt1)),
        ← Real.sqrt_mul (zero_lt_one.trans hr2_abs_gt1).le,
        Real.sqrt_mul_self (zero_lt_one.trans hr2_abs_gt1).le]
      linarith
    rwa [max_eq_left h1] at h
  have hrpow1_le (t : ℝ) (ht1 : -1 / 2 ≤ t) (ht2 : t ≤ 1 / 2) :
      |simplestCubicRoot₁ n| ^ t ≤ 1 / Real.sqrt |simplestCubicRoot₁ n| := by
    have h := rpow_le_max_sqrt hr1_abs_pos ht1 ht2
    have h1 : Real.sqrt |simplestCubicRoot₁ n| ≤ 1 / Real.sqrt |simplestCubicRoot₁ n| := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hr1_abs_pos), ← Real.sqrt_mul hr1_abs_pos.le,
        Real.sqrt_mul_self hr1_abs_pos.le]
      linarith
    rwa [max_eq_right h1] at h
  have hw0_le : |simplestCubicConj₀ hn w| ≤
      Real.sqrt (simplestCubicRoot₀ n) * Real.sqrt |simplestCubicRoot₂ n| := by
    rw [hw0, abs_of_pos (by positivity)]
    exact mul_le_mul (hrpow0_le r hr1 hr2) (hrpow2_le s hs1 hs2) (by positivity) (by positivity)
  have hw1_le : |simplestCubicConj₁ hn w| ≤
      (1 / Real.sqrt |simplestCubicRoot₁ n|) * Real.sqrt (simplestCubicRoot₀ n) := by
    rw [hw1]
    exact mul_le_mul (hrpow1_le r hr1 hr2) (hrpow0_le s hs1 hs2) (by positivity) (by positivity)
  have hw2_le : |simplestCubicConj₂ hn w| ≤
      Real.sqrt |simplestCubicRoot₂ n| * (1 / Real.sqrt |simplestCubicRoot₁ n|) := by
    rw [hw2]
    exact mul_le_mul (hrpow2_le r hr1 hr2) (hrpow1_le s hs1 hs2) (by positivity) (by positivity)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr0_gtN : (n : ℝ) < simplestCubicRoot₀ n := by
    have h1 : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    linarith [simplestCubicRoot₀_gt hn]
  have ha1_inv : 1 / ((n : ℝ) + 2) < |simplestCubicRoot₁ n| := by
    rw [abs_of_neg (simplestCubicRoot₁_neg hn)]
    have hid : -1 / ((n : ℝ) + 2) = -(1 / ((n : ℝ) + 2)) := neg_div _ _
    linarith [simplestCubicRoot₁_lt hn]
  have ha2_lt : |simplestCubicRoot₂ n| < 1 + 1 / (n : ℝ) := by
    rw [abs_of_neg (by linarith [simplestCubicRoot₂_lt_neg_one hn])]
    linarith [simplestCubicRoot₂_gt hn]
  obtain ⟨hy_abs, hz_abs⟩ := fundamental_domain_abs_bound hn2 hr0_gtN hr1_abs_pos hr1_abs_lt1
    ha1_inv hr2_abs_gt1 ha2_lt hw0_le hw1_le hw2_le hy_eq hz_eq
  have hyZ : |y| < 2 := by exact_mod_cast hy_abs
  have hzZ : |z| < 2 := by exact_mod_cast hz_abs
  rcases abs_lt.mp hyZ with ⟨hy1, hy2⟩
  rcases abs_lt.mp hzZ with ⟨hz1, hz2⟩
  exact ⟨by omega, by omega⟩

private lemma abs_eval_simplestCubic_ne_one_of_pos {n : ℤ} (hn : 2 ≤ n) {m : ℤ} (hm : 1 ≤ m) :
    |(Polynomial.simplestCubic n).eval m| ≠ 1 := by
  have hev : (Polynomial.simplestCubic n).eval m =
      m * (m + 1) * (m - n) - (2 * m + 1) := by
    rw [Polynomial.simplestCubic_def]
    simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one]
    ring
  rw [hev]
  rcases le_or_gt m n with hmn | hnm
  · have hm0 : 0 ≤ m * (m + 1) := by nlinarith
    have h1 : m * (m + 1) * (m - n) ≤ 0 := by nlinarith
    set P := m * (m + 1) * (m - n)
    rw [abs_of_neg (by omega)]
    omega
  · by_cases hmn1 : m = n + 1
    · subst hmn1
      have heq : (n + 1) * (n + 1 + 1) * (n + 1 - n) - (2 * (n + 1) + 1) =
          (n + 1) * (n + 2) - (2 * n + 3) := by ring
      have hge : 5 ≤ (n + 1) * (n + 2) - (2 * n + 3) := by nlinarith
      set Q := (n + 1) * (n + 2) - (2 * n + 3)
      rw [heq, abs_of_pos (by omega)]
      omega
    · have hge2 : n + 2 ≤ m := by omega
      have hm_pos : 0 ≤ m * (m + 1) := by nlinarith
      have h1 : 2 * m * (m + 1) ≤ m * (m + 1) * (m - n) := by nlinarith
      have h2 : 32 ≤ 2 * m * (m + 1) := by nlinarith
      have h3 : 4 * m ≤ 2 * m * (m + 1) := by nlinarith
      set P := m * (m + 1) * (m - n)
      set Q := 2 * m * (m + 1)
      rw [abs_of_pos (by omega)]
      omega

private lemma abs_eval_simplestCubic_neg_ne_one_of_two_le {n : ℤ} (hn : 2 ≤ n)
    {k : ℤ} (hk : 2 ≤ k) :
    |(Polynomial.simplestCubic n).eval (-k)| ≠ 1 := by
  have hev : (Polynomial.simplestCubic n).eval (-k) =
      -(k * (k - 1) * (k + n) - (2 * k - 1)) := by
    rw [Polynomial.simplestCubic_def]
    simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one]
    ring
  rw [hev, abs_neg]
  have _hk1 : 1 ≤ k - 1 := by omega
  have _hkn : 4 ≤ k + n := by omega
  have hprod : 4 ≤ (k - 1) * (k + n) := by nlinarith
  have h1 : 4 * k ≤ k * (k - 1) * (k + n) := by nlinarith
  set P := k * (k - 1) * (k + n)
  rw [abs_of_pos (by omega)]
  omega

private lemma abs_eval_simplestCubic_eq_one_of_sub {n : ℤ} (hn : 2 ≤ n)
    (w : (simplestCubicOrder n)ˣ) (m : ℤ)
    (hw : (w : ℝ) = (m : ℝ) - simplestCubicRoot₀ n ∨
      (w : ℝ) = (m : ℝ) - simplestCubicRoot₁ n ∨
      (w : ℝ) = (m : ℝ) - simplestCubicRoot₂ n) :
    |(Polynomial.simplestCubic n).eval m| = 1 := by
  have hprod_eval : ((m : ℝ) - simplestCubicRoot₀ n) * ((m : ℝ) - simplestCubicRoot₁ n) *
      ((m : ℝ) - simplestCubicRoot₂ n) = (((Polynomial.simplestCubic n).eval m : ℤ) : ℝ) := by
    have hmap := congrArg (Polynomial.eval (m : ℝ)) (simplestCubic_map_eq_prod hn)
    simp only [Polynomial.eval_map, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at hmap
    rw [← Polynomial.eval_map] at hmap
    rw [← hmap, Polynomial.simplestCubic_eval, Polynomial.simplestCubic_def]
    simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one]
    push_cast; ring
  obtain ⟨p, q, r, hpqr⟩ := (mem_simplestCubicOrder_iff_exists_int hn w.1).mp w.1.2
  have hunit := abs_simplestCubic_conjugates_prod_eq_one hn w hpqr
  have hconj : ((p : ℝ) + (q : ℝ) * simplestCubicRoot₀ n + (r : ℝ) * simplestCubicRoot₂ n) *
      ((p : ℝ) + (q : ℝ) * simplestCubicRoot₁ n + (r : ℝ) * simplestCubicRoot₀ n) *
      ((p : ℝ) + (q : ℝ) * simplestCubicRoot₂ n + (r : ℝ) * simplestCubicRoot₁ n) =
      ((m : ℝ) - simplestCubicRoot₀ n) * ((m : ℝ) - simplestCubicRoot₁ n) *
        ((m : ℝ) - simplestCubicRoot₂ n) := by
    rcases hw with hw | hw | hw
    · have huniq := simplestCubicOrder_basis_unique hn (p := p - m) (q := q + 1) (r := r) (by
        push_cast; linarith [hpqr, hw])
      obtain ⟨rfl, rfl, rfl⟩ : p = m ∧ q = -1 ∧ r = 0 := ⟨by omega, by omega, by omega⟩
      push_cast; ring
    · have hsum := simplestCubicRoot_sum_eq hn
      have hlin : (p : ℝ) - m + (n - 1) + q * simplestCubicRoot₀ n - simplestCubicRoot₀ n +
          r * simplestCubicRoot₂ n - simplestCubicRoot₂ n = 0 := by
        calc (p : ℝ) - m + (n - 1) + q * simplestCubicRoot₀ n - simplestCubicRoot₀ n +
              r * simplestCubicRoot₂ n - simplestCubicRoot₂ n
            = ((p : ℝ) + q * simplestCubicRoot₀ n + r * simplestCubicRoot₂ n) -
                ((m : ℝ) - simplestCubicRoot₁ n) -
                ((simplestCubicRoot₀ n + simplestCubicRoot₁ n + simplestCubicRoot₂ n) -
                  ((n : ℝ) - 1)) := by ring
          _ = (w : ℝ) - (w : ℝ) - (((n : ℝ) - 1) - ((n : ℝ) - 1)) := by
                rw [← hpqr, ← hw, hsum]
          _ = 0 := by ring
      have huniq := simplestCubicOrder_basis_unique hn (p := p - m + (n - 1)) (q := q - 1)
        (r := r - 1) (by push_cast; linear_combination hlin)
      obtain ⟨rfl, rfl, rfl⟩ : p = m - (n - 1) ∧ q = 1 ∧ r = 1 :=
        ⟨by omega, by omega, by omega⟩
      push_cast
      have h0' : (m : ℝ) - ((n : ℝ) - 1) + 1 * simplestCubicRoot₀ n + 1 * simplestCubicRoot₂ n =
          (m : ℝ) - simplestCubicRoot₁ n := by simp only [one_mul]; linarith [hsum]
      have h1' : (m : ℝ) - ((n : ℝ) - 1) + 1 * simplestCubicRoot₁ n + 1 * simplestCubicRoot₀ n =
          (m : ℝ) - simplestCubicRoot₂ n := by simp only [one_mul]; linarith [hsum]
      have h2' : (m : ℝ) - ((n : ℝ) - 1) + 1 * simplestCubicRoot₂ n + 1 * simplestCubicRoot₁ n =
          (m : ℝ) - simplestCubicRoot₀ n := by simp only [one_mul]; linarith [hsum]
      rw [h0', h1', h2']
      ring
    · have huniq := simplestCubicOrder_basis_unique hn (p := p - m) (q := q) (r := r + 1) (by
        push_cast; linarith [hpqr, hw])
      obtain ⟨rfl, rfl, rfl⟩ : p = m ∧ q = 0 ∧ r = -1 := ⟨by omega, by omega, by omega⟩
      push_cast; ring
  rw [hconj, hprod_eval] at hunit
  exact_mod_cast hunit

private lemma abs_eval_simplestCubic_eq_one_of_add {n : ℤ} (hn : 2 ≤ n)
    (w : (simplestCubicOrder n)ˣ) (m : ℤ)
    (hw : (w : ℝ) = (m : ℝ) + simplestCubicRoot₀ n ∨
      (w : ℝ) = (m : ℝ) + simplestCubicRoot₁ n ∨
      (w : ℝ) = (m : ℝ) + simplestCubicRoot₂ n) :
    |(Polynomial.simplestCubic n).eval (-m)| = 1 := by
  have hcoe : (((-w : (simplestCubicOrder n)ˣ) : simplestCubicOrder n) : ℝ) = -(w : ℝ) := rfl
  have hneg : (((-w : (simplestCubicOrder n)ˣ) : simplestCubicOrder n) : ℝ) =
        (-m : ℤ) - simplestCubicRoot₀ n ∨
      (((-w : (simplestCubicOrder n)ˣ) : simplestCubicOrder n) : ℝ) =
        (-m : ℤ) - simplestCubicRoot₁ n ∨
      (((-w : (simplestCubicOrder n)ˣ) : simplestCubicOrder n) : ℝ) =
        (-m : ℤ) - simplestCubicRoot₂ n := by
    rcases hw with hw | hw | hw
    · exact Or.inl (by rw [hcoe, hw]; push_cast; ring)
    · exact Or.inr (Or.inl (by rw [hcoe, hw]; push_cast; ring))
    · exact Or.inr (Or.inr (by rw [hcoe, hw]; push_cast; ring))
  exact abs_eval_simplestCubic_eq_one_of_sub hn (-w) (-m) hneg

private lemma not_unit_of_conj_gt {n : ℤ} (hn : 2 ≤ n) (w : (simplestCubicOrder n)ˣ)
    (hw0_pos : 0 < (w : ℝ)) {A B C : ℝ} (hA : A < (w : ℝ))
    (hB : B < |simplestCubicConj₁ hn w|) (hC : C < |simplestCubicConj₂ hn w|)
    (hA0 : 0 ≤ A := by positivity) (hB0 : 0 ≤ B := by positivity)
    (hC0 : 0 ≤ C := by positivity) (h1 : 1 ≤ A * B * C := by norm_num) : False := by
  have hnorm := abs_simplestCubicConj_prod_eq_one hn w
  rw [simplestCubicConj₀_apply, abs_mul, abs_mul, abs_of_pos hw0_pos] at hnorm
  have hab : A * B < (w : ℝ) * |simplestCubicConj₁ hn w| := mul_lt_mul'' hA hB hA0 hB0
  have habc : A * B * C < (w : ℝ) * |simplestCubicConj₁ hn w| * |simplestCubicConj₂ hn w| :=
    mul_lt_mul'' hab hC (mul_nonneg hA0 hB0) hC0
  linarith

private lemma root₀_lt_27_div_10_of_eq_two :
    simplestCubicRoot₀ 2 < 27 / 10 := by
  have hev := simplestCubicRoot₀_eval (n := 2) (by decide)
  rw [Polynomial.simplestCubic_eval] at hev
  have hgt2 : (2 : ℝ) < simplestCubicRoot₀ 2 := by
    have _h1 : (0 : ℝ) < 1 / (2 : ℝ) := by norm_num
    linarith [simplestCubicRoot₀_gt (n := 2) (by decide)]
  set r₀ := simplestCubicRoot₀ 2
  have hdiff : (27 / 10 - r₀) * (r₀ ^ 2 + (17 / 10 : ℝ) * r₀ + (59 / 100 : ℝ)) =
      593 / 1000 - (r₀ ^ 3 - ((2 : ℤ) - 1 : ℝ) * r₀ ^ 2 - ((2 : ℤ) + 2 : ℝ) * r₀ - 1) := by
    norm_num; ring
  rw [hev, sub_zero] at hdiff
  have hpos : 0 < r₀ ^ 2 + (17 / 10 : ℝ) * r₀ + (59 / 100 : ℝ) := by positivity
  have hmul_pos : 0 < (27 / 10 - r₀) * (r₀ ^ 2 + (17 / 10 : ℝ) * r₀ + (59 / 100 : ℝ)) := by
    linarith
  linarith [pos_of_mul_pos_left hmul_pos hpos.le]

private lemma conj₁_conj₂_of_eq {n : ℤ} (hn : 2 ≤ n) (w : simplestCubicOrder n)
    {a b c : ℤ}
    (hw : (w : ℝ) = (a : ℝ) + (b : ℝ) * simplestCubicRoot₀ n + (c : ℝ) * simplestCubicRoot₂ n) :
    simplestCubicConj₁ hn w =
        (a : ℝ) + (b : ℝ) * simplestCubicRoot₁ n + (c : ℝ) * simplestCubicRoot₀ n ∧
      simplestCubicConj₂ hn w =
        (a : ℝ) + (b : ℝ) * simplestCubicRoot₂ n + (c : ℝ) * simplestCubicRoot₁ n := by
  obtain ⟨p, q, r, hpqr⟩ := (mem_simplestCubicOrder_iff_exists_int hn w.1).mp w.2
  have huniq := simplestCubicOrder_basis_unique hn (p := p - a) (q := q - b) (r := r - c) (by
    push_cast; linarith [hpqr, hw])
  obtain ⟨rfl, rfl, rfl⟩ : p = a ∧ q = b ∧ r = c := ⟨by omega, by omega, by omega⟩
  obtain ⟨_, h1, h2⟩ := simplestCubicConj_eq_of_basis hn w hpqr
  exact ⟨h1, h2⟩

private lemma unit_mem_zpow_of_small_coords {n : ℤ} (hn : 2 ≤ n)
    (w : (simplestCubicOrder n)ˣ)
    (hw0_pos : 0 < (w : ℝ))
    (hw0_lo : 1 / Real.sqrt (simplestCubicRoot₀ n + 1) ≤ (w : ℝ))
    (hw0_hi : (w : ℝ) < (n : ℝ) + 1)
    {x y z : ℤ}
    (hw : (w : ℝ) = (x : ℝ) + (y : ℝ) * simplestCubicRoot₀ n + (z : ℝ) * simplestCubicRoot₂ n)
    (hy : y = -1 ∨ y = 0 ∨ y = 1) (hz : z = -1 ∨ z = 0 ∨ z = 1) :
    ∃ (ε : ℤ) (a b : ℤ), (ε = 1 ∨ ε = -1) ∧
      (w : ℝ) = (ε : ℝ) * simplestCubicRoot₀ n ^ a * simplestCubicRoot₂ n ^ b := by
  have hr0 : simplestCubicRoot₀ n ≠ 0 := (simplestCubicRoot₀_pos hn).ne'
  have hr1 : simplestCubicRoot₀ n + 1 ≠ 0 := simplestCubicRoot₀_add_one_ne_zero hn
  have hr2 : simplestCubicRoot₂ n ≠ 0 := by linarith [simplestCubicRoot₂_lt_neg_one hn]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr₀_gt : (n : ℝ) < simplestCubicRoot₀ n := by
    have h1 : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    linarith [simplestCubicRoot₀_gt hn]
  have hr₁_gt : -1 < simplestCubicRoot₁ n := by
    have hid : -1 / ((n : ℝ) + 1) = -(1 / ((n : ℝ) + 1)) := neg_div _ _
    have hlt1 : 1 / ((n : ℝ) + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith [simplestCubicRoot₁_gt hn]
  have hr₁_lt : simplestCubicRoot₁ n < 0 := simplestCubicRoot₁_neg hn
  have hr₂_gt : -2 < simplestCubicRoot₂ n := by
    have hle : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by positivity) hn2
    linarith [simplestCubicRoot₂_gt hn]
  have hr₂_lt : simplestCubicRoot₂ n < -1 := simplestCubicRoot₂_lt_neg_one hn
  have hnorm_w : |(w : ℝ) * simplestCubicConj₁ hn w * simplestCubicConj₂ hn w| = 1 := by
    rw [← simplestCubicConj₀_apply hn w]; exact abs_simplestCubicConj_prod_eq_one hn w
  rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;>
    simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero, Int.cast_neg, neg_mul]
      at hw
  · set m : ℤ := x - n + 1
    have hwm : (w : ℝ) = (m : ℝ) + simplestCubicRoot₁ n := by
      push_cast [m]; linarith [hw, simplestCubicRoot_sum_eq hn]
    have hev1 := abs_eval_simplestCubic_eq_one_of_add hn w m (Or.inr (Or.inl hwm))
    have hm_le : m ≤ 1 := by
      by_contra! hm2; exact abs_eval_simplestCubic_neg_ne_one_of_two_le hn hm2 hev1
    have hm_gt : 0 < m := by
      by_contra! hm0; have hmR : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
      linarith
    have hm_eq : m = 1 := by omega
    rw [hm_eq] at hwm
    refine ⟨-1, 0, -1, Or.inr rfl, ?_⟩
    rw [hwm, zpow_zero, zpow_neg_one, simplestCubicRoot₁_def, simplestCubicRoot₂_def]
    push_cast; field_simp; ring
  · have hwm : (w : ℝ) = (x : ℝ) - simplestCubicRoot₀ n := hw
    have hev1 := abs_eval_simplestCubic_eq_one_of_sub hn w x (Or.inl hwm)
    have hx_le : x ≤ 0 := by
      by_contra! hx1; exact abs_eval_simplestCubic_ne_one_of_pos hn hx1 hev1
    have hxR : (x : ℝ) ≤ 0 := by exact_mod_cast hx_le
    linarith
  · have hwm : (w : ℝ) = (x : ℝ) - simplestCubicRoot₀ n + simplestCubicRoot₂ n := by linarith
    obtain ⟨hc1', hc2'⟩ := conj₁_conj₂_of_eq hn (w : simplestCubicOrder n)
      (a := x) (b := -1) (c := 1) (by push_cast; linarith)
    simp only [Int.cast_one, one_mul, Int.cast_neg, neg_mul] at hc1' hc2'
    rcases lt_trichotomy x (n + 2) with hx_lt | rfl | hx_gt
    · have hx_le : (x : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : x ≤ n + 1)
      have _h2' : simplestCubicRoot₂ n < -1 - 1 / ((n : ℝ) + 1) := simplestCubicRoot₂_lt hn
      have _hpos1 : (0 : ℝ) < 1 / (n : ℝ) := by positivity
      have _hpos2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · by_cases hn2_eq : n = 2
      · subst hn2_eq
        have hlt_w : (w : ℝ) < 1 / 6 := by
          have h2' := simplestCubicRoot₂_lt (n := 2) (by decide)
          have h0' := simplestCubicRoot₀_gt (n := 2) (by decide)
          push_cast at hwm; linarith
        have hgt_w : 1 / 2 < (w : ℝ) := by
          have hlt4 : Real.sqrt (simplestCubicRoot₀ 2 + 1) < 2 := by
            rw [Real.sqrt_lt' (by norm_num)]
            linarith [simplestCubicRoot₀_lt (n := 2) (by decide)]
          have h1 : 1 / 2 < 1 / Real.sqrt (simplestCubicRoot₀ 2 + 1) :=
            one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity)) hlt4
          linarith
        linarith
      · by_cases hn3_eq : n = 3
        · subst hn3_eq
          have hlt_w : (w : ℝ) < 5 / 12 := by
            have h2' := simplestCubicRoot₂_lt (n := 3) (by decide)
            have h0' := simplestCubicRoot₀_gt (n := 3) (by decide)
            push_cast at hwm; linarith
          have hgt_w : 5 / 12 < (w : ℝ) := by
            have hlt5 : Real.sqrt (simplestCubicRoot₀ 3 + 1) < 12 / 5 := by
              rw [Real.sqrt_lt' (by norm_num)]
              linarith [simplestCubicRoot₀_lt (n := 3) (by decide)]
            have h1 : 5 / 12 < 1 / Real.sqrt (simplestCubicRoot₀ 3 + 1) := by
              rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]; linarith
            linarith
          linarith
        · have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
          have hw0_ge : 1 / 4 < (w : ℝ) := by
            have h2' : -1 - 1 / (n : ℝ) < simplestCubicRoot₂ n := simplestCubicRoot₂_gt hn
            have h0' : simplestCubicRoot₀ n < (n : ℝ) + 2 / (n : ℝ) := simplestCubicRoot₀_lt hn
            have h3n : 3 / (n : ℝ) ≤ 3 / 4 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            push_cast at hwm
            have hid : ((n : ℝ) + 2) - ((n : ℝ) + 2 / (n : ℝ)) + (-1 - 1 / (n : ℝ)) =
                1 - 3 / (n : ℝ) := by ring
            linarith
          have hw1_ge : 10 < |simplestCubicConj₁ hn w| := by
            rw [hc1', abs_of_pos (by push_cast; linarith)]; push_cast; linarith
          have hw2_ge : 6 < |simplestCubicConj₂ hn w| := by
            rw [hc2', abs_of_pos (by push_cast; linarith)]; push_cast; linarith
          exact False.elim (not_unit_of_conj_gt hn w hw0_pos hw0_ge hw1_ge hw2_ge)
    · have hx_ge : (n : ℝ) + 3 ≤ x := by exact_mod_cast (by omega : n + 3 ≤ x)
      by_cases hn2_eq : n = 2
      · subst hn2_eq
        have _hx5 : (5 : ℝ) ≤ x := by exact_mod_cast (by omega : 5 ≤ x)
        have hw0_ge : 3 / 10 < (w : ℝ) := by
          have h0' := root₀_lt_27_div_10_of_eq_two
          have h2' := simplestCubicRoot₂_gt (n := 2) (by decide)
          linarith
        have hw1_ge : 7 < |simplestCubicConj₁ hn w| := by
          rw [hc1', abs_of_pos (by linarith)]; linarith
        have hw2_ge : 5 < |simplestCubicConj₂ hn w| := by
          rw [hc2', abs_of_pos (by linarith)]; linarith
        exact False.elim (not_unit_of_conj_gt hn w hw0_pos hw0_ge hw1_ge hw2_ge)
      · have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
        have hw0_ge : 1 < (w : ℝ) := by
          have h2' : -1 - 1 / (n : ℝ) < simplestCubicRoot₂ n := simplestCubicRoot₂_gt hn
          have h0' : simplestCubicRoot₀ n < (n : ℝ) + 2 / (n : ℝ) := simplestCubicRoot₀_lt hn
          have h3n : 3 / (n : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hn3
          have hsum_div : 2 / (n : ℝ) + 1 / (n : ℝ) = 3 / (n : ℝ) := by ring
          linarith
        have hw1_ge : 9 < |simplestCubicConj₁ hn w| := by
          rw [hc1', abs_of_pos (by linarith)]; linarith
        have hw2_ge : 6 < |simplestCubicConj₂ hn w| := by
          rw [hc2', abs_of_pos (by linarith)]; linarith
        exact False.elim (not_unit_of_conj_gt hn w hw0_pos hw0_ge hw1_ge hw2_ge)
  · have hwm : (w : ℝ) = (x : ℝ) - simplestCubicRoot₂ n := hw
    have hev1 := abs_eval_simplestCubic_eq_one_of_sub hn w x (Or.inr (Or.inr hwm))
    have hx_le : x ≤ 0 := by
      by_contra! hx1; exact abs_eval_simplestCubic_ne_one_of_pos hn hx1 hev1
    have hx_gt : -2 < x := by
      by_contra! hx_neg2; have hxR : (x : ℝ) ≤ -2 := by exact_mod_cast hx_neg2
      linarith
    have hx_cases : x = -1 ∨ x = 0 := by omega
    rcases hx_cases with rfl | rfl
    · refine ⟨1, -1, 0, Or.inl rfl, ?_⟩
      rw [hwm, zpow_neg_one, zpow_zero, Int.cast_one, one_mul, mul_one,
        simplestCubicRoot₀_inv_eq hn]
      push_cast; ring
    · refine ⟨-1, 0, 1, Or.inr rfl, ?_⟩
      rw [hwm, zpow_zero, zpow_one]; simp
  · have hwm : (w : ℝ) = (x : ℝ) := hw
    obtain ⟨hc1', hc2'⟩ := conj₁_conj₂_of_eq hn (w : simplestCubicOrder n)
      (a := x) (b := 0) (c := 0) (by push_cast; linarith)
    have hx_pow : |(x : ℝ) ^ 3| = 1 := by
      rw [← hnorm_w, hwm, hc1', hc2']
      ring_nf
    have hx_pos : 0 < x := by exact_mod_cast (by linarith [hwm, hw0_pos] : (0 : ℝ) < x)
    have hx1 : x = 1 := by
      by_contra! hx2
      have hx2R : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 2 ≤ x)
      have hsq : (4 : ℝ) ≤ (x : ℝ) ^ 2 := by nlinarith only [hx2R]
      have hge : (8 : ℝ) ≤ (x : ℝ) ^ 3 := by nlinarith only [hx2R, hsq]
      rw [abs_of_pos (by linarith only [hge])] at hx_pow
      linarith only [hge, hx_pow]
    refine ⟨1, 0, 0, Or.inl rfl, ?_⟩
    rw [hwm, hx1]; simp
  · have hwm : (w : ℝ) = (x : ℝ) + simplestCubicRoot₂ n := hw
    have hev1 := abs_eval_simplestCubic_eq_one_of_add hn w x (Or.inr (Or.inr hwm))
    have hx_le : x ≤ 1 := by
      by_contra! hx2; exact abs_eval_simplestCubic_neg_ne_one_of_two_le hn hx2 hev1
    have hxR : (x : ℝ) ≤ 1 := by exact_mod_cast hx_le
    linarith
  · have hwm : (w : ℝ) = (x : ℝ) + simplestCubicRoot₀ n - simplestCubicRoot₂ n := by linarith
    obtain ⟨hc1', hc2'⟩ := conj₁_conj₂_of_eq hn (w : simplestCubicOrder n)
      (a := x) (b := 1) (c := -1) (by push_cast; linarith)
    simp only [Int.cast_one, one_mul, Int.cast_neg, neg_mul] at hc1' hc2'
    rcases le_or_gt 0 x with hx_nonneg | hx_neg
    · have hxR : (0 : ℝ) ≤ x := by exact_mod_cast hx_nonneg
      linarith
    · rcases le_or_gt (-n) x with hx_ge_neg_n | hx_lt_neg_n
      · have hx_ge : -(n : ℝ) ≤ x := by exact_mod_cast hx_ge_neg_n
        have hx_le : (x : ℝ) ≤ -1 := by exact_mod_cast (by omega : x ≤ -1)
        have hw0_ge : 1 < (w : ℝ) := by linarith
        have hw1_ge : 3 < |simplestCubicConj₁ hn w| := by
          rw [hc1', abs_of_neg (by linarith)]; linarith
        have hw2_ge : 1 < |simplestCubicConj₂ hn w| := by
          rw [hc2', abs_of_neg (by linarith)]; linarith
        exact False.elim (not_unit_of_conj_gt hn w hw0_pos hw0_ge hw1_ge hw2_ge)
      · by_cases hx_eq : x = -n - 1
        · subst hx_eq
          have hw0_ge : 2 / ((n : ℝ) + 1) < (w : ℝ) := by
            have h0' : (n : ℝ) + 1 / (n : ℝ) < simplestCubicRoot₀ n := simplestCubicRoot₀_gt hn
            have h2' : simplestCubicRoot₂ n < -1 - 1 / ((n : ℝ) + 1) := simplestCubicRoot₂_lt hn
            have hinv : 1 / ((n : ℝ) + 1) < 1 / (n : ℝ) :=
              one_div_lt_one_div_of_lt (by positivity) (by linarith)
            have h2div : 2 / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by ring
            push_cast at hwm; linarith
          have hw1_ge : 5 < |simplestCubicConj₁ hn w| := by
            rw [hc1', abs_of_neg (by push_cast; linarith)]; push_cast; linarith
          have hw2_ge : (n : ℝ) + 1 < |simplestCubicConj₂ hn w| := by
            rw [hc2', abs_of_neg (by push_cast; linarith)]; push_cast; linarith
          have h02_gt : 2 < (w : ℝ) * |simplestCubicConj₂ hn w| := by
            have h2_eq : (2 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = 2 := by
              have hne : (n : ℝ) + 1 ≠ 0 := by positivity
              field_simp
            have h2_le : (2 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) <
                (w : ℝ) * |simplestCubicConj₂ hn w| :=
              mul_lt_mul'' hw0_ge hw2_ge (by positivity) (by positivity)
            linarith
          have hprod_gt : 1 < |(w : ℝ) * simplestCubicConj₁ hn w * simplestCubicConj₂ hn w| := by
            rw [abs_mul, abs_mul, abs_of_pos hw0_pos, mul_right_comm]; nlinarith
          linarith
        · have hx_le : x ≤ -n - 2 := by omega
          by_cases hn2_eq : n = 2
          · subst hn2_eq
            by_cases hx4 : x = -4
            · subst hx4
              have hlt_w : (w : ℝ) < 1 / 5 := by
                have h2' := simplestCubicRoot₂_gt (n := 2) (by decide)
                have h0' := root₀_lt_27_div_10_of_eq_two
                push_cast at hwm; linarith
              have hgt_w : 1 / 5 < (w : ℝ) := by
                have hlt : Real.sqrt (simplestCubicRoot₀ 2 + 1) < 5 := by
                  rw [Real.sqrt_lt' (by norm_num)]; linarith [root₀_lt_27_div_10_of_eq_two]
                have h1 : 1 / 5 < 1 / Real.sqrt (simplestCubicRoot₀ 2 + 1) :=
                  one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity)) hlt
                linarith
              linarith
            · have hx5 : (x : ℝ) ≤ -5 := by exact_mod_cast (by omega : x ≤ -5)
              have h0' := root₀_lt_27_div_10_of_eq_two
              linarith
          · have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
            have hx_leR : (x : ℝ) ≤ -(n : ℝ) - 2 := by exact_mod_cast hx_le
            have h0' : simplestCubicRoot₀ n < (n : ℝ) + 2 / (n : ℝ) := simplestCubicRoot₀_lt hn
            have h2' : -1 - 1 / (n : ℝ) < simplestCubicRoot₂ n := simplestCubicRoot₂_gt hn
            have h3n : 3 / (n : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hn3
            have hsum_div : 2 / (n : ℝ) + 1 / (n : ℝ) = 3 / (n : ℝ) := by ring
            linarith
  · have hwm : (w : ℝ) = (x : ℝ) + simplestCubicRoot₀ n := hw
    have hev1 := abs_eval_simplestCubic_eq_one_of_add hn w x (Or.inl hwm)
    have hx_le : x ≤ 1 := by
      by_contra! hx2; exact abs_eval_simplestCubic_neg_ne_one_of_two_le hn hx2 hev1
    have hx_ge : 0 ≤ x := by
      by_contra! hx_neg
      have hwm' : ((-w : (simplestCubicOrder n)ˣ) : ℝ) = (-x : ℤ) - simplestCubicRoot₀ n := by
        have hcoe : ((-w : (simplestCubicOrder n)ˣ) : ℝ) = -(w : ℝ) := rfl
        rw [hcoe, hwm]; push_cast; ring
      have hev2 := abs_eval_simplestCubic_eq_one_of_sub hn (-w) (-x) (Or.inl hwm')
      exact abs_eval_simplestCubic_ne_one_of_pos hn (by omega : 1 ≤ -x) hev2
    have hx_cases : x = 0 ∨ x = 1 := by omega
    rcases hx_cases with rfl | rfl
    · refine ⟨1, 1, 0, Or.inl rfl, ?_⟩
      rw [hwm]; simp
    · refine ⟨-1, 1, 1, Or.inr rfl, ?_⟩
      rw [hwm, zpow_one, zpow_one, simplestCubicRoot₂_def]
      push_cast; field_simp; ring
  · set m : ℤ := x + n - 1
    have hwm : (w : ℝ) = (m : ℝ) - simplestCubicRoot₁ n := by
      push_cast [m]; linarith [hw, simplestCubicRoot_sum_eq hn]
    have hev1 := abs_eval_simplestCubic_eq_one_of_sub hn w m (Or.inr (Or.inl hwm))
    have hm_le : m ≤ 0 := by
      by_contra! hm1; exact abs_eval_simplestCubic_ne_one_of_pos hn hm1 hev1
    have hm_gt : -1 < m := by
      by_contra! hm_neg1; have hmR : (m : ℝ) ≤ -1 := by exact_mod_cast hm_neg1
      linarith
    have hm_eq : m = 0 := by omega
    rw [hm_eq] at hwm
    refine ⟨-1, -1, -1, Or.inr rfl, ?_⟩
    rw [hwm, zpow_neg_one, zpow_neg_one, simplestCubicRoot₁_def, simplestCubicRoot₂_def]
    push_cast; field_simp; ring

private lemma sub_round_mem_Icc (x : ℝ) :
    -1 / 2 ≤ x - (⌊x + 1 / 2⌋ : ℝ) ∧ x - (⌊x + 1 / 2⌋ : ℝ) ≤ 1 / 2 := by
  have h0 : 0 ≤ Int.fract (x + 1 / 2) := Int.fract_nonneg _
  have h1 : Int.fract (x + 1 / 2) < 1 := Int.fract_lt_one _
  rw [Int.fract] at h0 h1
  constructor <;> linarith

/-- **Thomas's Fundamental Unit Theorem (1979)** (existential form): for `n ≥ 2`, every unit
`u` of `simplestCubicOrder n` has the form `ε * simplestCubicRoot₀ n ^ a * simplestCubicRoot₂ n ^ b`
with `ε ∈ {1, -1}` and `a, b : ℤ`. -/
theorem exists_simplestCubicOrder_unit_zpow {n : ℤ} (hn : 2 ≤ n)
    (u : (simplestCubicOrder n)ˣ) :
    ∃ (ε : ℤ) (a b : ℤ), (ε = 1 ∨ ε = -1) ∧
      (u : ℝ) = (ε : ℝ) * simplestCubicRoot₀ n ^ a * simplestCubicRoot₂ n ^ b := by
  have hr0_pos : 0 < simplestCubicRoot₀ n := simplestCubicRoot₀_pos hn
  have hr1_neg : simplestCubicRoot₁ n < 0 := simplestCubicRoot₁_neg hn
  have hr2_lt : simplestCubicRoot₂ n < -1 := simplestCubicRoot₂_lt_neg_one hn
  have hr2_neg : simplestCubicRoot₂ n < 0 := by linarith
  have hr0 : simplestCubicRoot₀ n ≠ 0 := hr0_pos.ne'
  have hr1 : simplestCubicRoot₁ n ≠ 0 := hr1_neg.ne
  have hr2 : simplestCubicRoot₂ n ≠ 0 := hr2_neg.ne
  have h1_abs_pos : 0 < |simplestCubicRoot₁ n| := abs_pos.mpr hr1
  have h2_abs_pos : 0 < |simplestCubicRoot₂ n| := abs_pos.mpr hr2
  set u₀ := simplestCubicConj₀ hn u
  set u₁ := simplestCubicConj₁ hn u
  set u₂ := simplestCubicConj₂ hn u
  have hu_prod : |u₀ * u₁ * u₂| = 1 := abs_simplestCubicConj_prod_eq_one hn u
  have hu₀_ne : u₀ ≠ 0 := by intro h0; simp [h0] at hu_prod
  have hu₁_ne : u₁ ≠ 0 := by intro h0; simp [h0] at hu_prod
  have _hu₂_ne : u₂ ≠ 0 := by intro h0; simp [h0] at hu_prod
  set D : ℝ := Real.log (simplestCubicRoot₀ n) ^ 2 -
    Real.log |simplestCubicRoot₁ n| * Real.log |simplestCubicRoot₂ n|
  have hD_pos : 0 < D := regulator_det_pos hn
  have hD_ne : D ≠ 0 := hD_pos.ne'
  set α : ℝ := (Real.log (simplestCubicRoot₀ n) * Real.log |u₀| -
    Real.log |simplestCubicRoot₂ n| * Real.log |u₁|) / D
  set β : ℝ := (-Real.log |simplestCubicRoot₁ n| * Real.log |u₀| +
    Real.log (simplestCubicRoot₀ n) * Real.log |u₁|) / D
  have hαβ₀ : α * Real.log (simplestCubicRoot₀ n) + β * Real.log |simplestCubicRoot₂ n| =
      Real.log |u₀| := by
    dsimp only [α, β]
    field_simp [hD_ne]
    ring
  have hαβ₁ : α * Real.log |simplestCubicRoot₁ n| + β * Real.log (simplestCubicRoot₀ n) =
      Real.log |u₁| := by
    dsimp only [α, β]
    field_simp [hD_ne]
    ring
  set a : ℤ := ⌊α + 1 / 2⌋
  set b : ℤ := ⌊β + 1 / 2⌋
  obtain ⟨hr_lo, hr_hi⟩ := sub_round_mem_Icc α
  obtain ⟨hs_lo, hs_hi⟩ := sub_round_mem_Icc β
  set r : ℝ := α - a
  set s : ℝ := β - b
  set w₀ : (simplestCubicOrder n)ˣ :=
    u * simplestCubicUnit₀ n hn ^ (-a) * simplestCubicUnit₂ n hn ^ (-b)
  have hw₀_prod : |simplestCubicConj₀ hn w₀ * simplestCubicConj₁ hn w₀ *
      simplestCubicConj₂ hn w₀| = 1 := abs_simplestCubicConj_prod_eq_one hn w₀
  have hw₀_ne : (w₀ : ℝ) ≠ 0 := by
    intro h0
    have h0' : simplestCubicConj₀ hn w₀ = 0 := by rw [simplestCubicConj₀_apply]; exact h0
    simp [h0'] at hw₀_prod
  obtain ⟨η, w, hη, hw_coe, hw_pos⟩ :
      ∃ (η : ℤ) (w : (simplestCubicOrder n)ˣ), (η = 1 ∨ η = -1) ∧
        (w : ℝ) = (η : ℝ) * (w₀ : ℝ) ∧ 0 < (w : ℝ) := by
    rcases lt_trichotomy (w₀ : ℝ) 0 with hlt | heq | hgt
    · exact ⟨-1, -w₀, Or.inr rfl, by simp, by simp; linarith⟩
    · exact False.elim (hw₀_ne heq)
    · exact ⟨1, w₀, Or.inl rfl, by simp, hgt⟩
  have habs_η : |(η : ℝ)| = 1 := by rcases hη with rfl | rfl <;> norm_num
  have hw_conj0_pos : 0 < simplestCubicConj₀ hn w := by
    rw [simplestCubicConj₀_apply]; exact hw_pos
  have hw_conj0_abs : simplestCubicConj₀ hn w =
      |u₀| * simplestCubicRoot₀ n ^ (-a) * |simplestCubicRoot₂ n| ^ (-b) := by
    have heq : simplestCubicConj₀ hn w = |simplestCubicConj₀ hn w₀| := by
      rw [simplestCubicConj₀_apply, simplestCubicConj₀_apply, ← abs_of_pos hw_pos, hw_coe,
        abs_mul, habs_η, one_mul]
    rw [heq]
    have hc0 : simplestCubicConj₀ hn w₀ =
        u₀ * simplestCubicRoot₀ n ^ (-a) * simplestCubicRoot₂ n ^ (-b) := by
      simp only [w₀, u₀, Units.val_mul, Subring.coe_mul, coe_units_zpow, simplestCubicConj₀_apply,
        coe_simplestCubicUnit₀, coe_simplestCubicUnit₂]
    rw [hc0, abs_mul, abs_mul, abs_zpow, abs_zpow, abs_of_pos hr0_pos]
  have hw_conj1_abs : |simplestCubicConj₁ hn w| =
      |u₁| * |simplestCubicRoot₁ n| ^ (-a) * simplestCubicRoot₀ n ^ (-b) := by
    have heq : |simplestCubicConj₁ hn w| = |simplestCubicConj₁ hn w₀| := by
      have hw_sub : (w : simplestCubicOrder n) =
          (η : simplestCubicOrder n) * (w₀ : simplestCubicOrder n) := by
        ext; push_cast; exact hw_coe
      rw [hw_sub, map_mul, map_intCast, abs_mul, habs_η, one_mul]
    rw [heq]
    have hc1 : simplestCubicConj₁ hn w₀ =
        u₁ * simplestCubicRoot₁ n ^ (-a) * simplestCubicRoot₀ n ^ (-b) := by
      have h0' : (simplestCubicUnit₀ n hn : simplestCubicOrder n) =
          ⟨simplestCubicRoot₀ n, simplestCubicRoot₀_mem_order hn⟩ :=
        Subtype.ext (coe_simplestCubicUnit₀ n hn)
      have h2' : (simplestCubicUnit₂ n hn : simplestCubicOrder n) =
          ⟨simplestCubicRoot₂ n, simplestCubicRoot₂_mem_order hn⟩ :=
        Subtype.ext (coe_simplestCubicUnit₂ n hn)
      simp only [w₀, u₁, Units.val_mul, map_mul, simplestCubicConj₁_units_zpow, h0', h2',
        simplestCubicConj₁_root₀ hn, simplestCubicConj₁_root₂ hn]
    rw [hc1, abs_mul, abs_mul, abs_zpow, abs_zpow, abs_of_pos hr0_pos]
  have hw0_rpow : simplestCubicConj₀ hn w =
      simplestCubicRoot₀ n ^ r * |simplestCubicRoot₂ n| ^ s := by
    have hlog : Real.log (simplestCubicConj₀ hn w) =
        r * Real.log (simplestCubicRoot₀ n) + s * Real.log |simplestCubicRoot₂ n| := by
      rw [hw_conj0_abs, Real.log_mul (mul_ne_zero (abs_pos.mpr hu₀_ne).ne' (zpow_ne_zero _ hr0))
        (zpow_ne_zero _ (abs_pos.mpr hr2).ne'),
        Real.log_mul (abs_pos.mpr hu₀_ne).ne' (zpow_ne_zero _ hr0),
        Real.log_zpow, Real.log_zpow]
      push_cast [r, s]; linarith [hαβ₀]
    rw [← Real.exp_log hw_conj0_pos, hlog, Real.exp_add,
      Real.rpow_def_of_pos hr0_pos, Real.rpow_def_of_pos h2_abs_pos, mul_comm r, mul_comm s]
  have hw1_pos : 0 < |simplestCubicConj₁ hn w| := by rw [hw_conj1_abs]; positivity
  have hw1_rpow : |simplestCubicConj₁ hn w| =
      |simplestCubicRoot₁ n| ^ r * simplestCubicRoot₀ n ^ s := by
    have hlog : Real.log |simplestCubicConj₁ hn w| =
        r * Real.log |simplestCubicRoot₁ n| + s * Real.log (simplestCubicRoot₀ n) := by
      rw [hw_conj1_abs,
        Real.log_mul (mul_ne_zero (abs_pos.mpr hu₁_ne).ne'
          (zpow_ne_zero _ (abs_pos.mpr hr1).ne')) (zpow_ne_zero _ hr0),
        Real.log_mul (abs_pos.mpr hu₁_ne).ne' (zpow_ne_zero _ (abs_pos.mpr hr1).ne'),
        Real.log_zpow, Real.log_zpow]
      push_cast [r, s]; linarith [hαβ₁]
    rw [← Real.exp_log hw1_pos, hlog, Real.exp_add,
      Real.rpow_def_of_pos h1_abs_pos, Real.rpow_def_of_pos hr0_pos, mul_comm r, mul_comm s]
  have hw2_pos : 0 < |simplestCubicConj₂ hn w| := by
    have hp := abs_simplestCubicConj_prod_eq_one hn w
    by_contra! hle
    have h0 : simplestCubicConj₂ hn w = 0 := abs_nonpos_iff.mp hle
    simp [h0] at hp
  have hw2_rpow : |simplestCubicConj₂ hn w| =
      |simplestCubicRoot₂ n| ^ r * |simplestCubicRoot₁ n| ^ s := by
    have hp := abs_simplestCubicConj_prod_eq_one hn w
    rw [abs_mul, abs_mul, abs_of_pos hw_conj0_pos] at hp
    have hlog_sum : Real.log (simplestCubicConj₀ hn w) +
        Real.log |simplestCubicConj₁ hn w| + Real.log |simplestCubicConj₂ hn w| = 0 := by
      have hlog := congrArg Real.log hp
      rw [Real.log_mul (mul_ne_zero hw_conj0_pos.ne' hw1_pos.ne') hw2_pos.ne',
        Real.log_mul hw_conj0_pos.ne' hw1_pos.ne', Real.log_one] at hlog
      exact hlog
    have hlog0 : Real.log (simplestCubicConj₀ hn w) =
        r * Real.log (simplestCubicRoot₀ n) + s * Real.log |simplestCubicRoot₂ n| := by
      rw [hw0_rpow, Real.log_mul (Real.rpow_pos_of_pos hr0_pos r).ne'
        (Real.rpow_pos_of_pos h2_abs_pos s).ne', Real.log_rpow hr0_pos, Real.log_rpow h2_abs_pos]
    have hlog1 : Real.log |simplestCubicConj₁ hn w| =
        r * Real.log |simplestCubicRoot₁ n| + s * Real.log (simplestCubicRoot₀ n) := by
      rw [hw1_rpow, Real.log_mul (Real.rpow_pos_of_pos h1_abs_pos r).ne'
        (Real.rpow_pos_of_pos hr0_pos s).ne', Real.log_rpow h1_abs_pos, Real.log_rpow hr0_pos]
    have hroot_sum := log_abs_simplestCubicRoot_sum_eq_zero hn
    have hlog2 : Real.log |simplestCubicConj₂ hn w| =
        r * Real.log |simplestCubicRoot₂ n| + s * Real.log |simplestCubicRoot₁ n| := by
      linear_combination hlog_sum - hlog0 - hlog1 - (r + s) * hroot_sum
    rw [← Real.exp_log hw2_pos, hlog2, Real.exp_add,
      Real.rpow_def_of_pos h2_abs_pos, Real.rpow_def_of_pos h1_abs_pos, mul_comm r, mul_comm s]
  obtain ⟨x, y, z, hw_xyz⟩ := (mem_simplestCubicOrder_iff_exists_int hn w.1).mp w.1.2
  obtain ⟨hy, hz⟩ := fundamental_domain_coords_small hn w hr_lo hr_hi hs_lo hs_hi
    hw0_rpow hw1_rpow hw2_rpow hw_xyz
  have h0_gt1 : 1 < simplestCubicRoot₀ n := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    linarith [simplestCubicRoot₀_gt hn]
  have h2_gt1 : 1 < |simplestCubicRoot₂ n| := by rw [abs_of_neg hr2_neg]; linarith
  have hprod_eq : simplestCubicRoot₀ n * |simplestCubicRoot₂ n| = simplestCubicRoot₀ n + 1 := by
    rw [abs_of_neg hr2_neg, simplestCubicRoot₂_def]; field_simp
  have hw0_lo : 1 / Real.sqrt (simplestCubicRoot₀ n + 1) ≤ (w : ℝ) := by
    rw [← simplestCubicConj₀_apply hn w, hw0_rpow]
    have hlo0 := rpow_ge_inv_sqrt_of_one_lt h0_gt1 hr_lo
    have hlo2 := rpow_ge_inv_sqrt_of_one_lt h2_gt1 hs_lo
    have hmul : (1 / Real.sqrt (simplestCubicRoot₀ n)) * (1 / Real.sqrt |simplestCubicRoot₂ n|) ≤
        simplestCubicRoot₀ n ^ r * |simplestCubicRoot₂ n| ^ s :=
      mul_le_mul hlo0 hlo2 (by positivity) (by positivity)
    have hsqrt_eq : (1 / Real.sqrt (simplestCubicRoot₀ n)) *
        (1 / Real.sqrt |simplestCubicRoot₂ n|) = 1 / Real.sqrt (simplestCubicRoot₀ n + 1) := by
      rw [one_div_mul_one_div, ← Real.sqrt_mul hr0_pos.le, hprod_eq]
    linarith
  have hw0_hi : (w : ℝ) < (n : ℝ) + 1 := by
    rw [← simplestCubicConj₀_apply hn w, hw0_rpow]
    have hhi0 : simplestCubicRoot₀ n ^ r ≤ Real.sqrt (simplestCubicRoot₀ n) := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le h0_gt1.le hr_hi
    have hhi2 : |simplestCubicRoot₂ n| ^ s ≤ Real.sqrt |simplestCubicRoot₂ n| := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le h2_gt1.le hs_hi
    have hmul : simplestCubicRoot₀ n ^ r * |simplestCubicRoot₂ n| ^ s ≤
        Real.sqrt (simplestCubicRoot₀ n) * Real.sqrt |simplestCubicRoot₂ n| :=
      mul_le_mul hhi0 hhi2 (by positivity) (by positivity)
    have hsqrt_lt : Real.sqrt (simplestCubicRoot₀ n + 1) < (n : ℝ) + 1 := by
      rw [Real.sqrt_lt' (by positivity)]
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hle : 2 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn2
      have hlt : simplestCubicRoot₀ n < (n : ℝ) + 1 := by linarith [simplestCubicRoot₀_lt hn]
      nlinarith
    rw [← Real.sqrt_mul hr0_pos.le, hprod_eq] at hmul
    linarith
  obtain ⟨ε', a', b', hε', hw_rep⟩ :=
    unit_mem_zpow_of_small_coords hn w hw_pos hw0_lo hw0_hi hw_xyz hy hz
  refine ⟨η * ε', a + a', b + b', ?_, ?_⟩
  · rcases hη with rfl | rfl <;> rcases hε' with rfl | rfl <;> decide
  · have hu_eq : (u : ℝ) = (η : ℝ) * (w : ℝ) * simplestCubicRoot₀ n ^ a *
        simplestCubicRoot₂ n ^ b := by
      have hw₀_real : (w₀ : ℝ) = (u : ℝ) * simplestCubicRoot₀ n ^ (-a) *
          simplestCubicRoot₂ n ^ (-b) := by
        simp only [w₀, Units.val_mul, Subring.coe_mul, coe_units_zpow, coe_simplestCubicUnit₀,
          coe_simplestCubicUnit₂]
      rw [hw_coe, hw₀_real, zpow_neg, zpow_neg]
      field_simp [zpow_ne_zero a hr0, zpow_ne_zero b hr2]
      rcases hη with rfl | rfl <;> ring
    rw [hu_eq, hw_rep, zpow_add₀ hr0, zpow_add₀ hr2]
    push_cast; ring

/-- **Thomas's Fundamental Unit Theorem (1979)** (`ExistsUnique` form): for `n ≥ 2`, every unit
`u` of `simplestCubicOrder n` admits a unique triple `(sign, a, b) : Bool × ℤ × ℤ` such that
`(u : ℝ) = (if sign then 1 else -1) * simplestCubicRoot₀ n ^ a * simplestCubicRoot₂ n ^ b`. -/
theorem exists_unique_simplestCubicOrder_unit_zpow {n : ℤ} (hn : 2 ≤ n)
    (u : (simplestCubicOrder n)ˣ) :
    ∃! x : Bool × ℤ × ℤ,
      (u : ℝ) = (if x.1 then (1 : ℝ) else -1) *
        simplestCubicRoot₀ n ^ x.2.1 * simplestCubicRoot₂ n ^ x.2.2 := by
  obtain ⟨ε, a, b, hε, hu⟩ := exists_simplestCubicOrder_unit_zpow hn u
  refine ⟨(decide (ε = 1), a, b), by rcases hε with rfl | rfl <;> simpa using hu, ?_⟩
  rintro ⟨s, a', b'⟩ hs
  have hs_eps : (if s then (1 : ℤ) else -1) = 1 ∨ (if s then (1 : ℤ) else -1) = -1 := by
    cases s <;> simp
  have hs' : (u : ℝ) = ((if s then (1 : ℤ) else -1 : ℤ) : ℝ) *
      simplestCubicRoot₀ n ^ a' * simplestCubicRoot₂ n ^ b' := by
    cases s <;> simpa using hs
  obtain ⟨h1, h2, h3⟩ := simplestCubicOrder_unit_zpow_inj hn hs_eps hε (hs'.symm.trans hu)
  have hs_eq : s = decide (ε = 1) := by
    rcases hε with rfl | rfl <;> cases s <;> simp at h1 ⊢
  exact Prod.ext hs_eq (Prod.ext h2 h3)

/-- `ℤ`-linear independence of `Real.log (simplestCubicRoot₀ n)` and
`Real.log |simplestCubicRoot₂ n|` for `n ≥ 2`. -/
theorem log_simplestCubicRoot_int_linearIndependent {n : ℤ} (hn : 2 ≤ n)
    {a b : ℤ}
    (h : (a : ℝ) * Real.log (simplestCubicRoot₀ n) +
      (b : ℝ) * Real.log |simplestCubicRoot₂ n| = 0) :
    a = 0 ∧ b = 0 := by
  have hr0_pos : 0 < simplestCubicRoot₀ n := simplestCubicRoot₀_pos hn
  have hr2_lt : simplestCubicRoot₂ n < -1 := simplestCubicRoot₂_lt_neg_one hn
  have hr2_abs_pos : 0 < |simplestCubicRoot₂ n| := by
    rw [abs_of_neg (by linarith)]; linarith
  have hexp : simplestCubicRoot₀ n ^ a * |simplestCubicRoot₂ n| ^ b = 1 := by
    have hlog : Real.log (simplestCubicRoot₀ n ^ a * |simplestCubicRoot₂ n| ^ b) = 0 := by
      rw [Real.log_mul (zpow_ne_zero a hr0_pos.ne') (zpow_ne_zero b hr2_abs_pos.ne'),
        Real.log_zpow, Real.log_zpow]
      exact h
    rw [← Real.exp_log (mul_pos (zpow_pos hr0_pos a) (zpow_pos hr2_abs_pos b)), hlog, Real.exp_zero]
  have habs1 : |simplestCubicRoot₀ n ^ a * simplestCubicRoot₂ n ^ b| = 1 := by
    rw [abs_mul, abs_zpow, abs_zpow, abs_of_pos hr0_pos]
    exact hexp
  obtain ⟨ε, hε, hpow⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      simplestCubicRoot₀ n ^ a * simplestCubicRoot₂ n ^ b = (ε : ℝ) := by
    rcases abs_eq (zero_le_one' ℝ) |>.mp habs1 with hp | hn'
    · exact ⟨1, Or.inl rfl, by simpa using hp⟩
    · exact ⟨-1, Or.inr rfl, by simpa using hn'⟩
  have huniq := simplestCubicOrder_unit_zpow_inj hn (Or.inl rfl) hε
    (by simp [hpow] : (1 : ℤ) * simplestCubicRoot₀ n ^ a * simplestCubicRoot₂ n ^ b =
      (ε : ℤ) * simplestCubicRoot₀ n ^ (0 : ℤ) * simplestCubicRoot₂ n ^ (0 : ℤ))
  exact ⟨huniq.2.1, huniq.2.2⟩

/-- `ℚ`-linear independence of `Real.log (simplestCubicRoot₀ n)` and
`Real.log |simplestCubicRoot₂ n|` for `n ≥ 2`. -/
theorem log_simplestCubicRoot_rat_linearIndependent {n : ℤ} (hn : 2 ≤ n)
    {a b : ℚ}
    (h : (a : ℝ) * Real.log (simplestCubicRoot₀ n) +
      (b : ℝ) * Real.log |simplestCubicRoot₂ n| = 0) :
    a = 0 ∧ b = 0 := by
  let m : ℤ := (a.den * b.den : ℕ)
  have hm_pos : 0 < m := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm_pos.ne'
  let aZ : ℤ := a.num * (b.den : ℤ)
  let bZ : ℤ := b.num * (a.den : ℤ)
  have ha_rat : (a : ℚ) * (a.den : ℚ) = (a.num : ℚ) := Rat.mul_den_eq_num a
  have hb_rat : (b : ℚ) * (b.den : ℚ) = (b.num : ℚ) := Rat.mul_den_eq_num b
  have ha_eq : (aZ : ℝ) = (m : ℝ) * (a : ℝ) := by
    exact_mod_cast (by simp only [aZ, m]; push_cast; rw [← ha_rat]; ring : (aZ : ℚ) = (m : ℚ) * a)
  have hb_eq : (bZ : ℝ) = (m : ℝ) * (b : ℝ) := by
    exact_mod_cast (by simp only [bZ, m]; push_cast; rw [← hb_rat]; ring : (bZ : ℚ) = (m : ℚ) * b)
  have hZ : (aZ : ℝ) * Real.log (simplestCubicRoot₀ n) +
      (bZ : ℝ) * Real.log |simplestCubicRoot₂ n| = 0 := by
    rw [ha_eq, hb_eq]
    linear_combination (m : ℝ) * h
  obtain ⟨haZ0, hbZ0⟩ := log_simplestCubicRoot_int_linearIndependent hn hZ
  have ha0 : (a : ℝ) = 0 :=
    (mul_eq_zero.mp (by rw [← ha_eq, haZ0, Int.cast_zero] : (m : ℝ) * (a : ℝ) = 0)).resolve_left
      hm_ne
  have hb0 : (b : ℝ) = 0 :=
    (mul_eq_zero.mp (by rw [← hb_eq, hbZ0, Int.cast_zero] : (m : ℝ) * (b : ℝ) = 0)).resolve_left
      hm_ne
  exact ⟨Rat.cast_injective (ha0.trans Rat.cast_zero.symm),
    Rat.cast_injective (hb0.trans Rat.cast_zero.symm)⟩

end PaperLib.NumberField

end
