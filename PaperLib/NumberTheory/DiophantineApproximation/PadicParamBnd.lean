module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.NumberTheory.DiophantineApproximation.LaurentLattice

import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.NumberTheory.DiophantineApproximation.LaurentMomentBounds

/-!
# Explicit Parameter Choices and Analytic Closure for Two $p$-Adic Logarithms

Concrete integer step and slope parameters `(M, q)` for both the odd-prime ($p \ge 3$) trapezoid
and $2$-adic ($p = 2$) lifted-triangle interpolation determinants in the Bugeaud–Laurent method for
two $p$-adic logarithms over $\mathbb{Q}$, together with real-analytic closure bounds proved under
standard Lean axioms.

## Main declarations

- `NumberTheory.DiophantineApproximation.PadicParamBnd.oddPrimeStepM`,
  `NumberTheory.DiophantineApproximation.PadicParamBnd.oddPrimeSlopeQ`,
  `NumberTheory.DiophantineApproximation.PadicParamBnd.evenPrimeStepM`, and
  `NumberTheory.DiophantineApproximation.PadicParamBnd.evenPrimeSlopeQ`: step and slope defs.
- `NumberTheory.DiophantineApproximation.PadicParamBnd.oddPrime_step_bounds`,
  `NumberTheory.DiophantineApproximation.PadicParamBnd.oddPrime_c_bounds`,
  `NumberTheory.DiophantineApproximation.PadicParamBnd.oddPrime_step_and_c_bounds`,
  `NumberTheory.DiophantineApproximation.PadicParamBnd.oddPrime_BD_nonpos`,
  `NumberTheory.DiophantineApproximation.PadicParamBnd.oddPrime_main_lt_keff`, and
  `NumberTheory.DiophantineApproximation.PadicParamBnd.oddPrime_liouville_lt`: odd-prime closure.
- `NumberTheory.DiophantineApproximation.PadicParamBnd.ten_div_log_two_gt_fourteen`,
  `NumberTheory.DiophantineApproximation.PadicParamBnd.evenPrime_step_and_n_bounds`,
  `NumberTheory.DiophantineApproximation.PadicParamBnd.evenPrime_lt_T`,
  `NumberTheory.DiophantineApproximation.PadicParamBnd.evenPrime_BD_nonpos`,
  `NumberTheory.DiophantineApproximation.PadicParamBnd.evenPrime_main_lt_keff`,
  `NumberTheory.DiophantineApproximation.PadicParamBnd.evenPrime_clamped_lt_keff`, and
  `NumberTheory.DiophantineApproximation.PadicParamBnd.evenPrime_liouville_lt`: $2$-adic closure.
- `NumberTheory.DiophantineApproximation.PadicParamBnd.keff_neg_of_three_le_c` and
  `NumberTheory.DiophantineApproximation.PadicParamBnd.double_evenPrimeSlopeQ_card_gt`.
-/

@[expose] public section

open Finset

namespace NumberTheory.DiophantineApproximation.PadicParamBnd

private theorem nat_floor_eq {x : ℝ} {n : ℕ} (h1 : (n : ℝ) ≤ x) (h2 : x < (n : ℝ) + 1) :
    ⌊x⌋₊ = n :=
  (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) h1)).mpr ⟨h1, h2⟩

/-! ### Concrete Integer Parameter Definitions and Ground Evaluations -/

/-- Concrete integer $Y$-degree half-width for the odd-prime ($p \ge 3$) trapezoid determinant. -/
noncomputable def oddPrimeStepM (H : ℝ) : ℕ := ⌊(5 / 4 : ℝ) * H + 1 / 2⌋₊

/-- Defining formula for `oddPrimeStepM`. -/
theorem oddPrimeStepM_def (H : ℝ) : oddPrimeStepM H = ⌊(5 / 4 : ℝ) * H + 1 / 2⌋₊ := rfl

/-- Ground evaluation `oddPrimeStepM 10 = 13` at $H = 10$. -/
@[scoped simp]
theorem oddPrimeStepM_ten : oddPrimeStepM 10 = 13 := nat_floor_eq (by norm_num) (by norm_num)

/-- Ground evaluation `oddPrimeStepM 12 = 15` at $H = 12$. -/
@[scoped simp]
theorem oddPrimeStepM_twelve : oddPrimeStepM 12 = 15 := nat_floor_eq (by norm_num) (by norm_num)

/-- Concrete integer $X$-degree slope for the odd-prime ($p \ge 3$) trapezoid determinant. -/
noncomputable def oddPrimeSlopeQ (A : ℝ) : ℕ := ⌊14 * A + 1 / 2⌋₊

/-- Defining formula for `oddPrimeSlopeQ`. -/
theorem oddPrimeSlopeQ_def (A : ℝ) : oddPrimeSlopeQ A = ⌊14 * A + 1 / 2⌋₊ := rfl

/-- Ground evaluation `oddPrimeSlopeQ 1 = 14` at $A = 1$. -/
@[scoped simp]
theorem oddPrimeSlopeQ_one : oddPrimeSlopeQ 1 = 14 := nat_floor_eq (by norm_num) (by norm_num)

/-- Ground evaluation `oddPrimeSlopeQ 2 = 28` at $A = 2$. -/
@[scoped simp]
theorem oddPrimeSlopeQ_two : oddPrimeSlopeQ 2 = 28 := nat_floor_eq (by norm_num) (by norm_num)

/-- Concrete integer $Y$-degree half-width for the $2$-adic lifted-triangle determinant. -/
noncomputable def evenPrimeStepM (H : ℝ) : ℕ := ⌊(3 / 5 : ℝ) * H + 1 / 2⌋₊

/-- Defining formula for `evenPrimeStepM`. -/
theorem evenPrimeStepM_def (H : ℝ) : evenPrimeStepM H = ⌊(3 / 5 : ℝ) * H + 1 / 2⌋₊ := rfl

/-- Ground evaluation `evenPrimeStepM 14 = 8` at $H = 14$. -/
@[scoped simp]
theorem evenPrimeStepM_fourteen : evenPrimeStepM 14 = 8 := nat_floor_eq (by norm_num) (by norm_num)

/-- Ground evaluation `evenPrimeStepM 15 = 9` at $H = 15$. -/
@[scoped simp]
theorem evenPrimeStepM_fifteen : evenPrimeStepM 15 = 9 := nat_floor_eq (by norm_num) (by norm_num)

/-- Concrete integer $X$-degree slope for the $2$-adic lifted-triangle determinant. -/
noncomputable def evenPrimeSlopeQ (Ap : ℝ) : ℕ := ⌊28 * Ap + 1 / 2⌋₊

/-- Defining formula for `evenPrimeSlopeQ`. -/
theorem evenPrimeSlopeQ_def (Ap : ℝ) : evenPrimeSlopeQ Ap = ⌊28 * Ap + 1 / 2⌋₊ := rfl

/-- Concrete ground evaluation `evenPrimeSlopeQ 1 = 28` at $A' = 1$. -/
@[scoped simp]
theorem evenPrimeSlopeQ_one : evenPrimeSlopeQ 1 = 28 := nat_floor_eq (by norm_num) (by norm_num)

/-- Concrete ground evaluation `evenPrimeSlopeQ 2 = 56` at $A' = 2$. -/
@[scoped simp]
theorem evenPrimeSlopeQ_two : evenPrimeSlopeQ 2 = 56 := nat_floor_eq (by norm_num) (by norm_num)

/-! ### Private Elementary Real-Analytic, Polynomial, and Combinatorial Helpers -/

private noncomputable def poly21 (c00 c01 c10 c11 c20 c21 x y : ℝ) : ℝ :=
  c00 + c01 * y + (c10 + c11 * y) * x + (c20 + c21 * y) * x ^ 2

private theorem poly21_nonneg {x y val : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (c00 c01 c10 c11 c20 c21 : ℝ) (heq : val = poly21 c00 c01 c10 c11 c20 c21 x y)
    (h00 : 0 ≤ c00 := by norm_num) (h01 : 0 ≤ c01 := by norm_num)
    (h10 : 0 ≤ c10 := by norm_num) (h11 : 0 ≤ c11 := by norm_num)
    (h20 : 0 ≤ c20 := by norm_num) (h21 : 0 ≤ c21 := by norm_num) : 0 ≤ val := by
  rw [heq]
  dsimp only [poly21]
  positivity

private noncomputable def poly42
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 c30 c31 c32 c40 c41 c42 x y : ℝ) : ℝ :=
  c00 + c01 * y + c02 * y ^ 2 + (c10 + c11 * y + c12 * y ^ 2) * x +
    (c20 + c21 * y + c22 * y ^ 2) * x ^ 2 + (c30 + c31 * y + c32 * y ^ 2) * x ^ 3 +
    (c40 + c41 * y + c42 * y ^ 2) * x ^ 4

private theorem poly42_pos {x y val : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 c30 c31 c32 c40 c41 c42 : ℝ)
    (heq : val = poly42 c00 c01 c02 c10 c11 c12 c20 c21 c22 c30 c31 c32 c40 c41 c42 x y)
    (h00 : 0 < c00 := by norm_num) (h01 : 0 ≤ c01 := by norm_num) (h02 : 0 ≤ c02 := by norm_num)
    (h10 : 0 ≤ c10 := by norm_num) (h11 : 0 ≤ c11 := by norm_num) (h12 : 0 ≤ c12 := by norm_num)
    (h20 : 0 ≤ c20 := by norm_num) (h21 : 0 ≤ c21 := by norm_num) (h22 : 0 ≤ c22 := by norm_num)
    (h30 : 0 ≤ c30 := by norm_num) (h31 : 0 ≤ c31 := by norm_num) (h32 : 0 ≤ c32 := by norm_num)
    (h40 : 0 ≤ c40 := by norm_num) (h41 : 0 ≤ c41 := by norm_num) (h42 : 0 ≤ c42 := by norm_num) :
    0 < val := by
  rw [heq]
  dsimp only [poly42]
  positivity

private theorem log_ub_via_pow23 {x : ℝ} (hx : 0 < x) (a b : ℤ) :
    Real.log x ≤ (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 +
      x / ((2 : ℝ) ^ a * (3 : ℝ) ^ b) - 1 := by
  have hr : 0 < (2 : ℝ) ^ a * (3 : ℝ) ^ b := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hx hr)
  rw [Real.log_div hx.ne' hr.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_zpow, Real.log_zpow] at h
  linarith only [h]

private theorem card_liftedTriSet_zero_real (M q N : ℕ)
    (hN : N = (LaurentZero.liftedTriSet M q 0).card) :
    (N : ℝ) = (q : ℝ) * (M : ℝ) ^ 2 + 2 * (M : ℝ) + 1 := by
  subst hN
  have hc := LaurentZero.card_liftedTriSet M q 0
  simp only [zero_add, mul_one] at hc
  exact_mod_cast hc

private theorem six_mul_sum_fst_liftedTriSet_real (M q c₀ : ℕ) (sk : ℝ)
    (hsk : sk = ∑ u ∈ LaurentZero.liftedTriSet M q c₀, (u.1 : ℝ)) :
    6 * sk = (q : ℝ) ^ 2 * (2 * (M : ℝ) ^ 3 + (M : ℝ)) + 6 * (q : ℝ) * (c₀ : ℝ) * (M : ℝ) ^ 2 +
      3 * (2 * (M : ℝ) + 1) * (c₀ : ℝ) ^ 2 +
      3 * ((q : ℝ) * (M : ℝ) ^ 2 + (2 * (M : ℝ) + 1) * (c₀ : ℝ)) := by
  subst hsk
  have h1 := LaurentZero.two_mul_sum_fst_liftedTriSet M q c₀
  rw [Finset.sum_add_distrib] at h1
  have h1r : 2 * ∑ u ∈ LaurentZero.liftedTriSet M q c₀, (u.1 : ℝ) =
      (∑ l ∈ Finset.range (2 * M + 1), (LaurentZero.liftedTriDeg M q c₀ l : ℝ) ^ 2) +
        (∑ l ∈ Finset.range (2 * M + 1), (LaurentZero.liftedTriDeg M q c₀ l : ℝ)) := by
    exact_mod_cast h1
  have h2r : 3 * ∑ l ∈ Finset.range (2 * M + 1), (LaurentZero.liftedTriDeg M q c₀ l : ℝ) ^ 2 =
      (q : ℝ) ^ 2 * (2 * (M : ℝ) ^ 3 + (M : ℝ)) + 6 * (q : ℝ) * (c₀ : ℝ) * (M : ℝ) ^ 2 +
        3 * (2 * (M : ℝ) + 1) * (c₀ : ℝ) ^ 2 := by
    exact_mod_cast LaurentZero.three_mul_sum_liftedTriDeg_sq M q c₀
  have h3r : ∑ l ∈ Finset.range (2 * M + 1), (LaurentZero.liftedTriDeg M q c₀ l : ℝ) =
      (q : ℝ) * (M : ℝ) ^ 2 + (2 * (M : ℝ) + 1) * (c₀ : ℝ) := by
    exact_mod_cast LaurentZero.sum_liftedTriDeg M q c₀
  linarith only [h1r, h2r, h3r]

private theorem nat_div_two_cases (n : ℕ) :
    ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 ∨ ((n / 2 : ℕ) : ℝ) = ((n : ℝ) - 1) / 2 := by
  rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h0 | h1
  · have h2 : 2 * (n / 2) = n := by omega
    exact Or.inl (by linarith only [show (2 : ℝ) * ((n / 2 : ℕ) : ℝ) = (n : ℝ) from mod_cast h2])
  · have h2 : 2 * (n / 2) + 1 = n := by omega
    exact Or.inr
      (by linarith only [show (2 : ℝ) * ((n / 2 : ℕ) : ℝ) + 1 = (n : ℝ) from mod_cast h2])

private theorem nat_div_two_bounds (n : ℕ) :
    ((n : ℝ) - 1) / 2 ≤ ((n / 2 : ℕ) : ℝ) ∧ ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
  rcases nat_div_two_cases n with h | h
  · exact ⟨by linarith only [h], by linarith only [h]⟩
  · exact ⟨by linarith only [h], by linarith only [h]⟩

private theorem sum_le_prod_add_one {u₁ u₂ : ℝ} (hu₁ : 1 ≤ u₁) (hu₂ : 1 ≤ u₂) :
    u₁ + u₂ ≤ u₁ * u₂ + 1 := by
  nlinarith only [mul_nonneg (by linarith only [hu₁] : 0 ≤ u₁ - 1)
    (by linarith only [hu₂] : 0 ≤ u₂ - 1)]

private theorem min_le_prod {u₁ u₂ : ℝ} (hu₁ : 1 ≤ u₁) (hu₂ : 1 ≤ u₂) :
    min u₁ u₂ ≤ u₁ * u₂ := by
  linarith only [min_le_left u₁ u₂, mul_le_mul_of_nonneg_left hu₂ (by linarith only [hu₁])]

private theorem min_le_mul_d {d : ℕ} (hd : 1 ≤ d) {u₁ u₂ A : ℝ}
    (hu₁ : 1 ≤ u₁) (hu₂ : 1 ≤ u₂) (hA : A = (d : ℝ) * u₁ * u₂) : min u₁ u₂ ≤ A := by
  have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [hA, mul_assoc]
  nlinarith only [min_le_prod hu₁ hu₂, mul_le_mul_of_nonneg_right hd_r
    (mul_nonneg (by linarith only [hu₁]) (by linarith only [hu₂]))]

private theorem ite_max_nonneg (d : ℕ) {u₁ u₂ : ℝ} (hu₁ : 1 ≤ u₁) :
    0 ≤ (if d = 1 then 0 else (d : ℝ) * max u₁ u₂ / 2) := by
  split_ifs
  · norm_num
  · have : 0 ≤ max u₁ u₂ := le_trans (by linarith only [hu₁]) (le_max_left u₁ u₂)
    positivity

private theorem max_le_prod {u₁ u₂ : ℝ} (hu₁ : 1 ≤ u₁) (hu₂ : 1 ≤ u₂) :
    max u₁ u₂ ≤ u₁ * u₂ :=
  max_le (by nlinarith only [hu₁, hu₂]) (by nlinarith only [hu₁, hu₂])

private theorem sqrt_d_lin_le {d n : ℕ} (hd : 1 ≤ d) {u₁ u₂ A q M c : ℝ}
    (hu₁ : 1 ≤ u₁) (hu₂ : 1 ≤ u₂) (hA : A = (d : ℝ) * u₁ * u₂)
    (hq : 0 ≤ q) (hM : 0 ≤ M) (hc : 0 ≤ c) (h : (n : ℝ) + 1 ≤ c ^ 2 * (q * M ^ 2)) :
    Real.sqrt (((d * n : ℕ) : ℝ) + 1) * Real.sqrt (u₁ * u₂) ≤
      c * (Real.sqrt q * M * Real.sqrt A) := by
  have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 : Real.sqrt (((d * n : ℕ) : ℝ) + 1) * Real.sqrt (u₁ * u₂) ≤
      Real.sqrt ((n : ℝ) + 1) * Real.sqrt A := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [Nat.cast_mul, hA]
    nlinarith only [mul_le_mul_of_nonneg_left hd_r
      (mul_nonneg (by linarith only [hu₁]) (by linarith only [hu₂]))]
  have h2 : Real.sqrt ((n : ℝ) + 1) ≤ c * (Real.sqrt q * M) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt hq]
    exact h
  linarith only [h1, mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg A),
    show c * (Real.sqrt q * M) * Real.sqrt A = c * (Real.sqrt q * M * Real.sqrt A) by ring]

private theorem nlog2n_le {N q M cN c2 cl : ℝ} (hq0 : 0 ≤ q) (hy_pos : 0 < q * M)
    (h2N_ge1 : 1 ≤ 2 * N) (hN_ub : N ≤ cN * (q * M ^ 2)) (hc2_pos : 0 < c2)
    (hc2 : 2 * cN ≤ c2 * q) (hlog : Real.log c2 + 2 * Real.log (q * M) ≤ cl * (q * M)) :
    N * Real.log (2 * N) ≤ (cN * cl) * (q ^ 2 * M ^ 3) := by
  have h2N_y : 2 * N ≤ c2 * (q * M) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hc2 (mul_nonneg hq0 (sq_nonneg M))
    linarith only [hN_ub, hm, show c2 * q * (q * M ^ 2) = c2 * (q * M) ^ 2 by ring]
  have hlog2N : Real.log (2 * N) ≤ cl * (q * M) := by
    have hl1 := Real.log_le_log (by linarith only [h2N_ge1]) h2N_y
    rw [Real.log_mul hc2_pos.ne' (pow_pos hy_pos 2).ne', Real.log_pow, Nat.cast_ofNat] at hl1
    linarith only [hl1, hlog]
  have hm := mul_le_mul hN_ub hlog2N (Real.log_nonneg h2N_ge1)
    (by linarith only [h2N_ge1, hN_ub] : 0 ≤ cN * (q * M ^ 2))
  linarith only [hm, show (cN * (q * M ^ 2)) * (cl * (q * M)) = (cN * cl) * (q ^ 2 * M ^ 3) by ring]

private theorem scale_sqrt_A_le {k c q M A : ℝ} (h : k ≤ c * (Real.sqrt q * M)) :
    k * Real.sqrt A ≤ c * (Real.sqrt q * M * Real.sqrt A) := by
  nlinarith only [mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg A)]

private theorem scale_A_le {k c s q M A : ℝ} (hk0 : 0 ≤ k) (hA : 0 ≤ A)
    (hsqA : Real.sqrt A ≤ s * Real.sqrt q) (hk : k * s ≤ c * M) :
    k * A ≤ c * (Real.sqrt q * M * Real.sqrt A) := by
  have h1 : k * Real.sqrt A ≤ c * (Real.sqrt q * M) := by
    nlinarith only [mul_le_mul_of_nonneg_left hsqA hk0,
      mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg q)]
  have hm3 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg A)
  have hAsq : k * (Real.sqrt A * Real.sqrt A) = k * A := by rw [Real.mul_self_sqrt hA]
  nlinarith only [hm3, hAsq]

private theorem amgm_sqrt_two_mul {L₂ sr2 A lam : ℝ} (hL₂ : 0 ≤ L₂) (hsr2 : 0 ≤ sr2)
    (hA : 0 < A) (hlam : 0 < lam) :
    2 * Real.sqrt (2 * L₂ * sr2) ≤ 2 * lam * L₂ * A + sr2 / (lam * A) := by
  set X : ℝ := 2 * lam * L₂ * A
  set Y : ℝ := sr2 / (lam * A)
  have hXY_nn : 0 ≤ X + Y := by positivity
  have hsq_eq : (2 * Real.sqrt (2 * L₂ * sr2)) ^ 2 = 4 * X * Y := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    dsimp only [X, Y]
    field_simp
    ring
  have hsq_le : (2 * Real.sqrt (2 * L₂ * sr2)) ^ 2 ≤ (X + Y) ^ 2 := by
    rw [hsq_eq]
    nlinarith only [sq_nonneg (X - Y)]
  by_contra hlt
  push Not at hlt
  linarith only [hsq_le, pow_lt_pow_left₀ hlt hXY_nn (by norm_num : 2 ≠ 0)]

private theorem pos_of_secant_sub_nonneg {t₀ t₁ t f₀ f₁ f : ℝ}
    (ht_lt : t₀ < t₁) (ht₀ : t₀ ≤ t) (ht₁ : t ≤ t₁) (hf₀ : 0 < f₀) (hf₁ : 0 < f₁)
    (hsec : 0 ≤ (t₁ - t₀) * f - ((t₁ - t) * f₀ + (t - t₀) * f₁)) : 0 < f := by
  have hdiff_pos : 0 < t₁ - t₀ := by linarith only [ht_lt]
  have hnn1 : 0 ≤ t - t₀ := by linarith only [ht₀]
  have hcomb_pos : 0 < (t₁ - t) * f₀ + (t - t₀) * f₁ := by
    rcases eq_or_lt_of_le hnn1 with h0 | h0
    · have hm : 0 < (t₁ - t) * f₀ := mul_pos (by linarith only [hdiff_pos, h0]) hf₀
      have hz : (t - t₀) * f₁ = 0 := by rw [← h0, zero_mul]
      linarith only [hm, hz]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith only [ht₁]) hf₀.le) (mul_pos h0 hf₁)
  exact (mul_pos_iff_of_pos_left hdiff_pos).mp (by linarith only [hsec, hcomb_pos])

/-! ### Odd-Prime ($p \ge 3$) Parameter Ranges and Radius Helpers -/

private theorem oddPrime_basic_ranges {d : ℕ} (hd : 1 ≤ d) {H u₁ u₂ A : ℝ}
    (hH : 10 ≤ H) (hu₁ : 1 ≤ u₁) (hu₂ : 1 ≤ u₂) (hA : A = (d : ℝ) * u₁ * u₂)
    (M q : ℕ) (hM : M = oddPrimeStepM H) (hq : q = oddPrimeSlopeQ A) :
    13 ≤ M ∧ 14 ≤ q ∧ (d : ℝ) ≤ A ∧
      ((4 / 5 : ℝ) * ((M : ℝ) - 1 / 2) ≤ H ∧ H ≤ (4 / 5 : ℝ) * ((M : ℝ) + 1 / 2)) ∧
      (((q : ℝ) - 1 / 2) / 14 ≤ A ∧ A ≤ ((q : ℝ) + 1 / 2) / 14) := by
  subst hM hq
  have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hu_prod : 1 ≤ u₁ * u₂ := by nlinarith only [hu₁, hu₂]
  have hA_ge_d : (d : ℝ) ≤ A := by
    rw [hA, mul_assoc]
    nlinarith only [mul_le_mul_of_nonneg_left hu_prod (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))]
  have hA_ge1 : 1 ≤ A := hd_r.trans hA_ge_d
  have hM13 : 13 ≤ oddPrimeStepM H :=
    (Nat.le_floor_iff (by linarith only [hH])).mpr (by linarith only [hH])
  have hq14 : 14 ≤ oddPrimeSlopeQ A :=
    (Nat.le_floor_iff (by linarith only [hA_ge1])).mpr (by linarith only [hA_ge1])
  have hM_le : (oddPrimeStepM H : ℝ) ≤ (5 / 4 : ℝ) * H + 1 / 2 :=
    Nat.floor_le (by linarith only [hH])
  have hM_gt : (5 / 4 : ℝ) * H + 1 / 2 < (oddPrimeStepM H : ℝ) + 1 := Nat.lt_floor_add_one _
  have hq_le : (oddPrimeSlopeQ A : ℝ) ≤ 14 * A + 1 / 2 := Nat.floor_le (by linarith only [hA_ge1])
  have hq_gt : 14 * A + 1 / 2 < (oddPrimeSlopeQ A : ℝ) + 1 := Nat.lt_floor_add_one _
  exact ⟨hM13, hq14, hA_ge_d,
    ⟨by linarith only [hM_le], by linarith only [hM_gt]⟩,
    ⟨by linarith only [hq_le], by linarith only [hq_gt]⟩⟩

private theorem oddPrime_R_le_general {d : ℕ} (hd : 1 ≤ d) {H u₁ u₂ A : ℝ}
    (hH : 10 ≤ H) (hu₁ : 1 ≤ u₁) (hu₂ : 1 ≤ u₂) (hA : A = (d : ℝ) * u₁ * u₂) :
    let ch : ℝ := if d = 1 then 0 else (d : ℝ) * max u₁ u₂ / 2
    let M : ℕ := oddPrimeStepM H
    let q : ℕ := oddPrimeSlopeQ A
    let T₁ : ℝ := (Real.sqrt (((d * M : ℕ) : ℝ) + 1) + 1 / 2) * Real.sqrt (u₁ * u₂) + ch
    let c₀ : ℕ := (q * M) / 2
    let L_req2 : ℕ := q * M ^ 2 + 2 * M * c₀
    let T₂ : ℝ := (Real.sqrt (((d * L_req2 : ℕ) : ℝ) + 1) + 1 / 2) * Real.sqrt (u₁ * u₂) + ch
    T₁ + T₂ + (u₁ + u₂) / 2 + ch ≤
      (15328 / 10000 : ℝ) * (Real.sqrt (q : ℝ) * (M : ℝ) * Real.sqrt A) := by
  intro ch M q T₁ c₀ L_req2 T₂
  obtain ⟨hM13, hq14, hA_ge_d, _, _, hA_hi⟩ := oddPrime_basic_ranges hd hH hu₁ hu₂ hA M q rfl rfl
  have hq28_of_d2 : 2 ≤ d → 28 ≤ q := fun hd2 ↦ by
    have hd2_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    exact (Nat.le_floor_iff (by linarith only [hd2_r, hA_ge_d])).mpr
      (by linarith only [hd2_r, hA_ge_d])
  have hc₀ : (c₀ : ℝ) ≤ (q : ℝ) * (M : ℝ) / 2 := by
    simpa only [Nat.cast_mul] using (nat_div_two_bounds (q * M)).2
  have hLr_r : (L_req2 : ℝ) = (q : ℝ) * (M : ℝ) ^ 2 + 2 * (M : ℝ) * (c₀ : ℝ) := by
    dsimp only [L_req2]
    push_cast
    ring
  clear_value M q c₀ L_req2
  have hM_r : (13 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM13
  have hq_r : (14 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq14
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith only [hq_r]
  have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hA_ge1 : 1 ≤ A := hd_r.trans hA_ge_d
  have hA_pos : 0 < A := by linarith only [hA_ge1]
  have hA_le_q : A ≤ (29 / 392 : ℝ) * (q : ℝ) := by linarith only [hA_hi, hq_r]
  have hM2a : 13 * (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith only [hM_r]
  have hM2b : (169 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith only [hM_r]
  have hqM2_lo : (14 * 169 : ℝ) ≤ (q : ℝ) * (M : ℝ) ^ 2 :=
    mul_le_mul hq_r hM2b (by norm_num) (by positivity)
  have hL_le : (L_req2 : ℝ) ≤ 2 * (q : ℝ) * (M : ℝ) ^ 2 := by
    nlinarith only [hLr_r, mul_le_mul_of_nonneg_left hc₀ (by positivity : (0 : ℝ) ≤ 2 * (M : ℝ))]
  have hs2 := sqrt_d_lin_le (n := L_req2) hd hu₁ hu₂ hA hq_pos.le (by positivity : 0 ≤ (M : ℝ))
    (by norm_num : (0 : ℝ) ≤ 14144 / 10000) (by linarith only [hL_le, hqM2_lo])
  have hsqA_le : Real.sqrt A ≤ (2721 / 10000 : ℝ) * Real.sqrt (q : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hq_pos.le]
    linarith only [hA_le_q, hq_pos]
  have h1_sqA : (1 : ℝ) ≤ Real.sqrt A :=
    (Real.le_sqrt zero_le_one hA_pos.le).mpr (by linarith only [hA_ge1])
  have hpos_f : 0 ≤ Real.sqrt (q : ℝ) * (M : ℝ) * Real.sqrt A := by positivity
  by_cases hd1 : d = 1
  · have hs1 := sqrt_d_lin_le (n := M) hd hu₁ hu₂ hA hq_pos.le (by positivity : 0 ≤ (M : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 13)
      (by linarith only [hM2a, hM2b, mul_le_mul_of_nonneg_right hq_r (sq_nonneg (M : ℝ))])
    have hch0 : ch = 0 := by simp [ch, hd1]
    have hA_eq : A = u₁ * u₂ := by simp [hA, hd1]
    have hsum_u : (u₁ + u₂) / 2 ≤ A / 2 + 1 / 2 := by
      linarith only [sum_le_prod_add_one hu₁ hu₂, hA_eq]
    have hsq14 : (374 / 100 : ℝ) ≤ Real.sqrt (q : ℝ) :=
      (Real.le_sqrt (by norm_num) hq_pos.le).mpr (by linarith only [hq_r])
    have hrem1 := scale_sqrt_A_le (q := (q : ℝ)) (M := (M : ℝ)) (A := A)
      (k := 3 / 2) (c := 309 / 10000)
      (by linarith only [mul_le_mul hsq14 hM_r (by norm_num) (Real.sqrt_nonneg _)])
    have hrem2 := scale_A_le (k := 1 / 2) (c := 105 / 10000) (M := (M : ℝ))
      (by norm_num) hA_pos.le hsqA_le (by linarith only [hM_r])
    have hR_rew : T₁ + T₂ + (u₁ + u₂) / 2 + ch =
        Real.sqrt (((d * M : ℕ) : ℝ) + 1) * Real.sqrt (u₁ * u₂) +
          Real.sqrt (((d * L_req2 : ℕ) : ℝ) + 1) * Real.sqrt (u₁ * u₂) +
          Real.sqrt A + (u₁ + u₂) / 2 := by
      dsimp only [T₁, T₂]
      rw [hch0, ← hA_eq]
      ring
    linarith only [hR_rew, hs1, hs2, hsum_u, h1_sqA, hrem1, hrem2, hpos_f]
  · have hd2 : 2 ≤ d := by omega
    have hd2_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    have hq28_r : (28 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq28_of_d2 hd2
    have hch_le : ch ≤ A / 2 := by
      dsimp only [ch]
      rw [ite_eq_right_iff.mpr fun h ↦ (hd1 h).elim, hA]
      nlinarith only [mul_le_mul_of_nonneg_left (max_le_prod hu₁ hu₂)
        (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))]
    have hu_le : u₁ * u₂ ≤ A / 2 := by
      rw [hA]
      nlinarith only [mul_le_mul_of_nonneg_left hd2_r (by positivity : 0 ≤ u₁ * u₂)]
    have hsq_u : Real.sqrt (u₁ * u₂) ≤ Real.sqrt A :=
      Real.sqrt_le_sqrt (by linarith only [hu_le, hA_pos])
    have hsum_u : (u₁ + u₂) / 2 ≤ A / 4 + 1 / 2 := by
      linarith only [sum_le_prod_add_one hu₁ hu₂, hu_le]
    have hs1_28 := sqrt_d_lin_le (n := M) hd hu₁ hu₂ hA hq_pos.le (by positivity : 0 ≤ (M : ℝ))
      (by norm_num : (0 : ℝ) ≤ 544 / 10000)
      (by linarith only [hM2a, hM2b, mul_le_mul_of_nonneg_right hq28_r (sq_nonneg (M : ℝ))])
    have hsq28 : (529 / 100 : ℝ) ≤ Real.sqrt (q : ℝ) :=
      (Real.le_sqrt (by norm_num) hq_pos.le).mpr (by linarith only [hq28_r])
    have htail1 := scale_sqrt_A_le (q := (q : ℝ)) (M := (M : ℝ)) (A := A)
      (k := 3 / 2) (c := 220 / 10000)
      (by linarith only [mul_le_mul hsq28 hM_r (by norm_num) (Real.sqrt_nonneg _)])
    have htail2 := scale_A_le (k := 7 / 4) (c := 367 / 10000) (M := (M : ℝ))
      (by norm_num) hA_pos.le hsqA_le (by linarith only [hM_r])
    have hR_le : T₁ + T₂ + (u₁ + u₂) / 2 + ch ≤
        Real.sqrt (((d * M : ℕ) : ℝ) + 1) * Real.sqrt (u₁ * u₂) +
          Real.sqrt (((d * L_req2 : ℕ) : ℝ) + 1) * Real.sqrt (u₁ * u₂) +
          (3 / 2 : ℝ) * Real.sqrt A + (7 / 4 : ℝ) * A := by
      dsimp only [T₁, T₂]
      linarith only [hsq_u, h1_sqA, hsum_u, hch_le]
    linarith only [hR_le, hs1_28, hs2, htail1, htail2, hpos_f]

/-! ### Public Odd-Prime ($p \ge 3$) Closure Theorems -/

/-- Lower bounds $13 \le M$, $14 \le q$, and $1 \le c_0$ on the odd-prime step, slope, and
trapezoid base-width parameters whenever $1 \le d$, $10 \le H$, and $1 \le u_1, u_2$. -/
theorem oddPrime_step_bounds {d : ℕ} (hd : 1 ≤ d) {H u₁ u₂ A : ℝ}
    (hH : 10 ≤ H) (hu₁ : 1 ≤ u₁) (hu₂ : 1 ≤ u₂) (hA : A = (d : ℝ) * u₁ * u₂) :
    let M : ℕ := oddPrimeStepM H
    let q : ℕ := oddPrimeSlopeQ A
    let c₀ : ℕ := (q * M) / 2
    13 ≤ M ∧ 14 ≤ q ∧ 1 ≤ c₀ := by
  obtain ⟨hM, hq, _⟩ := oddPrime_basic_ranges hd hH hu₁ hu₂ hA _ _ rfl rfl
  have hprod : 182 ≤ oddPrimeSlopeQ A * oddPrimeStepM H := Nat.mul_le_mul hq hM
  exact ⟨hM, hq, by omega⟩

/-- Schwarz exponent bounds $\tfrac{1}{3} \le c \le 1$ for the odd-prime trapezoid parameter
system whenever $1 \le d$, $10 \le H$, and $1 \le u_1, u_2$. -/
theorem oddPrime_c_bounds {d : ℕ} (hd : 1 ≤ d) {H u₁ u₂ A : ℝ}
    (hH : 10 ≤ H) (hu₁ : 1 ≤ u₁) (hu₂ : 1 ≤ u₂) (hA : A = (d : ℝ) * u₁ * u₂) :
    let M : ℕ := oddPrimeStepM H
    let q : ℕ := oddPrimeSlopeQ A
    let c₀ : ℕ := (q * M) / 2
    let N : ℕ := (LaurentZero.liftedTriSet M q c₀).card
    let c : ℝ := (24 * H ^ 2 * A - H - min u₁ u₂) / (N : ℝ)
    1 / 3 ≤ c ∧ c ≤ 1 := by
  intro M q c₀ N c
  obtain ⟨hM13, hq14, _, ⟨hH_lo, hH_hi⟩, ⟨hA_lo, hA_hi⟩⟩ :=
    oddPrime_basic_ranges hd hH hu₁ hu₂ hA M q rfl rfl
  have ⟨hc0_lo, hc0_hi⟩ : ((q : ℝ) * (M : ℝ) - 1) / 2 ≤ (c₀ : ℝ) ∧
      (c₀ : ℝ) ≤ (q : ℝ) * (M : ℝ) / 2 := by
    simpa only [Nat.cast_mul] using nat_div_two_bounds (q * M)
  have hN_eq : (N : ℝ) = (q : ℝ) * (M : ℝ) ^ 2 + (2 * (M : ℝ) + 1) * ((c₀ : ℝ) + 1) := by
    exact_mod_cast LaurentZero.card_liftedTriSet M q c₀
  dsimp only [c]
  clear c
  clear_value M q c₀ N
  have hmin_le_A : min u₁ u₂ ≤ A := min_le_mul_d hd hu₁ hu₂ hA
  have hM_r : (13 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM13
  have hq_r : (14 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq14
  have hx : 0 ≤ (M : ℝ) - 13 := by linarith only [hM_r]
  have hy : 0 ≤ (q : ℝ) - 14 := by linarith only [hq_r]
  set N_lo : ℝ := (q : ℝ) * (M : ℝ) ^ 2 + (2 * (M : ℝ) + 1) * (((q : ℝ) * (M : ℝ) - 1) / 2 + 1)
  set N_hi : ℝ := (q : ℝ) * (M : ℝ) ^ 2 + (2 * (M : ℝ) + 1) * ((q : ℝ) * (M : ℝ) / 2 + 1)
  have hN_lo : N_lo ≤ (N : ℝ) := hN_eq.symm ▸
    add_le_add_right (mul_le_mul_of_nonneg_left (by linarith only [hc0_lo]) (by positivity)) _
  have hN_hi : (N : ℝ) ≤ N_hi := hN_eq.symm ▸
    add_le_add_right (mul_le_mul_of_nonneg_left (by linarith only [hc0_hi]) (by positivity)) _
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    rw [hN_eq]
    have : 0 < (c₀ : ℝ) + 1 := by nlinarith only [hc0_lo, hM_r, hq_r]
    positivity
  have hH0_nn : 0 ≤ (4 / 5 : ℝ) * ((M : ℝ) - 1 / 2) := by linarith only [hM_r]
  have hA0_nn : 0 ≤ ((q : ℝ) - 1 / 2) / 14 := by linarith only [hq_r]
  have hW_hi : 24 * H ^ 2 * A - H - min u₁ u₂ ≤
      24 * ((4 / 5 : ℝ) * ((M : ℝ) + 1 / 2)) ^ 2 * (((q : ℝ) + 1 / 2) / 14) := by
    have h1 := mul_le_mul (pow_le_pow_left₀ (by linarith only [hH]) hH_hi 2) hA_hi
      (hA0_nn.trans hA_lo) (by positivity)
    nlinarith only [h1, hH, le_min (by linarith only [hu₁] : 0 ≤ u₁) (by linarith only [hu₂])]
  have hW_lo : (24 * ((4 / 5 : ℝ) * ((M : ℝ) - 1 / 2)) ^ 2 - 1) * (((q : ℝ) - 1 / 2) / 14) -
      (4 / 5 : ℝ) * ((M : ℝ) + 1 / 2) ≤ 24 * H ^ 2 * A - H - min u₁ u₂ := by
    have hH2 : ((4 / 5 : ℝ) * ((M : ℝ) - 1 / 2)) ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ hH0_nn hH_lo 2
    have h1 := mul_le_mul
      (show 24 * ((4 / 5 : ℝ) * ((M : ℝ) - 1 / 2)) ^ 2 - 1 ≤ 24 * H ^ 2 - 1 by linarith only [hH2])
      hA_lo hA0_nn (by nlinarith only [hH])
    nlinarith only [h1, hH_hi, hmin_le_A]
  constructor
  · rw [le_div_iff₀ hN_pos]
    have hpos : 0 ≤ 3 * ((24 * ((4 / 5 : ℝ) * ((M : ℝ) - 1 / 2)) ^ 2 - 1) *
        (((q : ℝ) - 1 / 2) / 14) - (4 / 5 : ℝ) * ((M : ℝ) + 1 / 2)) - N_hi := by
      refine poly21_nonneg hx hy (288059 / 140) (1187 / 7) (13001 / 35) (417 / 14)
        (2876 / 175) (226 / 175) ?_
      dsimp only [N_hi, poly21]
      ring
    linarith only [hW_lo, hN_hi, hpos]
  · rw [div_le_one hN_pos]
    have hpos : 0 ≤ N_lo -
        24 * ((4 / 5 : ℝ) * ((M : ℝ) + 1 / 2)) ^ 2 * (((q : ℝ) + 1 / 2) / 14) := by
      refine poly21_nonneg hx hy (678007 / 350) (50591 / 350) (53632 / 175) (8007 / 350)
        (2116 / 175) (158 / 175) ?_
      dsimp only [N_lo, poly21]
      ring
    linarith only [hW_hi, hN_lo, hpos]

/-- Combined step, slope, and Schwarz exponent bounds $13 \le M$, $14 \le q$, and
$\tfrac{1}{3} \le c \le 1$ for the odd-prime trapezoid parameter system. -/
theorem oddPrime_step_and_c_bounds {d : ℕ} (hd : 1 ≤ d) {H u₁ u₂ A : ℝ}
    (hH : 10 ≤ H) (hu₁ : 1 ≤ u₁) (hu₂ : 1 ≤ u₂) (hA : A = (d : ℝ) * u₁ * u₂) :
    let M : ℕ := oddPrimeStepM H
    let q : ℕ := oddPrimeSlopeQ A
    let c₀ : ℕ := (q * M) / 2
    let N : ℕ := (LaurentZero.liftedTriSet M q c₀).card
    let c : ℝ := (24 * H ^ 2 * A - H - min u₁ u₂) / (N : ℝ)
    13 ≤ M ∧ 14 ≤ q ∧ 1 / 3 ≤ c ∧ c ≤ 1 := by
  obtain ⟨hM, hq, _⟩ := oddPrime_step_bounds hd hH hu₁ hu₂ hA
  obtain ⟨hc1, hc2⟩ := oddPrime_c_bounds hd hH hu₁ hu₂ hA
  exact ⟨hM, hq, hc1, hc2⟩

/-- Nonpositivity $B_D \le 0$ of the archimedean Chebyshev-factorial remainder in the odd-prime
($p \ge 3$) trapezoid parameter regime. -/
theorem oddPrime_BD_nonpos {d : ℕ} (hd : 1 ≤ d) {H u₁ u₂ A : ℝ}
    (hH : 10 ≤ H) (hu₁ : 1 ≤ u₁) (hu₂ : 1 ≤ u₂) (hA : A = (d : ℝ) * u₁ * u₂) :
    let M : ℕ := oddPrimeStepM H
    let q : ℕ := oddPrimeSlopeQ A
    let c₀ : ℕ := (q * M) / 2
    let N : ℕ := (LaurentZero.liftedTriSet M q c₀).card
    let sum_dl : ℕ := ∑ l ∈ Finset.range (2 * M + 1), LaurentZero.liftedTriDeg M q c₀ l
    let sum_k : ℝ := ∑ u ∈ LaurentZero.liftedTriSet M q c₀, (u.1 : ℝ)
    let L_req2 : ℕ := q * M ^ 2 + 2 * M * c₀
    let ch : ℝ := if d = 1 then 0 else (d : ℝ) * max u₁ u₂ / 2
    let T₁ : ℝ := (Real.sqrt (((d * M : ℕ) : ℝ) + 1) + 1 / 2) * Real.sqrt (u₁ * u₂) + ch
    let T₂ : ℝ := (Real.sqrt (((d * L_req2 : ℕ) : ℝ) + 1) + 1 / 2) * Real.sqrt (u₁ * u₂) + ch
    let T : ℝ := T₁ + T₂
    let B_D : ℝ := sum_k * (Real.log (T / 2) - 2 / 5) -
      sum_k * (Real.log (sum_k / (sum_dl : ℝ)) - 1) + (N : ℝ) * Real.log (2 * (N : ℝ))
    B_D ≤ 0 := by
  have hR_le := oddPrime_R_le_general hd hH hu₁ hu₂ hA
  intro M q c₀ N sum_dl sum_k L_req2 ch T₁ T₂ T B_D
  obtain ⟨hM13, hq14, _, _, _, hA_hi⟩ := oddPrime_basic_ranges hd hH hu₁ hu₂ hA M q rfl rfl
  have hM_r : (13 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM13
  have hq_r : (14 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq14
  have hA_le_q : A ≤ (29 / 392 : ℝ) * (q : ℝ) := by linarith only [hA_hi, hq_r]
  have hch_nn : 0 ≤ ch := ite_max_nonneg d hu₁
  have hT_pos : 0 < T := by
    have : 0 < Real.sqrt (u₁ * u₂) :=
      Real.sqrt_pos.mpr (mul_pos (by linarith only [hu₁]) (by linarith only [hu₂]))
    dsimp only [T, T₁, T₂]
    positivity
  have hsqAq : Real.sqrt (q : ℝ) * Real.sqrt A ≤ (2721 / 10000 : ℝ) * (q : ℝ) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg q : (0 : ℝ) ≤ (q : ℝ)), Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith only [mul_le_mul_of_nonneg_left hA_le_q (Nat.cast_nonneg q : (0 : ℝ) ≤ (q : ℝ)),
      sq_nonneg (q : ℝ)]
  have hT_ub : T ≤ (4171 / 10000 : ℝ) * ((q : ℝ) * (M : ℝ)) := by
    have h2 : T ≤ (15328 / 10000 : ℝ) * (Real.sqrt (q : ℝ) * (M : ℝ) * Real.sqrt A) :=
      (show T ≤ T + (u₁ + u₂) / 2 + ch by linarith only [hu₁, hu₂, hch_nn]).trans hR_le
    nlinarith only [h2, mul_le_mul_of_nonneg_left hsqAq
      (show (0 : ℝ) ≤ (15328 / 10000 : ℝ) * (M : ℝ) by positivity),
      show (0 : ℝ) ≤ (q : ℝ) * (M : ℝ) by positivity]
  have hc0 := nat_div_two_bounds (q * M)
  have hc0_lo : ((q : ℝ) * (M : ℝ) - 1) / 2 ≤ (c₀ : ℝ) := by
    simpa only [Nat.cast_mul] using hc0.1
  have hc0_hi : (c₀ : ℝ) ≤ (q : ℝ) * (M : ℝ) / 2 := by
    simpa only [Nat.cast_mul] using hc0.2
  have hN_eq : (N : ℝ) = (q : ℝ) * (M : ℝ) ^ 2 + (2 * (M : ℝ) + 1) * ((c₀ : ℝ) + 1) := by
    exact_mod_cast LaurentZero.card_liftedTriSet M q c₀
  have hsdl_eq : (sum_dl : ℝ) = (q : ℝ) * (M : ℝ) ^ 2 + (2 * (M : ℝ) + 1) * (c₀ : ℝ) := by
    exact_mod_cast LaurentZero.sum_liftedTriDeg M q c₀
  have hsk6 := six_mul_sum_fst_liftedTriSet_real M q c₀ sum_k rfl
  change sum_k * (Real.log (T / 2) - 2 / 5) -
    sum_k * (Real.log (sum_k / (sum_dl : ℝ)) - 1) + (N : ℝ) * Real.log (2 * (N : ℝ)) ≤ 0
  clear_value M q c₀ N sum_dl sum_k T
  clear B_D hR_le hch_nn T₁ T₂ ch L_req2
  have hqM182 : (182 : ℝ) ≤ (q : ℝ) * (M : ℝ) := by nlinarith only [hM_r, hq_r]
  have hc0_pos : 0 < (c₀ : ℝ) := by linarith only [hc0_lo, hqM182]
  have hq2M3_pos : 0 < (q : ℝ) ^ 2 * (M : ℝ) ^ 3 := by positivity
  have hsdl_pos : 0 < (sum_dl : ℝ) := hsdl_eq.symm ▸ by positivity
  have hsdl_ub : (sum_dl : ℝ) ≤ (53 / 26 : ℝ) * ((q : ℝ) * (M : ℝ) ^ 2) := by
    rw [hsdl_eq]
    nlinarith only [mul_le_mul_of_nonneg_left hc0_hi (by positivity : 0 ≤ 2 * (M : ℝ) + 1),
      mul_le_mul_of_nonneg_left hM_r (by positivity : 0 ≤ (q : ℝ) * (M : ℝ))]
  have hsk_lb : (1077 / 1000 : ℝ) * ((q : ℝ) ^ 2 * (M : ℝ) ^ 3) ≤ sum_k := by
    have hc0_rat : (181 / 364 : ℝ) * ((q : ℝ) * (M : ℝ)) ≤ (c₀ : ℝ) := by
      linarith only [hc0_lo, hqM182]
    have hmul_c0 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc0_rat (by positivity : 0 ≤ 6 * (q : ℝ))) (sq_nonneg (M : ℝ))
    have hmul_c02 := mul_le_mul (by linarith only [hM_r] : 6 * (M : ℝ) ≤ 3 * (2 * (M : ℝ) + 1))
      (pow_le_pow_left₀ (by positivity) hc0_rat 2) (by positivity) (by positivity)
    have hrest : 0 ≤ (q : ℝ) ^ 2 * (M : ℝ) +
        3 * ((q : ℝ) * (M : ℝ) ^ 2 + (2 * (M : ℝ) + 1) * (c₀ : ℝ)) := by positivity
    linarith only [hsk6, hmul_c0, hmul_c02, hrest, hq2M3_pos,
      show (q : ℝ) ^ 2 * (2 * (M : ℝ) ^ 3 + (M : ℝ)) =
        2 * ((q : ℝ) ^ 2 * (M : ℝ) ^ 3) + (q : ℝ) ^ 2 * (M : ℝ) by ring,
      show 6 * (q : ℝ) * ((181 / 364 : ℝ) * ((q : ℝ) * (M : ℝ))) * (M : ℝ) ^ 2 =
        (543 / 182 : ℝ) * ((q : ℝ) ^ 2 * (M : ℝ) ^ 3) by ring,
      show 6 * (M : ℝ) * ((181 / 364 : ℝ) * ((q : ℝ) * (M : ℝ))) ^ 2 =
        (98283 / 66248 : ℝ) * ((q : ℝ) ^ 2 * (M : ℝ) ^ 3) by ring]
  have hsk_pos : 0 < sum_k := by linarith only [hsk_lb, hq2M3_pos]
  have harg_ub : T * (sum_dl : ℝ) / (2 * sum_k) ≤ 2 / 5 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul hT_ub hsdl_ub hsdl_pos.le (by positivity), hsk_lb, hq2M3_pos]
  have hlog_rew : Real.log (T / 2) - 2 / 5 - (Real.log (sum_k / (sum_dl : ℝ)) - 1) =
      Real.log (T * (sum_dl : ℝ) / (2 * sum_k)) + 3 / 5 := by
    have hdiv : (T / 2) / (sum_k / (sum_dl : ℝ)) = T * (sum_dl : ℝ) / (2 * sum_k) := by field_simp
    rw [← hdiv, Real.log_div (x := T / 2) (by positivity) (by positivity)]
    ring
  have hlog_arg : Real.log (T * (sum_dl : ℝ) / (2 * sum_k)) + 3 / 5 ≤ -29 / 100 := by
    have h1 := Real.log_le_log (by positivity) harg_ub
    have h2 := log_ub_via_pow23 (by norm_num : (0 : ℝ) < 2 / 5) (-1) 0
    rw [show (2 : ℝ) ^ (-1 : ℤ) * (3 : ℝ) ^ (0 : ℤ) = 1 / 2 by norm_num] at h2
    simp only [Int.cast_neg, Int.cast_one, Int.cast_zero] at h2
    linarith only [h1, h2, Real.log_two_gt_d9]
  have hN_ub : (N : ℝ) ≤ (221 / 100 : ℝ) * ((q : ℝ) * (M : ℝ) ^ 2) := by
    rw [hN_eq]
    nlinarith only [mul_le_mul_of_nonneg_left (by linarith only [hc0_hi] :
      (c₀ : ℝ) + 1 ≤ (q : ℝ) * (M : ℝ) / 2 + 1) (by positivity : 0 ≤ 2 * (M : ℝ) + 1),
      mul_le_mul_of_nonneg_left hM_r (by positivity : 0 ≤ (q : ℝ) * (M : ℝ)),
      mul_le_mul_of_nonneg_right hqM182 (Nat.cast_nonneg M : (0 : ℝ) ≤ (M : ℝ)),
      mul_le_mul hqM182 hM_r (by norm_num) (by positivity)]
  have hNlog2N : (N : ℝ) * Real.log (2 * (N : ℝ)) ≤
      ((221 / 100 : ℝ) * (55 / 1000 : ℝ)) * ((q : ℝ) ^ 2 * (M : ℝ) ^ 3) := by
    refine nlog2n_le (by positivity) (by linarith only [hqM182]) ?_ hN_ub
      (by norm_num : (0 : ℝ) < 35 / 100) (by linarith only [hq_r]) ?_
    · rw [hN_eq]
      have hc1 : (1 : ℝ) ≤ (c₀ : ℝ) + 1 := by linarith only [hc0_pos]
      nlinarith only [mul_le_mul_of_nonneg_left hc1 (by positivity : 0 ≤ 2 * (M : ℝ) + 1), hM_r,
        show (0 : ℝ) ≤ (q : ℝ) * (M : ℝ) ^ 2 by positivity]
    · have hl_c := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 35 / 100)
      have hl_y := log_ub_via_pow23 (by linarith only [hqM182] : 0 < (q : ℝ) * (M : ℝ)) 8 0
      rw [show (2 : ℝ) ^ (8 : ℤ) * (3 : ℝ) ^ (0 : ℤ) = 256 by norm_num] at hl_y
      simp only [Int.cast_ofNat, Int.cast_zero] at hl_y
      linarith only [hl_c, hl_y, hqM182, Real.log_two_lt_d9]
  have hdiff : sum_k * (Real.log (T / 2) - 2 / 5) -
      sum_k * (Real.log (sum_k / (sum_dl : ℝ)) - 1) =
      sum_k * (Real.log (T * (sum_dl : ℝ) / (2 * sum_k)) + 3 / 5) := by
    rw [← hlog_rew]
    ring
  rw [hdiff]
  linarith only [mul_le_mul_of_nonneg_left hlog_arg hsk_pos.le,
    mul_le_mul_of_nonpos_right hsk_lb (by norm_num : (-29 / 100 : ℝ) ≤ 0), hNlog2N, hq2M3_pos]

/-! ### Concavity and Parity-Split Corner Positivity for `oddPrime_main_lt_keff` -/

private noncomputable def oddPhi (N sk L₂ sr2_div lam H A : ℝ) : ℝ :=
  let W : ℝ := (24 * H ^ 2 - 1) * A - H
  (N ^ 2 + 2 * W * N - W ^ 2) / 4 - N / 2 - sk - sk * H - 2 * lam * L₂ * A - sr2_div

private theorem oddPhi_secant_A {N sk L₂ sr2_div lam H A₀ A₁ A : ℝ}
    (hA_lt : A₀ < A₁) (hA₀ : A₀ ≤ A) (hA₁ : A ≤ A₁)
    (hpos0 : 0 < oddPhi N sk L₂ sr2_div lam H A₀)
    (hpos1 : 0 < oddPhi N sk L₂ sr2_div lam H A₁) :
    0 < oddPhi N sk L₂ sr2_div lam H A := by
  refine pos_of_secant_sub_nonneg hA_lt hA₀ hA₁ hpos0 hpos1 ?_
  have hid : (A₁ - A₀) * oddPhi N sk L₂ sr2_div lam H A -
      ((A₁ - A) * oddPhi N sk L₂ sr2_div lam H A₀ + (A - A₀) * oddPhi N sk L₂ sr2_div lam H A₁) =
      (A₁ - A₀) * ((24 * H ^ 2 - 1) ^ 2 / 4) * (A - A₀) * (A₁ - A) := by
    dsimp only [oddPhi]
    ring
  rw [hid]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hA_lt]) (by positivity))
    (by linarith only [hA₀])) (by linarith only [hA₁])

private theorem oddPhi_secant_H {N sk L₂ sr2_div lam H₀ H₁ H A : ℝ}
    (hH_lt : H₀ < H₁) (hH₀_nn : 0 ≤ H₀) (hH₀ : H₀ ≤ H) (hH₁ : H ≤ H₁) (hA_nn : 0 ≤ A)
    (hconc : 0 ≤ 24 * A * (3 * H₀ ^ 2 + 2 * H₀ * H₁ + H₁ ^ 2) -
      2 * (H₀ + 2 * H₁) - 2 * (N + A))
    (hpos0 : 0 < oddPhi N sk L₂ sr2_div lam H₀ A)
    (hpos1 : 0 < oddPhi N sk L₂ sr2_div lam H₁ A) :
    0 < oddPhi N sk L₂ sr2_div lam H A := by
  refine pos_of_secant_sub_nonneg hH_lt hH₀ hH₁ hpos0 hpos1 ?_
  have hid : (H₁ - H₀) * oddPhi N sk L₂ sr2_div lam H A -
      ((H₁ - H) * oddPhi N sk L₂ sr2_div lam H₀ A + (H - H₀) * oddPhi N sk L₂ sr2_div lam H₁ A) =
      (H₁ - H₀) * (H - H₀) * (H₁ - H) / 4 *
        (24 * A * (24 * A * (H ^ 2 + (H₀ + H₁) * H + H₀ ^ 2 + H₀ * H₁ + H₁ ^ 2) -
          2 * (H + H₀ + H₁) - 2 * (N + A)) + 1) := by
    dsimp only [oddPhi]
    ring
  rw [hid]
  have hq_ge : 3 * H₀ ^ 2 + 2 * H₀ * H₁ + H₁ ^ 2 ≤
      H ^ 2 + (H₀ + H₁) * H + H₀ ^ 2 + H₀ * H₁ + H₁ ^ 2 := by
    nlinarith only [pow_le_pow_left₀ hH₀_nn hH₀ 2,
      mul_le_mul_of_nonneg_left hH₀ (by linarith only [hH₀_nn, hH_lt] : 0 ≤ H₀ + H₁)]
  have h2 : 0 ≤ 24 * A * (H ^ 2 + (H₀ + H₁) * H + H₀ ^ 2 + H₀ * H₁ + H₁ ^ 2) -
      2 * (H + H₀ + H₁) - 2 * (N + A) := by
    linarith only [hconc, mul_le_mul_of_nonneg_left hq_ge (by positivity : 0 ≤ 24 * A), hH₁]
  exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by linarith only [hH_lt])
    (by linarith only [hH₀])) (by linarith only [hH₁])) (by norm_num))
    (add_nonneg (mul_nonneg (by positivity) h2) zero_le_one)

private noncomputable def oddCornerEval (M q : ℕ) (c0r H A : ℝ) : ℝ :=
  let Nr : ℝ := (q : ℝ) * (M : ℝ) ^ 2 + (2 * (M : ℝ) + 1) * (c0r + 1)
  let skr : ℝ := ((q : ℝ) ^ 2 * (2 * (M : ℝ) ^ 3 + (M : ℝ)) +
    6 * (q : ℝ) * c0r * (M : ℝ) ^ 2 + 3 * (2 * (M : ℝ) + 1) * c0r ^ 2 +
    3 * ((q : ℝ) * (M : ℝ) ^ 2 + (2 * (M : ℝ) + 1) * c0r)) / 6
  let L2r : ℝ := (q : ℝ) * (M : ℝ) ^ 2 * ((M : ℝ) ^ 2 - 1) / 6 +
    (c0r + 1) * (M : ℝ) * ((M : ℝ) + 1) * (2 * (M : ℝ) + 1) / 3
  let sr2d : ℝ := (14217 / 100000 : ℝ) * (Nr * (q : ℝ) * (M : ℝ) ^ 2) +
    (14180 / 100000 : ℝ) * ((q : ℝ) ^ 2 * (M : ℝ) ^ 4)
  oddPhi Nr skr L2r sr2d (119 / 20) H A

private theorem oddCornerEval_pos {M q : ℕ} (hM : 13 ≤ M) (hq : 14 ≤ q)
    {c0r : ℝ} (hc0 : c0r = (q : ℝ) * (M : ℝ) / 2 ∨ c0r = ((q : ℝ) * (M : ℝ) - 1) / 2) :
    let H₀ : ℝ := (4 / 5 : ℝ) * ((M : ℝ) - 1 / 2)
    let H₁ : ℝ := (4 / 5 : ℝ) * ((M : ℝ) + 1 / 2)
    let A₀ : ℝ := ((q : ℝ) - 1 / 2) / 14
    let A₁ : ℝ := ((q : ℝ) + 1 / 2) / 14
    0 < oddCornerEval M q c0r H₀ A₀ ∧ 0 < oddCornerEval M q c0r H₀ A₁ ∧
      0 < oddCornerEval M q c0r H₁ A₀ ∧ 0 < oddCornerEval M q c0r H₁ A₁ := by
  intro H₀ H₁ A₀ A₁
  have hx : 0 ≤ (M : ℝ) - 13 := by linarith only [show (13 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM]
  have hy : 0 ≤ (q : ℝ) - 14 := by linarith only [show (14 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq]
  rcases hc0 with rfl | rfl
  · refine ⟨?_, ?_, ?_, ?_⟩
    · refine poly42_pos hx hy (28599409887 / 1960000) (6680264419 / 4900000) (88978807 / 9800000)
        (277840613881 / 7350000) (39038839463 / 7350000) (5362967599 / 29400000)
        (7403490611 / 918750) (17024143739 / 14700000) (242006843 / 5880000) (874990789 / 1470000)
        (634745959 / 7350000) (91434269 / 29400000) (54391063 / 3675000) (15877583 / 7350000)
        (576281 / 7350000) ?_
      dsimp only [oddCornerEval, oddPhi, poly42, H₀, A₀]
      ring
    · refine poly42_pos hx hy (80446435887 / 1960000) (15316429419 / 4900000) (88978807 / 9800000)
        (339940781381 / 7350000) (43244801963 / 7350000) (5362967599 / 29400000)
        (4159662118 / 459375) (18033276239 / 14700000) (242006843 / 5880000) (950720009 / 1470000)
        (661283209 / 7350000) (91434269 / 29400000) (58007053 / 3675000) (16394153 / 7350000)
        (576281 / 7350000) ?_
      dsimp only [oddCornerEval, oddPhi, poly42, H₀, A₁]
      ring
    · refine poly42_pos hx hy (172936114623 / 1960000) (56353965699 / 4900000)
        (3454129687 / 9800000) (393185411321 / 7350000) (18336643181 / 2450000)
        (7542170159 / 29400000) (8416502831 / 918750) (19282773179 / 14700000)
        (273056411 / 5880000) (912438917 / 1470000) (220342413 / 2450000) (95076829 / 29400000)
        (54391063 / 3675000) (15877583 / 7350000) (576281 / 7350000) ?_
      dsimp only [oddCornerEval, oddPhi, poly42, H₁, A₀]
      ring
    · refine poly42_pos hx hy (215508882511 / 1960000) (63121325579 / 4900000)
        (3454129687 / 9800000) (148755277847 / 2450000) (19507708441 / 2450000)
        (7542170159 / 29400000) (4617844708 / 459375) (20177765519 / 14700000)
        (273056411 / 5880000) (327927107 / 490000) (228665923 / 2450000) (95076829 / 29400000)
        (58007053 / 3675000) (16394153 / 7350000) (576281 / 7350000) ?_
      dsimp only [oddCornerEval, oddPhi, poly42, H₁, A₁]
      ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · refine poly42_pos hx hy (67243978741 / 9800000) (7806135217 / 9800000) (88978807 / 9800000)
        (131806685933 / 3675000) (12664736901 / 2450000) (5362967599 / 29400000)
        (116100358673 / 14700000) (33701976499 / 29400000) (242006843 / 5880000)
        (1085671247 / 1837500) (421580939 / 4900000) (91434269 / 29400000) (54391063 / 3675000)
        (15877583 / 7350000) (576281 / 7350000) ?_
      dsimp only [oddCornerEval, oddPhi, poly42, H₀, A₀]
      ring
    · refine poly42_pos hx hy (321966103741 / 9800000) (25078465217 / 9800000) (88978807 / 9800000)
        (27071757343 / 612500) (14066724401 / 2450000) (5362967599 / 29400000)
        (130611915173 / 14700000) (35720241499 / 29400000) (242006843 / 5880000)
        (393281799 / 612500) (439272439 / 4900000) (91434269 / 29400000) (58007053 / 3675000)
        (16394153 / 7350000) (576281 / 7350000) ?_
      dsimp only [oddCornerEval, oddPhi, poly42, H₀, A₁]
      ring
    · refine poly42_pos hx hy (782438866421 / 9800000) (106617001777 / 9800000)
        (3454129687 / 9800000) (189119291653 / 3675000) (53905954783 / 7350000)
        (7542170159 / 29400000) (132255466193 / 14700000) (38210499379 / 29400000)
        (273056411 / 5880000) (1132481407 / 1837500) (1317305377 / 14700000) (95076829 / 29400000)
        (54391063 / 3675000) (15877583 / 7350000) (576281 / 7350000) ?_
      dsimp only [oddCornerEval, oddPhi, poly42, H₁, A₀]
      ring
    · refine poly42_pos hx hy (988902724861 / 9800000) (120151721537 / 9800000)
        (3454129687 / 9800000) (107563214569 / 1837500) (57419150563 / 7350000)
        (7542170159 / 29400000) (145204542053 / 14700000) (40000484059 / 29400000)
        (273056411 / 5880000) (1221172037 / 1837500) (1367246437 / 14700000) (95076829 / 29400000)
        (58007053 / 3675000) (16394153 / 7350000) (576281 / 7350000) ?_
      dsimp only [oddCornerEval, oddPhi, poly42, H₁, A₁]
      ring

/-- Strict determinant closure inequality
$\mathrm{sum\_k} \cdot H + 2 \sqrt{2 L_2 \cdot \mathrm{sr2}} < K_{\mathrm{eff}}$ for the odd-prime
($p \ge 3$) trapezoid interpolation configuration across all $1 \le d$, $10 \le H$, and
$1 \le u_1, u_2$. -/
theorem oddPrime_main_lt_keff {d : ℕ} (hd : 1 ≤ d) {H u₁ u₂ A : ℝ}
    (hH : 10 ≤ H) (hu₁ : 1 ≤ u₁) (hu₂ : 1 ≤ u₂) (hA : A = (d : ℝ) * u₁ * u₂) :
    let M : ℕ := oddPrimeStepM H
    let q : ℕ := oddPrimeSlopeQ A
    let c₀ : ℕ := (q * M) / 2
    let N : ℕ := (LaurentZero.liftedTriSet M q c₀).card
    let sum_k : ℝ := ∑ u ∈ LaurentZero.liftedTriSet M q c₀, (u.1 : ℝ)
    let L_req2 : ℕ := q * M ^ 2 + 2 * M * c₀
    let ch : ℝ := if d = 1 then 0 else (d : ℝ) * max u₁ u₂ / 2
    let T₁ : ℝ := (Real.sqrt (((d * M : ℕ) : ℝ) + 1) + 1 / 2) * Real.sqrt (u₁ * u₂) + ch
    let T₂ : ℝ := (Real.sqrt (((d * L_req2 : ℕ) : ℝ) + 1) + 1 / 2) * Real.sqrt (u₁ * u₂) + ch
    let T : ℝ := T₁ + T₂
    let R : ℝ := T + (u₁ + u₂) / 2 + ch
    let L₂ : ℝ := (q : ℝ) * (M : ℝ) ^ 2 * ((M : ℝ) ^ 2 - 1) / 6 +
      ((c₀ + 1 : ℕ) : ℝ) * (M : ℝ) * ((M : ℝ) + 1) * (2 * (M : ℝ) + 1) / 3
    let sr2 : ℝ := 9 / 25 * (N : ℝ) * R ^ 2 + 1432 / 9375 * R ^ 4 / A
    let c : ℝ := (24 * H ^ 2 * A - H - min u₁ u₂) / (N : ℝ)
    let K_eff : ℝ := ((1 + 2 * c - c ^ 2) / 4 * (N : ℝ) ^ 2 - (N : ℝ) / 2) - sum_k
    sum_k * H + 2 * Real.sqrt (2 * L₂ * sr2) < K_eff := by
  obtain ⟨_, hc_hi⟩ := oddPrime_c_bounds hd hH hu₁ hu₂ hA
  have hR_ub := oddPrime_R_le_general hd hH hu₁ hu₂ hA
  intro M q c₀ N sum_k L_req2 ch T₁ T₂ T R L₂ sr2 c K_eff
  obtain ⟨hM13, hq14, hA_ge_d, ⟨hH_lo, hH_hi⟩, ⟨hA_lo, hA_hi⟩⟩ :=
    oddPrime_basic_ranges hd hH hu₁ hu₂ hA M q rfl rfl
  have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hA_pos : 0 < A := by linarith only [hd_r, hA_ge_d]
  have hmin_le : min u₁ u₂ ≤ A := min_le_mul_d hd hu₁ hu₂ hA
  have hN_eq : (N : ℝ) = (q : ℝ) * (M : ℝ) ^ 2 + (2 * (M : ℝ) + 1) * ((c₀ : ℝ) + 1) := by
    exact_mod_cast LaurentZero.card_liftedTriSet M q c₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := hN_eq.symm ▸ by positivity
  have hW_le_N : 24 * H ^ 2 * A - H - min u₁ u₂ ≤ (N : ℝ) := (div_le_one hN_pos).mp hc_hi
  have hch_nn : 0 ≤ ch := ite_max_nonneg d hu₁
  have hR_nn : 0 ≤ R := by positivity
  have hR_ub' : R ≤ (15328 / 10000 : ℝ) * (Real.sqrt (q : ℝ) * (M : ℝ) * Real.sqrt A) := hR_ub
  have hc0_cases : (c₀ : ℝ) = (q : ℝ) * (M : ℝ) / 2 ∨
      (c₀ : ℝ) = ((q : ℝ) * (M : ℝ) - 1) / 2 := by
    simpa only [Nat.cast_mul] using nat_div_two_cases (q * M)
  have hsk6 := six_mul_sum_fst_liftedTriSet_real M q c₀ sum_k rfl
  have hL2_eq : L₂ = (q : ℝ) * (M : ℝ) ^ 2 * ((M : ℝ) ^ 2 - 1) / 6 +
      ((c₀ : ℝ) + 1) * (M : ℝ) * ((M : ℝ) + 1) * (2 * (M : ℝ) + 1) / 3 := by
    dsimp only [L₂]
    push_cast
    rfl
  change sum_k * H + 2 * Real.sqrt (2 * L₂ * sr2) <
    ((1 + 2 * c - c ^ 2) / 4 * (N : ℝ) ^ 2 - (N : ℝ) / 2) - sum_k
  clear_value M q c₀ N sum_k R L₂
  clear K_eff hc_hi hR_ub hch_nn T T₁ T₂ ch L_req2
  have hM_r : (13 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM13
  have hq_r : (14 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq14
  have hL2_nn : 0 ≤ L₂ := by
    rw [hL2_eq]
    have : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith only [hM_r]
    positivity
  have hamgm :=
    amgm_sqrt_two_mul (sr2 := sr2) hL2_nn (by positivity) hA_pos (by norm_num : (0 : ℝ) < 119 / 20)
  have hR2 : R ^ 2 ≤ (15328 / 10000 : ℝ) ^ 2 * ((q : ℝ) * (M : ℝ) ^ 2 * A) := by
    have hp := pow_le_pow_left₀ hR_nn hR_ub' 2
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg q : (0 : ℝ) ≤ (q : ℝ)),
      Real.sq_sqrt hA_pos.le] at hp
    linarith only [hp]
  have hR4 : R ^ 4 / A ≤ (15328 / 10000 : ℝ) ^ 4 * ((q : ℝ) ^ 2 * (M : ℝ) ^ 4 * A) := by
    rw [div_le_iff₀ hA_pos]
    have hp := pow_le_pow_left₀ (sq_nonneg R) hR2 2
    linarith only [hp, show (R ^ 2) ^ 2 = R ^ 4 by ring,
      show ((15328 / 10000 : ℝ) ^ 2 * ((q : ℝ) * (M : ℝ) ^ 2 * A)) ^ 2 =
        (15328 / 10000 : ℝ) ^ 4 * ((q : ℝ) ^ 2 * (M : ℝ) ^ 4 * A) * A by ring]
  set sr2_div : ℝ := (14217 / 100000 : ℝ) * ((N : ℝ) * (q : ℝ) * (M : ℝ) ^ 2) +
    (14180 / 100000 : ℝ) * ((q : ℝ) ^ 2 * (M : ℝ) ^ 4)
  have hsr2_ub : sr2 / ((119 / 20 : ℝ) * A) ≤ sr2_div := by
    rw [div_le_iff₀ (by positivity)]
    dsimp only [sr2, sr2_div]
    have hm1 := mul_le_mul_of_nonneg_left hR2 (by positivity : 0 ≤ (9 / 25 : ℝ) * (N : ℝ))
    have hm2 := mul_le_mul_of_nonneg_left hR4 (by norm_num : (0 : ℝ) ≤ 1432 / 9375)
    have hp1 := mul_le_mul_of_nonneg_right
      (by norm_num : (9 / 25 : ℝ) * (15328 / 10000 : ℝ) ^ 2 ≤ (14217 / 100000 : ℝ) * (119 / 20))
      (by positivity : 0 ≤ (N : ℝ) * (q : ℝ) * (M : ℝ) ^ 2 * A)
    have hp2 := mul_le_mul_of_nonneg_right
      (by norm_num : (1432 / 9375 : ℝ) * (15328 / 10000 : ℝ) ^ 4 ≤
        (14180 / 100000 : ℝ) * (119 / 20))
      (by positivity : 0 ≤ (q : ℝ) ^ 2 * (M : ℝ) ^ 4 * A)
    linarith only [hm1, hm2, hp1, hp2,
      show 1432 / 9375 * R ^ 4 / A = (1432 / 9375 : ℝ) * (R ^ 4 / A) by ring,
      show (9 / 25 : ℝ) * (N : ℝ) * ((15328 / 10000 : ℝ) ^ 2 * ((q : ℝ) * (M : ℝ) ^ 2 * A)) =
        (9 / 25 : ℝ) * (15328 / 10000 : ℝ) ^ 2 * ((N : ℝ) * (q : ℝ) * (M : ℝ) ^ 2 * A) by ring,
      show (1432 / 9375 : ℝ) * ((15328 / 10000 : ℝ) ^ 4 * ((q : ℝ) ^ 2 * (M : ℝ) ^ 4 * A)) =
        (1432 / 9375 : ℝ) * (15328 / 10000 : ℝ) ^ 4 * ((q : ℝ) ^ 2 * (M : ℝ) ^ 4 * A) by ring,
      show ((14217 / 100000 : ℝ) * ((N : ℝ) * (q : ℝ) * (M : ℝ) ^ 2) +
          (14180 / 100000 : ℝ) * ((q : ℝ) ^ 2 * (M : ℝ) ^ 4)) * ((119 / 20 : ℝ) * A) =
        (14217 / 100000 : ℝ) * (119 / 20) * ((N : ℝ) * (q : ℝ) * (M : ℝ) ^ 2 * A) +
          (14180 / 100000 : ℝ) * (119 / 20) * ((q : ℝ) ^ 2 * (M : ℝ) ^ 4 * A) by ring]
  set W : ℝ := 24 * H ^ 2 * A - H - min u₁ u₂
  set W_lo : ℝ := (24 * H ^ 2 - 1) * A - H
  have hkeff_ge : ((N : ℝ) ^ 2 + 2 * W_lo * (N : ℝ) - W_lo ^ 2) / 4 - (N : ℝ) / 2 - sum_k ≤
      ((1 + 2 * c - c ^ 2) / 4 * (N : ℝ) ^ 2 - (N : ℝ) / 2) - sum_k := by
    have hid : (1 + 2 * c - c ^ 2) / 4 * (N : ℝ) ^ 2 =
        ((N : ℝ) ^ 2 + 2 * W * (N : ℝ) - W ^ 2) / 4 := by
      dsimp only [c, W]
      field_simp
    rw [hid]
    have hW_lo : W_lo ≤ W := by
      dsimp only [W, W_lo]
      nlinarith only [hmin_le]
    nlinarith only [mul_nonneg (by linarith only [hW_lo] : 0 ≤ W - W_lo)
      (by linarith only [hW_le_N, hW_lo] : 0 ≤ 2 * (N : ℝ) - W - W_lo)]
  set H₀ : ℝ := (4 / 5 : ℝ) * ((M : ℝ) - 1 / 2)
  set H₁ : ℝ := (4 / 5 : ℝ) * ((M : ℝ) + 1 / 2)
  set A₀ : ℝ := ((q : ℝ) - 1 / 2) / 14
  set A₁ : ℝ := ((q : ℝ) + 1 / 2) / 14
  have hH0_nn : 0 ≤ H₀ := by
    dsimp only [H₀]
    linarith only [hM_r]
  have hH_lt : H₀ < H₁ := by
    dsimp only [H₀, H₁]
    linarith only []
  have hA_lt : A₀ < A₁ := by
    dsimp only [A₀, A₁]
    linarith only []
  have hconc : 0 ≤ 24 * A * (3 * H₀ ^ 2 + 2 * H₀ * H₁ + H₁ ^ 2) -
      2 * (H₀ + 2 * H₁) - 2 * ((N : ℝ) + A) := by
    have hc0_hi : (c₀ : ℝ) ≤ (q : ℝ) * (M : ℝ) / 2 :=
      hc0_cases.elim (fun h ↦ by linarith only [h]) (fun h ↦ by linarith only [h])
    set N_hi : ℝ := (q : ℝ) * (M : ℝ) ^ 2 + (2 * (M : ℝ) + 1) * ((q : ℝ) * (M : ℝ) / 2 + 1)
    have hN_hi : (N : ℝ) ≤ N_hi := hN_eq.symm ▸
      add_le_add_right (mul_le_mul_of_nonneg_left (by linarith only [hc0_hi]) (by positivity)) _
    have hH1_nn : 0 ≤ H₁ := by linarith only [hH0_nn, hH_lt]
    have hA_mul := mul_le_mul_of_nonneg_right (by linarith only [hA_lo] : 24 * A₀ ≤ 24 * A)
      (by positivity : 0 ≤ 3 * H₀ ^ 2 + 2 * H₀ * H₁ + H₁ ^ 2)
    have hpos : 0 ≤ 24 * A₀ * (3 * H₀ ^ 2 + 2 * H₀ * H₁ + H₁ ^ 2) -
        2 * (H₀ + 2 * H₁) - 2 * (N_hi + A₁) := by
      refine poly21_nonneg (by linarith only [hM_r] : 0 ≤ (M : ℝ) - 13)
        (by linarith only [hq_r] : 0 ≤ (q : ℝ) - 14)
        (1706539 / 350) (69192 / 175) (20054 / 25) (1599 / 25) (5752 / 175) (452 / 175) ?_
      dsimp only [A₀, A₁, H₀, H₁, N_hi, poly21]
      ring
    linarith only [hA_mul, hN_hi, hA_hi, hpos]
  obtain ⟨hc1, hc2, hc3, hc4⟩ := oddCornerEval_pos hM13 hq14 hc0_cases
  have hsk_eq : sum_k = ((q : ℝ) ^ 2 * (2 * (M : ℝ) ^ 3 + (M : ℝ)) +
      6 * (q : ℝ) * (c₀ : ℝ) * (M : ℝ) ^ 2 + 3 * (2 * (M : ℝ) + 1) * (c₀ : ℝ) ^ 2 +
      3 * ((q : ℝ) * (M : ℝ) ^ 2 + (2 * (M : ℝ) + 1) * (c₀ : ℝ))) / 6 := by linarith only [hsk6]
  have heval_eq : ∀ H' A', oddCornerEval M q (c₀ : ℝ) H' A' =
      oddPhi (N : ℝ) sum_k L₂ sr2_div (119 / 20) H' A' := fun H' A' ↦ by
    dsimp only [oddCornerEval, sr2_div]
    rw [← hN_eq, ← hsk_eq, ← hL2_eq]
  rw [heval_eq] at hc1 hc2 hc3 hc4
  have hphi_pos : 0 < oddPhi (N : ℝ) sum_k L₂ sr2_div (119 / 20) H A :=
    oddPhi_secant_H hH_lt hH0_nn hH_lo hH_hi hA_pos.le hconc
      (oddPhi_secant_A hA_lt hA_lo hA_hi hc1 hc2) (oddPhi_secant_A hA_lt hA_lo hA_hi hc3 hc4)
  dsimp only [oddPhi] at hphi_pos
  linarith only [hamgm, hsr2_ub, hkeff_ge, hphi_pos]

/-- Small linear-form Liouville bound $2 T + 1 + H + \min(u_1, u_2) < 24 H^2 A$ for the odd-prime
($p \ge 3$) trapezoid parameter regime. -/
theorem oddPrime_liouville_lt {d : ℕ} (hd : 1 ≤ d) {H u₁ u₂ A : ℝ}
    (hH : 10 ≤ H) (hu₁ : 1 ≤ u₁) (hu₂ : 1 ≤ u₂) (hA : A = (d : ℝ) * u₁ * u₂) :
    let M : ℕ := oddPrimeStepM H
    let q : ℕ := oddPrimeSlopeQ A
    let ch : ℝ := if d = 1 then 0 else (d : ℝ) * max u₁ u₂ / 2
    let T₁ : ℝ := (Real.sqrt (((d * M : ℕ) : ℝ) + 1) + 1 / 2) * Real.sqrt (u₁ * u₂) + ch
    let c₀ : ℕ := (q * M) / 2
    let L_req2 : ℕ := q * M ^ 2 + 2 * M * c₀
    let T₂ : ℝ := (Real.sqrt (((d * L_req2 : ℕ) : ℝ) + 1) + 1 / 2) * Real.sqrt (u₁ * u₂) + ch
    let T : ℝ := T₁ + T₂
    2 * T + 1 + H + min u₁ u₂ < 24 * H ^ 2 * A := by
  obtain ⟨_, _, hA_ge_d, ⟨hH_lo, _⟩, ⟨hA_lo, _⟩⟩ :=
    oddPrime_basic_ranges hd hH hu₁ hu₂ hA _ _ rfl rfl
  have hR_le := oddPrime_R_le_general hd hH hu₁ hu₂ hA
  intro M q ch T₁ c₀ L_req2 T₂ T
  have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hA_ge1 : 1 ≤ A := hd_r.trans hA_ge_d
  have hsq_q : Real.sqrt (q : ℝ) ≤ 4 * Real.sqrt A := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by linarith only [hA_ge1])]
    linarith only [hA_lo, hA_ge1]
  have hch_nn : 0 ≤ ch := ite_max_nonneg d hu₁
  have hT_le : T ≤ (15328 / 10000 : ℝ) * (Real.sqrt (q : ℝ) * (M : ℝ) * Real.sqrt A) :=
    (show T ≤ T + (u₁ + u₂) / 2 + ch by linarith only [hu₁, hu₂, hch_nn]).trans hR_le
  have hprod := mul_le_mul_of_nonneg_right
    (mul_le_mul hsq_q (by linarith only [hH_lo, hH] : (M : ℝ) ≤ (13 / 10 : ℝ) * H)
      (Nat.cast_nonneg M : (0 : ℝ) ≤ (M : ℝ)) (by positivity)) (Real.sqrt_nonneg A)
  have hT_HA : T ≤ 8 * (H * A) := by
    rw [show (4 * Real.sqrt A) * ((13 / 10 : ℝ) * H) * Real.sqrt A =
      (26 / 5 : ℝ) * (H * (Real.sqrt A * Real.sqrt A)) by ring,
      Real.mul_self_sqrt (by linarith only [hA_ge1])] at hprod
    nlinarith only [hT_le, hprod, hH, hA_ge1]
  have hmin_le : min u₁ u₂ ≤ A := min_le_mul_d hd hu₁ hu₂ hA
  nlinarith only [hT_HA, hmin_le, hH, hA_ge1,
    mul_le_mul_of_nonneg_right hH (mul_nonneg (by linarith only [hH] : 0 ≤ H)
      (by linarith only [hA_ge1] : 0 ≤ A))]

/-! ### Public Even-Prime ($p = 2$) Closure Theorems -/

/-- The $2$-adic minimum logarithmic ratio satisfies $14 < 10 / \log 2$. -/
theorem ten_div_log_two_gt_fourteen : (14 : ℝ) < 10 / Real.log 2 := by
  rw [lt_div_iff₀ (Real.log_pos one_lt_two)]
  linarith only [Real.log_two_lt_d9]

/-- Step, slope, and dimension budget bounds $8 \le M$, $28 \le q$, and
$2 N \le 24 H^2 A' - H - \min(u_1', u_2') - 1$ for the $2$-adic lifted-triangle configuration. -/
theorem evenPrime_step_and_n_bounds {H u₁' u₂' Ap : ℝ}
    (hH : 14 ≤ H) (hu₁' : 1 ≤ u₁') (hu₂' : 1 ≤ u₂') (hAp : Ap = u₁' * u₂') :
    let M : ℕ := evenPrimeStepM H
    let q : ℕ := evenPrimeSlopeQ Ap
    let N : ℕ := (LaurentZero.liftedTriSet M q 0).card
    8 ≤ M ∧ 28 ≤ q ∧ 2 * (N : ℝ) ≤ 24 * H ^ 2 * Ap - H - min u₁' u₂' - 1 := by
  intro M q N
  have hAp_ge1 : 1 ≤ Ap := by nlinarith only [hu₁', hu₂', hAp]
  have hM8 : 8 ≤ M := (Nat.le_floor_iff (by linarith only [hH])).mpr (by linarith only [hH])
  have hq28 : 28 ≤ q :=
    (Nat.le_floor_iff (by linarith only [hAp_ge1])).mpr (by linarith only [hAp_ge1])
  have hM_le : (M : ℝ) ≤ (3 / 5 : ℝ) * H + 1 / 2 := Nat.floor_le (by linarith only [hH])
  have hq_le : (q : ℝ) ≤ 28 * Ap + 1 / 2 := Nat.floor_le (by linarith only [hAp_ge1])
  have hN_eq := card_liftedTriSet_zero_real M q N rfl
  have hN_ub : (N : ℝ) ≤ (28 * Ap + 1 / 2) * ((3 / 5 : ℝ) * H + 1 / 2) ^ 2 +
      2 * ((3 / 5 : ℝ) * H + 1 / 2) + 1 := by
    rw [hN_eq]
    linarith only [mul_le_mul hq_le (pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le 2)
      (sq_nonneg _) (by linarith only [hAp_ge1]), hM_le]
  have hmin_le : min u₁' u₂' ≤ Ap := hAp ▸ min_le_prod hu₁' hu₂'
  have hpos : 0 ≤ (24 * H ^ 2 * Ap - H - Ap - 1) -
      2 * ((28 * Ap + 1 / 2) * ((3 / 5 : ℝ) * H + 1 / 2) ^ 2 +
        2 * ((3 / 5 : ℝ) * H + 1 / 2) + 1) := by
    refine poly21_nonneg (by linarith only [hH] : 0 ≤ H - 14)
      (by linarith only [hAp_ge1] : 0 ≤ Ap - 1)
      (13543 / 100) (6681 / 25) (1496 / 25) (1848 / 25) (87 / 25) (96 / 25) ?_
    dsimp only [poly21]
    ring
  exact ⟨hM8, hq28, by linarith only [hN_ub, hmin_le, hpos]⟩

/-- Both normalized heights $u_1'$ and $u_2'$ are strictly dominated by the lattice-diamond radius
$T = \tau \sqrt{A'}$ in the $2$-adic parameter regime, eliminating clamping in
$\min(u_i', T + 2) = u_i'$. -/
theorem evenPrime_lt_T {H u₁' u₂' Ap : ℝ}
    (hH : 14 ≤ H) (hu₁' : 1 ≤ u₁') (hu₂' : 1 ≤ u₂') (hAp : Ap = u₁' * u₂') :
    let M : ℕ := evenPrimeStepM H
    let q : ℕ := evenPrimeSlopeQ Ap
    let τ : ℝ := Real.sqrt ((M : ℝ) + 1) + Real.sqrt ((q : ℝ) * (M : ℝ) ^ 2 + 1) + 1
    let T : ℝ := τ * Real.sqrt Ap
    u₁' < T ∧ u₂' < T := by
  obtain ⟨hM8, _, _⟩ := evenPrime_step_and_n_bounds hH hu₁' hu₂' hAp
  intro M q τ T
  have hM_r : (8 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM8
  have hAp_ge1 : 1 ≤ Ap := by nlinarith only [hu₁', hu₂', hAp]
  have hq_gt : 28 * Ap + 1 / 2 < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsq_q : 5 * Real.sqrt Ap ≤ Real.sqrt (q : ℝ) := by
    rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg q : (0 : ℝ) ≤ (q : ℝ)), mul_pow,
      Real.sq_sqrt (by linarith only [hAp_ge1])]
    linarith only [hq_gt, hAp_ge1]
  have hsq_qM : Real.sqrt (q : ℝ) * (M : ℝ) ≤ Real.sqrt ((q : ℝ) * (M : ℝ) ^ 2 + 1) := by
    rw [Real.le_sqrt (by positivity) (by positivity), mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg q : (0 : ℝ) ≤ (q : ℝ))]
    linarith only []
  have htau_gt : 40 * Real.sqrt Ap < τ := by
    dsimp only [τ]
    linarith only [mul_le_mul hsq_q hM_r (by norm_num) (Real.sqrt_nonneg _),
      Real.sqrt_nonneg ((M : ℝ) + 1), hsq_qM]
  have hT_gt : 40 * Ap < T := by
    dsimp only [T]
    have hm := mul_lt_mul_of_pos_right htau_gt (Real.sqrt_pos.mpr (by linarith only [hAp_ge1]))
    rw [mul_assoc, Real.mul_self_sqrt (by linarith only [hAp_ge1])] at hm
    exact hm
  exact ⟨by nlinarith only [hu₁', hu₂', hAp, hT_gt, hAp_ge1],
    by nlinarith only [hu₁', hu₂', hAp, hT_gt, hAp_ge1]⟩

private theorem evenPrime_tau_and_Ap_bounds {H u₁' u₂' Ap : ℝ}
    (hH : 14 ≤ H) (hu₁' : 1 ≤ u₁') (hu₂' : 1 ≤ u₂') (hAp : Ap = u₁' * u₂') :
    let M : ℕ := evenPrimeStepM H
    let q : ℕ := evenPrimeSlopeQ Ap
    let τ : ℝ := Real.sqrt ((M : ℝ) + 1) + Real.sqrt ((q : ℝ) * (M : ℝ) ^ 2 + 1) + 1
    τ ≤ (219 / 200 : ℝ) * (Real.sqrt (q : ℝ) * (M : ℝ)) ∧
      Ap ≤ (57 / 1568 : ℝ) * (q : ℝ) := by
  obtain ⟨hM8, hq28, _⟩ := evenPrime_step_and_n_bounds hH hu₁' hu₂' hAp
  intro M q τ
  have hM_r : (8 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM8
  have hq_r : (28 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq28
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith only [hq_r]
  have hq_gt : 28 * Ap + 1 / 2 < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hM2a : 8 * (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith only [hM_r]
  have hM2b : (64 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith only [hM_r]
  have hqM2_lo : 28 * (M : ℝ) ^ 2 ≤ (q : ℝ) * (M : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hq_r (sq_nonneg _)
  have hs1 : Real.sqrt ((M : ℝ) + 1) ≤ (71 / 1000 : ℝ) * (Real.sqrt (q : ℝ) * (M : ℝ)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]
    linarith only [hM2a, hM2b, hqM2_lo]
  have hs2 : Real.sqrt ((q : ℝ) * (M : ℝ) ^ 2 + 1) ≤
      (10003 / 10000 : ℝ) * (Real.sqrt (q : ℝ) * (M : ℝ)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]
    linarith only [hM2b, hqM2_lo]
  have hs3 : (1 : ℝ) ≤ (237 / 10000 : ℝ) * (Real.sqrt (q : ℝ) * (M : ℝ)) := by
    have hsq28 : (529 / 100 : ℝ) ≤ Real.sqrt (q : ℝ) :=
      (Real.le_sqrt (by norm_num) hq_pos.le).mpr (by linarith only [hq_r])
    linarith only [mul_le_mul hsq28 hM_r (by norm_num) (Real.sqrt_nonneg _)]
  refine ⟨?_, by linarith only [hq_gt, hq_r]⟩
  dsimp only [τ]
  linarith only [hs1, hs2, hs3, show 0 ≤ Real.sqrt (q : ℝ) * (M : ℝ) by positivity]

/-- Nonpositivity of the archimedean Chebyshev-factorial remainder in the $2$-adic lifted-triangle
parameter regime ($14 \le H$, $1 \le u_1', u_2'$). -/
theorem evenPrime_BD_nonpos {H u₁' u₂' Ap : ℝ}
    (hH : 14 ≤ H) (hu₁' : 1 ≤ u₁') (hu₂' : 1 ≤ u₂') (hAp : Ap = u₁' * u₂') :
    let M : ℕ := evenPrimeStepM H
    let q : ℕ := evenPrimeSlopeQ Ap
    let N : ℕ := (LaurentZero.liftedTriSet M q 0).card
    let sum_k : ℝ := ∑ u ∈ LaurentZero.liftedTriSet M q 0, (u.1 : ℝ)
    let τ : ℝ := Real.sqrt ((M : ℝ) + 1) + Real.sqrt ((q : ℝ) * (M : ℝ) ^ 2 + 1) + 1
    let T : ℝ := τ * Real.sqrt Ap
    sum_k * (Real.log T - 2 / 5) -
      (sum_k * (Real.log ((q : ℝ) * (M : ℝ)) - 3 / 2) -
        (q : ℝ) ^ 2 * (M : ℝ) ^ 3 / 9 - (q : ℝ) * (M : ℝ) ^ 2 / 4) +
      (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * Real.log 2 ≤ 0 := by
  obtain ⟨hM8, hq28, _⟩ := evenPrime_step_and_n_bounds hH hu₁' hu₂' hAp
  obtain ⟨htau_ub, hAp_ub⟩ := evenPrime_tau_and_Ap_bounds hH hu₁' hu₂' hAp
  intro M q N sum_k τ T
  have hM_r : (8 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM8
  have hq_r : (28 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq28
  have hAp_pos : 0 < Ap := by nlinarith only [hu₁', hu₂', hAp]
  have hT_pos : 0 < T := by
    dsimp only [T, τ]
    positivity
  have hsq_Ap : Real.sqrt Ap ≤ (1907 / 10000 : ℝ) * Real.sqrt (q : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q : (0 : ℝ) ≤ (q : ℝ))]
    linarith only [hAp_ub, (Nat.cast_nonneg q : (0 : ℝ) ≤ (q : ℝ))]
  have hT_ub : T ≤ (2089 / 10000 : ℝ) * ((q : ℝ) * (M : ℝ)) := by
    dsimp only [T]
    have hm := mul_le_mul htau_ub hsq_Ap (Real.sqrt_nonneg Ap) (by positivity)
    rw [show ((219 / 200 : ℝ) * (Real.sqrt (q : ℝ) * (M : ℝ))) *
        ((1907 / 10000 : ℝ) * Real.sqrt (q : ℝ)) =
        (417633 / 2000000 : ℝ) * ((Real.sqrt (q : ℝ)) ^ 2 * (M : ℝ)) by ring,
      Real.sq_sqrt (Nat.cast_nonneg q : (0 : ℝ) ≤ (q : ℝ))] at hm
    linarith only [hm, show 0 ≤ (q : ℝ) * (M : ℝ) by positivity]
  have hN_eq := card_liftedTriSet_zero_real M q N rfl
  have hsk_eq : sum_k =
      (q : ℝ) ^ 2 * (M : ℝ) ^ 3 / 3 + (q : ℝ) ^ 2 * (M : ℝ) / 6 + (q : ℝ) * (M : ℝ) ^ 2 / 2 :=
    LaurentMoment.sum_fst_liftedTriSet_zero_real M q
  change sum_k * (Real.log T - 2 / 5) -
    (sum_k * (Real.log ((q : ℝ) * (M : ℝ)) - 3 / 2) -
      (q : ℝ) ^ 2 * (M : ℝ) ^ 3 / 9 - (q : ℝ) * (M : ℝ) ^ 2 / 4) +
    (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * Real.log 2 ≤ 0
  clear_value M q N sum_k T
  clear htau_ub hAp_ub hsq_Ap τ hM8 hq28
  have hqM224 : (224 : ℝ) ≤ (q : ℝ) * (M : ℝ) := by nlinarith only [hM_r, hq_r]
  have hlog_rew : Real.log T - 2 / 5 - (Real.log ((q : ℝ) * (M : ℝ)) - 3 / 2) =
      Real.log (T / ((q : ℝ) * (M : ℝ))) + 11 / 10 := by
    rw [Real.log_div hT_pos.ne' (by positivity)]
    ring
  have hlog_ub : Real.log (T / ((q : ℝ) * (M : ℝ))) + 11 / 10 ≤ -459 / 1000 := by
    have h1 := Real.log_le_log (by positivity) ((div_le_iff₀ (by positivity)).mpr hT_ub)
    have h2 := log_ub_via_pow23 (by norm_num : (0 : ℝ) < 2089 / 10000) (-4) 1
    rw [show (2 : ℝ) ^ (-4 : ℤ) * (3 : ℝ) ^ (1 : ℤ) = 3 / 16 by norm_num] at h2
    simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one] at h2
    linarith only [h1, h2, Real.log_two_gt_d9, Real.log_three_lt_d9]
  have hsk_ge : (q : ℝ) ^ 2 * (M : ℝ) ^ 3 / 3 ≤ sum_k := by
    rw [hsk_eq]
    linarith only [show 0 ≤ (q : ℝ) ^ 2 * (M : ℝ) / 6 + (q : ℝ) * (M : ℝ) ^ 2 / 2 by positivity]
  have hsk_nn : 0 ≤ sum_k := le_trans (by positivity) hsk_ge
  have hqM2_4 : (q : ℝ) * (M : ℝ) ^ 2 / 4 ≤ (1 / 896 : ℝ) * ((q : ℝ) ^ 2 * (M : ℝ) ^ 3) := by
    nlinarith only [mul_le_mul_of_nonneg_right hqM224 (by positivity : 0 ≤ (q : ℝ) * (M : ℝ) ^ 2)]
  have hN_pos : (0 : ℝ) < (N : ℝ) := hN_eq.symm ▸ by positivity
  have hN_ub : (N : ℝ) ≤ (1809 / 1792 : ℝ) * ((q : ℝ) * (M : ℝ) ^ 2) := by
    rw [hN_eq]
    nlinarith only [mul_le_mul_of_nonneg_right hqM224 (Nat.cast_nonneg M : (0 : ℝ) ≤ (M : ℝ)),
      mul_le_mul hqM224 hM_r (by norm_num) (by positivity)]
  have hNlog2N : (N : ℝ) * Real.log (2 * (N : ℝ)) ≤
      ((1809 / 1792 : ℝ) * (367 / 10000 : ℝ)) * ((q : ℝ) ^ 2 * (M : ℝ) ^ 3) := by
    refine nlog2n_le (by positivity) (by linarith only [hqM224]) ?_ hN_ub
      (by norm_num : (0 : ℝ) < 722 / 10000) (by linarith only [hq_r]) ?_
    · rw [hN_eq]
      linarith only [show 0 ≤ (q : ℝ) * (M : ℝ) ^ 2 + 2 * (M : ℝ) by positivity]
    · have hl_c := log_ub_via_pow23 (by norm_num : (0 : ℝ) < 722 / 10000) 1 (-3)
      rw [show (2 : ℝ) ^ (1 : ℤ) * (3 : ℝ) ^ (-3 : ℤ) = 2 / 27 by norm_num] at hl_c
      have hl_y := log_ub_via_pow23 (by linarith only [hqM224] : 0 < (q : ℝ) * (M : ℝ)) 3 3
      rw [show (2 : ℝ) ^ (3 : ℤ) * (3 : ℝ) ^ (3 : ℤ) = 216 by norm_num] at hl_y
      simp only [Int.cast_one, Int.cast_neg, Int.cast_ofNat] at hl_c hl_y
      linarith only [hl_c, hl_y, hqM224, Real.log_two_lt_d9, Real.log_three_gt_d9,
        Real.log_three_lt_d9]
  have hlog2 : (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * Real.log 2 =
      (N : ℝ) * Real.log (2 * (N : ℝ)) := by
    rw [Real.log_mul (by norm_num) hN_pos.ne']
    ring
  have hdiff : sum_k * (Real.log T - 2 / 5) - sum_k * (Real.log ((q : ℝ) * (M : ℝ)) - 3 / 2) =
      sum_k * (Real.log (T / ((q : ℝ) * (M : ℝ))) + 11 / 10) := by
    rw [← hlog_rew]
    ring
  linarith only [hlog2, hdiff, mul_le_mul_of_nonneg_left hlog_ub hsk_nn,
    mul_le_mul_of_nonpos_right hsk_ge (by norm_num : (-459 / 1000 : ℝ) ≤ 0),
    hqM2_4, hNlog2N, show 0 ≤ (q : ℝ) ^ 2 * (M : ℝ) ^ 3 by positivity]

/-- Strict Hölder $(4/3, 4)$ determinant closure inequality
$\mathrm{sum\_k} \cdot H + 4 K_4 < N (N - 1) - 2\,\mathrm{sum\_k}$ for the $2$-adic
lifted-triangle configuration ($14 \le H$, $1 \le u_1', u_2'$). -/
theorem evenPrime_main_lt_keff {H u₁' u₂' Ap : ℝ}
    (hH : 14 ≤ H) (hu₁' : 1 ≤ u₁') (hu₂' : 1 ≤ u₂') (hAp : Ap = u₁' * u₂') :
    let M : ℕ := evenPrimeStepM H
    let q : ℕ := evenPrimeSlopeQ Ap
    let N : ℕ := (LaurentZero.liftedTriSet M q 0).card
    let sum_k : ℝ := ∑ u ∈ LaurentZero.liftedTriSet M q 0, (u.1 : ℝ)
    let τ : ℝ := Real.sqrt ((M : ℝ) + 1) + Real.sqrt ((q : ℝ) * (M : ℝ) ^ 2 + 1) + 1
    let T : ℝ := τ * Real.sqrt Ap
    let L43 : ℝ := 9 / 35 * (q : ℝ) * (M : ℝ) ^ ((10 : ℝ) / 3) +
      6 / 7 * ((M : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3)
    sum_k * H + 4 * (L43 ^ ((3 : ℝ) / 4) * (2 / (15 * Ap)) ^ ((1 : ℝ) / 4) *
      (T + (u₁' + u₂') / 2) ^ ((3 : ℝ) / 2)) <
      (N : ℝ) * ((N : ℝ) - 1) - 2 * sum_k := by
  obtain ⟨hM8, hq28, _⟩ := evenPrime_step_and_n_bounds hH hu₁' hu₂' hAp
  obtain ⟨htau_ub, hAp_ub⟩ := evenPrime_tau_and_Ap_bounds hH hu₁' hu₂' hAp
  intro M q N sum_k τ T L43
  have hM_r : (8 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM8
  have hq_r : (28 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq28
  have hAp_ge1 : 1 ≤ Ap := by nlinarith only [hu₁', hu₂', hAp]
  have hAp_pos : 0 < Ap := by linarith only [hAp_ge1]
  have hM_gt : (3 / 5 : ℝ) * H + 1 / 2 < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have hH_hi : H ≤ (5 / 3 : ℝ) * ((M : ℝ) + 1 / 2) := by linarith only [hM_gt]
  have hAp_ub' : Ap ≤ (57 / 1568 : ℝ) * (q : ℝ) := hAp_ub
  have hsq_Ap : Real.sqrt Ap ≤ (1907 / 10000 : ℝ) * Real.sqrt (q : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q : (0 : ℝ) ≤ (q : ℝ))]
    linarith only [hAp_ub', (Nat.cast_nonneg q : (0 : ℝ) ≤ (q : ℝ))]
  have hAp_le := scale_A_le (k := 1) (c := 239 / 10000) (M := (M : ℝ)) (by norm_num)
    hAp_pos.le hsq_Ap (by linarith only [hM_r])
  set R : ℝ := T + (u₁' + u₂') / 2
  have hR_nn : 0 ≤ R := by
    dsimp only [R, T, τ]
    positivity
  have hR_le : R ≤ (11189 / 10000 : ℝ) * (Real.sqrt (q : ℝ) * (M : ℝ) * Real.sqrt Ap) := by
    dsimp only [R, T]
    have hsum_u : (u₁' + u₂') / 2 ≤ 1 * Ap := by
      linarith only [sum_le_prod_add_one hu₁' hu₂', hAp, hAp_ge1]
    nlinarith only [hsum_u, hAp_le, mul_le_mul_of_nonneg_right htau_ub (Real.sqrt_nonneg Ap)]
  have hN_eq := card_liftedTriSet_zero_real M q N rfl
  have hsk_eq : sum_k =
      (q : ℝ) ^ 2 * (M : ℝ) ^ 3 / 3 + (q : ℝ) ^ 2 * (M : ℝ) / 6 + (q : ℝ) * (M : ℝ) ^ 2 / 2 :=
    LaurentMoment.sum_fst_liftedTriSet_zero_real M q
  change sum_k * H + 4 * (L43 ^ ((3 : ℝ) / 4) * (2 / (15 * Ap)) ^ ((1 : ℝ) / 4) *
    R ^ ((3 : ℝ) / 2)) < (N : ℝ) * ((N : ℝ) - 1) - 2 * sum_k
  clear_value M q N sum_k R
  clear htau_ub hAp_ub hM_gt hsq_Ap hAp_le T τ hM8 hq28
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith only [hM_r]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith only [hq_r]
  have hM_half : ((M : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3) ≤
      (11535 / 10000 : ℝ) * (M : ℝ) ^ ((7 : ℝ) / 3) := by
    have hpow7 : (((M : ℝ) + 1 / 2) / (M : ℝ)) ^ (7 : ℕ) ≤ (11535 / 10000 : ℝ) ^ (3 : ℕ) :=
      (pow_le_pow_left₀ (by positivity)
        ((div_le_iff₀ hM_pos).mpr (by linarith only [hM_r]) :
          ((M : ℝ) + 1 / 2) / (M : ℝ) ≤ 17 / 16) 7).trans (by norm_num)
    have hrpow : (((M : ℝ) + 1 / 2) / (M : ℝ)) ^ ((7 : ℝ) / 3) ≤ 11535 / 10000 := by
      calc (((M : ℝ) + 1 / 2) / (M : ℝ)) ^ ((7 : ℝ) / 3)
          = ((((M : ℝ) + 1 / 2) / (M : ℝ)) ^ (7 : ℕ)) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
        _ ≤ ((11535 / 10000 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow (by positivity) hpow7 (by norm_num)
        _ = 11535 / 10000 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
    rw [show ((M : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3) =
      (((M : ℝ) + 1 / 2) / (M : ℝ)) ^ ((7 : ℝ) / 3) * (M : ℝ) ^ ((7 : ℝ) / 3) by
      rw [← Real.mul_rpow (by positivity) hM_pos.le, div_mul_cancel₀ _ hM_pos.ne']]
    exact mul_le_mul_of_nonneg_right hrpow (by positivity)
  have hL43_le : L43 ≤ (2616 / 10000 : ℝ) * (q : ℝ) * (M : ℝ) ^ ((10 : ℝ) / 3) := by
    have hqM : (224 : ℝ) ≤ (q : ℝ) * (M : ℝ) := by nlinarith only [hM_r, hq_r]
    have h1 := mul_le_mul_of_nonneg_left hM_half (by norm_num : (0 : ℝ) ≤ 6 / 7)
    have h3 := mul_le_mul_of_nonneg_left ((one_le_div (by norm_num)).mpr hqM)
      (show 0 ≤ (6 / 7 : ℝ) * ((11535 / 10000 : ℝ) * (M : ℝ) ^ ((7 : ℝ) / 3)) by positivity)
    dsimp only [L43]
    rw [show (10 : ℝ) / 3 = 1 + 7 / 3 by norm_num, Real.rpow_add hM_pos, Real.rpow_one]
    nlinarith only [h1, h3, show 0 ≤ (q : ℝ) * (M : ℝ) * (M : ℝ) ^ ((7 : ℝ) / 3) by positivity]
  have hL43_nn : 0 ≤ L43 := by
    dsimp only [L43]
    positivity
  set lhsK : ℝ := 4 * (L43 ^ ((3 : ℝ) / 4) * (2 / (15 * Ap)) ^ ((1 : ℝ) / 4) * R ^ ((3 : ℝ) / 2))
  set rhsK : ℝ := (205 / 1000 : ℝ) * (q : ℝ) ^ 2 * (M : ℝ) ^ 4
  have hrhsK_nn : 0 ≤ rhsK := by
    dsimp only [rhsK]
    positivity
  have hK4_ub : lhsK ≤ rhsK := by
    have hl4 : lhsK ^ (4 : ℕ) = 256 * (L43 ^ (3 : ℕ) * (2 / (15 * Ap)) * R ^ (6 : ℕ)) := by
      dsimp only [lhsK]
      rw [mul_pow, mul_pow, mul_pow,
        ← Real.rpow_natCast (L43 ^ ((3 : ℝ) / 4)) 4, ← Real.rpow_mul hL43_nn,
        ← Real.rpow_natCast ((2 / (15 * Ap)) ^ ((1 : ℝ) / 4)) 4,
        ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (R ^ ((3 : ℝ) / 2)) 4, ← Real.rpow_mul hR_nn]
      norm_num
    have hL3 : L43 ^ (3 : ℕ) ≤ (2616 / 10000 : ℝ) ^ 3 * (q : ℝ) ^ 3 * (M : ℝ) ^ 10 := by
      have hp := pow_le_pow_left₀ hL43_nn hL43_le 3
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ ((10 : ℝ) / 3)) 3,
        ← Real.rpow_mul hM_pos.le, show (10 : ℝ) / 3 * (3 : ℕ) = (10 : ℕ) by norm_num,
        Real.rpow_natCast] at hp
      linarith only [hp]
    have hR6 : R ^ (6 : ℕ) ≤
        (11189 / 10000 : ℝ) ^ 6 * (q : ℝ) ^ 3 * (M : ℝ) ^ 6 * Ap ^ 3 := by
      have hp := pow_le_pow_left₀ hR_nn hR_le 6
      rw [show ((11189 / 10000 : ℝ) * (Real.sqrt (q : ℝ) * (M : ℝ) * Real.sqrt Ap)) ^ (6 : ℕ) =
        (11189 / 10000 : ℝ) ^ 6 * ((Real.sqrt (q : ℝ)) ^ 2) ^ 3 * (M : ℝ) ^ 6 *
          ((Real.sqrt Ap) ^ 2) ^ 3 by ring, Real.sq_sqrt hq_pos.le, Real.sq_sqrt hAp_pos.le] at hp
      linarith only [hp]
    have hAp2 : Ap ^ 2 ≤ (57 / 1568 : ℝ) ^ 2 * (q : ℝ) ^ 2 := by
      have hp := pow_le_pow_left₀ hAp_pos.le hAp_ub' 2
      linarith only [hp, show ((57 / 1568 : ℝ) * (q : ℝ)) ^ 2 =
        (57 / 1568 : ℝ) ^ 2 * (q : ℝ) ^ 2 by ring]
    have hp4 : lhsK ^ (4 : ℕ) ≤ rhsK ^ (4 : ℕ) := by
      have hr4 : rhsK ^ (4 : ℕ) = (205 / 1000 : ℝ) ^ 4 * ((q : ℝ) ^ 8 * (M : ℝ) ^ 16) := by
        dsimp only [rhsK]
        ring
      rw [hl4, hr4]
      set cA : ℝ := 256 * (2616 / 10000 : ℝ) ^ 3 * (2 / 15) * (11189 / 10000 : ℝ) ^ 6
      have hm1 : 256 * (L43 ^ (3 : ℕ) * (2 / (15 * Ap)) * R ^ (6 : ℕ)) ≤
          cA * ((q : ℝ) ^ 6 * (M : ℝ) ^ 16 * Ap ^ 2) := by
        have hp := mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_right hL3 (by positivity : 0 ≤ 2 / (15 * Ap)))
            hR6 (by positivity) (by positivity)) (by norm_num : (0 : ℝ) ≤ 256)
        have heq : 256 * (((2616 / 10000 : ℝ) ^ 3 * (q : ℝ) ^ 3 * (M : ℝ) ^ 10) * (2 / (15 * Ap)) *
            ((11189 / 10000 : ℝ) ^ 6 * (q : ℝ) ^ 3 * (M : ℝ) ^ 6 * Ap ^ 3)) =
            cA * ((q : ℝ) ^ 6 * (M : ℝ) ^ 16 * Ap ^ 2) := by
          dsimp only [cA]
          field_simp
        linarith only [hp, heq]
      have hcA_nn : 0 ≤ cA := by
        dsimp only [cA]
        norm_num
      have hcA_ub : cA * (57 / 1568 : ℝ) ^ 2 ≤ (205 / 1000 : ℝ) ^ 4 := by
        dsimp only [cA]
        norm_num
      have hm2 := mul_le_mul_of_nonneg_left hAp2
        (mul_nonneg hcA_nn (by positivity : 0 ≤ (q : ℝ) ^ 6 * (M : ℝ) ^ 16))
      have hm3 := mul_le_mul_of_nonneg_right hcA_ub (by positivity : 0 ≤ (q : ℝ) ^ 8 * (M : ℝ) ^ 16)
      nlinarith only [hm1, hm2, hm3]
    by_contra hlt
    push Not at hlt
    linarith only [hp4, pow_lt_pow_left₀ hlt hrhsK_nn (by norm_num : 4 ≠ 0)]
  have hsk_nn : 0 ≤ sum_k := by
    rw [hsk_eq]
    positivity
  have hskH : sum_k * H ≤ sum_k * ((5 / 3 : ℝ) * ((M : ℝ) + 1 / 2)) :=
    mul_le_mul_of_nonneg_left hH_hi hsk_nn
  have hpos : 0 < ((N : ℝ) * ((N : ℝ) - 1) - 2 * sum_k) -
      (sum_k * ((5 / 3 : ℝ) * ((M : ℝ) + 1 / 2)) + rhsK) := by
    refine poly42_pos (by linarith only [hM_r] : 0 ≤ (M : ℝ) - 8)
      (by linarith only [hq_r] : 0 ≤ (q : ℝ) - 28)
      (10445872 / 25) (2117344 / 75) (35674 / 75) (57452174 / 225) (3967366 / 225)
      (273719 / 900) (12649067 / 225) (3545737 / 900) (31051 / 450) (1204966 / 225)
      (170713 / 450) (3023 / 450) (42238 / 225) (3017 / 225) (431 / 1800) ?_
    dsimp only [rhsK, poly42]
    rw [hN_eq, hsk_eq]
    ring
  linarith only [hK4_ub, hskH, hpos]

/-- Clamped form of `evenPrime_main_lt_keff` with $\tilde{a}_i = \min(u_i', T + 2)$ and
$\tilde{R} = T + (\tilde{a}_1 + \tilde{a}_2) / 2$. -/
theorem evenPrime_clamped_lt_keff {H u₁' u₂' Ap : ℝ}
    (hH : 14 ≤ H) (hu₁' : 1 ≤ u₁') (hu₂' : 1 ≤ u₂') (hAp : Ap = u₁' * u₂') :
    let M : ℕ := evenPrimeStepM H
    let q : ℕ := evenPrimeSlopeQ Ap
    let N : ℕ := (LaurentZero.liftedTriSet M q 0).card
    let τ : ℝ := Real.sqrt ((M : ℝ) + 1) + Real.sqrt ((q : ℝ) * (M : ℝ) ^ 2 + 1) + 1
    let T : ℝ := τ * Real.sqrt Ap
    let sum_k : ℝ := ∑ u ∈ LaurentZero.liftedTriSet M q 0, (u.1 : ℝ)
    let a_tilde₁ : ℝ := min u₁' (T + 2)
    let a_tilde₂ : ℝ := min u₂' (T + 2)
    let R_tilde : ℝ := T + (a_tilde₁ + a_tilde₂) / 2
    let L43 : ℝ := 9 / 35 * (q : ℝ) * (M : ℝ) ^ ((10 : ℝ) / 3) +
      6 / 7 * ((M : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3)
    let K4_clamped : ℝ := L43 ^ ((3 : ℝ) / 4) *
      (2 / (15 * (a_tilde₁ * a_tilde₂))) ^ ((1 : ℝ) / 4) * R_tilde ^ ((3 : ℝ) / 2)
    sum_k * H + 4 * K4_clamped < (N : ℝ) * ((N : ℝ) - 1) - 2 * sum_k := by
  obtain ⟨h1, h2⟩ := evenPrime_lt_T hH hu₁' hu₂' hAp
  have hmain := evenPrime_main_lt_keff hH hu₁' hu₂' hAp
  intro M q N τ T sum_k a_tilde₁ a_tilde₂ R_tilde L43 K4_clamped
  dsimp only [K4_clamped, R_tilde, a_tilde₁, a_tilde₂]
  rw [min_eq_left (by linarith only [h1] : u₁' ≤ T + 2),
    min_eq_left (by linarith only [h2] : u₂' ≤ T + 2), ← hAp]
  exact hmain

/-- Small linear-form Liouville bound $2 T + 2 + H + \min(u_1', u_2') < 24 H^2 A'$ for the
$2$-adic lifted-triangle parameter regime ($14 \le H$, $1 \le u_1', u_2'$). -/
theorem evenPrime_liouville_lt {H u₁' u₂' Ap : ℝ}
    (hH : 14 ≤ H) (hu₁' : 1 ≤ u₁') (hu₂' : 1 ≤ u₂') (hAp : Ap = u₁' * u₂') :
    let M : ℕ := evenPrimeStepM H
    let q : ℕ := evenPrimeSlopeQ Ap
    let τ : ℝ := Real.sqrt ((M : ℝ) + 1) + Real.sqrt ((q : ℝ) * (M : ℝ) ^ 2 + 1) + 1
    let T : ℝ := τ * Real.sqrt Ap
    2 * T + 2 + H + min u₁' u₂' < 24 * H ^ 2 * Ap := by
  obtain ⟨htau_ub, _⟩ := evenPrime_tau_and_Ap_bounds hH hu₁' hu₂' hAp
  intro M q τ T
  have hAp_ge1 : 1 ≤ Ap := by nlinarith only [hu₁', hu₂', hAp]
  have hM_le : (M : ℝ) ≤ (3 / 5 : ℝ) * H + 1 / 2 := Nat.floor_le (by linarith only [hH])
  have hq_le : (q : ℝ) ≤ 28 * Ap + 1 / 2 := Nat.floor_le (by linarith only [hAp_ge1])
  have hsq_q : Real.sqrt (q : ℝ) ≤ 6 * Real.sqrt Ap := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by linarith only [hAp_ge1])]
    linarith only [hq_le, hAp_ge1]
  have hprod := mul_le_mul_of_nonneg_right
    (mul_le_mul hsq_q (by linarith only [hM_le, hH] : (M : ℝ) ≤ H)
      (Nat.cast_nonneg M : (0 : ℝ) ≤ (M : ℝ)) (by positivity)) (Real.sqrt_nonneg Ap)
  have hT_HA : T ≤ 8 * (H * Ap) := by
    dsimp only [T]
    rw [show (6 * Real.sqrt Ap) * H * Real.sqrt Ap =
      6 * (H * (Real.sqrt Ap * Real.sqrt Ap)) by ring,
      Real.mul_self_sqrt (by linarith only [hAp_ge1])] at hprod
    nlinarith only [mul_le_mul_of_nonneg_right htau_ub (Real.sqrt_nonneg Ap), hprod, hH, hAp_ge1]
  have hmin_le : min u₁' u₂' ≤ Ap := hAp ▸ min_le_prod hu₁' hu₂'
  nlinarith only [hT_HA, hmin_le, hH, hAp_ge1,
    mul_le_mul_of_nonneg_right hH (mul_nonneg (by linarith only [hH] : 0 ≤ H)
      (by linarith only [hAp_ge1] : 0 ≤ Ap))]

/-! ### Hypothesis-Sharpness Counterexamples -/

/-- Necessity of the upper Schwarz exponent bound $c \le 1$: whenever $1 \le N$,
$0 \le \mathrm{sum\_k}$, and $3 \le c$, the effective Schwarz coefficient satisfies
$\frac{1 + 2 c - c^2}{4} N^2 - \frac{N}{2} - \mathrm{sum\_k} < 0$. -/
theorem keff_neg_of_three_le_c {N : ℕ} (hN : 1 ≤ N) {sum_k c : ℝ}
    (hsk : 0 ≤ sum_k) (hc : 3 ≤ c) :
    ((1 + 2 * c - c ^ 2) / 4 * (N : ℝ) ^ 2 - (N : ℝ) / 2) - sum_k < 0 := by
  have hN_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hc_quad : 1 + 2 * c - c ^ 2 ≤ -2 := by nlinarith only [hc]
  nlinarith only [hN_r, sq_nonneg (N : ℝ), hsk,
    mul_le_mul_of_nonneg_right (by linarith only [hc_quad] : (1 + 2 * c - c ^ 2) / 4 ≤ -1 / 2)
      (sq_nonneg (N : ℝ))]

/-- Sharpness of the $2$-adic slope constant $28$ in `evenPrimeSlopeQ`: doubling the slope to
$2 \cdot \mathrm{evenPrimeSlopeQ}(1) = 56$ at $(H, A') = (14, 1)$ violates the $2$-adic dimension
budget $2 N \le 24 H^2 A'$. -/
theorem double_evenPrimeSlopeQ_card_gt :
    ¬ (2 * ((LaurentZero.liftedTriSet (evenPrimeStepM 14) (2 * evenPrimeSlopeQ 1) 0).card : ℝ) ≤
      24 * (14 : ℝ) ^ 2 * 1) := by
  rw [evenPrimeStepM_fourteen, evenPrimeSlopeQ_one, LaurentZero.card_liftedTriSet]
  norm_num

end NumberTheory.DiophantineApproximation.PadicParamBnd
