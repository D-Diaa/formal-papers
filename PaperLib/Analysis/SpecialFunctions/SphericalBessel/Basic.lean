module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Spherical Bessel, Hankel, and Riccati–Bessel Functions

Complex and real analytic theory of `Complex.sphericalBesselJ`, `Complex.sphericalBesselY`,
`Complex.sphericalHankel1`, `Complex.sphericalHankel2`, their Riccati–Bessel companions
`Complex.riccatiBesselJ`, `Complex.riccatiBesselY`, and `Complex.riccatiHankel1`, exact spherical
and Riccati Wronskians, and the Rayleigh–Hankel exponential-polynomial factorizations
`Complex.hankelCoeff`, `Complex.hankelPolyFactor`, and `Complex.riccatiHankelPolyFactor`.

## Main declarations

* `Complex.sphericalBesselJTerm`, `Complex.sphericalBesselJ`, `Complex.sphericalBesselY`,
  `Complex.sphericalHankel1`, `Complex.sphericalHankel2`, `Complex.riccatiBesselJ`,
  `Complex.riccatiBesselY`, `Complex.riccatiHankel1`, `Complex.sphericalWronskian`,
  `Complex.riccatiWronskian`, `Complex.hankelCoeff`, `Complex.hankelPolyFactor`,
  `Complex.riccatiHankelPolyFactor`.
* `Complex.summable_sphericalBesselJTerm`, `Complex.hasSum_sphericalBesselJ`,
  `Complex.sphericalBesselJ_zero_eq`, `Complex.sphericalBesselJ_one_eq`,
  `Complex.mul_sphericalBesselJ_add_two`, `Complex.sphericalBesselJ_add_two`,
  `Complex.sphericalBesselY_add_two`, `Complex.sphericalHankel1_add_two`.
* `Complex.hasDerivAt_sphericalBesselJ_zero`, `Complex.hasDerivAt_sphericalBesselJ`,
  `Complex.hasDerivAt_sphericalBesselY`, `Complex.hasDerivAt_sphericalHankel1`,
  `Complex.riccatiBesselJ_eq`, `Complex.riccatiBesselY_eq`, `Complex.riccatiHankel1_eq`,
  `Complex.hasDerivAt_riccatiBesselJ`, `Complex.hasDerivAt_riccatiHankel1`.
* `Complex.sphericalWronskian_eq`, `Complex.riccatiWronskian_eq`,
  `Complex.sphericalBesselJ_ne_zero_or_riccatiBesselJ_ne_zero`,
  `Complex.norm_sphericalBesselJ_ofReal_le_norm_sphericalHankel1`,
  `Complex.norm_sphericalBesselY_ofReal_le_norm_sphericalHankel1`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Nat Topology

namespace Complex

/-! ### Definitions of spherical Bessel, Hankel, Riccati–Bessel, and Wronskian functions -/

/-- The `k`-th power-series summand `(-1)^k z^{n + 2k} / (2^k k! (2(n+k)+1)!!)` of `j_n(z)`. -/
def sphericalBesselJTerm (n k : ℕ) (z : ℂ) : ℂ :=
  (-1 : ℂ) ^ k * z ^ (n + 2 * k) / ((2 ^ k * k.factorial * (2 * (n + k) + 1)‼ : ℕ) : ℂ)

theorem sphericalBesselJTerm_def (n k : ℕ) (z : ℂ) :
    sphericalBesselJTerm n k z =
      (-1 : ℂ) ^ k * z ^ (n + 2 * k) / ((2 ^ k * k.factorial * (2 * (n + k) + 1)‼ : ℕ) : ℂ) := rfl

@[simp, grind =]
theorem sphericalBesselJTerm_zero_right (n : ℕ) (z : ℂ) :
    sphericalBesselJTerm n 0 z = z ^ n / ((2 * n + 1)‼ : ℂ) := by simp [sphericalBesselJTerm]

@[simp, grind =]
theorem sphericalBesselJTerm_succ_zero_arg (n k : ℕ) :
    sphericalBesselJTerm n (k + 1) 0 = 0 := by
  simp [sphericalBesselJTerm, zero_pow (by omega : n + 2 * (k + 1) ≠ 0)]

/-- The spherical Bessel function of the first kind `j_n(z)`, defined on `ℂ` by its power series. -/
def sphericalBesselJ (n : ℕ) (z : ℂ) : ℂ := ∑' k : ℕ, sphericalBesselJTerm n k z

theorem sphericalBesselJ_def (n : ℕ) (z : ℂ) :
    sphericalBesselJ n z = ∑' k : ℕ, sphericalBesselJTerm n k z := rfl

/-- The spherical Bessel function of the second kind `y_n(z)`,
defined recursively from `y_0, y_1`. -/
def sphericalBesselY : ℕ → ℂ → ℂ
  | 0, z => -cos z / z
  | 1, z => -cos z / z ^ 2 - sin z / z
  | n + 2, z => (2 * (n : ℂ) + 3) / z * sphericalBesselY (n + 1) z - sphericalBesselY n z

@[simp, grind =]
theorem sphericalBesselY_zero (z : ℂ) : sphericalBesselY 0 z = -cos z / z := rfl

@[simp, grind =]
theorem sphericalBesselY_one (z : ℂ) : sphericalBesselY 1 z = -cos z / z ^ 2 - sin z / z := rfl

@[simp, grind =]
theorem sphericalBesselY_add_two (n : ℕ) (z : ℂ) :
    sphericalBesselY (n + 2) z =
      (2 * (n : ℂ) + 3) / z * sphericalBesselY (n + 1) z - sphericalBesselY n z := rfl

theorem sphericalBesselY_def (n : ℕ) (z : ℂ) :
    sphericalBesselY n z = match n with
      | 0 => -cos z / z
      | 1 => -cos z / z ^ 2 - sin z / z
      | m + 2 => (2 * (m : ℂ) + 3) / z * sphericalBesselY (m + 1) z - sphericalBesselY m z := by
  rcases n with _ | _ | _ <;> rfl

@[simp, grind =]
theorem sphericalBesselY_zero_arg : ∀ n : ℕ, sphericalBesselY n 0 = 0
  | 0 | 1 => by simp
  | n + 2 => by simp [sphericalBesselY_add_two, sphericalBesselY_zero_arg]

/-- The spherical Hankel function of the first kind `h_n^{(1)}(z) = j_n(z) + i y_n(z)`. -/
def sphericalHankel1 (n : ℕ) (z : ℂ) : ℂ := sphericalBesselJ n z + I * sphericalBesselY n z

theorem sphericalHankel1_def (n : ℕ) (z : ℂ) :
    sphericalHankel1 n z = sphericalBesselJ n z + I * sphericalBesselY n z := rfl

/-- The spherical Hankel function of the second kind `h_n^{(2)}(z) = j_n(z) - i y_n(z)`. -/
def sphericalHankel2 (n : ℕ) (z : ℂ) : ℂ := sphericalBesselJ n z - I * sphericalBesselY n z

theorem sphericalHankel2_def (n : ℕ) (z : ℂ) :
    sphericalHankel2 n z = sphericalBesselJ n z - I * sphericalBesselY n z := rfl

/-- The Riccati–Bessel function of the first kind `J_n(z) = j_n(z) + z j_n'(z)`. -/
def riccatiBesselJ (n : ℕ) (z : ℂ) : ℂ := sphericalBesselJ n z + z * deriv (sphericalBesselJ n) z

theorem riccatiBesselJ_def (n : ℕ) (z : ℂ) :
    riccatiBesselJ n z = sphericalBesselJ n z + z * deriv (sphericalBesselJ n) z := rfl

/-- The Riccati–Bessel function of the second kind `Y_n(z) = y_n(z) + z y_n'(z)`. -/
def riccatiBesselY (n : ℕ) (z : ℂ) : ℂ := sphericalBesselY n z + z * deriv (sphericalBesselY n) z

theorem riccatiBesselY_def (n : ℕ) (z : ℂ) :
    riccatiBesselY n z = sphericalBesselY n z + z * deriv (sphericalBesselY n) z := rfl

/-- The Riccati–Hankel function of the first kind `H_n(z) = h_n^{(1)}(z) + z (h_n^{(1)})'(z)`. -/
def riccatiHankel1 (n : ℕ) (z : ℂ) : ℂ := sphericalHankel1 n z + z * deriv (sphericalHankel1 n) z

theorem riccatiHankel1_def (n : ℕ) (z : ℂ) :
    riccatiHankel1 n z = sphericalHankel1 n z + z * deriv (sphericalHankel1 n) z := rfl

/-- The spherical Wronskian `W(j_n, h_n^{(1)})(z)` on `ℂ`. -/
def sphericalWronskian (n : ℕ) (z : ℂ) : ℂ :=
  sphericalBesselJ n z * deriv (sphericalHankel1 n) z -
    sphericalHankel1 n z * deriv (sphericalBesselJ n) z

theorem sphericalWronskian_def (n : ℕ) (z : ℂ) :
    sphericalWronskian n z = sphericalBesselJ n z * deriv (sphericalHankel1 n) z -
      sphericalHankel1 n z * deriv (sphericalBesselJ n) z := rfl

/-- The Riccati Wronskian `j_n(z) H_n(z) - h_n^{(1)}(z) J_n(z)`. -/
def riccatiWronskian (n : ℕ) (z : ℂ) : ℂ :=
  sphericalBesselJ n z * riccatiHankel1 n z - sphericalHankel1 n z * riccatiBesselJ n z

theorem riccatiWronskian_def (n : ℕ) (z : ℂ) :
    riccatiWronskian n z =
      sphericalBesselJ n z * riccatiHankel1 n z - sphericalHankel1 n z * riccatiBesselJ n z := rfl

/-! ### Power-series summability, values at zero, and low-degree closed forms -/

theorem norm_sphericalBesselJTerm (n k : ℕ) (z : ℂ) :
    ‖sphericalBesselJTerm n k z‖ =
      ‖z‖ ^ (n + 2 * k) / ((2 ^ k * k.factorial * (2 * (n + k) + 1)‼ : ℕ) : ℝ) := by
  rw [sphericalBesselJTerm, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, norm_natCast]

private lemma factorial_le_sphericalBesselDenom (n k : ℕ) :
    (k.factorial : ℝ) ≤ ((2 ^ k * k.factorial * (2 * (n + k) + 1)‼ : ℕ) : ℝ) := by
  exact_mod_cast (calc k.factorial = 1 * k.factorial * 1 := by ring
    _ ≤ 2 ^ k * k.factorial * (2 * (n + k) + 1)‼ :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.one_le_pow k 2 (by omega)))
        (Nat.doubleFactorial_pos _))

private lemma norm_sphericalBesselJTerm_le_exp_term (n k : ℕ) (z : ℂ) :
    ‖sphericalBesselJTerm n k z‖ ≤ ‖z‖ ^ n * ((‖z‖ ^ 2) ^ k / (k.factorial : ℝ)) := by
  rw [norm_sphericalBesselJTerm, pow_add, pow_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) le_rfl
    (Nat.cast_pos.mpr (Nat.factorial_pos k)) (factorial_le_sphericalBesselDenom n k))
    (by positivity)

theorem summable_norm_sphericalBesselJTerm (n : ℕ) (z : ℂ) :
    Summable fun k : ℕ ↦ ‖sphericalBesselJTerm n k z‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_sphericalBesselJTerm_le_exp_term n · z)
    ((NormedSpace.expSeries_div_summable (𝔸 := ℝ) (‖z‖ ^ 2)).mul_left (‖z‖ ^ n))

theorem summable_sphericalBesselJTerm (n : ℕ) (z : ℂ) :
    Summable fun k : ℕ ↦ sphericalBesselJTerm n k z :=
  (summable_norm_sphericalBesselJTerm n z).of_norm

theorem hasSum_sphericalBesselJ (n : ℕ) (z : ℂ) :
    HasSum (fun k : ℕ ↦ sphericalBesselJTerm n k z) (sphericalBesselJ n z) :=
  (summable_sphericalBesselJTerm n z).hasSum

@[simp, grind =]
theorem sphericalBesselJ_zero_arg : sphericalBesselJ 0 0 = 1 := by
  rw [sphericalBesselJ, tsum_eq_single 0]
  · simp
  · intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk; simp

@[simp, grind =]
theorem sphericalBesselJ_succ_zero_arg (n : ℕ) : sphericalBesselJ (n + 1) 0 = 0 := by
  rw [sphericalBesselJ]
  exact (hasSum_zero.congr_fun fun k ↦ by
    simp [sphericalBesselJTerm, zero_pow (by omega : n + 1 + 2 * k ≠ 0)]).tsum_eq

private lemma odd_factorial_eq_pow_mul_doubleFactorial (k : ℕ) :
    (2 * k + 1).factorial = 2 ^ k * k.factorial * (2 * k + 1)‼ := by
  rw [Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul, mul_comm]

private lemma even_factorial_eq_pow_mul_doubleFactorial (n : ℕ) :
    (2 * n).factorial = 2 ^ n * n.factorial * (2 * n - 1)‼ := by
  rcases n with _ | k
  · simp
  · have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, Nat.factorial_eq_mul_doubleFactorial, ← h1, Nat.doubleFactorial_two_mul,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega]

private lemma sphericalBesselDenom_ne_zero (n k : ℕ) :
    ((2 ^ k * k.factorial * (2 * (n + k) + 1)‼ : ℕ) : ℂ) ≠ 0 := by
  exact_mod_cast mul_ne_zero (mul_ne_zero (pow_ne_zero k (by omega)) (Nat.factorial_ne_zero k))
    (Nat.doubleFactorial_pos _).ne'

theorem mul_sphericalBesselJ_zero_eq_sin (z : ℂ) : z * sphericalBesselJ 0 z = sin z :=
  ((hasSum_sphericalBesselJ 0 z).mul_left z).unique ((Complex.hasSum_sin z).congr_fun fun k ↦ by
    simp only [sphericalBesselJTerm, zero_add, ← odd_factorial_eq_pow_mul_doubleFactorial k,
      pow_succ']; ring)

/-- Closed form `j_0(z) = sin z / z` for `z ≠ 0`. -/
theorem sphericalBesselJ_zero_eq {z : ℂ} (hz : z ≠ 0) : sphericalBesselJ 0 z = sin z / z := by
  rw [eq_div_iff hz, mul_comm, mul_sphericalBesselJ_zero_eq_sin]

theorem sq_mul_sphericalBesselJ_one_eq (z : ℂ) :
    z ^ 2 * sphericalBesselJ 1 z = sin z - z * cos z := by
  have hshift := (hasSum_nat_add_iff' 1).mpr
    ((Complex.hasSum_sin z).sub ((Complex.hasSum_cos z).mul_left z))
  simp only [Finset.sum_range_one, pow_zero, pow_one, Nat.mul_zero, zero_add, Nat.factorial_one,
    Nat.factorial_zero, Nat.cast_one, one_mul, div_one, mul_one, sub_self, sub_zero] at hshift
  refine ((hasSum_sphericalBesselJ 1 z).mul_left (z ^ 2)).unique (hshift.congr_fun fun k ↦ ?_)
  have hfac1 : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1).factorial := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ]
  have hfac2 : (2 * (k + 1) + 1).factorial =
      (2 * k + 3) * (2 * k + 2) * (2 * k + 1).factorial := by
    rw [Nat.factorial_succ (2 * (k + 1)), hfac1, show 2 * (k + 1) + 1 = 2 * k + 3 by omega,
      mul_assoc]
  have hdf : (2 * (1 + k) + 1)‼ = (2 * k + 3) * (2 * k + 1)‼ := by
    rw [show 2 * (1 + k) + 1 = (2 * k + 1) + 2 by omega, Nat.doubleFactorial_add_two]
  have hexp1 : z ^ (2 * (k + 1) + 1) = z ^ 2 * z ^ (1 + 2 * k) := by rw [← pow_add]; congr 1; omega
  have hexp2 : z * ((-1 : ℂ) ^ (k + 1) * z ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℂ)) =
      (-1 : ℂ) ^ (k + 1) * (z ^ 2 * z ^ (1 + 2 * k)) / ((2 * (k + 1)).factorial : ℂ) := by
    rw [← mul_div_assoc, mul_left_comm z, show z * z ^ (2 * (k + 1)) = z ^ 2 * z ^ (1 + 2 * k) by
      rw [← pow_succ', ← pow_add]; congr 1; omega]
  have hd0 := sphericalBesselDenom_ne_zero 0 k; rw [zero_add] at hd0
  have hd4 : (2 * (k : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 2 ≠ 0)
  have hd5 : (2 * (k : ℂ) + 3) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 3 ≠ 0)
  rw [sphericalBesselJTerm, hexp1, hexp2, hfac2, hfac1,
    odd_factorial_eq_pow_mul_doubleFactorial k, hdf, pow_succ (-1 : ℂ) k]
  push_cast at hd0 ⊢; field_simp [hd0, hd4, hd5]; ring

/-- Closed form `j_1(z) = sin z / z^2 - cos z / z` for `z ≠ 0`. -/
theorem sphericalBesselJ_one_eq {z : ℂ} (hz : z ≠ 0) :
    sphericalBesselJ 1 z = sin z / z ^ 2 - cos z / z :=
  mul_left_cancel₀ (pow_ne_zero 2 hz) (by rw [sq_mul_sphericalBesselJ_one_eq]; field_simp [hz])

theorem sphericalHankel1_zero_eq {z : ℂ} (hz : z ≠ 0) :
    sphericalHankel1 0 z = exp (I * z) / (I * z) := by
  rw [sphericalHankel1, sphericalBesselJ_zero_eq hz, sphericalBesselY_zero,
    ← show cos z + sin z * I = exp (I * z) by simpa only [mul_comm z I] using cos_add_sin_I z]
  field_simp [hz, I_ne_zero]; linear_combination (-cos z) * I_sq

theorem sphericalHankel1_one_eq {z : ℂ} (hz : z ≠ 0) :
    sphericalHankel1 1 z = -exp (I * z) / z * (1 + I / z) := by
  rw [sphericalHankel1, sphericalBesselJ_one_eq hz, sphericalBesselY_one,
    ← show cos z + sin z * I = exp (I * z) by simpa only [mul_comm z I] using cos_add_sin_I z]
  field_simp [hz]; linear_combination sin z * I_sq

/-! ### Three-term contiguous recurrences -/

/-- Global polynomial-form three-term recurrence
`z * j_{n+2}(z) + z * j_n(z) = (2n + 3) * j_{n+1}(z)` valid for all `z : ℂ`. -/
theorem mul_sphericalBesselJ_add_two (n : ℕ) (z : ℂ) :
    z * sphericalBesselJ (n + 2) z + z * sphericalBesselJ n z =
      (2 * (n : ℂ) + 3) * sphericalBesselJ (n + 1) z := by
  have h1 := ((hasSum_nat_add_iff' 1).mpr (hasSum_sphericalBesselJ (n + 1) z)).mul_left
    (2 * (n : ℂ) + 3)
  have h0 := ((hasSum_nat_add_iff' 1).mpr (hasSum_sphericalBesselJ n z)).mul_left z
  simp only [Finset.sum_range_one, sphericalBesselJTerm_zero_right] at h1 h0
  have hlead : (2 * (n : ℂ) + 3) * (z ^ (n + 1) / ((2 * (n + 1) + 1)‼ : ℂ)) =
      z * (z ^ n / ((2 * n + 1)‼ : ℂ)) := by
    have hdf : (2 * (n + 1) + 1)‼ = (2 * n + 3) * (2 * n + 1)‼ := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, Nat.doubleFactorial_add_two]
    have hne1 : ((2 * n + 1)‼ : ℂ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
    have hne2 : (2 * (n : ℂ) + 3) ≠ 0 := by exact_mod_cast (by omega : 2 * n + 3 ≠ 0)
    rw [hdf, pow_succ']; push_cast; field_simp [hne1, hne2]
  have hdiff := (show
      (2 * (n : ℂ) + 3) * (sphericalBesselJ (n + 1) z - z ^ (n + 1) / ((2 * (n + 1) + 1)‼ : ℂ)) -
        z * (sphericalBesselJ n z - z ^ n / ((2 * n + 1)‼ : ℂ)) =
      (2 * (n : ℂ) + 3) * sphericalBesselJ (n + 1) z - z * sphericalBesselJ n z by
      linear_combination -hlead) ▸ h1.sub h0
  have heq : z * sphericalBesselJ (n + 2) z =
      (2 * (n : ℂ) + 3) * sphericalBesselJ (n + 1) z - z * sphericalBesselJ n z := by
    refine ((hasSum_sphericalBesselJ (n + 2) z).mul_left z).unique (hdiff.congr_fun fun k ↦ ?_)
    rw [sphericalBesselJTerm, sphericalBesselJTerm, sphericalBesselJTerm]
    have hdf1 : (2 * (n + 1 + (k + 1)) + 1)‼ =
        (2 * (n + k) + 5) * (2 * (n + (k + 1)) + 1)‼ := by
      rw [show 2 * (n + 1 + (k + 1)) + 1 = (2 * (n + (k + 1)) + 1) + 2 by omega,
        Nat.doubleFactorial_add_two, show 2 * (n + (k + 1)) + 1 + 2 = 2 * (n + k) + 5 by omega]
    have hzB : z * ((-1 : ℂ) ^ (k + 1) * z ^ (n + 2 * (k + 1))) =
        (-1 : ℂ) ^ (k + 1) * z ^ (n + 2 * k + 3) := by
      rw [mul_left_comm z, ← pow_succ', show n + 2 * (k + 1) + 1 = n + 2 * k + 3 by omega]
    have hzC : z * ((-1 : ℂ) ^ k * z ^ (n + 2 + 2 * k)) =
        (-1 : ℂ) ^ k * z ^ (n + 2 * k + 3) := by
      rw [mul_left_comm z, ← pow_succ', show n + 2 + 2 * k + 1 = n + 2 * k + 3 by omega]
    have hd0 := sphericalBesselDenom_ne_zero n (k + 1)
    have hd5 : (2 * ((n : ℂ) + k) + 5) ≠ 0 := by exact_mod_cast (by omega : 2 * (n + k) + 5 ≠ 0)
    rw [show n + 1 + 2 * (k + 1) = n + 2 * k + 3 by omega, ← mul_div_assoc z, hzC,
      ← mul_div_assoc z, hzB, show 2 * (n + 2 + k) + 1 = 2 * (n + 1 + (k + 1)) + 1 by omega, hdf1,
      pow_succ (-1 : ℂ) k, pow_succ 2 k, Nat.factorial_succ k]
    rw [pow_succ 2 k, Nat.factorial_succ k] at hd0
    push_cast at hd0 ⊢; field_simp [hd0, hd5]; ring
  linear_combination heq

theorem sphericalBesselJ_add_two (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphericalBesselJ (n + 2) z =
      (2 * (n : ℂ) + 3) / z * sphericalBesselJ (n + 1) z - sphericalBesselJ n z :=
  mul_left_cancel₀ hz (by
    have h := mul_sphericalBesselJ_add_two n z; field_simp [hz]; linear_combination h)

theorem sphericalHankel1_add_two (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphericalHankel1 (n + 2) z =
      (2 * (n : ℂ) + 3) / z * sphericalHankel1 (n + 1) z - sphericalHankel1 n z := by
  rw [sphericalHankel1, sphericalHankel1, sphericalHankel1, sphericalBesselJ_add_two n hz,
    sphericalBesselY_add_two]; ring

theorem sphericalHankel2_add_two (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphericalHankel2 (n + 2) z =
      (2 * (n : ℂ) + 3) / z * sphericalHankel2 (n + 1) z - sphericalHankel2 n z := by
  rw [sphericalHankel2, sphericalHankel2, sphericalHankel2, sphericalBesselJ_add_two n hz,
    sphericalBesselY_add_two]; ring

/-! ### Derivatives, Riccati algebraic identities, and first-order Riccati ODEs -/

private def sphericalBesselJTermDeriv (n k : ℕ) (z : ℂ) : ℂ :=
  if n + 2 * k = 0 then 0
  else (-1 : ℂ) ^ k * (((n + 2 * k : ℕ) : ℂ) * z ^ (n + 2 * k - 1)) /
    ((2 ^ k * k.factorial * (2 * (n + k) + 1)‼ : ℕ) : ℂ)

private lemma hasDerivAt_sphericalBesselJTerm (n k : ℕ) (z : ℂ) :
    HasDerivAt (sphericalBesselJTerm n k) (sphericalBesselJTermDeriv n k z) z := by
  unfold sphericalBesselJTerm sphericalBesselJTermDeriv
  split_ifs with h0
  · simp only [h0, pow_zero, mul_one]; exact hasDerivAt_const z _
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0; simp only [hm]
    exact (((hasDerivAt_pow (m + 1) z).const_mul ((-1 : ℂ) ^ k)).div_const _).congr_deriv (by
      push_cast; ring)

private lemma summable_weighted_exp_bound (n : ℕ) (R : ℝ) :
    Summable fun k : ℕ ↦ ((n + 2 * k : ℕ) : ℝ) * R ^ n * ((R ^ 2) ^ k / (k.factorial : ℝ)) := by
  have h1 := (NormedSpace.expSeries_div_summable (𝔸 := ℝ) (R ^ 2)).mul_left ((n : ℝ) * R ^ n)
  have h2 := (NormedSpace.expSeries_div_summable (𝔸 := ℝ) (R ^ 2)).mul_left (2 * R ^ (n + 2))
  have h2s : Summable fun k : ℕ ↦ 2 * (k : ℝ) * R ^ n * ((R ^ 2) ^ k / (k.factorial : ℝ)) := by
    rw [← summable_nat_add_iff 1]; refine h2.congr fun k ↦ ?_
    rw [Nat.factorial_succ, pow_succ (R ^ 2) k]
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hk1]; ring
  exact (h1.add h2s).congr fun k ↦ by push_cast; ring

private lemma hasDerivAt_sphericalBesselJ_tsum (n : ℕ) (z : ℂ) :
    HasDerivAt (sphericalBesselJ n) (∑' k : ℕ, sphericalBesselJTermDeriv n k z) z := by
  let R : ℝ := ‖z‖ + 1
  have hR_ge1 : 1 ≤ R := by dsimp [R]; linarith [norm_nonneg z]
  have hmem : z ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [R]; linarith
  refine hasDerivAt_tsum_of_isPreconnected (summable_weighted_exp_bound n R)
    Metric.isOpen_ball (convex_ball 0 R).isPreconnected
    (fun k w _ ↦ hasDerivAt_sphericalBesselJTerm n k w) (fun k w hw ↦ ?_) hmem
    (summable_sphericalBesselJTerm n z) hmem
  rw [Metric.mem_ball, dist_zero_right] at hw; unfold sphericalBesselJTermDeriv
  split_ifs with h0
  · simp only [norm_zero]; positivity
  · rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul, norm_natCast,
      norm_pow, norm_natCast]
    have hexp_le : ‖w‖ ^ (n + 2 * k - 1) ≤ R ^ (n + 2 * k) :=
      (pow_le_pow_left₀ (norm_nonneg w) hw.le _).trans (pow_le_pow_right₀ hR_ge1 (Nat.sub_le _ _))
    calc ((n + 2 * k : ℕ) : ℝ) * ‖w‖ ^ (n + 2 * k - 1) /
            ((2 ^ k * k.factorial * (2 * (n + k) + 1)‼ : ℕ) : ℝ)
        ≤ ((n + 2 * k : ℕ) : ℝ) * R ^ (n + 2 * k) / (k.factorial : ℝ) :=
          div_le_div₀ (by positivity) (by gcongr) (Nat.cast_pos.mpr (Nat.factorial_pos k))
            (factorial_le_sphericalBesselDenom n k)
      _ = ((n + 2 * k : ℕ) : ℝ) * R ^ n * ((R ^ 2) ^ k / (k.factorial : ℝ)) := by
          rw [pow_add, pow_mul]; ring

/-- Exact derivative of `Complex.sphericalBesselJ n` at the origin: `j_1'(0) = 1 / 3` and
`j_n'(0) = 0` for `n ≠ 1`. -/
theorem hasDerivAt_sphericalBesselJ_zero (n : ℕ) :
    HasDerivAt (sphericalBesselJ n) (if n = 1 then (3 : ℂ)⁻¹ else 0) 0 := by
  refine (hasDerivAt_sphericalBesselJ_tsum n 0).congr_deriv ?_
  split_ifs with hn1
  · subst hn1; rw [tsum_eq_single 0]
    · simp [sphericalBesselJTermDeriv, Nat.doubleFactorial]
    · intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp [sphericalBesselJTermDeriv]
  · refine (hasSum_zero.congr_fun fun k ↦ ?_).tsum_eq
    by_cases h0 : n + 2 * k = 0
    · simp [sphericalBesselJTermDeriv, h0]
    · simp [sphericalBesselJTermDeriv, zero_pow (by omega : n + 2 * k - 1 ≠ 0)]

theorem differentiable_sphericalBesselJ (n : ℕ) : Differentiable ℂ (sphericalBesselJ n) :=
  fun z ↦ (hasDerivAt_sphericalBesselJ_tsum n z).differentiableAt

@[fun_prop]
theorem continuous_sphericalBesselJ (n : ℕ) : Continuous (sphericalBesselJ n) :=
  (differentiable_sphericalBesselJ n).continuous

private lemma mul_tsum_sphericalBesselJTermDeriv (n : ℕ) (z : ℂ) :
    z * (∑' k : ℕ, sphericalBesselJTermDeriv n k z) =
      (n : ℂ) * sphericalBesselJ n z - z * sphericalBesselJ (n + 1) z := by
  have hsumD : Summable fun k : ℕ ↦ sphericalBesselJTermDeriv n k z := by
    by_cases hn0 : z = 0
    · subst hn0; refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.mem_singleton.not.mp hk)
      simp [sphericalBesselJTermDeriv, zero_pow (by omega : n + 2 * (m + 1) - 1 ≠ 0)]
    · have hmul : ∀ k, sphericalBesselJTermDeriv n k z =
          z⁻¹ * (((n + 2 * k : ℕ) : ℂ) * sphericalBesselJTerm n k z) := fun k ↦ by
        unfold sphericalBesselJTermDeriv sphericalBesselJTerm; split_ifs with h0
        · simp [h0]
        · field_simp [hn0]; rw [← pow_succ, show n + 2 * k - 1 + 1 = n + 2 * k by omega]
      simp_rw [hmul]; refine Summable.mul_left z⁻¹
        (Summable.of_norm_bounded (summable_weighted_exp_bound n ‖z‖) fun k ↦ ?_)
      rw [norm_mul, norm_natCast, mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_sphericalBesselJTerm_le_exp_term n k z) (by positivity)
  have hshift := (hasSum_nat_add_iff' 1).mpr
    ((hsumD.hasSum.mul_left z).sub ((hasSum_sphericalBesselJ n z).mul_left (n : ℂ)))
  have hzero_term : z * sphericalBesselJTermDeriv n 0 z -
      (n : ℂ) * sphericalBesselJTerm n 0 z = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [sphericalBesselJTermDeriv, sphericalBesselJTerm]
    · simp only [sphericalBesselJTermDeriv, sphericalBesselJTerm, Nat.mul_zero, add_zero, hn.ne',
        ↓reduceIte, pow_zero, Nat.factorial_zero, mul_one, one_mul]
      rw [← mul_div_assoc, mul_left_comm z, ← pow_succ', Nat.sub_add_cancel hn, mul_div_assoc,
        sub_self]
  simp only [Finset.sum_range_one, hzero_term, sub_zero] at hshift
  have heq : z * (∑' k : ℕ, sphericalBesselJTermDeriv n k z) - (n : ℂ) * sphericalBesselJ n z =
      -z * sphericalBesselJ (n + 1) z := by
    refine hshift.unique (((hasSum_sphericalBesselJ (n + 1) z).mul_left (-z)).congr_fun fun k ↦ ?_)
    have h0 : ¬ (n + 2 * (k + 1) = 0) := by omega
    simp only [sphericalBesselJTermDeriv, h0, ↓reduceIte, sphericalBesselJTerm]
    have hzpow1 : z * ((-1 : ℂ) ^ (k + 1) *
        (((n + 2 * (k + 1) : ℕ) : ℂ) * z ^ (n + 2 * (k + 1) - 1))) =
        (-1 : ℂ) ^ (k + 1) * ((n + 2 * (k + 1) : ℕ) : ℂ) * z ^ (n + 2 * (k + 1)) := by
      have hp : z * z ^ (n + 2 * (k + 1) - 1) = z ^ (n + 2 * (k + 1)) := by
        rw [← pow_succ', show n + 2 * (k + 1) - 1 + 1 = n + 2 * (k + 1) by omega]
      linear_combination (-1 : ℂ) ^ (k + 1) * ((n + 2 * (k + 1) : ℕ) : ℂ) * hp
    have hzpow2 : -z * ((-1 : ℂ) ^ k * z ^ (n + 1 + 2 * k)) =
        (-1 : ℂ) ^ (k + 1) * z ^ (n + 2 * (k + 1)) := by
      rw [pow_succ (-1 : ℂ) k]
      have hp : z * z ^ (n + 1 + 2 * k) = z ^ (n + 2 * (k + 1)) := by
        rw [← pow_succ', show n + 1 + 2 * k + 1 = n + 2 * (k + 1) by omega]
      linear_combination -((-1 : ℂ) ^ k) * hp
    have hd0 := sphericalBesselDenom_ne_zero n (k + 1)
    rw [show 2 * (n + (k + 1)) + 1 = 2 * (n + 1 + k) + 1 by omega, pow_succ 2 k,
      Nat.factorial_succ k] at hd0
    rw [← mul_div_assoc z, hzpow1, ← mul_div_assoc (-z), hzpow2,
      show 2 * (n + (k + 1)) + 1 = 2 * (n + 1 + k) + 1 by omega, pow_succ 2 k,
      Nat.factorial_succ k]
    push_cast at hd0 ⊢; field_simp [hd0]; ring
  linear_combination heq

/-- Lowering derivative formula `j_n'(z) = (n / z) * j_n(z) - j_{n+1}(z)` for `z ≠ 0`. -/
theorem hasDerivAt_sphericalBesselJ (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (sphericalBesselJ n)
      ((n : ℂ) / z * sphericalBesselJ n z - sphericalBesselJ (n + 1) z) z :=
  (hasDerivAt_sphericalBesselJ_tsum n z).congr_deriv <| mul_left_cancel₀ hz <| by
    rw [mul_tsum_sphericalBesselJTermDeriv]; field_simp [hz]

theorem deriv_sphericalBesselJ (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    deriv (sphericalBesselJ n) z =
      (n : ℂ) / z * sphericalBesselJ n z - sphericalBesselJ (n + 1) z :=
  (hasDerivAt_sphericalBesselJ n hz).deriv

/-- Raising derivative formula `j_{n+1}'(z) = j_n(z) - ((n + 2) / z) * j_{n+1}(z)` for `z ≠ 0`. -/
theorem hasDerivAt_sphericalBesselJ_succ (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (sphericalBesselJ (n + 1))
      (sphericalBesselJ n z - ((n : ℂ) + 2) / z * sphericalBesselJ (n + 1) z) z :=
  (hasDerivAt_sphericalBesselJ (n + 1) hz).congr_deriv <| by
    rw [sphericalBesselJ_add_two n hz]; push_cast; field_simp [hz]; ring

theorem deriv_sphericalBesselJ_succ (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    deriv (sphericalBesselJ (n + 1)) z =
      sphericalBesselJ n z - ((n : ℂ) + 2) / z * sphericalBesselJ (n + 1) z :=
  (hasDerivAt_sphericalBesselJ_succ n hz).deriv

private lemma hasDerivAt_sphericalBesselY_pair :
    ∀ n : ℕ, ∀ {z : ℂ}, z ≠ 0 →
      HasDerivAt (sphericalBesselY n)
        ((n : ℂ) / z * sphericalBesselY n z - sphericalBesselY (n + 1) z) z ∧
      HasDerivAt (sphericalBesselY (n + 1))
        (sphericalBesselY n z - ((n : ℂ) + 2) / z * sphericalBesselY (n + 1) z) z
  | 0, z, hz => ⟨((HasDerivAt.div (hasDerivAt_cos z).fun_neg (hasDerivAt_id' z) hz)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by rw [Nat.cast_zero, zero_add, sphericalBesselY_one]; field_simp [hz]; ring),
      (((HasDerivAt.div (hasDerivAt_cos z).fun_neg (hasDerivAt_pow 2 z) (pow_ne_zero 2 hz)).sub
        (HasDerivAt.div (hasDerivAt_sin z) (hasDerivAt_id' z) hz)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by rw [Nat.cast_zero, zero_add, sphericalBesselY_zero, sphericalBesselY_one]
            field_simp [hz]; ring)⟩
  | n + 1, z, hz => by
      obtain ⟨hprev0, hprev1⟩ := hasDerivAt_sphericalBesselY_pair n hz
      have hcoef : HasDerivAt (fun w : ℂ ↦ (2 * (n : ℂ) + 3) / w) (-(2 * (n : ℂ) + 3) / z ^ 2) z :=
        ((hasDerivAt_inv hz).const_mul (2 * (n : ℂ) + 3)).congr_of_eventuallyEq
          (Eventually.of_forall fun w ↦ by rw [div_eq_mul_inv]) |>.congr_deriv (by ring)
      exact ⟨hprev1.congr_deriv
          (by rw [sphericalBesselY_add_two]; push_cast; field_simp [hz]; ring),
        (((hcoef.mul hprev1).sub hprev0).congr_of_eventuallyEq
          (Eventually.of_forall fun w ↦ (sphericalBesselY_add_two n w).symm)).congr_deriv
          (by rw [sphericalBesselY_add_two]; push_cast; field_simp [hz]; ring)⟩

theorem hasDerivAt_sphericalBesselY (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (sphericalBesselY n)
      ((n : ℂ) / z * sphericalBesselY n z - sphericalBesselY (n + 1) z) z :=
  (hasDerivAt_sphericalBesselY_pair n hz).1

theorem deriv_sphericalBesselY (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    deriv (sphericalBesselY n) z =
      (n : ℂ) / z * sphericalBesselY n z - sphericalBesselY (n + 1) z :=
  (hasDerivAt_sphericalBesselY n hz).deriv

theorem hasDerivAt_sphericalBesselY_succ (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (sphericalBesselY (n + 1))
      (sphericalBesselY n z - ((n : ℂ) + 2) / z * sphericalBesselY (n + 1) z) z :=
  (hasDerivAt_sphericalBesselY_pair n hz).2

theorem deriv_sphericalBesselY_succ (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    deriv (sphericalBesselY (n + 1)) z =
      sphericalBesselY n z - ((n : ℂ) + 2) / z * sphericalBesselY (n + 1) z :=
  (hasDerivAt_sphericalBesselY_succ n hz).deriv

theorem hasDerivAt_sphericalHankel1 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (sphericalHankel1 n)
      ((n : ℂ) / z * sphericalHankel1 n z - sphericalHankel1 (n + 1) z) z :=
  ((hasDerivAt_sphericalBesselJ n hz).add ((hasDerivAt_sphericalBesselY n hz).const_mul I))
    |>.congr_deriv (by rw [sphericalHankel1, sphericalHankel1]; ring)

theorem deriv_sphericalHankel1 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    deriv (sphericalHankel1 n) z =
      (n : ℂ) / z * sphericalHankel1 n z - sphericalHankel1 (n + 1) z :=
  (hasDerivAt_sphericalHankel1 n hz).deriv

theorem hasDerivAt_sphericalHankel1_succ (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (sphericalHankel1 (n + 1))
      (sphericalHankel1 n z - ((n : ℂ) + 2) / z * sphericalHankel1 (n + 1) z) z :=
  ((hasDerivAt_sphericalBesselJ_succ n hz).add
    ((hasDerivAt_sphericalBesselY_succ n hz).const_mul I)).congr_deriv
    (by rw [sphericalHankel1, sphericalHankel1]; ring)

theorem deriv_sphericalHankel1_succ (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    deriv (sphericalHankel1 (n + 1)) z =
      sphericalHankel1 n z - ((n : ℂ) + 2) / z * sphericalHankel1 (n + 1) z :=
  (hasDerivAt_sphericalHankel1_succ n hz).deriv

/-- Algebraic Riccati–Bessel identity `J_n(z) = (n + 1) * j_n(z) - z * j_{n+1}(z)` valid for ALL
`z : ℂ` (including `z = 0`). -/
theorem riccatiBesselJ_eq (n : ℕ) (z : ℂ) :
    riccatiBesselJ n z = ((n : ℂ) + 1) * sphericalBesselJ n z - z * sphericalBesselJ (n + 1) z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [riccatiBesselJ, zero_mul, add_zero, zero_mul, sub_zero]; rcases n with _ | k <;> simp
  · rw [riccatiBesselJ, deriv_sphericalBesselJ n hz]; field_simp [hz]; ring

@[simp, grind =]
theorem riccatiBesselJ_zero_arg : riccatiBesselJ 0 0 = 1 := by simp [riccatiBesselJ_eq]

@[simp, grind =]
theorem riccatiBesselJ_succ_zero_arg (n : ℕ) : riccatiBesselJ (n + 1) 0 = 0 := by
  simp [riccatiBesselJ_eq]

theorem riccatiBesselY_eq (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    riccatiBesselY n z = ((n : ℂ) + 1) * sphericalBesselY n z - z * sphericalBesselY (n + 1) z := by
  rw [riccatiBesselY, deriv_sphericalBesselY n hz]; field_simp [hz]; ring

@[simp, grind =]
theorem riccatiBesselY_zero_arg (n : ℕ) : riccatiBesselY n 0 = 0 := by simp [riccatiBesselY]

theorem riccatiHankel1_eq (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    riccatiHankel1 n z = ((n : ℂ) + 1) * sphericalHankel1 n z - z * sphericalHankel1 (n + 1) z := by
  rw [riccatiHankel1, deriv_sphericalHankel1 n hz]; field_simp [hz]; ring

theorem riccatiHankel1_eq_add_mul_I (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    riccatiHankel1 n z = riccatiBesselJ n z + I * riccatiBesselY n z := by
  rw [riccatiHankel1_eq n hz, riccatiBesselJ_eq n z, riccatiBesselY_eq n hz, sphericalHankel1,
    sphericalHankel1]; ring

private lemma hasDerivAt_riccati_aux (n : ℕ) {f g : ℕ → ℂ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (heq : g n =ᶠ[𝓝 z] fun w ↦ ((n : ℂ) + 1) * f n w - w * f (n + 1) w)
    (hf0 : HasDerivAt (f n) ((n : ℂ) / z * f n z - f (n + 1) z) z)
    (hf1 : HasDerivAt (f (n + 1)) (f n z - ((n : ℂ) + 2) / z * f (n + 1) z) z) :
    HasDerivAt (g n) (((n : ℂ) * ((n : ℂ) + 1) / z - z) * f n z) z :=
  (((hf0.const_mul ((n : ℂ) + 1)).sub ((hasDerivAt_id' z).mul hf1)).congr_of_eventuallyEq
    heq).congr_deriv (by field_simp [hz]; ring)

/-- First-order spherical Bessel ODE for `Complex.riccatiBesselJ`:
`J_n'(z) = (n(n + 1) / z - z) * j_n(z)` for `z ≠ 0`. -/
theorem hasDerivAt_riccatiBesselJ (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (riccatiBesselJ n) (((n : ℂ) * ((n : ℂ) + 1) / z - z) * sphericalBesselJ n z) z :=
  hasDerivAt_riccati_aux n hz (Eventually.of_forall fun w ↦ riccatiBesselJ_eq n w)
    (hasDerivAt_sphericalBesselJ n hz) (hasDerivAt_sphericalBesselJ_succ n hz)

theorem deriv_riccatiBesselJ (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    deriv (riccatiBesselJ n) z = (((n : ℂ) * ((n : ℂ) + 1) / z - z) * sphericalBesselJ n z) :=
  (hasDerivAt_riccatiBesselJ n hz).deriv

theorem hasDerivAt_riccatiBesselY (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (riccatiBesselY n) (((n : ℂ) * ((n : ℂ) + 1) / z - z) * sphericalBesselY n z) z :=
  hasDerivAt_riccati_aux n hz
    (by filter_upwards [eventually_ne_nhds hz] with w hw using riccatiBesselY_eq n hw)
    (hasDerivAt_sphericalBesselY n hz) (hasDerivAt_sphericalBesselY_succ n hz)

theorem deriv_riccatiBesselY (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    deriv (riccatiBesselY n) z = (((n : ℂ) * ((n : ℂ) + 1) / z - z) * sphericalBesselY n z) :=
  (hasDerivAt_riccatiBesselY n hz).deriv

/-- First-order spherical Bessel ODE for `Complex.riccatiHankel1`:
`H_n'(z) = (n(n + 1) / z - z) * h_n^{(1)}(z)` for `z ≠ 0`. -/
theorem hasDerivAt_riccatiHankel1 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (riccatiHankel1 n) (((n : ℂ) * ((n : ℂ) + 1) / z - z) * sphericalHankel1 n z) z :=
  hasDerivAt_riccati_aux n hz
    (by filter_upwards [eventually_ne_nhds hz] with w hw using riccatiHankel1_eq n hw)
    (hasDerivAt_sphericalHankel1 n hz) (hasDerivAt_sphericalHankel1_succ n hz)

theorem deriv_riccatiHankel1 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    deriv (riccatiHankel1 n) z = (((n : ℂ) * ((n : ℂ) + 1) / z - z) * sphericalHankel1 n z) :=
  (hasDerivAt_riccatiHankel1 n hz).deriv

/-! ### Exact spherical and Riccati Wronskians and absence of common zeros -/

theorem riccatiWronskian_eq_mul_sphericalWronskian (n : ℕ) (z : ℂ) :
    riccatiWronskian n z = z * sphericalWronskian n z := by
  rw [riccatiWronskian, sphericalWronskian, riccatiHankel1, riccatiBesselJ]; ring

private lemma cross_wronskian_eq (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphericalHankel1 n z * sphericalBesselJ (n + 1) z -
      sphericalBesselJ n z * sphericalHankel1 (n + 1) z = I / z ^ 2 := by
  induction n with
  | zero =>
      rw [sphericalHankel1, sphericalHankel1, sphericalBesselJ_zero_eq hz,
        sphericalBesselJ_one_eq hz, sphericalBesselY_zero, sphericalBesselY_one]
      field_simp [hz]; linear_combination I * z * cos_sq_add_sin_sq z
  | succ m ih =>
      rw [sphericalBesselJ_add_two m hz, sphericalHankel1_add_two m hz]; linear_combination ih

/-- Exact evaluation of the spherical Wronskian: `W(j_n, h_n^{(1)})(z) = I / z^2` for `z ≠ 0`. -/
theorem sphericalWronskian_eq (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphericalWronskian n z = I / z ^ 2 := by
  rw [sphericalWronskian, deriv_sphericalHankel1 n hz, deriv_sphericalBesselJ n hz]
  linear_combination cross_wronskian_eq n hz

theorem sphericalWronskian_ne_zero (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphericalWronskian n z ≠ 0 := by
  rw [sphericalWronskian_eq n hz]; exact div_ne_zero I_ne_zero (pow_ne_zero 2 hz)

theorem norm_sphericalWronskian (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ‖sphericalWronskian n z‖ = 1 / ‖z‖ ^ 2 := by
  rw [sphericalWronskian_eq n hz, norm_div, norm_I, norm_pow]

/-- Exact evaluation of the Riccati Wronskian: `j_n H_n - h_n^{(1)} J_n = I / z` for `z ≠ 0`. -/
theorem riccatiWronskian_eq (n : ℕ) {z : ℂ} (hz : z ≠ 0) : riccatiWronskian n z = I / z := by
  rw [riccatiWronskian_eq_mul_sphericalWronskian, sphericalWronskian_eq n hz]; field_simp [hz]

theorem riccatiWronskian_ne_zero (n : ℕ) {z : ℂ} (hz : z ≠ 0) : riccatiWronskian n z ≠ 0 := by
  rw [riccatiWronskian_eq n hz]; exact div_ne_zero I_ne_zero hz

theorem riccatiWronskian_symm_eq (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    riccatiBesselJ n z * sphericalHankel1 n z - riccatiHankel1 n z * sphericalBesselJ n z =
      -I / z := by
  have h := riccatiWronskian_eq n hz; rw [riccatiWronskian] at h; linear_combination -h

/-- For every `z ≠ 0`, `sphericalBesselJ n z` and `riccatiBesselJ n z` cannot both vanish. -/
theorem sphericalBesselJ_ne_zero_or_riccatiBesselJ_ne_zero (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphericalBesselJ n z ≠ 0 ∨ riccatiBesselJ n z ≠ 0 := by
  by_contra! h; exact riccatiWronskian_ne_zero n hz (by simp [riccatiWronskian, h.1, h.2])

/-! ### Real-argument symmetries and Hankel modulus bounds -/

@[simp, grind =]
theorem sphericalBesselJ_ofReal_im_eq_zero (n : ℕ) (t : ℝ) :
    (sphericalBesselJ n (t : ℂ)).im = 0 := by
  have h := imCLM.map_tsum (summable_sphericalBesselJTerm n (t : ℂ))
  dsimp only [imCLM_apply] at h; rw [sphericalBesselJ, h]
  exact (hasSum_zero.congr_fun fun k ↦ by
    rw [show sphericalBesselJTerm n k (t : ℂ) = (((-1 : ℝ) ^ k * t ^ (n + 2 * k) /
      ((2 ^ k * k.factorial * (2 * (n + k) + 1)‼ : ℕ) : ℝ) : ℝ) : ℂ) by
        rw [sphericalBesselJTerm]; push_cast; rfl, ofReal_im]).tsum_eq

@[simp, grind =]
theorem sphericalBesselY_ofReal_im_eq_zero : ∀ (n : ℕ) (t : ℝ), (sphericalBesselY n (t : ℂ)).im = 0
  | 0, t => by rw [show sphericalBesselY 0 (t : ℂ) = ((-Real.cos t / t : ℝ) : ℂ) by
      simp [sphericalBesselY], ofReal_im]
  | 1, t => by rw [show sphericalBesselY 1 (t : ℂ) =
      ((-Real.cos t / t ^ 2 - Real.sin t / t : ℝ) : ℂ) by simp [sphericalBesselY], ofReal_im]
  | n + 2, t => by
      rcases eq_or_ne t 0 with rfl | ht
      · simp
      · have hcoef : ((2 * (n : ℂ) + 3) / (t : ℂ)).im = 0 := by
          rw [show (2 * (n : ℂ) + 3) / (t : ℂ) = (((2 * (n : ℝ) + 3) / t : ℝ) : ℂ) by
            push_cast; rfl, ofReal_im]
        rw [sphericalBesselY_add_two, sub_im, mul_im, hcoef,
          sphericalBesselY_ofReal_im_eq_zero (n + 1) t, sphericalBesselY_ofReal_im_eq_zero n t]
        ring

@[simp, grind =]
theorem riccatiBesselJ_ofReal_im_eq_zero (n : ℕ) (t : ℝ) : (riccatiBesselJ n (t : ℂ)).im = 0 := by
  have hc : ((n : ℂ) + 1).im = 0 := by
    rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, ofReal_im]
  rw [riccatiBesselJ_eq, sub_im, mul_im, mul_im, hc, ofReal_im,
    sphericalBesselJ_ofReal_im_eq_zero, sphericalBesselJ_ofReal_im_eq_zero]; ring

@[simp, grind =]
theorem riccatiBesselY_ofReal_im_eq_zero (n : ℕ) (t : ℝ) : (riccatiBesselY n (t : ℂ)).im = 0 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · have hc : ((n : ℂ) + 1).im = 0 := by
      rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, ofReal_im]
    rw [riccatiBesselY_eq n (ofReal_ne_zero.mpr ht), sub_im, mul_im, mul_im, hc, ofReal_im,
      sphericalBesselY_ofReal_im_eq_zero, sphericalBesselY_ofReal_im_eq_zero]; ring

private lemma norm_le_norm_add_I_mul_of_im_eq_zero {a b : ℂ} (ha : a.im = 0) (hb : b.im = 0) :
    ‖a‖ ≤ ‖a + I * b‖ ∧ ‖b‖ ≤ ‖a + I * b‖ := by
  have ha_eq : a = (a.re : ℂ) := ext rfl (by simpa using ha)
  have hb_eq : b = (b.re : ℂ) := ext rfl (by simpa using hb)
  have hsq : ‖a + I * b‖ ^ 2 = a.re ^ 2 + b.re ^ 2 := by
    conv_lhs => rw [ha_eq, hb_eq, mul_comm I, norm_add_mul_I]
    exact Real.sq_sqrt (by positivity)
  have ha_sq : ‖a‖ ^ 2 = a.re ^ 2 := by
    conv_lhs => rw [ha_eq, norm_real, Real.norm_eq_abs]; exact sq_abs a.re
  have hb_sq : ‖b‖ ^ 2 = b.re ^ 2 := by
    conv_lhs => rw [hb_eq, norm_real, Real.norm_eq_abs]; exact sq_abs b.re
  exact ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg b.re]),
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg a.re])⟩

theorem norm_sphericalBesselJ_ofReal_le_norm_sphericalHankel1 (n : ℕ) (t : ℝ) :
    ‖sphericalBesselJ n (t : ℂ)‖ ≤ ‖sphericalHankel1 n (t : ℂ)‖ :=
  (norm_le_norm_add_I_mul_of_im_eq_zero (sphericalBesselJ_ofReal_im_eq_zero n t)
    (sphericalBesselY_ofReal_im_eq_zero n t)).1

theorem norm_sphericalBesselY_ofReal_le_norm_sphericalHankel1 (n : ℕ) (t : ℝ) :
    ‖sphericalBesselY n (t : ℂ)‖ ≤ ‖sphericalHankel1 n (t : ℂ)‖ :=
  (norm_le_norm_add_I_mul_of_im_eq_zero (sphericalBesselJ_ofReal_im_eq_zero n t)
    (sphericalBesselY_ofReal_im_eq_zero n t)).2

theorem norm_riccatiBesselJ_ofReal_le_norm_riccatiHankel1 (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    ‖riccatiBesselJ n (t : ℂ)‖ ≤ ‖riccatiHankel1 n (t : ℂ)‖ := by
  rw [riccatiHankel1_eq_add_mul_I n (ofReal_ne_zero.mpr ht)]
  exact (norm_le_norm_add_I_mul_of_im_eq_zero (riccatiBesselJ_ofReal_im_eq_zero n t)
    (riccatiBesselY_ofReal_im_eq_zero n t)).1

theorem norm_riccatiBesselY_ofReal_le_norm_riccatiHankel1 (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    ‖riccatiBesselY n (t : ℂ)‖ ≤ ‖riccatiHankel1 n (t : ℂ)‖ := by
  rw [riccatiHankel1_eq_add_mul_I n (ofReal_ne_zero.mpr ht)]
  exact (norm_le_norm_add_I_mul_of_im_eq_zero (riccatiBesselJ_ofReal_im_eq_zero n t)
    (riccatiBesselY_ofReal_im_eq_zero n t)).2

/-! ### Rayleigh–Hankel coefficients and entire exponential-polynomial factors -/

/-- The Rayleigh–Hankel polynomial coefficient `a_{n,m} = (n + m)! / (m! (n - m)!)` for `m ≤ n`. -/
def hankelCoeff (n m : ℕ) : ℕ :=
  if m ≤ n then (n + m).factorial / (m.factorial * (n - m).factorial) else 0

theorem hankelCoeff_def (n m : ℕ) : hankelCoeff n m =
    if m ≤ n then (n + m).factorial / (m.factorial * (n - m).factorial) else 0 := rfl

private lemma factorial_mul_sub_dvd_add_factorial {n m : ℕ} (hm : m ≤ n) :
    m.factorial * (n - m).factorial ∣ (n + m).factorial := by
  have hchoose := Nat.choose_mul_factorial_mul_factorial (n := n + m) (k := 2 * m) (by omega)
  rw [show n + m - 2 * m = n - m by omega] at hchoose
  exact ⟨(n + m).choose (2 * m) * 2 ^ m * (2 * m - 1)‼, by
    rw [← hchoose, even_factorial_eq_pow_mul_doubleFactorial m]; ring⟩

theorem hankelCoeff_mul_factorial {n m : ℕ} (hm : m ≤ n) :
    hankelCoeff n m * m.factorial * (n - m).factorial = (n + m).factorial := by
  simp only [hankelCoeff, hm, ↓reduceIte, mul_assoc]
  exact Nat.div_mul_cancel (factorial_mul_sub_dvd_add_factorial hm)

@[simp, grind =]
theorem hankelCoeff_of_lt {n m : ℕ} (h : n < m) : hankelCoeff n m = 0 := by
  simp [hankelCoeff, show ¬ m ≤ n by omega]

@[simp, grind =]
theorem hankelCoeff_zero_right (n : ℕ) : hankelCoeff n 0 = 1 := by
  have h := hankelCoeff_mul_factorial (Nat.zero_le n)
  simp only [Nat.factorial_zero, mul_one, Nat.sub_zero, add_zero] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos n) (by simpa using h)

@[simp, grind =]
theorem hankelCoeff_self (n : ℕ) : hankelCoeff n n = 2 ^ n * (2 * n - 1)‼ := by
  have h := hankelCoeff_mul_factorial (le_refl n)
  simp only [Nat.sub_self, Nat.factorial_zero, mul_one, ← two_mul] at h
  rw [even_factorial_eq_pow_mul_doubleFactorial n,
    show 2 ^ n * n.factorial * (2 * n - 1)‼ = (2 ^ n * (2 * n - 1)‼) * n.factorial by ring] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos n) h

private lemma hankelCoeff_add_two_succ {n m : ℕ} (hm : m ≤ n) :
    hankelCoeff (n + 2) (m + 1) =
      2 * (2 * n + 3) * hankelCoeff (n + 1) m + hankelCoeff n (m + 1) := by
  apply Nat.eq_of_mul_eq_mul_right (mul_pos (Nat.factorial_pos (m + 1))
    (Nat.factorial_pos (n + 1 - m)))
  have hL : hankelCoeff (n + 2) (m + 1) * ((m + 1).factorial * (n + 1 - m).factorial) =
      (n + m + 3).factorial := by
    have h := hankelCoeff_mul_factorial (n := n + 2) (m := m + 1) (by omega)
    rw [show n + 2 - (m + 1) = n + 1 - m by omega, show n + 2 + (m + 1) = n + m + 3 by omega] at h
    simpa only [mul_assoc] using h
  have hR1 : 2 * (2 * n + 3) * hankelCoeff (n + 1) m *
      ((m + 1).factorial * (n + 1 - m).factorial) =
      2 * (2 * n + 3) * (m + 1) * (n + m + 1).factorial := by
    have h := hankelCoeff_mul_factorial (n := n + 1) (m := m) (by omega)
    rw [show n + 1 + m = n + m + 1 by omega] at h
    rw [Nat.factorial_succ m]; linear_combination 2 * (2 * n + 3) * (m + 1) * h
  have hR2 : hankelCoeff n (m + 1) * ((m + 1).factorial * (n + 1 - m).factorial) =
      (n + 1 - m) * (n - m) * (n + m + 1).factorial := by
    rcases eq_or_lt_of_le hm with rfl | hlt
    · simp
    · have h := hankelCoeff_mul_factorial (n := n) (m := m + 1) (by omega)
      rw [show n + (m + 1) = n + m + 1 by omega] at h
      have hs1 : n + 1 - m = (n - m) + 1 := by omega
      have hs2 : n - m = (n - (m + 1)) + 1 := by omega
      have hfac : (n + 1 - m).factorial =
          (n + 1 - m) * (n - m) * (n - (m + 1)).factorial := by
        conv_lhs => rw [hs1, Nat.factorial_succ, hs2, Nat.factorial_succ]
        rw [← hs2, ← hs1, mul_assoc]
      rw [hfac]; linear_combination (n + 1 - m) * (n - m) * h
  have htop : (n + m + 3).factorial = (n + m + 3) * (n + m + 2) * (n + m + 1).factorial := by
    rw [show n + m + 3 = (n + m + 2) + 1 by omega, Nat.factorial_succ,
      show n + m + 2 = (n + m + 1) + 1 by omega, Nat.factorial_succ, mul_assoc]
  rw [add_mul, hL, hR1, hR2, ← add_mul, htop]; congr 1; zify [hm, (by omega : m ≤ n + 1)]; ring

/-- Entire exponential-polynomial factor `P_n(z)` with `z^{n+1} * h_n^{(1)}(z) = P_n(z)` (`z ≠ 0`).
-/
def hankelPolyFactor (n : ℕ) (z : ℂ) : ℂ :=
  (-I) ^ (n + 1) * exp (I * z) *
    ∑ m ∈ Finset.range (n + 1), ((hankelCoeff n m : ℂ) / (2 : ℂ) ^ m) * I ^ m * z ^ (n - m)

theorem hankelPolyFactor_def (n : ℕ) (z : ℂ) :
    hankelPolyFactor n z = (-I) ^ (n + 1) * exp (I * z) *
      ∑ m ∈ Finset.range (n + 1), ((hankelCoeff n m : ℂ) / (2 : ℂ) ^ m) * I ^ m * z ^ (n - m) := rfl

/-- Entire exponential-polynomial factor `Q_n(z) = (n + 1) * P_n(z) - P_{n+1}(z)` on `ℂ`. -/
def riccatiHankelPolyFactor (n : ℕ) (z : ℂ) : ℂ :=
  ((n : ℂ) + 1) * hankelPolyFactor n z - hankelPolyFactor (n + 1) z

theorem riccatiHankelPolyFactor_def (n : ℕ) (z : ℂ) :
    riccatiHankelPolyFactor n z =
      ((n : ℂ) + 1) * hankelPolyFactor n z - hankelPolyFactor (n + 1) z := rfl

@[fun_prop]
theorem continuous_hankelPolyFactor (n : ℕ) : Continuous (hankelPolyFactor n) := by
  unfold hankelPolyFactor; fun_prop

@[fun_prop]
theorem continuous_riccatiHankelPolyFactor (n : ℕ) : Continuous (riccatiHankelPolyFactor n) := by
  unfold riccatiHankelPolyFactor; fun_prop

@[simp, grind =]
theorem hankelPolyFactor_zero (n : ℕ) : hankelPolyFactor n 0 = -I * ((2 * n - 1)‼ : ℂ) := by
  rw [hankelPolyFactor, mul_zero, exp_zero, mul_one, Finset.sum_range_succ,
    Finset.sum_eq_zero (fun m hm ↦ by
      simp [zero_pow (by have := Finset.mem_range.mp hm; omega : n - m ≠ 0)]),
    zero_add, Nat.sub_self, pow_zero, mul_one, hankelCoeff_self]
  push_cast; rw [mul_div_cancel_left₀ _ (pow_ne_zero n two_ne_zero), pow_succ (-I) n]
  have hI : (-I) ^ n * I ^ n = 1 := by
    rw [← mul_pow, show (-I) * I = (1 : ℂ) by linear_combination -I_sq, one_pow]
  linear_combination (-I * ((2 * n - 1)‼ : ℂ)) * hI

@[simp, grind =]
theorem riccatiHankelPolyFactor_zero (n : ℕ) :
    riccatiHankelPolyFactor n 0 = I * (n : ℂ) * ((2 * n - 1)‼ : ℂ) := by
  rw [riccatiHankelPolyFactor, hankelPolyFactor_zero, hankelPolyFactor_zero]
  rcases n with _ | k
  · simp
  · rw [show 2 * (k + 2) - 1 = (2 * k + 1) + 2 by omega, Nat.doubleFactorial_add_two,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega]; push_cast; ring

private lemma hankelPolyFactor_recurrence (n : ℕ) (z : ℂ) :
    hankelPolyFactor (n + 2) z =
      (2 * (n : ℂ) + 3) * hankelPolyFactor (n + 1) z - z ^ 2 * hankelPolyFactor n z := by
  unfold hankelPolyFactor
  have hpow1 : (-I) ^ (n + 2) = I * (-I) ^ (n + 3) := by
    rw [pow_succ (-I) (n + 2)]; linear_combination ((-I) ^ (n + 2)) * I_sq
  have hpow0 : (-I) ^ (n + 1) = -(-I) ^ (n + 3) := by
    rw [show n + 3 = (n + 1) + 2 by omega, pow_add]; linear_combination ((-I) ^ (n + 1)) * I_sq
  rw [hpow1, hpow0]
  let f (d m : ℕ) : ℂ := ((hankelCoeff d m : ℂ) / (2 : ℂ) ^ m) * I ^ m * z ^ (d - m)
  suffices hpoly : (∑ m ∈ Finset.range (n + 3), f (n + 2) m) =
      (2 * (n : ℂ) + 3) * I * (∑ m ∈ Finset.range (n + 2), f (n + 1) m) +
      z ^ 2 * (∑ m ∈ Finset.range (n + 1), f n m) by
    change (-I) ^ (n + 3) * exp (I * z) * (∑ m ∈ Finset.range (n + 3), f (n + 2) m) =
      (2 * (n : ℂ) + 3) * ((I * (-I) ^ (n + 3)) * exp (I * z) *
        ∑ m ∈ Finset.range (n + 2), f (n + 1) m) -
      z ^ 2 * ((-(-I) ^ (n + 3)) * exp (I * z) * ∑ m ∈ Finset.range (n + 1), f n m)
    rw [hpoly]; ring
  have hLHS : ∑ m ∈ Finset.range (n + 3), f (n + 2) m =
      (∑ m ∈ Finset.range (n + 1), f (n + 2) (m + 1)) + f (n + 2) (n + 2) + f (n + 2) 0 := by
    rw [Finset.sum_range_succ _ (n + 2), Finset.sum_range_succ' _ (n + 1)]; ring
  have hRHS2 : ∑ m ∈ Finset.range (n + 1), f n m =
      (∑ m ∈ Finset.range (n + 1), f n (m + 1)) + f n 0 := by
    rw [Finset.sum_range_succ' _ n, Finset.sum_range_succ _ n]; simp [f]
  rw [hLHS, Finset.sum_range_succ _ (n + 1), hRHS2, mul_add, mul_add, Finset.mul_sum,
    Finset.mul_sum]
  have hmid : (∑ m ∈ Finset.range (n + 1), f (n + 2) (m + 1)) =
      (∑ m ∈ Finset.range (n + 1), (2 * (n : ℂ) + 3) * I * f (n + 1) m) +
        ∑ m ∈ Finset.range (n + 1), z ^ 2 * f n (m + 1) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    dsimp only [f]
    rw [hankelCoeff_add_two_succ hm_le, show n + 2 - (m + 1) = n + 1 - m by omega,
      pow_succ (2 : ℂ) m, pow_succ I m]
    have h2m : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
    rcases eq_or_lt_of_le hm_le with rfl | hlt
    · rw [hankelCoeff_of_lt (Nat.lt_succ_self m)]; push_cast; field_simp [h2m]; ring
    · have hzpow : z ^ (n + 1 - m) = z ^ 2 * z ^ (n - (m + 1)) := by
        rw [← pow_add]; congr 1; omega
      push_cast; rw [hzpow]; field_simp [h2m]
  have htop : f (n + 2) (n + 2) = (2 * (n : ℂ) + 3) * I * f (n + 1) (n + 1) := by
    dsimp only [f]; simp only [Nat.sub_self, pow_zero, mul_one, hankelCoeff_self]
    rw [show 2 * (n + 2) - 1 = (2 * n + 1) + 2 by omega, Nat.doubleFactorial_add_two,
      show 2 * (n + 1) - 1 = 2 * n + 1 by omega]; push_cast
    rw [mul_div_cancel_left₀ _ (pow_ne_zero (n + 2) two_ne_zero),
      mul_div_cancel_left₀ _ (pow_ne_zero (n + 1) two_ne_zero), pow_succ I (n + 1)]; ring
  have hbot : f (n + 2) 0 = z ^ 2 * f n 0 := by
    dsimp only [f]
    simp only [hankelCoeff_zero_right, Nat.cast_one, pow_zero, div_one, mul_one, one_mul,
      Nat.sub_zero, ← pow_add, add_comm 2 n]
  rw [hmid, htop, hbot]; ring

private lemma mul_pow_sphericalHankel1_pair :
    ∀ n : ℕ, ∀ {z : ℂ}, z ≠ 0 →
      z ^ (n + 1) * sphericalHankel1 n z = hankelPolyFactor n z ∧
      z ^ (n + 2) * sphericalHankel1 (n + 1) z = hankelPolyFactor (n + 1) z
  | 0, z, hz => ⟨by
      rw [zero_add, pow_one, sphericalHankel1_zero_eq hz, hankelPolyFactor]
      simp only [zero_add, pow_one, Finset.sum_range_one, hankelCoeff_zero_right, Nat.cast_one,
        pow_zero, div_one, mul_one, Nat.sub_zero]
      field_simp [hz, I_ne_zero]; rw [I_sq]; ring, by
      rw [zero_add, sphericalHankel1_one_eq hz, hankelPolyFactor, Finset.sum_range_succ,
        Finset.sum_range_one]
      have hc11 : hankelCoeff 1 1 = 2 := hankelCoeff_self 1
      simp only [zero_add, hankelCoeff_zero_right, hc11, Nat.cast_one, Nat.cast_ofNat, pow_zero,
        div_one, mul_one, Nat.sub_zero, pow_one, div_self (two_ne_zero : (2 : ℂ) ≠ 0), one_mul,
        Nat.sub_self, show (-I) ^ 2 = (-1 : ℂ) by linear_combination I_sq]
      field_simp [hz]⟩
  | n + 1, z, hz => by
      obtain ⟨hp0, hp1⟩ := mul_pow_sphericalHankel1_pair n hz
      refine ⟨hp1, ?_⟩
      rw [sphericalHankel1_add_two n hz, hankelPolyFactor_recurrence n z]
      have h1 : z ^ (n + 3) * ((2 * (n : ℂ) + 3) / z * sphericalHankel1 (n + 1) z) =
          (2 * (n : ℂ) + 3) * (z ^ (n + 2) * sphericalHankel1 (n + 1) z) := by
        rw [show n + 3 = (n + 2) + 1 by omega, pow_succ]; field_simp [hz]
      have h2 : z ^ (n + 3) * sphericalHankel1 n z =
          z ^ 2 * (z ^ (n + 1) * sphericalHankel1 n z) := by
        rw [show n + 3 = 2 + (n + 1) by omega, pow_add, mul_assoc]
      rw [mul_sub, h1, h2, hp1, hp0]

/-- Removable-pole factorization `z ^ (n + 1) * h_n^{(1)}(z) = P_n(z)` for `z ≠ 0`. -/
theorem mul_pow_sphericalHankel1_eq_hankelPolyFactor (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    z ^ (n + 1) * sphericalHankel1 n z = hankelPolyFactor n z :=
  (mul_pow_sphericalHankel1_pair n hz).1

theorem sphericalHankel1_eq_hankelPolyFactor_div (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphericalHankel1 n z = hankelPolyFactor n z / z ^ (n + 1) := by
  rw [eq_div_iff (pow_ne_zero (n + 1) hz), mul_comm]
  exact mul_pow_sphericalHankel1_eq_hankelPolyFactor n hz

/-- Removable-pole factorization `z ^ (n + 1) * H_n(z) = Q_n(z)` for `z ≠ 0`. -/
theorem mul_pow_riccatiHankel1_eq_riccatiHankelPolyFactor (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    z ^ (n + 1) * riccatiHankel1 n z = riccatiHankelPolyFactor n z := by
  rw [riccatiHankel1_eq n hz, riccatiHankelPolyFactor,
    ← mul_pow_sphericalHankel1_eq_hankelPolyFactor n hz,
    ← mul_pow_sphericalHankel1_eq_hankelPolyFactor (n + 1) hz, pow_succ']; ring

theorem riccatiHankel1_eq_riccatiHankelPolyFactor_div (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    riccatiHankel1 n z = riccatiHankelPolyFactor n z / z ^ (n + 1) := by
  rw [eq_div_iff (pow_ne_zero (n + 1) hz), mul_comm]
  exact mul_pow_riccatiHankel1_eq_riccatiHankelPolyFactor n hz

end Complex
