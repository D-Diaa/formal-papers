module

public import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Asymptotic Bounds, Regularized Factors, and Radial Shell Integrals for Spherical Bessel Functions

Regularized entire spherical and Riccati–Bessel factors `Complex.sphericalBesselJReg` and
`Complex.riccatiBesselJReg`, quantitative small-argument bounds and nonvanishing on `‖z‖ ≤ 1`
and `‖z‖ ≤ 1/2`, small-argument pole bounds for `Complex.sphericalHankel1` and
`Complex.riccatiHankel1`, large-argument real oscillation bounds, conjugation symmetries,
continuity on `{0}ᶜ`, and singular inverse-power radial shell integrals.

## Main declarations

* `Complex.sphericalBesselJRegTerm`, `Complex.sphericalBesselJReg`, `Complex.riccatiBesselJReg`,
  `Complex.sphericalBesselJ_eq_pow_mul_reg`, `Complex.riccatiBesselJ_eq_pow_mul_reg`,
  `Complex.sphericalBesselJReg_zero_arg`, `Complex.riccatiBesselJReg_zero_arg`,
  `Complex.continuous_sphericalBesselJReg`, `Complex.continuous_riccatiBesselJReg`.
* `Complex.norm_sphericalBesselJ_sub_leading_le`,
  `Complex.norm_sphericalBesselJ_le_of_norm_le_one`,
  `Complex.norm_riccatiBesselJ_sub_leading_le`,
  `Complex.norm_riccatiBesselJ_le_of_norm_le_one`,
  `Complex.norm_sphericalBesselJ_ge_of_norm_le_half`,
  `Complex.norm_riccatiBesselJ_ge_of_norm_le_half`,
  `Complex.sphericalBesselJ_ne_zero_of_norm_le_half`,
  `Complex.riccatiBesselJ_ne_zero_of_norm_le_half`.
* `Complex.hankelBoundConst`, `Complex.one_le_hankelBoundConst`, `Complex.hankelBoundConst_pos`,
  `Complex.norm_sphericalHankel1_le_of_norm_le_one`,
  `Complex.norm_riccatiHankel1_le_of_norm_le_one`,
  `Complex.exists_small_arg_lower_bound_sphericalHankel1`,
  `Complex.exists_small_arg_lower_bound_riccatiHankel1`.
* `Complex.norm_sphericalHankel1_ofReal_le_of_one_le`,
  `Complex.norm_sphericalBesselJ_ofReal_le_of_one_le`,
  `Complex.norm_sphericalBesselY_ofReal_le_of_one_le`,
  `Complex.norm_riccatiHankel1_ofReal_le_of_one_le`,
  `Complex.norm_riccatiBesselJ_ofReal_le_of_one_le`,
  `Complex.norm_riccatiBesselY_ofReal_le_of_one_le`.
* `Complex.star_sphericalBesselJ`, `Complex.star_sphericalBesselY`,
  `Complex.star_riccatiBesselJ`, `Complex.star_sphericalHankel1`,
  `Complex.conj_sphericalBesselJ_ofReal`, `Complex.conj_riccatiBesselJ_ofReal`,
  `Complex.continuous_riccatiBesselJ`, `Complex.continuousOn_sphericalBesselJ`,
  `Complex.continuousOn_sphericalHankel1`, `Complex.continuousOn_riccatiBesselJ`,
  `Complex.continuousOn_riccatiHankel1`.
* `intervalIntegral.intervalIntegrable_inv_pow_succ`, `intervalIntegral.integral_inv_pow_succ`,
  `intervalIntegral.integral_inv_pow_succ_le`, `intervalIntegral.integral_mul_inv_pow_succ_le`,
  `intervalIntegral.mul_pow_integral_inv_pow_succ_le`,
  `intervalIntegral.mul_pow_two_mul_integral_inv_pow_succ_le`.
-/

@[expose] public section

noncomputable section

open scoped Nat

namespace Complex

/-! ### Regularized entire spherical and Riccati–Bessel factors -/

/-- The `k`-th power-series summand `(-1)^k z^{2k} / (2^k k! (2(n+k)+1)!!)` of the regularized
spherical Bessel factor `\tilde{j}_n(z)`. -/
def sphericalBesselJRegTerm (n k : ℕ) (z : ℂ) : ℂ :=
  (-1 : ℂ) ^ k * z ^ (2 * k) / ((2 ^ k * k.factorial * (2 * (n + k) + 1)‼ : ℕ) : ℂ)

theorem sphericalBesselJRegTerm_def (n k : ℕ) (z : ℂ) :
    sphericalBesselJRegTerm n k z =
      (-1 : ℂ) ^ k * z ^ (2 * k) /
        ((2 ^ k * k.factorial * (2 * (n + k) + 1)‼ : ℕ) : ℂ) := rfl

@[simp, grind =]
theorem sphericalBesselJRegTerm_zero_right (n : ℕ) (z : ℂ) :
    sphericalBesselJRegTerm n 0 z = ((2 * n + 1)‼ : ℂ)⁻¹ := by
  simp [sphericalBesselJRegTerm_def]

@[simp, grind =]
theorem sphericalBesselJRegTerm_succ_zero_arg (n k : ℕ) :
    sphericalBesselJRegTerm n (k + 1) 0 = 0 := by
  simp [sphericalBesselJRegTerm_def, zero_pow (by omega : 2 * (k + 1) ≠ 0)]

/-- Relation between the power-series terms of `j_n` and `\tilde{j}_n`:
`sphericalBesselJTerm n k z = z ^ n * sphericalBesselJRegTerm n k z`. -/
theorem sphericalBesselJTerm_eq_pow_mul_regTerm (n k : ℕ) (z : ℂ) :
    sphericalBesselJTerm n k z = z ^ n * sphericalBesselJRegTerm n k z := by
  rw [sphericalBesselJTerm_def, sphericalBesselJRegTerm_def, pow_add]; ring

theorem norm_sphericalBesselJRegTerm (n k : ℕ) (z : ℂ) :
    ‖sphericalBesselJRegTerm n k z‖ =
      ‖z‖ ^ (2 * k) / ((2 ^ k * k.factorial * (2 * (n + k) + 1)‼ : ℕ) : ℝ) := by
  rw [sphericalBesselJRegTerm_def, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, norm_pow, norm_natCast]

private lemma factorial_le_regDenom (n k : ℕ) :
    (k.factorial : ℝ) ≤ ((2 ^ k * k.factorial * (2 * (n + k) + 1)‼ : ℕ) : ℝ) := by
  exact_mod_cast (calc k.factorial = 1 * k.factorial * 1 := by ring
    _ ≤ 2 ^ k * k.factorial * (2 * (n + k) + 1)‼ :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.one_le_pow k 2 (by omega)))
        (Nat.doubleFactorial_pos _))

private lemma norm_sphericalBesselJRegTerm_le_exp_term (n k : ℕ) (z : ℂ) :
    ‖sphericalBesselJRegTerm n k z‖ ≤ (‖z‖ ^ 2) ^ k / (k.factorial : ℝ) := by
  rw [norm_sphericalBesselJRegTerm, pow_mul]
  exact div_le_div₀ (by positivity) le_rfl (Nat.cast_pos.mpr (Nat.factorial_pos k))
    (factorial_le_regDenom n k)

/-- Absolute summability of the power series defining `Complex.sphericalBesselJReg n z`. -/
theorem summable_norm_sphericalBesselJRegTerm (n : ℕ) (z : ℂ) :
    Summable fun k : ℕ ↦ ‖sphericalBesselJRegTerm n k z‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_sphericalBesselJRegTerm_le_exp_term n · z)
    (NormedSpace.expSeries_div_summable (𝔸 := ℝ) (‖z‖ ^ 2))

/-- Summability of the power series defining `Complex.sphericalBesselJReg n z`. -/
theorem summable_sphericalBesselJRegTerm (n : ℕ) (z : ℂ) :
    Summable fun k : ℕ ↦ sphericalBesselJRegTerm n k z :=
  (summable_norm_sphericalBesselJRegTerm n z).of_norm

/-- The regularized entire spherical Bessel factor `\tilde{j}_n(z)` satisfying
`j_n(z) = z ^ n * \tilde{j}_n(z)` on `ℂ`. -/
def sphericalBesselJReg (n : ℕ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, sphericalBesselJRegTerm n k z

theorem sphericalBesselJReg_def (n : ℕ) (z : ℂ) :
    sphericalBesselJReg n z = ∑' k : ℕ, sphericalBesselJRegTerm n k z := rfl

/-- The power series `sphericalBesselJRegTerm n · z` sums to `sphericalBesselJReg n z`. -/
theorem hasSum_sphericalBesselJReg (n : ℕ) (z : ℂ) :
    HasSum (fun k : ℕ ↦ sphericalBesselJRegTerm n k z) (sphericalBesselJReg n z) :=
  (summable_sphericalBesselJRegTerm n z).hasSum

/-- The regularized entire Riccati–Bessel factor
`\tilde{\mathcal{J}}_n(z) = (n + 1) * \tilde{j}_n(z) - z^2 * \tilde{j}_{n+1}(z)` satisfying
`\mathcal{J}_n(z) = z ^ n * \tilde{\mathcal{J}}_n(z)` on `ℂ`. -/
def riccatiBesselJReg (n : ℕ) (z : ℂ) : ℂ :=
  ((n : ℂ) + 1) * sphericalBesselJReg n z - z ^ 2 * sphericalBesselJReg (n + 1) z

theorem riccatiBesselJReg_def (n : ℕ) (z : ℂ) :
    riccatiBesselJReg n z =
      ((n : ℂ) + 1) * sphericalBesselJReg n z - z ^ 2 * sphericalBesselJReg (n + 1) z := rfl

/-- Factorization `j_n(z) = z ^ n * \tilde{j}_n(z)` valid for all `z : ℂ`. -/
theorem sphericalBesselJ_eq_pow_mul_reg (n : ℕ) (z : ℂ) :
    sphericalBesselJ n z = z ^ n * sphericalBesselJReg n z :=
  (hasSum_sphericalBesselJ n z).unique
    (((hasSum_sphericalBesselJReg n z).mul_left (z ^ n)).congr_fun fun k ↦
      sphericalBesselJTerm_eq_pow_mul_regTerm n k z)

/-- Factorization `\mathcal{J}_n(z) = z ^ n * \tilde{\mathcal{J}}_n(z)` valid for all `z : ℂ`. -/
theorem riccatiBesselJ_eq_pow_mul_reg (n : ℕ) (z : ℂ) :
    riccatiBesselJ n z = z ^ n * riccatiBesselJReg n z := by
  rw [riccatiBesselJ_eq, sphericalBesselJ_eq_pow_mul_reg, sphericalBesselJ_eq_pow_mul_reg,
    riccatiBesselJReg_def, pow_succ']; ring

@[simp, grind =]
theorem sphericalBesselJReg_zero_arg (n : ℕ) :
    sphericalBesselJReg n 0 = ((2 * n + 1)‼ : ℂ)⁻¹ := by
  rw [sphericalBesselJReg_def, tsum_eq_single 0]
  · simp
  · intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk; simp

@[simp, grind =]
theorem riccatiBesselJReg_zero_arg (n : ℕ) :
    riccatiBesselJReg n 0 = ((n : ℂ) + 1) / ((2 * n + 1)‼ : ℂ) := by
  rw [riccatiBesselJReg_def, sphericalBesselJReg_zero_arg]; ring

/-- Continuity of the regularized spherical Bessel factor `\tilde{j}_n` on `ℂ`. -/
@[fun_prop]
theorem continuous_sphericalBesselJReg (n : ℕ) : Continuous (sphericalBesselJReg n) := by
  rw [continuous_iff_continuousAt]; intro z
  let R : ℝ := ‖z‖ + 1
  have hmem : z ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [R]; linarith
  have hcontOn : ContinuousOn (sphericalBesselJReg n) (Metric.ball (0 : ℂ) R) := by
    refine continuousOn_tsum (u := fun k : ℕ ↦ (R ^ 2) ^ k / (k.factorial : ℝ)) (fun k ↦ ?_)
      (NormedSpace.expSeries_div_summable (𝔸 := ℝ) (R ^ 2)) fun k w hw ↦ ?_
    · have hc : Continuous (sphericalBesselJRegTerm n k) := by
        unfold sphericalBesselJRegTerm; fun_prop
      exact hc.continuousOn
    · rw [Metric.mem_ball, dist_zero_right] at hw
      refine (norm_sphericalBesselJRegTerm_le_exp_term n k w).trans ?_
      have hw' : ‖w‖ ≤ R := hw.le
      gcongr
  exact hcontOn.continuousAt (Metric.isOpen_ball.mem_nhds hmem)

/-- Continuity of the regularized Riccati–Bessel factor `\tilde{\mathcal{J}}_n` on `ℂ`. -/
@[fun_prop]
theorem continuous_riccatiBesselJReg (n : ℕ) : Continuous (riccatiBesselJReg n) := by
  unfold riccatiBesselJReg; fun_prop

/-! ### Quantitative small-argument bounds and nonvanishing for `j_n` and `\mathcal{J}_n` -/

private lemma norm_natCast_add_one (n : ℕ) : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
  rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, norm_real,
    Real.norm_of_nonneg (by positivity)]

private lemma doubleFactorial_odd_le_add (n : ℕ) :
    ∀ k : ℕ, (2 * n + 1)‼ ≤ (2 * (n + k) + 1)‼
  | 0 => le_rfl
  | k + 1 => by
      rw [show 2 * (n + (k + 1)) + 1 = (2 * (n + k) + 1) + 2 by omega, Nat.doubleFactorial_add_two]
      exact (doubleFactorial_odd_le_add n k).trans (Nat.le_mul_of_pos_left _ (by omega))

/-- Quantitative small-argument remainder bound for `j_n(z)`: for `‖z‖ ≤ 1`,
`‖j_n(z) - z^n / (2n + 1)!!‖ ≤ ‖z‖^{n+2} / (2n + 1)!!`. -/
theorem norm_sphericalBesselJ_sub_leading_le (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖sphericalBesselJ n z - z ^ n / ((2 * n + 1)‼ : ℂ)‖ ≤
      ‖z‖ ^ (n + 2) / ((2 * n + 1)‼ : ℝ) := by
  have hshift := (hasSum_nat_add_iff' 1).mpr (hasSum_sphericalBesselJ n z)
  simp only [Finset.sum_range_one, sphericalBesselJTerm_zero_right] at hshift
  rw [← hshift.tsum_eq]
  have hterm : ∀ m : ℕ, ‖sphericalBesselJTerm n (m + 1) z‖ ≤
      (‖z‖ ^ (n + 2) / ((2 * n + 1)‼ : ℝ)) / 2 / 2 ^ m := fun m ↦ by
    rw [norm_sphericalBesselJTerm]
    have hpow : ‖z‖ ^ (n + 2 * (m + 1)) ≤ ‖z‖ ^ (n + 2) := by
      rw [show n + 2 * (m + 1) = (n + 2) + 2 * m by omega, pow_add]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg z) hz)
    have hden_nat : 2 * 2 ^ m * (2 * n + 1)‼ ≤
        2 ^ (m + 1) * (m + 1).factorial * (2 * (n + (m + 1)) + 1)‼ := by
      rw [pow_succ']
      calc 2 * 2 ^ m * (2 * n + 1)‼
          = (2 * 2 ^ m * 1) * (2 * n + 1)‼ := by ring
        _ ≤ (2 * 2 ^ m * (m + 1).factorial) * (2 * (n + (m + 1)) + 1)‼ :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.factorial_pos _))
            (doubleFactorial_odd_le_add n (m + 1))
    have hden : ((2 : ℝ) * 2 ^ m * ((2 * n + 1)‼ : ℝ)) ≤
        ((2 ^ (m + 1) * (m + 1).factorial * (2 * (n + (m + 1)) + 1)‼ : ℕ) : ℝ) := by
      exact_mod_cast hden_nat
    have hpos : (0 : ℝ) < 2 * 2 ^ m * ((2 * n + 1)‼ : ℝ) := by
      have hdf : (0 : ℝ) < ((2 * n + 1)‼ : ℝ) := Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
      positivity
    calc ‖z‖ ^ (n + 2 * (m + 1)) /
            ((2 ^ (m + 1) * (m + 1).factorial * (2 * (n + (m + 1)) + 1)‼ : ℕ) : ℝ)
        ≤ ‖z‖ ^ (n + 2) / (2 * 2 ^ m * ((2 * n + 1)‼ : ℝ)) :=
          div_le_div₀ (by positivity) hpow hpos hden
      _ = (‖z‖ ^ (n + 2) / ((2 * n + 1)‼ : ℝ)) / 2 / 2 ^ m := by ring
  have hgeo := hasSum_geometric_two' (‖z‖ ^ (n + 2) / ((2 * n + 1)‼ : ℝ))
  have hsum_norm : Summable fun m : ℕ ↦ ‖sphericalBesselJTerm n (m + 1) z‖ :=
    (summable_norm_sphericalBesselJTerm n z).comp_injective (add_left_injective 1)
  calc ‖∑' m : ℕ, sphericalBesselJTerm n (m + 1) z‖
      ≤ ∑' m : ℕ, ‖sphericalBesselJTerm n (m + 1) z‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' m : ℕ, (‖z‖ ^ (n + 2) / ((2 * n + 1)‼ : ℝ)) / 2 / 2 ^ m :=
      hsum_norm.tsum_le_tsum hterm hgeo.summable
    _ = ‖z‖ ^ (n + 2) / ((2 * n + 1)‼ : ℝ) := hgeo.tsum_eq

/-- Small-argument upper bound `‖j_n(z)‖ ≤ 2 * ‖z‖^n / (2n + 1)!!` for `‖z‖ ≤ 1`. -/
theorem norm_sphericalBesselJ_le_of_norm_le_one (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖sphericalBesselJ n z‖ ≤ 2 * ‖z‖ ^ n / ((2 * n + 1)‼ : ℝ) := by
  have hrem := norm_sphericalBesselJ_sub_leading_le n hz
  have hpow : ‖z‖ ^ (n + 2) ≤ ‖z‖ ^ n := by
    rw [pow_add]; exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg z) hz)
  have hdf : (0 : ℝ) < ((2 * n + 1)‼ : ℝ) := Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
  let lead : ℂ := z ^ n / ((2 * n + 1)‼ : ℂ)
  calc ‖sphericalBesselJ n z‖
      = ‖lead + (sphericalBesselJ n z - lead)‖ := by ring_nf
    _ ≤ ‖lead‖ + ‖sphericalBesselJ n z - lead‖ := norm_add_le _ _
    _ ≤ ‖z‖ ^ n / ((2 * n + 1)‼ : ℝ) + ‖z‖ ^ (n + 2) / ((2 * n + 1)‼ : ℝ) := by
        dsimp only [lead]; rw [norm_div, norm_pow, norm_natCast]; exact add_le_add le_rfl hrem
    _ ≤ ‖z‖ ^ n / ((2 * n + 1)‼ : ℝ) + ‖z‖ ^ n / ((2 * n + 1)‼ : ℝ) := by gcongr
    _ = 2 * ‖z‖ ^ n / ((2 * n + 1)‼ : ℝ) := by ring

/-- Quantitative small-argument remainder bound for `\mathcal{J}_n(z)`: for `‖z‖ ≤ 1`,
`‖\mathcal{J}_n(z) - (n + 1) * z^n / (2n + 1)!!‖ ≤ (n + 2) * ‖z‖^{n+2} / (2n + 1)!!`. -/
theorem norm_riccatiBesselJ_sub_leading_le (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖riccatiBesselJ n z - ((n : ℂ) + 1) * z ^ n / ((2 * n + 1)‼ : ℂ)‖ ≤
      ((n : ℝ) + 2) * ‖z‖ ^ (n + 2) / ((2 * n + 1)‼ : ℝ) := by
  have hsplit : riccatiBesselJ n z - ((n : ℂ) + 1) * z ^ n / ((2 * n + 1)‼ : ℂ) =
      ((n : ℂ) + 1) * (sphericalBesselJ n z - z ^ n / ((2 * n + 1)‼ : ℂ)) -
        z * sphericalBesselJ (n + 1) z := by
    rw [riccatiBesselJ_eq]; ring
  have hj_next :
      ‖z * sphericalBesselJ (n + 1) z‖ ≤ ‖z‖ ^ (n + 2) / ((2 * n + 1)‼ : ℝ) := by
    have hdf : (2 * (n + 1) + 1)‼ = (2 * n + 3) * (2 * n + 1)‼ := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, Nat.doubleFactorial_add_two]
    have hpos : (0 : ℝ) < ((2 * n + 1)‼ : ℝ) := Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
    have h23 : (2 : ℝ) ≤ (2 * (n : ℝ) + 3) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    calc ‖z * sphericalBesselJ (n + 1) z‖
        = ‖z‖ * ‖sphericalBesselJ (n + 1) z‖ := norm_mul _ _
      _ ≤ ‖z‖ * (2 * ‖z‖ ^ (n + 1) / ((2 * (n + 1) + 1)‼ : ℝ)) :=
          mul_le_mul_of_nonneg_left (norm_sphericalBesselJ_le_of_norm_le_one (n + 1) hz)
            (norm_nonneg z)
      _ = (2 / (2 * (n : ℝ) + 3)) * (‖z‖ ^ (n + 2) / ((2 * n + 1)‼ : ℝ)) := by
          rw [hdf]; push_cast
          field_simp [hpos.ne', (by linarith : (2 * (n : ℝ) + 3) ≠ 0)]; ring
      _ ≤ 1 * (‖z‖ ^ (n + 2) / ((2 * n + 1)‼ : ℝ)) := by
          gcongr; exact (div_le_one (by linarith)).mpr h23
      _ = ‖z‖ ^ (n + 2) / ((2 * n + 1)‼ : ℝ) := one_mul _
  rw [hsplit]
  calc ‖((n : ℂ) + 1) * (sphericalBesselJ n z - z ^ n / ((2 * n + 1)‼ : ℂ)) -
          z * sphericalBesselJ (n + 1) z‖
      ≤ ‖((n : ℂ) + 1) * (sphericalBesselJ n z - z ^ n / ((2 * n + 1)‼ : ℂ))‖ +
          ‖z * sphericalBesselJ (n + 1) z‖ := norm_sub_le _ _
    _ = ((n : ℝ) + 1) * ‖sphericalBesselJ n z - z ^ n / ((2 * n + 1)‼ : ℂ)‖ +
          ‖z * sphericalBesselJ (n + 1) z‖ := by rw [norm_mul, norm_natCast_add_one]
    _ ≤ ((n : ℝ) + 1) * (‖z‖ ^ (n + 2) / ((2 * n + 1)‼ : ℝ)) +
          ‖z‖ ^ (n + 2) / ((2 * n + 1)‼ : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_sphericalBesselJ_sub_leading_le n hz)
          (by positivity)) hj_next
    _ = ((n : ℝ) + 2) * ‖z‖ ^ (n + 2) / ((2 * n + 1)‼ : ℝ) := by ring

/-- Small-argument upper bound `‖\mathcal{J}_n(z)‖ ≤ (2n + 3) * ‖z‖^n / (2n + 1)!!` for
`‖z‖ ≤ 1`. -/
theorem norm_riccatiBesselJ_le_of_norm_le_one (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖riccatiBesselJ n z‖ ≤ (2 * (n : ℝ) + 3) * ‖z‖ ^ n / ((2 * n + 1)‼ : ℝ) := by
  have hrem := norm_riccatiBesselJ_sub_leading_le n hz
  have hpow : ‖z‖ ^ (n + 2) ≤ ‖z‖ ^ n := by
    rw [pow_add]; exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg z) hz)
  let lead : ℂ := ((n : ℂ) + 1) * z ^ n / ((2 * n + 1)‼ : ℂ)
  have hnorm_lead : ‖lead‖ = ((n : ℝ) + 1) * ‖z‖ ^ n / ((2 * n + 1)‼ : ℝ) := by
    dsimp only [lead]; rw [norm_div, norm_mul, norm_pow, norm_natCast, norm_natCast_add_one]
  have hdf : (0 : ℝ) < ((2 * n + 1)‼ : ℝ) := Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
  calc ‖riccatiBesselJ n z‖
      = ‖lead + (riccatiBesselJ n z - lead)‖ := by ring_nf
    _ ≤ ‖lead‖ + ‖riccatiBesselJ n z - lead‖ := norm_add_le _ _
    _ ≤ ((n : ℝ) + 1) * ‖z‖ ^ n / ((2 * n + 1)‼ : ℝ) +
          ((n : ℝ) + 2) * ‖z‖ ^ (n + 2) / ((2 * n + 1)‼ : ℝ) := by
        rw [hnorm_lead]; exact add_le_add le_rfl hrem
    _ ≤ ((n : ℝ) + 1) * ‖z‖ ^ n / ((2 * n + 1)‼ : ℝ) +
          ((n : ℝ) + 2) * ‖z‖ ^ n / ((2 * n + 1)‼ : ℝ) := by gcongr
    _ = (2 * (n : ℝ) + 3) * ‖z‖ ^ n / ((2 * n + 1)‼ : ℝ) := by ring

/-- Quantitative small-argument lower bound for `j_n(z)`: for `‖z‖ ≤ 1 / 2`,
`3 * ‖z‖^n / (4 * (2n + 1)!!) ≤ ‖j_n(z)‖`. -/
theorem norm_sphericalBesselJ_ge_of_norm_le_half (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    3 * ‖z‖ ^ n / (4 * ((2 * n + 1)‼ : ℝ)) ≤ ‖sphericalBesselJ n z‖ := by
  have hz1 : ‖z‖ ≤ 1 := hz.trans (by norm_num)
  have hsq : ‖z‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg z]
  have hrem := norm_sphericalBesselJ_sub_leading_le n hz1
  have hrev := norm_sub_norm_le (z ^ n / ((2 * n + 1)‼ : ℂ)) (sphericalBesselJ n z)
  rw [norm_div, norm_pow, norm_natCast, norm_sub_rev] at hrev
  have hdf : (0 : ℝ) < ((2 * n + 1)‼ : ℝ) := Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
  have hpow : ‖z‖ ^ (n + 2) = ‖z‖ ^ n * ‖z‖ ^ 2 := pow_add ‖z‖ n 2
  have hsub : ‖z‖ ^ n / ((2 * n + 1)‼ : ℝ) - ‖z‖ ^ (n + 2) / ((2 * n + 1)‼ : ℝ) ≤
      ‖sphericalBesselJ n z‖ := by linarith
  calc 3 * ‖z‖ ^ n / (4 * ((2 * n + 1)‼ : ℝ))
      = (1 - 1 / 4) * ‖z‖ ^ n / ((2 * n + 1)‼ : ℝ) := by ring
    _ ≤ (1 - ‖z‖ ^ 2) * ‖z‖ ^ n / ((2 * n + 1)‼ : ℝ) := by gcongr
    _ = ‖z‖ ^ n / ((2 * n + 1)‼ : ℝ) - ‖z‖ ^ (n + 2) / ((2 * n + 1)‼ : ℝ) := by
        rw [hpow]; ring
    _ ≤ ‖sphericalBesselJ n z‖ := hsub

/-- Quantitative small-argument lower bound for `\mathcal{J}_n(z)`: for `‖z‖ ≤ 1 / 2`,
`(3n + 2) * ‖z‖^n / (4 * (2n + 1)!!) ≤ ‖\mathcal{J}_n(z)‖`. -/
theorem norm_riccatiBesselJ_ge_of_norm_le_half (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    (3 * (n : ℝ) + 2) * ‖z‖ ^ n / (4 * ((2 * n + 1)‼ : ℝ)) ≤
      ‖riccatiBesselJ n z‖ := by
  have hz1 : ‖z‖ ≤ 1 := hz.trans (by norm_num)
  have hsq : ‖z‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg z]
  have hrem := norm_riccatiBesselJ_sub_leading_le n hz1
  let lead : ℂ := ((n : ℂ) + 1) * z ^ n / ((2 * n + 1)‼ : ℂ)
  have hrev := norm_sub_norm_le lead (riccatiBesselJ n z)
  have hnorm_lead : ‖lead‖ = ((n : ℝ) + 1) * ‖z‖ ^ n / ((2 * n + 1)‼ : ℝ) := by
    dsimp only [lead]; rw [norm_div, norm_mul, norm_pow, norm_natCast, norm_natCast_add_one]
  rw [hnorm_lead, norm_sub_rev] at hrev
  have hdf : (0 : ℝ) < ((2 * n + 1)‼ : ℝ) := Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
  have hpow : ‖z‖ ^ (n + 2) = ‖z‖ ^ n * ‖z‖ ^ 2 := pow_add ‖z‖ n 2
  have hsub : ((n : ℝ) + 1) * ‖z‖ ^ n / ((2 * n + 1)‼ : ℝ) -
      ((n : ℝ) + 2) * ‖z‖ ^ (n + 2) / ((2 * n + 1)‼ : ℝ) ≤
      ‖riccatiBesselJ n z‖ := by linarith
  calc (3 * (n : ℝ) + 2) * ‖z‖ ^ n / (4 * ((2 * n + 1)‼ : ℝ))
      = (((n : ℝ) + 1) - ((n : ℝ) + 2) * (1 / 4)) * ‖z‖ ^ n /
          ((2 * n + 1)‼ : ℝ) := by ring
    _ ≤ (((n : ℝ) + 1) - ((n : ℝ) + 2) * ‖z‖ ^ 2) * ‖z‖ ^ n /
          ((2 * n + 1)‼ : ℝ) := by gcongr
    _ = ((n : ℝ) + 1) * ‖z‖ ^ n / ((2 * n + 1)‼ : ℝ) -
          ((n : ℝ) + 2) * ‖z‖ ^ (n + 2) / ((2 * n + 1)‼ : ℝ) := by rw [hpow]; ring
    _ ≤ ‖riccatiBesselJ n z‖ := hsub

/-- Simplified small-argument lower bound
`n * ‖z‖^n / (2 * (2n + 1)!!) ≤ ‖\mathcal{J}_n(z)‖` for `‖z‖ ≤ 1 / 2`. -/
theorem norm_riccatiBesselJ_ge_half_mul_of_norm_le_half (n : ℕ) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / 2) :
    (n : ℝ) * ‖z‖ ^ n / (2 * ((2 * n + 1)‼ : ℝ)) ≤ ‖riccatiBesselJ n z‖ := by
  have hdf : (0 : ℝ) < ((2 * n + 1)‼ : ℝ) := Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
  refine le_trans ?_ (norm_riccatiBesselJ_ge_of_norm_le_half n hz)
  have hnum : 2 * (n : ℝ) ≤ 3 * (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  calc (n : ℝ) * ‖z‖ ^ n / (2 * ((2 * n + 1)‼ : ℝ))
      = (2 * (n : ℝ)) * ‖z‖ ^ n / (4 * ((2 * n + 1)‼ : ℝ)) := by ring
    _ ≤ (3 * (n : ℝ) + 2) * ‖z‖ ^ n / (4 * ((2 * n + 1)‼ : ℝ)) := by gcongr

/-- Nonvanishing of `j_n(z)` on the punctured disk `0 < ‖z‖ ≤ 1 / 2`. -/
theorem sphericalBesselJ_ne_zero_of_norm_le_half (n : ℕ) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / 2) (hz0 : z ≠ 0) :
    sphericalBesselJ n z ≠ 0 := by
  intro h
  have hlb := norm_sphericalBesselJ_ge_of_norm_le_half n hz
  rw [h, norm_zero] at hlb
  have hpos : (0 : ℝ) < 3 * ‖z‖ ^ n / (4 * ((2 * n + 1)‼ : ℝ)) := by
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hdf : (0 : ℝ) < ((2 * n + 1)‼ : ℝ) := Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
    positivity
  linarith

/-- Nonvanishing of `\mathcal{J}_n(z)` on the punctured disk `0 < ‖z‖ ≤ 1 / 2`. -/
theorem riccatiBesselJ_ne_zero_of_norm_le_half (n : ℕ) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / 2) (hz0 : z ≠ 0) :
    riccatiBesselJ n z ≠ 0 := by
  intro h
  have hlb := norm_riccatiBesselJ_ge_of_norm_le_half n hz
  rw [h, norm_zero] at hlb
  have hpos : (0 : ℝ) < (3 * (n : ℝ) + 2) * ‖z‖ ^ n / (4 * ((2 * n + 1)‼ : ℝ)) := by
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hdf : (0 : ℝ) < ((2 * n + 1)‼ : ℝ) := Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
    positivity
  linarith

/-! ### Hankel bound constant and small-argument pole bounds for `h_n^{(1)}` and `\mathcal{H}_n` -/

/-- The positive Hankel coefficient sum constant `B_n = ∑_{m=0}^n a_{n,m} / 2^m`. -/
def hankelBoundConst (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), (hankelCoeff n m : ℝ) / (2 : ℝ) ^ m

theorem hankelBoundConst_def (n : ℕ) :
    hankelBoundConst n =
      ∑ m ∈ Finset.range (n + 1), (hankelCoeff n m : ℝ) / (2 : ℝ) ^ m := rfl

@[simp, grind =]
theorem hankelBoundConst_zero : hankelBoundConst 0 = 1 := by
  simp [hankelBoundConst_def]

/-- Lower bound `1 ≤ B_n` for the Hankel coefficient sum constant. -/
theorem one_le_hankelBoundConst (n : ℕ) : 1 ≤ hankelBoundConst n := by
  rw [hankelBoundConst_def]
  have h0 : (1 : ℝ) = (hankelCoeff n 0 : ℝ) / (2 : ℝ) ^ 0 := by simp
  rw [h0]
  exact Finset.single_le_sum (f := fun m ↦ (hankelCoeff n m : ℝ) / (2 : ℝ) ^ m)
    (fun m _ ↦ by positivity) (Finset.mem_range.mpr (Nat.zero_lt_succ n))

/-- Strict positivity `0 < B_n` for the Hankel coefficient sum constant. -/
theorem hankelBoundConst_pos (n : ℕ) : 0 < hankelBoundConst n :=
  lt_of_lt_of_le zero_lt_one (one_le_hankelBoundConst n)

private lemma norm_hankelPolyFactor_le_of_norm_le_one (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖hankelPolyFactor n z‖ ≤ Real.exp 1 * hankelBoundConst n := by
  rw [hankelPolyFactor_def, norm_mul, norm_mul, norm_pow, norm_neg, norm_I, one_pow, one_mul,
    norm_exp]
  have hexp : Real.exp (I * z).re ≤ Real.exp 1 := by
    apply Real.exp_le_exp.mpr
    calc (I * z).re = -z.im := by simp
      _ ≤ |z.im| := neg_le_abs _
      _ ≤ ‖z‖ := abs_im_le_norm z
      _ ≤ 1 := hz
  have hsum : ‖∑ m ∈ Finset.range (n + 1),
      ((hankelCoeff n m : ℂ) / (2 : ℂ) ^ m) * I ^ m * z ^ (n - m)‖ ≤
      hankelBoundConst n := by
    rw [hankelBoundConst_def]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [norm_mul, norm_mul, norm_div, norm_natCast, norm_pow, norm_ofNat, norm_pow, norm_I,
      one_pow, mul_one, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg z) hz)
  exact mul_le_mul hexp hsum (norm_nonneg _) (Real.exp_pos 1).le

/-- Small-argument pole upper bound for `h_n^{(1)}(z)`: for `0 < ‖z‖ ≤ 1`,
`‖h_n^{(1)}(z)‖ ≤ exp 1 * B_n / ‖z‖^{n+1}`. -/
theorem norm_sphericalHankel1_le_of_norm_le_one (n : ℕ) {z : ℂ}
    (hz0 : z ≠ 0) (hz : ‖z‖ ≤ 1) :
    ‖sphericalHankel1 n z‖ ≤ Real.exp 1 * hankelBoundConst n / ‖z‖ ^ (n + 1) := by
  rw [sphericalHankel1_eq_hankelPolyFactor_div n hz0, norm_div, norm_pow]
  exact div_le_div_of_nonneg_right (norm_hankelPolyFactor_le_of_norm_le_one n hz) (by positivity)

/-- Small-argument pole upper bound for `\mathcal{H}_n(z)`: for `0 < ‖z‖ ≤ 1`,
`‖\mathcal{H}_n(z)‖ ≤ exp 1 * ((n + 1) * B_n + B_{n+1}) / ‖z‖^{n+1}`. -/
theorem norm_riccatiHankel1_le_of_norm_le_one (n : ℕ) {z : ℂ}
    (hz0 : z ≠ 0) (hz : ‖z‖ ≤ 1) :
    ‖riccatiHankel1 n z‖ ≤
      Real.exp 1 * (((n : ℝ) + 1) * hankelBoundConst n + hankelBoundConst (n + 1)) /
        ‖z‖ ^ (n + 1) := by
  rw [riccatiHankel1_eq_riccatiHankelPolyFactor_div n hz0, norm_div, norm_pow]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [riccatiHankelPolyFactor_def]
  calc ‖((n : ℂ) + 1) * hankelPolyFactor n z - hankelPolyFactor (n + 1) z‖
      ≤ ‖((n : ℂ) + 1) * hankelPolyFactor n z‖ + ‖hankelPolyFactor (n + 1) z‖ :=
        norm_sub_le _ _
    _ = ((n : ℝ) + 1) * ‖hankelPolyFactor n z‖ + ‖hankelPolyFactor (n + 1) z‖ := by
        rw [norm_mul, norm_natCast_add_one]
    _ ≤ ((n : ℝ) + 1) * (Real.exp 1 * hankelBoundConst n) +
          Real.exp 1 * hankelBoundConst (n + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_hankelPolyFactor_le_of_norm_le_one n hz)
          (by positivity)) (norm_hankelPolyFactor_le_of_norm_le_one (n + 1) hz)
    _ = Real.exp 1 * (((n : ℝ) + 1) * hankelBoundConst n + hankelBoundConst (n + 1)) := by ring

private lemma exists_small_arg_lower_bound_of_continuous {f g : ℂ → ℂ} {c : ℝ} {k : ℕ}
    (hf : Continuous f) (hc : 0 < c) (hf0 : ‖f 0‖ = c)
    (hfg : ∀ {z : ℂ}, z ≠ 0 → z ^ k * g z = f z) :
    ∃ r ∈ Set.Ioc (0 : ℝ) 1, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ r →
      c / (2 * ‖z‖ ^ k) ≤ ‖g z‖ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf.continuousAt (c / 2) (half_pos hc)
  refine ⟨min (δ / 2) 1, ⟨lt_min (half_pos hδ) zero_lt_one, min_le_right _ _⟩,
    fun z hz0 hzr ↦ ?_⟩
  have hzδ : dist z 0 < δ := by
    rw [dist_zero_right]; exact lt_of_le_of_lt (hzr.trans (min_le_left _ _)) (half_lt_self hδ)
  have hclose : ‖f z - f 0‖ < c / 2 := by simpa [dist_eq_norm] using hball hzδ
  have hrev := norm_sub_norm_le (f 0) (f z)
  rw [hf0, norm_sub_rev] at hrev
  have hf_lb : c / 2 ≤ ‖f z‖ := by linarith
  have hmul : ‖z‖ ^ k * ‖g z‖ = ‖f z‖ := by rw [← norm_pow, ← norm_mul, hfg hz0]
  have hzpow : 0 < ‖z‖ ^ k := pow_pos (norm_pos_iff.mpr hz0) k
  rw [div_le_iff₀ (mul_pos two_pos hzpow)]
  linarith

/-- Small-argument pole lower bound for `h_n^{(1)}`: there exists `r₀ ∈ (0, 1]` such that
`(2n - 1)!! / (2 * ‖z‖^{n+1}) ≤ ‖h_n^{(1)}(z)‖` for all `0 < ‖z‖ ≤ r₀`. -/
theorem exists_small_arg_lower_bound_sphericalHankel1 (n : ℕ) :
    ∃ r₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ r₀ →
      ((2 * n - 1)‼ : ℝ) / (2 * ‖z‖ ^ (n + 1)) ≤ ‖sphericalHankel1 n z‖ :=
  exists_small_arg_lower_bound_of_continuous (continuous_hankelPolyFactor n)
    (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _))
    (by rw [hankelPolyFactor_zero, norm_mul, norm_neg, norm_I, one_mul, norm_natCast])
    (fun hz0 ↦ mul_pow_sphericalHankel1_eq_hankelPolyFactor n hz0)

/-- Small-argument pole lower bound for `\mathcal{H}_n`: for `n ≥ 1`, there exists
`r₁ ∈ (0, 1]` such that `n * (2n - 1)!! / (2 * ‖z‖^{n+1}) ≤ ‖\mathcal{H}_n(z)‖`
whenever `0 < ‖z‖ ≤ r₁`. -/
theorem exists_small_arg_lower_bound_riccatiHankel1 {n : ℕ} (hn : 1 ≤ n) :
    ∃ r₁ ∈ Set.Ioc (0 : ℝ) 1, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ r₁ →
      (n : ℝ) * ((2 * n - 1)‼ : ℝ) / (2 * ‖z‖ ^ (n + 1)) ≤ ‖riccatiHankel1 n z‖ :=
  exists_small_arg_lower_bound_of_continuous (continuous_riccatiHankelPolyFactor n)
    (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)))
    (by rw [riccatiHankelPolyFactor_zero, norm_mul, norm_mul, norm_I, one_mul, norm_natCast,
      norm_natCast])
    (fun hz0 ↦ mul_pow_riccatiHankel1_eq_riccatiHankelPolyFactor n hz0)

/-! ### Large-argument real oscillation bounds -/

private lemma norm_hankelPolyFactor_ofReal_le_of_one_le (n : ℕ) {t : ℝ} (ht : 1 ≤ |t|) :
    ‖hankelPolyFactor n (t : ℂ)‖ ≤ hankelBoundConst n * |t| ^ n := by
  rw [hankelPolyFactor_def, norm_mul, norm_mul, norm_pow, norm_neg, norm_I, one_pow, one_mul,
    norm_exp]
  have hexp : Real.exp (I * (t : ℂ)).re = 1 := by simp
  rw [hexp, one_mul, hankelBoundConst_def, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [norm_mul, norm_mul, norm_div, norm_natCast, norm_pow, norm_ofNat, norm_pow, norm_I, one_pow,
    mul_one, norm_pow, norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (Nat.sub_le n m)) (by positivity)

/-- Large-argument real oscillation bound `‖h_n^{(1)}(t)‖ ≤ B_n / |t|` for `|t| ≥ 1`. -/
theorem norm_sphericalHankel1_ofReal_le_of_one_le (n : ℕ) {t : ℝ} (ht : 1 ≤ |t|) :
    ‖sphericalHankel1 n (t : ℂ)‖ ≤ hankelBoundConst n / |t| := by
  have ht_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (abs_pos.mp ht_pos)
  rw [sphericalHankel1_eq_hankelPolyFactor_div n ht0, norm_div, norm_pow, norm_real,
    Real.norm_eq_abs]
  calc ‖hankelPolyFactor n (t : ℂ)‖ / |t| ^ (n + 1)
      ≤ hankelBoundConst n * |t| ^ n / |t| ^ (n + 1) :=
        div_le_div_of_nonneg_right (norm_hankelPolyFactor_ofReal_le_of_one_le n ht) (by positivity)
    _ = hankelBoundConst n / |t| := by
        rw [pow_succ', mul_div_mul_right _ _ (pow_ne_zero n ht_pos.ne')]

/-- Large-argument real oscillation bound `‖j_n(t)‖ ≤ B_n / |t|` for `|t| ≥ 1`. -/
theorem norm_sphericalBesselJ_ofReal_le_of_one_le (n : ℕ) {t : ℝ} (ht : 1 ≤ |t|) :
    ‖sphericalBesselJ n (t : ℂ)‖ ≤ hankelBoundConst n / |t| :=
  (norm_sphericalBesselJ_ofReal_le_norm_sphericalHankel1 n t).trans
    (norm_sphericalHankel1_ofReal_le_of_one_le n ht)

/-- Large-argument real oscillation bound `‖y_n(t)‖ ≤ B_n / |t|` for `|t| ≥ 1`. -/
theorem norm_sphericalBesselY_ofReal_le_of_one_le (n : ℕ) {t : ℝ} (ht : 1 ≤ |t|) :
    ‖sphericalBesselY n (t : ℂ)‖ ≤ hankelBoundConst n / |t| :=
  (norm_sphericalBesselY_ofReal_le_norm_sphericalHankel1 n t).trans
    (norm_sphericalHankel1_ofReal_le_of_one_le n ht)

/-- Large-argument real oscillation bound `‖\mathcal{H}_n(t)‖ ≤ (n + 1) * B_n + B_{n+1}` for
`|t| ≥ 1`. -/
theorem norm_riccatiHankel1_ofReal_le_of_one_le (n : ℕ) {t : ℝ} (ht : 1 ≤ |t|) :
    ‖riccatiHankel1 n (t : ℂ)‖ ≤
      ((n : ℝ) + 1) * hankelBoundConst n + hankelBoundConst (n + 1) := by
  have ht_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (abs_pos.mp ht_pos)
  rw [riccatiHankel1_eq_riccatiHankelPolyFactor_div n ht0, norm_div, norm_pow, norm_real,
    Real.norm_eq_abs, div_le_iff₀ (pow_pos ht_pos (n + 1)), riccatiHankelPolyFactor_def]
  have hPn : ‖hankelPolyFactor n (t : ℂ)‖ ≤ hankelBoundConst n * |t| ^ (n + 1) :=
    (norm_hankelPolyFactor_ofReal_le_of_one_le n ht).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (Nat.le_succ n))
        (hankelBoundConst_pos n).le)
  calc ‖((n : ℂ) + 1) * hankelPolyFactor n (t : ℂ) - hankelPolyFactor (n + 1) (t : ℂ)‖
      ≤ ‖((n : ℂ) + 1) * hankelPolyFactor n (t : ℂ)‖ +
          ‖hankelPolyFactor (n + 1) (t : ℂ)‖ := norm_sub_le _ _
    _ = ((n : ℝ) + 1) * ‖hankelPolyFactor n (t : ℂ)‖ +
          ‖hankelPolyFactor (n + 1) (t : ℂ)‖ := by rw [norm_mul, norm_natCast_add_one]
    _ ≤ ((n : ℝ) + 1) * (hankelBoundConst n * |t| ^ (n + 1)) +
          hankelBoundConst (n + 1) * |t| ^ (n + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left hPn (by positivity))
          (norm_hankelPolyFactor_ofReal_le_of_one_le (n + 1) ht)
    _ = (((n : ℝ) + 1) * hankelBoundConst n + hankelBoundConst (n + 1)) * |t| ^ (n + 1) := by ring

/-- Large-argument real oscillation bound `‖\mathcal{J}_n(t)‖ ≤ (n + 1) * B_n + B_{n+1}` for
`|t| ≥ 1`. -/
theorem norm_riccatiBesselJ_ofReal_le_of_one_le (n : ℕ) {t : ℝ} (ht : 1 ≤ |t|) :
    ‖riccatiBesselJ n (t : ℂ)‖ ≤
      ((n : ℝ) + 1) * hankelBoundConst n + hankelBoundConst (n + 1) :=
  (norm_riccatiBesselJ_ofReal_le_norm_riccatiHankel1 n
    (abs_pos.mp (lt_of_lt_of_le zero_lt_one ht))).trans
    (norm_riccatiHankel1_ofReal_le_of_one_le n ht)

/-- Large-argument real oscillation bound `‖\mathcal{Y}_n(t)‖ ≤ (n + 1) * B_n + B_{n+1}` for
`|t| ≥ 1`. -/
theorem norm_riccatiBesselY_ofReal_le_of_one_le (n : ℕ) {t : ℝ} (ht : 1 ≤ |t|) :
    ‖riccatiBesselY n (t : ℂ)‖ ≤
      ((n : ℝ) + 1) * hankelBoundConst n + hankelBoundConst (n + 1) :=
  (norm_riccatiBesselY_ofReal_le_norm_riccatiHankel1 n
    (abs_pos.mp (lt_of_lt_of_le zero_lt_one ht))).trans
    (norm_riccatiHankel1_ofReal_le_of_one_le n ht)

/-! ### Conjugation symmetries and continuity on `{0}ᶜ` -/

/-- Schwarz reflection symmetry `star (j_n(z)) = j_n(star z)` on `ℂ`. -/
theorem star_sphericalBesselJ (n : ℕ) (z : ℂ) :
    star (sphericalBesselJ n z) = sphericalBesselJ n (star z) := by
  rw [sphericalBesselJ_def, sphericalBesselJ_def, star_def, ← conjCLE_apply, conjCLE.map_tsum]
  congr 1; funext k
  rw [conjCLE_apply, sphericalBesselJTerm_def, sphericalBesselJTerm_def, map_div₀, map_mul,
    map_pow, map_neg, map_one, map_pow, map_natCast]

/-- Schwarz reflection symmetry `star (y_n(z)) = y_n(star z)` on `ℂ`. -/
theorem star_sphericalBesselY : ∀ (n : ℕ) (z : ℂ),
    star (sphericalBesselY n z) = sphericalBesselY n (star z)
  | 0, z => by
      rw [sphericalBesselY_zero, sphericalBesselY_zero, star_def, map_div₀, map_neg, cos_conj]
  | 1, z => by
      rw [sphericalBesselY_one, sphericalBesselY_one, star_def, map_sub, map_div₀, map_neg,
        map_pow, map_div₀, cos_conj, sin_conj]
  | n + 2, z => by
      rw [sphericalBesselY_add_two, sphericalBesselY_add_two, star_sub, star_mul,
        star_sphericalBesselY (n + 1) z, star_sphericalBesselY n z, star_def, map_div₀, map_add,
        map_mul, map_ofNat, map_natCast, map_ofNat]
      ring

/-- Schwarz reflection symmetry `star (\mathcal{J}_n(z)) = \mathcal{J}_n(star z)` on `ℂ`. -/
theorem star_riccatiBesselJ (n : ℕ) (z : ℂ) :
    star (riccatiBesselJ n z) = riccatiBesselJ n (star z) := by
  rw [riccatiBesselJ_eq, riccatiBesselJ_eq, star_sub, star_mul, star_mul, star_add, star_natCast,
    star_one, star_sphericalBesselJ, star_sphericalBesselJ]; ring

/-- Conjugation symmetry `star (h_n^{(1)}(z)) = h_n^{(2)}(star z)` on `ℂ`. -/
theorem star_sphericalHankel1 (n : ℕ) (z : ℂ) :
    star (sphericalHankel1 n z) = sphericalHankel2 n (star z) := by
  rw [sphericalHankel1_def, sphericalHankel2_def, star_add, star_mul, star_sphericalBesselJ,
    star_sphericalBesselY, star_def, conj_I]; ring

/-- Conjugation invariance of `j_n` on real arguments. -/
theorem conj_sphericalBesselJ_ofReal (n : ℕ) (t : ℝ) :
    starRingEnd ℂ (sphericalBesselJ n (t : ℂ)) = sphericalBesselJ n (t : ℂ) :=
  conj_eq_iff_im.mpr (sphericalBesselJ_ofReal_im_eq_zero n t)

/-- Conjugation invariance of `\mathcal{J}_n` on real arguments. -/
theorem conj_riccatiBesselJ_ofReal (n : ℕ) (t : ℝ) :
    starRingEnd ℂ (riccatiBesselJ n (t : ℂ)) = riccatiBesselJ n (t : ℂ) :=
  conj_eq_iff_im.mpr (riccatiBesselJ_ofReal_im_eq_zero n t)

/-- Continuity of `Complex.riccatiBesselJ n` on `ℂ`. -/
@[fun_prop]
theorem continuous_riccatiBesselJ (n : ℕ) : Continuous (riccatiBesselJ n) := by
  have heq : riccatiBesselJ n =
      fun z ↦ ((n : ℂ) + 1) * sphericalBesselJ n z - z * sphericalBesselJ (n + 1) z :=
    funext (riccatiBesselJ_eq n)
  rw [heq]; fun_prop

/-- Continuity of `Complex.sphericalBesselJ n` on `{0}ᶜ`. -/
theorem continuousOn_sphericalBesselJ (n : ℕ) : ContinuousOn (sphericalBesselJ n) {0}ᶜ :=
  (continuous_sphericalBesselJ n).continuousOn

/-- Continuity of `Complex.riccatiBesselJ n` on `{0}ᶜ`. -/
theorem continuousOn_riccatiBesselJ (n : ℕ) : ContinuousOn (riccatiBesselJ n) {0}ᶜ :=
  (continuous_riccatiBesselJ n).continuousOn

/-- Continuity of `Complex.sphericalHankel1 n` on `{0}ᶜ`. -/
theorem continuousOn_sphericalHankel1 (n : ℕ) : ContinuousOn (sphericalHankel1 n) {0}ᶜ := by
  refine ((continuous_hankelPolyFactor n).continuousOn.div (continuous_pow (n + 1)).continuousOn
    fun z hz ↦ pow_ne_zero (n + 1) hz).congr fun z hz ↦ ?_
  exact sphericalHankel1_eq_hankelPolyFactor_div n hz

/-- Continuity of `Complex.riccatiHankel1 n` on `{0}ᶜ`. -/
theorem continuousOn_riccatiHankel1 (n : ℕ) : ContinuousOn (riccatiHankel1 n) {0}ᶜ := by
  refine ((continuous_riccatiHankelPolyFactor n).continuousOn.div
    (continuous_pow (n + 1)).continuousOn fun z hz ↦ pow_ne_zero (n + 1) hz).congr fun z hz ↦ ?_
  exact riccatiHankel1_eq_riccatiHankelPolyFactor_div n hz

end Complex

/-! ### Singular inverse-power radial shell integrals -/

namespace intervalIntegral

/-- Interval integrability of `r ↦ (r ^ (m + 1))⁻¹` on `[a, b]` whenever `0 < a ≤ b`. -/
theorem intervalIntegrable_inv_pow_succ (m : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun r : ℝ ↦ (r ^ (m + 1))⁻¹) MeasureTheory.volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hab]
  exact ((continuous_pow (m + 1)).continuousOn).inv₀ fun r hr ↦
    pow_ne_zero (m + 1) (lt_of_lt_of_le ha hr.1).ne'

/-- Exact evaluation of the singular inverse-power radial shell integral: for `m ≥ 1` and
`0 < a ≤ b`, `∫ r in a..b, (r ^ (m + 1))⁻¹ = ((a ^ m)⁻¹ - (b ^ m)⁻¹) / m`. -/
theorem integral_inv_pow_succ {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ r in a..b, (r ^ (m + 1))⁻¹ = ((a ^ m)⁻¹ - (b ^ m)⁻¹) / (m : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hderiv : ∀ r ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ -(x ^ m)⁻¹ / (m : ℝ)) (r ^ (m + 1))⁻¹ r := fun r hr ↦ by
    rw [Set.uIcc_of_le hab] at hr
    have hr0 : r ≠ 0 := (lt_of_lt_of_le ha hr.1).ne'
    have hpow : r ^ (m - 1) * r = r ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    refine (HasDerivAt.div_const (((hasDerivAt_pow m r).inv (pow_ne_zero m hr0)).fun_neg)
      (m : ℝ)).congr_deriv ?_
    rw [pow_succ r m]
    field_simp [hm0, hr0]
    linear_combination hpow
  rw [integral_eq_sub_of_hasDerivAt hderiv (intervalIntegrable_inv_pow_succ m ha hab)]
  ring

/-- Upper bound `∫ r in a..b, (r ^ (m + 1))⁻¹ ≤ 1 / (m * a ^ m)` for `m ≥ 1` and
`0 < a ≤ b`. -/
theorem integral_inv_pow_succ_le {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ r in a..b, (r ^ (m + 1))⁻¹ ≤ 1 / ((m : ℝ) * a ^ m) := by
  rw [integral_inv_pow_succ hm ha hab]
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbinv : 0 ≤ (b ^ m)⁻¹ := by positivity
  calc ((a ^ m)⁻¹ - (b ^ m)⁻¹) / (m : ℝ)
      ≤ (a ^ m)⁻¹ / (m : ℝ) := by gcongr; linarith
    _ = 1 / ((m : ℝ) * a ^ m) := by field_simp [hm_pos.ne', (pow_pos ha m).ne']

/-- Weighted upper bound `∫ r in a..b, m * (r ^ (m + 1))⁻¹ ≤ (a ^ m)⁻¹` for `m ≥ 1` and
`0 < a ≤ b`. -/
theorem integral_mul_inv_pow_succ_le {m : ℕ} (hm : 1 ≤ m) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∫ r in a..b, (m : ℝ) * (r ^ (m + 1))⁻¹ ≤ (a ^ m)⁻¹ := by
  rw [integral_const_mul]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  calc (m : ℝ) * ∫ r in a..b, (r ^ (m + 1))⁻¹
      ≤ (m : ℝ) * (1 / ((m : ℝ) * a ^ m)) :=
        mul_le_mul_of_nonneg_left (integral_inv_pow_succ_le hm ha hab) hm_pos.le
    _ = (a ^ m)⁻¹ := by field_simp [hm_pos.ne', (pow_pos ha m).ne']

/-- Rescaled inverse-power radial shell bound
`ρ ^ (2n + 2) * ∫ r in ρ..R, (r ^ (2n + 2))⁻¹ ≤ ρ / (2n + 1)` for `0 < ρ ≤ R`. -/
theorem mul_pow_integral_inv_pow_succ_le (n : ℕ) {ρ R : ℝ} (hρ : 0 < ρ) (hR : ρ ≤ R) :
    ρ ^ (2 * n + 2) * ∫ r in ρ..R, (r ^ (2 * n + 2))⁻¹ ≤ ρ / (2 * (n : ℝ) + 1) := by
  have hm : 1 ≤ 2 * n + 1 := by omega
  have hbound := integral_inv_pow_succ_le hm hρ hR
  rw [show 2 * n + 1 + 1 = 2 * n + 2 by omega] at hbound
  have hcast : ((2 * n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hbound
  have hden : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  calc ρ ^ (2 * n + 2) * ∫ r in ρ..R, (r ^ (2 * n + 2))⁻¹
      ≤ ρ ^ (2 * n + 2) * (1 / ((2 * (n : ℝ) + 1) * ρ ^ (2 * n + 1))) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ρ / (2 * (n : ℝ) + 1) := by
        rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, pow_succ]
        field_simp [hden, (pow_pos hρ (2 * n + 1)).ne']

/-- Rescaled inverse-power radial shell bound
`ρ ^ (4n + 2) * ∫ r in ρ..R, (r ^ (2n + 2))⁻¹ ≤ ρ ^ (2n + 1) / (2n + 1)` for
`0 < ρ ≤ R`. -/
theorem mul_pow_two_mul_integral_inv_pow_succ_le (n : ℕ) {ρ R : ℝ}
    (hρ : 0 < ρ) (hR : ρ ≤ R) :
    ρ ^ (4 * n + 2) * ∫ r in ρ..R, (r ^ (2 * n + 2))⁻¹ ≤
      ρ ^ (2 * n + 1) / (2 * (n : ℝ) + 1) := by
  have hm : 1 ≤ 2 * n + 1 := by omega
  have hbound := integral_inv_pow_succ_le hm hρ hR
  rw [show 2 * n + 1 + 1 = 2 * n + 2 by omega] at hbound
  have hcast : ((2 * n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hbound
  have hden : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  calc ρ ^ (4 * n + 2) * ∫ r in ρ..R, (r ^ (2 * n + 2))⁻¹
      ≤ ρ ^ (4 * n + 2) * (1 / ((2 * (n : ℝ) + 1) * ρ ^ (2 * n + 1))) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ρ ^ (2 * n + 1) / (2 * (n : ℝ) + 1) := by
        rw [show 4 * n + 2 = (2 * n + 1) + (2 * n + 1) by omega, pow_add]
        field_simp [hden, (pow_pos hρ (2 * n + 1)).ne']

end intervalIntegral
