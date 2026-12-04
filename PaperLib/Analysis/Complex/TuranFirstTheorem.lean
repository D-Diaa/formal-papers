module

public import PaperLib.Analysis.Complex.TuranFirstTheorem.BinomialEnvelope
public import PaperLib.Analysis.Complex.TuranFirstTheorem.LagrangeNewton
public import PaperLib.Analysis.Complex.TuranFirstTheorem.PowerSumAlgebra
public import PaperLib.Analysis.Complex.TuranFirstTheorem.ReciprocalTruncation
public import PaperLib.Analysis.Complex.TuranSecondTheorem.ExponentialLocalization

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turán's First Main Theorem and Localized Exponential-Polynomial Oscillation

This headline module synthesizes the polynomial-duality, reciprocal-truncation, Wiener `ℓ¹`
envelope, Lagrange–Newton interpolation, and arithmetic-progression discretization layers into the
complete theory of **Turán's First Main Theorem** for generalized complex power sums
`turanPowerSum z b ν = ∑ j : Fin n, b j * (z j) ^ ν` and **Turán's First Exponential-Polynomial
Localization Theorem** on compact intervals `[a, a + d]`.

Given `n ≥ 1` complex nodes `z : Fin n → ℂ` outside the open unit disk (`∀ j, 1 ≤ ‖z j‖`),
arbitrary complex weights `b : Fin n → ℂ`, and any nonnegative integer gap `m : ℕ`, at least one
exponent `ν ∈ Finset.Icc (m + 1) (m + n)` satisfies the sharp lower bound
`(2 ^ n * (m + n).choose n - 1)⁻¹ * ‖∑ j, b j‖ ≤ ‖turanPowerSum z b ν‖`, and hence both the
binomial bound `(2 ^ n * (m + n).choose n)⁻¹ * ‖∑ j, b j‖` and the canonical `2 e` exponential
bound `(n / (2 * e * (m + n))) ^ n * ‖∑ j, b j‖`, with **no** distinctness assumption on `z j`.

## Main mathematical pillars

1. **Unification of Reciprocal-Truncation and Lagrange–Newton Filters**:
   On pairwise distinct nonzero nodes, `turanFilterPoly z m = lagrangeRecipFilter z m`
   (`turanFilterPoly_eq_lagrangeRecipFilter`), and `polyL1Norm (turanFilterPoly z m) ≤
   2 ^ n * (m + n).choose n - 1` (`polyL1Norm_turanFilterPoly_le`), showing `lagrangeRecipFilter`
   extends analytically across coalescing nodes (`polyL1Norm_lagrangeRecipFilter_le`).
2. **Turán's First Main Theorem Across All Classical Formulations**:
   Sharp binomial-minus-one (`turan_first_main_sharp`), binomial (`turan_first_main_binomial`), and
   canonical `2 e` (`turan_first_main_theorem`) inequalities, plus shifted anchor `k` bounds
   (`turan_first_shifted_anchor`), radial scaling (`turan_first_radial_pow`, `turan_first_radial`),
   and unweighted `b = 1` corollaries (`turan_first_unweighted`).
3. **Turán's First Exponential-Polynomial Localization Theorem on `[a, a + d]`**:
   Origin-anchored (`turan_first_exp_poly_origin`), general damped half-plane `∀ j, σ ≤ (lam j).re`
   at anchor `t₀ ≤ a` (`turan_first_exp_poly_damped`, `turan_first_exp_poly_damped_sSup`), and pure
   imaginary oscillatory propagation (`turan_first_oscillatory_localization`,
   `turan_first_oscillatory_subinterval_sSup`).
4. **Concrete Witnesses, Coalesced-Node Phenomena, and End-to-End Sharpness**:
   Exact equality at `(m, n) = (0, 1)` (`turan_first_sharp_eq_fin_one_zero`), coalesced unit-circle
   witnesses (`turan_first_coalesced_pair_unit_witness`,
   `turan_first_coalesced_triple_unit_witness`), and sharpness of window length `n`, `min_j ‖z j‖ ≥
   1`, and `r ^ (m + 1)` radial scaling (`turan_first_window_length_sharpness`,
   `turan_first_exterior_disk_sharpness`, `turan_first_radial_sub_unit_obstruction`,
   `turan_first_radial_exponent_optimality`).

## References

* P. Turán, *On a New Method of Analysis and Its Applications*, Wiley-Interscience, 1984, Ch. 6–7.
* H. L. Montgomery, *Ten Lectures on the Interface Between Analytic Number Theory and Harmonic
  Analysis*, CBMS Regional Conference Series in Mathematics, Vol. 84, AMS, 1994, Ch. 5.
-/

@[expose] public section

namespace TuranFirst

open scoped BigOperators Polynomial

/-! ### Section 1: Unification of Reciprocal-Truncation and Lagrange–Newton Filters -/

private lemma node_ne_zero_of_one_le_norm {w : ℂ} (hw : 1 ≤ ‖w‖) : w ≠ 0 := by
  rintro rfl
  norm_num at hw

/-- **Unification of Reciprocal-Truncation and Lagrange–Newton Filters**
(`\ref{thm:tft-filter-unification}`).
Whenever the complex nodes `z : Fin n → ℂ` are pairwise distinct and nonzero, Montgomery's
reciprocal-series truncation polynomial `turanFilterPoly z m` coincides identically with the
Lagrange–Newton shifted reciprocal interpolant `lagrangeRecipFilter z m`. -/
theorem turanFilterPoly_eq_lagrangeRecipFilter {n : ℕ} {z : Fin n → ℂ}
    (hinj : Function.Injective z) (hz : ∀ j : Fin n, z j ≠ 0) (m : ℕ) :
    turanFilterPoly z m = lagrangeRecipFilter z m :=
  eq_lagrangeRecipFilter_of_support_of_eval hinj hz m (turanFilterPoly z m)
    (support_turanFilterPoly_subset z m) (eval_turanFilterPoly_self z hz m)

/-- Coefficientwise equality between `turanFilterPoly z m` and `lagrangeRecipFilter z m` on
pairwise distinct nonzero node configurations (`\ref{thm:tft-filter-unification}`). -/
theorem coeff_turanFilterPoly_eq_lagrangeRecipFilter {n : ℕ} {z : Fin n → ℂ}
    (hinj : Function.Injective z) (hz : ∀ j : Fin n, z j ≠ 0) (m ν : ℕ) :
    (turanFilterPoly z m).coeff ν = (lagrangeRecipFilter z m).coeff ν := by
  rw [turanFilterPoly_eq_lagrangeRecipFilter hinj hz m]

/-- Pointwise evaluation agreement between `lagrangeRecipFilter z m` and `turanFilterPoly z m` for
pairwise distinct nonzero nodes (`\ref{thm:tft-filter-unification}`). -/
theorem eval_lagrangeRecipFilter_eq_eval_turanFilterPoly {n : ℕ} {z : Fin n → ℂ}
    (hinj : Function.Injective z) (hz : ∀ j : Fin n, z j ≠ 0) (m : ℕ) (w : ℂ) :
    (lagrangeRecipFilter z m).eval w = (turanFilterPoly z m).eval w := by
  rw [turanFilterPoly_eq_lagrangeRecipFilter hinj hz m]

/-- Wiener `ℓ¹` coefficient norm bound `polyL1Norm (recipNodePoly z) ≤ 2 ^ n` whenever all nodes
lie outside the open unit disk `1 ≤ ‖z j‖` (`\ref{thm:tft-filter-l1-sharp}`). -/
theorem polyL1Norm_recipNodePoly_le_two_pow {n : ℕ} (z : Fin n → ℂ)
    (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) :
    polyL1Norm (recipNodePoly z) ≤ (2 : ℝ) ^ n := by
  have hdeg : (recipNodePoly z).natDegree < n + 1 :=
    Nat.lt_succ_of_le (natDegree_recipNodePoly_le z)
  rw [polyL1Norm_eq_sum_range (recipNodePoly z) (n + 1) (Or.inl hdeg)]
  exact sum_norm_coeff_recipNodePoly_le_two_pow z hz

/-- Wiener `ℓ¹` coefficient norm bound `polyL1Norm (recipTruncPoly z m) ≤ (m + n).choose n`
whenever `0 < n` and every node satisfies `1 ≤ ‖z j‖` (`\ref{thm:tft-filter-l1-sharp}`). -/
theorem polyL1Norm_recipTruncPoly_le_choose {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (m : ℕ)
    (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) :
    polyL1Norm (recipTruncPoly z m) ≤ (Nat.choose (m + n) n : ℝ) := by
  have hdeg : (recipTruncPoly z m).natDegree < m + 1 :=
    Nat.lt_succ_of_le (natDegree_recipTruncPoly_le z m)
  rw [polyL1Norm_eq_sum_range (recipTruncPoly z m) (m + 1) (Or.inl hdeg)]
  exact sum_norm_coeff_recipTruncPoly_le_choose hn z hz m

/-- Because `turanFilterPoly z m` is supported inside `Finset.Icc (m + 1) (m + n)`, its Wiener
`ℓ¹` norm equals the sum of its coefficient moduli across `Finset.Icc (m + 1) (m + n)`
(`\ref{thm:tft-filter-l1-sharp}`). -/
theorem polyL1Norm_turanFilterPoly_eq_sum_Icc {n : ℕ} (z : Fin n → ℂ) (m : ℕ) :
    polyL1Norm (turanFilterPoly z m) =
      ∑ ν ∈ Finset.Icc (m + 1) (m + n), ‖(turanFilterPoly z m).coeff ν‖ :=
  polyL1Norm_eq_sum_of_support_subset (turanFilterPoly z m) (Finset.Icc (m + 1) (m + n))
    (fun k hk => support_turanFilterPoly_subset z m k hk)

/-- **Sharp Wiener `ℓ¹` Bound for `turanFilterPoly`** (`\ref{thm:tft-filter-l1-sharp}`).
For `0 < n` and arbitrary complex nodes `z : Fin n → ℂ` (allowing arbitrary multiplicities) with
`1 ≤ ‖z j‖` for all `j : Fin n`, constant-term cancellation in
`turanFilterPoly z m = 1 - recipNodePoly z * recipTruncPoly z m` yields the sharp `ℓ¹` bound
`polyL1Norm (turanFilterPoly z m) ≤ 2 ^ n * (m + n).choose n - 1`. -/
theorem polyL1Norm_turanFilterPoly_le {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (m : ℕ)
    (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) :
    polyL1Norm (turanFilterPoly z m) ≤
      (2 : ℝ) ^ n * (Nat.choose (m + n) n : ℝ) - 1 := by
  have hident : turanFilterPoly z m = 1 - recipNodePoly z * recipTruncPoly z m := by
    rw [← one_sub_turanFilterPoly z m, sub_sub_cancel]
  rw [hident]
  exact polyL1Norm_one_sub_mul_le (recipNodePoly z) (recipTruncPoly z m)
    (coeff_zero_recipNodePoly z) (coeff_zero_recipTruncPoly z m)
    ((2 : ℝ) ^ n) (Nat.choose (m + n) n : ℝ)
    (polyL1Norm_recipNodePoly_le_two_pow z hz)
    (polyL1Norm_recipTruncPoly_le_choose hn z m hz) (by positivity)

/-- Reformulation of `polyL1Norm_turanFilterPoly_le` via `(turanFirstSharpConst m n)⁻¹`
(`\ref{thm:tft-filter-l1-sharp}`). -/
theorem polyL1Norm_turanFilterPoly_le_inv_sharpConst {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ)
    (m : ℕ) (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) :
    polyL1Norm (turanFilterPoly z m) ≤ (turanFirstSharpConst m n)⁻¹ := by
  rw [turanFirstSharpConst_eq, inv_inv]
  exact polyL1Norm_turanFilterPoly_le hn z m hz

/-- Window coefficient sum form of the sharp `2 ^ n * (m + n).choose n - 1` bound for
`turanFilterPoly z m` (`\ref{thm:tft-filter-l1-sharp}`). -/
theorem sum_Icc_norm_coeff_turanFilterPoly_le_sharp {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ)
    (m : ℕ) (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) :
    ∑ ν ∈ Finset.Icc (m + 1) (m + n), ‖(turanFilterPoly z m).coeff ν‖ ≤
      (2 : ℝ) ^ n * (Nat.choose (m + n) n : ℝ) - 1 := by
  rw [← polyL1Norm_turanFilterPoly_eq_sum_Icc z m]
  exact polyL1Norm_turanFilterPoly_le hn z m hz

/-- Uniform evaluation bound on the closed unit disk `‖w‖ ≤ 1` for `turanFilterPoly z m` when
`0 < n` and `∀ j, 1 ≤ ‖z j‖` (`\ref{thm:tft-filter-l1-sharp}`). -/
theorem norm_eval_turanFilterPoly_unit_le {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (m : ℕ)
    (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖(turanFilterPoly z m).eval w‖ ≤
      (2 : ℝ) ^ n * (Nat.choose (m + n) n : ℝ) - 1 :=
  (norm_eval_le_polyL1Norm (turanFilterPoly z m) w hw).trans
    (polyL1Norm_turanFilterPoly_le hn z m hz)

/-- **Uniform Pole-Free Wiener `ℓ¹` Bound for `lagrangeRecipFilter`**
(`\ref{cor:tft-lagrange-analytic-extension}`).
Although each individual Lagrange basis polynomial `lagrangeBasisNode z j` carries factors
`(z j - z k)⁻¹` that diverge as distinct nodes coalesce, their shifted reciprocal sum
`lagrangeRecipFilter z m` equals `turanFilterPoly z m` and hence satisfies the uniform bound
`polyL1Norm (lagrangeRecipFilter z m) ≤ 2 ^ n * (m + n).choose n - 1` whenever `1 ≤ ‖z j‖`,
independent of the minimal node separation `min_{j ≠ k} ‖z j - z k‖`. -/
theorem polyL1Norm_lagrangeRecipFilter_le {n : ℕ} (hn : 0 < n) {z : Fin n → ℂ}
    (hinj : Function.Injective z) (m : ℕ) (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) :
    polyL1Norm (lagrangeRecipFilter z m) ≤
      (2 : ℝ) ^ n * (Nat.choose (m + n) n : ℝ) - 1 := by
  have hzne : ∀ j : Fin n, z j ≠ 0 := fun j => node_ne_zero_of_one_le_norm (hz j)
  rw [← turanFilterPoly_eq_lagrangeRecipFilter hinj hzne m]
  exact polyL1Norm_turanFilterPoly_le hn z m hz

/-- Window `ℓ¹` coefficient sum bound for `lagrangeRecipFilter z m` on injective exterior-disk
node configurations (`\ref{cor:tft-lagrange-analytic-extension}`). -/
theorem sum_Icc_norm_coeff_lagrangeRecipFilter_le_sharp {n : ℕ} (hn : 0 < n) {z : Fin n → ℂ}
    (hinj : Function.Injective z) (m : ℕ) (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) :
    ∑ ν ∈ Finset.Icc (m + 1) (m + n), ‖(lagrangeRecipFilter z m).coeff ν‖ ≤
      (2 : ℝ) ^ n * (Nat.choose (m + n) n : ℝ) - 1 := by
  have heq :
      ∑ ν ∈ Finset.Icc (m + 1) (m + n), ‖(lagrangeRecipFilter z m).coeff ν‖ =
        polyL1Norm (lagrangeRecipFilter z m) :=
    (polyL1Norm_eq_sum_of_support_subset (lagrangeRecipFilter z m) (Finset.Icc (m + 1) (m + n))
      (fun k hk => support_lagrangeRecipFilter_subset z m k hk)).symm
  rw [heq]
  exact polyL1Norm_lagrangeRecipFilter_le hn hinj m hz

/-! ### Section 2: Turán's First Main Theorem (All Classical Formulations) -/

/-- Fundamental filter-duality master bound: for `0 < n` and arbitrary nonzero nodes
`z : Fin n → ℂ` (with arbitrary multiplicities), `‖∑ j, b j‖` is bounded above by
`polyL1Norm (turanFilterPoly z m) * maxWindowPowerSum hn z b m`
(`\ref{thm:tft-first-main-sharp}`). -/
theorem norm_sum_le_polyL1Norm_turanFilterPoly_mul_maxWindow {n : ℕ} (hn : 0 < n)
    (z b : Fin n → ℂ) (m : ℕ) (hz : ∀ j : Fin n, z j ≠ 0) :
    ‖∑ j : Fin n, b j‖ ≤
      polyL1Norm (turanFilterPoly z m) * maxWindowPowerSum hn z b m := by
  rw [polyL1Norm_def]
  exact norm_sum_le_coeff_l1_mul_maxWindow hn z b m (turanFilterPoly z m)
    (support_turanFilterPoly_subset z m) (eval_turanFilterPoly_self z hz m)

/-- Sharp denominator form of the window-maximum upper bound on `‖∑ j, b j‖` when `0 < n` and
`∀ j, 1 ≤ ‖z j‖` (`\ref{thm:tft-first-main-sharp}`). -/
theorem norm_sum_le_sharp_denom_mul_maxWindow {n : ℕ} (hn : 0 < n)
    (z b : Fin n → ℂ) (m : ℕ) (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) :
    ‖∑ j : Fin n, b j‖ ≤
      ((2 : ℝ) ^ n * (Nat.choose (m + n) n : ℝ) - 1) * maxWindowPowerSum hn z b m := by
  have hzne : ∀ j : Fin n, z j ≠ 0 := fun j => node_ne_zero_of_one_le_norm (hz j)
  exact (norm_sum_le_polyL1Norm_turanFilterPoly_mul_maxWindow hn z b m hzne).trans
    (mul_le_mul_of_nonneg_right (polyL1Norm_turanFilterPoly_le hn z m hz)
      (maxWindowPowerSum_nonneg hn z b m))

/-- **Turán's First Main Theorem — Sharp Window-Maximum Form**
(`\ref{thm:tft-first-main-sharp}`).
For `0 < n`, arbitrary complex nodes `z : Fin n → ℂ` with `1 ≤ ‖z j‖` (allowing repeated nodes of
arbitrary multiplicity), arbitrary complex weights `b : Fin n → ℂ`, and any gap `m : ℕ`,
`turanFirstSharpConst m n * ‖∑ j, b j‖ ≤ maxWindowPowerSum hn z b m`. -/
theorem turan_first_main_sharp_maxWindow {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ)
    (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) :
    turanFirstSharpConst m n * ‖∑ j : Fin n, b j‖ ≤ maxWindowPowerSum hn z b m := by
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ n * (Nat.choose (m + n) n : ℝ) - 1 := by
    have h1 := one_le_two_pow_mul_choose_sub_one m n hn
    linarith
  rw [turanFirstSharpConst_eq, inv_mul_le_iff₀ hden_pos]
  exact norm_sum_le_sharp_denom_mul_maxWindow hn z b m hz

/-- **Turán's First Main Theorem — Sharp Binomial-Minus-One Inequality**
(`\ref{thm:tft-first-main-sharp}`).
For `0 < n`, `z b : Fin n → ℂ`, `m : ℕ`, and `∀ j : Fin n, 1 ≤ ‖z j‖`, there exists an integer
exponent `ν ∈ Finset.Icc (m + 1) (m + n)` satisfying
`turanFirstSharpConst m n * ‖∑ j : Fin n, b j‖ ≤ ‖turanPowerSum z b ν‖`. -/
theorem turan_first_main_sharp {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ)
    (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n),
      turanFirstSharpConst m n * ‖∑ j : Fin n, b j‖ ≤ ‖turanPowerSum z b ν‖ :=
  (le_maxWindowPowerSum_iff hn z b m).mp (turan_first_main_sharp_maxWindow hn z b m hz)

/-- Raw finite-sum spelling of `turan_first_main_sharp` (`\ref{thm:tft-first-main-sharp}`). -/
theorem turan_first_main_sharp_raw_sum {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ)
    (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n),
      turanFirstSharpConst m n * ‖∑ j : Fin n, b j‖ ≤
        ‖∑ j : Fin n, b j * (z j) ^ ν‖ := by
  obtain ⟨ν, hν, hbd⟩ := turan_first_main_sharp hn z b m hz
  rw [turanPowerSum_eq] at hbd
  exact ⟨ν, hν, hbd⟩

/-- Window-maximum binomial inequality `(2 ^ n * (m + n).choose n)⁻¹ * ‖∑ j, b j‖ ≤
maxWindowPowerSum hn z b m` (`\ref{thm:tft-first-main-binomial}`). -/
theorem turan_first_main_binomial_maxWindow {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ)
    (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) :
    ((2 : ℝ) ^ n * (Nat.choose (m + n) n : ℝ))⁻¹ * ‖∑ j : Fin n, b j‖ ≤
      maxWindowPowerSum hn z b m := by
  rw [← turanFirstBinomConst_eq]
  exact (mul_le_mul_of_nonneg_right (turanFirstBinomConst_le_sharpConst m n hn)
    (norm_nonneg _)).trans (turan_first_main_sharp_maxWindow hn z b m hz)

/-- **Turán's First Main Theorem — Binomial Inequality** (`\ref{thm:tft-first-main-binomial}`).
For `0 < n`, `z b : Fin n → ℂ`, `m : ℕ`, and `∀ j : Fin n, 1 ≤ ‖z j‖`, there exists
`ν ∈ Finset.Icc (m + 1) (m + n)` satisfying
`(2 ^ n * (m + n).choose n)⁻¹ * ‖∑ j, b j‖ ≤ ‖turanPowerSum z b ν‖`. -/
theorem turan_first_main_binomial {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ)
    (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n),
      ((2 : ℝ) ^ n * (Nat.choose (m + n) n : ℝ))⁻¹ * ‖∑ j : Fin n, b j‖ ≤
        ‖turanPowerSum z b ν‖ :=
  (le_maxWindowPowerSum_iff hn z b m).mp (turan_first_main_binomial_maxWindow hn z b m hz)

/-- **Turán's First Main Theorem — Canonical `2 e` Window-Maximum Inequality**
(`\ref{thm:tft-first-main-canonical}`). -/
theorem turan_first_main_maxWindow {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ)
    (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) :
    ((n : ℝ) / (2 * Real.exp 1 * ((m + n : ℕ) : ℝ))) ^ n * ‖∑ j : Fin n, b j‖ ≤
      maxWindowPowerSum hn z b m := by
  rw [← turanFirstExpConst_eq]
  exact (mul_le_mul_of_nonneg_right (turanFirstExpConst_le_sharpConst m n hn)
    (norm_nonneg _)).trans (turan_first_main_sharp_maxWindow hn z b m hz)

/-- **Turán's First Main Theorem — Canonical `2 e` Exponential Inequality**
(`\ref{thm:tft-first-main-canonical}`; Turán 1984, Ch. 6; Montgomery 1994, Ch. 5).
For any `0 < n`, arbitrary complex nodes `z : Fin n → ℂ` (allowing repeated nodes of any
multiplicity) satisfying `∀ j, 1 ≤ ‖z j‖`, arbitrary complex weights `b : Fin n → ℂ`, and any
nonnegative integer shift `m : ℕ`, at least one integer exponent `ν ∈ Finset.Icc (m + 1) (m + n)`
satisfies `((n : ℝ) / (2 * Real.exp 1 * (m + n))) ^ n * ‖∑ j, b j‖ ≤ ‖turanPowerSum z b ν‖`. -/
theorem turan_first_main_theorem {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ)
    (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n),
      ((n : ℝ) / (2 * Real.exp 1 * ((m + n : ℕ) : ℝ))) ^ n * ‖∑ j : Fin n, b j‖ ≤
        ‖turanPowerSum z b ν‖ :=
  (le_maxWindowPowerSum_iff hn z b m).mp (turan_first_main_maxWindow hn z b m hz)

/-- Raw finite-sum form of `turan_first_main_theorem` (`\ref{thm:tft-first-main-canonical}`). -/
theorem turan_first_main_raw_sum {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ)
    (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n),
      ((n : ℝ) / (2 * Real.exp 1 * ((m + n : ℕ) : ℝ))) ^ n * ‖∑ j : Fin n, b j‖ ≤
        ‖∑ j : Fin n, b j * (z j) ^ ν‖ := by
  obtain ⟨ν, hν, hbd⟩ := turan_first_main_theorem hn z b m hz
  rw [turanPowerSum_eq] at hbd
  exact ⟨ν, hν, hbd⟩

/-! ### Shifted anchor exponents, general radial bounds, and unweighted corollaries -/

/-- **Shifted Anchor Sharp Window Inequality** (`\ref{cor:tft-shifted-anchor}`).
Relative to any anchor exponent `k : ℕ`, the window maximum over `[k + m + 1, k + m + n]` dominates
`turanFirstSharpConst m n * ‖turanPowerSum z b k‖`, with constant depending solely on `(m, n)` and
independent of `k`. -/
theorem turan_first_shifted_anchor_sharp_maxWindow {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ)
    (k m : ℕ) (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) :
    turanFirstSharpConst m n * ‖turanPowerSum z b k‖ ≤ maxWindowPowerSum hn z b (k + m) := by
  let b' : Fin n → ℂ := fun j => b j * (z j) ^ k
  have hbase := turan_first_main_sharp_maxWindow hn z b' m hz
  have hsum_eq : ∑ j : Fin n, b' j = turanPowerSum z b k := (turanPowerSum_eq z b k).symm
  have hwin_eq : maxWindowPowerSum hn z b' m = maxWindowPowerSum hn z b (k + m) := by
    rw [← maxWindowPowerSum_shift_zero hn z b' m, ← maxWindowPowerSum_shift_zero hn z b (k + m)]
    have hb_eq : (fun j : Fin n => b' j * (z j) ^ m) = fun j : Fin n => b j * (z j) ^ (k + m) := by
      funext j
      dsimp only [b']
      rw [mul_assoc, ← pow_add]
    rw [hb_eq]
  rwa [hsum_eq, hwin_eq] at hbase

/-- **Shifted Anchor Sharp Existential Inequality** (`\ref{cor:tft-shifted-anchor}`).
For any anchor exponent `k : ℕ` and gap `m : ℕ`, there exists
`ν ∈ Finset.Icc (k + m + 1) (k + m + n)` such that
`turanFirstSharpConst m n * ‖turanPowerSum z b k‖ ≤ ‖turanPowerSum z b ν‖`. -/
theorem turan_first_shifted_anchor_sharp {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (k m : ℕ)
    (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) :
    ∃ ν ∈ Finset.Icc (k + m + 1) (k + m + n),
      turanFirstSharpConst m n * ‖turanPowerSum z b k‖ ≤ ‖turanPowerSum z b ν‖ :=
  (le_maxWindowPowerSum_iff hn z b (k + m)).mp
    (turan_first_shifted_anchor_sharp_maxWindow hn z b k m hz)

/-- **Shifted Anchor Canonical `2 e` Inequality** (`\ref{cor:tft-shifted-anchor}`).
For any anchor exponent `k : ℕ`, gap `m : ℕ`, and nodes `1 ≤ ‖z j‖`, there exists
`ν ∈ Finset.Icc (k + m + 1) (k + m + n)` satisfying
`((n : ℝ) / (2 * Real.exp 1 * (m + n))) ^ n * ‖turanPowerSum z b k‖ ≤ ‖turanPowerSum z b ν‖`. -/
theorem turan_first_shifted_anchor {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (k m : ℕ)
    (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) :
    ∃ ν ∈ Finset.Icc (k + m + 1) (k + m + n),
      ((n : ℝ) / (2 * Real.exp 1 * ((m + n : ℕ) : ℝ))) ^ n * ‖turanPowerSum z b k‖ ≤
        ‖turanPowerSum z b ν‖ := by
  obtain ⟨ν, hν, hbd⟩ := turan_first_shifted_anchor_sharp hn z b k m hz
  refine ⟨ν, hν, ?_⟩
  rw [← turanFirstExpConst_eq]
  exact (mul_le_mul_of_nonneg_right (turanFirstExpConst_le_sharpConst m n hn)
    (norm_nonneg _)).trans hbd

/-- **Exact Exponent-Dependent Radial Turán Bound (Sharp Form)** (`\ref{thm:tft-radial-scaling}`).
For any `0 < r` and complex nodes satisfying `∀ j, r ≤ ‖z j‖`, rescaling by `r⁻¹` yields an
exponent `ν ∈ Finset.Icc (m + 1) (m + n)` satisfying
`r ^ ν * turanFirstSharpConst m n * ‖∑ j, b j‖ ≤ ‖turanPowerSum z b ν‖`. -/
theorem turan_first_radial_pow_sharp {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ)
    (r : ℝ) (hr : 0 < r) (hz : ∀ j : Fin n, r ≤ ‖z j‖) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n),
      r ^ ν * turanFirstSharpConst m n * ‖∑ j : Fin n, b j‖ ≤ ‖turanPowerSum z b ν‖ := by
  let w : Fin n → ℂ := fun j => (r : ℂ)⁻¹ * z j
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hw_norm : ∀ j : Fin n, 1 ≤ ‖w j‖ := by
    intro j
    dsimp only [w]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, le_inv_mul_iff₀ hr]
    linarith [hz j]
  obtain ⟨ν, hν, hbd⟩ := turan_first_main_sharp hn w b m hw_norm
  refine ⟨ν, hν, ?_⟩
  have hz_eq : z = fun j : Fin n => (r : ℂ) * w j := by
    funext j
    dsimp only [w]
    rw [← mul_assoc, mul_inv_cancel₀ hr_ne, one_mul]
  have hscale : ‖turanPowerSum z b ν‖ = r ^ ν * ‖turanPowerSum w b ν‖ := by
    conv_lhs => rw [hz_eq]
    rw [turanPowerSum_scale_nodes, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
  rw [hscale, mul_assoc]
  exact mul_le_mul_of_nonneg_left hbd (pow_nonneg hr.le ν)

/-- **Exact Exponent-Dependent Radial Turán Bound (`2 e` Form)** (`\ref{thm:tft-radial-scaling}`).
For any `0 < r` and `∀ j, r ≤ ‖z j‖`, there exists `ν ∈ Finset.Icc (m + 1) (m + n)` satisfying
`r ^ ν * ((n : ℝ) / (2 * e * (m + n))) ^ n * ‖∑ j, b j‖ ≤ ‖turanPowerSum z b ν‖`. -/
theorem turan_first_radial_pow {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ)
    (r : ℝ) (hr : 0 < r) (hz : ∀ j : Fin n, r ≤ ‖z j‖) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n),
      r ^ ν * ((n : ℝ) / (2 * Real.exp 1 * ((m + n : ℕ) : ℝ))) ^ n * ‖∑ j : Fin n, b j‖ ≤
        ‖turanPowerSum z b ν‖ := by
  obtain ⟨ν, hν, hbd⟩ := turan_first_radial_pow_sharp hn z b m r hr hz
  refine ⟨ν, hν, ?_⟩
  rw [← turanFirstExpConst_eq]
  refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans hbd
  exact mul_le_mul_of_nonneg_left (turanFirstExpConst_le_sharpConst m n hn) (pow_nonneg hr.le ν)

/-- **Exterior-Disk Radial Scaling (`1 ≤ r`, Sharp Form)** (`\ref{thm:tft-radial-scaling}`).
When `1 ≤ r` and `∀ j : Fin n, r ≤ ‖z j‖`, monotonicity `r ^ (m + 1) ≤ r ^ ν` across
`ν ∈ Finset.Icc (m + 1) (m + n)` yields
`r ^ (m + 1) * turanFirstSharpConst m n * ‖∑ j, b j‖ ≤ ‖turanPowerSum z b ν‖`. -/
theorem turan_first_radial_sharp {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ)
    (r : ℝ) (hr : 1 ≤ r) (hz : ∀ j : Fin n, r ≤ ‖z j‖) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n),
      r ^ (m + 1) * turanFirstSharpConst m n * ‖∑ j : Fin n, b j‖ ≤
        ‖turanPowerSum z b ν‖ := by
  obtain ⟨ν, hν, hbd⟩ := turan_first_radial_pow_sharp hn z b m r (lt_of_lt_of_le zero_lt_one hr) hz
  refine ⟨ν, hν, ?_⟩
  have hpow : r ^ (m + 1) ≤ r ^ ν := pow_le_pow_right₀ hr (Finset.mem_Icc.mp hν).1
  have hsharp_nn : 0 ≤ turanFirstSharpConst m n * ‖∑ j : Fin n, b j‖ :=
    mul_nonneg (turanFirstSharpConst_pos m n hn).le (norm_nonneg _)
  rw [mul_assoc]
  rw [mul_assoc] at hbd
  exact (mul_le_mul_of_nonneg_right hpow hsharp_nn).trans hbd

/-- Window-maximum form of `turan_first_radial_sharp` for `1 ≤ r`
(`\ref{thm:tft-radial-scaling}`). -/
theorem turan_first_radial_sharp_maxWindow {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ)
    (r : ℝ) (hr : 1 ≤ r) (hz : ∀ j : Fin n, r ≤ ‖z j‖) :
    r ^ (m + 1) * turanFirstSharpConst m n * ‖∑ j : Fin n, b j‖ ≤
      maxWindowPowerSum hn z b m :=
  (le_maxWindowPowerSum_iff hn z b m).mpr (turan_first_radial_sharp hn z b m r hr hz)

/-- **Exterior-Disk Radial Scaling (`1 ≤ r`, Canonical `2 e` Form)**
(`\ref{thm:tft-radial-scaling}`).
When `1 ≤ r` and `∀ j : Fin n, r ≤ ‖z j‖`, there exists `ν ∈ Finset.Icc (m + 1) (m + n)` such that
`r ^ (m + 1) * ((n : ℝ) / (2 * e * (m + n))) ^ n * ‖∑ j, b j‖ ≤ ‖turanPowerSum z b ν‖`. -/
theorem turan_first_radial {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ)
    (r : ℝ) (hr : 1 ≤ r) (hz : ∀ j : Fin n, r ≤ ‖z j‖) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n),
      r ^ (m + 1) * ((n : ℝ) / (2 * Real.exp 1 * ((m + n : ℕ) : ℝ))) ^ n *
          ‖∑ j : Fin n, b j‖ ≤
        ‖turanPowerSum z b ν‖ := by
  obtain ⟨ν, hν, hbd⟩ := turan_first_radial_sharp hn z b m r hr hz
  refine ⟨ν, hν, ?_⟩
  rw [← turanFirstExpConst_eq]
  refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans hbd
  exact mul_le_mul_of_nonneg_left (turanFirstExpConst_le_sharpConst m n hn)
    (pow_nonneg (zero_le_one.trans hr) (m + 1))

/-- Two-regime radial bound valid unconditionally for all `0 < r` via
`min (r ^ (m + 1)) (r ^ (m + n))` (`\ref{thm:tft-radial-scaling}`). -/
theorem turan_first_radial_min_pow {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ)
    (r : ℝ) (hr : 0 < r) (hz : ∀ j : Fin n, r ≤ ‖z j‖) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n),
      min (r ^ (m + 1)) (r ^ (m + n)) * turanFirstSharpConst m n * ‖∑ j : Fin n, b j‖ ≤
        ‖turanPowerSum z b ν‖ := by
  obtain ⟨ν, hν, hbd⟩ := turan_first_radial_pow_sharp hn z b m r hr hz
  refine ⟨ν, hν, ?_⟩
  rcases Finset.mem_Icc.mp hν with ⟨hlo, hhi⟩
  have hmin_le : min (r ^ (m + 1)) (r ^ (m + n)) ≤ r ^ ν := by
    rcases le_or_gt 1 r with hr1 | hr1
    · exact (min_le_left _ _).trans (pow_le_pow_right₀ hr1 hlo)
    · exact (min_le_right _ _).trans (pow_le_pow_of_le_one hr.le hr1.le hhi)
  have hsharp_nn : 0 ≤ turanFirstSharpConst m n * ‖∑ j : Fin n, b j‖ :=
    mul_nonneg (turanFirstSharpConst_pos m n hn).le (norm_nonneg _)
  rw [mul_assoc]
  rw [mul_assoc] at hbd
  exact (mul_le_mul_of_nonneg_right hmin_le hsharp_nn).trans hbd

/-- **Unweighted Power-Sum Corollary (Sharp Window Form)**
(`\ref{cor:tft-unweighted-power-sums}`).
Specializing `b = fun _ => 1` gives `‖∑ j, b j‖ = n`, so
`(n : ℝ) * turanFirstSharpConst m n ≤ maxWindowPowerSum hn z (fun _ => 1) m`. -/
theorem turan_first_unweighted_sharp_maxWindow {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (m : ℕ)
    (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) :
    (n : ℝ) * turanFirstSharpConst m n ≤
      maxWindowPowerSum hn z (fun _ => (1 : ℂ)) m := by
  have hbd := turan_first_main_sharp_maxWindow hn z (fun _ => (1 : ℂ)) m hz
  have hsum : ‖∑ _j : Fin n, (1 : ℂ)‖ = (n : ℝ) := by simp
  rw [hsum, mul_comm] at hbd
  exact hbd

/-- **Unweighted Power-Sum Corollary (Sharp Existential Form)**
(`\ref{cor:tft-unweighted-power-sums}`). -/
theorem turan_first_unweighted_sharp {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (m : ℕ)
    (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n),
      (n : ℝ) * turanFirstSharpConst m n ≤ ‖∑ j : Fin n, (z j) ^ ν‖ := by
  obtain ⟨ν, hν, hbd⟩ :=
    (le_maxWindowPowerSum_iff hn z (fun _ => (1 : ℂ)) m).mp
      (turan_first_unweighted_sharp_maxWindow hn z m hz)
  refine ⟨ν, hν, ?_⟩
  rw [turanPowerSum_eq] at hbd
  simpa only [one_mul] using hbd

/-- **Unweighted Power-Sum Corollary (Canonical `2 e` Window Form)**
(`\ref{cor:tft-unweighted-power-sums}`). -/
theorem turan_first_unweighted_maxWindow {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (m : ℕ)
    (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) :
    (n : ℝ) * ((n : ℝ) / (2 * Real.exp 1 * ((m + n : ℕ) : ℝ))) ^ n ≤
      maxWindowPowerSum hn z (fun _ => (1 : ℂ)) m := by
  rw [← turanFirstExpConst_eq]
  exact (mul_le_mul_of_nonneg_left (turanFirstExpConst_le_sharpConst m n hn)
    (Nat.cast_nonneg n)).trans (turan_first_unweighted_sharp_maxWindow hn z m hz)

/-- **Unweighted Power-Sum Corollary (`b = fun _ => 1`, Canonical `2 e` Existential Form)**
(`\ref{cor:tft-unweighted-power-sums}`).
For `0 < n`, `m : ℕ`, and `∀ j : Fin n, 1 ≤ ‖z j‖`, there exists `ν ∈ Finset.Icc (m + 1) (m + n)`
such that `(n : ℝ) * ((n : ℝ) / (2 * e * (m + n))) ^ n ≤ ‖∑ j : Fin n, (z j) ^ ν‖`. -/
theorem turan_first_unweighted {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (m : ℕ)
    (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n),
      (n : ℝ) * ((n : ℝ) / (2 * Real.exp 1 * ((m + n : ℕ) : ℝ))) ^ n ≤
        ‖∑ j : Fin n, (z j) ^ ν‖ := by
  obtain ⟨ν, hν, hbd⟩ := turan_first_unweighted_sharp hn z m hz
  refine ⟨ν, hν, ?_⟩
  rw [← turanFirstExpConst_eq]
  exact (mul_le_mul_of_nonneg_left (turanFirstExpConst_le_sharpConst m n hn)
    (Nat.cast_nonneg n)).trans hbd

/-- Zero-shift (`m = 0`) unweighted sharp inequality: for `0 < n` and `∀ j, 1 ≤ ‖z j‖`, some
`ν ∈ Finset.Icc 1 n` satisfies `(n : ℝ) / (2 ^ n - 1) ≤ ‖∑ j, (z j) ^ ν‖`
(`\ref{cor:tft-unweighted-power-sums}`). -/
theorem turan_first_unweighted_zero_shift_sharp {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ)
    (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) :
    ∃ ν ∈ Finset.Icc 1 n,
      (n : ℝ) / ((2 : ℝ) ^ n - 1) ≤ ‖∑ j : Fin n, (z j) ^ ν‖ := by
  obtain ⟨ν, hν, hbd⟩ := turan_first_unweighted_sharp hn z 0 hz
  rw [turanFirstSharpConst_zero_left, ← div_eq_mul_inv] at hbd
  rw [Nat.zero_add, Nat.zero_add] at hν
  exact ⟨ν, hν, hbd⟩

/-- Zero-shift (`m = 0`) unweighted `2 e` inequality: for `0 < n` and `∀ j, 1 ≤ ‖z j‖`, some
`ν ∈ Finset.Icc 1 n` satisfies `(n : ℝ) * (1 / (2 * e)) ^ n ≤ ‖∑ j, (z j) ^ ν‖`
(`\ref{cor:tft-unweighted-power-sums}`). -/
theorem turan_first_unweighted_zero_shift {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ)
    (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) :
    ∃ ν ∈ Finset.Icc 1 n,
      (n : ℝ) * (1 / (2 * Real.exp 1)) ^ n ≤ ‖∑ j : Fin n, (z j) ^ ν‖ := by
  obtain ⟨ν, hν, hbd⟩ := turan_first_unweighted hn z 0 hz
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hratio : (n : ℝ) / (2 * Real.exp 1 * ((0 + n : ℕ) : ℝ)) = 1 / (2 * Real.exp 1) := by
    rw [Nat.zero_add]
    field_simp [hn_ne, (Real.exp_pos 1).ne']
  rw [hratio] at hbd
  rw [Nat.zero_add, Nat.zero_add] at hν
  exact ⟨ν, hν, hbd⟩

/-! ### Section 3: Turán's First Exponential-Polynomial Localization Theorem on `[a, a + d]` -/

private lemma continuous_ratio_pow_le_discrete_expConst {a d : ℝ} {n : ℕ}
    (ha : 0 ≤ a) (hd : 0 < d) (hn : 0 < n) :
    (d / (2 * Real.exp 1 * (a + d))) ^ n ≤
      ((n : ℝ) / (2 * Real.exp 1 * ((TuranSecond.expSampleOffset a d n + n : ℕ) : ℝ))) ^ n := by
  have h2e_pos : 0 < 2 * Real.exp 1 := mul_pos zero_lt_two (Real.exp_pos 1)
  have had_pos : 0 < a + d := by linarith
  have hdiv :
      (d / (a + d)) / (2 * Real.exp 1) ≤
        ((n : ℝ) / ((TuranSecond.expSampleOffset a d n + n : ℕ) : ℝ)) / (2 * Real.exp 1) :=
    div_le_div_of_nonneg_right (TuranSecond.interval_ratio_le_sample_ratio ha hd hn) h2e_pos.le
  rw [div_div, mul_comm (a + d) (2 * Real.exp 1), div_div, mul_comm _ (2 * Real.exp 1)] at hdiv
  exact pow_le_pow_left₀ (div_nonneg hd.le (mul_pos h2e_pos had_pos).le) hdiv n

/-- **Sharp Grid-Offset Origin Exponential-Polynomial Localization**
(`\ref{thm:tft-exp-poly-origin}`).
For `0 < n`, `0 ≤ a`, `0 < d`, and complex frequencies with nonnegative real parts
`∀ j, 0 ≤ (lam j).re`, sampling `TuranSecond.complexExpPoly lam b` on the Turán–Montgomery grid
yields both a point `t ∈ Set.Icc a (a + d)` and the compact-interval `sSup` lower bound with the
sharp discrete constant `turanFirstSharpConst (TuranSecond.expSampleOffset a d n) n`. -/
theorem turan_first_exp_poly_origin_sharp {n : ℕ} (hn : 0 < n) (lam b : Fin n → ℂ)
    (a d : ℝ) (ha : 0 ≤ a) (hd : 0 < d) (hre : ∀ j : Fin n, 0 ≤ (lam j).re) :
    (∃ t ∈ Set.Icc a (a + d),
        turanFirstSharpConst (TuranSecond.expSampleOffset a d n) n *
            ‖TuranSecond.complexExpPoly lam b 0‖ ≤
          ‖TuranSecond.complexExpPoly lam b t‖) ∧
      turanFirstSharpConst (TuranSecond.expSampleOffset a d n) n *
          ‖TuranSecond.complexExpPoly lam b 0‖ ≤
        sSup ((fun t : ℝ => ‖TuranSecond.complexExpPoly lam b t‖) '' Set.Icc a (a + d)) := by
  let m : ℕ := TuranSecond.expSampleOffset a d n
  let h : ℝ := TuranSecond.expSampleStep a d n
  have hh_pos : 0 < h := TuranSecond.expSampleStep_pos ha hd hn
  let z : Fin n → ℂ := TuranSecond.expSampleNode lam h
  have hz : ∀ j : Fin n, 1 ≤ ‖z j‖ :=
    fun j => TuranSecond.one_le_norm_expSampleNode_of_nonneg_re hh_pos.le (hre j)
  obtain ⟨ν, hν, hbd⟩ := turan_first_main_sharp_raw_sum hn z b m hz
  rw [← TuranSecond.complexExpPoly_zero_time lam b] at hbd
  exact TuranSecond.exists_mem_Icc_of_origin_power_sum_bound lam b ha hd hn hν hbd

/-- **Turán's First Exponential-Polynomial Localization Theorem (Origin-Anchored Form)**
(`\ref{thm:tft-exp-poly-origin}`; Turán 1984, Ch. 6; Montgomery 1994, Ch. 5).
For `0 < n`, `lam b : Fin n → ℂ`, `0 ≤ a`, `0 < d`, and `∀ j : Fin n, 0 ≤ (lam j).re`, there exists
`t ∈ Set.Icc a (a + d)` such that
`(d / (2 * Real.exp 1 * (a + d))) ^ n * ‖complexExpPoly lam b 0‖ ≤ ‖complexExpPoly lam b t‖`. -/
theorem turan_first_exp_poly_origin {n : ℕ} (hn : 0 < n) (lam b : Fin n → ℂ)
    (a d : ℝ) (ha : 0 ≤ a) (hd : 0 < d) (hre : ∀ j : Fin n, 0 ≤ (lam j).re) :
    ∃ t ∈ Set.Icc a (a + d),
      (d / (2 * Real.exp 1 * (a + d))) ^ n * ‖TuranSecond.complexExpPoly lam b 0‖ ≤
        ‖TuranSecond.complexExpPoly lam b t‖ := by
  obtain ⟨⟨t, ht, hbd⟩, _⟩ := turan_first_exp_poly_origin_sharp hn lam b a d ha hd hre
  refine ⟨t, ht, ?_⟩
  have hstep1 :
      (d / (2 * Real.exp 1 * (a + d))) ^ n ≤
        turanFirstExpConst (TuranSecond.expSampleOffset a d n) n := by
    rw [turanFirstExpConst_eq]
    exact continuous_ratio_pow_le_discrete_expConst ha hd hn
  have hstep2 := hstep1.trans (turanFirstExpConst_le_sharpConst _ n hn)
  exact (mul_le_mul_of_nonneg_right hstep2 (norm_nonneg _)).trans hbd

/-- Compact-interval `sSup` norm formulation of `turan_first_exp_poly_origin`
(`\ref{thm:tft-exp-poly-origin}`). -/
theorem turan_first_exp_poly_origin_sSup {n : ℕ} (hn : 0 < n) (lam b : Fin n → ℂ)
    (a d : ℝ) (ha : 0 ≤ a) (hd : 0 < d) (hre : ∀ j : Fin n, 0 ≤ (lam j).re) :
    (d / (2 * Real.exp 1 * (a + d))) ^ n * ‖TuranSecond.complexExpPoly lam b 0‖ ≤
      sSup ((fun t : ℝ => ‖TuranSecond.complexExpPoly lam b t‖) '' Set.Icc a (a + d)) := by
  obtain ⟨t, ht, hbd⟩ := turan_first_exp_poly_origin hn lam b a d ha hd hre
  exact hbd.trans (TuranSecond.norm_complexExpPoly_le_sSup_Icc lam b ht)

/-- **Turán's First Exponential-Polynomial Localization Theorem — General Damped Half-Plane Form**
(`\ref{thm:tft-exp-poly-damped}`; Turán 1984, Ch. 6; Montgomery 1994, Ch. 5).
Let `0 < n`, `lam b : Fin n → ℂ`, `σ t₀ a d : ℝ` with `t₀ ≤ a`, `0 < d`, and suppose every
frequency lies in the half-plane `σ ≤ (lam j).re`. Then there exists a point
`t ∈ Set.Icc a (a + d)` such that
`Real.exp (σ * (t - t₀)) * (d / (2 * e * (a - t₀ + d))) ^ n * ‖complexExpPoly lam b t₀‖ ≤
‖complexExpPoly lam b t‖`. -/
theorem turan_first_exp_poly_damped {n : ℕ} (hn : 0 < n) (lam b : Fin n → ℂ)
    (σ t₀ a d : ℝ) (ht₀ : t₀ ≤ a) (hd : 0 < d) (hσ : ∀ j : Fin n, σ ≤ (lam j).re) :
    ∃ t ∈ Set.Icc a (a + d),
      Real.exp (σ * (t - t₀)) *
          (d / (2 * Real.exp 1 * (a - t₀ + d))) ^ n *
          ‖TuranSecond.complexExpPoly lam b t₀‖ ≤
        ‖TuranSecond.complexExpPoly lam b t‖ := by
  let lam' : Fin n → ℂ := fun j => lam j - (σ : ℂ)
  let b' : Fin n → ℂ := fun j => b j * Complex.exp (lam j * (t₀ : ℂ))
  have ha' : 0 ≤ a - t₀ := sub_nonneg.mpr ht₀
  have hre' : ∀ j : Fin n, 0 ≤ (lam' j).re := fun j => by
    dsimp only [lam']
    simp [sub_nonneg, hσ j]
  obtain ⟨s, hs, hbd⟩ := turan_first_exp_poly_origin hn lam' b' (a - t₀) d ha' hd hre'
  let t : ℝ := t₀ + s
  have ht_mem : t ∈ Set.Icc a (a + d) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hts : t - t₀ = s := by
    dsimp only [t]
    ring
  have h0_norm :
      ‖TuranSecond.complexExpPoly lam' b' 0‖ = ‖TuranSecond.complexExpPoly lam b t₀‖ := by
    rw [TuranSecond.norm_complexExpPoly_real_shift lam b' σ 0, mul_zero, Real.exp_zero, one_mul]
    have hshift := TuranSecond.complexExpPoly_time_shift lam b t₀ 0
    rw [add_zero] at hshift
    rw [hshift]
  have hs_norm :
      ‖TuranSecond.complexExpPoly lam' b' s‖ =
        Real.exp (-σ * s) * ‖TuranSecond.complexExpPoly lam b t‖ := by
    rw [TuranSecond.norm_complexExpPoly_real_shift lam b' σ s,
      ← TuranSecond.complexExpPoly_time_shift lam b t₀ s]
  rw [h0_norm, hs_norm] at hbd
  refine ⟨t, ht_mem, ?_⟩
  rw [hts, mul_assoc]
  have hmul := mul_le_mul_of_nonneg_left hbd (Real.exp_pos (σ * s)).le
  have hexp_cancel :
      Real.exp (σ * s) * (Real.exp (-σ * s) * ‖TuranSecond.complexExpPoly lam b t‖) =
        ‖TuranSecond.complexExpPoly lam b t‖ := by
    rw [← mul_assoc, ← Real.exp_add]
    have hzero : σ * s + -σ * s = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul]
  rwa [hexp_cancel] at hmul

/-- Origin-anchored (`t₀ = 0 ≤ a`) specialization of `turan_first_exp_poly_damped`
(`\ref{thm:tft-exp-poly-damped}`). -/
theorem turan_first_exp_poly_damped_origin {n : ℕ} (hn : 0 < n) (lam b : Fin n → ℂ)
    (σ a d : ℝ) (ha : 0 ≤ a) (hd : 0 < d) (hσ : ∀ j : Fin n, σ ≤ (lam j).re) :
    ∃ t ∈ Set.Icc a (a + d),
      Real.exp (σ * t) *
          (d / (2 * Real.exp 1 * (a + d))) ^ n *
          ‖TuranSecond.complexExpPoly lam b 0‖ ≤
        ‖TuranSecond.complexExpPoly lam b t‖ := by
  obtain ⟨t, ht, hbd⟩ := turan_first_exp_poly_damped hn lam b σ 0 a d ha hd hσ
  rw [sub_zero, sub_zero] at hbd
  exact ⟨t, ht, hbd⟩

/-- **Compact-Interval `sSup` Bound for Damped Half-Plane Exponential Polynomials**
(`\ref{thm:tft-exp-poly-damped}`).
For arbitrary real spectral bound `σ : ℝ` (`∀ j, σ ≤ (lam j).re`) and `t₀ ≤ a`, `0 < d`, replacing
`Real.exp (σ * (t - t₀))` by its endpoint minimum over `t ∈ [a, a + d]` yields a `t`-independent
lower bound on `sSup ((fun t => ‖complexExpPoly lam b t‖) '' Set.Icc a (a + d))`. -/
theorem turan_first_exp_poly_damped_sSup {n : ℕ} (hn : 0 < n) (lam b : Fin n → ℂ)
    (σ t₀ a d : ℝ) (ht₀ : t₀ ≤ a) (hd : 0 < d) (hσ : ∀ j : Fin n, σ ≤ (lam j).re) :
    min (Real.exp (σ * (a - t₀))) (Real.exp (σ * (a - t₀ + d))) *
        (d / (2 * Real.exp 1 * (a - t₀ + d))) ^ n *
        ‖TuranSecond.complexExpPoly lam b t₀‖ ≤
      sSup ((fun t : ℝ => ‖TuranSecond.complexExpPoly lam b t‖) '' Set.Icc a (a + d)) := by
  obtain ⟨t, ht, hbd⟩ := turan_first_exp_poly_damped hn lam b σ t₀ a d ht₀ hd hσ
  have hexp_min :
      min (Real.exp (σ * (a - t₀))) (Real.exp (σ * (a - t₀ + d))) ≤
        Real.exp (σ * (t - t₀)) := by
    rcases le_or_gt 0 σ with hσ_nn | hσ_neg
    · exact (min_le_left _ _).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hσ_nn))
    · exact (min_le_right _ _).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith [ht.2]) hσ_neg.le))
  have h2e_pos : 0 < 2 * Real.exp 1 := mul_pos zero_lt_two (Real.exp_pos 1)
  have had_pos : 0 < a - t₀ + d := by linarith
  have hfac_nn :
      0 ≤ (d / (2 * Real.exp 1 * (a - t₀ + d))) ^ n *
        ‖TuranSecond.complexExpPoly lam b t₀‖ :=
    mul_nonneg (pow_nonneg (div_nonneg hd.le (mul_pos h2e_pos had_pos).le) n) (norm_nonneg _)
  have hstep := mul_le_mul_of_nonneg_right hexp_min hfac_nn
  rw [mul_assoc]
  rw [mul_assoc] at hbd
  exact (hstep.trans hbd).trans (TuranSecond.norm_complexExpPoly_le_sSup_Icc lam b ht)

/-- When `0 ≤ σ` (`∀ j, σ ≤ (lam j).re`) and `t₀ ≤ a`, the growth factor `Real.exp (σ * (a - t₀))`
at the left endpoint lower-bounds the supremum norm on `Set.Icc a (a + d)`
(`\ref{thm:tft-exp-poly-damped}`). -/
theorem turan_first_exp_poly_damped_nonneg_sigma_sSup {n : ℕ} (hn : 0 < n) (lam b : Fin n → ℂ)
    (σ t₀ a d : ℝ) (hσ0 : 0 ≤ σ) (ht₀ : t₀ ≤ a) (hd : 0 < d)
    (hσ : ∀ j : Fin n, σ ≤ (lam j).re) :
    Real.exp (σ * (a - t₀)) *
        (d / (2 * Real.exp 1 * (a - t₀ + d))) ^ n *
        ‖TuranSecond.complexExpPoly lam b t₀‖ ≤
      sSup ((fun t : ℝ => ‖TuranSecond.complexExpPoly lam b t‖) '' Set.Icc a (a + d)) := by
  have hmin_eq :
      min (Real.exp (σ * (a - t₀))) (Real.exp (σ * (a - t₀ + d))) =
        Real.exp (σ * (a - t₀)) :=
    min_eq_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hσ0))
  rw [← hmin_eq]
  exact turan_first_exp_poly_damped_sSup hn lam b σ t₀ a d ht₀ hd hσ

/-- **Purely Imaginary / Trigonometric Polynomial Localization**
(`\ref{cor:tft-exp-poly-oscillatory}`).
When all frequencies are purely imaginary (`∀ j, (lam j).re = 0`), for every anchor `t₀ ≤ a` and
every interval `[a, a + d]` (`0 < d`), there exists `t ∈ Set.Icc a (a + d)` satisfying
`(d / (2 * e * (a - t₀ + d))) ^ n * ‖complexExpPoly lam b t₀‖ ≤ ‖complexExpPoly lam b t‖`. -/
theorem turan_first_oscillatory_localization {n : ℕ} (hn : 0 < n) (lam b : Fin n → ℂ)
    (hre : ∀ j : Fin n, (lam j).re = 0) (t₀ a d : ℝ) (ht₀ : t₀ ≤ a) (hd : 0 < d) :
    ∃ t ∈ Set.Icc a (a + d),
      (d / (2 * Real.exp 1 * (a - t₀ + d))) ^ n *
          ‖TuranSecond.complexExpPoly lam b t₀‖ ≤
        ‖TuranSecond.complexExpPoly lam b t‖ := by
  have hσ : ∀ j : Fin n, (0 : ℝ) ≤ (lam j).re := fun j => (hre j).symm.le
  obtain ⟨t, ht, hbd⟩ := turan_first_exp_poly_damped hn lam b 0 t₀ a d ht₀ hd hσ
  rw [zero_mul, Real.exp_zero, one_mul] at hbd
  exact ⟨t, ht, hbd⟩

/-- Compact-interval `sSup` form of `turan_first_oscillatory_localization`
(`\ref{cor:tft-exp-poly-oscillatory}`). -/
theorem turan_first_oscillatory_localization_sSup {n : ℕ} (hn : 0 < n) (lam b : Fin n → ℂ)
    (hre : ∀ j : Fin n, (lam j).re = 0) (t₀ a d : ℝ) (ht₀ : t₀ ≤ a) (hd : 0 < d) :
    (d / (2 * Real.exp 1 * (a - t₀ + d))) ^ n *
        ‖TuranSecond.complexExpPoly lam b t₀‖ ≤
      sSup ((fun t : ℝ => ‖TuranSecond.complexExpPoly lam b t‖) '' Set.Icc a (a + d)) := by
  obtain ⟨t, ht, hbd⟩ := turan_first_oscillatory_localization hn lam b hre t₀ a d ht₀ hd
  exact hbd.trans (TuranSecond.norm_complexExpPoly_le_sSup_Icc lam b ht)

/-- Backward-in-time oscillatory localization (`a + d ≤ t₀`): for purely imaginary frequencies
`∀ j, (lam j).re = 0`, time reversal `t ↦ -t` propagates values from any right-hand anchor
`t₀ ≥ a + d` backward into `Set.Icc a (a + d)` (`\ref{cor:tft-exp-poly-oscillatory}`). -/
theorem turan_first_oscillatory_backward {n : ℕ} (hn : 0 < n) (lam b : Fin n → ℂ)
    (hre : ∀ j : Fin n, (lam j).re = 0) (t₀ a d : ℝ) (ht₀ : a + d ≤ t₀) (hd : 0 < d) :
    ∃ t ∈ Set.Icc a (a + d),
      (d / (2 * Real.exp 1 * (t₀ - a))) ^ n *
          ‖TuranSecond.complexExpPoly lam b t₀‖ ≤
        ‖TuranSecond.complexExpPoly lam b t‖ := by
  have hre_neg : ∀ j : Fin n, ((-lam) j).re = 0 := fun j => by simp [hre j]
  have hanc : -t₀ ≤ -(a + d) := by linarith
  obtain ⟨s, hs, hbd⟩ :=
    turan_first_oscillatory_localization hn (-lam) b hre_neg (-t₀) (-(a + d)) d hanc hd
  refine ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
  have hlen : -(a + d) - -t₀ + d = t₀ - a := by ring
  rw [hlen, ← TuranSecond.complexExpPoly_time_neg lam b (-t₀), neg_neg,
    ← TuranSecond.complexExpPoly_time_neg lam b s] at hbd
  exact hbd

/-- **Quantitative Uniform Oscillation Propagation on Nested Intervals**
(`\ref{cor:tft-exp-poly-oscillatory}`; Turán 1984, Ch. 6; Montgomery 1994, Ch. 5).
For any `n`-term generalized trigonometric polynomial (`∀ j, (lam j).re = 0`) and any compact
subinterval `Set.Icc a (a + d) ⊆ Set.Icc A (A + D)` (`0 < d`, `A ≤ a`, `a + d ≤ A + D`),
`(d / (2 * e * D)) ^ n * sSup_{[A, A + D]} ‖f‖ ≤ sSup_{[a, a + d]} ‖f‖`. -/
theorem turan_first_oscillatory_subinterval_sSup {n : ℕ} (hn : 0 < n) (lam b : Fin n → ℂ)
    (hre : ∀ j : Fin n, (lam j).re = 0)
    (A D a d : ℝ) (hd : 0 < d) (hA : A ≤ a) (hAD : a + d ≤ A + D) :
    (d / (2 * Real.exp 1 * D)) ^ n *
        sSup ((fun t : ℝ => ‖TuranSecond.complexExpPoly lam b t‖) '' Set.Icc A (A + D)) ≤
      sSup ((fun t : ℝ => ‖TuranSecond.complexExpPoly lam b t‖) '' Set.Icc a (a + d)) := by
  have hD_pos : 0 < D := lt_of_lt_of_le hd (by linarith)
  have h2e_pos : 0 < 2 * Real.exp 1 := mul_pos zero_lt_two (Real.exp_pos 1)
  have hbase_nn : 0 ≤ d / (2 * Real.exp 1 * D) := div_nonneg hd.le (mul_pos h2e_pos hD_pos).le
  obtain ⟨tₘ, htₘ, hmax⟩ :=
    TuranSecond.exists_mem_Icc_norm_complexExpPoly_eq_sSup lam b hD_pos.le
  rw [← hmax]
  rcases le_total tₘ a with hleft | hmid_right
  · obtain ⟨t, ht, hbd⟩ := turan_first_oscillatory_localization hn lam b hre tₘ a d hleft hd
    have hdiv_le : d / (2 * Real.exp 1 * D) ≤ d / (2 * Real.exp 1 * (a - tₘ + d)) :=
      div_le_div_of_nonneg_left hd.le (mul_pos h2e_pos (by linarith))
        (mul_le_mul_of_nonneg_left (by linarith [htₘ.1]) h2e_pos.le)
    exact ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hbase_nn hdiv_le n)
      (norm_nonneg _)).trans hbd).trans (TuranSecond.norm_complexExpPoly_le_sSup_Icc lam b ht)
  · rcases le_total tₘ (a + d) with hinside | hright
    · have htₘ_in : tₘ ∈ Set.Icc a (a + d) := ⟨hmid_right, hinside⟩
      have h1_le_e : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have hbase_le_one : d / (2 * Real.exp 1 * D) ≤ 1 := by
        rw [div_le_one (mul_pos h2e_pos hD_pos)]
        nlinarith
      calc
        (d / (2 * Real.exp 1 * D)) ^ n * ‖TuranSecond.complexExpPoly lam b tₘ‖ ≤
            1 * ‖TuranSecond.complexExpPoly lam b tₘ‖ :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hbase_nn hbase_le_one) (norm_nonneg _)
        _ = ‖TuranSecond.complexExpPoly lam b tₘ‖ := one_mul _
        _ ≤ sSup ((fun t : ℝ => ‖TuranSecond.complexExpPoly lam b t‖) '' Set.Icc a (a + d)) :=
          TuranSecond.norm_complexExpPoly_le_sSup_Icc lam b htₘ_in
    · obtain ⟨t, ht, hbd⟩ := turan_first_oscillatory_backward hn lam b hre tₘ a d hright hd
      have hdiv_le : d / (2 * Real.exp 1 * D) ≤ d / (2 * Real.exp 1 * (tₘ - a)) :=
        div_le_div_of_nonneg_left hd.le (mul_pos h2e_pos (by linarith))
          (mul_le_mul_of_nonneg_left (by linarith [htₘ.2]) h2e_pos.le)
      exact ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hbase_nn hdiv_le n)
        (norm_nonneg _)).trans hbd).trans (TuranSecond.norm_complexExpPoly_le_sSup_Icc lam b ht)

/-! ### Section 4: Concrete Witnesses, Coalesced-Node Phenomena, and Sharpness Synthesis -/

/-- Exact `ℓ¹` norm `polyL1Norm (turanFilterPoly z m) = 1` for a single unimodular node
`z : Fin 1 → ℂ` (`‖z 0‖ = 1`) at any shift `m : ℕ`
(`\ref{prop:tft-classical-equality-witnesses}`). -/
theorem polyL1Norm_turanFilterPoly_one_unit (z : Fin 1 → ℂ) (hz : ‖z 0‖ = 1) (m : ℕ) :
    polyL1Norm (turanFilterPoly z m) = 1 := by
  rw [turanFilterPoly_one, polyL1Norm_C_mul_X_pow, norm_pow, norm_inv, hz, inv_one, one_pow]

/-- **Exact Equality Witness at `(m, n) = (0, 1)`**
(`\ref{prop:tft-classical-equality-witnesses}`).
At `m = 0` and `n = 1`, `turanFirstSharpConst 0 1 = 1`, and for any unimodular node `‖z 0‖ = 1`
and any weight `b : Fin 1 → ℂ`, Turán's sharp inequality `turan_first_main_sharp_maxWindow` holds
with **exact equality** `‖b 0‖ = maxWindowPowerSum = ‖turanPowerSum z b 1‖`. -/
theorem turan_first_sharp_eq_fin_one_zero (z b : Fin 1 → ℂ) (hz : ‖z 0‖ = 1) :
    turanFirstSharpConst 0 1 * ‖∑ j : Fin 1, b j‖ =
        maxWindowPowerSum Nat.zero_lt_one z b 0 ∧
      maxWindowPowerSum Nat.zero_lt_one z b 0 = ‖b 0‖ ∧
      ‖turanPowerSum z b 1‖ = ‖b 0‖ := by
  have hmax : maxWindowPowerSum Nat.zero_lt_one z b 0 = ‖b 0‖ :=
    maxWindowPowerSum_fin_one_unit z b hz 0
  have hsum : ‖∑ j : Fin 1, b j‖ = ‖b 0‖ := by rw [Fin.sum_univ_one]
  have hs1 : ‖turanPowerSum z b 1‖ = ‖b 0‖ := by
    rw [turanPowerSum_fin_one, pow_one, norm_mul, hz, mul_one]
  refine ⟨?_, hmax, hs1⟩
  rw [turanFirstSharpConst_zero_one, one_mul, hsum, hmax]

/-- Concrete distinct two-node witness (`n = 2`, `z = ![Complex.I, -Complex.I]`, `b = ![1, 1]`):
both `turanFirstSharpConst m 2 * 2` and `turanFirstExpConst m 2 * 2` lower-bound `maxWindowPowerSum
= 2` (`\ref{prop:tft-classical-equality-witnesses}`). -/
theorem turan_first_distinct_pair_witness (m : ℕ) :
    maxWindowPowerSum (by decide : 0 < 2) ![Complex.I, -Complex.I] ![1, 1] m = 2 ∧
      turanFirstSharpConst m 2 * 2 ≤
        maxWindowPowerSum (by decide : 0 < 2) ![Complex.I, -Complex.I] ![1, 1] m ∧
      ((2 : ℝ) / (2 * Real.exp 1 * ((m + 2 : ℕ) : ℝ))) ^ 2 * 2 ≤
        maxWindowPowerSum (by decide : 0 < 2) ![Complex.I, -Complex.I] ![1, 1] m := by
  have hz : ∀ j : Fin 2, 1 ≤ ‖(![Complex.I, -Complex.I] : Fin 2 → ℂ) j‖ := fun j => by
    fin_cases j
    · simp
    · simp
  have hsum : ‖∑ j : Fin 2, (![1, 1] : Fin 2 → ℂ) j‖ = 2 := by
    rw [Fin.sum_univ_two]
    norm_num
  have h1 := turan_first_main_sharp_maxWindow (by decide : 0 < 2) ![Complex.I, -Complex.I] ![1, 1]
    m hz
  have h2 := turan_first_main_maxWindow (by decide : 0 < 2) ![Complex.I, -Complex.I] ![1, 1] m hz
  rw [hsum] at h1 h2
  exact ⟨maxWindowPowerSum_imag_pair_eq_two m, h1, h2⟩

/-- Concrete distinct three-node witness (`n = 3`, `z = ![1, ω, ω ^ 2]`, `b = ![1, 1, 1]`): both
`turanFirstSharpConst m 3 * 3` and `turanFirstExpConst m 3 * 3` lower-bound `maxWindowPowerSum = 3`
(`\ref{prop:tft-classical-equality-witnesses}`). -/
theorem turan_first_distinct_triple_witness (m : ℕ) :
    maxWindowPowerSum (by decide : 0 < 3)
        ![1, cubeRootOmega, cubeRootOmega ^ 2] ![1, 1, 1] m = 3 ∧
      turanFirstSharpConst m 3 * 3 ≤
        maxWindowPowerSum (by decide : 0 < 3)
          ![1, cubeRootOmega, cubeRootOmega ^ 2] ![1, 1, 1] m ∧
      ((3 : ℝ) / (2 * Real.exp 1 * ((m + 3 : ℕ) : ℝ))) ^ 3 * 3 ≤
        maxWindowPowerSum (by decide : 0 < 3)
          ![1, cubeRootOmega, cubeRootOmega ^ 2] ![1, 1, 1] m := by
  have hz : ∀ j : Fin 3, 1 ≤ ‖(![1, cubeRootOmega, cubeRootOmega ^ 2] : Fin 3 → ℂ) j‖ := fun j => by
    fin_cases j
    · simp
    · simp [norm_cubeRootOmega]
    · simp [norm_pow, norm_cubeRootOmega]
  have hsum : ‖∑ j : Fin 3, (![1, 1, 1] : Fin 3 → ℂ) j‖ = 3 := by
    rw [Fin.sum_univ_three]
    norm_num
  have h1 := turan_first_main_sharp_maxWindow (by decide : 0 < 3)
    ![1, cubeRootOmega, cubeRootOmega ^ 2] ![1, 1, 1] m hz
  have h2 := turan_first_main_maxWindow (by decide : 0 < 3)
    ![1, cubeRootOmega, cubeRootOmega ^ 2] ![1, 1, 1] m hz
  rw [hsum] at h1 h2
  exact ⟨maxWindowPowerSum_cube_roots_eq_three m, h1, h2⟩

/-- Continuous-time cosine localization witness: on every compact interval `Set.Icc a (a + d)`
with `0 ≤ a` and `0 < d`, some `t ∈ [a, a + d]` satisfies
`(d / (2 * e * (a + d))) ^ 2 ≤ |Real.cos t|` (`\ref{prop:tft-classical-equality-witnesses}`). -/
theorem turan_first_cosine_localization_witness (a d : ℝ) (ha : 0 ≤ a) (hd : 0 < d) :
    ∃ t ∈ Set.Icc a (a + d),
      (d / (2 * Real.exp 1 * (a + d))) ^ 2 ≤ |Real.cos t| := by
  have hre : ∀ j : Fin 2, (TuranSecond.cosineExpFreq j).re = 0 := by
    intro j
    fin_cases j
    · rw [TuranSecond.cosineExpFreq_def]
      simp
    · rw [TuranSecond.cosineExpFreq_def]
      simp
  obtain ⟨t, ht, hbd⟩ :=
    turan_first_oscillatory_localization (by decide : 0 < 2)
      TuranSecond.cosineExpFreq TuranSecond.cosineExpCoeff hre 0 a d ha hd
  rw [sub_zero, TuranSecond.complexExpPoly_cosine_zero, Complex.norm_two,
    TuranSecond.norm_complexExpPoly_cosine] at hbd
  exact ⟨t, ht, by linarith⟩

/-- **Coalesced-Node Degeneration of Naive Lagrange Reciprocal Interpolation**
(`\ref{thm:tft-coalesced-node-witnesses}`).
When two nodes coincide (`z = fun _ : Fin 2 => w`), `(w - w)⁻¹ = 0` collapses
`lagrangeRecipFilter (fun _ => w) m` to `0`, failing unit node interpolation (`eval w = 0 ≠ 1`). -/
theorem lagrangeRecipFilter_coalesced_pair_eq_zero (w : ℂ) (m : ℕ) :
    lagrangeRecipFilter (fun _ : Fin 2 => w) m = 0 ∧
      (lagrangeRecipFilter (fun _ : Fin 2 => w) m).eval w = 0 := by
  have hpoly : lagrangeRecipFilter (fun _ : Fin 2 => w) m = 0 := by
    rw [lagrangeRecipFilter_fin_two]
    simp [sub_self]
  refine ⟨hpoly, ?_⟩
  rw [hpoly, Polynomial.eval_zero]

private lemma norm_nat_add_cast (m k : ℕ) : ‖((m : ℂ) + (k : ℂ))‖ = (m : ℝ) + (k : ℝ) := by
  have hcast : (m : ℂ) + (k : ℂ) = ((m + k : ℕ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.norm_natCast]
  push_cast
  rfl

/-- Exact Wiener `ℓ¹` norm `polyL1Norm (turanFilterPoly ![1, 1] m) = 2 * m + 3` at the coalesced
unit-node pair `![1, 1]`, matching the limit of `sum_norm_coeff_lagrangeRecipFilter_fin_two_le`
(`\ref{thm:tft-coalesced-node-witnesses}`). -/
theorem polyL1Norm_turanFilterPoly_pair_one_one (m : ℕ) :
    polyL1Norm (turanFilterPoly ![(1 : ℂ), 1] m) = 2 * (m : ℝ) + 3 := by
  let P₁ : Polynomial ℂ := Polynomial.C (m + 2 : ℂ) * Polynomial.X ^ (m + 1)
  let P₂ : Polynomial ℂ := -(Polynomial.C (m + 1 : ℂ) * Polynomial.X ^ (m + 2))
  have hdisj : Disjoint P₁.support P₂.support := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have hne1 := Polynomial.mem_support_iff.mp hk1
    have hne2 := Polynomial.mem_support_iff.mp hk2
    dsimp only [P₁] at hne1
    dsimp only [P₂] at hne2
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hne1
    rw [Polynomial.coeff_neg, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hne2
    by_cases h1 : k = m + 1
    · subst h1
      simp at hne2
    · simp [h1] at hne1
  have hsplit : turanFilterPoly ![(1 : ℂ), 1] m = P₁ + P₂ := by
    rw [turanFilterPoly_pair_one_one, sub_eq_add_neg]
  rw [hsplit, polyL1Norm_add_eq_of_disjoint_support P₁ P₂ hdisj]
  dsimp only [P₁, P₂]
  rw [polyL1Norm_neg, polyL1Norm_C_mul_X_pow, polyL1Norm_C_mul_X_pow]
  have hn1 : ‖(m + 2 : ℂ)‖ = (m : ℝ) + 2 := by simpa using norm_nat_add_cast m 2
  have hn2 : ‖(m + 1 : ℂ)‖ = (m : ℝ) + 1 := by simpa using norm_nat_add_cast m 1
  rw [hn1, hn2]
  ring

/-- **Repeated Unit-Circle Pair Witness (`n = 2`, `z = fun _ => u`, `‖u‖ = 1`)**
(`\ref{thm:tft-coalesced-node-witnesses}`).
For any unimodular `u : ℂ` (`‖u‖ = 1`), `z = fun _ : Fin 2 => u` violates injectivity and makes
`lagrangeRecipFilter z m = 0`, yet `turanFilterPoly z m` evaluates to `1` at `u` and
`turan_first_main_sharp_maxWindow` holds unconditionally for every weight vector `b : Fin 2 → ℂ`. -/
theorem turan_first_coalesced_pair_unit_witness (u : ℂ) (hu : ‖u‖ = 1)
    (b : Fin 2 → ℂ) (m : ℕ) :
    ¬ Function.Injective (fun _ : Fin 2 => u) ∧
      lagrangeRecipFilter (fun _ : Fin 2 => u) m = 0 ∧
      (turanFilterPoly (fun _ : Fin 2 => u) m).eval u = 1 ∧
      maxWindowPowerSum (by decide : 0 < 2) (fun _ : Fin 2 => u) b m = ‖b 0 + b 1‖ ∧
      turanFirstSharpConst m 2 * ‖b 0 + b 1‖ ≤
        maxWindowPowerSum (by decide : 0 < 2) (fun _ : Fin 2 => u) b m := by
  have hnot_inj : ¬ Function.Injective (fun _ : Fin 2 => u) :=
    fun hinj => Fin.zero_ne_one (hinj rfl)
  have hu_ne : u ≠ 0 := node_ne_zero_of_one_le_norm hu.symm.le
  have heval1 : (turanFilterPoly (fun _ : Fin 2 => u) m).eval u = 1 :=
    eval_turanFilterPoly_self (fun _ : Fin 2 => u) (fun _ => hu_ne) m 0
  have hmax : maxWindowPowerSum (by decide : 0 < 2) (fun _ : Fin 2 => u) b m = ‖b 0 + b 1‖ := by
    apply le_antisymm
    · rw [maxWindowPowerSum_le_iff]
      intro ν _
      rw [turanPowerSum_const_nodes, Fin.sum_univ_two, norm_mul, norm_pow, hu, one_pow, mul_one]
    · have hmem : m + 1 ∈ Finset.Icc (m + 1) (m + 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hval : ‖turanPowerSum (fun _ : Fin 2 => u) b (m + 1)‖ = ‖b 0 + b 1‖ := by
        rw [turanPowerSum_const_nodes, Fin.sum_univ_two, norm_mul, norm_pow, hu, one_pow, mul_one]
      rw [← hval]
      exact le_maxWindowPowerSum (by decide : 0 < 2) (fun _ : Fin 2 => u) b m hmem
  have hsharp :=
    turan_first_main_sharp_maxWindow (by decide : 0 < 2) (fun _ : Fin 2 => u) b m
      (fun _ => hu.symm.le)
  rw [Fin.sum_univ_two] at hsharp
  exact ⟨hnot_inj, (lagrangeRecipFilter_coalesced_pair_eq_zero u m).1, heval1, hmax, hsharp⟩

/-- **Partially Coalesced Three-Node Unit-Circle Witness (`n = 3`, `z = ![1, 1, -1]`)**
(`\ref{thm:tft-coalesced-node-witnesses}`).
For `z = ![1, 1, -1]` and `b = ![1, 1, 1]`, `z 0 = z 1 = 1` collides, yet `turanFilterPoly z m`
evaluates to `1` at `1` and `-1`, `maxWindowPowerSum = 3`, and `turan_first_main_theorem` holds. -/
theorem turan_first_coalesced_triple_unit_witness (m : ℕ) :
    ¬ Function.Injective (![(1 : ℂ), 1, -1] : Fin 3 → ℂ) ∧
      (turanFilterPoly ![(1 : ℂ), 1, -1] m).eval 1 = 1 ∧
      (turanFilterPoly ![(1 : ℂ), 1, -1] m).eval (-1) = 1 ∧
      maxWindowPowerSum (by decide : 0 < 3) ![(1 : ℂ), 1, -1] ![1, 1, 1] m = 3 ∧
      (∃ ν ∈ Finset.Icc (m + 1) (m + 3),
        ((3 : ℝ) / (2 * Real.exp 1 * ((m + 3 : ℕ) : ℝ))) ^ 3 * 3 ≤
          ‖turanPowerSum ![(1 : ℂ), 1, -1] ![1, 1, 1] ν‖) := by
  let z : Fin 3 → ℂ := ![(1 : ℂ), 1, -1]
  let b : Fin 3 → ℂ := ![1, 1, 1]
  have hnot_inj : ¬ Function.Injective z := fun hinj => Fin.zero_ne_one (hinj rfl)
  have hz_unit : ∀ j : Fin 3, ‖z j‖ = 1 := fun j => by
    fin_cases j
    · simp [z]
    · simp [z]
    · simp [z]
  have hz_ne : ∀ j : Fin 3, z j ≠ 0 := fun j => node_ne_zero_of_one_le_norm (hz_unit j).symm.le
  have hz_norm : ∀ j : Fin 3, 1 ≤ ‖z j‖ := fun j => (hz_unit j).symm.le
  have heval1 : (turanFilterPoly z m).eval 1 = 1 := eval_turanFilterPoly_self z hz_ne m 0
  have heval_neg1 : (turanFilterPoly z m).eval (-1) = 1 := eval_turanFilterPoly_self z hz_ne m 2
  have heven_val : ∀ k : ℕ, ‖turanPowerSum z b (2 * k)‖ = 3 := fun k => by
    rw [turanPowerSum_fin_three]
    dsimp only [z, b]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, one_pow]
    rw [pow_mul, neg_one_sq, one_pow]
    norm_num
  have hmax : maxWindowPowerSum (by decide : 0 < 3) z b m = 3 := by
    apply le_antisymm
    · rw [maxWindowPowerSum_le_iff]
      intro ν _
      have hle := norm_turanPowerSum_unit_le z b (fun j => (hz_unit j).le) ν
      rw [Fin.sum_univ_three] at hle
      dsimp only [b] at hle
      norm_num at hle
      exact hle
    · rcases Nat.even_or_odd (m + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [← heven_val k]
        exact le_maxWindowPowerSum (by decide : 0 < 3) z b m
          (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      · rw [← heven_val (k + 1)]
        exact le_maxWindowPowerSum (by decide : 0 < 3) z b m
          (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  obtain ⟨ν, hν, hbd⟩ := turan_first_main_theorem (by decide : 0 < 3) z b m hz_norm
  have hsum : ‖∑ j : Fin 3, b j‖ = 3 := by
    rw [Fin.sum_univ_three]
    dsimp only [b]
    norm_num
  rw [hsum] at hbd
  exact ⟨hnot_inj, heval1, heval_neg1, hmax, ⟨ν, hν, hbd⟩⟩

/-! ### End-to-End Hypothesis and Scaling Sharpness Synthesis -/

/-- **End-to-End Sharpness I — Necessity of Window Length `n`**
(`\ref{thm:tft-sharpness-synthesis}`).
For `n ≥ 2` and `m = q * n`, the `n`-th roots of unity with `b = 1` have `‖∑ j, b j‖ = n`, vanish
on the `(n - 1)`-step window `[m + 1, m + n - 1]`, and achieve `maxWindowPowerSum = n` on
`[m + 1, m + n]`. -/
theorem turan_first_window_length_sharpness {n : ℕ} (hn : 2 ≤ n) (q : ℕ) :
    let m : ℕ := q * n
    let z : Fin n → ℂ := fun j => lagrangeUnitRootNode n j
    let b : Fin n → ℂ := fun _ => 1
    (∀ j : Fin n, ‖z j‖ = 1) ∧
      ‖∑ j : Fin n, b j‖ = (n : ℝ) ∧
      (∀ ν ∈ Finset.Icc (m + 1) (m + n - 1), turanPowerSum z b ν = 0) ∧
      maxWindowPowerSum (by omega : 0 < n) z b m = (n : ℝ) := by
  dsimp only
  have hn_pos : 0 < n := by omega
  obtain ⟨_, _, _, hsum_norm, _, hvan⟩ := window_length_pred_counterexample hn q
  refine ⟨fun j => norm_lagrangeUnitRootNode n j, hsum_norm,
    fun ν hν => by simpa only [turanPowerSum_eq, lagrangeUnitRootNode_def] using hvan ν hν,
    le_antisymm ?_ ?_⟩
  · rw [maxWindowPowerSum_le_iff]
    intro ν _
    simpa using norm_turanPowerSum_unit_le (fun j : Fin n => lagrangeUnitRootNode n j) (fun _ => 1)
      (fun j => (norm_lagrangeUnitRootNode n j).le) ν
  · have hval : ‖turanPowerSum (fun j : Fin n => lagrangeUnitRootNode n j) (fun _ => 1)
        (q * n + n)‖ = (n : ℝ) := by
      rw [turanPowerSum_eq]
      simp only [one_mul]
      rw [sum_pow_lagrangeUnitRootNode_period n q hn_pos, Complex.norm_natCast]
    rw [← hval]
    exact le_maxWindowPowerSum hn_pos (fun j : Fin n => lagrangeUnitRootNode n j) (fun _ => 1)
      (q * n) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- **End-to-End Sharpness II — Necessity of Exterior-Disk Hypothesis `min_j ‖z j‖ ≥ 1`**
(`\ref{thm:tft-sharpness-synthesis}`).
Whenever `0 < n` and `0 < r < 1`, there exist `z b : Fin n → ℂ` with `∀ j, ‖z j‖ = r` and
`‖∑ j, b j‖ = 1` such that `maxWindowPowerSum hn z b m < ε` for all sufficiently large `m`. -/
theorem turan_first_exterior_disk_sharpness {n : ℕ} (hn : 0 < n) (r : ℝ)
    (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ (z b : Fin n → ℂ),
      (∀ j : Fin n, ‖z j‖ = r) ∧
        ‖∑ j : Fin n, b j‖ = 1 ∧
        ∀ ε : ℝ, 0 < ε →
          ∃ M : ℕ, ∀ m : ℕ, M ≤ m → maxWindowPowerSum hn z b m < ε := by
  obtain ⟨hnorm, hsum, _, _⟩ := sub_unit_modulus_decay_counterexample hn hr0 hr1 zero_lt_one
  refine ⟨fun _ => (r : ℂ), fun j => if j.1 = 0 then 1 else 0, hnorm, hsum, fun ε hε => ?_⟩
  obtain ⟨_, _, _, ⟨M, hM⟩⟩ := sub_unit_modulus_decay_counterexample hn hr0 hr1 hε
  refine ⟨M, fun m hm => ?_⟩
  have hle : maxWindowPowerSum hn (fun _ => (r : ℂ)) (fun j => if j.1 = 0 then 1 else 0) m ≤
      r ^ (m + 1) := by
    rw [maxWindowPowerSum_le_iff]
    intro ν hν
    rw [turanPowerSum_eq]
    exact (hM m hm ν hν).1
  exact lt_of_le_of_lt hle (hM m hm (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2

/-- **End-to-End Sharpness IIIa — Obstruction to `r ^ (m + 1)` Scaling for Sub-Unit Radii**
(`\ref{thm:tft-sharpness-synthesis}`).
At `(m, n) = (0, 2)` and `0 < r < 1 / 3`, `z = ![r, -r]` and `b = ![1, 1]` give
`maxWindowPowerSum _ z b 0 = 2 * r ^ 2 < r ^ 1 * turanFirstSharpConst 0 2 * ‖∑ j, b j‖`, showing
`1 ≤ r` is required in `turan_first_radial_sharp`. -/
theorem turan_first_radial_sub_unit_obstruction (r : ℝ) (hr0 : 0 < r) (hr3 : r < 1 / 3) :
    let z : Fin 2 → ℂ := ![(r : ℂ), -(r : ℂ)]
    let b : Fin 2 → ℂ := ![1, 1]
    (∀ j : Fin 2, ‖z j‖ = r) ∧
      maxWindowPowerSum (by decide : 0 < 2) z b 0 = 2 * r ^ 2 ∧
      maxWindowPowerSum (by decide : 0 < 2) z b 0 <
        r ^ (0 + 1) * turanFirstSharpConst 0 2 * ‖∑ j : Fin 2, b j‖ := by
  dsimp only
  let z : Fin 2 → ℂ := ![(r : ℂ), -(r : ℂ)]
  let b : Fin 2 → ℂ := ![1, 1]
  have hr_norm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hz_norm : ∀ j : Fin 2, ‖z j‖ = r := fun j => by
    fin_cases j
    · exact hr_norm
    · dsimp only [z]
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_neg]
      exact hr_norm
  have hs1 : turanPowerSum z b 1 = 0 := by
    rw [turanPowerSum_fin_two]
    dsimp only [z, b]
    simp
  have hs2 : ‖turanPowerSum z b 2‖ = 2 * r ^ 2 := by
    rw [turanPowerSum_fin_two]
    dsimp only [z, b]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, neg_sq]
    have htwo : (r : ℂ) ^ 2 + (r : ℂ) ^ 2 = ((2 * r ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [htwo, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hmax : maxWindowPowerSum (by decide : 0 < 2) z b 0 = 2 * r ^ 2 := by
    apply le_antisymm
    · rw [maxWindowPowerSum_le_iff]
      intro ν hν
      rw [Finset.mem_Icc] at hν
      rcases (by omega : ν = 1 ∨ ν = 2) with rfl | rfl
      · rw [hs1, norm_zero]
        positivity
      · exact hs2.le
    · rw [← hs2]
      exact le_maxWindowPowerSum (by decide : 0 < 2) z b 0 (by decide)
  have hsum : ‖∑ j : Fin 2, b j‖ = 2 := by
    rw [Fin.sum_univ_two]
    dsimp only [b]
    norm_num
  have hsharp_val : turanFirstSharpConst 0 2 = 1 / 3 := by
    rw [turanFirstSharpConst_zero_left]
    norm_num
  refine ⟨hz_norm, hmax, ?_⟩
  rw [hmax, hsum, hsharp_val, zero_add, pow_one]
  nlinarith

private lemma ofReal_inv_eq (x : ℝ) : ((x : ℂ))⁻¹ = ((x⁻¹ : ℝ) : ℂ) := (Complex.ofReal_inv x).symm

private lemma completeHomogRecip_pos_re_of_pos_real :
    ∀ {k : ℕ} (y : Fin (k + 1) → ℝ),
      (∀ j : Fin (k + 1), 0 < y j) → ∀ r : ℕ,
        0 < (completeHomogRecip (fun j => (y j : ℂ)) r).re ∧
          (completeHomogRecip (fun j => (y j : ℂ)) r).im = 0
  | 0, y, hy, r => by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [completeHomogRecip_succ_succ, completeHomogRecip_zero_succ, zero_add,
          ofReal_inv_eq (y 0), Complex.re_ofReal_mul, Complex.im_ofReal_mul, ih.2, mul_zero]
        exact ⟨mul_pos (inv_pos.mpr (hy 0)) ih.1, rfl⟩
  | k + 1, y, hy, r => by
      induction r with
      | zero => simp
      | succ r ihr =>
        have htail_eq :
            Fin.tail (fun j : Fin (k + 2) => (y j : ℂ)) =
              fun j : Fin (k + 1) => (Fin.tail y j : ℂ) := rfl
        have ih_tail :=
          completeHomogRecip_pos_re_of_pos_real (Fin.tail y) (fun j => hy j.succ) (r + 1)
        rw [completeHomogRecip_succ_succ, htail_eq, ofReal_inv_eq (y 0), Complex.add_re,
          Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, ih_tail.2, ihr.2, mul_zero,
          add_zero]
        exact ⟨add_pos ih_tail.1 (mul_pos (inv_pos.mpr (hy 0)) ihr.1), rfl⟩

private lemma coeff_succ_turanFilterPoly_pos_re_of_pos_real :
    ∀ {n : ℕ}, 0 < n → ∀ (y : Fin n → ℝ),
      (∀ j : Fin n, 0 < y j) → ∀ m : ℕ,
        0 < ((turanFilterPoly (fun j => (y j : ℂ)) m).coeff (m + 1)).re
  | 0, hn, _, _, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, _, y, hy, m => by
      rw [turanFilterPoly_succ, turanFilterPoly_empty, recipNodePoly_empty, zero_add, mul_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one, ofReal_inv_eq (y 0),
        Complex.re_ofReal_mul]
      exact mul_pos (inv_pos.mpr (hy 0)) (completeHomogRecip_pos_re_of_pos_real y hy m).1
  | k + 2, _, y, hy, m => by
      have htail_eq :
          Fin.tail (fun j : Fin (k + 2) => (y j : ℂ)) =
            fun j : Fin (k + 1) => (Fin.tail y j : ℂ) := rfl
      have ih :=
        coeff_succ_turanFilterPoly_pos_re_of_pos_real (Nat.succ_pos k) (Fin.tail y)
          (fun j => hy j.succ) m
      have hhom := completeHomogRecip_pos_re_of_pos_real y hy m
      rw [turanFilterPoly_succ, htail_eq, Polynomial.coeff_add]
      have hterm :
          (Polynomial.C (((y 0 : ℂ))⁻¹ *
                completeHomogRecip (fun j : Fin (k + 2) => (y j : ℂ)) m) *
              recipNodePoly (fun j : Fin (k + 1) => (Fin.tail y j : ℂ)) *
              Polynomial.X ^ (m + 1)).coeff (m + 1) =
            ((y 0 : ℂ))⁻¹ * completeHomogRecip (fun j : Fin (k + 2) => (y j : ℂ)) m := by
        rw [Polynomial.coeff_mul_X_pow']
        simp only [le_refl, ↓reduceIte, Nat.sub_self, Polynomial.coeff_C_mul,
          coeff_zero_recipNodePoly, mul_one]
      rw [hterm, Complex.add_re, ofReal_inv_eq (y 0), Complex.re_ofReal_mul]
      exact add_pos ih (mul_pos (inv_pos.mpr (hy 0)) hhom.1)

/-- **End-to-End Sharpness IIIb — Optimality of the `r ^ (m + 1)` Radial Scaling Exponent**
(`\ref{thm:tft-sharpness-synthesis}`).
For every `0 < n` and `m : ℕ`, there exist `u b : Fin n → ℂ` with `∀ j, 1 ≤ ‖u j‖`,
`‖u ⟨0, hn⟩‖ = 1`, and `∑ j, b j ≠ 0` such that `maxWindowPowerSum hn (fun j => r * u j) b m =
r ^ (m + 1)` for every `0 < r`, so no exponent `q > m + 1` can replace `m + 1` for large `r ≥ 1`. -/
theorem turan_first_radial_exponent_optimality {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ∃ (u b : Fin n → ℂ),
      (∀ j : Fin n, 1 ≤ ‖u j‖) ∧
        ‖u ⟨0, hn⟩‖ = 1 ∧
        (∑ j : Fin n, b j) ≠ 0 ∧
        (∀ r : ℝ, 0 < r →
          (∀ j : Fin n, r ≤ ‖(r : ℂ) * u j‖) ∧
            maxWindowPowerSum hn (fun j => (r : ℂ) * u j) b m = r ^ (m + 1)) ∧
        ∀ (q : ℕ), m + 1 < q → ∀ (c : ℝ), 0 < c →
          ∃ r : ℝ, 1 ≤ r ∧
            maxWindowPowerSum hn (fun j => (r : ℂ) * u j) b m <
              r ^ q * c * ‖∑ j : Fin n, b j‖ := by
  let y : Fin n → ℝ := fun j => (j.1 : ℝ) + 1
  let u : Fin n → ℂ := fun j => (y j : ℂ)
  have hy_pos : ∀ j : Fin n, 0 < y j := fun j => by
    dsimp only [y]
    positivity
  have hu_norm_eq : ∀ j : Fin n, ‖u j‖ = (j.1 : ℝ) + 1 := fun j => by
    dsimp only [u]
    rw [Complex.norm_real, Real.norm_of_nonneg (hy_pos j).le]
  have hu_norm : ∀ j : Fin n, 1 ≤ ‖u j‖ := fun j => by
    rw [hu_norm_eq j]
    linarith [Nat.cast_nonneg (α := ℝ) j.1]
  have hu_zero : ‖u ⟨0, hn⟩‖ = 1 := by simp [hu_norm_eq ⟨0, hn⟩]
  have hu_ne : ∀ j : Fin n, u j ≠ 0 := fun j => node_ne_zero_of_one_le_norm (hu_norm j)
  have hu_inj : Function.Injective u := fun i j hij => by
    have hre : (u i).re = (u j).re := congr_arg Complex.re hij
    dsimp only [u, y] at hre
    simp only [Complex.ofReal_re] at hre
    exact Fin.ext (Nat.cast_injective (by linarith : (i.1 : ℝ) = (j.1 : ℝ)))
  let target : Fin n → ℂ := fun i => if (i : ℕ) = 0 then 1 else 0
  obtain ⟨b, hb_spec⟩ := (turanPowerSum_window_bijective u m hu_inj hu_ne).2 target
  have hb_at : ∀ ν ∈ Finset.Icc (m + 1) (m + n),
      turanPowerSum u b ν = if ν = m + 1 then 1 else 0 := by
    intro ν hν
    rcases Finset.mem_Icc.mp hν with ⟨hlo, hhi⟩
    let i : Fin n := ⟨ν - (m + 1), by omega⟩
    have hν_eq : m + 1 + (i : ℕ) = ν := by
      dsimp only [i]
      omega
    have hval := congr_fun hb_spec i
    dsimp only [target] at hval
    rw [hν_eq] at hval
    rw [hval]
    by_cases h1 : ν = m + 1
    · subst h1
      simp [i]
    · have hi_ne : (i : ℕ) ≠ 0 := by
        dsimp only [i]
        omega
      simp [h1, hi_ne]
  have hsum_b_eq : ∑ j : Fin n, b j = (turanFilterPoly u m).coeff (m + 1) := by
    have heval_sum :
        ∑ j : Fin n, b j = ∑ j : Fin n, b j * (turanFilterPoly u m).eval (u j) :=
      Finset.sum_congr rfl fun j _ => by rw [eval_turanFilterPoly_self u hu_ne m j, mul_one]
    rw [heval_sum, ← poly_filter_pairing u b m (turanFilterPoly u m)
      (support_turanFilterPoly_subset u m)]
    have hmem_m1 : m + 1 ∈ Finset.Icc (m + 1) (m + n) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.sum_eq_single (m + 1)]
    · simp [hb_at (m + 1) hmem_m1]
    · intro ν hν hne
      simp [hb_at ν hν, hne]
    · exact fun habs => False.elim (habs hmem_m1)
  have hsum_b_ne : (∑ j : Fin n, b j) ≠ 0 := by
    rw [hsum_b_eq]
    intro h0
    have hre_pos := coeff_succ_turanFilterPoly_pos_re_of_pos_real hn y hy_pos m
    rw [h0, Complex.zero_re] at hre_pos
    exact lt_irrefl 0 hre_pos
  have hradial : ∀ r : ℝ, 0 < r →
      (∀ j : Fin n, r ≤ ‖(r : ℂ) * u j‖) ∧
        maxWindowPowerSum hn (fun j => (r : ℂ) * u j) b m = r ^ (m + 1) := by
    intro r hr
    have hr_norm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
    refine ⟨fun j => ?_, le_antisymm ?_ ?_⟩
    · rw [norm_mul, hr_norm]
      exact le_mul_of_one_le_right hr.le (hu_norm j)
    · rw [maxWindowPowerSum_le_iff]
      intro ν hν
      rw [turanPowerSum_scale_nodes, hb_at ν hν]
      by_cases h1 : ν = m + 1
      · subst h1
        simp [abs_of_pos hr]
      · simp only [h1, ↓reduceIte, mul_zero, norm_zero]
        positivity
    · have hmem : m + 1 ∈ Finset.Icc (m + 1) (m + n) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hval : ‖turanPowerSum (fun j => (r : ℂ) * u j) b (m + 1)‖ = r ^ (m + 1) := by
        rw [turanPowerSum_scale_nodes, hb_at (m + 1) hmem]
        simp [abs_of_pos hr]
      rw [← hval]
      exact le_maxWindowPowerSum hn (fun j => (r : ℂ) * u j) b m hmem
  refine ⟨u, b, hu_norm, hu_zero, hsum_b_ne, hradial, fun q hq c hc => ?_⟩
  have hB_pos : 0 < c * ‖∑ j : Fin n, b j‖ := mul_pos hc (norm_pos_iff.mpr hsum_b_ne)
  let r : ℝ := max 1 ((c * ‖∑ j : Fin n, b j‖)⁻¹ + 1)
  have hr_ge_one : 1 ≤ r := le_max_left _ _
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge_one
  have hr_gt_inv : (c * ‖∑ j : Fin n, b j‖)⁻¹ < r := by
    linarith [le_max_right 1 ((c * ‖∑ j : Fin n, b j‖)⁻¹ + 1)]
  refine ⟨r, hr_ge_one, ?_⟩
  rw [(hradial r hr_pos).2]
  have hmul_gt_one : 1 < r * (c * ‖∑ j : Fin n, b j‖) :=
    (inv_lt_iff_one_lt_mul₀ hB_pos).mp hr_gt_inv
  have hpow_ge : r ^ (m + 1) * r ≤ r ^ q := by
    rw [← pow_succ r (m + 1)]
    exact pow_le_pow_right₀ hr_ge_one hq
  calc
    r ^ (m + 1) = r ^ (m + 1) * 1 := (mul_one _).symm
    _ < r ^ (m + 1) * (r * (c * ‖∑ j : Fin n, b j‖)) :=
      mul_lt_mul_of_pos_left hmul_gt_one (pow_pos hr_pos (m + 1))
    _ = (r ^ (m + 1) * r) * (c * ‖∑ j : Fin n, b j‖) := by ring
    _ ≤ r ^ q * (c * ‖∑ j : Fin n, b j‖) := mul_le_mul_of_nonneg_right hpow_ge hB_pos.le
    _ = r ^ q * c * ‖∑ j : Fin n, b j‖ := by ring

end TuranFirst

end
