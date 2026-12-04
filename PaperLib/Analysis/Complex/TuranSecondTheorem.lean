module

public import PaperLib.Analysis.Complex.TuranFirstTheorem.PowerSumAlgebra
public import PaperLib.Analysis.Complex.TuranSecondTheorem.ChebyshevSeparation
public import PaperLib.Analysis.Complex.TuranSecondTheorem.ContourInterpolation
public import PaperLib.Analysis.Complex.TuranSecondTheorem.ExponentialLocalization
public import PaperLib.Analysis.Complex.TuranSecondTheorem.PartialSumDuality

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turán's Second Main Theorem and Localized Exponential-Polynomial Oscillation

This headline module synthesizes Chebyshev minimax separation (`ChebyshevSeparation`),
Hermite–Newton contour-interpolated annihilator filters (`ContourInterpolation`), prefix
partial-sum duality and optimal gap envelopes (`PartialSumDuality`), generalized power-sum
algebra (`PowerSumAlgebra`), and arithmetic-progression interval discretization
(`ExponentialLocalization`) to establish **Turán's Second Main Theorem** across all discrete
and continuous-time regimes.

Given complex nodes $z_0, \dots, z_{n - 1} \in \mathbb{C}$ ordered by decreasing modulus
$|z_0| \ge |z_1| \ge \dots \ge |z_{n - 1}|$, arbitrary complex weights
$b_0, \dots, b_{n - 1} \in \mathbb{C}$, and any shift $m \in \mathbb{N}$, Turán's Second Main
Theorem produces an integer exponent $\nu \in \{m + 1, \dots, m + n\}$ satisfying
$$\left|\sum_{j = 0}^{n - 1} b_j z_j^\nu\right|
  \ge 2 \left(\frac{n}{8 e (m + 2 n)}\right)^n |z_0|^\nu
      \min_{1 \le k \le n} \left|\sum_{j < k} b_j\right|,$$
together with the classical constant $2 \bigl(\frac{n}{16 e (m + n)}\bigr)^n$. Unlike Turán's
First Main Theorem, which requires $\min_j |z_j| \ge 1$ and scales with $\bigl|\sum_j b_j\bigr|$,
the Second Main Theorem normalizes by the largest modulus $|z_0|$ and remains valid when
subleading nodes coalesce toward $z_0$, lie strictly inside the unit disk, or vanish at $0$.

Evaluating $f(t) = \sum_{j = 0}^{n - 1} b_j e^{\lambda_j t}$ along the Turán–Montgomery grid on
$[a, a + d]$ ($a \ge 0$, $d > 0$) transfers the homogeneous discrete inequality into the
continuous-time localized oscillation bound
$$\sup_{t \in [a, a + d]} |f(t)| \ge |f(t_*)|
  \ge 2 \left(\frac{d}{8 e (a + 2 d)}\right)^n e^{\mathrm{Re}(\lambda_0)\, t_*}
      \min_{1 \le k \le n} \left|\sum_{j < k} b_j\right|$$
whenever $\mathrm{Re}(\lambda_0) \ge \dots \ge \mathrm{Re}(\lambda_{n - 1})$, together with
anchored bounds relative to $t_0 \le a$, purely oscillatory bounds, and permutation-free bounds
for unit-amplitude exponential sums $\sum_j e^{\lambda_j t}$.

## Main declarations

* **Unit-normalized ordered Second Main Theorem**:
  `TuranSecond.exists_unit_ordered_cutoff_filter`, `TuranSecond.turan_second_unit_ordered_sharp`,
  `TuranSecond.turan_second_unit_ordered_maxWindow_sharp`, `TuranSecond.turan_second_unit_ordered`,
  `TuranSecond.turan_second_unit_ordered_maxWindow`.
* **Homogeneous, arbitrary-order, and pure power-sum Second Main Theorems**:
  `TuranSecond.turan_second_homogeneous_ratio`, `TuranSecond.turan_second_ordered_mul_sharp`,
  `TuranSecond.turan_second_ordered_ge_one_sharp`, `TuranSecond.turan_second_ordered_min_pow_sharp`,
  `TuranSecond.maxNodeModulus`, `TuranSecond.modulusSortPerm`,
  `TuranSecond.exists_perm_antitone_norm`, `TuranSecond.turan_second_unordered_perm`,
  `TuranSecond.turan_second_pure_power_sum_ordered`, `TuranSecond.turan_second_pure_power_sum_sup`,
  `TuranSecond.turan_second_pure_power_sum`, `TuranSecond.turan_second_pure_power_sum_const`.
* **Continuous-time exponential-polynomial localization on `[a, a + d]`**:
  `TuranSecond.turanExpSharpConst`, `TuranSecond.turanExpConst`, `TuranSecond.maxFreqRe`,
  `TuranSecond.freqReSortPerm`, `TuranSecond.turan_second_exp_poly_sharp`,
  `TuranSecond.turan_second_exp_poly`, `TuranSecond.sSup_norm_complexExpPoly_ge_min_exp_sharp`,
  `TuranSecond.turan_second_exp_poly_origin_scale_free`,
  `TuranSecond.turan_second_exp_poly_anchored_sharp`,
  `TuranSecond.turan_second_exp_poly_pure_oscillatory_sharp`,
  `TuranSecond.turan_second_exp_sum_unordered_sharp`, `TuranSecond.turan_second_exp_sum_unordered`.
* **Concrete multi-regime witnesses and end-to-end sharpness synthesis**:
  `TuranSecond.turan_second_witness_fin_one`, `TuranSecond.turan_second_witness_fin_two_zero_node`,
  `TuranSecond.turan_second_witness_fin_three_mixed`,
  `TuranSecond.turan_second_exp_witness_mixed_damping`,
  `TuranSecond.turan_second_discrete_sharpness_synthesis`,
  `TuranSecond.not_exists_pos_const_leading_coeff_exp_lower_bound`,
  `TuranSecond.minInitialPartialSum_binomialOscCoeff_eq_zero`,
  `TuranSecond.turan_second_exp_short_interval_sharpness_synthesis`.

## References

* P. Turán, *On a New Method of Analysis and Its Applications*, Pure and Applied Mathematics,
  Wiley-Interscience, New York, 1984, Chapters 7–8.
* H. L. Montgomery, *Ten Lectures on the Interface Between Analytic Number Theory and Harmonic
  Analysis*, CBMS Regional Conference Series in Mathematics, Vol. 84, American Mathematical
  Society, Providence, RI, 1994, Chapter 5.
-/

@[expose] public section

namespace TuranSecond

/-! ### 1. Unit-Normalized Ordered Turán Second Main Theorem -/

/-- Explicit closed-form formula for `turanOptimalGap m n`
(`\ref{lem:tst-constant-unfoldings}`). -/
theorem turanOptimalGap_eq (m n : ℕ) :
    turanOptimalGap m n = (n : ℝ) / ((m + 2 * n : ℕ) : ℝ) := rfl

/-- Explicit closed-form formula for `turanSecondSharpConst m n`
(`\ref{lem:tst-constant-unfoldings}`). -/
theorem turanSecondSharpConst_eq (m n : ℕ) :
    turanSecondSharpConst m n =
      2 * ((n : ℝ) / (8 * Real.exp 1 * ((m + 2 * n : ℕ) : ℝ))) ^ n := rfl

/-- Explicit closed-form formula for `turanSecondConst m n`
(`\ref{lem:tst-constant-unfoldings}`). -/
theorem turanSecondConst_eq (m n : ℕ) :
    turanSecondConst m n =
      2 * ((n : ℝ) / (16 * Real.exp 1 * ((m + n : ℕ) : ℝ))) ^ n := rfl

/-- **Existence of the Sós–Turán Cutoff Envelope Filter** (`\ref{thm:tst-unit-ordered-filter}`).
Under `‖z ⟨0, hn⟩‖ = 1` and `Antitone (fun j => ‖z j‖)`, some prefix cutoff `k ∈ Finset.Icc 1 n`
and separating radius `1 - turanOptimalGap m n ≤ ρ < 1` admit a polynomial `P` supported in
`[m + 1, m + n]` interpolating `1` on `{i | i < k}` and `0` on `{j | k ≤ j}` with contour `ℓ¹`
bound `(1 / 2) * (1 / ρ) ^ (m + n) * (8 / turanOptimalGap m n) ^ n`. -/
theorem exists_unit_ordered_cutoff_envelope {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (m : ℕ)
    (hz0 : ‖z ⟨0, hn⟩‖ = 1) (hanti : Antitone (fun j => ‖z j‖)) :
    ∃ k ∈ Finset.Icc 1 n, ∃ ρ : ℝ,
      1 - turanOptimalGap m n ≤ ρ ∧ ρ < 1 ∧
      ∃ P : Polynomial ℂ,
        (∀ ν ∈ P.support, ν ∈ Finset.Icc (m + 1) (m + n)) ∧
        (∀ i : Fin n, (i : ℕ) < k → P.eval (z i) = 1) ∧
        (∀ j : Fin n, k ≤ (j : ℕ) → P.eval (z j) = 0) ∧
        ∑ ν ∈ P.support, ‖P.coeff ν‖ ≤
          (1 / 2 : ℝ) * (1 / ρ) ^ (m + n) * (8 / turanOptimalGap m n) ^ n := by
  let r : Fin n → ℝ := fun j => ‖z j‖
  have hΔ0 : 0 < turanOptimalGap m n := turanOptimalGap_pos m hn
  have hΔ1 : turanOptimalGap m n < 1 := turanOptimalGap_lt_one m hn
  obtain ⟨ρ, hρ0, hρ_lo, hρ_lt, hρ_ne, hsep⟩ :=
    exists_pos_separation_radius hn r hz0 (turanOptimalGap m n) hΔ0 hΔ1
  let k : ℕ := sepClusterSize r ρ
  obtain ⟨hk1, hkn⟩ := sepClusterSize_bounds hn (r := r) hz0 hρ_lt
  have hnear : ∀ i : Fin n, (i : ℕ) < k → ρ < ‖z i‖ ∧ ‖z i‖ ≤ 1 := fun i hi =>
    ⟨(lt_sepClusterSize_iff hanti i).mp hi, r_le_one hn (r := r) hz0 hanti i⟩
  have hfar : ∀ j : Fin n, k ≤ (j : ℕ) → ‖z j‖ < ρ := fun j hj =>
    (sepClusterSize_le_iff hanti hρ_ne j).mp hj
  refine ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkn⟩, ρ, hρ_lo, hρ_lt,
    secondFilterPoly z m k ρ, support_secondFilterPoly_subset z m k ρ hk1 hkn, ?_, ?_, ?_⟩
  · exact fun i hi =>
      eval_secondFilterPoly_lt z m k ρ hk1 hkn hρ0 (fun s hs => (hnear s hs).1) hfar hi
  · exact fun j hj => eval_secondFilterPoly_ge z m k ρ hj
  · exact coeff_norm_sum_secondFilterPoly_le z m k ρ (turanOptimalGap m n)
      hk1 hkn hρ0 hρ_lt hΔ0 hnear hfar hsep

/-- **Existence of the Sharp Sós–Turán Cutoff Filter Polynomial**
(`\ref{thm:tst-unit-ordered-filter}`).
Under `‖z ⟨0, hn⟩‖ = 1` and `Antitone (fun j => ‖z j‖)`, some `k ∈ Finset.Icc 1 n` admits `P`
supported in `[m + 1, m + n]` with `P.eval (z i) = 1` (`i < k`), `P.eval (z j) = 0` (`k ≤ j`),
and `∑ ν ∈ P.support, ‖P.coeff ν‖ ≤ (turanSecondSharpConst m n)⁻¹`. -/
theorem exists_unit_ordered_cutoff_filter {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (m : ℕ)
    (hz0 : ‖z ⟨0, hn⟩‖ = 1) (hanti : Antitone (fun j => ‖z j‖)) :
    ∃ k ∈ Finset.Icc 1 n, ∃ P : Polynomial ℂ,
      (∀ ν ∈ P.support, ν ∈ Finset.Icc (m + 1) (m + n)) ∧
      (∀ i : Fin n, (i : ℕ) < k → P.eval (z i) = 1) ∧
      (∀ j : Fin n, k ≤ (j : ℕ) → P.eval (z j) = 0) ∧
      ∑ ν ∈ P.support, ‖P.coeff ν‖ ≤ (turanSecondSharpConst m n)⁻¹ := by
  obtain ⟨k, hk, ρ, hρ_lo, _, P, hsupp, heval_lt, heval_ge, henv⟩ :=
    exists_unit_ordered_cutoff_envelope hn z m hz0 hanti
  exact ⟨k, hk, P, hsupp, heval_lt, heval_ge,
    henv.trans (envelope_prod_le_inv_sharpConst hn hρ_lo)⟩

/-- **Turán's Second Main Theorem (Unit-Normalized Ordered Sharp Constant Form)**
(`\ref{thm:tst-unit-ordered-sharp}`).
For `0 < n`, `‖z ⟨0, hn⟩‖ = 1`, and `Antitone (fun j => ‖z j‖)`, some `ν ∈ [m + 1, m + n]`
satisfies `turanSecondSharpConst m n * minInitialPartialSum hn b ≤ ‖turanPowerSum z b ν‖`. -/
theorem turan_second_unit_ordered_sharp_const {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ)
    (hz0 : ‖z ⟨0, hn⟩‖ = 1) (hanti : Antitone (fun j => ‖z j‖)) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n),
      turanSecondSharpConst m n * minInitialPartialSum hn b ≤
        ‖TuranFirst.turanPowerSum z b ν‖ := by
  obtain ⟨k, hk, ρ, hρ_lo, _, P, hsupp, heval_lt, heval_ge, henv⟩ :=
    exists_unit_ordered_cutoff_envelope hn z m hz0 hanti
  rw [Finset.mem_Icc] at hk
  obtain ⟨ν, hν, hsharp, _⟩ :=
    exists_mem_Icc_sharpConst_le_of_cutoff_envelope hn z b k hk.1 hk.2 P
      hsupp heval_lt heval_ge hρ_lo henv
  refine ⟨ν, hν, ?_⟩
  rwa [TuranFirst.turanPowerSum_eq]

/-- **Turán's Second Main Theorem (Unit-Normalized Ordered Explicit `8 * e` Form)**
(`\ref{thm:tst-unit-ordered-sharp}`). -/
theorem turan_second_unit_ordered_sharp {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ)
    (hz0 : ‖z ⟨0, hn⟩‖ = 1) (hanti : Antitone (fun j => ‖z j‖)) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n),
      2 * ((n : ℝ) / (8 * Real.exp 1 * ((m + 2 * n : ℕ) : ℝ))) ^ n *
          minInitialPartialSum hn b ≤
        ‖TuranFirst.turanPowerSum z b ν‖ := by
  rw [← turanSecondSharpConst_eq m n]
  exact turan_second_unit_ordered_sharp_const hn z b m hz0 hanti

/-- Explicit finite-sum form of `turan_second_unit_ordered_sharp`
(`\ref{thm:tst-unit-ordered-sharp}`). -/
theorem turan_second_unit_ordered_sharp_sum {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ)
    (hz0 : ‖z ⟨0, hn⟩‖ = 1) (hanti : Antitone (fun j => ‖z j‖)) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n),
      2 * ((n : ℝ) / (8 * Real.exp 1 * ((m + 2 * n : ℕ) : ℝ))) ^ n *
          minInitialPartialSum hn b ≤
        ‖∑ j : Fin n, b j * (z j) ^ ν‖ := by
  obtain ⟨ν, hν, hbound⟩ := turan_second_unit_ordered_sharp hn z b m hz0 hanti
  rw [TuranFirst.turanPowerSum_eq] at hbound
  exact ⟨ν, hν, hbound⟩

/-- Window-maximum form of the sharp unit-normalized ordered Turán Second Main Theorem
(`\ref{thm:tst-unit-ordered-sharp}`). -/
theorem turan_second_unit_ordered_maxWindow_sharp {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ)
    (m : ℕ) (hz0 : ‖z ⟨0, hn⟩‖ = 1) (hanti : Antitone (fun j => ‖z j‖)) :
    turanSecondSharpConst m n * minInitialPartialSum hn b ≤
      TuranFirst.maxWindowPowerSum hn z b m := by
  rw [TuranFirst.le_maxWindowPowerSum_iff]
  exact turan_second_unit_ordered_sharp_const hn z b m hz0 hanti

/-- **Turán's Second Main Theorem (Unit-Normalized Classical `16 * e` `(m + n)` Form)**
(`\ref{cor:tst-unit-ordered-classical}`). -/
theorem turan_second_unit_ordered {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ)
    (hz0 : ‖z ⟨0, hn⟩‖ = 1) (hanti : Antitone (fun j => ‖z j‖)) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n),
      2 * ((n : ℝ) / (16 * Real.exp 1 * ((m + n : ℕ) : ℝ))) ^ n *
          minInitialPartialSum hn b ≤
        ‖TuranFirst.turanPowerSum z b ν‖ := by
  rw [← turanSecondConst_eq m n]
  obtain ⟨ν, hν, hsharp⟩ := turan_second_unit_ordered_sharp_const hn z b m hz0 hanti
  have hle := mul_le_mul_of_nonneg_right (turanSecondConst_le_sharpConst m hn)
    (minInitialPartialSum_nonneg hn b)
  exact ⟨ν, hν, hle.trans hsharp⟩

/-- Explicit finite-sum form of `turan_second_unit_ordered`
(`\ref{cor:tst-unit-ordered-classical}`). -/
theorem turan_second_unit_ordered_sum {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ)
    (hz0 : ‖z ⟨0, hn⟩‖ = 1) (hanti : Antitone (fun j => ‖z j‖)) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n),
      2 * ((n : ℝ) / (16 * Real.exp 1 * ((m + n : ℕ) : ℝ))) ^ n *
          minInitialPartialSum hn b ≤
        ‖∑ j : Fin n, b j * (z j) ^ ν‖ := by
  obtain ⟨ν, hν, hbound⟩ := turan_second_unit_ordered hn z b m hz0 hanti
  rw [TuranFirst.turanPowerSum_eq] at hbound
  exact ⟨ν, hν, hbound⟩

/-- Window-maximum form of the classical `16 * e` unit-normalized ordered Turán Second Main
Theorem (`\ref{cor:tst-unit-ordered-classical}`). -/
theorem turan_second_unit_ordered_maxWindow {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ)
    (hz0 : ‖z ⟨0, hn⟩‖ = 1) (hanti : Antitone (fun j => ‖z j‖)) :
    turanSecondConst m n * minInitialPartialSum hn b ≤
      TuranFirst.maxWindowPowerSum hn z b m := by
  rw [TuranFirst.le_maxWindowPowerSum_iff, turanSecondConst_eq]
  exact turan_second_unit_ordered hn z b m hz0 hanti

/-! ### 2. Homogeneous Leading-Modulus, Arbitrary-Order, and Pure Power-Sum Theorems -/

/-- Endpoint minimum of `r ^ (m + 1)` and `r ^ (m + n)` bounds `r ^ ν` below for `r ≥ 0` and
`ν ∈ Finset.Icc (m + 1) (m + n)`. -/
private lemma min_endpoint_pow_le {r : ℝ} (hr : 0 ≤ r) {m n ν : ℕ}
    (hν : ν ∈ Finset.Icc (m + 1) (m + n)) :
    min (r ^ (m + 1)) (r ^ (m + n)) ≤ r ^ ν := by
  rw [Finset.mem_Icc] at hν
  rcases le_total 1 r with hge1 | hle1
  · exact (min_le_left _ _).trans (pow_le_pow_right₀ hge1 hν.1)
  · exact (min_le_right _ _).trans (pow_le_pow_of_le_one hr hle1 hν.2)

/-- **Homogeneous Leading-Modulus Ratio Form of Turán's Second Main Theorem**
(`\ref{thm:tst-homogeneous-ordered}`).
Whenever `z ⟨0, hn⟩ ≠ 0` and `Antitone (fun j => ‖z j‖)`, some `ν ∈ Finset.Icc (m + 1) (m + n)`
satisfies
`turanSecondSharpConst m n * minInitialPartialSum hn b ≤ ‖turanPowerSum z b ν‖ / ‖z 0‖ ^ ν`. -/
theorem turan_second_homogeneous_ratio {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ)
    (hz0 : z ⟨0, hn⟩ ≠ 0) (hanti : Antitone (fun j => ‖z j‖)) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n),
      turanSecondSharpConst m n * minInitialPartialSum hn b ≤
        ‖TuranFirst.turanPowerSum z b ν‖ / ‖z ⟨0, hn⟩‖ ^ ν := by
  let w : Fin n → ℂ := fun j => (z ⟨0, hn⟩)⁻¹ * z j
  have hw0 : ‖w ⟨0, hn⟩‖ = 1 := by
    dsimp only [w]
    rw [inv_mul_cancel₀ hz0, norm_one]
  have hw_anti : Antitone (fun j => ‖w j‖) := fun i j hij => by
    dsimp only [w]
    rw [norm_mul, norm_mul, norm_inv]
    exact mul_le_mul_of_nonneg_left (hanti hij) (inv_nonneg.mpr (norm_nonneg (z ⟨0, hn⟩)))
  obtain ⟨ν, hν, hbound⟩ := turan_second_unit_ordered_sharp_const hn w b m hw0 hw_anti
  have hz_eq : z = fun j => z ⟨0, hn⟩ * w j := by
    funext j
    dsimp only [w]
    rw [← mul_assoc, mul_inv_cancel₀ hz0, one_mul]
  have hscale :
      ‖TuranFirst.turanPowerSum z b ν‖ =
        ‖z ⟨0, hn⟩‖ ^ ν * ‖TuranFirst.turanPowerSum w b ν‖ := by
    conv_lhs => rw [hz_eq]
    rw [TuranFirst.turanPowerSum_scale_nodes, norm_mul, norm_pow]
  have hpow_ne : ‖z ⟨0, hn⟩‖ ^ ν ≠ 0 := pow_ne_zero ν (norm_ne_zero_iff.mpr hz0)
  refine ⟨ν, hν, ?_⟩
  rwa [hscale, mul_div_cancel_left₀ _ hpow_ne]

/-- Classical `16 * e` homogeneous ratio form for `z ⟨0, hn⟩ ≠ 0`
(`\ref{thm:tst-homogeneous-ordered}`). -/
theorem turan_second_homogeneous_ratio_const {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ)
    (hz0 : z ⟨0, hn⟩ ≠ 0) (hanti : Antitone (fun j => ‖z j‖)) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n),
      turanSecondConst m n * minInitialPartialSum hn b ≤
        ‖TuranFirst.turanPowerSum z b ν‖ / ‖z ⟨0, hn⟩‖ ^ ν := by
  obtain ⟨ν, hν, hsharp⟩ := turan_second_homogeneous_ratio hn z b m hz0 hanti
  have hle := mul_le_mul_of_nonneg_right (turanSecondConst_le_sharpConst m hn)
    (minInitialPartialSum_nonneg hn b)
  exact ⟨ν, hν, hle.trans hsharp⟩

/-- **Unconditional Homogeneous Multiplicative Turán Second Main Theorem**
(`\ref{thm:tst-homogeneous-ordered}`).
For *every* modulus-ordered tuple `z : Fin n → ℂ` (`Antitone (fun j => ‖z j‖)`), including when
`z ⟨0, hn⟩ = 0`, there exists `ν ∈ Finset.Icc (m + 1) (m + n)` satisfying
`turanSecondSharpConst m n * ‖z 0‖ ^ ν * minInitialPartialSum hn b ≤ ‖turanPowerSum z b ν‖`. -/
theorem turan_second_ordered_mul_sharp {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ)
    (hanti : Antitone (fun j => ‖z j‖)) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n),
      turanSecondSharpConst m n * ‖z ⟨0, hn⟩‖ ^ ν * minInitialPartialSum hn b ≤
        ‖TuranFirst.turanPowerSum z b ν‖ := by
  by_cases hz0 : z ⟨0, hn⟩ = 0
  · refine ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.add_le_add_left hn m⟩, ?_⟩
    rw [hz0, norm_zero, zero_pow (Nat.succ_ne_zero m), mul_zero, zero_mul]
    exact norm_nonneg _
  · obtain ⟨ν, hν, hratio⟩ := turan_second_homogeneous_ratio hn z b m hz0 hanti
    have hpow_pos : 0 < ‖z ⟨0, hn⟩‖ ^ ν := pow_pos (norm_pos_iff.mpr hz0) ν
    have hmul := (le_div_iff₀ hpow_pos).mp hratio
    exact ⟨ν, hν, by linarith⟩

/-- Classical `16 * e` unconditional multiplicative Turán Second Main Theorem
(`\ref{thm:tst-homogeneous-ordered}`). -/
theorem turan_second_ordered_mul_const {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ)
    (hanti : Antitone (fun j => ‖z j‖)) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n),
      turanSecondConst m n * ‖z ⟨0, hn⟩‖ ^ ν * minInitialPartialSum hn b ≤
        ‖TuranFirst.turanPowerSum z b ν‖ := by
  obtain ⟨ν, hν, hsharp⟩ := turan_second_ordered_mul_sharp hn z b m hanti
  have hnn : 0 ≤ ‖z ⟨0, hn⟩‖ ^ ν * minInitialPartialSum hn b :=
    mul_nonneg (pow_nonneg (norm_nonneg _) ν) (minInitialPartialSum_nonneg hn b)
  have hle := mul_le_mul_of_nonneg_right (turanSecondConst_le_sharpConst m hn) hnn
  exact ⟨ν, hν, by linarith⟩

/-- **Super-Unit Leading-Modulus Turán Second Main Theorem (`1 ≤ ‖z ⟨0, hn⟩‖`)**
(`\ref{cor:tst-ordered-modulus-regimes}`).
When `1 ≤ ‖z ⟨0, hn⟩‖` and `Antitone (fun j => ‖z j‖)`, replacing `‖z ⟨0, hn⟩‖ ^ ν` by
`‖z ⟨0, hn⟩‖ ^ (m + 1)` yields a uniform lower bound on `Finset.Icc (m + 1) (m + n)`. -/
theorem turan_second_ordered_ge_one_sharp {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ)
    (hz0 : 1 ≤ ‖z ⟨0, hn⟩‖) (hanti : Antitone (fun j => ‖z j‖)) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n),
      turanSecondSharpConst m n * ‖z ⟨0, hn⟩‖ ^ (m + 1) * minInitialPartialSum hn b ≤
        ‖TuranFirst.turanPowerSum z b ν‖ := by
  obtain ⟨ν, hν, hmul⟩ := turan_second_ordered_mul_sharp hn z b m hanti
  have hpow : ‖z ⟨0, hn⟩‖ ^ (m + 1) ≤ ‖z ⟨0, hn⟩‖ ^ ν :=
    pow_le_pow_right₀ hz0 (Finset.mem_Icc.mp hν).1
  have hstep :
      turanSecondSharpConst m n * ‖z ⟨0, hn⟩‖ ^ (m + 1) * minInitialPartialSum hn b ≤
        turanSecondSharpConst m n * ‖z ⟨0, hn⟩‖ ^ ν * minInitialPartialSum hn b :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (turanSecondSharpConst_pos m hn).le)
      (minInitialPartialSum_nonneg hn b)
  exact ⟨ν, hν, hstep.trans hmul⟩

/-- Window-maximum form of `turan_second_ordered_ge_one_sharp`
(`\ref{cor:tst-ordered-modulus-regimes}`). -/
theorem turan_second_ordered_ge_one_maxWindow {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ)
    (hz0 : 1 ≤ ‖z ⟨0, hn⟩‖) (hanti : Antitone (fun j => ‖z j‖)) :
    turanSecondSharpConst m n * ‖z ⟨0, hn⟩‖ ^ (m + 1) * minInitialPartialSum hn b ≤
      TuranFirst.maxWindowPowerSum hn z b m := by
  rw [TuranFirst.le_maxWindowPowerSum_iff]
  exact turan_second_ordered_ge_one_sharp hn z b m hz0 hanti

/-- **Unconditional Endpoint-Power Turán Second Main Theorem**
(`\ref{cor:tst-ordered-modulus-regimes}`).
Valid for *every* ordered node tuple `z : Fin n → ℂ` (including `‖z ⟨0, hn⟩‖ < 1` and
`z ⟨0, hn⟩ = 0`) with exponent-independent factor `min (‖z 0‖ ^ (m + 1)) (‖z 0‖ ^ (m + n))`. -/
theorem turan_second_ordered_min_pow_sharp {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ)
    (hanti : Antitone (fun j => ‖z j‖)) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n),
      turanSecondSharpConst m n *
          min (‖z ⟨0, hn⟩‖ ^ (m + 1)) (‖z ⟨0, hn⟩‖ ^ (m + n)) *
          minInitialPartialSum hn b ≤
        ‖TuranFirst.turanPowerSum z b ν‖ := by
  obtain ⟨ν, hν, hmul⟩ := turan_second_ordered_mul_sharp hn z b m hanti
  have hpow := min_endpoint_pow_le (norm_nonneg (z ⟨0, hn⟩)) hν
  have hstep :
      turanSecondSharpConst m n *
          min (‖z ⟨0, hn⟩‖ ^ (m + 1)) (‖z ⟨0, hn⟩‖ ^ (m + n)) *
          minInitialPartialSum hn b ≤
        turanSecondSharpConst m n * ‖z ⟨0, hn⟩‖ ^ ν * minInitialPartialSum hn b :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (turanSecondSharpConst_pos m hn).le)
      (minInitialPartialSum_nonneg hn b)
  exact ⟨ν, hν, hstep.trans hmul⟩

/-- Window-maximum form of `turan_second_ordered_min_pow_sharp`
(`\ref{cor:tst-ordered-modulus-regimes}`). -/
theorem turan_second_ordered_min_pow_maxWindow {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ)
    (hanti : Antitone (fun j => ‖z j‖)) :
    turanSecondSharpConst m n *
        min (‖z ⟨0, hn⟩‖ ^ (m + 1)) (‖z ⟨0, hn⟩‖ ^ (m + n)) *
        minInitialPartialSum hn b ≤
      TuranFirst.maxWindowPowerSum hn z b m := by
  rw [TuranFirst.le_maxWindowPowerSum_iff]
  exact turan_second_ordered_min_pow_sharp hn z b m hanti

/-- Maximum modulus `max_{j : Fin n} ‖z j‖` of a nonempty complex node tuple `z : Fin n → ℂ`
(`\ref{def:tst-modulus-sorting}`). -/
noncomputable def maxNodeModulus {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) : ℝ :=
  (Finset.univ : Finset (Fin n)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    (fun j => ‖z j‖)

/-- Definitional expansion of `maxNodeModulus` (`\ref{def:tst-modulus-sorting}`). -/
theorem maxNodeModulus_def {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) :
    maxNodeModulus hn z =
      (Finset.univ : Finset (Fin n)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
        (fun j => ‖z j‖) := rfl

/-- Canonical permutation `Tuple.sort (fun j => -‖z j‖)` sorting `z : Fin n → ℂ` in
nonincreasing (`Antitone`) modulus order (`\ref{def:tst-modulus-sorting}`). -/
noncomputable def modulusSortPerm {n : ℕ} (z : Fin n → ℂ) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun j => -‖z j‖)

/-- Definitional formula for `modulusSortPerm` (`\ref{def:tst-modulus-sorting}`). -/
theorem modulusSortPerm_def {n : ℕ} (z : Fin n → ℂ) :
    modulusSortPerm z = Tuple.sort (fun j => -‖z j‖) := rfl

/-- Every node modulus `‖z j‖` is bounded above by `maxNodeModulus hn z`
(`\ref{prop:tst-modulus-sorting-props}`). -/
theorem le_maxNodeModulus {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (j : Fin n) :
    ‖z j‖ ≤ maxNodeModulus hn z := by
  rw [maxNodeModulus_def]
  exact Finset.le_sup' (fun k => ‖z k‖) (Finset.mem_univ j)

/-- Nonnegativity of `maxNodeModulus hn z` (`\ref{prop:tst-modulus-sorting-props}`). -/
theorem maxNodeModulus_nonneg {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) :
    0 ≤ maxNodeModulus hn z :=
  (norm_nonneg (z ⟨0, hn⟩)).trans (le_maxNodeModulus hn z ⟨0, hn⟩)

/-- Reindexing `z` by `modulusSortPerm z` places node moduli in `Antitone` order
(`\ref{prop:tst-modulus-sorting-props}`). -/
theorem antitone_norm_comp_modulusSortPerm {n : ℕ} (z : Fin n → ℂ) :
    Antitone (fun j : Fin n => ‖z (modulusSortPerm z j)‖) := by
  intro i j hij
  rw [modulusSortPerm_def]
  exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun k : Fin n => -‖z k‖) hij)

/-- At index `0`, `z ∘ modulusSortPerm z` attains `maxNodeModulus hn z`
(`\ref{prop:tst-modulus-sorting-props}`). -/
theorem norm_comp_modulusSortPerm_zero {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) :
    ‖z (modulusSortPerm z ⟨0, hn⟩)‖ = maxNodeModulus hn z := by
  apply le_antisymm (le_maxNodeModulus hn z _)
  rw [maxNodeModulus_def, Finset.sup'_le_iff]
  intro k _
  obtain ⟨i, rfl⟩ := (modulusSortPerm z).surjective k
  exact antitone_norm_comp_modulusSortPerm z (Fin.mk_le_mk.mpr (Nat.zero_le (i : ℕ)))

/-- Existence of a modulus-sorting permutation `σ : Equiv.Perm (Fin n)` ordering `‖z (σ j)‖`
antitonically with `‖z (σ ⟨0, hn⟩)‖ = sup_j ‖z j‖`
(`\ref{prop:tst-modulus-sorting-props}`). -/
theorem exists_perm_antitone_norm {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) :
    ∃ σ : Equiv.Perm (Fin n),
      Antitone (fun j => ‖z (σ j)‖) ∧
      ‖z (σ ⟨0, hn⟩)‖ =
        (Finset.univ : Finset (Fin n)).sup'
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun j => ‖z j‖) :=
  ⟨modulusSortPerm z, antitone_norm_comp_modulusSortPerm z,
    norm_comp_modulusSortPerm_zero hn z⟩

/-- **Arbitrary-Order Turán Second Main Theorem via `modulusSortPerm`**
(`\ref{thm:tst-unordered-reindexed}`).
For *any* unordered node tuple `z : Fin n → ℂ`, weights `b : Fin n → ℂ`, and shift `m : ℕ`,
some `ν ∈ Finset.Icc (m + 1) (m + n)` satisfies
`turanSecondSharpConst m n * maxNodeModulus ^ ν * minInitialPartialSum(b ∘ σ) ≤ ‖s_ν‖`. -/
theorem turan_second_unordered_modulusSortPerm {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ)
    (m : ℕ) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n),
      turanSecondSharpConst m n * (maxNodeModulus hn z) ^ ν *
          minInitialPartialSum hn (b ∘ modulusSortPerm z) ≤
        ‖TuranFirst.turanPowerSum z b ν‖ := by
  let σ : Equiv.Perm (Fin n) := modulusSortPerm z
  obtain ⟨ν, hν, hbound⟩ :=
    turan_second_ordered_mul_sharp hn (z ∘ σ) (b ∘ σ) m (antitone_norm_comp_modulusSortPerm z)
  dsimp only [σ] at hbound
  rw [Function.comp_apply, norm_comp_modulusSortPerm_zero hn z,
    TuranFirst.turanPowerSum_perm] at hbound
  exact ⟨ν, hν, hbound⟩

/-- **Existential Permutation-Reindexed Turán Second Main Theorem**
(`\ref{thm:tst-unordered-reindexed}`). -/
theorem turan_second_unordered_perm {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ) :
    ∃ σ : Equiv.Perm (Fin n),
      Antitone (fun j => ‖z (σ j)‖) ∧
      ‖z (σ ⟨0, hn⟩)‖ =
        (Finset.univ : Finset (Fin n)).sup'
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun j => ‖z j‖) ∧
      ∃ ν ∈ Finset.Icc (m + 1) (m + n),
        turanSecondSharpConst m n * ‖z (σ ⟨0, hn⟩)‖ ^ ν *
            minInitialPartialSum hn (b ∘ σ) ≤
          ‖TuranFirst.turanPowerSum z b ν‖ := by
  refine ⟨modulusSortPerm z, antitone_norm_comp_modulusSortPerm z,
    norm_comp_modulusSortPerm_zero hn z, ?_⟩
  rw [norm_comp_modulusSortPerm_zero hn z]
  exact turan_second_unordered_modulusSortPerm hn z b m

/-- Unconditional window-maximum bound for arbitrary unordered nodes `z : Fin n → ℂ`
(`\ref{thm:tst-unordered-reindexed}`). -/
theorem turan_second_unordered_min_pow {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ) :
    turanSecondSharpConst m n *
        min ((maxNodeModulus hn z) ^ (m + 1)) ((maxNodeModulus hn z) ^ (m + n)) *
        minInitialPartialSum hn (b ∘ modulusSortPerm z) ≤
      TuranFirst.maxWindowPowerSum hn z b m := by
  rw [TuranFirst.le_maxWindowPowerSum_iff]
  obtain ⟨ν, hν, hmul⟩ := turan_second_unordered_modulusSortPerm hn z b m
  have hpow := min_endpoint_pow_le (maxNodeModulus_nonneg hn z) hν
  have hstep :
      turanSecondSharpConst m n *
          min ((maxNodeModulus hn z) ^ (m + 1)) ((maxNodeModulus hn z) ^ (m + n)) *
          minInitialPartialSum hn (b ∘ modulusSortPerm z) ≤
        turanSecondSharpConst m n * (maxNodeModulus hn z) ^ ν *
          minInitialPartialSum hn (b ∘ modulusSortPerm z) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (turanSecondSharpConst_pos m hn).le)
      (minInitialPartialSum_nonneg hn _)
  exact ⟨ν, hν, hstep.trans hmul⟩

/-- **Ordered Pure Power-Sum Second Main Theorem (`b = 1`)** (`\ref{thm:tst-pure-power-sum}`).
For any modulus-ordered tuple `z : Fin n → ℂ` (`Antitone (fun j => ‖z j‖)`), some
`ν ∈ Finset.Icc (m + 1) (m + n)` satisfies
`turanSecondSharpConst m n * ‖z ⟨0, hn⟩‖ ^ ν ≤ ‖∑ j : Fin n, (z j) ^ ν‖`. -/
theorem turan_second_pure_power_sum_ordered {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (m : ℕ)
    (hanti : Antitone (fun j => ‖z j‖)) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n),
      turanSecondSharpConst m n * ‖z ⟨0, hn⟩‖ ^ ν ≤ ‖∑ j : Fin n, (z j) ^ ν‖ := by
  obtain ⟨ν, hν, hbound⟩ := turan_second_ordered_mul_sharp hn z (fun _ => (1 : ℂ)) m hanti
  rw [minInitialPartialSum_const_one hn, mul_one, TuranFirst.turanPowerSum_eq] at hbound
  exact ⟨ν, hν, by simpa only [one_mul] using hbound⟩

/-- **Permutation-Free Maximum-Modulus Pure Power-Sum Theorem** (`\ref{thm:tst-pure-power-sum}`).
Since `b = 1` is permutation-invariant, *any* unordered `z : Fin n → ℂ` admits
`ν ∈ Finset.Icc (m + 1) (m + n)` satisfying
`turanSecondSharpConst m n * (maxNodeModulus hn z) ^ ν ≤ ‖∑ j : Fin n, (z j) ^ ν‖`. -/
theorem turan_second_pure_power_sum_sup {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (m : ℕ) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n),
      turanSecondSharpConst m n * (maxNodeModulus hn z) ^ ν ≤
        ‖∑ j : Fin n, (z j) ^ ν‖ := by
  obtain ⟨ν, hν, hbound⟩ := turan_second_unordered_modulusSortPerm hn z (fun _ => (1 : ℂ)) m
  have hcomp : ((fun _ : Fin n => (1 : ℂ)) ∘ modulusSortPerm z) = fun _ : Fin n => (1 : ℂ) :=
    rfl
  rw [hcomp, minInitialPartialSum_const_one hn, mul_one, TuranFirst.turanPowerSum_eq] at hbound
  exact ⟨ν, hν, by simpa only [one_mul] using hbound⟩

/-- Uniform single-exponent pure power-sum lower bound dominating *every* node `j₀ : Fin n`
simultaneously (`\ref{thm:tst-pure-power-sum}`). -/
theorem turan_second_pure_power_sum_uniform {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (m : ℕ) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n), ∀ j₀ : Fin n,
      2 * ((n : ℝ) / (8 * Real.exp 1 * ((m + 2 * n : ℕ) : ℝ))) ^ n * ‖z j₀‖ ^ ν ≤
        ‖∑ j : Fin n, (z j) ^ ν‖ := by
  obtain ⟨ν, hν, hsup⟩ := turan_second_pure_power_sum_sup hn z m
  refine ⟨ν, hν, fun j₀ => ?_⟩
  rw [← turanSecondSharpConst_eq m n]
  have hpow : ‖z j₀‖ ^ ν ≤ (maxNodeModulus hn z) ^ ν :=
    pow_le_pow_left₀ (norm_nonneg (z j₀)) (le_maxNodeModulus hn z j₀) ν
  exact (mul_le_mul_of_nonneg_left hpow (turanSecondSharpConst_pos m hn).le).trans hsup

/-- **Classical Unordered Pure Power-Sum Second Main Theorem (`8 * e` Form)**
(`\ref{thm:tst-pure-power-sum}`).
For *any* `z : Fin n → ℂ`, shift `m : ℕ`, and index `j₀ : Fin n`, there exists
`ν ∈ Finset.Icc (m + 1) (m + n)` such that
`2 * (n / (8 * e * (m + 2 * n))) ^ n * ‖z j₀‖ ^ ν ≤ ‖∑ j : Fin n, (z j) ^ ν‖`. -/
theorem turan_second_pure_power_sum {n : ℕ} (z : Fin n → ℂ) (m : ℕ) (j₀ : Fin n) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n),
      2 * ((n : ℝ) / (8 * Real.exp 1 * ((m + 2 * n : ℕ) : ℝ))) ^ n * ‖z j₀‖ ^ ν ≤
        ‖∑ j : Fin n, (z j) ^ ν‖ := by
  obtain ⟨ν, hν, hunif⟩ := turan_second_pure_power_sum_uniform (Nat.zero_lt_of_lt j₀.isLt) z m
  exact ⟨ν, hν, hunif j₀⟩

/-- Classical `16 * e` `(m + n)` unordered pure power-sum lower bound for any `z : Fin n → ℂ`
and `j₀ : Fin n` (`\ref{thm:tst-pure-power-sum}`). -/
theorem turan_second_pure_power_sum_const {n : ℕ} (z : Fin n → ℂ) (m : ℕ) (j₀ : Fin n) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n),
      2 * ((n : ℝ) / (16 * Real.exp 1 * ((m + n : ℕ) : ℝ))) ^ n * ‖z j₀‖ ^ ν ≤
        ‖∑ j : Fin n, (z j) ^ ν‖ := by
  have hn : 0 < n := Nat.zero_lt_of_lt j₀.isLt
  obtain ⟨ν, hν, hsharp⟩ := turan_second_pure_power_sum z m j₀
  rw [← turanSecondSharpConst_eq m n] at hsharp
  rw [← turanSecondConst_eq m n]
  have hle := mul_le_mul_of_nonneg_right (turanSecondConst_le_sharpConst m hn)
    (pow_nonneg (norm_nonneg (z j₀)) ν)
  exact ⟨ν, hν, hle.trans hsharp⟩

/-- Specialization of `turan_second_pure_power_sum` when `1 ≤ ‖z j₀‖`
(`\ref{thm:tst-pure-power-sum}`). -/
theorem turan_second_pure_power_sum_of_norm_ge_one {n : ℕ} (z : Fin n → ℂ) (m : ℕ)
    (j₀ : Fin n) (hj₀ : 1 ≤ ‖z j₀‖) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n),
      2 * ((n : ℝ) / (8 * Real.exp 1 * ((m + 2 * n : ℕ) : ℝ))) ^ n ≤
        ‖∑ j : Fin n, (z j) ^ ν‖ := by
  have hn : 0 < n := Nat.zero_lt_of_lt j₀.isLt
  obtain ⟨ν, hν, hsharp⟩ := turan_second_pure_power_sum z m j₀
  have hc_pos : 0 < 2 * ((n : ℝ) / (8 * Real.exp 1 * ((m + 2 * n : ℕ) : ℝ))) ^ n := by
    rw [← turanSecondSharpConst_eq m n]
    exact turanSecondSharpConst_pos m hn
  exact ⟨ν, hν, (le_mul_of_one_le_right hc_pos.le (one_le_pow₀ hj₀)).trans hsharp⟩

/-! ### 3. Continuous-Time Exponential-Polynomial Localization on `[a, a + d]` -/

/-- Sharp Montgomery–Turán interval constant `2 * (d / (8 * e * (a + 2 * d))) ^ n` on
`[a, a + d]` (`\ref{def:tst-exp-constants}`). -/
noncomputable def turanExpSharpConst (a d : ℝ) (n : ℕ) : ℝ :=
  2 * (d / (8 * Real.exp 1 * (a + 2 * d))) ^ n

/-- Definitional formula for `turanExpSharpConst` (`\ref{def:tst-exp-constants}`). -/
theorem turanExpSharpConst_def (a d : ℝ) (n : ℕ) :
    turanExpSharpConst a d n = 2 * (d / (8 * Real.exp 1 * (a + 2 * d))) ^ n := rfl

/-- Classical Turán interval constant `2 * (d / (16 * e * (a + d))) ^ n` on `[a, a + d]`
(`\ref{def:tst-exp-constants}`). -/
noncomputable def turanExpConst (a d : ℝ) (n : ℕ) : ℝ :=
  2 * (d / (16 * Real.exp 1 * (a + d))) ^ n

/-- Definitional formula for `turanExpConst` (`\ref{def:tst-exp-constants}`). -/
theorem turanExpConst_def (a d : ℝ) (n : ℕ) :
    turanExpConst a d n = 2 * (d / (16 * Real.exp 1 * (a + d))) ^ n := rfl

/-- Maximum real part `max_{j : Fin n} (lam j).re` of `lam : Fin n → ℂ`
(`\ref{def:tst-exp-constants}`). -/
noncomputable def maxFreqRe {n : ℕ} (hn : 0 < n) (lam : Fin n → ℂ) : ℝ :=
  (Finset.univ : Finset (Fin n)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun j => (lam j).re)

/-- Definitional formula for `maxFreqRe` (`\ref{def:tst-exp-constants}`). -/
theorem maxFreqRe_def {n : ℕ} (hn : 0 < n) (lam : Fin n → ℂ) :
    maxFreqRe hn lam =
      (Finset.univ : Finset (Fin n)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
        (fun j => (lam j).re) := rfl

/-- Canonical permutation `Tuple.sort (fun j => -(lam j).re)` sorting frequencies in order of
nonincreasing real part (`\ref{def:tst-exp-constants}`). -/
noncomputable def freqReSortPerm {n : ℕ} (lam : Fin n → ℂ) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun j => -(lam j).re)

/-- Definitional formula for `freqReSortPerm` (`\ref{def:tst-exp-constants}`). -/
theorem freqReSortPerm_def {n : ℕ} (lam : Fin n → ℂ) :
    freqReSortPerm lam = Tuple.sort (fun j => -(lam j).re) := rfl

/-- Strict positivity of `turanExpSharpConst a d n` (`0 ≤ a`, `0 < d`)
(`\ref{lem:tst-exp-constant-bounds}`). -/
theorem turanExpSharpConst_pos {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (n : ℕ) :
    0 < turanExpSharpConst a d n := by
  rw [turanExpSharpConst_def]
  have had : 0 < a + 2 * d := by linarith
  have hden : 0 < 8 * Real.exp 1 * (a + 2 * d) := by positivity
  exact mul_pos zero_lt_two (pow_pos (div_pos hd hden) n)

/-- Strict positivity of `turanExpConst a d n` (`0 ≤ a`, `0 < d`)
(`\ref{lem:tst-exp-constant-bounds}`). -/
theorem turanExpConst_pos {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (n : ℕ) :
    0 < turanExpConst a d n := by
  rw [turanExpConst_def]
  have had : 0 < a + d := by linarith
  have hden : 0 < 16 * Real.exp 1 * (a + d) := by positivity
  exact mul_pos zero_lt_two (pow_pos (div_pos hd hden) n)

/-- Since `a + 2 * d ≤ 2 * (a + d)` for `0 ≤ a`, `turanExpConst a d n ≤ turanExpSharpConst a d n`
(`\ref{lem:tst-exp-constant-bounds}`). -/
theorem turanExpConst_le_turanExpSharpConst {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (n : ℕ) :
    turanExpConst a d n ≤ turanExpSharpConst a d n := by
  rw [turanExpConst_def, turanExpSharpConst_def]
  have had2 : 0 < a + 2 * d := by linarith
  have had1 : 0 < a + d := by linarith
  have hexp0 : 0 < 8 * Real.exp 1 := mul_pos (by norm_num) (Real.exp_pos 1)
  have hden1 : 0 < 16 * Real.exp 1 * (a + d) := by positivity
  have hden2 : 0 < 8 * Real.exp 1 * (a + 2 * d) := mul_pos hexp0 had2
  have hden_le : 8 * Real.exp 1 * (a + 2 * d) ≤ 16 * Real.exp 1 * (a + d) := by
    have h2 : a + 2 * d ≤ 2 * (a + d) := by linarith
    linarith [mul_le_mul_of_nonneg_left h2 hexp0.le]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg hd.le hden1.le)
      (div_le_div_of_nonneg_left hd.le hden2 hden_le) n) zero_le_two

/-- At `a = 0` (`0 < d`), `turanExpSharpConst 0 d n = 2 * (1 / (16 * Real.exp 1)) ^ n`
(`\ref{lem:tst-exp-constant-bounds}`). -/
theorem turanExpSharpConst_zero_left {d : ℝ} (hd : 0 < d) (n : ℕ) :
    turanExpSharpConst 0 d n = 2 * (1 / (16 * Real.exp 1)) ^ n := by
  rw [turanExpSharpConst_def, zero_add]
  congr 2
  have hd_ne : d ≠ 0 := hd.ne'
  have hexp_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  field_simp [hd_ne, hexp_ne]
  ring

/-- Discretization-constant transfer `turanExpSharpConst a d n ≤ turanSecondSharpConst m n` at
`m = expSampleOffset a d n` (`\ref{lem:tst-exp-constant-bounds}`). -/
theorem turanExpSharpConst_le_sample_sharpConst {a d : ℝ} {n : ℕ}
    (ha : 0 ≤ a) (hd : 0 < d) (hn : 0 < n) :
    turanExpSharpConst a d n ≤ turanSecondSharpConst (expSampleOffset a d n) n := by
  rw [turanExpSharpConst_def, turanSecondSharpConst_eq]
  have had2 : 0 < a + 2 * d := by linarith
  have hexp8 : 0 < 8 * Real.exp 1 := mul_pos (by norm_num) (Real.exp_pos 1)
  have hdiv_le := div_le_div_of_nonneg_right
    (interval_ratio_two_le_sample_ratio ha hd hn) hexp8.le
  rw [div_div, mul_comm (a + 2 * d) (8 * Real.exp 1),
    div_div, mul_comm _ (8 * Real.exp 1)] at hdiv_le
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg hd.le (mul_pos hexp8 had2).le) hdiv_le n) zero_le_two

/-- Reindexing `lam` by `freqReSortPerm lam` orders real parts antitonically
(`\ref{lem:tst-exp-constant-bounds}`). -/
theorem antitone_re_comp_freqReSortPerm {n : ℕ} (lam : Fin n → ℂ) :
    Antitone (fun j : Fin n => (lam (freqReSortPerm lam j)).re) := by
  intro i j hij
  rw [freqReSortPerm_def]
  exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun k : Fin n => -(lam k).re) hij)

/-- At index `0`, `lam ∘ freqReSortPerm lam` attains `maxFreqRe hn lam`
(`\ref{lem:tst-exp-constant-bounds}`). -/
theorem re_comp_freqReSortPerm_zero {n : ℕ} (hn : 0 < n) (lam : Fin n → ℂ) :
    (lam (freqReSortPerm lam ⟨0, hn⟩)).re = maxFreqRe hn lam := by
  apply le_antisymm
  · rw [maxFreqRe_def]
    exact Finset.le_sup' (fun j => (lam j).re) (Finset.mem_univ _)
  · rw [maxFreqRe_def, Finset.sup'_le_iff]
    intro k _
    obtain ⟨i, rfl⟩ := (freqReSortPerm lam).surjective k
    exact antitone_re_comp_freqReSortPerm lam (Fin.mk_le_mk.mpr (Nat.zero_le (i : ℕ)))

/-- **Turán's Second Exponential-Polynomial Localization Theorem on `[a, a + d]` (`8 * e` Form)**
(`\ref{thm:tst-exp-poly-localization}`).
For `0 < n`, `Antitone (fun j => (lam j).re)`, `0 ≤ a`, and `0 < d`, there exists
`t ∈ Set.Icc a (a + d)` such that
`2 * (d / (8 * e * (a + 2 * d))) ^ n * exp ((lam 0).re * t) * minInitialPartialSum ≤ ‖f(t)‖`. -/
theorem turan_second_exp_poly_sharp {n : ℕ} (hn : 0 < n) (lam b : Fin n → ℂ)
    (hanti : Antitone (fun j => (lam j).re)) (a d : ℝ) (ha : 0 ≤ a) (hd : 0 < d) :
    ∃ t ∈ Set.Icc a (a + d),
      2 * (d / (8 * Real.exp 1 * (a + 2 * d))) ^ n *
          Real.exp ((lam ⟨0, hn⟩).re * t) *
          minInitialPartialSum hn b ≤
        ‖complexExpPoly lam b t‖ := by
  set m : ℕ := expSampleOffset a d n
  set h : ℝ := expSampleStep a d n
  have hh_pos : 0 < h := expSampleStep_pos ha hd hn
  let z : Fin n → ℂ := expSampleNode lam h
  obtain ⟨ν, hν, hdisc⟩ :=
    turan_second_ordered_mul_sharp hn z b m (antitone_norm_expSampleNode hh_pos.le hanti)
  set t : ℝ := (ν : ℝ) * h
  have hz0_pow : ‖z ⟨0, hn⟩‖ ^ ν = Real.exp ((lam ⟨0, hn⟩).re * t) := by
    dsimp only [z, t]
    rw [norm_expSampleNode, ← Real.exp_nat_mul]
    congr 1
    ring
  have hbridge : complexExpPoly lam b t = TuranFirst.turanPowerSum z b ν := by
    dsimp only [z, t]
    rw [complexExpPoly_nat_mul_step, TuranFirst.turanPowerSum_eq]
  have hc_le : 2 * (d / (8 * Real.exp 1 * (a + 2 * d))) ^ n ≤ turanSecondSharpConst m n := by
    rw [← turanExpSharpConst_def a d n]
    exact turanExpSharpConst_le_sample_sharpConst ha hd hn
  refine ⟨t, sample_point_mem_Icc ha hd hn ν hν, ?_⟩
  rw [hbridge]
  rw [hz0_pow] at hdisc
  have hnn : 0 ≤ Real.exp ((lam ⟨0, hn⟩).re * t) * minInitialPartialSum hn b :=
    mul_nonneg (Real.exp_pos _).le (minInitialPartialSum_nonneg hn b)
  have hmul := mul_le_mul_of_nonneg_right hc_le hnn
  linarith

/-- Named-constant statement of `turan_second_exp_poly_sharp` via `turanExpSharpConst`
(`\ref{thm:tst-exp-poly-localization}`). -/
theorem turan_second_exp_poly_sharp_const {n : ℕ} (hn : 0 < n) (lam b : Fin n → ℂ)
    (hanti : Antitone (fun j => (lam j).re)) (a d : ℝ) (ha : 0 ≤ a) (hd : 0 < d) :
    ∃ t ∈ Set.Icc a (a + d),
      turanExpSharpConst a d n * Real.exp ((lam ⟨0, hn⟩).re * t) *
          minInitialPartialSum hn b ≤
        ‖complexExpPoly lam b t‖ := by
  rw [turanExpSharpConst_def]
  exact turan_second_exp_poly_sharp hn lam b hanti a d ha hd

/-- Raw formula form of `turanExpConst_le_turanExpSharpConst`. -/
private lemma exp_const_raw_le_sharp {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (n : ℕ) :
    2 * (d / (16 * Real.exp 1 * (a + d))) ^ n ≤
      2 * (d / (8 * Real.exp 1 * (a + 2 * d))) ^ n := by
  rw [← turanExpConst_def, ← turanExpSharpConst_def]
  exact turanExpConst_le_turanExpSharpConst ha hd n

/-- **Turán's Second Exponential-Polynomial Localization Theorem (`16 * e` `(a + d)` Form)**
(`\ref{thm:tst-exp-poly-localization}`). -/
theorem turan_second_exp_poly {n : ℕ} (hn : 0 < n) (lam b : Fin n → ℂ)
    (hanti : Antitone (fun j => (lam j).re)) (a d : ℝ) (ha : 0 ≤ a) (hd : 0 < d) :
    ∃ t ∈ Set.Icc a (a + d),
      2 * (d / (16 * Real.exp 1 * (a + d))) ^ n *
          Real.exp ((lam ⟨0, hn⟩).re * t) *
          minInitialPartialSum hn b ≤
        ‖complexExpPoly lam b t‖ := by
  obtain ⟨t, ht, hsharp⟩ := turan_second_exp_poly_sharp hn lam b hanti a d ha hd
  have hnn : 0 ≤ Real.exp ((lam ⟨0, hn⟩).re * t) * minInitialPartialSum hn b :=
    mul_nonneg (Real.exp_pos _).le (minInitialPartialSum_nonneg hn b)
  have hstep := mul_le_mul_of_nonneg_right (exp_const_raw_le_sharp ha hd n) hnn
  exact ⟨t, ht, by linarith⟩

/-- Exponentially normalized ratio form of `turan_second_exp_poly_sharp`
(`\ref{thm:tst-exp-poly-localization}`). -/
theorem turan_second_exp_poly_damped_ratio {n : ℕ} (hn : 0 < n) (lam b : Fin n → ℂ)
    (hanti : Antitone (fun j => (lam j).re)) (a d : ℝ) (ha : 0 ≤ a) (hd : 0 < d) :
    ∃ t ∈ Set.Icc a (a + d),
      turanExpSharpConst a d n * minInitialPartialSum hn b ≤
        Real.exp (-(lam ⟨0, hn⟩).re * t) * ‖complexExpPoly lam b t‖ := by
  obtain ⟨t, ht, hsharp⟩ := turan_second_exp_poly_sharp_const hn lam b hanti a d ha hd
  have hmul := mul_le_mul_of_nonneg_left hsharp (Real.exp_pos (-(lam ⟨0, hn⟩).re * t)).le
  have hexp1 : Real.exp (-(lam ⟨0, hn⟩).re * t) * Real.exp ((lam ⟨0, hn⟩).re * t) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have hrearr :
      Real.exp (-(lam ⟨0, hn⟩).re * t) *
          (turanExpSharpConst a d n * Real.exp ((lam ⟨0, hn⟩).re * t) *
            minInitialPartialSum hn b) =
        (Real.exp (-(lam ⟨0, hn⟩).re * t) * Real.exp ((lam ⟨0, hn⟩).re * t)) *
          (turanExpSharpConst a d n * minInitialPartialSum hn b) := by ring
  rw [hrearr, hexp1, one_mul] at hmul
  exact ⟨t, ht, hmul⟩

/-- Linear-exponential endpoint lower bound on `Set.Icc a (a + d)`. -/
private lemma min_endpoint_exp_le (σ : ℝ) {a d t : ℝ} (ht : t ∈ Set.Icc a (a + d)) :
    min (Real.exp (σ * a)) (Real.exp (σ * (a + d))) ≤ Real.exp (σ * t) := by
  rcases le_total 0 σ with hσ_nn | hσ_np
  · exact (min_le_left _ _).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.1 hσ_nn))
  · exact (min_le_right _ _).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.2 hσ_np))

/-- **Unconditional Compact-Interval `sSup` Lower Bound**
(`\ref{cor:tst-exp-poly-ssup-and-origin}`).
Without any sign restriction on `(lam ⟨0, hn⟩).re`, `sSup_{t ∈ [a, a + d]} ‖f(t)‖` dominates
`turanExpSharpConst a d n * min(exp((lam 0).re * a), exp((lam 0).re * (a + d)))` times
`minInitialPartialSum hn b`. -/
theorem sSup_norm_complexExpPoly_ge_min_exp_sharp {n : ℕ} (hn : 0 < n) (lam b : Fin n → ℂ)
    (hanti : Antitone (fun j => (lam j).re)) (a d : ℝ) (ha : 0 ≤ a) (hd : 0 < d) :
    2 * (d / (8 * Real.exp 1 * (a + 2 * d))) ^ n *
        min (Real.exp ((lam ⟨0, hn⟩).re * a)) (Real.exp ((lam ⟨0, hn⟩).re * (a + d))) *
        minInitialPartialSum hn b ≤
      sSup ((fun t : ℝ => ‖complexExpPoly lam b t‖) '' Set.Icc a (a + d)) := by
  obtain ⟨t, ht, hsharp⟩ := turan_second_exp_poly_sharp hn lam b hanti a d ha hd
  have hexp := min_endpoint_exp_le (lam ⟨0, hn⟩).re ht
  have hc_pos : 0 < 2 * (d / (8 * Real.exp 1 * (a + 2 * d))) ^ n := by
    rw [← turanExpSharpConst_def]
    exact turanExpSharpConst_pos ha hd n
  have hstep := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexp hc_pos.le) (minInitialPartialSum_nonneg hn b)
  exact (hstep.trans hsharp).trans (norm_complexExpPoly_le_sSup_Icc lam b ht)

/-- Compact-interval `sSup` lower bound when `0 ≤ (lam ⟨0, hn⟩).re` (`8 * e` form)
(`\ref{cor:tst-exp-poly-ssup-and-origin}`). -/
theorem sSup_norm_complexExpPoly_ge_sharp {n : ℕ} (hn : 0 < n) (lam b : Fin n → ℂ)
    (hanti : Antitone (fun j => (lam j).re)) (hre0 : 0 ≤ (lam ⟨0, hn⟩).re)
    (a d : ℝ) (ha : 0 ≤ a) (hd : 0 < d) :
    2 * (d / (8 * Real.exp 1 * (a + 2 * d))) ^ n *
        Real.exp ((lam ⟨0, hn⟩).re * a) *
        minInitialPartialSum hn b ≤
      sSup ((fun t : ℝ => ‖complexExpPoly lam b t‖) '' Set.Icc a (a + d)) := by
  have hmin_eq :
      min (Real.exp ((lam ⟨0, hn⟩).re * a)) (Real.exp ((lam ⟨0, hn⟩).re * (a + d))) =
        Real.exp ((lam ⟨0, hn⟩).re * a) :=
    min_eq_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hre0))
  rw [← hmin_eq]
  exact sSup_norm_complexExpPoly_ge_min_exp_sharp hn lam b hanti a d ha hd

/-- Classical `16 * e` `(a + d)` compact-interval `sSup` lower bound when `0 ≤ (lam ⟨0, hn⟩).re`
(`\ref{cor:tst-exp-poly-ssup-and-origin}`). -/
theorem sSup_norm_complexExpPoly_ge {n : ℕ} (hn : 0 < n) (lam b : Fin n → ℂ)
    (hanti : Antitone (fun j => (lam j).re)) (hre0 : 0 ≤ (lam ⟨0, hn⟩).re)
    (a d : ℝ) (ha : 0 ≤ a) (hd : 0 < d) :
    2 * (d / (16 * Real.exp 1 * (a + d))) ^ n *
        Real.exp ((lam ⟨0, hn⟩).re * a) *
        minInitialPartialSum hn b ≤
      sSup ((fun t : ℝ => ‖complexExpPoly lam b t‖) '' Set.Icc a (a + d)) := by
  have hsharp := sSup_norm_complexExpPoly_ge_sharp hn lam b hanti hre0 a d ha hd
  have hnn : 0 ≤ Real.exp ((lam ⟨0, hn⟩).re * a) * minInitialPartialSum hn b :=
    mul_nonneg (Real.exp_pos _).le (minInitialPartialSum_nonneg hn b)
  have hstep := mul_le_mul_of_nonneg_right (exp_const_raw_le_sharp ha hd n) hnn
  linarith

/-- **Scale-Free Origin-Interval Localization (`[0, d]`)**
(`\ref{cor:tst-exp-poly-ssup-and-origin}`).
On `[0, d]` (`0 < d`), `d / (0 + 2 * d) = 1 / 2` is independent of `d`, yielding `t ∈ [0, d]`
with `2 * (1 / (16 * e)) ^ n * exp ((lam 0).re * t) * minInitialPartialSum ≤ ‖f(t)‖`. -/
theorem turan_second_exp_poly_origin_scale_free {n : ℕ} (hn : 0 < n) (lam b : Fin n → ℂ)
    (hanti : Antitone (fun j => (lam j).re)) (d : ℝ) (hd : 0 < d) :
    ∃ t ∈ Set.Icc 0 d,
      2 * (1 / (16 * Real.exp 1)) ^ n *
          Real.exp ((lam ⟨0, hn⟩).re * t) *
          minInitialPartialSum hn b ≤
        ‖complexExpPoly lam b t‖ := by
  obtain ⟨t, ht, hbound⟩ := turan_second_exp_poly_sharp_const hn lam b hanti 0 d le_rfl hd
  rw [zero_add] at ht
  rw [turanExpSharpConst_zero_left hd n] at hbound
  exact ⟨t, ht, hbound⟩

/-- **Anchored Exponential-Polynomial Localization Relative to `t₀ ≤ a` (`8 * e` Form)**
(`\ref{thm:tst-exp-poly-anchored}`).
For `t₀ ≤ a`, `0 < d`, and `Antitone (fun j => (lam j).re)`, absorbing `exp (lam j * t₀)` into
the weights yields `t ∈ Set.Icc a (a + d)` attaining the `(a - t₀ + 2 * d)` Turán lower bound. -/
theorem turan_second_exp_poly_anchored_sharp {n : ℕ} (hn : 0 < n) (lam b : Fin n → ℂ)
    (hanti : Antitone (fun j => (lam j).re)) (t₀ a d : ℝ) (ht₀ : t₀ ≤ a) (hd : 0 < d) :
    ∃ t ∈ Set.Icc a (a + d),
      2 * (d / (8 * Real.exp 1 * (a - t₀ + 2 * d))) ^ n *
          Real.exp ((lam ⟨0, hn⟩).re * (t - t₀)) *
          minInitialPartialSum hn (fun j => b j * Complex.exp (lam j * (t₀ : ℂ))) ≤
        ‖complexExpPoly lam b t‖ := by
  let b₀ : Fin n → ℂ := fun j => b j * Complex.exp (lam j * (t₀ : ℂ))
  obtain ⟨s, hs, hsharp⟩ :=
    turan_second_exp_poly_sharp hn lam b₀ hanti (a - t₀) d (sub_nonneg.mpr ht₀) hd
  refine ⟨t₀ + s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
  have hsub : t₀ + s - t₀ = s := by ring
  rw [hsub, complexExpPoly_time_shift]
  exact hsharp

/-- Classical `16 * e` `(a - t₀ + d)` anchored exponential-polynomial localization relative to
`t₀ ≤ a` (`\ref{thm:tst-exp-poly-anchored}`). -/
theorem turan_second_exp_poly_anchored {n : ℕ} (hn : 0 < n) (lam b : Fin n → ℂ)
    (hanti : Antitone (fun j => (lam j).re)) (t₀ a d : ℝ) (ht₀ : t₀ ≤ a) (hd : 0 < d) :
    ∃ t ∈ Set.Icc a (a + d),
      2 * (d / (16 * Real.exp 1 * (a - t₀ + d))) ^ n *
          Real.exp ((lam ⟨0, hn⟩).re * (t - t₀)) *
          minInitialPartialSum hn (fun j => b j * Complex.exp (lam j * (t₀ : ℂ))) ≤
        ‖complexExpPoly lam b t‖ := by
  let b₀ : Fin n → ℂ := fun j => b j * Complex.exp (lam j * (t₀ : ℂ))
  obtain ⟨s, hs, hbound⟩ :=
    turan_second_exp_poly hn lam b₀ hanti (a - t₀) d (sub_nonneg.mpr ht₀) hd
  refine ⟨t₀ + s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
  have hsub : t₀ + s - t₀ = s := by ring
  rw [hsub, complexExpPoly_time_shift]
  exact hbound

/-- Compact-interval `sSup` anchored localization relative to `t₀ ≤ a`
(`\ref{thm:tst-exp-poly-anchored}`). -/
theorem sSup_norm_complexExpPoly_anchored_ge_sharp {n : ℕ} (hn : 0 < n) (lam b : Fin n → ℂ)
    (hanti : Antitone (fun j => (lam j).re)) (t₀ a d : ℝ) (ht₀ : t₀ ≤ a) (hd : 0 < d) :
    2 * (d / (8 * Real.exp 1 * (a - t₀ + 2 * d))) ^ n *
        min (Real.exp ((lam ⟨0, hn⟩).re * (a - t₀)))
          (Real.exp ((lam ⟨0, hn⟩).re * (a - t₀ + d))) *
        minInitialPartialSum hn (fun j => b j * Complex.exp (lam j * (t₀ : ℂ))) ≤
      sSup ((fun t : ℝ => ‖complexExpPoly lam b t‖) '' Set.Icc a (a + d)) := by
  let b₀ : Fin n → ℂ := fun j => b j * Complex.exp (lam j * (t₀ : ℂ))
  have hshift :=
    sSup_norm_complexExpPoly_ge_min_exp_sharp hn lam b₀ hanti (a - t₀) d (sub_nonneg.mpr ht₀) hd
  have hts := sSup_norm_complexExpPoly_time_shift lam b t₀ (a - t₀) d
  have h1 : t₀ + (a - t₀) = a := by ring
  rw [h1] at hts
  rw [hts]
  exact hshift

/-- **Purely Oscillatory Exponential-Polynomial Localization (`8 * e` Form)**
(`\ref{cor:tst-exp-poly-oscillatory-and-unit}`).
When `(lam j).re = 0` for all `j`, no frequency-ordering hypothesis is needed and some
`t ∈ Set.Icc a (a + d)` satisfies
`2 * (d / (8 * e * (a + 2 * d))) ^ n * minInitialPartialSum hn b ≤ ‖complexExpPoly lam b t‖`. -/
theorem turan_second_exp_poly_pure_oscillatory_sharp {n : ℕ} (hn : 0 < n) (lam b : Fin n → ℂ)
    (hre : ∀ j : Fin n, (lam j).re = 0) (a d : ℝ) (ha : 0 ≤ a) (hd : 0 < d) :
    ∃ t ∈ Set.Icc a (a + d),
      2 * (d / (8 * Real.exp 1 * (a + 2 * d))) ^ n * minInitialPartialSum hn b ≤
        ‖complexExpPoly lam b t‖ := by
  have hanti : Antitone (fun j : Fin n => (lam j).re) := fun i j _ => by
    dsimp only
    rw [hre i, hre j]
  obtain ⟨t, ht, hsharp⟩ := turan_second_exp_poly_sharp hn lam b hanti a d ha hd
  rw [hre ⟨0, hn⟩, zero_mul, Real.exp_zero, mul_one] at hsharp
  exact ⟨t, ht, hsharp⟩

/-- Classical `16 * e` `(a + d)` purely oscillatory exponential-polynomial localization
(`\ref{cor:tst-exp-poly-oscillatory-and-unit}`). -/
theorem turan_second_exp_poly_pure_oscillatory {n : ℕ} (hn : 0 < n) (lam b : Fin n → ℂ)
    (hre : ∀ j : Fin n, (lam j).re = 0) (a d : ℝ) (ha : 0 ≤ a) (hd : 0 < d) :
    ∃ t ∈ Set.Icc a (a + d),
      2 * (d / (16 * Real.exp 1 * (a + d))) ^ n * minInitialPartialSum hn b ≤
        ‖complexExpPoly lam b t‖ := by
  have hanti : Antitone (fun j : Fin n => (lam j).re) := fun i j _ => by
    dsimp only
    rw [hre i, hre j]
  obtain ⟨t, ht, hbound⟩ := turan_second_exp_poly hn lam b hanti a d ha hd
  rw [hre ⟨0, hn⟩, zero_mul, Real.exp_zero, mul_one] at hbound
  exact ⟨t, ht, hbound⟩

/-- Compact-interval `sSup` bound for purely oscillatory exponential polynomials
(`\ref{cor:tst-exp-poly-oscillatory-and-unit}`). -/
theorem sSup_norm_complexExpPoly_pure_oscillatory_ge {n : ℕ} (hn : 0 < n) (lam b : Fin n → ℂ)
    (hre : ∀ j : Fin n, (lam j).re = 0) (a d : ℝ) (ha : 0 ≤ a) (hd : 0 < d) :
    2 * (d / (8 * Real.exp 1 * (a + 2 * d))) ^ n * minInitialPartialSum hn b ≤
      sSup ((fun t : ℝ => ‖complexExpPoly lam b t‖) '' Set.Icc a (a + d)) := by
  obtain ⟨t, ht, hsharp⟩ := turan_second_exp_poly_pure_oscillatory_sharp hn lam b hre a d ha hd
  exact hsharp.trans (norm_complexExpPoly_le_sSup_Icc lam b ht)

/-- Arbitrary-order continuous-time localization via `freqReSortPerm lam`
(`\ref{cor:tst-exp-poly-oscillatory-and-unit}`). -/
theorem turan_second_exp_poly_unordered_perm {n : ℕ} (hn : 0 < n) (lam b : Fin n → ℂ)
    (a d : ℝ) (ha : 0 ≤ a) (hd : 0 < d) :
    ∃ t ∈ Set.Icc a (a + d),
      2 * (d / (8 * Real.exp 1 * (a + 2 * d))) ^ n *
          Real.exp (maxFreqRe hn lam * t) *
          minInitialPartialSum hn (b ∘ freqReSortPerm lam) ≤
        ‖complexExpPoly lam b t‖ := by
  let σ : Equiv.Perm (Fin n) := freqReSortPerm lam
  obtain ⟨t, ht, hsharp⟩ :=
    turan_second_exp_poly_sharp hn (lam ∘ σ) (b ∘ σ)
      (antitone_re_comp_freqReSortPerm lam) a d ha hd
  dsimp only [σ] at hsharp
  rw [Function.comp_apply, re_comp_freqReSortPerm_zero hn lam, complexExpPoly_perm] at hsharp
  exact ⟨t, ht, hsharp⟩

/-- **Uniform Single-Time Lower Bound for Unit-Amplitude Exponential Sums**
(`\ref{cor:tst-exp-poly-oscillatory-and-unit}`).
For *any* unordered `lam : Fin n → ℂ` (`0 < n`), `0 ≤ a`, and `0 < d`, a single
`t ∈ Set.Icc a (a + d)` simultaneously dominates `exp ((lam j₀).re * t)` for every `j₀`. -/
theorem turan_second_exp_sum_uniform_sharp {n : ℕ} (hn : 0 < n) (lam : Fin n → ℂ)
    (a d : ℝ) (ha : 0 ≤ a) (hd : 0 < d) :
    ∃ t ∈ Set.Icc a (a + d), ∀ j₀ : Fin n,
      2 * (d / (8 * Real.exp 1 * (a + 2 * d))) ^ n * Real.exp ((lam j₀).re * t) ≤
        ‖∑ j : Fin n, Complex.exp (lam j * (t : ℂ))‖ := by
  obtain ⟨t, ht, hsharp⟩ :=
    turan_second_exp_poly_unordered_perm hn lam (fun _ => (1 : ℂ)) a d ha hd
  have hcomp : ((fun _ : Fin n => (1 : ℂ)) ∘ freqReSortPerm lam) = fun _ : Fin n => (1 : ℂ) :=
    rfl
  rw [hcomp, minInitialPartialSum_const_one hn, mul_one, complexExpPoly_def] at hsharp
  have hsum_eq :
      (∑ j : Fin n, (1 : ℂ) * Complex.exp (lam j * (t : ℂ))) =
        ∑ j : Fin n, Complex.exp (lam j * (t : ℂ)) :=
    Finset.sum_congr rfl fun _ _ => one_mul _
  rw [hsum_eq] at hsharp
  refine ⟨t, ht, fun j₀ => ?_⟩
  have hre_le : (lam j₀).re ≤ maxFreqRe hn lam := by
    rw [maxFreqRe_def]
    exact Finset.le_sup' (fun j => (lam j).re) (Finset.mem_univ j₀)
  have hexp_le : Real.exp ((lam j₀).re * t) ≤ Real.exp (maxFreqRe hn lam * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hre_le (ha.trans ht.1))
  have hc_pos : 0 < 2 * (d / (8 * Real.exp 1 * (a + 2 * d))) ^ n := by
    rw [← turanExpSharpConst_def]
    exact turanExpSharpConst_pos ha hd n
  exact (mul_le_mul_of_nonneg_left hexp_le hc_pos.le).trans hsharp

/-- **Permutation-Free Unit-Amplitude Exponential-Sum Localization (`8 * e` Form)**
(`\ref{cor:tst-exp-poly-oscillatory-and-unit}`).
For *any* unordered `lam : Fin n → ℂ`, `0 ≤ a`, `0 < d`, and `j₀ : Fin n`, there exists
`t ∈ Set.Icc a (a + d)` such that
`2 * (d / (8 * e * (a + 2 * d))) ^ n * exp ((lam j₀).re * t) ≤ ‖∑ j, exp (lam j * t)‖`. -/
theorem turan_second_exp_sum_unordered_sharp {n : ℕ} (lam : Fin n → ℂ)
    (a d : ℝ) (ha : 0 ≤ a) (hd : 0 < d) (j₀ : Fin n) :
    ∃ t ∈ Set.Icc a (a + d),
      2 * (d / (8 * Real.exp 1 * (a + 2 * d))) ^ n * Real.exp ((lam j₀).re * t) ≤
        ‖∑ j : Fin n, Complex.exp (lam j * (t : ℂ))‖ := by
  obtain ⟨t, ht, hunif⟩ :=
    turan_second_exp_sum_uniform_sharp (Nat.zero_lt_of_lt j₀.isLt) lam a d ha hd
  exact ⟨t, ht, hunif j₀⟩

/-- Classical `16 * e` `(a + d)` permutation-free unit-amplitude exponential-sum localization
(`\ref{cor:tst-exp-poly-oscillatory-and-unit}`). -/
theorem turan_second_exp_sum_unordered {n : ℕ} (lam : Fin n → ℂ)
    (a d : ℝ) (ha : 0 ≤ a) (hd : 0 < d) (j₀ : Fin n) :
    ∃ t ∈ Set.Icc a (a + d),
      2 * (d / (16 * Real.exp 1 * (a + d))) ^ n * Real.exp ((lam j₀).re * t) ≤
        ‖∑ j : Fin n, Complex.exp (lam j * (t : ℂ))‖ := by
  obtain ⟨t, ht, hsharp⟩ := turan_second_exp_sum_unordered_sharp lam a d ha hd j₀
  have hstep :=
    mul_le_mul_of_nonneg_right (exp_const_raw_le_sharp ha hd n) (Real.exp_pos ((lam j₀).re * t)).le
  exact ⟨t, ht, hstep.trans hsharp⟩

/-! ### 4. Concrete Classical Witnesses and End-to-End Sharpness Synthesis -/

/-- Concrete `n = 1` witness (`z = ![1]`, `b = ![1]`) inhabiting all hypotheses of
`turan_second_unit_ordered_sharp` for every shift `m : ℕ` (`\ref{ex:tst-concrete-witnesses}`). -/
theorem turan_second_witness_fin_one (m : ℕ) :
    let z : Fin 1 → ℂ := ![(1 : ℂ)]
    let b : Fin 1 → ℂ := ![(1 : ℂ)]
    ‖z ⟨0, Nat.one_pos⟩‖ = 1 ∧
      Antitone (fun j => ‖z j‖) ∧
      minInitialPartialSum Nat.one_pos b = 1 ∧
      ‖TuranFirst.turanPowerSum z b (m + 1)‖ = 1 ∧
      turanSecondSharpConst m 1 ≤ ‖TuranFirst.turanPowerSum z b (m + 1)‖ := by
  dsimp only
  have hz0 : ‖(![(1 : ℂ)] : Fin 1 → ℂ) ⟨0, Nat.one_pos⟩‖ = 1 := by simp
  have hanti : Antitone (fun j : Fin 1 => ‖(![(1 : ℂ)] : Fin 1 → ℂ) j‖) := by
    intro i j _
    fin_cases i
    fin_cases j
    exact le_rfl
  have hmin : minInitialPartialSum Nat.one_pos ![(1 : ℂ)] = 1 :=
    minInitialPartialSum_const_one Nat.one_pos
  have hps : ‖TuranFirst.turanPowerSum ![(1 : ℂ)] ![(1 : ℂ)] (m + 1)‖ = 1 := by
    rw [TuranFirst.turanPowerSum_fin_one]
    simp
  obtain ⟨ν, hν, hbound⟩ :=
    turan_second_unit_ordered_sharp_const Nat.one_pos ![(1 : ℂ)] ![(1 : ℂ)] m hz0 hanti
  have hν_eq : ν = m + 1 := by
    rw [Finset.mem_Icc] at hν
    omega
  rw [hmin, mul_one, hν_eq] at hbound
  exact ⟨hz0, hanti, hmin, hps, hbound⟩

/-- Concrete `n = 2` witness (`z = ![1, 0]`, `b = ![2, -1]`) where Turán's First Main Theorem
hypothesis `∀ j, 1 ≤ ‖z j‖` fails at `z 1 = 0` while Turán's Second Main Theorem succeeds
(`\ref{ex:tst-concrete-witnesses}`). -/
theorem turan_second_witness_fin_two_zero_node (m : ℕ) :
    let z : Fin 2 → ℂ := ![(1 : ℂ), 0]
    let b : Fin 2 → ℂ := ![(2 : ℂ), -1]
    ‖z ⟨0, Nat.two_pos⟩‖ = 1 ∧
      Antitone (fun j => ‖z j‖) ∧
      ¬ (∀ j : Fin 2, 1 ≤ ‖z j‖) ∧
      minInitialPartialSum Nat.two_pos b = 1 ∧
      ∃ ν ∈ Finset.Icc (m + 1) (m + 2),
        0 < turanSecondSharpConst m 2 ∧
        turanSecondSharpConst m 2 ≤ ‖TuranFirst.turanPowerSum z b ν‖ := by
  dsimp only
  have hz0 : ‖(![(1 : ℂ), 0] : Fin 2 → ℂ) ⟨0, Nat.two_pos⟩‖ = 1 := by simp
  have hanti : Antitone (fun j : Fin 2 => ‖(![(1 : ℂ), 0] : Fin 2 → ℂ) j‖) := by
    intro i j hij
    fin_cases i
    · fin_cases j
      · norm_num
      · norm_num
    · fin_cases j
      · exact absurd hij (by decide)
      · norm_num
  obtain ⟨_, hnot_first, hmin, _⟩ := second_beats_first_at_zero_node
  obtain ⟨ν, hν, hbound⟩ :=
    turan_second_unit_ordered_sharp_const Nat.two_pos ![(1 : ℂ), 0] ![(2 : ℂ), -1] m hz0 hanti
  rw [hmin, mul_one] at hbound
  exact ⟨hz0, hanti, hnot_first, hmin, ν, hν, turanSecondSharpConst_pos m Nat.two_pos, hbound⟩

/-- Three-regime node norms `1 ≥ 1 / 2 ≥ 0` on `Fin 3`. -/
private lemma antitone_norm_fin_three_mixed :
    Antitone (fun j : Fin 3 => ‖(![(1 : ℂ), (1 / 2 : ℂ), 0] : Fin 3 → ℂ) j‖) := by
  intro i j hij
  fin_cases i
  · fin_cases j
    · norm_num
    · norm_num
    · norm_num
  · fin_cases j
    · exact absurd hij (by decide)
    · norm_num
    · norm_num
  · fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · norm_num

/-- Concrete `n = 3` multi-regime witness (`z = ![1, 1 / 2, 0]`, `b = ![3, -1, -1]`) combining a
unit node, an interior sub-unit node, and a zero node (`\ref{ex:tst-concrete-witnesses}`). -/
theorem turan_second_witness_fin_three_mixed (m : ℕ) :
    let z : Fin 3 → ℂ := ![(1 : ℂ), (1 / 2 : ℂ), 0]
    let b : Fin 3 → ℂ := ![(3 : ℂ), -1, -1]
    ‖z ⟨0, by decide⟩‖ = 1 ∧
      Antitone (fun j => ‖z j‖) ∧
      ¬ (∀ j : Fin 3, 1 ≤ ‖z j‖) ∧
      minInitialPartialSum (by decide : 0 < 3) b = 1 ∧
      ∃ ν ∈ Finset.Icc (m + 1) (m + 3),
        0 < turanSecondSharpConst m 3 ∧
        turanSecondSharpConst m 3 ≤ ‖TuranFirst.turanPowerSum z b ν‖ := by
  dsimp only
  let z : Fin 3 → ℂ := ![(1 : ℂ), (1 / 2 : ℂ), 0]
  let b : Fin 3 → ℂ := ![(3 : ℂ), -1, -1]
  have hn3 : 0 < 3 := by decide
  have hz0 : ‖z ⟨0, hn3⟩‖ = 1 := by simp [z]
  have hnot_first : ¬ (∀ j : Fin 3, 1 ≤ ‖z j‖) := by
    intro hall
    have h2 := hall 2
    simp [z] at h2
    linarith
  have hS1 : initialPartialSum b 1 = 3 := initialPartialSum_one hn3 b
  have hS2 : initialPartialSum b 2 = 2 := by
    rw [initialPartialSum_succ b (by decide : 1 < 3), hS1]
    norm_num [b]
  have hS3 : initialPartialSum b 3 = 1 := by
    rw [initialPartialSum_succ b (by decide : 2 < 3), hS2]
    norm_num [b]
  have hmin : minInitialPartialSum hn3 b = 1 := by
    apply le_antisymm
    · have hle := minInitialPartialSum_le hn3 b (by decide : 1 ≤ 3) le_rfl
      rwa [hS3, norm_one] at hle
    · rw [le_minInitialPartialSum_iff]
      intro k hk
      rw [Finset.mem_Icc] at hk
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
      · rw [hS1]
        norm_num
      · rw [hS2]
        norm_num
      · rw [hS3, norm_one]
  obtain ⟨ν, hν, hbound⟩ :=
    turan_second_unit_ordered_sharp_const hn3 z b m hz0 antitone_norm_fin_three_mixed
  rw [hmin, mul_one] at hbound
  exact ⟨hz0, antitone_norm_fin_three_mixed, hnot_first, hmin,
    ν, hν, turanSecondSharpConst_pos m hn3, hbound⟩

/-- Concrete continuous-time mixed-damping witness (`lam = ![I, -1]`, `b = ![2, -1]`) on
`[a, a + d]` (`0 ≤ a`, `0 < d`): the damped mode `e^{-t}` violates `∀ j, 0 ≤ (lam j).re` yet
Turán's Second Localization Theorem applies (`\ref{ex:tst-concrete-witnesses}`). -/
theorem turan_second_exp_witness_mixed_damping (a d : ℝ) (ha : 0 ≤ a) (hd : 0 < d) :
    let lam : Fin 2 → ℂ := ![Complex.I, -1]
    let b : Fin 2 → ℂ := ![(2 : ℂ), -1]
    Antitone (fun j => (lam j).re) ∧
      ¬ (∀ j : Fin 2, 0 ≤ (lam j).re) ∧
      minInitialPartialSum Nat.two_pos b = 1 ∧
      ∃ t ∈ Set.Icc a (a + d),
        0 < turanExpSharpConst a d 2 ∧
        turanExpSharpConst a d 2 ≤ ‖complexExpPoly lam b t‖ := by
  dsimp only
  let lam : Fin 2 → ℂ := ![Complex.I, -1]
  let b : Fin 2 → ℂ := ![(2 : ℂ), -1]
  have hanti : Antitone (fun j : Fin 2 => (lam j).re) := by
    intro i j hij
    fin_cases i
    · fin_cases j
      · simp [lam]
      · simp [lam]
    · fin_cases j
      · exact absurd hij (by decide)
      · simp [lam]
  have hnot_nn : ¬ (∀ j : Fin 2, 0 ≤ (lam j).re) := by
    intro hall
    have h1 := hall 1
    simp [lam] at h1
    linarith
  have hmin : minInitialPartialSum Nat.two_pos b = 1 := second_beats_first_at_zero_node.2.2.1
  obtain ⟨t, ht, hbound⟩ := turan_second_exp_poly_sharp_const Nat.two_pos lam b hanti a d ha hd
  have hre0 : (lam ⟨0, Nat.two_pos⟩).re = 0 := by simp [lam]
  rw [hre0, zero_mul, Real.exp_zero, mul_one, hmin, mul_one] at hbound
  exact ⟨hanti, hnot_nn, hmin, t, ht, turanExpSharpConst_pos ha hd 2, hbound⟩

/-- **End-to-End Discrete Sharpness Synthesis** (`\ref{thm:tst-coalescing-sharpness-synthesis}`).
Packages the three structural pillars for `2 ≤ n`:
1. **Window-length `n` optimality**: primitive `n`-th roots of unity with `b = 1` vanish across
   every `(n - 1)`-element block `Finset.Icc (m * n + 1) (m * n + (n - 1))`;
2. **`minInitialPartialSum` necessity**: no positive constant `C > 0` can replace
   `minInitialPartialSum` by `‖b 0‖`, even for two strictly positive ordered moduli;
3. **Unconditional Second Main Theorem**: over `[m + 1, m + n]`,
   `turanSecondSharpConst m n * minInitialPartialSum` bounds the maximum power sum below. -/
theorem turan_second_discrete_sharpness_synthesis {n : ℕ} (hn2 : 2 ≤ n) (m : ℕ) :
    let hn : 0 < n := Nat.zero_lt_of_lt hn2
    (∀ ζ : ℂ, ζ ^ n = 1 → (∀ r ∈ Finset.Icc 1 (n - 1), ζ ^ r ≠ 1) →
      ∀ ν ∈ Finset.Icc (m * n + 1) (m * n + (n - 1)),
        TuranFirst.turanPowerSum (fun j : Fin n => ζ ^ (j : ℕ)) (fun _ => 1) ν = 0) ∧
    (¬ ∃ C : ℝ, 0 < C ∧
      ∀ z b : Fin 2 → ℂ, ‖z 0‖ = 1 → ‖z 1‖ ≤ ‖z 0‖ → 0 < ‖z 1‖ →
        ∃ ν ∈ Finset.Icc (m + 1) (m + 2),
          C * ‖b 0‖ ≤ ‖∑ j : Fin 2, b j * (z j) ^ ν‖) ∧
    (∀ z b : Fin n → ℂ, ‖z ⟨0, hn⟩‖ = 1 → Antitone (fun j => ‖z j‖) →
      ∃ ν ∈ Finset.Icc (m + 1) (m + n),
        turanSecondSharpConst m n * minInitialPartialSum hn b ≤
          ‖TuranFirst.turanPowerSum z b ν‖) := by
  dsimp only
  refine ⟨?_, not_exists_pos_const_leading_coeff_lower_bound m, ?_⟩
  · intro ζ hζn hprim ν hν
    exact TuranFirst.turanPowerSum_roots_of_unity_short_window_zero ζ hζn hprim m hν
  · intro z b hz0 hanti
    exact turan_second_unit_ordered_sharp_const (Nat.zero_lt_of_lt hn2) z b m hz0 hanti

/-- **Continuous-Time Coalescing-Frequency Sharpness**
(`\ref{thm:tst-coalescing-sharpness-synthesis}`).
On `[0, d]` (`0 < d`), no constant `C > 0` can bound `sup_{t ∈ [0, d]} ‖f(t)‖` below by
`C * ‖b 0‖` across strictly ordered frequencies `(lam 0).re = 0 > (lam 1).re`: as `δ → 0⁺`,
`1 - e^{-δ t}` satisfies `‖b 0‖ = 1` yet converges uniformly to `0` on `[0, d]`. -/
theorem not_exists_pos_const_leading_coeff_exp_lower_bound {d : ℝ} (hd : 0 < d) :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ lam b : Fin 2 → ℂ, (lam 0).re = 0 → (lam 1).re < 0 →
        ∃ t ∈ Set.Icc 0 d, C * ‖b 0‖ ≤ ‖complexExpPoly lam b t‖ := by
  rintro ⟨C, hC_pos, huniv⟩
  have hd1_pos : 0 < d + 1 := by linarith
  let δ : ℝ := C / (2 * (d + 1))
  have hδ_pos : 0 < δ := div_pos hC_pos (mul_pos zero_lt_two hd1_pos)
  let lam : Fin 2 → ℂ := ![0, ((-δ : ℝ) : ℂ)]
  let b : Fin 2 → ℂ := ![(1 : ℂ), -1]
  have hre0 : (lam 0).re = 0 := by simp [lam]
  have hre1 : (lam 1).re < 0 := by
    simp only [lam, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_re]
    linarith
  obtain ⟨t, ht, hge⟩ := huniv lam b hre0 hre1
  have hb0 : ‖b 0‖ = 1 := by simp [b]
  rw [hb0, mul_one] at hge
  have heval : complexExpPoly lam b t = ((1 - Real.exp (-δ * t) : ℝ) : ℂ) := by
    rw [complexExpPoly_def, Fin.sum_univ_two]
    simp only [lam, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_mul, Complex.exp_zero, mul_one, neg_one_mul, ← sub_eq_add_neg]
    have hmul : ((-δ : ℝ) : ℂ) * (t : ℂ) = ((-δ * t : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hmul, ← Complex.ofReal_exp]
    push_cast
    rfl
  have hexp_le_one : Real.exp (-δ * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [ht.1, hδ_pos])
  have hnorm_eq : ‖complexExpPoly lam b t‖ = 1 - Real.exp (-δ * t) := by
    rw [heval, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hexp_le_one)]
  have h1_sub_le : 1 - Real.exp (-δ * t) ≤ δ * t := by
    linarith [Real.add_one_le_exp (-δ * t)]
  have hδt_lt : δ * t < C := by
    have htd : δ * t ≤ δ * d := mul_le_mul_of_nonneg_left ht.2 hδ_pos.le
    have hdd1 : δ * d < δ * (d + 1) := mul_lt_mul_of_pos_left (by linarith) hδ_pos
    have hsimp : δ * (d + 1) = C / 2 := by
      dsimp only [δ]
      field_simp [hd1_pos.ne']
    linarith
  rw [hnorm_eq] at hge
  linarith

/-- For `2 ≤ n`, `minInitialPartialSum` of `binomialOscCoeff n` vanishes because its full prefix
sum equals `(e^0 - 1) ^ (n - 1) = 0`, reconciling `short_interval_order_sharpness` on `[0, d]`
with `turan_second_exp_poly_origin_scale_free`
(`\ref{thm:tst-short-interval-sharpness-synthesis}`). -/
theorem minInitialPartialSum_binomialOscCoeff_eq_zero {n : ℕ} (hn2 : 2 ≤ n) :
    minInitialPartialSum (Nat.zero_lt_of_lt hn2) (binomialOscCoeff n) = 0 := by
  have hn : 0 < n := Nat.zero_lt_of_lt hn2
  apply le_antisymm
  · have hle := minInitialPartialSum_le_norm_sum hn (binomialOscCoeff n)
    rw [← complexExpPoly_zero_time (binomialOscFreq n) (binomialOscCoeff n),
      complexExpPoly_binomialOsc hn 0] at hle
    have hsub1 : n - 1 ≠ 0 := by omega
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self,
      zero_pow hsub1, norm_zero] at hle
    exact hle
  · exact minInitialPartialSum_nonneg hn (binomialOscCoeff n)

/-- **End-to-End Short-Interval `d ^ (n - 1)` Sharpness Synthesis**
(`\ref{thm:tst-short-interval-sharpness-synthesis}`).
For every `0 < n` and `0 < d`, `(e^{i t} - 1) ^ (n - 1)` attains modulus `2 ^ (n - 1)` at anchor
`t₀ = -π` yet has supremum at most `d ^ (n - 1)` on `[0, d]`, while anchored Turán localization
at `t₀ = -π` guarantees polynomial-in-`d` lower bounds for every ordered frequency family. -/
theorem turan_second_exp_short_interval_sharpness_synthesis {n : ℕ} (hn : 0 < n)
    {d : ℝ} (hd : 0 < d) :
    Function.Injective (binomialOscFreq n) ∧
      (∀ j : Fin n, (binomialOscFreq n j).re = 0) ∧
      ‖complexExpPoly (binomialOscFreq n) (binomialOscCoeff n) (-Real.pi)‖ =
        (2 : ℝ) ^ (n - 1) ∧
      sSup ((fun t : ℝ =>
        ‖complexExpPoly (binomialOscFreq n) (binomialOscCoeff n) t‖) '' Set.Icc 0 d) ≤
          d ^ (n - 1) ∧
      ∀ lam b : Fin n → ℂ, Antitone (fun j => (lam j).re) →
        ∃ t ∈ Set.Icc 0 d,
          2 * (d / (8 * Real.exp 1 * (Real.pi + 2 * d))) ^ n *
              Real.exp ((lam ⟨0, hn⟩).re * (t + Real.pi)) *
              minInitialPartialSum hn
                (fun j => b j * Complex.exp (lam j * ((-Real.pi : ℝ) : ℂ))) ≤
            ‖complexExpPoly lam b t‖ := by
  obtain ⟨hinj, hneg_pi, _, _, hssup⟩ := short_interval_order_sharpness hn hd
  refine ⟨hinj, re_binomialOscFreq n, hneg_pi, hssup, fun lam b hanti => ?_⟩
  have ht0 : -Real.pi ≤ (0 : ℝ) := by linarith [Real.pi_pos]
  obtain ⟨t, ht, hanch⟩ :=
    turan_second_exp_poly_anchored_sharp hn lam b hanti (-Real.pi) 0 d ht0 hd
  rw [zero_add] at ht
  have hlen : (0 : ℝ) - -Real.pi + 2 * d = Real.pi + 2 * d := by ring
  have hshift : t - -Real.pi = t + Real.pi := by ring
  rw [hlen, hshift] at hanch
  exact ⟨t, ht, hanch⟩

end TuranSecond
