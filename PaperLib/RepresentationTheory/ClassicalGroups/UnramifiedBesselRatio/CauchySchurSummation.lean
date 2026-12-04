module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cauchy–Schur–Littlewood and Macdonald Spherical Rational Summation Identities

In the unramified local Gan–Gross–Prasad (GGP) program and the Casselman–Shalika / Macdonald theory
of spherical Whittaker and matrix-coefficient integrals (Macdonald, *Symmetric Functions and Hall
Polynomials*, Ch. I §4; Sakellaridis–Venkatesh; R. N. Harris 2014, *Int. Math. Res. Not.* 2014,
303–389, §2.4 Proposition 2.11; Y. Liu 2016, *J. Reine Angew. Math.* 717, 133–194, §2.2
Theorem 2.10), unramified local period integrals reduce along Cartan / Iwasawa decompositions to
power series over dominant coroot cones whose coefficients are Schur values and Macdonald spherical
matrix coefficients. Evaluating these infinite series (`HasSum` / `tsum`) in closed rational form
produces the exact unramified local Euler-factor ratios.

1. **Multivariate Complete-Homogeneous Cauchy Kernel (`GL_1 × GL_n`)**: `completeHomogEval` and
   `completeHomogReal`, scaling homogeneity, real nonnegativity, `Fin n ≃ Fin n` symmetry, `n = 1`
   and `n = 2` formulas, Euler-product evaluation `hasSum_completeHomogEval_mul_pow`, and exact
   convergence-domain characterization `summable_completeHomogEval_mul_pow_iff`.
2. **Molien–Jacquet & Two-Row Schur Cauchy Identities (`GL_2 × GL_2`)**: unconditional diagonal
   summation `hasSum_molienJacquet` (including `α_0 = α_1`) and full `ℕ × ℕ` two-row Schur Cauchy
   identities `hasSum_twoRowSchur_cauchy_prod` and `tsum_twoRowSchur_cauchy_iterated`.
3. **Unilateral & Bilateral Macdonald Spherical Summation (`GL_1 × GL_2` / Split `U_1 × U_2`)**:
   `macdonaldKernel2`, divided-difference `c`-function and contragredient identities, unilateral
   quadratic-cancellation generating function `hasSum_macdonaldKernel2_mul_pow`, and bilateral
   `ℤ`-series `bilateralMacdonaldTerm` evaluating to the GGP `L`-ratio
   `tsum_bilateral_macdonaldKernel2_ggp_ratio` and `hasSum_int_bilateralMacdonaldTerm_ggp_ratio`.
4. **Concrete Rational Evaluations (`q = 2, 4`) & Sharpness Counterexamples**: exact evaluations at
   `q = 4` (`16/5`, `27/5`), `q = 2` (`8`, `5`, `12`), and `t = 1/2` (`12`, `16`), sharp boundary
   divergence theorems, and the `qInv = 2` pole-cancellation counterexample.

## Main declarations

- Complete homogeneous evaluations: `completeHomogEval`, `completeHomogReal`,
  `completeHomogEval_zero`, `completeHomogEval_succ_zero_vars`, `completeHomogEval_succ`,
  `completeHomogEval_cons_succ`, `completeHomogEval_cons_succ_sub`, `completeHomogReal_zero`,
  `completeHomogReal_succ_zero_vars`, `completeHomogReal_succ`, `completeHomogEval_one`,
  `completeHomogEval_cons_eq_sum`, `completeHomogEval_cons_congr`, `completeHomogEval_fin_one`,
  `completeHomogEval_singleton`, `completeHomogEval_fin_two`, `completeHomogEval_pair`,
  `completeHomogEval_ones_fin_two`, `sub_mul_completeHomogEval_pair`,
  `completeHomogEval_pair_add_succ`, `completeHomogEval_smul`, `completeHomogEval_ofReal`,
  `completeHomogReal_nonneg`, `completeHomogEval_re_nonneg`, `completeHomogEval_cons_swap`,
  `completeHomogEval_swap_zero`, `completeHomogEval_comp_equiv`, `completeHomogEval_pair_comm`,
  `mul_pow_completeHomogEval_inv_pair`.
- Multivariate Cauchy kernel: `localEulerFactorGL1n`, `localEulerFactorGL1n_zero_vars`,
  `localEulerFactorGL1n_cons`, `summable_norm_completeHomogEval_mul_pow`,
  `hasSum_completeHomogEval_mul_pow`, `summable_completeHomogEval_mul_pow`,
  `tsum_completeHomogEval_mul_pow`, `hasSum_completeHomogEval_mul_pow_euler`,
  `one_sub_mul_tsum_completeHomogEval_mul_pow`.
- Molien–Jacquet & two-row Schur Cauchy: `localRankinSelbergGL2`, `molienJacquetRatio`,
  `molienJacquetRatio_eq_mul_localRankinSelbergGL2`, `schurEval2`, `schurEval2_zero_right`,
  `schurEval2_zero_left`, `schurEval2_swap`, `schurEval2_smul`, `summable_norm_molienJacquet`,
  `hasSum_molienJacquet`, `summable_molienJacquet`, `tsum_molienJacquet`,
  `norm_centralTwist_lt_one`, `hasSum_twoRowSchur_cauchy_outer`,
  `tsum_twoRowSchur_cauchy_iterated`, `hasSum_twoRowSchur_cauchy_prod`,
  `tsum_twoRowSchur_cauchy_prod`.
- Unilateral & bilateral Macdonald summation: `macdonaldKernel2`, `macdonaldKernel2_zero`,
  `macdonaldKernel2_one`, `macdonaldKernel2_add_two`, `macdonaldKernel2_swap`,
  `macdonaldKernel2_zero_qInv`, `macdonaldKernel2_smul`, `sub_mul_macdonaldKernel2_succ`,
  `mul_pow_macdonaldKernel2_inv`, `summable_norm_macdonaldKernel2_mul_pow`,
  `hasSum_macdonaldKernel2_mul_pow`, `summable_macdonaldKernel2_mul_pow`,
  `tsum_macdonaldKernel2_mul_pow`, `bilateralMacdonaldTerm`, `bilateralMacdonaldTerm_ofNat`,
  `bilateralMacdonaldTerm_negSucc`, `hasSum_int_bilateralMacdonaldTerm`,
  `tsum_bilateral_macdonaldKernel2_general`, `localRankinSelbergGL12`, `localAdjointPGL2`,
  `localZetaRatioGL2`, `tsum_bilateral_macdonaldKernel2_of_mul_eq_qInv`,
  `tsum_bilateral_macdonaldKernel2_ggp_ratio`, `hasSum_int_bilateralMacdonaldTerm_ggp_ratio`.
- Rational specializations & sharpness: `hasSum_molienJacquet_ones_half`,
  `tsum_molienJacquet_ones_half`, `tsum_twoRowSchur_ones_half`,
  `hasSum_macdonaldKernel2_q4_unilateral`, `tsum_macdonaldKernel2_q4_unilateral`,
  `hasSum_int_bilateralMacdonald_q4`, `tsum_bilateral_macdonaldKernel2_q4`,
  `tsum_macdonaldKernel2_q2_unilateral_pos`, `tsum_macdonaldKernel2_q2_unilateral_neg`,
  `tsum_bilateral_macdonaldKernel2_q2`, `not_summable_completeHomogEval_fin_one_of_one_le_norm`,
  `not_summable_completeHomogEval_mul_pow_of_one_le_norm`, `summable_completeHomogEval_mul_pow_iff`,
  `not_summable_molienJacquet_ones_of_one_le_norm`, `not_summable_macdonaldKernel2_of_one_le_norm`,
  `summable_macdonaldKernel2_mul_pow_iff`, `macdonaldKernel2_pole_cancel_eq_one`,
  `summable_macdonaldKernel2_pole_cancel_counterexample`.

## Source correspondence

- Companion TeX `CauchySchurSummation.tex`: `\label{def:ubr-css-complete-homog}`,
  `\label{prop:ubr-css-complete-homog-props}`, `\label{thm:ubr-css-cauchy-gl1n}`,
  `\label{def:ubr-css-schur2}`, `\label{thm:ubr-css-molien-jacquet}`,
  `\label{cor:ubr-css-two-row-cauchy}`, `\label{def:ubr-css-macdonald-kernel}`,
  `\label{prop:ubr-css-macdonald-cfunc}`, `\label{thm:ubr-css-macdonald-unilateral}`,
  `\label{thm:ubr-css-macdonald-bilateral-ggp}`, `\label{prop:ubr-css-rational-evals}`,
  `\label{thm:ubr-css-sharp-convergence}`.
-/

@[expose] public section

namespace ClassicalGroups.UnramifiedBesselRatio.CauchySchurSummation

/-! ### 1. Multivariate Complete Homogeneous Symmetric Evaluations -/

/-- Recursive evaluation of the degree-`k` complete homogeneous symmetric polynomial
`h_k(β_0, …, β_{n-1})` at a complex Satake tuple `β : Fin n → ℂ`. -/
def completeHomogEval : ∀ {n : ℕ}, ℕ → (Fin n → ℂ) → ℂ
  | _, 0, _ => 1
  | 0, _ + 1, _ => 0
  | _ + 1, k + 1, β => β 0 * completeHomogEval k β + completeHomogEval (k + 1) (Fin.tail β)

/-- Real-valued counterpart of `completeHomogEval` on `Fin n → ℝ`. -/
def completeHomogReal : ∀ {n : ℕ}, ℕ → (Fin n → ℝ) → ℝ
  | _, 0, _ => 1
  | 0, _ + 1, _ => 0
  | _ + 1, k + 1, x => x 0 * completeHomogReal k x + completeHomogReal (k + 1) (Fin.tail x)

@[simp] theorem completeHomogEval_zero {n : ℕ} (β : Fin n → ℂ) : completeHomogEval 0 β = 1 := by
  cases n with
  | zero => rw [completeHomogEval]
  | succ n => rw [completeHomogEval]

@[simp] theorem completeHomogEval_succ_zero_vars (k : ℕ) (β : Fin 0 → ℂ) :
    completeHomogEval (k + 1) β = 0 := by rw [completeHomogEval]

theorem completeHomogEval_succ {n : ℕ} (k : ℕ) (β : Fin (n + 1) → ℂ) :
    completeHomogEval (k + 1) β =
      β 0 * completeHomogEval k β + completeHomogEval (k + 1) (Fin.tail β) := by
  rw [completeHomogEval]

@[simp] theorem completeHomogEval_cons_succ {n : ℕ} (k : ℕ) (b₀ : ℂ) (b' : Fin n → ℂ) :
    completeHomogEval (k + 1) (Fin.cons b₀ b') =
      b₀ * completeHomogEval k (Fin.cons b₀ b') + completeHomogEval (k + 1) b' := by
  simp [completeHomogEval_succ]

theorem completeHomogEval_cons_succ_sub {n : ℕ} (k : ℕ) (b₀ : ℂ) (b' : Fin n → ℂ) :
    completeHomogEval (k + 1) (Fin.cons b₀ b') - b₀ * completeHomogEval k (Fin.cons b₀ b') =
      completeHomogEval (k + 1) b' := by
  rw [completeHomogEval_cons_succ]
  ring

@[simp] theorem completeHomogReal_zero {n : ℕ} (x : Fin n → ℝ) : completeHomogReal 0 x = 1 := by
  cases n with
  | zero => rw [completeHomogReal]
  | succ n => rw [completeHomogReal]

@[simp] theorem completeHomogReal_succ_zero_vars (k : ℕ) (x : Fin 0 → ℝ) :
    completeHomogReal (k + 1) x = 0 := by rw [completeHomogReal]

theorem completeHomogReal_succ {n : ℕ} (k : ℕ) (x : Fin (n + 1) → ℝ) :
    completeHomogReal (k + 1) x =
      x 0 * completeHomogReal k x + completeHomogReal (k + 1) (Fin.tail x) := by
  rw [completeHomogReal]

/-- In degree `1`, `completeHomogEval 1 β` equals the power-sum trace `∑ j, β j`. -/
theorem completeHomogEval_one {n : ℕ} (β : Fin n → ℂ) :
    completeHomogEval 1 β = ∑ j : Fin n, β j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [completeHomogEval_succ, completeHomogEval_zero, mul_one, ih (Fin.tail β),
      Fin.sum_univ_succ]
    rfl

/-- Expansion of `h_k(b₀, b')` in powers of the leading Satake parameter `b₀`. -/
theorem completeHomogEval_cons_eq_sum {n : ℕ} (k : ℕ) (b₀ : ℂ) (b' : Fin n → ℂ) :
    completeHomogEval k (Fin.cons b₀ b') =
      ∑ j ∈ Finset.range (k + 1), b₀ ^ j * completeHomogEval (k - j) b' := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [completeHomogEval_cons_succ, ih, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    rw [pow_zero, one_mul, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.succ_sub_succ_eq_sub]
    ring

/-- Congruence for `Fin.cons` when two tails agree on `completeHomogEval` in all degrees. -/
theorem completeHomogEval_cons_congr {n m : ℕ} (b₀ : ℂ) {u : Fin n → ℂ} {v : Fin m → ℂ}
    (huv : ∀ r : ℕ, completeHomogEval r u = completeHomogEval r v) (k : ℕ) :
    completeHomogEval k (Fin.cons b₀ u) = completeHomogEval k (Fin.cons b₀ v) := by
  rw [completeHomogEval_cons_eq_sum, completeHomogEval_cons_eq_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [huv (k - j)]

/-- Explicit `n = 1` evaluation: `h_k(β_0) = β_0^k`. -/
@[simp] theorem completeHomogEval_fin_one (k : ℕ) (β : Fin 1 → ℂ) :
    completeHomogEval k β = β 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [completeHomogEval_succ, ih, completeHomogEval_succ_zero_vars, add_zero, pow_succ']

theorem completeHomogEval_singleton (k : ℕ) (b₀ : ℂ) : completeHomogEval k ![b₀] = b₀ ^ k := by
  simp

/-- Explicit `n = 2` evaluation: `h_k(β_0, β_1) = ∑_{j=0}^k β_0^j β_1^{k-j}`. -/
theorem completeHomogEval_fin_two (k : ℕ) (β : Fin 2 → ℂ) :
    completeHomogEval k β = ∑ j ∈ Finset.range (k + 1), β 0 ^ j * β 1 ^ (k - j) := by
  conv_lhs => rw [← Fin.cons_self_tail β]
  rw [completeHomogEval_cons_eq_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [completeHomogEval_fin_one]
  rfl

/-- Explicit two-variable matrix-notation evaluation `h_k(![b₀, b₁])`. -/
theorem completeHomogEval_pair (k : ℕ) (b₀ b₁ : ℂ) :
    completeHomogEval k ![b₀, b₁] = ∑ j ∈ Finset.range (k + 1), b₀ ^ j * b₁ ^ (k - j) := by
  simpa using completeHomogEval_fin_two k ![b₀, b₁]

/-- At coincidental unit Satake parameters `(1, 1)`, `h_k(1, 1) = k + 1`. -/
@[simp] theorem completeHomogEval_ones_fin_two (k : ℕ) :
    completeHomogEval k ![1, 1] = (k + 1 : ℂ) := by simp [completeHomogEval_pair]

private theorem completeHomogEval_pair_succ (k : ℕ) (b₀ b₁ : ℂ) :
    completeHomogEval (k + 1) ![b₀, b₁] = b₀ * completeHomogEval k ![b₀, b₁] + b₁ ^ (k + 1) := by
  have htail : Fin.tail ![b₀, b₁] = ![b₁] := funext fun i ↦ by
    fin_cases i
    rfl
  rw [completeHomogEval_succ, Matrix.cons_val_zero, htail, completeHomogEval_singleton]

/-- Divided-difference identity `(b₀ - b₁) h_k(b₀, b₁) = b₀^{k+1} - b₁^{k+1}` for all `b₀, b₁`. -/
theorem sub_mul_completeHomogEval_pair (k : ℕ) (b₀ b₁ : ℂ) :
    (b₀ - b₁) * completeHomogEval k ![b₀, b₁] = b₀ ^ (k + 1) - b₁ ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [completeHomogEval_pair_succ]
    linear_combination b₀ * ih

/-- Singularity-free addition formula:
`h_{j + r + 1}(b₀, b₁) = b₀^{r + 1} h_j(b₀, b₁) + b₁^{j + 1} h_r(b₀, b₁)`. -/
theorem completeHomogEval_pair_add_succ (b₀ b₁ : ℂ) (j r : ℕ) :
    completeHomogEval (j + r + 1) ![b₀, b₁] =
      b₀ ^ (r + 1) * completeHomogEval j ![b₀, b₁] +
        b₁ ^ (j + 1) * completeHomogEval r ![b₀, b₁] := by
  induction r with
  | zero =>
    rw [Nat.add_zero, pow_one, completeHomogEval_zero, mul_one, completeHomogEval_pair_succ]
  | succ r ih =>
    have hpow : b₁ ^ (j + r + 1 + 1) = b₁ ^ (j + 1) * b₁ ^ (r + 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [show j + (r + 1) + 1 = (j + r + 1) + 1 by omega, completeHomogEval_pair_succ, ih,
      completeHomogEval_pair_succ r b₀ b₁, hpow]
    ring

/-- Degree-`k` homogeneity under scalar multiplication: `h_k(c • β) = c^k h_k(β)`. -/
theorem completeHomogEval_smul {n : ℕ} (k : ℕ) (c : ℂ) (β : Fin n → ℂ) :
    completeHomogEval k (c • β) = c ^ k * completeHomogEval k β := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ _ => simp
  | succ n ihn =>
    induction k with
    | zero => simp
    | succ k ihk =>
      have htail : Fin.tail (c • β) = c • Fin.tail β := rfl
      rw [completeHomogEval_succ, completeHomogEval_succ, Pi.smul_apply, smul_eq_mul, htail,
        ihk, ihn (k + 1) (Fin.tail β)]
      ring

/-- Compatibility between `completeHomogEval` on real-cast inputs and `completeHomogReal`. -/
theorem completeHomogEval_ofReal {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    completeHomogEval k (fun j ↦ (x j : ℂ)) = (completeHomogReal k x : ℂ) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ _ => simp
  | succ n ihn =>
    induction k with
    | zero => simp
    | succ k ihk =>
      have htail : Fin.tail (fun j ↦ (x j : ℂ)) = fun j ↦ (Fin.tail x j : ℂ) := rfl
      rw [completeHomogEval_succ, completeHomogReal_succ, htail, ihk, ihn (k + 1) (Fin.tail x)]
      push_cast
      rfl

/-- Nonnegativity of `completeHomogReal` on the nonnegative orthant `∀ j, 0 ≤ x j`. -/
theorem completeHomogReal_nonneg {n : ℕ} (k : ℕ) {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) :
    0 ≤ completeHomogReal k x := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ _ => simp
  | succ n ihn =>
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [completeHomogReal_succ]
      exact add_nonneg (mul_nonneg (hx 0) ihk) (ihn (k + 1) fun j ↦ hx j.succ)

theorem completeHomogEval_re_nonneg {n : ℕ} (k : ℕ) {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) :
    0 ≤ (completeHomogEval k (fun j ↦ (x j : ℂ))).re := by
  rw [completeHomogEval_ofReal, Complex.ofReal_re]
  exact completeHomogReal_nonneg k hx

/-- Adjacent transposition symmetry `h_k(b₀, b₁, b'') = h_k(b₁, b₀, b'')`. -/
theorem completeHomogEval_cons_swap {n : ℕ} (k : ℕ) (b₀ b₁ : ℂ) (b'' : Fin n → ℂ) :
    completeHomogEval k (Fin.cons b₀ (Fin.cons b₁ b'')) =
      completeHomogEval k (Fin.cons b₁ (Fin.cons b₀ b'')) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 =>
      simp only [completeHomogEval_cons_succ, completeHomogEval_zero, mul_one]
      ring
    | m + 2 =>
      have hm1 := ih (m + 1) (by omega)
      have hm0 := ih m (by omega)
      have hlhs : completeHomogEval (m + 2) (Fin.cons b₀ (Fin.cons b₁ b'')) =
          b₀ * b₁ * completeHomogEval m (Fin.cons b₁ (Fin.cons b₀ b'')) +
            b₀ * completeHomogEval (m + 1) (Fin.cons b₀ b'') +
            b₁ * completeHomogEval (m + 1) (Fin.cons b₁ b'') + completeHomogEval (m + 2) b'' := by
        rw [completeHomogEval_cons_succ (m + 1) b₀, hm1, completeHomogEval_cons_succ m b₁,
          completeHomogEval_cons_succ (m + 1) b₁]
        ring
      have hrhs : completeHomogEval (m + 2) (Fin.cons b₁ (Fin.cons b₀ b'')) =
          b₁ * b₀ * completeHomogEval m (Fin.cons b₀ (Fin.cons b₁ b'')) +
            b₁ * completeHomogEval (m + 1) (Fin.cons b₁ b'') +
            b₀ * completeHomogEval (m + 1) (Fin.cons b₀ b'') + completeHomogEval (m + 2) b'' := by
        rw [completeHomogEval_cons_succ (m + 1) b₁, ← hm1, completeHomogEval_cons_succ m b₀,
          completeHomogEval_cons_succ (m + 1) b₀]
        ring
      rw [hlhs, hrhs, hm0]
      ring

private theorem eq_cons_cons_tail2 {m : ℕ} (γ : Fin (m + 2) → ℂ) :
    γ = Fin.cons (γ 0) (Fin.cons (γ 1) (Fin.tail (Fin.tail γ))) := by
  ext x
  refine Fin.cases (by simp) (fun y ↦ Fin.cases (by simp) (fun _ ↦ rfl) y) x

private theorem comp_swap_zero_one_eq {m : ℕ} (γ : Fin (m + 2) → ℂ) :
    γ ∘ Equiv.swap 0 1 = Fin.cons (γ 1) (Fin.cons (γ 0) (Fin.tail (Fin.tail γ))) := by
  ext x
  refine Fin.cases (by simp) (fun y ↦ Fin.cases (by simp) (fun z ↦ ?_) y) x
  have hz0 : z.succ.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero _
  have hz1 : z.succ.succ ≠ (1 : Fin (m + 2)) := fun h ↦ Fin.succ_ne_zero z (Fin.succ_injective _ h)
  simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hz0 hz1, Fin.tail]

/-- Transposition invariance under `Equiv.swap 0 i` on `Fin (n + 1)`. -/
theorem completeHomogEval_swap_zero {n : ℕ} (i : Fin (n + 1)) (k : ℕ) (β : Fin (n + 1) → ℂ) :
    completeHomogEval k (β ∘ Equiv.swap 0 i) = completeHomogEval k β := by
  induction n generalizing k with
  | zero =>
    rw [Fin.eq_zero i]
    simp
  | succ m ih =>
    have hswap01 : ∀ γ : Fin (m + 2) → ℂ, ∀ d : ℕ,
        completeHomogEval d (γ ∘ Equiv.swap 0 1) = completeHomogEval d γ := fun γ d ↦ by
      rw [comp_swap_zero_one_eq γ]
      conv_rhs => rw [eq_cons_cons_tail2 γ]
      exact completeHomogEval_cons_swap d (γ 1) (γ 0) (Fin.tail (Fin.tail γ))
    refine Fin.cases (by simp) (fun j ↦ Fin.cases (hswap01 β k) (fun r ↦ ?_) j) i
    let τ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 1 r.succ.succ
    have h10 : (1 : Fin (m + 2)) ≠ 0 := fun h ↦ Nat.one_ne_zero (congrArg Fin.val h)
    have hr0 : r.succ.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero _
    have hr1 : r.succ.succ ≠ (1 : Fin (m + 2)) := fun h ↦
      Fin.succ_ne_zero r (Fin.succ_injective _ h)
    have h0_τ : τ 0 = 0 := Equiv.swap_apply_of_ne_of_ne h10.symm hr0.symm
    have hdecomp : Equiv.swap (0 : Fin (m + 2)) r.succ.succ =
        τ.trans ((Equiv.swap 0 1).trans τ) := by
      ext x
      refine Fin.cases (by simp [h0_τ, τ]) (fun y ↦ Fin.cases ?_ (fun z ↦ ?_) y) x
      · simp [τ, Equiv.swap_apply_of_ne_of_ne hr0 hr1, Equiv.swap_apply_of_ne_of_ne h10 hr1.symm]
      · by_cases hzr : z = r
        · subst hzr
          simp [h0_τ, τ]
        · have hne_r : z.succ.succ ≠ r.succ.succ := fun h ↦
            hzr (Fin.succ_injective _ (Fin.succ_injective _ h))
          have hne_0 : z.succ.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero _
          have hne_1 : z.succ.succ ≠ (1 : Fin (m + 2)) := fun h ↦
            Fin.succ_ne_zero z (Fin.succ_injective _ h)
          simp [τ, Equiv.swap_apply_of_ne_of_ne hne_0 hne_r,
            Equiv.swap_apply_of_ne_of_ne hne_1 hne_r, Equiv.swap_apply_of_ne_of_ne hne_0 hne_1]
    have hτ_inv : ∀ γ : Fin (m + 2) → ℂ, ∀ d : ℕ,
        completeHomogEval d (γ ∘ τ) = completeHomogEval d γ := fun γ d ↦ by
      have hγτ : γ ∘ τ = Fin.cons (γ 0) (Fin.tail γ ∘ Equiv.swap 0 r.succ) := by
        ext x
        refine Fin.cases (by simp [h0_τ])
          (fun y ↦ Fin.cases (by simp [τ, Fin.tail]) (fun z ↦ ?_) y) x
        by_cases hzr : z = r
        · subst hzr
          simp [τ, Fin.tail]
        · have h1 : z.succ.succ ≠ (1 : Fin (m + 2)) := fun h ↦
            Fin.succ_ne_zero z (Fin.succ_injective _ h)
          have h2 : z.succ.succ ≠ r.succ.succ := fun h ↦
            hzr (Fin.succ_injective _ (Fin.succ_injective _ h))
          have h3 : z.succ ≠ (0 : Fin (m + 1)) := Fin.succ_ne_zero _
          have h4 : z.succ ≠ r.succ := fun h ↦ hzr (Fin.succ_injective _ h)
          simp [τ, Fin.tail, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
      rw [hγτ]
      conv_rhs => rw [← Fin.cons_self_tail γ]
      exact completeHomogEval_cons_congr (γ 0) (fun s ↦ ih r.succ s (Fin.tail γ)) d
    have hcomp : β ∘ Equiv.swap (0 : Fin (m + 2)) r.succ.succ =
        ((β ∘ τ) ∘ Equiv.swap 0 1) ∘ τ := by
      rw [hdecomp]
      rfl
    rw [hcomp, hτ_inv ((β ∘ τ) ∘ Equiv.swap 0 1) k, hswap01 (β ∘ τ) k, hτ_inv β k]

/-- Full Weyl-group / permutation symmetry under every bijection `σ : Fin n ≃ Fin n`. -/
theorem completeHomogEval_comp_equiv {n : ℕ} (σ : Fin n ≃ Fin n) (k : ℕ) (β : Fin n → ℂ) :
    completeHomogEval k (β ∘ σ) = completeHomogEval k β := by
  induction n generalizing k with
  | zero => rw [Subsingleton.elim (β ∘ σ) β]
  | succ n ih =>
    let β₁ : Fin (n + 1) → ℂ := β ∘ Equiv.swap 0 (σ 0)
    let σ' : Fin (n + 1) ≃ Fin (n + 1) := σ.trans (Equiv.swap 0 (σ 0))
    have hσ'0 : σ' 0 = 0 := by simp [σ']
    have hcomp : β ∘ σ = β₁ ∘ σ' := by
      ext x
      simp [β₁, σ']
    have hsucc_ne : ∀ j : Fin n, σ' j.succ ≠ 0 := fun j h ↦
      Fin.succ_ne_zero j (σ'.injective (h.trans hσ'0.symm))
    have hsymm_ne : ∀ j : Fin n, σ'.symm j.succ ≠ 0 := fun j h ↦
      Fin.succ_ne_zero j ((by simpa using congrArg σ' h : j.succ = σ' 0).trans hσ'0)
    let τ : Fin n ≃ Fin n :=
      { toFun := fun j ↦ (σ' j.succ).pred (hsucc_ne j)
        invFun := fun j ↦ (σ'.symm j.succ).pred (hsymm_ne j)
        left_inv := fun j ↦ by simp
        right_inv := fun j ↦ by simp }
    have htail_eq : β₁ ∘ σ' = Fin.cons (β₁ 0) (Fin.tail β₁ ∘ τ) := by
      ext x
      refine Fin.cases (by simp [hσ'0]) (fun j ↦ by simp [τ, Fin.tail, Fin.succ_pred]) x
    rw [hcomp, htail_eq,
      completeHomogEval_cons_congr (β₁ 0) (fun r ↦ ih τ r (Fin.tail β₁)) k, Fin.cons_self_tail]
    exact completeHomogEval_swap_zero (σ 0) k β

theorem completeHomogEval_pair_comm (k : ℕ) (b₀ b₁ : ℂ) :
    completeHomogEval k ![b₁, b₀] = completeHomogEval k ![b₀, b₁] := by
  have heq : (![b₁, b₀] : Fin 2 → ℂ) = ![b₀, b₁] ∘ Equiv.swap 0 1 := by
    ext i
    fin_cases i
    · rfl
    · rfl
  rw [heq]
  exact completeHomogEval_comp_equiv (Equiv.swap 0 1) k ![b₀, b₁]

/-- Two-variable contragredient duality: `(b₀ b₁)^k h_k(b₀⁻¹, b₁⁻¹) = h_k(b₀, b₁)`. -/
theorem mul_pow_completeHomogEval_inv_pair (k : ℕ) {b₀ b₁ : ℂ} (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0) :
    (b₀ * b₁) ^ k * completeHomogEval k ![b₀⁻¹, b₁⁻¹] = completeHomogEval k ![b₀, b₁] := by
  have hscale := completeHomogEval_smul k (b₀ * b₁) ![b₀⁻¹, b₁⁻¹]
  have htuple : (b₀ * b₁) • (![b₀⁻¹, b₁⁻¹] : Fin 2 → ℂ) = ![b₁, b₀] := by
    ext j
    fin_cases j
    · change (b₀ * b₁) * b₀⁻¹ = b₁
      field_simp [hb₀]
    · change (b₀ * b₁) * b₁⁻¹ = b₀
      field_simp [hb₁]
  rw [htuple, completeHomogEval_pair_comm] at hscale
  exact hscale.symm

/-! ### 2. Multivariate Complete-Homogeneous Cauchy Kernel (`GL_1 × GL_n`) -/

private theorem one_sub_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h
  have hn : ‖(1 : ℂ)‖ = ‖w‖ := congrArg norm (sub_eq_zero.mp h)
  rw [norm_one] at hn
  linarith

private theorem fin2_smul_eq (c b₀ b₁ : ℂ) : (![c * b₀, c * b₁] : Fin 2 → ℂ) = c • ![b₀, b₁] := by
  ext i
  fin_cases i
  · rfl
  · rfl

/-- Unramified local `GL_1 × GL_n` Rankin–Selberg Euler factor `∏_{j=0}^{n-1} (1 - z β_j)⁻¹`. -/
noncomputable def localEulerFactorGL1n (z : ℂ) {n : ℕ} (β : Fin n → ℂ) : ℂ :=
  ∏ j : Fin n, (1 - z * β j)⁻¹

@[simp] theorem localEulerFactorGL1n_zero_vars (z : ℂ) (β : Fin 0 → ℂ) :
    localEulerFactorGL1n z β = 1 := by simp [localEulerFactorGL1n]

@[simp] theorem localEulerFactorGL1n_cons (z : ℂ) {n : ℕ} (b₀ : ℂ) (b' : Fin n → ℂ) :
    localEulerFactorGL1n z (Fin.cons b₀ b') = (1 - z * b₀)⁻¹ * localEulerFactorGL1n z b' := by
  rw [localEulerFactorGL1n, localEulerFactorGL1n, Fin.prod_univ_succ]
  rfl

private theorem hasSum_and_norm_completeHomogEval_mul_pow :
    ∀ (n : ℕ) (z : ℂ) (β : Fin n → ℂ), (∀ j : Fin n, ‖z * β j‖ < 1) →
      Summable (fun k : ℕ ↦ ‖z ^ k * completeHomogEval k β‖) ∧
        HasSum (fun k : ℕ ↦ z ^ k * completeHomogEval k β) (∏ j : Fin n, (1 - z * β j)⁻¹)
  | 0, z, β, _ => by
    have hterm : (fun k : ℕ ↦ z ^ k * completeHomogEval k β) =
        fun k : ℕ ↦ if k = 0 then (1 : ℂ) else 0 := by
      ext k
      cases k with
      | zero => simp
      | succ _ => simp
    have hnorm : (fun k : ℕ ↦ ‖z ^ k * completeHomogEval k β‖) =
        fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0 := by
      ext k
      cases k with
      | zero => simp
      | succ _ => simp
    rw [hterm, hnorm, Fin.prod_univ_zero]
    exact ⟨(hasSum_ite_eq (0 : ℕ) (1 : ℝ)).summable, hasSum_ite_eq (0 : ℕ) (1 : ℂ)⟩
  | n + 1, z, β, hβ => by
    have hgeom_sum := hasSum_geometric_of_norm_lt_one (hβ 0)
    have hgeom_norm : Summable (fun j : ℕ ↦ ‖(z * β 0) ^ j‖) := by
      simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) (hβ 0)
    obtain ⟨ihNorm, ihSum⟩ :=
      hasSum_and_norm_completeHomogEval_mul_pow n z (Fin.tail β) (fun j ↦ hβ j.succ)
    have hanti_norm := summable_norm_sum_mul_antidiagonal_of_summable_norm hgeom_norm ihNorm
    have hprod_eq := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hgeom_norm ihNorm
    have hconv : ∀ k : ℕ,
        (∑ p ∈ Finset.antidiagonal k,
          (z * β 0) ^ p.1 * (z ^ p.2 * completeHomogEval p.2 (Fin.tail β))) =
        z ^ k * completeHomogEval k β := fun k ↦ by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun j m ↦ (z * β 0) ^ j * (z ^ m * completeHomogEval m (Fin.tail β)))]
      conv_rhs => rw [← Fin.cons_self_tail β, completeHomogEval_cons_eq_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [mul_pow]
      have hzk : z ^ j * z ^ (k - j) = z ^ k := by rw [← pow_add, Nat.add_sub_of_le hjle]
      linear_combination (β 0 ^ j * completeHomogEval (k - j) (Fin.tail β)) * hzk
    have hnorm' : Summable (fun k : ℕ ↦ ‖z ^ k * completeHomogEval k β‖) :=
      hanti_norm.congr fun k ↦ congrArg norm (hconv k)
    refine ⟨hnorm', ?_⟩
    have htsum : (∑' k : ℕ, z ^ k * completeHomogEval k β) =
        ∏ j : Fin (n + 1), (1 - z * β j)⁻¹ := by
      rw [tsum_congr fun k ↦ (hconv k).symm, ← hprod_eq, hgeom_sum.tsum_eq, ihSum.tsum_eq,
        Fin.prod_univ_succ]
      rfl
    rw [← htsum]
    exact hnorm'.of_norm.hasSum

theorem summable_norm_completeHomogEval_mul_pow {n : ℕ} {z : ℂ} {β : Fin n → ℂ}
    (hβ : ∀ j : Fin n, ‖z * β j‖ < 1) :
    Summable (fun k : ℕ ↦ ‖z ^ k * completeHomogEval k β‖) :=
  (hasSum_and_norm_completeHomogEval_mul_pow n z β hβ).1

/-- **Multivariate Complete-Homogeneous Cauchy Identity (`GL_1 × GL_n`)**: for `∀ j, ‖z * β j‖ < 1`,
`∑_{k=0}^∞ z^k h_k(β_0, …, β_{n-1}) = ∏_{j=0}^{n-1} (1 - z β_j)⁻¹`. -/
theorem hasSum_completeHomogEval_mul_pow {n : ℕ} {z : ℂ} {β : Fin n → ℂ}
    (hβ : ∀ j : Fin n, ‖z * β j‖ < 1) :
    HasSum (fun k : ℕ ↦ z ^ k * completeHomogEval k β) (∏ j : Fin n, (1 - z * β j)⁻¹) :=
  (hasSum_and_norm_completeHomogEval_mul_pow n z β hβ).2

theorem summable_completeHomogEval_mul_pow {n : ℕ} {z : ℂ} {β : Fin n → ℂ}
    (hβ : ∀ j : Fin n, ‖z * β j‖ < 1) :
    Summable (fun k : ℕ ↦ z ^ k * completeHomogEval k β) :=
  (hasSum_completeHomogEval_mul_pow hβ).summable

theorem tsum_completeHomogEval_mul_pow {n : ℕ} {z : ℂ} {β : Fin n → ℂ}
    (hβ : ∀ j : Fin n, ‖z * β j‖ < 1) :
    (∑' k : ℕ, z ^ k * completeHomogEval k β) = ∏ j : Fin n, (1 - z * β j)⁻¹ :=
  (hasSum_completeHomogEval_mul_pow hβ).tsum_eq

theorem hasSum_completeHomogEval_mul_pow_euler {n : ℕ} {z : ℂ} {β : Fin n → ℂ}
    (hβ : ∀ j : Fin n, ‖z * β j‖ < 1) :
    HasSum (fun k : ℕ ↦ z ^ k * completeHomogEval k β) (localEulerFactorGL1n z β) :=
  hasSum_completeHomogEval_mul_pow hβ

/-- Variable-elimination functional equation on the convergent polydisk. -/
theorem one_sub_mul_tsum_completeHomogEval_mul_pow {n : ℕ} {z : ℂ} {β : Fin (n + 1) → ℂ}
    (hβ : ∀ j : Fin (n + 1), ‖z * β j‖ < 1) :
    (1 - z * β 0) * (∑' k : ℕ, z ^ k * completeHomogEval k β) =
      ∑' k : ℕ, z ^ k * completeHomogEval k (Fin.tail β) := by
  have hne := one_sub_ne_zero_of_norm_lt_one (hβ 0)
  have htail_β : ∀ j : Fin n, ‖z * Fin.tail β j‖ < 1 := fun j ↦ hβ j.succ
  rw [tsum_completeHomogEval_mul_pow hβ, tsum_completeHomogEval_mul_pow htail_β,
    Fin.prod_univ_succ, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  rfl

/-! ### 3. Restricted Molien–Jacquet Summation and Full Two-Row Schur Cauchy Identity -/

/-- Unramified degree-`4` local Rankin–Selberg `GL_2 × GL_2` Euler factor. -/
noncomputable def localRankinSelbergGL2 (t α₀ α₁ β₀ β₁ : ℂ) : ℂ :=
  ((1 - t * α₀ * β₀) * (1 - t * α₀ * β₁) * (1 - t * α₁ * β₀) * (1 - t * α₁ * β₁))⁻¹

/-- Unramified Casselman–Shalika / Molien–Jacquet Whittaker `L`-factor ratio. -/
noncomputable def molienJacquetRatio (t α₀ α₁ β₀ β₁ : ℂ) : ℂ :=
  (1 - t ^ 2 * α₀ * α₁ * β₀ * β₁) /
    ((1 - t * α₀ * β₀) * (1 - t * α₀ * β₁) * (1 - t * α₁ * β₀) * (1 - t * α₁ * β₁))

@[simp] theorem molienJacquetRatio_eq_mul_localRankinSelbergGL2 (t α₀ α₁ β₀ β₁ : ℂ) :
    molienJacquetRatio t α₀ α₁ β₀ β₁ =
      (1 - t ^ 2 * α₀ * α₁ * β₀ * β₁) * localRankinSelbergGL2 t α₀ α₁ β₀ β₁ := by
  rw [molienJacquetRatio, localRankinSelbergGL2, div_eq_mul_inv]

/-- Two-row `GL_2` Schur polynomial evaluation `s_{(k + r, r)}(α₀, α₁) = (α₀ α₁)^r h_k(α₀, α₁)`. -/
def schurEval2 (k r : ℕ) (α₀ α₁ : ℂ) : ℂ :=
  (α₀ * α₁) ^ r * completeHomogEval k ![α₀, α₁]

@[simp] theorem schurEval2_zero_right (k : ℕ) (α₀ α₁ : ℂ) :
    schurEval2 k 0 α₀ α₁ = completeHomogEval k ![α₀, α₁] := by simp [schurEval2]

@[simp] theorem schurEval2_zero_left (r : ℕ) (α₀ α₁ : ℂ) :
    schurEval2 0 r α₀ α₁ = (α₀ * α₁) ^ r := by simp [schurEval2]

theorem schurEval2_swap (k r : ℕ) (α₀ α₁ : ℂ) :
    schurEval2 k r α₁ α₀ = schurEval2 k r α₀ α₁ := by
  rw [schurEval2, schurEval2, mul_comm α₁ α₀, completeHomogEval_pair_comm]

theorem schurEval2_smul (k r : ℕ) (c α₀ α₁ : ℂ) :
    schurEval2 k r (c * α₀) (c * α₁) = c ^ (k + 2 * r) * schurEval2 k r α₀ α₁ := by
  rw [schurEval2, schurEval2, fin2_smul_eq, completeHomogEval_smul, pow_add, pow_mul]
  ring

private theorem molienJacquet_succ_eq_antidiagonal (t α₀ α₁ β₀ β₁ : ℂ) (k : ℕ) :
    t ^ (k + 1) * completeHomogEval (k + 1) ![α₀, α₁] *
        completeHomogEval (k + 1) ![β₀, β₁] =
      (t * α₀) ^ (k + 1) * completeHomogEval (k + 1) ![β₀, β₁] +
        t * α₁ * β₀ *
          (∑ p ∈ Finset.antidiagonal k,
            ((t * α₀) ^ p.1 * completeHomogEval p.1 ![β₀, β₁]) * (t * α₁ * β₀) ^ p.2) +
        t * α₁ * β₁ *
          (∑ p ∈ Finset.antidiagonal k,
            (t * α₀ * β₁) ^ p.1 * ((t * α₁) ^ p.2 * completeHomogEval p.2 ![β₀, β₁])) := by
  rw [completeHomogEval_pair (k + 1) α₀ α₁, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j r ↦ ((t * α₀) ^ j * completeHomogEval j ![β₀, β₁]) * (t * α₁ * β₀) ^ r),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j r ↦ (t * α₀ * β₁) ^ j * ((t * α₁) ^ r * completeHomogEval r ![β₀, β₁]))]
  have hsplit :
      (∑ j ∈ Finset.range (k + 1), α₀ ^ j * α₁ ^ (k + 1 - j)) *
          completeHomogEval (k + 1) ![β₀, β₁] =
        ∑ j ∈ Finset.range (k + 1),
          α₀ ^ j * α₁ ^ (k - j + 1) *
            (β₀ ^ (k - j + 1) * completeHomogEval j ![β₀, β₁] +
              β₁ ^ (j + 1) * completeHomogEval (k - j) ![β₀, β₁]) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show k + 1 - j = k - j + 1 by omega, show k + 1 = j + (k - j) + 1 by omega,
      completeHomogEval_pair_add_succ β₀ β₁ j (k - j)]
  have hlhs :
      t ^ (k + 1) *
          (∑ j ∈ Finset.range (k + 1), α₀ ^ j * α₁ ^ (k + 1 - j) + α₀ ^ (k + 1)) *
          completeHomogEval (k + 1) ![β₀, β₁] =
        (t * α₀) ^ (k + 1) * completeHomogEval (k + 1) ![β₀, β₁] +
          t ^ (k + 1) * ((∑ j ∈ Finset.range (k + 1), α₀ ^ j * α₁ ^ (k + 1 - j)) *
            completeHomogEval (k + 1) ![β₀, β₁]) := by
    rw [mul_pow]
    ring
  rw [hlhs, hsplit, show Finset.range k.succ = Finset.range (k + 1) from rfl,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have htk : t ^ (k + 1) = t * t ^ j * t ^ (k - j) := by
    rw [mul_assoc, ← pow_add, ← pow_succ']
    congr 1
    omega
  rw [htk]
  ring

private theorem hasSum_and_norm_molienJacquet {t α₀ α₁ β₀ β₁ : ℂ}
    (h00 : ‖t * α₀ * β₀‖ < 1) (h01 : ‖t * α₀ * β₁‖ < 1)
    (h10 : ‖t * α₁ * β₀‖ < 1) (h11 : ‖t * α₁ * β₁‖ < 1) :
    Summable (fun k : ℕ ↦
        ‖t ^ k * completeHomogEval k ![α₀, α₁] * completeHomogEval k ![β₀, β₁]‖) ∧
      HasSum (fun k : ℕ ↦
          t ^ k * completeHomogEval k ![α₀, α₁] * completeHomogEval k ![β₀, β₁])
        ((1 - t ^ 2 * α₀ * α₁ * β₀ * β₁) /
          ((1 - t * α₀ * β₀) * (1 - t * α₀ * β₁) *
            (1 - t * α₁ * β₀) * (1 - t * α₁ * β₁))) := by
  have hU0_cond : ∀ j : Fin 2, ‖(t * α₀) * ![β₀, β₁] j‖ < 1 := fun j ↦ by
    fin_cases j
    · exact h00
    · exact h01
  have hU1_cond : ∀ j : Fin 2, ‖(t * α₁) * ![β₀, β₁] j‖ < 1 := fun j ↦ by
    fin_cases j
    · exact h10
    · exact h11
  have hU0_norm := summable_norm_completeHomogEval_mul_pow hU0_cond
  have hU1_norm := summable_norm_completeHomogEval_mul_pow hU1_cond
  have hU0_sum : HasSum (fun k : ℕ ↦ (t * α₀) ^ k * completeHomogEval k ![β₀, β₁])
      ((1 - t * α₀ * β₀)⁻¹ * (1 - t * α₀ * β₁)⁻¹) := by
    have h := hasSum_completeHomogEval_mul_pow hU0_cond
    rwa [Fin.prod_univ_two] at h
  have hU1_sum : HasSum (fun k : ℕ ↦ (t * α₁) ^ k * completeHomogEval k ![β₀, β₁])
      ((1 - t * α₁ * β₀)⁻¹ * (1 - t * α₁ * β₁)⁻¹) := by
    have h := hasSum_completeHomogEval_mul_pow hU1_cond
    rwa [Fin.prod_univ_two] at h
  have hG10_sum := hasSum_geometric_of_norm_lt_one h10
  have hG01_sum := hasSum_geometric_of_norm_lt_one h01
  have hG10_norm : Summable (fun k : ℕ ↦ ‖(t * α₁ * β₀) ^ k‖) := by
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) h10
  have hG01_norm : Summable (fun k : ℕ ↦ ‖(t * α₀ * β₁) ^ k‖) := by
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) h01
  have hC1_norm := summable_norm_sum_mul_antidiagonal_of_summable_norm hU0_norm hG10_norm
  have hC2_norm := summable_norm_sum_mul_antidiagonal_of_summable_norm hG01_norm hU1_norm
  have hC1_sum : HasSum
      (fun k : ℕ ↦ ∑ p ∈ Finset.antidiagonal k,
        ((t * α₀) ^ p.1 * completeHomogEval p.1 ![β₀, β₁]) * (t * α₁ * β₀) ^ p.2)
      (((1 - t * α₀ * β₀)⁻¹ * (1 - t * α₀ * β₁)⁻¹) * (1 - t * α₁ * β₀)⁻¹) := by
    rw [← hU0_sum.tsum_eq, ← hG10_sum.tsum_eq,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hU0_norm hG10_norm]
    exact hC1_norm.of_norm.hasSum
  have hC2_sum : HasSum
      (fun k : ℕ ↦ ∑ p ∈ Finset.antidiagonal k,
        (t * α₀ * β₁) ^ p.1 * ((t * α₁) ^ p.2 * completeHomogEval p.2 ![β₀, β₁]))
      ((1 - t * α₀ * β₁)⁻¹ * ((1 - t * α₁ * β₀)⁻¹ * (1 - t * α₁ * β₁)⁻¹)) := by
    rw [← hG01_sum.tsum_eq, ← hU1_sum.tsum_eq,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hG01_norm hU1_norm]
    exact hC2_norm.of_norm.hasSum
  have hF_norm_succ : Summable (fun k : ℕ ↦
      ‖t ^ (k + 1) * completeHomogEval (k + 1) ![α₀, α₁] *
        completeHomogEval (k + 1) ![β₀, β₁]‖) := by
    have hmaj := (((summable_nat_add_iff 1).mpr hU0_norm).add (hC1_norm.mul_left
      ‖t * α₁ * β₀‖)).add (hC2_norm.mul_left ‖t * α₁ * β₁‖)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hmaj
    rw [molienJacquet_succ_eq_antidiagonal]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul (t * α₁ * β₁)]
    refine add_le_add ?_ le_rfl
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul (t * α₁ * β₀)]
  have hF_norm : Summable (fun k : ℕ ↦
      ‖t ^ k * completeHomogEval k ![α₀, α₁] * completeHomogEval k ![β₀, β₁]‖) :=
    (summable_nat_add_iff 1).mp hF_norm_succ
  refine ⟨hF_norm, ?_⟩
  have hU0_shift : HasSum (fun k : ℕ ↦ (t * α₀) ^ (k + 1) * completeHomogEval (k + 1) ![β₀, β₁])
      ((1 - t * α₀ * β₀)⁻¹ * (1 - t * α₀ * β₁)⁻¹ - 1) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hU0_sum
  have hF_shift := (((hU0_shift.add (hC1_sum.mul_left (t * α₁ * β₀))).add
    (hC2_sum.mul_left (t * α₁ * β₁))).congr_fun fun k ↦
      molienJacquet_succ_eq_antidiagonal t α₀ α₁ β₀ β₁ k)
  rw [← hasSum_nat_add_iff' 1]
  convert hF_shift using 1
  simp only [Finset.sum_range_one, pow_zero, completeHomogEval_zero, mul_one]
  field_simp [one_sub_ne_zero_of_norm_lt_one h00, one_sub_ne_zero_of_norm_lt_one h01,
    one_sub_ne_zero_of_norm_lt_one h10, one_sub_ne_zero_of_norm_lt_one h11]
  ring

theorem summable_norm_molienJacquet {t α₀ α₁ β₀ β₁ : ℂ} (h00 : ‖t * α₀ * β₀‖ < 1)
    (h01 : ‖t * α₀ * β₁‖ < 1) (h10 : ‖t * α₁ * β₀‖ < 1) (h11 : ‖t * α₁ * β₁‖ < 1) :
    Summable (fun k : ℕ ↦
      ‖t ^ k * completeHomogEval k ![α₀, α₁] * completeHomogEval k ![β₀, β₁]‖) :=
  (hasSum_and_norm_molienJacquet h00 h01 h10 h11).1

/-- **Restricted Two-Variable Cauchy / Molien–Jacquet Identity (`GL_2` Diagonal Summation)**:
`∑_{k=0}^∞ t^k h_k(α₀, α₁) h_k(β₀, β₁) = (1 - t^2 α₀ α₁ β₀ β₁) / ∏_{i, j} (1 - t α_i β_j)`
for all `(α₀, α₁)` and `(β₀, β₁)` (including coalescent Satake parameters `α₀ = α₁`). -/
theorem hasSum_molienJacquet {t α₀ α₁ β₀ β₁ : ℂ} (h00 : ‖t * α₀ * β₀‖ < 1)
    (h01 : ‖t * α₀ * β₁‖ < 1) (h10 : ‖t * α₁ * β₀‖ < 1) (h11 : ‖t * α₁ * β₁‖ < 1) :
    HasSum (fun k : ℕ ↦ t ^ k * completeHomogEval k ![α₀, α₁] * completeHomogEval k ![β₀, β₁])
      ((1 - t ^ 2 * α₀ * α₁ * β₀ * β₁) / ((1 - t * α₀ * β₀) * (1 - t * α₀ * β₁) *
        (1 - t * α₁ * β₀) * (1 - t * α₁ * β₁))) :=
  (hasSum_and_norm_molienJacquet h00 h01 h10 h11).2

theorem summable_molienJacquet {t α₀ α₁ β₀ β₁ : ℂ} (h00 : ‖t * α₀ * β₀‖ < 1)
    (h01 : ‖t * α₀ * β₁‖ < 1) (h10 : ‖t * α₁ * β₀‖ < 1) (h11 : ‖t * α₁ * β₁‖ < 1) :
    Summable (fun k : ℕ ↦ t ^ k * completeHomogEval k ![α₀, α₁] * completeHomogEval k ![β₀, β₁]) :=
  (hasSum_molienJacquet h00 h01 h10 h11).summable

theorem tsum_molienJacquet {t α₀ α₁ β₀ β₁ : ℂ} (h00 : ‖t * α₀ * β₀‖ < 1)
    (h01 : ‖t * α₀ * β₁‖ < 1) (h10 : ‖t * α₁ * β₀‖ < 1) (h11 : ‖t * α₁ * β₁‖ < 1) :
    (∑' k : ℕ, t ^ k * completeHomogEval k ![α₀, α₁] * completeHomogEval k ![β₀, β₁]) =
      (1 - t ^ 2 * α₀ * α₁ * β₀ * β₁) / ((1 - t * α₀ * β₀) * (1 - t * α₀ * β₁) *
        (1 - t * α₁ * β₀) * (1 - t * α₁ * β₁)) :=
  (hasSum_molienJacquet h00 h01 h10 h11).tsum_eq

/-- Automatic open-disk bound for the central-character factor `t^2 α₀ α₁ β₀ β₁`. -/
theorem norm_centralTwist_lt_one {t α₀ α₁ β₀ β₁ : ℂ}
    (h00 : ‖t * α₀ * β₀‖ < 1) (h11 : ‖t * α₁ * β₁‖ < 1) :
    ‖t ^ 2 * α₀ * α₁ * β₀ * β₁‖ < 1 := by
  rw [show t ^ 2 * α₀ * α₁ * β₀ * β₁ = (t * α₀ * β₀) * (t * α₁ * β₁) by ring, norm_mul]
  nlinarith [norm_nonneg (t * α₀ * β₀), norm_nonneg (t * α₁ * β₁)]

/-- Outer `r`-summation cancelling `(1 - t^2 α₀ α₁ β₀ β₁)` to yield the degree-`4` Euler factor. -/
theorem hasSum_twoRowSchur_cauchy_outer {t α₀ α₁ β₀ β₁ : ℂ} (h00 : ‖t * α₀ * β₀‖ < 1)
    (h01 : ‖t * α₀ * β₁‖ < 1) (h10 : ‖t * α₁ * β₀‖ < 1) (h11 : ‖t * α₁ * β₁‖ < 1) :
    HasSum (fun r : ℕ ↦ ∑' k : ℕ, (t ^ 2 * α₀ * α₁ * β₀ * β₁) ^ r *
        (t ^ k * completeHomogEval k ![α₀, α₁] * completeHomogEval k ![β₀, β₁]))
      (1 / ((1 - t * α₀ * β₀) * (1 - t * α₀ * β₁) * (1 - t * α₁ * β₀) * (1 - t * α₁ * β₁))) := by
  have hc := norm_centralTwist_lt_one h00 h11
  have hc_ne := one_sub_ne_zero_of_norm_lt_one hc
  have hgeom := (hasSum_geometric_of_norm_lt_one hc).mul_right (molienJacquetRatio t α₀ α₁ β₀ β₁)
  have heq_fun : (fun r : ℕ ↦ ∑' k : ℕ, (t ^ 2 * α₀ * α₁ * β₀ * β₁) ^ r *
        (t ^ k * completeHomogEval k ![α₀, α₁] * completeHomogEval k ![β₀, β₁])) =
      (fun r : ℕ ↦ (t ^ 2 * α₀ * α₁ * β₀ * β₁) ^ r * molienJacquetRatio t α₀ α₁ β₀ β₁) :=
    funext fun _ ↦ ((hasSum_molienJacquet h00 h01 h10 h11).mul_left _).tsum_eq
  rw [heq_fun]
  convert hgeom using 1
  rw [molienJacquetRatio, div_eq_mul_inv]
  linear_combination -((1 - t * α₀ * β₀) * (1 - t * α₀ * β₁) *
    (1 - t * α₁ * β₀) * (1 - t * α₁ * β₁))⁻¹ * inv_mul_cancel₀ hc_ne

/-- **Iterated Full Two-Row Schur Cauchy Identity (`GL_2 × GL_2`)**. -/
theorem tsum_twoRowSchur_cauchy_iterated {t α₀ α₁ β₀ β₁ : ℂ} (h00 : ‖t * α₀ * β₀‖ < 1)
    (h01 : ‖t * α₀ * β₁‖ < 1) (h10 : ‖t * α₁ * β₀‖ < 1) (h11 : ‖t * α₁ * β₁‖ < 1) :
    (∑' r : ℕ, ∑' k : ℕ, (t ^ 2 * α₀ * α₁ * β₀ * β₁) ^ r *
        t ^ k * completeHomogEval k ![α₀, α₁] * completeHomogEval k ![β₀, β₁]) =
      1 / ((1 - t * α₀ * β₀) * (1 - t * α₀ * β₁) * (1 - t * α₁ * β₀) * (1 - t * α₁ * β₁)) := by
  rw [← (hasSum_twoRowSchur_cauchy_outer h00 h01 h10 h11).tsum_eq]
  exact tsum_congr fun _ ↦ tsum_congr fun _ ↦ by ring

/-- **Joint `ℕ × ℕ` Two-Row Schur Cauchy Identity** over dominant weights `λ = (k + r, r)`. -/
theorem hasSum_twoRowSchur_cauchy_prod {t α₀ α₁ β₀ β₁ : ℂ} (h00 : ‖t * α₀ * β₀‖ < 1)
    (h01 : ‖t * α₀ * β₁‖ < 1) (h10 : ‖t * α₁ * β₀‖ < 1) (h11 : ‖t * α₁ * β₁‖ < 1) :
    HasSum (fun rk : ℕ × ℕ ↦
        t ^ (rk.2 + 2 * rk.1) * schurEval2 rk.2 rk.1 α₀ α₁ * schurEval2 rk.2 rk.1 β₀ β₁)
      (1 / ((1 - t * α₀ * β₀) * (1 - t * α₀ * β₁) * (1 - t * α₁ * β₀) * (1 - t * α₁ * β₁))) := by
  have hc := norm_centralTwist_lt_one h00 h11
  have hc_ne := one_sub_ne_zero_of_norm_lt_one hc
  have hgeom_sum := hasSum_geometric_of_norm_lt_one hc
  have hgeom_norm : Summable (fun r : ℕ ↦ ‖(t ^ 2 * α₀ * α₁ * β₀ * β₁) ^ r‖) := by
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hc
  have hmj_sum := hasSum_molienJacquet h00 h01 h10 h11
  have hmj_norm := summable_norm_molienJacquet h00 h01 h10 h11
  have hprod_norm : Summable (fun rk : ℕ × ℕ ↦ ‖(t ^ 2 * α₀ * α₁ * β₀ * β₁) ^ rk.1 *
      (t ^ rk.2 * completeHomogEval rk.2 ![α₀, α₁] * completeHomogEval rk.2 ![β₀, β₁])‖) := by
    simpa only [norm_mul] using
      Summable.mul_of_nonneg hgeom_norm hmj_norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hprod := HasSum.mul hgeom_sum hmj_sum hprod_norm.of_norm
  have hcancel : (1 - t ^ 2 * α₀ * α₁ * β₀ * β₁)⁻¹ * ((1 - t ^ 2 * α₀ * α₁ * β₀ * β₁) /
      ((1 - t * α₀ * β₀) * (1 - t * α₀ * β₁) * (1 - t * α₁ * β₀) * (1 - t * α₁ * β₁))) =
      1 / ((1 - t * α₀ * β₀) * (1 - t * α₀ * β₁) * (1 - t * α₁ * β₀) * (1 - t * α₁ * β₁)) := by
    rw [div_eq_mul_inv, one_div]
    linear_combination ((1 - t * α₀ * β₀) * (1 - t * α₀ * β₁) *
      (1 - t * α₁ * β₀) * (1 - t * α₁ * β₁))⁻¹ * inv_mul_cancel₀ hc_ne
  rw [← hcancel]
  refine hprod.congr_fun fun rk ↦ ?_
  simp only [schurEval2, pow_add, pow_mul, mul_pow]
  ring

theorem tsum_twoRowSchur_cauchy_prod {t α₀ α₁ β₀ β₁ : ℂ} (h00 : ‖t * α₀ * β₀‖ < 1)
    (h01 : ‖t * α₀ * β₁‖ < 1) (h10 : ‖t * α₁ * β₀‖ < 1) (h11 : ‖t * α₁ * β₁‖ < 1) :
    (∑' rk : ℕ × ℕ,
      t ^ (rk.2 + 2 * rk.1) * schurEval2 rk.2 rk.1 α₀ α₁ * schurEval2 rk.2 rk.1 β₀ β₁) =
      1 / ((1 - t * α₀ * β₀) * (1 - t * α₀ * β₁) * (1 - t * α₁ * β₀) * (1 - t * α₁ * β₁)) :=
  (hasSum_twoRowSchur_cauchy_prod h00 h01 h10 h11).tsum_eq

/-! ### 4. Unilateral & Bilateral Macdonald Spherical Summation (`GL_1 × GL_2`) -/

/-- Singularity-free Macdonald spherical coefficient on the positive `GL_2` Cartan ray for inverse
residue cardinality `qInv = q⁻¹` and Satake parameters `(b₀, b₁)`. -/
noncomputable def macdonaldKernel2 (qInv b₀ b₁ : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => (b₀ + b₁) / (1 + qInv)
  | k + 2 =>
      (completeHomogEval (k + 2) ![b₀, b₁] -
        qInv * b₀ * b₁ * completeHomogEval k ![b₀, b₁]) / (1 + qInv)

@[simp] theorem macdonaldKernel2_zero (qInv b₀ b₁ : ℂ) : macdonaldKernel2 qInv b₀ b₁ 0 = 1 := rfl

@[simp] theorem macdonaldKernel2_one (qInv b₀ b₁ : ℂ) :
    macdonaldKernel2 qInv b₀ b₁ 1 = (b₀ + b₁) / (1 + qInv) := rfl

@[simp] theorem macdonaldKernel2_add_two (qInv b₀ b₁ : ℂ) (k : ℕ) :
    macdonaldKernel2 qInv b₀ b₁ (k + 2) =
      (completeHomogEval (k + 2) ![b₀, b₁] -
        qInv * b₀ * b₁ * completeHomogEval k ![b₀, b₁]) / (1 + qInv) := rfl

/-- Weyl-group symmetry of `macdonaldKernel2` in `(b₀, b₁)`. -/
theorem macdonaldKernel2_swap (qInv b₀ b₁ : ℂ) (k : ℕ) :
    macdonaldKernel2 qInv b₁ b₀ k = macdonaldKernel2 qInv b₀ b₁ k := by
  match k with
  | 0 => rfl
  | 1 => simp only [macdonaldKernel2_one, add_comm b₁ b₀]
  | m + 2 =>
    simp only [macdonaldKernel2_add_two, completeHomogEval_pair_comm, mul_comm b₁ b₀, mul_assoc]

/-- Whittaker / Casselman–Shalika limit `qInv = 0`. -/
@[simp] theorem macdonaldKernel2_zero_qInv (b₀ b₁ : ℂ) (k : ℕ) :
    macdonaldKernel2 0 b₀ b₁ k = completeHomogEval k ![b₀, b₁] := by
  match k with
  | 0 => simp
  | 1 =>
    rw [macdonaldKernel2_one, completeHomogEval_one, Fin.sum_univ_two]
    simp
  | m + 2 => simp

/-- Degree-`k` scalar homogeneity of `macdonaldKernel2` in `(b₀, b₁)`. -/
theorem macdonaldKernel2_smul (qInv c b₀ b₁ : ℂ) (k : ℕ) :
    macdonaldKernel2 qInv (c * b₀) (c * b₁) k = c ^ k * macdonaldKernel2 qInv b₀ b₁ k := by
  match k with
  | 0 => simp
  | 1 =>
    simp only [macdonaldKernel2_one, pow_one]
    ring
  | m + 2 =>
    simp only [macdonaldKernel2_add_two, fin2_smul_eq, completeHomogEval_smul]
    ring

/-- Macdonald's `c`-function formula without denominator singularities. -/
theorem sub_mul_macdonaldKernel2_succ (qInv b₀ b₁ : ℂ) (k : ℕ) (hq : 1 + qInv ≠ 0) :
    (b₀ - b₁) * (1 + qInv) * macdonaldKernel2 qInv b₀ b₁ (k + 1) =
      b₀ ^ (k + 1) * (b₀ - qInv * b₁) - b₁ ^ (k + 1) * (b₁ - qInv * b₀) := by
  match k with
  | 0 =>
    rw [macdonaldKernel2_one, mul_assoc, mul_div_cancel₀ _ hq]
    ring
  | m + 1 =>
    rw [macdonaldKernel2_add_two, mul_assoc, mul_div_cancel₀ _ hq]
    linear_combination sub_mul_completeHomogEval_pair (m + 2) b₀ b₁ -
      qInv * b₀ * b₁ * sub_mul_completeHomogEval_pair m b₀ b₁

/-- Contragredient central-twist symmetry `(b₀ b₁)^k Φ_k(b₀⁻¹, b₁⁻¹) = Φ_k(b₀, b₁)`. -/
theorem mul_pow_macdonaldKernel2_inv (qInv : ℂ) {b₀ b₁ : ℂ} (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0)
    (k : ℕ) :
    (b₀ * b₁) ^ k * macdonaldKernel2 qInv b₀⁻¹ b₁⁻¹ k = macdonaldKernel2 qInv b₀ b₁ k := by
  have hscale := macdonaldKernel2_smul qInv (b₀ * b₁) b₀⁻¹ b₁⁻¹ k
  have hb0 : (b₀ * b₁) * b₀⁻¹ = b₁ := by field_simp [hb₀]
  have hb1 : (b₀ * b₁) * b₁⁻¹ = b₀ := by field_simp [hb₁]
  rw [hb0, hb1, macdonaldKernel2_swap] at hscale
  exact hscale.symm

private theorem hasSum_and_norm_macdonaldKernel2_mul_pow {qInv z b₀ b₁ : ℂ}
    (hb₀ : ‖z * b₀‖ < 1) (hb₁ : ‖z * b₁‖ < 1) (hq : 1 + qInv ≠ 0) :
    Summable (fun k : ℕ ↦ ‖z ^ k * macdonaldKernel2 qInv b₀ b₁ k‖) ∧
      HasSum (fun k : ℕ ↦ z ^ k * macdonaldKernel2 qInv b₀ b₁ k)
        (((1 + qInv) - qInv * z * (b₀ + b₁)) /
          ((1 + qInv) * (1 - z * b₀) * (1 - z * b₁))) := by
  have hcond : ∀ j : Fin 2, ‖z * ![b₀, b₁] j‖ < 1 := fun j ↦ by
    fin_cases j
    · exact hb₀
    · exact hb₁
  have hH_norm := summable_norm_completeHomogEval_mul_pow hcond
  have hH_sum : HasSum (fun k : ℕ ↦ z ^ k * completeHomogEval k ![b₀, b₁])
      ((1 - z * b₀)⁻¹ * (1 - z * b₁)⁻¹) := by
    have h := hasSum_completeHomogEval_mul_pow hcond
    rwa [Fin.prod_univ_two] at h
  have htail_eq : ∀ m : ℕ,
      z ^ (m + 2) * macdonaldKernel2 qInv b₀ b₁ (m + 2) =
        (1 + qInv)⁻¹ * (z ^ (m + 2) * completeHomogEval (m + 2) ![b₀, b₁]) -
          ((1 + qInv)⁻¹ * qInv * b₀ * b₁ * z ^ 2) *
            (z ^ m * completeHomogEval m ![b₀, b₁]) := fun m ↦ by
    rw [macdonaldKernel2_add_two, div_eq_mul_inv]
    ring
  have hnorm_shift : Summable (fun m : ℕ ↦
      ‖z ^ (m + 2) * macdonaldKernel2 qInv b₀ b₁ (m + 2)‖) := by
    have hmaj := (((summable_nat_add_iff 2).mpr hH_norm).mul_left ‖(1 + qInv)⁻¹‖).add
      (hH_norm.mul_left ‖(1 + qInv)⁻¹ * qInv * b₀ * b₁ * z ^ 2‖)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hmaj
    rw [htail_eq m]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul (1 + qInv)⁻¹, norm_mul ((1 + qInv)⁻¹ * qInv * b₀ * b₁ * z ^ 2)]
  have hnorm : Summable (fun k : ℕ ↦ ‖z ^ k * macdonaldKernel2 qInv b₀ b₁ k‖) :=
    (summable_nat_add_iff 2).mp hnorm_shift
  refine ⟨hnorm, ?_⟩
  have hH_shift2 : HasSum (fun m : ℕ ↦ z ^ (m + 2) * completeHomogEval (m + 2) ![b₀, b₁])
      ((1 - z * b₀)⁻¹ * (1 - z * b₁)⁻¹ - (1 + z * (b₀ + b₁))) := by
    have h := (hasSum_nat_add_iff' 2).mpr hH_sum
    have h1 : completeHomogEval 1 ![b₀, b₁] = b₀ + b₁ := by
      rw [completeHomogEval_one, Fin.sum_univ_two]
      rfl
    simpa [Finset.sum_range_succ, h1] using h
  have hsum_shift2 := (((hH_shift2.mul_left (1 + qInv)⁻¹).sub
    (hH_sum.mul_left ((1 + qInv)⁻¹ * qInv * b₀ * b₁ * z ^ 2))).congr_fun htail_eq)
  rw [← hasSum_nat_add_iff' 2]
  convert hsum_shift2 using 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    macdonaldKernel2_zero, macdonaldKernel2_one, mul_one]
  field_simp [hq, one_sub_ne_zero_of_norm_lt_one hb₀, one_sub_ne_zero_of_norm_lt_one hb₁]
  ring

theorem summable_norm_macdonaldKernel2_mul_pow {qInv z b₀ b₁ : ℂ}
    (hb₀ : ‖z * b₀‖ < 1) (hb₁ : ‖z * b₁‖ < 1) (hq : 1 + qInv ≠ 0) :
    Summable (fun k : ℕ ↦ ‖z ^ k * macdonaldKernel2 qInv b₀ b₁ k‖) :=
  (hasSum_and_norm_macdonaldKernel2_mul_pow hb₀ hb₁ hq).1

/-- **Unilateral Macdonald Spherical Generating Function**: quadratic `z^2` numerator terms cancel
identically, giving `((1 + qInv) - qInv z (b₀ + b₁)) / ((1 + qInv)(1 - z b₀)(1 - z b₁))`. -/
theorem hasSum_macdonaldKernel2_mul_pow {qInv z b₀ b₁ : ℂ}
    (hb₀ : ‖z * b₀‖ < 1) (hb₁ : ‖z * b₁‖ < 1) (hq : 1 + qInv ≠ 0) :
    HasSum (fun k : ℕ ↦ z ^ k * macdonaldKernel2 qInv b₀ b₁ k)
      (((1 + qInv) - qInv * z * (b₀ + b₁)) /
        ((1 + qInv) * (1 - z * b₀) * (1 - z * b₁))) :=
  (hasSum_and_norm_macdonaldKernel2_mul_pow hb₀ hb₁ hq).2

theorem summable_macdonaldKernel2_mul_pow {qInv z b₀ b₁ : ℂ}
    (hb₀ : ‖z * b₀‖ < 1) (hb₁ : ‖z * b₁‖ < 1) (hq : 1 + qInv ≠ 0) :
    Summable (fun k : ℕ ↦ z ^ k * macdonaldKernel2 qInv b₀ b₁ k) :=
  (hasSum_macdonaldKernel2_mul_pow hb₀ hb₁ hq).summable

theorem tsum_macdonaldKernel2_mul_pow {qInv z b₀ b₁ : ℂ}
    (hb₀ : ‖z * b₀‖ < 1) (hb₁ : ‖z * b₁‖ < 1) (hq : 1 + qInv ≠ 0) :
    (∑' k : ℕ, z ^ k * macdonaldKernel2 qInv b₀ b₁ k) =
      ((1 + qInv) - qInv * z * (b₀ + b₁)) /
        ((1 + qInv) * (1 - z * b₀) * (1 - z * b₁)) :=
  (hasSum_macdonaldKernel2_mul_pow hb₀ hb₁ hq).tsum_eq

/-- Bilateral `ℤ`-indexed Macdonald spherical integrand on `F^× / O_F^× ≃ ℤ`. -/
noncomputable def bilateralMacdonaldTerm (z w qInv b₀ b₁ : ℂ) : ℤ → ℂ
  | Int.ofNat k => z ^ k * macdonaldKernel2 qInv b₀ b₁ k
  | Int.negSucc k => w ^ (k + 1) * macdonaldKernel2 qInv b₀ b₁ (k + 1)

@[simp] theorem bilateralMacdonaldTerm_ofNat (z w qInv b₀ b₁ : ℂ) (k : ℕ) :
    bilateralMacdonaldTerm z w qInv b₀ b₁ (k : ℤ) = z ^ k * macdonaldKernel2 qInv b₀ b₁ k := rfl

@[simp] theorem bilateralMacdonaldTerm_negSucc (z w qInv b₀ b₁ : ℂ) (k : ℕ) :
    bilateralMacdonaldTerm z w qInv b₀ b₁ (Int.negSucc k) =
      w ^ (k + 1) * macdonaldKernel2 qInv b₀ b₁ (k + 1) := rfl

private def intSplitEquiv : ℕ ⊕ ℕ ≃ ℤ where
  toFun
    | Sum.inl k => (k : ℤ)
    | Sum.inr k => Int.negSucc k
  invFun
    | Int.ofNat k => Sum.inl k
    | Int.negSucc k => Sum.inr k
  left_inv x := by
    cases x with
    | inl _ => rfl
    | inr _ => rfl
  right_inv n := by
    cases n with
    | ofNat _ => rfl
    | negSucc _ => rfl

/-- Bilateral `ℤ`-summation of `bilateralMacdonaldTerm`. -/
theorem hasSum_int_bilateralMacdonaldTerm {z w qInv b₀ b₁ : ℂ}
    (hz₀ : ‖z * b₀‖ < 1) (hz₁ : ‖z * b₁‖ < 1)
    (hw₀ : ‖w * b₀‖ < 1) (hw₁ : ‖w * b₁‖ < 1) (hq : 1 + qInv ≠ 0) :
    HasSum (bilateralMacdonaldTerm z w qInv b₀ b₁)
      (((1 + qInv) - qInv * z * (b₀ + b₁)) / ((1 + qInv) * (1 - z * b₀) * (1 - z * b₁)) +
        ((1 + qInv) - qInv * w * (b₀ + b₁)) / ((1 + qInv) * (1 - w * b₀) * (1 - w * b₁)) - 1) := by
  have hpos := hasSum_macdonaldKernel2_mul_pow hz₀ hz₁ hq
  have hneg : HasSum (fun k : ℕ ↦ w ^ (k + 1) * macdonaldKernel2 qInv b₀ b₁ (k + 1))
      (((1 + qInv) - qInv * w * (b₀ + b₁)) /
        ((1 + qInv) * (1 - w * b₀) * (1 - w * b₁)) - 1) := by
    simpa using (hasSum_nat_add_iff' 1).mpr (hasSum_macdonaldKernel2_mul_pow hw₀ hw₁ hq)
  rw [← intSplitEquiv.hasSum_iff, add_sub_assoc]
  exact HasSum.sum (f := bilateralMacdonaldTerm z w qInv b₀ b₁ ∘ intSplitEquiv) hpos hneg

/-- General two-ray rational formula for `(∑' k, z^k Φ_k) + (∑' k, w^k Φ_k) - 1`. -/
theorem tsum_bilateral_macdonaldKernel2_general {z w qInv b₀ b₁ : ℂ}
    (hz₀ : ‖z * b₀‖ < 1) (hz₁ : ‖z * b₁‖ < 1)
    (hw₀ : ‖w * b₀‖ < 1) (hw₁ : ‖w * b₁‖ < 1) (hq : 1 + qInv ≠ 0) :
    (∑' k : ℕ, z ^ k * macdonaldKernel2 qInv b₀ b₁ k) +
        (∑' k : ℕ, w ^ k * macdonaldKernel2 qInv b₀ b₁ k) - 1 =
      ((1 + qInv) - qInv * z * (b₀ + b₁)) / ((1 + qInv) * (1 - z * b₀) * (1 - z * b₁)) +
        ((1 + qInv) - qInv * w * (b₀ + b₁)) / ((1 + qInv) * (1 - w * b₀) * (1 - w * b₁)) - 1 := by
  rw [tsum_macdonaldKernel2_mul_pow hz₀ hz₁ hq, tsum_macdonaldKernel2_mul_pow hw₀ hw₁ hq]

/-- Unramified local GGP numerator `L(1/2, π × χ) L(1/2, π̃ × χ⁻¹)` for `GL_1 × GL_2`. -/
noncomputable def localRankinSelbergGL12 (v a b₀ b₁ : ℂ) : ℂ :=
  ((1 - a * b₀ * v) * (1 - a * b₁ * v) * (1 - a⁻¹ * b₀⁻¹ * v) * (1 - a⁻¹ * b₁⁻¹ * v))⁻¹

/-- Unramified local adjoint `L`-factor `L(1, π, Ad_{PGL_2})`. -/
noncomputable def localAdjointPGL2 (qInv b₀ b₁ : ℂ) : ℂ :=
  ((1 - qInv) * (1 - qInv * b₀ * b₁⁻¹) * (1 - qInv * b₁ * b₀⁻¹))⁻¹

/-- Normalized local zeta quotient `ζ_F(2) / ζ_F(1) = (1 + q⁻¹)⁻¹`. -/
noncomputable def localZetaRatioGL2 (qInv : ℂ) : ℂ := (1 + qInv)⁻¹

/-- **Square-Root-Free Bilateral Macdonald GGP Factorization** under `z * w * b₀ * b₁ = qInv`. -/
theorem tsum_bilateral_macdonaldKernel2_of_mul_eq_qInv {z w qInv b₀ b₁ : ℂ}
    (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0) (hq : 1 + qInv ≠ 0) (hzw : z * w * b₀ * b₁ = qInv)
    (hz₀ : ‖z * b₀‖ < 1) (hz₁ : ‖z * b₁‖ < 1)
    (hw₀ : ‖w * b₀‖ < 1) (hw₁ : ‖w * b₁‖ < 1) :
    (∑' k : ℕ, z ^ k * macdonaldKernel2 qInv b₀ b₁ k) +
        (∑' k : ℕ, w ^ k * macdonaldKernel2 qInv b₀ b₁ k) - 1 =
      (1 - qInv) * (1 - qInv * b₀ * b₁⁻¹) * (1 - qInv * b₁ * b₀⁻¹) /
        ((1 + qInv) * (1 - z * b₀) * (1 - z * b₁) * (1 - w * b₀) * (1 - w * b₁)) := by
  have hq' : 1 + z * w * b₀ * b₁ ≠ 0 := by rwa [hzw]
  rw [tsum_bilateral_macdonaldKernel2_general hz₀ hz₁ hw₀ hw₁ hq, ← hzw]
  field_simp [hb₀, hb₁, hq', one_sub_ne_zero_of_norm_lt_one hz₀,
    one_sub_ne_zero_of_norm_lt_one hz₁, one_sub_ne_zero_of_norm_lt_one hw₀,
    one_sub_ne_zero_of_norm_lt_one hw₁]
  ring

/-- **Bilateral Macdonald Spherical Summation Identity (Harris 2014 Prop. 2.11 / Liu 2016
Thm. 2.10 `GL_1 × GL_2` / Split `U_1 × U_2` Prototype)** at `z = a * v` and
`w = (a * b₀ * b₁)⁻¹ * v` (`qInv = v^2`). -/
theorem tsum_bilateral_macdonaldKernel2_ggp_ratio {v a b₀ b₁ : ℂ}
    (ha : a ≠ 0) (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0) (hq : 1 + v ^ 2 ≠ 0)
    (hz₀ : ‖a * b₀ * v‖ < 1) (hz₁ : ‖a * b₁ * v‖ < 1)
    (hw₀ : ‖a⁻¹ * b₀⁻¹ * v‖ < 1) (hw₁ : ‖a⁻¹ * b₁⁻¹ * v‖ < 1) :
    (∑' k : ℕ, (a * v) ^ k * macdonaldKernel2 (v ^ 2) b₀ b₁ k) +
        (∑' k : ℕ, ((a * b₀ * b₁)⁻¹ * v) ^ k * macdonaldKernel2 (v ^ 2) b₀ b₁ k) - 1 =
      (1 - v ^ 2) * (1 - v ^ 2 * b₀ * b₁⁻¹) * (1 - v ^ 2 * b₁ * b₀⁻¹) /
        ((1 + v ^ 2) * (1 - a * b₀ * v) * (1 - a * b₁ * v) *
          (1 - a⁻¹ * b₀⁻¹ * v) * (1 - a⁻¹ * b₁⁻¹ * v)) := by
  have hz0' : ‖(a * v) * b₀‖ < 1 := by rwa [show (a * v) * b₀ = a * b₀ * v by ring]
  have hz1' : ‖(a * v) * b₁‖ < 1 := by rwa [show (a * v) * b₁ = a * b₁ * v by ring]
  have hw_b0 : ((a * b₀ * b₁)⁻¹ * v) * b₀ = a⁻¹ * b₁⁻¹ * v := by field_simp [ha, hb₀, hb₁]
  have hw_b1 : ((a * b₀ * b₁)⁻¹ * v) * b₁ = a⁻¹ * b₀⁻¹ * v := by field_simp [ha, hb₀, hb₁]
  have hw0' : ‖((a * b₀ * b₁)⁻¹ * v) * b₀‖ < 1 := by rwa [hw_b0]
  have hw1' : ‖((a * b₀ * b₁)⁻¹ * v) * b₁‖ < 1 := by rwa [hw_b1]
  have hzw : (a * v) * ((a * b₀ * b₁)⁻¹ * v) * b₀ * b₁ = v ^ 2 := by field_simp [ha, hb₀, hb₁]
  rw [tsum_bilateral_macdonaldKernel2_of_mul_eq_qInv hb₀ hb₁ hq hzw hz0' hz1' hw0' hw1',
    show (a * v) * b₀ = a * b₀ * v by ring, show (a * v) * b₁ = a * b₁ * v by ring, hw_b0, hw_b1]
  ring_nf

/-- Named local Euler-factor form of `HasSum` over `ℤ` for the bilateral Macdonald series. -/
theorem hasSum_int_bilateralMacdonaldTerm_ggp_ratio {v a b₀ b₁ : ℂ}
    (ha : a ≠ 0) (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0)
    (hq : 1 + v ^ 2 ≠ 0) (hadj : localAdjointPGL2 (v ^ 2) b₀ b₁ ≠ 0)
    (hz₀ : ‖a * b₀ * v‖ < 1) (hz₁ : ‖a * b₁ * v‖ < 1)
    (hw₀ : ‖a⁻¹ * b₀⁻¹ * v‖ < 1) (hw₁ : ‖a⁻¹ * b₁⁻¹ * v‖ < 1) :
    HasSum (bilateralMacdonaldTerm (a * v) ((a * b₀ * b₁)⁻¹ * v) (v ^ 2) b₀ b₁)
      (localZetaRatioGL2 (v ^ 2) * localRankinSelbergGL12 v a b₀ b₁ /
        localAdjointPGL2 (v ^ 2) b₀ b₁) := by
  have hz0' : ‖(a * v) * b₀‖ < 1 := by rwa [show (a * v) * b₀ = a * b₀ * v by ring]
  have hz1' : ‖(a * v) * b₁‖ < 1 := by rwa [show (a * v) * b₁ = a * b₁ * v by ring]
  have hw0' : ‖((a * b₀ * b₁)⁻¹ * v) * b₀‖ < 1 := by
    rwa [show ((a * b₀ * b₁)⁻¹ * v) * b₀ = a⁻¹ * b₁⁻¹ * v by field_simp [ha, hb₀, hb₁]]
  have hw1' : ‖((a * b₀ * b₁)⁻¹ * v) * b₁‖ < 1 := by
    rwa [show ((a * b₀ * b₁)⁻¹ * v) * b₁ = a⁻¹ * b₀⁻¹ * v by field_simp [ha, hb₀, hb₁]]
  have hsum := hasSum_int_bilateralMacdonaldTerm hz0' hz1' hw0' hw1' hq
  rw [← tsum_bilateral_macdonaldKernel2_general hz0' hz1' hw0' hw1' hq,
    tsum_bilateral_macdonaldKernel2_ggp_ratio ha hb₀ hb₁ hq hz₀ hz₁ hw₀ hw₁] at hsum
  convert hsum using 1
  have hadj_prod :
      (1 - v ^ 2) * (1 - v ^ 2 * b₀ * b₁⁻¹) * (1 - v ^ 2 * b₁ * b₀⁻¹) ≠ 0 := fun h0 ↦ by
    apply hadj
    rw [localAdjointPGL2, h0, inv_zero]
  rw [localZetaRatioGL2, localRankinSelbergGL12, localAdjointPGL2, div_inv_eq_mul]
  field_simp [hq, hadj_prod]

/-! ### 5. Concrete Rational Evaluations (`q = 2, 4`) & Sharpness Counterexamples -/

private theorem tendsto_norm_zero_of_summable {f : ℕ → ℂ} (hf : Summable f) :
    Filter.Tendsto (fun k ↦ ‖f k‖) Filter.atTop (nhds 0) := by
  simpa using hf.tendsto_atTop_zero.norm

/-- Exact rational check of the Molien–Jacquet diagonal series at `α = β = (1, 1), t = 1/2`:
`∑_{k=0}^∞ (k + 1)^2 (1/2)^k = (1 - 1/4) / (1/2)^4 = 12`. -/
theorem hasSum_molienJacquet_ones_half :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℂ) ^ 2) * ((1 / 2 : ℂ) ^ k)) 12 := by
  have hlt : ‖(1 / 2 : ℂ) * 1 * 1‖ < 1 := by norm_num
  have h := hasSum_molienJacquet hlt hlt hlt hlt
  have hval :
      (1 - (1 / 2 : ℂ) ^ 2 * 1 * 1 * 1 * 1) /
        ((1 - (1 / 2 : ℂ) * 1 * 1) * (1 - (1 / 2 : ℂ) * 1 * 1) *
          (1 - (1 / 2 : ℂ) * 1 * 1) * (1 - (1 / 2 : ℂ) * 1 * 1)) = 12 := by norm_num
  rw [hval] at h
  refine h.congr_fun fun k ↦ ?_
  rw [completeHomogEval_ones_fin_two]
  ring

theorem tsum_molienJacquet_ones_half :
    (∑' k : ℕ, (1 / 2 : ℂ) ^ k * completeHomogEval k ![1, 1] * completeHomogEval k ![1, 1]) =
      12 := by
  have hlt : ‖(1 / 2 : ℂ) * 1 * 1‖ < 1 := by norm_num
  rw [tsum_molienJacquet hlt hlt hlt hlt]
  norm_num

/-- Full two-row Schur Cauchy check at `α = β = (1, 1), t = 1/2`: `(1/2)⁻⁴ = 16`. -/
theorem tsum_twoRowSchur_ones_half :
    (∑' rk : ℕ × ℕ,
      (1 / 2 : ℂ) ^ (rk.2 + 2 * rk.1) *
        schurEval2 rk.2 rk.1 1 1 * schurEval2 rk.2 rk.1 1 1) = 16 := by
  have hlt : ‖(1 / 2 : ℂ) * 1 * 1‖ < 1 := by norm_num
  rw [tsum_twoRowSchur_cauchy_prod hlt hlt hlt hlt]
  norm_num

/-- Unilateral Macdonald evaluation at `q = 4` (`qInv = 1/4, z = 1/2, b₀ = b₁ = 1`): `16 / 5`. -/
theorem hasSum_macdonaldKernel2_q4_unilateral :
    HasSum (fun k : ℕ ↦ (1 / 2 : ℂ) ^ k * macdonaldKernel2 (1 / 4) 1 1 k) (16 / 5) := by
  have hlt : ‖(1 / 2 : ℂ) * 1‖ < 1 := by norm_num
  convert hasSum_macdonaldKernel2_mul_pow hlt hlt (by norm_num : (1 : ℂ) + 1 / 4 ≠ 0) using 1
  norm_num

theorem tsum_macdonaldKernel2_q4_unilateral :
    (∑' k : ℕ, (1 / 2 : ℂ) ^ k * macdonaldKernel2 (1 / 4) 1 1 k) = 16 / 5 :=
  hasSum_macdonaldKernel2_q4_unilateral.tsum_eq

/-- Bilateral Macdonald GGP evaluation at `q = 4` (`v = 1/2, a = b₀ = b₁ = 1`): `27 / 5`. -/
theorem hasSum_int_bilateralMacdonald_q4 :
    HasSum (bilateralMacdonaldTerm (1 / 2) (1 / 2) (1 / 4) 1 1) (27 / 5) := by
  have hlt : ‖(1 / 2 : ℂ) * 1‖ < 1 := by norm_num
  convert hasSum_int_bilateralMacdonaldTerm hlt hlt hlt hlt
    (by norm_num : (1 : ℂ) + 1 / 4 ≠ 0) using 1
  norm_num

theorem tsum_bilateral_macdonaldKernel2_q4 :
    (∑' k : ℕ, (1 / 2 : ℂ) ^ k * macdonaldKernel2 (1 / 4) 1 1 k) +
      (∑' k : ℕ, (1 / 2 : ℂ) ^ k * macdonaldKernel2 (1 / 4) 1 1 k) - 1 = 27 / 5 := by
  rw [tsum_macdonaldKernel2_q4_unilateral]
  norm_num

/-- Rational Macdonald evaluations at `q = 2` (`qInv = 1/2, b₀ = b₁ = 1, z = 3/4, w = 2/3`). -/
theorem tsum_macdonaldKernel2_q2_unilateral_pos :
    (∑' k : ℕ, (3 / 4 : ℂ) ^ k * macdonaldKernel2 (1 / 2) 1 1 k) = 8 := by
  rw [tsum_macdonaldKernel2_mul_pow (by norm_num : ‖(3 / 4 : ℂ) * 1‖ < 1)
    (by norm_num : ‖(3 / 4 : ℂ) * 1‖ < 1) (by norm_num : (1 : ℂ) + 1 / 2 ≠ 0)]
  norm_num

theorem tsum_macdonaldKernel2_q2_unilateral_neg :
    (∑' k : ℕ, (2 / 3 : ℂ) ^ k * macdonaldKernel2 (1 / 2) 1 1 k) = 5 := by
  rw [tsum_macdonaldKernel2_mul_pow (by norm_num : ‖(2 / 3 : ℂ) * 1‖ < 1)
    (by norm_num : ‖(2 / 3 : ℂ) * 1‖ < 1) (by norm_num : (1 : ℂ) + 1 / 2 ≠ 0)]
  norm_num

theorem tsum_bilateral_macdonaldKernel2_q2 :
    (∑' k : ℕ, (3 / 4 : ℂ) ^ k * macdonaldKernel2 (1 / 2) 1 1 k) +
      (∑' k : ℕ, (2 / 3 : ℂ) ^ k * macdonaldKernel2 (1 / 2) 1 1 k) - 1 = 12 := by
  rw [tsum_macdonaldKernel2_q2_unilateral_pos, tsum_macdonaldKernel2_q2_unilateral_neg]
  norm_num

/-- Boundary divergence in `n = 1` variable whenever `1 ≤ ‖z * β 0‖`. -/
theorem not_summable_completeHomogEval_fin_one_of_one_le_norm {z : ℂ} {β : Fin 1 → ℂ}
    (hge : 1 ≤ ‖z * β 0‖) :
    ¬ Summable (fun k : ℕ ↦ z ^ k * completeHomogEval k β) := by
  intro hs
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_norm_zero_of_summable hs) (1 / 2) (by norm_num)
  have hlt : ‖z ^ N * completeHomogEval N β‖ < 1 / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN N le_rfl
  have hpow : 1 ≤ ‖z ^ N * completeHomogEval N β‖ := by
    rw [completeHomogEval_fin_one, ← mul_pow, norm_pow]
    exact one_le_pow₀ hge
  linarith

private theorem summable_completeHomogEval_tail {m : ℕ} {z : ℂ} {β : Fin (m + 1) → ℂ}
    (hf : Summable (fun k : ℕ ↦ z ^ k * completeHomogEval k β)) :
    Summable (fun k : ℕ ↦ z ^ k * completeHomogEval k (Fin.tail β)) := by
  have hdiff : Summable (fun k : ℕ ↦
      z ^ (k + 1) * completeHomogEval (k + 1) (Fin.tail β)) := by
    refine (((summable_nat_add_iff 1).mpr hf).sub (hf.mul_left (z * β 0))).congr fun k ↦ ?_
    rw [completeHomogEval_succ]
    ring
  exact (summable_nat_add_iff 1).mp hdiff

private theorem norm_lt_one_of_summable_completeHomogEval :
    ∀ {n : ℕ} {z : ℂ} {β : Fin n → ℂ},
      Summable (fun k : ℕ ↦ z ^ k * completeHomogEval k β) → ∀ j : Fin n, ‖z * β j‖ < 1
  | 0, _, _, _, j => Fin.elim0 j
  | 1, _, _, hf, j => by
    rw [Fin.eq_zero j]
    by_contra hnot
    exact not_summable_completeHomogEval_fin_one_of_one_le_norm (le_of_not_gt hnot) hf
  | m + 2, z, β, hf, j => by
    have htail := norm_lt_one_of_summable_completeHomogEval (summable_completeHomogEval_tail hf)
    refine Fin.cases ?_ (fun i ↦ htail i) j
    let σ : Fin (m + 2) ≃ Fin (m + 2) := Equiv.swap 0 1
    have hfσ : Summable (fun k : ℕ ↦ z ^ k * completeHomogEval k (β ∘ σ)) :=
      hf.congr fun k ↦ congrArg (z ^ k * ·) (completeHomogEval_comp_equiv σ k β).symm
    simpa [σ, Fin.tail] using
      norm_lt_one_of_summable_completeHomogEval (summable_completeHomogEval_tail hfσ) 0

/-- **Multivariate Boundary Divergence (`GL_1 × GL_n`)** whenever `1 ≤ ‖z * β j₀‖`. -/
theorem not_summable_completeHomogEval_mul_pow_of_one_le_norm {n : ℕ} {z : ℂ} {β : Fin n → ℂ}
    {j₀ : Fin n} (hge : 1 ≤ ‖z * β j₀‖) :
    ¬ Summable (fun k : ℕ ↦ z ^ k * completeHomogEval k β) := fun hf ↦
  not_lt_of_ge hge (norm_lt_one_of_summable_completeHomogEval hf j₀)

/-- **Exact Convergence-Domain Equivalence for `completeHomogEval`**. -/
theorem summable_completeHomogEval_mul_pow_iff {n : ℕ} {z : ℂ} {β : Fin n → ℂ} :
    Summable (fun k : ℕ ↦ z ^ k * completeHomogEval k β) ↔ ∀ j : Fin n, ‖z * β j‖ < 1 :=
  ⟨norm_lt_one_of_summable_completeHomogEval, summable_completeHomogEval_mul_pow⟩

/-- Boundary divergence of the coincidental Molien–Jacquet series whenever `1 ≤ ‖t‖`. -/
theorem not_summable_molienJacquet_ones_of_one_le_norm {t : ℂ} (ht : 1 ≤ ‖t‖) :
    ¬ Summable (fun k : ℕ ↦
        t ^ k * completeHomogEval k ![1, 1] * completeHomogEval k ![1, 1]) := by
  intro hs
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_norm_zero_of_summable hs) (1 / 2) (by norm_num)
  have hlt : ‖t ^ N * completeHomogEval N ![1, 1] * completeHomogEval N ![1, 1]‖ < 1 / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN N le_rfl
  have hge1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hc : ‖((N : ℂ) + 1)‖ = (N : ℝ) + 1 := by
    rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast]
    push_cast
    rfl
  have hnorm_ge : 1 ≤ ‖t ^ N * completeHomogEval N ![1, 1] * completeHomogEval N ![1, 1]‖ := by
    rw [completeHomogEval_ones_fin_two, norm_mul, norm_mul, norm_pow, hc]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht) hge1) hge1
  linarith

private theorem not_summable_macdonaldKernel2_of_ge_of_one_le {qInv z b₀ b₁ : ℂ}
    (hq : ‖qInv‖ < 1) (hb : ‖z * b₁‖ ≤ ‖z * b₀‖) (h1 : 1 ≤ ‖z * b₀‖) :
    ¬ Summable (fun k : ℕ ↦ z ^ k * macdonaldKernel2 qInv b₀ b₁ k) := by
  intro hs
  have hzb_ne : z * b₀ ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at h1
    linarith
  have hb₀_ne : b₀ ≠ 0 := right_ne_zero_of_mul hzb_ne
  have hq1_ne : 1 + qInv ≠ 0 := fun h0 ↦ by
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at hq
    linarith
  let ξ : ℂ := b₀⁻¹ * b₁
  let u : ℂ := (z * b₀)⁻¹
  have hb_eq : b₁ = b₀ * ξ := by
    dsimp [ξ]
    rw [← mul_assoc, mul_inv_cancel₀ hb₀_ne, one_mul]
  have hξ_le : ‖ξ‖ ≤ 1 := by
    have hmul : ‖z * b₀‖ * ‖ξ‖ = ‖z * b₁‖ := by
      rw [← norm_mul, show (z * b₀) * ξ = z * (b₀ * ξ) by ring, ← hb_eq]
    exact (mul_le_iff_le_one_right (by linarith : 0 < ‖z * b₀‖)).mp (hmul.trans_le hb)
  have hu_le : ‖u‖ ≤ 1 := by
    dsimp [u]
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ h1
  have hterm_eq : ∀ k : ℕ,
      u ^ k * (z ^ k * macdonaldKernel2 qInv b₀ b₁ k) = macdonaldKernel2 qInv 1 ξ k := fun k ↦ by
    have hmac : macdonaldKernel2 qInv b₀ b₁ k = b₀ ^ k * macdonaldKernel2 qInv 1 ξ k := by
      have hs1 := macdonaldKernel2_smul qInv b₀ 1 ξ k
      rwa [mul_one, ← hb_eq] at hs1
    rw [hmac, show u ^ k * (z ^ k * (b₀ ^ k * macdonaldKernel2 qInv 1 ξ k)) =
      (u * (z * b₀)) ^ k * macdonaldKernel2 qInv 1 ξ k by ring,
      show u * (z * b₀) = 1 from inv_mul_cancel₀ hzb_ne, one_pow, one_mul]
  have hψ_norm_zero : Filter.Tendsto
      (fun k : ℕ ↦ ‖macdonaldKernel2 qInv 1 ξ k‖) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (tendsto_norm_zero_of_summable hs)
    rw [← hterm_eq k, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu_le)
  have hψ_zero := tendsto_zero_iff_norm_tendsto_zero.mpr hψ_norm_zero
  have hshift3 := hψ_zero.comp (Filter.tendsto_add_atTop_nat 3)
  have hshift2 : Filter.Tendsto (fun k : ℕ ↦ ξ * macdonaldKernel2 qInv 1 ξ (k + 2))
      Filter.atTop (nhds 0) := by
    simpa using (hψ_zero.comp (Filter.tendsto_add_atTop_nat 2)).const_mul ξ
  have hdiff_zero : Filter.Tendsto
      (fun k : ℕ ↦ macdonaldKernel2 qInv 1 ξ (k + 3) - ξ * macdonaldKernel2 qInv 1 ξ (k + 2))
      Filter.atTop (nhds 0) := by
    simpa using hshift3.sub hshift2
  have hh_step : ∀ m : ℕ,
      completeHomogEval (m + 1) ![1, ξ] - ξ * completeHomogEval m ![1, ξ] = 1 := fun m ↦ by
    rw [completeHomogEval_pair_comm (m + 1) ξ 1, completeHomogEval_pair_comm m ξ 1,
      completeHomogEval_pair_succ, one_pow]
    ring
  have hconst_eq : (fun k : ℕ ↦
      macdonaldKernel2 qInv 1 ξ (k + 3) - ξ * macdonaldKernel2 qInv 1 ξ (k + 2)) =
      fun _ : ℕ ↦ (1 - qInv * ξ) / (1 + qInv) := by
    ext k
    change macdonaldKernel2 qInv 1 ξ ((k + 1) + 2) - ξ * macdonaldKernel2 qInv 1 ξ (k + 2) = _
    rw [macdonaldKernel2_add_two, macdonaldKernel2_add_two]
    field_simp [hq1_ne]
    linear_combination hh_step (k + 2) - qInv * ξ * hh_step k
  rw [hconst_eq, tendsto_const_nhds_iff] at hdiff_zero
  have hqξ_eq : qInv * ξ = 1 :=
    (sub_eq_zero.mp ((div_eq_zero_iff.mp hdiff_zero).resolve_right hq1_ne)).symm
  have hnorm_one : ‖qInv‖ * ‖ξ‖ = 1 := by rw [← norm_mul, hqξ_eq, norm_one]
  nlinarith [norm_nonneg qInv, norm_nonneg ξ]

/-- **Macdonald Boundary Divergence (`‖qInv‖ < 1`)** when `1 ≤ ‖z * b₀‖` or `1 ≤ ‖z * b₁‖`. -/
theorem not_summable_macdonaldKernel2_of_one_le_norm {qInv z b₀ b₁ : ℂ}
    (hq : ‖qInv‖ < 1) (hge : 1 ≤ ‖z * b₀‖ ∨ 1 ≤ ‖z * b₁‖) :
    ¬ Summable (fun k : ℕ ↦ z ^ k * macdonaldKernel2 qInv b₀ b₁ k) := by
  rcases le_total ‖z * b₁‖ ‖z * b₀‖ with hle | hle
  · have h1 : 1 ≤ ‖z * b₀‖ := hge.elim id fun h ↦ h.trans hle
    exact not_summable_macdonaldKernel2_of_ge_of_one_le hq hle h1
  · have h1 : 1 ≤ ‖z * b₁‖ := hge.elim (fun h ↦ h.trans hle) id
    intro hs
    exact not_summable_macdonaldKernel2_of_ge_of_one_le hq hle h1
      (hs.congr fun k ↦ congrArg (z ^ k * ·) (macdonaldKernel2_swap qInv b₀ b₁ k).symm)

/-- **Exact Convergence-Domain Equivalence for `macdonaldKernel2`** under `‖qInv‖ < 1`. -/
theorem summable_macdonaldKernel2_mul_pow_iff {qInv z b₀ b₁ : ℂ} (hq : ‖qInv‖ < 1) :
    Summable (fun k : ℕ ↦ z ^ k * macdonaldKernel2 qInv b₀ b₁ k) ↔
      ‖z * b₀‖ < 1 ∧ ‖z * b₁‖ < 1 := by
  have hq1_ne : 1 + qInv ≠ 0 := fun h0 ↦ by
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at hq
    linarith
  refine ⟨fun hs ↦ ?_, fun ⟨hb₀, hb₁⟩ ↦ summable_macdonaldKernel2_mul_pow hb₀ hb₁ hq1_ne⟩
  by_contra hnot
  have hdisj : 1 ≤ ‖z * b₀‖ ∨ 1 ≤ ‖z * b₁‖ := by
    by_cases h0 : ‖z * b₀‖ < 1
    · exact Or.inr (le_of_not_gt fun h1 ↦ hnot ⟨h0, h1⟩)
    · exact Or.inl (le_of_not_gt h0)
  exact not_summable_macdonaldKernel2_of_one_le_norm hq hdisj hs

/-- Pole-cancellation collapse `macdonaldKernel2 2 2 1 k = 1` when `qInv = 2 ≥ 1`. -/
theorem macdonaldKernel2_pole_cancel_eq_one (k : ℕ) : macdonaldKernel2 2 2 1 k = 1 := by
  match k with
  | 0 => rfl
  | m + 1 =>
    have hc := sub_mul_macdonaldKernel2_succ 2 2 1 m (by norm_num)
    have hsimp : ((2 : ℂ) - 1) * (1 + 2) = 3 := by norm_num
    have hrhs : (2 : ℂ) ^ (m + 1) * (2 - 2 * 1) - 1 ^ (m + 1) * (1 - 2 * 2) = 3 := by
      simp
      norm_num
    rw [hsimp, hrhs] at hc
    linear_combination (1 / 3 : ℂ) * hc

/-- Sharpness witness for `‖qInv‖ < 1`: at `qInv = 2, b₀ = 2, b₁ = 1, z = 3/4`, `1 ≤ ‖z * b₀‖`
yet `fun k ↦ z^k macdonaldKernel2 2 2 1 k` is summable. -/
theorem summable_macdonaldKernel2_pole_cancel_counterexample :
    1 ≤ ‖(3 / 4 : ℂ) * 2‖ ∧
      Summable (fun k : ℕ ↦ (3 / 4 : ℂ) ^ k * macdonaldKernel2 2 2 1 k) := by
  refine ⟨by norm_num, ?_⟩
  refine (summable_geometric_of_norm_lt_one (x := (3 / 4 : ℂ)) (by norm_num)).congr fun k ↦ ?_
  rw [macdonaldKernel2_pole_cancel_eq_one, mul_one]

end ClassicalGroups.UnramifiedBesselRatio.CauchySchurSummation
