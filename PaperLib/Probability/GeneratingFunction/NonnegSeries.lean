module

public import Mathlib.Analysis.Analytic.Binomial
public import TauCeti.Probability.GeneratingFunction

import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Nonnegative Power Series Closure, Sub-Probability PGFs, and Constant-Limit Laplace Inversion

This module develops nonnegative real power series closure operations, constructs sub-probability
and probability measures on `ℕ` from nonnegative power series with sub-unit radial limits,
establishes Laplace-to-CDF convergence at a constant limit, and provides positive and sharpness
witnesses including the Sibuya(`1/2`) law.

## Main declarations

- `ProbabilityTheory.nonnegMulCoeff`, `ProbabilityTheory.nonnegMulCoeff_nonneg`,
  `ProbabilityTheory.hasSum_nonnegMul`, `ProbabilityTheory.hasSum_nonnegMul_of_nonneg`:
  Cauchy product coefficients and power-series multiplication.
- `ProbabilityTheory.nonnegPowCoeff`, `ProbabilityTheory.nonnegPowCoeff_nonneg`,
  `ProbabilityTheory.nonnegPowCoeff_eq_zero_of_lt`, `ProbabilityTheory.hasSum_nonnegPow`:
  iterated Cauchy powers, sub-diagonal vanishing when `a 0 = 0`, and evaluation.
- `ProbabilityTheory.nonnegSubstCoeff`, `ProbabilityTheory.nonnegSubstCoeff_nonneg`,
  `ProbabilityTheory.hasSum_nonnegSubst`: formal substitution via Fubini exchange.
- `ProbabilityTheory.nonnegExpCoeff`, `ProbabilityTheory.nonnegExpCoeff_nonneg`,
  `ProbabilityTheory.hasSum_nonnegExp`: formal exponential of a nonnegative power series.
- `ProbabilityTheory.nonnegIntegralCoeff`, `ProbabilityTheory.nonnegIntegralCoeff_nonneg`,
  `ProbabilityTheory.hasSum_nonnegIntegral_of_hasDerivAt`: termwise integration on `[0, R)`.
- `ProbabilityTheory.nonnegBinomialComplCoeff`,
  `ProbabilityTheory.nonnegBinomialComplCoeff_nonneg`,
  `ProbabilityTheory.hasSum_nonnegBinomialCompl`,
  `ProbabilityTheory.tsum_nonnegBinomialCompl_abs_lt_one`: coefficients and series for
  `1 - (1 - x) ^ γ`.
- `ProbabilityTheory.subProbMeasureOfWeights`, `ProbabilityTheory.hasSum_of_hasSum_Ico_one`,
  `ProbabilityTheory.subProbMeasureOfWeights_univ_eq_ofReal`,
  `ProbabilityTheory.subProbMeasureOfWeights_univ_le_one`,
  `ProbabilityTheory.isFiniteMeasure_subProbMeasureOfWeights`,
  `ProbabilityTheory.isProbabilityMeasure_subProbMeasureOfWeights`,
  `ProbabilityTheory.pgf_subProbMeasureOfWeights`,
  `ProbabilityTheory.deriv_pgf_subProbMeasureOfWeights_zero`: discrete measures on `ℕ` from
  nonnegative power series and `TauCeti.Probability.pgf` identification.
- `ProbabilityTheory.tendsto_measureReal_le_of_tendsto_laplace_const`: Laplace-to-CDF
  convergence at a constant limit `c ∈ [0, 1]`.
- Witnesses: `ProbabilityTheory.isProbabilityMeasure_sibuyaHalf`,
  `ProbabilityTheory.pgf_sibuyaHalf`, `ProbabilityTheory.isFiniteMeasure_subProbGeomThird`,
  `ProbabilityTheory.not_exists_nonneg_hasSum_one_sub`,
  `ProbabilityTheory.exists_nonconst_laplace_not_tendsto_measureReal`,
  `ProbabilityTheory.exists_laplace_const_one_not_tendsto_measureReal_zero`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Nat NNReal

namespace ProbabilityTheory

section PowerSeriesClosure

/-- Cauchy product coefficient `(a * b)ₙ = ∑ i ∈ range (n + 1), a i * b (n - i)` of two
real sequences `a` and `b`. -/
def nonnegMulCoeff (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), a i * b (n - i)

/-- Unfolding formula for `ProbabilityTheory.nonnegMulCoeff`. -/
theorem nonnegMulCoeff_def (a b : ℕ → ℝ) :
    nonnegMulCoeff a b = fun n ↦ ∑ i ∈ Finset.range (n + 1), a i * b (n - i) := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.nonnegMulCoeff`. -/
@[simp, grind =]
theorem nonnegMulCoeff_apply (a b : ℕ → ℝ) (n : ℕ) :
    nonnegMulCoeff a b n = ∑ i ∈ Finset.range (n + 1), a i * b (n - i) := (rfl)

/-- The zero-th Cauchy product coefficient is `a 0 * b 0`. -/
theorem nonnegMulCoeff_zero (a b : ℕ → ℝ) : nonnegMulCoeff a b 0 = a 0 * b 0 := by
  simp

/-- The Cauchy product of two nonnegative coefficient sequences is nonnegative. -/
theorem nonnegMulCoeff_nonneg {a b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (n : ℕ) :
    0 ≤ nonnegMulCoeff a b n :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (hb (n - i))

/-- Power series multiplication for nonnegative coefficient sequences under absolute summability
at `x : ℝ`. -/
theorem hasSum_nonnegMul {a b : ℕ → ℝ} {x u v : ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hau : HasSum (fun n ↦ a n * x ^ n) u) (hbv : HasSum (fun n ↦ b n * x ^ n) v)
    (hax : Summable (fun n ↦ a n * |x| ^ n)) (hbx : Summable (fun n ↦ b n * |x| ^ n)) :
    HasSum (fun n ↦ nonnegMulCoeff a b n * x ^ n) (u * v) := by
  have hnorm_a : Summable (fun n ↦ ‖a n * x ^ n‖) := by
    refine hax.congr fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (ha n)]
  have hnorm_b : Summable (fun n ↦ ‖b n * x ^ n‖) := by
    refine hbx.congr fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hb n)]
  have hprod := hasSum_sum_range_mul_of_summable_norm hnorm_a hnorm_b
  rw [hau.tsum_eq, hbv.tsum_eq] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  rw [nonnegMulCoeff_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc a i * b (n - i) * x ^ n
      = a i * b (n - i) * (x ^ i * x ^ (n - i)) := by rw [← pow_add, Nat.add_sub_cancel' hin]
    _ = (a i * x ^ i) * (b (n - i) * x ^ (n - i)) := by ring

/-- Power series multiplication for nonnegative coefficient sequences at a nonnegative argument
`0 ≤ x`. -/
theorem hasSum_nonnegMul_of_nonneg {a b : ℕ → ℝ} {x u v : ℝ} (hx : 0 ≤ x)
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hau : HasSum (fun n ↦ a n * x ^ n) u) (hbv : HasSum (fun n ↦ b n * x ^ n) v) :
    HasSum (fun n ↦ nonnegMulCoeff a b n * x ^ n) (u * v) :=
  hasSum_nonnegMul ha hb hau hbv
    (by simpa only [abs_of_nonneg hx] using hau.summable)
    (by simpa only [abs_of_nonneg hx] using hbv.summable)

/-- Absolute summability of the Cauchy product of two nonnegative power series. -/
theorem summable_nonnegMul_abs {a b : ℕ → ℝ} {x : ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hax : Summable (fun n ↦ a n * |x| ^ n)) (hbx : Summable (fun n ↦ b n * |x| ^ n)) :
    Summable (fun n ↦ nonnegMulCoeff a b n * |x| ^ n) :=
  (hasSum_nonnegMul_of_nonneg (abs_nonneg x) ha hb hax.hasSum hbx.hasSum).summable

/-- Iterated `m`-fold Cauchy power coefficients of a real sequence `a`. -/
def nonnegPowCoeff (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun n ↦ if n = 0 then 1 else 0
  | m + 1 => nonnegMulCoeff (nonnegPowCoeff a m) a

/-- Pointwise evaluation of `ProbabilityTheory.nonnegPowCoeff` at exponent `0`. -/
@[simp, grind =]
theorem nonnegPowCoeff_zero (a : ℕ → ℝ) (n : ℕ) :
    nonnegPowCoeff a 0 n = if n = 0 then 1 else 0 := (rfl)

/-- Function-level unfolding of `ProbabilityTheory.nonnegPowCoeff` at successor exponents. -/
theorem nonnegPowCoeff_succ_def (a : ℕ → ℝ) (m : ℕ) :
    nonnegPowCoeff a (m + 1) = nonnegMulCoeff (nonnegPowCoeff a m) a := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.nonnegPowCoeff` at successor exponents. -/
@[simp, grind =]
theorem nonnegPowCoeff_succ (a : ℕ → ℝ) (m n : ℕ) :
    nonnegPowCoeff a (m + 1) n = nonnegMulCoeff (nonnegPowCoeff a m) a n := (rfl)

/-- The `1`-st Cauchy power of a sequence `a` recovers `a`. -/
theorem nonnegPowCoeff_one (a : ℕ → ℝ) (n : ℕ) : nonnegPowCoeff a 1 n = a n := by
  simp [nonnegPowCoeff_succ, nonnegMulCoeff_apply]

/-- Iterated Cauchy power coefficients of a nonnegative sequence are nonnegative. -/
theorem nonnegPowCoeff_nonneg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (m n : ℕ) :
    0 ≤ nonnegPowCoeff a m n := by
  induction m generalizing n with
  | zero =>
    rw [nonnegPowCoeff_zero]
    split_ifs <;> norm_num
  | succ m ih =>
    exact nonnegMulCoeff_nonneg ih ha n

/-- When `a 0 = 0`, the `m`-th Cauchy power coefficient vanishes at every index `n < m`. -/
theorem nonnegPowCoeff_eq_zero_of_lt {a : ℕ → ℝ} (ha0 : a 0 = 0) {m n : ℕ} (hnm : n < m) :
    nonnegPowCoeff a m n = 0 := by
  induction m generalizing n with
  | zero => exact absurd hnm (Nat.not_lt_zero n)
  | succ m ih =>
    rw [nonnegPowCoeff_succ, nonnegMulCoeff_apply]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rcases Nat.lt_trichotomy i m with him | rfl | him
    · rw [ih him, zero_mul]
    · have hnm_eq : n = i := by omega
      rw [hnm_eq, Nat.sub_self, ha0, mul_zero]
    · exact absurd (hin.trans_lt hnm) (by omega)

/-- Power series evaluation of the `m`-th Cauchy power of a nonnegative sequence at `|x|`. -/
theorem hasSum_nonnegPow_abs {a : ℕ → ℝ} {x : ℝ} (ha : ∀ n, 0 ≤ a n)
    (hax : Summable (fun n ↦ a n * |x| ^ n)) (m : ℕ) :
    HasSum (fun n ↦ nonnegPowCoeff a m n * |x| ^ n) ((∑' n, a n * |x| ^ n) ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero]
    refine (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun fun n ↦ ?_
    by_cases hn : n = 0 <;> simp [hn]
  | succ m ih =>
    rw [pow_succ]
    exact hasSum_nonnegMul_of_nonneg (abs_nonneg x) (nonnegPowCoeff_nonneg ha m) ha ih hax.hasSum

/-- Power series evaluation of the `m`-th Cauchy power of a nonnegative sequence at any `x : ℝ`
where the series converges absolutely. -/
theorem hasSum_nonnegPow {a : ℕ → ℝ} {x gx : ℝ} (ha : ∀ n, 0 ≤ a n)
    (hax : HasSum (fun n ↦ a n * x ^ n) gx) (hax_abs : Summable (fun n ↦ a n * |x| ^ n))
    (m : ℕ) : HasSum (fun n ↦ nonnegPowCoeff a m n * x ^ n) (gx ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero]
    refine (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun fun n ↦ ?_
    by_cases hn : n = 0 <;> simp [hn]
  | succ m ih =>
    rw [pow_succ]
    exact hasSum_nonnegMul (nonnegPowCoeff_nonneg ha m) ha ih hax
      (hasSum_nonnegPow_abs ha hax_abs m).summable hax_abs

/-- Formal substitution coefficient `(b ∘ a)ₙ = ∑ m ∈ range (n + 1), b m * nonnegPowCoeff a m n`.
When `a 0 = 0`, terms with `m > n` vanish so this finite sum equals the full formal composition
coefficient. -/
def nonnegSubstCoeff (b a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), b m * nonnegPowCoeff a m n

/-- Function-level unfolding formula for `ProbabilityTheory.nonnegSubstCoeff`. -/
theorem nonnegSubstCoeff_def (b a : ℕ → ℝ) :
    nonnegSubstCoeff b a = fun n ↦ ∑ m ∈ Finset.range (n + 1), b m * nonnegPowCoeff a m n :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.nonnegSubstCoeff`. -/
@[simp, grind =]
theorem nonnegSubstCoeff_apply (b a : ℕ → ℝ) (n : ℕ) :
    nonnegSubstCoeff b a n = ∑ m ∈ Finset.range (n + 1), b m * nonnegPowCoeff a m n := (rfl)

/-- Formal substitution of two nonnegative coefficient sequences yields a nonnegative sequence. -/
theorem nonnegSubstCoeff_nonneg {b a : ℕ → ℝ} (hb : ∀ m, 0 ≤ b m) (ha : ∀ k, 0 ≤ a k) (n : ℕ) :
    0 ≤ nonnegSubstCoeff b a n :=
  Finset.sum_nonneg fun m _ ↦ mul_nonneg (hb m) (nonnegPowCoeff_nonneg ha m n)

/-- Power series substitution for nonnegative sequences `a` (`a 0 = 0`) and `b`: under absolute
convergence of the inner series at `x` and summability of the outer series at
`∑' k, a k * |x| ^ k`, the substituted series sums to `∑' m, b m * gx ^ m`. -/
theorem hasSum_nonnegSubst {b a : ℕ → ℝ} {x gx : ℝ} (ha0 : a 0 = 0)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ m, 0 ≤ b m) (hax : HasSum (fun k ↦ a k * x ^ k) gx)
    (hax_abs : Summable (fun k ↦ a k * |x| ^ k))
    (hb_sum : Summable (fun m ↦ b m * (∑' k, a k * |x| ^ k) ^ m)) :
    HasSum (fun n ↦ nonnegSubstCoeff b a n * x ^ n) (∑' m, b m * gx ^ m) := by
  let F : ℕ × ℕ → ℝ := fun p ↦ b p.1 * nonnegPowCoeff a p.1 p.2 * x ^ p.2
  have hF_abs_row (m : ℕ) :
      HasSum (fun n ↦ b m * nonnegPowCoeff a m n * |x| ^ n)
        (b m * (∑' k, a k * |x| ^ k) ^ m) := by
    simpa [mul_assoc] using (hasSum_nonnegPow_abs ha hax_abs m).mul_left (b m)
  have hF_abs : Summable (fun p : ℕ × ℕ ↦ ‖F p‖) := by
    refine (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).2 ⟨fun m ↦ ?_, ?_⟩
    · refine (hF_abs_row m).summable.congr fun n ↦ ?_
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (hb m),
        abs_of_nonneg (nonnegPowCoeff_nonneg ha m n)]
    · refine hb_sum.congr fun m ↦ ?_
      rw [← (hF_abs_row m).tsum_eq]
      refine tsum_congr fun n ↦ ?_
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (hb m),
        abs_of_nonneg (nonnegPowCoeff_nonneg ha m n)]
  have hF_summable : Summable F := hF_abs.of_norm
  have hrow (m : ℕ) : HasSum (fun n ↦ F (m, n)) (b m * gx ^ m) := by
    simpa [F, mul_assoc] using (hasSum_nonnegPow ha hax hax_abs m).mul_left (b m)
  have hcol (n : ℕ) : HasSum (fun m ↦ F (m, n)) (nonnegSubstCoeff b a n * x ^ n) := by
    have hfin : ∑ m ∈ Finset.range (n + 1), F (m, n) = nonnegSubstCoeff b a n * x ^ n := by
      rw [nonnegSubstCoeff_apply, Finset.sum_mul]
    rw [← hfin]
    refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
    have hlt : n < m := by
      rw [Finset.mem_range, not_lt] at hm
      exact hm
    simp [F, nonnegPowCoeff_eq_zero_of_lt ha0 hlt]
  have hsum_rows : HasSum (fun m ↦ b m * gx ^ m) (∑' p : ℕ × ℕ, F p) :=
    hF_summable.hasSum.prod_fiberwise hrow
  have hF_swap : HasSum (fun p : ℕ × ℕ ↦ F (p.2, p.1)) (∑' p : ℕ × ℕ, F p) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hF_summable.hasSum
  have hsum_cols : HasSum (fun n ↦ nonnegSubstCoeff b a n * x ^ n) (∑' p : ℕ × ℕ, F p) :=
    hF_swap.prod_fiberwise hcol
  rw [← hsum_rows.tsum_eq] at hsum_cols
  exact hsum_cols

/-- Exponential power series coefficients `nonnegSubstCoeff (fun m ↦ (m ! : ℝ)⁻¹) a n`. -/
noncomputable def nonnegExpCoeff (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  nonnegSubstCoeff (fun m ↦ ((m ! : ℝ))⁻¹) a n

/-- Function-level unfolding formula for `ProbabilityTheory.nonnegExpCoeff`. -/
theorem nonnegExpCoeff_def (a : ℕ → ℝ) :
    nonnegExpCoeff a = nonnegSubstCoeff (fun m ↦ ((m ! : ℝ))⁻¹) a := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.nonnegExpCoeff`. -/
@[simp, grind =]
theorem nonnegExpCoeff_apply (a : ℕ → ℝ) (n : ℕ) :
    nonnegExpCoeff a n = nonnegSubstCoeff (fun m ↦ ((m ! : ℝ))⁻¹) a n := (rfl)

/-- The zero-th exponential composition coefficient is `1`. -/
theorem nonnegExpCoeff_zero (a : ℕ → ℝ) : nonnegExpCoeff a 0 = 1 := by
  simp

/-- Exponential composition of a nonnegative coefficient sequence is nonnegative. -/
theorem nonnegExpCoeff_nonneg {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (n : ℕ) :
    0 ≤ nonnegExpCoeff a n :=
  nonnegSubstCoeff_nonneg (fun _ ↦ by positivity) ha n

/-- Power series exponential: if `a 0 = 0`, `0 ≤ a k`, `HasSum (fun k ↦ a k * x ^ k) gx`, and
`Summable (fun k ↦ a k * |x| ^ k)`, then `∑ n, nonnegExpCoeff a n * x ^ n = Real.exp gx`. -/
theorem hasSum_nonnegExp {a : ℕ → ℝ} {x gx : ℝ} (ha0 : a 0 = 0) (ha : ∀ k, 0 ≤ a k)
    (hax : HasSum (fun k ↦ a k * x ^ k) gx) (hax_abs : Summable (fun k ↦ a k * |x| ^ k)) :
    HasSum (fun n ↦ nonnegExpCoeff a n * x ^ n) (Real.exp gx) := by
  have hb_sum : Summable (fun m ↦ ((m ! : ℝ))⁻¹ * (∑' k, a k * |x| ^ k) ^ m) := by
    refine (Real.summable_pow_div_factorial (∑' k, a k * |x| ^ k)).congr fun m ↦ ?_
    ring
  have hsub := hasSum_nonnegSubst ha0 ha (fun _ ↦ by positivity) hax hax_abs hb_sum
  have hexp : HasSum (fun m : ℕ ↦ ((m ! : ℝ))⁻¹ * gx ^ m) (Real.exp gx) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) gx
  rwa [hexp.tsum_eq] at hsub

/-- Termwise antiderivative coefficients: `0 ↦ f0`, `n + 1 ↦ c n / (n + 1)`. -/
noncomputable def nonnegIntegralCoeff (f0 : ℝ) (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => f0
  | n + 1 => c n / ((n : ℝ) + 1)

/-- Evaluation of `ProbabilityTheory.nonnegIntegralCoeff` at `0`. -/
@[simp, grind =]
theorem nonnegIntegralCoeff_zero (f0 : ℝ) (c : ℕ → ℝ) : nonnegIntegralCoeff f0 c 0 = f0 := (rfl)

/-- Evaluation of `ProbabilityTheory.nonnegIntegralCoeff` at `n + 1`. -/
@[simp, grind =]
theorem nonnegIntegralCoeff_succ (f0 : ℝ) (c : ℕ → ℝ) (n : ℕ) :
    nonnegIntegralCoeff f0 c (n + 1) = c n / ((n : ℝ) + 1) := (rfl)

/-- Termwise antiderivative coefficients are nonnegative when `0 ≤ f0` and `∀ n, 0 ≤ c n`. -/
theorem nonnegIntegralCoeff_nonneg {f0 : ℝ} {c : ℕ → ℝ} (hf0 : 0 ≤ f0) (hc : ∀ n, 0 ≤ c n)
    (n : ℕ) : 0 ≤ nonnegIntegralCoeff f0 c n := by
  cases n with
  | zero => exact hf0
  | succ n => exact div_nonneg (hc n) (by positivity)

/-- Termwise integration of a nonnegative power series on `[0, R)`: if `F` is continuous on
`[0, R)`, satisfies `F 0 = f0`, and has derivative `f' x = ∑ n, c n * x ^ n` on `(0, R)` with
`∀ n, 0 ≤ c n`, then `F x = ∑ n, nonnegIntegralCoeff f0 c n * x ^ n` for every `x ∈ [0, R)`. -/
theorem hasSum_nonnegIntegral_of_hasDerivAt {R f0 : ℝ} {c : ℕ → ℝ} {F f' : ℝ → ℝ}
    (hc : ∀ n, 0 ≤ c n) (hF0 : F 0 = f0) (hFcont : ContinuousOn F (Set.Ico 0 R))
    (hFderiv : ∀ x ∈ Set.Ioo 0 R, HasDerivAt F (f' x) x)
    (hf' : ∀ x ∈ Set.Ico 0 R, HasSum (fun n ↦ c n * x ^ n) (f' x)) :
    ∀ x ∈ Set.Ico 0 R, HasSum (fun n ↦ nonnegIntegralCoeff f0 c n * x ^ n) (F x) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · rw [hF0]
    refine (hasSum_ite_eq (0 : ℕ) f0).congr_fun fun n ↦ by cases n <;> simp
  · have hx_lt : x < R := hx.2
    set r : ℝ := (x + R) / 2
    have hxr : x < r := by dsimp only [r]; linarith
    have hrR : r < R := by dsimp only [r]; linarith
    have hr_pos : 0 < r := hx_pos.trans hxr
    have hc_sum_r : Summable (fun n ↦ c n * r ^ n) := (hf' r ⟨hr_pos.le, hrR⟩).summable
    let g : ℕ → ℝ → ℝ := fun n y ↦ nonnegIntegralCoeff f0 c n * y ^ n
    let g' : ℕ → ℝ → ℝ := fun n y ↦ match n with | 0 => 0 | m + 1 => c m * y ^ m
    let u : ℕ → ℝ := fun n ↦ match n with | 0 => 0 | m + 1 => c m * r ^ m
    have hu : Summable u := (summable_nat_add_iff 1).mp (by simpa only [u] using hc_sum_r)
    have hg_deriv : ∀ n y, y ∈ Set.Ioo (-r) r → HasDerivAt (g n) (g' n y) y := by
      intro n y _
      cases n with
      | zero => simpa [g, g'] using hasDerivAt_const y f0
      | succ m =>
        have hmul := (hasDerivAt_pow (m + 1) y).const_mul (c m / ((m : ℝ) + 1))
        refine hmul.congr_deriv ?_
        dsimp only [g']
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        push_cast
        field_simp [hm1]
    have hg'_bound : ∀ n y, y ∈ Set.Ioo (-r) r → ‖g' n y‖ ≤ u n := by
      intro n y hy
      cases n with
      | zero => simp [g', u]
      | succ m =>
        have hy_abs : |y| ≤ r := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
        dsimp only [g', u]
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hc m)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy_abs m) (hc m)
    have hg0_sum : HasSum (fun n ↦ g n 0) f0 :=
      (hasSum_ite_eq (0 : ℕ) f0).congr_fun fun n ↦ by cases n <;> simp [g]
    have hG_summable : Summable (fun n ↦ g n x) :=
      summable_of_summable_hasDerivAt_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
        hg_deriv hg'_bound ⟨by linarith, hr_pos⟩ hg0_sum.summable ⟨by linarith, hxr⟩
    let G : ℝ → ℝ := fun y ↦ ∑' n, g n y
    have hG_deriv : ∀ y ∈ Set.Ioo (-r) r, HasDerivAt G (∑' n, g' n y) y := fun y hy ↦
      hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
        hg_deriv hg'_bound ⟨by linarith, hr_pos⟩ hg0_sum.summable hy
    have hG_cont : ContinuousOn G (Set.Icc 0 x) := fun y hy ↦
      (hG_deriv y ⟨by linarith [hy.1], hy.2.trans_lt hxr⟩).continuousAt.continuousWithinAt
    have hG_eq_F : G x = F x := by
      let H : ℝ → ℝ := fun z ↦ G z - F z
      have hH_const : ∀ ε ∈ Set.Ioo (0 : ℝ) x, H x = H ε := by
        intro ε hε
        have hsub_F : Set.Icc ε x ⊆ Set.Ico 0 R :=
          fun y hy ↦ ⟨hε.1.le.trans hy.1, lt_of_le_of_lt hy.2 hx_lt⟩
        have hH_cont : ContinuousOn H (Set.Icc ε x) :=
          (hG_cont.mono (Set.Icc_subset_Icc hε.1.le le_rfl)).sub (hFcont.mono hsub_F)
        have hH_deriv : ∀ y ∈ Set.Ico ε x, HasDerivWithinAt H 0 (Set.Ici y) y := by
          intro y hy
          have hy_IooR : y ∈ Set.Ioo 0 R := ⟨hε.1.trans_le hy.1, lt_trans hy.2 hx_lt⟩
          have hy_Ioor : y ∈ Set.Ioo (-r) r := ⟨by linarith [hε.1, hy.1], lt_trans hy.2 hxr⟩
          have hGy := hG_deriv y hy_Ioor
          have hsum_g' : ∑' n, g' n y = f' y := by
            have hfull : HasSum (fun n ↦ g' n y) (f' y) := by
              rw [← hasSum_nat_add_iff' 1]
              simpa [g'] using hf' y (Set.Ioo_subset_Ico_self hy_IooR)
            exact hfull.tsum_eq
          rw [hsum_g'] at hGy
          simpa only [H, sub_self] using (hGy.fun_sub (hFderiv y hy_IooR)).hasDerivWithinAt
        exact constant_of_has_deriv_right_zero hH_cont hH_deriv x ⟨hε.2.le, le_rfl⟩
      have hsub_F0 : Set.Icc 0 x ⊆ Set.Ico 0 R := fun y hy ↦ ⟨hy.1, lt_of_le_of_lt hy.2 hx_lt⟩
      have hH_cont0 : ContinuousOn H (Set.Icc 0 x) := hG_cont.sub (hFcont.mono hsub_F0)
      have htend_H : Tendsto H (𝓝[>] 0) (𝓝 (H 0)) :=
        ((hH_cont0 0 ⟨le_rfl, hx_pos.le⟩).mono Set.Ioo_subset_Icc_self).tendsto.mono_left
          (nhdsWithin_le_of_mem (Ioo_mem_nhdsGT hx_pos))
      have htend_const : Tendsto H (𝓝[>] 0) (𝓝 (H x)) :=
        tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hx_pos) hH_const)
      have hHx0 : H x = H 0 := tendsto_nhds_unique htend_const htend_H
      have hH0 : H 0 = 0 := by simp [H, G, hg0_sum.tsum_eq, hF0]
      linarith [hHx0, hH0]
    rw [← hG_eq_F]
    exact hG_summable.hasSum

/-- Nonnegative binomial complement coefficients: `0 ↦ 0` and
`n + 1 ↦ -((-1 : ℝ) ^ (n + 1) * Ring.choose γ (n + 1))`, giving the Taylor expansion of
`1 - (1 - x) ^ γ` for `γ ∈ (0, 1]`. -/
noncomputable def nonnegBinomialComplCoeff (γ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => -((-1 : ℝ) ^ (n + 1) * Ring.choose γ (n + 1))

/-- Evaluation of `ProbabilityTheory.nonnegBinomialComplCoeff` at `0`. -/
@[simp, grind =]
theorem nonnegBinomialComplCoeff_zero (γ : ℝ) : nonnegBinomialComplCoeff γ 0 = 0 := (rfl)

/-- Evaluation of `ProbabilityTheory.nonnegBinomialComplCoeff` at `n + 1`. -/
@[simp, grind =]
theorem nonnegBinomialComplCoeff_succ (γ : ℝ) (n : ℕ) :
    nonnegBinomialComplCoeff γ (n + 1) = -((-1 : ℝ) ^ (n + 1) * Ring.choose γ (n + 1)) := (rfl)

/-- Evaluation of `ProbabilityTheory.nonnegBinomialComplCoeff` at `1`. -/
theorem nonnegBinomialComplCoeff_one (γ : ℝ) : nonnegBinomialComplCoeff γ 1 = γ := by
  simp

private lemma ring_choose_succ_succ (γ : ℝ) (k : ℕ) :
    Ring.choose γ (k + 2) =
      Ring.choose γ (k + 1) * (γ - ((k : ℝ) + 1)) / ((k : ℝ) + 2) := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, smul_eq_mul, smul_eq_mul,
    descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
    Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_eq_mul,
    Nat.factorial_succ, Nat.cast_mul]
  have hk1 : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  simp only [mul_one, Nat.cast_add, Nat.cast_one]
  field_simp [hk1, hk2]
  ring

/-- For `γ ∈ (0, 1]`, the binomial complement coefficients `nonnegBinomialComplCoeff γ n` are
nonnegative for every `n : ℕ`. -/
theorem nonnegBinomialComplCoeff_nonneg {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 1) (n : ℕ) :
    0 ≤ nonnegBinomialComplCoeff γ n := by
  cases n with
  | zero => simp
  | succ k =>
    induction k with
    | zero =>
      rw [nonnegBinomialComplCoeff_one]
      exact hγ.1.le
    | succ k ih =>
      rw [nonnegBinomialComplCoeff_succ, ring_choose_succ_succ]
      have hfactor :
          -((-1 : ℝ) ^ (k + 2) *
              (Ring.choose γ (k + 1) * (γ - ((k : ℝ) + 1)) / ((k : ℝ) + 2))) =
            nonnegBinomialComplCoeff γ (k + 1) *
              (((k : ℝ) + 1 - γ) / ((k : ℝ) + 2)) := by
        rw [nonnegBinomialComplCoeff_succ, pow_succ]
        ring
      rw [hfactor]
      have hnum : 0 ≤ (k : ℝ) + 1 - γ := by linarith [hγ.2]
      exact mul_nonneg ih (div_nonneg hnum (by positivity))

/-- Power series expansion `1 - (1 - x) ^ γ = ∑ n, nonnegBinomialComplCoeff γ n * x ^ n` on
`(-1, 1)`. -/
theorem hasSum_nonnegBinomialCompl {γ x : ℝ} (hx : |x| < 1) :
    HasSum (fun n ↦ nonnegBinomialComplCoeff γ n * x ^ n) (1 - (1 - x) ^ γ) := by
  have hmem : -x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one,
      Real.norm_eq_abs, abs_neg]
    exact hx
  have hbin := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := γ)).hasSum hmem
  rw [zero_add, ← sub_eq_add_neg] at hbin
  have hbin' : HasSum (fun n : ℕ ↦ ((-1 : ℝ) ^ n * Ring.choose γ n) * x ^ n) ((1 - x) ^ γ) := by
    refine hbin.congr_fun fun n ↦ ?_
    simp only [binomialSeries_apply, smul_eq_mul, List.prod_ofFn, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [neg_eq_neg_one_mul, mul_pow]
    ring
  have hshift :
      HasSum (fun n : ℕ ↦ ((-1 : ℝ) ^ (n + 1) * Ring.choose γ (n + 1)) * x ^ (n + 1))
        ((1 - x) ^ γ - 1) := by
    have h1 := (hasSum_nat_add_iff' (f := fun n ↦ ((-1 : ℝ) ^ n * Ring.choose γ n) * x ^ n) 1).2
      hbin'
    simpa [Finset.sum_range_one] using h1
  have hneg :
      HasSum (fun n : ℕ ↦ nonnegBinomialComplCoeff γ (n + 1) * x ^ (n + 1))
        (1 - (1 - x) ^ γ) := by
    simpa [nonnegBinomialComplCoeff_succ, neg_mul] using hshift.neg
  rw [← hasSum_nat_add_iff' (f := fun n ↦ nonnegBinomialComplCoeff γ n * x ^ n) 1]
  simpa [Finset.sum_range_one] using hneg

/-- For `|x| < 1`, the absolute binomial complement sum is strictly less than `1`. -/
theorem tsum_nonnegBinomialCompl_abs_lt_one {γ x : ℝ} (hx : |x| < 1) :
    ∑' n, nonnegBinomialComplCoeff γ n * |x| ^ n < 1 := by
  have hx_abs : |(|x|)| < 1 := by simpa only [abs_abs] using hx
  rw [(hasSum_nonnegBinomialCompl (γ := γ) hx_abs).tsum_eq]
  have hpos : 0 < (1 - |x|) ^ γ := Real.rpow_pos_of_pos (sub_pos.mpr hx) γ
  linarith

/-- For `γ ∈ (0, 1]` and `|x| < 1`, the absolute binomial complement sum lies in `[0, 1)`. -/
theorem tsum_nonnegBinomialCompl_abs_mem_Ico {γ x : ℝ} (hγ : γ ∈ Set.Ioc 0 1) (hx : |x| < 1) :
    (∑' n, nonnegBinomialComplCoeff γ n * |x| ^ n) ∈ Set.Ico 0 1 :=
  ⟨tsum_nonneg fun n ↦
      mul_nonneg (nonnegBinomialComplCoeff_nonneg hγ n) (pow_nonneg (abs_nonneg x) n),
    tsum_nonnegBinomialCompl_abs_lt_one hx⟩

end PowerSeriesClosure

section SubProbMeasure

/-- The discrete measure on `ℕ` assigning mass `ENNReal.ofReal (p k)` to each point `k : ℕ`. -/
noncomputable def subProbMeasureOfWeights (p : ℕ → ℝ) : Measure ℕ :=
  Measure.sum fun k ↦ ENNReal.ofReal (p k) • Measure.dirac k

/-- Unfolding formula for `ProbabilityTheory.subProbMeasureOfWeights`. -/
theorem subProbMeasureOfWeights_def (p : ℕ → ℝ) :
    subProbMeasureOfWeights p = Measure.sum fun k ↦ ENNReal.ofReal (p k) • Measure.dirac k :=
  (rfl)

/-- Singleton mass of `ProbabilityTheory.subProbMeasureOfWeights`. -/
@[simp, grind =]
theorem subProbMeasureOfWeights_singleton (p : ℕ → ℝ) (k : ℕ) :
    subProbMeasureOfWeights p {k} = ENNReal.ofReal (p k) := by
  rw [subProbMeasureOfWeights_def, Measure.sum_apply _ (measurableSet_singleton k)]
  rw [tsum_eq_single k]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton k)]
  · intro j hjk
    simp [Measure.dirac_apply' _ (measurableSet_singleton k), hjk.symm]

/-- Real-valued singleton mass of `ProbabilityTheory.subProbMeasureOfWeights`. -/
@[simp, grind =]
theorem subProbMeasureOfWeights_real_singleton (p : ℕ → ℝ) (k : ℕ) :
    (subProbMeasureOfWeights p).real {k} = max (p k) 0 := by
  rw [measureReal_def, subProbMeasureOfWeights_singleton, ENNReal.toReal_ofReal']

/-- Real-valued singleton mass of `ProbabilityTheory.subProbMeasureOfWeights` for nonnegative
weights. -/
theorem subProbMeasureOfWeights_real_singleton_of_nonneg {p : ℕ → ℝ} {k : ℕ} (hp : 0 ≤ p k) :
    (subProbMeasureOfWeights p).real {k} = p k := by
  rw [subProbMeasureOfWeights_real_singleton, max_eq_left hp]

/-- Total mass of `ProbabilityTheory.subProbMeasureOfWeights` as an `ℝ≥0∞` series. -/
theorem subProbMeasureOfWeights_univ (p : ℕ → ℝ) :
    subProbMeasureOfWeights p Set.univ = ∑' k, ENNReal.ofReal (p k) := by
  rw [subProbMeasureOfWeights_def, Measure.sum_apply _ MeasurableSet.univ]
  simp

/-- Monotone radial limit theorem for nonnegative power series: if `∀ k, 0 ≤ p k`,
`HasSum (fun k ↦ p k * s ^ k) (f s)` on `[0, 1)`, and `f s → L` as `s → 1⁻`, then `HasSum p L`
and `0 ≤ L`. -/
theorem hasSum_of_hasSum_Ico_one {p : ℕ → ℝ} {f : ℝ → ℝ} {L : ℝ}
    (hp : ∀ k, 0 ≤ p k) (hf : ∀ s ∈ Set.Ico (0 : ℝ) 1, HasSum (fun k ↦ p k * s ^ k) (f s))
    (htend : Tendsto f (𝓝[<] 1) (𝓝 L)) : HasSum p L ∧ 0 ≤ L := by
  have hf_nonneg : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ f s := fun s hs ↦
    (hf s (Set.Ioo_subset_Ico_self hs)).nonneg fun k ↦
      mul_nonneg (hp k) (pow_nonneg hs.1.le k)
  have hL_nonneg : 0 ≤ L :=
    ge_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hf_nonneg)
  have hpartial_le (N : ℕ) : ∑ k ∈ Finset.range N, p k ≤ L := by
    have hpoly_tend :
        Tendsto (fun s : ℝ ↦ ∑ k ∈ Finset.range N, p k * s ^ k) (𝓝[<] 1)
          (𝓝 (∑ k ∈ Finset.range N, p k)) := by
      have hcont : Continuous (fun s : ℝ ↦ ∑ k ∈ Finset.range N, p k * s ^ k) := by fun_prop
      simpa using (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto (fun s : ℝ ↦ ∑ k ∈ Finset.range N, p k * s ^ k) (𝓝[<] 1)
          (𝓝 (∑ k ∈ Finset.range N, p k * (1 : ℝ) ^ k)))
    refine le_of_tendsto_of_tendsto hpoly_tend htend ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    have hsum := hf s (Set.Ioo_subset_Ico_self hs)
    rw [← hsum.tsum_eq]
    exact hsum.summable.sum_le_tsum (Finset.range N) fun k _ ↦
      mul_nonneg (hp k) (pow_nonneg hs.1.le k)
  have hp_summable : Summable p := summable_of_sum_range_le hp hpartial_le
  have htsum_le : ∑' k, p k ≤ L := Real.tsum_le_of_sum_range_le hp hpartial_le
  have hL_le : L ≤ ∑' k, p k := by
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    have hsum := hf s (Set.Ioo_subset_Ico_self hs)
    exact hasSum_le (fun k ↦ mul_le_of_le_one_right (hp k) (pow_le_one₀ hs.1.le hs.2.le))
      hsum hp_summable.hasSum
  have htsum_eq : ∑' k, p k = L := le_antisymm htsum_le hL_le
  exact ⟨htsum_eq ▸ hp_summable.hasSum, hL_nonneg⟩

private lemma hasSum_ofReal_of_hasSum {p : ℕ → ℝ} {L : ℝ} (hp : ∀ k, 0 ≤ p k)
    (hpL : HasSum p L) : HasSum (fun k ↦ ENNReal.ofReal (p k)) (ENNReal.ofReal L) := by
  have hL : 0 ≤ L := hpL.nonneg hp
  lift p to ℕ → ℝ≥0 using hp
  lift L to ℝ≥0 using hL
  have hnn : HasSum p L := NNReal.hasSum_coe.mp hpL
  simpa using ENNReal.hasSum_coe.mpr hnn

/-- Under the hypotheses of `hasSum_of_hasSum_Ico_one`, the total mass of
`subProbMeasureOfWeights p` is `ENNReal.ofReal L`. -/
theorem subProbMeasureOfWeights_univ_eq_ofReal {p : ℕ → ℝ} {f : ℝ → ℝ} {L : ℝ}
    (hp : ∀ k, 0 ≤ p k) (hf : ∀ s ∈ Set.Ico (0 : ℝ) 1, HasSum (fun k ↦ p k * s ^ k) (f s))
    (htend : Tendsto f (𝓝[<] 1) (𝓝 L)) :
    subProbMeasureOfWeights p Set.univ = ENNReal.ofReal L := by
  rw [subProbMeasureOfWeights_univ]
  exact (hasSum_ofReal_of_hasSum hp (hasSum_of_hasSum_Ico_one hp hf htend).1).tsum_eq

/-- Under the hypotheses of `hasSum_of_hasSum_Ico_one` together with `L ≤ 1`,
`subProbMeasureOfWeights p` is a sub-probability measure (`μ Set.univ ≤ 1`). -/
theorem subProbMeasureOfWeights_univ_le_one {p : ℕ → ℝ} {f : ℝ → ℝ} {L : ℝ}
    (hp : ∀ k, 0 ≤ p k) (hf : ∀ s ∈ Set.Ico (0 : ℝ) 1, HasSum (fun k ↦ p k * s ^ k) (f s))
    (htend : Tendsto f (𝓝[<] 1) (𝓝 L)) (hL : L ≤ 1) :
    subProbMeasureOfWeights p Set.univ ≤ 1 := by
  rw [subProbMeasureOfWeights_univ_eq_ofReal hp hf htend]
  exact ENNReal.ofReal_le_one.mpr hL

/-- Under the hypotheses of `hasSum_of_hasSum_Ico_one`, `subProbMeasureOfWeights p` is a finite
measure on `ℕ`. -/
theorem isFiniteMeasure_subProbMeasureOfWeights {p : ℕ → ℝ} {f : ℝ → ℝ} {L : ℝ}
    (hp : ∀ k, 0 ≤ p k) (hf : ∀ s ∈ Set.Ico (0 : ℝ) 1, HasSum (fun k ↦ p k * s ^ k) (f s))
    (htend : Tendsto f (𝓝[<] 1) (𝓝 L)) :
    IsFiniteMeasure (subProbMeasureOfWeights p) :=
  ⟨by rw [subProbMeasureOfWeights_univ_eq_ofReal hp hf htend]; exact ENNReal.ofReal_lt_top⟩

/-- When the radial limit as `s → 1⁻` equals `1`, `subProbMeasureOfWeights p` is a probability
measure on `ℕ`. -/
theorem isProbabilityMeasure_subProbMeasureOfWeights {p : ℕ → ℝ} {f : ℝ → ℝ}
    (hp : ∀ k, 0 ≤ p k) (hf : ∀ s ∈ Set.Ico (0 : ℝ) 1, HasSum (fun k ↦ p k * s ^ k) (f s))
    (htend : Tendsto f (𝓝[<] 1) (𝓝 1)) :
    IsProbabilityMeasure (subProbMeasureOfWeights p) :=
  ⟨by rw [subProbMeasureOfWeights_univ_eq_ofReal hp hf htend, ENNReal.ofReal_one]⟩

/-- Identification of `TauCeti.Probability.pgf id (subProbMeasureOfWeights p)` on `[0, 1]` with
`f` on `[0, 1)` and with `L` at `1`. -/
theorem pgf_subProbMeasureOfWeights {p : ℕ → ℝ} {f : ℝ → ℝ} {L : ℝ}
    (hp : ∀ k, 0 ≤ p k) (hf : ∀ s ∈ Set.Ico (0 : ℝ) 1, HasSum (fun k ↦ p k * s ^ k) (f s))
    (htend : Tendsto f (𝓝[<] 1) (𝓝 L)) :
    (∀ s ∈ Set.Ico (0 : ℝ) 1,
        TauCeti.Probability.pgf id (subProbMeasureOfWeights p) s = f s) ∧
      TauCeti.Probability.pgf id (subProbMeasureOfWeights p) 1 = L := by
  let _ : IsFiniteMeasure (subProbMeasureOfWeights p) :=
    isFiniteMeasure_subProbMeasureOfWeights hp hf htend
  refine ⟨fun s hs ↦ ?_, ?_⟩
  · have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩
    have hpgf := TauCeti.Probability.hasSum_pgf (subProbMeasureOfWeights p) hs_abs
    have hpgf' : HasSum (fun k ↦ p k * s ^ k)
        (TauCeti.Probability.pgf id (subProbMeasureOfWeights p) s) := by
      refine hpgf.congr_fun fun k ↦ ?_
      rw [subProbMeasureOfWeights_real_singleton_of_nonneg (hp k)]
    exact hpgf'.unique (hf s hs)
  · rw [TauCeti.Probability.pgf_one, measureReal_def,
      subProbMeasureOfWeights_univ_eq_ofReal hp hf htend,
      ENNReal.toReal_ofReal (hasSum_of_hasSum_Ico_one hp hf htend).2]

/-- The derivative at `0` of the generating function of `subProbMeasureOfWeights p` recovers
`p 1`. -/
theorem deriv_pgf_subProbMeasureOfWeights_zero {p : ℕ → ℝ} {f : ℝ → ℝ} {L : ℝ}
    (hp : ∀ k, 0 ≤ p k) (hf : ∀ s ∈ Set.Ico (0 : ℝ) 1, HasSum (fun k ↦ p k * s ^ k) (f s))
    (htend : Tendsto f (𝓝[<] 1) (𝓝 L)) :
    deriv (TauCeti.Probability.pgf id (subProbMeasureOfWeights p)) 0 = p 1 := by
  let _ : IsFiniteMeasure (subProbMeasureOfWeights p) :=
    isFiniteMeasure_subProbMeasureOfWeights hp hf htend
  rw [TauCeti.Probability.deriv_pgf_zero, subProbMeasureOfWeights_real_singleton_of_nonneg (hp 1)]

end SubProbMeasure

section LaplaceConst

private lemma integrable_exp_neg_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY_nonneg : ∀ ω, 0 ≤ Y ω)
    (hY_meas : AEMeasurable Y P) {lam : ℝ} (hlam : 0 ≤ lam) :
    Integrable (fun ω ↦ Real.exp (-lam * Y ω)) P := by
  refine (integrable_const (1 : ℝ)).mono'
    (Real.continuous_exp.measurable.comp_aemeasurable
      (hY_meas.const_mul (-lam))).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) (hY_nonneg ω)

private lemma laplace_le_measureReal_add_exp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY_nonneg : ∀ ω, 0 ≤ Y ω)
    (hY_meas : AEMeasurable Y P) {lam w : ℝ} (hlam : 0 < lam) :
    ∫ ω, Real.exp (-lam * Y ω) ∂P ≤
      P.real {ω | Y ω ≤ w} + Real.exp (-lam * w) := by
  set s : Set Ω := {ω | Y ω ≤ w}
  have hs : NullMeasurableSet s P := nullMeasurableSet_le hY_meas aemeasurable_const
  have hind : Integrable (s.indicator fun _ ↦ (1 : ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator₀ hs
  have hexp : Integrable (fun ω ↦ Real.exp (-lam * Y ω)) P :=
    integrable_exp_neg_mul P hY_nonneg hY_meas hlam.le
  have hle : ∀ ω,
      Real.exp (-lam * Y ω) ≤ s.indicator (fun _ ↦ (1 : ℝ)) ω + Real.exp (-lam * w) := by
    intro ω
    by_cases hω : ω ∈ s
    · rw [Set.indicator_of_mem hω]
      have h1 : Real.exp (-lam * Y ω) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) (hY_nonneg ω))
      linarith [Real.exp_pos (-lam * w)]
    · rw [Set.indicator_of_notMem hω, zero_add]
      have hwY : w < Y ω := lt_of_not_ge (by simpa [s] using hω)
      exact Real.exp_le_exp.mpr (by nlinarith)
  have hint := integral_mono hexp (hind.add (integrable_const (Real.exp (-lam * w)))) hle
  change ∫ ω, Real.exp (-lam * Y ω) ∂P ≤
      ∫ ω, s.indicator (fun _ ↦ (1 : ℝ)) ω + Real.exp (-lam * w) ∂P at hint
  have huniv : P.real Set.univ = 1 := by simp [measureReal_def]
  rw [integral_add hind (integrable_const _), integral_indicator₀ hs, setIntegral_const,
    integral_const, smul_eq_mul, smul_eq_mul, mul_one, huniv, one_mul] at hint
  exact hint

private lemma measureReal_le_exp_mul_laplace {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY_nonneg : ∀ ω, 0 ≤ Y ω)
    (hY_meas : AEMeasurable Y P) {lam w : ℝ} (hlam : 0 < lam) :
    P.real {ω | Y ω ≤ w} ≤ Real.exp (lam * w) * ∫ ω, Real.exp (-lam * Y ω) ∂P := by
  set s : Set Ω := {ω | Y ω ≤ w}
  have hs : NullMeasurableSet s P := nullMeasurableSet_le hY_meas aemeasurable_const
  have hind : Integrable (s.indicator fun _ ↦ Real.exp (-lam * w)) P :=
    (integrable_const (Real.exp (-lam * w))).indicator₀ hs
  have hexp : Integrable (fun ω ↦ Real.exp (-lam * Y ω)) P :=
    integrable_exp_neg_mul P hY_nonneg hY_meas hlam.le
  have hle : ∀ ω, s.indicator (fun _ ↦ Real.exp (-lam * w)) ω ≤ Real.exp (-lam * Y ω) := by
    intro ω
    by_cases hω : ω ∈ s
    · rw [Set.indicator_of_mem hω]
      exact Real.exp_le_exp.mpr (by nlinarith [show Y ω ≤ w by simpa [s] using hω])
    · rw [Set.indicator_of_notMem hω]
      exact (Real.exp_pos _).le
  have hint := integral_mono hind hexp hle
  rw [integral_indicator₀ hs, setIntegral_const, smul_eq_mul] at hint
  calc P.real s
      = Real.exp (lam * w) * (P.real s * Real.exp (-lam * w)) := by
        rw [← mul_assoc, mul_comm (Real.exp (lam * w)), mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (lam * w) * ∫ ω, Real.exp (-lam * Y ω) ∂P :=
        mul_le_mul_of_nonneg_left hint (Real.exp_pos _).le

/-- **Constant-limit Laplace-to-CDF convergence**: if nonnegative random variables `Y n` on
probability spaces `(Ω n, P n)` have Laplace transforms converging to the same constant
`c ∈ [0, 1]` for every `lam > 0`, then for every threshold `w > 0`,
`(P n).real {ω | Y n ω ≤ w} → c`. -/
theorem tendsto_measureReal_le_of_tendsto_laplace_const
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (Y : ∀ n, Ω n → ℝ)
    (hY_nonneg : ∀ n ω, 0 ≤ Y n ω) (hY_meas : ∀ n, AEMeasurable (Y n) (P n))
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hlap : ∀ lam : ℝ, 0 < lam →
      Tendsto (fun n ↦ ∫ ω, Real.exp (-lam * Y n ω) ∂(P n)) atTop (𝓝 c))
    {w : ℝ} (hw : 0 < w) :
    Tendsto (fun n ↦ (P n).real {ω | Y n ω ≤ w}) atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨lam₁, hlam₁_pos, hlam₁_lt⟩ : ∃ lam : ℝ, 0 < lam ∧ Real.exp (-lam * w) < ε / 2 := by
    have htend : Tendsto (fun lam : ℝ ↦ Real.exp (-lam * w)) atTop (𝓝 0) := by
      have hneg : Tendsto (fun lam : ℝ ↦ -lam * w) atTop atBot := by
        simpa [Function.comp_def, neg_mul] using
          tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hw)
      exact Real.tendsto_exp_atBot.comp hneg
    obtain ⟨lam, hlt, hpos⟩ :=
      ((htend.eventually (Iio_mem_nhds (half_pos hε))).and (eventually_gt_atTop (0 : ℝ))).exists
    exact ⟨lam, hpos, hlt⟩
  obtain ⟨lam₂, hlam₂_pos, hlam₂_lt⟩ : ∃ lam : ℝ, 0 < lam ∧ Real.exp (lam * w) < 1 + ε / 2 := by
    have htend : Tendsto (fun lam : ℝ ↦ Real.exp (lam * w)) (𝓝[>] 0) (𝓝 1) := by
      have hcont : Continuous (fun lam : ℝ ↦ Real.exp (lam * w)) := by fun_prop
      simpa using (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto (fun lam : ℝ ↦ Real.exp (lam * w)) (𝓝[>] 0) (𝓝 (Real.exp (0 * w))))
    obtain ⟨lam, hlt, hpos⟩ :=
      ((htend.eventually (Iio_mem_nhds (show (1 : ℝ) < 1 + ε / 2 by linarith))).and
        (self_mem_nhdsWithin : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < lam)).exists
    exact ⟨lam, hpos, hlt⟩
  have hE1 : ∀ᶠ n in atTop, c - ε / 2 < ∫ ω, Real.exp (-lam₁ * Y n ω) ∂(P n) :=
    (hlap lam₁ hlam₁_pos).eventually (Ioi_mem_nhds (by linarith))
  have hprod_lt : Real.exp (lam₂ * w) * c < c + ε / 2 := by
    have hdiff : 0 ≤ Real.exp (lam₂ * w) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hlam₂_pos.le hw.le))
    calc Real.exp (lam₂ * w) * c = c + (Real.exp (lam₂ * w) - 1) * c := by ring
      _ ≤ c + (Real.exp (lam₂ * w) - 1) := by gcongr; exact mul_le_of_le_one_right hdiff hc.2
      _ < c + ε / 2 := by linarith
  have hE2 : ∀ᶠ n in atTop,
      Real.exp (lam₂ * w) * ∫ ω, Real.exp (-lam₂ * Y n ω) ∂(P n) < c + ε / 2 :=
    ((hlap lam₂ hlam₂_pos).const_mul (Real.exp (lam₂ * w))).eventually (Iio_mem_nhds hprod_lt)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hE1.and hE2)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn1, hn2⟩ := hN n hn
  have hlow := laplace_le_measureReal_add_exp (P n) (hY_nonneg n) (hY_meas n) (w := w) hlam₁_pos
  have hupp := measureReal_le_exp_mul_laplace (P n) (hY_nonneg n) (hY_meas n) (w := w) hlam₂_pos
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end LaplaceConst

section Witnesses

private lemma tendsto_one_sub_one_sub_rpow_nhdsLT_one {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun s : ℝ ↦ 1 - (1 - s) ^ γ) (𝓝[<] 1) (𝓝 1) := by
  have hcont : ContinuousAt (fun s : ℝ ↦ 1 - (1 - s) ^ γ) 1 := by
    refine ContinuousAt.sub continuousAt_const ?_
    have hpow : ContinuousAt (fun t : ℝ ↦ t ^ γ) (1 - (1 : ℝ)) :=
      Real.continuousAt_rpow_const (1 - (1 : ℝ)) γ (.inr hγ.le)
    simpa [Function.comp_def] using hpow.comp
      ((continuous_sub_left (1 : ℝ)).continuousAt : ContinuousAt (fun s : ℝ ↦ 1 - s) 1)
  have heval : 1 - (1 - (1 : ℝ)) ^ γ = 1 := by
    rw [sub_self, Real.zero_rpow hγ.ne', sub_zero]
  simpa only [heval] using (hcont.tendsto.mono_left nhdsWithin_le_nhds :
    Tendsto (fun s : ℝ ↦ 1 - (1 - s) ^ γ) (𝓝[<] 1) (𝓝 (1 - (1 - (1 : ℝ)) ^ γ)))

/-- For every `γ ∈ (0, 1]`, the Sibuya(`γ`) weights `nonnegBinomialComplCoeff γ` define a
probability measure on `ℕ`. -/
theorem isProbabilityMeasure_subProbMeasureOfWeights_nonnegBinomialComplCoeff
    {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 1) :
    IsProbabilityMeasure (subProbMeasureOfWeights (nonnegBinomialComplCoeff γ)) := by
  refine isProbabilityMeasure_subProbMeasureOfWeights (nonnegBinomialComplCoeff_nonneg hγ)
    (fun s hs ↦ hasSum_nonnegBinomialCompl (abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩))
    (tendsto_one_sub_one_sub_rpow_nhdsLT_one hγ.1)

/-- For every `γ ∈ (0, 1]`, the probability generating function of the Sibuya(`γ`) measure equals
`1 - (1 - s) ^ γ` throughout `[0, 1]`. -/
theorem pgf_subProbMeasureOfWeights_nonnegBinomialComplCoeff {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 1) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      TauCeti.Probability.pgf id (subProbMeasureOfWeights (nonnegBinomialComplCoeff γ)) s =
        1 - (1 - s) ^ γ := by
  have hpgf := pgf_subProbMeasureOfWeights (nonnegBinomialComplCoeff_nonneg hγ)
    (fun s hs ↦ hasSum_nonnegBinomialCompl (abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩))
    (tendsto_one_sub_one_sub_rpow_nhdsLT_one hγ.1)
  intro s hs
  rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
  · rw [hpgf.2, sub_self, Real.zero_rpow hγ.1.ne', sub_zero]
  · exact hpgf.1 s ⟨hs.1, hs_lt⟩

/-- **Positive witness 1**: the Sibuya(`1 / 2`) weights `nonnegBinomialComplCoeff (1 / 2)`
induce a probability measure on `ℕ` whose probability generating function is `1 - (1 - s) ^ (1 / 2)`
on `[0, 1]`. -/
theorem isProbabilityMeasure_sibuyaHalf :
    IsProbabilityMeasure (subProbMeasureOfWeights (nonnegBinomialComplCoeff (1 / 2))) :=
  isProbabilityMeasure_subProbMeasureOfWeights_nonnegBinomialComplCoeff
    ⟨by norm_num, by norm_num⟩

/-- On `[0, 1]`, the probability generating function of the Sibuya(`1 / 2`) measure equals
`1 - (1 - s) ^ (1 / 2)`. -/
theorem pgf_sibuyaHalf :
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      TauCeti.Probability.pgf id (subProbMeasureOfWeights (nonnegBinomialComplCoeff (1 / 2))) s =
        1 - (1 - s) ^ (1 / 2 : ℝ) :=
  pgf_subProbMeasureOfWeights_nonnegBinomialComplCoeff ⟨by norm_num, by norm_num⟩

/-- Singleton mass values of the Sibuya(`1 / 2`) measure at `1` (`1 / 2`) and `2` (`1 / 8`). -/
theorem sibuyaHalf_real_singleton_one_and_two :
    (subProbMeasureOfWeights (nonnegBinomialComplCoeff (1 / 2))).real {1} = 1 / 2 ∧
      (subProbMeasureOfWeights (nonnegBinomialComplCoeff (1 / 2))).real {2} = 1 / 8 := by
  have h1 : nonnegBinomialComplCoeff (1 / 2 : ℝ) 1 = 1 / 2 := nonnegBinomialComplCoeff_one _
  have h2 : nonnegBinomialComplCoeff (1 / 2 : ℝ) 2 = 1 / 8 := by
    rw [nonnegBinomialComplCoeff_succ, ring_choose_succ_succ]
    norm_num
  rw [subProbMeasureOfWeights_real_singleton_of_nonneg (h1 ▸ by norm_num),
    subProbMeasureOfWeights_real_singleton_of_nonneg (h2 ▸ by norm_num), h1, h2]
  exact ⟨rfl, rfl⟩

/-- **Positive witness 2 (strict sub-probability regime)**: weights `(1 / 3) * (1 / 2) ^ k` induce
a finite sub-probability measure on `ℕ` with total mass `2 / 3 < 1` and PGF `(1 / 3) / (1 - s / 2)`
on `[0, 1]`. -/
theorem isFiniteMeasure_subProbGeomThird :
    let p : ℕ → ℝ := fun k ↦ (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ k
    IsFiniteMeasure (subProbMeasureOfWeights p) ∧
      subProbMeasureOfWeights p Set.univ = ENNReal.ofReal (2 / 3) ∧
      subProbMeasureOfWeights p Set.univ ≤ 1 ∧
      TauCeti.Probability.pgf id (subProbMeasureOfWeights p) 1 = 2 / 3 := by
  intro p
  have hp : ∀ k, 0 ≤ p k := fun k ↦ by dsimp [p]; positivity
  have hf : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      HasSum (fun k ↦ p k * s ^ k) ((1 / 3 : ℝ) * (1 - s / 2)⁻¹) := by
    intro s hs
    have hhs := hasSum_geometric_of_lt_one (r := s / 2) (by linarith [hs.1]) (by linarith [hs.2])
    refine (hhs.mul_left (1 / 3 : ℝ)).congr_fun fun k ↦ ?_
    dsimp only [p]
    simp only [one_div]
    ring
  have htend : Tendsto (fun s : ℝ ↦ (1 / 3 : ℝ) * (1 - s / 2)⁻¹) (𝓝[<] 1) (𝓝 (2 / 3)) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ (1 / 3 : ℝ) * (1 - s / 2)⁻¹) 1 := by
      refine continuousAt_const.mul (ContinuousAt.inv₀ ?_ (by norm_num))
      fun_prop
    have heval : (1 / 3 : ℝ) * (1 - (1 : ℝ) / 2)⁻¹ = 2 / 3 := by norm_num
    simpa only [heval] using (hcont.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun s : ℝ ↦ (1 / 3 : ℝ) * (1 - s / 2)⁻¹) (𝓝[<] 1)
        (𝓝 ((1 / 3 : ℝ) * (1 - (1 : ℝ) / 2)⁻¹)))
  exact ⟨isFiniteMeasure_subProbMeasureOfWeights hp hf htend,
    subProbMeasureOfWeights_univ_eq_ofReal hp hf htend,
    subProbMeasureOfWeights_univ_le_one hp hf htend (by norm_num),
    (pgf_subProbMeasureOfWeights hp hf htend).2⟩

/-- **Negative witness 1**: the polynomial `s ↦ 1 - s` has negative `s ^ 1` coefficient `-1`,
and cannot be represented by any nonnegative power series on `[0, 1)`. Moreover,
`nonnegBinomialComplCoeff 2 2 = -1 < 0`, showing sharpness of `γ ≤ 1`. -/
theorem not_exists_nonneg_hasSum_one_sub :
    (¬ ∃ p : ℕ → ℝ, (∀ k, 0 ≤ p k) ∧
        ∀ s ∈ Set.Ico (0 : ℝ) 1, HasSum (fun k ↦ p k * s ^ k) (1 - s)) ∧
      nonnegBinomialComplCoeff 2 2 = -1 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp0, hp⟩
    have h0 := hp 0 ⟨le_rfl, zero_lt_one⟩
    have hp_zero : p 0 = 1 := by
      have heq : (fun k : ℕ ↦ p k * (0 : ℝ) ^ k) = fun k ↦ if k = 0 then p 0 else 0 := by
        ext k; cases k <;> simp
      rw [heq] at h0
      have h1 := (hasSum_ite_eq (0 : ℕ) (p 0)).unique h0
      linarith
    have hs := hp (1 / 2) ⟨by norm_num, by norm_num⟩
    have hnonneg : 0 ≤ (1 - (1 / 2 : ℝ)) - p 0 := by
      have hshift :
          HasSum (fun k : ℕ ↦ p (k + 1) * (1 / 2 : ℝ) ^ (k + 1)) ((1 - (1 / 2 : ℝ)) - p 0) := by
        have h1 := (hasSum_nat_add_iff' (f := fun k ↦ p k * (1 / 2 : ℝ) ^ k) 1).2 hs
        simpa [Finset.sum_range_one] using h1
      exact hshift.nonneg fun k ↦ mul_nonneg (hp0 (k + 1)) (by positivity)
    linarith
  · rw [nonnegBinomialComplCoeff_succ, ring_choose_succ_succ]
    norm_num

/-- **Negative/sharpness witness 2**: the deterministic unit sequence `Y n ≡ 1` has a genuine
Laplace limit `Real.exp (-lam)` for every `lam > 0`, which is non-constant (`exp (-1) ≠ exp (-2)`),
and its CDF fails to converge to any constant `c` across `w > 0` (yielding `0` at `w = 1 / 2` and
`1` at `w = 2`). -/
theorem exists_nonconst_laplace_not_tendsto_measureReal :
    let P : ℕ → Measure Unit := fun _ ↦ Measure.dirac ()
    let Y : ℕ → Unit → ℝ := fun _ _ ↦ 1
    (∀ lam : ℝ,
        Tendsto (fun n ↦ ∫ ω, Real.exp (-lam * Y n ω) ∂(P n)) atTop (𝓝 (Real.exp (-lam)))) ∧
      Real.exp (-(1 : ℝ)) ≠ Real.exp (-(2 : ℝ)) ∧
      ¬ ∃ c : ℝ, ∀ w : ℝ, 0 < w →
        Tendsto (fun n ↦ (P n).real {ω | Y n ω ≤ w}) atTop (𝓝 c) := by
  intro P Y
  refine ⟨fun lam ↦ ?_, fun h ↦ by have := Real.exp_injective h; norm_num at this, ?_⟩
  · simp [P, Y]
  · rintro ⟨c, hc⟩
    have h_half : Tendsto (fun n ↦ (P n).real {ω | Y n ω ≤ (1 / 2 : ℝ)}) atTop (𝓝 0) := by
      have hconst : (fun n ↦ (P n).real {ω | Y n ω ≤ (1 / 2 : ℝ)}) = fun _ ↦ 0 := by
        ext n
        have hempty : {ω : Unit | Y n ω ≤ (1 / 2 : ℝ)} = ∅ := by ext ω; simp [Y]; norm_num
        rw [hempty, measureReal_empty]
      rw [hconst]
      exact tendsto_const_nhds
    have h_two : Tendsto (fun n ↦ (P n).real {ω | Y n ω ≤ (2 : ℝ)}) atTop (𝓝 1) := by
      have hconst : (fun n ↦ (P n).real {ω | Y n ω ≤ (2 : ℝ)}) = fun _ ↦ 1 := by
        ext n
        have huniv : {ω : Unit | Y n ω ≤ (2 : ℝ)} = Set.univ := by ext ω; simp [Y]
        rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]
      rw [hconst]
      exact tendsto_const_nhds
    have hc0 : c = 0 := tendsto_nhds_unique (hc (1 / 2) (by norm_num)) h_half
    have hc1 : c = 1 := tendsto_nhds_unique (hc 2 (by norm_num)) h_two
    linarith

/-- **Sharpness witness 3 (`w > 0` boundary)**: for `Y n ≡ 1 / (n + 1)` under `Measure.dirac ()`,
the Laplace transform converges to the constant `1 ∈ [0, 1]` for every `lam > 0`, yet at `w = 0`
the cumulative probability `(P n).real {ω | Y n ω ≤ 0}` vanishes identically and fails to
converge to `1`. -/
theorem exists_laplace_const_one_not_tendsto_measureReal_zero :
    let P : ℕ → Measure Unit := fun _ ↦ Measure.dirac ()
    let Y : ℕ → Unit → ℝ := fun n _ ↦ 1 / ((n : ℝ) + 1)
    (∀ n ω, 0 ≤ Y n ω) ∧
      (∀ lam : ℝ, 0 < lam →
        Tendsto (fun n ↦ ∫ ω, Real.exp (-lam * Y n ω) ∂(P n)) atTop (𝓝 1)) ∧
      ¬ Tendsto (fun n ↦ (P n).real {ω | Y n ω ≤ 0}) atTop (𝓝 1) := by
  intro P Y
  refine ⟨fun n _ ↦ by dsimp [Y]; positivity, fun lam _ ↦ ?_, ?_⟩
  · have harg : Tendsto (fun n : ℕ ↦ -lam * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (-lam)
    simpa [P, Y, Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp harg
  · have hzero : (fun n ↦ (P n).real {ω | Y n ω ≤ 0}) = fun _ ↦ 0 := by
      ext n
      have hempty : {ω : Unit | Y n ω ≤ 0} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, Y]
        positivity
      rw [hempty, measureReal_empty]
    rw [hzero]
    intro ht
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds ht
    norm_num at h01

end Witnesses

end ProbabilityTheory
