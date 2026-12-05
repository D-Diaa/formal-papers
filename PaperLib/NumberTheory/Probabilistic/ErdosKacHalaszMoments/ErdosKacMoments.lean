module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Uniform

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.Probabilistic.TuranKubiliusHalaszDelan.TuranKubiliusMoments
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Granville–Soundararajan Truncated Additive Model and Gaussian Moments

Formalization under standard Lean axioms of the Granville–Soundararajan method of moments
for truncated strongly additive functions:
1. Centered prime divisibility indicators, local prime moments, the Granville–Soundararajan
   cutoff `z(x) = x ^ (1 / log (log (log x)))`, model and prime-sum variances, and empirical
   natural-number probability measures `uniformNatProbMeasure`;
2. Chinese Remainder Theorem prime-product periodicity discrepancy bounds;
3. Inductive tuple-moment asymptotics and convergence of all standardized integer moments of
   the truncated model (and of the truncated `ω(n)` model) to Gaussian moments.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Nat Topology

namespace NumberTheory.ChakravalaErdosKac

/-! ### Part 1: Truncated Additive Model, CRT Periodicity, and Granville–Soundararajan Moments -/

/-- Centered prime divisibility indicator `1_{p ∣ n} - 1 / p`. -/
@[expose] noncomputable def centeredPrimeIndicator (p n : ℕ) : ℝ :=
  (if p ∣ n then (1 : ℝ) else 0) - (p : ℝ)⁻¹

/-- Definitional unfolding of `centeredPrimeIndicator`. -/
theorem centeredPrimeIndicator_def : centeredPrimeIndicator =
    fun p n : ℕ ↦ (if p ∣ n then (1 : ℝ) else 0) - (p : ℝ)⁻¹ := rfl

/-- Applied unfolding of `centeredPrimeIndicator`. -/
@[grind =] theorem centeredPrimeIndicator_apply (p n : ℕ) :
    centeredPrimeIndicator p n = (if p ∣ n then (1 : ℝ) else 0) - (p : ℝ)⁻¹ := rfl

/-- Evaluation of `centeredPrimeIndicator p` at `0`. -/
@[simp, grind =] theorem centeredPrimeIndicator_zero_right (p : ℕ) :
    centeredPrimeIndicator p 0 = 1 - (p : ℝ)⁻¹ := by simp [centeredPrimeIndicator_apply]

/-- Evaluation of `centeredPrimeIndicator p` at `1` for `p ≠ 1`. -/
@[simp, grind =] theorem centeredPrimeIndicator_one_right {p : ℕ} (hp : p ≠ 1) :
    centeredPrimeIndicator p 1 = -(p : ℝ)⁻¹ := by simp [centeredPrimeIndicator_apply, hp]

/-- Periodicity `centeredPrimeIndicator p (n + p) = centeredPrimeIndicator p n`. -/
theorem centeredPrimeIndicator_add_self (p n : ℕ) :
    centeredPrimeIndicator p (n + p) = centeredPrimeIndicator p n := by
  simp [centeredPrimeIndicator_apply, Nat.dvd_add_self_right]

/-- Uniform bound `|centeredPrimeIndicator p n| ≤ 1` for `1 ≤ p`. -/
theorem abs_centeredPrimeIndicator_le_one {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    |centeredPrimeIndicator p n| ≤ 1 := by
  have h1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp)
  have h0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
  rw [centeredPrimeIndicator_apply]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- Local prime moment `(1/p) * (1 - 1/p)^k + (1 - 1/p) * (-1/p)^k`. -/
@[expose] noncomputable def localPrimeMoment (p k : ℕ) : ℝ :=
  (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ k + (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ k

/-- Definitional unfolding of `localPrimeMoment`. -/
theorem localPrimeMoment_def : localPrimeMoment = fun p k : ℕ ↦
    (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ k + (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ k := rfl

/-- Applied unfolding of `localPrimeMoment`. -/
@[grind =] theorem localPrimeMoment_apply (p k : ℕ) : localPrimeMoment p k =
    (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ k + (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ k := rfl

/-- Zeroth local prime moment equals `1`. -/
@[simp, grind =] theorem localPrimeMoment_zero (p : ℕ) : localPrimeMoment p 0 = 1 := by
  simp [localPrimeMoment_apply]

/-- First local prime moment vanishes. -/
@[simp, grind =] theorem localPrimeMoment_one (p : ℕ) : localPrimeMoment p 1 = 0 := by
  rw [localPrimeMoment_apply]; ring

/-- Second local prime moment equals `p⁻¹ - (p⁻¹)^2`. -/
@[simp, grind =] theorem localPrimeMoment_two (p : ℕ) :
    localPrimeMoment p 2 = (p : ℝ)⁻¹ - (p : ℝ)⁻¹ ^ 2 := by rw [localPrimeMoment_apply]; ring

/-- Uniform upper bound `|localPrimeMoment p k| ≤ 2 * p⁻¹` for `1 ≤ k`. -/
theorem abs_localPrimeMoment_le_two_div {p k : ℕ} (hk : 1 ≤ k) :
    |localPrimeMoment p k| ≤ 2 * (p : ℝ)⁻¹ := by
  rcases k with _ | m; · omega
  rcases eq_zero_or_pos p with rfl | hp; · simp [localPrimeMoment_apply]
  have h0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have h1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp)
  have ha : |1 - (p : ℝ)⁻¹| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [show localPrimeMoment p (m + 1) = (p : ℝ)⁻¹ * ((1 - (p : ℝ)⁻¹) ^ (m + 1) -
      (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ m) by rw [localPrimeMoment_apply]; ring,
    abs_mul, abs_of_nonneg h0]
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
    ((abs_pow _ _).trans_le (pow_le_one₀ (abs_nonneg _) ha))
    (show |(1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ m| ≤ 1 by
      rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg h0]
      exact (mul_le_mul ha (pow_le_one₀ h0 h1) (by positivity) zero_le_one).trans_eq
        (one_mul 1)))) h0).trans_eq (by ring)

/-- Bounds `0 ≤ localPrimeMoment p 2 ≤ 1 / 2` for any prime `p`. -/
theorem localPrimeMoment_two_bounds {p : ℕ} (hp : p.Prime) :
    0 ≤ localPrimeMoment p 2 ∧ localPrimeMoment p 2 ≤ 1 / 2 := by
  rw [localPrimeMoment_two]; have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have hle : (p : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
  constructor <;> nlinarith

/-- The Granville–Soundararajan prime cutoff `z(x) = x ^ (1 / log (log (log x)))`. -/
@[expose] noncomputable def granvilleCutoff (x : ℝ) : ℝ :=
  x ^ (1 / Real.log (Real.log (Real.log x)))

/-- Definitional unfolding of `granvilleCutoff`. -/
theorem granvilleCutoff_def :
    granvilleCutoff = fun x : ℝ ↦ x ^ (1 / Real.log (Real.log (Real.log x))) := rfl

/-- Applied unfolding of `granvilleCutoff`. -/
@[simp, grind =] theorem granvilleCutoff_apply (x : ℝ) :
    granvilleCutoff x = x ^ (1 / Real.log (Real.log (Real.log x))) := rfl

private lemma tendsto_log_log_real : Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private lemma tendsto_log_log_log_real :
    Tendsto (fun x : ℝ ↦ Real.log (Real.log (Real.log x))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_log_real

private lemma tendsto_rpow_inv_of_le_log3 {ψ : ℝ → ℝ} (hψ0 : ∀ᶠ x in atTop, 0 < ψ x)
    (hψle : ∀ᶠ x in atTop, ψ x ≤ Real.log (Real.log (Real.log x))) :
    Tendsto (fun x : ℝ ↦ x ^ (1 / ψ x)) atTop atTop := by
  refine (Real.tendsto_exp_atTop.comp (tendsto_atTop_mono' atTop ?_
    ((Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).atTop_div_const zero_lt_two))).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx0 ↦ Real.exp_log (Real.rpow_pos_of_pos hx0 _))
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_log_log_real.eventually_gt_atTop (1 : ℝ),
    hψ0, hψle] with x hx1 _ hψp hle
  have hL : 0 < Real.log x := Real.log_pos hx1
  have hsub := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL); rw [Real.log_sqrt hL.le] at hsub
  have hLLL : ψ x ≤ 2 * Real.sqrt (Real.log x) :=
    hle.trans ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
  change Real.sqrt (Real.log x) / 2 ≤ Real.log (x ^ (1 / ψ x))
  rw [Real.log_rpow (by linarith), one_div_mul_eq_div,
    show Real.sqrt (Real.log x) / 2 = Real.log x / (2 * Real.sqrt (Real.log x)) by
      rw [div_eq_div_iff two_ne_zero (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hL).ne')]
      nlinarith [Real.mul_self_sqrt hL.le]]
  exact div_le_div_of_nonneg_left hL.le hψp hLLL

private lemma tendsto_rpow_inv_pow_div_atTop {ψ : ℝ → ℝ} (hψ : Tendsto ψ atTop atTop) (k : ℕ) :
    Tendsto (fun x : ℝ ↦ (x ^ (1 / ψ x)) ^ k / x) atTop (𝓝 0) := by
  refine squeeze_zero' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦
      div_nonneg (pow_nonneg (Real.rpow_nonneg hx.le _) k) hx.le) ?_
    (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop :
      Tendsto (fun x : ℝ ↦ (1 : ℝ) / Real.sqrt x) atTop (𝓝 0))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hψ.eventually_ge_atTop (max (2 * (k : ℝ)) 1)]
    with x hx1 hψk
  have hx0 : 0 < x := by linarith
  have hψ0 : 0 < ψ x := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hψk)
  have hpow : (x ^ (1 / ψ x)) ^ k ≤ Real.sqrt x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, Real.sqrt_eq_rpow]
    refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
    rw [one_div, mul_comm, ← div_eq_mul_inv, div_le_div_iff₀ hψ0 two_pos]
    linarith [(le_max_left _ _).trans hψk]
  refine (div_le_div_of_nonneg_right hpow hx0.le).trans_eq ?_
  rw [div_eq_div_iff hx0.ne' (Real.sqrt_pos.mpr hx0).ne']; nlinarith [Real.mul_self_sqrt hx0.le]

/-- `granvilleCutoff x → ∞` as `x → ∞`. -/
theorem granvilleCutoff_tendsto_atTop : Tendsto granvilleCutoff atTop atTop :=
  tendsto_rpow_inv_of_le_log3 (tendsto_log_log_log_real.eventually_gt_atTop 0)
    (Eventually.of_forall fun _ ↦ le_rfl)

/-- For every fixed `k : ℕ`, `granvilleCutoff x ^ k / x → 0` as `x → ∞`. -/
theorem granvilleCutoff_pow_div_tendsto_zero (k : ℕ) :
    Tendsto (fun x : ℝ ↦ granvilleCutoff x ^ k / x) atTop (𝓝 0) :=
  tendsto_rpow_inv_pow_div_atTop tendsto_log_log_log_real k

/-- Truncated centered additive model `∑_{p ≤ z} c(p) * (1_{p ∣ n} - 1/p)`. -/
@[expose] noncomputable def truncatedCenteredModel (c : ℕ → ℝ) (z : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊z⌋₊, c p * centeredPrimeIndicator p n

/-- Definitional unfolding of `truncatedCenteredModel`. -/
theorem truncatedCenteredModel_def : truncatedCenteredModel = fun (c : ℕ → ℝ) (z : ℝ) (n : ℕ) ↦
    ∑ p ∈ Nat.primesLE ⌊z⌋₊, c p * centeredPrimeIndicator p n := rfl

/-- Applied unfolding of `truncatedCenteredModel`. -/
@[grind =] theorem truncatedCenteredModel_apply (c : ℕ → ℝ) (z : ℝ) (n : ℕ) :
    truncatedCenteredModel c z n = ∑ p ∈ Nat.primesLE ⌊z⌋₊, c p * centeredPrimeIndicator p n := rfl

/-- Zero weights give `0` for `truncatedCenteredModel`. -/
@[simp, grind =] theorem truncatedCenteredModel_zero_left (z : ℝ) (n : ℕ) :
    truncatedCenteredModel (fun _ ↦ 0) z n = 0 := by simp [truncatedCenteredModel_apply]

/-- At cutoff `z = 0`, `truncatedCenteredModel c 0 n = 0`. -/
@[simp, grind =] theorem truncatedCenteredModel_zero_right (c : ℕ → ℝ) (n : ℕ) :
    truncatedCenteredModel c 0 n = 0 := by simp [truncatedCenteredModel_apply]

/-- Additivity of `truncatedCenteredModel` in the prime weights `c`. -/
theorem truncatedCenteredModel_add (c₁ c₂ : ℕ → ℝ) (z : ℝ) (n : ℕ) :
    truncatedCenteredModel (fun p ↦ c₁ p + c₂ p) z n =
      truncatedCenteredModel c₁ z n + truncatedCenteredModel c₂ z n := by
  simp only [truncatedCenteredModel_apply, add_mul, sum_add_distrib]

/-- Scalar homogeneity of `truncatedCenteredModel`. -/
theorem truncatedCenteredModel_smul (a : ℝ) (c : ℕ → ℝ) (z : ℝ) (n : ℕ) :
    truncatedCenteredModel (fun p ↦ a * c p) z n = a * truncatedCenteredModel c z n := by
  simp only [truncatedCenteredModel_apply, mul_assoc, ← mul_sum]

/-- Expression of `truncatedCenteredModel c z n` via `n.primeFactors`. -/
theorem truncatedCenteredModel_eq_sum_primeFactors (c : ℕ → ℝ) {z : ℝ} (hz : 0 ≤ z) {n : ℕ}
    (hn : 1 ≤ n) : truncatedCenteredModel c z n =
      (∑ p ∈ n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ z), c p) -
        ∑ p ∈ Nat.primesLE ⌊z⌋₊, c p / (p : ℝ) := by
  classical
  have hfilt : n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ z) =
      (Nat.primesLE ⌊z⌋₊).filter (· ∣ n) := by
    ext p; simp only [mem_filter, Nat.mem_primeFactors, Nat.mem_primesLE, Nat.le_floor_iff hz]
    exact ⟨fun ⟨⟨hp, _, _⟩, hpz⟩ ↦ ⟨⟨hpz, hp⟩, by assumption⟩,
      fun ⟨⟨hpz, hp⟩, hd⟩ ↦ ⟨⟨hp, hd, by omega⟩, hpz⟩⟩
  rw [truncatedCenteredModel_apply, hfilt, sum_filter, ← sum_sub_distrib]
  exact sum_congr rfl fun p _ ↦ by
    rw [centeredPrimeIndicator_apply]; split_ifs <;> [ring; simp [div_eq_mul_inv]]

/-- Specialization of `truncatedCenteredModel` at unit prime weights `c ≡ 1`. -/
theorem truncatedCenteredModel_one_weights_eq {z : ℝ} (hz : 0 ≤ z) {n : ℕ} (hn : 1 ≤ n) :
    truncatedCenteredModel (fun _ ↦ 1) z n =
      ((n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ z)).card : ℝ) -
        ∑ p ∈ Nat.primesLE ⌊z⌋₊, (p : ℝ)⁻¹ := by
  simpa [one_div] using truncatedCenteredModel_eq_sum_primeFactors (fun _ ↦ 1) hz hn

/-- Model variance `∑_{p ≤ z} c(p)^2 * localPrimeMoment p 2`. -/
@[expose] noncomputable def primeModelVariance (c : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊z⌋₊, (c p) ^ 2 * localPrimeMoment p 2

/-- Definitional unfolding of `primeModelVariance`. -/
theorem primeModelVariance_def : primeModelVariance = fun (c : ℕ → ℝ) (z : ℝ) ↦
    ∑ p ∈ Nat.primesLE ⌊z⌋₊, (c p) ^ 2 * localPrimeMoment p 2 := rfl

/-- Applied unfolding of `primeModelVariance`. -/
@[simp, grind =] theorem primeModelVariance_apply (c : ℕ → ℝ) (z : ℝ) :
    primeModelVariance c z = ∑ p ∈ Nat.primesLE ⌊z⌋₊, (c p) ^ 2 * localPrimeMoment p 2 := rfl

/-- Nonnegativity of `primeModelVariance c z`. -/
theorem primeModelVariance_nonneg (c : ℕ → ℝ) (z : ℝ) : 0 ≤ primeModelVariance c z :=
  sum_nonneg fun p hp ↦
    mul_nonneg (sq_nonneg (c p)) (localPrimeMoment_two_bounds (Nat.mem_primesLE.mp hp).2).1

/-- Classical prime-reciprocal variance `∑_{p ≤ x} c(p)^2 / p`. -/
@[expose] noncomputable def primeSumVariance (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, (c p) ^ 2 / (p : ℝ)

/-- Definitional unfolding of `primeSumVariance`. -/
theorem primeSumVariance_def : primeSumVariance = fun (c : ℕ → ℝ) (x : ℝ) ↦
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, (c p) ^ 2 / (p : ℝ) := rfl

/-- Applied unfolding of `primeSumVariance`. -/
@[simp, grind =] theorem primeSumVariance_apply (c : ℕ → ℝ) (x : ℝ) :
    primeSumVariance c x = ∑ p ∈ Nat.primesLE ⌊x⌋₊, (c p) ^ 2 / (p : ℝ) := rfl

private lemma sum_primesLE_inv_sq_le_one (N : ℕ) : ∑ p ∈ Nat.primesLE N, ((p : ℝ) ^ 2)⁻¹ ≤ 1 := by
  have hIcc (M : ℕ) : ∑ k ∈ Icc 2 M, ((k : ℝ) ^ 2)⁻¹ ≤ 1 - ((max M 1 : ℕ) : ℝ)⁻¹ := by
    induction M with | zero => simp | succ M ih =>
      rcases eq_or_ne M 0 with rfl | hM0; · simp
      rw [show Icc 2 (M + 1) = insert (M + 1) (Icc 2 M) by ext; simp; omega,
        sum_insert (by simp), max_eq_left (by omega)]
      rw [max_eq_left (by omega)] at ih
      have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
      have hstep : (((M + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (M : ℝ)⁻¹ - ((M + 1 : ℕ) : ℝ)⁻¹ := by
        rw [Nat.cast_add, Nat.cast_one,
          show (M : ℝ)⁻¹ - (M + 1 : ℝ)⁻¹ = ((M : ℝ) * (M + 1 : ℝ))⁻¹ by field_simp; ring]
        exact inv_anti₀ (mul_pos hM (by linarith)) (by nlinarith)
      linarith
  exact (sum_le_sum_of_subset_of_nonneg (fun p hp ↦
    mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.two_le, (Nat.mem_primesLE.mp hp).1⟩)
    fun _ _ _ ↦ by positivity).trans ((hIcc N).trans (sub_le_self _ (by positivity)))

/-- Difference bound `0 ≤ primeSumVariance c z - primeModelVariance c z ≤ 1` when `|c p| ≤ 1`. -/
theorem primeSumVariance_sub_primeModelVariance_le {c : ℕ → ℝ}
    (hc : ∀ p : ℕ, p.Prime → |c p| ≤ 1) (z : ℝ) :
    0 ≤ primeSumVariance c z - primeModelVariance c z ∧
      primeSumVariance c z - primeModelVariance c z ≤ 1 := by
  refine ⟨sub_nonneg.mpr (sum_le_sum fun p _ ↦ ?_), ?_⟩
  · rw [localPrimeMoment_two, inv_pow, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (sq_nonneg _)
  · rw [primeSumVariance_apply, primeModelVariance_apply, ← sum_sub_distrib]
    refine (sum_le_sum fun p hp ↦ ?_).trans (sum_primesLE_inv_sq_le_one ⌊z⌋₊)
    have hcp : (c p) ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hc p (Nat.mem_primesLE.mp hp).2)
    rw [localPrimeMoment_two, inv_pow, div_eq_mul_inv, ← mul_sub, sub_sub_cancel]
    exact mul_le_of_le_one_left (by positivity) hcp

/-- Empirical probability measure of `f : ℕ → ℝ` pushed forward from `{1, ..., max N 1}`. -/
@[expose] noncomputable def uniformNatProbMeasure (f : ℕ → ℝ) (N : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(Measure.uniformOfFinset (Icc 1 (max N 1))).map f, ⟨by
    have hne : ((Icc 1 (max N 1)).card : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr
      (card_ne_zero.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, le_max_right N 1⟩⟩)
    simp only [Measure.map_apply (measurable_of_countable f) MeasurableSet.univ,
      Set.preimage_univ, Measure.uniformOfFinset_apply, Set.mem_univ, filter_true]
    exact ENNReal.div_self hne (ENNReal.natCast_ne_top _)⟩⟩

/-- Definitional coercion of `uniformNatProbMeasure f N` to `Measure ℝ`. -/
theorem coe_uniformNatProbMeasure_def (f : ℕ → ℝ) (N : ℕ) : (uniformNatProbMeasure f N :
    Measure ℝ) = (Measure.uniformOfFinset (Finset.Icc 1 (max N 1))).map f := rfl

/-- Coercion of `uniformNatProbMeasure f N` to `Measure ℝ` for `1 ≤ N`. -/
@[simp] theorem coe_uniformNatProbMeasure_of_pos (f : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (uniformNatProbMeasure f N : Measure ℝ) = (uniformOn (Finset.Icc 1 N : Set ℕ)).map f := by
  rw [coe_uniformNatProbMeasure_def, max_eq_left hN, uniformOn_coe_finset_eq_uniformOfFinset]

/-- Integrability of any function `h : ℝ → ℝ` against `uniformNatProbMeasure f N`. -/
theorem integrable_uniformNatProbMeasure (f : ℕ → ℝ) (N : ℕ) (h : ℝ → ℝ) :
    Integrable h (uniformNatProbMeasure f N : Measure ℝ) := by
  rw [coe_uniformNatProbMeasure_def, ← uniformOn_coe_finset_eq_uniformOfFinset]
  exact integrable_map_uniformOn_finset (Icc 1 (max N 1)) f h

/-- Bochner integral against `uniformNatProbMeasure f N` for `1 ≤ N`. -/
theorem integral_uniformNatProbMeasure {f : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N) (h : ℝ → ℝ) :
    ∫ x : ℝ, h x ∂(uniformNatProbMeasure f N : Measure ℝ) =
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, h (f n) := by
  rw [coe_uniformNatProbMeasure_of_pos f hN,
    integral_map_uniformOn_finset (Icc 1 N) f h, Nat.card_Icc, smul_eq_mul]; simp

/-- Cumulative distribution function of `uniformNatProbMeasure f N` for `1 ≤ N`. -/
theorem cdf_uniformNatProbMeasure {f : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N) (a : ℝ) :
    ProbabilityTheory.cdf (uniformNatProbMeasure f N : Measure ℝ) a =
      (((Finset.Icc 1 N).filter (fun n ↦ f n ≤ a)).card : ℝ) / (N : ℝ) := by
  classical
  rw [coe_uniformNatProbMeasure_of_pos f hN,
    cdf_map_uniformOn_finset (Icc 1 N) ⟨1, mem_Icc.mpr ⟨le_rfl, hN⟩⟩ f a, Nat.card_Icc]; simp

/-- Characteristic function of `uniformNatProbMeasure f N` for `1 ≤ N`. -/
theorem charFun_uniformNatProbMeasure {f : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    MeasureTheory.charFun (uniformNatProbMeasure f N : Measure ℝ) t =
      (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, Complex.exp ((t : ℂ) * (f n : ℂ) * Complex.I) := by
  rw [charFun_apply_real, coe_uniformNatProbMeasure_of_pos f hN,
    integral_map_uniformOn_finset (Icc 1 N) f _, Nat.card_Icc,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]; simp only [Nat.add_sub_cancel]

/-! #### CRT Prime-Product Periodicity -/

private lemma periodic_add_mul {f : ℕ → ℝ} {q : ℕ} (hf : ∀ n, f (n + q) = f n) (n m : ℕ) :
    f (n + q * m) = f n := by
  induction m with | zero => simp | succ m ih => rw [mul_add, mul_one, ← add_assoc, hf, ih]

private lemma abs_sum_Icc_sub_mul_avg_le {f : ℕ → ℝ} {Q : ℕ} (hQ : 0 < Q)
    (hf_per : ∀ n, f (n + Q) = f n) (hf_bd : ∀ n, |f n| ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    |(N : ℝ)⁻¹ * ∑ n ∈ Icc 1 N, f n - (Q : ℝ)⁻¹ * ∑ r ∈ range Q, f r| ≤
      2 * (Q : ℝ) / (N : ℝ) := by
  let m := N / Q; let r := N % Q
  have hdiv : m * Q + r = N := by dsimp [m, r]; rw [mul_comm, Nat.div_add_mod N Q]
  have hshift (M : ℕ) : ∑ n ∈ Icc 1 M, f n = ∑ k ∈ range M, f (k + 1) := by
    rw [← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range, Order.succ_eq_add_one, Nat.add_sub_cancel]
    exact sum_congr rfl fun _ _ ↦ by rw [add_comm]
  have hper_range : ∑ t ∈ range Q, f (t + 1) = ∑ t ∈ range Q, f t := by
    obtain ⟨Q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hQ.ne'
    rw [sum_range_succ, sum_range_succ', ← zero_add (Q' + 1), hf_per 0, add_comm]
  have hblk (k : ℕ) : ∑ n ∈ range (k * Q), f (n + 1) = (k : ℝ) * ∑ t ∈ range Q, f t := by
    induction k with | zero => simp | succ k ih =>
      rw [Nat.succ_mul, sum_range_add, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact congrArg _ ((sum_congr rfl fun t _ ↦ by
        rw [show k * Q + t + 1 = t + 1 + Q * k by ring]
        exact periodic_add_mul hf_per _ k).trans hper_range)
  set μ₀ : ℝ := (Q : ℝ)⁻¹ * ∑ t ∈ range Q, f t
  have hQ0 : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ; have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hμ : |μ₀| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hQ0.le)]
    exact (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun t _ ↦ hf_bd t)) (inv_nonneg.mpr hQ0.le)).trans_eq (by simp [hQ0.ne'])
  have hsc : (N : ℝ)⁻¹ * ∑ n ∈ Icc 1 N, f n - μ₀ =
      (N : ℝ)⁻¹ * ((∑ n ∈ range r, f (m * Q + n + 1)) - (r : ℝ) * μ₀) := by
    have hNc : (N : ℝ) = (m : ℝ) * (Q : ℝ) + (r : ℝ) := by exact_mod_cast hdiv.symm
    have hQm : (Q : ℝ) * μ₀ = ∑ t ∈ range Q, f t := by
      dsimp [μ₀]; rw [← mul_assoc, mul_inv_cancel₀ hQ0.ne', one_mul]
    rw [hshift, show ∑ k ∈ range N, f (k + 1) = ∑ k ∈ range (m * Q + r), f (k + 1) by rw [hdiv],
      sum_range_add, hblk, ← hQm, hNc]; field_simp [hNc ▸ hN0.ne']; ring
  have htl : |∑ n ∈ range r, f (m * Q + n + 1)| ≤ (r : ℝ) :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun _ _ ↦ hf_bd _).trans_eq (by simp))
  have hrm : |(r : ℝ) * μ₀| ≤ (r : ℝ) := (abs_mul _ _).trans_le
    ((mul_le_of_le_one_right (abs_nonneg _) hμ).trans_eq (abs_of_nonneg (Nat.cast_nonneg r)))
  have hrQ : (r : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (Nat.mod_lt N hQ).le
  rw [hsc, abs_mul, abs_of_nonneg (inv_nonneg.mpr hN0.le)]
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (show _ ≤ 2 * (Q : ℝ) by linarith))
    (inv_nonneg.mpr hN0.le)).trans_eq (by ring)

/-- CRT prime-product periodicity discrepancy bound on `{1, ..., ⌊x⌋₊}`. -/
theorem abs_avg_prod_centeredPrimeIndicator_sub_localPrimeMoment_le
    (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (α : ℕ → ℕ) {x : ℝ} (hx : 1 ≤ x) :
    |(⌊x⌋₊ : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∏ q ∈ S, centeredPrimeIndicator q n ^ α q -
      ∏ q ∈ S, localPrimeMoment q (α q)| ≤ 2 * ((∏ q ∈ S, q : ℕ) : ℝ) / (⌊x⌋₊ : ℝ) := by
  have hN : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  let Q : ℕ := ∏ q ∈ S, q; have hQ0 : 0 < Q := prod_pos fun q hq ↦ (hS q hq).pos
  let f : ℕ → ℝ := fun n ↦ ∏ q ∈ S, centeredPrimeIndicator q n ^ α q
  have hf_per : ∀ n, f (n + Q) = f n := fun n ↦ prod_congr rfl fun q hq ↦ by
    obtain ⟨k, hk⟩ := dvd_prod_of_mem (fun x ↦ x) hq
    rw [show n + Q = n + q * k by dsimp [Q]; rw [hk],
      periodic_add_mul (centeredPrimeIndicator_add_self q) n k]
  have hf_bd : ∀ n, |f n| ≤ 1 := fun n ↦ by
    dsimp [f]; rw [abs_prod]
    exact prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun q hq ↦ (abs_pow _ _).trans_le
      (pow_le_one₀ (abs_nonneg _) (abs_centeredPrimeIndicator_le_one (hS q hq).one_le n))
  have havg : (Q : ℝ)⁻¹ * ∑ r ∈ range Q, f r = ∏ q ∈ S, localPrimeMoment q (α q) := by
    have hcrt := ArithmeticFunction.erdosKac_crt_period_product_sum S hS α
    simp_rw [← centeredPrimeIndicator_apply, ← localPrimeMoment_apply] at hcrt
    rw [hcrt, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hQ0.ne'), one_mul]
  simpa only [f, havg] using abs_sum_Icc_sub_mul_avg_le hQ0 hf_per hf_bd hN

/-! #### Inductive Tuple Moment Asymptotics -/

private def tupleMult {α : Type*} [Fintype α] (p : α → ℕ) (q : ℕ) : ℕ :=
  (univ.filter fun i ↦ p i = q).card

private lemma prod_comp_tuple_subset {α : Type*} [Fintype α] {P : Finset ℕ}
    (p : α → ℕ) (hp : ∀ i, p i ∈ P) (f : ℕ → ℝ) :
    ∏ i : α, f (p i) = ∏ q ∈ P, f q ^ tupleMult p q := by
  rw [← prod_fiberwise_of_maps_to' (s := univ) (t := P) (fun i _ ↦ hp i) f]
  exact prod_congr rfl fun q _ ↦ by rw [prod_const, tupleMult]

private noncomputable def tupleSum (c : ℕ → ℝ) (P S : Finset ℕ) : ℝ :=
  ∑ p ∈ Fintype.piFinset (fun _ : S ↦ P),
    ∏ q ∈ P, (c q) ^ tupleMult p q * localPrimeMoment q (tupleMult p q)

private lemma tupleSum_empty (c : ℕ → ℝ) (P : Finset ℕ) : tupleSum c P ∅ = 1 := by
  rw [tupleSum, show Fintype.piFinset (fun _ : (∅ : Finset ℕ) ↦ P) =
    {fun i ↦ False.elim (notMem_empty i.1 i.2)} from eq_singleton_iff_unique_mem.mpr
    ⟨Fintype.mem_piFinset.mpr fun i ↦ False.elim (notMem_empty i.1 i.2),
      fun _ _ ↦ funext fun i ↦ False.elim (notMem_empty i.1 i.2)⟩, sum_singleton]
  exact prod_eq_one fun _ _ ↦ by simp [tupleMult]

private lemma tupleSum_empty_primes (c : ℕ → ℝ) {S : Finset ℕ} (hS : S.Nonempty) :
    tupleSum c ∅ S = 0 := by
  rw [tupleSum, show Fintype.piFinset (fun _ : S ↦ (∅ : Finset ℕ)) = ∅ from
    eq_empty_iff_forall_notMem.mpr fun p hp ↦
      let ⟨s₀, hs₀⟩ := hS; notMem_empty _ (Fintype.mem_piFinset.mp hp ⟨s₀, hs₀⟩), sum_empty]

private lemma tupleSum_range_eq (c : ℕ → ℝ) (P : Finset ℕ) (k : ℕ) :
    ∑ p ∈ Fintype.piFinset (fun _ : Fin k ↦ P),
        ∏ q ∈ P, (c q) ^ tupleMult p q * localPrimeMoment q (tupleMult p q) =
      tupleSum c P (range k) := by
  let e : Fin k ≃ ↥(range k) := ⟨fun i ↦ ⟨i.1, mem_range.mpr i.2⟩,
    fun i ↦ ⟨i.1, mem_range.mp i.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine sum_bij (fun p _ ↦ p ∘ e.symm)
    (fun p hp ↦ Fintype.mem_piFinset.mpr fun j ↦ Fintype.mem_piFinset.mp hp _)
    (fun _ _ _ _ h ↦ funext fun i ↦ by simpa [e] using congrFun h (e i))
    (fun p' hp' ↦ ⟨p' ∘ e, Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mp hp' _,
      funext fun j ↦ by simp [e]⟩) fun p _ ↦ prod_congr rfl fun q _ ↦ ?_
  rw [show tupleMult (p ∘ e.symm) q = tupleMult p q from card_bij (fun j _ ↦ e.symm j)
    (fun j hj ↦ by simpa [mem_filter] using hj) (fun _ _ _ _ h ↦ e.symm.injective h)
    (fun i hi ↦ ⟨e i, by simpa [mem_filter, e] using hi, by simp⟩)]

private lemma tupleSum_insert (c : ℕ → ℝ) {a : ℕ} {P : Finset ℕ} (ha : a ∉ P) (S : Finset ℕ) :
    tupleSum c (insert a P) S = ∑ j ∈ range (S.card + 1),
      ((c a) ^ j * localPrimeMoment a j) * ∑ I ∈ S.powersetCard j, tupleSum c P (S \ I) := by
  classical
  let fiber : (S → ℕ) → Finset ℕ := fun p ↦
    (univ.filter fun i : S ↦ p i = a).map ⟨Subtype.val, Subtype.val_injective⟩
  have hbij : tupleSum c (insert a P) S = ∑ I ∈ S.powerset,
      ((c a) ^ I.card * localPrimeMoment a I.card) * tupleSum c P (S \ I) := by
    unfold tupleSum
    rw [← sum_fiberwise_of_maps_to (g := fiber) (t := S.powerset) fun p _ ↦
      mem_powerset.mpr fun _ hx ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx; exact i.2]
    refine sum_congr rfl fun I hI ↦ ?_; rw [mul_sum]
    refine sum_bij' (fun p _ i ↦ p ⟨i.1, (mem_sdiff.mp i.2).1⟩)
      (fun p' _ i ↦ if hi : i.1 ∈ I then a else p' ⟨i.1, mem_sdiff.mpr ⟨i.2, hi⟩⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp; obtain ⟨hmem, hfeq⟩ := mem_filter.mp hp
      refine Fintype.mem_piFinset.mpr fun i ↦ (mem_insert.mp
        (Fintype.mem_piFinset.mp hmem ⟨i.1, (mem_sdiff.mp i.2).1⟩)).elim (fun hpa ↦ by
          have h1 : i.1 ∈ fiber p := Finset.mem_map.mpr
            ⟨⟨i.1, (mem_sdiff.mp i.2).1⟩, mem_filter.mpr ⟨mem_univ _, hpa⟩, rfl⟩
          rw [hfeq] at h1; exact False.elim ((mem_sdiff.mp i.2).2 h1)) id
    · intro p' hp'; refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ by
        split_ifs; exacts [mem_insert_self a P, mem_insert_of_mem (Fintype.mem_piFinset.mp hp' _)],
        ?_⟩
      ext y; dsimp only [fiber]
      simp only [Finset.mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
      refine ⟨fun ⟨i, hi, hy_eq⟩ ↦ ?_, fun hyI ↦ ⟨⟨y, mem_powerset.mp hI hyI⟩,
        by rw [dite_eq_left_iff.mpr fun h ↦ absurd hyI h], rfl⟩⟩
      subst hy_eq; split_ifs at hi with hy
      · exact hy
      · exact absurd (hi ▸ Fintype.mem_piFinset.mp hp' _) ha
    · intro p hp; have hfeq := (mem_filter.mp hp).2; ext i; split_ifs with hi
      · rw [← hfeq] at hi; obtain ⟨j, hj, hij⟩ := Finset.mem_map.mp hi
        rw [← Subtype.ext hij]; exact (mem_filter.mp hj).2.symm
      · rfl
    · intro p' _; ext i; dsimp only; split_ifs with hi
      · exact absurd hi (mem_sdiff.mp i.2).2
      · rfl
    · intro p hp; have hfeq := (mem_filter.mp hp).2
      rw [prod_insert ha, show tupleMult p a = I.card by rw [← hfeq, card_map, tupleMult]]
      refine congrArg _ (prod_congr rfl fun q hq ↦ ?_)
      have hqa : q ≠ a := fun h ↦ ha (h ▸ hq)
      rw [show tupleMult p q = tupleMult (fun i : ↥(S \ I) ↦
          p ⟨i.1, (mem_sdiff.mp i.2).1⟩) q from card_bij
        (fun i hi ↦ ⟨i.1, mem_sdiff.mpr ⟨i.2, fun hiI ↦ by
          rw [← hfeq] at hiI; obtain ⟨j, hj, hij⟩ := Finset.mem_map.mp hiI
          exact hqa ((mem_filter.mp hi).2.symm.trans
            ((Subtype.ext hij : j = i) ▸ (mem_filter.mp hj).2))⟩⟩)
        (fun _ hi ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (fun i hi ↦ ⟨⟨i.1, (mem_sdiff.mp i.2).1⟩,
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩, rfl⟩)]
  rw [hbij, powerset_card_biUnion,
    sum_biUnion fun _ _ _ _ hne ↦ disjoint_powersetCard_of_ne hne S S]
  exact sum_congr rfl fun j _ ↦ by
    rw [mul_sum]; exact sum_congr rfl fun I hI ↦ by rw [(mem_powersetCard.mp hI).2]

private lemma abs_pow_mul_localPrimeMoment_le {c : ℕ → ℝ} {q α : ℕ}
    (hq : q.Prime) (hcq : |c q| ≤ 1) (hα : 2 ≤ α) :
    |(c q) ^ α * localPrimeMoment q α| ≤ 4 * ((c q) ^ 2 * localPrimeMoment q 2) := by
  have hc_sq : |c q| ^ α ≤ (c q) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_of_le_one (abs_nonneg _) hcq hα
  have hmom : |localPrimeMoment q α| ≤ 4 * localPrimeMoment q 2 := by
    have h1 := abs_localPrimeMoment_le_two_div (p := q) (k := α) (by omega)
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
    have : (q : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have : (q : ℝ)⁻¹ ≤ 2 * localPrimeMoment q 2 := by
      rw [localPrimeMoment_two]; nlinarith [inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ q)]
    linarith
  rw [abs_mul, abs_pow]
  exact (mul_le_mul hc_sq hmom (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)

private lemma tupleSum_card_two (c : ℕ → ℝ) (P S : Finset ℕ) (hS : S.card = 2) :
    tupleSum c P S = ∑ q ∈ P, (c q) ^ 2 * localPrimeMoment q 2 := by
  classical
  induction P using Finset.induction with
  | empty => exact tupleSum_empty_primes c (card_pos.mp (by omega))
  | @insert a P haP ihP =>
    rw [sum_insert haP, tupleSum_insert c haP S, hS]
    simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, localPrimeMoment_zero,
      localPrimeMoment_one, mul_one, mul_zero, zero_mul, add_zero, powersetCard_zero, sum_singleton,
      sdiff_empty, one_mul, show S.powersetCard 2 = {S} by rw [← hS]; exact powersetCard_self S,
      show S \ S = ∅ from Finset.sdiff_self S, tupleSum_empty, ihP]; ring

private lemma binomial_split_two_step (a b : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (a + b) ^ n = b ^ n + (n : ℝ) * b ^ (n - 1) * a +
      ∑ j ∈ Icc 2 n, a ^ j * b ^ (n - j) * (n.choose j : ℝ) := by
  rw [add_pow, show range (n + 1) = {0, 1} ∪ Icc 2 n by ext; simp; omega,
    sum_union (disjoint_left.mpr fun j h1 h2 ↦ by simp at h1 h2; omega),
    sum_insert (by simp), sum_singleton]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    pow_one, Nat.choose_one_right]; ring

private lemma binomial_rem_bound {U u : ℝ} {m r : ℕ} (hU : 0 ≤ U) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hm : 2 ≤ m) (hr : m - 1 ≤ r) :
    |(U + u) ^ m - U ^ m - (m : ℝ) * U ^ (m - 1) * u| ≤ (2 : ℝ) ^ m * u * (U + 1) ^ (r - 1) := by
  have hsp := binomial_split_two_step u U (n := m) (by omega); rw [add_comm u U] at hsp
  rw [show (U + u) ^ m - U ^ m - (m : ℝ) * U ^ (m - 1) * u =
      ∑ j ∈ Icc 2 m, u ^ j * U ^ (m - j) * (m.choose j : ℝ) by linarith,
    abs_of_nonneg (sum_nonneg fun _ _ ↦ by positivity)]
  have hsub : ∑ j ∈ Icc 2 m, u ^ j * U ^ (m - j) * (m.choose j : ℝ) ≤
      ∑ j ∈ Icc 2 m, (m.choose j : ℝ) * (u * (U + 1) ^ (r - 1)) :=
    sum_le_sum fun j hj ↦ by
      have hj2 : 2 ≤ j := (mem_Icc.mp hj).1
      have hU_le : U ^ (m - j) ≤ (U + 1) ^ (r - 1) :=
        (pow_le_pow_left₀ hU (show U ≤ U + 1 by linarith) (m - j)).trans
          (pow_le_pow_right₀ (show 1 ≤ U + 1 by linarith) (by omega))
      exact (mul_le_mul_of_nonneg_right (mul_le_mul ((pow_le_pow_of_le_one hu0 hu1
        (by omega : 1 ≤ j)).trans_eq (pow_one u)) hU_le (pow_nonneg hU _) hu0)
        (Nat.cast_nonneg _)).trans_eq (by ring)
  have h2m : ∑ j ∈ Icc 2 m, (m.choose j : ℝ) ≤ (2 : ℝ) ^ m :=
    (sum_le_sum_of_subset_of_nonneg (t := range (m + 1))
      (fun j hj ↦ mem_range.mpr (by have := mem_Icc.mp hj; omega))
      fun _ _ _ ↦ Nat.cast_nonneg _).trans_eq (by exact_mod_cast Nat.sum_range_choose m)
  exact hsub.trans (by rw [← sum_mul]; exact
    (mul_le_mul_of_nonneg_right h2m (by positivity)).trans_eq (by ring))

private lemma tupleSum_asymptotic_bound {c : ℕ → ℝ} (hc : ∀ p : ℕ, p.Prime → |c p| ≤ 1) :
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Finset ℕ), (∀ q ∈ P, q.Prime) → ∀ (S : Finset ℕ),
      S.card = k → |tupleSum c P S - if Even k then ((k - 1 : ℕ)‼ : ℝ) *
        (∑ q ∈ P, (c q) ^ 2 * localPrimeMoment q 2) ^ (k / 2) else 0| ≤
        C * ((∑ q ∈ P, (c q) ^ 2 * localPrimeMoment q 2) + 1) ^ ((k - 1) / 2) := by
  intro k; induction k using Nat.strong_induction_on with | ind k ih =>
    rcases k with _ | _ | k
    · exact ⟨0, le_rfl, fun P _ S hS ↦ by obtain rfl := card_eq_zero.mp hS; simp [tupleSum_empty]⟩
    · refine ⟨0, le_rfl, fun P _ S hS ↦ ?_⟩; obtain ⟨s₀, rfl⟩ := card_eq_one.mp hS
      have hts : tupleSum c P {s₀} = 0 := sum_eq_zero fun p hp ↦ by
        have h1 : tupleMult p (p ⟨s₀, mem_singleton_self s₀⟩) = 1 := by
          rw [tupleMult, filter_true_of_mem fun ⟨i, hi⟩ _ ↦ by
            congr 1; exact Subtype.ext (mem_singleton.mp hi)]; simp
        exact prod_eq_zero (Fintype.mem_piFinset.mp hp ⟨s₀, mem_singleton_self s₀⟩)
          (by rw [h1, localPrimeMoment_one, mul_zero])
      simp [hts]
    · rcases eq_or_ne k 0 with rfl | hk0
      · exact ⟨0, le_rfl, fun P _ S hS ↦ by
          rw [tupleSum_card_two c P S hS]; simp [show Even 2 from ⟨1, rfl⟩]⟩
      · let n := k + 2
        have hih : ∀ s : ℕ, ∃ M : ℝ, 0 ≤ M ∧ (s < n → ∀ P, (∀ q ∈ P, q.Prime) →
            ∀ S : Finset ℕ, S.card = s → |tupleSum c P S| ≤
              M * ((∑ q ∈ P, (c q) ^ 2 * localPrimeMoment q 2) + 1) ^ (s / 2)) := fun s ↦ by
          by_cases hs : s < n; swap
          · exact ⟨0, le_rfl, fun h ↦ absurd h hs⟩
          obtain ⟨Cs, hCs0, hCs⟩ := ih s hs
          refine ⟨(if Even s then ((s - 1 : ℕ)‼ : ℝ) else 0) + Cs,
            by split_ifs <;> positivity, fun _ P hP S hS ↦ ?_⟩
          set V := ∑ q ∈ P, (c q) ^ 2 * localPrimeMoment q 2
          have hV0 : 0 ≤ V := sum_nonneg fun q hq ↦
            mul_nonneg (sq_nonneg _) (localPrimeMoment_two_bounds (hP q hq)).1
          have hpow : (V + 1) ^ ((s - 1) / 2) ≤ (V + 1) ^ (s / 2) :=
            pow_le_pow_right₀ (by linarith) (Nat.div_le_div_right (Nat.sub_le s 1))
          have hmain : |if Even s then ((s - 1 : ℕ)‼ : ℝ) * V ^ (s / 2) else 0| ≤
              (if Even s then ((s - 1 : ℕ)‼ : ℝ) else 0) * (V + 1) ^ (s / 2) := by
            split_ifs
            · rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hV0 _))]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV0 (by linarith) _)
                (Nat.cast_nonneg _)
            · simp
          have htri := (abs_add_le (tupleSum c P S - if Even s then ((s - 1 : ℕ)‼ : ℝ) *
            V ^ (s / 2) else 0) _).trans (add_le_add (hCs P hP S hS) hmain)
          rw [sub_add_cancel] at htri; rw [add_mul]
          linarith [mul_le_mul_of_nonneg_left hpow hCs0]
        choose M hM0 hM using hih
        let r : ℕ := (n - 1) / 2; have hr1 : 1 ≤ r := by dsimp [r, n]; omega
        obtain ⟨C', hC'0, hC'⟩ := ih (n - 2) (by dsimp [n]; omega)
        let C2 : ℝ := ((n.choose 2 : ℕ) : ℝ) * max C' (M (n - 2))
        let K_tail : ℝ := ∑ j ∈ Icc 3 n, (n.choose j : ℝ) * 4 * M (n - j)
        let df : ℝ := ((n - 1 : ℕ)‼ : ℝ); let K : ℝ := C2 + df * (2 : ℝ) ^ (n / 2) + K_tail
        let C : ℝ := max df (K / (r : ℝ))
        have hC_nn : 0 ≤ C := le_max_of_le_left (Nat.cast_nonneg _)
        refine ⟨C, hC_nn, fun P hP S hS ↦ ?_⟩; have hSn : S.card = n := hS
        induction P using Finset.induction with
        | empty =>
          rw [tupleSum_empty_primes c (card_pos.mp (by rw [hSn]; dsimp [n]; omega))]
          simp only [sum_empty, zero_add, one_pow, mul_one]; split_ifs
          · rw [zero_pow (by dsimp [n]; omega), mul_zero, sub_zero, abs_zero]; exact hC_nn
          · simp [hC_nn]
        | @insert a P haP ihP =>
          have hP' : ∀ q ∈ P, q.Prime := fun q hq ↦ hP q (mem_insert_of_mem hq)
          have ha_p : a.Prime := hP a (mem_insert_self a P)
          set U := ∑ q ∈ P, (c q) ^ 2 * localPrimeMoment q 2
          set u := (c a) ^ 2 * localPrimeMoment a 2
          have hU0 : 0 ≤ U := sum_nonneg fun q hq ↦
            mul_nonneg (sq_nonneg _) (localPrimeMoment_two_bounds (hP' q hq)).1
          have hu0 : 0 ≤ u := mul_nonneg (sq_nonneg _) (localPrimeMoment_two_bounds ha_p).1
          have hu1 : u ≤ 1 / 2 := by
            have hca : (c a) ^ 2 ≤ 1 := by
              rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hc a ha_p)
            nlinarith [localPrimeMoment_two_bounds ha_p, sq_nonneg (c a)]
          rw [show ∑ q ∈ insert a P, (c q) ^ 2 * localPrimeMoment q 2 = U + u by
            rw [sum_insert haP, add_comm], tupleSum_insert c haP S, hSn]
          set T₂ := ∑ I ∈ S.powersetCard 2, tupleSum c P (S \ I)
          set T₃ := ∑ j ∈ Icc 3 n, ((c a) ^ j * localPrimeMoment a j) *
            ∑ I ∈ S.powersetCard j, tupleSum c P (S \ I)
          have hsp : (∑ j ∈ range (n + 1), ((c a) ^ j * localPrimeMoment a j) *
                ∑ I ∈ S.powersetCard j, tupleSum c P (S \ I)) = tupleSum c P S + u * T₂ + T₃ := by
            rw [show range (n + 1) = {0, 1, 2} ∪ Icc 3 n by ext; simp; omega,
              sum_union (disjoint_left.mpr fun j h1 h2 ↦ by simp at h1 h2; omega),
              sum_insert (by simp), sum_insert (by simp), sum_singleton]
            simp only [pow_zero, localPrimeMoment_zero, mul_one, powersetCard_zero, sum_singleton,
              sdiff_empty, pow_one, localPrimeMoment_one, mul_zero, zero_mul, zero_add]
            dsimp only [u, T₂, T₃]; ring
          have hM_sd (j : ℕ) (hj : 3 ≤ j ∨ (j = 2 ∧ ¬ Even n)) :
              |∑ I ∈ S.powersetCard j, tupleSum c P (S \ I)| ≤
                (n.choose j : ℝ) * (M (n - j) * (U + 1) ^ (r - 1)) := by
            refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun I hI ↦ ?_).trans_eq
              (by rw [sum_const, card_powersetCard, hSn, nsmul_eq_mul]))
            obtain ⟨hIsub, hIcard⟩ := mem_powersetCard.mp hI
            have hexp : (n - j) / 2 ≤ r - 1 := by
              dsimp [r]; rcases hj with _ | ⟨rfl, hodd⟩; · omega
              obtain ⟨m, _⟩ := Nat.not_even_iff_odd.mp hodd; omega
            exact (hM (n - j) (by rcases hj with _ | ⟨rfl, _⟩ <;> omega) P hP' (S \ I)
              (by rw [card_sdiff, inter_eq_left.mpr hIsub, hSn, hIcard])).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hexp) (hM0 (n - j)))
          have htail : |T₃| ≤ K_tail * u * (U + 1) ^ (r - 1) := by
            refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj ↦ ?_).trans_eq
              (by dsimp only [K_tail]; rw [sum_mul, sum_mul]))
            rw [abs_mul]; exact (mul_le_mul (abs_pow_mul_localPrimeMoment_le ha_p (hc a ha_p)
              (by have := (mem_Icc.mp hj).1; omega))
              (hM_sd j (Or.inl (mem_Icc.mp hj).1)) (abs_nonneg _) (by positivity)).trans_eq
              (by ring)
          have hstep : C * (U + 1) ^ r + K * u * (U + 1) ^ (r - 1) ≤ C * (U + u + 1) ^ r := by
            have hbin := binomial_split_two_step u (U + 1) hr1; rw [add_comm u (U + 1)] at hbin
            have hnn : 0 ≤ ∑ j ∈ Icc 2 r, u ^ j * (U + 1) ^ (r - j) * (r.choose j : ℝ) :=
              sum_nonneg fun _ _ ↦ by positivity
            have hadd : (U + 1) ^ r + (r : ℝ) * u * (U + 1) ^ (r - 1) ≤ (U + u + 1) ^ r := by
              rw [show U + u + 1 = U + 1 + u by ring]; linarith
            have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
            have hKr : K ≤ C * (r : ℝ) := (div_mul_cancel₀ K hr_pos.ne').symm.trans_le
              (mul_le_mul_of_nonneg_right (le_max_right _ _) hr_pos.le)
            have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKr hu0)
              (pow_nonneg (add_nonneg hU0 zero_le_one) (r - 1))
            exact ((add_le_add le_rfl hmul).trans_eq (by ring)).trans
              (mul_le_mul_of_nonneg_left hadd hC_nn)
          rw [hsp]; have ih0 := ihP hP'
          change |tupleSum c P S - if Even n then df * U ^ (n / 2) else 0| ≤ C * (U + 1) ^ r at ih0
          by_cases hev : Even n
          · have hev' := hev; obtain ⟨m, hm_eq⟩ := hev
            have hm2 : 2 ≤ m := by dsimp [n] at hm_eq; omega
            have hn_div : n / 2 = m := by omega
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev' h), hn_div] at ih0 ⊢
            have hsub_df : ((n.choose 2 : ℕ) : ℝ) * (((n - 2) - 1 : ℕ)‼ : ℝ) = df * (m : ℝ) := by
              have hch : n.choose 2 = m * (2 * m - 1) := by
                rw [show n = 2 * m by omega, Nat.choose_two_right, mul_assoc,
                  Nat.mul_div_right _ two_pos]
              have hdf : (n - 1 : ℕ)‼ = (2 * m - 1) * ((n - 2) - 1 : ℕ)‼ := by
                rw [show n - 1 = ((n - 2) - 1) + 2 by omega, Nat.doubleFactorial_add_two,
                  show ((n - 2) - 1) + 2 = 2 * m - 1 by omega]
              dsimp only [df]; rw [hch, hdf]; push_cast; ring
            have hC2_sub : |u * T₂ - df * ((m : ℝ) * U ^ (m - 1) * u)| ≤
                C2 * u * (U + 1) ^ (r - 1) := by
              have hsd : |∑ I ∈ S.powersetCard 2, (tupleSum c P (S \ I) -
                    (((n - 2) - 1 : ℕ)‼ : ℝ) * U ^ (m - 1))| ≤ C2 * (U + 1) ^ (r - 1) := by
                refine (abs_sum_le_sum_abs _ _).trans ?_
                have hbd : ∑ I ∈ S.powersetCard 2, |tupleSum c P (S \ I) -
                      (((n - 2) - 1 : ℕ)‼ : ℝ) * U ^ (m - 1)| ≤
                    ∑ _ ∈ S.powersetCard 2, C' * (U + 1) ^ (r - 1) := by
                  refine sum_le_sum fun I hI ↦ ?_
                  have h1 := hC' P hP' (S \ I) (by rw [card_sdiff,
                    inter_eq_left.mpr (mem_powersetCard.mp hI).1, hSn,
                    (mem_powersetCard.mp hI).2])
                  rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨m - 1, by omega⟩ h),
                    show (n - 2) / 2 = m - 1 by omega] at h1
                  exact h1.trans (mul_le_mul_of_nonneg_left
                    (pow_le_pow_right₀ (by linarith) (by dsimp [r]; omega)) hC'0)
                refine hbd.trans ?_
                rw [sum_const, card_powersetCard, hSn, nsmul_eq_mul]
                dsimp only [C2]; rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _)
                  (pow_nonneg (by linarith) _)) (Nat.cast_nonneg _)
              rw [show u * T₂ - df * ((m : ℝ) * U ^ (m - 1) * u) = u * ∑ I ∈ S.powersetCard 2,
                    (tupleSum c P (S \ I) - (((n - 2) - 1 : ℕ)‼ : ℝ) * U ^ (m - 1)) by
                  dsimp only [T₂]; rw [sum_sub_distrib, sum_const, card_powersetCard, hSn,
                    nsmul_eq_mul, mul_sub]; linear_combination (U ^ (m - 1) * u) * hsub_df,
                abs_mul, abs_of_nonneg hu0]
              exact (mul_le_mul_of_nonneg_left hsd hu0).trans_eq (by ring)
            have hbin_rem : |df * (U ^ m + (m : ℝ) * U ^ (m - 1) * u - (U + u) ^ m)| ≤
                df * (2 : ℝ) ^ m * u * (U + 1) ^ (r - 1) := by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (n - 1)‼), abs_sub_comm,
                show (U + u) ^ m - (U ^ m + (m : ℝ) * U ^ (m - 1) * u) =
                  (U + u) ^ m - U ^ m - (m : ℝ) * U ^ (m - 1) * u by ring]
              exact (mul_le_mul_of_nonneg_left (binomial_rem_bound (r := r) hU0 hu0 (by linarith)
                hm2 (by dsimp [r]; omega)) (Nat.cast_nonneg (n - 1)‼)).trans_eq
                (by dsimp only [df]; ring)
            have htri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
              (add_le_add ih0 hC2_sub)) ((abs_add_le _ _).trans (add_le_add hbin_rem htail)))
            rw [show tupleSum c P S + u * T₂ + T₃ - df * (U + u) ^ m =
                ((tupleSum c P S - df * U ^ m) + (u * T₂ - df * ((m : ℝ) * U ^ (m - 1) * u))) +
                  (df * (U ^ m + (m : ℝ) * U ^ (m - 1) * u - (U + u) ^ m) + T₃) by ring]
            have hKu : C2 * u * (U + 1) ^ (r - 1) + df * (2 : ℝ) ^ m * u * (U + 1) ^ (r - 1) +
                K_tail * u * (U + 1) ^ (r - 1) = K * u * (U + 1) ^ (r - 1) := by
              dsimp only [K]; rw [hn_div]; ring
            linarith
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hev), sub_zero] at ih0 ⊢
            have hC2_ge : (n.choose 2 : ℝ) * (M (n - 2) * (U + 1) ^ (r - 1)) ≤
                C2 * (U + 1) ^ (r - 1) := by
              dsimp only [C2]; rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _)
                (pow_nonneg (by linarith) _)) (Nat.cast_nonneg _)
            have h2_bd : |u * T₂| ≤ C2 * u * (U + 1) ^ (r - 1) := by
              rw [abs_mul, abs_of_nonneg hu0]
              exact (mul_le_mul_of_nonneg_left ((hM_sd 2 (Or.inr ⟨rfl, hev⟩)).trans hC2_ge)
                hu0).trans_eq (by ring)
            have htri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
              (add_le_add ih0 h2_bd)) htail)
            have hC2_le : C2 ≤ K - K_tail := by
              dsimp only [K]; linarith [show 0 ≤ df * (2 : ℝ) ^ (n / 2) by positivity]
            have hmul_le : C2 * u * (U + 1) ^ (r - 1) ≤ (K - K_tail) * u * (U + 1) ^ (r - 1) := by
              gcongr
            linarith

private lemma tendsto_natFloor_div_self : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) / x) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ ↦ 1 - 1 / x) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
      rw [one_sub_div hx.ne']; exact div_le_div_of_nonneg_right
        (by linarith [Nat.lt_floor_add_one x]) hx.le)
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ (div_le_one hx).mpr (Nat.floor_le hx.le))

private lemma abs_avg_truncatedModel_pow_sub_tupleSum_le {c : ℕ → ℝ}
    (hc : ∀ p : ℕ, p.Prime → |c p| ≤ 1) {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (k : ℕ) :
    |(⌊x⌋₊ : ℝ)⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, truncatedCenteredModel c y n ^ k -
        tupleSum c (Nat.primesLE ⌊y⌋₊) (range k)| ≤ 2 * y ^ (2 * k) / (⌊x⌋₊ : ℝ) := by
  set P := Nat.primesLE ⌊y⌋₊; rw [← tupleSum_range_eq]
  have hexp : ∀ n, truncatedCenteredModel c y n ^ k = ∑ p ∈ Fintype.piFinset fun _ : Fin k ↦ P,
      (∏ q ∈ P, c q ^ tupleMult p q) * ∏ q ∈ P, centeredPrimeIndicator q n ^ tupleMult p q := by
    intro n
    rw [truncatedCenteredModel_apply, sum_pow' P (fun q ↦ c q * centeredPrimeIndicator q n) k]
    refine sum_congr rfl fun p hp ↦ ?_
    have hpP : ∀ i : Fin k, p i ∈ P := fun i ↦ Fintype.mem_piFinset.mp hp i
    rw [prod_mul_distrib, prod_comp_tuple_subset p hpP c,
      prod_comp_tuple_subset p hpP (fun q ↦ centeredPrimeIndicator q n)]
  simp_rw [hexp]; rw [sum_comm (s := Icc 1 ⌊x⌋₊), mul_sum, ← sum_sub_distrib]
  have hterm : ∀ p ∈ Fintype.piFinset (fun _ : Fin k ↦ P),
      |(⌊x⌋₊ : ℝ)⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, (∏ q ∈ P, c q ^ tupleMult p q) *
            ∏ q ∈ P, centeredPrimeIndicator q n ^ tupleMult p q -
          ∏ q ∈ P, (c q) ^ tupleMult p q * localPrimeMoment q (tupleMult p q)| ≤
        2 * y ^ k / (⌊x⌋₊ : ℝ) := fun p hp ↦ by
    rw [Fintype.mem_piFinset] at hp
    have hsub_img : univ.image p ⊆ P := image_subset_iff.mpr fun i _ ↦ hp i
    have hzero : ∀ q, q ∉ univ.image p → tupleMult p q = 0 := fun q hq ↦ by
      rw [tupleMult, card_eq_zero, filter_eq_empty_iff]
      exact fun i _ hi ↦ hq (mem_image.mpr ⟨i, mem_univ i, hi⟩)
    have hS : ∀ q ∈ univ.image p, q.Prime := fun q hq ↦ (Nat.mem_primesLE.mp (hsub_img hq)).2
    have hsub_prod (g : ℕ → ℝ) (hg : ∀ q, q ∉ univ.image p → g q = 1) :
        ∏ q ∈ P, g q = ∏ q ∈ univ.image p, g q := (prod_subset hsub_img fun q _ hq ↦ hg q hq).symm
    have hc_p := hsub_prod (fun q ↦ c q ^ tupleMult p q) fun q hq ↦ by rw [hzero q hq, pow_zero]
    have hX_p (n : ℕ) :=
      hsub_prod (fun q ↦ centeredPrimeIndicator q n ^ tupleMult p q) fun q hq ↦ by
        rw [hzero q hq, pow_zero]
    have hL_p := hsub_prod (fun q ↦ localPrimeMoment q (tupleMult p q)) fun q hq ↦ by
      rw [hzero q hq, localPrimeMoment_zero]
    have hcoeff_bd : |∏ q ∈ univ.image p, c q ^ tupleMult p q| ≤ 1 := by
      rw [abs_prod]; exact prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun q hq ↦
        (abs_pow _ _).trans_le (pow_le_one₀ (abs_nonneg _) (hc q (hS q hq)))
    have hfac : (⌊x⌋₊ : ℝ)⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, (∏ q ∈ P, c q ^ tupleMult p q) *
            ∏ q ∈ P, centeredPrimeIndicator q n ^ tupleMult p q -
          ∏ q ∈ P, (c q) ^ tupleMult p q * localPrimeMoment q (tupleMult p q) =
        (∏ q ∈ univ.image p, c q ^ tupleMult p q) * ((⌊x⌋₊ : ℝ)⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊,
            ∏ q ∈ univ.image p, centeredPrimeIndicator q n ^ tupleMult p q -
          ∏ q ∈ univ.image p, localPrimeMoment q (tupleMult p q)) := by
      simp_rw [hX_p]; rw [hc_p, prod_mul_distrib, hc_p, hL_p, ← mul_sum]; ring
    have hQ_le : ((∏ q ∈ univ.image p, q : ℕ) : ℝ) ≤ y ^ k := by
      rw [Nat.cast_prod]
      have hterm_le : ∀ q ∈ univ.image p, (q : ℝ) ≤ y := fun q hq ↦ by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hq
        exact (Nat.cast_le.mpr (Nat.mem_primesLE.mp (hp i)).1).trans
          (Nat.floor_le (zero_le_one.trans hy))
      refine (prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) hterm_le).trans ?_
      rw [prod_const]
      exact pow_le_pow_right₀ hy ((card_image_le (f := p)).trans_eq (by simp))
    rw [hfac, abs_mul]
    exact ((mul_le_mul hcoeff_bd (abs_avg_prod_centeredPrimeIndicator_sub_localPrimeMoment_le
      (univ.image p) hS (tupleMult p) hx) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)).trans (by gcongr)
  have hpi : ((Fintype.piFinset fun _ : Fin k ↦ P).card : ℝ) ≤ y ^ k := by
    rw [Fintype.card_piFinset_const, Nat.cast_pow]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ((Nat.cast_le.mpr ((card_le_card
      fun p hp ↦ mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.one_le,
        (Nat.mem_primesLE.mp hp).1⟩).trans_eq (by rw [Nat.card_Icc, Nat.add_sub_cancel]))).trans
      (Nat.floor_le (zero_le_one.trans hy))) k
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hpi (by positivity)).trans_eq
    (by rw [show 2 * k = k + k by omega, pow_add]; ring)

/-- General truncated additive Gaussian moments theorem for any prime cutoff `y x` with
`(y x)^k / x → 0` and diverging model variance `primeModelVariance c (y x) → ∞`. -/
theorem erdosKac_truncatedAdditive_allGaussianMoments_of_cutoff
    {c : ℕ → ℝ} (hc : ∀ p : ℕ, p.Prime → |c p| ≤ 1)
    {y : ℝ → ℝ} (hy_pow : ∀ k : ℕ, Tendsto (fun x : ℝ ↦ (y x) ^ k / x) atTop (𝓝 0))
    (hV : Tendsto (fun x : ℝ ↦ primeModelVariance c (y x)) atTop atTop) (k : ℕ) :
    Tendsto (fun x : ℝ ↦
        (⌊x⌋₊ : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (truncatedCenteredModel c (y x) n / Real.sqrt (primeModelVariance c (y x))) ^ k)
      atTop (𝓝 (if Even k then ((k - 1 : ℕ)‼ : ℝ) else 0)) := by
  have hy1 : ∀ᶠ x in atTop, 1 ≤ y x := by
    filter_upwards [hV.eventually_gt_atTop 0] with x hxV; by_contra hlt
    rw [show primeModelVariance c (y x) = 0 by
      rw [primeModelVariance_apply, Nat.floor_eq_zero.mpr (not_le.mp hlt)]; simp] at hxV
    exact lt_irrefl 0 hxV
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [pow_zero]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨0, rfl⟩ h)]
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun x hx1 ↦ ?_)
    have hN : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx1)
    dsimp only; rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ (by positivity), show ((0 - 1 : ℕ)‼ : ℝ) = 1 by norm_num]
  · obtain ⟨C, hC0, hC⟩ := tupleSum_asymptotic_bound hc k
    let target : ℝ := if Even k then ((k - 1 : ℕ)‼ : ℝ) else 0
    rw [← tendsto_sub_nhds_zero_iff]
    have hsqrtV : Tendsto (fun x : ℝ ↦ Real.sqrt (primeModelVariance c (y x))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp hV
    have herr1 : Tendsto (fun x : ℝ ↦ 2 * (y x) ^ (2 * k) / (⌊x⌋₊ : ℝ) /
        (Real.sqrt (primeModelVariance c (y x))) ^ k) atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ 2 * (y x) ^ (2 * k) / (⌊x⌋₊ : ℝ)) atTop (𝓝 0) := by
        have h1 := ((tendsto_const_nhds (x := (2 : ℝ))).mul (hy_pow (2 * k))).mul
          (tendsto_natFloor_div_self.inv₀ one_ne_zero)
        rw [mul_zero, zero_mul] at h1
        refine h1.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun x hx1 ↦ ?_)
        have hN : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx1)
        field_simp [(by linarith : x ≠ 0), (by positivity : (⌊x⌋₊ : ℝ) ≠ 0)]
      exact h0.div_atTop (hsqrtV.atTop_pow₀ hk0)
    have herr2 : Tendsto (fun x : ℝ ↦
        C * (2 : ℝ) ^ ((k - 1) / 2) / Real.sqrt (primeModelVariance c (y x))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrtV
    refine squeeze_zero_norm' ?_ (by simpa only [add_zero] using herr1.add herr2)
    filter_upwards [eventually_ge_atTop (1 : ℝ), hy1, hV.eventually_ge_atTop 1] with x hx1 hyx hV1
    set P := Nat.primesLE ⌊y x⌋₊; set V := primeModelVariance c (y x)
    have hV0 : 0 < V := by linarith
    have hs_pos : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV0
    have hcrt := abs_avg_truncatedModel_pow_sub_tupleSum_le hc hx1 hyx k
    have htup := hC P (fun q hq ↦ (Nat.mem_primesLE.mp hq).2) (range k) (card_range k)
    change |tupleSum c P (range k) -
        if Even k then ((k - 1 : ℕ)‼ : ℝ) * V ^ (k / 2) else 0| ≤
      C * (V + 1) ^ ((k - 1) / 2) at htup
    have hV_pow : (if Even k then ((k - 1 : ℕ)‼ : ℝ) * V ^ (k / 2) else 0) =
        target * (Real.sqrt V) ^ k := by
      dsimp [target]; split_ifs with hev
      · rcases hev with ⟨m, rfl⟩
        rw [show m + m = 2 * m by omega, show (2 * m) / 2 = m by omega, pow_mul,
          Real.sq_sqrt hV0.le]
      · simp
    have hLHS : (⌊x⌋₊ : ℝ)⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊,
          (truncatedCenteredModel c (y x) n / Real.sqrt V) ^ k - target =
        (((⌊x⌋₊ : ℝ)⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, truncatedCenteredModel c (y x) n ^ k -
          tupleSum c P (range k)) + (tupleSum c P (range k) -
            if Even k then ((k - 1 : ℕ)‼ : ℝ) * V ^ (k / 2) else 0)) / (Real.sqrt V) ^ k := by
      simp_rw [div_pow, ← sum_div]; rw [hV_pow]; field_simp [(pow_pos hs_pos k).ne']; ring
    have htup2 : C * (V + 1) ^ ((k - 1) / 2) / (Real.sqrt V) ^ k ≤
        C * (2 : ℝ) ^ ((k - 1) / 2) / Real.sqrt V := by
      have hV_2V : (V + 1) ^ ((k - 1) / 2) ≤ (2 : ℝ) ^ ((k - 1) / 2) * V ^ ((k - 1) / 2) :=
        (pow_le_pow_left₀ (by linarith) (by linarith) _).trans_eq (mul_pow 2 V _)
      have hpow_le : V ^ ((k - 1) / 2) / (Real.sqrt V) ^ k ≤ 1 / Real.sqrt V := by
        rw [show V ^ ((k - 1) / 2) = (Real.sqrt V) ^ (2 * ((k - 1) / 2)) by
            rw [pow_mul, Real.sq_sqrt hV0.le], div_le_div_iff₀ (pow_pos hs_pos _) hs_pos,
          one_mul, ← pow_succ]
        exact pow_le_pow_right₀ (Real.one_le_sqrt.mpr hV1) (by omega)
      calc
        C * (V + 1) ^ ((k - 1) / 2) / (Real.sqrt V) ^ k
            ≤ C * ((2 : ℝ) ^ ((k - 1) / 2) * V ^ ((k - 1) / 2)) / (Real.sqrt V) ^ k := by gcongr
        _ = C * (2 : ℝ) ^ ((k - 1) / 2) * (V ^ ((k - 1) / 2) / (Real.sqrt V) ^ k) := by ring
        _ ≤ C * (2 : ℝ) ^ ((k - 1) / 2) * (1 / Real.sqrt V) := by
          exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = C * (2 : ℝ) ^ ((k - 1) / 2) / Real.sqrt V := by ring
    rw [Real.norm_eq_abs, hLHS, abs_div, abs_of_pos (pow_pos hs_pos k)]
    exact ((div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hcrt htup))
      (pow_nonneg hs_pos.le k)).trans_eq (add_div _ _ _)).trans (add_le_add le_rfl htup2)

/-- Granville–Soundararajan truncated additive model moments at `granvilleCutoff x`. -/
theorem erdosKac_truncatedAdditive_allGaussianMoments
    {c : ℕ → ℝ} (hc : ∀ p : ℕ, p.Prime → |c p| ≤ 1)
    (hV : Tendsto (fun x : ℝ ↦ primeModelVariance c (granvilleCutoff x)) atTop atTop) (k : ℕ) :
    Tendsto (fun x : ℝ ↦
        (⌊x⌋₊ : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (truncatedCenteredModel c (granvilleCutoff x) n /
            Real.sqrt (primeModelVariance c (granvilleCutoff x))) ^ k)
      atTop (𝓝 (if Even k then ((k - 1 : ℕ)‼ : ℝ) else 0)) :=
  erdosKac_truncatedAdditive_allGaussianMoments_of_cutoff hc
    granvilleCutoff_pow_div_tendsto_zero hV k

private lemma integral_pow_gaussianReal_zero_one (k : ℕ) :
    ∫ t : ℝ, t ^ k ∂(ProbabilityTheory.gaussianReal 0 1) =
      if Even k then ((k - 1 : ℕ)‼ : ℝ) else 0 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨m, rfl⟩ h), show m + m = 2 * m by omega]
    simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 m
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩))]
    simpa [ProbabilityTheory.centralMoment] using
      TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 m

/-- Integral form of `erdosKac_truncatedAdditive_allGaussianMoments` against `gaussianReal 0 1`. -/
theorem erdosKac_truncatedAdditive_allGaussianMoments_eq_integral
    {c : ℕ → ℝ} (hc : ∀ p : ℕ, p.Prime → |c p| ≤ 1)
    (hV : Tendsto (fun x : ℝ ↦ primeModelVariance c (granvilleCutoff x)) atTop atTop) (k : ℕ) :
    Tendsto (fun x : ℝ ↦
        (⌊x⌋₊ : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (truncatedCenteredModel c (granvilleCutoff x) n /
            Real.sqrt (primeModelVariance c (granvilleCutoff x))) ^ k)
      atTop (𝓝 (∫ t : ℝ, t ^ k ∂(ProbabilityTheory.gaussianReal 0 1))) := by
  rw [integral_pow_gaussianReal_zero_one]
  exact erdosKac_truncatedAdditive_allGaussianMoments hc hV k

private lemma abs_mertensSecondSum_sub_log_log_le {x : ℝ} (hx : 2 ≤ x) :
    |EulerProduct.mertensSecondSum x - Real.log (Real.log x)| ≤
      30 + |EulerProduct.meisselMertensConstant| := by
  have hm := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hx
  have hlogx : 0.5 ≤ Real.log x := by
    linarith [Real.log_le_log (by norm_num) hx, Real.log_two_gt_d9]
  have h15 : 15 / Real.log x ≤ 30 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have htri := abs_add_le (EulerProduct.mertensSecondSum x - Real.log (Real.log x) -
    EulerProduct.meisselMertensConstant) EulerProduct.meisselMertensConstant
  rw [sub_add_cancel] at htri; linarith

/-- Asymptotic ratio `primeModelVariance (fun _ ↦ 1) (granvilleCutoff x) / log (log x) → 1`. -/
theorem primeModelVariance_one_div_log_log_tendsto_one :
    Tendsto (fun x : ℝ ↦
        primeModelVariance (fun _ ↦ 1) (granvilleCutoff x) / Real.log (Real.log x))
      atTop (𝓝 1) := by
  have hlog3_div : Tendsto (fun x : ℝ ↦ Real.log (Real.log (Real.log x)) / Real.log (Real.log x))
      atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop).comp_tendsto tendsto_log_log_real |>.tendsto_div_nhds_zero
  let C : ℝ := 31 + |EulerProduct.meisselMertensConstant|
  have hdiff_o : Tendsto (fun x : ℝ ↦
      (primeModelVariance (fun _ ↦ 1) (granvilleCutoff x) - Real.log (Real.log x)) /
        Real.log (Real.log x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      simpa only [add_zero] using
        (tendsto_const_nhds.div_atTop tendsto_log_log_real).add hlog3_div :
        Tendsto (fun x : ℝ ↦ C / Real.log (Real.log x) +
          Real.log (Real.log (Real.log x)) / Real.log (Real.log x)) atTop (𝓝 0))
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      granvilleCutoff_tendsto_atTop.eventually_ge_atTop (2 : ℝ),
      tendsto_log_log_real.eventually_gt_atTop (1 : ℝ),
      tendsto_log_log_log_real.eventually_gt_atTop (1 : ℝ)] with x hx1 hz2 _ hLLL1
    have hLL0 : 0 < Real.log (Real.log x) := by linarith
    have hmert := abs_mertensSecondSum_sub_log_log_le hz2
    rw [EulerProduct.mertensSecondSum_eq] at hmert
    have hsum_mert : |primeSumVariance (fun _ ↦ 1) (granvilleCutoff x) -
        Real.log (Real.log (granvilleCutoff x))| ≤
          30 + |EulerProduct.meisselMertensConstant| := by
      simpa [primeSumVariance_apply, one_div] using hmert
    have hvar_diff := primeSumVariance_sub_primeModelVariance_le (c := fun _ ↦ (1 : ℝ))
      (fun _ _ ↦ by norm_num) (granvilleCutoff x)
    have hloglogz : Real.log (Real.log (granvilleCutoff x)) =
        Real.log (Real.log x) - Real.log (Real.log (Real.log (Real.log x))) := by
      rw [show Real.log (granvilleCutoff x) = Real.log x / Real.log (Real.log (Real.log x)) by
        rw [granvilleCutoff_apply, Real.log_rpow (by linarith)]; ring,
        Real.log_div (Real.log_pos hx1).ne' (by linarith)]
    have hL4_nn : 0 ≤ Real.log (Real.log (Real.log (Real.log x))) := Real.log_nonneg hLLL1.le
    have hL4_le : Real.log (Real.log (Real.log (Real.log x))) ≤ Real.log (Real.log (Real.log x)) :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    set V := primeModelVariance (fun _ ↦ 1) (granvilleCutoff x)
    have hV_abs : |V - Real.log (Real.log x)| ≤ C + Real.log (Real.log (Real.log x)) := by
      have h1 := (abs_sub_le_iff.mp hsum_mert).1; have h2 := (abs_sub_le_iff.mp hsum_mert).2
      rw [abs_le]; dsimp only [C]; constructor <;> linarith [hvar_diff.1, hvar_diff.2]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hLL0]
    exact (div_le_div_of_nonneg_right hV_abs hLL0.le).trans_eq (add_div _ _ _)
  refine ((hdiff_o.add (tendsto_const_nhds (x := (1 : ℝ)))).congr'
    (tendsto_log_log_real.eventually_gt_atTop (0 : ℝ) |>.mono fun _ hLL0 ↦
      by dsimp; rw [div_add_one hLL0.ne', sub_add_cancel])).trans_eq (by rw [zero_add])

/-- Divergence `primeModelVariance (fun _ ↦ 1) (granvilleCutoff x) → ∞`. -/
theorem primeModelVariance_one_tendsto_atTop :
    Tendsto (fun x : ℝ ↦ primeModelVariance (fun _ ↦ 1) (granvilleCutoff x)) atTop atTop :=
  (primeModelVariance_one_div_log_log_tendsto_one.pos_mul_atTop zero_lt_one
    tendsto_log_log_real).congr'
    (tendsto_log_log_real.eventually_gt_atTop (0 : ℝ) |>.mono fun _ hLL0 ↦
      div_mul_cancel₀ _ hLL0.ne')

/-- Standardized moments of the truncated `ω(n)` model converge to Gaussian moments. -/
theorem erdosKac_truncatedOmega_allGaussianMoments (k : ℕ) :
    Tendsto (fun x : ℝ ↦
        (⌊x⌋₊ : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((truncatedCenteredModel (fun _ ↦ 1) (granvilleCutoff x) n) /
            Real.sqrt (Real.log (Real.log x))) ^ k)
      atTop (𝓝 (if Even k then ((k - 1 : ℕ)‼ : ℝ) else 0)) := by
  have hmom := erdosKac_truncatedAdditive_allGaussianMoments (c := fun _ ↦ 1)
    (fun _ _ ↦ by norm_num) primeModelVariance_one_tendsto_atTop k
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp
    primeModelVariance_one_div_log_log_tendsto_one
  rw [Real.sqrt_one] at hsqrt
  have hratio : Tendsto (fun x : ℝ ↦
      (Real.sqrt (primeModelVariance (fun _ ↦ 1) (granvilleCutoff x)) /
        Real.sqrt (Real.log (Real.log x))) ^ k) atTop (𝓝 1) := by
    simpa using (hsqrt.congr' ((tendsto_log_log_real.eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦
      Real.sqrt_div (primeModelVariance_nonneg _ _) _)).pow k
  refine ((hmom.mul hratio).congr' ?_).trans_eq (by rw [mul_one])
  filter_upwards [primeModelVariance_one_tendsto_atTop.eventually_gt_atTop (0 : ℝ),
    tendsto_log_log_real.eventually_gt_atTop (0 : ℝ)] with x hV0 hLL0
  have hsV : Real.sqrt (primeModelVariance (fun _ ↦ 1) (granvilleCutoff x)) ≠ 0 :=
    (Real.sqrt_pos.mpr hV0).ne'
  have hsL : Real.sqrt (Real.log (Real.log x)) ≠ 0 := (Real.sqrt_pos.mpr hLL0).ne'
  rw [mul_assoc, sum_mul]; congr 1; refine sum_congr rfl fun n _ ↦ ?_
  rw [← mul_pow]; congr 1; field_simp [hsV, hsL]

/-- Non-vacuity witness for `truncatedCenteredModel` and `primeModelVariance` at `c ≡ 1, z = 2`. -/
theorem truncatedCenteredModel_primeModelVariance_witness :
    truncatedCenteredModel (fun _ ↦ 1) 2 2 = 1 / 2 ∧
      truncatedCenteredModel (fun _ ↦ 1) 2 1 = -(1 / 2) ∧
      primeModelVariance (fun _ ↦ 1) 2 = 1 / 4 ∧
      0 < primeModelVariance (fun _ ↦ 1) 2 := by
  have hP : Nat.primesLE ⌊(2 : ℝ)⌋₊ = {2} := by
    rw [Nat.floor_ofNat]; ext p; simp only [Nat.mem_primesLE, mem_singleton]
    refine ⟨fun ⟨_, hp⟩ ↦ by have := hp.two_le; omega, fun h ↦ ?_⟩
    subst h; exact ⟨le_rfl, Nat.prime_two⟩
  rw [truncatedCenteredModel_apply, truncatedCenteredModel_apply, primeModelVariance_apply, hP,
    sum_singleton, sum_singleton, sum_singleton]
  norm_num [centeredPrimeIndicator_apply, localPrimeMoment_two]

end NumberTheory.ChakravalaErdosKac
