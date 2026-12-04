module

public import PaperLib.NumberTheory.Sieve.PrimeModulusEquidistribution

import Mathlib.NumberTheory.Chebyshev

/-!
# The Elliott–Halberstam and Generalized Elliott–Halberstam Conjectures

This module defines the canonical Layer 3 open-conjecture predicates for the distribution of
primes and Siegel–Walfisz bilinear convolutions in arithmetic progressions to large moduli:

* **Prime distribution level (`Nat.HasPrimeDistributionLevel`) & Elliott–Halberstam conjecture
  (`ElliottHalberstamConjecture`)**: asserts for every exponent `0 < θ < 1` and every `A > 0`
  that the cumulative prime-counting error
  `∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊, Nat.maxPrimeCountingModError x q` is `O_A(x / (log x) ^ A)`
  (Elliott–Halberstam 1968).
* **Siegel–Walfisz property & bilinear progression error (`Nat.HasSiegelWalfiszCondition`,
  `Nat.bilinearModSum`, `Nat.bilinearCoprimeSum`, `Nat.maxBilinearModError`,
  `Nat.HasBilinearDistributionLevel`)**: progression discrepancy for Dirichlet convolutions of
  divisor-bounded arithmetic sequences `α, β : ℕ → ℝ` satisfying uniform Siegel–Walfisz bounds
  at scales `x ^ ε ≤ N, M` with `N * M ≤ x`, defining the Generalized Elliott–Halberstam
  conjecture (`GeneralizedElliottHalberstamConjecture`, Motohashi–Pintz 2008; Polymath8b 2014).
* **Unconditional base cases, monotonicity, non-vacuity, and sharpness (Lean with standard
  axioms)**: validity at nonpositive exponents `θ ≤ 0`, monotonicity in `θ`, positive and
  negative witnesses for `Nat.HasSiegelWalfiszCondition` (`fun _ ↦ 1` and modulo-3 biased
  indicators), and unconditional refutations of both `Nat.HasPrimeDistributionLevel θ` and
  `Nat.HasBilinearDistributionLevel θ` for all `1 ≤ θ`.

## Main declarations

* `Nat.maxPrimeCountingModError_one_right`: exact vanishing of `Nat.maxPrimeCountingModError` at
  modulus `q = 1`.
* `Nat.HasPrimeDistributionLevel`, `Nat.hasPrimeDistributionLevel_def`,
  `Nat.hasPrimeDistributionLevel_iff`, `Nat.hasPrimeDistributionLevel_of_nonpos`,
  `Nat.HasPrimeDistributionLevel.mono`, `Nat.not_hasPrimeDistributionLevel_of_one_le`,
  `Nat.not_hasPrimeDistributionLevel_one`: prime distribution level predicate, unfolding API,
  monotonicity, and `θ ≥ 1` sharpness refutation.
* `ElliottHalberstamConjecture`, `elliottHalberstamConjecture_def`,
  `elliottHalberstamConjecture_iff`, `elliottHalberstamConjecture_iff_lt_one`,
  `ElliottHalberstamConjecture.level`: canonical Elliott–Halberstam conjecture predicate and API.
* `Nat.HasSiegelWalfiszCondition`, `Nat.hasSiegelWalfiszCondition_def`,
  `Nat.hasSiegelWalfiszCondition_iff`, `Nat.hasSiegelWalfiszCondition_const_one`,
  `Nat.not_hasSiegelWalfiszCondition_modThree`: Siegel–Walfisz condition on `[1, N]`, unfolding
  API, and positive/negative witnesses.
* `Nat.bilinearModSum`, `Nat.bilinearCoprimeSum`, `Nat.maxBilinearModError`,
  `Nat.HasBilinearDistributionLevel`, `GeneralizedElliottHalberstamConjecture`: bilinear
  progression errors, distribution-level predicate with `θ ≤ 0` and `1 ≤ θ` sharpness bounds,
  and the Generalized Elliott–Halberstam conjecture.
-/

@[expose] public section

open Filter Finset

/-! ### 1. Prime Distribution Level and the Elliott–Halberstam Conjecture -/

namespace Nat

/-- At modulus `q = 1`, `Nat.maxPrimeCountingModError x 1` vanishes identically since every
prime is congruent to `0` modulo `1` and `1.totient = 1`. -/
@[simp, grind =]
theorem maxPrimeCountingModError_one_right (x : ℝ) :
    Nat.maxPrimeCountingModError x 1 = 0 := by
  rw [Nat.maxPrimeCountingModError_def]
  have hfilt : (Finset.range 1).filter (·.Coprime 1) = {0} := by decide
  rw [hfilt, Finset.sup_singleton, Nat.totient_one, Nat.cast_one, div_one]
  have hpi : Nat.primeCountingMod x 1 ((0 : ℕ) : ℤ) = Nat.primeCounting ⌊x⌋₊ := by
    rw [Nat.primeCountingMod_def, ← Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_eq_filter_Icc_one]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.cast_zero, Nat.cast_one, Int.modEq_one,
      and_true]
  rw [hpi, sub_self, abs_zero, Real.toNNReal_zero, NNReal.coe_zero]

/-- The primes have **level of distribution** `θ : ℝ` if for every `A > 0` there exists `C > 0`
such that for all `x ≥ 2`,
`∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊, Nat.maxPrimeCountingModError x q ≤ C * x / (Real.log x) ^ A`. -/
def HasPrimeDistributionLevel (θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    (∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊, Nat.maxPrimeCountingModError x q) ≤ C * x / (Real.log x) ^ A

/-- Definitional equality for `Nat.HasPrimeDistributionLevel`. -/
theorem hasPrimeDistributionLevel_def (θ : ℝ) :
    HasPrimeDistributionLevel θ =
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
        (∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊, Nat.maxPrimeCountingModError x q) ≤
          C * x / (Real.log x) ^ A :=
  rfl

/-- Unfolding characterization of `Nat.HasPrimeDistributionLevel`. -/
@[grind =]
theorem hasPrimeDistributionLevel_iff {θ : ℝ} :
    HasPrimeDistributionLevel θ ↔
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
        (∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊, Nat.maxPrimeCountingModError x q) ≤
          C * x / (Real.log x) ^ A :=
  Iff.rfl

/-- Unconditional base case: `Nat.HasPrimeDistributionLevel θ` holds for every `θ ≤ 0`, since the
summation interval `Finset.Icc 1 ⌊x ^ θ⌋₊` is empty or `{1}` and
`Nat.maxPrimeCountingModError x 1 = 0`. -/
theorem hasPrimeDistributionLevel_of_nonpos {θ : ℝ} (hθ : θ ≤ 0) :
    HasPrimeDistributionLevel θ := by
  intro A _
  refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hx_rpow_le : x ^ θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hθ
  have hfl_le : ⌊x ^ θ⌋₊ ≤ 1 := Nat.floor_le_one_of_le_one hx_rpow_le
  have hsum_zero : ∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊, Nat.maxPrimeCountingModError x q = 0 := by
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hq_mem := Finset.mem_Icc.mp hq
    have hq1 : q = 1 := by omega
    rw [hq1, Nat.maxPrimeCountingModError_one_right]
  rw [hsum_zero]
  positivity

/-- Monotonicity of `Nat.HasPrimeDistributionLevel` downward in the exponent `θ`. -/
theorem HasPrimeDistributionLevel.mono {θ₁ θ₂ : ℝ} (h : HasPrimeDistributionLevel θ₂)
    (hle : θ₁ ≤ θ₂) : HasPrimeDistributionLevel θ₁ := by
  intro A hA
  obtain ⟨C, hC, hbd⟩ := h A hA
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hsub : Finset.Icc 1 ⌊x ^ θ₁⌋₊ ⊆ Finset.Icc 1 ⌊x ^ θ₂⌋₊ :=
    Finset.Icc_subset_Icc_right
      (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith) hle))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ ↦
    Nat.maxPrimeCountingModError_nonneg x q).trans (hbd x hx)

private lemma log_div_self_tendsto_zero :
    Tendsto (fun x : ℝ ↦ Real.log (x + 2) / x) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log (x + 2) / (x + 2)) atTop (nhds 0) := by
    have h0 : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (nhds 0) := by
      simpa [Real.rpow_one] using
        (isLittleO_log_rpow_atTop (r := 1) one_pos).tendsto_div_nhds_zero
    exact h0.comp (tendsto_atTop_add_const_right atTop 2 tendsto_id)
  have h2 : Tendsto (fun x : ℝ ↦ (x + 2) / x) atTop (nhds 1) := by
    have hinv : Tendsto (fun x : ℝ ↦ 1 + 2 / x) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp [hx.ne']
  simpa using (h1.mul h2).congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx2 : x + 2 ≠ 0 := by linarith
    field_simp [hx.ne', hx2])

private lemma sqrt_mul_log_div_self_tendsto_zero :
    Tendsto (fun x : ℝ ↦ Real.sqrt x * Real.log x / x) atTop (nhds 0) := by
  have hpow : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / 2 : ℝ)) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).tendsto_div_nhds_zero
  refine hpow.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [← Real.sqrt_eq_rpow]
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have hsqrt_ne : Real.sqrt x ≠ 0 := Real.sqrt_ne_zero'.mpr hx
  calc Real.log x / Real.sqrt x
      = Real.sqrt x * Real.log x / (Real.sqrt x * Real.sqrt x) := by
          rw [mul_div_mul_left _ _ hsqrt_ne]
    _ = Real.sqrt x * Real.log x / x := by rw [hsq]

private lemma exists_large_primes_Ioc_quarter (K : ℝ) :
    ∃ x : ℝ, 16 ≤ x ∧ K < Real.log x ∧
      (Real.log 2 / 4) * (x / Real.log x) ≤
        (((Finset.Ioc ⌊x / 4⌋₊ ⌊x⌋₊).filter Nat.Prime).card : ℝ) := by
  have hl2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hev_err1 : ∀ᶠ x : ℝ in atTop, Real.log 2 / x ≤ Real.log 2 / 12 :=
    ((tendsto_const_nhds.div_atTop tendsto_id).eventually_le_const (by positivity))
  have hev_err2 : ∀ᶠ x : ℝ in atTop, Real.log (x + 2) / x ≤ Real.log 2 / 12 :=
    log_div_self_tendsto_zero.eventually_le_const (by positivity)
  have hev_err3 : ∀ᶠ x : ℝ in atTop, 2 * Real.sqrt x * Real.log x / x ≤ Real.log 2 / 12 := by
    have hmul : Tendsto (fun x : ℝ ↦ 2 * (Real.sqrt x * Real.log x / x)) atTop (nhds (2 * 0)) :=
      tendsto_const_nhds.mul sqrt_mul_log_div_self_tendsto_zero
    rw [mul_zero] at hmul
    refine (hmul.eventually_le_const (show (0 : ℝ) < Real.log 2 / 12 by positivity)).mono
      fun x hx ↦ ?_
    simpa only [mul_div_assoc, mul_assoc] using hx
  have hev_log : ∀ᶠ x : ℝ in atTop, max 1 K < Real.log x :=
    Real.tendsto_log_atTop.eventually_gt_atTop (max 1 K)
  obtain ⟨x, hx16, hlog_gt, he1, he2, he3⟩ :=
    ((eventually_ge_atTop (16 : ℝ)).and
      (hev_log.and (hev_err1.and (hev_err2.and hev_err3)))).exists
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := (zero_le_one.trans (le_max_left 1 K)).trans_lt hlog_gt
  refine ⟨x, hx16, lt_of_le_of_lt (le_max_right 1 K) hlog_gt, ?_⟩
  let P := (Finset.Ioc ⌊x / 4⌋₊ ⌊x⌋₊).filter Nat.Prime
  have htheta_hi : Chebyshev.theta (x / 4) ≤ (Real.log 2 / 2) * x := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      norm_num
    calc Chebyshev.theta (x / 4)
        ≤ Real.log 4 * (x / 4) := Chebyshev.theta_le_log4_mul_x (by linarith)
      _ = (Real.log 2 / 2) * x := by rw [h4]; ring
  have htheta_lo : (Real.log 2 / 4) * x ≤ Chebyshev.theta x - Chebyshev.theta (x / 4) := by
    have hge := Chebyshev.theta_ge' (x := x) (by linarith)
    have hsum_err : Real.log 2 + Real.log (x + 2) + 2 * Real.sqrt x * Real.log x ≤
        (Real.log 2 / 4) * x := by
      have h1 : Real.log 2 ≤ (Real.log 2 / 12) * x := (div_le_iff₀ hx_pos).mp he1
      have h2 : Real.log (x + 2) ≤ (Real.log 2 / 12) * x := (div_le_iff₀ hx_pos).mp he2
      have h3 : 2 * Real.sqrt x * Real.log x ≤ (Real.log 2 / 12) * x := (div_le_iff₀ hx_pos).mp he3
      linarith
    linarith
  have htheta_eq : Chebyshev.theta x - Chebyshev.theta (x / 4) = ∑ p ∈ P, Real.log p := by
    rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc]
    have hsp : (Finset.Icc 0 ⌊x⌋₊).filter Nat.Prime =
        (Finset.Icc 0 ⌊x / 4⌋₊).filter Nat.Prime ∪ P := by
      ext p
      simp only [P, Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      have hfl : ⌊x / 4⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
      by_cases hp : p.Prime <;> simp [hp]
      omega
    have hdisj : Disjoint ((Finset.Icc 0 ⌊x / 4⌋₊).filter Nat.Prime) P :=
      Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        have hp1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
        have hp2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
        omega
    rw [hsp, Finset.sum_union hdisj, add_sub_cancel_left]
  have hsum_le : ∑ p ∈ P, Real.log p ≤ (P.card : ℝ) * Real.log x := by
    calc ∑ p ∈ P, Real.log p
        ≤ ∑ _p ∈ P, Real.log x := Finset.sum_le_sum fun p hp ↦ by
          have hp_mem := (Finset.mem_filter.mp hp).1
          have hp_pos : (0 : ℝ) < p := by
            exact_mod_cast (Finset.mem_filter.mp hp).2.pos
          have hp_le : (p : ℝ) ≤ x :=
            (Nat.cast_le.mpr (Finset.mem_Ioc.mp hp_mem).2).trans (Nat.floor_le hx_pos.le)
          exact Real.log_le_log hp_pos hp_le
      _ = (P.card : ℝ) * Real.log x := by simp
  rw [mul_div_assoc', div_le_iff₀ hlogx_pos]
  linarith

/-- Sharpness of `θ < 1` for `Nat.HasPrimeDistributionLevel`: for every `θ ≥ 1`,
`Nat.HasPrimeDistributionLevel θ` is unconditionally false (even summing only over prime moduli
`p ∈ (x / 4, x]` at residue `a = 2`). -/
theorem not_hasPrimeDistributionLevel_of_one_le {θ : ℝ} (hθ : 1 ≤ θ) :
    ¬ HasPrimeDistributionLevel θ := by
  intro h
  have h1 : HasPrimeDistributionLevel 1 := h.mono hθ
  obtain ⟨C, hC, hbd⟩ := h1 2 (by norm_num)
  obtain ⟨x, hx16, hlog_gt, hcard⟩ :=
    exists_large_primes_Ioc_quarter (max 128 (8 * C / Real.log 2))
  have hx4 : 4 ≤ x := by linarith
  have hx2 : 2 ≤ x := by linarith
  have hlog_pos : 0 < Real.log x := by
    have : 128 < Real.log x := lt_of_le_of_lt (le_max_left _ _) hlog_gt
    linarith
  have hlog_128 : 128 ≤ Real.log x := (le_max_left _ _).trans hlog_gt.le
  have hC_lt : 8 * C / Real.log 2 < Real.log x := lt_of_le_of_lt (le_max_right _ _) hlog_gt
  let P := (Finset.Ioc ⌊x / 4⌋₊ ⌊x⌋₊).filter Nat.Prime
  have hP_sub : P ⊆ Finset.Icc 1 ⌊x⌋₊ := fun p hp ↦ by
    have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hp).2.pos, hI.2⟩
  have hpt : ∀ p ∈ P, (1 / 2 : ℝ) ≤ Nat.maxPrimeCountingModError x p := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hpr⟩
    have hp_gt : ⌊x / 4⌋₊ < p := (Finset.mem_Ioc.mp hI).1
    have hp_real_gt : x / 4 < (p : ℝ) := by
      have : (⌊x / 4⌋₊ : ℝ) + 1 ≤ p := by exact_mod_cast hp_gt
      linarith [Nat.lt_floor_add_one (x / 4)]
    have hp4 : 4 < p := by
      have : (4 : ℝ) < p := by linarith
      exact_mod_cast this
    have hcop2 : IsCoprime (2 : ℤ) (p : ℤ) := by
      exact_mod_cast ((Nat.coprime_primes Nat.prime_two hpr).mpr (by omega)).isCoprime
    have hpi_two : 1 ≤ Nat.primeCountingMod x p 2 := by
      rw [Nat.primeCountingMod_def]
      exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨by decide, Nat.le_floor hx2⟩, Nat.prime_two, Int.ModEq.refl 2⟩⟩
    have htot_ge : x / 8 ≤ (p.totient : ℝ) := by
      rw [Nat.totient_prime hpr, Nat.cast_sub hpr.one_lt.le, Nat.cast_one]
      linarith
    have hratio_le : (Nat.primeCounting ⌊x⌋₊ : ℝ) / (p.totient : ℝ) ≤ 1 / 2 := by
      have htot_pos : 0 < (p.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hpr.pos
      calc (Nat.primeCounting ⌊x⌋₊ : ℝ) / (p.totient : ℝ)
          ≤ (8 * x / Real.log x) / (x / 8) :=
            div_le_div₀ (by positivity) (Nat.primeCounting_floor_le_mul_div_log hx4)
              (by linarith) htot_ge
        _ = 64 / Real.log x := by
            have hx_ne : x ≠ 0 := by linarith
            field_simp [hx_ne, hlog_pos.ne']
            norm_num
        _ ≤ 64 / 128 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog_128
        _ = 1 / 2 := by norm_num
    have herr := Nat.abs_primeCountingMod_sub_le_maxPrimeCountingModError x hpr.one_lt.le hcop2
    have h1_le : (1 : ℝ) ≤ Nat.primeCountingMod x p 2 := by exact_mod_cast hpi_two
    linarith [(abs_le.mp herr).2]
  have hsum_lo : (Real.log 2 / 8) * (x / Real.log x) ≤
      ∑ q ∈ Finset.Icc 1 ⌊x⌋₊, Nat.maxPrimeCountingModError x q := by
    calc (Real.log 2 / 8) * (x / Real.log x)
        = (P.card : ℝ) * (1 / 2) - ((P.card : ℝ) * (1 / 2) -
            (Real.log 2 / 8) * (x / Real.log x)) := by ring
      _ ≤ (P.card : ℝ) * (1 / 2) := by
          have : (Real.log 2 / 8) * (x / Real.log x) ≤ (P.card : ℝ) * (1 / 2) := by
            linarith [hcard]
          linarith
      _ = ∑ _p ∈ P, (1 / 2 : ℝ) := by simp
      _ ≤ ∑ p ∈ P, Nat.maxPrimeCountingModError x p := Finset.sum_le_sum hpt
      _ ≤ ∑ q ∈ Finset.Icc 1 ⌊x⌋₊, Nat.maxPrimeCountingModError x q :=
          Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun q _ _ ↦
            Nat.maxPrimeCountingModError_nonneg x q
  have hsum_hi := hbd x hx2
  rw [Real.rpow_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hsum_hi
  have hlt : C * x / (Real.log x) ^ 2 < (Real.log 2 / 8) * (x / Real.log x) := by
    have h1 : C < (Real.log 2 / 8) * Real.log x := by
      have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      rw [div_lt_iff₀ hl2] at hC_lt
      linarith
    have hmul : C * x < (Real.log 2 / 8) * Real.log x * x :=
      mul_lt_mul_of_pos_right h1 (by linarith)
    rw [div_lt_iff₀ (pow_pos hlog_pos 2)]
    calc C * x < (Real.log 2 / 8) * Real.log x * x := hmul
      _ = (Real.log 2 / 8) * (x / Real.log x) * (Real.log x) ^ 2 := by
          field_simp [hlog_pos.ne']
  exact (hsum_lo.trans hsum_hi).not_gt hlt

/-- Specialization of `Nat.not_hasPrimeDistributionLevel_of_one_le` at `θ = 1`. -/
theorem not_hasPrimeDistributionLevel_one : ¬ HasPrimeDistributionLevel 1 :=
  not_hasPrimeDistributionLevel_of_one_le le_rfl

end Nat

/-- The **Elliott–Halberstam Conjecture** (Elliott–Halberstam 1968): for every `0 < θ < 1`, the
primes have level of distribution `θ`. -/
def ElliottHalberstamConjecture : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 → Nat.HasPrimeDistributionLevel θ

/-- Definitional equality for `ElliottHalberstamConjecture`. -/
theorem elliottHalberstamConjecture_def :
    ElliottHalberstamConjecture =
      ∀ θ : ℝ, 0 < θ → θ < 1 → Nat.HasPrimeDistributionLevel θ :=
  rfl

/-- Unfolding characterization of `ElliottHalberstamConjecture`. -/
@[grind =]
theorem elliottHalberstamConjecture_iff :
    ElliottHalberstamConjecture ↔
      ∀ θ : ℝ, 0 < θ → θ < 1 → Nat.HasPrimeDistributionLevel θ :=
  Iff.rfl

/-- Equivalent characterization of `ElliottHalberstamConjecture` over all `θ < 1` (using
unconditional vanishing for `θ ≤ 0`). -/
theorem elliottHalberstamConjecture_iff_lt_one :
    ElliottHalberstamConjecture ↔ ∀ θ : ℝ, θ < 1 → Nat.HasPrimeDistributionLevel θ := by
  refine ⟨fun hEH θ hθ ↦ ?_, fun h θ _ hθ ↦ h θ hθ⟩
  rcases le_or_gt θ 0 with hle | hpos
  · exact Nat.hasPrimeDistributionLevel_of_nonpos hle
  · exact hEH θ hpos hθ

/-- Eliminator extracting `Nat.HasPrimeDistributionLevel θ` for any `θ < 1` under
`ElliottHalberstamConjecture`. -/
theorem ElliottHalberstamConjecture.level (hEH : ElliottHalberstamConjecture) {θ : ℝ}
    (hθ : θ < 1) : Nat.HasPrimeDistributionLevel θ :=
  (elliottHalberstamConjecture_iff_lt_one.mp hEH) θ hθ

/-! ### 2. Siegel–Walfisz Condition, Bilinear Errors, and Generalized Elliott–Halberstam -/

namespace Nat

/-- The **Siegel–Walfisz property** for an arithmetic sequence `α : ℕ → ℝ` on `[1, N]` at ambient
scale `x` with divisor exponent `B` and bound profile `K : ℝ → ℝ`: `|α n| ≤ K 0 * τ(n) ^ B` on
`1 ≤ n ≤ N`, and for every `A > 0`, `t ≤ N`, modulus `q ≥ 1`, and coprime residue `a`, the
progression discrepancy on `[1, t]` is at most `K A * N / (log x) ^ A`. -/
def HasSiegelWalfiszCondition (α : ℕ → ℝ) (x : ℝ) (N : ℕ) (B : ℝ) (K : ℝ → ℝ) : Prop :=
  (∀ n ∈ Finset.Icc 1 N, |α n| ≤ K 0 * (n.divisors.card : ℝ) ^ B) ∧
    ∀ A : ℝ, 0 < A → ∀ t : ℕ, t ≤ N → ∀ q : ℕ, 1 ≤ q → ∀ a : ℤ, IsCoprime a (q : ℤ) →
      |(∑ n ∈ (Finset.Icc 1 t).filter (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD q]), α n) -
          (∑ n ∈ (Finset.Icc 1 t).filter (fun n : ℕ ↦ n.Coprime q), α n) / (q.totient : ℝ)| ≤
        K A * (N : ℝ) / (Real.log x) ^ A

/-- Definitional equality for `Nat.HasSiegelWalfiszCondition`. -/
theorem hasSiegelWalfiszCondition_def (α : ℕ → ℝ) (x : ℝ) (N : ℕ) (B : ℝ) (K : ℝ → ℝ) :
    HasSiegelWalfiszCondition α x N B K =
      ((∀ n ∈ Finset.Icc 1 N, |α n| ≤ K 0 * (n.divisors.card : ℝ) ^ B) ∧
        ∀ A : ℝ, 0 < A → ∀ t : ℕ, t ≤ N → ∀ q : ℕ, 1 ≤ q → ∀ a : ℤ, IsCoprime a (q : ℤ) →
          |(∑ n ∈ (Finset.Icc 1 t).filter (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD q]), α n) -
              (∑ n ∈ (Finset.Icc 1 t).filter (fun n : ℕ ↦ n.Coprime q), α n) /
                (q.totient : ℝ)| ≤
            K A * (N : ℝ) / (Real.log x) ^ A) :=
  rfl

/-- Unfolding characterization of `Nat.HasSiegelWalfiszCondition`. -/
@[grind =]
theorem hasSiegelWalfiszCondition_iff {α : ℕ → ℝ} {x : ℝ} {N : ℕ} {B : ℝ} {K : ℝ → ℝ} :
    HasSiegelWalfiszCondition α x N B K ↔
      (∀ n ∈ Finset.Icc 1 N, |α n| ≤ K 0 * (n.divisors.card : ℝ) ^ B) ∧
        ∀ A : ℝ, 0 < A → ∀ t : ℕ, t ≤ N → ∀ q : ℕ, 1 ≤ q → ∀ a : ℤ, IsCoprime a (q : ℤ) →
          |(∑ n ∈ (Finset.Icc 1 t).filter (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD q]), α n) -
              (∑ n ∈ (Finset.Icc 1 t).filter (fun n : ℕ ↦ n.Coprime q), α n) /
                (q.totient : ℝ)| ≤
            K A * (N : ℝ) / (Real.log x) ^ A :=
  Iff.rfl

private lemma coprime_mod_left_iff (n q : ℕ) : (n % q).Coprime q ↔ n.Coprime q := by
  have h : q.gcd n = (n % q).gcd q := Nat.gcd_rec q n
  rw [Nat.Coprime, Nat.Coprime, Nat.gcd_comm n q, h]

private lemma card_Icc_filter_mod_bounds (t q r : ℕ) (hq : 1 ≤ q) (hr : r < q) :
    t / q ≤ ((Finset.Icc 1 t).filter (fun n : ℕ ↦ n % q = r)).card ∧
      ((Finset.Icc 1 t).filter (fun n : ℕ ↦ n % q = r)).card ≤ t / q + 1 := by
  let S := (Finset.Icc 1 t).filter (fun n : ℕ ↦ n % q = r)
  have hinj : Function.Injective (fun k : ℕ ↦ k * q + r) := fun k₁ k₂ hk ↦
    Nat.eq_of_mul_eq_mul_right hq (Nat.add_right_cancel hk)
  rcases eq_or_ne r 0 with rfl | hr_pos
  · have heq : S = (Finset.Icc 1 (t / q)).image (fun k ↦ k * q) := by
      ext n
      simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hn1, hnt⟩, hmod⟩
        refine ⟨n / q, ⟨?_, Nat.div_le_div_right hnt⟩, ?_⟩
        · by_contra h0
          have hdiv0 : n / q = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
          have heq_n := Nat.div_add_mod n q
          rw [hdiv0, mul_zero, zero_add, hmod] at heq_n
          omega
        · exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
      · rintro ⟨k, ⟨hk1, hkt⟩, rfl⟩
        have hmul_le : k * q ≤ (t / q) * q := Nat.mul_le_mul_right q hkt
        have hdiv_le : (t / q) * q ≤ t := Nat.div_mul_le_self t q
        exact ⟨⟨Nat.mul_pos hk1 hq, hmul_le.trans hdiv_le⟩, Nat.mul_mod_left k q⟩
    change t / q ≤ S.card ∧ S.card ≤ t / q + 1
    rw [heq, Finset.card_image_of_injective _ (fun k₁ k₂ h ↦ Nat.eq_of_mul_eq_mul_right hq h),
      Nat.card_Icc]
    simp only [Nat.add_sub_cancel]
    exact ⟨le_rfl, Nat.le_succ _⟩
  · have hlo : t / q ≤ S.card := by
      let T := (Finset.range (t / q)).image (fun k ↦ k * q + r)
      have hsub : T ⊆ S := by
        intro n hn
        rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
        have hk_lt : k < t / q := Finset.mem_range.mp hk
        have hmul_le : (k + 1) * q ≤ (t / q) * q := Nat.mul_le_mul_right q hk_lt
        have hdiv_le : (t / q) * q ≤ t := Nat.div_mul_le_self t q
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
        · nlinarith
        · rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
      have hcardT : T.card = t / q := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
      exact hcardT ▸ Finset.card_le_card hsub
    have hhi : S.card ≤ t / q + 1 := by
      let U := (Finset.range (t / q + 1)).image (fun k ↦ k * q + r)
      have hsub : S ⊆ U := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnIcc, hmod⟩
        have hnt := (Finset.mem_Icc.mp hnIcc).2
        refine Finset.mem_image.mpr ⟨n / q, Finset.mem_range.mpr ?_, ?_⟩
        · exact Nat.lt_succ_of_le (Nat.div_le_div_right hnt)
        · have heq_n := Nat.div_add_mod n q
          rw [mul_comm] at heq_n
          rw [hmod] at heq_n
          exact heq_n
      have hcardU : U.card = t / q + 1 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
      exact (Finset.card_le_card hsub).trans_eq hcardU
    exact ⟨hlo, hhi⟩

/-- Positive witness for `Nat.HasSiegelWalfiszCondition`: for any `ε > 0`, the constant sequence
`fun _ ↦ (1 : ℝ)` unconditionally satisfies `HasSiegelWalfiszCondition` whenever `2 ≤ x` and
`x ^ ε ≤ N`. -/
theorem hasSiegelWalfiszCondition_const_one {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ → ℝ, (∀ A : ℝ, 0 ≤ K A) ∧ ∀ x : ℝ, 2 ≤ x → ∀ N : ℕ, x ^ ε ≤ (N : ℝ) →
      HasSiegelWalfiszCondition (fun _ ↦ (1 : ℝ)) x N 0 K := by
  let K : ℝ → ℝ := fun A ↦
    if A ≤ 0 then 1 else max 1 ((Nat.factorial ⌈A⌉₊ : ℝ) / ε ^ ⌈A⌉₊)
  refine ⟨K, fun A ↦ ?_, fun x hx N hN ↦ ⟨fun n hn ↦ ?_, fun A hA t ht q hq a hc ↦ ?_⟩⟩
  · dsimp [K]
    split_ifs
    · exact zero_le_one
    · positivity
  · simp only [abs_one, Real.rpow_zero, mul_one, K, le_refl, ↓reduceIte]
  · have hq_pos : 0 < q := hq
    have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq_pos)
    have hr_ex := Chebyshev.exists_mem_range_coprime_modEq hq hc
    obtain ⟨r₀, hr₀_mem, hr₀_mod⟩ := hr_ex
    have hcast_eq :
        ((Finset.Icc 1 t).filter (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD q])).card =
          ((Finset.Icc 1 t).filter (fun n : ℕ ↦ n % q = r₀)).card := by
      congr 1
      ext n
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ ↦ ?_
      have hr₀_lt : r₀ < q := Finset.mem_range.mp (Finset.mem_filter.mp hr₀_mem).1
      constructor
      · intro h
        have hnat : n ≡ r₀ [MOD q] := Int.natCast_modEq_iff.mp (h.trans hr₀_mod.symm)
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hr₀_lt] using hnat
      · intro h
        have hnat : n ≡ r₀ [MOD q] := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hr₀_lt] using h
        exact (Int.natCast_modEq_iff.mpr hnat).trans hr₀_mod
    have hcop_eq :
        ((Finset.Icc 1 t).filter (fun n : ℕ ↦ n.Coprime q)).card =
          ∑ r ∈ (Finset.range q).filter (·.Coprime q),
            ((Finset.Icc 1 t).filter (fun n : ℕ ↦ n % q = r)).card := by
      let R := (Finset.range q).filter (·.Coprime q)
      have hbi : (Finset.Icc 1 t).filter (fun n : ℕ ↦ n.Coprime q) =
          R.biUnion (fun r ↦ (Finset.Icc 1 t).filter (fun n : ℕ ↦ n % q = r)) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_biUnion, R]
        constructor
        · rintro ⟨hnI, hncop⟩
          refine ⟨n % q, ⟨Finset.mem_range.mpr (Nat.mod_lt n hq_pos), ?_⟩, hnI, rfl⟩
          exact (coprime_mod_left_iff n q).mpr hncop
        · rintro ⟨r, ⟨_, hrcop⟩, hnI, hmod⟩
          exact ⟨hnI, (coprime_mod_left_iff n q).mp (hmod ▸ hrcop)⟩
      rw [hbi, Finset.card_biUnion]
      intro r₁ _ r₂ _ hne
      exact Finset.disjoint_left.mpr fun n hn₁ hn₂ ↦ hne
        ((Finset.mem_filter.mp hn₁).2.symm.trans (Finset.mem_filter.mp hn₂).2)
    have hR_card : ((Finset.range q).filter (·.Coprime q)).card = q.totient := by
      rw [Nat.totient_eq_card_coprime]
      congr 1
      ext r
      simp [Nat.coprime_comm]
    have hlo_a : ((t / q : ℕ) : ℝ) ≤
        (((Finset.Icc 1 t).filter (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD q])).card : ℝ) := by
      rw [hcast_eq]
      exact_mod_cast (card_Icc_filter_mod_bounds t q r₀ hq
        (Finset.mem_range.mp (Finset.mem_filter.mp hr₀_mem).1)).1
    have hhi_a : (((Finset.Icc 1 t).filter (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD q])).card : ℝ) ≤
        ((t / q : ℕ) : ℝ) + 1 := by
      rw [hcast_eq]
      exact_mod_cast (card_Icc_filter_mod_bounds t q r₀ hq
        (Finset.mem_range.mp (Finset.mem_filter.mp hr₀_mem).1)).2
    have hlo_c : ((t / q : ℕ) : ℝ) ≤
        (((Finset.Icc 1 t).filter (fun n : ℕ ↦ n.Coprime q)).card : ℝ) / (q.totient : ℝ) := by
      rw [hcop_eq, Nat.cast_sum, le_div_iff₀ htot_pos]
      calc ((t / q : ℕ) : ℝ) * (q.totient : ℝ)
          = ∑ _r ∈ (Finset.range q).filter (·.Coprime q), ((t / q : ℕ) : ℝ) := by
              rw [Finset.sum_const, hR_card, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ r ∈ (Finset.range q).filter (·.Coprime q),
              (((Finset.Icc 1 t).filter (fun n : ℕ ↦ n % q = r)).card : ℝ) :=
            Finset.sum_le_sum fun r hr ↦ by
              exact_mod_cast (card_Icc_filter_mod_bounds t q r hq
                (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)).1
    have hhi_c : (((Finset.Icc 1 t).filter (fun n : ℕ ↦ n.Coprime q)).card : ℝ) /
        (q.totient : ℝ) ≤ ((t / q : ℕ) : ℝ) + 1 := by
      rw [hcop_eq, Nat.cast_sum, div_le_iff₀ htot_pos]
      calc ∑ r ∈ (Finset.range q).filter (·.Coprime q),
              (((Finset.Icc 1 t).filter (fun n : ℕ ↦ n % q = r)).card : ℝ)
          ≤ ∑ _r ∈ (Finset.range q).filter (·.Coprime q), (((t / q : ℕ) : ℝ) + 1) :=
            Finset.sum_le_sum fun r hr ↦ by
              exact_mod_cast (card_Icc_filter_mod_bounds t q r hq
                (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)).2
        _ = (((t / q : ℕ) : ℝ) + 1) * (q.totient : ℝ) := by
              rw [Finset.sum_const, hR_card, nsmul_eq_mul, mul_comm]
    have hdiff_le1 :
        |(∑ n ∈ (Finset.Icc 1 t).filter (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD q]), (1 : ℝ)) -
            (∑ n ∈ (Finset.Icc 1 t).filter (fun n : ℕ ↦ n.Coprime q), (1 : ℝ)) /
              (q.totient : ℝ)| ≤ 1 := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hx_pos : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hrpow_le : (Real.log x) ^ A ≤ K A * (N : ℝ) := by
      have hKA_eq : K A = max 1 ((Nat.factorial ⌈A⌉₊ : ℝ) / ε ^ ⌈A⌉₊) := by
        simp only [K, not_le.mpr hA, ↓reduceIte]
      have h1_le_K : 1 ≤ K A := hKA_eq ▸ le_max_left _ _
      have hfac_le_K : (Nat.factorial ⌈A⌉₊ : ℝ) / ε ^ ⌈A⌉₊ ≤ K A := hKA_eq ▸ le_max_right _ _
      have hxε_pos : 1 ≤ x ^ ε := Real.one_le_rpow (by linarith) hε.le
      by_cases hlog1 : Real.log x ≤ 1
      · calc (Real.log x) ^ A ≤ 1 ^ A := Real.rpow_le_rpow hlog_pos.le hlog1 hA.le
          _ = 1 := Real.one_rpow A
          _ ≤ K A * x ^ ε := one_le_mul_of_one_le_of_one_le h1_le_K hxε_pos
          _ ≤ K A * (N : ℝ) := mul_le_mul_of_nonneg_left hN (by linarith)
      · have hlog_gt1 : 1 < Real.log x := not_le.mp hlog1
        let m : ℕ := ⌈A⌉₊
        have hm_ge : A ≤ (m : ℝ) := Nat.le_ceil A
        have hexp := Real.pow_div_factorial_le_exp (ε * Real.log x) (by positivity) m
        rw [mul_comm ε (Real.log x), ← Real.rpow_def_of_pos hx_pos] at hexp
        have hpow_le : (Real.log x) ^ m ≤ ((m.factorial : ℝ) / ε ^ m) * x ^ ε := by
          rw [mul_pow] at hexp
          have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
          have hmul1 : Real.log x ^ m * ε ^ m ≤ x ^ ε * m.factorial :=
            (div_le_iff₀ hfac_pos).mp hexp
          calc (Real.log x) ^ m
              = (Real.log x ^ m * ε ^ m) / ε ^ m := by field_simp [hε.ne']
            _ ≤ (x ^ ε * m.factorial) / ε ^ m :=
                div_le_div_of_nonneg_right hmul1 (by positivity)
            _ = ((m.factorial : ℝ) / ε ^ m) * x ^ ε := by ring
        calc (Real.log x) ^ A
            ≤ (Real.log x) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hlog_gt1.le hm_ge
          _ = (Real.log x) ^ m := Real.rpow_natCast _ m
          _ ≤ ((m.factorial : ℝ) / ε ^ m) * x ^ ε := hpow_le
          _ ≤ K A * (N : ℝ) := mul_le_mul hfac_le_K hN (by positivity) (by linarith)
    exact hdiff_le1.trans ((le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos A)).mpr (by linarith))

/-- Negative witness for `Nat.HasSiegelWalfiszCondition`: the biased residue indicator
`α n = if n % 3 = 1 then 1 else 0` fails `HasSiegelWalfiszCondition` for large `x` and `N`. -/
theorem not_hasSiegelWalfiszCondition_modThree (B : ℝ) (K : ℝ → ℝ) :
    ∃ x : ℝ, 2 ≤ x ∧ ∃ N : ℕ, x ≤ (N : ℝ) ∧
      ¬ HasSiegelWalfiszCondition (fun n ↦ if n % 3 = 1 then (1 : ℝ) else 0) x N B K := by
  let x : ℝ := Real.exp (max 2 (9 * max 0 (K 1)))
  have hx2 : 2 ≤ x := by
    calc (2 : ℝ) = 1 + 1 := by norm_num
      _ ≤ Real.exp 1 := Real.add_one_le_exp 1
      _ ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
      _ ≤ x := Real.exp_le_exp.mpr (le_max_left _ _)
  let N : ℕ := max 6 ⌈x⌉₊
  have hxN : x ≤ (N : ℝ) := (Nat.le_ceil x).trans (by exact_mod_cast le_max_right 6 ⌈x⌉₊)
  have hN6 : 6 ≤ N := le_max_left 6 ⌈x⌉₊
  refine ⟨x, hx2, N, hxN, fun ⟨_, hsw⟩ ↦ ?_⟩
  have hcop : IsCoprime (1 : ℤ) (3 : ℤ) := isCoprime_one_left
  have hdis := hsw 1 zero_lt_one N le_rfl 3 (by decide) 1 hcop
  let α : ℕ → ℝ := fun n ↦ if n % 3 = 1 then 1 else 0
  have hsum1 :
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ ↦ (n : ℤ) ≡ 1 [ZMOD (3 : ℕ)]), α n) =
        ((Finset.Icc 1 N).filter (fun n : ℕ ↦ n % 3 = 1)).card := by
    have hsub : (Finset.Icc 1 N).filter (fun n : ℕ ↦ (n : ℤ) ≡ 1 [ZMOD (3 : ℕ)]) =
        (Finset.Icc 1 N).filter (fun n : ℕ ↦ n % 3 = 1) := by
      ext n
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ ↦ ?_
      have h1 : (1 : ℤ) = ((1 : ℕ) : ℤ) := rfl
      rw [h1, Int.natCast_modEq_iff]
      rfl
    rw [hsub]
    trans ∑ _n ∈ (Finset.Icc 1 N).filter (fun n : ℕ ↦ n % 3 = 1), (1 : ℝ)
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp only [α, (Finset.mem_filter.mp hn).2, ↓reduceIte]
    · simp
  have hsum2 : (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ ↦ n.Coprime 3), α n) =
      ((Finset.Icc 1 N).filter (fun n : ℕ ↦ n % 3 = 1)).card := by
    have heq : ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ ↦ n.Coprime 3), α n =
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ ↦ n % 3 = 1), (1 : ℝ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (ext fun n ↦ ?_) fun _ _ ↦ rfl
      · simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hnI, _⟩, hm⟩ ↦ ⟨hnI, hm⟩,
          fun ⟨hnI, hm⟩ ↦ ⟨⟨hnI, (coprime_mod_left_iff n 3).mp (hm ▸ Nat.coprime_one_left 3)⟩, hm⟩⟩
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using heq
  have hcard_ge : N / 3 ≤ ((Finset.Icc 1 N).filter (fun n : ℕ ↦ n % 3 = 1)).card :=
    (card_Icc_filter_mod_bounds N 3 1 (by decide) (by decide)).1
  have hN_le : N ≤ 4 * (N / 3) := by omega
  have htot3 : ((3 : ℕ).totient : ℝ) = 2 := by
    rw [show (3 : ℕ).totient = 2 by decide]
    norm_num
  rw [hsum1, hsum2, htot3, Real.rpow_one] at hdis
  have hlog_eq : Real.log x = max 2 (9 * max 0 (K 1)) := Real.log_exp _
  have hK1_le : K 1 ≤ Real.log x / 9 := by
    have : 9 * K 1 ≤ Real.log x := by
      calc 9 * K 1 ≤ 9 * max 0 (K 1) := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
        _ ≤ Real.log x := hlog_eq ▸ le_max_right _ _
    linarith
  have hlog_pos : 0 < Real.log x := by rw [hlog_eq]; positivity
  have hRHS_le : K 1 * (N : ℝ) / Real.log x ≤ (N : ℝ) / 9 := by
    rw [div_le_iff₀ hlog_pos]
    calc K 1 * (N : ℝ) ≤ (Real.log x / 9) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hK1_le (Nat.cast_nonneg N)
      _ = ((N : ℝ) / 9) * Real.log x := by ring
  have hLHS_ge :
      (N : ℝ) / 8 ≤ (((Finset.Icc 1 N).filter (fun n : ℕ ↦ n % 3 = 1)).card : ℝ) / 2 := by
    have h1 : (N : ℝ) ≤ 4 * (N / 3 : ℕ) := by exact_mod_cast hN_le
    have h2 : ((N / 3 : ℕ) : ℝ) ≤
        (((Finset.Icc 1 N).filter (fun n : ℕ ↦ n % 3 = 1)).card : ℝ) := by exact_mod_cast hcard_ge
    linarith
  have habs_val :
      |(((Finset.Icc 1 N).filter (fun n : ℕ ↦ n % 3 = 1)).card : ℝ) -
          (((Finset.Icc 1 N).filter (fun n : ℕ ↦ n % 3 = 1)).card : ℝ) / 2| =
        (((Finset.Icc 1 N).filter (fun n : ℕ ↦ n % 3 = 1)).card : ℝ) / 2 := by
    rw [show ∀ u : ℝ, u - u / 2 = u / 2 from fun u ↦ by ring]
    exact abs_of_nonneg (by positivity)
  rw [habs_val] at hdis
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  linarith

/-- Bilinear arithmetic-progression convolution sum
`∑_{1 ≤ m ≤ N} ∑_{1 ≤ n ≤ M} 1_{m n ≡ a (mod q)} α(m) β(n)`. -/
noncomputable def bilinearModSum (α β : ℕ → ℝ) (N M q : ℕ) (a : ℤ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 M,
    if ((m * n : ℕ) : ℤ) ≡ a [ZMOD q] then α m * β n else 0

/-- Definitional equality for `Nat.bilinearModSum`. -/
theorem bilinearModSum_def (α β : ℕ → ℝ) (N M q : ℕ) (a : ℤ) :
    bilinearModSum α β N M q a =
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 M,
        if ((m * n : ℕ) : ℤ) ≡ a [ZMOD q] then α m * β n else 0 :=
  rfl

/-- Residue congruence invariance of `Nat.bilinearModSum`. -/
theorem bilinearModSum_congr (α β : ℕ → ℝ) (N M q : ℕ) {a b : ℤ} (hab : a ≡ b [ZMOD q]) :
    bilinearModSum α β N M q a = bilinearModSum α β N M q b := by
  simp only [bilinearModSum_def]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  have heq : (((m * n : ℕ) : ℤ) ≡ a [ZMOD q]) ↔ (((m * n : ℕ) : ℤ) ≡ b [ZMOD q]) :=
    ⟨(·.trans hab), (·.trans hab.symm)⟩
  simp only [heq]

/-- Bilinear coprime convolution sum
`∑_{1 ≤ m ≤ N} ∑_{1 ≤ n ≤ M} 1_{gcd(m n, q) = 1} α(m) β(n)`. -/
noncomputable def bilinearCoprimeSum (α β : ℕ → ℝ) (N M q : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 M,
    if (m * n).Coprime q then α m * β n else 0

/-- Definitional equality for `Nat.bilinearCoprimeSum`. -/
theorem bilinearCoprimeSum_def (α β : ℕ → ℝ) (N M q : ℕ) :
    bilinearCoprimeSum α β N M q =
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 M,
        if (m * n).Coprime q then α m * β n else 0 :=
  rfl

/-- Maximum bilinear progression equidistribution error over reduced residue classes modulo `q`. -/
noncomputable def maxBilinearModError (α β : ℕ → ℝ) (N M q : ℕ) : ℝ :=
  ((((Finset.range q).filter (·.Coprime q)).sup fun a : ℕ ↦
    Real.toNNReal |bilinearModSum α β N M q a -
      bilinearCoprimeSum α β N M q / (q.totient : ℝ)| : NNReal) : ℝ)

/-- Definitional equality for `Nat.maxBilinearModError`. -/
theorem maxBilinearModError_def (α β : ℕ → ℝ) (N M q : ℕ) :
    maxBilinearModError α β N M q =
      ((((Finset.range q).filter (·.Coprime q)).sup fun a : ℕ ↦
        Real.toNNReal |bilinearModSum α β N M q a -
          bilinearCoprimeSum α β N M q / (q.totient : ℝ)| : NNReal) : ℝ) :=
  rfl

/-- At modulus `q = 0`, `Nat.maxBilinearModError` vanishes. -/
@[simp, grind =]
theorem maxBilinearModError_zero_right (α β : ℕ → ℝ) (N M : ℕ) :
    maxBilinearModError α β N M 0 = 0 := by
  simp [maxBilinearModError_def]

/-- At modulus `q = 1`, `Nat.maxBilinearModError` vanishes identically. -/
@[simp, grind =]
theorem maxBilinearModError_one_right (α β : ℕ → ℝ) (N M : ℕ) :
    maxBilinearModError α β N M 1 = 0 := by
  rw [maxBilinearModError_def]
  have hfilt : (Finset.range 1).filter (·.Coprime 1) = {0} := by decide
  rw [hfilt, Finset.sup_singleton, Nat.totient_one, Nat.cast_one, div_one]
  have heq : bilinearModSum α β N M 1 ((0 : ℕ) : ℤ) = bilinearCoprimeSum α β N M 1 := by
    rw [bilinearModSum_def, bilinearCoprimeSum_def]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    simp [Nat.cast_one, Int.modEq_one]
  rw [heq, sub_self, abs_zero, Real.toNNReal_zero, NNReal.coe_zero]

/-- Nonnegativity of `Nat.maxBilinearModError`. -/
@[simp]
theorem maxBilinearModError_nonneg (α β : ℕ → ℝ) (N M q : ℕ) :
    0 ≤ maxBilinearModError α β N M q :=
  NNReal.coe_nonneg _

/-- Pointwise bilinear progression error bound on coprime residue classes for `q ≥ 1`. -/
theorem abs_bilinearModSum_sub_le_maxBilinearModError (α β : ℕ → ℝ) (N M : ℕ) {q : ℕ}
    (hq : 1 ≤ q) {a : ℤ} (hc : IsCoprime a (q : ℤ)) :
    |bilinearModSum α β N M q a - bilinearCoprimeSum α β N M q / (q.totient : ℝ)| ≤
      maxBilinearModError α β N M q := by
  obtain ⟨r, hr_mem, hr_mod⟩ := Chebyshev.exists_mem_range_coprime_modEq hq hc
  rw [← bilinearModSum_congr α β N M q hr_mod, maxBilinearModError_def]
  have hcoe := NNReal.coe_le_coe.mpr (Finset.le_sup
    (f := fun b : ℕ ↦ Real.toNNReal |bilinearModSum α β N M q b -
      bilinearCoprimeSum α β N M q / (q.totient : ℝ)|) hr_mem)
  rwa [Real.coe_toNNReal _ (abs_nonneg _)] at hcoe

/-- Bilinear Type II level of distribution `θ : ℝ`: for every `ε > 0`, divisor exponent `B ≥ 0`,
nonnegative Siegel–Walfisz bound profile `K : ℝ → ℝ`, and `A > 0`, there exists `C > 0` such that
uniformly for `x ≥ 2`, `x ^ ε ≤ N, M`, `N * M ≤ x`, and all `α, β` satisfying
`Nat.HasSiegelWalfiszCondition`,
`∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊, Nat.maxBilinearModError α β N M q ≤ C * x / (Real.log x) ^ A`. -/
def HasBilinearDistributionLevel (θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, 0 ≤ B → ∀ K : ℝ → ℝ, (∀ A : ℝ, 0 ≤ K A) →
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∀ N M : ℕ, x ^ ε ≤ (N : ℝ) → x ^ ε ≤ (M : ℝ) → (N : ℝ) * (M : ℝ) ≤ x →
        ∀ α β : ℕ → ℝ,
          HasSiegelWalfiszCondition α x N B K →
          HasSiegelWalfiszCondition β x M B K →
          (∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊, maxBilinearModError α β N M q) ≤
            C * x / (Real.log x) ^ A

/-- Definitional equality for `Nat.HasBilinearDistributionLevel`. -/
theorem hasBilinearDistributionLevel_def (θ : ℝ) :
    HasBilinearDistributionLevel θ =
      ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, 0 ≤ B → ∀ K : ℝ → ℝ, (∀ A : ℝ, 0 ≤ K A) →
        ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
          ∀ N M : ℕ, x ^ ε ≤ (N : ℝ) → x ^ ε ≤ (M : ℝ) → (N : ℝ) * (M : ℝ) ≤ x →
            ∀ α β : ℕ → ℝ,
              HasSiegelWalfiszCondition α x N B K →
              HasSiegelWalfiszCondition β x M B K →
              (∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊, maxBilinearModError α β N M q) ≤
                C * x / (Real.log x) ^ A :=
  rfl

/-- Unfolding characterization of `Nat.HasBilinearDistributionLevel`. -/
@[grind =]
theorem hasBilinearDistributionLevel_iff {θ : ℝ} :
    HasBilinearDistributionLevel θ ↔
      ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, 0 ≤ B → ∀ K : ℝ → ℝ, (∀ A : ℝ, 0 ≤ K A) →
        ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
          ∀ N M : ℕ, x ^ ε ≤ (N : ℝ) → x ^ ε ≤ (M : ℝ) → (N : ℝ) * (M : ℝ) ≤ x →
            ∀ α β : ℕ → ℝ,
              HasSiegelWalfiszCondition α x N B K →
              HasSiegelWalfiszCondition β x M B K →
              (∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊, maxBilinearModError α β N M q) ≤
                C * x / (Real.log x) ^ A :=
  Iff.rfl

/-- Unconditional base case: `Nat.HasBilinearDistributionLevel θ` holds for all `θ ≤ 0`. -/
theorem hasBilinearDistributionLevel_of_nonpos {θ : ℝ} (hθ : θ ≤ 0) :
    HasBilinearDistributionLevel θ := by
  intro ε _ B _ K _ A _
  refine ⟨1, zero_lt_one, fun x hx N M _ _ _ α β _ _ ↦ ?_⟩
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hfl_le : ⌊x ^ θ⌋₊ ≤ 1 :=
    Nat.floor_le_one_of_le_one (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hθ)
  have hsum_zero : ∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊, maxBilinearModError α β N M q = 0 := by
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hq_mem := Finset.mem_Icc.mp hq
    have hq1 : q = 1 := by omega
    rw [hq1, maxBilinearModError_one_right]
  rw [hsum_zero]
  positivity

/-- Monotonicity of `Nat.HasBilinearDistributionLevel` downward in `θ`. -/
theorem HasBilinearDistributionLevel.mono {θ₁ θ₂ : ℝ} (h : HasBilinearDistributionLevel θ₂)
    (hle : θ₁ ≤ θ₂) : HasBilinearDistributionLevel θ₁ := by
  intro ε hε B hB K hK A hA
  obtain ⟨C, hC, hbd⟩ := h ε hε B hB K hK A hA
  refine ⟨C, hC, fun x hx N M hN hM hNM α β hα hβ ↦ ?_⟩
  have hsub : Finset.Icc 1 ⌊x ^ θ₁⌋₊ ⊆ Finset.Icc 1 ⌊x ^ θ₂⌋₊ :=
    Finset.Icc_subset_Icc_right
      (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith) hle))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ ↦
    maxBilinearModError_nonneg α β N M q).trans (hbd x hx N M hN hM hNM α β hα hβ)

/-- Sharpness of `θ < 1` for `Nat.HasBilinearDistributionLevel`: for every `θ ≥ 1`,
`Nat.HasBilinearDistributionLevel θ` is unconditionally false (witnessed by `α = β = fun _ ↦ 1`
on `N = M = ⌊x ^ (2 / 5)⌋₊` and prime moduli `p ∈ (x / 4, x]` at residue `a = 1`). -/
theorem not_hasBilinearDistributionLevel_of_one_le {θ : ℝ} (hθ : 1 ≤ θ) :
    ¬ HasBilinearDistributionLevel θ := by
  intro h
  have h1 : HasBilinearDistributionLevel 1 := h.mono hθ
  obtain ⟨K, hK_nn, hK_sw⟩ := hasSiegelWalfiszCondition_const_one (ε := (1 / 3 : ℝ)) (by norm_num)
  obtain ⟨C, hC, hbd⟩ := h1 (1 / 3) (by norm_num) 0 le_rfl K hK_nn 2 (by norm_num)
  have hev_x : ∀ᶠ x : ℝ in atTop,
      16 ≤ x ∧ x ^ (1 / 3 : ℝ) ≤ x ^ (2 / 5 : ℝ) - 1 ∧ 16 * x ^ (4 / 5 : ℝ) < x := by
    have hpow1 : Tendsto (fun x : ℝ ↦ x ^ (1 / 3 : ℝ) / x ^ (2 / 5 : ℝ)) atTop (nhds 0) := by
      have hsub : Tendsto (fun x : ℝ ↦ x ^ (-(1 / 15 : ℝ))) atTop (nhds 0) :=
        _root_.tendsto_rpow_neg_atTop (by norm_num)
      refine hsub.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [← Real.rpow_sub hx]
      congr 1
      norm_num
    have hpow2 : Tendsto (fun x : ℝ ↦ 16 * x ^ (4 / 5 : ℝ) / x) atTop (nhds 0) := by
      have hsub : Tendsto (fun x : ℝ ↦ 16 * x ^ (-(1 / 5 : ℝ))) atTop (nhds (16 * 0)) :=
        tendsto_const_nhds.mul (_root_.tendsto_rpow_neg_atTop (by norm_num))
      rw [mul_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [mul_div_assoc, ← Real.rpow_sub_one hx.ne']
      congr 2
      norm_num
    have hinv : Tendsto (fun x : ℝ ↦ 1 / x ^ (2 / 5 : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (_root_.tendsto_rpow_atTop (by norm_num))
    filter_upwards [eventually_ge_atTop (16 : ℝ),
      hpow1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
      hinv.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
      hpow2.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with x hx16 h1' h2' h3'
    have hx_pos : 0 < x := by linarith
    have hx25_pos : 0 < x ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hx_pos _
    have ha : x ^ (1 / 3 : ℝ) ≤ (1 / 2 : ℝ) * x ^ (2 / 5 : ℝ) := (div_le_iff₀ hx25_pos).mp h1'
    have hb : 1 ≤ (1 / 2 : ℝ) * x ^ (2 / 5 : ℝ) := by
      have := (div_le_iff₀ hx25_pos).mp h2'
      linarith
    have hc : 16 * x ^ (4 / 5 : ℝ) < x := (div_lt_one hx_pos).mp h3'
    exact ⟨hx16, by linarith, hc⟩
  obtain ⟨K_cut, hK_cut⟩ := Filter.eventually_atTop.mp hev_x
  obtain ⟨x, hx16, hlog_gt, hcard⟩ :=
    exists_large_primes_Ioc_quarter (max 128 (max (8 * C / Real.log 2) K_cut))
  have hx_ge_K : K_cut ≤ x := by
    have h1 : K_cut ≤ Real.log x := (le_max_right _ _).trans ((le_max_right _ _).trans hlog_gt.le)
    have h2 : Real.log x ≤ x := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    linarith
  obtain ⟨_, hx_rpow_lo, hx_rpow_hi⟩ := hK_cut x hx_ge_K
  have hx2 : 2 ≤ x := by linarith
  have hlog_pos : 0 < Real.log x := by
    have : 128 < Real.log x := lt_of_le_of_lt (le_max_left _ _) hlog_gt
    linarith
  have hC_lt : 8 * C / Real.log 2 < Real.log x :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hlog_gt
  let N : ℕ := ⌊x ^ (2 / 5 : ℝ)⌋₊
  have hN_lo : x ^ (1 / 3 : ℝ) ≤ (N : ℝ) := by
    have : x ^ (2 / 5 : ℝ) - 1 < (N : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hN_hi : (N : ℝ) ≤ x ^ (2 / 5 : ℝ) := Nat.floor_le (Real.rpow_nonneg (by linarith) _)
  have hNM_rpow : (N : ℝ) * (N : ℝ) ≤ x ^ (4 / 5 : ℝ) := by
    calc (N : ℝ) * (N : ℝ) ≤ x ^ (2 / 5 : ℝ) * x ^ (2 / 5 : ℝ) :=
          mul_le_mul hN_hi hN_hi (Nat.cast_nonneg N) (Real.rpow_nonneg (by linarith) _)
      _ = x ^ (4 / 5 : ℝ) := by
          rw [← Real.rpow_add (by linarith)]
          congr 1
          norm_num
  have hNM_le_x : (N : ℝ) * (N : ℝ) ≤ x := hNM_rpow.trans (by linarith)
  have hswN := hK_sw x hx2 N hN_lo
  let P := (Finset.Ioc ⌊x / 4⌋₊ ⌊x⌋₊).filter Nat.Prime
  have hP_sub : P ⊆ Finset.Icc 1 ⌊x⌋₊ := fun p hp ↦ by
    have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hp).2.pos, hI.2⟩
  have hpt : ∀ p ∈ P, (1 / 2 : ℝ) ≤ maxBilinearModError (fun _ ↦ 1) (fun _ ↦ 1) N N p := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hpr⟩
    have hp_gt : ⌊x / 4⌋₊ < p := (Finset.mem_Ioc.mp hI).1
    have hp_real_gt : x / 4 < (p : ℝ) := by
      have : (⌊x / 4⌋₊ : ℝ) + 1 ≤ p := by exact_mod_cast hp_gt
      linarith [Nat.lt_floor_add_one (x / 4)]
    have hp_tot_gt : x / 8 ≤ (p.totient : ℝ) := by
      rw [Nat.totient_prime hpr, Nat.cast_sub hpr.one_lt.le, Nat.cast_one]
      linarith
    have hNN_lt_p : N * N < p := by
      have : ((N * N : ℕ) : ℝ) < (p : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
    have hN_ge_1 : 1 ≤ N := by
      have : (1 : ℝ) ≤ (N : ℝ) :=
        (Real.one_le_rpow (by linarith) (by norm_num)).trans hN_lo
      exact_mod_cast this
    have hmod_one : bilinearModSum (fun _ ↦ 1) (fun _ ↦ 1) N N p 1 = 1 := by
      rw [bilinearModSum_def]
      have hterm : ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ Finset.Icc 1 N,
          (if ((m * n : ℕ) : ℤ) ≡ 1 [ZMOD p] then (1 : ℝ) * 1 else 0) =
            if m = 1 ∧ n = 1 then 1 else 0 := by
        intro m hm n hn
        have hmN := Finset.mem_Icc.mp hm
        have hnN := Finset.mem_Icc.mp hn
        have hmn_pos : 1 ≤ m * n := Nat.mul_pos hmN.1 hnN.1
        have hmn_lt : m * n < p := (Nat.mul_le_mul hmN.2 hnN.2).trans_lt hNN_lt_p
        by_cases h11 : m = 1 ∧ n = 1
        · rcases h11 with ⟨rfl, rfl⟩
          simp [Int.ModEq.refl]
        · have hmn_gt1 : 1 < m * n := by
            rcases Nat.eq_or_lt_of_le hmN.1 with rfl | hm2
            · have hn2 : 1 < n := by omega
              simpa using hn2
            · exact lt_of_lt_of_le hm2 (Nat.le_mul_of_pos_right m hnN.1)
          by_cases hmod : ((m * n : ℕ) : ℤ) ≡ 1 [ZMOD p]
          · exfalso
            have hnat : m * n ≡ 1 [MOD p] := Int.natCast_modEq_iff.mp hmod
            rw [Nat.ModEq, Nat.mod_eq_of_lt hmn_lt, Nat.mod_eq_of_lt hpr.one_lt] at hnat
            omega
          · simp only [hmod, ↓reduceIte, h11]
      have hsum_eq : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            (if ((m * n : ℕ) : ℤ) ≡ 1 [ZMOD p] then (1 : ℝ) * 1 else 0) =
          ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            (if m = 1 ∧ n = 1 then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n hn ↦ hterm m hm n hn
      rw [hsum_eq, Finset.sum_eq_single 1]
      · rw [Finset.sum_eq_single 1]
        · simp
        · intro n _ hn1; simp [hn1]
        · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hN_ge_1⟩) hnot
      · intro m _ hm1
        exact Finset.sum_eq_zero fun n _ ↦ by simp [hm1]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hN_ge_1⟩) hnot
    have hcop_le : bilinearCoprimeSum (fun _ ↦ 1) (fun _ ↦ 1) N N p / (p.totient : ℝ) ≤ 1 / 2 := by
      have hsum_le : bilinearCoprimeSum (fun _ ↦ 1) (fun _ ↦ 1) N N p ≤ (N : ℝ) * (N : ℝ) := by
        rw [bilinearCoprimeSum_def]
        calc ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
              (if (m * n).Coprime p then (1 : ℝ) * 1 else 0)
            ≤ ∑ _m ∈ Finset.Icc 1 N, ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
          _ = (N : ℝ) * (N : ℝ) := by simp
      calc bilinearCoprimeSum (fun _ ↦ 1) (fun _ ↦ 1) N N p / (p.totient : ℝ)
          ≤ ((N : ℝ) * (N : ℝ)) / (x / 8) :=
            div_le_div₀ (by positivity) hsum_le (by linarith) hp_tot_gt
        _ ≤ x ^ (4 / 5 : ℝ) / (x / 8) :=
            div_le_div_of_nonneg_right hNM_rpow (by linarith)
        _ ≤ 1 / 2 := by
            rw [div_le_iff₀ (by linarith)]
            linarith
    have herr := abs_bilinearModSum_sub_le_maxBilinearModError
      (fun _ ↦ 1) (fun _ ↦ 1) N N hpr.one_lt.le isCoprime_one_left
    rw [hmod_one] at herr
    linarith [(abs_le.mp herr).2]
  have hsum_lo : (Real.log 2 / 8) * (x / Real.log x) ≤
      ∑ q ∈ Finset.Icc 1 ⌊x⌋₊, maxBilinearModError (fun _ ↦ 1) (fun _ ↦ 1) N N q := by
    calc (Real.log 2 / 8) * (x / Real.log x)
        ≤ (P.card : ℝ) * (1 / 2) := by linarith [hcard]
      _ = ∑ _p ∈ P, (1 / 2 : ℝ) := by simp
      _ ≤ ∑ p ∈ P, maxBilinearModError (fun _ ↦ 1) (fun _ ↦ 1) N N p := Finset.sum_le_sum hpt
      _ ≤ ∑ q ∈ Finset.Icc 1 ⌊x⌋₊, maxBilinearModError (fun _ ↦ 1) (fun _ ↦ 1) N N q :=
          Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun q _ _ ↦
            maxBilinearModError_nonneg _ _ N N q
  have hsum_hi := hbd x hx2 N N hN_lo hN_lo hNM_le_x (fun _ ↦ 1) (fun _ ↦ 1) hswN hswN
  rw [Real.rpow_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hsum_hi
  have hlt : C * x / (Real.log x) ^ 2 < (Real.log 2 / 8) * (x / Real.log x) := by
    have h1 : C < (Real.log 2 / 8) * Real.log x := by
      have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      rw [div_lt_iff₀ hl2] at hC_lt
      linarith
    have hmul : C * x < (Real.log 2 / 8) * Real.log x * x :=
      mul_lt_mul_of_pos_right h1 (by linarith)
    rw [div_lt_iff₀ (pow_pos hlog_pos 2)]
    calc C * x < (Real.log 2 / 8) * Real.log x * x := hmul
      _ = (Real.log 2 / 8) * (x / Real.log x) * (Real.log x) ^ 2 := by
          field_simp [hlog_pos.ne']
  exact (hsum_lo.trans hsum_hi).not_gt hlt

end Nat

/-- The **Generalized Elliott–Halberstam Conjecture** (Motohashi–Pintz 2008; Polymath8b 2014):
for every `0 < θ < 1`, both the primes (`Nat.HasPrimeDistributionLevel θ`) and all
Siegel–Walfisz Type II bilinear convolutions (`Nat.HasBilinearDistributionLevel θ`) have level
of distribution `θ`. -/
def GeneralizedElliottHalberstamConjecture : Prop :=
  ElliottHalberstamConjecture ∧
    ∀ θ : ℝ, 0 < θ → θ < 1 → Nat.HasBilinearDistributionLevel θ

/-- Definitional equality for `GeneralizedElliottHalberstamConjecture`. -/
theorem generalizedElliottHalberstamConjecture_def :
    GeneralizedElliottHalberstamConjecture =
      (ElliottHalberstamConjecture ∧
        ∀ θ : ℝ, 0 < θ → θ < 1 → Nat.HasBilinearDistributionLevel θ) :=
  rfl

/-- Unfolding characterization of `GeneralizedElliottHalberstamConjecture`. -/
@[grind =]
theorem generalizedElliottHalberstamConjecture_iff :
    GeneralizedElliottHalberstamConjecture ↔
      ElliottHalberstamConjecture ∧
        ∀ θ : ℝ, 0 < θ → θ < 1 → Nat.HasBilinearDistributionLevel θ :=
  Iff.rfl

/-- `GeneralizedElliottHalberstamConjecture` implies `ElliottHalberstamConjecture`. -/
theorem GeneralizedElliottHalberstamConjecture.elliottHalberstam
    (hGEH : GeneralizedElliottHalberstamConjecture) : ElliottHalberstamConjecture :=
  hGEH.1

/-- Under `GeneralizedElliottHalberstamConjecture`, every `θ < 1` satisfies
`Nat.HasBilinearDistributionLevel θ`. -/
theorem GeneralizedElliottHalberstamConjecture.bilinearLevel
    (hGEH : GeneralizedElliottHalberstamConjecture) {θ : ℝ} (hθ : θ < 1) :
    Nat.HasBilinearDistributionLevel θ := by
  rcases le_or_gt θ 0 with hle | hpos
  · exact Nat.hasBilinearDistributionLevel_of_nonpos hle
  · exact hGEH.2 θ hpos hθ
