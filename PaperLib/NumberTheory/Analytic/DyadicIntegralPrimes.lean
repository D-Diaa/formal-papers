/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HeathBrownPrimes
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Dyadic Partition Reduction and Short-Interval Primes

This module develops the general dyadic interval cover and dyadic partition reduction for
nonnegative integrable functions on $[T_0, T]$ ($0 < T_0 < T$), together with the eventual
short-interval prime existence predicate `PaperLib.AnalyticNumberTheory.HasShortIntervalPrime` and
its unconditional (under standard Lean axioms) base case ($\theta = 1$), monotonicity, positive
witnesses ($\theta > 7 / 12$), and negative factorial-gap witnesses ($\theta \le 0$).

## Main definitions

- `PaperLib.AnalyticNumberTheory.HasShortIntervalPrime`: eventual existence of a prime in the
  closed short interval $[x - x^\theta, x]$ for all sufficiently large $x$.

## Main results

- `PaperLib.AnalyticNumberTheory.dyadicCover_Icc_subset`: dyadic interval cover of $[T_0, T]$ for
  $0 < T_0 < T$.
- `PaperLib.AnalyticNumberTheory.intervalIntegral_le_sum_dyadic`: dyadic sum and uniform
  dyadic-block upper bounds for nonnegative integrable functions on $[T_0, T]$ ($0 < T_0 < T$).
- `PaperLib.AnalyticNumberTheory.intervalIntegral_le_log_mul_of_dyadic`: logarithmic dyadic upper
  bound on $[T_0, T]$ for $1 \le T_0 < T \le x$.
- `PaperLib.AnalyticNumberTheory.hasShortIntervalPrime_one`,
  `PaperLib.AnalyticNumberTheory.HasShortIntervalPrime.mono`,
  `PaperLib.AnalyticNumberTheory.hasShortIntervalPrime_of_seven_twelfths_lt`,
  `PaperLib.AnalyticNumberTheory.hasShortIntervalPrime_of_lt`,
  `PaperLib.AnalyticNumberTheory.not_hasShortIntervalPrime_nonpos`: base case, monotonicity,
  positive Heath-Brown--Huxley witnesses for $\theta > 7 / 12$, and negative factorial-gap
  witnesses for $\theta \le 0$.

## References

* M. N. Huxley, *On the difference between consecutive primes* (1972), Invent. Math. 15, 164--170.
* D. R. Heath-Brown, *The number of primes in a short interval* (1988), J. Reine Angew. Math.
  389, 22--63, Theorem 1 and Corollary.
* [E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*][Titchmarsh1986] (1986), 2nd ed.,
  Oxford University Press, Oxford, ISBN 0-19-853369-1.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory* (2004), American Mathematical Society
  Colloquium Publications 53, Providence, RI, ISBN 978-0-8218-3633-0.
* [G. H. Hardy, E. M. Wright, D. R. Heath-Brown, and J. H. Silverman, *An Introduction to the
  Theory of Numbers*][hardy2008introduction] (2008), 6th ed., Oxford University Press, ISBN
  978-0-19-921986-5.

## Tags

dyadic partition, interval integral, short-interval primes, analytic number theory
-/

public section

namespace PaperLib.AnalyticNumberTheory

open Real Filter Set Finset MeasureTheory

/-! ### General Dyadic Partition Reduction for Nonnegative Integrals -/

section DyadicPartition

private lemma two_pow_mul_le_iff_le_log_div {T₀ t : ℝ} (hT₀ : 0 < T₀) (ht : 0 < t) (j : ℕ) :
    (2 : ℝ) ^ j * T₀ ≤ t ↔ (j : ℝ) ≤ Real.log (t / T₀) / Real.log 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [le_div_iff₀ hlog2_pos, Real.le_log_iff_exp_le (div_pos ht hT₀), mul_comm _ (Real.log 2),
    ← Real.rpow_def_of_pos two_pos, Real.rpow_natCast, le_div_iff₀ hT₀]

private lemma two_pow_mul_lt_iff_lt_log_div {T₀ t : ℝ} (hT₀ : 0 < T₀) (ht : 0 < t) (j : ℕ) :
    (2 : ℝ) ^ j * T₀ < t ↔ (j : ℝ) < Real.log (t / T₀) / Real.log 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [lt_div_iff₀ hlog2_pos, Real.lt_log_iff_exp_lt (div_pos ht hT₀), mul_comm _ (Real.log 2),
    ← Real.rpow_def_of_pos two_pos, Real.rpow_natCast, lt_div_iff₀ hT₀]

private lemma dyadic_upper_ge {T₀ T : ℝ} (hT₀ : 0 < T₀) (hT : T₀ < T) :
    T ≤ (2 : ℝ) ^ ⌈Real.log (T / T₀) / Real.log 2⌉₊ * T₀ :=
  not_lt.mp fun h ↦ not_lt.mpr (Nat.le_ceil _)
    ((two_pow_mul_lt_iff_lt_log_div hT₀ (hT₀.trans hT) _).mp h)

private lemma dyadic_endpoint_bounds {T₀ T : ℝ} (hT₀ : 0 < T₀) (hT : T₀ < T) {j : ℕ}
    (hj : j < ⌈Real.log (T / T₀) / Real.log 2⌉₊) :
    T₀ ≤ (2 : ℝ) ^ j * T₀ ∧ (2 : ℝ) ^ j * T₀ < T :=
  ⟨by nlinarith [one_le_pow₀ (a := (2 : ℝ)) one_le_two (n := j)],
    (two_pow_mul_lt_iff_lt_log_div hT₀ (hT₀.trans hT) j).mpr (Nat.lt_ceil.mp hj)⟩

/-- Dyadic interval cover: for $0 < T_0 < T$ and $J = \lceil \log_2(T / T_0) \rceil$, every index
$j < J$ satisfies $T_0 \le 2^j T_0 < T$ and
$[T_0, T] \subseteq \bigcup_{j < J} [2^j T_0, 2 \cdot 2^j T_0]$. -/
theorem dyadicCover_Icc_subset {T₀ T : ℝ} (hT₀ : 0 < T₀) (hT : T₀ < T) :
    let J : ℕ := ⌈Real.log (T / T₀) / Real.log 2⌉₊
    (∀ j ∈ Finset.range J, T₀ ≤ (2 : ℝ) ^ j * T₀ ∧ (2 : ℝ) ^ j * T₀ < T) ∧
      Set.Icc T₀ T ⊆ ⋃ j ∈ Finset.range J, Set.Icc ((2 : ℝ) ^ j * T₀) (2 * ((2 : ℝ) ^ j * T₀)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set J : ℕ := ⌈Real.log (T / T₀) / Real.log 2⌉₊ with hJ_def
  have hJ_pos : 1 ≤ J := Nat.ceil_pos.mpr
    (div_pos (Real.log_pos ((one_lt_div hT₀).mpr hT)) hlog2_pos)
  refine ⟨fun j hj ↦ dyadic_endpoint_bounds hT₀ hT (Finset.mem_range.mp hj), fun t ht ↦ ?_⟩
  rcases Set.mem_Icc.mp ht with ⟨ht_lo, ht_hi⟩
  rcases eq_or_lt_of_le ht_hi with rfl | ht_lt
  · refine Set.mem_iUnion₂.mpr ⟨J - 1, Finset.mem_range.mpr (by omega), ?_⟩
    have hlt := (dyadic_endpoint_bounds hT₀ hT (by omega : J - 1 < J)).2
    have hmul : 2 * ((2 : ℝ) ^ (J - 1) * T₀) = (2 : ℝ) ^ J * T₀ := by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hJ_pos]
    exact ⟨hlt.le, hmul ▸ dyadic_upper_ge hT₀ hT⟩
  · have ht_pos : 0 < t := hT₀.trans_le ht_lo
    set L : ℝ := Real.log (t / T₀) / Real.log 2
    have hL_nn : 0 ≤ L := div_nonneg (Real.log_nonneg ((one_le_div hT₀).mpr ht_lo)) hlog2_pos.le
    set j : ℕ := ⌊L⌋₊
    have hL_lt : L < Real.log (T / T₀) / Real.log 2 :=
      div_lt_div_of_pos_right
        (Real.log_lt_log (div_pos ht_pos hT₀) (div_lt_div_of_pos_right ht_lt hT₀)) hlog2_pos
    have hj_lt_J : j < J := by
      rw [hJ_def, Nat.lt_ceil]
      exact (Nat.floor_le hL_nn).trans_lt hL_lt
    refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt_J, ?_⟩
    have hlo : (2 : ℝ) ^ j * T₀ ≤ t :=
      (two_pow_mul_le_iff_le_log_div hT₀ ht_pos j).mpr (Nat.floor_le hL_nn)
    have hhi_le : t ≤ (2 : ℝ) ^ (j + 1) * T₀ := by
      by_contra! hgt
      have hlt' := (two_pow_mul_lt_iff_lt_log_div hT₀ ht_pos (j + 1)).mp hgt
      push_cast at hlt'
      exact not_lt.mpr (Nat.lt_floor_add_one L).le hlt'
    exact ⟨hlo, by rw [pow_succ'] at hhi_le; linarith⟩

private lemma intervalIntegral_eq_sum_dyadic_of_integrableOn {f : ℝ → ℝ} {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∀ (J : ℕ), IntegrableOn f (Set.Ioc T₀ ((2 : ℝ) ^ J * T₀)) →
      ∫ t in T₀..((2 : ℝ) ^ J * T₀), f t =
        ∑ j ∈ Finset.range J, ∫ t in ((2 : ℝ) ^ j * T₀)..(2 * ((2 : ℝ) ^ j * T₀)), f t := by
  intro J
  induction J with
  | zero => intro _; simp
  | succ k ih =>
    intro hint
    have h1 : T₀ ≤ (2 : ℝ) ^ k * T₀ := by
      nlinarith [one_le_pow₀ (a := (2 : ℝ)) one_le_two (n := k)]
    have h2 : (2 : ℝ) ^ k * T₀ ≤ (2 : ℝ) ^ (k + 1) * T₀ := by
      have : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := by
        rw [pow_succ]; linarith [pow_pos (show (0 : ℝ) < 2 by norm_num) k]
      nlinarith
    have hint1 : IntegrableOn f (Set.Ioc T₀ ((2 : ℝ) ^ k * T₀)) :=
      hint.mono_set (Set.Ioc_subset_Ioc_right h2)
    have hint2 : IntegrableOn f (Set.Ioc ((2 : ℝ) ^ k * T₀) ((2 : ℝ) ^ (k + 1) * T₀)) :=
      hint.mono_set (Set.Ioc_subset_Ioc_left h1)
    have hii1 : IntervalIntegrable f volume T₀ ((2 : ℝ) ^ k * T₀) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le h1).mpr hint1
    have hii2 : IntervalIntegrable f volume ((2 : ℝ) ^ k * T₀) ((2 : ℝ) ^ (k + 1) * T₀) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le h2).mpr hint2
    rw [Finset.sum_range_succ, ← ih hint1,
      show 2 * ((2 : ℝ) ^ k * T₀) = (2 : ℝ) ^ (k + 1) * T₀ by rw [pow_succ]; ring]
    exact (intervalIntegral.integral_add_adjacent_intervals hii1 hii2).symm

/-- Dyadic sum domination for general nonnegative integrable functions on $[T_0, T]$
($0 < T_0 < T$): $\int_{T_0}^T f(t)\,dt \le \sum_{j=0}^{J-1} \int_{2^j T_0}^{2 \cdot 2^j T_0}
f(t)\,dt$, and if every dyadic integral on $[U, 2U]$ ($T_0 \le U < T$) is bounded by $B \ge 0$,
then $\int_{T_0}^T f(t)\,dt \le (\lfloor \log_2(T / T_0) \rfloor + 1) B$. -/
theorem intervalIntegral_le_sum_dyadic {f : ℝ → ℝ} {T₀ T : ℝ} (hT₀ : 0 < T₀) (hT : T₀ < T)
    (hf_nn : ∀ t, 0 ≤ f t)
    (hf_int : IntegrableOn f (Set.Ioc T₀ ((2 : ℝ) ^ ⌈Real.log (T / T₀) / Real.log 2⌉₊ * T₀))) :
    let J : ℕ := ⌈Real.log (T / T₀) / Real.log 2⌉₊
    (∫ t in T₀..T, f t ≤
        ∑ j ∈ Finset.range J, ∫ t in ((2 : ℝ) ^ j * T₀)..(2 * ((2 : ℝ) ^ j * T₀)), f t) ∧
      (∀ B : ℝ, 0 ≤ B → (∀ U : ℝ, T₀ ≤ U → U < T → ∫ t in U..(2 * U), f t ≤ B) →
        ∫ t in T₀..T, f t ≤ ((⌊Real.log (T / T₀) / Real.log 2⌋₊ : ℝ) + 1) * B) := by
  set L : ℝ := Real.log (T / T₀) / Real.log 2
  set J : ℕ := ⌈L⌉₊
  have h2J := dyadic_upper_ge hT₀ hT
  have hsum_le : ∫ t in T₀..T, f t ≤
      ∑ j ∈ Finset.range J, ∫ t in ((2 : ℝ) ^ j * T₀)..(2 * ((2 : ℝ) ^ j * T₀)), f t := by
    rw [← intervalIntegral_eq_sum_dyadic_of_integrableOn hT₀ J hf_int,
      intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_of_le (hT.le.trans h2J)]
    exact setIntegral_mono_set hf_int (Eventually.of_forall hf_nn)
      (Eventually.of_forall fun t ht ↦ ⟨ht.1, ht.2.trans h2J⟩)
  refine ⟨hsum_le, fun B hB hU ↦ ?_⟩
  have hJ_le : (J : ℝ) ≤ (⌊L⌋₊ : ℝ) + 1 := by
    have hnat : J ≤ ⌊L⌋₊ + 1 := Nat.ceil_le.mpr (by push_cast; exact (Nat.lt_floor_add_one L).le)
    exact_mod_cast hnat
  have hsum_B : ∑ j ∈ Finset.range J, ∫ t in ((2 : ℝ) ^ j * T₀)..(2 * ((2 : ℝ) ^ j * T₀)), f t ≤
      (J : ℝ) * B := by
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have hbd := dyadic_endpoint_bounds hT₀ hT (Finset.mem_range.mp hj)
    exact hU ((2 : ℝ) ^ j * T₀) hbd.1 hbd.2
  exact (hsum_le.trans hsum_B).trans (mul_le_mul_of_nonneg_right hJ_le hB)

/-- Logarithmic dyadic bound: for $1 \le T_0 < T \le x$ and a uniform bound $B \ge 0$
over $[U, 2U]$ ($T_0 \le U < T$), $\int_{T_0}^T f(t)\,dt \le (\frac{\log x}{\log 2} + 1) B$. -/
theorem intervalIntegral_le_log_mul_of_dyadic {f : ℝ → ℝ} {x T₀ T B : ℝ}
    (hT₀ : 1 ≤ T₀) (hT : T₀ < T) (hTx : T ≤ x) (hB : 0 ≤ B)
    (hf_nn : ∀ t, 0 ≤ f t)
    (hf_int : IntegrableOn f (Set.Ioc T₀ ((2 : ℝ) ^ ⌈Real.log (T / T₀) / Real.log 2⌉₊ * T₀)))
    (hU : ∀ U : ℝ, T₀ ≤ U → U < T → ∫ t in U..(2 * U), f t ≤ B) :
    ∫ t in T₀..T, f t ≤ (Real.log x / Real.log 2 + 1) * B := by
  have hT₀_pos : 0 < T₀ := by linarith
  have hT_pos : 0 < T := hT₀_pos.trans hT
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL_nn : 0 ≤ Real.log (T / T₀) / Real.log 2 :=
    div_nonneg (Real.log_nonneg ((one_le_div hT₀_pos).mpr hT.le)) hlog2_pos.le
  have hfl : (⌊Real.log (T / T₀) / Real.log 2⌋₊ : ℝ) ≤ Real.log x / Real.log 2 :=
    (Nat.floor_le hL_nn).trans (div_le_div_of_nonneg_right
      (Real.log_le_log (div_pos hT_pos hT₀_pos) ((div_le_self hT_pos.le hT₀).trans hTx))
      hlog2_pos.le)
  exact ((intervalIntegral_le_sum_dyadic hT₀_pos hT hf_nn hf_int).2 B hB hU).trans
    (mul_le_mul_of_nonneg_right (by linarith) hB)

end DyadicPartition

/-! ### Short-Interval Primes -/

section ShortIntervalPrimes

/-- Eventual existence of a prime in the closed short interval $[x - x^\theta, x]$ for all
sufficiently large real $x$. -/
def HasShortIntervalPrime (θ : ℝ) : Prop :=
  ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
    ∃ p : ℕ, Nat.Prime p ∧ x - x ^ θ ≤ (p : ℝ) ∧ (p : ℝ) ≤ x

/-- Characterization of `HasShortIntervalPrime` in terms of an explicit threshold $X_0 \ge 2$. -/
theorem hasShortIntervalPrime_iff (θ : ℝ) :
    HasShortIntervalPrime θ ↔
      ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
        ∃ p : ℕ, Nat.Prime p ∧ x - x ^ θ ≤ (p : ℝ) ∧ (p : ℝ) ≤ x :=
  Iff.rfl

/-- Constructor for `HasShortIntervalPrime` from an eventual `Filter.atTop` prime-existence
witness. -/
theorem hasShortIntervalPrime_of_eventually {θ : ℝ}
    (h : ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, Nat.Prime p ∧ x - x ^ θ ≤ (p : ℝ) ∧ (p : ℝ) ≤ x) :
    HasShortIntervalPrime θ := by
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp h
  exact (hasShortIntervalPrime_iff θ).mpr
    ⟨max X₀ 2, le_max_right _ _, fun x hx ↦ hX₀ x ((le_max_left _ _).trans hx)⟩

/-- Extract an eventual `Filter.atTop` prime-existence witness from `HasShortIntervalPrime`. -/
theorem HasShortIntervalPrime.eventually {θ : ℝ} (h : HasShortIntervalPrime θ) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, Nat.Prime p ∧ x - x ^ θ ≤ (p : ℝ) ∧ (p : ℝ) ≤ x := by
  obtain ⟨X₀, _, hprime⟩ := (hasShortIntervalPrime_iff θ).mp h
  exact eventually_atTop.mpr ⟨X₀, hprime⟩

/-- Filter characterization of `HasShortIntervalPrime`. -/
theorem hasShortIntervalPrime_iff_eventually (θ : ℝ) :
    HasShortIntervalPrime θ ↔
      ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, Nat.Prime p ∧ x - x ^ θ ≤ (p : ℝ) ∧ (p : ℝ) ≤ x :=
  ⟨HasShortIntervalPrime.eventually, hasShortIntervalPrime_of_eventually⟩

/-- Monotonicity of `HasShortIntervalPrime` in the exponent $\theta$: enlarging $\theta$ widens
the short interval $[x - x^\theta, x]$ for every $x \ge 1$. -/
theorem HasShortIntervalPrime.mono {θ₁ θ₂ : ℝ} (h : HasShortIntervalPrime θ₁) (hθ : θ₁ ≤ θ₂) :
    HasShortIntervalPrime θ₂ := by
  obtain ⟨X₀, hX₀, hprime⟩ := (hasShortIntervalPrime_iff θ₁).mp h
  refine (hasShortIntervalPrime_iff θ₂).mpr ⟨X₀, hX₀, fun x hx ↦ ?_⟩
  obtain ⟨p, hp, hlo, hhi⟩ := hprime x hx
  have hx1 : 1 ≤ x := by linarith
  have hpow : x ^ θ₁ ≤ x ^ θ₂ := Real.rpow_le_rpow_of_exponent_le hx1 hθ
  exact ⟨p, hp, by linarith, hhi⟩

/-- Unconditional (under standard Lean axioms) base case at $\theta = 1$: for every $x \ge 2$,
the interval $[x - x^1, x] = [0, x]$ contains the prime $2$. -/
theorem hasShortIntervalPrime_one : HasShortIntervalPrime 1 := by
  refine (hasShortIntervalPrime_iff 1).mpr ⟨2, le_rfl, fun x hx ↦ ?_⟩
  exact ⟨2, Nat.prime_two, by rw [Real.rpow_one, sub_self]; norm_num, hx⟩

/-- Unconditional (under standard Lean axioms) positive witness for `HasShortIntervalPrime`: every
$\theta \in (7 / 12, 1]$ satisfies `HasShortIntervalPrime θ`. -/
theorem hasShortIntervalPrime_of_seven_twelfths_lt {θ : ℝ} (hθ_lo : 7 / 12 < θ)
    (hθ_hi : θ ≤ 1) : HasShortIntervalPrime θ := by
  rcases eq_or_lt_of_le hθ_hi with rfl | hθ_lt
  · exact hasShortIntervalPrime_one
  · obtain ⟨X₀, hX₀, hprime⟩ := Nat.exists_prime_gt_and_le_add_rpow hθ_lo hθ_hi
    have hsub_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
    have hbound_x : ∀ᶠ x : ℝ in atTop, x ^ θ ≤ x / 2 := by
      filter_upwards [(tendsto_rpow_atTop hsub_pos).eventually_ge_atTop 2,
        eventually_ge_atTop (1 : ℝ)] with x hx hx1
      have hxpos : 0 < x := by linarith
      have hmul := mul_le_mul_of_nonneg_right hx (Real.rpow_pos_of_pos hxpos θ).le
      rw [← Real.rpow_add hxpos, sub_add_cancel, Real.rpow_one] at hmul
      linarith
    obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hbound_x
    refine (hasShortIntervalPrime_iff θ).mpr
      ⟨max (2 * X₀) X₁, le_trans (by linarith) (le_max_left _ _), fun x hx ↦ ?_⟩
    have hx_2X₀ : 2 * X₀ ≤ x := (le_max_left _ _).trans hx
    have hx_pow : x ^ θ ≤ x / 2 := hX₁ x ((le_max_right _ _).trans hx)
    set y : ℝ := x - x ^ θ
    have hy_ge : X₀ ≤ y := by dsimp only [y]; linarith
    have hy_pow_le : y ^ θ ≤ x ^ θ :=
      Real.rpow_le_rpow (by linarith)
        (by dsimp only [y]; linarith [Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < x) θ])
        (by linarith)
    obtain ⟨p, hp, hlo, hhi⟩ := hprime y hy_ge
    exact ⟨p, hp, hlo.le, hhi.trans (by dsimp only [y]; linarith)⟩

/-- Unconditional (under standard Lean axioms) positive witness for `HasShortIntervalPrime` for
every exponent $\theta > 7 / 12$, removing the upper restriction $\theta \le 1$ by monotonicity from
$\theta = 1$. -/
theorem hasShortIntervalPrime_of_lt {θ : ℝ} (hθ : 7 / 12 < θ) : HasShortIntervalPrime θ := by
  rcases le_or_gt θ 1 with hθ_le | hθ_gt
  · exact hasShortIntervalPrime_of_seven_twelfths_lt hθ hθ_le
  · exact hasShortIntervalPrime_one.mono hθ_gt.le

/-- Unconditional (under standard Lean axioms) negative witness: `HasShortIntervalPrime θ` fails for
$\theta \le 0$ via arbitrarily large prime-free factorial gaps. -/
theorem not_hasShortIntervalPrime_nonpos {θ : ℝ} (hθ : θ ≤ 0) : ¬ HasShortIntervalPrime θ := by
  intro h
  obtain ⟨X₀, _, hprime⟩ := (hasShortIntervalPrime_iff θ).mp h
  let m : ℕ := ⌈X₀⌉₊ + 3
  have hm3 : 3 ≤ m := by dsimp only [m]; omega
  let n : ℕ := m.factorial + 2
  have hfac : m ≤ m.factorial := Nat.self_le_factorial m
  have hn1_comp : ¬ Nat.Prime (n + 1) := by
    have hdvd : 3 ∣ n + 1 := by
      have heq3 : n + 1 = m.factorial + 3 := rfl
      rw [heq3]
      exact dvd_add (Nat.dvd_factorial (by decide) hm3) (dvd_refl 3)
    intro hp
    have hgt : 3 < n + 1 := by dsimp only [n]; omega
    exact (hp.eq_one_or_self_of_dvd 3 hdvd).elim (by decide) (by omega)
  let x : ℝ := (n : ℝ) + 1 + 1 / 2
  have hx_ge : X₀ ≤ x := by
    have h1 : X₀ ≤ (⌈X₀⌉₊ : ℝ) := Nat.le_ceil X₀
    have hmn : m + 2 ≤ n := by dsimp only [n]; omega
    have h2 : (⌈X₀⌉₊ : ℝ) + 5 ≤ (n : ℝ) := by
      exact_mod_cast (show ⌈X₀⌉₊ + 5 ≤ n by dsimp only [m] at hmn; omega)
    dsimp only [x]; linarith
  have hpow_le : x ^ θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hθ
  obtain ⟨p, hp, hlo, hhi⟩ := hprime x hx_ge
  have hp_gt : n < p := by
    by_contra hle
    have : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast (not_lt.mp hle)
    dsimp only [x] at hlo; linarith
  have hp_lt : p < n + 2 := by
    by_contra hge
    have : (n : ℝ) + 2 ≤ (p : ℝ) := by exact_mod_cast (not_lt.mp hge)
    dsimp only [x] at hhi; linarith
  exact hn1_comp ((by omega : p = n + 1) ▸ hp)

end ShortIntervalPrimes

end PaperLib.AnalyticNumberTheory
