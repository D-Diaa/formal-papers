/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Probability.Process.StoppingApproximation

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Function.ConditionalExpectation.WithDensity

/-!
# Dyadic Stopping-Time Approximations and Stopped Change of Measure

This module formalizes real-valued dyadic ceiling stopping-time approximations (including
monotonicity, grid refinement antitonicity, countable range, filtration stopping-time preservation,
and exact compatibility with `TauCeti.dyadicCeilTime` on nonnegative times), stopping-time
Radon–Nikodym change-of-measure relations with canonical `Measure.withDensity` bridges, and stopped
Kallianpur–Striebel Bayes conditional expectation formulas:

1. **Real-valued dyadic ceiling stopping-time approximations**:
   `ProbabilityTheory.dyadicStoppingApprox` rounds `τ : Ω → ℝ` upwards to the mesh `2⁻ᵏ` grid,
   satisfying the sublevel identity `ProbabilityTheory.dyadicStoppingApprox_le_iff`, sandwich bounds
   `ProbabilityTheory.le_dyadicStoppingApprox` and
   `ProbabilityTheory.dyadicStoppingApprox_lt_add_two_zpow_neg`, order preservation
   `ProbabilityTheory.dyadicStoppingApprox_mono` and
   `ProbabilityTheory.monotone_dyadicStoppingApprox`, grid-refinement decrease
   `ProbabilityTheory.antitone_dyadicStoppingApprox`, countable range
   `ProbabilityTheory.countable_range_dyadicStoppingApprox`, pointwise convergence
   `ProbabilityTheory.tendsto_dyadicStoppingApprox`, stopping-time preservation
   `ProbabilityTheory.isStoppingTime_dyadicStoppingApprox`, and exact `ℝ≥0` agreement with
   `TauCeti.dyadicCeilTime`
   (`ProbabilityTheory.coe_toNNReal_dyadicStoppingApprox_eq_dyadicCeilTime`).
2. **Stopping-time Radon–Nikodym change-of-measure relation and witnesses**:
   `ProbabilityTheory.HasStoppingTimeChangeOfMeasure` pairs sub-`σ`-algebra inverse-density
   integration and global forward-density integration on `mτ`-measurable events, bridged from
   `Measure.withDensity` via `ProbabilityTheory.trim_withDensity_ofReal_condExp` and
   `ProbabilityTheory.hasStoppingTimeChangeOfMeasure_of_withDensity`, with explicit four-point
   product witnesses (`ProbabilityTheory.fourPointUnifMeasure`,
   `ProbabilityTheory.fourPointTiltedMeasure`,
   `ProbabilityTheory.exists_fourPoint_hasStoppingTimeChangeOfMeasure`,
   `ProbabilityTheory.exists_nontrivial_hasStoppingTimeChangeOfMeasure`,
   `ProbabilityTheory.exists_not_hasStoppingTimeChangeOfMeasure`).
3. **Stopped Kallianpur–Striebel Bayes formulas**:
   `ProbabilityTheory.condExp_stoppingTime_eq_inv_mul_condExp` and
   `ProbabilityTheory.condExp_stoppingTime_eq_condExp_div` derive the stopped conditional
   expectation identities from `HasStoppingTimeChangeOfMeasure`, complemented by
   `ProbabilityTheory.condExp_withDensity_eq_inv_mul_of_ae_eq` and
   `ProbabilityTheory.condExp_withDensity_eq_condExp_div_of_ae_eq`, which transport global
   `Measure.withDensity` tilts directly via `MeasureTheory.condExp_withDensity` without requiring
   global strict positivity of the stopped conditional density.

## Main definitions

* `ProbabilityTheory.dyadicStoppingApprox`: dyadic ceiling approximation
  `τ_k(ω) = 2^(-k) ⌈2^k τ(ω)⌉` for `τ : Ω → ℝ`.
* `ProbabilityTheory.HasStoppingTimeChangeOfMeasure`: stopping-time Radon–Nikodym change-of-measure
  predicate pairing sub-`σ`-algebra inverse-density integration and global forward-density
  integration.
* `ProbabilityTheory.fourPointUnifMeasure`, `ProbabilityTheory.fourPointTiltedMeasure`: reference
  uniform and tilted probability measures on `Fin 2 × Fin 2` for explicit witnesses.

## Main results

* `ProbabilityTheory.dyadicStoppingApprox_le_iff`,
  `ProbabilityTheory.le_dyadicStoppingApprox`,
  `ProbabilityTheory.dyadicStoppingApprox_lt_add_two_zpow_neg`,
  `ProbabilityTheory.dyadicStoppingApprox_mono`,
  `ProbabilityTheory.monotone_dyadicStoppingApprox`,
  `ProbabilityTheory.antitone_dyadicStoppingApprox`,
  `ProbabilityTheory.countable_range_dyadicStoppingApprox`,
  `ProbabilityTheory.tendsto_dyadicStoppingApprox`,
  `ProbabilityTheory.measurable_dyadicStoppingApprox`,
  `ProbabilityTheory.isStoppingTime_dyadicStoppingApprox`,
  `ProbabilityTheory.dyadicStoppingApprox_of_nonneg`,
  `ProbabilityTheory.dyadicStoppingApprox_nonneg`,
  `ProbabilityTheory.dyadicStoppingApprox_coe_nnreal`,
  `ProbabilityTheory.coe_toNNReal_dyadicStoppingApprox_eq_dyadicCeilTime`: analytical, order,
  measurability, filtration, and `TauCeti.dyadicCeilTime` bridge properties of
  `dyadicStoppingApprox`.
* `ProbabilityTheory.trim_withDensity_ofReal_condExp`,
  `ProbabilityTheory.hasStoppingTimeChangeOfMeasure_of_withDensity`: canonical
  `Measure.withDensity` bridges to `HasStoppingTimeChangeOfMeasure`.
* `ProbabilityTheory.fourPointUnifMeasure_ne_fourPointTiltedMeasure`,
  `ProbabilityTheory.exists_fourPoint_hasStoppingTimeChangeOfMeasure`,
  `ProbabilityTheory.exists_nontrivial_hasStoppingTimeChangeOfMeasure`,
  `ProbabilityTheory.not_hasStoppingTimeChangeOfMeasure_self_const_two`,
  `ProbabilityTheory.exists_not_hasStoppingTimeChangeOfMeasure`: explicit four-point product
  examples and a counterexample.
* `ProbabilityTheory.condExp_stoppingTime_eq_inv_mul_condExp`,
  `ProbabilityTheory.condExp_stoppingTime_eq_condExp_div`,
  `ProbabilityTheory.condExp_withDensity_eq_inv_mul_of_ae_eq`,
  `ProbabilityTheory.condExp_withDensity_eq_condExp_div_of_ae_eq`: stopped Kallianpur–Striebel
  Bayes conditional expectation formulas.

## References

* Y. S. Chow and H. Robbins, *On optimal stopping rules*, Z. Wahrsch. Verw. Gebiete **2** (1963),
  33–49, `doi:10.1007/bf00535296`.
* B. I. Grigelionis and A. N. Shiryaev, *On Stefan's Problem and Optimal Stopping Rules for Markov
  Processes*, Theory Probab. Appl. **11** (1966), no. 4, 541–558, `doi:10.1137/1111060`.
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer, Berlin,
  1999, `doi:10.1007/978-3-662-06400-9`.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer,
  New York, 1998, `doi:10.1007/978-1-4612-0949-2`.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, Cham, 2021,
  `doi:10.1007/978-3-030-61871-1`.

## Tags

dyadic stopping time, stopping-time approximation, change of measure, Radon-Nikodym,
Kallianpur-Striebel, Bayes formula
-/

public section

namespace ProbabilityTheory

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

section DyadicStoppingApprox

variable {Ω : Type*}

private lemma two_zpow_neg_mul_pow (k : ℕ) : (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ k = 1 := by
  rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]

/-- Dyadic ceiling stopping-time approximation $\tau_k(\omega) := 2^{-k} \lceil 2^k \tau(\omega)
\rceil$ for $k \in \mathbb{N}$ and $\tau : \Omega \to \mathbb{R}$. -/
@[expose] noncomputable def dyadicStoppingApprox (k : ℕ) (τ : Ω → ℝ) (ω : Ω) : ℝ :=
  (2 : ℝ) ^ (-(k : ℤ)) * (⌈(2 : ℝ) ^ k * τ ω⌉ : ℝ)

/-- Function-level definition of `dyadicStoppingApprox`. -/
lemma dyadicStoppingApprox_def (k : ℕ) (τ : Ω → ℝ) :
    dyadicStoppingApprox k τ = fun ω ↦ (2 : ℝ) ^ (-(k : ℤ)) * (⌈(2 : ℝ) ^ k * τ ω⌉ : ℝ) := rfl

/-- Pointwise formula for `dyadicStoppingApprox`. -/
@[simp, grind =]
theorem dyadicStoppingApprox_apply (k : ℕ) (τ : Ω → ℝ) (ω : Ω) :
    dyadicStoppingApprox k τ ω = (2 : ℝ) ^ (-(k : ℤ)) * (⌈(2 : ℝ) ^ k * τ ω⌉ : ℝ) := rfl

/-- Exact sublevel-set characterization of `dyadicStoppingApprox`:
$\tau_k(\omega) \le t \iff \tau(\omega) \le 2^{-k} \lfloor 2^k t \rfloor$. -/
theorem dyadicStoppingApprox_le_iff (k : ℕ) (τ : Ω → ℝ) (ω : Ω) (t : ℝ) :
    dyadicStoppingApprox k τ ω ≤ t ↔ τ ω ≤ (2 : ℝ) ^ (-(k : ℤ)) * (⌊(2 : ℝ) ^ k * t⌋ : ℝ) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2zpos : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
  have h_inv_r : (2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℤ)) = 1 :=
    (mul_comm _ _).trans (two_zpow_neg_mul_pow k)
  rw [dyadicStoppingApprox_apply, ← mul_le_mul_iff_right₀ h2pos, ← mul_assoc, h_inv_r, one_mul,
    ← Int.le_floor, Int.ceil_le, ← mul_le_mul_iff_right₀ h2zpos, ← mul_assoc,
    two_zpow_neg_mul_pow, one_mul]

/-- Lower sandwich bound for the dyadic stopping-time approximation: $\tau(\omega) \le
\tau_k(\omega)$. -/
theorem le_dyadicStoppingApprox (k : ℕ) (τ : Ω → ℝ) (ω : Ω) :
    τ ω ≤ dyadicStoppingApprox k τ ω := by
  rw [dyadicStoppingApprox_apply]
  calc τ ω
    _ = (2 : ℝ) ^ (-(k : ℤ)) * ((2 : ℝ) ^ k * τ ω) := by
      rw [← mul_assoc, two_zpow_neg_mul_pow, one_mul]
    _ ≤ (2 : ℝ) ^ (-(k : ℤ)) * (⌈(2 : ℝ) ^ k * τ ω⌉ : ℝ) :=
      mul_le_mul_of_nonneg_left (Int.le_ceil _) (by positivity)

/-- Strict upper sandwich bound for the dyadic stopping-time approximation:
$\tau_k(\omega) < \tau(\omega) + 2^{-k}$. -/
theorem dyadicStoppingApprox_lt_add_two_zpow_neg (k : ℕ) (τ : Ω → ℝ) (ω : Ω) :
    dyadicStoppingApprox k τ ω < τ ω + (2 : ℝ) ^ (-(k : ℤ)) := by
  rw [dyadicStoppingApprox_apply]
  calc (2 : ℝ) ^ (-(k : ℤ)) * (⌈(2 : ℝ) ^ k * τ ω⌉ : ℝ)
    _ < (2 : ℝ) ^ (-(k : ℤ)) * ((2 : ℝ) ^ k * τ ω + 1) :=
      mul_lt_mul_of_pos_left (Int.ceil_lt_add_one _) (by positivity)
    _ = τ ω + (2 : ℝ) ^ (-(k : ℤ)) := by
      rw [mul_add, ← mul_assoc, two_zpow_neg_mul_pow, one_mul, mul_one]

/-- Non-strict upper sandwich bound for the dyadic stopping-time approximation:
$\tau_k(\omega) \le \tau(\omega) + 2^{-k}$. -/
theorem dyadicStoppingApprox_le_add_two_zpow_neg (k : ℕ) (τ : Ω → ℝ) (ω : Ω) :
    dyadicStoppingApprox k τ ω ≤ τ ω + (2 : ℝ) ^ (-(k : ℤ)) :=
  (dyadicStoppingApprox_lt_add_two_zpow_neg k τ ω).le

/-- Pointwise monotonicity of `dyadicStoppingApprox`: for any $k \in \mathbb{N}$, random times
$\tau_1, \tau_2 : \Omega \to \mathbb{R}$, and sample point $\omega \in \Omega$, if
$\tau_1(\omega) \le \tau_2(\omega)$, then
`dyadicStoppingApprox k τ₁ ω ≤ dyadicStoppingApprox k τ₂ ω`. -/
@[gcongr only]
theorem dyadicStoppingApprox_mono (k : ℕ) {τ₁ τ₂ : Ω → ℝ} {ω : Ω} (h : τ₁ ω ≤ τ₂ ω) :
    dyadicStoppingApprox k τ₁ ω ≤ dyadicStoppingApprox k τ₂ ω := by
  rw [dyadicStoppingApprox_apply, dyadicStoppingApprox_apply]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Int.cast_le.mpr (Int.ceil_mono (mul_le_mul_of_nonneg_left h (by positivity)))

/-- Monotonicity of `dyadicStoppingApprox k` in the random time $\tau$. -/
theorem monotone_dyadicStoppingApprox (k : ℕ) :
    Monotone (dyadicStoppingApprox k : (Ω → ℝ) → Ω → ℝ) :=
  fun _ _ h ω ↦ dyadicStoppingApprox_mono k (h ω)

/-- Refining the dyadic mesh decreases `dyadicStoppingApprox`: $k \mapsto \tau_k(\omega)$ is
antitone on $\mathbb{N}$. -/
theorem antitone_dyadicStoppingApprox (τ : Ω → ℝ) (ω : Ω) :
    Antitone (fun k ↦ dyadicStoppingApprox k τ ω) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [dyadicStoppingApprox_apply, dyadicStoppingApprox_apply]
  let m : ℤ := ⌈(2 : ℝ) ^ k * τ ω⌉
  have hm : (2 : ℝ) ^ (k + 1) * τ ω ≤ ((2 * m : ℤ) : ℝ) := by
    rw [pow_succ', mul_assoc, Int.cast_mul, Int.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (Int.le_ceil _) (by positivity)
  have hceil : (⌈(2 : ℝ) ^ (k + 1) * τ ω⌉ : ℝ) ≤ 2 * (m : ℝ) := by
    exact_mod_cast Int.ceil_le.mpr hm
  have hpow : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * 2 = (2 : ℝ) ^ (-(k : ℤ)) := by
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ h2, zpow_neg_one, mul_assoc,
      inv_mul_cancel₀ h2, mul_one]
  calc (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * (⌈(2 : ℝ) ^ (k + 1) * τ ω⌉ : ℝ)
    _ ≤ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * (2 * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hceil (by positivity)
    _ = (2 : ℝ) ^ (-(k : ℤ)) * (m : ℝ) := by rw [← mul_assoc, hpow]

/-- Every dyadic stopping-time approximation has countable range in $\mathbb{R}$. -/
theorem countable_range_dyadicStoppingApprox (k : ℕ) (τ : Ω → ℝ) :
    (Set.range (dyadicStoppingApprox k τ)).Countable := by
  refine (Set.countable_range (fun m : ℤ ↦ (2 : ℝ) ^ (-(k : ℤ)) * (m : ℝ))).mono ?_
  rintro _ ⟨ω, rfl⟩
  exact ⟨⌈(2 : ℝ) ^ k * τ ω⌉, rfl⟩

/-- Pointwise convergence of the dyadic stopping-time approximation: $\tau_k(\omega) \to
\tau(\omega)$ as $k \to \infty$. -/
theorem tendsto_dyadicStoppingApprox (τ : Ω → ℝ) (ω : Ω) :
    Tendsto (fun k ↦ dyadicStoppingApprox k τ ω) atTop (𝓝 (τ ω)) := by
  have h_zpow : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ))) atTop (𝓝 0) := by
    have h_eq : (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ))) = fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k) :=
      funext fun k ↦ by rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [h_eq]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add h_zpow) (fun k ↦ le_dyadicStoppingApprox k τ ω)
    (fun k ↦ dyadicStoppingApprox_le_add_two_zpow_neg k τ ω)

/-- Measurability of `dyadicStoppingApprox k τ` when $\tau : \Omega \to \mathbb{R}$ is
measurable. -/
@[fun_prop]
theorem measurable_dyadicStoppingApprox [MeasurableSpace Ω] (k : ℕ) {τ : Ω → ℝ}
    (hτ : Measurable τ) : Measurable (dyadicStoppingApprox k τ) :=
  measurable_const.mul ((Measurable.of_discrete (f := Int.cast (R := ℝ))).comp
    (Int.measurable_ceil.comp (measurable_const.mul hτ)))

/-- Stopping-time preservation of `dyadicStoppingApprox`: if $\tau : \Omega \to \mathbb{R}$ is an
$\mathcal{F}$-stopping time, then $\tau_k = 2^{-k}\lceil 2^k \tau \rceil$ is also an
$\mathcal{F}$-stopping time for every $k \in \mathbb{N}$. -/
theorem isStoppingTime_dyadicStoppingApprox [m0 : MeasurableSpace Ω] {ℱ : Filtration ℝ m0}
    {τ : Ω → ℝ} (k : ℕ) (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ))) :
    IsStoppingTime ℱ (fun ω ↦ (dyadicStoppingApprox k τ ω : WithTop ℝ)) := by
  intro t
  let s : ℝ := (2 : ℝ) ^ (-(k : ℤ)) * (⌊(2 : ℝ) ^ k * t⌋ : ℝ)
  have hs_le : s ≤ t := by
    calc s ≤ (2 : ℝ) ^ (-(k : ℤ)) * ((2 : ℝ) ^ k * t) :=
          mul_le_mul_of_nonneg_left (Int.floor_le _) (by positivity)
      _ = t := by rw [← mul_assoc, two_zpow_neg_mul_pow, one_mul]
  have hset : {ω | (dyadicStoppingApprox k τ ω : WithTop ℝ) ≤ (t : WithTop ℝ)} =
      {ω | (τ ω : WithTop ℝ) ≤ (s : WithTop ℝ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe, dyadicStoppingApprox_le_iff]
    rfl
  rw [hset]
  exact ℱ.mono hs_le _ (hτ s)

/-- Natural-number ceiling representation of `dyadicStoppingApprox` at a nonnegative value
$0 \le \tau(\omega)$: $\tau_k(\omega) = 2^{-k} \lceil 2^k \tau(\omega) \rceil_+$. -/
theorem dyadicStoppingApprox_of_nonneg (k : ℕ) {τ : Ω → ℝ} {ω : Ω} (hτ : 0 ≤ τ ω) :
    dyadicStoppingApprox k τ ω = (2 : ℝ) ^ (-(k : ℤ)) * (⌈(2 : ℝ) ^ k * τ ω⌉₊ : ℝ) := by
  rw [dyadicStoppingApprox_apply]
  congr 1
  have hx : 0 ≤ (2 : ℝ) ^ k * τ ω := mul_nonneg (by positivity) hτ
  have h_eq : ⌈(2 : ℝ) ^ k * τ ω⌉ = (⌈(2 : ℝ) ^ k * τ ω⌉₊ : ℤ) := by
    refine le_antisymm (Int.ceil_le.mpr (by exact_mod_cast Nat.le_ceil _)) ?_
    let m : ℕ := ⌈(2 : ℝ) ^ k * τ ω⌉.toNat
    have hm_eq : (m : ℤ) = ⌈(2 : ℝ) ^ k * τ ω⌉ := Int.toNat_of_nonneg (Int.ceil_nonneg hx)
    rw [← hm_eq]
    refine Int.ofNat_le.mpr (Nat.ceil_le.mpr ?_)
    have hc : (2 : ℝ) ^ k * τ ω ≤ (⌈(2 : ℝ) ^ k * τ ω⌉ : ℝ) := Int.le_ceil _
    rwa [← hm_eq, Int.cast_natCast] at hc
  exact_mod_cast h_eq

/-- Nonnegativity of `dyadicStoppingApprox`: if $0 \le \tau(\omega)$, then
$0 \le \tau_k(\omega)$. -/
theorem dyadicStoppingApprox_nonneg (k : ℕ) {τ : Ω → ℝ} {ω : Ω} (hτ : 0 ≤ τ ω) :
    0 ≤ dyadicStoppingApprox k τ ω :=
  hτ.trans (le_dyadicStoppingApprox k τ ω)

/-- On nonnegative random times $\tau : \Omega \to \mathbb{R}_{\ge 0}$, `dyadicStoppingApprox`
agrees with the nonnegative dyadic ceiling quotient $\lceil \tau(\omega) 2^k \rceil_+ / 2^k$. -/
theorem dyadicStoppingApprox_coe_nnreal (k : ℕ) (τ : Ω → ℝ≥0) (ω : Ω) :
    dyadicStoppingApprox k (fun ω ↦ (τ ω : ℝ)) ω = ((⌈τ ω * 2 ^ k⌉₊ : ℝ≥0) / 2 ^ k : ℝ) := by
  rw [dyadicStoppingApprox_of_nonneg k (τ := fun ω ↦ (τ ω : ℝ)) (NNReal.coe_nonneg (τ ω))]
  have hceil : ⌈(2 : ℝ) ^ k * (τ ω : ℝ)⌉₊ = ⌈τ ω * 2 ^ k⌉₊ := by
    have hmul : (2 : ℝ) ^ k * (τ ω : ℝ) = ((τ ω * 2 ^ k : ℝ≥0) : ℝ) := by
      push_cast
      ring
    rw [hmul]
    exact le_antisymm (Nat.ceil_le.mpr (by exact_mod_cast Nat.le_ceil _))
      (Nat.ceil_le.mpr (by exact_mod_cast Nat.le_ceil ((τ ω * 2 ^ k : ℝ≥0) : ℝ)))
  rw [hceil, zpow_neg, zpow_natCast, NNReal.coe_natCast, div_eq_inv_mul]

/-- Bridge between `dyadicStoppingApprox` and `TauCeti.dyadicCeilTime`: for any nonnegative random
time $\tau : \Omega \to \mathbb{R}_{\ge 0}$, converting `dyadicStoppingApprox` to
`WithTop ℝ≥0` via `Real.toNNReal` recovers `TauCeti.dyadicCeilTime k (τ ω)`. -/
theorem coe_toNNReal_dyadicStoppingApprox_eq_dyadicCeilTime (k : ℕ) (τ : Ω → ℝ≥0) (ω : Ω) :
    ((Real.toNNReal (dyadicStoppingApprox k (fun ω ↦ (τ ω : ℝ)) ω) : ℝ≥0) : WithTop ℝ≥0) =
      TauCeti.dyadicCeilTime k (τ ω) := by
  have hcoe : (((⌈τ ω * 2 ^ k⌉₊ : ℝ≥0) / 2 ^ k : ℝ≥0) : ℝ) =
      ((⌈τ ω * 2 ^ k⌉₊ : ℝ≥0) / 2 ^ k : ℝ) := by
    simp
  rw [dyadicStoppingApprox_coe_nnreal, ← hcoe, Real.toNNReal_coe, TauCeti.dyadicCeilTime_coe]

end DyadicStoppingApprox

section StoppedChangeOfMeasure

variable {Ω : Type*}

/-- Stopping-time Radon–Nikodym change-of-measure relation on a sub-$\sigma$-algebra
$\mathcal{F}_\tau \le \mathcal{F}$ between a reference measure $\widehat{\mathbb{P}}$ and a
tilted measure $\mathbb{P}$ with stopped densities $M_\tau$ and $M_{\tau+t}$. -/
@[expose] def HasStoppingTimeChangeOfMeasure (mτ : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P_hat P : Measure Ω) (M_τ M_τt : Ω → ℝ) : Prop :=
  (∀ A, MeasurableSet[mτ] A → ∀ Y : Ω → ℝ, StronglyMeasurable[mτ] Y →
    Integrable Y P_hat → ∫ ω in A, (M_τ ω)⁻¹ * Y ω ∂P = ∫ ω in A, Y ω ∂P_hat) ∧
  (∀ A, MeasurableSet[mτ] A → ∀ Z : Ω → ℝ, Integrable Z P →
    Integrable (fun ω ↦ M_τt ω * Z ω) P_hat →
    ∫ ω in A, Z ω ∂P = ∫ ω in A, M_τt ω * Z ω ∂P_hat)

/-- Propositional unfolding of `HasStoppingTimeChangeOfMeasure`. -/
lemma hasStoppingTimeChangeOfMeasure_def (mτ : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P_hat P : Measure Ω) (M_τ M_τt : Ω → ℝ) :
    HasStoppingTimeChangeOfMeasure mτ P_hat P M_τ M_τt =
      ((∀ A, MeasurableSet[mτ] A → ∀ Y : Ω → ℝ, StronglyMeasurable[mτ] Y →
        Integrable Y P_hat → ∫ ω in A, (M_τ ω)⁻¹ * Y ω ∂P = ∫ ω in A, Y ω ∂P_hat) ∧
      (∀ A, MeasurableSet[mτ] A → ∀ Z : Ω → ℝ, Integrable Z P →
        Integrable (fun ω ↦ M_τt ω * Z ω) P_hat →
        ∫ ω in A, Z ω ∂P = ∫ ω in A, M_τt ω * Z ω ∂P_hat)) := rfl

/-- Logical characterization of `HasStoppingTimeChangeOfMeasure`. -/
theorem hasStoppingTimeChangeOfMeasure_iff (mτ : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P_hat P : Measure Ω) (M_τ M_τt : Ω → ℝ) :
    HasStoppingTimeChangeOfMeasure mτ P_hat P M_τ M_τt ↔
      (∀ A, MeasurableSet[mτ] A → ∀ Y : Ω → ℝ, StronglyMeasurable[mτ] Y →
        Integrable Y P_hat → ∫ ω in A, (M_τ ω)⁻¹ * Y ω ∂P = ∫ ω in A, Y ω ∂P_hat) ∧
      (∀ A, MeasurableSet[mτ] A → ∀ Z : Ω → ℝ, Integrable Z P →
        Integrable (fun ω ↦ M_τt ω * Z ω) P_hat →
        ∫ ω in A, Z ω ∂P = ∫ ω in A, M_τt ω * Z ω ∂P_hat) := Iff.rfl

/-- Trimming a measure tilted by a nonnegative integrable density $M_{\tau+t}$ to a
sub-$\sigma$-algebra $m_\tau \le m_0$ yields the trimmed reference measure tilted by any
nonnegative $m_\tau$-strongly measurable conditional expectation $M_\tau =^{\mathrm{a.e.}}
\widehat{\mathbb{P}}[M_{\tau+t} \mid m_\tau]$. -/
theorem trim_withDensity_ofReal_condExp {mτ : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    (hmτ : mτ ≤ m0) {P_hat : Measure Ω} [SigmaFinite (P_hat.trim hmτ)] {M_τ M_τt : Ω → ℝ}
    (hMτ_meas : StronglyMeasurable[mτ] M_τ) (hMτ_nn : ∀ ω, 0 ≤ M_τ ω)
    (hMτt_nn : ∀ ω, 0 ≤ M_τt ω) (hMτt_int : Integrable M_τt P_hat)
    (h_mart : P_hat[M_τt | mτ] =ᵐ[P_hat] M_τ) :
    (P_hat.withDensity fun ω ↦ ENNReal.ofReal (M_τt ω)).trim hmτ =
      (P_hat.trim hmτ).withDensity fun ω ↦ ENNReal.ofReal (M_τ ω) := by
  refine @Measure.ext Ω mτ _ _ fun A hA ↦ ?_
  have h_ofR_meas : Measurable[mτ] (fun ω ↦ ENNReal.ofReal (M_τ ω)) :=
    ENNReal.measurable_ofReal.comp hMτ_meas.measurable
  rw [trim_measurableSet_eq hmτ hA, withDensity_apply _ (hmτ A hA),
    @withDensity_apply Ω mτ _ _ _ hA, setLIntegral_trim hmτ h_ofR_meas hA]
  have hMτ_int : Integrable M_τ P_hat := integrable_condExp.congr h_mart
  rw [← ofReal_integral_eq_lintegral_ofReal hMτt_int.integrableOn
      (Eventually.of_forall fun ω ↦ hMτt_nn ω),
    ← ofReal_integral_eq_lintegral_ofReal hMτ_int.integrableOn
      (Eventually.of_forall fun ω ↦ hMτ_nn ω)]
  congr 1
  exact (setIntegral_condExp hmτ hMτt_int hA).symm.trans (setIntegral_congr_ae (hmτ A hA)
    (h_mart.mono fun _ h _ ↦ h))

/-- Canonical `Measure.withDensity` bridge to `HasStoppingTimeChangeOfMeasure`: if
$\mathbb{P} = \widehat{\mathbb{P}}.\mathrm{withDensity}(M_{\tau+t})$ for a nonnegative measurable
integrable density $M_{\tau+t}$ whose conditional expectation on $m_\tau \le m_0$ agrees almost
everywhere with a strictly positive $m_\tau$-strongly measurable density $M_\tau$, then
$(\widehat{\mathbb{P}}, \mathbb{P}, M_\tau, M_{\tau+t})$ satisfies
`HasStoppingTimeChangeOfMeasure`. -/
theorem hasStoppingTimeChangeOfMeasure_of_withDensity {mτ : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] (hmτ : mτ ≤ m0) {P_hat : Measure Ω} [SigmaFinite (P_hat.trim hmτ)]
    {M_τ M_τt : Ω → ℝ} (hMτ_meas : StronglyMeasurable[mτ] M_τ) (hMτ_pos : ∀ ω, 0 < M_τ ω)
    (hMτt_meas : Measurable M_τt) (hMτt_nn : ∀ ω, 0 ≤ M_τt ω) (hMτt_int : Integrable M_τt P_hat)
    (h_mart : P_hat[M_τt | mτ] =ᵐ[P_hat] M_τ) :
    HasStoppingTimeChangeOfMeasure mτ P_hat (P_hat.withDensity fun ω ↦ ENNReal.ofReal (M_τt ω))
      M_τ M_τt := by
  have hP_τ := trim_withDensity_ofReal_condExp hmτ hMτ_meas (fun ω ↦ (hMτ_pos ω).le) hMτt_nn
    hMτt_int h_mart
  refine ⟨fun A hA Y hY_meas _ ↦ ?_, fun A hA Z _ _ ↦ ?_⟩
  · have hfτ_meas : Measurable[mτ] (fun ω ↦ Real.toNNReal (M_τ ω)) :=
      @Measurable.real_toNNReal Ω mτ _ hMτ_meas.measurable
    have h_fn_meas : StronglyMeasurable[mτ] (fun ω ↦ (M_τ ω)⁻¹ * Y ω) :=
      hMτ_meas.measurable.inv.stronglyMeasurable.mul hY_meas
    rw [setIntegral_trim hmτ h_fn_meas hA, setIntegral_trim hmτ hY_meas hA, hP_τ]
    have hfτ_eq : (fun ω ↦ ENNReal.ofReal (M_τ ω)) =
        fun ω ↦ ((Real.toNNReal (M_τ ω) : ℝ≥0) : ℝ≥0∞) := rfl
    rw [hfτ_eq, @setIntegral_withDensity_eq_setIntegral_smul Ω ℝ mτ (P_hat.trim hmτ) _ _
      _ hfτ_meas _ A hA]
    congr with ω
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hMτ_pos ω).le,
      ← mul_assoc, mul_inv_cancel₀ (hMτ_pos ω).ne', one_mul]
  · have hf_eq : (fun ω ↦ ENNReal.ofReal (M_τt ω)) =
        fun ω ↦ ((Real.toNNReal (M_τt ω) : ℝ≥0) : ℝ≥0∞) := rfl
    rw [hf_eq, setIntegral_withDensity_eq_setIntegral_smul hMτt_meas.real_toNNReal _ (hmτ A hA)]
    congr with ω
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hMτt_nn ω)]

/-- Reference uniform four-point measure on `Fin 2 × Fin 2` for change-of-measure witnesses. -/
@[expose] noncomputable def fourPointUnifMeasure : Measure (Fin 2 × Fin 2) :=
  ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (1, 1) +
    ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (1, 0) +
    ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (0, 1) +
    ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (0, 0)

/-- Explicit atomic decomposition of `fourPointUnifMeasure`. -/
lemma fourPointUnifMeasure_def :
    fourPointUnifMeasure = ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (1, 1) +
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (1, 0) +
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (0, 1) +
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (0, 0) := rfl

/-- Tilted four-point measure on `Fin 2 × Fin 2` with weights $(1/16, 3/16, 5/16, 7/16)$. -/
@[expose] noncomputable def fourPointTiltedMeasure : Measure (Fin 2 × Fin 2) :=
  ((1 / 16 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (1, 1) +
    ((3 / 16 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (1, 0) +
    ((5 / 16 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (0, 1) +
    ((7 / 16 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (0, 0)

/-- Explicit atomic decomposition of `fourPointTiltedMeasure`. -/
lemma fourPointTiltedMeasure_def :
    fourPointTiltedMeasure = ((1 / 16 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (1, 1) +
      ((3 / 16 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (1, 0) +
      ((5 / 16 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (0, 1) +
      ((7 / 16 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (0, 0) := rfl

/-- `fourPointUnifMeasure` is a probability measure on `Fin 2 × Fin 2`. -/
scoped instance isProbabilityMeasure_fourPointUnifMeasure :
    IsProbabilityMeasure fourPointUnifMeasure := ⟨by
  simp only [fourPointUnifMeasure_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  exact_mod_cast (by norm_num : (1 / 4 : ℝ≥0) + 1 / 4 + 1 / 4 + 1 / 4 = 1)⟩

/-- `fourPointTiltedMeasure` is a probability measure on `Fin 2 × Fin 2`. -/
scoped instance isProbabilityMeasure_fourPointTiltedMeasure :
    IsProbabilityMeasure fourPointTiltedMeasure := ⟨by
  simp only [fourPointTiltedMeasure_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  exact_mod_cast (by norm_num : (1 / 16 : ℝ≥0) + 3 / 16 + 5 / 16 + 7 / 16 = 1)⟩

/-- Distinctness of the uniform and tilted four-point probability measures on `Fin 2 × Fin 2`. -/
theorem fourPointUnifMeasure_ne_fourPointTiltedMeasure :
    fourPointUnifMeasure ≠ fourPointTiltedMeasure := fun h ↦ by
  have h1 := congr_arg (fun μ : Measure (Fin 2 × Fin 2) ↦ μ.real {(1, 1)}) h
  simp only [fourPointUnifMeasure_def, fourPointTiltedMeasure_def, Measure.real, FunLike.coe_add,
    FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ (MeasurableSet.singleton _), Set.indicator_of_mem (mem_singleton _),
    Set.indicator_of_notMem (by simp : ((1 : Fin 2), (0 : Fin 2)) ∉ ({(1, 1)} : Set _)),
    Set.indicator_of_notMem (by simp : ((0 : Fin 2), (1 : Fin 2)) ∉ ({(1, 1)} : Set _)),
    Set.indicator_of_notMem (by simp : ((0 : Fin 2), (0 : Fin 2)) ∉ ({(1, 1)} : Set _)),
    Pi.one_apply, smul_eq_mul, mul_one, mul_zero, add_zero, ENNReal.coe_toReal,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h1
  norm_num at h1

/-- Concrete four-point product witness on `Fin 2 × Fin 2`: the first-coordinate pullback
$\sigma$-algebra `MeasurableSpace.comap Prod.fst inferInstance` is strictly coarser than the
discrete product $\sigma$-algebra, and there exist stopped densities $M_\tau, M_{\tau+t} :
\mathrm{Fin}\ 2 \times \mathrm{Fin}\ 2 \to \mathbb{R}$ with $M_\tau \ne 1$ and $M_\tau \ne
M_{\tau+t}$ satisfying `HasStoppingTimeChangeOfMeasure` between `fourPointUnifMeasure` and
`fourPointTiltedMeasure`. -/
theorem exists_fourPoint_hasStoppingTimeChangeOfMeasure :
    MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace (Fin 2)) <
        (inferInstance : MeasurableSpace (Fin 2 × Fin 2)) ∧
      ∃ M_τ M_τt : Fin 2 × Fin 2 → ℝ,
        M_τ ≠ 1 ∧ M_τ ≠ M_τt ∧
          HasStoppingTimeChangeOfMeasure
            (MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace (Fin 2)))
            fourPointUnifMeasure fourPointTiltedMeasure M_τ M_τt := by
  let M_τ : Fin 2 × Fin 2 → ℝ := fun ω ↦ if ω.1 = 1 then 1 / 2 else 3 / 2
  let M_τt : Fin 2 × Fin 2 → ℝ := fun ω ↦
    if ω.1 = 1 then (if ω.2 = 1 then 1 / 4 else 3 / 4) else (if ω.2 = 1 then 5 / 4 else 7 / 4)
  have h_int : ∀ (μ : Measure (Fin 2 × Fin 2)) [IsFiniteMeasure μ] (S : Set (Fin 2))
      (f : Fin 2 × Fin 2 → ℝ), ∫ ω in Prod.fst ⁻¹' S, f ω ∂μ =
        ∑ ω : Fin 2 × Fin 2, (μ.restrict (Prod.fst ⁻¹' S)).real {ω} * f ω := fun μ _ S f ↦ by
    simpa only [smul_eq_mul] using
      integral_fintype (μ := μ.restrict (Prod.fst ⁻¹' S)) (Integrable.of_finite (f := f))
  -- Step 1: Show that `comap Prod.fst` is strictly coarser than the discrete product σ-algebra.
  have hlt : MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace (Fin 2)) <
      (inferInstance : MeasurableSpace (Fin 2 × Fin 2)) :=
    lt_of_le_of_ne measurable_fst.comap_le fun h ↦ by
      have hm : MeasurableSet[MeasurableSpace.comap Prod.fst
          (inferInstance : MeasurableSpace (Fin 2))] ({(1, 1)} : Set (Fin 2 × Fin 2)) :=
        h.symm ▸ MeasurableSet.singleton ((1 : Fin 2), (1 : Fin 2))
      rcases hm with ⟨S, -, hS⟩
      have ht : (1 : Fin 2) ∈ S := (Set.ext_iff.mp hS (1, 1)).mpr rfl
      have hf := (Set.ext_iff.mp hS (1, 0)).mp ht
      simp at hf
  refine ⟨hlt, M_τ, M_τt,
    fun h ↦ by have := congr_fun h (1, 1); dsimp [M_τ] at this; norm_num at this,
    fun h ↦ by have := congr_fun h (1, 1); dsimp [M_τ, M_τt] at this; norm_num at this,
    fun A hA Y hY _ ↦ ?_, fun A hA Z _ _ ↦ ?_⟩
  -- Step 2: Verify the sub-σ-algebra inverse-density identity for `Prod.fst`-measurable `Y`.
  · rcases hA with ⟨S, -, rfl⟩
    have hY_eq : ∀ b : Fin 2, Y (b, 0) = Y (b, 1) := fun b ↦ by
      rcases hY.measurable (measurableSet_singleton (Y (b, 1))) with ⟨T, -, hT⟩
      exact (Set.ext_iff.mp hT (b, 0)).mp ((Set.ext_iff.mp hT (b, 1)).mpr rfl)
    rw [h_int fourPointTiltedMeasure S, h_int fourPointUnifMeasure S]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, hY_eq, M_τ, fourPointTiltedMeasure_def,
      fourPointUnifMeasure_def, Measure.real, Measure.restrict_apply (MeasurableSet.singleton _)]
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S <;> simp [h0, h1] <;> ring
  -- Step 3: Verify the forward-density identity on `Prod.fst`-measurable events.
  · rcases hA with ⟨S, -, rfl⟩
    rw [h_int fourPointTiltedMeasure S, h_int fourPointUnifMeasure S]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, M_τt, fourPointTiltedMeasure_def,
      fourPointUnifMeasure_def, Measure.real, Measure.restrict_apply (MeasurableSet.singleton _)]
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S <;> simp [h0, h1] <;> ring

/-- On a nontrivial product space equipped with a strict sub-$\sigma$-algebra
$\mathcal{F}_\tau < \mathcal{F}$, there exist distinct probability measures $\widehat{\mathbb{P}}
\ne \mathbb{P}$ and non-unit distinct stopped densities $M_\tau \ne 1$, $M_\tau \ne M_{\tau+t}$
satisfying a stopping-time change of measure. -/
theorem exists_nontrivial_hasStoppingTimeChangeOfMeasure :
    ∃ (X : Type) (mτ m0 : MeasurableSpace X) (P_hat P : Measure X) (M_τ M_τt : X → ℝ),
      Nontrivial X ∧ mτ < m0 ∧ IsProbabilityMeasure P_hat ∧ IsProbabilityMeasure P ∧
        P_hat ≠ P ∧ M_τ ≠ 1 ∧ M_τ ≠ M_τt ∧
        HasStoppingTimeChangeOfMeasure mτ P_hat P M_τ M_τt := by
  obtain ⟨hlt, M_τ, M_τt, hM1, hMne, hcom⟩ := exists_fourPoint_hasStoppingTimeChangeOfMeasure
  exact ⟨Fin 2 × Fin 2, MeasurableSpace.comap Prod.fst inferInstance, inferInstance,
    fourPointUnifMeasure, fourPointTiltedMeasure, M_τ, M_τt, inferInstance, hlt, inferInstance,
    inferInstance, fourPointUnifMeasure_ne_fourPointTiltedMeasure, hM1, hMne, hcom⟩

/-- No probability measure $\mathbb{P}$ on a measurable space $\Omega$ paired with itself and
constant stopped density $M_\tau \equiv 2$ satisfies `HasStoppingTimeChangeOfMeasure` on any
$\sigma$-algebra $m_\tau$. -/
theorem not_hasStoppingTimeChangeOfMeasure_self_const_two (mτ : MeasurableSpace Ω)
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (M_τt : Ω → ℝ) :
    ¬ HasStoppingTimeChangeOfMeasure mτ P P (Function.const Ω 2) M_τt := by
  intro h
  have h1 := h.1 univ (MeasurableSet.univ : MeasurableSet[mτ] univ) (Function.const Ω 1)
    (stronglyMeasurable_const : StronglyMeasurable[mτ] (Function.const Ω (1 : ℝ)))
    (integrable_const 1)
  have hu : ∫ ω in (univ : Set Ω), Function.const Ω (1 : ℝ) ω ∂P = 1 := by simp
  have hh : ∫ ω in (univ : Set Ω), (Function.const Ω (2 : ℝ) ω)⁻¹ *
      Function.const Ω (1 : ℝ) ω ∂P = (2 : ℝ)⁻¹ := by simp
  linarith

/-- There exists a nontrivial measurable space with a probability measure paired with itself and
constant density $M_\tau \equiv 2$ that does not satisfy a stopping-time change of measure. -/
theorem exists_not_hasStoppingTimeChangeOfMeasure :
    ∃ (X : Type) (m0 : MeasurableSpace X) (P : Measure X),
      Nontrivial X ∧ IsProbabilityMeasure P ∧
        ¬ HasStoppingTimeChangeOfMeasure m0 P P (Function.const X 2) (Function.const X 1) :=
  ⟨ℝ, inferInstance, Measure.dirac 0, inferInstance, inferInstance,
    not_hasStoppingTimeChangeOfMeasure_self_const_two inferInstance (Measure.dirac 0)
      (Function.const ℝ 1)⟩

end StoppedChangeOfMeasure

section StoppedBayesFormula

variable {Ω : Type*}

/-- Stopping-time Kallianpur–Striebel Bayes conditional expectation formula: if
$(\widehat{\mathbb{P}}, \mathbb{P}, M_\tau, M_{\tau+t})$ satisfies a stopping-time change of
measure on $\mathcal{F}_\tau \le \mathcal{F}$ with $\sigma$-finite restrictions, $M_\tau$ is
$\mathcal{F}_\tau$-strongly measurable, and $Z$, $M_{\tau+t} Z$, and
$M_\tau^{-1} \widehat{\mathbb{P}}[M_{\tau+t} Z \mid \mathcal{F}_\tau]$ satisfy the respective
integrability hypotheses, then $\mathbb{P}[Z \mid \mathcal{F}_\tau] =^{\mathrm{a.e.}}_{\mathbb{P}}
M_\tau^{-1} \widehat{\mathbb{P}}[M_{\tau+t} Z \mid \mathcal{F}_\tau]$. -/
theorem condExp_stoppingTime_eq_inv_mul_condExp {mτ : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    {P_hat P : Measure Ω} (hmτ : mτ ≤ m0) [SigmaFinite (P_hat.trim hmτ)] [SigmaFinite (P.trim hmτ)]
    {M_τ M_τt Z : Ω → ℝ} (h_com : HasStoppingTimeChangeOfMeasure mτ P_hat P M_τ M_τt)
    (hMτ_meas : StronglyMeasurable[mτ] M_τ) (hZ_P : Integrable Z P)
    (hMZ_Phat : Integrable (fun ω ↦ M_τt ω * Z ω) P_hat)
    (h_rhs_int : Integrable (fun ω ↦ (M_τ ω)⁻¹ * P_hat[fun y ↦ M_τt y * Z y | mτ] ω) P) :
    P[Z | mτ] =ᵐ[P] fun ω ↦ (M_τ ω)⁻¹ * P_hat[fun y ↦ M_τt y * Z y | mτ] ω := by
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hmτ hZ_P (fun _ _ _ ↦ h_rhs_int.integrableOn)
    (fun A hA _ ↦ ?_)
    (hMτ_meas.measurable.inv.stronglyMeasurable.mul stronglyMeasurable_condExp).aestronglyMeasurable
  exact (h_com.1 A hA _ stronglyMeasurable_condExp integrable_condExp).trans
    ((setIntegral_condExp hmτ hMZ_Phat hA).trans (h_com.2 A hA Z hZ_P hMZ_Phat).symm)

/-- Stopping-time Kallianpur–Striebel Bayes conditional expectation formula in ratio form: if
$(\widehat{\mathbb{P}}, \mathbb{P}, M_\tau, M_{\tau+t})$ satisfies a stopping-time change of
measure on $\mathcal{F}_\tau \le \mathcal{F}$ with $\mathbb{P} \ll \widehat{\mathbb{P}}$, $M_\tau$
is $\mathcal{F}_\tau$-strongly measurable, and $(M_{\tau+t} / M_\tau) Z$ is
$\widehat{\mathbb{P}}$-integrable alongside $Z$, $M_{\tau+t} Z$, and
$M_\tau^{-1} \widehat{\mathbb{P}}[M_{\tau+t} Z \mid \mathcal{F}_\tau]$, then
$\mathbb{P}[Z \mid \mathcal{F}_\tau] =^{\mathrm{a.e.}}_{\mathbb{P}}
\widehat{\mathbb{P}}[(M_{\tau+t} / M_\tau) Z \mid \mathcal{F}_\tau]$. -/
theorem condExp_stoppingTime_eq_condExp_div {mτ : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    {P_hat P : Measure Ω} (hmτ : mτ ≤ m0) [SigmaFinite (P_hat.trim hmτ)] [SigmaFinite (P.trim hmτ)]
    {M_τ M_τt Z : Ω → ℝ} (h_com : HasStoppingTimeChangeOfMeasure mτ P_hat P M_τ M_τt)
    (h_ac : P ≪ P_hat) (hMτ_meas : StronglyMeasurable[mτ] M_τ) (hZ_P : Integrable Z P)
    (hMZ_Phat : Integrable (fun ω ↦ M_τt ω * Z ω) P_hat)
    (h_div_int : Integrable (fun ω ↦ (M_τt ω / M_τ ω) * Z ω) P_hat)
    (h_rhs_int : Integrable (fun ω ↦ (M_τ ω)⁻¹ * P_hat[fun y ↦ M_τt y * Z y | mτ] ω) P) :
    P[Z | mτ] =ᵐ[P] P_hat[fun y ↦ (M_τt y / M_τ y) * Z y | mτ] := by
  have h_eq : (fun y ↦ (M_τt y / M_τ y) * Z y) =
      (fun y ↦ (M_τ y)⁻¹) * fun y ↦ M_τt y * Z y :=
    funext fun y ↦ by simp only [Pi.mul_apply, div_eq_inv_mul, mul_assoc]
  exact (condExp_stoppingTime_eq_inv_mul_condExp hmτ h_com hMτ_meas hZ_P hMZ_Phat h_rhs_int).trans
    (h_ac.ae_eq (by
      rw [h_eq]; rw [h_eq] at h_div_int
      exact (condExp_mul_of_stronglyMeasurable_left
        hMτ_meas.measurable.inv.stronglyMeasurable h_div_int hMZ_Phat).symm))

/-- Stopped Kallianpur–Striebel formula for a global density tilt `P_hat.withDensity w` via
`MeasureTheory.condExp_withDensity`: if `M_τ` agrees `P_hat`-almost everywhere with the conditional
density `P_hat[fun y ↦ (w y).toReal | mτ]`, then for every `Z` integrable under
`P_hat.withDensity w`,
`(P_hat.withDensity w)[Z | mτ] =ᵐ[P_hat.withDensity w] fun ω ↦ (M_τ ω)⁻¹ *
P_hat[fun y ↦ (w y).toReal * Z y | mτ] ω` without requiring global strict positivity of `M_τ`. -/
theorem condExp_withDensity_eq_inv_mul_of_ae_eq {mτ : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    (hmτ : mτ ≤ m0) {P_hat : Measure Ω} [SigmaFinite (P_hat.trim hmτ)]
    {w : Ω → ℝ≥0∞} (hw : AEMeasurable w P_hat) [IsFiniteMeasure (P_hat.withDensity w)]
    {M_τ Z : Ω → ℝ} (hM : M_τ =ᵐ[P_hat] P_hat[fun y ↦ (w y).toReal | mτ])
    (hZ : Integrable Z (P_hat.withDensity w)) :
    (P_hat.withDensity w)[Z | mτ] =ᵐ[P_hat.withDensity w]
      fun ω ↦ (M_τ ω)⁻¹ * P_hat[fun y ↦ (w y).toReal * Z y | mτ] ω := by
  have hbayes : (P_hat.withDensity w)[Z | mτ] =ᵐ[P_hat.withDensity w]
      fun ω ↦ (P_hat[fun y ↦ (w y).toReal | mτ] ω)⁻¹ *
        P_hat[fun y ↦ (w y).toReal * Z y | mτ] ω := by
    simpa only [smul_eq_mul] using MeasureTheory.condExp_withDensity hmτ hw hZ
  have hM_tilt : M_τ =ᵐ[P_hat.withDensity w] P_hat[fun y ↦ (w y).toReal | mτ] :=
    (withDensity_absolutelyContinuous P_hat w).ae_eq hM
  filter_upwards [hbayes, hM_tilt] with ω hω hMω
  rw [hω, hMω]

/-- Ratio-form stopped Kallianpur–Striebel formula for a global density tilt
`P_hat.withDensity w`: if `M_τ` is `mτ`-strongly measurable and agrees `P_hat`-almost everywhere
with `P_hat[fun y ↦ (w y).toReal | mτ]`, `Z` is integrable under `P_hat.withDensity w`, and
`fun y ↦ ((w y).toReal / M_τ y) * Z y` is `P_hat`-integrable, then
`(P_hat.withDensity w)[Z | mτ] =ᵐ[P_hat.withDensity w]
P_hat[fun y ↦ ((w y).toReal / M_τ y) * Z y | mτ]`. -/
theorem condExp_withDensity_eq_condExp_div_of_ae_eq {mτ : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] (hmτ : mτ ≤ m0) {P_hat : Measure Ω} [SigmaFinite (P_hat.trim hmτ)]
    {w : Ω → ℝ≥0∞} (hw : AEMeasurable w P_hat) [IsFiniteMeasure (P_hat.withDensity w)]
    {M_τ Z : Ω → ℝ} (hM_meas : StronglyMeasurable[mτ] M_τ)
    (hM : M_τ =ᵐ[P_hat] P_hat[fun y ↦ (w y).toReal | mτ])
    (hZ : Integrable Z (P_hat.withDensity w))
    (h_div_int : Integrable (fun y ↦ ((w y).toReal / M_τ y) * Z y) P_hat) :
    (P_hat.withDensity w)[Z | mτ] =ᵐ[P_hat.withDensity w]
      P_hat[fun y ↦ ((w y).toReal / M_τ y) * Z y | mτ] := by
  have hmass := isFiniteMeasure_withDensity_iff.mp
    (inferInstance : IsFiniteMeasure (P_hat.withDensity w))
  have hweighted : Integrable (fun y ↦ (w y).toReal * Z y) P_hat := by
    simpa only [smul_eq_mul] using
      (integrable_withDensity_iff_integrable_smul₀' hw (ae_lt_top' hw hmass)).mp hZ
  have h_eq : (fun y ↦ ((w y).toReal / M_τ y) * Z y) =
      (fun y ↦ (M_τ y)⁻¹) * fun y ↦ (w y).toReal * Z y :=
    funext fun y ↦ by simp only [Pi.mul_apply, div_eq_inv_mul, mul_assoc]
  exact (condExp_withDensity_eq_inv_mul_of_ae_eq hmτ hw hM hZ).trans
    ((withDensity_absolutelyContinuous P_hat w).ae_eq (by
      rw [h_eq]; rw [h_eq] at h_div_int
      exact (condExp_mul_of_stronglyMeasurable_left
        hM_meas.measurable.inv.stronglyMeasurable h_div_int hweighted).symm))

end StoppedBayesFormula

end ProbabilityTheory

end
