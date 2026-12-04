/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Moments.Variance

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Unit-Root Random-Walk Scaling and Discrete Itô OLS Identity

This module develops non-stationary unit-root random walks
`PaperLib.Statistics.TimeSeries.unitRootWalk` driven by mutually independent centered $L^2$
innovations, establishing the pathwise discrete Itô ordinary least squares numerator identity,
measurability and $L^p$ propagation, linear variance growth $\mathrm{Var}(y_n) = n \sigma^2$, the
exact finite-sample denominator formula and $\sigma^2 / 2$ Cesàro limit, and the exact OLS
numerator mean and martingale-orthogonality variance $\frac{n(n-1)}{2}\sigma^4$ under finite second
moments alone. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Statistics.TimeSeries.unitRootWalk`: cumulative random walk
  $y_n(\omega) = \sum_{t=0}^{n-1} \varepsilon_{t+1}(\omega)$ starting at $y_0 = 0$.

## Main results

- `PaperLib.Statistics.TimeSeries.unitRootWalk_def`,
  `PaperLib.Statistics.TimeSeries.unitRootWalk_zero`,
  `PaperLib.Statistics.TimeSeries.unitRootWalk_one`,
  `PaperLib.Statistics.TimeSeries.unitRootWalk_succ`,
  `PaperLib.Statistics.TimeSeries.unitRootWalk_eq_sum`,
  `PaperLib.Statistics.TimeSeries.unitRootWalk_add`: boundary values, one-step recursion,
  function-space sum representation, and increment decomposition for `unitRootWalk`.
- `PaperLib.Statistics.TimeSeries.sum_unitRootWalk_mul_eq`: pathwise discrete Itô OLS numerator
  identity $\sum_{t=0}^{n-1} y_t \varepsilon_{t+1} = \frac{1}{2}(y_n^2 - \sum_{t=0}^{n-1}
  \varepsilon_{t+1}^2)$.
- `PaperLib.Statistics.TimeSeries.measurable_unitRootWalk`,
  `PaperLib.Statistics.TimeSeries.aemeasurable_unitRootWalk`,
  `PaperLib.Statistics.TimeSeries.aestronglyMeasurable_unitRootWalk`,
  `PaperLib.Statistics.TimeSeries.integrable_unitRootWalk`,
  `PaperLib.Statistics.TimeSeries.integral_unitRootWalk`,
  `PaperLib.Statistics.TimeSeries.memLp_unitRootWalk_of_memLp`,
  `PaperLib.Statistics.TimeSeries.memLp_unitRootWalk`: measurability, integrability, expectation
  linearity, and $L^p(\mu)$ propagation.
- `PaperLib.Statistics.TimeSeries.integral_unitRootWalk_eq_zero`,
  `PaperLib.Statistics.TimeSeries.variance_unitRootWalk_eq`,
  `PaperLib.Statistics.TimeSeries.integral_unitRootWalk_sq_eq`: zero mean and linear variance
  scaling $\mathrm{Var}(y_n) = n \sigma^2$.
- `PaperLib.Statistics.TimeSeries.sum_integral_unitRootWalk_sq_div_sq_eq`,
  `PaperLib.Statistics.TimeSeries.tendsto_sum_integral_unitRootWalk_sq_div_sq`: finite-sample
  denominator formula and $\sigma^2 / 2$ Cesàro second-moment limit.
- `PaperLib.Statistics.TimeSeries.indepFun_unitRootWalk_succ`,
  `PaperLib.Statistics.TimeSeries.cov_unitRootWalk_mul_succ_eq_zero_of_ne`,
  `PaperLib.Statistics.TimeSeries.integral_sum_unitRootWalk_mul_eq_zero`,
  `PaperLib.Statistics.TimeSeries.variance_sum_unitRootWalk_mul_eq`: innovation independence,
  martingale-increment covariance orthogonality, OLS numerator zero expectation, and exact
  numerator variance $\frac{n(n-1)}{2}\sigma^4$ under finite second moments alone.

## References

* [P. Billingsley, *Convergence of Probability Measures*][billingsley1999] (1999), Wiley Series in
  Probability and Statistics, Chapter 2 (Section 8, Random Walks and Partial-Sum Scaling),
  doi:10.1002/9780470316962, ISBN 0-471-19745-9, MR1700749.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), Probability Theory
  and Stochastic Modelling 99, Chapters 3--5 and 9, doi:10.1007/978-3-030-61871-1, ISBN
  978-3-030-61871-1.

## Tags

unit root, random walk, discrete Ito identity, time series, ordinary least squares, variance scaling
-/

public section

open MeasureTheory Filter ProbabilityTheory
open scoped ProbabilityTheory Topology ENNReal

namespace PaperLib.Statistics.TimeSeries

section UnitRootWalkDeterministic

variable {Ω : Type*}

/-- Unit-root random walk $y_n(\omega) = \sum_{t=0}^{n-1} \varepsilon_{t+1}(\omega)$ starting at
$y_0 = 0$. -/
@[expose] def unitRootWalk (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ t ∈ Finset.range n, ε (t + 1) ω

/-- Definitional equality for `unitRootWalk`. -/
lemma unitRootWalk_def (ε : ℕ → Ω → ℝ) (n : ℕ) :
    unitRootWalk ε n = fun ω ↦ ∑ t ∈ Finset.range n, ε (t + 1) ω :=
  rfl

/-- Initial condition $y_0(\omega) = 0$ of `unitRootWalk`. -/
@[simp, grind =]
lemma unitRootWalk_zero (ε : ℕ → Ω → ℝ) (ω : Ω) :
    unitRootWalk ε 0 ω = 0 := by
  simp only [unitRootWalk, Finset.range_zero, Finset.sum_empty]

/-- One-step recursion $y_{n+1}(\omega) = y_n(\omega) + \varepsilon_{n+1}(\omega)$ of
`unitRootWalk`. -/
@[simp, grind =]
lemma unitRootWalk_succ (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    unitRootWalk ε (n + 1) ω = unitRootWalk ε n ω + ε (n + 1) ω :=
  Finset.sum_range_succ (fun t ↦ ε (t + 1) ω) n

/-- First-step value $y_1(\omega) = \varepsilon_1(\omega)$ of `unitRootWalk`. -/
lemma unitRootWalk_one (ε : ℕ → Ω → ℝ) (ω : Ω) :
    unitRootWalk ε 1 ω = ε 1 ω := by
  simp

/-- Function-space representation `unitRootWalk ε n = ∑ t ∈ Finset.range n, ε (t + 1)`. -/
lemma unitRootWalk_eq_sum (ε : ℕ → Ω → ℝ) (n : ℕ) :
    unitRootWalk ε n = ∑ t ∈ Finset.range n, ε (t + 1) := by
  ext ω
  simp only [unitRootWalk, Finset.sum_apply]

/-- Increment decomposition
$y_{m+n}(\omega) = y_m(\omega) + \sum_{t=0}^{n-1} \varepsilon_{m + t + 1}(\omega)$. -/
lemma unitRootWalk_add (ε : ℕ → Ω → ℝ) (m n : ℕ) (ω : Ω) :
    unitRootWalk ε (m + n) ω = unitRootWalk ε m ω + ∑ t ∈ Finset.range n, ε (m + t + 1) ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, unitRootWalk_succ, ih, Finset.sum_range_succ, add_assoc]

/-- Deterministic discrete Itô identity for the unit-root OLS numerator:
$\sum_{t=0}^{n-1} y_t \varepsilon_{t+1} = \frac{1}{2} (y_n^2 - \sum_{t=0}^{n-1}
\varepsilon_{t+1}^2)$. -/
theorem sum_unitRootWalk_mul_eq (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ∑ t ∈ Finset.range n, unitRootWalk ε t ω * ε (t + 1) ω =
      ((unitRootWalk ε n ω) ^ 2 - ∑ t ∈ Finset.range n, (ε (t + 1) ω) ^ 2) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, unitRootWalk_succ]
    ring

end UnitRootWalkDeterministic

section UnitRootWalkMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private lemma sum_range_cast_real (n : ℕ) :
    ∑ t ∈ Finset.range n, (t : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  cases n with
  | zero => simp
  | succ n =>
    have h := congrArg (Nat.cast (R := ℝ)) (Finset.sum_range_id_mul_two (n + 1))
    push_cast at h ⊢
    linarith

private lemma integral_sq_eq_variance_of_integral_eq_zero [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hL2 : MemLp X 2 μ) (hmean : ∫ ω, X ω ∂μ = 0) :
    ∫ ω, (X ω) ^ 2 ∂μ = Var[X; μ] := by
  have hv := variance_eq_sub hL2
  rw [hmean] at hv
  simpa only [Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    using hv.symm

/-- Measurability of `unitRootWalk ε n` when each innovation $\varepsilon_t$ is measurable. -/
@[fun_prop]
theorem measurable_unitRootWalk {ε : ℕ → Ω → ℝ}
    (hm : ∀ t : ℕ, Measurable (ε t)) (n : ℕ) :
    Measurable (unitRootWalk ε n) := by
  rw [unitRootWalk_def]
  exact Finset.measurable_sum _ fun t _ ↦ hm (t + 1)

/-- Almost-everywhere measurability of `unitRootWalk ε n` when each innovation $\varepsilon_t$ is
`AEMeasurable`. -/
@[fun_prop]
theorem aemeasurable_unitRootWalk {ε : ℕ → Ω → ℝ}
    (hm : ∀ t : ℕ, AEMeasurable (ε t) μ) (n : ℕ) :
    AEMeasurable (unitRootWalk ε n) μ := by
  rw [unitRootWalk_eq_sum]
  exact Finset.aemeasurable_sum _ fun t _ ↦ hm (t + 1)

/-- Almost-everywhere strong measurability of `unitRootWalk ε n` when each innovation
$\varepsilon_t$ is `AEStronglyMeasurable`. -/
@[fun_prop]
theorem aestronglyMeasurable_unitRootWalk {ε : ℕ → Ω → ℝ}
    (hm : ∀ t : ℕ, AEStronglyMeasurable (ε t) μ) (n : ℕ) :
    AEStronglyMeasurable (unitRootWalk ε n) μ := by
  rw [unitRootWalk_eq_sum]
  exact Finset.aestronglyMeasurable_sum _ fun t _ ↦ hm (t + 1)

/-- Integrability of `unitRootWalk ε n` when every innovation $\varepsilon_t$ is integrable. -/
@[fun_prop]
theorem integrable_unitRootWalk {ε : ℕ → Ω → ℝ}
    (hint : ∀ t : ℕ, Integrable (ε t) μ) (n : ℕ) :
    Integrable (unitRootWalk ε n) μ := by
  rw [unitRootWalk_eq_sum]
  exact integrable_finsetSum' _ fun t _ ↦ hint (t + 1)

/-- Linearity of expectation for `unitRootWalk` under integrable innovations. -/
theorem integral_unitRootWalk {ε : ℕ → Ω → ℝ}
    (hint : ∀ t : ℕ, Integrable (ε t) μ) (n : ℕ) :
    ∫ ω, unitRootWalk ε n ω ∂μ = ∑ t ∈ Finset.range n, ∫ ω, ε (t + 1) ω ∂μ := by
  rw [unitRootWalk_def, integral_finsetSum _ fun t _ ↦ hint (t + 1)]

/-- If every innovation $\varepsilon_t$ belongs to $L^p(\mu)$, then every position $y_n$ of
`unitRootWalk` belongs to $L^p(\mu)$. -/
theorem memLp_unitRootWalk_of_memLp {p : ℝ≥0∞} {ε : ℕ → Ω → ℝ}
    (hp : ∀ t : ℕ, MemLp (ε t) p μ) (n : ℕ) :
    MemLp (unitRootWalk ε n) p μ := by
  rw [unitRootWalk_eq_sum]
  exact memLp_finsetSum' (Finset.range n) fun t _ ↦ hp (t + 1)

/-- If every innovation $\varepsilon_t$ belongs to $L^2(\mu)$, then every position $y_n$ of
`unitRootWalk` belongs to $L^2(\mu)$. -/
theorem memLp_unitRootWalk {ε : ℕ → Ω → ℝ}
    (hL2 : ∀ t : ℕ, MemLp (ε t) 2 μ) (n : ℕ) :
    MemLp (unitRootWalk ε n) 2 μ :=
  memLp_unitRootWalk_of_memLp hL2 n

/-- Under square-integrable zero-mean innovations on a finite measure space, `unitRootWalk` has
zero expectation at every step $n$. -/
theorem integral_unitRootWalk_eq_zero [IsFiniteMeasure μ] {ε : ℕ → Ω → ℝ}
    (hL2 : ∀ t : ℕ, MemLp (ε t) 2 μ) (hmean : ∀ t : ℕ, ∫ ω, ε t ω ∂μ = 0) (n : ℕ) :
    ∫ ω, unitRootWalk ε n ω ∂μ = 0 := by
  rw [integral_unitRootWalk fun t ↦ (hL2 t).integrable one_le_two]
  exact Finset.sum_eq_zero fun t _ ↦ hmean (t + 1)

/-- Under mutually independent $L^2(\mu)$ innovations with constant variance $\sigma^2$, the
variance of `unitRootWalk ε n` equals $n \sigma^2$. -/
theorem variance_unitRootWalk_eq {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (h_indep : iIndepFun ε μ) (hL2 : ∀ t : ℕ, MemLp (ε t) 2 μ)
    (hvar : ∀ t : ℕ, Var[ε t; μ] = σSq) (n : ℕ) :
    Var[unitRootWalk ε n; μ] = (n : ℝ) * σSq := by
  rw [unitRootWalk_eq_sum, IndepFun.variance_sum (fun t _ ↦ hL2 (t + 1))]
  · simp_rw [hvar, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · intro s _ t _ hst
    exact h_indep.indepFun (by omega)

/-- Under mutually independent centered $L^2(\mu)$ innovations with variance $\sigma^2$ on a
probability space, $\mathbb{E}[y_n^2] = n \sigma^2$. -/
theorem integral_unitRootWalk_sq_eq [IsProbabilityMeasure μ] {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (h_indep : iIndepFun ε μ) (hL2 : ∀ t : ℕ, MemLp (ε t) 2 μ)
    (hmean : ∀ t : ℕ, ∫ ω, ε t ω ∂μ = 0) (hvar : ∀ t : ℕ, Var[ε t; μ] = σSq) (n : ℕ) :
    ∫ ω, (unitRootWalk ε n ω) ^ 2 ∂μ = (n : ℝ) * σSq := by
  rw [integral_sq_eq_variance_of_integral_eq_zero (memLp_unitRootWalk hL2 n)
    (integral_unitRootWalk_eq_zero hL2 hmean n),
    variance_unitRootWalk_eq h_indep hL2 hvar n]

/-- Exact finite-sample formula
$n^{-2} \sum_{t=0}^{n-1} \mathbb{E}[y_t^2] = \frac{n - 1}{2n} \sigma^2$ for the scaled unit-root
OLS denominator expectation when $n > 0$. -/
theorem sum_integral_unitRootWalk_sq_div_sq_eq [IsProbabilityMeasure μ] {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (h_indep : iIndepFun ε μ) (hL2 : ∀ t : ℕ, MemLp (ε t) 2 μ)
    (hmean : ∀ t : ℕ, ∫ ω, ε t ω ∂μ = 0) (hvar : ∀ t : ℕ, Var[ε t; μ] = σSq)
    {n : ℕ} (hn : 0 < n) :
    (∑ t ∈ Finset.range n, ∫ ω, (unitRootWalk ε t ω) ^ 2 ∂μ) / ((n : ℝ) ^ 2) =
      ((n : ℝ) - 1) / (2 * (n : ℝ)) * σSq := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp_rw [integral_unitRootWalk_sq_eq h_indep hL2 hmean hvar, ← Finset.sum_mul,
    sum_range_cast_real]
  field_simp [hn0]

/-- Asymptotic limit $\lim_{n \to \infty} n^{-2} \sum_{t=0}^{n-1} \mathbb{E}[y_t^2] = \sigma^2 / 2$
for the scaled unit-root OLS denominator expectation. -/
theorem tendsto_sum_integral_unitRootWalk_sq_div_sq [IsProbabilityMeasure μ] {ε : ℕ → Ω → ℝ}
    {σSq : ℝ} (h_indep : iIndepFun ε μ) (hL2 : ∀ t : ℕ, MemLp (ε t) 2 μ)
    (hmean : ∀ t : ℕ, ∫ ω, ε t ω ∂μ = 0) (hvar : ∀ t : ℕ, Var[ε t; μ] = σSq) :
    Tendsto (fun n : ℕ ↦
        (∑ t ∈ Finset.range n, ∫ ω, (unitRootWalk ε t ω) ^ 2 ∂μ) / ((n : ℝ) ^ 2))
      atTop (nhds (σSq / 2)) := by
  have hev : (fun n : ℕ ↦
        (∑ t ∈ Finset.range n, ∫ ω, (unitRootWalk ε t ω) ^ 2 ∂μ) / ((n : ℝ) ^ 2)) =ᶠ[atTop]
      fun n : ℕ ↦ (1 / 2 - (2 * (n : ℝ))⁻¹) * σSq := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [sum_integral_unitRootWalk_sq_div_sq_eq h_indep hL2 hmean hvar hn]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn0]
  rw [tendsto_congr' hev]
  have hinv : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ))⁻¹) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 * (n : ℝ))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)
    simpa only [one_div] using h1
  have hlim : ((1 / 2 : ℝ) - 0) * σSq = σSq / 2 := by ring
  rw [← hlim]
  exact (tendsto_const_nhds.sub hinv).mul_const σSq

private lemma indepFun_comp_Icc_succ {ε : ℕ → Ω → ℝ}
    (h_indep : iIndepFun ε μ) (haem : ∀ k : ℕ, AEMeasurable (ε k) μ)
    (t : ℕ) {φ : (Finset.Icc 1 t → ℝ) → ℝ} (hφ : Measurable φ) :
    IndepFun (φ ∘ fun ω (i : Finset.Icc 1 t) ↦ ε i ω) (ε (t + 1)) μ := by
  let S : Finset ℕ := Finset.Icc 1 t
  let T : Finset ℕ := {t + 1}
  have hST : Disjoint S T := by
    rw [Finset.disjoint_singleton_right, Finset.mem_Icc]
    omega
  have hblock := h_indep.indepFun_finset₀ S T hST haem
  let ψ : (T → ℝ) → ℝ := fun v ↦ v ⟨t + 1, Finset.mem_singleton_self _⟩
  have hψ : Measurable ψ := measurable_pi_apply _
  exact hblock.comp hφ hψ

/-- Under mutually independent `AEMeasurable` innovations, the walk $y_t$ at step $t$ is
independent of the future innovation $\varepsilon_{t+1}$. -/
theorem indepFun_unitRootWalk_succ {ε : ℕ → Ω → ℝ}
    (h_indep : iIndepFun ε μ) (haem : ∀ t : ℕ, AEMeasurable (ε t) μ) (t : ℕ) :
    IndepFun (unitRootWalk ε t) (ε (t + 1)) μ := by
  let φ : (Finset.Icc 1 t → ℝ) → ℝ := fun u ↦
    ∑ k : Fin t, u ⟨k.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hφ : Measurable φ := by fun_prop
  have hl : φ ∘ (fun ω (i : Finset.Icc 1 t) ↦ ε i ω) = unitRootWalk ε t := by
    ext ω
    simp only [Function.comp_apply, φ, unitRootWalk]
    exact Fin.sum_univ_eq_sum_range (fun k ↦ ε (k + 1) ω) t
  simpa only [hl] using indepFun_comp_Icc_succ h_indep haem t hφ

private lemma memLp_unitRootWalk_mul_succ {ε : ℕ → Ω → ℝ}
    (h_indep : iIndepFun ε μ) (hL2 : ∀ t : ℕ, MemLp (ε t) 2 μ) (t : ℕ) :
    MemLp (fun ω ↦ unitRootWalk ε t ω * ε (t + 1) ω) 2 μ := by
  have hUt : MemLp (unitRootWalk ε t) 2 μ := memLp_unitRootWalk hL2 t
  have hind := indepFun_unitRootWalk_succ h_indep (fun k ↦ (hL2 k).aemeasurable) t
  have hind_sq : IndepFun (fun ω ↦ (unitRootWalk ε t ω) ^ 2) (fun ω ↦ (ε (t + 1) ω) ^ 2) μ :=
    hind.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hint_prod : Integrable (fun ω ↦ (unitRootWalk ε t ω) ^ 2 * (ε (t + 1) ω) ^ 2) μ :=
    hind_sq.integrable_mul hUt.integrable_sq (hL2 (t + 1)).integrable_sq
  have haesm : AEStronglyMeasurable (fun ω ↦ unitRootWalk ε t ω * ε (t + 1) ω) μ :=
    hUt.aestronglyMeasurable.mul (hL2 (t + 1)).aestronglyMeasurable
  have hsq : (fun ω ↦ (unitRootWalk ε t ω * ε (t + 1) ω) ^ 2) =
      fun ω ↦ (unitRootWalk ε t ω) ^ 2 * (ε (t + 1) ω) ^ 2 := by
    ext ω
    ring
  rw [memLp_two_iff_integrable_sq haesm, hsq]
  exact hint_prod

private lemma integral_unitRootWalk_mul_succ_eq_zero {ε : ℕ → Ω → ℝ}
    (h_indep : iIndepFun ε μ) (hL2 : ∀ t : ℕ, MemLp (ε t) 2 μ)
    (hmean : ∀ t : ℕ, ∫ ω, ε t ω ∂μ = 0) (t : ℕ) :
    ∫ ω, unitRootWalk ε t ω * ε (t + 1) ω ∂μ = 0 := by
  have hind := indepFun_unitRootWalk_succ h_indep (fun k ↦ (hL2 k).aemeasurable) t
  rw [hind.integral_fun_mul_eq_mul_integral
    (memLp_unitRootWalk hL2 t).aestronglyMeasurable
    (hL2 (t + 1)).aestronglyMeasurable, hmean (t + 1), mul_zero]

private lemma cov_unitRootWalk_mul_succ_eq_zero_of_lt [IsProbabilityMeasure μ] {ε : ℕ → Ω → ℝ}
    (h_indep : iIndepFun ε μ) (hL2 : ∀ t : ℕ, MemLp (ε t) 2 μ)
    (hmean : ∀ t : ℕ, ∫ ω, ε t ω ∂μ = 0) {s t : ℕ} (hst : s < t) :
    cov[fun ω ↦ unitRootWalk ε s ω * ε (s + 1) ω,
      fun ω ↦ unitRootWalk ε t ω * ε (t + 1) ω; μ] = 0 := by
  let φ : (Finset.Icc 1 t → ℝ) → ℝ := fun u ↦
    ((∑ k : Fin s, u ⟨k.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩) *
      u ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩) *
      (∑ k : Fin t, u ⟨k.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
  have hφ : Measurable φ := by fun_prop
  have hcomp := indepFun_comp_Icc_succ h_indep (fun k ↦ (hL2 k).aemeasurable) t hφ
  let W : Ω → ℝ := fun ω ↦ (unitRootWalk ε s ω * ε (s + 1) ω) * unitRootWalk ε t ω
  have hl : φ ∘ (fun ω (i : Finset.Icc 1 t) ↦ ε i ω) = W := by
    ext ω
    simp only [Function.comp_apply, φ, W, unitRootWalk,
      Fin.sum_univ_eq_sum_range (fun k ↦ ε (k + 1) ω) s,
      Fin.sum_univ_eq_sum_range (fun k ↦ ε (k + 1) ω) t]
  rw [hl] at hcomp
  have hZs : MemLp (fun ω ↦ unitRootWalk ε s ω * ε (s + 1) ω) 2 μ :=
    memLp_unitRootWalk_mul_succ h_indep hL2 s
  have hZt : MemLp (fun ω ↦ unitRootWalk ε t ω * ε (t + 1) ω) 2 μ :=
    memLp_unitRootWalk_mul_succ h_indep hL2 t
  have hW_aesm : AEStronglyMeasurable W μ :=
    hZs.aestronglyMeasurable.mul (memLp_unitRootWalk hL2 t).aestronglyMeasurable
  rw [covariance_eq_sub hZs hZt,
    integral_unitRootWalk_mul_succ_eq_zero h_indep hL2 hmean s,
    integral_unitRootWalk_mul_succ_eq_zero h_indep hL2 hmean t, zero_mul, sub_zero]
  have hmul : (∫ ω, (unitRootWalk ε s ω * ε (s + 1) ω) * (unitRootWalk ε t ω * ε (t + 1) ω) ∂μ) =
      ∫ ω, W ω * ε (t + 1) ω ∂μ :=
    integral_congr_ae (ae_of_all _ fun ω ↦ by simp only [W]; ring)
  simpa only [Pi.mul_apply, hmul, hmean (t + 1), mul_zero] using
    hcomp.integral_fun_mul_eq_mul_integral hW_aesm (hL2 (t + 1)).aestronglyMeasurable

/-- Martingale-increment covariance orthogonality: for distinct time steps `s ≠ t`, the
unit-root OLS summands $y_s \varepsilon_{s+1}$ and $y_t \varepsilon_{t+1}$ have covariance
zero under mutually independent centered $L^2(\mu)$ innovations. -/
theorem cov_unitRootWalk_mul_succ_eq_zero_of_ne [IsProbabilityMeasure μ] {ε : ℕ → Ω → ℝ}
    (h_indep : iIndepFun ε μ) (hL2 : ∀ t : ℕ, MemLp (ε t) 2 μ)
    (hmean : ∀ t : ℕ, ∫ ω, ε t ω ∂μ = 0) {s t : ℕ} (hst : s ≠ t) :
    cov[fun ω ↦ unitRootWalk ε s ω * ε (s + 1) ω,
      fun ω ↦ unitRootWalk ε t ω * ε (t + 1) ω; μ] = 0 := by
  rcases lt_or_gt_of_ne hst with hlt | hgt
  · exact cov_unitRootWalk_mul_succ_eq_zero_of_lt h_indep hL2 hmean hlt
  · rw [covariance_comm]
    exact cov_unitRootWalk_mul_succ_eq_zero_of_lt h_indep hL2 hmean hgt

private lemma variance_unitRootWalk_mul_succ [IsProbabilityMeasure μ] {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (h_indep : iIndepFun ε μ) (hL2 : ∀ t : ℕ, MemLp (ε t) 2 μ)
    (hmean : ∀ t : ℕ, ∫ ω, ε t ω ∂μ = 0) (hvar : ∀ t : ℕ, Var[ε t; μ] = σSq) (t : ℕ) :
    Var[fun ω ↦ unitRootWalk ε t ω * ε (t + 1) ω; μ] = (t : ℝ) * σSq ^ 2 := by
  have hind := indepFun_unitRootWalk_succ h_indep (fun k ↦ (hL2 k).aemeasurable) t
  have hind_sq : IndepFun (fun ω ↦ (unitRootWalk ε t ω) ^ 2) (fun ω ↦ (ε (t + 1) ω) ^ 2) μ :=
    hind.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hε_sq : ∫ ω, (ε (t + 1) ω) ^ 2 ∂μ = σSq := by
    rw [integral_sq_eq_variance_of_integral_eq_zero (hL2 (t + 1)) (hmean (t + 1)), hvar (t + 1)]
  have heq : (fun ω ↦ (unitRootWalk ε t ω * ε (t + 1) ω) ^ 2) =
      fun ω ↦ (unitRootWalk ε t ω) ^ 2 * (ε (t + 1) ω) ^ 2 := by
    ext ω
    ring
  rw [← integral_sq_eq_variance_of_integral_eq_zero (memLp_unitRootWalk_mul_succ h_indep hL2 t)
    (integral_unitRootWalk_mul_succ_eq_zero h_indep hL2 hmean t), heq,
    hind_sq.integral_fun_mul_eq_mul_integral
      (memLp_unitRootWalk hL2 t).integrable_sq.aestronglyMeasurable
      (hL2 (t + 1)).integrable_sq.aestronglyMeasurable,
    integral_unitRootWalk_sq_eq h_indep hL2 hmean hvar t, hε_sq]
  ring

/-- Under mutually independent centered $L^2(\mu)$ innovations on a probability space, the
unit-root OLS numerator $\sum_{t=0}^{n-1} y_t \varepsilon_{t+1}$ has expectation zero (requiring
only finite second moments). -/
theorem integral_sum_unitRootWalk_mul_eq_zero [IsProbabilityMeasure μ] {ε : ℕ → Ω → ℝ}
    (h_indep : iIndepFun ε μ) (hL2 : ∀ t : ℕ, MemLp (ε t) 2 μ)
    (hmean : ∀ t : ℕ, ∫ ω, ε t ω ∂μ = 0) (n : ℕ) :
    ∫ ω, (∑ t ∈ Finset.range n, unitRootWalk ε t ω * ε (t + 1) ω) ∂μ = 0 := by
  rw [integral_finsetSum _ (fun t _ ↦
    (memLp_unitRootWalk_mul_succ h_indep hL2 t).integrable one_le_two)]
  exact Finset.sum_eq_zero fun t _ ↦
    integral_unitRootWalk_mul_succ_eq_zero h_indep hL2 hmean t

/-- Exact martingale-orthogonality variance formula
$\mathrm{Var}(\sum_{t=0}^{n-1} y_t \varepsilon_{t+1}) = \frac{n(n - 1)}{2} \sigma^4$ for the
unit-root OLS numerator under mutually independent centered $L^2(\mu)$ innovations with variance
$\sigma^2$ (requiring zero fourth-moment assumption). -/
theorem variance_sum_unitRootWalk_mul_eq [IsProbabilityMeasure μ] {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (h_indep : iIndepFun ε μ) (hL2 : ∀ t : ℕ, MemLp (ε t) 2 μ)
    (hmean : ∀ t : ℕ, ∫ ω, ε t ω ∂μ = 0) (hvar : ∀ t : ℕ, Var[ε t; μ] = σSq) (n : ℕ) :
    Var[fun ω ↦ ∑ t ∈ Finset.range n, unitRootWalk ε t ω * ε (t + 1) ω; μ] =
      (n : ℝ) * ((n : ℝ) - 1) / 2 * σSq ^ 2 := by
  let Z : ℕ → Ω → ℝ := fun t ω ↦ unitRootWalk ε t ω * ε (t + 1) ω
  have hZ_mem : ∀ t : ℕ, MemLp (Z t) 2 μ := fun t ↦ memLp_unitRootWalk_mul_succ h_indep hL2 t
  rw [variance_fun_sum' fun t _ ↦ hZ_mem t]
  have hrow : ∀ s ∈ Finset.range n,
      (∑ t ∈ Finset.range n, cov[Z s, Z t; μ]) = (s : ℝ) * σSq ^ 2 := by
    intro s hs
    rw [Finset.sum_eq_single s]
    · rw [covariance_self (hZ_mem s).aemeasurable]
      exact variance_unitRootWalk_mul_succ h_indep hL2 hmean hvar s
    · intro t _ hts
      exact cov_unitRootWalk_mul_succ_eq_zero_of_ne h_indep hL2 hmean hts.symm
    · intro hns
      exact absurd hs hns
  rw [Finset.sum_congr rfl hrow, ← Finset.sum_mul, sum_range_cast_real]

end UnitRootWalkMoments

-- Non-vacuity check on an infinite i.i.d. Rademacher sequence (`σ² = 1 ≠ 0`).
example (n : ℕ) (hn : 0 < n) :
    let μ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ TauCeti.Probability.rademacherMeasure
    let ε : ℕ → (ℕ → ℝ) → ℝ := fun t ω ↦ ω t
    ∫ ω, (unitRootWalk ε n ω) ^ 2 ∂μ = (n : ℝ) ∧
      (∑ t ∈ Finset.range n, ∫ ω, (unitRootWalk ε t ω) ^ 2 ∂μ) / ((n : ℝ) ^ 2) =
        ((n : ℝ) - 1) / (2 * (n : ℝ)) ∧
      Tendsto (fun m : ℕ ↦
          (∑ t ∈ Finset.range m, ∫ ω, (unitRootWalk ε t ω) ^ 2 ∂μ) / ((m : ℝ) ^ 2))
        atTop (nhds (1 / 2)) ∧
      ∫ ω, (∑ t ∈ Finset.range n, unitRootWalk ε t ω * ε (t + 1) ω) ∂μ = 0 ∧
      Var[fun ω ↦ ∑ t ∈ Finset.range n, unitRootWalk ε t ω * ε (t + 1) ω; μ] =
        (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  extract_lets μ ε
  have h_indep : iIndepFun ε μ := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hid_L2 : MemLp (id : ℝ → ℝ) 2 TauCeti.Probability.rademacherMeasure := by
    rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
    exact TauCeti.Probability.integrable_pow_rademacherMeasure 2
  have hL2 : ∀ t : ℕ, MemLp (ε t) 2 μ := fun t ↦
    hid_L2.comp_measurePreserving
      (measurePreserving_eval_infinitePi (μ := fun _ ↦ TauCeti.Probability.rademacherMeasure) t)
  have hmap : ∀ t : ℕ, μ.map (ε t) = TauCeti.Probability.rademacherMeasure := fun t ↦
    Measure.infinitePi_map_eval (μ := fun _ ↦ TauCeti.Probability.rademacherMeasure) t
  have hmean : ∀ t : ℕ, ∫ ω, ε t ω ∂μ = 0 := fun t ↦ by
    have hint : ∫ ω, ε t ω ∂μ = ∫ x, x ∂TauCeti.Probability.rademacherMeasure := by
      rw [← hmap t]
      exact (integral_map (f := id) (φ := ε t)
        (measurable_pi_apply t).aemeasurable aestronglyMeasurable_id).symm
    rw [hint, TauCeti.Probability.integral_id_rademacherMeasure]
  have hvar : ∀ t : ℕ, Var[ε t; μ] = 1 := fun t ↦ by
    have hv : Var[ε t; μ] = Var[id; TauCeti.Probability.rademacherMeasure] := by
      rw [← hmap t]
      exact (variance_map (X := id) (Y := ε t)
        measurable_id.aemeasurable (measurable_pi_apply t).aemeasurable).symm
    rw [hv, TauCeti.Probability.variance_id_rademacherMeasure]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [mul_one] using integral_unitRootWalk_sq_eq h_indep hL2 hmean hvar n
  · simpa only [mul_one] using
      sum_integral_unitRootWalk_sq_div_sq_eq h_indep hL2 hmean hvar hn
  · simpa only using tendsto_sum_integral_unitRootWalk_sq_div_sq h_indep hL2 hmean hvar
  · exact integral_sum_unitRootWalk_mul_eq_zero h_indep hL2 hmean n
  · simpa only [one_pow, mul_one] using
      variance_sum_unitRootWalk_mul_eq h_indep hL2 hmean hvar n

end PaperLib.Statistics.TimeSeries
