/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Uniform Rates in Probability, Monotone Grid Approximation, and U-Statistic Moments

General uniform $O_{\mathbb{P}}(n^{-\alpha})$ calculus on subsets of $\mathbb{R}$, deterministic
and Chebyshev finite-grid uniform convergence for monotone empirical processes, and a Fubini
four-fold second-moment bound for double sums with separately centered bivariate kernels. All
results are proved unconditionally under standard Lean axioms.

1. `PaperLib.ProbabilityTheory.IsUniformRateOn`: uniform $O_{\mathbb{P}}(n^{-\alpha})$ rate
   definition on `s : Set ℝ` under i.i.d. product laws `P^{⊗ n}`, together with `.congr_on`,
   `.mono_exponent`, `.const_mul`, `.mul_det_left`, `.add`, `.sub`, `.mul`,
   `.tendsto_uniform_in_prob`, `.eventually_measureReal_le_of_pos`,
   `.tendsto_sqrt_mul_uniform_in_prob`, and the two-factor linear representation transfer
   `IsUniformRateOn.product_linear_rep`.
2. `PaperLib.ProbabilityTheory.monotone_uniform_grid_bound` and
   `PaperLib.ProbabilityTheory.isUniformRateOn_monotone_emp_avg`: deterministic grid
   approximation on $[a, \tau]$ and sharp uniform $O_{\mathbb{P}}(n^{-1/3})$ convergence of
   empirical averages of bounded monotone processes with Lipschitz mean on $[a, \tau]$.
3. `PaperLib.ProbabilityTheory.integral_sq_avg2_le_of_centered`: exact $3 B^2 / n^2$ four-fold
   second-moment bound for double averages `n⁻² ∑ j, ∑ k, Φ (z j) (z k)` when `Φ` is bounded by
   `B` and centered separately in each argument under `P`.

## Main declarations

- `PaperLib.ProbabilityTheory.IsUniformRateOn`,
  `PaperLib.ProbabilityTheory.IsUniformRateOn.product_linear_rep`
- `PaperLib.ProbabilityTheory.monotone_uniform_grid_bound`,
  `PaperLib.ProbabilityTheory.isUniformRateOn_monotone_emp_avg`
- `PaperLib.ProbabilityTheory.integral_sq_avg2_le_of_centered`

## References

* [A. W. van der Vaart and J. A. Wellner,
  *Weak Convergence and Empirical Processes*][van_der_vaart_wellner_1996]
  (1996), Springer-Verlag, New York, doi:10.1007/978-1-4757-2545-2, ISBN 0-387-94640-3.
* [A. W. van der Vaart, *Asymptotic Statistics*][van_der_vaart_1998_asymptotic] (1998),
  Cambridge University Press, doi:10.1017/cbo9780511802256, ISBN 978-0-521-78450-4.
* [S. Boucheron, G. Lugosi, and P. Massart,
  *Concentration Inequalities*][boucheron_lugosi_massart_2013]
  (2013), Oxford University Press, doi:10.1093/acprof:oso/9780199535255.001.0001,
  ISBN 978-0-19-953525-5.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Uniform $O_{\mathbb{P}}(n^{-\alpha})$ Rates and Product Linear Representation -/

section UniformRates

/-- `F n z x` is uniformly $O_{\mathbb{P}}(n^{-\alpha})$ on `s : Set ℝ` under `P^{⊗ n}`:
for every `δ > 0`, there exist `M > 0` and `N : ℕ` such that for all `n ≥ N`, the complement
of `{z | ∀ x ∈ s, |F n z x| ≤ M * (n : ℝ) ^ (-α)}` has `P^{⊗ n}`-measure at most `δ`. -/
@[expose] def IsUniformRateOn {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ∀ n : ℕ, (Fin n → Ω) → ℝ → ℝ) (s : Set ℝ) (α : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, 0 < M ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (Measure.pi fun _ : Fin n ↦ P).real
      {z : Fin n → Ω | ¬ ∀ x ∈ s, |F n z x| ≤ M * (n : ℝ) ^ (-α)} ≤ δ

/-- Definitional expansion of `PaperLib.ProbabilityTheory.IsUniformRateOn`. -/
theorem isUniformRateOn_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ∀ n : ℕ, (Fin n → Ω) → ℝ → ℝ) (s : Set ℝ) (α : ℝ) :
    IsUniformRateOn P F s α ↔
      ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, 0 < M ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (Measure.pi fun _ : Fin n ↦ P).real
          {z : Fin n → Ω | ¬ ∀ x ∈ s, |F n z x| ≤ M * (n : ℝ) ^ (-α)} ≤ δ :=
  Iff.rfl

/-- Pointwise agreement on `s` preserves `PaperLib.ProbabilityTheory.IsUniformRateOn`. -/
theorem IsUniformRateOn.congr_on {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F G : ∀ n : ℕ, (Fin n → Ω) → ℝ → ℝ} {s : Set ℝ} {α : ℝ}
    (hFG : ∀ n z, ∀ x ∈ s, F n z x = G n z x)
    (hF : IsUniformRateOn P F s α) : IsUniformRateOn P G s α := by
  intro δ hδ
  obtain ⟨M, hM, N, hN⟩ := hF δ hδ
  refine ⟨M, hM, N, fun n hn ↦ ?_⟩
  have heq : {z : Fin n → Ω | ¬ ∀ x ∈ s, |G n z x| ≤ M * (n : ℝ) ^ (-α)} =
      {z : Fin n → Ω | ¬ ∀ x ∈ s, |F n z x| ≤ M * (n : ℝ) ^ (-α)} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    refine not_congr ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
    · simpa only [hFG n z x hx] using h x hx
    · simpa only [← hFG n z x hx] using h x hx
  rw [heq]
  exact hN n hn

/-- Uniform $O_{\mathbb{P}}(n^{-\alpha})$ rate is monotone decreasing in the exponent `α`. -/
theorem IsUniformRateOn.mono_exponent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ∀ n : ℕ, (Fin n → Ω) → ℝ → ℝ} {s : Set ℝ} {α₁ α₂ : ℝ}
    (hα : α₁ ≤ α₂) (hF : IsUniformRateOn P F s α₂) : IsUniformRateOn P F s α₁ := by
  intro δ hδ
  obtain ⟨M, hM, N, hN⟩ := hF δ hδ
  refine ⟨M, hM, max N 1, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right N 1) hn
  have hpow : (n : ℝ) ^ (-α₂) ≤ (n : ℝ) ^ (-α₁) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg hα)
  have hsub : {z : Fin n → Ω | ¬ ∀ x ∈ s, |F n z x| ≤ M * (n : ℝ) ^ (-α₁)} ⊆
      {z : Fin n → Ω | ¬ ∀ x ∈ s, |F n z x| ≤ M * (n : ℝ) ^ (-α₂)} :=
    fun z hz hok ↦ hz fun x hx ↦ (hok x hx).trans (mul_le_mul_of_nonneg_left hpow hM.le)
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (hN n (le_trans (le_max_left N 1) hn))

/-- Uniform $O_{\mathbb{P}}(n^{-\alpha})$ rate is preserved under constant scaling. -/
theorem IsUniformRateOn.const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ∀ n : ℕ, (Fin n → Ω) → ℝ → ℝ} {s : Set ℝ} {α : ℝ} (C : ℝ)
    (hF : IsUniformRateOn P F s α) :
    IsUniformRateOn P (fun n z x ↦ C * F n z x) s α := by
  intro δ hδ
  obtain ⟨M, hM, N, hN⟩ := hF δ hδ
  refine ⟨(|C| + 1) * M, by positivity, N, fun n hn ↦ ?_⟩
  have hsub :
      {z : Fin n → Ω | ¬ ∀ x ∈ s, |C * F n z x| ≤ (|C| + 1) * M * (n : ℝ) ^ (-α)} ⊆
        {z : Fin n → Ω | ¬ ∀ x ∈ s, |F n z x| ≤ M * (n : ℝ) ^ (-α)} := by
    intro z hz hok
    refine hz fun x hx ↦ ?_
    rw [abs_mul]
    have hle := hok x hx
    have hC : |C| * |F n z x| ≤ (|C| + 1) * |F n z x| :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
    exact hC.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hle (by positivity))
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (hN n hn)

/-- Pointwise multiplication by a bounded deterministic function `g : ℝ → ℝ` (`∀ x ∈ s, |g x| ≤ C`)
preserves `IsUniformRateOn P F s α`. -/
theorem IsUniformRateOn.mul_det_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ∀ n : ℕ, (Fin n → Ω) → ℝ → ℝ} (g : ℝ → ℝ) {s : Set ℝ}
    {C α : ℝ} (hg : ∀ x ∈ s, |g x| ≤ C) (hF : IsUniformRateOn P F s α) :
    IsUniformRateOn P (fun n z x ↦ g x * F n z x) s α := by
  intro δ hδ
  obtain ⟨M, hM, N, hN⟩ := hF δ hδ
  refine ⟨(max C 0 + 1) * M, by positivity, N, fun n hn ↦ ?_⟩
  have hsub :
      {z : Fin n → Ω | ¬ ∀ x ∈ s, |g x * F n z x| ≤ (max C 0 + 1) * M * (n : ℝ) ^ (-α)} ⊆
        {z : Fin n → Ω | ¬ ∀ x ∈ s, |F n z x| ≤ M * (n : ℝ) ^ (-α)} := by
    intro z hz hok
    refine hz fun x hx ↦ ?_
    rw [abs_mul]
    have hle := hok x hx
    have hg1 : |g x| ≤ max C 0 + 1 := (hg x hx).trans ((le_max_left C 0).trans (by linarith))
    have hmul := mul_le_mul hg1 hle (abs_nonneg _) (by positivity)
    exact hmul.trans_eq (by ring)
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (hN n hn)

/-- Uniform $O_{\mathbb{P}}(n^{-\alpha})$ rate is closed under pointwise addition. -/
theorem IsUniformRateOn.add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F G : ∀ n : ℕ, (Fin n → Ω) → ℝ → ℝ} {s : Set ℝ} {α : ℝ}
    (hF : IsUniformRateOn P F s α) (hG : IsUniformRateOn P G s α) :
    IsUniformRateOn P (fun n z x ↦ F n z x + G n z x) s α := by
  intro δ hδ
  obtain ⟨M₁, hM₁, N₁, hN₁⟩ := hF (δ / 2) (half_pos hδ)
  obtain ⟨M₂, hM₂, N₂, hN₂⟩ := hG (δ / 2) (half_pos hδ)
  refine ⟨M₁ + M₂, add_pos hM₁ hM₂, max N₁ N₂, fun n hn ↦ ?_⟩
  let A : Set (Fin n → Ω) := {z | ¬ ∀ x ∈ s, |F n z x| ≤ M₁ * (n : ℝ) ^ (-α)}
  let B : Set (Fin n → Ω) := {z | ¬ ∀ x ∈ s, |G n z x| ≤ M₂ * (n : ℝ) ^ (-α)}
  have hsub : {z : Fin n → Ω | ¬ ∀ x ∈ s, |F n z x + G n z x| ≤ (M₁ + M₂) * (n : ℝ) ^ (-α)} ⊆
      A ∪ B := by
    intro z hz
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hFok : ∀ x ∈ s, |F n z x| ≤ M₁ * (n : ℝ) ^ (-α) := by
      by_contra hbad; exact hnot.1 hbad
    have hGok : ∀ x ∈ s, |G n z x| ≤ M₂ * (n : ℝ) ^ (-α) := by
      by_contra hbad; exact hnot.2 hbad
    refine hz fun x hx ↦ (abs_add_le _ _).trans ?_
    rw [add_mul]
    exact add_le_add (hFok x hx) (hGok x hx)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le A B).trans ?_)
  linarith [hN₁ n (le_trans (le_max_left _ _) hn), hN₂ n (le_trans (le_max_right _ _) hn)]

/-- Uniform $O_{\mathbb{P}}(n^{-\alpha})$ rate is closed under pointwise subtraction. -/
theorem IsUniformRateOn.sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F G : ∀ n : ℕ, (Fin n → Ω) → ℝ → ℝ} {s : Set ℝ} {α : ℝ}
    (hF : IsUniformRateOn P F s α) (hG : IsUniformRateOn P G s α) :
    IsUniformRateOn P (fun n z x ↦ F n z x - G n z x) s α := by
  simpa only [sub_eq_add_neg, neg_one_mul] using hF.add (hG.const_mul (-1))

/-- Uniform $O_{\mathbb{P}}(n^{-\alpha})$ and $O_{\mathbb{P}}(n^{-\beta})$ rates multiply to give
$O_{\mathbb{P}}(n^{-(\alpha + \beta)})$. -/
theorem IsUniformRateOn.mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F G : ∀ n : ℕ, (Fin n → Ω) → ℝ → ℝ} {s : Set ℝ} {α β : ℝ}
    (hF : IsUniformRateOn P F s α) (hG : IsUniformRateOn P G s β) :
    IsUniformRateOn P (fun n z x ↦ F n z x * G n z x) s (α + β) := by
  intro δ hδ
  obtain ⟨M₁, hM₁, N₁, hN₁⟩ := hF (δ / 2) (half_pos hδ)
  obtain ⟨M₂, hM₂, N₂, hN₂⟩ := hG (δ / 2) (half_pos hδ)
  refine ⟨M₁ * M₂, mul_pos hM₁ hM₂, max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
    (le_trans (le_max_right _ _) hn))
  let A : Set (Fin n → Ω) := {z | ¬ ∀ x ∈ s, |F n z x| ≤ M₁ * (n : ℝ) ^ (-α)}
  let B : Set (Fin n → Ω) := {z | ¬ ∀ x ∈ s, |G n z x| ≤ M₂ * (n : ℝ) ^ (-β)}
  have hsub :
      {z : Fin n → Ω | ¬ ∀ x ∈ s, |F n z x * G n z x| ≤ (M₁ * M₂) * (n : ℝ) ^ (-(α + β))} ⊆
        A ∪ B := by
    intro z hz
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hFok : ∀ x ∈ s, |F n z x| ≤ M₁ * (n : ℝ) ^ (-α) := by
      by_contra hbad; exact hnot.1 hbad
    have hGok : ∀ x ∈ s, |G n z x| ≤ M₂ * (n : ℝ) ^ (-β) := by
      by_contra hbad; exact hnot.2 hbad
    refine hz fun x hx ↦ ?_
    rw [abs_mul, neg_add, Real.rpow_add hn_pos]
    calc |F n z x| * |G n z x|
        ≤ (M₁ * (n : ℝ) ^ (-α)) * (M₂ * (n : ℝ) ^ (-β)) :=
          mul_le_mul (hFok x hx) (hGok x hx) (abs_nonneg _) (by positivity)
      _ = M₁ * M₂ * ((n : ℝ) ^ (-α) * (n : ℝ) ^ (-β)) := by ring
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le A B).trans ?_)
  linarith [hN₁ n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn),
    hN₂ n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)]

/-- Any uniform $O_{\mathbb{P}}(n^{-\alpha})$ process with `α > 0` converges uniformly on `s` to
`0` in probability. -/
theorem IsUniformRateOn.tendsto_uniform_in_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ∀ n : ℕ, (Fin n → Ω) → ℝ → ℝ} {s : Set ℝ} {α : ℝ}
    (hα : 0 < α) (hF : IsUniformRateOn P F s α) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Ω | ¬ ∀ x ∈ s, |F n z x| ≤ ε})
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨M, hM, N₁, hN₁⟩ := hF (δ / 2) (half_pos hδ)
  have hlim : Tendsto (fun n : ℕ ↦ M * (n : ℝ) ^ (-α)) atTop (𝓝 0) :=
    mul_zero M ▸ ((tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop).const_mul M
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hle_eps : M * (n : ℝ) ^ (-α) ≤ ε := by
    have hdist := hN₂ n (le_trans (le_max_right _ _) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact hdist.le
  have hsub : {z : Fin n → Ω | ¬ ∀ x ∈ s, |F n z x| ≤ ε} ⊆
      {z : Fin n → Ω | ¬ ∀ x ∈ s, |F n z x| ≤ M * (n : ℝ) ^ (-α)} :=
    fun z hz hok ↦ hz fun x hx ↦ (hok x hx).trans hle_eps
  exact lt_of_le_of_lt
    ((measureReal_mono hsub (measure_ne_top _ _)).trans
      (hN₁ n (le_trans (le_max_left _ _) hn)))
    (half_lt_self hδ)

/-- Any uniform $O_{\mathbb{P}}(n^{-\alpha})$ process with `α > 0` converges uniformly on `s` to
`0` in probability (exact `≤ δ` eventually form). -/
theorem IsUniformRateOn.eventually_measureReal_le_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : ∀ n : ℕ, (Fin n → Ω) → ℝ → ℝ} {s : Set ℝ}
    {α : ℝ} (hα : 0 < α) (hF : IsUniformRateOn P F s α) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (Measure.pi fun _ : Fin n ↦ P).real
      {z : Fin n → Ω | ¬ ∀ x ∈ s, |F n z x| ≤ ε} ≤ δ :=
  ((hF.tendsto_uniform_in_prob hα hε).eventually (Iio_mem_nhds hδ)).mono fun _ h ↦ h.le

/-- Any uniform $O_{\mathbb{P}}(n^{-\alpha})$ process with `1 / 2 < α` is uniformly
$o_{\mathbb{P}}(n^{-1/2})$ on `s`. -/
theorem IsUniformRateOn.tendsto_sqrt_mul_uniform_in_prob {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : ∀ n : ℕ, (Fin n → Ω) → ℝ → ℝ} {s : Set ℝ}
    {α : ℝ} (hα : (1 / 2 : ℝ) < α) (hF : IsUniformRateOn P F s α) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Ω | ¬ ∀ x ∈ s, √(n : ℝ) * |F n z x| ≤ ε})
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hβ : 0 < α - (1 / 2 : ℝ) := sub_pos.mpr hα
  obtain ⟨M, hM, N₁, hN₁⟩ := hF (δ / 2) (half_pos hδ)
  have hlim : Tendsto (fun n : ℕ ↦ M * (n : ℝ) ^ (-(α - (1 / 2 : ℝ)))) atTop (𝓝 0) :=
    mul_zero M ▸ ((tendsto_rpow_neg_atTop hβ).comp tendsto_natCast_atTop_atTop).const_mul M
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  refine ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hle_eps : M * (n : ℝ) ^ (-(α - (1 / 2 : ℝ))) ≤ ε := by
    have hdist := hN₂ n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact hdist.le
  have hsub :
      {z : Fin n → Ω | ¬ ∀ x ∈ s, √(n : ℝ) * |F n z x| ≤ ε} ⊆
        {z : Fin n → Ω | ¬ ∀ x ∈ s, |F n z x| ≤ M * (n : ℝ) ^ (-α)} := by
    intro z hz hok
    refine hz fun x hx ↦ ?_
    have h1 := mul_le_mul_of_nonneg_left (hok x hx) (Real.sqrt_nonneg n)
    have hpow : √(n : ℝ) * (n : ℝ) ^ (-α) = (n : ℝ) ^ (-(α - (1 / 2 : ℝ))) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]
      congr 1; ring
    have h2 : √(n : ℝ) * (M * (n : ℝ) ^ (-α)) = M * (n : ℝ) ^ (-(α - (1 / 2 : ℝ))) := by
      rw [← mul_assoc, mul_comm (√(n : ℝ)) M, mul_assoc, hpow]
    exact (h1.trans_eq h2).trans hle_eps
  exact lt_of_le_of_lt
    ((measureReal_mono hsub (measure_ne_top _ _)).trans
      (hN₁ n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)))
    (half_lt_self hδ)

/-- Product linear representation transfer: if `A_hat` and `B_hat` admit uniform
$O_{\mathbb{P}}(n^{-\alpha})$ linear representations around bounded functions `A, B` on `s` with
remainders of uniform rate $O_{\mathbb{P}}(n^{-\beta})$, where `0 ≤ α` and `β ≤ 2 * α`, then
`A_hat * B_hat` admits the product linear representation `(A_hat - A) * B + A * (B_hat - B)` with
uniform $O_{\mathbb{P}}(n^{-\alpha})$ error and $O_{\mathbb{P}}(n^{-\beta})$ remainder. -/
theorem IsUniformRateOn.product_linear_rep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A_hat B_hat : ∀ n : ℕ, (Fin n → Ω) → ℝ → ℝ} {A B : ℝ → ℝ}
    {ηA ηB : Ω → ℝ → ℝ} {s : Set ℝ} {CA CB α β : ℝ}
    (hA_bd : ∀ x ∈ s, |A x| ≤ CA) (hB_bd : ∀ x ∈ s, |B x| ≤ CB)
    (hA_rate : IsUniformRateOn P (fun n z x ↦ A_hat n z x - A x) s α)
    (hB_rate : IsUniformRateOn P (fun n z x ↦ B_hat n z x - B x) s α)
    (hA_rem : IsUniformRateOn P
      (fun n z x ↦ (A_hat n z x - A x) - (n : ℝ)⁻¹ * ∑ k : Fin n, ηA (z k) x) s β)
    (hB_rem : IsUniformRateOn P
      (fun n z x ↦ (B_hat n z x - B x) - (n : ℝ)⁻¹ * ∑ k : Fin n, ηB (z k) x) s β)
    (hα : 0 ≤ α) (hβ : β ≤ 2 * α) :
    IsUniformRateOn P (fun n z x ↦ A_hat n z x * B_hat n z x - A x * B x) s α ∧
      IsUniformRateOn P (fun n z x ↦
        (A_hat n z x * B_hat n z x - A x * B x) -
          (n : ℝ)⁻¹ * ∑ k : Fin n, (B x * ηA (z k) x + A x * ηB (z k) x)) s β := by
  have hprod : IsUniformRateOn P
      (fun n z x ↦ (A_hat n z x - A x) * (B_hat n z x - B x)) s (α + α) :=
    hA_rate.mul hB_rate
  have htot_eq :
      (fun n (z : Fin n → Ω) x ↦ A_hat n z x * B_hat n z x - A x * B x) =
      fun n z x ↦ (B x * (A_hat n z x - A x) + A x * (B_hat n z x - B x)) +
        (A_hat n z x - A x) * (B_hat n z x - B x) := by
    ext n z x; ring
  have hrem_eq :
      (fun n (z : Fin n → Ω) x ↦ (A_hat n z x * B_hat n z x - A x * B x) -
        (n : ℝ)⁻¹ * ∑ k : Fin n, (B x * ηA (z k) x + A x * ηB (z k) x)) =
      fun n z x ↦ (B x * ((A_hat n z x - A x) - (n : ℝ)⁻¹ * ∑ k : Fin n, ηA (z k) x) +
        A x * ((B_hat n z x - B x) - (n : ℝ)⁻¹ * ∑ k : Fin n, ηB (z k) x)) +
        (A_hat n z x - A x) * (B_hat n z x - B x) := by
    ext n z x
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  refine ⟨?_, ?_⟩
  · rw [htot_eq]
    exact ((hA_rate.mul_det_left B hB_bd).add (hB_rate.mul_det_left A hA_bd)).add
      (hprod.mono_exponent (by linarith))
  · rw [hrem_eq]
    exact ((hA_rem.mul_det_left B hB_bd).add (hB_rem.mul_det_left A hA_bd)).add
      (hprod.mono_exponent (by linarith))

/-- Deterministic finite-grid uniform approximation bound for monotone functions on `[a, τ]`. -/
theorem monotone_uniform_grid_bound {a τ : ℝ} (haτ : a ≤ τ) {M : ℕ} (hM : 0 < M)
    {f g : ℝ → ℝ} (hf : MonotoneOn f (Set.Icc a τ)) (hg : MonotoneOn g (Set.Icc a τ))
    {D G : ℝ} (hG_nonneg : 0 ≤ G)
    (hgrid : ∀ r : ℕ, r ≤ M →
      |f (a + ((r : ℝ) / (M : ℝ)) * (τ - a)) - g (a + ((r : ℝ) / (M : ℝ)) * (τ - a))| ≤ D)
    (hstep : ∀ r : ℕ, r < M →
      g (a + (((r + 1 : ℕ) : ℝ) / (M : ℝ)) * (τ - a)) -
        g (a + ((r : ℝ) / (M : ℝ)) * (τ - a)) ≤ G) :
    ∀ x ∈ Set.Icc a τ, |f x - g x| ≤ D + G := by
  let u : ℕ → ℝ := fun r ↦ a + ((r : ℝ) / (M : ℝ)) * (τ - a)
  have hu_mem : ∀ r : ℕ, r ≤ M → u r ∈ Set.Icc a τ := fun r hr ↦ by
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have h0 : 0 ≤ ((r : ℝ) / (M : ℝ)) * (τ - a) :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg r) hM_pos.le) (sub_nonneg.mpr haτ)
    have h1 : ((r : ℝ) / (M : ℝ)) * (τ - a) ≤ τ - a :=
      mul_le_of_le_one_left (sub_nonneg.mpr haτ) ((div_le_one hM_pos).mpr (Nat.cast_le.mpr hr))
    exact ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩
  intro x hx
  rcases eq_or_lt_of_le haτ with rfl | hlt
  · have hxa : x = u 0 := by
      have : x = a := le_antisymm hx.2 hx.1
      simp [u, this]
    rw [hxa]
    exact (hgrid 0 (Nat.zero_le M)).trans (le_add_of_nonneg_right hG_nonneg)
  · have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hlen_pos : 0 < τ - a := sub_pos.mpr hlt
    let t : ℝ := (x - a) / (τ - a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hlen_pos.le
    have ht1 : t ≤ 1 := (div_le_one hlen_pos).mpr (sub_le_sub_right hx.2 a)
    let r : ℕ := Nat.floor (t * (M : ℝ))
    have hrM : r ≤ M := Nat.floor_le_of_le (mul_le_of_le_one_left hM_pos.le ht1)
    rcases eq_or_lt_of_le hrM with hr_eq | hr_lt
    · have ht_ge1 : 1 ≤ t := by
        by_contra! hlt_one
        have hfl : r < M := (Nat.floor_lt (mul_nonneg ht0 hM_pos.le)).mpr <| by
          simpa only [one_mul] using mul_lt_mul_of_pos_right hlt_one hM_pos
        exact absurd hfl hr_eq.not_lt
      have hxt : x = u M := by
        have ht_eq : t = 1 := le_antisymm ht1 ht_ge1
        dsimp only [u]
        rw [div_self hM_pos.ne', one_mul]
        have : x - a = τ - a := by
          have := congrArg (· * (τ - a)) ht_eq
          rwa [div_mul_cancel₀ _ hlen_pos.ne', one_mul] at this
        linarith
      rw [hxt]
      exact (hgrid M (le_refl M)).trans (le_add_of_nonneg_right hG_nonneg)
    · have hlt_r1 : t * (M : ℝ) < ((r + 1 : ℕ) : ℝ) := by
        simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (t * (M : ℝ))
      have hle_r : (r : ℝ) ≤ t * (M : ℝ) := Nat.floor_le (mul_nonneg ht0 hM_pos.le)
      have hur_x : u r ≤ x := by
        dsimp only [u]
        have h1 : ((r : ℝ) / (M : ℝ)) * (τ - a) ≤ t * (τ - a) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
          exact (mul_le_mul_of_nonneg_right hle_r hlen_pos.le).trans_eq (by ring)
        have h2 : t * (τ - a) = x - a := div_mul_cancel₀ _ hlen_pos.ne'
        linarith
      have hx_ur1 : x ≤ u (r + 1) := by
        dsimp only [u]
        have h1 : t ≤ ((r + 1 : ℕ) : ℝ) / (M : ℝ) := (le_div_iff₀ hM_pos).mpr hlt_r1.le
        have h2 : t * (τ - a) ≤ (((r + 1 : ℕ) : ℝ) / (M : ℝ)) * (τ - a) :=
          mul_le_mul_of_nonneg_right h1 hlen_pos.le
        have h3 : t * (τ - a) = x - a := div_mul_cancel₀ _ hlen_pos.ne'
        linarith
      have hur_mem := hu_mem r hrM
      have hur1_mem := hu_mem (r + 1) hr_lt
      have hupper : f x - g x ≤ D + G := by
        have hfx : f x ≤ f (u (r + 1)) := hf hx hur1_mem hx_ur1
        have hgx : g (u r) ≤ g x := hg hur_mem hx hur_x
        have hd : f (u (r + 1)) - g (u (r + 1)) ≤ D :=
          (le_abs_self _).trans (hgrid (r + 1) hr_lt)
        have hs : g (u (r + 1)) - g (u r) ≤ G := hstep r hr_lt
        linarith
      have hlower : -(D + G) ≤ f x - g x := by
        have hfx : f (u r) ≤ f x := hf hur_mem hx hur_x
        have hgx : g x ≤ g (u (r + 1)) := hg hx hur1_mem hx_ur1
        have hd : -(f (u r) - g (u r)) ≤ D := (neg_le_abs _).trans (hgrid r hrM)
        have hs : g (u (r + 1)) - g (u r) ≤ G := hstep r hr_lt
        linarith
      exact abs_le.mpr ⟨hlower, hupper⟩

private lemma measureReal_pi_avg_ge_le_variance_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {f : Ω → ℝ} (hf : MemLp f 2 P) {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Ω | t ≤ |(n : ℝ)⁻¹ * ∑ k : Fin n, f (z k) - ∫ ω, f ω ∂P|} ≤
      Var[f; P] / ((n : ℝ) * t ^ 2) := by
  let Pn : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ P
  let S : (Fin n → Ω) → ℝ := fun z ↦ ∑ k : Fin n, f (z k)
  let X : (Fin n → Ω) → ℝ := fun z ↦ (n : ℝ)⁻¹ * S z
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcoord : ∀ k : Fin n, MemLp (fun z : Fin n → Ω ↦ f (z k)) 2 Pn := fun k ↦
    hf.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ P) k)
  have hS_mem : MemLp S 2 Pn := by
    have hsum : ∀ s : Finset (Fin n),
        MemLp (fun z : Fin n → Ω ↦ ∑ k ∈ s, f (z k)) 2 Pn := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simpa only [Finset.sum_insert ha, Pi.add_def] using (hcoord a).add ih
    exact hsum Finset.univ
  have hX_mem : MemLp X 2 Pn := hS_mem.const_mul (n : ℝ)⁻¹
  have hS_int_each : ∀ k : Fin n, Integrable (fun z : Fin n → Ω ↦ f (z k)) Pn := fun k ↦
    (hcoord k).integrable one_le_two
  have hmean_each : ∀ k : Fin n, ∫ z : Fin n → Ω, f (z k) ∂Pn = ∫ ω, f ω ∂P := fun k ↦
    integral_comp_eval hf.aestronglyMeasurable
  have hX_mean : ∫ z, X z ∂Pn = ∫ ω, f ω ∂P := by
    simp only [X, S, integral_const_mul]
    rw [integral_finsetSum Finset.univ fun k _ ↦ hS_int_each k]
    simp only [hmean_each, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hS_var : Var[S; Pn] = (n : ℝ) * Var[f; P] := by
    have hsum : (∑ k : Fin n, fun z : Fin n → Ω ↦ f (z k)) = S := by
      ext z; simp only [S, Finset.sum_apply]
    rw [← hsum, variance_sum_pi (μ := fun _ : Fin n ↦ P) (X := fun _ ↦ f) fun _ ↦ hf]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hX_var : Var[X; Pn] = Var[f; P] / (n : ℝ) := by
    rw [show X = fun z ↦ (n : ℝ)⁻¹ * S z from rfl, variance_const_mul, hS_var]
    field_simp [hn_pos.ne']
  have hcheb := meas_ge_le_variance_div_sq hX_mem ht
  rw [hX_mean, hX_var] at hcheb
  refine ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (by positivity)) ?_
  simpa only [X, S, div_div] using hcheb

/-- Uniform $O_{\mathbb{P}}(n^{-1/3})$ convergence of empirical averages of bounded monotone
processes with Lipschitz mean on `[a, τ]`. -/
theorem isUniformRateOn_monotone_emp_avg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {φ : Ω → ℝ → ℝ} {a τ Lφ : ℝ} (haτ : a ≤ τ)
    (C₀ : ℝ) (hLφ : 0 ≤ Lφ)
    (hbd : ∀ ω x, x ∈ Set.Icc a τ → |φ ω x| ≤ C₀)
    (hmono : ∀ ω, MonotoneOn (φ ω) (Set.Icc a τ))
    (hmeas : ∀ x ∈ Set.Icc a τ, Measurable (fun ω ↦ φ ω x))
    (hLip : ∀ u v, u ∈ Set.Icc a τ → v ∈ Set.Icc a τ → u ≤ v →
      (∫ ω, φ ω v ∂P) - (∫ ω, φ ω u ∂P) ≤ Lφ * (v - u)) :
    IsUniformRateOn P
      (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦
        (n : ℝ)⁻¹ * ∑ k : Fin n, φ (z k) x - ∫ ω, φ ω x ∂P)
      (Set.Icc a τ) (1 / 3 : ℝ) := by
  intro δ hδ
  let M₀ : ℝ := max (2 * Lφ * (τ - a) + 1) (2 * √(3 * (C₀ ^ 2 + 1) / δ) + 1)
  have hM₀_pos : 0 < M₀ := by positivity
  have hM₀_half : 0 < M₀ / 2 := half_pos hM₀_pos
  have hM₀_half_sq : 0 < (M₀ / 2) ^ 2 := sq_pos_of_pos hM₀_half
  refine ⟨M₀, hM₀_pos, 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn13_pos : 0 < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  let M : ℕ := Nat.ceil ((n : ℝ) ^ (1 / 3 : ℝ))
  have hM_pos : 0 < M := Nat.ceil_pos.mpr hn13_pos
  have hM_ge : (n : ℝ) ^ (1 / 3 : ℝ) ≤ M := Nat.le_ceil _
  have hM_le : (M : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) + 1 := by
    have hlt := Nat.ceil_lt_add_one hn13_pos.le
    linarith
  have hM1_le : (M : ℝ) + 1 ≤ 3 * (n : ℝ) ^ (1 / 3 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    linarith
  let u : ℕ → ℝ := fun r ↦ a + ((r : ℝ) / (M : ℝ)) * (τ - a)
  have hu_mem : ∀ r : ℕ, r ≤ M → u r ∈ Set.Icc a τ := fun r hr ↦ by
    have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
    have h0 : 0 ≤ ((r : ℝ) / (M : ℝ)) * (τ - a) :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg r) hMp.le) (sub_nonneg.mpr haτ)
    have h1 : ((r : ℝ) / (M : ℝ)) * (τ - a) ≤ τ - a :=
      mul_le_of_le_one_left (sub_nonneg.mpr haτ) ((div_le_one hMp).mpr (Nat.cast_le.mpr hr))
    exact ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩
  have hstep : ∀ r : ℕ, r < M →
      (∫ ω, φ ω (u (r + 1)) ∂P) - (∫ ω, φ ω (u r) ∂P) ≤
        (M₀ / 2) * (n : ℝ) ^ (-(1 / 3 : ℝ)) :=
    fun r hr ↦ by
      have hur1 := hu_mem (r + 1) hr
      have hur := hu_mem r hr.le
      have hur_le : u r ≤ u (r + 1) := by
        dsimp only [u]
        have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
        have h1 : (r : ℝ) / (M : ℝ) ≤ ((r + 1 : ℕ) : ℝ) / (M : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ r) hMp.le
        linarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr haτ)]
      have hdiff : u (r + 1) - u r = (τ - a) / (M : ℝ) := by
        dsimp only [u]
        rw [Nat.cast_add, Nat.cast_one]
        ring
      have h1 := (hLip (u r) (u (r + 1)) hur hur1 hur_le).trans_eq (by rw [hdiff])
      have h2 : Lφ * ((τ - a) / (M : ℝ)) ≤ Lφ * (τ - a) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
        rw [div_eq_mul_inv, Real.rpow_neg hn_pos.le (1 / 3 : ℝ)]
        have hinv : (M : ℝ)⁻¹ ≤ ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ :=
          inv_anti₀ hn13_pos hM_ge
        calc Lφ * ((τ - a) * (M : ℝ)⁻¹)
            ≤ Lφ * ((τ - a) * ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hinv (sub_nonneg.mpr haτ)) hLφ
          _ = Lφ * (τ - a) * ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by ring
      have h4 : Lφ * (τ - a) ≤ M₀ / 2 := by
        have : 2 * Lφ * (τ - a) + 1 ≤ M₀ := le_max_left _ _
        linarith
      calc (∫ ω, φ ω (u (r + 1)) ∂P) - (∫ ω, φ ω (u r) ∂P)
          ≤ Lφ * (τ - a) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := h1.trans h2
        _ ≤ (M₀ / 2) * (n : ℝ) ^ (-(1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hn_pos.le _)
  let F : (Fin n → Ω) → ℝ → ℝ :=
    fun z x ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, φ (z k) x - ∫ ω, φ ω x ∂P
  let E_grid : ℕ → Set (Fin n → Ω) :=
    fun r ↦ {z : Fin n → Ω | (M₀ / 2) * (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ |F z (u r)|}
  have hsub :
      {z : Fin n → Ω | ¬ ∀ x ∈ Set.Icc a τ, |F z x| ≤ M₀ * (n : ℝ) ^ (-(1 / 3 : ℝ))} ⊆
        ⋃ r ∈ Finset.range (M + 1), E_grid r := by
    intro z hz
    by_contra hnot
    rw [Set.mem_iUnion₂, not_exists] at hnot
    have hgrid : ∀ r : ℕ, r ≤ M → |F z (u r)| ≤ (M₀ / 2) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
      intro r hr
      have hnr := hnot r
      rw [not_exists] at hnr
      exact lt_of_not_ge (hnr (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))) |>.le
    have hf_mono : MonotoneOn (fun x ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, φ (z k) x) (Set.Icc a τ) :=
      fun x₁ hx₁ x₂ hx₂ hle ↦ mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun k _ ↦ hmono (z k) hx₁ hx₂ hle) (inv_nonneg.mpr hn_pos.le)
    have hg_mono : MonotoneOn (fun x ↦ ∫ ω, φ ω x ∂P) (Set.Icc a τ) :=
      fun x₁ hx₁ x₂ hx₂ hle ↦ by
        have hint1 : Integrable (fun ω ↦ φ ω x₁) P :=
          Integrable.of_bound (hmeas x₁ hx₁).aestronglyMeasurable C₀
            (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hbd ω x₁ hx₁))
        have hint2 : Integrable (fun ω ↦ φ ω x₂) P :=
          Integrable.of_bound (hmeas x₂ hx₂).aestronglyMeasurable C₀
            (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hbd ω x₂ hx₂))
        exact integral_mono hint1 hint2 fun ω ↦ hmono ω hx₁ hx₂ hle
    have hbound := monotone_uniform_grid_bound haτ hM_pos hf_mono hg_mono (by positivity)
      hgrid hstep
    refine hz fun x hx ↦ (hbound x hx).trans_eq (by ring)
  have hgrid_meas : ∀ r ∈ Finset.range (M + 1),
      (Measure.pi fun _ : Fin n ↦ P).real (E_grid r) ≤
        (C₀ ^ 2 + 1) / ((M₀ / 2) ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ)) := by
    intro r hr
    have hrM : r ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hur := hu_mem r hrM
    have hmemLp : MemLp (fun ω ↦ φ ω (u r)) 2 P :=
      memLp_of_bounded (a := -C₀) (b := C₀) (.of_forall fun ω ↦ abs_le.mp (hbd ω (u r) hur))
        (hmeas (u r) hur).aestronglyMeasurable 2
    have hvar : Var[fun ω ↦ φ ω (u r); P] ≤ C₀ ^ 2 := by
      have hv := variance_le_sq_of_bounded (a := -C₀) (b := C₀) (μ := P)
        (.of_forall fun ω ↦ abs_le.mp (hbd ω (u r) hur)) (hmeas (u r) hur).aemeasurable
      nlinarith
    have hδ_pos : 0 < (M₀ / 2) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
    have hcheb := measureReal_pi_avg_ge_le_variance_div hn hmemLp hδ_pos
    refine hcheb.trans ?_
    have hdenom :
        (n : ℝ) * ((M₀ / 2) * (n : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 =
          (M₀ / 2) ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ) := by
      have h1 : (n : ℝ) * ((n : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 = (n : ℝ) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_two ((n : ℝ) ^ (-(1 / 3 : ℝ))), ← Real.rpow_mul hn_pos.le]
        nth_rw 1 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]
        congr 1; norm_num
      calc (n : ℝ) * ((M₀ / 2) * (n : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2
          = (M₀ / 2) ^ 2 * ((n : ℝ) * ((n : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2) := by ring
        _ = (M₀ / 2) ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ) := by rw [h1]
    rw [hdenom]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hunion :
      (Measure.pi fun _ : Fin n ↦ P).real (⋃ r ∈ Finset.range (M + 1), E_grid r) ≤
        ((M : ℝ) + 1) * ((C₀ ^ 2 + 1) / ((M₀ / 2) ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ))) := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    refine (measure_biUnion_finset_le (Finset.range (M + 1)) E_grid).trans ?_
    have hsum_le : ∑ r ∈ Finset.range (M + 1), (Measure.pi fun _ : Fin n ↦ P) (E_grid r) ≤
        ∑ _r ∈ Finset.range (M + 1),
          ENNReal.ofReal ((C₀ ^ 2 + 1) / ((M₀ / 2) ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ))) := by
      refine Finset.sum_le_sum fun r hr ↦ ?_
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (hgrid_meas r hr)
    refine hsum_le.trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      Nat.cast_add, Nat.cast_one]
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans (hunion.trans ?_)
  have h1 : ((M : ℝ) + 1) * ((C₀ ^ 2 + 1) / ((M₀ / 2) ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ))) ≤
      (3 * (n : ℝ) ^ (1 / 3 : ℝ)) *
        ((C₀ ^ 2 + 1) / ((M₀ / 2) ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ))) :=
    mul_le_mul_of_nonneg_right hM1_le (by positivity)
  have h2 : (3 * (n : ℝ) ^ (1 / 3 : ℝ)) *
      ((C₀ ^ 2 + 1) / ((M₀ / 2) ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ))) =
      3 * (C₀ ^ 2 + 1) / (M₀ / 2) ^ 2 := by
    field_simp [hn13_pos.ne', hM₀_half.ne']
  have h3 : 3 * (C₀ ^ 2 + 1) / (M₀ / 2) ^ 2 ≤ δ := by
    have hM₀_ge : 2 * √(3 * (C₀ ^ 2 + 1) / δ) + 1 ≤ M₀ := le_max_right _ _
    have hsq_pos : 0 ≤ 3 * (C₀ ^ 2 + 1) / δ := by positivity
    have hhalf : √(3 * (C₀ ^ 2 + 1) / δ) < M₀ / 2 := by linarith
    have hsq : 3 * (C₀ ^ 2 + 1) / δ < (M₀ / 2) ^ 2 := by
      simpa only [Real.sq_sqrt hsq_pos] using
        sq_lt_sq' (by linarith [Real.sqrt_nonneg (3 * (C₀ ^ 2 + 1) / δ)]) hhalf
    rw [div_le_iff₀ (by positivity)]
    have hmul : 3 * (C₀ ^ 2 + 1) < (M₀ / 2) ^ 2 * δ := (div_lt_iff₀ hδ).mp hsq
    nlinarith
  exact h1.trans (h2.le.trans h3)

private lemma four_tuple_has_singleton_or_pair {n : ℕ} (a b c d : Fin n) :
    (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∨
    (b ≠ a ∧ b ≠ c ∧ b ≠ d) ∨
    (c ≠ a ∧ c ≠ b ∧ c ≠ d) ∨
    (d ≠ a ∧ d ≠ b ∧ d ≠ c) ∨
    ((a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
  omega

private lemma piFinSuccAbove_symm_self {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (a : Fin (m + 1)) (x : Ω) (y : Fin m → Ω) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Ω) a).symm (x, y) a = x := by
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
  exact Fin.insertNth_apply_same (α := fun _ : Fin (m + 1) ↦ Ω) a x y

private lemma piFinSuccAbove_symm_congr {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {a b : Fin (m + 1)} (hab : b ≠ a) (x₁ x₂ : Ω) (y : Fin m → Ω) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Ω) a).symm (x₁, y) b =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Ω) a).symm (x₂, y) b := by
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hab
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
  exact (Fin.insertNth_apply_succAbove (α := fun _ : Fin (m + 1) ↦ Ω) a x₁ y j).trans
    (Fin.insertNth_apply_succAbove (α := fun _ : Fin (m + 1) ↦ Ω) a x₂ y j).symm

private lemma integral_pi_singleton_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (idx : Fin (m + 1))
    {H : (Fin (m + 1) → Ω) → ℝ} (hH_meas : Measurable H) (hH_bd : ∃ M : ℝ, ∀ z, |H z| ≤ M)
    (hsingle : ∀ y : Fin m → Ω,
      ∫ x : Ω,
        H ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Ω) idx).symm (x, y)) ∂P = 0) :
    ∫ z : Fin (m + 1) → Ω, H z ∂(Measure.pi fun _ : Fin (m + 1) ↦ P) = 0 := by
  let Pn := Measure.pi fun _ : Fin (m + 1) ↦ P
  let Pm := Measure.pi fun _ : Fin m ↦ P
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Ω) idx
  have hmp : MeasurePreserving e Pn (P.prod Pm) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ P) idx
  have hinv : (fun z : Fin (m + 1) → Ω ↦ H z) = fun z ↦ H (e.symm (e z)) :=
    funext fun z ↦ congrArg H (e.left_inv z).symm
  rw [hinv, hmp.integral_comp' (g := fun p : Ω × (Fin m → Ω) ↦ H (e.symm p))]
  obtain ⟨M, hM⟩ := hH_bd
  have hF_meas : Measurable (fun p : Ω × (Fin m → Ω) ↦ H (e.symm p)) :=
    hH_meas.comp e.symm.measurable
  have hF_int : Integrable (fun p : Ω × (Fin m → Ω) ↦ H (e.symm p)) (P.prod Pm) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable (max M 0)
      (.of_forall fun p ↦ (Real.norm_eq_abs _).trans_le ((hM _).trans (le_max_left M 0)))
  rw [integral_prod_symm _ hF_int]
  exact integral_eq_zero_of_ae (.of_forall fun y ↦ by dsimp only; exact hsingle y)

/-- Four-fold second-moment bound for double averages `n⁻² ∑ j, ∑ k, Φ (z j) (z k)` when `Φ` is
bounded by `B` and has zero marginal integral in each argument separately under `P`. -/
theorem integral_sq_avg2_le_of_centered {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Φ : Ω → Ω → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hmeas : Measurable (Function.uncurry Φ)) (hbd : ∀ z₁ z₂, |Φ z₁ z₂| ≤ B)
    (hleft : ∀ z₁, ∫ z₂, Φ z₁ z₂ ∂P = 0) (hright : ∀ z₂, ∫ z₁, Φ z₁ z₂ ∂P = 0)
    (n : ℕ) (hn : 0 < n) :
    ∫ z : Fin n → Ω,
        ((n : ℝ)⁻¹ ^ 2 * ∑ j : Fin n, ∑ k : Fin n, Φ (z j) (z k)) ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      3 * B ^ 2 / (n : ℝ) ^ 2 := by
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
  let Pn := Measure.pi fun _ : Fin (m + 1) ↦ P
  let T4 := Fin (m + 1) × Fin (m + 1) × Fin (m + 1) × Fin (m + 1)
  let term : T4 → (Fin (m + 1) → Ω) → ℝ :=
    fun t z ↦ Φ (z t.1) (z t.2.1) * Φ (z t.2.2.1) (z t.2.2.2)
  have hterm_meas : ∀ t : T4, Measurable (term t) := fun t ↦ by
    have hp1 : Measurable (fun z : Fin (m + 1) → Ω ↦ (z t.1, z t.2.1)) :=
      (measurable_pi_apply t.1).prodMk (measurable_pi_apply t.2.1)
    have hp2 : Measurable (fun z : Fin (m + 1) → Ω ↦ (z t.2.2.1, z t.2.2.2)) :=
      (measurable_pi_apply t.2.2.1).prodMk (measurable_pi_apply t.2.2.2)
    have hm1 : Measurable (fun z : Fin (m + 1) → Ω ↦ Φ (z t.1) (z t.2.1)) := hmeas.comp hp1
    have hm2 : Measurable (fun z : Fin (m + 1) → Ω ↦ Φ (z t.2.2.1) (z t.2.2.2)) := hmeas.comp hp2
    exact hm1.mul hm2
  have hterm_bd : ∀ t : T4, ∀ z, |term t z| ≤ B ^ 2 := fun t z ↦ by
    dsimp only [term]
    rw [abs_mul, sq]
    exact mul_le_mul (hbd _ _) (hbd _ _) (abs_nonneg _) hB
  have hterm_int : ∀ t : T4, Integrable (term t) Pn := fun t ↦
    Integrable.of_bound (hterm_meas t).aestronglyMeasurable (B ^ 2)
      (.of_forall fun z ↦ (Real.norm_eq_abs _).trans_le (hterm_bd t z))
  have hsq_eq : ∀ z : Fin (m + 1) → Ω,
      (((m + 1 : ℕ) : ℝ)⁻¹ ^ 2 *
          ∑ j : Fin (m + 1), ∑ k : Fin (m + 1), Φ (z j) (z k)) ^ 2 =
        (((m + 1 : ℕ) : ℝ)⁻¹ ^ 4) * ∑ t : T4, term t z := by
    intro z
    rw [mul_pow, ← pow_mul, show 2 * 2 = 4 by norm_num, sq]
    congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.sum_prod_type]
  have hint_eq :
      ∫ z : Fin (m + 1) → Ω,
          (((m + 1 : ℕ) : ℝ)⁻¹ ^ 2 *
            ∑ j : Fin (m + 1), ∑ k : Fin (m + 1), Φ (z j) (z k)) ^ 2 ∂Pn =
        (((m + 1 : ℕ) : ℝ)⁻¹ ^ 4) * ∑ t : T4, ∫ z : Fin (m + 1) → Ω, term t z ∂Pn := by
    rw [← integral_finsetSum Finset.univ fun t _ ↦ hterm_int t, ← integral_const_mul]
    exact integral_congr_ae (.of_forall hsq_eq)
  rw [hint_eq]
  have hterm_zero : ∀ t : T4,
      ((t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2) ∨
       (t.2.1 ≠ t.1 ∧ t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2) ∨
       (t.2.2.1 ≠ t.1 ∧ t.2.2.1 ≠ t.2.1 ∧ t.2.2.1 ≠ t.2.2.2) ∨
       (t.2.2.2 ≠ t.1 ∧ t.2.2.2 ≠ t.2.1 ∧ t.2.2.2 ≠ t.2.2.1)) →
      ∫ z : Fin (m + 1) → Ω, term t z ∂Pn = 0 := by
    intro ⟨a, b, c, d⟩ hsingle
    dsimp only at hsingle
    rcases hsingle with ⟨hab, hac, had⟩ | ⟨hba, hbc, hbd'⟩ |
        ⟨hca, hcb, hcd⟩ | ⟨hda, hdb, hdc⟩
    · refine integral_pi_singleton_zero a (hterm_meas _) ⟨B ^ 2, hterm_bd _⟩ fun y ↦ ?_
      rcases eq_or_ne m 0 with rfl | hm0
      · exact absurd (Fin.ext (by omega)) hab
      · let x₀ : Ω := y ⟨0, Nat.pos_of_ne_zero hm0⟩
        let f := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Ω) a).symm
        have hpt : (fun x : Ω ↦ term (a, b, c, d) (f (x, y))) =
            fun x ↦ Φ x (f (x₀, y) b) * Φ (f (x₀, y) c) (f (x₀, y) d) := by
          ext x
          have h1 : f (x, y) a = x := piFinSuccAbove_symm_self a x y
          have h2 : f (x, y) b = f (x₀, y) b := piFinSuccAbove_symm_congr hab.symm x x₀ y
          have h3 : f (x, y) c = f (x₀, y) c := piFinSuccAbove_symm_congr hac.symm x x₀ y
          have h4 : f (x, y) d = f (x₀, y) d := piFinSuccAbove_symm_congr had.symm x x₀ y
          simp only [term, h1, h2, h3, h4]
        rw [hpt, integral_mul_const, hright, zero_mul]
    · refine integral_pi_singleton_zero b (hterm_meas _) ⟨B ^ 2, hterm_bd _⟩ fun y ↦ ?_
      rcases eq_or_ne m 0 with rfl | hm0
      · exact absurd (Fin.ext (by omega)) hba
      · let x₀ : Ω := y ⟨0, Nat.pos_of_ne_zero hm0⟩
        let f := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Ω) b).symm
        have hpt : (fun x : Ω ↦ term (a, b, c, d) (f (x, y))) =
            fun x ↦ Φ (f (x₀, y) a) x * Φ (f (x₀, y) c) (f (x₀, y) d) := by
          ext x
          have h1 : f (x, y) b = x := piFinSuccAbove_symm_self b x y
          have h2 : f (x, y) a = f (x₀, y) a := piFinSuccAbove_symm_congr hba.symm x x₀ y
          have h3 : f (x, y) c = f (x₀, y) c := piFinSuccAbove_symm_congr hbc.symm x x₀ y
          have h4 : f (x, y) d = f (x₀, y) d := piFinSuccAbove_symm_congr hbd'.symm x x₀ y
          simp only [term, h1, h2, h3, h4]
        rw [hpt, integral_mul_const, hleft, zero_mul]
    · refine integral_pi_singleton_zero c (hterm_meas _) ⟨B ^ 2, hterm_bd _⟩ fun y ↦ ?_
      rcases eq_or_ne m 0 with rfl | hm0
      · exact absurd (Fin.ext (by omega)) hca
      · let x₀ : Ω := y ⟨0, Nat.pos_of_ne_zero hm0⟩
        let f := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Ω) c).symm
        have hpt : (fun x : Ω ↦ term (a, b, c, d) (f (x, y))) =
            fun x ↦ Φ x (f (x₀, y) d) * Φ (f (x₀, y) a) (f (x₀, y) b) := by
          ext x
          have h1 : f (x, y) c = x := piFinSuccAbove_symm_self c x y
          have h2 : f (x, y) a = f (x₀, y) a := piFinSuccAbove_symm_congr hca.symm x x₀ y
          have h3 : f (x, y) b = f (x₀, y) b := piFinSuccAbove_symm_congr hcb.symm x x₀ y
          have h4 : f (x, y) d = f (x₀, y) d := piFinSuccAbove_symm_congr hcd.symm x x₀ y
          simp only [term, h1, h2, h3, h4, mul_comm]
        rw [hpt, integral_mul_const, hright, zero_mul]
    · refine integral_pi_singleton_zero d (hterm_meas _) ⟨B ^ 2, hterm_bd _⟩ fun y ↦ ?_
      rcases eq_or_ne m 0 with rfl | hm0
      · exact absurd (Fin.ext (by omega)) hda
      · let x₀ : Ω := y ⟨0, Nat.pos_of_ne_zero hm0⟩
        let f := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Ω) d).symm
        have hpt : (fun x : Ω ↦ term (a, b, c, d) (f (x, y))) =
            fun x ↦ Φ (f (x₀, y) c) x * Φ (f (x₀, y) a) (f (x₀, y) b) := by
          ext x
          have h1 : f (x, y) d = x := piFinSuccAbove_symm_self d x y
          have h2 : f (x, y) a = f (x₀, y) a := piFinSuccAbove_symm_congr hda.symm x x₀ y
          have h3 : f (x, y) b = f (x₀, y) b := piFinSuccAbove_symm_congr hdb.symm x x₀ y
          have h4 : f (x, y) c = f (x₀, y) c := piFinSuccAbove_symm_congr hdc.symm x x₀ y
          simp only [term, h1, h2, h3, h4, mul_comm]
        rw [hpt, integral_mul_const, hleft, zero_mul]
  let S₁ : Finset T4 :=
    Finset.univ.image (fun p : Fin (m + 1) × Fin (m + 1) ↦ (p.1, p.1, p.2, p.2))
  let S₂ : Finset T4 :=
    Finset.univ.image (fun p : Fin (m + 1) × Fin (m + 1) ↦ (p.1, p.2, p.1, p.2))
  let S₃ : Finset T4 :=
    Finset.univ.image (fun p : Fin (m + 1) × Fin (m + 1) ↦ (p.1, p.2, p.2, p.1))
  let S_pair : Finset T4 := S₁ ∪ (S₂ ∪ S₃)
  have hsum_pair : ∑ t : T4, (∫ z : Fin (m + 1) → Ω, term t z ∂Pn) =
      ∑ t ∈ S_pair, (∫ z : Fin (m + 1) → Ω, term t z ∂Pn) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun ⟨a, b, c, d⟩ _ hnot ↦ ?_
    refine hterm_zero (a, b, c, d) ?_
    rcases four_tuple_has_singleton_or_pair a b c d with h1 | h2 | h3 | h4 | hpair
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h4))
    · exfalso
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (a, c))))
      · exact hnot (Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ (a, b)))))
      · exact hnot (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ (a, b)))))
  have hterm_le_sq : ∀ t : T4, (∫ z : Fin (m + 1) → Ω, term t z ∂Pn) ≤ B ^ 2 := fun t ↦ by
    refine (integral_mono (hterm_int t) (integrable_const (B ^ 2))
      fun z ↦ (le_abs_self _).trans (hterm_bd t z)).trans ?_
    rw [integral_const, probReal_univ, one_smul]
  have hcard_le : (S_pair.card : ℝ) ≤ 3 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
    have hc1 : S₁.card ≤ (m + 1) ^ 2 :=
      Finset.card_image_le.trans_eq (by simp [Fintype.card_prod, sq])
    have hc2 : S₂.card ≤ (m + 1) ^ 2 :=
      Finset.card_image_le.trans_eq (by simp [Fintype.card_prod, sq])
    have hc3 : S₃.card ≤ (m + 1) ^ 2 :=
      Finset.card_image_le.trans_eq (by simp [Fintype.card_prod, sq])
    have hnat : (S₁ ∪ (S₂ ∪ S₃)).card ≤ 3 * (m + 1) ^ 2 := by
      have h12 : (S₁ ∪ (S₂ ∪ S₃)).card ≤ S₁.card + (S₂ ∪ S₃).card := Finset.card_union_le _ _
      have h23 : (S₂ ∪ S₃).card ≤ S₂.card + S₃.card := Finset.card_union_le _ _
      omega
    exact_mod_cast hnat
  have hsum_le : (∑ t ∈ S_pair, ∫ z : Fin (m + 1) → Ω, term t z ∂Pn) ≤
      (3 * ((m + 1 : ℕ) : ℝ) ^ 2) * B ^ 2 :=
    (Finset.sum_le_sum fun t _ ↦ hterm_le_sq t).trans <| by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard_le (sq_nonneg B)
  have hn_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  refine (mul_le_mul_of_nonneg_left (hsum_pair ▸ hsum_le) (by positivity)).trans_eq ?_
  field_simp [hn_pos.ne']

end UniformRates

end PaperLib.ProbabilityTheory
