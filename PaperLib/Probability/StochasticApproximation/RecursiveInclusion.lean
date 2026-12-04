/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.DifferentialInclusion
public import PaperLib.Probability.StochasticApproximation.Pseudotrajectory

import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Stochastic Recursive Inclusions and Benaïm–Hofbauer–Sorin Differential Inclusion Tracking

This module develops finite-horizon and global solutions of forward autonomous differential
inclusions $\dot{y}(t) \in H(y(t))$, discrete stochastic recursive inclusion iterations
$x_{n+1} = x_n + a_n (z_n + M_{n+1})$ with $z_n \in H(x_n)$, differential-inclusion asymptotic
pseudotrajectories, and the Benaïm–Hofbauer–Sorin tracking theorem:

1. **Forward differential inclusion solutions** (`ProbabilityTheory.IsForwardDiffInclusionSolOn`,
   `ProbabilityTheory.IsForwardDiffInclusionSol`): Bochner-integral absolutely continuous curves
   whose derivative belongs almost everywhere to $H(y(t))$, together with sign-reversal equivalence
   to `ODE.IsDiffInclusionSolOn`.
2. **Stochastic recursive inclusions and almost-sure coupling**
   (`ProbabilityTheory.IsStochasticRecursiveInclusion`,
   `ProbabilityTheory.IsStochasticRecursiveInclusion.of_ae_eq`): discrete recursive inclusion
   predicates and invariance under almost-sure modifications of iterates and selections.
3. **Differential-inclusion asymptotic pseudotrajectories**
   (`ProbabilityTheory.IsDiffInclusionAPT`, `ProbabilityTheory.IsDiffInclusionAPT.mono`,
   `ProbabilityTheory.IsDiffInclusionAPT.of_isForwardDiffInclusionSol`,
   `ProbabilityTheory.IsDiffInclusionAPT.along_stepClock`): uniform finite-horizon tracking of
   solutions to $\dot{y}(t) \in H(y(t))$ along continuous time shifts and algorithmic clock times.
4. **Benaïm–Hofbauer–Sorin tracking theorem**
   (`ProbabilityTheory.isDiffInclusionAPT_interpolatedPath_of_kushnerClark`,
   `ProbabilityTheory.ae_isDiffInclusionAPT_interpolatedPath`): pathwise Kushner–Clark tracking
   and almost-sure tracking for bounded stochastic recursive inclusions driven by $L^2$
   martingale-difference noise on finite-dimensional real normed spaces.

## Main declarations

- `ProbabilityTheory.IsForwardDiffInclusionSolOn`,
  `ProbabilityTheory.isForwardDiffInclusionSolOn_iff`,
  `ProbabilityTheory.isForwardDiffInclusionSolOn_iff_isDiffInclusionSolOn`,
  `ProbabilityTheory.IsForwardDiffInclusionSol`,
  `ProbabilityTheory.isForwardDiffInclusionSol_iff`.
- `ProbabilityTheory.IsStochasticRecursiveInclusion`,
  `ProbabilityTheory.isStochasticRecursiveInclusion_iff`,
  `ProbabilityTheory.IsStochasticRecursiveInclusion.of_ae_eq`.
- `ProbabilityTheory.IsDiffInclusionAPT`, `ProbabilityTheory.isDiffInclusionAPT_iff`,
  `ProbabilityTheory.IsDiffInclusionAPT.mono`,
  `ProbabilityTheory.IsDiffInclusionAPT.of_isForwardDiffInclusionSol`,
  `ProbabilityTheory.IsDiffInclusionAPT.along_stepClock`.
- `ProbabilityTheory.isDiffInclusionAPT_interpolatedPath_of_kushnerClark`,
  `ProbabilityTheory.ae_isDiffInclusionAPT_interpolatedPath`.
-/

@[expose] public section

open Filter Finset intervalIntegral MeasureTheory Metric Set Topology
open scoped NNReal ENNReal BoundedContinuousFunction Pointwise

namespace ProbabilityTheory

/-! ## 1. Forward Differential Inclusions and Stochastic Recursive Inclusions -/

section ForwardInclusion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finite-horizon solution of the forward differential inclusion $\dot{\gamma}(t) \in H(\gamma(t))$
on `[0, T]` (`T > 0`). -/
def IsForwardDiffInclusionSolOn (H : E → Set E) (T : ℝ) (γ : ℝ → E) : Prop :=
  ∃ v : ℝ → E, IntervalIntegrable v volume 0 T ∧
    (∀ t ∈ Set.Icc 0 T, γ t = γ 0 + ∫ s in (0 : ℝ)..t, v s) ∧
    ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), v t ∈ H (γ t)

/-- Definitional characterization of `ProbabilityTheory.IsForwardDiffInclusionSolOn`. -/
@[simp, grind =]
theorem isForwardDiffInclusionSolOn_iff {H : E → Set E} {T : ℝ} {γ : ℝ → E} :
    IsForwardDiffInclusionSolOn H T γ ↔
      ∃ v : ℝ → E, IntervalIntegrable v volume 0 T ∧
        (∀ t ∈ Set.Icc 0 T, γ t = γ 0 + ∫ s in (0 : ℝ)..t, v s) ∧
        ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), v t ∈ H (γ t) :=
  Iff.rfl

/-- Sign-reversal equivalence between `ProbabilityTheory.IsForwardDiffInclusionSolOn` and
`ODE.IsDiffInclusionSolOn`. -/
theorem isForwardDiffInclusionSolOn_iff_isDiffInclusionSolOn {H : E → Set E} {T : ℝ} {γ : ℝ → E} :
    IsForwardDiffInclusionSolOn H T γ ↔ ODE.IsDiffInclusionSolOn (fun x ↦ -H x) T γ := by
  simp only [isForwardDiffInclusionSolOn_iff, ODE.isDiffInclusionSolOn_iff, Set.mem_neg, neg_neg]

/-- Global solution of the forward differential inclusion $\dot{\gamma}(t) \in H(\gamma(t))$ on
`[0, ∞)`. -/
def IsForwardDiffInclusionSol (H : E → Set E) (γ : ℝ → E) : Prop :=
  ∀ T > 0, IsForwardDiffInclusionSolOn H T γ

/-- Definitional characterization of `ProbabilityTheory.IsForwardDiffInclusionSol`. -/
@[simp, grind =]
theorem isForwardDiffInclusionSol_iff {H : E → Set E} {γ : ℝ → E} :
    IsForwardDiffInclusionSol H γ ↔ ∀ T > 0, IsForwardDiffInclusionSolOn H T γ :=
  Iff.rfl

/-- Discrete stochastic recursive inclusion `x (n + 1) ω = x n ω + a n • (z n ω + M (n + 1) ω)`
with selections `z n ω ∈ H (x n ω)`. -/
def IsStochasticRecursiveInclusion {Ω : Type*} (a : ℕ → ℝ) (H : E → Set E)
    (x z M : ℕ → Ω → E) : Prop :=
  (∀ n ω, x (n + 1) ω = x n ω + a n • (z n ω + M (n + 1) ω)) ∧
    ∀ n ω, z n ω ∈ H (x n ω)

/-- Definitional characterization of `ProbabilityTheory.IsStochasticRecursiveInclusion`. -/
@[simp, grind =]
theorem isStochasticRecursiveInclusion_iff {Ω : Type*} {a : ℕ → ℝ} {H : E → Set E}
    {x z M : ℕ → Ω → E} :
    IsStochasticRecursiveInclusion a H x z M ↔
      (∀ n ω, x (n + 1) ω = x n ω + a n • (z n ω + M (n + 1) ω)) ∧
        ∀ n ω, z n ω ∈ H (x n ω) :=
  Iff.rfl

/-- Almost-sure transfer of a stochastic recursive inclusion to an `a.e.`-equal iterate and
selection pair. -/
theorem IsStochasticRecursiveInclusion.of_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {a : ℕ → ℝ} {H : E → Set E} {x z x' z' M : ℕ → Ω → E}
    (hrec : IsStochasticRecursiveInclusion a H x z M)
    (hx : ∀ n, x' n =ᵐ[μ] x n) (hz : ∀ n, z' n =ᵐ[μ] z n) :
    ∀ᵐ ω ∂μ, (∀ n, x' (n + 1) ω = x' n ω + a n • (z' n ω + M (n + 1) ω)) ∧
      ∀ n, z' n ω ∈ H (x' n ω) := by
  filter_upwards [ae_all_iff.mpr hx, ae_all_iff.mpr hz] with ω hxω hzω
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [hxω (n + 1), hxω n, hzω n]
    exact hrec.1 n ω
  · rw [hxω n, hzω n]
    exact hrec.2 n ω

end ForwardInclusion

/-! ## 2. Differential-Inclusion Asymptotic Pseudotrajectories -/

section DiffInclusionAPT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `γ : ℝ → E` is an *asymptotic pseudotrajectory* of the forward differential inclusion
$\dot{y}(t) \in H(y(t))$ if for every horizon `T > 0` and tolerance `ε > 0`, for all sufficiently
large shifts `s ≥ 0` there exists a finite-horizon solution `y` of `IsForwardDiffInclusionSolOn H T`
approximating `t ↦ γ (s + t)` within `ε` uniformly on `[0, T]`. -/
def IsDiffInclusionAPT (H : E → Set E) (γ : ℝ → E) : Prop :=
  ∀ T > 0, ∀ ε > 0, ∃ S₀ : ℝ, 0 ≤ S₀ ∧ ∀ s ≥ S₀,
    ∃ y : ℝ → E, IsForwardDiffInclusionSolOn H T y ∧
      ∀ t ∈ Set.Icc 0 T, ‖γ (s + t) - y t‖ < ε

/-- Definitional characterization of `ProbabilityTheory.IsDiffInclusionAPT`. -/
@[simp, grind =]
theorem isDiffInclusionAPT_iff {H : E → Set E} {γ : ℝ → E} :
    IsDiffInclusionAPT H γ ↔
      ∀ T > 0, ∀ ε > 0, ∃ S₀ : ℝ, 0 ≤ S₀ ∧ ∀ s ≥ S₀,
        ∃ y : ℝ → E, IsForwardDiffInclusionSolOn H T y ∧
          ∀ t ∈ Set.Icc 0 T, ‖γ (s + t) - y t‖ < ε :=
  Iff.rfl

/-- Enlarging the set-valued right-hand side preserves `ProbabilityTheory.IsDiffInclusionAPT`. -/
theorem IsDiffInclusionAPT.mono {H₁ H₂ : E → Set E} (hsub : ∀ x : E, H₁ x ⊆ H₂ x)
    {γ : ℝ → E} (hγ : IsDiffInclusionAPT H₁ γ) : IsDiffInclusionAPT H₂ γ := by
  intro T hT ε hε
  obtain ⟨S₀, hS₀, htrack⟩ := hγ T hT ε hε
  refine ⟨S₀, hS₀, fun s hs ↦ ?_⟩
  obtain ⟨y, ⟨v, hv_int, hy_eq, hv_mem⟩, hclose⟩ := htrack s hs
  exact ⟨y, ⟨v, hv_int, hy_eq, hv_mem.mono fun t ht ↦ hsub (y t) ht⟩, hclose⟩

/-- Every global solution of `IsForwardDiffInclusionSol H` is an asymptotic pseudotrajectory of `H`.
-/
theorem IsDiffInclusionAPT.of_isForwardDiffInclusionSol {H : E → Set E} {γ : ℝ → E}
    (hγ : IsForwardDiffInclusionSol H γ) : IsDiffInclusionAPT H γ := by
  intro T hT ε hε
  refine ⟨0, le_rfl, fun s hs ↦ ?_⟩
  obtain ⟨v, hv_int, hrep, hv_mem⟩ := hγ (s + T) (by linarith)
  refine ⟨fun t ↦ γ (s + t), ⟨fun t ↦ v (s + t), ?_, ?_, ?_⟩, fun t _ ↦ by simpa using hε⟩
  · have h0 : (0 : ℝ) ∈ Set.uIcc (0 - s) (s + T - s) :=
      Set.mem_uIcc_of_le (by linarith) (by ring_nf; linarith)
    have hT_mem : T ∈ Set.uIcc (0 - s) (s + T - s) :=
      Set.mem_uIcc_of_le (by linarith) (by ring_nf; linarith)
    simpa [zero_sub, add_sub_cancel_left] using
      (hv_int.comp_add_left s).mono_set (Set.uIcc_subset_uIcc h0 hT_mem)
  · intro t ht
    dsimp only
    have hst : s + t ∈ Set.Icc 0 (s + T) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hs0 : s ∈ Set.Icc 0 (s + T) := ⟨hs, by linarith⟩
    have h1 := hrep (s + t) hst
    have h2 := hrep s hs0
    simp only [add_zero] at h1 ⊢
    rw [h1, h2, add_assoc]
    congr 1
    have hsub1 : Set.uIcc 0 s ⊆ Set.uIcc 0 (s + T) :=
      Set.uIcc_subset_uIcc left_mem_uIcc (by rw [Set.uIcc_of_le (by linarith)]; exact hs0)
    have hsub2 : Set.uIcc s (s + t) ⊆ Set.uIcc 0 (s + T) :=
      Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by linarith)]; exact hs0)
        (by rw [Set.uIcc_of_le (by linarith)]; exact hst)
    have hadj := (intervalIntegral.integral_add_adjacent_intervals
      (hv_int.mono_set hsub1) (hv_int.mono_set hsub2)).symm
    have hshift := intervalIntegral.integral_comp_add_left (f := v) s (a := 0) (b := t)
    simp only [add_zero] at hshift
    rw [hadj, hshift]
  · rw [ae_restrict_iff' measurableSet_Icc] at hv_mem ⊢
    have hmp : MeasureTheory.QuasiMeasurePreserving (fun t : ℝ ↦ s + t) volume volume :=
      (measurePreserving_add_left volume s).quasiMeasurePreserving
    filter_upwards [hmp.ae hv_mem] with t ht ht_icc
    exact ht ⟨by linarith [ht_icc.1], by linarith [ht_icc.2]⟩

/-- Algorithmic-clock tracking corollary: if `γ` is an asymptotic pseudotrajectory of `H` and
`stepClock a n → ∞`, then for every `T > 0` and `ε > 0`, eventually in `n`,
`t ↦ γ (stepClock a n + t)` tracks a solution `y` of `IsForwardDiffInclusionSolOn H T` uniformly
within `ε` on `[0, T]`. -/
theorem IsDiffInclusionAPT.along_stepClock {H : E → Set E} {γ : ℝ → E}
    (hγ : IsDiffInclusionAPT H γ) {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n) (ha_div : ¬ Summable a)
    {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ y : ℝ → E, IsForwardDiffInclusionSolOn H T y ∧
      ∀ t ∈ Set.Icc 0 T, ‖γ (stepClock a n + t) - y t‖ < ε := by
  obtain ⟨S₀, _, htrack⟩ := hγ T hT ε hε
  have hclock := (tendsto_stepClock_atTop_iff_not_summable ha_nn).mpr ha_div
  filter_upwards [hclock.eventually_ge_atTop S₀] with n hn
  exact htrack (stepClock a n) hn

end DiffInclusionAPT

/-! ## 3. Benaïm–Hofbauer–Sorin Tracking Theorem -/

section BenaimHofbauerSorin

private lemma convex_thickening_nhds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) (ε : ℝ) : Convex ℝ (Metric.thickening ε s) := by
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab; subst hab; simpa using hy
  · obtain ⟨x₀, hx₀, hdx⟩ := Metric.mem_thickening_iff.mp hx
    obtain ⟨y₀, hy₀, hdy⟩ := Metric.mem_thickening_iff.mp hy
    refine Metric.mem_thickening_iff.mpr ⟨a • x₀ + b • y₀, hs hx₀ hy₀ ha hb hab, ?_⟩
    rw [dist_eq_norm] at hdx hdy ⊢
    have hsub : (a • x + b • y) - (a • x₀ + b • y₀) = a • (x - x₀) + b • (y - y₀) := by module
    rw [hsub]
    calc ‖a • (x - x₀) + b • (y - y₀)‖
        ≤ ‖a • (x - x₀)‖ + ‖b • (y - y₀)‖ := norm_add_le _ _
      _ = a * ‖x - x₀‖ + b * ‖y - y₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * ε + b * ε :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hdx ha_pos)
            (mul_le_mul_of_nonneg_left hdy.le hb)
      _ = (a + b) * ε := by ring
      _ = ε := by rw [hab, one_mul]

private lemma norm_eulerPath_sub_le_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_div : ¬ Summable a)
    {d z : ℕ → E} (hd : ∀ n, d (n + 1) = d n + a n • z n)
    {M : ℝ} (hzM : ∀ n, ‖z n‖ ≤ M)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    ‖interpolatedPath a d t₂ - interpolatedPath a d t₁‖ ≤ M * (t₂ - t₁) := by
  have hcell : ∀ n : ℕ, ∀ u₁ ∈ Set.Icc (stepClock a n) (stepClock a (n + 1)),
      ∀ u₂ ∈ Set.Icc (stepClock a n) (stepClock a (n + 1)), u₁ ≤ u₂ →
      ‖interpolatedPath a d u₂ - interpolatedPath a d u₁‖ ≤ M * (u₂ - u₁) := by
    intro n u₁ hu₁ u₂ hu₂ hu₁₂
    rw [interpolatedPath_eq_on_Icc ha_pos d hu₁, interpolatedPath_eq_on_Icc ha_pos d hu₂,
      hd n, add_sub_cancel_left]
    have hdiff : (d n + ((u₂ - stepClock a n) / a n) • (a n • z n)) -
        (d n + ((u₁ - stepClock a n) / a n) • (a n • z n)) =
        (u₂ - u₁) • z n := by
      rw [smul_smul, smul_smul, div_mul_cancel₀ _ (ha_pos n).ne',
        div_mul_cancel₀ _ (ha_pos n).ne', add_sub_add_left_eq_sub, ← sub_smul]
      ring_nf
    rw [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hu₁₂), mul_comm]
    exact mul_le_mul_of_nonneg_right (hzM n) (sub_nonneg.mpr hu₁₂)
  have hsteps : ∀ m n : ℕ, m ≤ n →
      ‖interpolatedPath a d (stepClock a n) - interpolatedPath a d (stepClock a m)‖ ≤
        M * (stepClock a n - stepClock a m) := by
    intro m n hmn
    induction hmn with
    | refl => simp
    | @step k hmk ih =>
      have hk_le : stepClock a k ≤ stepClock a (k + 1) :=
        (stepClock_strictMono ha_pos (Nat.lt_succ_self k)).le
      have h0k : 0 ≤ stepClock a k := stepClock_nonneg (fun j ↦ (ha_pos j).le) k
      have h0m : 0 ≤ stepClock a m := stepClock_nonneg (fun j ↦ (ha_pos j).le) m
      have hmk_clock : stepClock a m ≤ stepClock a k :=
        (stepClock_strictMono ha_pos).monotone hmk
      calc ‖interpolatedPath a d (stepClock a (k + 1)) - interpolatedPath a d (stepClock a m)‖
          ≤ ‖interpolatedPath a d (stepClock a (k + 1)) - interpolatedPath a d (stepClock a k)‖ +
              ‖interpolatedPath a d (stepClock a k) - interpolatedPath a d (stepClock a m)‖ := by
            rw [← sub_add_sub_cancel (interpolatedPath a d (stepClock a (k + 1)))
              (interpolatedPath a d (stepClock a k)) (interpolatedPath a d (stepClock a m))]
            exact norm_add_le _ _
        _ ≤ M * (stepClock a (k + 1) - stepClock a k) + M * (stepClock a k - stepClock a m) :=
            add_le_add (hcell k _ ⟨le_rfl, hk_le⟩ _ ⟨hk_le, le_rfl⟩ hk_le) ih
        _ = M * (stepClock a (k + 1) - stepClock a m) := by ring
  rcases eq_or_lt_of_le ht₁₂ with rfl | hlt12
  · simp
  · have ht₂_pos : 0 < t₂ := ht₁.trans_lt hlt12
    let n₂ := stepClockIndex a t₂
    have hn₂_spec := stepClockIndex_spec ha_pos ha_div ht₂_pos
    rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
    · have h0n₂ : 0 ≤ stepClock a n₂ := stepClock_nonneg (fun j ↦ (ha_pos j).le) n₂
      calc ‖interpolatedPath a d t₂ - interpolatedPath a d 0‖
          ≤ ‖interpolatedPath a d t₂ - interpolatedPath a d (stepClock a n₂)‖ +
              ‖interpolatedPath a d (stepClock a n₂) - interpolatedPath a d (stepClock a 0)‖ := by
            rw [stepClock_zero, ← sub_add_sub_cancel (interpolatedPath a d t₂)
              (interpolatedPath a d (stepClock a n₂)) (interpolatedPath a d 0)]
            exact norm_add_le _ _
        _ ≤ M * (t₂ - stepClock a n₂) + M * (stepClock a n₂ - stepClock a 0) :=
            add_le_add (hcell n₂ _ ⟨le_rfl, (stepClock_strictMono ha_pos (Nat.lt_succ_self n₂)).le⟩
              _ ⟨hn₂_spec.1, hn₂_spec.2.le⟩ hn₂_spec.1) (hsteps 0 n₂ (Nat.zero_le n₂))
        _ = M * (t₂ - 0) := by rw [stepClock_zero]; ring
    · let n₁ := stepClockIndex a t₁
      have hn₁_spec := stepClockIndex_spec ha_pos ha_div ht₁_pos
      have hn₁₂ : n₁ ≤ n₂ := by
        by_contra hgt
        push Not at hgt
        have hle : stepClock a (n₂ + 1) ≤ stepClock a n₁ :=
          (stepClock_strictMono ha_pos).monotone (Nat.succ_le_of_lt hgt)
        linarith [hn₁_spec.1, hn₂_spec.2]
      rcases eq_or_lt_of_le hn₁₂ with heq | hlt_idx
      · have hn₁_spec' : stepClock a n₂ ≤ t₁ ∧ t₁ < stepClock a (n₂ + 1) := by
          simpa only [n₁, heq] using hn₁_spec
        exact hcell n₂ _ ⟨hn₁_spec'.1, hn₁_spec'.2.le⟩ _ ⟨hn₂_spec.1, hn₂_spec.2.le⟩ ht₁₂
      · have hn₁_succ_le : stepClock a (n₁ + 1) ≤ stepClock a n₂ :=
          (stepClock_strictMono ha_pos).monotone (Nat.succ_le_of_lt hlt_idx)
        calc ‖interpolatedPath a d t₂ - interpolatedPath a d t₁‖
            ≤ ‖interpolatedPath a d t₂ - interpolatedPath a d (stepClock a n₂)‖ +
                ‖interpolatedPath a d (stepClock a n₂) -
                  interpolatedPath a d (stepClock a (n₁ + 1))‖ +
                ‖interpolatedPath a d (stepClock a (n₁ + 1)) - interpolatedPath a d t₁‖ := by
              have hsplit : interpolatedPath a d t₂ - interpolatedPath a d t₁ =
                  (interpolatedPath a d t₂ - interpolatedPath a d (stepClock a n₂)) +
                  (interpolatedPath a d (stepClock a n₂) -
                    interpolatedPath a d (stepClock a (n₁ + 1))) +
                  (interpolatedPath a d (stepClock a (n₁ + 1)) - interpolatedPath a d t₁) := by
                abel
              rw [hsplit]
              exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ ≤ M * (t₂ - stepClock a n₂) + M * (stepClock a n₂ - stepClock a (n₁ + 1)) +
                M * (stepClock a (n₁ + 1) - t₁) := by
              refine add_le_add (add_le_add ?_ (hsteps (n₁ + 1) n₂ (Nat.succ_le_of_lt hlt_idx))) ?_
              · exact hcell n₂ _ ⟨le_rfl, (stepClock_strictMono ha_pos (Nat.lt_succ_self n₂)).le⟩
                  _ ⟨hn₂_spec.1, hn₂_spec.2.le⟩ hn₂_spec.1
              · exact hcell n₁ _ ⟨hn₁_spec.1, hn₁_spec.2.le⟩
                  _ ⟨(stepClock_strictMono ha_pos (Nat.lt_succ_self n₁)).le, le_rfl⟩ hn₁_spec.2.le
          _ = M * (t₂ - t₁) := by ring

private lemma norm_eulerPath_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_div : ¬ Summable a)
    {d z : ℕ → E} (hd : ∀ n, d (n + 1) = d n + a n • z n)
    {M : ℝ} (hzM : ∀ n, ‖z n‖ ≤ M)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    ‖interpolatedPath a d t₂ - interpolatedPath a d t₁‖ ≤ M * dist t₂ t₁ := by
  rcases le_total t₁ t₂ with h12 | h21
  · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h12)]
    exact norm_eulerPath_sub_le_of_le ha_pos ha_div hd hzM ht₁ h12
  · rw [norm_sub_rev, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h21)]
    exact norm_eulerPath_sub_le_of_le ha_pos ha_div hd hzM ht₂ h21

private lemma tendsto_noisePath_oscillation_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_div : ¬ Summable a)
    (ha_zero : Tendsto a atTop (𝓝 0)) {ξ : ℕ → E} (hkc : IsKushnerClarkNoise a ξ)
    {T : ℝ} (hT : 0 < T) :
    ∀ ε > 0, ∃ S₀ : ℝ, 0 ≤ S₀ ∧ ∀ s ≥ S₀, ∀ u ∈ Set.Icc 0 T,
      let w : ℕ → E := Nat.rec 0 fun n acc ↦ acc + a n • ξ n
      ‖interpolatedPath a w (s + u) - interpolatedPath a w s‖ < ε := by
  intro ε hε
  let w : ℕ → E := Nat.rec 0 fun n acc ↦ acc + a n • ξ n
  have hw_Ico : ∀ n m : ℕ, n ≤ m → w m - w n = ∑ k ∈ Finset.Ico n m, a k • ξ k := by
    intro n m hnm
    induction hnm with
    | refl => simp
    | @step k hmk ih =>
      rw [Finset.sum_Ico_succ_top hmk, ← ih]
      dsimp only [w]
      abel
  obtain ⟨N₁, hN₁⟩ :=
    (isKushnerClarkNoise_iff.mp hkc) (T + 2) (by linarith) (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp ha_zero 1 zero_lt_one
  let N : ℕ := max N₁ N₂
  refine ⟨max 1 (stepClock a N), by positivity, fun s hs u hu ↦ ?_⟩
  have hs_pos : 0 < s := zero_lt_one.trans_le ((le_max_left _ _).trans hs)
  have hsu_pos : 0 < s + u := by linarith [hu.1]
  let n : ℕ := stepClockIndex a s
  let m : ℕ := stepClockIndex a (s + u)
  have hn_spec := stepClockIndex_spec ha_pos ha_div hs_pos
  have hm_spec := stepClockIndex_spec ha_pos ha_div hsu_pos
  have hn_ge_N : N ≤ n := by
    by_contra hlt
    push Not at hlt
    have hle : stepClock a (n + 1) ≤ stepClock a N :=
      (stepClock_strictMono ha_pos).monotone (Nat.succ_le_of_lt hlt)
    linarith [hn_spec.2, le_max_right (1 : ℝ) (stepClock a N)]
  have hnm : n ≤ m := by
    by_contra hgt
    push Not at hgt
    have hle : stepClock a (m + 1) ≤ stepClock a n :=
      (stepClock_strictMono ha_pos).monotone (Nat.succ_le_of_lt hgt)
    linarith [hn_spec.1, hm_spec.2, hu.1]
  have han_lt1 : a n < 1 := by
    simpa [Real.dist_eq, abs_of_pos (ha_pos n)] using hN₂ n ((le_max_right N₁ N₂).trans hn_ge_N)
  have ham_lt1 : a m < 1 := by
    simpa [Real.dist_eq, abs_of_pos (ha_pos m)] using
      hN₂ m (((le_max_right N₁ N₂).trans hn_ge_N).trans hnm)
  have hwin_nm : stepClock a m ≤ stepClock a n + (T + 2) := by
    linarith [hm_spec.1, hu.2, hn_spec.2, stepClock_succ a n]
  have hwin_n1 : stepClock a (n + 1) ≤ stepClock a n + (T + 2) := by
    rw [stepClock_succ]; linarith
  have hwin_m1 : stepClock a (m + 1) ≤ stepClock a m + (T + 2) := by
    rw [stepClock_succ]; linarith
  have h1 : ‖interpolatedPath a w (s + u) - w m‖ < ε / 3 := by
    refine (norm_interpolatedPath_sub_le ha_pos w ⟨hm_spec.1, hm_spec.2.le⟩).trans_lt ?_
    have heq : w (m + 1) - w m = ∑ k ∈ Finset.Ico m (m + 1), a k • ξ k :=
      hw_Ico m (m + 1) (Nat.le_succ m)
    rw [heq]
    exact hN₁ m (((le_max_left N₁ N₂).trans hn_ge_N).trans hnm) (m + 1) (Nat.le_succ m) hwin_m1
  have h2 : ‖w m - w n‖ < ε / 3 := by
    rw [hw_Ico n m hnm]
    exact hN₁ n ((le_max_left N₁ N₂).trans hn_ge_N) m hnm hwin_nm
  have h3 : ‖w n - interpolatedPath a w s‖ < ε / 3 := by
    rw [norm_sub_rev]
    refine (norm_interpolatedPath_sub_le ha_pos w ⟨hn_spec.1, hn_spec.2.le⟩).trans_lt ?_
    have heq : w (n + 1) - w n = ∑ k ∈ Finset.Ico n (n + 1), a k • ξ k :=
      hw_Ico n (n + 1) (Nat.le_succ n)
    rw [heq]
    exact hN₁ n ((le_max_left N₁ N₂).trans hn_ge_N) (n + 1) (Nat.le_succ n) hwin_n1
  dsimp only
  have hsplit : interpolatedPath a w (s + u) - interpolatedPath a w s =
      (interpolatedPath a w (s + u) - w m) + (w m - w n) + (w n - interpolatedPath a w s) := by
    abel
  rw [hsplit]
  calc ‖(interpolatedPath a w (s + u) - w m) + (w m - w n) + (w n - interpolatedPath a w s)‖
      ≤ ‖interpolatedPath a w (s + u) - w m‖ + ‖w m - w n‖ + ‖w n - interpolatedPath a w s‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h1 h2) h3
    _ = ε := by ring

private lemma eulerPath_diff_mem_convexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_div : ¬ Summable a)
    {d z : ℕ → E} (hd : ∀ n, d (n + 1) = d n + a n • z n)
    {S : Set E} (hS_conv : Convex ℝ S)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂)
    (hzS : ∀ k ∈ Finset.Icc (stepClockIndex a t₁) (stepClockIndex a t₂), z k ∈ S) :
    ((t₂ - t₁)⁻¹) • (interpolatedPath a d t₂ - interpolatedPath a d t₁) ∈ S := by
  let n₁ := stepClockIndex a t₁
  let n₂ := stepClockIndex a t₂
  have hn₁_spec := stepClockIndex_spec ha_pos ha_div ht₁
  have hn₂_spec := stepClockIndex_spec ha_pos ha_div (ht₁.trans ht₁₂)
  have hn₁₂ : n₁ ≤ n₂ := by
    by_contra hgt
    push Not at hgt
    have hle : stepClock a (n₂ + 1) ≤ stepClock a n₁ :=
      (stepClock_strictMono ha_pos).monotone (Nat.succ_le_of_lt hgt)
    linarith [hn₁_spec.1, hn₂_spec.2]
  have hcell_eq : ∀ n : ℕ, ∀ u₁ ∈ Set.Icc (stepClock a n) (stepClock a (n + 1)),
      ∀ u₂ ∈ Set.Icc (stepClock a n) (stepClock a (n + 1)),
      interpolatedPath a d u₂ - interpolatedPath a d u₁ = (u₂ - u₁) • z n := by
    intro n u₁ hu₁ u₂ hu₂
    rw [interpolatedPath_eq_on_Icc ha_pos d hu₁, interpolatedPath_eq_on_Icc ha_pos d hu₂,
      hd n, add_sub_cancel_left, smul_smul, smul_smul, div_mul_cancel₀ _ (ha_pos n).ne',
      div_mul_cancel₀ _ (ha_pos n).ne', add_sub_add_left_eq_sub, ← sub_smul]
    ring_nf
  rcases eq_or_lt_of_le hn₁₂ with heq | hlt_idx
  · have hu₁ : t₁ ∈ Set.Icc (stepClock a n₂) (stepClock a (n₂ + 1)) := by
      rw [← heq]; exact ⟨hn₁_spec.1, hn₁_spec.2.le⟩
    have hu₂ : t₂ ∈ Set.Icc (stepClock a n₂) (stepClock a (n₂ + 1)) := ⟨hn₂_spec.1, hn₂_spec.2.le⟩
    rw [hcell_eq n₂ t₁ hu₁ t₂ hu₂, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr ht₁₂.ne'), one_smul]
    exact hzS n₂ (Finset.mem_Icc.mpr ⟨heq.le, le_rfl⟩)
  · let w : ℕ → ℝ := fun k ↦
      if k = n₁ then stepClock a (n₁ + 1) - t₁
      else if k = n₂ then t₂ - stepClock a n₂
      else a k
    have hw_nn : ∀ k ∈ Finset.Icc n₁ n₂, 0 ≤ w k := fun k _ ↦ by
      dsimp only [w]; split_ifs
      · linarith [hn₁_spec.2]
      · linarith [hn₂_spec.1]
      · exact (ha_pos k).le
    have hsum_w : ∑ k ∈ Finset.Icc n₁ n₂, w k = t₂ - t₁ := by
      have hsplit1 : Finset.Icc n₁ n₂ = insert n₁ (Finset.Icc (n₁ + 1) n₂) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hn₁_not : n₁ ∉ Finset.Icc (n₁ + 1) n₂ := by simp
      have hsplit2 : Finset.Icc (n₁ + 1) n₂ = insert n₂ (Finset.Ico (n₁ + 1) n₂) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      have hn₂_not : n₂ ∉ Finset.Ico (n₁ + 1) n₂ := by simp
      rw [hsplit1, Finset.sum_insert hn₁_not, hsplit2, Finset.sum_insert hn₂_not]
      have hw1 : w n₁ = stepClock a (n₁ + 1) - t₁ := by simp [w]
      have hw2 : w n₂ = t₂ - stepClock a n₂ := by
        have hne : n₂ ≠ n₁ := hlt_idx.ne'
        simp [w, hne]
      have hmid : ∑ k ∈ Finset.Ico (n₁ + 1) n₂, w k =
          stepClock a n₂ - stepClock a (n₁ + 1) := by
        have hcongr : ∑ k ∈ Finset.Ico (n₁ + 1) n₂, w k =
            ∑ k ∈ Finset.Ico (n₁ + 1) n₂, (stepClock a (k + 1) - stepClock a k) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_Ico] at hk
          have hne1 : k ≠ n₁ := by omega
          have hne2 : k ≠ n₂ := by omega
          simp [w, hne1, hne2, stepClock_succ]
        rw [hcongr, Finset.sum_Ico_eq_sub _ (Nat.succ_le_of_lt hlt_idx),
          Finset.sum_range_sub (fun k ↦ stepClock a k) n₂,
          Finset.sum_range_sub (fun k ↦ stepClock a k) (n₁ + 1)]
        ring
      rw [hw1, hw2, hmid]
      ring
    have hsum_vec : ∑ k ∈ Finset.Icc n₁ n₂, w k • z k =
        interpolatedPath a d t₂ - interpolatedPath a d t₁ := by
      have hsplit1 : Finset.Icc n₁ n₂ = insert n₁ (Finset.Icc (n₁ + 1) n₂) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hn₁_not : n₁ ∉ Finset.Icc (n₁ + 1) n₂ := by simp
      have hsplit2 : Finset.Icc (n₁ + 1) n₂ = insert n₂ (Finset.Ico (n₁ + 1) n₂) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      have hn₂_not : n₂ ∉ Finset.Ico (n₁ + 1) n₂ := by simp
      rw [hsplit1, Finset.sum_insert hn₁_not, hsplit2, Finset.sum_insert hn₂_not]
      have hw1 : w n₁ • z n₁ =
          interpolatedPath a d (stepClock a (n₁ + 1)) - interpolatedPath a d t₁ := by
        have hne : n₁ ≠ n₂ := hlt_idx.ne
        rw [hcell_eq n₁ t₁ ⟨hn₁_spec.1, hn₁_spec.2.le⟩ (stepClock a (n₁ + 1))
          ⟨(stepClock_strictMono ha_pos (Nat.lt_succ_self n₁)).le, le_rfl⟩]
        simp [w]
      have hw2 : w n₂ • z n₂ =
          interpolatedPath a d t₂ - interpolatedPath a d (stepClock a n₂) := by
        have hne : n₂ ≠ n₁ := hlt_idx.ne'
        rw [hcell_eq n₂ (stepClock a n₂)
          ⟨le_rfl, (stepClock_strictMono ha_pos (Nat.lt_succ_self n₂)).le⟩
          t₂ ⟨hn₂_spec.1, hn₂_spec.2.le⟩]
        simp [w, hne]
      have hmid : ∑ k ∈ Finset.Ico (n₁ + 1) n₂, w k • z k =
          interpolatedPath a d (stepClock a n₂) - interpolatedPath a d (stepClock a (n₁ + 1)) := by
        have hcongr : ∑ k ∈ Finset.Ico (n₁ + 1) n₂, w k • z k =
            ∑ k ∈ Finset.Ico (n₁ + 1) n₂,
              (interpolatedPath a d (stepClock a (k + 1)) -
                interpolatedPath a d (stepClock a k)) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_Ico] at hk
          have hne1 : k ≠ n₁ := by omega
          have hne2 : k ≠ n₂ := by omega
          rw [hcell_eq k (stepClock a k)
            ⟨le_rfl, (stepClock_strictMono ha_pos (Nat.lt_succ_self k)).le⟩
            (stepClock a (k + 1)) ⟨(stepClock_strictMono ha_pos (Nat.lt_succ_self k)).le, le_rfl⟩]
          simp [w, hne1, hne2]
        rw [hcongr, Finset.sum_Ico_eq_sub _ (Nat.succ_le_of_lt hlt_idx),
          Finset.sum_range_sub (fun k ↦ interpolatedPath a d (stepClock a k)) n₂,
          Finset.sum_range_sub (fun k ↦ interpolatedPath a d (stepClock a k)) (n₁ + 1)]
        abel
      rw [hw1, hw2, hmid]
      abel
    have hpos_diff : 0 < t₂ - t₁ := sub_pos.mpr ht₁₂
    rw [← hsum_vec, Finset.smul_sum]
    have hcoeff : ∀ k, (t₂ - t₁)⁻¹ • (w k • z k) = ((t₂ - t₁)⁻¹ * w k) • z k := fun k ↦ by
      rw [smul_smul]
    simp_rw [hcoeff]
    refine hS_conv.sum_mem (fun k hk ↦ mul_nonneg (inv_nonneg.mpr hpos_diff.le) (hw_nn k hk))
      ?_ (fun k hk ↦ hzS k hk)
    rw [← Finset.mul_sum, hsum_w, inv_mul_cancel₀ hpos_diff.ne']

/-- **Benaïm–Hofbauer–Sorin differential inclusion tracking theorem (pathwise Kushner–Clark form)**:
on a finite-dimensional real normed space `E`, if `a` is positive, non-summable, and vanishes at
infinity, `H : E → Set E` is a Marchaud map (`ODE.IsMarchaudMap H`),
`x (n + 1) = x n + a n • (z n + ξ n)` with `z n ∈ H (x n)`, `{x n}` is bounded, and `ξ` satisfies
`IsKushnerClarkNoise a ξ`, then `interpolatedPath a x` is an asymptotic pseudotrajectory of
$\dot{y}(t) \in H(y(t))$. -/
theorem isDiffInclusionAPT_interpolatedPath_of_kushnerClark
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_div : ¬ Summable a)
    (ha_zero : Tendsto a atTop (𝓝 0)) {H : E → Set E} (hH : ODE.IsMarchaudMap H)
    {x z ξ : ℕ → E} (hrec : ∀ n, x (n + 1) = x n + a n • (z n + ξ n))
    (hz : ∀ n, z n ∈ H (x n)) (hbdd : BddAbove (Set.range fun n ↦ ‖x n‖))
    (hkc : IsKushnerClarkNoise a ξ) :
    IsDiffInclusionAPT H (interpolatedPath a x) := by
  obtain ⟨_, hH_conv, hH_graph, hH_loc⟩ := ODE.isMarchaudMap_iff.mp hH
  obtain ⟨R₀, hR₀⟩ := hbdd
  let R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  have hxR : ∀ n, ‖x n‖ ≤ R := fun n ↦ (hR₀ ⟨n, rfl⟩).trans (le_max_left _ _)
  obtain ⟨M, hM_nn, hM⟩ := hH_loc.exists_bound_on_isCompact (isCompact_closedBall (0 : E) R)
  have hzM : ∀ n, ‖z n‖ ≤ M := fun n ↦
    hM (x n) (by simpa [mem_closedBall, dist_zero_right] using hxR n) (z n) (hz n)
  let d : ℕ → E := Nat.rec (x 0) fun n acc ↦ acc + a n • z n
  let w : ℕ → E := Nat.rec 0 fun n acc ↦ acc + a n • ξ n
  have hd_step : ∀ n, d (n + 1) = d n + a n • z n := fun _ ↦ rfl
  have hx_eq_dw : ∀ n, x n = d n + w n := fun n ↦ by
    induction n with
    | zero => simp [d, w]
    | succ k ih =>
      rw [hrec k, ih]
      dsimp only [d, w]
      rw [smul_add]; abel
  have hpath_eq : ∀ t, interpolatedPath a x t = interpolatedPath a d t + interpolatedPath a w t :=
    fun t ↦ by
      have hfun : x = fun n ↦ d n + w n := funext hx_eq_dw
      rw [hfun, interpolatedPath_add]
  by_contra hnot
  simp only [isDiffInclusionAPT_iff, not_forall, not_exists, not_and] at hnot
  obtain ⟨T, hT, ε, hε, hfail⟩ := hnot
  have hseq : ∀ k : ℕ, ∃ s : ℝ, (k : ℝ) ≤ s ∧
      ∀ y : ℝ → E, IsForwardDiffInclusionSolOn H T y →
        ∃ t ∈ Set.Icc 0 T, ¬ ‖interpolatedPath a x (s + t) - y t‖ < ε := by
    intro k
    obtain ⟨sk, hsk_ge, hsk_no⟩ := hfail (k : ℝ) (Nat.cast_nonneg k)
    exact ⟨sk, hsk_ge, fun y hy ↦ by
      obtain ⟨t, ht, hfar⟩ := hsk_no y hy
      exact ⟨t, ht, hfar⟩⟩
  choose s hs_ge hs_no using hseq
  obtain ⟨S_noise, hS_noise_nn, hnoise_osc⟩ :=
    tendsto_noisePath_oscillation_zero ha_pos ha_div ha_zero hkc hT (ε / 2) (half_pos hε)
  obtain ⟨N_a, hN_a⟩ := Metric.tendsto_atTop.mp ha_zero 1 zero_lt_one
  let A_max : ℝ := 1 + ∑ k ∈ Finset.range N_a, a k
  have ha_le_A : ∀ k, a k ≤ A_max := fun k ↦ by
    by_cases hlt : k < N_a
    · have hle : a k ≤ ∑ j ∈ Finset.range N_a, a j :=
        Finset.single_le_sum (fun j _ ↦ (ha_pos j).le) (Finset.mem_range.mpr hlt)
      linarith [show (0 : ℝ) ≤ 1 by norm_num]
    · have hd := hN_a k (not_lt.mp hlt)
      rw [Real.dist_eq, sub_zero, abs_of_pos (ha_pos k)] at hd
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N_a, a j :=
        Finset.sum_nonneg fun j _ ↦ (ha_pos j).le
      linarith
  have hx_path_bdd : ∀ t : ℝ, ‖interpolatedPath a x t‖ ≤ R + 2 * R := fun t ↦ by
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [interpolatedPath_of_nonpos ht0]; linarith [hxR 0]
    · let m := stepClockIndex a t
      have hm_spec := stepClockIndex_spec ha_pos ha_div ht0
      have h1 := norm_interpolatedPath_sub_le ha_pos x ⟨hm_spec.1, hm_spec.2.le⟩
      have h2 : ‖x (m + 1) - x m‖ ≤ 2 * R :=
        (norm_sub_le _ _).trans (by linarith [hxR (m + 1), hxR m])
      calc ‖interpolatedPath a x t‖
          = ‖(interpolatedPath a x t - x m) + x m‖ := by rw [sub_add_cancel]
        _ ≤ ‖interpolatedPath a x t - x m‖ + ‖x m‖ := norm_add_le _ _
        _ ≤ 2 * R + R := add_le_add (h1.trans h2) (hxR m)
        _ = R + 2 * R := by ring
  let g : ℕ → Set.Icc (0 : ℝ) T →ᵇ E := fun k ↦
    { toFun := fun u ↦ interpolatedPath a d (s k + u.1) + interpolatedPath a w (s k)
      continuous_toFun := ((continuous_interpolatedPath ha_pos ha_div d).comp
        (continuous_const.add continuous_subtype_val)).add continuous_const
      map_bounded' := by
        refine ⟨2 * (R + 2 * R + M * T), fun u₁ u₂ ↦ ?_⟩
        have hb : ∀ u : Set.Icc (0 : ℝ) T,
            ‖interpolatedPath a d (s k + u.1) + interpolatedPath a w (s k)‖ ≤
              R + 2 * R + M * T := fun u ↦ by
          have hrewrite : interpolatedPath a d (s k + u.1) + interpolatedPath a w (s k) =
              (interpolatedPath a d (s k + u.1) - interpolatedPath a d (s k)) +
                interpolatedPath a x (s k) := by
            rw [hpath_eq (s k)]; abel
          rw [hrewrite]
          have hsk_nn : 0 ≤ s k := (Nat.cast_nonneg k).trans (hs_ge k)
          have hlip := norm_eulerPath_sub_le_of_le ha_pos ha_div hd_step hzM
            (t₁ := s k) (t₂ := s k + u.1) hsk_nn (by linarith [u.2.1])
          calc ‖(interpolatedPath a d (s k + u.1) - interpolatedPath a d (s k)) +
                  interpolatedPath a x (s k)‖
              ≤ ‖interpolatedPath a d (s k + u.1) - interpolatedPath a d (s k)‖ +
                  ‖interpolatedPath a x (s k)‖ := norm_add_le _ _
            _ ≤ M * (s k + u.1 - s k) + (R + 2 * R) :=
                add_le_add hlip (hx_path_bdd (s k))
            _ ≤ R + 2 * R + M * T := by nlinarith [u.2.2]
        calc dist (interpolatedPath a d (s k + u₁.1) + interpolatedPath a w (s k))
              (interpolatedPath a d (s k + u₂.1) + interpolatedPath a w (s k))
            ≤ ‖interpolatedPath a d (s k + u₁.1) + interpolatedPath a w (s k)‖ +
                ‖interpolatedPath a d (s k + u₂.1) + interpolatedPath a w (s k)‖ :=
              dist_le_norm_add_norm _ _
          _ ≤ (R + 2 * R + M * T) + (R + 2 * R + M * T) := add_le_add (hb u₁) (hb u₂)
          _ = 2 * (R + 2 * R + M * T) := by ring }
  let M_nn : ℝ≥0 := ⟨M, hM_nn⟩
  have hg_lip : ∀ k : ℕ, LipschitzWith M_nn (g k) := fun k u₁ u₂ ↦ by
    change edist (interpolatedPath a d (s k + u₁.1) + interpolatedPath a w (s k))
      (interpolatedPath a d (s k + u₂.1) + interpolatedPath a w (s k)) ≤
        (M_nn : ℝ≥0∞) * edist u₁ u₂
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (show 0 ≤ (M_nn : ℝ) from M_nn.2)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_eq_norm, add_sub_add_right_eq_sub]
    have hsk_nn : 0 ≤ s k := (Nat.cast_nonneg k).trans (hs_ge k)
    have hle := norm_eulerPath_sub_le ha_pos ha_div hd_step hzM
      (t₁ := s k + u₂.1) (t₂ := s k + u₁.1) (by linarith [u₂.2.1]) (by linarith [u₁.2.1])
    have hdist : dist (s k + u₁.1) (s k + u₂.1) = dist u₁ u₂ := by
      simp [Subtype.dist_eq, Real.dist_eq]
    rwa [hdist] at hle
  let B_rad : ℝ := R + 2 * R + M * T
  have hg_in_ball : ∀ f : Set.Icc (0 : ℝ) T →ᵇ E, ∀ u : Set.Icc (0 : ℝ) T,
      f ∈ Set.range g → f u ∈ Metric.closedBall (0 : E) B_rad := by
    rintro _ u ⟨k, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    change ‖interpolatedPath a d (s k + u.1) + interpolatedPath a w (s k)‖ ≤ B_rad
    have hrewrite : interpolatedPath a d (s k + u.1) + interpolatedPath a w (s k) =
        (interpolatedPath a d (s k + u.1) - interpolatedPath a d (s k)) +
          interpolatedPath a x (s k) := by
      rw [hpath_eq (s k)]; abel
    rw [hrewrite]
    have hsk_nn : 0 ≤ s k := (Nat.cast_nonneg k).trans (hs_ge k)
    have hlip := norm_eulerPath_sub_le_of_le ha_pos ha_div hd_step hzM
      (t₁ := s k) (t₂ := s k + u.1) hsk_nn (by linarith [u.2.1])
    calc ‖(interpolatedPath a d (s k + u.1) - interpolatedPath a d (s k)) +
            interpolatedPath a x (s k)‖
        ≤ M * (s k + u.1 - s k) + (R + 2 * R) :=
            (norm_add_le _ _).trans (add_le_add hlip (hx_path_bdd (s k)))
      _ ≤ B_rad := by dsimp only [B_rad]; nlinarith [u.2.2]
  have hg_equi : Equicontinuous ((↑) : Set.range g → Set.Icc (0 : ℝ) T → E) := by
    refine UniformEquicontinuous.equicontinuous ?_
    rw [Metric.uniformEquicontinuous_iff]
    intro η hη
    refine ⟨η / (M + 1), div_pos hη (by linarith), ?_⟩
    intro u₁ u₂ hu i
    rcases i with ⟨_, k, rfl⟩
    have hdist := LipschitzWith.dist_le_mul (hg_lip k) u₁ u₂
    calc dist (g k u₁) (g k u₂) ≤ M * dist u₁ u₂ := hdist
      _ ≤ (M + 1) * dist u₁ u₂ := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (M + 1) * (η / (M + 1)) := mul_lt_mul_of_pos_left hu (by linarith)
      _ = η := mul_div_cancel₀ η (by linarith)
  have hcomp_cl := BoundedContinuousFunction.arzela_ascoli
    (Metric.closedBall (0 : E) B_rad) (isCompact_closedBall 0 B_rad) (Set.range g)
    hg_in_ball hg_equi
  obtain ⟨y₀, _, φ, hφ_mono, hy₀_lim⟩ :=
    hcomp_cl.tendsto_subseq fun k ↦ subset_closure ⟨k, rfl⟩
  let clampIcc : ℝ → Set.Icc (0 : ℝ) T := fun t ↦
    ⟨max 0 (min t T), ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩⟩
  let y : ℝ → E := fun t ↦ y₀ (clampIcc t)
  have hy_eq_y₀ : ∀ u : Set.Icc (0 : ℝ) T, y u.1 = y₀ u := fun u ↦ by
    dsimp only [y, clampIcc]
    congr 1; ext; simp [min_eq_left u.2.2, max_eq_right u.2.1]
  have hy_lip : LipschitzOnWith M_nn y (Set.Icc 0 T) := by
    intro t₁ ht₁ t₂ ht₂
    rw [hy_eq_y₀ ⟨t₁, ht₁⟩, hy_eq_y₀ ⟨t₂, ht₂⟩, edist_dist, edist_dist,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (show 0 ≤ (M_nn : ℝ) from M_nn.2)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlim_zero : Tendsto
        (fun j ↦ dist (g (φ j)) y₀ + (M_nn : ℝ) * dist t₁ t₂ + dist (g (φ j)) y₀)
        atTop (𝓝 (0 + (M_nn : ℝ) * dist t₁ t₂ + 0)) :=
      ((tendsto_iff_dist_tendsto_zero.mp hy₀_lim).add tendsto_const_nhds).add
        (tendsto_iff_dist_tendsto_zero.mp hy₀_lim)
    rw [zero_add, add_zero] at hlim_zero
    refine ge_of_tendsto' hlim_zero fun j ↦ ?_
    have h1 : dist (y₀ ⟨t₁, ht₁⟩) (g (φ j) ⟨t₁, ht₁⟩) ≤ dist (g (φ j)) y₀ := by
      rw [dist_comm]; exact BoundedContinuousFunction.dist_coe_le_dist _
    have h2 : dist (g (φ j) ⟨t₁, ht₁⟩) (g (φ j) ⟨t₂, ht₂⟩) ≤ (M_nn : ℝ) * dist t₁ t₂ :=
      LipschitzWith.dist_le_mul (hg_lip (φ j)) ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    have h3 : dist (g (φ j) ⟨t₂, ht₂⟩) (y₀ ⟨t₂, ht₂⟩) ≤ dist (g (φ j)) y₀ :=
      BoundedContinuousFunction.dist_coe_le_dist _
    have htri1 := dist_triangle (y₀ ⟨t₁, ht₁⟩) (g (φ j) ⟨t₁, ht₁⟩) (y₀ ⟨t₂, ht₂⟩)
    have htri2 := dist_triangle (g (φ j) ⟨t₁, ht₁⟩) (g (φ j) ⟨t₂, ht₂⟩) (y₀ ⟨t₂, ht₂⟩)
    linarith
  obtain ⟨v, hv_int, hy_rep, hv_deriv⟩ :=
    ODE.lipschitzOnWith_isAbsolutelyContinuousOn hT.le hy_lip
  have hthick_H : ∀ x₀ : E, ∀ η > 0, ∃ δ > 0,
      ∀ x' : E, dist x' x₀ < δ → ∀ v' ∈ H x', v' ∈ Metric.thickening η (H x₀) := by
    intro x₀ η hη
    by_contra hno
    push Not at hno
    have hseq_bad : ∀ n : ℕ, ∃ p : E × E,
        dist p.1 x₀ < 1 / ((n : ℝ) + 1) ∧ p.2 ∈ H p.1 ∧ p.2 ∉ Metric.thickening η (H x₀) := by
      intro n
      obtain ⟨x', hx', v', hv', hv'_not⟩ := hno (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨(x', v'), hx', hv', hv'_not⟩
    choose p hp_dist hp_mem hp_not using hseq_bad
    obtain ⟨M_loc, _, hM_loc⟩ :=
      hH_loc.exists_bound_on_isCompact (isCompact_closedBall (0 : E) (‖x₀‖ + 1))
    have hp_cpt : ∀ n : ℕ, p n ∈ Metric.closedBall (0 : E) (‖x₀‖ + 1) ×ˢ
        Metric.closedBall (0 : E) M_loc := fun n ↦ by
      have hx_norm : ‖(p n).1‖ ≤ ‖x₀‖ + 1 := by
        have h1 : ‖(p n).1 - x₀‖ < 1 := by
          rw [← dist_eq_norm]
          exact (hp_dist n).trans_le
            ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        calc ‖(p n).1‖
            = ‖((p n).1 - x₀) + x₀‖ := by rw [sub_add_cancel]
          _ ≤ ‖(p n).1 - x₀‖ + ‖x₀‖ := norm_add_le _ _
          _ ≤ ‖x₀‖ + 1 := by linarith
      refine ⟨by simpa [mem_closedBall, dist_zero_right] using hx_norm, ?_⟩
      simpa [mem_closedBall, dist_zero_right] using
        hM_loc (p n).1 (by simpa [mem_closedBall, dist_zero_right] using hx_norm) (p n).2 (hp_mem n)
    obtain ⟨q, _, ψ, hψ_mono, hq_lim⟩ :=
      ((isCompact_closedBall (0 : E) (‖x₀‖ + 1)).prod
        (isCompact_closedBall (0 : E) M_loc)).tendsto_subseq hp_cpt
    have hq1 : q.1 = x₀ := by
      have hlim1 : Tendsto (fun k ↦ dist (p (ψ k)).1 x₀) atTop (𝓝 (dist q.1 x₀)) :=
        (continuous_fst.continuousAt.tendsto.comp hq_lim).dist tendsto_const_nhds
      have hlim0 : Tendsto (fun k ↦ dist (p (ψ k)).1 x₀) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hp_dist (ψ k)).le)
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop)
      exact dist_eq_zero.mp (tendsto_nhds_unique hlim1 hlim0)
    have hq2_mem : q.2 ∈ H x₀ := by
      have hcl : q ∈ {r : E × E | r.2 ∈ H r.1} :=
        (ODE.hasClosedGraphSetValued_iff.mp hH_graph).mem_of_tendsto hq_lim
          (Eventually.of_forall fun k ↦ hp_mem (ψ k))
      simpa [hq1] using hcl
    have hq2_not : q.2 ∉ Metric.thickening η (H x₀) :=
      Metric.isOpen_thickening.isClosed_compl.mem_of_tendsto
        (continuous_snd.continuousAt.tendsto.comp hq_lim)
        (Eventually.of_forall fun k ↦ hp_not (ψ k))
    exact hq2_not (Metric.self_subset_thickening hη _ hq2_mem)
  have hv_mem : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), v t ∈ H (y t) := by
    have hae_Ioo : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), t ∈ Set.Ioo 0 T := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have h0_ae : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
        rw [ae_iff]; simp
      have hT_ae : ∀ᵐ t : ℝ ∂volume, t ≠ T := by
        rw [ae_iff]; simp
      filter_upwards [h0_ae, hT_ae] with t ht0 htT ht_icc
      exact ⟨lt_of_le_of_ne ht_icc.1 (Ne.symm ht0), lt_of_le_of_ne ht_icc.2 htT⟩
    filter_upwards [hv_deriv, hae_Ioo] with t ⟨hdt, _⟩ ht_ioo
    rw [← (hH_graph.isClosed_apply (y t)).closure_eq, Metric.mem_closure_iff]
    intro η hη
    obtain ⟨δ, hδ, hδ_thick⟩ := hthick_H (y t) (η / 2) (half_pos hη)
    have hslope_right : Tendsto (fun h : ℝ ↦ h⁻¹ • (y (t + h) - y t)) (𝓝[>] 0) (𝓝 (v t)) :=
      hdt.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 fun _ hh ↦ ne_of_gt hh)
    have hev_slope : ∀ᶠ h : ℝ in 𝓝[>] 0, ‖h⁻¹ • (y (t + h) - y t) - v t‖ < η / 6 := by
      have := Metric.tendsto_nhds.mp hslope_right (η / 6) (by positivity)
      simpa [dist_eq_norm] using this
    let h_max : ℝ := min (T - t) (δ / (4 * (M + 1)))
    have hh_max_pos : 0 < h_max := lt_min (sub_pos.mpr ht_ioo.2) (by positivity)
    obtain ⟨h, hh_slope, hh_pos, hh_le⟩ :=
      (hev_slope.and (Ioc_mem_nhdsGT hh_max_pos)).exists
    have ht_icc : t ∈ Set.Icc 0 T := ⟨ht_ioo.1.le, ht_ioo.2.le⟩
    have hth_icc : t + h ∈ Set.Icc 0 T :=
      ⟨by linarith [ht_ioo.1], by linarith [hh_le.trans (min_le_left _ _)]⟩
    obtain ⟨S_w, _, hw_osc⟩ :=
      tendsto_noisePath_oscillation_zero ha_pos ha_div ha_zero hkc (T := T + 1) (by linarith)
        (δ / 8) (by positivity)
    let tol : ℝ := min (min (δ / 4) (h * η / 12)) (ε / 2)
    have htol_pos : 0 < tol := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
    obtain ⟨J₁, hJ₁⟩ := Metric.tendsto_atTop.mp hy₀_lim tol htol_pos
    obtain ⟨J₂, hJ₂⟩ := Metric.tendsto_atTop.mp ha_zero
      (min (δ / (4 * (M + 1))) (1 / 2)) (by positivity)
    let J : ℕ := max (max J₁ J₂) (max (Nat.ceil (2 * stepClock a J₂) + 2) (Nat.ceil S_w + 2))
    have hJ₁_le : J₁ ≤ J := (le_max_left J₁ J₂).trans (le_max_left _ _)
    have hJ₂_le : J₂ ≤ J := (le_max_right J₁ J₂).trans (le_max_left _ _)
    have hJ_ceil1 : Nat.ceil (2 * stepClock a J₂) + 2 ≤ J :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hJ_ceil2 : Nat.ceil S_w + 2 ≤ J :=
      (le_max_right _ _).trans (le_max_right _ _)
    have ha_ge_J₂ : ∀ k ≥ J₂, a k < min (δ / (4 * (M + 1))) (1 / 2) := fun k hk ↦ by
      simpa [Real.dist_eq, sub_zero, abs_of_pos (ha_pos k)] using hJ₂ k hk
    have hstepClock_J_lt : stepClock a J < (J : ℝ) := by
      have hsplit : stepClock a J = stepClock a J₂ + ∑ k ∈ Finset.Ico J₂ J, a k := by
        simp only [stepClock_def]
        exact (Finset.sum_range_add_sum_Ico a hJ₂_le).symm
      have htail : ∑ k ∈ Finset.Ico J₂ J, a k ≤ ((J - J₂ : ℕ) : ℝ) * (1 / 2) := by
        calc ∑ k ∈ Finset.Ico J₂ J, a k
            ≤ ∑ _k ∈ Finset.Ico J₂ J, (1 / 2 : ℝ) := Finset.sum_le_sum fun k hk ↦
              ((ha_ge_J₂ k (Finset.mem_Ico.mp hk).1).trans_le (min_le_right _ _)).le
          _ = ((J - J₂ : ℕ) : ℝ) * (1 / 2) := by simp
      have hceil_lt : 2 * stepClock a J₂ < (J : ℝ) := by
        have h1 : 2 * stepClock a J₂ ≤ (Nat.ceil (2 * stepClock a J₂) : ℝ) := Nat.le_ceil _
        have h2 : ((Nat.ceil (2 * stepClock a J₂) + 2 : ℕ) : ℝ) ≤ (J : ℝ) := by
          exact_mod_cast hJ_ceil1
        push_cast at h2
        linarith
      have hsub_le : ((J - J₂ : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast Nat.sub_le J J₂
      linarith
    have hsJ_ge_J : (J : ℝ) ≤ s (φ J) := by
      have h1 : (J : ℝ) ≤ (φ J : ℝ) := by exact_mod_cast hφ_mono.id_le J
      linarith [hs_ge (φ J)]
    have hgJ_close : ∀ u (hu : u ∈ Set.Icc (0 : ℝ) T), ‖g (φ J) ⟨u, hu⟩ - y u‖ < tol :=
      fun u hu ↦ by
      rw [hy_eq_y₀ ⟨u, hu⟩, ← dist_eq_norm]
      exact (BoundedContinuousFunction.dist_coe_le_dist _).trans_lt (hJ₁ J hJ₁_le)
    let τ₁ : ℝ := s (φ J) + t
    let τ₂ : ℝ := s (φ J) + (t + h)
    have hτ₁_pos : 0 < τ₁ := by linarith [ht_ioo.1]
    have hτ₁₂ : τ₁ < τ₂ := by linarith
    have hconv_mem : ((τ₂ - τ₁)⁻¹) • (interpolatedPath a d τ₂ - interpolatedPath a d τ₁) ∈
        Metric.thickening (η / 2) (H (y t)) := by
      refine eulerPath_diff_mem_convexHull ha_pos ha_div hd_step
        (convex_thickening_nhds (hH_conv (y t)) (η / 2)) hτ₁_pos hτ₁₂ fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      let n₁ := stepClockIndex a τ₁
      let n₂ := stepClockIndex a τ₂
      have hn₁_spec := stepClockIndex_spec ha_pos ha_div hτ₁_pos
      have hn₂_spec := stepClockIndex_spec ha_pos ha_div (hτ₁_pos.trans hτ₁₂)
      have hm_ge_J : J ≤ m := by
        have hlt_clock : stepClock a J < stepClock a (m + 1) := by
          calc stepClock a J < (J : ℝ) := hstepClock_J_lt
            _ ≤ s (φ J) := hsJ_ge_J
            _ ≤ τ₁ := by dsimp only [τ₁]; linarith [ht_ioo.1]
            _ < stepClock a (n₁ + 1) := hn₁_spec.2
            _ ≤ stepClock a (m + 1) :=
                (stepClock_strictMono ha_pos).monotone (Nat.succ_le_succ hm.1)
        exact Nat.lt_succ_iff.mp ((stepClock_strictMono ha_pos).lt_iff_lt.mp hlt_clock)
      have hn₁_ge_J₂ : J₂ ≤ n₁ := by
        have hlt_clock : stepClock a J₂ < stepClock a (n₁ + 1) := by
          calc stepClock a J₂ ≤ stepClock a J := (stepClock_strictMono ha_pos).monotone hJ₂_le
            _ < (J : ℝ) := hstepClock_J_lt
            _ ≤ s (φ J) := hsJ_ge_J
            _ ≤ τ₁ := by dsimp only [τ₁]; linarith [ht_ioo.1]
            _ < stepClock a (n₁ + 1) := hn₁_spec.2
        exact Nat.lt_succ_iff.mp ((stepClock_strictMono ha_pos).lt_iff_lt.mp hlt_clock)
      have han₁_lt : a n₁ < min (δ / (4 * (M + 1))) (1 / 2) := ha_ge_J₂ n₁ hn₁_ge_J₂
      have hcm_ge : τ₁ - a n₁ < stepClock a m := by
        have hle : stepClock a n₁ ≤ stepClock a m := (stepClock_strictMono ha_pos).monotone hm.1
        linarith [hn₁_spec.2, stepClock_succ a n₁]
      have hcm_le : stepClock a m ≤ τ₂ :=
        ((stepClock_strictMono ha_pos).monotone hm.2).trans hn₂_spec.1
      let u_m : ℝ := max 0 (min T (stepClock a m - s (φ J)))
      have hu_m : u_m ∈ Set.Icc (0 : ℝ) T := ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
      have hdiff_lo : t - a n₁ < stepClock a m - s (φ J) := by dsimp only [τ₁] at hcm_ge; linarith
      have hdiff_hi : stepClock a m - s (φ J) ≤ t + h := by dsimp only [τ₂] at hcm_le; linarith
      have hum_close_diff : |u_m - (stepClock a m - s (φ J))| ≤ a n₁ := by
        dsimp only [u_m]
        rw [abs_le]
        constructor
        · by_cases hmin : T ≤ stepClock a m - s (φ J)
          · have : stepClock a m - s (φ J) ≤ T := hdiff_hi.trans hth_icc.2
            linarith [le_max_right (0 : ℝ) (min T (stepClock a m - s (φ J))), min_eq_left hmin,
              (ha_pos n₁).le]
          · push Not at hmin
            rw [min_eq_right hmin.le]
            linarith [le_max_right (0 : ℝ) (stepClock a m - s (φ J)), (ha_pos n₁).le]
        · by_cases hneg : min T (stepClock a m - s (φ J)) ≤ 0
          · rw [max_eq_left hneg]
            linarith [ht_ioo.1]
          · push Not at hneg
            rw [max_eq_right hneg.le]
            linarith [min_le_right T (stepClock a m - s (φ J)), (ha_pos n₁).le]
      have hum_close_t : |u_m - t| ≤ δ / (4 * (M + 1)) := by
        dsimp only [u_m]
        rw [abs_le]
        have ha_b : a n₁ ≤ δ / (4 * (M + 1)) := han₁_lt.le.trans (min_le_left _ _)
        have hh_b : h ≤ δ / (4 * (M + 1)) := hh_le.trans (min_le_right _ _)
        constructor
        · have hmin_ge : t - a n₁ ≤ min T (stepClock a m - s (φ J)) :=
            le_min (by linarith [hth_icc.2, ha_pos n₁]) (hdiff_lo.le)
          linarith [le_max_right (0 : ℝ) (min T (stepClock a m - s (φ J))), hmin_ge]
        · have : max 0 (min T (stepClock a m - s (φ J))) ≤ t + h :=
            max_le (by linarith [ht_ioo.1, hh_pos]) ((min_le_right _ _).trans hdiff_hi)
          linarith
      have hx_decomp : x m - y t =
          (g (φ J) ⟨u_m, hu_m⟩ - y u_m) + (y u_m - y t) +
          (interpolatedPath a d (stepClock a m) - interpolatedPath a d (s (φ J) + u_m)) +
          (interpolatedPath a w (stepClock a m) - interpolatedPath a w (s (φ J))) := by
        have hxm : x m =
            interpolatedPath a d (stepClock a m) + interpolatedPath a w (stepClock a m) := by
          rw [← interpolatedPath_stepClock ha_pos x m, hpath_eq]
        simp only [g, BoundedContinuousFunction.coe_mk]
        rw [hxm]
        abel_nf
      have ht1 : ‖g (φ J) ⟨u_m, hu_m⟩ - y u_m‖ < δ / 4 :=
        (hgJ_close u_m hu_m).trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have ht2 : ‖y u_m - y t‖ ≤ δ / 4 := by
        rw [← dist_eq_norm]
        calc dist (y u_m) (y t) ≤ M * dist u_m t :=
              hy_lip.dist_le_mul u_m hu_m t ht_icc
          _ ≤ M * (δ / (4 * (M + 1))) := by
              rw [Real.dist_eq]; exact mul_le_mul_of_nonneg_left hum_close_t hM_nn
          _ ≤ (M + 1) * (δ / (4 * (M + 1))) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = δ / 4 := by field_simp [show M + 1 ≠ 0 by linarith]
      have ht3 : ‖interpolatedPath a d (stepClock a m) - interpolatedPath a d (s (φ J) + u_m)‖ ≤
          δ / 4 := by
        have hcm_nn : 0 ≤ stepClock a m := stepClock_nonneg (fun k ↦ (ha_pos k).le) m
        have hsu_nn : 0 ≤ s (φ J) + u_m := by linarith [hsJ_ge_J, hu_m.1]
        calc ‖interpolatedPath a d (stepClock a m) - interpolatedPath a d (s (φ J) + u_m)‖
            ≤ M * dist (stepClock a m) (s (φ J) + u_m) :=
              norm_eulerPath_sub_le ha_pos ha_div hd_step hzM hsu_nn hcm_nn
          _ ≤ M * a n₁ := by
              rw [Real.dist_eq, show stepClock a m - (s (φ J) + u_m) =
                -(u_m - (stepClock a m - s (φ J))) by ring, abs_neg]
              exact mul_le_mul_of_nonneg_left hum_close_diff hM_nn
          _ ≤ (M + 1) * (δ / (4 * (M + 1))) :=
              mul_le_mul (by linarith) (han₁_lt.le.trans (min_le_left _ _)) (ha_pos n₁).le
                (by linarith)
          _ = δ / 4 := by field_simp [show M + 1 ≠ 0 by linarith]
      have ht4 :
          ‖interpolatedPath a w (stepClock a m) - interpolatedPath a w (s (φ J))‖ < δ / 4 := by
        let s' : ℝ := s (φ J) - 1
        have hs'_ge : S_w ≤ s' := by
          have h1 : S_w ≤ (Nat.ceil S_w : ℝ) := Nat.le_ceil _
          have h2 : ((Nat.ceil S_w + 2 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ_ceil2
          push_cast at h2
          dsimp only [s']; linarith
        let v₁ : ℝ := stepClock a m - s (φ J) + 1
        let v₂ : ℝ := 1
        have hv₁ : v₁ ∈ Set.Icc 0 (T + 1) := by
          have han₁_half : a n₁ < 1 / 2 := han₁_lt.trans_le (min_le_right _ _)
          dsimp only [v₁]
          exact ⟨by linarith [ht_ioo.1], by linarith [hth_icc.2]⟩
        have hv₂ : v₂ ∈ Set.Icc 0 (T + 1) := ⟨zero_le_one, by linarith⟩
        have hsplit_w : interpolatedPath a w (stepClock a m) - interpolatedPath a w (s (φ J)) =
            (interpolatedPath a w (s' + v₁) - interpolatedPath a w s') -
            (interpolatedPath a w (s' + v₂) - interpolatedPath a w s') := by
          have heq1 : s' + v₁ = stepClock a m := by dsimp only [s', v₁]; ring
          have heq2 : s' + v₂ = s (φ J) := by dsimp only [s', v₂]; ring
          rw [heq1, heq2]; abel
        rw [hsplit_w]
        calc ‖(interpolatedPath a w (s' + v₁) - interpolatedPath a w s') -
                (interpolatedPath a w (s' + v₂) - interpolatedPath a w s')‖
            ≤ ‖interpolatedPath a w (s' + v₁) - interpolatedPath a w s'‖ +
                ‖interpolatedPath a w (s' + v₂) - interpolatedPath a w s'‖ := norm_sub_le _ _
          _ < δ / 8 + δ / 8 := add_lt_add (hw_osc s' hs'_ge v₁ hv₁) (hw_osc s' hs'_ge v₂ hv₂)
          _ = δ / 4 := by ring
      have hdist_xm : dist (x m) (y t) < δ := by
        rw [dist_eq_norm, hx_decomp]
        have htri1 := norm_add_le
          ((g (φ J) ⟨u_m, hu_m⟩ - y u_m) + (y u_m - y t) +
            (interpolatedPath a d (stepClock a m) - interpolatedPath a d (s (φ J) + u_m)))
          (interpolatedPath a w (stepClock a m) - interpolatedPath a w (s (φ J)))
        have htri2 := norm_add_le
          ((g (φ J) ⟨u_m, hu_m⟩ - y u_m) + (y u_m - y t))
          (interpolatedPath a d (stepClock a m) - interpolatedPath a d (s (φ J) + u_m))
        have htri3 := norm_add_le (g (φ J) ⟨u_m, hu_m⟩ - y u_m) (y u_m - y t)
        linarith
      exact hδ_thick (x m) hdist_xm (z m) (hz m)
    obtain ⟨w_H, hw_H_mem, hw_H_dist⟩ := Metric.mem_thickening_iff.mp hconv_mem
    have hτ_diff : τ₂ - τ₁ = h := by dsimp only [τ₁, τ₂]; ring
    have havg_close : dist (((τ₂ - τ₁)⁻¹) • (interpolatedPath a d τ₂ - interpolatedPath a d τ₁))
        (v t) < η / 2 := by
      rw [hτ_diff, dist_eq_norm]
      have hdecomp : h⁻¹ • (interpolatedPath a d τ₂ - interpolatedPath a d τ₁) - v t =
          (h⁻¹ • (y (t + h) - y t) - v t) +
          h⁻¹ • (g (φ J) ⟨t + h, hth_icc⟩ - y (t + h)) -
          h⁻¹ • (g (φ J) ⟨t, ht_icc⟩ - y t) := by
        simp only [g, τ₁, τ₂, BoundedContinuousFunction.coe_mk, smul_add, smul_sub]
        abel_nf
      rw [hdecomp]
      have hg1 : ‖h⁻¹ • (g (φ J) ⟨t + h, hth_icc⟩ - y (t + h))‖ < η / 6 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh_pos.le)]
        calc h⁻¹ * ‖g (φ J) ⟨t + h, hth_icc⟩ - y (t + h)‖
            < h⁻¹ * (h * η / 12) := mul_lt_mul_of_pos_left
              ((hgJ_close (t + h) hth_icc).trans_le
                ((min_le_left _ _).trans (min_le_right _ _))) (inv_pos.mpr hh_pos)
          _ = η / 12 := by field_simp [hh_pos.ne']
          _ < η / 6 := by linarith
      have hg2 : ‖h⁻¹ • (g (φ J) ⟨t, ht_icc⟩ - y t)‖ < η / 6 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh_pos.le)]
        calc h⁻¹ * ‖g (φ J) ⟨t, ht_icc⟩ - y t‖
            < h⁻¹ * (h * η / 12) := mul_lt_mul_of_pos_left
              ((hgJ_close t ht_icc).trans_le
                ((min_le_left _ _).trans (min_le_right _ _))) (inv_pos.mpr hh_pos)
          _ = η / 12 := by field_simp [hh_pos.ne']
          _ < η / 6 := by linarith
      have htriA := norm_sub_le
        ((h⁻¹ • (y (t + h) - y t) - v t) + h⁻¹ • (g (φ J) ⟨t + h, hth_icc⟩ - y (t + h)))
        (h⁻¹ • (g (φ J) ⟨t, ht_icc⟩ - y t))
      have htriB := norm_add_le
        (h⁻¹ • (y (t + h) - y t) - v t)
        (h⁻¹ • (g (φ J) ⟨t + h, hth_icc⟩ - y (t + h)))
      linarith
    refine ⟨w_H, hw_H_mem, ?_⟩
    calc dist (v t) w_H
        ≤ dist (v t) (((τ₂ - τ₁)⁻¹) • (interpolatedPath a d τ₂ - interpolatedPath a d τ₁)) +
            dist (((τ₂ - τ₁)⁻¹) • (interpolatedPath a d τ₂ - interpolatedPath a d τ₁)) w_H :=
          dist_triangle _ _ _
      _ < η / 2 + η / 2 := by rw [dist_comm (v t)]; exact add_lt_add havg_close hw_H_dist
      _ = η := add_halves η
  obtain ⟨J_end, hJ_end⟩ := Metric.tendsto_atTop.mp hy₀_lim (ε / 2) (half_pos hε)
  let J : ℕ := max J_end (Nat.ceil S_noise + 1)
  have hJ_ge1 : J_end ≤ J := le_max_left _ _
  have hsJ_ge_S : S_noise ≤ s (φ J) := by
    have h1 : S_noise ≤ (Nat.ceil S_noise : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil S_noise + 1 : ℕ) : ℝ) ≤ (J : ℝ) := by
      exact_mod_cast le_max_right J_end (Nat.ceil S_noise + 1)
    have h3 : (J : ℝ) ≤ (φ J : ℝ) := by exact_mod_cast hφ_mono.id_le J
    push_cast at h2
    linarith [hs_ge (φ J)]
  obtain ⟨u, hu, hu_far⟩ := hs_no (φ J) y ⟨v, hv_int, hy_rep, hv_mem⟩
  refine hu_far ?_
  have hclose : ‖g (φ J) ⟨u, hu⟩ - y u‖ < ε / 2 := by
    rw [hy_eq_y₀ ⟨u, hu⟩, ← dist_eq_norm]
    exact (BoundedContinuousFunction.dist_coe_le_dist _).trans_lt (hJ_end J hJ_ge1)
  dsimp only [g] at hclose
  have hrewrite : interpolatedPath a x (s (φ J) + u) - y u =
      (interpolatedPath a d (s (φ J) + u) + interpolatedPath a w (s (φ J)) - y u) +
      (interpolatedPath a w (s (φ J) + u) - interpolatedPath a w (s (φ J))) := by
    rw [hpath_eq (s (φ J) + u)]; abel
  rw [hrewrite]
  calc ‖(interpolatedPath a d (s (φ J) + u) + interpolatedPath a w (s (φ J)) - y u) +
          (interpolatedPath a w (s (φ J) + u) - interpolatedPath a w (s (φ J)))‖
      ≤ ‖interpolatedPath a d (s (φ J) + u) + interpolatedPath a w (s (φ J)) - y u‖ +
          ‖interpolatedPath a w (s (φ J) + u) - interpolatedPath a w (s (φ J))‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hclose (hnoise_osc (s (φ J)) hsJ_ge_S u hu)
    _ = ε := add_halves ε

/-- **Benaïm–Hofbauer–Sorin differential inclusion tracking theorem (almost-sure martingale form)**:
on a finite measure space and a finite-dimensional real inner product space `E`, for a bounded
stochastic recursive inclusion `x (n + 1) = x n + a n • (z n + d n)` with `z n ∈ H (x n)`,
Marchaud map `H`, positive Robbins–Monro step sizes `a`, and $L^2$ martingale-difference noise `d`
satisfying `μ[‖d n‖^2 | ℱ n] ≤ K * (1 + ‖x n‖^2)` a.s., `interpolatedPath a (fun n ↦ x n ω)` is
almost surely an asymptotic pseudotrajectory of $\dot{y}(t) \in H(y(t))$ on the event where
`{x n ω}` is bounded. -/
theorem ae_isDiffInclusionAPT_interpolatedPath
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_div : ¬ Summable a)
    (ha_sum : Summable (fun n ↦ a n ^ 2)) {H : E → Set E} (hH : ODE.IsMarchaudMap H)
    {x z d : ℕ → Ω → E} (hrec : ∀ n ω, x (n + 1) ω = x n ω + a n • (z n ω + d n ω))
    (hz : ∀ n ω, z n ω ∈ H (x n ω)) (hd : IsMartingaleDifference d ℱ μ)
    (hd_L2 : ∀ n, MemLp (d n) 2 μ) {K : ℝ} (hK_nn : 0 ≤ K)
    (hcond : ∀ n : ℕ, ∀ᵐ ω ∂μ, μ[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] ω ≤ K * (1 + ‖x n ω‖ ^ 2)) :
    ∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦ ‖x n ω‖) →
      IsDiffInclusionAPT H (interpolatedPath a (fun n ↦ x n ω)) := by
  have ha_zero : Tendsto a atTop (𝓝 0) := by
    have hsq0 : Tendsto (fun n ↦ a n ^ 2) atTop (𝓝 0) := ha_sum.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at hsq0 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hsq0 (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hlt
    rw [Real.dist_eq, sub_zero, abs_of_pos (ha_pos n)]
    nlinarith [ha_pos n]
  have hcond_nn : ∀ᵐ ω ∂μ, ∀ n : ℕ, 0 ≤ μ[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] ω :=
    ae_all_iff.mpr fun n ↦ condExp_nonneg (m := ℱ n) (ae_of_all _ fun _ ↦ sq_nonneg _)
  filter_upwards [ae_isKushnerClarkNoise_on_event hd hd_L2 a, ae_all_iff.mpr hcond, hcond_nn] with
    ω hkc_ev hcondω hcnn ⟨R₀, hR₀⟩
  let R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  have hxR : ∀ n, ‖x n ω‖ ≤ R := fun n ↦ (hR₀ ⟨n, rfl⟩).trans (le_max_left _ _)
  have hsum_cond : Summable (fun n ↦ a n ^ 2 * μ[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] ω) := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (sq_nonneg _) (hcnn n))
      (fun n ↦ ?_)
      (ha_sum.mul_left (K * (1 + R ^ 2)))
    have hxsq : ‖x n ω‖ ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hR_nn]; exact hxR n)
    calc a n ^ 2 * μ[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] ω
        ≤ a n ^ 2 * (K * (1 + ‖x n ω‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hcondω n) (sq_nonneg _)
      _ ≤ a n ^ 2 * (K * (1 + R ^ 2)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      _ = K * (1 + R ^ 2) * a n ^ 2 := by ring
  exact isDiffInclusionAPT_interpolatedPath_of_kushnerClark ha_pos ha_div ha_zero hH
    (fun n ↦ hrec n ω) (fun n ↦ hz n ω) ⟨R₀, hR₀⟩ (hkc_ev hsum_cond)

end BenaimHofbauerSorin

end ProbabilityTheory
