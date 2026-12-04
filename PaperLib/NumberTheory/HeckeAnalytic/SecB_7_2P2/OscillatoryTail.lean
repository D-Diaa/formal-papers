/-
Copyright (c) 2026 The PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Compactness.Compact

/-!
# The Oscillatory Tail Function `G_x(t)` on `ℝ \ {t₀}`

This module defines and analyzes the oscillatory tail function `oscillatoryTail t₀ x t`
corresponding to `G_x(t)` in Section B.7.2:

`G_x(t) = (1 - (M - 1)^{i(t₀ - t)}) / (i * log (M - 1) * (t₀ - t))`
`        + ∑'_{n ≥ M} ((1 - (n - 1)^{i(t₀ - t)}) / (i * (t₀ - t))) * (1 / log n - 1 / log (n - 1))`

where `M = max 3 ⌈x⌉₊` (so `M ≥ 3` and `M - 1 ≥ 2`, ensuring `log (M - 1) > 0`; when `x > 2`,
`M = ⌈x⌉₊` is the least integer `≥ x`).

## Main declarations

- `TauCeti.LSeries.oscillatoryCutoff`: `M = max 3 ⌈x⌉₊`.
- `TauCeti.LSeries.oscillatoryTailTerm`: the `k`-th term of the series defining `G_x(t)`.
- `TauCeti.LSeries.oscillatoryTail`: the function `G_x(t)`.
- `TauCeti.LSeries.summable_oscillatoryTailTerm`: absolute convergence.
- `TauCeti.LSeries.norm_oscillatoryTail_le`: explicit bound `4 / (|t - t₀| * log (M - 1))`.
- `TauCeti.LSeries.exists_norm_oscillatoryTail_le_div_log`: uniform `O_K(1 / log x)` bound on
  compact `K ⊆ ℝ \ {t₀}`.
- `TauCeti.LSeries.continuousOn_oscillatoryTail`: continuity on `{t | t ≠ t₀}`.
- `TauCeti.LSeries.tendstoUniformlyOn_oscillatoryTail_partialSum`: uniform convergence of the
  defining series on compact `K ⊆ ℝ \ {t₀}`.
- `TauCeti.LSeries.sum_abel_oscillatoryTail`,
  `TauCeti.LSeries.tendstoUniformlyOn_abel_oscillatoryTail`: exact Abel-summation identity
  connecting `oscillatoryTail` to the telescoping difference sum.
-/

public section

open Filter Set Metric Complex
open scoped Topology Real BigOperators

namespace TauCeti.LSeries

section OscillatoryTail

/-- The integer cutoff `M = max 3 ⌈x⌉₊` ensuring `M - 1 ≥ 2` and `log (M - 1) > 0`;
for `x > 2` this equals `⌈x⌉₊`, the least integer `≥ x`. -/
noncomputable def oscillatoryCutoff (x : ℝ) : ℕ := max 3 ⌈x⌉₊

/-- Definitional expansion of `oscillatoryCutoff`. -/
theorem oscillatoryCutoff_def (x : ℝ) : oscillatoryCutoff x = max 3 ⌈x⌉₊ := (rfl)

/-- For `x > 2`, `oscillatoryCutoff x = ⌈x⌉₊`. -/
theorem oscillatoryCutoff_eq_ceil {x : ℝ} (hx : 2 < x) : oscillatoryCutoff x = ⌈x⌉₊ := by
  rw [oscillatoryCutoff_def, max_eq_right]
  have h2 : 2 < ⌈x⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hx)
  omega

/-- `3 ≤ oscillatoryCutoff x` for every `x : ℝ`. -/
theorem three_le_oscillatoryCutoff (x : ℝ) : 3 ≤ oscillatoryCutoff x := le_max_left _ _

/-- `x ≤ oscillatoryCutoff x` for every `x : ℝ`. -/
theorem le_oscillatoryCutoff (x : ℝ) : x ≤ (oscillatoryCutoff x : ℝ) :=
  (Nat.le_ceil x).trans (Nat.cast_le.mpr (le_max_right _ _))

/-- `2 ≤ oscillatoryCutoff x - 1` for every `x : ℝ`. -/
theorem two_le_oscillatoryCutoff_sub_one (x : ℝ) : 2 ≤ oscillatoryCutoff x - 1 := by
  have := three_le_oscillatoryCutoff x; omega

/-- `0 < Real.log ((oscillatoryCutoff x - 1 : ℕ) : ℝ)` for every `x : ℝ`. -/
theorem log_oscillatoryCutoff_sub_one_pos (x : ℝ) :
    0 < Real.log ((oscillatoryCutoff x - 1 : ℕ) : ℝ) := by
  refine Real.log_pos ?_
  have h2 : (2 : ℝ) ≤ ((oscillatoryCutoff x - 1 : ℕ) : ℝ) := by
    exact_mod_cast two_le_oscillatoryCutoff_sub_one x
  linarith

/-- The `k`-th summand of the series in `G_x(t)` (indexed from `k = 0`, corresponding to
`n = oscillatoryCutoff x + k ≥ 3`):
`((1 - (n - 1)^{i(t₀ - t)}) / (i * (t₀ - t))) * (1 / log n - 1 / log (n - 1))`. -/
noncomputable def oscillatoryTailTerm (t₀ x t : ℝ) (k : ℕ) : ℂ :=
  let n : ℕ := oscillatoryCutoff x + k
  ((1 - ((n - 1 : ℕ) : ℂ) ^ (I * ((t₀ - t : ℝ) : ℂ))) / (I * ((t₀ - t : ℝ) : ℂ))) *
    (((Real.log (n : ℝ))⁻¹ - (Real.log ((n - 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)

/-- Definitional expansion of `oscillatoryTailTerm`. -/
theorem oscillatoryTailTerm_def (t₀ x t : ℝ) (k : ℕ) :
    oscillatoryTailTerm t₀ x t k =
      ((1 - ((oscillatoryCutoff x + k - 1 : ℕ) : ℂ) ^ (I * ((t₀ - t : ℝ) : ℂ))) /
        (I * ((t₀ - t : ℝ) : ℂ))) *
        (((Real.log ((oscillatoryCutoff x + k : ℕ) : ℝ))⁻¹ -
          (Real.log ((oscillatoryCutoff x + k - 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) :=
  (rfl)

/-- The oscillatory tail function `G_x(t)` on `ℝ \ {t₀}`:
`G_x(t) = (1 - (M - 1)^{i(t₀ - t)}) / (i * log (M - 1) * (t₀ - t))`
`        + ∑'_{k : ℕ} oscillatoryTailTerm t₀ x t k`
where `M = oscillatoryCutoff x`. -/
noncomputable def oscillatoryTail (t₀ x t : ℝ) : ℂ :=
  (1 - ((oscillatoryCutoff x - 1 : ℕ) : ℂ) ^ (I * ((t₀ - t : ℝ) : ℂ))) /
      (I * (Real.log ((oscillatoryCutoff x - 1 : ℕ) : ℝ) : ℂ) * ((t₀ - t : ℝ) : ℂ)) +
    ∑' k : ℕ, oscillatoryTailTerm t₀ x t k

/-- Definitional expansion of `oscillatoryTail`. -/
theorem oscillatoryTail_def (t₀ x t : ℝ) :
    oscillatoryTail t₀ x t =
      (1 - ((oscillatoryCutoff x - 1 : ℕ) : ℂ) ^ (I * ((t₀ - t : ℝ) : ℂ))) /
          (I * (Real.log ((oscillatoryCutoff x - 1 : ℕ) : ℝ) : ℂ) * ((t₀ - t : ℝ) : ℂ)) +
        ∑' k : ℕ, oscillatoryTailTerm t₀ x t k :=
  (rfl)

/-- The telescoping positive sequence `k ↦ (log (M + k - 1))⁻¹ - (log (M + k))⁻¹`. -/
noncomputable def invLogDiff (M k : ℕ) : ℝ :=
  (Real.log ((M + k - 1 : ℕ) : ℝ))⁻¹ - (Real.log ((M + k : ℕ) : ℝ))⁻¹

/-- Definitional expansion of `invLogDiff`. -/
theorem invLogDiff_def (M k : ℕ) :
    invLogDiff M k = (Real.log ((M + k - 1 : ℕ) : ℝ))⁻¹ - (Real.log ((M + k : ℕ) : ℝ))⁻¹ :=
  (rfl)

/-- For `M ≥ 3`, `invLogDiff M k ≥ 0`. -/
theorem invLogDiff_nonneg {M : ℕ} (hM : 3 ≤ M) (k : ℕ) : 0 ≤ invLogDiff M k := by
  dsimp only [invLogDiff]
  have h1 : (1 : ℝ) < ((M + k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 < M + k - 1)
  have hle : ((M + k - 1 : ℕ) : ℝ) ≤ ((M + k : ℕ) : ℝ) := by
    exact_mod_cast (by omega : M + k - 1 ≤ M + k)
  have hlog1 : 0 < Real.log ((M + k - 1 : ℕ) : ℝ) := Real.log_pos h1
  have hlog_le : Real.log ((M + k - 1 : ℕ) : ℝ) ≤ Real.log ((M + k : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) hle
  exact sub_nonneg.mpr (inv_anti₀ hlog1 hlog_le)

/-- Partial sum of `invLogDiff M` telescopes to `(log (M - 1))⁻¹ - (log (M + N - 1))⁻¹`. -/
theorem sum_range_invLogDiff {M : ℕ} (hM : 3 ≤ M) (N : ℕ) :
    ∑ k ∈ Finset.range N, invLogDiff M k =
      (Real.log ((M - 1 : ℕ) : ℝ))⁻¹ - (Real.log ((M + N - 1 : ℕ) : ℝ))⁻¹ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, invLogDiff]
    have h1 : M + (N + 1) - 1 = M + N := by omega
    rw [h1]
    ring

/-- The telescoping series `∑' k, invLogDiff M k` converges to `(log (M - 1))⁻¹`. -/
theorem hasSum_invLogDiff {M : ℕ} (hM : 3 ≤ M) :
    HasSum (invLogDiff M) (Real.log ((M - 1 : ℕ) : ℝ))⁻¹ := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (invLogDiff_nonneg hM)]
  simp_rw [sum_range_invLogDiff hM]
  have hlim : Tendsto (fun N : ℕ ↦ (Real.log ((M + N - 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ ((M + N - 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
    exact (Real.tendsto_log_atTop.comp h1).inv_tendsto_atTop
  simpa using tendsto_const_nhds.sub hlim

/-- For any positive natural `m` and real `u`, `‖1 - (m : ℂ) ^ (I * u)‖ ≤ 2`. -/
private lemma norm_one_sub_natCast_cpow_I_mul_le {m : ℕ} (hm : 0 < m) (u : ℝ) :
    ‖(1 : ℂ) - (m : ℂ) ^ (I * (u : ℂ))‖ ≤ 2 := by
  calc ‖(1 : ℂ) - (m : ℂ) ^ (I * (u : ℂ))‖
      ≤ ‖(1 : ℂ)‖ + ‖(m : ℂ) ^ (I * (u : ℂ))‖ := norm_sub_le _ _
    _ = 1 + (m : ℝ) ^ (I * (u : ℂ)).re := by
        rw [norm_one, Complex.norm_natCast_cpow_of_pos hm]
    _ = 2 := by simp; norm_num

/-- A compact set `K ⊆ ℝ` missing `t₀` is bounded away from `t₀` by a positive distance `δ > 0`. -/
private lemma exists_pos_le_abs_sub (t₀ : ℝ) {K : Set ℝ} (hK : IsCompact K) (hKt₀ : t₀ ∉ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ K, δ ≤ |t - t₀| := by
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · exact ⟨1, one_pos, fun t ht ↦ (by rw [hKe] at ht; exact ht.elim)⟩
  · have hcont : ContinuousOn (fun t : ℝ ↦ |t - t₀|) K :=
      (continuous_abs.comp (continuous_id.sub continuous_const)).continuousOn
    obtain ⟨t₁, ht₁, hmin⟩ := hK.exists_isMinOn hKne hcont
    have hne : t₁ ≠ t₀ := fun h ↦ hKt₀ (h ▸ ht₁)
    exact ⟨|t₁ - t₀|, abs_pos.mpr (sub_ne_zero.mpr hne), fun t ht ↦ hmin ht⟩

/-- At the singular point `t = t₀`, `oscillatoryTailTerm t₀ x t₀ k = 0` by totalized division. -/
@[simp]
theorem oscillatoryTailTerm_self (t₀ x : ℝ) (k : ℕ) :
    oscillatoryTailTerm t₀ x t₀ k = 0 := by
  simp [oscillatoryTailTerm]

/-- At the singular point `t = t₀`, `oscillatoryTail t₀ x t₀ = 0` by totalized division. -/
@[simp]
theorem oscillatoryTail_self (t₀ x : ℝ) :
    oscillatoryTail t₀ x t₀ = 0 := by
  simp [oscillatoryTail]

/-- Termwise norm bound:
`‖oscillatoryTailTerm t₀ x t k‖ ≤ (2 / |t - t₀|) * invLogDiff (oscillatoryCutoff x) k`. -/
theorem norm_oscillatoryTailTerm_le (t₀ x t : ℝ) (k : ℕ) :
    ‖oscillatoryTailTerm t₀ x t k‖ ≤
      (2 / |t - t₀|) * invLogDiff (oscillatoryCutoff x) k := by
  have hM := three_le_oscillatoryCutoff x
  have hpos : 0 < oscillatoryCutoff x + k - 1 := by omega
  have hdiff_nn : 0 ≤ invLogDiff (oscillatoryCutoff x) k := invLogDiff_nonneg hM k
  rw [oscillatoryTailTerm_def, norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have habs_diff : |(Real.log ((oscillatoryCutoff x + k : ℕ) : ℝ))⁻¹ -
      (Real.log ((oscillatoryCutoff x + k - 1 : ℕ) : ℝ))⁻¹| =
      invLogDiff (oscillatoryCutoff x) k := by
    rw [show (Real.log ((oscillatoryCutoff x + k : ℕ) : ℝ))⁻¹ -
        (Real.log ((oscillatoryCutoff x + k - 1 : ℕ) : ℝ))⁻¹ =
        -invLogDiff (oscillatoryCutoff x) k by dsimp only [invLogDiff]; ring,
      abs_neg, abs_of_nonneg hdiff_nn]
  rw [habs_diff, abs_sub_comm]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (norm_one_sub_natCast_cpow_I_mul_le hpos (t₀ - t)) (abs_nonneg _))
    hdiff_nn

/-- Absolute summability of the norms of `oscillatoryTailTerm t₀ x t`. -/
theorem summable_norm_oscillatoryTailTerm (t₀ x t : ℝ) :
    Summable (fun k ↦ ‖oscillatoryTailTerm t₀ x t k‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_oscillatoryTailTerm_le t₀ x t)
    ((hasSum_invLogDiff (three_le_oscillatoryCutoff x)).summable.mul_left (2 / |t - t₀|))

/-- Absolute summability of `oscillatoryTailTerm t₀ x t`. -/
theorem summable_oscillatoryTailTerm (t₀ x t : ℝ) :
    Summable (oscillatoryTailTerm t₀ x t) :=
  (summable_norm_oscillatoryTailTerm t₀ x t).of_norm

/-- Explicit upper bound `‖oscillatoryTail t₀ x t‖ ≤ 4 / (|t - t₀| * log (M - 1))` for `t ≠ t₀`. -/
theorem norm_oscillatoryTail_le (t₀ x : ℝ) {t : ℝ} (ht : t ≠ t₀) :
    ‖oscillatoryTail t₀ x t‖ ≤
      4 / (|t - t₀| * Real.log ((oscillatoryCutoff x - 1 : ℕ) : ℝ)) := by
  have hM := three_le_oscillatoryCutoff x
  have hlog : 0 < Real.log ((oscillatoryCutoff x - 1 : ℕ) : ℝ) :=
    log_oscillatoryCutoff_sub_one_pos x
  have habs : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr ht)
  rw [oscillatoryTail_def]
  have h1 : ‖(1 - ((oscillatoryCutoff x - 1 : ℕ) : ℂ) ^ (I * ((t₀ - t : ℝ) : ℂ))) /
      (I * (Real.log ((oscillatoryCutoff x - 1 : ℕ) : ℝ) : ℂ) * ((t₀ - t : ℝ) : ℂ))‖ ≤
      2 / (|t - t₀| * Real.log ((oscillatoryCutoff x - 1 : ℕ) : ℝ)) := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlog,
      abs_sub_comm, mul_comm (Real.log _)]
    have hpos : 0 < oscillatoryCutoff x - 1 := by omega
    exact div_le_div_of_nonneg_right
      (norm_one_sub_natCast_cpow_I_mul_le hpos (t₀ - t)) (by positivity)
  have h2 : ‖∑' k : ℕ, oscillatoryTailTerm t₀ x t k‖ ≤
      2 / (|t - t₀| * Real.log ((oscillatoryCutoff x - 1 : ℕ) : ℝ)) := by
    have hsum := summable_norm_oscillatoryTailTerm t₀ x t
    have hinv := hasSum_invLogDiff hM
    calc ‖∑' k : ℕ, oscillatoryTailTerm t₀ x t k‖
        ≤ ∑' k : ℕ, ‖oscillatoryTailTerm t₀ x t k‖ := norm_tsum_le_tsum_norm hsum
      _ ≤ ∑' k : ℕ, (2 / |t - t₀|) * invLogDiff (oscillatoryCutoff x) k :=
          hsum.tsum_le_tsum (norm_oscillatoryTailTerm_le t₀ x t)
            (hinv.summable.mul_left _)
      _ = (2 / |t - t₀|) * (Real.log ((oscillatoryCutoff x - 1 : ℕ) : ℝ))⁻¹ := by
          rw [tsum_mul_left, hinv.tsum_eq]
      _ = 2 / (|t - t₀| * Real.log ((oscillatoryCutoff x - 1 : ℕ) : ℝ)) := by
          field_simp
  calc ‖(1 - ((oscillatoryCutoff x - 1 : ℕ) : ℂ) ^ (I * ((t₀ - t : ℝ) : ℂ))) /
        (I * (Real.log ((oscillatoryCutoff x - 1 : ℕ) : ℝ) : ℂ) * ((t₀ - t : ℝ) : ℂ)) +
        ∑' k : ℕ, oscillatoryTailTerm t₀ x t k‖
      ≤ _ + _ := norm_add_le _ _
    _ ≤ 2 / (|t - t₀| * Real.log ((oscillatoryCutoff x - 1 : ℕ) : ℝ)) +
        2 / (|t - t₀| * Real.log ((oscillatoryCutoff x - 1 : ℕ) : ℝ)) := add_le_add h1 h2
    _ = 4 / (|t - t₀| * Real.log ((oscillatoryCutoff x - 1 : ℕ) : ℝ)) := by ring

/-- Uniform convergence of the partial sums defining `oscillatoryTail t₀ x` on every compact
subset `K ⊆ ℝ \ {t₀}`. -/
theorem tendstoUniformlyOn_oscillatoryTail_partialSum (t₀ x : ℝ)
    {K : Set ℝ} (hK : IsCompact K) (hKt₀ : t₀ ∉ K) :
    TendstoUniformlyOn
      (fun (N : ℕ) (t : ℝ) ↦
        (1 - ((oscillatoryCutoff x - 1 : ℕ) : ℂ) ^ (I * ((t₀ - t : ℝ) : ℂ))) /
          (I * (Real.log ((oscillatoryCutoff x - 1 : ℕ) : ℝ) : ℂ) * ((t₀ - t : ℝ) : ℂ)) +
        ∑ k ∈ Finset.range N, oscillatoryTailTerm t₀ x t k)
      (oscillatoryTail t₀ x) atTop K := by
  have hM := three_le_oscillatoryCutoff x
  obtain ⟨δ, hδ, hdist⟩ := exists_pos_le_abs_sub t₀ hK hKt₀
  have htail : Tendsto (fun N : ℕ ↦ (2 / δ) * ∑' k : ℕ, invLogDiff (oscillatoryCutoff x) (k + N))
      atTop (𝓝 0) := by
    simpa using (tendsto_sum_nat_add (invLogDiff (oscillatoryCutoff x))).const_mul (2 / δ)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_order.1 htail).2 ε hε] with N hN t ht
  have hsum := summable_oscillatoryTailTerm t₀ x t
  rw [dist_eq_norm, oscillatoryTail_def]
  have hsub_eq :
      ((1 - ((oscillatoryCutoff x - 1 : ℕ) : ℂ) ^ (I * ((t₀ - t : ℝ) : ℂ))) /
          (I * (Real.log ((oscillatoryCutoff x - 1 : ℕ) : ℝ) : ℂ) * ((t₀ - t : ℝ) : ℂ)) +
        ∑' k : ℕ, oscillatoryTailTerm t₀ x t k) -
      ((1 - ((oscillatoryCutoff x - 1 : ℕ) : ℂ) ^ (I * ((t₀ - t : ℝ) : ℂ))) /
          (I * (Real.log ((oscillatoryCutoff x - 1 : ℕ) : ℝ) : ℂ) * ((t₀ - t : ℝ) : ℂ)) +
        ∑ k ∈ Finset.range N, oscillatoryTailTerm t₀ x t k) =
      ∑' k : ℕ, oscillatoryTailTerm t₀ x t (k + N) := by
    rw [← hsum.sum_add_tsum_nat_add N]
    ring
  rw [hsub_eq]
  have hsumN : Summable (fun k : ℕ ↦ ‖oscillatoryTailTerm t₀ x t (k + N)‖) :=
    (summable_nat_add_iff N).mpr (summable_norm_oscillatoryTailTerm t₀ x t)
  have hinvN : Summable (fun k : ℕ ↦ invLogDiff (oscillatoryCutoff x) (k + N)) :=
    (summable_nat_add_iff N).mpr (hasSum_invLogDiff hM).summable
  have hbd : ‖∑' k : ℕ, oscillatoryTailTerm t₀ x t (k + N)‖ ≤
      (2 / δ) * ∑' k : ℕ, invLogDiff (oscillatoryCutoff x) (k + N) := by
    calc ‖∑' k : ℕ, oscillatoryTailTerm t₀ x t (k + N)‖
        ≤ ∑' k : ℕ, ‖oscillatoryTailTerm t₀ x t (k + N)‖ := norm_tsum_le_tsum_norm hsumN
      _ ≤ ∑' k : ℕ, (2 / δ) * invLogDiff (oscillatoryCutoff x) (k + N) :=
          hsumN.tsum_le_tsum (fun k ↦
            (norm_oscillatoryTailTerm_le t₀ x t (k + N)).trans
              (mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_left zero_le_two hδ (hdist t ht))
                (invLogDiff_nonneg hM _)))
            (hinvN.mul_left _)
      _ = (2 / δ) * ∑' k : ℕ, invLogDiff (oscillatoryCutoff x) (k + N) := tsum_mul_left
  exact hbd.trans_lt hN

/-- Continuity of `oscillatoryTail t₀ x` on `{t : ℝ | t ≠ t₀}`. -/
theorem continuousOn_oscillatoryTail (t₀ x : ℝ) :
    ContinuousOn (oscillatoryTail t₀ x) {t : ℝ | t ≠ t₀} := by
  have hM := three_le_oscillatoryCutoff x
  have hlog_ne : (Real.log ((oscillatoryCutoff x - 1 : ℕ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (log_oscillatoryCutoff_sub_one_pos x).ne'
  intro t ht
  set r : ℝ := |t - t₀| / 2 with hr_def
  have hr : 0 < r := half_pos (abs_pos.mpr (sub_ne_zero.mpr ht))
  have hIcc_ne : t₀ ∉ Icc (t - r) (t + r) := by
    intro hmem
    have hle : |t - t₀| ≤ r := abs_le.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
    linarith [hr_def]
  have hunif := tendstoUniformlyOn_oscillatoryTail_partialSum t₀ x isCompact_Icc hIcc_ne
  have hcont_part (N : ℕ) : ContinuousOn
      (fun u : ℝ ↦
        (1 - ((oscillatoryCutoff x - 1 : ℕ) : ℂ) ^ (I * ((t₀ - u : ℝ) : ℂ))) /
          (I * (Real.log ((oscillatoryCutoff x - 1 : ℕ) : ℝ) : ℂ) * ((t₀ - u : ℝ) : ℂ)) +
        ∑ k ∈ Finset.range N, oscillatoryTailTerm t₀ x u k) (Icc (t - r) (t + r)) := by
    have hcpow_cont (m : ℕ) (hm : 0 < m) :
        Continuous fun u : ℝ ↦ (m : ℂ) ^ (I * ((t₀ - u : ℝ) : ℂ)) :=
      continuous_const.cpow
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)))
        (fun _ ↦ Or.inl (by simp [hm]))
    have h1 : ContinuousOn (fun u : ℝ ↦
        (1 - ((oscillatoryCutoff x - 1 : ℕ) : ℂ) ^ (I * ((t₀ - u : ℝ) : ℂ))) /
          (I * (Real.log ((oscillatoryCutoff x - 1 : ℕ) : ℝ) : ℂ) * ((t₀ - u : ℝ) : ℂ)))
        (Icc (t - r) (t + r)) := by
      refine (continuousOn_const.sub (hcpow_cont _ (by omega)).continuousOn).div ?_ ?_
      · exact continuousOn_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn
      · intro u hu
        have hu_ne : u ≠ t₀ := fun h ↦ hIcc_ne (h ▸ hu)
        exact mul_ne_zero (mul_ne_zero I_ne_zero hlog_ne)
          (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hu_ne.symm))
    have h2 : ContinuousOn
        (fun u : ℝ ↦ ∑ k ∈ Finset.range N, oscillatoryTailTerm t₀ x u k)
        (Icc (t - r) (t + r)) := by
      refine Finset.induction_on (Finset.range N) continuousOn_const fun k s hk ih ↦ ?_
      simp_rw [Finset.sum_insert hk]
      refine ContinuousOn.add ?_ ih
      simp_rw [oscillatoryTailTerm_def]
      refine ((continuousOn_const.sub (hcpow_cont _ (by omega)).continuousOn).div ?_ ?_).mul
        continuousOn_const
      · exact continuousOn_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn
      · intro u hu
        have hu_ne : u ≠ t₀ := fun h ↦ hIcc_ne (h ▸ hu)
        exact mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hu_ne.symm))
    exact h1.add h2
  have hcont_Icc : ContinuousOn (oscillatoryTail t₀ x) (Icc (t - r) (t + r)) :=
    hunif.continuousOn (Eventually.of_forall hcont_part).frequently
  exact (hcont_Icc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).continuousWithinAt

/-- **Uniform `O_K(1 / log x)` bound for `G_x(t)` on compact `K ⊆ ℝ \ {t₀}`.**
For any compact `K ⊆ ℝ` with `t₀ ∉ K`, there exists `C > 0` such that for all `x ≥ 4` and all
`t ∈ K`, `‖oscillatoryTail t₀ x t‖ ≤ C / Real.log x`. -/
theorem exists_norm_oscillatoryTail_le_div_log (t₀ : ℝ) {K : Set ℝ} (hK : IsCompact K)
    (hKt₀ : t₀ ∉ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 4 ≤ x → ∀ t ∈ K,
      ‖oscillatoryTail t₀ x t‖ ≤ C / Real.log x := by
  obtain ⟨δ, hδ, hdist⟩ := exists_pos_le_abs_sub t₀ hK hKt₀
  refine ⟨8 / δ, by positivity, fun x hx t ht ↦ ?_⟩
  have ht_ne : t ≠ t₀ := fun h ↦ hKt₀ (h ▸ ht)
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogM : Real.log x / 2 ≤ Real.log ((oscillatoryCutoff x - 1 : ℕ) : ℝ) := by
    have hx_le : x ≤ (oscillatoryCutoff x : ℝ) := le_oscillatoryCutoff x
    have hM3 : 3 ≤ oscillatoryCutoff x := three_le_oscillatoryCutoff x
    have hsqrt_le : Real.sqrt x ≤ ((oscillatoryCutoff x - 1 : ℕ) : ℝ) := by
      have hcast : ((oscillatoryCutoff x - 1 : ℕ) : ℝ) = (oscillatoryCutoff x : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast, Real.sqrt_le_left (by linarith)]
      nlinarith
    have h1 := Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) hsqrt_le
    rwa [Real.log_sqrt (by linarith)] at h1
  have hbd := norm_oscillatoryTail_le t₀ x ht_ne
  refine hbd.trans ?_
  have hden : δ * (Real.log x / 2) ≤
      |t - t₀| * Real.log ((oscillatoryCutoff x - 1 : ℕ) : ℝ) :=
    mul_le_mul (hdist t ht) hlogM (by positivity) (abs_nonneg _)
  calc 4 / (|t - t₀| * Real.log ((oscillatoryCutoff x - 1 : ℕ) : ℝ))
      ≤ 4 / (δ * (Real.log x / 2)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    _ = 8 / δ / Real.log x := by field_simp; ring

/-- Uniform convergence `G_x(t) → 0` as `x → ∞` on every compact `K ⊆ ℝ \ {t₀}`. -/
theorem tendstoUniformlyOn_oscillatoryTail_zero (t₀ : ℝ) {K : Set ℝ} (hK : IsCompact K)
    (hKt₀ : t₀ ∉ K) :
    TendstoUniformlyOn (fun (x : ℝ) (t : ℝ) ↦ oscillatoryTail t₀ x t)
      (fun _ ↦ (0 : ℂ)) atTop K := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_oscillatoryTail_le_div_log t₀ hK hKt₀
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim : Tendsto (fun x : ℝ ↦ C / Real.log x) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul C
  filter_upwards [eventually_ge_atTop (4 : ℝ), (tendsto_order.1 hlim).2 ε hε] with x hx hlt t ht
  rw [dist_zero_left]
  exact (hbound x hx t ht).trans_lt hlt

/-- **Exact Abel-summation identity for `oscillatoryTail`.** -/
theorem sum_abel_oscillatoryTail (t₀ x t : ℝ) {N : ℕ} (hN : oscillatoryCutoff x ≤ N) :
    let M := oscillatoryCutoff x
    let g : ℕ → ℂ := fun n ↦
      (1 - (n : ℂ) ^ (I * ((t₀ - t : ℝ) : ℂ))) / (I * ((t₀ - t : ℝ) : ℂ))
    (∑ k ∈ Finset.range (N - M),
        (g (M + k) - g (M + k - 1)) / (Real.log ((M + k : ℕ) : ℝ) : ℂ)) =
      g (N - 1) / (Real.log ((N - 1 : ℕ) : ℝ) : ℂ) -
        g (M - 1) / (Real.log ((M - 1 : ℕ) : ℝ) : ℂ) -
        ∑ k ∈ Finset.range (N - M), oscillatoryTailTerm t₀ x t k := by
  intro M g
  have hM3 : 3 ≤ M := three_le_oscillatoryCutoff x
  obtain ⟨d, rfl⟩ : ∃ d, N = M + d := ⟨N - M, (Nat.add_sub_cancel' hN).symm⟩
  rw [Nat.add_sub_cancel_left]
  clear hN
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : M + (d + 1) - 1 = M + d := by omega
    rw [h1]
    have hterm : oscillatoryTailTerm t₀ x t d =
        g (M + d - 1) * ((Real.log ((M + d : ℕ) : ℝ) : ℂ)⁻¹ -
          (Real.log ((M + d - 1 : ℕ) : ℝ) : ℂ)⁻¹) := by
      simp only [oscillatoryTailTerm_def, g, M, Complex.ofReal_sub, Complex.ofReal_inv]
    rw [hterm]
    ring

/-- **Uniform convergence of the Abel-summed difference to `oscillatoryTail t₀ x t`**:
for `g_n(t) = (1 - n^{i(t₀ - t)}) / (i * (t₀ - t))`, the negated Abel partial sums
`- ∑_{k < N - M} (g_{M+k}(t) - g_{M+k-1}(t)) / log(M + k)`
converge uniformly on every compact `K ⊆ ℝ \ {t₀}` to `oscillatoryTail t₀ x t`. -/
theorem tendstoUniformlyOn_abel_oscillatoryTail (t₀ x : ℝ)
    {K : Set ℝ} (hK : IsCompact K) (hKt₀ : t₀ ∉ K) :
    let M := oscillatoryCutoff x
    TendstoUniformlyOn
      (fun (N : ℕ) (t : ℝ) ↦
        -∑ k ∈ Finset.range (N - M),
          (((1 - ((M + k : ℕ) : ℂ) ^ (I * ((t₀ - t : ℝ) : ℂ))) / (I * ((t₀ - t : ℝ) : ℂ))) -
           ((1 - ((M + k - 1 : ℕ) : ℂ) ^ (I * ((t₀ - t : ℝ) : ℂ))) / (I * ((t₀ - t : ℝ) : ℂ)))) /
            (Real.log ((M + k : ℕ) : ℝ) : ℂ))
      (oscillatoryTail t₀ x) atTop K := by
  intro M
  obtain ⟨δ, hδ, hdist⟩ := exists_pos_le_abs_sub t₀ hK hKt₀
  have hM3 : 3 ≤ M := three_le_oscillatoryCutoff x
  have hbdry : TendstoUniformlyOn
      (fun (N : ℕ) (t : ℝ) ↦
        ((1 - ((N - 1 : ℕ) : ℂ) ^ (I * ((t₀ - t : ℝ) : ℂ))) / (I * ((t₀ - t : ℝ) : ℂ))) /
          (Real.log ((N - 1 : ℕ) : ℝ) : ℂ))
      (fun _ ↦ (0 : ℂ)) atTop K := by
    have hlim : Tendsto (fun N : ℕ ↦ (2 / δ) * (Real.log ((N - 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ ((N - 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩)
      simpa using (Real.tendsto_log_atTop.comp h1).inv_tendsto_atTop.const_mul (2 / δ)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [eventually_ge_atTop (3 : ℕ), (tendsto_order.1 hlim).2 ε hε] with N hN hlt t ht
    rw [dist_zero_left, norm_div, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm]
    have hlogpos : 0 < Real.log ((N - 1 : ℕ) : ℝ) := Real.log_pos (by
      have : (2 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ N - 1)
      linarith)
    rw [abs_of_pos hlogpos]
    have h1 : ‖1 - ((N - 1 : ℕ) : ℂ) ^ (I * ((t₀ - t : ℝ) : ℂ))‖ / |t - t₀| ≤ 2 / δ :=
      div_le_div₀ zero_le_two (norm_one_sub_natCast_cpow_I_mul_le (by omega) (t₀ - t)) hδ
        (hdist t ht)
    exact ((div_le_div_of_nonneg_right h1 hlogpos.le).trans_eq (div_eq_mul_inv _ _)).trans_lt hlt
  have hsub_atTop : Tendsto (fun N : ℕ ↦ N - M) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + M, fun n hn ↦ by omega⟩
  have hpart : TendstoUniformlyOn
      (fun (N : ℕ) (t : ℝ) ↦
        (1 - ((oscillatoryCutoff x - 1 : ℕ) : ℂ) ^ (I * ((t₀ - t : ℝ) : ℂ))) /
          (I * (Real.log ((oscillatoryCutoff x - 1 : ℕ) : ℝ) : ℂ) * ((t₀ - t : ℝ) : ℂ)) +
        ∑ k ∈ Finset.range (N - M), oscillatoryTailTerm t₀ x t k)
      (oscillatoryTail t₀ x) atTop K := by
    have h0 := tendstoUniformlyOn_oscillatoryTail_partialSum t₀ x hK hKt₀
    rw [Metric.tendstoUniformlyOn_iff] at h0 ⊢
    intro ε hε
    exact hsub_atTop.eventually (h0 ε hε)
  have hsub := hpart.sub hbdry
  refine (hsub.congr_right fun t _ ↦ ?_).congr ?_
  · change oscillatoryTail t₀ x t - 0 = oscillatoryTail t₀ x t
    rw [sub_zero]
  · filter_upwards [eventually_ge_atTop M] with N hN t _
    change ((1 - ((oscillatoryCutoff x - 1 : ℕ) : ℂ) ^ (I * ((t₀ - t : ℝ) : ℂ))) /
          (I * (Real.log ((oscillatoryCutoff x - 1 : ℕ) : ℝ) : ℂ) * ((t₀ - t : ℝ) : ℂ)) +
        ∑ k ∈ Finset.range (N - M), oscillatoryTailTerm t₀ x t k) -
        ((1 - ((N - 1 : ℕ) : ℂ) ^ (I * ((t₀ - t : ℝ) : ℂ))) / (I * ((t₀ - t : ℝ) : ℂ))) /
          (Real.log ((N - 1 : ℕ) : ℝ) : ℂ) =
      -∑ k ∈ Finset.range (N - M),
        (((1 - ((M + k : ℕ) : ℂ) ^ (I * ((t₀ - t : ℝ) : ℂ))) / (I * ((t₀ - t : ℝ) : ℂ))) -
         ((1 - ((M + k - 1 : ℕ) : ℂ) ^ (I * ((t₀ - t : ℝ) : ℂ))) / (I * ((t₀ - t : ℝ) : ℂ)))) /
          (Real.log ((M + k : ℕ) : ℝ) : ℂ)
    have habel := sum_abel_oscillatoryTail t₀ x t hN
    dsimp only at habel
    dsimp only [M]
    rw [habel]
    ring

end OscillatoryTail

end TauCeti.LSeries
