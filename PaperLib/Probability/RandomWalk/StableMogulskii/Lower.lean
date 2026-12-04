module

public import PaperLib.Probability.LevyProcess.StableExitRate
public import PaperLib.Probability.LevyProcess.StableProkhorov

import PaperLib.Probability.RandomWalk.StableMogulskii.OpenStripReturn
import PaperLib.Probability.RandomWalk.StableMogulskii.Upper
import TauCeti.Probability.Independence.InfinitePi

/-!
# Mogul'skii Small-Deviation Lower Bounds and Two-Sided Limit Theorem

This module proves Mogul'skii's small-deviation lower bound and its enriched degree-capped
extension for centered i.i.d. random walks in the domain of normal attraction of a totally skewed
strictly $\alpha$-stable Lévy process ($1 < \alpha < 2$), and combines them with the matching
upper bound from `StableMogulskii.Upper` to establish the two-sided Mogul'skii limit theorem.

## Main declarations

* `ProbabilityTheory.mogulskii_enriched_lower_general_of_right_tail`,
  `ProbabilityTheory.mogulskii_enriched_lower_general_of_left_tail`: master unified enriched
  Mogul'skii lower bound for i.i.d. pairs `(X j, υ j)`, general scaling `cn n → ∞` with
  `cn n / n^(1/α) → 0`, uniform over compact interior starting intervals `[x * cn n, y * cn n]`,
  hitting any terminal window `[u₁, v₁] ⊂ (f 1, g 1)` under the degree cap `υ j ≤ R n`.
* `ProbabilityTheory.mogulskii_lower_exp_of_right_tail`,
  `ProbabilityTheory.mogulskii_lower_exp_of_left_tail`: plain Mogul'skii exponential lower bound
  for centered i.i.d. walks starting at `0`.
* `ProbabilityTheory.enriched_mogulskii_lower_of_right_tail`,
  `ProbabilityTheory.enriched_mogulskii_lower_of_left_tail`: specialization to
  `cn n = n^(1/(1+α))`, `R n = exp(n^(1/βexp))`, and terminal window `[g 1 - b, g 1]`.
* `ProbabilityTheory.mogulskii_tendsto_of_right_tail`,
  `ProbabilityTheory.mogulskii_tendsto_of_left_tail`: full two-sided Mogul'skii small-deviation
  logarithmic limit theorem.
* `ProbabilityTheory.exists_mogulskii_enriched_lower_centeredPareto`: `[Nontrivial]` non-vacuity
  witness on `ℕ → ℝ × ℕ` with `centeredParetoMeasure α` step innovations.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Real Set
open scoped ENNReal NNReal Topology unitInterval

namespace ProbabilityTheory

/-! ### Section 1: Master Unified Enriched Mogul'skii Lower Bound -/

section MasterLowerBound

private lemma tendsto_rpow_shift_integral {α : ℝ}
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hfg : ∀ t ∈ Icc (0 : ℝ) 1, f t < g t) :
    Tendsto (fun δ : ℝ ↦ ∫ s in (0 : ℝ)..1, (g s - f s - 8 * δ) ^ (-α))
      (𝓝 0) (𝓝 (∫ s in (0 : ℝ)..1, (g s - f s) ^ (-α))) := by
  have hh : ContinuousOn (fun s ↦ g s - f s) (Icc 0 1) := hg.sub hf
  obtain ⟨m, hm_mem, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hh
  obtain ⟨M, -, hM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hh
  have hm0 : 0 < g m - f m := sub_pos.mpr (hfg m hm_mem)
  have h8_lim : Tendsto (fun δ : ℝ ↦ |8 * δ|) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun δ : ℝ ↦ |8 * δ|) :=
      continuous_abs.comp (continuous_const.mul continuous_id)
    simpa only [mul_zero, abs_zero] using hcont.tendsto (0 : ℝ)
  have h_ev := h8_lim.eventually (Iio_mem_nhds (half_pos hm0))
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ max (((g m - f m) / 2) ^ (-α)) ((g M - f M + (g m - f m) / 2) ^ (-α)))
    ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [h_ev] with δ hδ; rw [uIoc_of_le zero_le_one]
    exact (ContinuousOn.aestronglyMeasurable (fun s hs ↦
      ((hh s hs).sub continuousWithinAt_const).rpow_const
        (Or.inl (by
          have hms : g m - f m ≤ g s - f s := hm hs
          have hb := (abs_lt.mp hδ).2
          linarith : g s - f s - 8 * δ ≠ 0)))
      measurableSet_Icc).mono_set Ioc_subset_Icc_self
  · filter_upwards [h_ev] with δ hδ; refine ae_of_all _ fun s hs ↦ ?_
    rw [uIoc_of_le zero_le_one] at hs; have hs' := Ioc_subset_Icc_self hs
    have hb := abs_lt.mp hδ
    have hlo : (g m - f m) / 2 ≤ g s - f s - 8 * δ := by
      have hms : g m - f m ≤ g s - f s := hm hs'; linarith
    have hhi : g s - f s - 8 * δ ≤ g M - f M + (g m - f m) / 2 := by
      have hMs : g s - f s ≤ g M - f M := hM hs'; linarith
    have hsd : 0 < g s - f s - 8 * δ := lt_of_lt_of_le (half_pos hm0) hlo
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hsd.le _)]
    by_cases hα0 : 0 ≤ -α
    · exact (Real.rpow_le_rpow hsd.le hhi hα0).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (half_pos hm0) hlo (le_of_not_ge hα0)).trans
        (le_max_left _ _)
  · refine ae_of_all _ fun s hs ↦ ?_; rw [uIoc_of_le zero_le_one] at hs
    have hsub_lim : Tendsto (fun δ : ℝ ↦ g s - f s - 8 * δ) (𝓝 0) (𝓝 (g s - f s)) := by
      have hcont : Continuous (fun δ : ℝ ↦ g s - f s - 8 * δ) :=
        continuous_const.sub (continuous_const.mul continuous_id)
      simpa only [mul_zero, sub_zero] using hcont.tendsto (0 : ℝ)
    exact (Real.continuousAt_rpow_const _ _
      (Or.inl (sub_pos.mpr (hfg s (Ioc_subset_Icc_self hs))).ne')).tendsto.comp hsub_lim


private def schedR0 (c_α : ℝ) : ℕ := ⌊c_α⌋₊

private def schedRmain (T c_α : ℝ) : ℕ := ⌊T * c_α⌋₊

private def schedLcnt (M n : ℕ) (T c_α : ℝ) : ℕ :=
  ⌊(n : ℝ) / ((M : ℝ) * (schedRmain T c_α : ℝ))⌋₊ - 2

private def schedJtot (M n : ℕ) (T c_α : ℝ) : ℕ :=
  schedR0 c_α + M * (schedLcnt M n T c_α * schedRmain T c_α + schedR0 c_α)

private def schedRem (M n : ℕ) (T c_α : ℝ) : ℕ := n - schedJtot M n T c_α

private lemma macro_schedule_bounds {M n : ℕ} {T c_α : ℝ}
    (hM2 : 2 ≤ M) (hT_ge : (M : ℝ) + 4 ≤ T) (hc4 : 4 ≤ c_α)
    (hrat_ge : 8 * (M : ℝ) * T ≤ (n : ℝ) / c_α)
    (hsmall : ((4 * (M : ℝ) * T + (M : ℝ) + 2) * c_α) / (n : ℝ) < 1 / (4 * (M : ℝ))) :
    ((M : ℝ) * T / 2) * c_α ≤ (schedRem M n T c_α : ℝ) ∧
      (schedRem M n T c_α : ℝ) ≤ (4 * (M : ℝ) * T) * c_α ∧
      schedJtot M n T c_α + schedRem M n T c_α = n ∧
      (T * c_α) / (schedRmain T c_α : ℝ) - 3 * T * (M : ℝ) / ((n : ℝ) / c_α) ≤
        (schedLcnt M n T c_α : ℝ) * T * (M : ℝ) / ((n : ℝ) / c_α) ∧
      (schedLcnt M n T c_α : ℝ) * T * (M : ℝ) / ((n : ℝ) / c_α) ≤
        (T * c_α) / (schedRmain T c_α : ℝ) ∧
      (∀ k < M, ∀ j,
        schedR0 c_α + k * (schedLcnt M n T c_α * schedRmain T c_α + schedR0 c_α) ≤ j →
        j ≤ schedR0 c_α + (k + 1) * (schedLcnt M n T c_α * schedRmain T c_α + schedR0 c_α) →
        |(j : ℝ) / (n : ℝ) - (k : ℝ) / (M : ℝ)| ≤ 2 / (M : ℝ)) ∧
      (∀ r ≤ schedRem M n T c_α,
        |((schedJtot M n T c_α + r : ℕ) : ℝ) / (n : ℝ) - 1| ≤ 2 / (M : ℝ)) := by
  have hc_pos : 0 < c_α := by linarith
  have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hT_ge
  have hM_pos : 0 < M := by omega
  have hM_cast : 0 < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hM2_cast : (2 : ℝ) ≤ M := by exact_mod_cast hM2
  have hn_ge : 8 * (M : ℝ) * T * c_α ≤ (n : ℝ) := (le_div_iff₀ hc_pos).mp hrat_ge
  have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_ge
  have hrm_hi : (schedRmain T c_α : ℝ) ≤ T * c_α := Nat.floor_le (by positivity)
  have hrm_lo : (T / 2) * c_α ≤ (schedRmain T c_α : ℝ) := by
    have h1 := Nat.lt_floor_add_one (T * c_α)
    have h2 : 2 ≤ (T / 2) * c_α := by nlinarith
    dsimp only [schedRmain]; linarith
  have hrm_pos : 0 < (schedRmain T c_α : ℝ) := by nlinarith
  have hMr_pos : 0 < (M : ℝ) * (schedRmain T c_α : ℝ) := mul_pos hM_cast hrm_pos
  have hfloor_ge4 : 4 ≤ ⌊(n : ℝ) / ((M : ℝ) * (schedRmain T c_α : ℝ))⌋₊ := by
    refine Nat.le_floor ((le_div_iff₀ hMr_pos).mpr ?_)
    have h1 : 4 * ((M : ℝ) * (schedRmain T c_α : ℝ)) ≤ 4 * (M : ℝ) * (T * c_α) := by
      have := mul_le_mul_of_nonneg_left hrm_hi (by positivity : 0 ≤ 4 * (M : ℝ))
      linarith
    have h2 : 0 ≤ (M : ℝ) * T * c_α := by positivity
    push_cast; linarith
  have hL_cast : (schedLcnt M n T c_α : ℝ) =
      (⌊(n : ℝ) / ((M : ℝ) * (schedRmain T c_α : ℝ))⌋₊ : ℝ) - 2 := by
    dsimp only [schedLcnt]; rw [Nat.cast_sub (by omega)]; norm_num
  have hL_hi : (schedLcnt M n T c_α : ℝ) ≤
      (n : ℝ) / ((M : ℝ) * (schedRmain T c_α : ℝ)) - 2 := by
    rw [hL_cast]; linarith [Nat.floor_le (div_nonneg hn_pos.le hMr_pos.le)]
  have hL_lo : (n : ℝ) / ((M : ℝ) * (schedRmain T c_α : ℝ)) - 3 ≤
      (schedLcnt M n T c_α : ℝ) := by
    rw [hL_cast]; linarith [Nat.lt_floor_add_one ((n : ℝ) / ((M : ℝ) * schedRmain T c_α))]
  have hMLr_hi : (M : ℝ) * (schedLcnt M n T c_α : ℝ) * (schedRmain T c_α : ℝ) ≤
      (n : ℝ) - 2 * (M : ℝ) * (schedRmain T c_α : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hL_hi hMr_pos.le
    have h2 : ((n : ℝ) / ((M : ℝ) * (schedRmain T c_α : ℝ)) - 2) *
        ((M : ℝ) * (schedRmain T c_α : ℝ)) =
        (n : ℝ) - 2 * (M : ℝ) * (schedRmain T c_α : ℝ) := by field_simp [hMr_pos.ne']
    have h3 : (schedLcnt M n T c_α : ℝ) * ((M : ℝ) * (schedRmain T c_α : ℝ)) =
        (M : ℝ) * (schedLcnt M n T c_α : ℝ) * (schedRmain T c_α : ℝ) := by ring
    linarith
  have hMLr_lo : (n : ℝ) - 3 * (M : ℝ) * (schedRmain T c_α : ℝ) ≤
      (M : ℝ) * (schedLcnt M n T c_α : ℝ) * (schedRmain T c_α : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hL_lo hMr_pos.le
    have h2 : ((n : ℝ) / ((M : ℝ) * (schedRmain T c_α : ℝ)) - 3) *
        ((M : ℝ) * (schedRmain T c_α : ℝ)) =
        (n : ℝ) - 3 * (M : ℝ) * (schedRmain T c_α : ℝ) := by field_simp [hMr_pos.ne']
    have h3 : (schedLcnt M n T c_α : ℝ) * ((M : ℝ) * (schedRmain T c_α : ℝ)) =
        (M : ℝ) * (schedLcnt M n T c_α : ℝ) * (schedRmain T c_α : ℝ) := by ring
    linarith
  have hr₀_hi : (schedR0 c_α : ℝ) ≤ c_α := Nat.floor_le hc_pos.le
  have hr₀_nn : 0 ≤ (schedR0 c_α : ℝ) := Nat.cast_nonneg _
  have hJ_cast : (schedJtot M n T c_α : ℝ) = (schedR0 c_α : ℝ) +
      (M : ℝ) * (schedLcnt M n T c_α : ℝ) * (schedRmain T c_α : ℝ) +
      (M : ℝ) * (schedR0 c_α : ℝ) := by dsimp only [schedJtot]; push_cast; ring
  have hM1_r0 : ((M : ℝ) + 1) * (schedR0 c_α : ℝ) ≤ T * c_α := by nlinarith
  have hMT_le : (M : ℝ) * T / 2 + T ≤ (M : ℝ) * T := by nlinarith
  have hM_rm_lo : (M : ℝ) * T * c_α ≤ 2 * (M : ℝ) * (schedRmain T c_α : ℝ) := by
    have := mul_le_mul_of_nonneg_left hrm_lo hM_cast.le; nlinarith
  have hrem_diff_lo : ((M : ℝ) * T / 2) * c_α ≤ (n : ℝ) - (schedJtot M n T c_α : ℝ) := by
    rw [hJ_cast]
    have hsum_r0 : (schedR0 c_α : ℝ) + (M : ℝ) * (schedR0 c_α : ℝ) =
        ((M : ℝ) + 1) * (schedR0 c_α : ℝ) := by ring
    linarith [mul_le_mul_of_nonneg_right hMT_le hc_pos.le]
  have hJ_le_n : schedJtot M n T c_α ≤ n := by
    refine Nat.cast_le (α := ℝ).mp ?_
    have hpos_rem : 0 ≤ ((M : ℝ) * T / 2) * c_α := by positivity
    linarith
  have hrem_cast : (schedRem M n T c_α : ℝ) = (n : ℝ) - (schedJtot M n T c_α : ℝ) :=
    Nat.cast_sub hJ_le_n
  have hrem_hi : (schedRem M n T c_α : ℝ) ≤ (4 * (M : ℝ) * T) * c_α := by
    rw [hrem_cast, hJ_cast]
    have hM0 : 0 ≤ (M : ℝ) * (schedR0 c_α : ℝ) := by positivity
    have h3M : 3 * (M : ℝ) * (schedRmain T c_α : ℝ) ≤ (3 * (M : ℝ) * T) * c_α := by
      have := mul_le_mul_of_nonneg_left hrm_hi (by positivity : 0 ≤ 3 * (M : ℝ))
      linarith
    have h34 : (3 * (M : ℝ) * T) * c_α ≤ (4 * (M : ℝ) * T) * c_α :=
      mul_le_mul_of_nonneg_right (by nlinarith) hc_pos.le
    linarith
  refine ⟨hrem_cast ▸ hrem_diff_lo, hrem_hi, Nat.add_sub_of_le hJ_le_n, ?_, ?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right hL_lo
      (by positivity : 0 ≤ T * (M : ℝ) / ((n : ℝ) / c_α))
    have hrew : ((n : ℝ) / ((M : ℝ) * (schedRmain T c_α : ℝ)) - 3) *
        (T * (M : ℝ) / ((n : ℝ) / c_α)) =
        (T * c_α) / (schedRmain T c_α : ℝ) - 3 * T * (M : ℝ) / ((n : ℝ) / c_α) := by
      field_simp [hrm_pos.ne', hM_cast.ne', hn_pos.ne', hc_pos.ne']
    have hrew2 : (schedLcnt M n T c_α : ℝ) * (T * (M : ℝ) / ((n : ℝ) / c_α)) =
        (schedLcnt M n T c_α : ℝ) * T * (M : ℝ) / ((n : ℝ) / c_α) := by ring
    linarith
  · have hL_le : (schedLcnt M n T c_α : ℝ) ≤
        (n : ℝ) / ((M : ℝ) * (schedRmain T c_α : ℝ)) := by linarith
    have h1 := mul_le_mul_of_nonneg_right hL_le
      (by positivity : 0 ≤ T * (M : ℝ) / ((n : ℝ) / c_α))
    have hrew : ((n : ℝ) / ((M : ℝ) * (schedRmain T c_α : ℝ))) *
        (T * (M : ℝ) / ((n : ℝ) / c_α)) = (T * c_α) / (schedRmain T c_α : ℝ) := by
      field_simp [hrm_pos.ne', hM_cast.ne', hn_pos.ne', hc_pos.ne']
    have hrew2 : (schedLcnt M n T c_α : ℝ) * (T * (M : ℝ) / ((n : ℝ) / c_α)) =
        (schedLcnt M n T c_α : ℝ) * T * (M : ℝ) / ((n : ℝ) / c_α) := by ring
    linarith
  · intro k hk j hj_lo hj_hi
    have hLr_hi : (schedLcnt M n T c_α : ℝ) * (schedRmain T c_α : ℝ) ≤ (n : ℝ) / (M : ℝ) := by
      have hL_le : (schedLcnt M n T c_α : ℝ) ≤
          (n : ℝ) / ((M : ℝ) * (schedRmain T c_α : ℝ)) := by linarith
      have h1 := mul_le_mul_of_nonneg_right hL_le hrm_pos.le
      have hrew : ((n : ℝ) / ((M : ℝ) * (schedRmain T c_α : ℝ))) * (schedRmain T c_α : ℝ) =
          (n : ℝ) / (M : ℝ) := by field_simp [hrm_pos.ne', hM_cast.ne']
      linarith
    have hLr_lo : (n : ℝ) / (M : ℝ) - 3 * T * c_α ≤
        (schedLcnt M n T c_α : ℝ) * (schedRmain T c_α : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hL_lo hrm_pos.le
      have hrew : ((n : ℝ) / ((M : ℝ) * (schedRmain T c_α : ℝ)) - 3) * (schedRmain T c_α : ℝ) =
          (n : ℝ) / (M : ℝ) - 3 * (schedRmain T c_α : ℝ) := by
        field_simp [hrm_pos.ne', hM_cast.ne']
      linarith
    have hkM1 : (k : ℝ) + 1 ≤ M := by exact_mod_cast hk
    have hj_hi_r : (j : ℝ) ≤ ((k : ℝ) + 1) * ((n : ℝ) / (M : ℝ)) + ((M : ℝ) + 1) * c_α := by
      have hj1 : (j : ℝ) ≤ (schedR0 c_α : ℝ) +
          ((k : ℝ) + 1) * ((schedLcnt M n T c_α : ℝ) * (schedRmain T c_α : ℝ) +
            (schedR0 c_α : ℝ)) := by exact_mod_cast hj_hi
      have h2 := mul_le_mul_of_nonneg_left (add_le_add hLr_hi hr₀_hi)
        (by positivity : 0 ≤ (k : ℝ) + 1)
      have h3 : ((k : ℝ) + 1) * c_α ≤ (M : ℝ) * c_α := mul_le_mul_of_nonneg_right hkM1 hc_pos.le
      linarith
    have hj_lo_r : (k : ℝ) * ((n : ℝ) / (M : ℝ)) - 3 * (M : ℝ) * T * c_α ≤ (j : ℝ) := by
      have hj1 : (schedR0 c_α : ℝ) +
          (k : ℝ) * ((schedLcnt M n T c_α : ℝ) * (schedRmain T c_α : ℝ) + (schedR0 c_α : ℝ)) ≤
          (j : ℝ) := by exact_mod_cast hj_lo
      have h2 := mul_le_mul_of_nonneg_left hLr_lo (Nat.cast_nonneg k)
      have h3 : (k : ℝ) * (3 * T * c_α) ≤ 3 * (M : ℝ) * T * c_α := by
        have hkM : (k : ℝ) ≤ M := by linarith
        have := mul_le_mul_of_nonneg_right hkM (by positivity : 0 ≤ 3 * T * c_α)
        linarith
      have h4 : 0 ≤ (k : ℝ) * (schedR0 c_α : ℝ) := by positivity
      linarith
    have hMT_nn : 0 ≤ (M : ℝ) * T := by positivity
    have herr1 : (((M : ℝ) + 1) * c_α) / (n : ℝ) ≤ 1 / (2 * (M : ℝ)) := by
      have hnum : ((M : ℝ) + 1) * c_α ≤ (4 * (M : ℝ) * T + (M : ℝ) + 2) * c_α :=
        mul_le_mul_of_nonneg_right (by linarith) hc_pos.le
      exact (div_le_div_of_nonneg_right hnum hn_pos.le).trans (hsmall.le.trans
        (div_le_div₀ zero_le_one le_rfl (by positivity) (by linarith)))
    have herr2 : (3 * (M : ℝ) * T * c_α) / (n : ℝ) ≤ 2 / (M : ℝ) := by
      have hnum : 3 * (M : ℝ) * T * c_α ≤ (4 * (M : ℝ) * T + (M : ℝ) + 2) * c_α :=
        mul_le_mul_of_nonneg_right (by linarith) hc_pos.le
      exact (div_le_div_of_nonneg_right hnum hn_pos.le).trans (hsmall.le.trans
        (div_le_div₀ zero_le_two (by norm_num) hM_cast (by linarith)))
    have hdiv_hi : (j : ℝ) / (n : ℝ) - (k : ℝ) / (M : ℝ) ≤ 2 / (M : ℝ) := by
      have h1 := div_le_div_of_nonneg_right hj_hi_r hn_pos.le
      have hrew : (((k : ℝ) + 1) * ((n : ℝ) / (M : ℝ)) + ((M : ℝ) + 1) * c_α) / (n : ℝ) =
          (k : ℝ) / (M : ℝ) + 1 / (M : ℝ) + (((M : ℝ) + 1) * c_α) / (n : ℝ) := by
        field_simp [hn_pos.ne', hM_cast.ne']
      have hhalfM : 1 / (M : ℝ) + 1 / (2 * (M : ℝ)) ≤ 2 / (M : ℝ) := by
        have : 1 / (M : ℝ) + 1 / (2 * (M : ℝ)) = (3 / 2) / (M : ℝ) := by
          field_simp [hM_cast.ne']; norm_num
        rw [this]
        exact div_le_div_of_nonneg_right (by norm_num) hM_cast.le
      linarith
    have hdiv_lo : -(2 / (M : ℝ)) ≤ (j : ℝ) / (n : ℝ) - (k : ℝ) / (M : ℝ) := by
      have h1 := div_le_div_of_nonneg_right hj_lo_r hn_pos.le
      have hrew : ((k : ℝ) * ((n : ℝ) / (M : ℝ)) - 3 * (M : ℝ) * T * c_α) / (n : ℝ) =
          (k : ℝ) / (M : ℝ) - (3 * (M : ℝ) * T * c_α) / (n : ℝ) := by
        field_simp [hn_pos.ne', hM_cast.ne']
      linarith
    exact abs_le.mpr ⟨hdiv_lo, hdiv_hi⟩
  · intro r hr
    have hrem_div : (schedRem M n T c_α : ℝ) / (n : ℝ) ≤ 2 / (M : ℝ) := by
      have hnum : (schedRem M n T c_α : ℝ) ≤ (4 * (M : ℝ) * T + (M : ℝ) + 2) * c_α :=
        hrem_hi.trans (mul_le_mul_of_nonneg_right (by linarith) hc_pos.le)
      exact (div_le_div_of_nonneg_right hnum hn_pos.le).trans (hsmall.le.trans
        (div_le_div₀ zero_le_two (by norm_num) hM_cast (by linarith)))
    have hj_hi : ((schedJtot M n T c_α + r : ℕ) : ℝ) / (n : ℝ) ≤ 1 :=
      (div_le_one hn_pos).mpr
        (Nat.cast_le.mpr (by have := Nat.add_sub_of_le hJ_le_n; dsimp [schedRem] at hr ⊢; omega))
    have hj_lo : 1 - (schedRem M n T c_α : ℝ) / (n : ℝ) ≤
        ((schedJtot M n T c_α + r : ℕ) : ℝ) / (n : ℝ) := by
      have h1 : (n : ℝ) - (schedRem M n T c_α : ℝ) ≤ ((schedJtot M n T c_α + r : ℕ) : ℝ) := by
        have hle : schedRem M n T c_α ≤ n := Nat.sub_le _ _
        rw [← Nat.cast_sub hle]
        exact_mod_cast (show n - schedRem M n T c_α ≤ schedJtot M n T c_α + r by
          dsimp [schedRem]; omega)
      have h2 := div_le_div_of_nonneg_right h1 hn_pos.le
      rwa [sub_div, div_self hn_pos.ne'] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma macro_concatenation_lower {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {υ : ℕ → Ω → ℕ}
    (hIndep : iIndepFun (fun j ω ↦ (X j ω, υ j ω)) P)
    (hIdent : ∀ k, IdentDistrib (fun ω ↦ (X k ω, υ k ω)) (fun ω ↦ (X 0 ω, υ 0 ω)) P P)
    {M n r₀n rmn Ln remn : ℕ} {z cn R η δ : ℝ} (hcn0 : 0 < cn)
    {f g : ℝ → ℝ} {mid tPt : ℕ → ℝ} {rad p_mk : Fin M → ℝ}
    {p_start p_trans p_rem m_end : ℝ}
    (hStage0 : p_start ≤
      (P (goodPrefixEvent X υ z cn R f g n r₀n ∩
        {ω | |(z + ∑ i ∈ Finset.range r₀n, X i ω) / cn - mid 0| ≤ η})).toReal)
    (hp_trans_pos : 0 < p_trans) (hp_rem_pos : 0 < p_rem)
    (hp_mk_pos : ∀ k : Fin M, 0 < p_mk k)
    (hJ_rem_eq : (r₀n + M * (Ln * rmn + r₀n)) + remn = n)
    (hbox_main : ∀ (k : Fin M) (r : ℕ), r ≤ Ln * rmn → ∀ w : ℝ, |w| ≤ η / 4 →
      f (((r₀n + (k : ℕ) * (Ln * rmn + r₀n) + r : ℕ) : ℝ) / (n : ℝ)) ≤
        mid k + w - (rad k - η) ∧
      mid k + w + (rad k - η) ≤
        g (((r₀n + (k : ℕ) * (Ln * rmn + r₀n) + r : ℕ) : ℝ) / (n : ℝ)))
    (hp_main : ∀ (k : Fin M) (q : Fin 4),
      p_mk k ≤ (P ((fun ω (i : Fin rmn) ↦ (X i ω, υ i ω)) ⁻¹'
        blockEventSet rmn cn R (-(rad k - η) - mogCellCenter η q)
          (rad k - η - mogCellCenter η q)
          (mid k - mid k - mogCellCenter η q - 3 * η / 4)
          (mid k - mid k - mogCellCenter η q + 3 * η / 4))).toReal)
    (hbox_tr : ∀ (k : Fin M) (r : ℕ), r ≤ r₀n → ∀ w : ℝ, |w| ≤ η / 4 →
      f (((r₀n + (k : ℕ) * (Ln * rmn + r₀n) + Ln * rmn + r : ℕ) : ℝ) / (n : ℝ)) ≤
        mid k + w + (f (tPt k) + 2 * δ - mid k) ∧
      mid k + w + (g (tPt k) - 2 * δ - mid k) ≤
        g (((r₀n + (k : ℕ) * (Ln * rmn + r₀n) + Ln * rmn + r : ℕ) : ℝ) / (n : ℝ)))
    (hp_tr : ∀ (k : Fin M) (q : Fin 4),
      p_trans ≤ (P ((fun ω (i : Fin r₀n) ↦ (X i ω, υ i ω)) ⁻¹'
        blockEventSet r₀n cn R (f (tPt k) + 2 * δ - mid k - mogCellCenter η q)
          (g (tPt k) - 2 * δ - mid k - mogCellCenter η q)
          (mid ((k : ℕ) + 1) - mid k - mogCellCenter η q - 3 * η / 4)
          (mid ((k : ℕ) + 1) - mid k - mogCellCenter η q + 3 * η / 4))).toReal)
    (hrem_hyp : (∀ r ≤ remn, ∀ w : ℝ, |w| ≤ η / 4 →
        f (((r₀n + M * (Ln * rmn + r₀n) + r : ℕ) : ℝ) / (n : ℝ)) ≤
          mid M + w + (f 1 + 2 * δ - mid M) ∧
        mid M + w + (g 1 - 2 * δ - mid M) ≤
          g (((r₀n + M * (Ln * rmn + r₀n) + r : ℕ) : ℝ) / (n : ℝ))) ∧
      (∀ q : Fin 4,
        p_rem ≤ (P ((fun ω (i : Fin remn) ↦ (X i ω, υ i ω)) ⁻¹'
          blockEventSet remn cn R (f 1 + 2 * δ - mid M - mogCellCenter η q)
            (g 1 - 2 * δ - mid M - mogCellCenter η q)
            (m_end - mid M - mogCellCenter η q - 3 * η / 4)
            (m_end - mid M - mogCellCenter η q + 3 * η / 4))).toReal)) :
    (p_start * p_trans ^ M * p_rem) * (∏ i : Fin M, p_mk i ^ Ln) ≤
      (P (goodPrefixEvent X υ z cn R f g n n ∩
        {ω | |(z + ∑ i ∈ Finset.range n, X i ω) / cn - m_end| ≤ η})).toReal := by
  let jIdx (k : ℕ) : ℕ := r₀n + k * (Ln * rmn + r₀n)
  have hMacro_ind : ∀ k ≤ M,
      p_start * p_trans ^ k * (∏ i ∈ Finset.univ.filter (fun i : Fin M ↦ (i : ℕ) < k),
          (p_mk i) ^ Ln) ≤
        (P (goodPrefixEvent X υ z cn R f g n (jIdx k) ∩
          {ω | |(z + ∑ i ∈ Finset.range (jIdx k), X i ω) / cn - mid k| ≤ η})).toReal := by
    intro k hk
    induction k with
    | zero =>
      have hemp : Finset.univ.filter (fun i : Fin M ↦ (i : ℕ) < 0) = ∅ := by ext i; simp
      rw [pow_zero, mul_one, hemp, Finset.prod_empty, mul_one]
      simpa only [jIdx, zero_mul, add_zero] using hStage0
    | succ k ih =>
      have hk_lt : k < M := Nat.lt_of_succ_le hk
      let kFin : Fin M := ⟨k, hk_lt⟩
      have hprev := ih hk_lt.le
      have hj_succ : jIdx (k + 1) = jIdx k + Ln * rmn + r₀n := by dsimp [jIdx]; ring
      have hsub_main : ∀ m ≤ Ln,
          (p_mk kFin) ^ m *
            (P (goodPrefixEvent X υ z cn R f g n (jIdx k) ∩
              {ω | |(z + ∑ i ∈ Finset.range (jIdx k), X i ω) / cn - mid k| ≤ η})).toReal ≤
            (P (goodPrefixEvent X υ z cn R f g n (jIdx k + m * rmn) ∩
              {ω | |(z + ∑ i ∈ Finset.range (jIdx k + m * rmn), X i ω) / cn -
                mid k| ≤ η})).toReal := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ihm =>
          have hstep := step_goodPrefixEvent_mul hIndep hIdent hcn0
            (n := n) (j₀ := jIdx k + m * rmn) (len := rmn)
            (z := z) (m₁ := mid k) (m₂ := mid k) (R := R) (η := η) (f := f) (g := g)
            (a_box := -(rad kFin - η)) (b_box := rad kFin - η)
            (p_step := p_mk kFin) (fun r hr w hw ↦ ?_) (hp_mk_pos kFin).le (hp_main kFin)
          · have hmul_step := mul_le_mul_of_nonneg_left (ihm (Nat.lt_of_succ_le hm).le)
              (hp_mk_pos kFin).le
            rw [show jIdx k + m * rmn + rmn = jIdx k + (m + 1) * rmn by ring] at hstep
            calc (p_mk kFin) ^ (m + 1) * _
                = p_mk kFin * ((p_mk kFin) ^ m * _) := by rw [pow_succ']; ring
              _ ≤ _ := hmul_step.trans hstep
          · have hmr_le : m * rmn + r ≤ Ln * rmn :=
              (Nat.add_le_add_left hr _).trans
                ((by ring : m * rmn + rmn = (m + 1) * rmn).le.trans (Nat.mul_le_mul_right _ hm))
            have hb := hbox_main kFin (m * rmn + r) hmr_le w hw
            rw [show r₀n + (kFin : ℕ) * (Ln * rmn + r₀n) + (m * rmn + r) =
              jIdx k + m * rmn + r by dsimp [jIdx, kFin]; ring] at hb
            exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
      have hmain_done := hsub_main Ln le_rfl
      have htr_step := step_goodPrefixEvent_mul hIndep hIdent hcn0
        (n := n) (j₀ := jIdx k + Ln * rmn) (len := r₀n)
        (z := z) (m₁ := mid k) (m₂ := mid (k + 1)) (R := R) (η := η) (f := f) (g := g)
        (a_box := f (tPt k) + 2 * δ - mid k) (b_box := g (tPt k) - 2 * δ - mid k)
        (p_step := p_trans) (hbox_tr kFin) hp_trans_pos.le (hp_tr kFin)
      rw [hj_succ.symm] at htr_step
      have hfilt_succ : Finset.univ.filter (fun i : Fin M ↦ (i : ℕ) < k + 1) =
          insert kFin (Finset.univ.filter (fun i : Fin M ↦ (i : ℕ) < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, kFin]; omega
      rw [hfilt_succ, Finset.prod_insert (by simp [kFin])]
      have h1 := mul_le_mul_of_nonneg_left hprev
        (mul_nonneg hp_trans_pos.le (pow_nonneg (hp_mk_pos kFin).le Ln))
      have h2 := mul_le_mul_of_nonneg_left hmain_done hp_trans_pos.le
      calc p_start * p_trans ^ (k + 1) *
            (p_mk kFin ^ Ln *
              ∏ i ∈ Finset.univ.filter (fun i : Fin M ↦ (i : ℕ) < k), p_mk i ^ Ln)
          = (p_trans * p_mk kFin ^ Ln) *
              (p_start * p_trans ^ k *
                ∏ i ∈ Finset.univ.filter (fun i : Fin M ↦ (i : ℕ) < k), p_mk i ^ Ln) := by
              rw [pow_succ]; ring
        _ ≤ p_trans * (p_mk kFin ^ Ln * _) := by rwa [← mul_assoc p_trans (p_mk kFin ^ Ln)]
        _ ≤ _ := h2.trans htr_step
  have hAt_M := hMacro_ind M le_rfl
  rw [show Finset.univ.filter (fun i : Fin M ↦ (i : ℕ) < M) = Finset.univ by ext i; simp] at hAt_M
  have hrem_step := step_goodPrefixEvent_mul hIndep hIdent hcn0
    (n := n) (j₀ := jIdx M) (len := remn) (z := z) (m₁ := mid M) (m₂ := m_end)
    (R := R) (η := η) (f := f) (g := g)
    (a_box := f 1 + 2 * δ - mid M) (b_box := g 1 - 2 * δ - mid M)
    (p_step := p_rem) hrem_hyp.1 hp_rem_pos.le hrem_hyp.2
  rw [show jIdx M + remn = n from hJ_rem_eq] at hrem_step
  calc (p_start * p_trans ^ M * p_rem) * (∏ i : Fin M, p_mk i ^ Ln)
      = p_rem * (p_start * p_trans ^ M * ∏ i : Fin M, p_mk i ^ Ln) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hAt_M hp_rem_pos.le).trans hrem_step

/-- **Master unified enriched Mogul'skii lower bound (right Pareto tail)**:
for centered i.i.d. pairs $(X_j, \upsilon_j)$ whose step marginal $\mu$ lies in the domain of
normal attraction of a spectrally positive $\alpha$-stable law ($\alpha \in (1, 2)$, right tail
$y^\alpha \mu([y, \infty)) \to c > 0$, left tail $y^\alpha \mu((-\infty, -y]) \to 0$), any
positive scaling sequence $c_n \to \infty$ with $c_n / n^{1/\alpha} \to 0$, and any degree-cap
sequence $R_n$ with $c_n^\alpha P(\upsilon_0 > R_n) \to 0$, uniformly over $z / c_n \in [x, y]
\subset (f(0), g(0))$ the probability of staying inside $[f(j/n), g(j/n)]$, landing in
$[u_1, v_1] \subset (f(1), g(1))$, and satisfying $\upsilon_j \le R_n$ for all $j < n$ is
eventually at least
$\exp((n / c_n^\alpha)(-C_*(\alpha, \sigma^\alpha) \int_0^1 (g - f)^{-\alpha} - \varepsilon))$. -/
theorem mogulskii_enriched_lower_general_of_right_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {υ : ℕ → Ω → ℕ} {α c : ℝ}
    (hα : α ∈ Ioo 1 2) (hc : 0 < c)
    (hIndep : iIndepFun (fun j ω ↦ (X j ω, υ j ω)) P)
    (hIdent : ∀ k, IdentDistrib (fun ω ↦ (X k ω, υ k ω)) (fun ω ↦ (X 0 ω, υ 0 ω)) P P)
    (hLaw0 : HasLaw (X 0) μ P) (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 0))
    {cn R : ℕ → ℝ} (hcn_pos : ∀ n, 0 < cn n) (hcn_top : Tendsto cn atTop atTop)
    (hcn_sub : Tendsto (fun n : ℕ ↦ cn n / (n : ℝ) ^ (1 / α)) atTop (𝓝 0))
    (hCap : Tendsto (fun n : ℕ ↦ (cn n) ^ α * (P {ω | R n < (υ 0 ω : ℝ)}).toReal) atTop (𝓝 0))
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hfg : ∀ t ∈ Icc (0 : ℝ) 1, f t < g t)
    {x y u₁ v₁ ε : ℝ} (hfx : f 0 < x) (hxy : x ≤ y) (hyg : y < g 0)
    (hfu₁ : f 1 < u₁) (hu₁v₁ : u₁ < v₁) (hv₁g : v₁ < g 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ Icc (x * cn n) (y * cn n),
      Real.exp (((n : ℝ) / (cn n) ^ α) *
          (-stableExitRate α ((stableAttrScale α c : ℝ) ^ α) *
            (∫ s in (0 : ℝ)..1, (g s - f s) ^ (-α)) - ε)) ≤
        (P {ω | (z + ∑ i ∈ Finset.range n, X i ω) / cn n ∈ Icc u₁ v₁ ∧
          (∀ j ≤ n, (z + ∑ i ∈ Finset.range j, X i ω) / cn n ∈
            Icc (f ((j : ℝ) / (n : ℝ))) (g ((j : ℝ) / (n : ℝ)))) ∧
          (∀ j < n, (υ j ω : ℝ) ≤ R n)}).toReal := by
  let c₀ : ℝ := (stableAttrScale α c : ℝ) ^ α
  have hc₀ : 0 < c₀ := Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (stableAttrScale_pos hα hc)) α
  let Cstar : ℝ := stableExitRate α c₀
  have hCstar_pos : 0 < Cstar := stableExitRate_pos hα.1 hα.2 hc₀
  let I₀ : ℝ := ∫ s in (0 : ℝ)..1, (g s - f s) ^ (-α)
  obtain ⟨t_min, ht_min, hg_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) (hg.sub hf)
  have hgap_tube : 0 < g t_min - f t_min := sub_pos.mpr (hfg t_min ht_min)
  have hshift_lim : Tendsto (fun δ : ℝ ↦ Cstar * ∫ s in (0 : ℝ)..1, (g s - f s - 8 * δ) ^ (-α))
      (𝓝[>] 0) (𝓝 (Cstar * I₀)) :=
    ((tendsto_rpow_shift_integral hf hg hfg).const_mul Cstar).mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδ_int, hδ_pos, hδ_lt⟩ :=
    ((hshift_lim.eventually (Iio_mem_nhds (by linarith : Cstar * I₀ < Cstar * I₀ + ε / 4))).and
      (Ioo_mem_nhdsGT (lt_min (lt_min (by linarith : 0 < (g t_min - f t_min) / 20)
        (by linarith : 0 < (v₁ - u₁) / 8))
        (lt_min (lt_min (by linarith : 0 < (x - f 0) / 8) (by linarith : 0 < (g 0 - y) / 8))
          (lt_min (by linarith : 0 < (u₁ - f 1) / 8)
            (by linarith : 0 < (g 1 - v₁) / 8)))))).exists
  have hδ_tube (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 20 * δ < g t - f t := by
    have hle : g t_min - f t_min ≤ g t - f t := hg_min ht
    have := hδ_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)); linarith
  have hδ_uv₁ : 8 * δ < v₁ - u₁ := by
    have := hδ_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _)); linarith
  have hδ_fx : 8 * δ < x - f 0 := by
    have := hδ_lt.trans_le
      (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)); linarith
  have hδ_yg : 8 * δ < g 0 - y := by
    have := hδ_lt.trans_le
      (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)); linarith
  have hδ_fu₁ : 8 * δ < u₁ - f 1 := by
    have := hδ_lt.trans_le
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)); linarith
  have hδ_v₁g : 8 * δ < g 1 - v₁ := by
    have := hδ_lt.trans_le
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)); linarith
  obtain ⟨ρ_f, hρ_f_pos, hρ_f⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) δ hδ_pos
  obtain ⟨ρ_g, hρ_g_pos, hρ_g⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) δ hδ_pos
  let ρ : ℝ := min ρ_f ρ_g
  have hρ_pos : 0 < ρ := lt_min hρ_f_pos hρ_g_pos
  let M : ℕ := max 2 (⌈2 / ρ⌉₊ + 1)
  have hM2 : 2 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by omega
  have hM_step : 2 / (M : ℝ) < ρ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)]
    have h1 : 2 / ρ < (M : ℝ) := by
      have h2 : (⌈2 / ρ⌉₊ : ℝ) + 1 ≤ M := by exact_mod_cast le_max_right 2 (⌈2 / ρ⌉₊ + 1)
      linarith [Nat.le_ceil (2 / ρ)]
    exact mul_comm (M : ℝ) ρ ▸ (div_lt_iff₀ hρ_pos).mp h1
  have hosc_f {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
      (hst : |s - t| ≤ 2 / (M : ℝ)) : |f s - f t| < δ :=
    Real.dist_eq (f s) (f t) ▸ hρ_f s hs t ht
      (by rw [Real.dist_eq]; exact hst.trans_lt (hM_step.trans_le (min_le_left _ _)))
  have hosc_g {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
      (hst : |s - t| ≤ 2 / (M : ℝ)) : |g s - g t| < δ :=
    Real.dist_eq (g s) (g t) ▸ hρ_g s hs t ht
      (by rw [Real.dist_eq]; exact hst.trans_lt (hM_step.trans_le (min_le_right _ _)))
  let tPt (k : ℕ) : ℝ := (k : ℝ) / (M : ℝ)
  have htPt_mem (k : ℕ) (hk : k ≤ M) : tPt k ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg M),
      (div_le_one (Nat.cast_pos.mpr hM_pos)).mpr (Nat.cast_le.mpr hk)⟩
  let mid (k : ℕ) : ℝ := (f (tPt (min k (M - 1))) + g (tPt (min k (M - 1)))) / 2
  have hmid_lt (k : ℕ) (hk : k < M) : mid k = (f (tPt k) + g (tPt k)) / 2 := by
    dsimp [mid]; rw [min_eq_left (by omega)]
  let rad (k : Fin M) : ℝ := (g (tPt k) - f (tPt k)) / 2 - 2 * δ
  let η : ℝ := δ / 4
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hrad_ge (k : Fin M) : 8 * δ < rad k := by
    have := hδ_tube (tPt k) (htPt_mem k k.2.le); dsimp [rad]; linarith
  have hsum_rates : (1 / (M : ℝ)) * (∑ k : Fin M, Cstar / (2 * (rad k - 2 * η)) ^ α) <
      Cstar * I₀ + ε / 4 := by
    refine (?_ : (1 / (M : ℝ)) * (∑ k : Fin M, Cstar / (2 * (rad k - 2 * η)) ^ α) ≤
        Cstar * ∫ s in (0 : ℝ)..1, (g s - f s - 8 * δ) ^ (-α)).trans_lt hδ_int
    have hint_sub (j : ℕ) (hj : j < M) :
        IntervalIntegrable (fun s ↦ (g s - f s - 8 * δ) ^ (-α)) volume (tPt j) (tPt (j + 1)) := by
      refine ContinuousOn.intervalIntegrable_of_Icc
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) (Nat.cast_nonneg M))
        fun s hs ↦ ?_
      have hs01 : s ∈ Icc (0 : ℝ) 1 :=
        ⟨(htPt_mem j hj.le).1.trans hs.1, hs.2.trans (htPt_mem (j + 1) hj).2⟩
      exact ContinuousWithinAt.rpow_const
        (((hg s hs01).sub (hf s hs01)).mono (Icc_subset_Icc (htPt_mem j hj.le).1
          (htPt_mem (j + 1) hj).2) |>.sub continuousWithinAt_const)
        (Or.inl (by linarith [hδ_tube s hs01]))
    have hadj := intervalIntegral.sum_integral_adjacent_intervals hint_sub
    have ht0 : tPt 0 = 0 := by simp [tPt]
    have htM : tPt M = 1 := div_self (Nat.cast_pos.mpr hM_pos).ne'
    rw [ht0, htM] at hadj
    rw [← hadj, Finset.mul_sum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk_le : tPt k ≤ tPt (k + 1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (k : ℕ)) (Nat.cast_nonneg M)
    have hlen_sub : tPt ((k : ℕ) + 1) - tPt k = 1 / (M : ℝ) := by dsimp [tPt]; push_cast; ring
    have hconst_int : (1 / (M : ℝ)) * (Cstar / (2 * (rad k - 2 * η)) ^ α) =
        Cstar * ∫ _s in tPt k..tPt ((k : ℕ) + 1), (2 * (rad k - 2 * η)) ^ (-α) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen_sub,
        Real.rpow_neg (by have := hrad_ge k; dsimp [η]; linarith), div_eq_mul_inv]
      ring
    rw [hconst_int]
    refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hk_le
      intervalIntegrable_const (hint_sub k k.2) fun s hs ↦ ?_) hCstar_pos.le
    have hs01 : s ∈ Icc (0 : ℝ) 1 :=
      ⟨(htPt_mem k k.2.le).1.trans hs.1, hs.2.trans (htPt_mem (k + 1) k.2).2⟩
    have hdist : |s - tPt k| ≤ 2 / (M : ℝ) := by
      have : tPt ((k : ℕ) + 1) - tPt k ≤ 2 / (M : ℝ) := by
        rw [hlen_sub]; exact div_le_div_of_nonneg_right one_le_two (Nat.cast_nonneg M)
      exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hgf_s : g s - f s - 8 * δ ≤ 2 * (rad k - 2 * η) := by
      have h1 := (abs_lt.mp (hosc_f hs01 (htPt_mem k k.2.le) hdist)).1
      have h2 := (abs_lt.mp (hosc_g hs01 (htPt_mem k k.2.le) hdist)).2
      dsimp [rad, η]; linarith
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hδ_tube s hs01]) hgf_s
      (neg_nonpos.mpr (by linarith [hα.1]))
  have hall_T : ∀ᶠ T : ℝ in atTop, (M : ℝ) + 4 ≤ T ∧
      ∀ (k : Fin M) (q : Fin 4), ∀ᶠ n : ℕ in atTop,
        Real.exp (T * (-(Cstar / (2 * (rad k - 2 * η)) ^ α) - ε / 8)) ≤
          (P ((fun ω (i : Fin ⌊T * (cn n) ^ α⌋₊) ↦ (X i ω, υ i ω)) ⁻¹'
            blockEventSet ⌊T * (cn n) ^ α⌋₊ (cn n) (R n)
              (-(rad k - 2 * η)) (rad k - 2 * η)
              (-mogCellCenter η q - 3 * η / 4) (-mogCellCenter η q + 3 * η / 4))).toReal :=
    (eventually_ge_atTop ((M : ℝ) + 4)).and <| Filter.eventually_all.mpr fun k ↦
      Filter.eventually_all.mpr fun q ↦ by
        have hcqb := abs_le.mp (abs_mogCellCenter_le hη_pos.le q)
        have hrk := hrad_ge k
        exact walk_block_cap_exp_lower hα hc hIndep hIdent hLaw0 hInt hMean hRight hLeft
          hcn_pos hcn_top hCap (by dsimp [η]; linarith) (by dsimp [η] at hcqb ⊢; linarith)
          (by linarith) (by dsimp [η] at hcqb ⊢; linarith) (by positivity)
  obtain ⟨T, hT_ge, hT_main⟩ := hall_T.exists
  have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hT_ge
  have hcnα_top : Tendsto (fun n ↦ (cn n) ^ α) atTop atTop :=
    (tendsto_rpow_atTop (by linarith [hα.1] : 0 < α)).comp hcn_top
  have hr₀_bounds : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * (cn n) ^ α ≤ (schedR0 ((cn n) ^ α) : ℝ) ∧
      (schedR0 ((cn n) ^ α) : ℝ) ≤ 1 * (cn n) ^ α := by
    filter_upwards [hcnα_top.eventually_ge_atTop (2 : ℝ)] with n hn
    exact ⟨by dsimp [schedR0]; linarith [Nat.lt_floor_add_one ((cn n) ^ α)],
      by dsimp [schedR0]; rw [one_mul]; exact Nat.floor_le (by positivity)⟩
  obtain ⟨hQ₀_pos, hzCenter_in, hzCenter_approx⟩ := gridMidpoint_approx hxy (half_pos hη_pos)
  let Q₀ : ℕ := max 1 ⌈(y - x) / (η / 2)⌉₊
  have hstart_q (q : Fin Q₀) : ∃ p₀ > 0, ∀ᶠ n : ℕ in atTop,
      p₀ ≤ (P ((fun ω (i : Fin (schedR0 ((cn n) ^ α))) ↦ (X i ω, υ i ω)) ⁻¹'
        blockEventSet (schedR0 ((cn n) ^ α)) (cn n) (R n)
          (f 0 + 2 * δ - gridMidpoint x y (η / 2) q)
          (g 0 - 2 * δ - gridMidpoint x y (η / 2) q)
          (mid 0 - gridMidpoint x y (η / 2) q - 3 * η / 4)
          (mid 0 - gridMidpoint x y (η / 2) q + 3 * η / 4))).toReal := by
    have hzc : x ≤ gridMidpoint x y (η / 2) q ∧ gridMidpoint x y (η / 2) q ≤ y := hzCenter_in q
    have hm0 : mid 0 = (f 0 + g 0) / 2 := by rw [hmid_lt 0 hM_pos]; simp [tPt]
    have hfg0 := hδ_tube 0 ⟨le_rfl, zero_le_one⟩
    exact walk_block_cap_lower_of_bounded_ratio hα hc hIndep hIdent hLaw0 hInt hMean
      hRight hLeft hcn_pos hcn_top hCap (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      hr₀_bounds ⟨by linarith, by linarith⟩
      ⟨by rw [hm0]; dsimp [η]; linarith, by linarith, by rw [hm0]; dsimp [η]; linarith⟩
  choose p_st hp_st_pos hev_st using hstart_q
  have hQ₀_ne : (Finset.univ : Finset (Fin Q₀)).Nonempty := ⟨⟨0, hQ₀_pos⟩, Finset.mem_univ _⟩
  let p_start : ℝ := (Finset.univ.image p_st).min' (hQ₀_ne.image p_st)
  have hp_start_pos : 0 < p_start := by
    obtain ⟨q, -, hq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hQ₀_ne.image p_st))
    dsimp [p_start]; rw [← hq]; exact hp_st_pos q
  have htrans_kq (k : Fin M) (q : Fin 4) : ∃ p₀ > 0, ∀ᶠ n : ℕ in atTop,
      p₀ ≤ (P ((fun ω (i : Fin (schedR0 ((cn n) ^ α))) ↦ (X i ω, υ i ω)) ⁻¹'
        blockEventSet (schedR0 ((cn n) ^ α)) (cn n) (R n)
          (f (tPt k) + 2 * δ - mid k - mogCellCenter η q)
          (g (tPt k) - 2 * δ - mid k - mogCellCenter η q)
          (mid ((k : ℕ) + 1) - mid k - mogCellCenter η q - 3 * η / 4)
          (mid ((k : ℕ) + 1) - mid k - mogCellCenter η q + 3 * η / 4))).toReal := by
    have hcqb := abs_le.mp (abs_mogCellCenter_le hη_pos.le q)
    have hmk : mid k = (f (tPt k) + g (tPt k)) / 2 := hmid_lt k k.2
    have hfgk := hδ_tube (tPt k) (htPt_mem k k.2.le)
    have hmid_diff : |mid ((k : ℕ) + 1) - mid k| < δ := by
      by_cases hk1 : (k : ℕ) + 1 < M
      · have hdist : |tPt ((k : ℕ) + 1) - tPt k| ≤ 2 / (M : ℝ) := by
          have : tPt ((k : ℕ) + 1) - tPt k = 1 / (M : ℝ) := by dsimp [tPt]; push_cast; ring
          rw [this, abs_of_nonneg (by positivity)]
          exact div_le_div_of_nonneg_right one_le_two (Nat.cast_nonneg M)
        have hf1 := abs_lt.mp (hosc_f (htPt_mem ((k : ℕ) + 1) hk1.le) (htPt_mem k k.2.le) hdist)
        have hg1 := abs_lt.mp (hosc_g (htPt_mem ((k : ℕ) + 1) hk1.le) (htPt_mem k k.2.le) hdist)
        rw [hmid_lt ((k : ℕ) + 1) hk1, hmk]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
      · have hmk1 : mid ((k : ℕ) + 1) = mid k := by
          dsimp [mid]; rw [min_eq_right (by omega), min_eq_left (by omega)]
          rw [show M - 1 = (k : ℕ) by omega]
        rw [hmk1, sub_self, abs_zero]; exact hδ_pos
    have hmdb := abs_lt.mp hmid_diff
    exact walk_block_cap_lower_of_bounded_ratio hα hc hIndep hIdent hLaw0 hInt hMean
      hRight hLeft hcn_pos hcn_top hCap (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      hr₀_bounds ⟨by rw [hmk]; dsimp [η] at hcqb; linarith,
        by rw [hmk]; dsimp [η] at hcqb; linarith⟩
      ⟨by rw [hmk]; dsimp [η]; linarith, by linarith, by rw [hmk]; dsimp [η]; linarith⟩
  choose p_tr hp_tr_pos hev_tr using htrans_kq
  let p_tr_u (p : Fin M × Fin 4) : ℝ := p_tr p.1 p.2
  have htr_ne : (Finset.univ : Finset (Fin M × Fin 4)).Nonempty :=
    ⟨(⟨0, hM_pos⟩, 0), Finset.mem_univ _⟩
  let p_trans : ℝ := (Finset.univ.image p_tr_u).min' (htr_ne.image p_tr_u)
  have hp_trans_pos : 0 < p_trans := by
    obtain ⟨p, -, hp⟩ := Finset.mem_image.mp (Finset.min'_mem _ (htr_ne.image p_tr_u))
    dsimp [p_trans]; rw [← hp]; exact hp_tr_pos p.1 p.2
  have hscale_div_zero : Tendsto (fun n : ℕ ↦ (cn n) ^ α / (n : ℝ)) atTop (𝓝 0) := by
    have hpow := hcn_sub.rpow_const (p := α) (Or.inr (by linarith [hα.1] : 0 ≤ α))
    rw [Real.zero_rpow (by linarith [hα.1] : α ≠ 0)] at hpow
    refine hpow.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [Real.div_rpow (hcn_pos n).le (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hn_pos.le, one_div_mul_cancel (by linarith [hα.1] : α ≠ 0), Real.rpow_one]
  have hrate_scale_top : Tendsto (fun n : ℕ ↦ (n : ℝ) / (cn n) ^ α) atTop atTop :=
    (Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hscale_div_zero ((eventually_ge_atTop 1).mono fun n hn ↦
        div_pos (Real.rpow_pos_of_pos (hcn_pos n) α) (Nat.cast_pos.mpr hn)))).congr
      fun n ↦ inv_div ((cn n) ^ α) (n : ℝ)
  have hev_sched : ∀ᶠ n : ℕ in atTop, 4 ≤ (cn n) ^ α ∧
      8 * (M : ℝ) * T ≤ (n : ℝ) / (cn n) ^ α ∧
      ((4 * (M : ℝ) * T + (M : ℝ) + 2) * (cn n) ^ α) / (n : ℝ) < 1 / (4 * (M : ℝ)) :=
    (hcnα_top.eventually_ge_atTop (4 : ℝ)).and <|
      (hrate_scale_top.eventually_ge_atTop (8 * (M : ℝ) * T)).and <|
        (hscale_div_zero.eventually (Iio_mem_nhds
          (div_pos (by positivity : (0 : ℝ) < 1 / (4 * (M : ℝ)))
            (by positivity : 0 < 4 * (M : ℝ) * T + (M : ℝ) + 2)))).mono fun n h ↦ by
          rw [mul_div_assoc]
          exact (lt_div_iff₀' (by positivity : 0 < 4 * (M : ℝ) * T + (M : ℝ) + 2)).mp h
  have hrem_q (q : Fin 4) : ∃ p₀ > 0, ∀ᶠ n : ℕ in atTop,
      p₀ ≤ (P ((fun ω (i : Fin (schedRem M n T ((cn n) ^ α))) ↦ (X i ω, υ i ω)) ⁻¹'
        blockEventSet (schedRem M n T ((cn n) ^ α)) (cn n) (R n)
          (f 1 + 2 * δ - mid M - mogCellCenter η q)
          (g 1 - 2 * δ - mid M - mogCellCenter η q)
          ((u₁ + v₁) / 2 - mid M - mogCellCenter η q - 3 * η / 4)
          ((u₁ + v₁) / 2 - mid M - mogCellCenter η q + 3 * η / 4))).toReal := by
    have hcqb := abs_le.mp (abs_mogCellCenter_le hη_pos.le q)
    have hmM : mid M = (f (tPt (M - 1)) + g (tPt (M - 1))) / 2 := by
      dsimp [mid]; rw [min_eq_right (by omega)]
    have hdist1 : |1 - tPt (M - 1)| ≤ 2 / (M : ℝ) := by
      have : 1 - tPt (M - 1) = 1 / (M : ℝ) := by
        dsimp [tPt]; rw [Nat.cast_sub hM_pos]; push_cast
        field_simp [(Nat.cast_pos.mpr hM_pos).ne']; ring
      rw [this, abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right one_le_two (Nat.cast_nonneg M)
    have hf1_osc := abs_lt.mp (hosc_f ⟨zero_le_one, le_rfl⟩ (htPt_mem (M - 1) (by omega)) hdist1)
    have hg1_osc := abs_lt.mp (hosc_g ⟨zero_le_one, le_rfl⟩ (htPt_mem (M - 1) (by omega)) hdist1)
    have hfg1 := hδ_tube 1 ⟨zero_le_one, le_rfl⟩
    exact walk_block_cap_lower_of_bounded_ratio hα hc hIndep hIdent hLaw0 hInt hMean
      hRight hLeft hcn_pos hcn_top hCap (by positivity : 0 < (M : ℝ) * T / 2)
      (by have : 0 ≤ (M : ℝ) * T := by positivity
          linarith : (M : ℝ) * T / 2 ≤ 4 * (M : ℝ) * T)
      (hev_sched.mono fun n ⟨hc4, hrat, hsm⟩ ↦
        let hb := macro_schedule_bounds hM2 hT_ge hc4 hrat hsm
        ⟨hb.1, hb.2.1⟩)
      ⟨by rw [hmM]; dsimp [η] at hcqb; linarith, by rw [hmM]; dsimp [η] at hcqb; linarith⟩
      ⟨by dsimp [η]; linarith, by linarith, by dsimp [η]; linarith⟩
  choose p_rm hp_rm_pos hev_rm using hrem_q
  have hFin4_ne : (Finset.univ : Finset (Fin 4)).Nonempty := ⟨0, Finset.mem_univ _⟩
  let p_rem : ℝ := (Finset.univ.image p_rm).min' (hFin4_ne.image p_rm)
  have hp_rem_pos : 0 < p_rem := by
    obtain ⟨q, -, hq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hFin4_ne.image p_rm))
    dsimp [p_rem]; rw [← hq]; exact hp_rm_pos q
  let C_pre : ℝ := p_start * p_trans ^ M * p_rem
  have hC_pre_pos : 0 < C_pre := by dsimp [C_pre]; positivity
  have hLT_ratio : Tendsto (fun n : ℕ ↦
      (schedLcnt M n T ((cn n) ^ α) : ℝ) * T * (M : ℝ) / ((n : ℝ) / (cn n) ^ α))
      atTop (𝓝 1) := by
    have hrm_ratio : Tendsto (fun n : ℕ ↦ (schedRmain T ((cn n) ^ α) : ℝ) / (T * (cn n) ^ α))
        atTop (𝓝 1) := by
      have hlo : Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / (T * (cn n) ^ α)) atTop (𝓝 1) := by
        simpa only [sub_zero] using
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (hcnα_top.const_mul_atTop' hT_pos))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
        (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
      · have hTc : 0 < T * (cn n) ^ α := mul_pos hT_pos (Real.rpow_pos_of_pos (hcn_pos n) α)
        rw [sub_div' hTc.ne', one_mul, div_le_div_iff_of_pos_right hTc]
        dsimp only [schedRmain]
        linarith [Nat.lt_floor_add_one (T * (cn n) ^ α)]
      · have hTc : 0 < T * (cn n) ^ α := mul_pos hT_pos (Real.rpow_pos_of_pos (hcn_pos n) α)
        exact (div_le_one hTc).mpr (Nat.floor_le hTc.le)
    have hinv_rm : Tendsto (fun n : ℕ ↦ (T * (cn n) ^ α) / (schedRmain T ((cn n) ^ α) : ℝ))
        atTop (𝓝 1) := by simpa only [inv_one, inv_div] using hrm_ratio.inv₀ one_ne_zero
    have hlo_lim : Tendsto (fun n : ℕ ↦ (T * (cn n) ^ α) / (schedRmain T ((cn n) ^ α) : ℝ) -
        3 * T * (M : ℝ) / ((n : ℝ) / (cn n) ^ α)) atTop (𝓝 1) := by
      simpa only [sub_zero] using hinv_rm.sub (tendsto_const_nhds.div_atTop hrate_scale_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hinv_rm
      (hev_sched.mono fun n ⟨hc4, hrat, hsm⟩ ↦
        (macro_schedule_bounds hM2 hT_ge hc4 hrat hsm).2.2.2.1)
      (hev_sched.mono fun n ⟨hc4, hrat, hsm⟩ ↦
        (macro_schedule_bounds hM2 hT_ge hc4 hrat hsm).2.2.2.2.1)
  let R_sum : ℝ := (1 / (M : ℝ)) * (∑ k : Fin M, Cstar / (2 * (rad k - 2 * η)) ^ α) + ε / 8
  have hR_sum_lt : R_sum < Cstar * I₀ + 3 * ε / 8 := by dsimp [R_sum]; linarith
  have hexp_lim : Tendsto (fun n : ℕ ↦ Real.log C_pre / ((n : ℝ) / (cn n) ^ α) -
      ((schedLcnt M n T ((cn n) ^ α) : ℝ) * T * (M : ℝ) / ((n : ℝ) / (cn n) ^ α)) * R_sum)
      atTop (𝓝 (-R_sum)) := by
    simpa only [zero_sub, one_mul] using
      (tendsto_const_nhds.div_atTop hrate_scale_top).sub (hLT_ratio.mul_const R_sum)
  filter_upwards [eventually_ge_atTop 1,
    Filter.eventually_all.mpr fun k ↦ Filter.eventually_all.mpr (hT_main k),
    Filter.eventually_all.mpr hev_st,
    Filter.eventually_all.mpr fun k ↦ Filter.eventually_all.mpr (hev_tr k),
    Filter.eventually_all.mpr hev_rm, hev_sched,
    hexp_lim.eventually (Ioi_mem_nhds (by linarith : -(Cstar * I₀ + ε) < -R_sum))]
    with n hn1 hn_main hn_st hn_tr hn_rm ⟨hc4, hrat, hsmall⟩ hexp_n z hz_mem
  obtain ⟨-, -, hJ_rem_eq, -, -, hjIdx_drift, hrem_drift⟩ :=
    macro_schedule_bounds hM2 hT_ge hc4 hrat hsmall
  let r₀n : ℕ := schedR0 ((cn n) ^ α)
  let rmn : ℕ := schedRmain T ((cn n) ^ α)
  let Ln : ℕ := schedLcnt M n T ((cn n) ^ α)
  let Jn : ℕ := schedJtot M n T ((cn n) ^ α)
  let remn : ℕ := schedRem M n T ((cn n) ^ α)
  have hcn0 : 0 < cn n := hcn_pos n
  have hcα0 : 0 < (cn n) ^ α := Real.rpow_pos_of_pos hcn0 α
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  obtain ⟨q₀, hq₀_near⟩ := hzCenter_approx (z / cn n)
    ⟨(le_div_iff₀ hcn0).mpr hz_mem.1, (div_le_iff₀ hcn0).mpr hz_mem.2⟩
  have hStage0 : p_start ≤
      (P (goodPrefixEvent X υ z (cn n) (R n) f g n r₀n ∩
        {ω | |(z + ∑ i ∈ Finset.range r₀n, X i ω) / cn n - mid 0| ≤ η})).toReal := by
    have hp_le : p_start ≤ p_st q₀ :=
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨q₀, Finset.mem_univ q₀, rfl⟩)
    refine (hp_le.trans (hn_st q₀)).trans (ENNReal.toReal_mono (measure_ne_top P _)
      (measure_mono fun ω hω ↦ ?_))
    obtain ⟨hpart_all, hu_e, hv_e, hcap_all⟩ :=
      (mem_preimage_blockEventSet_iff X υ r₀n (cn n) (R n) _ _ _ _ ω).mp hω
    refine ⟨(mem_goodPrefixEvent_iff X υ z (cn n) (R n) f g n r₀n ω).mpr
      ⟨fun j hj ↦ ?_, hcap_all⟩, ?_⟩
    · have hr₀_le_n : r₀n ≤ n := by dsimp [r₀n, schedJtot] at hJ_rem_eq ⊢; omega
      have hj_div_mem : (j : ℝ) / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hn_pos).mpr (Nat.cast_le.mpr (hj.trans hr₀_le_n))⟩
      have hr₀_div_lt : (r₀n : ℝ) / (n : ℝ) ≤ 2 / (M : ℝ) := by
        have hr₀_le : (r₀n : ℝ) ≤ (cn n) ^ α := Nat.floor_le hcα0.le
        have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
        have hMT_nn : 0 ≤ (M : ℝ) * T := by positivity
        have hr₀_mul : (r₀n : ℝ) ≤ (4 * (M : ℝ) * T + (M : ℝ) + 2) * (cn n) ^ α :=
          hr₀_le.trans (le_mul_of_one_le_left hcα0.le (by linarith))
        exact (div_le_div_of_nonneg_right hr₀_mul hn_pos.le).trans
          (hsmall.le.trans (div_le_div₀ zero_le_two (by norm_num) (Nat.cast_pos.mpr hM_pos)
            (by linarith)))
      have hj_dist : |(j : ℝ) / (n : ℝ) - 0| ≤ 2 / (M : ℝ) := by
        rw [sub_zero, abs_of_nonneg (by positivity)]
        exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) hn_pos.le).trans hr₀_div_lt
      have hf_osc := abs_lt.mp (hosc_f hj_div_mem ⟨le_rfl, zero_le_one⟩ hj_dist)
      have hg_osc := abs_lt.mp (hosc_g hj_div_mem ⟨le_rfl, zero_le_one⟩ hj_dist)
      have hpart := hpart_all j hj
      have hsplit : (z + ∑ k ∈ Finset.range j, X k ω) / cn n = gridMidpoint x y (η / 2) q₀ +
          (z / cn n - gridMidpoint x y (η / 2) q₀) + (∑ k ∈ Finset.range j, X k ω) / cn n := by
        field_simp [hcn0.ne']; ring
      have hnear := abs_le.mp hq₀_near
      rw [hsplit]; exact ⟨by dsimp [η] at hnear; linarith, by dsimp [η] at hnear; linarith⟩
    · have hsplit : (z + ∑ k ∈ Finset.range r₀n, X k ω) / cn n - mid 0 =
          (z / cn n - gridMidpoint x y (η / 2) q₀) +
            ((∑ k ∈ Finset.range r₀n, X k ω) / cn n - (mid 0 - gridMidpoint x y (η / 2) q₀)) := by
        field_simp [hcn0.ne']; ring
      have hnear := abs_le.mp hq₀_near
      rw [mem_ofPred_eq, hsplit]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  let p_mk (k : Fin M) : ℝ := Real.exp (T * (-(Cstar / (2 * (rad k - 2 * η)) ^ α) - ε / 8))
  have hfull_prod : C_pre * (∏ i : Fin M, p_mk i ^ Ln) ≤
      (P (goodPrefixEvent X υ z (cn n) (R n) f g n n ∩
        {ω | |(z + ∑ i ∈ Finset.range n, X i ω) / cn n - (u₁ + v₁) / 2| ≤ η})).toReal := by
    refine macro_concatenation_lower (δ := δ) (tPt := tPt) (rad := rad)
      hIndep hIdent hcn0 hStage0 hp_trans_pos hp_rem_pos
      (fun k ↦ Real.exp_pos _) hJ_rem_eq ?_ ?_ ?_ ?_ ?_
    · intro k r hr w hw
      have hk_lt := k.2
      have hj_le_next : r₀n + (k : ℕ) * (Ln * rmn + r₀n) + r ≤
          r₀n + ((k : ℕ) + 1) * (Ln * rmn + r₀n) := by
        have h1 : r ≤ Ln * rmn + r₀n := hr.trans (Nat.le_add_right _ _)
        calc r₀n + (k : ℕ) * (Ln * rmn + r₀n) + r
            ≤ r₀n + (k : ℕ) * (Ln * rmn + r₀n) + (Ln * rmn + r₀n) := Nat.add_le_add_left h1 _
          _ = r₀n + ((k : ℕ) + 1) * (Ln * rmn + r₀n) := by ring
      have hnext_le_n : r₀n + ((k : ℕ) + 1) * (Ln * rmn + r₀n) ≤ n :=
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hk_lt)) r₀n).trans
          ((Nat.le_add_right Jn remn).trans_eq hJ_rem_eq)
      have hj_mem01 : ((r₀n + (k : ℕ) * (Ln * rmn + r₀n) + r : ℕ) : ℝ) / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le,
          (div_le_one hn_pos).mpr (Nat.cast_le.mpr (hj_le_next.trans hnext_le_n))⟩
      have hdist := hjIdx_drift k hk_lt (r₀n + (k : ℕ) * (Ln * rmn + r₀n) + r)
        (Nat.le_add_right _ _) hj_le_next
      have hf_o := abs_lt.mp (hosc_f hj_mem01 (htPt_mem k hk_lt.le) hdist)
      have hg_o := abs_lt.mp (hosc_g hj_mem01 (htPt_mem k hk_lt.le) hdist)
      have hwb := abs_le.mp hw
      rw [hmid_lt k hk_lt]; dsimp [rad, η] at hwb ⊢
      exact ⟨by linarith, by linarith⟩
    · intro k q
      refine (hn_main k q).trans (ENNReal.toReal_mono (measure_ne_top P _)
        (measure_mono fun ω hω ↦ ?_))
      obtain ⟨hpart, hu_e, hv_e, hcap⟩ :=
        (mem_preimage_blockEventSet_iff X υ rmn (cn n) (R n) _ _ _ _ ω).mp hω
      have hcqb := abs_le.mp (abs_mogCellCenter_le hη_pos.le q)
      refine (mem_preimage_blockEventSet_iff X υ rmn (cn n) (R n) _ _ _ _ ω).mpr
        ⟨fun r hr ↦ ?_, by linarith, by linarith, hcap⟩
      have hpr := hpart r hr
      dsimp [η] at hcqb hpr ⊢
      exact ⟨by linarith [hpr.1], by linarith [hpr.2]⟩
    · intro k r hr w hw
      have hk_lt := k.2
      have hj_le_next : r₀n + (k : ℕ) * (Ln * rmn + r₀n) + Ln * rmn + r ≤
          r₀n + ((k : ℕ) + 1) * (Ln * rmn + r₀n) := by
        calc r₀n + (k : ℕ) * (Ln * rmn + r₀n) + Ln * rmn + r
            ≤ r₀n + (k : ℕ) * (Ln * rmn + r₀n) + Ln * rmn + r₀n := Nat.add_le_add_left hr _
          _ = r₀n + ((k : ℕ) + 1) * (Ln * rmn + r₀n) := by ring
      have hnext_le_n : r₀n + ((k : ℕ) + 1) * (Ln * rmn + r₀n) ≤ n :=
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hk_lt)) r₀n).trans
          ((Nat.le_add_right Jn remn).trans_eq hJ_rem_eq)
      have hj_mem01 :
          ((r₀n + (k : ℕ) * (Ln * rmn + r₀n) + Ln * rmn + r : ℕ) : ℝ) / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le,
          (div_le_one hn_pos).mpr (Nat.cast_le.mpr (hj_le_next.trans hnext_le_n))⟩
      have hj_lo : r₀n + (k : ℕ) * (Ln * rmn + r₀n) ≤
          r₀n + (k : ℕ) * (Ln * rmn + r₀n) + Ln * rmn + r := by
        rw [Nat.add_assoc (r₀n + (k : ℕ) * (Ln * rmn + r₀n))]
        exact Nat.le_add_right _ _
      have hdist := hjIdx_drift k hk_lt (r₀n + (k : ℕ) * (Ln * rmn + r₀n) + Ln * rmn + r)
        hj_lo hj_le_next
      have hf_o := abs_lt.mp (hosc_f hj_mem01 (htPt_mem k hk_lt.le) hdist)
      have hg_o := abs_lt.mp (hosc_g hj_mem01 (htPt_mem k hk_lt.le) hdist)
      have hwb := abs_le.mp hw; dsimp [η] at hwb
      exact ⟨by linarith, by linarith⟩
    · intro k q
      have hp_le : p_trans ≤ p_tr k q :=
        Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(k, q), Finset.mem_univ _, rfl⟩)
      exact hp_le.trans (hn_tr k q)
    · refine ⟨fun r hr w hw ↦ ?_, fun q ↦ ?_⟩
      · have hj_le_n : Jn + r ≤ n := (Nat.add_le_add_left hr Jn).trans_eq hJ_rem_eq
        have hj_mem01 : ((Jn + r : ℕ) : ℝ) / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le,
            (div_le_one hn_pos).mpr (Nat.cast_le.mpr hj_le_n)⟩
        have hdist1 := hrem_drift r hr
        have hf_o := abs_lt.mp (hosc_f hj_mem01 ⟨zero_le_one, le_rfl⟩ hdist1)
        have hg_o := abs_lt.mp (hosc_g hj_mem01 ⟨zero_le_one, le_rfl⟩ hdist1)
        have hwb := abs_le.mp hw; dsimp [η] at hwb
        change f (((Jn + r : ℕ) : ℝ) / (n : ℝ)) ≤ _ ∧ _ ≤ g (((Jn + r : ℕ) : ℝ) / (n : ℝ))
        exact ⟨by linarith, by linarith⟩
      · have hp_le : p_rem ≤ p_rm q :=
          Finset.min'_le _ _ (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩)
        exact hp_le.trans (hn_rm q)
  have htarget_sub : goodPrefixEvent X υ z (cn n) (R n) f g n n ∩
      {ω | |(z + ∑ i ∈ Finset.range n, X i ω) / cn n - (u₁ + v₁) / 2| ≤ η} ⊆
      {ω | (z + ∑ i ∈ Finset.range n, X i ω) / cn n ∈ Icc u₁ v₁ ∧
        (∀ j ≤ n, (z + ∑ i ∈ Finset.range j, X i ω) / cn n ∈
          Icc (f ((j : ℝ) / (n : ℝ))) (g ((j : ℝ) / (n : ℝ)))) ∧
        (∀ j < n, (υ j ω : ℝ) ≤ R n)} := fun ω ⟨hpref, hend⟩ ↦ by
    obtain ⟨hstay, hcap⟩ := (mem_goodPrefixEvent_iff X υ z (cn n) (R n) f g n n ω).mp hpref
    have heb := abs_le.mp (mem_ofPred_eq.mp hend)
    exact ⟨⟨by dsimp [η] at heb; linarith, by dsimp [η] at heb; linarith⟩, hstay, hcap⟩
  have hprod_eq_exp : C_pre * (∏ i : Fin M, p_mk i ^ Ln) =
      Real.exp (Real.log C_pre - (Ln : ℝ) * T * (M : ℝ) * R_sum) := by
    have hprod_exp : (∏ i : Fin M, p_mk i ^ Ln) =
        Real.exp (∑ i : Fin M, (Ln : ℝ) *
          (T * (-(Cstar / (2 * (rad i - 2 * η)) ^ α) - ε / 8))) := by
      rw [Real.exp_sum]; exact Finset.prod_congr rfl fun i _ ↦ (Real.exp_nat_mul _ _).symm
    conv_lhs => rw [hprod_exp, ← Real.exp_log hC_pre_pos, ← Real.exp_add]
    congr 1
    dsimp [R_sum]
    have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM_pos).ne'
    have h1 : (∑ i : Fin M, (Ln : ℝ) * (T * (-(Cstar / (2 * (rad i - 2 * η)) ^ α) - ε / 8))) =
        -(Ln : ℝ) * T * (∑ i : Fin M, Cstar / (2 * (rad i - 2 * η)) ^ α) -
          (Ln : ℝ) * T * (M : ℝ) * (ε / 8) := by
      simp_rw [show ∀ i : Fin M, (Ln : ℝ) *
          (T * (-(Cstar / (2 * (rad i - 2 * η)) ^ α) - ε / 8)) =
          -((Ln : ℝ) * T * (Cstar / (2 * (rad i - 2 * η)) ^ α)) -
            (Ln : ℝ) * T * (ε / 8) from fun _ ↦ by ring]
      rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [h1]
    generalize (∑ i : Fin M, Cstar / (2 * (rad i - 2 * η)) ^ α) = S
    field_simp [hM_ne]; ring
  have hexp_bound : Real.exp (((n : ℝ) / (cn n) ^ α) * (-Cstar * I₀ - ε)) ≤
      C_pre * (∏ i : Fin M, p_mk i ^ Ln) := by
    rw [hprod_eq_exp]; refine Real.exp_le_exp.mpr ?_
    have hrat_pos : 0 < (n : ℝ) / (cn n) ^ α := div_pos hn_pos hcα0
    have hmul_lt := mul_lt_mul_of_pos_left hexp_n hrat_pos
    have hrew : ((n : ℝ) / (cn n) ^ α) *
        (Real.log C_pre / ((n : ℝ) / (cn n) ^ α) -
          ((Ln : ℝ) * T * (M : ℝ) / ((n : ℝ) / (cn n) ^ α)) * R_sum) =
        Real.log C_pre - (Ln : ℝ) * T * (M : ℝ) * R_sum := by
      rw [mul_sub, mul_div_cancel₀ _ hrat_pos.ne', ← mul_assoc, mul_div_cancel₀ _ hrat_pos.ne']
    have hmul_lt' : ((n : ℝ) / (cn n) ^ α) * (-(Cstar * I₀ + ε)) <
        Real.log C_pre - (Ln : ℝ) * T * (M : ℝ) * R_sum := by
      change _ < ((n : ℝ) / (cn n) ^ α) * (Real.log C_pre / ((n : ℝ) / (cn n) ^ α) -
        ((Ln : ℝ) * T * (M : ℝ) / ((n : ℝ) / (cn n) ^ α)) * R_sum) at hmul_lt
      rwa [hrew] at hmul_lt
    have heq_lhs : ((n : ℝ) / (cn n) ^ α) * (-Cstar * I₀ - ε) =
        ((n : ℝ) / (cn n) ^ α) * (-(Cstar * I₀ + ε)) := by ring
    exact (heq_lhs ▸ hmul_lt').le
  exact hexp_bound.trans (hfull_prod.trans
    (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono htarget_sub)))

/-- **Master unified enriched Mogul'skii lower bound (left Pareto tail)**:
spectrally negative counterpart of `mogulskii_enriched_lower_general_of_right_tail`. -/
theorem mogulskii_enriched_lower_general_of_left_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {υ : ℕ → Ω → ℕ} {α c : ℝ}
    (hα : α ∈ Ioo 1 2) (hc : 0 < c)
    (hIndep : iIndepFun (fun j ω ↦ (X j ω, υ j ω)) P)
    (hIdent : ∀ k, IdentDistrib (fun ω ↦ (X k ω, υ k ω)) (fun ω ↦ (X 0 ω, υ 0 ω)) P P)
    (hLaw0 : HasLaw (X 0) μ P) (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 c))
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 0))
    {cn R : ℕ → ℝ} (hcn_pos : ∀ n, 0 < cn n) (hcn_top : Tendsto cn atTop atTop)
    (hcn_sub : Tendsto (fun n : ℕ ↦ cn n / (n : ℝ) ^ (1 / α)) atTop (𝓝 0))
    (hCap : Tendsto (fun n : ℕ ↦ (cn n) ^ α * (P {ω | R n < (υ 0 ω : ℝ)}).toReal) atTop (𝓝 0))
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hfg : ∀ t ∈ Icc (0 : ℝ) 1, f t < g t)
    {x y u₁ v₁ ε : ℝ} (hfx : f 0 < x) (hxy : x ≤ y) (hyg : y < g 0)
    (hfu₁ : f 1 < u₁) (hu₁v₁ : u₁ < v₁) (hv₁g : v₁ < g 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ Icc (x * cn n) (y * cn n),
      Real.exp (((n : ℝ) / (cn n) ^ α) *
          (-stableExitRate α ((stableAttrScale α c : ℝ) ^ α) *
            (∫ s in (0 : ℝ)..1, (g s - f s) ^ (-α)) - ε)) ≤
        (P {ω | (z + ∑ i ∈ Finset.range n, X i ω) / cn n ∈ Icc u₁ v₁ ∧
          (∀ j ≤ n, (z + ∑ i ∈ Finset.range j, X i ω) / cn n ∈
            Icc (f ((j : ℝ) / (n : ℝ))) (g ((j : ℝ) / (n : ℝ)))) ∧
          (∀ j < n, (υ j ω : ℝ) ≤ R n)}).toReal := by
  let μ' : Measure ℝ := μ.map (fun x : ℝ ↦ -x)
  have _ : IsProbabilityMeasure μ' :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  let X' (j : ℕ) (ω : Ω) : ℝ := -X j ω
  have hIndep' : iIndepFun (fun j ω ↦ (X' j ω, υ j ω)) P :=
    hIndep.comp (fun _ p ↦ (-p.1, p.2)) (fun _ ↦ measurable_neg.prodMap measurable_id)
  have hIdent' (k : ℕ) :
      IdentDistrib (fun ω ↦ (X' k ω, υ k ω)) (fun ω ↦ (X' 0 ω, υ 0 ω)) P P :=
    (hIdent k).comp (measurable_neg.prodMap measurable_id)
  have hLaw0' : HasLaw (X' 0) μ' P :=
    ⟨measurable_neg.comp_aemeasurable hLaw0.aemeasurable,
      (AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable
        hLaw0.aemeasurable).symm.trans (congrArg (Measure.map (fun x : ℝ ↦ -x)) hLaw0.map_eq)⟩
  have hInt' : Integrable id μ' :=
    (integrable_map_measure aestronglyMeasurable_id measurable_neg.aemeasurable).mpr
      (show Integrable (fun x : ℝ ↦ -x) μ from hInt.neg)
  have hMean' : ∫ x, x ∂μ' = 0 := by
    have h1 := integral_map (μ := μ) (φ := fun x : ℝ ↦ -x) (f := id)
      measurable_neg.aemeasurable aestronglyMeasurable_id
    dsimp only [id_eq] at h1; rw [h1, integral_neg, hMean, neg_zero]
  have hRight' : Tendsto (fun y : ℝ ↦ y ^ α * μ'.real (Ici y)) atTop (𝓝 c) :=
    hLeft.congr fun y ↦ by
      dsimp only [μ']; congr 1
      rw [map_measureReal_apply measurable_neg measurableSet_Ici]; congr 1; ext t; simp
  have hLeft' : Tendsto (fun y : ℝ ↦ y ^ α * μ'.real (Iic (-y))) atTop (𝓝 0) :=
    hRight.congr fun y ↦ by
      dsimp only [μ']; congr 1
      rw [map_measureReal_apply measurable_neg measurableSet_Iic]; congr 1; ext t; simp
  have hev := mogulskii_enriched_lower_general_of_right_tail hα hc hIndep' hIdent' hLaw0'
    hInt' hMean' hRight' hLeft' hcn_pos hcn_top hcn_sub hCap
    (f := fun t ↦ -g t) (g := fun t ↦ -f t) hg.neg hf.neg (fun t ht ↦ neg_lt_neg (hfg t ht))
    (x := -y) (y := -x) (u₁ := -v₁) (v₁ := -u₁) (ε := ε)
    (neg_lt_neg hyg) (neg_le_neg hxy) (neg_lt_neg hfx)
    (neg_lt_neg hv₁g) (neg_lt_neg hu₁v₁) (neg_lt_neg hfu₁) hε
  have hint_eq : (∫ s in (0 : ℝ)..1, (-f s - -g s) ^ (-α)) =
      ∫ s in (0 : ℝ)..1, (g s - f s) ^ (-α) :=
    intervalIntegral.integral_congr fun s _ ↦ by rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
  filter_upwards [hev] with n hn z hz
  have hnz := hn (-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
  rw [hint_eq] at hnz
  refine hnz.trans_eq (congrArg ENNReal.toReal (congrArg P ?_))
  ext ω
  simp only [mem_ofPred_eq, X', Finset.sum_neg_distrib, mem_Icc,
    show ∀ j : ℕ, (-z + -∑ i ∈ Finset.range j, X i ω) / cn n =
      -((z + ∑ i ∈ Finset.range j, X i ω) / cn n) from fun _ ↦ by ring]
  exact ⟨fun ⟨⟨h1, h2⟩, hj, hcap⟩ ↦ ⟨⟨by linarith, by linarith⟩,
      fun j hjn ↦ ⟨by linarith [(hj j hjn).2], by linarith [(hj j hjn).1]⟩, hcap⟩,
    fun ⟨⟨h1, h2⟩, hj, hcap⟩ ↦ ⟨⟨by linarith, by linarith⟩,
      fun j hjn ↦ ⟨by linarith [(hj j hjn).2], by linarith [(hj j hjn).1]⟩, hcap⟩⟩

end MasterLowerBound

/-! ### Section 2: Plain, Enriched, and Two-Sided Mogul'skii Corollaries and Witness -/

section CorollariesAndWitness

private def canonicalMogScale (α : ℝ) (n : ℕ) : ℝ :=
  ((max n 1 : ℕ) : ℝ) ^ (1 / (1 + α))

private lemma canonicalMogScale_props {α : ℝ} (hα : α ∈ Ioo 1 2) :
    (∀ n, 0 < canonicalMogScale α n) ∧
      Tendsto (canonicalMogScale α) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ canonicalMogScale α n / (n : ℝ) ^ (1 / α)) atTop (𝓝 0) ∧
      (∀ n ≥ 1, canonicalMogScale α n = (n : ℝ) ^ (1 / (1 + α)) ∧
        (n : ℝ) / (canonicalMogScale α n) ^ α = (n : ℝ) ^ (1 / (1 + α))) := by
  have hα0 : 0 < α := by linarith [hα.1]
  refine ⟨fun n ↦ Real.rpow_pos_of_pos (by exact_mod_cast le_max_right n 1) _, ?_, ?_, ?_⟩
  · exact (tendsto_rpow_atTop (by positivity : 0 < 1 / (1 + α))).comp <|
      (tendsto_natCast_atTop_atTop (R := ℝ)).congr' <|
        (eventually_ge_atTop 1).mono fun _ hn ↦ by dsimp only; rw [max_eq_left hn]
  · have hexp : 1 / (1 + α) - 1 / α < 0 := sub_neg.mpr (one_div_lt_one_div_of_lt hα0 (by linarith))
    refine ((by simpa only [Function.comp_def, neg_neg] using
      (tendsto_rpow_neg_atTop (neg_pos.mpr hexp)).comp tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (1 + α) - 1 / α)) atTop (𝓝 0))).congr'
      ((eventually_ge_atTop 1).mono fun n hn ↦ by
        dsimp only [canonicalMogScale]
        rw [max_eq_left hn, Real.rpow_sub (by exact_mod_cast hn : (0 : ℝ) < n)])
  · intro n hn1
    have hcn_eq : canonicalMogScale α n = (n : ℝ) ^ (1 / (1 + α)) := by
      dsimp only [canonicalMogScale]; rw [max_eq_left hn1]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    refine ⟨hcn_eq, ?_⟩
    rw [hcn_eq, ← Real.rpow_mul hn_pos.le, ← Real.rpow_one_sub' hn_pos.le]
    · congr 1; field_simp [show 1 + α ≠ 0 by linarith]; ring
    · have hlt : 1 / (1 + α) * α < 1 := by
        rw [one_div_mul_eq_div]; exact (div_lt_one (by linarith)).mpr (by linarith)
      linarith

/-- **Mogul'skii small-deviation exponential lower bound (right Pareto tail)**:
for centered i.i.d. random variables $X_j$ in the domain of normal attraction of a spectrally
positive strictly $\alpha$-stable law ($\alpha \in (1, 2)$) and any scaling sequence $c_n > 0$
with $c_n \to \infty$ and $c_n / n^{1/\alpha} \to 0$, for every continuous $f < g$ on $[0, 1]$
with $f(0) < 0 < g(0)$ and $\varepsilon > 0$, eventually in $n$:
$$\exp\!\left(\frac{n}{c_n^\alpha}\left(-C_*(\alpha, \sigma^\alpha)
\int_0^1 (g(s) - f(s))^{-\alpha}\,ds - \varepsilon\right)\right)
\le P\!\left(\forall j \le n,\; f(j/n) \le \frac{S_j}{c_n} \le g(j/n)\right).$$ -/
theorem mogulskii_lower_exp_of_right_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 0))
    {cn : ℕ → ℝ} (hcn_pos : ∀ n, 0 < cn n) (hcn_top : Tendsto cn atTop atTop)
    (hcn_sub : Tendsto (fun n : ℕ ↦ cn n / (n : ℝ) ^ (1 / α)) atTop (𝓝 0))
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hfg : ∀ t ∈ Icc (0 : ℝ) 1, f t < g t) (hf0 : f 0 < 0) (hg0 : 0 < g 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (((n : ℝ) / (cn n) ^ α) *
          (-stableExitRate α ((stableAttrScale α c : ℝ) ^ α) *
            (∫ s in (0 : ℝ)..1, (g s - f s) ^ (-α)) - ε)) ≤
        (P {ω | ∀ j ≤ n, f ((j : ℝ) / (n : ℝ)) ≤ (∑ i ∈ Finset.range j, X i ω) / cn n ∧
          (∑ i ∈ Finset.range j, X i ω) / cn n ≤ g ((j : ℝ) / (n : ℝ))}).toReal := by
  let υ (_j : ℕ) (_ω : Ω) : ℕ := 0
  have hIndep_pair : iIndepFun (fun j ω ↦ (X j ω, υ j ω)) P :=
    hIndep.comp (fun _ x ↦ (x, (0 : ℕ))) (fun _ ↦ measurable_id.prodMk measurable_const)
  have hIdent_pair (k : ℕ) :
      IdentDistrib (fun ω ↦ (X k ω, υ k ω)) (fun ω ↦ (X 0 ω, υ 0 ω)) P P :=
    (⟨(hLaw k).aemeasurable, (hLaw 0).aemeasurable,
      (hLaw k).map_eq.trans (hLaw 0).map_eq.symm⟩ : IdentDistrib (X k) (X 0) P P).comp
      (measurable_id.prodMk measurable_const)
  have hCap : Tendsto (fun n : ℕ ↦ (cn n) ^ α * (P {ω | (1 : ℝ) < (υ 0 ω : ℝ)}).toReal)
      atTop (𝓝 0) := by
    have hemp : {ω : Ω | (1 : ℝ) < (υ 0 ω : ℝ)} = ∅ := by ext ω; simp [υ]
    rw [hemp]; simp
  have hfg1 : f 1 < g 1 := hfg 1 ⟨zero_le_one, le_rfl⟩
  filter_upwards [mogulskii_enriched_lower_general_of_right_tail hα hc hIndep_pair hIdent_pair
    (hLaw 0) hInt hMean hRight hLeft hcn_pos hcn_top hcn_sub hCap hf hg hfg
    hf0 le_rfl hg0 (u₁ := f 1 + (g 1 - f 1) / 3) (v₁ := f 1 + 2 * (g 1 - f 1) / 3)
    (by linarith) (by linarith) (by linarith) hε] with n hn
  refine (hn 0 (by simp)).trans (ENNReal.toReal_mono (measure_ne_top P _)
    (measure_mono fun ω hω j hj ↦ ?_))
  simpa only [zero_add, mem_Icc] using hω.2.1 j hj

/-- **Mogul'skii small-deviation exponential lower bound (left Pareto tail)**:
spectrally negative counterpart of `mogulskii_lower_exp_of_right_tail`. -/
theorem mogulskii_lower_exp_of_left_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 c))
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 0))
    {cn : ℕ → ℝ} (hcn_pos : ∀ n, 0 < cn n) (hcn_top : Tendsto cn atTop atTop)
    (hcn_sub : Tendsto (fun n : ℕ ↦ cn n / (n : ℝ) ^ (1 / α)) atTop (𝓝 0))
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hfg : ∀ t ∈ Icc (0 : ℝ) 1, f t < g t) (hf0 : f 0 < 0) (hg0 : 0 < g 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (((n : ℝ) / (cn n) ^ α) *
          (-stableExitRate α ((stableAttrScale α c : ℝ) ^ α) *
            (∫ s in (0 : ℝ)..1, (g s - f s) ^ (-α)) - ε)) ≤
        (P {ω | ∀ j ≤ n, f ((j : ℝ) / (n : ℝ)) ≤ (∑ i ∈ Finset.range j, X i ω) / cn n ∧
          (∑ i ∈ Finset.range j, X i ω) / cn n ≤ g ((j : ℝ) / (n : ℝ))}).toReal := by
  let υ (_j : ℕ) (_ω : Ω) : ℕ := 0
  have hIndep_pair : iIndepFun (fun j ω ↦ (X j ω, υ j ω)) P :=
    hIndep.comp (fun _ x ↦ (x, (0 : ℕ))) (fun _ ↦ measurable_id.prodMk measurable_const)
  have hIdent_pair (k : ℕ) :
      IdentDistrib (fun ω ↦ (X k ω, υ k ω)) (fun ω ↦ (X 0 ω, υ 0 ω)) P P :=
    (⟨(hLaw k).aemeasurable, (hLaw 0).aemeasurable,
      (hLaw k).map_eq.trans (hLaw 0).map_eq.symm⟩ : IdentDistrib (X k) (X 0) P P).comp
      (measurable_id.prodMk measurable_const)
  have hCap : Tendsto (fun n : ℕ ↦ (cn n) ^ α * (P {ω | (1 : ℝ) < (υ 0 ω : ℝ)}).toReal)
      atTop (𝓝 0) := by
    have hemp : {ω : Ω | (1 : ℝ) < (υ 0 ω : ℝ)} = ∅ := by ext ω; simp [υ]
    rw [hemp]; simp
  have hfg1 : f 1 < g 1 := hfg 1 ⟨zero_le_one, le_rfl⟩
  filter_upwards [mogulskii_enriched_lower_general_of_left_tail hα hc hIndep_pair hIdent_pair
    (hLaw 0) hInt hMean hLeft hRight hcn_pos hcn_top hcn_sub hCap hf hg hfg
    hf0 le_rfl hg0 (u₁ := f 1 + (g 1 - f 1) / 3) (v₁ := f 1 + 2 * (g 1 - f 1) / 3)
    (by linarith) (by linarith) (by linarith) hε] with n hn
  refine (hn 0 (by simp)).trans (ENNReal.toReal_mono (measure_ne_top P _)
    (measure_mono fun ω hω j hj ↦ ?_))
  simpa only [zero_add, mem_Icc] using hω.2.1 j hj

/-- **Enriched degree-capped Mogul'skii lower bound (right Pareto tail)** at the canonical
branching-walk scale $c_n = n^{1/(1+\alpha)}$ with stretched-exponential degree cap
$R_n = \exp(n^{1/\beta_{\mathrm{exp}}})$ and upper-boundary terminal window $[g(1) - b, g(1)]$. -/
theorem enriched_mogulskii_lower_of_right_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {υ : ℕ → Ω → ℕ} {α c βexp : ℝ}
    (hα : α ∈ Ioo 1 2) (hc : 0 < c)
    (hIndep : iIndepFun (fun j ω ↦ (X j ω, υ j ω)) P)
    (hIdent : ∀ k, IdentDistrib (fun ω ↦ (X k ω, υ k ω)) (fun ω ↦ (X 0 ω, υ 0 ω)) P P)
    (hLaw0 : HasLaw (X 0) μ P) (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 0))
    (hCap : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α / (1 + α)) *
      (P {ω | Real.exp ((n : ℝ) ^ (1 / βexp)) < (υ 0 ω : ℝ)}).toReal) atTop (𝓝 0))
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hfg : ∀ t ∈ Icc (0 : ℝ) 1, f t < g t)
    {x y b ε : ℝ} (hfx : f 0 < x) (hxy : x ≤ y) (hyg : y < g 0) (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ∀ z ∈ Icc (x * (n : ℝ) ^ (1 / (1 + α))) (y * (n : ℝ) ^ (1 / (1 + α))),
        Real.exp ((n : ℝ) ^ (1 / (1 + α)) *
            (-stableExitRate α ((stableAttrScale α c : ℝ) ^ α) *
              (∫ s in (0 : ℝ)..1, (g s - f s) ^ (-α)) - ε)) ≤
          (P {ω | (z + ∑ i ∈ Finset.range n, X i ω) / (n : ℝ) ^ (1 / (1 + α)) ∈
              Icc (g 1 - b) (g 1) ∧
            (∀ j ≤ n, (z + ∑ i ∈ Finset.range j, X i ω) / (n : ℝ) ^ (1 / (1 + α)) ∈
              Icc (f ((j : ℝ) / (n : ℝ))) (g ((j : ℝ) / (n : ℝ)))) ∧
            (∀ j < n, (υ j ω : ℝ) ≤ Real.exp ((n : ℝ) ^ (1 / βexp)))}).toReal := by
  obtain ⟨hcn_pos, hcn_top, hcn_sub, hcn_eqs⟩ := canonicalMogScale_props hα
  have hCap' : Tendsto (fun n : ℕ ↦ (canonicalMogScale α n) ^ α *
      (P {ω | Real.exp ((n : ℝ) ^ (1 / βexp)) < (υ 0 ω : ℝ)}).toReal) atTop (𝓝 0) :=
    hCap.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
      dsimp only
      rw [(hcn_eqs n hn).1, ← Real.rpow_mul (Nat.cast_nonneg n), one_div_mul_eq_div])
  let b' : ℝ := min b ((g 1 - f 1) / 2)
  have hb'_pos : 0 < b' := lt_min hb (half_pos (sub_pos.mpr (hfg 1 ⟨zero_le_one, le_rfl⟩)))
  have hb'_le_b : b' ≤ b := min_le_left _ _
  have hb'_le_gap : b' ≤ (g 1 - f 1) / 2 := min_le_right _ _
  filter_upwards [eventually_ge_atTop 1,
    mogulskii_enriched_lower_general_of_right_tail hα hc hIndep hIdent hLaw0 hInt hMean
      hRight hLeft hcn_pos hcn_top hcn_sub hCap' hf hg hfg hfx hxy hyg
      (u₁ := g 1 - 3 * b' / 4) (v₁ := g 1 - b' / 4)
      (by linarith) (by linarith) (by linarith) hε] with n hn1 hn z hz
  obtain ⟨hcn_eq, hrat_eq⟩ := hcn_eqs n hn1
  have hnz := hn z (by rwa [hcn_eq])
  rw [hrat_eq, hcn_eq] at hnz
  exact hnz.trans (ENNReal.toReal_mono (measure_ne_top P _)
    (measure_mono fun ω ⟨hterm, hstay, hcap⟩ ↦
      ⟨⟨by linarith [hterm.1, hb'_pos, hb'_le_b], by linarith [hterm.2, hb'_pos]⟩, hstay, hcap⟩))

/-- **Enriched degree-capped Mogul'skii lower bound (left Pareto tail)**:
spectrally negative counterpart of `enriched_mogulskii_lower_of_right_tail`. -/
theorem enriched_mogulskii_lower_of_left_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {υ : ℕ → Ω → ℕ} {α c βexp : ℝ}
    (hα : α ∈ Ioo 1 2) (hc : 0 < c)
    (hIndep : iIndepFun (fun j ω ↦ (X j ω, υ j ω)) P)
    (hIdent : ∀ k, IdentDistrib (fun ω ↦ (X k ω, υ k ω)) (fun ω ↦ (X 0 ω, υ 0 ω)) P P)
    (hLaw0 : HasLaw (X 0) μ P) (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 c))
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 0))
    (hCap : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α / (1 + α)) *
      (P {ω | Real.exp ((n : ℝ) ^ (1 / βexp)) < (υ 0 ω : ℝ)}).toReal) atTop (𝓝 0))
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hfg : ∀ t ∈ Icc (0 : ℝ) 1, f t < g t)
    {x y b ε : ℝ} (hfx : f 0 < x) (hxy : x ≤ y) (hyg : y < g 0) (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ∀ z ∈ Icc (x * (n : ℝ) ^ (1 / (1 + α))) (y * (n : ℝ) ^ (1 / (1 + α))),
        Real.exp ((n : ℝ) ^ (1 / (1 + α)) *
            (-stableExitRate α ((stableAttrScale α c : ℝ) ^ α) *
              (∫ s in (0 : ℝ)..1, (g s - f s) ^ (-α)) - ε)) ≤
          (P {ω | (z + ∑ i ∈ Finset.range n, X i ω) / (n : ℝ) ^ (1 / (1 + α)) ∈
              Icc (g 1 - b) (g 1) ∧
            (∀ j ≤ n, (z + ∑ i ∈ Finset.range j, X i ω) / (n : ℝ) ^ (1 / (1 + α)) ∈
              Icc (f ((j : ℝ) / (n : ℝ))) (g ((j : ℝ) / (n : ℝ)))) ∧
            (∀ j < n, (υ j ω : ℝ) ≤ Real.exp ((n : ℝ) ^ (1 / βexp)))}).toReal := by
  obtain ⟨hcn_pos, hcn_top, hcn_sub, hcn_eqs⟩ := canonicalMogScale_props hα
  have hCap' : Tendsto (fun n : ℕ ↦ (canonicalMogScale α n) ^ α *
      (P {ω | Real.exp ((n : ℝ) ^ (1 / βexp)) < (υ 0 ω : ℝ)}).toReal) atTop (𝓝 0) :=
    hCap.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
      dsimp only
      rw [(hcn_eqs n hn).1, ← Real.rpow_mul (Nat.cast_nonneg n), one_div_mul_eq_div])
  let b' : ℝ := min b ((g 1 - f 1) / 2)
  have hb'_pos : 0 < b' := lt_min hb (half_pos (sub_pos.mpr (hfg 1 ⟨zero_le_one, le_rfl⟩)))
  have hb'_le_b : b' ≤ b := min_le_left _ _
  have hb'_le_gap : b' ≤ (g 1 - f 1) / 2 := min_le_right _ _
  filter_upwards [eventually_ge_atTop 1,
    mogulskii_enriched_lower_general_of_left_tail hα hc hIndep hIdent hLaw0 hInt hMean
      hLeft hRight hcn_pos hcn_top hcn_sub hCap' hf hg hfg hfx hxy hyg
      (u₁ := g 1 - 3 * b' / 4) (v₁ := g 1 - b' / 4)
      (by linarith) (by linarith) (by linarith) hε] with n hn1 hn z hz
  obtain ⟨hcn_eq, hrat_eq⟩ := hcn_eqs n hn1
  have hnz := hn z (by rwa [hcn_eq])
  rw [hrat_eq, hcn_eq] at hnz
  exact hnz.trans (ENNReal.toReal_mono (measure_ne_top P _)
    (measure_mono fun ω ⟨hterm, hstay, hcap⟩ ↦
      ⟨⟨by linarith [hterm.1, hb'_pos, hb'_le_b], by linarith [hterm.2, hb'_pos]⟩, hstay, hcap⟩))

private lemma tendsto_mogulskii_of_exp_lower_and_log_upper {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {cn : ℕ → ℝ} {α L : ℝ} {E : ℕ → Set Ω}
    (hcn_pos : ∀ n, 0 < cn n)
    (hlow : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      Real.exp (((n : ℝ) / (cn n) ^ α) * (L - ε)) ≤ (P (E n)).toReal)
    (hup : (∀ᶠ n : ℕ in atTop, 0 < P (E n)) → ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (cn n) ^ α / (n : ℝ) * Real.log (P (E n)).toReal ≤ L + ε) :
    Tendsto (fun n : ℕ ↦ (cn n) ^ α / (n : ℝ) * Real.log (P (E n)).toReal) atTop (𝓝 L) := by
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < P (E n) := (hlow 1 one_pos).mono fun n hn ↦ by
    have htr : 0 < (P (E n)).toReal := (Real.exp_pos _).trans_le hn
    exact pos_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at htr
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hε : 0 < (L - a) / 2 := half_pos (sub_pos.mpr ha)
    filter_upwards [hlow ((L - a) / 2) hε, eventually_ge_atTop 1] with n hexp hn1
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hcnα : 0 < (cn n) ^ α := Real.rpow_pos_of_pos (hcn_pos n) α
    have hlog : ((n : ℝ) / (cn n) ^ α) * (L - (L - a) / 2) ≤ Real.log (P (E n)).toReal := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp
    have hmul := mul_le_mul_of_nonneg_left hlog (div_nonneg hcnα.le hn0.le)
    have hrew : (cn n) ^ α / (n : ℝ) * (((n : ℝ) / (cn n) ^ α) * (L - (L - a) / 2)) =
        L - (L - a) / 2 := by field_simp [hn0.ne', hcnα.ne']
    linarith
  · have hε : 0 < (b - L) / 2 := half_pos (sub_pos.mpr hb)
    exact (hup hpos ((b - L) / 2) hε).mono fun n hn ↦ by linarith

/-- **Mogul'skii small-deviation limit theorem (right Pareto tail)**:
for centered i.i.d. random variables $X_j$ in the domain of normal attraction of a spectrally
positive strictly $\alpha$-stable law ($\alpha \in (1, 2)$), any scaling sequence $c_n > 0$ with
$c_n \to \infty$ and $c_n / n^{1/\alpha} \to 0$, and continuous barriers $f < g$ on $[0, 1]$ with
$f(0) < 0 < g(0)$,
$$\lim_{n \to \infty} \frac{c_n^\alpha}{n} \log P\!\left(\forall j \le n,\;
f(j/n) \le \frac{S_j}{c_n} \le g(j/n)\right)
= -C_*(\alpha, \sigma^\alpha) \int_0^1 (g(s) - f(s))^{-\alpha}\,ds.$$ -/
theorem mogulskii_tendsto_of_right_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 0))
    {cn : ℕ → ℝ} (hcn_pos : ∀ n, 0 < cn n) (hcn_top : Tendsto cn atTop atTop)
    (hcn_sub : Tendsto (fun n : ℕ ↦ cn n / (n : ℝ) ^ (1 / α)) atTop (𝓝 0))
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hfg : ∀ t ∈ Icc (0 : ℝ) 1, f t < g t) (hf0 : f 0 < 0) (hg0 : 0 < g 0) :
    Tendsto (fun n : ℕ ↦ (cn n) ^ α / (n : ℝ) *
      Real.log (P {ω | ∀ j ≤ n,
        f ((j : ℝ) / (n : ℝ)) ≤ (∑ i ∈ Finset.range j, X i ω) / cn n ∧
          (∑ i ∈ Finset.range j, X i ω) / cn n ≤ g ((j : ℝ) / (n : ℝ))}).toReal)
      atTop (𝓝 (-stableExitRate α ((stableAttrScale α c : ℝ) ^ α) *
        ∫ s in (0 : ℝ)..1, (g s - f s) ^ (-α))) :=
  tendsto_mogulskii_of_exp_lower_and_log_upper hcn_pos
    (fun _ hε ↦ mogulskii_lower_exp_of_right_tail hα hc hIndep hLaw hInt hMean hRight hLeft
      hcn_pos hcn_top hcn_sub hf hg hfg hf0 hg0 hε)
    (fun hpos ↦ mogulskii_upper_log_of_right_tail hα hc hIndep hLaw hInt hMean hRight hLeft
      hcn_pos hcn_top hcn_sub hf hg hfg hpos)

/-- **Mogul'skii small-deviation limit theorem (left Pareto tail)**:
spectrally negative counterpart of `mogulskii_tendsto_of_right_tail`. -/
theorem mogulskii_tendsto_of_left_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 c))
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 0))
    {cn : ℕ → ℝ} (hcn_pos : ∀ n, 0 < cn n) (hcn_top : Tendsto cn atTop atTop)
    (hcn_sub : Tendsto (fun n : ℕ ↦ cn n / (n : ℝ) ^ (1 / α)) atTop (𝓝 0))
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hfg : ∀ t ∈ Icc (0 : ℝ) 1, f t < g t) (hf0 : f 0 < 0) (hg0 : 0 < g 0) :
    Tendsto (fun n : ℕ ↦ (cn n) ^ α / (n : ℝ) *
      Real.log (P {ω | ∀ j ≤ n,
        f ((j : ℝ) / (n : ℝ)) ≤ (∑ i ∈ Finset.range j, X i ω) / cn n ∧
          (∑ i ∈ Finset.range j, X i ω) / cn n ≤ g ((j : ℝ) / (n : ℝ))}).toReal)
      atTop (𝓝 (-stableExitRate α ((stableAttrScale α c : ℝ) ^ α) *
        ∫ s in (0 : ℝ)..1, (g s - f s) ^ (-α))) :=
  tendsto_mogulskii_of_exp_lower_and_log_upper hcn_pos
    (fun _ hε ↦ mogulskii_lower_exp_of_left_tail hα hc hIndep hLaw hInt hMean hLeft hRight
      hcn_pos hcn_top hcn_sub hf hg hfg hf0 hg0 hε)
    (fun hpos ↦ mogulskii_upper_log_of_left_tail hα hc hIndep hLaw hInt hMean hLeft hRight
      hcn_pos hcn_top hcn_sub hf hg hfg hpos)

/-- **Non-vacuity witness on `[Nontrivial]` product space `ℕ → ℝ × ℕ`**: for every
$\alpha \in (1, 2)$, i.i.d. coordinate pairs with `(centeredParetoMeasure α).prod (Measure.dirac 1)`
law satisfy all hypotheses of `enriched_mogulskii_lower_of_right_tail`. -/
theorem exists_mogulskii_enriched_lower_centeredPareto {α : ℝ} (hα : α ∈ Ioo 1 2) :
    Nontrivial (ℕ → ℝ × ℕ) ∧
      ∃ (P : Measure (ℕ → ℝ × ℕ)) (_ : IsProbabilityMeasure P)
        (X : ℕ → (ℕ → ℝ × ℕ) → ℝ) (υ : ℕ → (ℕ → ℝ × ℕ) → ℕ),
        iIndepFun (fun j ω ↦ (X j ω, υ j ω)) P ∧
        (∀ k, IdentDistrib (fun ω ↦ (X k ω, υ k ω)) (fun ω ↦ (X 0 ω, υ 0 ω)) P P) ∧
        HasLaw (X 0) (centeredParetoMeasure α) P ∧
        (∀ᶠ n : ℕ in atTop, ∀ z ∈ Icc (-(1 / 2 : ℝ) * (n : ℝ) ^ (1 / (1 + α)))
            ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / (1 + α))),
          Real.exp ((n : ℝ) ^ (1 / (1 + α)) *
              (-stableExitRate α ((stableAttrScale α 1 : ℝ) ^ α) *
                (∫ _s in (0 : ℝ)..1, (2 : ℝ) ^ (-α)) - 1)) ≤
            (P {ω | (z + ∑ i ∈ Finset.range n, X i ω) / (n : ℝ) ^ (1 / (1 + α)) ∈ Icc 0 1 ∧
              (∀ j ≤ n, (z + ∑ i ∈ Finset.range j, X i ω) / (n : ℝ) ^ (1 / (1 + α)) ∈
                Icc (-1 : ℝ) 1) ∧
              (∀ j < n, (υ j ω : ℝ) ≤ Real.exp ((n : ℝ) ^ (1 / (4 : ℝ))))}).toReal) := by
  have _ := isProbabilityMeasure_centeredParetoMeasure hα.1
  let ν : Measure (ℝ × ℕ) := (centeredParetoMeasure α).prod (Measure.dirac 1)
  let P : Measure (ℕ → ℝ × ℕ) := Measure.infinitePi fun _ : ℕ ↦ ν
  let X (k : ℕ) (ω : ℕ → ℝ × ℕ) : ℝ := (ω k).1
  let υ (k : ℕ) (ω : ℕ → ℝ × ℕ) : ℕ := (ω k).2
  have hIndep : iIndepFun (fun j ω ↦ (X j ω, υ j ω)) P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ ν
  have hIdent (k : ℕ) :
      IdentDistrib (fun ω ↦ (X k ω, υ k ω)) (fun ω ↦ (X 0 ω, υ 0 ω)) P P :=
    ⟨(measurable_pi_apply k).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ ν) k).trans
        (Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ ν) 0).symm⟩
  have hLaw0 : HasLaw (X 0) (centeredParetoMeasure α) P := by
    refine ⟨(measurable_fst.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    change P.map (Prod.fst ∘ fun ω : ℕ → ℝ × ℕ ↦ ω 0) = centeredParetoMeasure α
    rw [← Measure.map_map measurable_fst (measurable_pi_apply 0),
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ ν) 0, Measure.map_fst_prod,
      measure_univ, one_smul]
  have hCap : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α / (1 + α)) *
      (P {ω | Real.exp ((n : ℝ) ^ (1 / (4 : ℝ))) < (υ 0 ω : ℝ)}).toReal) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp ((n : ℝ) ^ (1 / (4 : ℝ))) :=
      Real.one_le_exp (by positivity)
    have hm_s : MeasurableSet {k : ℕ | Real.exp ((n : ℝ) ^ (1 / (4 : ℝ))) < (k : ℝ)} :=
      MeasurableSet.of_discrete
    have hm_u0 : Measurable (υ 0) := measurable_snd.comp (measurable_pi_apply 0)
    have hmap_u : P.map (υ 0) = Measure.dirac 1 := by
      change P.map (Prod.snd ∘ fun ω : ℕ → ℝ × ℕ ↦ ω 0) = Measure.dirac 1
      rw [← Measure.map_map measurable_snd (measurable_pi_apply 0),
        Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ ν) 0, Measure.map_snd_prod,
        measure_univ, one_smul]
    have hP0 : P {ω | Real.exp ((n : ℝ) ^ (1 / (4 : ℝ))) < (υ 0 ω : ℝ)} = 0 := by
      rw [show {ω : ℕ → ℝ × ℕ | Real.exp ((n : ℝ) ^ (1 / (4 : ℝ))) < (υ 0 ω : ℝ)} =
            υ 0 ⁻¹' {k : ℕ | Real.exp ((n : ℝ) ^ (1 / (4 : ℝ))) < (k : ℝ)} from rfl,
        ← Measure.map_apply hm_u0 hm_s, hmap_u, Measure.dirac_apply' 1 hm_s, indicator_of_notMem]
      simp only [mem_ofPred_eq, Nat.cast_one, not_lt]; exact hexp_ge1
    dsimp only; rw [hP0]; simp
  refine ⟨inferInstance, P, inferInstance, X, υ, hIndep, hIdent, hLaw0, ?_⟩
  have hev := enriched_mogulskii_lower_of_right_tail hα zero_lt_one hIndep hIdent hLaw0
    (integrable_id_centeredParetoMeasure hα.1) (integral_id_centeredParetoMeasure hα.1)
    (tendsto_rpow_mul_centeredParetoMeasure_Ici hα.1)
    (tendsto_rpow_mul_centeredParetoMeasure_Iic_neg hα.1) hCap
    (f := fun _ ↦ -1) (g := fun _ ↦ 1) continuousOn_const continuousOn_const
    (fun _ _ ↦ by norm_num) (x := -(1 / 2)) (y := 1 / 2) (b := 1) (ε := 1)
    (by norm_num) (by norm_num) (by norm_num) one_pos one_pos
  simpa only [sub_neg_eq_add, show (1 : ℝ) + 1 = 2 by norm_num, sub_self] using hev

end CorollariesAndWitness

end ProbabilityTheory
