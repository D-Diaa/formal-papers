/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.BistableTravelingWave.Basic
public import PaperLib.Analysis.PDE.SemilinearHeat.Bridges

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Parabolic Barriers and Comparison for 1D Bistable Semilinear Heat Equations

This module establishes traveling-wave derivative decay bounds, time-shift invariance and
classical subsolution/supersolution comparison for `TauCeti.PDE.IsGlobalDuhamelSolution`, and the
Fife--McLeod traveling-wave subsolution and supersolution barriers for one-dimensional bistable
semilinear heat equations
$$\partial_t u - \partial_{xx} u = f(u) - m(t, x)\, u$$
on $[0, \infty) \times \mathbb{R}$, parametrized by a monotone unit-interval traveling wave
`(c, U)`. All declarations live in `TauCeti.PDE`.

## Main declarations

* `tendsto_deriv_atBot_zero_of_isUnitIntervalTravelingWave`,
  `tendsto_deriv_atTop_zero_of_isUnitIntervalTravelingWave`,
  `exists_bound_deriv_of_isUnitIntervalTravelingWave`,
  `exists_pos_lower_bound_deriv_of_mem_Icc`: derivative decay and uniform bounds for unit-interval
  bistable traveling waves.
* `IsGlobalDuhamelSolution.timeShift`, `IsGlobalDuhamelSolution.congr_rhs`: structural closure
  properties of global mild (Duhamel) solutions.
* `le_of_classical_subsolution_isGlobalDuhamelSolution`,
  `le_of_classical_supersolution_isGlobalDuhamelSolution`: comparison between global classical
  subsolutions or supersolutions and global Duhamel solutions.
* `waveSubsol`, `waveSupersol`, `exists_bistable_barrier_constants`, `waveSubsol_regularity`,
  `waveSubsol_pde_ineq`, `waveSupersol_pde_ineq`,
  `waveSubsol_le_of_harvest_isGlobalDuhamelSolution`, `waveSubsol_le_autonomous`,
  `le_waveSupersol_autonomous`: Fife--McLeod traveling-wave subsolutions and supersolutions with
  optional speed shift and small harvesting perturbation.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Real Set Filter Topology ODE
open scoped NNReal Convolution Interval

/-! ### Section 1: Traveling-Wave Derivative Decay and Bounds -/

section WaveProfileBounds

private lemma exists_seq_deriv_tendsto_zero_atBot {U : ℝ → ℝ} {L : ℝ}
    (hU : Differentiable ℝ U) (hlim : Tendsto U atBot (𝓝 L)) :
    ∃ ξ : ℕ → ℝ, Tendsto ξ atTop atBot ∧ Tendsto (fun n ↦ deriv U (ξ n)) atTop (𝓝 0) := by
  have hseq : ∀ n : ℕ, ∃ ξ ∈ Ioo (-((n : ℝ) + 1)) (-(n : ℝ)),
      deriv U ξ = U (-(n : ℝ)) - U (-((n : ℝ) + 1)) := fun n ↦ by
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope U (by linarith : -((n : ℝ) + 1) < -(n : ℝ))
      hU.continuous.continuousOn hU.differentiableOn
    exact ⟨ξ, hξ, by simpa [show -(n : ℝ) - -((n : ℝ) + 1) = 1 by ring] using hslope⟩
  choose ξ hξ_mem hξ_d using hseq
  have hneg : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hneg1 : Tendsto (fun n : ℕ ↦ -((n : ℝ) + 1)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine ⟨ξ, tendsto_atBot_mono (fun n ↦ (hξ_mem n).2.le) hneg, ?_⟩
  simpa using ((hlim.comp hneg).sub (hlim.comp hneg1)).congr fun n ↦ (hξ_d n).symm

private lemma exists_seq_deriv_tendsto_zero_atTop {U : ℝ → ℝ} {L : ℝ}
    (hU : Differentiable ℝ U) (hlim : Tendsto U atTop (𝓝 L)) :
    ∃ ζ : ℕ → ℝ, Tendsto ζ atTop atTop ∧ Tendsto (fun n ↦ deriv U (ζ n)) atTop (𝓝 0) := by
  have hseq : ∀ n : ℕ, ∃ ζ ∈ Ioo (n : ℝ) ((n : ℝ) + 1),
      deriv U ζ = U ((n : ℝ) + 1) - U (n : ℝ) := fun n ↦ by
    obtain ⟨ζ, hζ, hslope⟩ := exists_deriv_eq_slope U (by linarith : (n : ℝ) < (n : ℝ) + 1)
      hU.continuous.continuousOn hU.differentiableOn
    exact ⟨ζ, hζ, by simpa [show (n : ℝ) + 1 - (n : ℝ) = 1 by ring] using hslope⟩
  choose ζ hζ_mem hζ_d using hseq
  have hpos : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpos1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    hpos.atTop_add tendsto_const_nhds
  refine ⟨ζ, tendsto_atTop_mono (fun n ↦ (hζ_mem n).1.le) hpos, ?_⟩
  simpa using ((hlim.comp hpos1).sub (hlim.comp hpos)).congr fun n ↦ (hζ_d n).symm

private lemma tendsto_atBot_of_monotone_of_subseq {g : ℝ → ℝ} {ξ : ℕ → ℝ} {L : ℝ}
    (hmono : Monotone g) (hξ : Tendsto ξ atTop atBot) (hlim : Tendsto (g ∘ ξ) atTop (𝓝 L)) :
    Tendsto g atBot (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine Filter.eventually_atBot.mpr ⟨ξ N, fun s hs ↦ ?_⟩
  obtain ⟨n, hnN, hns⟩ := ((eventually_ge_atTop N).and (hξ.eventually (Iic_mem_atBot s))).exists
  have h1 := abs_lt.mp (by simpa [Real.dist_eq] using hN N le_rfl)
  have h2 := abs_lt.mp (by simpa [Real.dist_eq] using hN n hnN)
  have hg1 : g (ξ n) ≤ g s := hmono hns
  have hg2 : g s ≤ g (ξ N) := hmono hs
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_atTop_of_monotone_of_subseq {g : ℝ → ℝ} {ζ : ℕ → ℝ} {L : ℝ}
    (hmono : Monotone g) (hζ : Tendsto ζ atTop atTop) (hlim : Tendsto (g ∘ ζ) atTop (𝓝 L)) :
    Tendsto g atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine Filter.eventually_atTop.mpr ⟨ζ N, fun s hs ↦ ?_⟩
  obtain ⟨n, hnN, hns⟩ := ((eventually_ge_atTop N).and (hζ.eventually (Ici_mem_atTop s))).exists
  have h1 := abs_lt.mp (by simpa [Real.dist_eq] using hN N le_rfl)
  have h2 := abs_lt.mp (by simpa [Real.dist_eq] using hN n hnN)
  have hg1 : g (ζ N) ≤ g s := hmono hs
  have hg2 : g s ≤ g (ζ n) := hmono hns
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma energy_monotone_or_antitone {f U : ℝ → ℝ} {c : ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hU : IsUnitIntervalTravelingWave f c U) :
    Monotone (fun s ↦ dampedMechanicalEnergy f (U s) (deriv U s)) ∨
      Antitone (fun s ↦ dampedMechanicalEnergy f (U s) (deriv U s)) := by
  rcases le_total c 0 with hc | hc
  · left; intro s₁ s₂ hle
    have hsub := dampedMechanicalEnergy_sub_eq_of_continuousOn hf hU.1 hU.2.1 s₁ s₂
    have hpos : 0 ≤ ∫ s in s₁..s₂, (deriv U s) ^ 2 :=
      intervalIntegral.integral_nonneg hle (fun _ _ ↦ sq_nonneg _)
    nlinarith
  · right; intro s₁ s₂ hle
    have hsub := dampedMechanicalEnergy_sub_eq_of_continuousOn hf hU.1 hU.2.1 s₁ s₂
    have hpos : 0 ≤ ∫ s in s₁..s₂, (deriv U s) ^ 2 :=
      intervalIntegral.integral_nonneg hle (fun _ _ ↦ sq_nonneg _)
    nlinarith

/-- For any unit-interval traveling wave `(c, U)` of a nonlinearity `f` continuous on `[0, 1]`,
its derivative vanishes at `-∞`: `U'(s) → 0` as `s → -∞`. -/
theorem tendsto_deriv_atBot_zero_of_isUnitIntervalTravelingWave {f U : ℝ → ℝ} {c : ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hU : IsUnitIntervalTravelingWave f c U) :
    Tendsto (deriv U) atBot (𝓝 0) := by
  obtain ⟨ξ, hξ_bot, hξ_d⟩ := exists_seq_deriv_tendsto_zero_atBot hU.1.differentiable hU.2.2.1
  have hF_lim : Tendsto (fun s ↦ dampedPotential f (U s)) atBot (𝓝 0) := by
    have hFc := (continuousOn_dampedPotential hf 0 (left_mem_Icc.mpr zero_le_one)).tendsto
    simpa [dampedPotential_zero, Function.comp_def] using hFc.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hU.2.2.1
        (.of_forall fun s ↦ ⟨(hU.2.1 s).1.le, (hU.2.1 s).2.le⟩))
  have hE_sub : Tendsto (fun n ↦ dampedMechanicalEnergy f (U (ξ n)) (deriv U (ξ n)))
      atTop (𝓝 0) := by
    simpa [dampedMechanicalEnergy_def] using ((hξ_d.pow 2).div_const 2).add (hF_lim.comp hξ_bot)
  have hE_lim : Tendsto (fun s ↦ dampedMechanicalEnergy f (U s) (deriv U s)) atBot (𝓝 0) := by
    rcases energy_monotone_or_antitone hf hU with hm | ha
    · exact tendsto_atBot_of_monotone_of_subseq hm hξ_bot hE_sub
    · have hneg := tendsto_atBot_of_monotone_of_subseq ha.neg hξ_bot hE_sub.neg
      simpa only [neg_neg, neg_zero] using hneg.neg
  have hsq : Tendsto (fun s ↦ (deriv U s) ^ 2) atBot (𝓝 0) := by
    have h := (hE_lim.sub hF_lim).const_mul 2
    simpa [dampedMechanicalEnergy_def] using h.congr fun s ↦ by
      rw [dampedMechanicalEnergy_def]; ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have habs : Tendsto (fun s ↦ √((deriv U s) ^ 2)) atBot (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsq
  exact habs.congr fun s ↦ by rw [Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

/-- For any unit-interval traveling wave `(c, U)` of a nonlinearity `f` continuous on `[0, 1]`,
its derivative vanishes at `+∞`: `U'(s) → 0` as `s → +∞`. -/
theorem tendsto_deriv_atTop_zero_of_isUnitIntervalTravelingWave {f U : ℝ → ℝ} {c : ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hU : IsUnitIntervalTravelingWave f c U) :
    Tendsto (deriv U) atTop (𝓝 0) := by
  obtain ⟨ζ, hζ_top, hζ_d⟩ := exists_seq_deriv_tendsto_zero_atTop hU.1.differentiable hU.2.2.2
  have hF_lim : Tendsto (fun s ↦ dampedPotential f (U s)) atTop (𝓝 (dampedPotential f 1)) :=
    ((continuousOn_dampedPotential hf 1 (right_mem_Icc.mpr zero_le_one)).tendsto).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hU.2.2.2
        (.of_forall fun s ↦ ⟨(hU.2.1 s).1.le, (hU.2.1 s).2.le⟩))
  have hE_sub : Tendsto (fun n ↦ dampedMechanicalEnergy f (U (ζ n)) (deriv U (ζ n)))
      atTop (𝓝 (dampedPotential f 1)) := by
    simpa [dampedMechanicalEnergy_def] using ((hζ_d.pow 2).div_const 2).add (hF_lim.comp hζ_top)
  have hE_lim : Tendsto (fun s ↦ dampedMechanicalEnergy f (U s) (deriv U s))
      atTop (𝓝 (dampedPotential f 1)) := by
    rcases energy_monotone_or_antitone hf hU with hm | ha
    · exact tendsto_atTop_of_monotone_of_subseq hm hζ_top hE_sub
    · have hneg := tendsto_atTop_of_monotone_of_subseq ha.neg hζ_top hE_sub.neg
      simpa only [neg_neg] using hneg.neg
  have hsq : Tendsto (fun s ↦ (deriv U s) ^ 2) atTop (𝓝 0) := by
    have h := (hE_lim.sub hF_lim).const_mul 2
    simpa [dampedMechanicalEnergy_def] using h.congr fun s ↦ by
      rw [dampedMechanicalEnergy_def]; ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have habs : Tendsto (fun s ↦ √((deriv U s) ^ 2)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsq
  exact habs.congr fun s ↦ by rw [Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

/-- Every unit-interval traveling wave of a nonlinearity continuous on `[0, 1]` has uniformly
bounded first derivative on `ℝ`. -/
theorem exists_bound_deriv_of_isUnitIntervalTravelingWave {f U : ℝ → ℝ} {c : ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hU : IsUnitIntervalTravelingWave f c U) :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℝ, |deriv U s| ≤ M := by
  obtain ⟨A, hA⟩ := Filter.eventually_atBot.mp
    ((tendsto_deriv_atBot_zero_of_isUnitIntervalTravelingWave hf hU).eventually
      (Metric.ball_mem_nhds 0 one_pos))
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp
    ((tendsto_deriv_atTop_zero_of_isUnitIntervalTravelingWave hf hU).eventually
      (Metric.ball_mem_nhds 0 one_pos))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := min A B) (b := max A B)).exists_bound_of_continuousOn
    hU.1.continuous_deriv.continuousOn
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun s ↦ ?_⟩
  by_cases hsA : s ≤ A
  · exact (by simpa [Real.dist_eq] using hA s hsA : |deriv U s| < 1).le.trans (le_max_right _ _)
  · by_cases hsB : B ≤ s
    · exact (by simpa [Real.dist_eq] using hB s hsB : |deriv U s| < 1).le.trans (le_max_right _ _)
    · have hmem : s ∈ Icc (min A B) (max A B) :=
        ⟨(min_le_left A B).trans (le_of_not_ge hsA), (le_of_not_ge hsB).trans (le_max_right A B)⟩
      exact (by simpa [Real.norm_eq_abs] using hC s hmem : |deriv U s| ≤ C).trans (le_max_left _ _)

/-- For a strictly increasing unit-interval traveling wave (`∀ s, 0 < deriv U s`) and any `δ > 0`,
`deriv U` has a strictly positive lower bound on the transition layer `{s | U s ∈ [δ, 1 - δ]}`. -/
theorem exists_pos_lower_bound_deriv_of_mem_Icc {f U : ℝ → ℝ} {c δ : ℝ}
    (hU : IsUnitIntervalTravelingWave f c U) (hU_pos : ∀ s : ℝ, 0 < deriv U s)
    (hδ0 : 0 < δ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ s : ℝ, U s ∈ Icc δ (1 - δ) → κ ≤ deriv U s := by
  obtain ⟨s₁, hs₁⟩ := Filter.eventually_atBot.mp
    (hU.2.2.1.eventually (Iio_mem_nhds hδ0))
  obtain ⟨s₂, hs₂⟩ := Filter.eventually_atTop.mp
    (hU.2.2.2.eventually (Ioi_mem_nhds (by linarith : 1 - δ < 1)))
  have hne : (Icc (min s₁ s₂) (max s₁ s₂)).Nonempty := ⟨s₁, min_le_left _ _, le_max_left _ _⟩
  obtain ⟨s₀, _, hs₀_min⟩ := isCompact_Icc.exists_isMinOn hne hU.1.continuous_deriv.continuousOn
  refine ⟨deriv U s₀, hU_pos s₀, fun s hs ↦ hs₀_min ⟨?_, ?_⟩⟩
  · by_contra hlt
    have h1 : s ≤ s₁ := (le_of_not_ge hlt).trans (min_le_left _ _)
    linarith [hs.1, hs₁ s h1]
  · by_contra hlt
    have h2 : s₂ ≤ s := (le_max_right _ _).trans (le_of_not_ge hlt)
    linarith [hs.2, hs₂ s h2]

end WaveProfileBounds

/-! ### Section 2: Time-Shift Invariance and Classical Subsolution/Supersolution Comparison -/

section DuhamelComparison

private lemma abs_heatCauchyPotential_le' {g : ℝ → ℝ} {M : ℝ} (hM : ∀ y, |g y| ≤ M) (t x : ℝ) :
    |TauCeti.heatCauchyPotential g t x| ≤ M :=
  (TauCeti.norm_heatCauchyPotential_le (E := ℝ) (F := ℝ) hM t x :)

private lemma heatDuhamelPotential_eq_integral_heatCauchyPotential' {f : ℝ → ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (x : ℝ) :
    TauCeti.heatDuhamelPotential f t x =
      ∫ s in (0 : ℝ)..t, TauCeti.heatCauchyPotential (f s) (t - s) x := by
  rw [TauCeti.heatDuhamelPotential_def]
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [uIoc_of_le ht, ← restrict_Ioo_eq_restrict_Ioc]
  exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
    (TauCeti.heatCauchyPotential_eq_convolution (f s) (sub_pos.mpr hs.2) x).symm

private lemma integrable_heatKernel_one_mul_of_bdd' {g : ℝ → ℝ} {M : ℝ}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ᵐ y, |g y| ≤ M) (t x : ℝ) :
    Integrable (fun y : ℝ ↦ TauCeti.heatKernel 1 y * g (x - √t * y)) volume := by
  by_cases ht : √t = 0
  · simpa only [ht, zero_mul, sub_zero] using
      (TauCeti.integrable_heatKernel (E := ℝ) one_pos).mul_const (g x)
  · have hmap : QuasiMeasurePreserving (fun y : ℝ ↦ x - √t * y) volume volume :=
      (quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure ℝ) x).comp
        (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) ht)
    refine ((TauCeti.integrable_heatKernel (E := ℝ) one_pos).mul_const M).mono'
      (((TauCeti.contDiff_heatKernel (E := ℝ) (k := 0) 1).continuous.aestronglyMeasurable).mul
        (hg.comp_quasiMeasurePreserving hmap)) (hmap.ae hM |>.mono fun y hy ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos one_pos y).le]
    exact mul_le_mul_of_nonneg_left hy (TauCeti.heatKernel_pos one_pos y).le

private lemma heatCauchyPotential_add_ae' {g₁ g₂ : ℝ → ℝ} {M₁ M₂ : ℝ}
    (hg₁ : AEStronglyMeasurable g₁ volume) (hM₁ : ∀ᵐ y, |g₁ y| ≤ M₁)
    (hg₂ : AEStronglyMeasurable g₂ volume) (hM₂ : ∀ᵐ y, |g₂ y| ≤ M₂) (t x : ℝ) :
    TauCeti.heatCauchyPotential (fun y ↦ g₁ y + g₂ y) t x =
      TauCeti.heatCauchyPotential g₁ t x + TauCeti.heatCauchyPotential g₂ t x := by
  simp only [TauCeti.heatCauchyPotential_def, smul_eq_mul, mul_add]
  exact integral_add (integrable_heatKernel_one_mul_of_bdd' hg₁ hM₁ t x)
    (integrable_heatKernel_one_mul_of_bdd' hg₂ hM₂ t x)

private lemma stronglyMeasurable_heatCauchyPotential_uncurry' {u₀ : ℝ → ℝ}
    (hu₀_m : StronglyMeasurable u₀) :
    StronglyMeasurable (fun p : ℝ × ℝ ↦ TauCeti.heatCauchyPotential u₀ p.1 p.2) :=
  (show (fun p : ℝ × ℝ ↦ TauCeti.heatCauchyPotential u₀ p.1 p.2) =
    fun p ↦ ∫ y : ℝ, TauCeti.heatKernel 1 y * u₀ (p.2 - √p.1 * y) from
    funext fun p ↦ TauCeti.heatCauchyPotential_def u₀ p.1 p.2) ▸
  ((((TauCeti.contDiff_heatKernel (E := ℝ) (k := 0) 1).continuous.stronglyMeasurable
    ).comp_measurable measurable_snd).mul (hu₀_m.comp_measurable (measurable_fst.snd.sub
      ((Real.continuous_sqrt.measurable.comp measurable_fst.fst).mul measurable_snd)))
  ).integral_prod_right' (ν := volume)

private lemma intervalIntegrable_heatCauchyPotential' {g : ℝ → ℝ → ℝ} {a b t T M : ℝ}
    (hg_m : StronglyMeasurable (Function.uncurry g))
    (hg_b : ∀ s ∈ Icc 0 T, ∀ y, |g s y| ≤ M)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t) (htT : t ≤ T) (x : ℝ) :
    IntervalIntegrable (fun s ↦ TauCeti.heatCauchyPotential (g s) (t - s) x) volume a b := by
  rcases (ha.trans (hab.trans hbt)).eq_or_lt with h0 | ht_pos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    rw [ha0, hb0]
  have hi := TauCeti.intervalIntegrable_heatKernel_convolution (E := ℝ) (F := ℝ) (M := M) hg_m
    ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs ↦ ae_of_all _ fun y ↦ by
      simpa [Real.norm_eq_abs] using hg_b s ⟨hs.1.le, hs.2.le.trans htT⟩ y)) ht_pos x
  have hi' : IntervalIntegrable (fun s ↦ TauCeti.heatCauchyPotential (g s) (t - s) x)
      volume 0 t := by
    refine ⟨hi.1.congr ?_, by rw [Ioc_eq_empty (not_lt.mpr ht_pos.le)]; exact integrableOn_empty⟩
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
      (TauCeti.heatCauchyPotential_eq_convolution (g s) (sub_pos.mpr hs.2) x).symm
  exact hi'.mono_set (by rw [uIcc_of_le hab, uIcc_of_le ht_pos.le]; exact Icc_subset_Icc ha hbt)

/-- **Time-shift invariance** of global mild (Duhamel) solutions: if `u` solves
`∂_t u - ∂_{xx} u = F(t, x, u)` with initial datum `u₀`, then for any `t₀ ≥ 0`,
`(t, x) ↦ u (t₀ + t) x` is a global Duhamel solution of
`∂_t v - ∂_{xx} v = F(t₀ + t, x, v)` with initial datum `u t₀`. -/
theorem IsGlobalDuhamelSolution.timeShift {F : ℝ → ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsGlobalDuhamelSolution F u₀ u) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    IsGlobalDuhamelSolution (fun t x z ↦ F (t₀ + t) x z) (u t₀) (fun t x ↦ u (t₀ + t) x) := by
  have hshift_m : Measurable (fun p : ℝ × ℝ ↦ (t₀ + p.1, p.2)) :=
    (measurable_const.add measurable_fst).prodMk measurable_snd
  refine ⟨hu.1.comp_measurable hshift_m, fun T hT ↦ ?_, hu.2.2.1.comp_measurable hshift_m,
    fun T hT ↦ ?_, fun t ht x ↦ ?_⟩
  · obtain ⟨M, hM⟩ := hu.2.1 (t₀ + T) (by linarith)
    exact ⟨M, fun s hs y ↦ hM (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ y⟩
  · obtain ⟨M, hM⟩ := hu.2.2.2.1 (t₀ + T) (by linarith)
    exact ⟨M, fun s hs y ↦ hM (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ y⟩
  · dsimp only
    set g : ℝ → ℝ → ℝ := fun s y ↦ F s y (u s y)
    obtain ⟨M₀, hM₀⟩ := hu.bdd_initial
    obtain ⟨Mg, hMg⟩ := hu.2.2.2.1 (t₀ + t + 1) (by linarith)
    have hS0_sm : StronglyMeasurable (TauCeti.heatCauchyPotential u₀ t₀) :=
      (stronglyMeasurable_heatCauchyPotential_uncurry'
        hu.stronglyMeasurable_initial).comp_measurable measurable_prodMk_left
    have hu_t0_sm : StronglyMeasurable (u t₀) := hu.1.comp_measurable measurable_prodMk_left
    have hD_sm : StronglyMeasurable (TauCeti.heatDuhamelPotential g t₀) :=
      (show TauCeti.heatDuhamelPotential g t₀ = fun y ↦ u t₀ y - TauCeti.heatCauchyPotential u₀ t₀ y
        from funext fun y ↦ by linarith [hu.2.2.2.2 t₀ ht₀ y]) ▸ hu_t0_sm.sub hS0_sm
    have hD_b : ∀ y, |TauCeti.heatDuhamelPotential g t₀ y| ≤ max Mg 0 * t₀ := fun y ↦
      TauCeti.norm_heatDuhamelPotential_le (f := g) (M := max Mg 0) ht₀
        ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs ↦ ae_of_all _ fun z ↦
          (hMg s ⟨hs.1.le, by linarith [hs.2]⟩ z).trans (le_max_left _ _))) y
    have hSu : TauCeti.heatCauchyPotential (u t₀) t x =
        TauCeti.heatCauchyPotential u₀ (t₀ + t) x +
          ∫ s in (0 : ℝ)..t₀, TauCeti.heatCauchyPotential (g s) (t₀ + t - s) x := by
      have h1 := heatCauchyPotential_semigroup hu.stronglyMeasurable_initial.aestronglyMeasurable
        (ae_of_all _ hM₀) ht ht₀ x
      rw [add_comm t t₀] at h1
      have h2 := heatCauchyPotential_heatDuhamelPotential (h := g) (M := Mg) hu.2.2.1
        (fun r hr y ↦ hMg r ⟨hr.1, by linarith [hr.2]⟩ y) ht₀ (by linarith : t₀ ≤ t₀ + t) x
      rw [add_sub_cancel_left] at h2
      rw [show u t₀ = fun y ↦ TauCeti.heatCauchyPotential u₀ t₀ y +
            TauCeti.heatDuhamelPotential g t₀ y from funext fun y ↦ hu.2.2.2.2 t₀ ht₀ y,
        heatCauchyPotential_add_ae' hS0_sm.aestronglyMeasurable
          (ae_of_all _ (abs_heatCauchyPotential_le' hM₀ t₀)) hD_sm.aestronglyMeasurable
          (ae_of_all _ hD_b), h1, h2]
    have hD_tail : TauCeti.heatDuhamelPotential (fun s y ↦ g (t₀ + s) y) t x =
        ∫ s in t₀..(t₀ + t), TauCeti.heatCauchyPotential (g s) (t₀ + t - s) x := by
      rw [heatDuhamelPotential_eq_integral_heatCauchyPotential' ht x]
      have hc := intervalIntegral.integral_comp_add_left
        (f := fun s ↦ TauCeti.heatCauchyPotential (g s) (t₀ + t - s) x) (a := (0 : ℝ)) (b := t) t₀
      rw [add_zero] at hc
      rw [← hc]
      exact intervalIntegral.integral_congr fun s _ ↦ by congr 1; ring
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_heatCauchyPotential' (t := t₀ + t) (T := t₀ + t + 1) hu.2.2.1 hMg le_rfl
        ht₀ (by linarith) (by linarith) x)
      (intervalIntegrable_heatCauchyPotential' (t := t₀ + t) (T := t₀ + t + 1) hu.2.2.1 hMg ht₀
        (by linarith) le_rfl (by linarith) x)
    rw [hu.2.2.2.2 (t₀ + t) (by linarith) x,
      heatDuhamelPotential_eq_integral_heatCauchyPotential' (by linarith) x,
      hSu, hD_tail, add_assoc, hsplit]

/-- Transfer a global Duhamel solution across reactions agreeing along the trajectory on
`[0, ∞) × ℝ`, provided the new forcing is jointly strongly measurable. -/
theorem IsGlobalDuhamelSolution.congr_rhs {F₁ F₂ : ℝ → ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsGlobalDuhamelSolution F₁ u₀ u)
    (hF₂_m : StronglyMeasurable (Function.uncurry fun s y ↦ F₂ s y (u s y)))
    (heq : ∀ t ≥ 0, ∀ x : ℝ, F₁ t x (u t x) = F₂ t x (u t x)) :
    IsGlobalDuhamelSolution F₂ u₀ u := by
  refine ⟨hu.1, hu.2.1, hF₂_m, fun T hT ↦ ?_, fun t ht x ↦ ?_⟩
  · obtain ⟨M, hM⟩ := hu.2.2.2.1 T hT
    exact ⟨M, fun s hs y ↦ by rw [← heq s hs.1 y]; exact hM s hs y⟩
  · rw [hu.2.2.2.2 t ht x]
    congr 1
    rw [TauCeti.heatDuhamelPotential_def, TauCeti.heatDuhamelPotential_def]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht] at hs
      congr 1; ext y; exact heq s hs.1 y

/-- **Classical-subsolution comparison against a global Duhamel solution.** If `w` is a globally
continuous, slab-bounded classical function with locally-in-time bounded `∂_t w`, jointly strongly
measurable slab-bounded residual `G(t, x) = ∂_t w - ∂_{xx} w` satisfying
`G(t, x) ≤ F(t, x, w(t, x))` for `t > 0`, and `u` is a global Duhamel solution of
`∂_t u - ∂_{xx} u = F(t, x, u)` with `w(0, x) ≤ u₀(x)` and a one-sided Lipschitz bound along
`(w, u)`, then `w(t, x) ≤ u(t, x)` for all `t ≥ 0` and `x ∈ ℝ`. -/
theorem le_of_classical_subsolution_isGlobalDuhamelSolution {F : ℝ → ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    {w u : ℝ → ℝ → ℝ}
    (hw_cont : ContinuousOn (Function.uncurry w) (Ici 0 ×ˢ univ))
    (hw_m : StronglyMeasurable (Function.uncurry w))
    (hw_bdd : ∀ T > 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x : ℝ, |w t x| ≤ M)
    (hw_reg : ∀ t > 0, ∀ x : ℝ, DifferentiableAt ℝ (fun s ↦ w s x) t ∧ ContDiffAt ℝ 2 (w t) x)
    (hw_dt_bdd : ∀ a b : ℝ, 0 < a → a ≤ b →
      ∃ M : ℝ, ∀ s ∈ Icc a b, ∀ y : ℝ, |deriv (fun r ↦ w r y) s| ≤ M)
    (hG_m : StronglyMeasurable
      (Function.uncurry fun t x ↦ deriv (fun s ↦ w s x) t - deriv (deriv (w t)) x))
    (hG_bdd : ∀ T > 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      |deriv (fun s ↦ w s x) t - deriv (deriv (w t)) x| ≤ M)
    (hsub : ∀ t > 0, ∀ x : ℝ, deriv (fun s ↦ w s x) t - deriv (deriv (w t)) x ≤ F t x (w t x))
    (hu : IsGlobalDuhamelSolution F u₀ u) (hinit : ∀ x : ℝ, w 0 x ≤ u₀ x)
    (hLip : ∀ T > 0, ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Ioo 0 T, ∀ x : ℝ, F t x (w t x) - F t x (u t x) ≤ L * |w t x - u t x|) :
    ∀ t ≥ 0, ∀ x : ℝ, w t x ≤ u t x := by
  let G : ℝ → ℝ → ℝ → ℝ := fun t x _ ↦ deriv (fun s ↦ w s x) t - deriv (deriv (w t)) x
  have hw_cl : IsGlobalClassicalSolution G (w 0) w :=
    ⟨hw_cont, fun _ ↦ rfl, fun t ht x ↦ ⟨(hw_reg t ht x).1, (hw_reg t ht x).2, rfl⟩⟩
  have hw_duh : IsGlobalDuhamelSolution G (w 0) w :=
    isGlobalDuhamelSolution_of_isGlobalClassicalSolution hw_cl hw_m hw_bdd hG_m hG_bdd hw_dt_bdd
  exact le_of_isGlobalDuhamelSolution_le hw_duh hu hinit fun T hT ↦ by
    obtain ⟨L, hL, hF⟩ := hLip T hT
    exact ⟨L, hL, fun t ht x ↦ (sub_le_sub_right (hsub t ht.1 x) _).trans (hF t ht x)⟩

/-- **Classical-supersolution comparison against a global Duhamel solution.** Dual of
`le_of_classical_subsolution_isGlobalDuhamelSolution`. -/
theorem le_of_classical_supersolution_isGlobalDuhamelSolution {F : ℝ → ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    {u W : ℝ → ℝ → ℝ}
    (hW_cont : ContinuousOn (Function.uncurry W) (Ici 0 ×ˢ univ))
    (hW_m : StronglyMeasurable (Function.uncurry W))
    (hW_bdd : ∀ T > 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x : ℝ, |W t x| ≤ M)
    (hW_reg : ∀ t > 0, ∀ x : ℝ, DifferentiableAt ℝ (fun s ↦ W s x) t ∧ ContDiffAt ℝ 2 (W t) x)
    (hW_dt_bdd : ∀ a b : ℝ, 0 < a → a ≤ b →
      ∃ M : ℝ, ∀ s ∈ Icc a b, ∀ y : ℝ, |deriv (fun r ↦ W r y) s| ≤ M)
    (hG_m : StronglyMeasurable
      (Function.uncurry fun t x ↦ deriv (fun s ↦ W s x) t - deriv (deriv (W t)) x))
    (hG_bdd : ∀ T > 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      |deriv (fun s ↦ W s x) t - deriv (deriv (W t)) x| ≤ M)
    (hsup : ∀ t > 0, ∀ x : ℝ, F t x (W t x) ≤ deriv (fun s ↦ W s x) t - deriv (deriv (W t)) x)
    (hu : IsGlobalDuhamelSolution F u₀ u) (hinit : ∀ x : ℝ, u₀ x ≤ W 0 x)
    (hLip : ∀ T > 0, ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Ioo 0 T, ∀ x : ℝ, F t x (u t x) - F t x (W t x) ≤ L * |u t x - W t x|) :
    ∀ t ≥ 0, ∀ x : ℝ, u t x ≤ W t x := by
  let G : ℝ → ℝ → ℝ → ℝ := fun t x _ ↦ deriv (fun s ↦ W s x) t - deriv (deriv (W t)) x
  have hW_cl : IsGlobalClassicalSolution G (W 0) W :=
    ⟨hW_cont, fun _ ↦ rfl, fun t ht x ↦ ⟨(hW_reg t ht x).1, (hW_reg t ht x).2, rfl⟩⟩
  have hW_duh : IsGlobalDuhamelSolution G (W 0) W :=
    isGlobalDuhamelSolution_of_isGlobalClassicalSolution hW_cl hW_m hW_bdd hG_m hG_bdd hW_dt_bdd
  exact le_of_isGlobalDuhamelSolution_le hu hW_duh hinit fun T hT ↦ by
    obtain ⟨L, hL, hF⟩ := hLip T hT
    exact ⟨L, hL, fun t ht x ↦ (sub_le_sub_left (hsup t ht.1 x) _).trans (hF t ht x)⟩

/-- Lift a `[0, 1]`-valued harvested Duhamel solution to the globally Lipschitz extended reaction
`z ↦ compactBistableExt f z - m(t, x) * max z 0` on `[0, ∞) × ℝ`. -/
theorem IsGlobalDuhamelSolution.congr_compactBistableExt_harvest {f u₀ : ℝ → ℝ} {m u : ℝ → ℝ → ℝ}
    (hu : IsGlobalDuhamelSolution (fun t x z ↦ f z - m t x * z) u₀ u)
    (hu_mem : ∀ t ≥ 0, ∀ x : ℝ, u t x ∈ Icc (0 : ℝ) 1) :
    IsGlobalDuhamelSolution
      (fun t x z ↦ if 0 ≤ t then compactBistableExt f z - m t x * max z 0 else 0) u₀ u := by
  let F_ext : ℝ → ℝ → ℝ → ℝ := fun t x z ↦
    if 0 ≤ t then compactBistableExt f z - m t x * max z 0 else 0
  have hF_ext_m : StronglyMeasurable (Function.uncurry fun s y ↦ F_ext s y (u s y)) := by
    have heq : (Function.uncurry fun s y ↦ F_ext s y (u s y)) =
        (Ici 0 ×ˢ (univ : Set ℝ)).piecewise
          (Function.uncurry fun s y ↦ f (u s y) - m s y * u s y) (fun _ ↦ 0) := by
      ext ⟨s, y⟩; by_cases hs : 0 ≤ s
      · simp only [Function.uncurry_apply_pair, Set.piecewise, mem_prod, mem_Ici, mem_univ,
          and_true, hs, ↓reduceIte, F_ext]
        rw [compactBistableExt_eq_of_mem_Icc f (hu_mem s hs y), max_eq_left (hu_mem s hs y).1]
      · simp [Set.piecewise, hs, F_ext]
    rw [heq]
    exact hu.2.2.1.piecewise (measurableSet_Ici.prod MeasurableSet.univ) stronglyMeasurable_const
  exact hu.congr_rhs hF_ext_m fun t ht x ↦ by
    simp only [ht, ↓reduceIte]
    rw [compactBistableExt_eq_of_mem_Icc f (hu_mem t ht x), max_eq_left (hu_mem t ht x).1]

/-- One-sided Lipschitz bound for the extended harvested bistable reaction on every finite slab. -/
theorem compactBistableExt_harvest_lipschitz {f : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {K_f : ℝ}
    (hLip_f : ∀ z₁ z₂ : ℝ, |compactBistableExt f z₁ - compactBistableExt f z₂| ≤ K_f * |z₁ - z₂|)
    (hm_nn : ∀ t ≥ 0, ∀ x : ℝ, 0 ≤ m t x)
    (hm_bdd : ∀ T > 0, ∃ B : ℝ, ∀ t ∈ Icc 0 T, ∀ x : ℝ, m t x ≤ B) (v₁ v₂ : ℝ → ℝ → ℝ) :
    ∀ T > 0, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Ioo 0 T, ∀ x : ℝ,
      (if 0 ≤ t then compactBistableExt f (v₁ t x) - m t x * max (v₁ t x) 0 else 0) -
        (if 0 ≤ t then compactBistableExt f (v₂ t x) - m t x * max (v₂ t x) 0 else 0) ≤
        L * |v₁ t x - v₂ t x| := fun T hT ↦ by
  obtain ⟨B, hB⟩ := hm_bdd T hT
  refine ⟨max K_f 0 + max B 0, by positivity, fun t ht x ↦ ?_⟩
  simp only [ht.1.le, ↓reduceIte]
  have h1 := hLip_f (v₁ t x) (v₂ t x)
  have hmax : |max (v₁ t x) 0 - max (v₂ t x) 0| ≤ |v₁ t x - v₂ t x| := by
    simpa [Real.dist_eq] using abs_max_sub_max_le_abs (v₁ t x) (v₂ t x) 0
  have hm0 : 0 ≤ m t x := hm_nn t ht.1.le x
  have hmB : m t x ≤ max B 0 := (hB t ⟨ht.1.le, ht.2.le⟩ x).trans (le_max_left _ _)
  have h2 : |m t x * max (v₁ t x) 0 - m t x * max (v₂ t x) 0| ≤ max B 0 * |v₁ t x - v₂ t x| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hm0]
    exact (mul_le_mul_of_nonneg_left hmax hm0).trans
      (mul_le_mul_of_nonneg_right hmB (abs_nonneg _))
  have h2' : m t x * max (v₂ t x) 0 - m t x * max (v₁ t x) 0 ≤ max B 0 * |v₁ t x - v₂ t x| := by
    rw [abs_sub_comm] at h2; exact (le_abs_self _).trans h2
  have hK : K_f * |v₁ t x - v₂ t x| ≤ max K_f 0 * |v₁ t x - v₂ t x| :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  linarith [(le_abs_self _).trans h1, h2']

/-- Lift a `[0, 1]`-valued autonomous Duhamel solution to `compactBistableExt f`. -/
theorem IsGlobalDuhamelSolution.congr_compactBistableExt {f u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hu : IsGlobalDuhamelSolution (fun _ _ z ↦ f z) u₀ u)
    (hu_mem : ∀ t ≥ 0, ∀ x : ℝ, u t x ∈ Icc (0 : ℝ) 1) :
    IsGlobalDuhamelSolution (fun _ _ z ↦ compactBistableExt f z) u₀ u :=
  hu.congr_rhs
    ((contDiff_compactBistableExt hf).continuous.stronglyMeasurable.comp_measurable hu.1.measurable)
    fun t ht x ↦ (compactBistableExt_eq_of_mem_Icc f (hu_mem t ht x)).symm

end DuhamelComparison

/-! ### Section 3: Traveling-Wave Subsolution and Supersolution Barriers -/

section WaveBarriers

/-- **Fife--McLeod traveling-wave subsolution barrier**:
$w_-(t, x) = U(x - c t - \xi_0 - \sigma q_0 (1 - e^{-\beta t})) - (\delta + q_0 e^{-\beta t})$. -/
def waveSubsol (U : ℝ → ℝ) (c ξ₀ σ β q₀ δ : ℝ) (t x : ℝ) : ℝ :=
  U (x - c * t - ξ₀ - σ * q₀ * (1 - Real.exp (-β * t))) - (δ + q₀ * Real.exp (-β * t))

/-- Function-level defining equation for `waveSubsol`. -/
theorem waveSubsol_def (U : ℝ → ℝ) (c ξ₀ σ β q₀ δ : ℝ) :
    waveSubsol U c ξ₀ σ β q₀ δ = fun t x ↦
      U (x - c * t - ξ₀ - σ * q₀ * (1 - Real.exp (-β * t))) - (δ + q₀ * Real.exp (-β * t)) := rfl

@[simp, grind =]
theorem waveSubsol_apply (U : ℝ → ℝ) (c ξ₀ σ β q₀ δ t x : ℝ) :
    waveSubsol U c ξ₀ σ β q₀ δ t x =
      U (x - c * t - ξ₀ - σ * q₀ * (1 - Real.exp (-β * t))) - (δ + q₀ * Real.exp (-β * t)) := rfl

theorem waveSubsol_zero (U : ℝ → ℝ) (c ξ₀ σ β q₀ δ x : ℝ) :
    waveSubsol U c ξ₀ σ β q₀ δ 0 x = U (x - ξ₀) - (δ + q₀) := by
  simp [waveSubsol]

/-- **Fife--McLeod traveling-wave supersolution barrier**:
$w_+(t, x) = U(x - c t - \xi_0 + \sigma q_0 (1 - e^{-\beta t})) + q_0 e^{-\beta t}$. -/
def waveSupersol (U : ℝ → ℝ) (c ξ₀ σ β q₀ : ℝ) (t x : ℝ) : ℝ :=
  U (x - c * t - ξ₀ + σ * q₀ * (1 - Real.exp (-β * t))) + q₀ * Real.exp (-β * t)

/-- Function-level defining equation for `waveSupersol`. -/
theorem waveSupersol_def (U : ℝ → ℝ) (c ξ₀ σ β q₀ : ℝ) :
    waveSupersol U c ξ₀ σ β q₀ = fun t x ↦
      U (x - c * t - ξ₀ + σ * q₀ * (1 - Real.exp (-β * t))) + q₀ * Real.exp (-β * t) := rfl

@[simp, grind =]
theorem waveSupersol_apply (U : ℝ → ℝ) (c ξ₀ σ β q₀ t x : ℝ) :
    waveSupersol U c ξ₀ σ β q₀ t x =
      U (x - c * t - ξ₀ + σ * q₀ * (1 - Real.exp (-β * t))) + q₀ * Real.exp (-β * t) := rfl

theorem waveSupersol_zero (U : ℝ → ℝ) (c ξ₀ σ β q₀ x : ℝ) :
    waveSupersol U c ξ₀ σ β q₀ 0 x = U (x - ξ₀) + q₀ := by
  simp [waveSupersol]

/-- Existence of universal Fife--McLeod barrier constants `(δ₀, β, σ, K_f, κ₀)` for a
compact-interval bistable nonlinearity `f` and a monotone unit-interval traveling wave `(c, U)`:
- `0 < δ₀ < 1 / 4`, `0 < β`, `0 < σ`, `0 < K_f`, `0 < κ₀`;
- `compactBistableExt f` is globally `K_f`-Lipschitz;
- `deriv (compactBistableExt f) z ≤ -β` on `(-∞, 2 δ₀] ∪ [1 - 2 δ₀, ∞)`;
- `κ₀ ≤ deriv U s` whenever `U s ∈ [δ₀, 1 - δ₀]`;
- `K_f + β ≤ σ * β * κ₀`. -/
theorem exists_bistable_barrier_constants {f U : ℝ → ℝ} {η c : ℝ}
    (hf : IsCompactIntervalBistable f η) (hU : IsUnitIntervalTravelingWave f c U)
    (hU_pos : ∀ s : ℝ, 0 < deriv U s) :
    ∃ δ₀ β σ K_f κ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 4 ∧ 0 < β ∧ 0 < σ ∧ 0 < K_f ∧ 0 < κ₀ ∧
      (∀ z₁ z₂ : ℝ, |compactBistableExt f z₁ - compactBistableExt f z₂| ≤ K_f * |z₁ - z₂|) ∧
      (∀ z : ℝ, z ≤ 2 * δ₀ ∨ 1 - 2 * δ₀ ≤ z → deriv (compactBistableExt f) z ≤ -β) ∧
      (∀ s : ℝ, U s ∈ Icc δ₀ (1 - δ₀) → κ₀ ≤ deriv U s) ∧
      K_f + β ≤ σ * β * κ₀ := by
  obtain ⟨K₀, hK₀⟩ := exists_lipschitzWith_compactBistableExt hf.contDiffOn
  set K_f : ℝ := max (K₀ : ℝ) 1
  have hKf_pos : 0 < K_f := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKf_lip : ∀ z₁ z₂ : ℝ,
      |compactBistableExt f z₁ - compactBistableExt f z₂| ≤ K_f * |z₁ - z₂| := fun z₁ z₂ ↦ by
    have h1 : |compactBistableExt f z₁ - compactBistableExt f z₂| ≤ (K₀ : ℝ) * |z₁ - z₂| := by
      simpa [Real.dist_eq] using hK₀.dist_le_mul z₁ z₂
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  set β : ℝ := min (-derivWithin f (Icc 0 1) 0) (-derivWithin f (Icc 0 1) 1) / 2
  have hβ_pos : 0 < β := half_pos (lt_min (neg_pos.mpr hf.deriv_neg_at_zero)
    (neg_pos.mpr hf.deriv_neg_at_one))
  have hcd := contDiff_compactBistableExt hf.contDiffOn
  have hd_cont : Continuous (deriv (compactBistableExt f)) := hcd.continuous_deriv le_rfl
  have hd0 : deriv (compactBistableExt f) 0 < -β := by
    rw [deriv_compactBistableExt_of_mem_Icc hf.contDiffOn (left_mem_Icc.mpr zero_le_one)]
    have := min_le_left (-derivWithin f (Icc 0 1) 0) (-derivWithin f (Icc 0 1) 1)
    dsimp only [β]; linarith [hf.deriv_neg_at_zero, hf.deriv_neg_at_one]
  have hd1 : deriv (compactBistableExt f) 1 < -β := by
    rw [deriv_compactBistableExt_of_mem_Icc hf.contDiffOn (right_mem_Icc.mpr zero_le_one)]
    have := min_le_right (-derivWithin f (Icc 0 1) 0) (-derivWithin f (Icc 0 1) 1)
    dsimp only [β]; linarith [hf.deriv_neg_at_zero, hf.deriv_neg_at_one]
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.continuousAt_iff.mp (hd_cont.continuousAt (x := (0 : ℝ)))
    ((-β - deriv (compactBistableExt f) 0) / 2) (by linarith)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp (hd_cont.continuousAt (x := (1 : ℝ)))
    ((-β - deriv (compactBistableExt f) 1) / 2) (by linarith)
  set δ₀ : ℝ := min (min (r₀ / 4) (r₁ / 4)) (1 / 8)
  have hδ₀_pos : 0 < δ₀ := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hδ₀_lt : δ₀ < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨κ₀, hκ₀_pos, hκ₀⟩ := exists_pos_lower_bound_deriv_of_mem_Icc hU hU_pos hδ₀_pos
  set σ : ℝ := (K_f + β) / (β * κ₀)
  refine ⟨δ₀, β, σ, K_f, κ₀, hδ₀_pos, hδ₀_lt, hβ_pos, by positivity, hKf_pos, hκ₀_pos,
    hKf_lip, ?_, hκ₀, ?_⟩
  · rintro z (hz | hz)
    · by_cases hneg : z ≤ 0
      · rw [deriv_compactBistableExt hf.contDiffOn z,
          show (projIcc (0 : ℝ) 1 zero_le_one z : ℝ) = 0 from
            congrArg Subtype.val (projIcc_of_le_left zero_le_one hneg)]
        have := min_le_left (-derivWithin f (Icc 0 1) 0) (-derivWithin f (Icc 0 1) 1)
        dsimp only [β]; linarith [hf.deriv_neg_at_zero, hf.deriv_neg_at_one]
      · have hz0 : |z - 0| < r₀ := by
          rw [sub_zero, abs_of_pos (lt_of_not_ge hneg)]
          have : δ₀ ≤ r₀ / 4 := (min_le_left _ _).trans (min_le_left _ _)
          linarith
        have h := hr₀ (by simpa [Real.dist_eq] using hz0)
        rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).2]
    · by_cases hgt : 1 ≤ z
      · rw [deriv_compactBistableExt hf.contDiffOn z,
          show (projIcc (0 : ℝ) 1 zero_le_one z : ℝ) = 1 from
            congrArg Subtype.val (projIcc_of_right_le zero_le_one hgt)]
        have := min_le_right (-derivWithin f (Icc 0 1) 0) (-derivWithin f (Icc 0 1) 1)
        dsimp only [β]; linarith [hf.deriv_neg_at_zero, hf.deriv_neg_at_one]
      · have hz1 : |z - 1| < r₁ := by
          rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hgt))]
          have : δ₀ ≤ r₁ / 4 := (min_le_left _ _).trans (min_le_right _ _)
          linarith
        have h := hr₁ (by simpa [Real.dist_eq] using hz1)
        rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).2]
  · dsimp only [σ]; rw [mul_assoc, div_mul_cancel₀ _ (by positivity)]

private lemma compactBistableExt_sub_ge_of_deriv_le {f : ℝ → ℝ} {β a b : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hab : a ≤ b)
    (hd : ∀ z ∈ Icc a b, deriv (compactBistableExt f) z ≤ -β) :
    compactBistableExt f a - compactBistableExt f b ≥ β * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hcd := contDiff_compactBistableExt hf
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (compactBistableExt f) hlt
    hcd.continuous.continuousOn (hcd.differentiable one_ne_zero).differentiableOn
  have hξ_d := hd ξ ⟨hξ.1.le, hξ.2.le⟩
  have hmul : (compactBistableExt f b - compactBistableExt f a) = deriv (compactBistableExt f) ξ *
      (b - a) := by
    rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
  nlinarith

/-- Classical regularity, derivative formulas, and slab bounds for `waveSubsol U c_b ξ₀ σ β q₀ δ`.
Also covers `waveSupersol` (taking `q₀ ↦ -q₀, δ ↦ 0`) and Huxley ramps (taking `σ ↦ 0`). -/
theorem waveSubsol_regularity {f U : ℝ → ℝ} {c c_b ξ₀ σ β q₀ δ : ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hU : IsUnitIntervalTravelingWave f c U) (hβ : 0 ≤ β) :
    let w := waveSubsol U c_b ξ₀ σ β q₀ δ
    ContinuousOn (Function.uncurry w) (Ici 0 ×ˢ univ) ∧
    StronglyMeasurable (Function.uncurry w) ∧
    (∀ T > 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x : ℝ, |w t x| ≤ M) ∧
    (∀ t : ℝ, ∀ x : ℝ,
      HasDerivAt (fun s ↦ w s x)
        ((-c_b - σ * β * q₀ * Real.exp (-β * t)) *
          deriv U (x - c_b * t - ξ₀ - σ * q₀ * (1 - Real.exp (-β * t))) +
          β * q₀ * Real.exp (-β * t)) t ∧
      ContDiffAt ℝ 2 (w t) x ∧
      deriv (deriv (w t)) x =
        deriv (deriv U) (x - c_b * t - ξ₀ - σ * q₀ * (1 - Real.exp (-β * t)))) ∧
    (∀ a b : ℝ, 0 < a → a ≤ b →
      ∃ M : ℝ, ∀ s ∈ Icc a b, ∀ y : ℝ, |deriv (fun r ↦ w r y) s| ≤ M) ∧
    StronglyMeasurable
      (Function.uncurry fun t x ↦ deriv (fun s ↦ w s x) t - deriv (deriv (w t)) x) ∧
    (∀ T > 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      |deriv (fun s ↦ w s x) t - deriv (deriv (w t)) x| ≤ M) := by
  intro w
  have hU_c2 : ContDiff ℝ 2 U :=
    contDiff_two_of_isDampedSecondOrderSolution_of_continuousOn hf hU.1
      fun s ↦ ⟨(hU.2.1 s).1.le, (hU.2.1 s).2.le⟩
  obtain ⟨MU, _, hMU⟩ := exists_bound_deriv_of_isUnitIntervalTravelingWave hf hU
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  set z : ℝ → ℝ → ℝ := fun t x ↦ x - c_b * t - ξ₀ - σ * q₀ * (1 - Real.exp (-β * t))
  have hz_cont : Continuous (Function.uncurry z) := by
    change Continuous (fun p : ℝ × ℝ ↦
      p.2 - c_b * p.1 - ξ₀ - σ * q₀ * (1 - Real.exp (-β * p.1)))
    fun_prop
  have hw_cont : Continuous (Function.uncurry w) :=
    (hU.1.continuous.comp hz_cont).sub
      (continuous_const.add (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_fst))))
  have hder : ∀ t x : ℝ,
      HasDerivAt (fun s ↦ w s x)
        ((-c_b - σ * β * q₀ * Real.exp (-β * t)) * deriv U (z t x) +
          β * q₀ * Real.exp (-β * t)) t ∧
      ContDiffAt ℝ 2 (w t) x ∧ deriv (deriv (w t)) x = deriv (deriv U) (z t x) := fun t x ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (-β * s)) (-β * Real.exp (-β * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-β)).exp
    have hz_d : HasDerivAt (fun s ↦ z s x) (-c_b - σ * β * q₀ * Real.exp (-β * t)) t := by
      have h1 : HasDerivAt (fun s ↦ x - c_b * s - ξ₀) (-c_b) t := by
        simpa using (((hasDerivAt_id t).const_mul c_b).const_sub x).sub_const ξ₀
      have h2 : HasDerivAt (fun s ↦ σ * q₀ * (1 - Real.exp (-β * s)))
          (σ * β * q₀ * Real.exp (-β * t)) t :=
        ((hexp.const_sub 1).const_mul (σ * q₀)).congr_deriv (by ring)
      exact h1.sub h2
    have hdt : HasDerivAt (fun s ↦ w s x)
        ((-c_b - σ * β * q₀ * Real.exp (-β * t)) * deriv U (z t x) +
          β * q₀ * Real.exp (-β * t)) t := by
      have hu1 := (hU.1.hasDerivAt (z t x)).comp t hz_d
      have hq1 : HasDerivAt (fun s ↦ δ + q₀ * Real.exp (-β * s))
          (-β * q₀ * Real.exp (-β * t)) t :=
        ((hexp.const_mul q₀).const_add δ).congr_deriv (by ring)
      exact (hu1.sub hq1).congr_deriv (by ring)
    have hdx : deriv (w t) = fun y ↦ deriv U (z t y) := funext fun y ↦ by
      have hsub : w t = fun r ↦ U (r - (c_b * t + ξ₀ + σ * q₀ * (1 - Real.exp (-β * t)))) -
          (δ + q₀ * Real.exp (-β * t)) := funext fun r ↦ by
        simp only [w, waveSubsol_apply]; congr 2; ring
      rw [hsub, deriv_sub_const, deriv_comp_sub_const]; congr 1; simp only [z]; ring
    have hdxx : deriv (deriv (w t)) x = deriv (deriv U) (z t x) := by
      rw [hdx]
      have hsub : (fun y ↦ deriv U (z t y)) =
          fun y ↦ deriv U (y - (c_b * t + ξ₀ + σ * q₀ * (1 - Real.exp (-β * t)))) :=
        funext fun y ↦ by congr 1; simp only [z]; ring
      rw [hsub, deriv_comp_sub_const]; congr 1; simp only [z]; ring
    have hc2 : ContDiffAt ℝ 2 (w t) x :=
      ((hU_c2.contDiffAt (x := z t x)).comp x (by
        change ContDiffAt ℝ 2 (fun y ↦ y - c_b * t - ξ₀ - σ * q₀ * (1 - Real.exp (-β * t))) x
        exact (((contDiffAt_id.sub contDiffAt_const).sub contDiffAt_const).sub contDiffAt_const))
      ).sub contDiffAt_const
    exact ⟨hdt, hc2, hdxx⟩
  have hG_eq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ w s p.2) p.1 - deriv (deriv (w p.1)) p.2) =
      fun p : ℝ × ℝ ↦ (-c_b - σ * β * q₀ * Real.exp (-β * p.1)) * deriv U (z p.1 p.2) +
        β * q₀ * Real.exp (-β * p.1) - deriv (deriv U) (z p.1 p.2) :=
    funext fun p ↦ by rw [(hder p.1 p.2).1.deriv, (hder p.1 p.2).2.2]
  have hdxx_cont : Continuous (deriv (deriv U)) :=
    (show deriv (deriv U) = fun s ↦ -c * deriv U s - f (U s) from funext hU.1.deriv_deriv_eq) ▸
      (continuous_const.mul hU.1.continuous_deriv).sub
        (hf.comp_continuous hU.1.continuous fun s ↦ ⟨(hU.2.1 s).1.le, (hU.2.1 s).2.le⟩)
  have hG_cont : Continuous (Function.uncurry fun t x ↦
      deriv (fun s ↦ w s x) t - deriv (deriv (w t)) x) := by
    change Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ w s p.2) p.1 - deriv (deriv (w p.1)) p.2)
    rw [hG_eq]
    have hexp_c : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-β * p.1)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_fst)
    exact (((continuous_const.sub (continuous_const.mul hexp_c)).mul
      (hU.1.continuous_deriv.comp hz_cont)).add (continuous_const.mul hexp_c)).sub
      (hdxx_cont.comp hz_cont)
  have hexp_le : ∀ t : ℝ, 0 ≤ t → Real.exp (-β * t) ≤ 1 := fun t ht ↦
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hdt_bd : ∀ t ≥ 0, ∀ x : ℝ,
      |deriv (fun s ↦ w s x) t| ≤ (|c_b| + |σ * β * q₀|) * MU + |β * q₀| := fun t ht x ↦ by
    rw [(hder t x).1.deriv]
    have he1 : Real.exp (-β * t) ≤ 1 := hexp_le t ht
    have h1 : |-c_b - σ * β * q₀ * Real.exp (-β * t)| ≤ |c_b| + |σ * β * q₀| := by
      calc |-c_b - σ * β * q₀ * Real.exp (-β * t)|
          ≤ |-c_b| + |σ * β * q₀ * Real.exp (-β * t)| := abs_sub _ _
        _ = |c_b| + |σ * β * q₀| * Real.exp (-β * t) := by
          rw [abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ |c_b| + |σ * β * q₀| := by
          linarith [mul_le_of_le_one_right (abs_nonneg (σ * β * q₀)) he1]
    have h2 : |β * q₀ * Real.exp (-β * t)| ≤ |β * q₀| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _) he1
    have h3 : |(-c_b - σ * β * q₀ * Real.exp (-β * t)) * deriv U (z t x)| ≤
        (|c_b| + |σ * β * q₀|) * MU := by
      rw [abs_mul]; exact mul_le_mul h1 (hMU _) (abs_nonneg _) (by positivity)
    exact (abs_add_le _ _).trans (add_le_add h3 h2)
  refine ⟨hw_cont.continuousOn, hw_cont.stronglyMeasurable, fun _ _ ↦ ⟨1 + |δ| + |q₀|, ?_⟩,
    hder, fun a b ha _ ↦ ⟨(|c_b| + |σ * β * q₀|) * MU + |β * q₀|,
      fun s hs y ↦ hdt_bd s (ha.le.trans hs.1) y⟩,
    hG_cont.stronglyMeasurable,
    fun _ _ ↦ ⟨(|c_b| + |σ * β * q₀|) * MU + |β * q₀| + (|c| * MU + max Mf 0), ?_⟩⟩
  · intro t ht x
    have hU_b : |U (z t x)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(hU.2.1 (z t x)).1], (hU.2.1 (z t x)).2.le⟩
    have hq_b : |q₀ * Real.exp (-β * t)| ≤ |q₀| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (hexp_le t ht.1)
    change |U (z t x) - (δ + q₀ * Real.exp (-β * t))| ≤ _
    linarith [abs_sub (U (z t x)) (δ + q₀ * Real.exp (-β * t)),
      abs_add_le δ (q₀ * Real.exp (-β * t))]
  · intro t ht x
    have h4 : |deriv (deriv (w t)) x| ≤ |c| * MU + max Mf 0 := by
      rw [(hder t x).2.2, hU.1.deriv_deriv_eq]
      have hmem : U (z t x) ∈ Icc (0 : ℝ) 1 := ⟨(hU.2.1 (z t x)).1.le, (hU.2.1 (z t x)).2.le⟩
      have hf_b : |f (U (z t x))| ≤ max Mf 0 :=
        (by simpa [Real.norm_eq_abs] using hMf (U (z t x)) hmem : |f (U (z t x))| ≤ Mf).trans
          (le_max_left _ _)
      calc |-c * deriv U (z t x) - f (U (z t x))|
          ≤ |-c * deriv U (z t x)| + |f (U (z t x))| := abs_sub _ _
        _ = |c| * |deriv U (z t x)| + |f (U (z t x))| := by rw [abs_mul, abs_neg]
        _ ≤ |c| * MU + max Mf 0 :=
          add_le_add (mul_le_mul_of_nonneg_left (hMU _) (abs_nonneg c)) hf_b
    exact (abs_sub _ _).trans (add_le_add (hdt_bd t ht.1 x) h4)

/-- Pointwise parabolic differential inequality for the traveling-wave subsolution barrier
`waveSubsol U (c + γ_c) ξ₀ σ β q₀ δ` under harvesting bound `ε ≥ 0`. -/
theorem waveSubsol_pde_ineq {f U : ℝ → ℝ} {η c δ₀ β σ K_f κ₀ γ_c ξ₀ q₀ δ ε : ℝ}
    (hf : IsCompactIntervalBistable f η) (hU : IsUnitIntervalTravelingWave f c U)
    (hU_pos : ∀ s : ℝ, 0 < deriv U s) (hβ : 0 < β) (hσ : 0 < σ)
    (hLip_f : ∀ z₁ z₂ : ℝ, |compactBistableExt f z₁ - compactBistableExt f z₂| ≤ K_f * |z₁ - z₂|)
    (hd_f : ∀ z : ℝ, z ≤ 2 * δ₀ ∨ 1 - 2 * δ₀ ≤ z → deriv (compactBistableExt f) z ≤ -β)
    (hκ₀ : ∀ s : ℝ, U s ∈ Icc δ₀ (1 - δ₀) → κ₀ ≤ deriv U s)
    (hσ_cond : K_f + β ≤ σ * β * κ₀)
    (hγc : 0 ≤ γ_c) (hq₀ : 0 ≤ q₀) (hδ : 0 ≤ δ) (hsum : δ + q₀ ≤ δ₀)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ β * δ) (hε2 : K_f * δ + ε ≤ γ_c * κ₀) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    let w := waveSubsol U (c + γ_c) ξ₀ σ β q₀ δ
    deriv (fun s ↦ w s x) t - deriv (deriv (w t)) x ≤
      compactBistableExt f (w t x) - ε * max (w t x) 0 := by
  intro w
  have hreg := waveSubsol_regularity (c_b := c + γ_c) (ξ₀ := ξ₀) (σ := σ) (β := β) (q₀ := q₀)
    (δ := δ) hf.continuousOn hU hβ.le
  set z : ℝ := x - (c + γ_c) * t - ξ₀ - σ * q₀ * (1 - Real.exp (-β * t))
  set qt : ℝ := q₀ * Real.exp (-β * t)
  have hqt_nn : 0 ≤ qt := mul_nonneg hq₀ (Real.exp_pos _).le
  have hqt_le : qt ≤ q₀ := mul_le_of_le_one_right hq₀ (Real.exp_le_one_iff.mpr (by nlinarith))
  have hq_tot_nn : 0 ≤ δ + qt := by linarith
  have hq_tot_le : δ + qt ≤ δ₀ := by linarith
  have hwt_eq : w t x = U z - (δ + qt) := rfl
  have hmax_le : max (w t x) 0 ≤ 1 := max_le (by linarith [(hU.2.1 z).2]) zero_le_one
  have hε_term : ε * max (w t x) 0 ≤ ε := mul_le_of_le_one_right hε0 hmax_le
  have hres : deriv (fun s ↦ w s x) t - deriv (deriv (w t)) x =
      compactBistableExt f (U z) - (γ_c + σ * β * qt) * deriv U z + β * qt := by
    rw [(hreg.2.2.2.1 t x).1.deriv, (hreg.2.2.2.1 t x).2.2, hU.1.deriv_deriv_eq,
      compactBistableExt_eq_of_mem_Icc f ⟨(hU.2.1 z).1.le, (hU.2.1 z).2.le⟩]
    dsimp only [z, qt]; ring
  rw [hres]
  by_cases hmid : U z ∈ Icc δ₀ (1 - δ₀)
  · have hdU : κ₀ ≤ deriv U z := hκ₀ z hmid
    have hlip := hLip_f (U z) (w t x)
    rw [hwt_eq, show U z - (U z - (δ + qt)) = δ + qt by ring, abs_of_nonneg hq_tot_nn] at hlip
    have hf_diff : compactBistableExt f (U z) - compactBistableExt f (w t x) ≤ K_f * (δ + qt) :=
      (le_abs_self _).trans (by simpa [hwt_eq] using hlip)
    have hprod1 : γ_c * κ₀ ≤ γ_c * deriv U z := mul_le_mul_of_nonneg_left hdU hγc
    have hprod2 : σ * β * qt * κ₀ ≤ σ * β * qt * deriv U z :=
      mul_le_mul_of_nonneg_left hdU (by positivity)
    have hprod3 : (K_f + β) * qt ≤ σ * β * κ₀ * qt := mul_le_mul_of_nonneg_right hσ_cond hqt_nn
    nlinarith
  · have hside : U z ≤ δ₀ ∨ 1 - δ₀ ≤ U z := by
      by_contra h; push Not at h; exact hmid ⟨h.1.le, h.2.le⟩
    have hderiv_seg : ∀ r ∈ Icc (U z - (δ + qt)) (U z), deriv (compactBistableExt f) r ≤ -β := by
      intro r hr
      rcases hside with hl | hr'
      · exact hd_f r (Or.inl (by linarith [hr.2]))
      · exact hd_f r (Or.inr (by linarith [hr.1, hq_tot_le]))
    have hf_gap := compactBistableExt_sub_ge_of_deriv_le hf.contDiffOn
      (by linarith : U z - (δ + qt) ≤ U z) hderiv_seg
    rw [show U z - (U z - (δ + qt)) = δ + qt by ring] at hf_gap
    have hpos_d : 0 ≤ (γ_c + σ * β * qt) * deriv U z :=
      mul_nonneg (by positivity) (hU_pos z).le
    rw [hwt_eq] at hε_term ⊢
    nlinarith

/-- Pointwise parabolic differential inequality for the autonomous traveling-wave supersolution
barrier `waveSupersol U c ξ₀ σ β q₀`. -/
theorem waveSupersol_pde_ineq {f U : ℝ → ℝ} {η c δ₀ β σ K_f κ₀ ξ₀ q₀ : ℝ}
    (hf : IsCompactIntervalBistable f η) (hU : IsUnitIntervalTravelingWave f c U)
    (hU_pos : ∀ s : ℝ, 0 < deriv U s) (hβ : 0 < β) (hσ : 0 < σ)
    (hLip_f : ∀ z₁ z₂ : ℝ, |compactBistableExt f z₁ - compactBistableExt f z₂| ≤ K_f * |z₁ - z₂|)
    (hd_f : ∀ z : ℝ, z ≤ 2 * δ₀ ∨ 1 - 2 * δ₀ ≤ z → deriv (compactBistableExt f) z ≤ -β)
    (hκ₀ : ∀ s : ℝ, U s ∈ Icc δ₀ (1 - δ₀) → κ₀ ≤ deriv U s)
    (hσ_cond : K_f + β ≤ σ * β * κ₀)
    (hq₀ : 0 ≤ q₀) (hq₀_le : q₀ ≤ δ₀) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    let W := waveSupersol U c ξ₀ σ β q₀
    compactBistableExt f (W t x) ≤ deriv (fun s ↦ W s x) t - deriv (deriv (W t)) x := by
  intro W
  have hW_eq : W = waveSubsol U c ξ₀ σ β (-q₀) 0 := by
    ext s y; simp only [W, waveSupersol_apply, waveSubsol_apply]; ring_nf
  have hreg := waveSubsol_regularity (c_b := c) (ξ₀ := ξ₀) (σ := σ) (β := β) (q₀ := -q₀) (δ := 0)
    hf.continuousOn hU hβ.le
  rw [hW_eq]
  set z : ℝ := x - c * t - ξ₀ - σ * (-q₀) * (1 - Real.exp (-β * t))
  set qt : ℝ := q₀ * Real.exp (-β * t)
  have hqt_nn : 0 ≤ qt := mul_nonneg hq₀ (Real.exp_pos _).le
  have hqt_le : qt ≤ δ₀ := (mul_le_of_le_one_right hq₀
    (Real.exp_le_one_iff.mpr (by nlinarith))).trans hq₀_le
  have hWt_eq : waveSubsol U c ξ₀ σ β (-q₀) 0 t x = U z + qt := by
    simp only [waveSubsol_apply, z, qt]; ring
  have hres : deriv (fun s ↦ waveSubsol U c ξ₀ σ β (-q₀) 0 s x) t -
      deriv (deriv (waveSubsol U c ξ₀ σ β (-q₀) 0 t)) x =
      compactBistableExt f (U z) + σ * β * qt * deriv U z - β * qt := by
    rw [(hreg.2.2.2.1 t x).1.deriv, (hreg.2.2.2.1 t x).2.2, hU.1.deriv_deriv_eq,
      compactBistableExt_eq_of_mem_Icc f ⟨(hU.2.1 z).1.le, (hU.2.1 z).2.le⟩]
    dsimp only [z, qt]; ring
  rw [hres, hWt_eq]
  by_cases hmid : U z ∈ Icc δ₀ (1 - δ₀)
  · have hdU : κ₀ ≤ deriv U z := hκ₀ z hmid
    have hlip := hLip_f (U z + qt) (U z)
    rw [add_sub_cancel_left, abs_of_nonneg hqt_nn] at hlip
    have hf_diff : compactBistableExt f (U z + qt) - compactBistableExt f (U z) ≤ K_f * qt :=
      (le_abs_self _).trans hlip
    have hprod1 : σ * β * qt * κ₀ ≤ σ * β * qt * deriv U z :=
      mul_le_mul_of_nonneg_left hdU (by positivity)
    have hprod2 : (K_f + β) * qt ≤ σ * β * κ₀ * qt := mul_le_mul_of_nonneg_right hσ_cond hqt_nn
    nlinarith
  · have hside : U z ≤ δ₀ ∨ 1 - δ₀ ≤ U z := by
      by_contra h; push Not at h; exact hmid ⟨h.1.le, h.2.le⟩
    have hderiv_seg : ∀ r ∈ Icc (U z) (U z + qt), deriv (compactBistableExt f) r ≤ -β := by
      intro r hr
      rcases hside with hl | hr'
      · exact hd_f r (Or.inl (by linarith [hr.2, hqt_le]))
      · exact hd_f r (Or.inr (by linarith [hr.1]))
    have hf_gap := compactBistableExt_sub_ge_of_deriv_le hf.contDiffOn
      (by linarith : U z ≤ U z + qt) hderiv_seg
    rw [add_sub_cancel_left] at hf_gap
    have hpos_d : 0 ≤ σ * β * qt * deriv U z := mul_nonneg (by positivity) (hU_pos z).le
    nlinarith

/-- **Harvested traveling-wave subsolution comparison.** Given barrier constants
`(δ₀, β, σ, K_f, κ₀)` for `(f, c, U)`, a speed slowdown `γ_c ≥ 0`, asymptotic floor defect
`δ ≥ 0`, transient defect `q₀ ≥ 0` with `δ + q₀ ≤ δ₀`, and harvesting bound `ε` with
`ε ≤ β * δ` and `K_f * δ + ε ≤ γ_c * κ₀`, any `[0, 1]`-valued global Duhamel solution `u` of
`∂_t u - ∂_{xx} u = f(u) - m(t, x) u` (with `0 ≤ m ≤ ε`) satisfying
`waveSubsol U (c + γ_c) ξ₀ σ β q₀ δ 0 x ≤ u₀ x` remains above the barrier for all `t ≥ 0`. -/
theorem waveSubsol_le_of_harvest_isGlobalDuhamelSolution {f U u₀ : ℝ → ℝ} {m u : ℝ → ℝ → ℝ}
    {η c δ₀ β σ K_f κ₀ γ_c ξ₀ q₀ δ ε : ℝ}
    (hf : IsCompactIntervalBistable f η) (hU : IsUnitIntervalTravelingWave f c U)
    (hU_pos : ∀ s : ℝ, 0 < deriv U s)
    (hβ : 0 < β) (hσ : 0 < σ)
    (hLip_f : ∀ z₁ z₂ : ℝ, |compactBistableExt f z₁ - compactBistableExt f z₂| ≤ K_f * |z₁ - z₂|)
    (hd_f : ∀ z : ℝ, z ≤ 2 * δ₀ ∨ 1 - 2 * δ₀ ≤ z → deriv (compactBistableExt f) z ≤ -β)
    (hκ₀ : ∀ s : ℝ, U s ∈ Icc δ₀ (1 - δ₀) → κ₀ ≤ deriv U s)
    (hσ_cond : K_f + β ≤ σ * β * κ₀)
    (hγc : 0 ≤ γ_c) (hq₀ : 0 ≤ q₀) (hδ : 0 ≤ δ) (hsum : δ + q₀ ≤ δ₀)
    (hε1 : ε ≤ β * δ) (hε2 : K_f * δ + ε ≤ γ_c * κ₀)
    (hm_nn : ∀ t ≥ 0, ∀ x : ℝ, 0 ≤ m t x) (hm_le : ∀ t ≥ 0, ∀ x : ℝ, m t x ≤ ε)
    (hu : IsGlobalDuhamelSolution (fun t x z ↦ f z - m t x * z) u₀ u)
    (hu_mem : ∀ t ≥ 0, ∀ x : ℝ, u t x ∈ Icc (0 : ℝ) 1)
    (hinit : ∀ x : ℝ, waveSubsol U (c + γ_c) ξ₀ σ β q₀ δ 0 x ≤ u₀ x) :
    ∀ t ≥ 0, ∀ x : ℝ, waveSubsol U (c + γ_c) ξ₀ σ β q₀ δ t x ≤ u t x := by
  have hε0 : 0 ≤ ε := (hm_nn 0 le_rfl 0).trans (hm_le 0 le_rfl 0)
  have hu_ext := hu.congr_compactBistableExt_harvest hu_mem
  have hreg := waveSubsol_regularity (c_b := c + γ_c) (ξ₀ := ξ₀) (σ := σ) (β := β) (q₀ := q₀)
    (δ := δ) hf.continuousOn hU hβ.le
  refine le_of_classical_subsolution_isGlobalDuhamelSolution hreg.1 hreg.2.1 hreg.2.2.1
    (fun t _ x ↦ ⟨(hreg.2.2.2.1 t x).1.differentiableAt, (hreg.2.2.2.1 t x).2.1⟩)
    hreg.2.2.2.2.1 hreg.2.2.2.2.2.1 hreg.2.2.2.2.2.2 ?_ hu_ext hinit
    (compactBistableExt_harvest_lipschitz hLip_f hm_nn
      (fun _ _ ↦ ⟨ε, fun t ht x ↦ hm_le t ht.1 x⟩) _ _)
  intro t ht x
  have h1 := waveSubsol_pde_ineq (ξ₀ := ξ₀) hf hU hU_pos hβ hσ hLip_f hd_f hκ₀ hσ_cond hγc hq₀ hδ
    hsum hε0 hε1 hε2 ht x
  simp only [ht.le, ↓reduceIte]
  have hm_mul : m t x * max (waveSubsol U (c + γ_c) ξ₀ σ β q₀ δ t x) 0 ≤
      ε * max (waveSubsol U (c + γ_c) ξ₀ σ β q₀ δ t x) 0 :=
    mul_le_mul_of_nonneg_right (hm_le t ht.le x) (le_max_right _ _)
  linarith

/-- **Autonomous traveling-wave subsolution comparison** for `∂_t u - ∂_{xx} u = f(u)`:
if `U(x - ξ₀) - q₀ ≤ u₀(x)` with `0 ≤ q₀ ≤ δ₀`, then
`U(x - c t - ξ₀ - σ q₀ (1 - exp (-β t))) - q₀ exp (-β t) ≤ u(t, x)` for all `t ≥ 0`. -/
theorem waveSubsol_le_autonomous {f U u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {η c δ₀ β σ K_f κ₀ ξ₀ q₀ : ℝ}
    (hf : IsCompactIntervalBistable f η) (hU : IsUnitIntervalTravelingWave f c U)
    (hU_pos : ∀ s : ℝ, 0 < deriv U s) (hβ : 0 < β) (hσ : 0 < σ)
    (hLip_f : ∀ z₁ z₂ : ℝ, |compactBistableExt f z₁ - compactBistableExt f z₂| ≤ K_f * |z₁ - z₂|)
    (hd_f : ∀ z : ℝ, z ≤ 2 * δ₀ ∨ 1 - 2 * δ₀ ≤ z → deriv (compactBistableExt f) z ≤ -β)
    (hκ₀ : ∀ s : ℝ, U s ∈ Icc δ₀ (1 - δ₀) → κ₀ ≤ deriv U s)
    (hσ_cond : K_f + β ≤ σ * β * κ₀)
    (hq₀ : 0 ≤ q₀) (hq₀_le : q₀ ≤ δ₀)
    (hu : IsGlobalDuhamelSolution (fun _ _ z ↦ f z) u₀ u)
    (hu_mem : ∀ t ≥ 0, ∀ x : ℝ, u t x ∈ Icc (0 : ℝ) 1)
    (hinit : ∀ x : ℝ, U (x - ξ₀) - q₀ ≤ u₀ x) :
    ∀ t ≥ 0, ∀ x : ℝ, waveSubsol U c ξ₀ σ β q₀ 0 t x ≤ u t x := by
  have hu0 : IsGlobalDuhamelSolution (fun _ _ z ↦ f z - 0 * z) u₀ u := by simpa using hu
  simpa [add_zero, zero_add] using
    waveSubsol_le_of_harvest_isGlobalDuhamelSolution (m := fun _ _ ↦ 0) (γ_c := 0) (δ := 0)
      (ε := 0) hf hU hU_pos hβ hσ hLip_f hd_f hκ₀ hσ_cond le_rfl hq₀ le_rfl (by linarith)
      (by simp) (by simp) (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) hu0 hu_mem
      (fun x ↦ by simpa using hinit x)

/-- **Autonomous traveling-wave supersolution comparison** for `∂_t u - ∂_{xx} u = f(u)`:
if `u₀(x) ≤ U(x - ξ₀) + q₀` with `0 ≤ q₀ ≤ δ₀`, then
`u(t, x) ≤ U(x - c t - ξ₀ + σ q₀ (1 - exp (-β t))) + q₀ exp (-β t)` for all `t ≥ 0`. -/
theorem le_waveSupersol_autonomous {f U u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {η c δ₀ β σ K_f κ₀ ξ₀ q₀ : ℝ}
    (hf : IsCompactIntervalBistable f η) (hU : IsUnitIntervalTravelingWave f c U)
    (hU_pos : ∀ s : ℝ, 0 < deriv U s) (hβ : 0 < β) (hσ : 0 < σ)
    (hLip_f : ∀ z₁ z₂ : ℝ, |compactBistableExt f z₁ - compactBistableExt f z₂| ≤ K_f * |z₁ - z₂|)
    (hd_f : ∀ z : ℝ, z ≤ 2 * δ₀ ∨ 1 - 2 * δ₀ ≤ z → deriv (compactBistableExt f) z ≤ -β)
    (hκ₀ : ∀ s : ℝ, U s ∈ Icc δ₀ (1 - δ₀) → κ₀ ≤ deriv U s)
    (hσ_cond : K_f + β ≤ σ * β * κ₀)
    (hq₀ : 0 ≤ q₀) (hq₀_le : q₀ ≤ δ₀)
    (hu : IsGlobalDuhamelSolution (fun _ _ z ↦ f z) u₀ u)
    (hu_mem : ∀ t ≥ 0, ∀ x : ℝ, u t x ∈ Icc (0 : ℝ) 1)
    (hinit : ∀ x : ℝ, u₀ x ≤ U (x - ξ₀) + q₀) :
    ∀ t ≥ 0, ∀ x : ℝ, u t x ≤ waveSupersol U c ξ₀ σ β q₀ t x := by
  have hW_eq : waveSupersol U c ξ₀ σ β q₀ = waveSubsol U c ξ₀ σ β (-q₀) 0 := by
    ext t x; simp only [waveSupersol_apply, waveSubsol_apply]; ring_nf
  have hreg := waveSubsol_regularity (c_b := c) (ξ₀ := ξ₀) (σ := σ) (β := β) (q₀ := -q₀) (δ := 0)
    hf.continuousOn hU hβ.le
  rw [hW_eq]
  refine le_of_classical_supersolution_isGlobalDuhamelSolution hreg.1 hreg.2.1 hreg.2.2.1
    (fun t _ x ↦ ⟨(hreg.2.2.2.1 t x).1.differentiableAt, (hreg.2.2.2.1 t x).2.1⟩)
    hreg.2.2.2.2.1 hreg.2.2.2.2.2.1 hreg.2.2.2.2.2.2
    (fun t ht x ↦ by
      simpa [hW_eq] using waveSupersol_pde_ineq (ξ₀ := ξ₀) hf hU hU_pos hβ hσ hLip_f hd_f hκ₀
        hσ_cond hq₀ hq₀_le ht x)
    (hu.congr_compactBistableExt hf.contDiffOn hu_mem)
    (fun x ↦ by simpa [hW_eq] using hinit x)
    (fun _ _ ↦ ⟨max K_f 0, le_max_right _ _, fun t _ x ↦
      ((le_abs_self _).trans (hLip_f _ _)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))⟩)

end WaveBarriers

end TauCeti.PDE
