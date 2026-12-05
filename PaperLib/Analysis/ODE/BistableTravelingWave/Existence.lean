/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.BistableTravelingWave.Separatrix

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Existence, Uniqueness, Speed Sign, and Perturbation of Bistable Traveling Waves

Classical Aronson–Weinberger / Fife–McLeod existence, uniqueness, strict monotonicity, exponential
decay, exact speed-sign law, monotone comparison, `C¹([0, 1])` speed continuity, and small
linear-perturbation invading-wave theory for `-U'' - c U' = f(U)` with `U(-∞) = 0`, `U(+∞) = 1`.

## Main declarations

* `ODE.IsBistableTravelingWave`, `ODE.isBistableTravelingWave_iff_isUnitIntervalTravelingWave`,
  `ODE.tendsto_deriv_div_of_isBistableTravelingWave`,
  `ODE.tendsto_deriv_div_one_sub_of_isBistableTravelingWave`,
  `ODE.exists_exp_decay_atBot_of_isBistableTravelingWave`,
  `ODE.exists_exp_decay_atTop_of_isBistableTravelingWave`.
* `ODE.exists_isBistableTravelingWave`, `ODE.exists_unique_bistableTravelingWave`,
  `ODE.eq_speed_and_exists_unique_shift_of_isUnitIntervalTravelingWave`,
  `ODE.bistableWaveSpeed`, `ODE.bistableWaveProfile`,
  `ODE.isBistableTravelingWave_bistableWaveProfile`, `ODE.bistableWaveProfile_zero`,
  `ODE.eq_bistableWaveSpeed_of_isBistableTravelingWave`, `ODE.exists_shift_eq_bistableWaveProfile`,
  `ODE.bistableWaveSpeed_congr`, `ODE.bistableWaveSpeed_reflectBistable`.
* `ODE.bistableWaveSpeed_neg_iff`, `ODE.bistableWaveSpeed_eq_zero_iff`,
  `ODE.bistableWaveSpeed_pos_iff`, `ODE.bistableWaveSpeed_le_of_le`,
  `ODE.exists_abs_sub_bistableWaveSpeed_le`, `ODE.exists_rescaled_linear_perturbation_bistable`,
  `ODE.exists_invading_wave_linear_perturbation`.
* `ODE.isBistableTravelingWave_huxleyWave`, `ODE.bistableWaveSpeed_alleeCubic`,
  `ODE.bistableWaveProfile_alleeCubic_half`,
  `ODE.exists_bistableTravelingWave_witness_and_counterexamples`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

noncomputable section

namespace ODE

/-! ### 1. Monotone Bistable Traveling Waves, Automatic Monotonicity, and Decay -/
section BistableTravelingWave

private lemma reflect_unitIntervalTravelingWave {f : ℝ → ℝ} {c : ℝ} {U : ℝ → ℝ}
    (hU : IsUnitIntervalTravelingWave f c U) :
    IsUnitIntervalTravelingWave (reflectBistable f) (-c) (reflectWave U) :=
  ⟨isDampedSecondOrderSolution_reflectWave_iff.mpr hU.1,
    fun s ↦ by
      have hm := hU.2.1 (-s); rw [reflectWave_apply]
      exact ⟨by linarith [hm.2], by linarith [hm.1]⟩,
    by simpa [reflectWave_def] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (hU.2.2.2.comp tendsto_neg_atBot_atTop),
    by simpa [reflectWave_def] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (hU.2.2.1.comp tendsto_neg_atTop_atBot)⟩

private lemma exists_le_eq_of_tendsto_atBot {u : ℝ → ℝ} {y s₁ : ℝ} (hcont : Continuous u)
    (hbot : Tendsto u atBot (𝓝 0)) (hy : 0 < y) (hs₁ : y ≤ u s₁) : ∃ s ≤ s₁, u s = y := by
  obtain ⟨sL, hsL_le, hsL_lt⟩ :=
    ((eventually_le_atBot s₁).and (hbot.eventually (Iio_mem_nhds hy))).exists
  obtain ⟨s, hs_mem, hsu⟩ := intermediate_value_Icc hsL_le hcont.continuousOn ⟨hsL_lt.le, hs₁⟩
  exact ⟨s, hs_mem.2, hsu⟩

/-- A **monotone bistable traveling wave** `(c, U)` for `f : ℝ → ℝ` is a unit-interval traveling
wave with strictly positive derivative everywhere and vanishing derivative limits at `±∞`. -/
def IsBistableTravelingWave (f : ℝ → ℝ) (c : ℝ) (U : ℝ → ℝ) : Prop :=
  IsUnitIntervalTravelingWave f c U ∧ (∀ s : ℝ, 0 < deriv U s) ∧
    Tendsto (deriv U) atBot (𝓝 0) ∧ Tendsto (deriv U) atTop (𝓝 0)

theorem isBistableTravelingWave_def (f : ℝ → ℝ) (c : ℝ) (U : ℝ → ℝ) :
    IsBistableTravelingWave f c U =
      (IsUnitIntervalTravelingWave f c U ∧ (∀ s : ℝ, 0 < deriv U s) ∧
        Tendsto (deriv U) atBot (𝓝 0) ∧ Tendsto (deriv U) atTop (𝓝 0)) := rfl

theorem isBistableTravelingWave_iff {f : ℝ → ℝ} {c : ℝ} {U : ℝ → ℝ} :
    IsBistableTravelingWave f c U ↔
      IsUnitIntervalTravelingWave f c U ∧ (∀ s : ℝ, 0 < deriv U s) ∧
        Tendsto (deriv U) atBot (𝓝 0) ∧ Tendsto (deriv U) atTop (𝓝 0) := Iff.rfl

namespace IsBistableTravelingWave
variable {f g : ℝ → ℝ} {c : ℝ} {U : ℝ → ℝ}
theorem unitWave (hU : IsBistableTravelingWave f c U) : IsUnitIntervalTravelingWave f c U := hU.1

theorem sol (hU : IsBistableTravelingWave f c U) : IsDampedSecondOrderSolution f c U := hU.1.1

theorem mem_Ioo (hU : IsBistableTravelingWave f c U) (s : ℝ) : U s ∈ Ioo (0 : ℝ) 1 := hU.1.2.1 s

theorem tendsto_atBot (hU : IsBistableTravelingWave f c U) : Tendsto U atBot (𝓝 0) := hU.1.2.2.1

theorem tendsto_atTop (hU : IsBistableTravelingWave f c U) : Tendsto U atTop (𝓝 1) := hU.1.2.2.2

theorem deriv_pos (hU : IsBistableTravelingWave f c U) (s : ℝ) : 0 < deriv U s := hU.2.1 s

theorem strictMono (hU : IsBistableTravelingWave f c U) : StrictMono U :=
  strictMono_of_deriv_pos hU.deriv_pos

theorem tendsto_deriv_atBot (hU : IsBistableTravelingWave f c U) :
    Tendsto (deriv U) atBot (𝓝 0) := hU.2.2.1

theorem tendsto_deriv_atTop (hU : IsBistableTravelingWave f c U) :
    Tendsto (deriv U) atTop (𝓝 0) := hU.2.2.2

/-- Every `IsBistableTravelingWave` is a positive unstable saddle branch at `(0, 0)`. -/
theorem isUnstableSaddleBranch (hU : IsBistableTravelingWave f c U) :
    IsUnstableSaddleBranch f c U :=
  ⟨hU.sol, hU.tendsto_atBot, hU.tendsto_deriv_atBot,
    0, fun s _ ↦ ⟨(hU.mem_Ioo s).1, hU.deriv_pos s⟩⟩

/-- Every `IsBistableTravelingWave` is a positive stable saddle branch at `(1, 0)`. -/
theorem isStableSaddleBranch (hU : IsBistableTravelingWave f c U) :
    IsStableSaddleBranch f c U :=
  ⟨hU.sol, hU.tendsto_atTop, hU.tendsto_deriv_atTop,
    0, fun s _ ↦ ⟨(hU.mem_Ioo s).2, hU.deriv_pos s⟩⟩

/-- The initial rising domain of any `IsBistableTravelingWave` is all of `ℝ`. -/
theorem saddleRisingDomain_eq_univ (hU : IsBistableTravelingWave f c U) :
    saddleRisingDomain U = univ :=
  eq_univ_of_forall fun _ t _ ↦ ⟨(hU.mem_Ioo t).1, hU.deriv_pos t⟩

/-- The range of any `IsBistableTravelingWave` is `(0, 1)`. -/
theorem image_saddleRisingDomain_eq_Ioo (hU : IsBistableTravelingWave f c U) :
    U '' saddleRisingDomain U = Ioo (0 : ℝ) 1 := by
  rw [hU.saddleRisingDomain_eq_univ, image_univ]; ext x
  refine ⟨fun ⟨s, hs⟩ ↦ hs ▸ hU.mem_Ioo s, fun hx ↦ ?_⟩
  obtain ⟨s₂, hs₂⟩ := (hU.tendsto_atTop.eventually (Ioi_mem_nhds hx.2)).exists
  obtain ⟨s, _, hsu⟩ := exists_le_eq_of_tendsto_atBot hU.sol.continuous hU.tendsto_atBot hx.1 hs₂.le
  exact ⟨s, hsu⟩

/-- Spatial translation preserves `IsBistableTravelingWave`. -/
theorem translate (hU : IsBistableTravelingWave f c U) (τ : ℝ) :
    IsBistableTravelingWave f c (fun s ↦ U (s + τ)) := by
  have hdeq : deriv (fun s ↦ U (s + τ)) = fun s ↦ deriv U (s + τ) :=
    funext fun s ↦ deriv_comp_add_const U τ s
  refine ⟨hU.unitWave.translate τ, fun s ↦ by rw [hdeq]; exact hU.deriv_pos (s + τ),
    by rw [hdeq]; exact hU.tendsto_deriv_atBot.comp (tendsto_id.atBot_add tendsto_const_nhds),
    by rw [hdeq]; exact hU.tendsto_deriv_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)⟩

/-- Congruence of `IsBistableTravelingWave` when `f` and `g` agree on `(0, 1)`. -/
theorem congr_of_eqOn (hU : IsBistableTravelingWave f c U) (hfg : EqOn f g (Ioo (0 : ℝ) 1)) :
    IsBistableTravelingWave g c U :=
  ⟨hU.unitWave.congr_of_eqOn hfg, hU.deriv_pos, hU.tendsto_deriv_atBot, hU.tendsto_deriv_atTop⟩

/-- Reflection symmetry `reflectWave` preserves `IsBistableTravelingWave`. -/
theorem reflect (hU : IsBistableTravelingWave f c U) :
    IsBistableTravelingWave (reflectBistable f) (-c) (reflectWave U) := by
  have hdeq : deriv (reflectWave U) = fun s ↦ deriv U (-s) :=
    funext fun s ↦ deriv_reflectWave (hU.sol.differentiable (-s))
  exact ⟨reflect_unitIntervalTravelingWave hU.1,
    fun s ↦ by rw [hdeq]; exact hU.deriv_pos (-s),
    by rw [hdeq]; exact hU.tendsto_deriv_atTop.comp tendsto_neg_atBot_atTop,
    by rw [hdeq]; exact hU.tendsto_deriv_atBot.comp tendsto_neg_atTop_atBot⟩
end IsBistableTravelingWave

private lemma eqOn_compactBistableExt (f : ℝ → ℝ) :
    EqOn f (compactBistableExt f) (Ioo (0 : ℝ) 1) :=
  fun _ hu ↦ (compactBistableExt_eq_of_mem_Icc f ⟨hu.1.le, hu.2.le⟩).symm

private lemma isCompactIntervalBistable_reflect_ext {f : ℝ → ℝ} {η : ℝ}
    (hf : IsCompactIntervalBistable f η) :
    IsCompactIntervalBistable (reflectBistable (compactBistableExt f)) (1 - η) :=
  isCompactIntervalBistable_of_isAlleeBistableNonlinearity
    (isAlleeBistableNonlinearity_reflectBistable_iff.mpr
      (isAlleeBistableNonlinearity_compactBistableExt hf))

private lemma exists_seq_mvt_deriv_zero_atTop {u : ℝ → ℝ} {L : ℝ}
    (hu : Differentiable ℝ u) (hlim : Tendsto u atTop (𝓝 L)) :
    ∃ ξ : ℕ → ℝ, Tendsto ξ atTop atTop ∧ Tendsto (fun n ↦ deriv u (ξ n)) atTop (𝓝 0) := by
  have hseq : ∀ n : ℕ, ∃ ξ ∈ Ioo (n : ℝ) ((n : ℝ) + 1), deriv u ξ = u ((n : ℝ) + 1) - u n :=
    fun n ↦ by
      obtain ⟨ξ, hξ, hs⟩ := exists_deriv_eq_slope u (by linarith : (n : ℝ) < (n : ℝ) + 1)
        hu.continuous.continuousOn hu.differentiableOn
      exact ⟨ξ, hξ, by simpa [show ((n : ℝ) + 1) - n = 1 by ring] using hs⟩
  choose ξ hξ_mem hξ_d using hseq
  exact ⟨ξ, tendsto_atTop_mono (fun n ↦ (hξ_mem n).1.le) tendsto_natCast_atTop_atTop, by
    simpa using ((hlim.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).sub
      (hlim.comp tendsto_natCast_atTop_atTop)).congr fun n ↦ (hξ_d n).symm⟩

private lemma exists_seq_mvt_deriv_zero_atBot {u : ℝ → ℝ} {L : ℝ}
    (hu : Differentiable ℝ u) (hlim : Tendsto u atBot (𝓝 L)) :
    ∃ ξ : ℕ → ℝ, Tendsto ξ atTop atBot ∧ Tendsto (fun n ↦ deriv u (ξ n)) atTop (𝓝 0) := by
  obtain ⟨ξ, hξ, hd⟩ := exists_seq_mvt_deriv_zero_atTop (hu.comp differentiable_neg)
    (hlim.comp tendsto_neg_atTop_atBot)
  exact ⟨fun n ↦ -ξ n, tendsto_neg_atTop_atBot.comp hξ, by
    simpa [fun n ↦ show deriv (u ∘ Neg.neg) (ξ n) = -deriv u (-ξ n) by
      simpa [Function.comp_def] using ((hu (-ξ n)).hasDerivAt.comp (ξ n) (hasDerivAt_neg _)).deriv]
      using hd.neg⟩

private lemma tendsto_of_monotone_seq_atTop {E : ℝ → ℝ} {L : ℝ} {ζ : ℕ → ℝ} (hmono : Monotone E)
    (hζ : Tendsto ζ atTop atTop) (hlim : Tendsto (fun n ↦ E (ζ n)) atTop (𝓝 L)) :
    (∀ s, E s ≤ L) ∧ Tendsto E atTop (𝓝 L) := by
  have hle : ∀ s, E s ≤ L := fun s ↦
    ge_of_tendsto hlim ((hζ.eventually (Ici_mem_atTop s)).mono fun _ hn ↦ hmono hn)
  have ht := tendsto_atTop_ciSup hmono ⟨L, by rintro _ ⟨s, rfl⟩; exact hle s⟩
  exact ⟨hle, tendsto_nhds_unique (ht.comp hζ) hlim ▸ ht⟩

private lemma tendsto_of_monotone_seq_atBot {E : ℝ → ℝ} {L : ℝ} {ξ : ℕ → ℝ} (hmono : Monotone E)
    (hξ : Tendsto ξ atTop atBot) (hlim : Tendsto (fun n ↦ E (ξ n)) atTop (𝓝 L)) :
    (∀ s, L ≤ E s) ∧ Tendsto E atBot (𝓝 L) := by
  obtain ⟨hle, htop⟩ := tendsto_of_monotone_seq_atTop (E := fun s ↦ -E (-s)) (L := -L)
    (ζ := fun n ↦ -ξ n) (fun _ _ hab ↦ neg_le_neg (hmono (neg_le_neg hab)))
    (tendsto_neg_atBot_atTop.comp hξ) (by simpa using hlim.neg)
  exact ⟨fun s ↦ by simpa using neg_le_neg (hle (-s)),
    by simpa using (htop.comp tendsto_neg_atBot_atTop).neg⟩

private lemma tendsto_zero_of_sq_div_two {g : ℝ → ℝ} {l : Filter ℝ}
    (h : Tendsto (fun s ↦ (g s) ^ 2 / 2) l (𝓝 0)) : Tendsto g l (𝓝 0) :=
  Metric.tendsto_nhds.mpr fun ε hε ↦ (Metric.tendsto_nhds.mp h (ε ^ 2 / 2) (by positivity)).mono
    fun s hs ↦ by
      rw [dist_zero_right, Real.norm_eq_abs] at hs ⊢; rw [abs_of_nonneg (by positivity)] at hs
      nlinarith [sq_abs (g s), abs_nonneg (g s)]

private lemma energy_tendsto_zero_atBot {f : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ}
    (hcont : Continuous f) (hu : IsUnstableSaddleBranch f c u) :
    Tendsto (fun t ↦ dampedMechanicalEnergy f (u t) (deriv u t)) atBot (𝓝 0) := by
  simpa [dampedMechanicalEnergy_def, dampedPotential_zero, Function.comp_def] using
    ((hu.tendsto_deriv_atBot.pow 2).div_const 2).add
      (((continuous_dampedPotential hcont).continuousAt (x := 0)).tendsto.comp hu.tendsto_atBot)

private lemma exists_gt_lt_of_hasDerivAt_neg {g : ℝ → ℝ} {s₀ d b : ℝ} (hsb : s₀ < b)
    (hg : HasDerivAt g d s₀) (hd : d < 0) : ∃ t ∈ Ioo s₀ b, g t < g s₀ := by
  have hne : (𝓝[Ioo s₀ b] s₀).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hsb.ne]; exact left_mem_Icc.mpr hsb.le
  obtain ⟨t, ht_sl, ht_mem⟩ := ((((hasDerivAt_iff_tendsto_slope.mp hg).mono_left
    (nhdsWithin_mono s₀ fun x (hx : x ∈ Ioo s₀ b) ↦ ne_of_gt hx.1)).eventually
    (Iio_mem_nhds hd)).and self_mem_nhdsWithin).exists
  rw [slope_def_field] at ht_sl
  exact ⟨t, ht_mem, sub_neg.mp
    ((div_neg_iff.mp ht_sl).resolve_left fun h ↦ (sub_pos.mpr ht_mem.1).not_gt h.2).1⟩

private lemma isBistableTravelingWave_of_unitWave_nonpos {f : ℝ → ℝ} {η c : ℝ} {U : ℝ → ℝ}
    (hf : IsCompactIntervalBistable f η) (hc : c ≤ 0) (hU : IsUnitIntervalTravelingWave f c U) :
    IsBistableTravelingWave f c U := by
  let E : ℝ → ℝ := fun s ↦ dampedMechanicalEnergy f (U s) (deriv U s)
  have hE_mono : Monotone E := fun s₁ s₂ hle ↦ by
    have := dampedMechanicalEnergy_sub_eq_of_continuousOn hf.continuousOn hU.1 hU.2.1 s₁ s₂
    have : 0 ≤ ∫ s in s₁..s₂, (deriv U s) ^ 2 :=
      intervalIntegral.integral_nonneg hle fun s _ ↦ sq_nonneg (deriv U s)
    dsimp [E]; nlinarith
  have hFU : ∀ {a : ℝ} {l : Filter ℝ}, a ∈ Icc (0 : ℝ) 1 → Tendsto U l (𝓝 a) →
      Tendsto (fun s ↦ dampedPotential f (U s)) l (𝓝 (dampedPotential f a)) := fun ha hlim ↦ by
    simpa [Function.comp_def] using (continuousOn_dampedPotential hf.continuousOn _ ha).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
        (.of_forall fun s ↦ ⟨(hU.2.1 s).1.le, (hU.2.1 s).2.le⟩))
  have hFU_bot : Tendsto (fun s ↦ dampedPotential f (U s)) atBot (𝓝 0) :=
    dampedPotential_zero f ▸ hFU (left_mem_Icc.mpr zero_le_one) hU.2.2.1
  have hFU_top := hFU (right_mem_Icc.mpr zero_le_one) hU.2.2.2
  obtain ⟨ξ, hξ_bot, hξ_d⟩ := exists_seq_mvt_deriv_zero_atBot hU.1.differentiable hU.2.2.1
  obtain ⟨ζ, hζ_top, hζ_d⟩ := exists_seq_mvt_deriv_zero_atTop hU.1.differentiable hU.2.2.2
  obtain ⟨hE_nn, hE_bot⟩ := tendsto_of_monotone_seq_atBot hE_mono hξ_bot
    (by simpa [E, dampedMechanicalEnergy_def] using
      (((hξ_d.pow 2).div_const 2).add (hFU_bot.comp hξ_bot)))
  obtain ⟨_, hE_top⟩ := tendsto_of_monotone_seq_atTop hE_mono hζ_top
    (by simpa [E, dampedMechanicalEnergy_def] using
      (((hζ_d.pow 2).div_const 2).add (hFU_top.comp hζ_top)))
  refine ⟨hU, fun s₀ ↦ not_le.mp fun hle ↦ ?_,
    tendsto_zero_of_sq_div_two (by simpa [E, dampedMechanicalEnergy_def] using hE_bot.sub hFU_bot),
    tendsto_zero_of_sq_div_two (by simpa [E, dampedMechanicalEnergy_def] using hE_top.sub hFU_top)⟩
  obtain ⟨s₁, hs₁_neg⟩ : ∃ s₁, deriv U s₁ < 0 :=
    (lt_or_eq_of_le hle).elim (fun h ↦ ⟨s₀, h⟩) fun heq ↦ by
      have hE := hE_nn s₀; dsimp [E] at hE; rw [dampedMechanicalEnergy_def, heq] at hE
      have hU_gt : η < U s₀ := not_le.mp fun hη ↦ by
        linarith [dampedPotential_lt_zero hf ⟨(hU.2.1 s₀).1, hη⟩]
      obtain ⟨s₁, _, hs₁⟩ := exists_gt_lt_of_hasDerivAt_neg (lt_add_one s₀)
        (hU.1.hasDerivAt_deriv s₀) (by
          rw [heq, mul_zero, zero_sub]
          exact neg_lt_zero.mpr (hf.pos_of_mem_Ioo_right ⟨hU_gt, (hU.2.1 s₀).2⟩))
      exact ⟨s₁, heq ▸ hs₁⟩
  obtain ⟨s₂, hs₂_gtU, hs₂_gts⟩ :=
    ((hU.2.2.2.eventually (Ioi_mem_nhds (hU.2.1 s₁).2)).and (Ioi_mem_atTop s₁)).exists
  obtain ⟨sMin, hsMin_mem, hsMin_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hs₂_gts.le) hU.1.continuous.continuousOn
  have hsMin_gt : s₁ < sMin := lt_of_le_of_ne hsMin_mem.1 fun heq ↦ by
    obtain ⟨t, ht_mem, ht_lt⟩ := exists_gt_lt_of_hasDerivAt_neg hs₂_gts (hU.1.hasDerivAt s₁) hs₁_neg
    linarith [show U s₁ ≤ U t from heq ▸ hsMin_min ⟨ht_mem.1.le, ht_mem.2.le⟩]
  have hsMin_lt : sMin < s₂ := lt_of_le_of_ne hsMin_mem.2 fun heq ↦ by
    linarith [show U s₂ ≤ U s₁ from heq ▸ hsMin_min (left_mem_Icc.mpr hs₂_gts.le)]
  have hd_zero : deriv U sMin = 0 :=
    (hsMin_min.isLocalMin (Icc_mem_nhds hsMin_gt hsMin_lt)).deriv_eq_zero
  have hdd_nn : 0 ≤ -c * deriv U sMin - f (U sMin) := not_lt.mp fun hdd_neg ↦ by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      (((hasDerivAt_iff_tendsto_slope.mp (hU.1.hasDerivAt_deriv sMin)).mono_left
        (nhdsWithin_mono sMin fun x (hx : x ∈ Ioo sMin s₂) ↦ ne_of_gt hx.1)).eventually
        (Iio_mem_nhds hdd_neg)))
    let t := min (sMin + δ / 2) s₂; have ht_gt : sMin < t := lt_min (by linarith) hsMin_lt
    have hanti := strictAntiOn_of_deriv_neg (convex_Icc sMin t) hU.1.continuous.continuousOn
      fun x hx ↦ by
        rw [interior_Icc] at hx
        have hx_sl := hδ (y := x) (by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
          linarith [hx.2, min_le_left (sMin + δ / 2) s₂]) ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩
        rw [slope_def_field, hd_zero, sub_zero] at hx_sl
        exact ((div_neg_iff.mp hx_sl).resolve_left fun h ↦ (sub_pos.mpr hx.1).not_gt h.2).1
    exact lt_irrefl _ ((hanti (left_mem_Icc.mpr ht_gt.le) (right_mem_Icc.mpr ht_gt.le)
      ht_gt).trans_le (hsMin_min ⟨hsMin_gt.le.trans ht_gt.le, min_le_right _ _⟩))
  rw [hd_zero, mul_zero, zero_sub] at hdd_nn
  have hU_le_η : U sMin ≤ η := not_lt.mp fun hgt ↦ by
    linarith [hf.pos_of_mem_Ioo_right ⟨hgt, (hU.2.1 sMin).2⟩]
  have hE := hE_nn sMin; dsimp [E] at hE; rw [dampedMechanicalEnergy_def, hd_zero] at hE
  linarith [dampedPotential_lt_zero hf ⟨(hU.2.1 sMin).1, hU_le_η⟩]

/-- **Automatic strict monotonicity and saddle-branch regularity**: for any compact-interval
bistable nonlinearity `f`, every `IsUnitIntervalTravelingWave f c U` is automatically strictly
increasing with `deriv U → 0` at `±∞`, i.e., `IsBistableTravelingWave f c U`. -/
theorem isBistableTravelingWave_iff_isUnitIntervalTravelingWave {f : ℝ → ℝ} {η c : ℝ}
    {U : ℝ → ℝ} (hf : IsCompactIntervalBistable f η) :
    IsBistableTravelingWave f c U ↔ IsUnitIntervalTravelingWave f c U := by
  refine ⟨fun h ↦ h.1, fun hU ↦ (le_or_gt c 0).elim
    (fun hc ↦ isBistableTravelingWave_of_unitWave_nonpos hf hc hU) fun hc ↦ ?_⟩
  have hback := (isBistableTravelingWave_of_unitWave_nonpos
    (isCompactIntervalBistable_reflect_ext hf) (by linarith)
    (reflect_unitIntervalTravelingWave (hU.congr_of_eqOn (eqOn_compactBistableExt f)))).reflect
  rw [reflectBistable_reflectBistable, neg_neg, reflectWave_reflectWave] at hback
  exact hback.congr_of_eqOn (eqOn_compactBistableExt f).symm

/-- Asymptotic exponential slope at `-∞` for any bistable traveling wave:
`U'(s) / U(s) → dampedRoot1 c (derivWithin f (Icc 0 1) 0)` as `s → -∞`. -/
theorem tendsto_deriv_div_of_isBistableTravelingWave {f : ℝ → ℝ} {η c : ℝ} {U : ℝ → ℝ}
    (hf : IsCompactIntervalBistable f η) (hU : IsBistableTravelingWave f c U) :
    Tendsto (fun s ↦ deriv U s / U s) atBot (𝓝 (dampedRoot1 c (derivWithin f (Icc 0 1) 0))) := by
  have hd0 := deriv_compactBistableExt_of_mem_Icc hf.contDiffOn (left_mem_Icc.mpr zero_le_one)
  rw [← hd0]
  exact tendsto_deriv_div_of_isUnstableSaddleBranch (contDiff_compactBistableExt hf.contDiffOn)
    ((compactBistableExt_eq_of_mem_Icc f (left_mem_Icc.mpr zero_le_one)).trans hf.zero_eq_zero)
    (hd0.symm ▸ hf.deriv_neg_at_zero)
    (hU.congr_of_eqOn (eqOn_compactBistableExt f)).isUnstableSaddleBranch

/-- Asymptotic exponential slope at `+∞` for any bistable traveling wave:
`U'(s) / (1 - U(s)) → -dampedRoot2 c (derivWithin f (Icc 0 1) 1)` as `s → +∞`. -/
theorem tendsto_deriv_div_one_sub_of_isBistableTravelingWave {f : ℝ → ℝ} {η c : ℝ} {U : ℝ → ℝ}
    (hf : IsCompactIntervalBistable f η) (hU : IsBistableTravelingWave f c U) :
    Tendsto (fun s ↦ deriv U s / (1 - U s)) atTop
      (𝓝 (-dampedRoot2 c (derivWithin f (Icc 0 1) 1))) := by
  have hd1 := deriv_compactBistableExt_of_mem_Icc hf.contDiffOn (right_mem_Icc.mpr zero_le_one)
  rw [← hd1]
  exact tendsto_deriv_div_one_sub_of_isStableSaddleBranch
    (contDiff_compactBistableExt hf.contDiffOn)
    ((compactBistableExt_eq_of_mem_Icc f (right_mem_Icc.mpr zero_le_one)).trans hf.one_eq_zero)
    (hd1.symm ▸ hf.deriv_neg_at_one)
    (hU.congr_of_eqOn (eqOn_compactBistableExt f)).isStableSaddleBranch

/-- **Exponential decay at `-∞`**: for any rate `0 < μ < dampedRoot1 c (f'_{[0,1]}(0))`,
`U(s) ≤ C * exp (μ * s)` and `U'(s) ≤ C * exp (μ * s)` for all `s ≤ 0`. -/
theorem exists_exp_decay_atBot_of_isBistableTravelingWave {f : ℝ → ℝ} {η c μ : ℝ} {U : ℝ → ℝ}
    (hf : IsCompactIntervalBistable f η) (hU : IsBistableTravelingWave f c U)
    (hμ : 0 < μ) (hμ_lt : μ < dampedRoot1 c (derivWithin f (Icc 0 1) 0)) :
    ∃ C > 0, ∀ s ≤ (0 : ℝ), U s ≤ C * Real.exp (μ * s) ∧ deriv U s ≤ C * Real.exp (μ * s) := by
  set r₁ := dampedRoot1 c (derivWithin f (Icc 0 1) 0)
  have hlim := tendsto_deriv_div_of_isBistableTravelingWave hf hU
  obtain ⟨s₁, hs₁⟩ := eventually_atBot.mp (hlim.eventually (Ioi_mem_nhds hμ_lt))
  obtain ⟨s₂, hs₂⟩ := eventually_atBot.mp (hlim.eventually (Iio_mem_nhds (lt_add_one r₁)))
  let s₀ := min 0 (min s₁ s₂)
  have hmono : MonotoneOn (fun s ↦ Real.exp (-μ * s) * U s) (Iic s₀) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic s₀)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        hU.sol.continuous).continuousOn
      (f' := fun s ↦ Real.exp (-μ * s) * (deriv U s - μ * U s))
      (fun s _ ↦ (((((hasDerivAt_id s).const_mul (-μ)).exp).mul (hU.sol.hasDerivAt s)).congr_deriv
        (by simp only [id_eq]; ring)).hasDerivWithinAt)
      fun s hs ↦ mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr ((lt_div_iff₀ (hU.mem_Ioo s).1).mp
        (hs₁ s ((interior_subset hs).trans ((min_le_right _ _).trans (min_le_left _ _))))).le)
  have hC1 : ∀ s ≤ (0 : ℝ), U s ≤ Real.exp (-μ * s₀) * Real.exp (μ * s) := fun s _ ↦ by
    rcases le_or_gt s s₀ with hle | hgt
    · have hprod := mul_le_mul_of_nonneg_right ((hmono hle le_rfl hle).trans
        (mul_le_of_le_one_right (Real.exp_pos _).le (hU.mem_Ioo s₀).2.le)) (Real.exp_pos (μ * s)).le
      rwa [mul_assoc, mul_comm (U s), ← mul_assoc, ← Real.exp_add,
        show -μ * s + μ * s = 0 by ring, Real.exp_zero, one_mul] at hprod
    · exact (hU.mem_Ioo s).2.le.trans (by rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hU.sol.continuous_deriv.continuousOn (s := Icc s₀ 0))
  let K : ℝ := max (max 1 (r₁ + 1)) (max M 0)
  have hK_ge1 : 1 ≤ K := (le_max_left 1 (r₁ + 1)).trans (le_max_left _ _)
  refine ⟨K * Real.exp (-μ * s₀), mul_pos (by linarith) (Real.exp_pos _), fun s hs ↦ ⟨?_, ?_⟩⟩
  · have := mul_pos (Real.exp_pos (-μ * s₀)) (Real.exp_pos (μ * s)); have := hC1 s hs; nlinarith
  · rcases le_or_gt s s₀ with hle | hgt
    · have := ((div_lt_iff₀ (hU.mem_Ioo s).1).mp
        (hs₂ s (hle.trans ((min_le_right _ _).trans (min_le_right _ _))))).le
      have : r₁ + 1 ≤ K := (le_max_right 1 (r₁ + 1)).trans (le_max_left _ _)
      have := mul_pos (Real.exp_pos (-μ * s₀)) (Real.exp_pos (μ * s))
      have := hC1 s hs; nlinarith [hμ.trans hμ_lt]
    · have hbd : deriv U s ≤ K := (((le_abs_self _).trans
        (by simpa [Real.norm_eq_abs] using hM s ⟨hgt.le, hs⟩)).trans (le_max_left M 0)).trans
          (le_max_right _ _)
      have : 1 ≤ Real.exp (-μ * s₀) * Real.exp (μ * s) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      nlinarith [hbd, hK_ge1]

private lemma derivWithin_reflect_ext_zero {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 1)) :
    derivWithin (reflectBistable (compactBistableExt f)) (Icc 0 1) 0 =
      derivWithin f (Icc 0 1) 1 := by
  have hcd := contDiff_reflectBistable (contDiff_compactBistableExt hf)
  rw [((hcd.differentiable one_ne_zero 0).hasDerivAt.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one)),
    deriv_reflectBistable ((contDiff_compactBistableExt hf).differentiable one_ne_zero _),
    sub_zero, deriv_compactBistableExt_of_mem_Icc hf (right_mem_Icc.mpr zero_le_one)]

/-- **Exponential decay at `+∞`**: for any rate `0 < ν < -dampedRoot2 c (f'_{[0,1]}(1))`,
`1 - U(s) ≤ C * exp (-ν * s)` and `U'(s) ≤ C * exp (-ν * s)` for all `s ≥ 0`. -/
theorem exists_exp_decay_atTop_of_isBistableTravelingWave {f : ℝ → ℝ} {η c ν : ℝ} {U : ℝ → ℝ}
    (hf : IsCompactIntervalBistable f η) (hU : IsBistableTravelingWave f c U)
    (hν : 0 < ν) (hν_lt : ν < -dampedRoot2 c (derivWithin f (Icc 0 1) 1)) :
    ∃ C > 0, ∀ s ≥ (0 : ℝ),
      1 - U s ≤ C * Real.exp (-ν * s) ∧ deriv U s ≤ C * Real.exp (-ν * s) := by
  obtain ⟨C, hC, hbd⟩ := exists_exp_decay_atBot_of_isBistableTravelingWave
    (isCompactIntervalBistable_reflect_ext hf)
    (hU.congr_of_eqOn (eqOn_compactBistableExt f)).reflect hν
    (by rw [derivWithin_reflect_ext_zero hf.contDiffOn, dampedRoot1_neg_eq_neg_dampedRoot2]
        exact hν_lt)
  refine ⟨C, hC, fun s hs ↦ ?_⟩
  have h := hbd (-s) (by linarith)
  rw [reflectWave_apply, deriv_reflectWave (hU.sol.differentiable _), neg_neg] at h
  simpa [mul_neg, neg_mul] using h

end BistableTravelingWave

/-! ### 2. Shooting Construction, Existence, and Uniqueness -/
section ExistenceAndUniqueness

private lemma exists_first_zero_deriv_nonpos {g : ℝ → ℝ} {a x₁ : ℝ}
    (ha : 0 < a) (hpos : ∀ x ∈ Ioo 0 a, 0 < g x) (hx₁_pos : 0 < x₁) (hx₁_le : g x₁ ≤ 0)
    (hcont : ∀ x ∈ Ioo 0 x₁, ContinuousAt g x) (hcont1 : ContinuousAt g x₁) :
    ∃ xStar ∈ Icc (min a x₁) x₁, g xStar = 0 ∧ ∀ d : ℝ, HasDerivAt g d xStar → d ≤ 0 := by
  let S : Set ℝ := {x ∈ Ioc 0 x₁ | g x ≤ 0}
  have hS_ne : S.Nonempty := ⟨x₁, ⟨hx₁_pos, le_rfl⟩, hx₁_le⟩
  have hS_lb : ∀ x ∈ S, min a x₁ ≤ x := fun x hx ↦ not_lt.mp fun hlt ↦
    hx.2.not_gt (hpos x ⟨hx.1.1, hlt.trans_le (min_le_left _ _)⟩)
  let xStar := sInf S
  have hxStar_ge : min a x₁ ≤ xStar := le_csInf hS_ne hS_lb
  have hxStar_pos : 0 < xStar := (lt_min ha hx₁_pos).trans_le hxStar_ge
  have hxStar_le : xStar ≤ x₁ := csInf_le ⟨min a x₁, hS_lb⟩ ⟨⟨hx₁_pos, le_rfl⟩, hx₁_le⟩
  have hcontStar : ContinuousAt g xStar :=
    (eq_or_lt_of_le hxStar_le).elim (fun h ↦ h ▸ hcont1) fun h ↦ hcont xStar ⟨hxStar_pos, h⟩
  have hpos_left : ∀ x ∈ Ioo 0 xStar, 0 < g x := fun x hx ↦ not_le.mp fun hle ↦
    (csInf_le ⟨min a x₁, hS_lb⟩ ⟨⟨hx.1, hx.2.le.trans hxStar_le⟩, hle⟩).not_gt hx.2
  have hne : (𝓝[Ioo 0 xStar] xStar).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hxStar_pos.ne]
    exact right_mem_Icc.mpr hxStar_pos.le
  have hg_zero : g xStar = 0 := le_antisymm (not_lt.mp fun hgt ↦ by
    obtain ⟨r, _, hr⟩ := Metric.continuousAt_iff.mp hcontStar (g xStar) hgt
    obtain ⟨x, hxS, _⟩ := exists_lt_of_csInf_lt hS_ne (show xStar < xStar + r by linarith)
    have hval := hr (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le ⟨min a x₁, hS_lb⟩ hxS))]; linarith)
    rw [Real.dist_eq, abs_lt] at hval; linarith [hxS.2])
    (ge_of_tendsto (hcontStar.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioo 0 xStar)))
      (eventually_of_mem self_mem_nhdsWithin fun x hx ↦ (hpos_left x hx).le))
  refine ⟨xStar, ⟨hxStar_ge, hxStar_le⟩, hg_zero, fun d hd ↦ not_lt.mp fun hpos_d ↦ ?_⟩
  obtain ⟨x, hx_sl, hx_mem⟩ := ((((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono xStar fun y (hy : y ∈ Ioo 0 xStar) ↦ ne_of_lt hy.2)).eventually
    (Ioi_mem_nhds hpos_d)).and self_mem_nhdsWithin).exists
  rw [slope_def_field, hg_zero, sub_zero] at hx_sl
  linarith [((div_pos_iff.mp hx_sl).resolve_left fun h' ↦ (sub_neg.mpr hx_mem.2).not_gt h'.2).1,
    hpos_left x hx_mem]

private lemma mem_image_saddleRisingDomain_eta_of_ne_univ {f : ℝ → ℝ} {η c : ℝ} {K : ℝ≥0}
    {u : ℝ → ℝ} (hf : IsAlleeBistableNonlinearity f η) (hLip : LipschitzWith K f)
    (hu : IsUnstableSaddleBranch f c u) (hne : saddleRisingDomain u ≠ univ) :
    η ∈ u '' saddleRisingDomain u := by
  have hcb := isCompactIntervalBistable_of_isAlleeBistableNonlinearity hf
  obtain ⟨s₀, hs₀⟩ := hu.exists_pos_tail
  have hdom_bdd : BddAbove (saddleRisingDomain u) := by
    obtain ⟨r, hr⟩ : (saddleRisingDomain u)ᶜ.Nonempty :=
      nonempty_compl.mpr hne
    exact ⟨r, fun s hs ↦ not_lt.mp fun hgt ↦ hr (saddleRisingDomain_lower hs hgt.le)⟩
  let sMax := sSup (saddleRisingDomain u)
  have hIio : Iio sMax ⊆ saddleRisingDomain u := fun t ht ↦ by
    obtain ⟨r, hr, htr⟩ := exists_lt_of_lt_csSup ⟨s₀, hs₀⟩ ht
    exact saddleRisingDomain_lower hr htr.le
  have hnot_mem : sMax ∉ saddleRisingDomain u := fun hmem ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
      (isOpen_saddleRisingDomain hu.sol.continuous hu.sol.continuous_deriv) sMax hmem
    linarith [le_csSup hdom_bdd (hball (a := sMax + δ / 2) (by
      rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hδ)]; linarith))]
  have hu_pos : 0 < u sMax := (hIio (sub_one_lt sMax) _ le_rfl).1.trans_le (ge_of_tendsto
    ((hu.sol.continuous.continuousAt (x := sMax)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio sMax)))
    (eventually_of_mem (Ioo_mem_nhdsLT (sub_one_lt sMax)) fun t hm ↦
      (strictMonoOn_saddleRisingDomain hu.sol.differentiable (hIio (sub_one_lt sMax))
        (hIio hm.2) hm.1).le))
  have hdu_zero : deriv u sMax = 0 := le_antisymm
    (not_lt.mp fun hpos ↦ hnot_mem fun t ht ↦ (eq_or_lt_of_le ht).elim
      (fun h ↦ h ▸ ⟨hu_pos, hpos⟩) (fun h ↦ hIio h t le_rfl))
    (ge_of_tendsto ((hu.sol.continuous_deriv.continuousAt (x := sMax)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio sMax)))
      (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hIio ht t le_rfl).2.le))
  have hf_nn : 0 ≤ f (u sMax) := by
    have hnp : -c * deriv u sMax - f (u sMax) ≤ 0 := le_of_tendsto
      ((hasDerivAt_iff_tendsto_slope.mp (hu.sol.hasDerivAt_deriv sMax)).mono_left
        (nhdsWithin_mono sMax fun x (hx : x ∈ Iio sMax) ↦ ne_of_lt hx))
      (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ by
        rw [slope_def_field, hdu_zero, sub_zero]
        exact div_nonpos_of_nonneg_of_nonpos (hIio ht t le_rfl).2.le (sub_neg.mpr ht).le)
    rw [hdu_zero, mul_zero, zero_sub] at hnp; linarith
  have hu_gt_η : η < u sMax := not_le.mp fun hle ↦ (eq_or_lt_of_le hle).elim
    (fun heq ↦ by
      have hueq := eq_of_isDampedSecondOrderSolution hLip hu.sol
        (isDampedSecondOrderSolution_const c hcb.eta_eq_zero) (s₀ := sMax) heq (by simp [hdu_zero])
      linarith [hcb.eta_pos, tendsto_nhds_unique hu.tendsto_atBot
        (by rw [hueq]; exact tendsto_const_nhds : Tendsto u atBot (𝓝 η))])
    fun hlt ↦ (hcb.neg_of_mem_Ioo_left ⟨hu_pos, hlt⟩).not_ge hf_nn
  obtain ⟨s, hs_le, hsu⟩ := exists_le_eq_of_tendsto_atBot hu.sol.continuous hu.tendsto_atBot
    hcb.eta_pos hu_gt_η.le
  exact ⟨s, hIio (lt_of_le_of_ne hs_le fun h ↦ by rw [h] at hsu; linarith), hsu⟩

private lemma exists_seq_energy_tendsto_of_strictMono_lt {f : ℝ → ℝ} {η c : ℝ} {u : ℝ → ℝ}
    (hf : IsAlleeBistableNonlinearity f η) (hu : IsUnstableSaddleBranch f c u)
    (huniv : saddleRisingDomain u = univ) (hlt : ∀ s, u s < η) :
    let L := ⨆ s, u s
    StrictMono u ∧ BddAbove (range u) ∧ L ∈ Ioc 0 η ∧ Tendsto u atTop (𝓝 L) ∧
      ∃ ξ : ℕ → ℝ, Tendsto ξ atTop atTop ∧
        Tendsto (fun n ↦ dampedMechanicalEnergy f (u (ξ n)) (deriv u (ξ n)))
          atTop (𝓝 (dampedPotential f L)) := by
  have hcont : Continuous f := (isAlleeBistableNonlinearity_iff.mp hf).2.2.1.continuous
  have hmono : StrictMono u := by
    have := strictMonoOn_saddleRisingDomain hu.sol.differentiable
    rwa [huniv, strictMonoOn_univ] at this
  have hbdd : BddAbove (range u) := ⟨η, by rintro _ ⟨s, rfl⟩; exact (hlt s).le⟩
  have htop : Tendsto u atTop (𝓝 (⨆ s, u s)) := tendsto_atTop_ciSup hmono.monotone hbdd
  obtain ⟨ξ, hξ_top, hξ_d⟩ := exists_seq_mvt_deriv_zero_atTop hu.sol.differentiable htop
  have h0_pos : 0 < u 0 := ((by rw [huniv]; trivial : (0 : ℝ) ∈ saddleRisingDomain u) 0 le_rfl).1
  refine ⟨hmono, hbdd, ⟨h0_pos.trans_le (le_ciSup hbdd 0), ciSup_le fun s ↦ (hlt s).le⟩,
    htop, ξ, hξ_top, ?_⟩
  simpa [dampedMechanicalEnergy_def, Function.comp_def] using ((hξ_d.pow 2).div_const 2).add
    ((continuous_dampedPotential hcont).continuousAt.tendsto.comp (htop.comp hξ_top))

private lemma exists_mem_image_saddleRisingDomain_eta_of_nonpos {f : ℝ → ℝ} {η c : ℝ} {K : ℝ≥0}
    {u : ℝ → ℝ} (hf : IsAlleeBistableNonlinearity f η) (hLip : LipschitzWith K f)
    (hc : c ≤ 0) (hu : IsUnstableSaddleBranch f c u) :
    η ∈ u '' saddleRisingDomain u ∧
      Real.sqrt (-2 * dampedPotential f η) ≤ phaseVelocityProfile u η := by
  have hcb := isCompactIntervalBistable_of_isAlleeBistableNonlinearity hf
  have hcont : Continuous f := (isAlleeBistableNonlinearity_iff.mp hf).2.2.1.continuous
  have hE_nn : ∀ s, 0 ≤ dampedMechanicalEnergy f (u s) (deriv u s) := fun s ↦
    le_of_tendsto (energy_tendsto_zero_atBot hcont hu) ((eventually_le_atBot s).mono fun t ht ↦ by
      have := dampedMechanicalEnergy_sub_eq hcont hu.sol t s
      have : 0 ≤ ∫ r in t..s, (deriv u r) ^ 2 :=
        intervalIntegral.integral_nonneg ht fun r _ ↦ sq_nonneg (deriv u r)
      nlinarith)
  have hmem_eta : η ∈ u '' saddleRisingDomain u := by
    by_cases huniv : saddleRisingDomain u = univ
    · obtain ⟨s₁, hs₁⟩ : ∃ s₁, η ≤ u s₁ := by
        by_contra hno; push Not at hno
        obtain ⟨_, _, hL_mem, _, ξ, _, hE_lim⟩ :=
          exists_seq_energy_tendsto_of_strictMono_lt hf hu huniv hno
        linarith [ge_of_tendsto hE_lim (.of_forall fun n ↦ hE_nn (ξ n)),
          dampedPotential_lt_zero hcb hL_mem]
      obtain ⟨s, _, hsu⟩ := exists_le_eq_of_tendsto_atBot hu.sol.continuous hu.tendsto_atBot
        hcb.eta_pos hs₁
      exact ⟨s, by rw [huniv]; trivial, hsu⟩
    · exact mem_image_saddleRisingDomain_eta_of_ne_univ hf hLip hu huniv
  obtain ⟨s_η, hs_η, hu_η⟩ := hmem_eta
  have hE := hE_nn s_η; rw [dampedMechanicalEnergy_def, hu_η] at hE
  refine ⟨⟨s_η, hs_η, hu_η⟩, ?_⟩
  rw [← hu_η, phaseVelocityProfile_eq_deriv hu.sol.differentiable hs_η, hu_η]
  exact (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq (hs_η s_η le_rfl).2.le)

private lemma tendsto_phaseVelocityProfile_eta_left {f : ℝ → ℝ} {η c : ℝ} {K : ℝ≥0} {u : ℝ → ℝ}
    (hf : IsAlleeBistableNonlinearity f η) (hLip : LipschitzWith K f) (hc : 0 ≤ c)
    (hu : IsUnstableSaddleBranch f c u) :
    Tendsto (phaseVelocityProfile u) (𝓝[<] η) (𝓝 (phaseVelocityProfile u η)) := by
  by_cases hmem : η ∈ u '' saddleRisingDomain u
  · exact (hasDerivAt_phaseVelocityProfile hu.sol hmem).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  · rw [show phaseVelocityProfile u η = 0 by
      rw [phaseVelocityProfile_def]; exact dite_eq_right hmem]
    have hcb := isCompactIntervalBistable_of_isAlleeBistableNonlinearity hf
    have hcont : Continuous f := (isAlleeBistableNonlinearity_iff.mp hf).2.2.1.continuous
    have huniv : saddleRisingDomain u = univ := not_ne_iff.mp fun hne ↦
      hmem (mem_image_saddleRisingDomain_eta_of_ne_univ hf hLip hu hne)
    have hu_lt_η : ∀ s, u s < η := fun s ↦ not_le.mp fun hge ↦
      let ⟨t, _, htu⟩ := exists_le_eq_of_tendsto_atBot hu.sol.continuous hu.tendsto_atBot
        hcb.eta_pos hge
      hmem ⟨t, by rw [huniv]; trivial, htu⟩
    obtain ⟨hmono, hbdd, hL_mem, hu_top, ξ, hξ_top, hE_ξ⟩ :=
      exists_seq_energy_tendsto_of_strictMono_lt hf hu huniv hu_lt_η
    have hsup_eq : ⨆ s, u s = η := le_antisymm hL_mem.2 (not_lt.mp fun hlt ↦ by
      obtain ⟨s, _, hsu⟩ := Ioo_subset_image_saddleRisingDomain_of_allee hf hLip hu
        (show ((⨆ s, u s) + η) / 2 ∈ Ioo 0 η from ⟨by linarith [hL_mem.1], by linarith⟩)
      linarith [le_ciSup hbdd s])
    rw [hsup_eq] at hu_top hE_ξ
    have hE_top : Tendsto (fun s ↦ dampedMechanicalEnergy f (u s) (deriv u s))
        atTop (𝓝 (dampedPotential f η)) := by
      simpa using (tendsto_of_monotone_seq_atTop
        (E := fun s ↦ -dampedMechanicalEnergy f (u s) (deriv u s))
        (antitone_dampedMechanicalEnergy hcont hc hu.sol).neg hξ_top hE_ξ.neg).2.neg
    have hd_top : Tendsto (deriv u) atTop (𝓝 0) := tendsto_zero_of_sq_div_two
      (by simpa [dampedMechanicalEnergy_def, Function.comp_def] using
        hE_top.sub ((continuous_dampedPotential hcont).continuousAt.tendsto.comp hu_top))
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨S, hS⟩ := eventually_atTop.mp (hd_top.eventually (Metric.ball_mem_nhds 0 hε))
    filter_upwards [Ioo_mem_nhdsLT (hu_lt_η S)] with x hx
    obtain ⟨s, hs_dom, hsu⟩ := Ioo_subset_image_saddleRisingDomain_of_allee hf hLip hu
      ⟨((by rw [huniv]; trivial : S ∈ saddleRisingDomain u) S le_rfl).1.trans hx.1, hx.2⟩
    rw [← hsu, phaseVelocityProfile_eq_deriv hu.sol.differentiable hs_dom]
    exact hS s (hmono.lt_iff_lt.mp (by rw [hsu]; exact hx.1)).le

private lemma phaseVelocityProfile_le_of_large_damping {f : ℝ → ℝ} {η M : ℝ} {K : ℝ≥0} {u : ℝ → ℝ}
    (hf : IsAlleeBistableNonlinearity f η) (hLip : LipschitzWith K f) (hM : 0 < M)
    (hu : IsUnstableSaddleBranch f M u) : phaseVelocityProfile u η ≤ ((K : ℝ) + 1) / M := by
  have hcb := isCompactIntervalBistable_of_isAlleeBistableNonlinearity hf
  let B : ℝ := ((K : ℝ) + 1) / M; have hB_pos : 0 < B := div_pos (by positivity) hM
  refine le_of_tendsto (tendsto_phaseVelocityProfile_eta_left hf hLip hM.le hu)
    (eventually_of_mem (Ioo_mem_nhdsLT hcb.eta_pos) fun x₀ hx₀ ↦ not_lt.mp fun hgt ↦ ?_)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((tendsto_phaseVelocityProfile_zero hu).eventually (Iio_mem_nhds hB_pos)))
  have hcont_g : ∀ x ∈ Ioo 0 η, ContinuousAt (fun t ↦ B - phaseVelocityProfile u t) x := fun x hx ↦
    continuousAt_const.sub (hasDerivAt_phaseVelocityProfile hu.sol
      (Ioo_subset_image_saddleRisingDomain_of_allee hf hLip hu hx)).continuousAt
  obtain ⟨xStar, hxStar_mem, hg_zero, hder_le⟩ := exists_first_zero_deriv_nonpos hδ_pos
    (fun x hx ↦ sub_pos.mpr
      (hδ (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2) hx.1))
    hx₀.1 (sub_nonpos.mpr hgt.le) (fun x hx ↦ hcont_g x ⟨hx.1, hx.2.trans hx₀.2⟩) (hcont_g x₀ hx₀)
  have hxStar_pos : 0 < xStar := (lt_min hδ_pos hx₀.1).trans_le hxStar_mem.1
  have hnp := hder_le _ ((hasDerivAt_const xStar B).sub (hasDerivAt_phaseVelocityProfile hu.sol
    (Ioo_subset_image_saddleRisingDomain_of_allee hf hLip hu
      ⟨hxStar_pos, hxStar_mem.2.trans_lt hx₀.2⟩)))
  have hf_ge : -(K : ℝ) ≤ f xStar := by
    have hL := hLip.dist_le_mul xStar 0
    rw [Real.dist_eq, Real.dist_eq, hcb.zero_eq_zero, sub_zero, sub_zero, abs_of_pos hxStar_pos]
      at hL
    linarith [(abs_le.mp (hL.trans (mul_le_of_le_one_right K.coe_nonneg
      ((hxStar_mem.2.trans_lt hx₀.2).le.trans hcb.eta_lt_one.le)))).1]
  rw [show phaseVelocityProfile u xStar = B by linarith] at hnp
  have : M * B = (K : ℝ) + 1 := by dsimp [B]; field_simp [hM.ne']
  have : -M - f xStar / B = (-(M * B) - f xStar) / B := by field_simp [hB_pos.ne']
  linarith [div_neg_of_neg_of_pos (show -(M * B) - f xStar < 0 by linarith) hB_pos]

private lemma glue_saddleBranches_at_eta {f : ℝ → ℝ} {η c : ℝ} {K : ℝ≥0} {u w : ℝ → ℝ}
    (hf : IsAlleeBistableNonlinearity f η) (hLip : LipschitzWith K f)
    (hu : IsUnstableSaddleBranch f c u) (hw : IsUnstableSaddleBranch (reflectBistable f) (-c) w)
    (hu_mem : η ∈ u '' saddleRisingDomain u) (hw_mem : 1 - η ∈ w '' saddleRisingDomain w)
    (heq : phaseVelocityProfile u η = phaseVelocityProfile w (1 - η)) :
    ∃ U : ℝ → ℝ, IsUnitIntervalTravelingWave f c U := by
  have hcb := isCompactIntervalBistable_of_isAlleeBistableNonlinearity hf
  obtain ⟨s₁, hs₁_dom, hs₁_eq⟩ := hu_mem; obtain ⟨s₂, hs₂_dom, hs₂_eq⟩ := hw_mem
  let U : ℝ → ℝ := fun s ↦ u (s + s₁); let V : ℝ → ℝ := fun s ↦ reflectWave w (s + (-s₂))
  have hv : IsStableSaddleBranch f c (reflectWave w) :=
    isUnstableSaddleBranch_reflectWave_iff.mp (by simpa using hw)
  have hUV : U = V := eq_of_isDampedSecondOrderSolution hLip (hu.sol.translate s₁)
    (hv.sol.translate (-s₂)) (s₀ := 0) (by simp [U, V, reflectWave_apply, hs₁_eq, hs₂_eq]) (by
      rw [show deriv U 0 = deriv u s₁ by simpa [U] using deriv_comp_add_const u s₁ 0,
        show deriv V 0 = deriv (reflectWave w) (-s₂) by
          simpa [V] using deriv_comp_add_const (reflectWave w) (-s₂) 0,
        deriv_reflectWave (hw.sol.differentiable _), neg_neg,
        ← phaseVelocityProfile_eq_deriv hu.sol.differentiable hs₁_dom,
        ← phaseVelocityProfile_eq_deriv hw.sol.differentiable hs₂_dom, hs₁_eq, hs₂_eq]; exact heq)
  refine ⟨U, hu.sol.translate s₁, fun s ↦ ?_,
    hu.tendsto_atBot.comp (tendsto_id.atBot_add tendsto_const_nhds),
    hUV ▸ hv.tendsto_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)⟩
  rcases le_or_gt s 0 with hle | hgt
  · have hdom := saddleRisingDomain_lower hs₁_dom (show s + s₁ ≤ s₁ by linarith)
    refine ⟨(hdom _ le_rfl).1, ((eq_or_lt_of_le hle).elim (fun h ↦ by simp [h, hs₁_eq])
      fun hlt ↦ ((strictMonoOn_saddleRisingDomain hu.sol.differentiable hdom hs₁_dom
        (by linarith)).trans_eq hs₁_eq).le).trans_lt hcb.eta_lt_one⟩
  · rw [hUV]; dsimp [V]
    have hdom := saddleRisingDomain_lower hs₂_dom (show -(s + -s₂) ≤ s₂ by linarith)
    have hlt_ref := (strictMonoOn_saddleRisingDomain hw.sol.differentiable hdom hs₂_dom
      (by linarith)).trans_eq hs₂_eq
    exact ⟨by linarith [hcb.eta_pos], by linarith [(hdom _ le_rfl).1]⟩

private lemma phaseVelocity_eta_zero_speed {f : ℝ → ℝ} {η : ℝ} {K : ℝ≥0} {u : ℝ → ℝ}
    (hf : IsAlleeBistableNonlinearity f η) (hLip : LipschitzWith K f)
    (hu : IsUnstableSaddleBranch f 0 u) :
    η ∈ u '' saddleRisingDomain u ∧
      phaseVelocityProfile u η = Real.sqrt (-2 * dampedPotential f η) := by
  have hcont : Continuous f := (isAlleeBistableNonlinearity_iff.mp hf).2.2.1.continuous
  obtain ⟨⟨s, hs, hu_η⟩, _⟩ := exists_mem_image_saddleRisingDomain_eta_of_nonpos hf hLip le_rfl hu
  have hE0 : dampedMechanicalEnergy f (u s) (deriv u s) = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun t ↦ dampedMechanicalEnergy_eq_const_of_zero hcont hu.sol t s)
    (energy_tendsto_zero_atBot hcont hu)
  rw [dampedMechanicalEnergy_def, hu_η] at hE0
  refine ⟨⟨s, hs, hu_η⟩, ?_⟩
  rw [← hu_η, phaseVelocityProfile_eq_deriv hu.sol.differentiable hs, hu_η,
    ← Real.sqrt_sq (hs s le_rfl).2.le]
  exact congrArg Real.sqrt (by linarith)

private lemma exists_travelingWave_of_balanced {f : ℝ → ℝ} {η : ℝ} {K : ℝ≥0}
    (hf : IsAlleeBistableNonlinearity f η) (hLip : LipschitzWith K f)
    (hbal : dampedPotential f 1 = 0) : ∃ U : ℝ → ℝ, IsUnitIntervalTravelingWave f 0 U := by
  have hcont : Continuous f := (isAlleeBistableNonlinearity_iff.mp hf).2.2.1.continuous
  have hf_ref := isAlleeBistableNonlinearity_reflectBistable_iff.mpr hf
  have hLip_ref := lipschitzWith_reflectBistable_iff.mpr hLip
  obtain ⟨u, hu⟩ := exists_isUnstableSaddleBranch_of_lipschitz hf hLip 0
  obtain ⟨w, hw⟩ := exists_isUnstableSaddleBranch_of_lipschitz hf_ref hLip_ref 0
  obtain ⟨hu_mem, hu_val⟩ := phaseVelocity_eta_zero_speed hf hLip hu
  obtain ⟨hw_mem, hw_val⟩ := phaseVelocity_eta_zero_speed hf_ref hLip_ref hw
  exact glue_saddleBranches_at_eta hf hLip hu (by simpa using hw) hu_mem hw_mem
    (by rw [hu_val, hw_val, dampedPotential_reflectBistable hcont, sub_sub_cancel, hbal, sub_zero])

private lemma shooting_gap_at_zero {f : ℝ → ℝ} {η : ℝ} {K : ℝ≥0} {u0 w0 : ℝ → ℝ}
    (hf : IsAlleeBistableNonlinearity f η) (hLip : LipschitzWith K f)
    (hpos : 0 < dampedPotential f 1) (hu0 : IsUnstableSaddleBranch f 0 u0)
    (hw0 : IsUnstableSaddleBranch (reflectBistable f) 0 w0) :
    phaseVelocityProfile u0 η < phaseVelocityProfile w0 (1 - η) := by
  have hcb := isCompactIntervalBistable_of_isAlleeBistableNonlinearity hf
  have hcont : Continuous f := (isAlleeBistableNonlinearity_iff.mp hf).2.2.1.continuous
  rw [(phaseVelocity_eta_zero_speed hf hLip hu0).2,
    (phaseVelocity_eta_zero_speed (isAlleeBistableNonlinearity_reflectBistable_iff.mpr hf)
      (lipschitzWith_reflectBistable_iff.mpr hLip) hw0).2,
    dampedPotential_reflectBistable hcont, sub_sub_cancel]
  exact Real.sqrt_lt_sqrt (by linarith [dampedPotential_lt_zero hcb ⟨hcb.eta_pos, le_rfl⟩])
    (by linarith)

private lemma exists_travelingWave_of_pos_potential {f : ℝ → ℝ} {η : ℝ} {K : ℝ≥0}
    (hf : IsAlleeBistableNonlinearity f η) (hLip : LipschitzWith K f)
    (hpos : 0 < dampedPotential f 1) :
    ∃ c < 0, ∃ U : ℝ → ℝ, IsUnitIntervalTravelingWave f c U := by
  have hcb := isCompactIntervalBistable_of_isAlleeBistableNonlinearity hf
  have hf_ref := isAlleeBistableNonlinearity_reflectBistable_iff.mpr hf
  have hLip_ref := lipschitzWith_reflectBistable_iff.mpr hLip
  choose uBr huBr using exists_isUnstableSaddleBranch_of_lipschitz hf hLip
  choose wBr' hwBr' using exists_isUnstableSaddleBranch_of_lipschitz hf_ref hLip_ref
  let wBr : ℝ → ℝ → ℝ := fun c ↦ wBr' (-c)
  have hwBr : ∀ c, IsUnstableSaddleBranch (reflectBistable f) (-c) (wBr c) := fun c ↦ hwBr' (-c)
  let P : ℝ → ℝ := fun c ↦ phaseVelocityProfile (uBr c) η
  let Q : ℝ → ℝ := fun c ↦ phaseVelocityProfile (wBr c) (1 - η)
  have hP_info : ∀ c ≤ (0 : ℝ), η ∈ uBr c '' saddleRisingDomain (uBr c) ∧
      Real.sqrt (-2 * dampedPotential f η) ≤ P c := fun c hc ↦
    exists_mem_image_saddleRisingDomain_eta_of_nonpos hf hLip hc (huBr c)
  have hP_lip : ∀ c₁ ≤ (0 : ℝ), ∀ c₂ ≤ (0 : ℝ), |P c₁ - P c₂| ≤ η * |c₁ - c₂| := fun c₁ hc₁ c₂ hc₂ ↦
    le_of_tendsto ((((hasDerivAt_phaseVelocityProfile (huBr c₁).sol (hP_info c₁ hc₁).1).continuousAt
      |>.tendsto.mono_left nhdsWithin_le_nhds).sub ((hasDerivAt_phaseVelocityProfile (huBr c₂).sol
      (hP_info c₂ hc₂).1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).abs)
      (by filter_upwards [Ioo_mem_nhdsLT hcb.eta_pos] with x hx
          exact (abs_sub_phaseVelocity_le hf hLip (huBr c₁) (huBr c₂) hx).trans
            (by nlinarith [hx.2, abs_nonneg (c₁ - c₂)]))
  have hQ_lip : ∀ c₁ ≤ (0 : ℝ), ∀ c₂ ≤ (0 : ℝ), |Q c₁ - Q c₂| ≤ (1 - η) * |c₁ - c₂| :=
    fun c₁ hc₁ c₂ hc₂ ↦ le_of_tendsto
      (((tendsto_phaseVelocityProfile_eta_left hf_ref hLip_ref (by linarith) (hwBr c₁)).sub
        (tendsto_phaseVelocityProfile_eta_left hf_ref hLip_ref (by linarith) (hwBr c₂))).abs)
      (by filter_upwards [Ioo_mem_nhdsLT (sub_pos.mpr hcb.eta_lt_one)] with x hx
          have h := abs_sub_phaseVelocity_le hf_ref hLip_ref (hwBr c₁) (hwBr c₂) hx
          rw [show |-c₁ - -c₂| = |c₁ - c₂| by
            rw [sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm]] at h
          exact h.trans (by nlinarith [hx.2, abs_nonneg (c₁ - c₂)]))
  have hQ0_gt_P0 : P 0 < Q 0 := shooting_gap_at_zero hf hLip hpos (huBr 0) (by simpa using hwBr 0)
  let r₀ : ℝ := Real.sqrt (-2 * dampedPotential f η)
  have hr₀_pos : 0 < r₀ :=
    Real.sqrt_pos.mpr (by linarith [dampedPotential_lt_zero hcb ⟨hcb.eta_pos, le_rfl⟩])
  let M : ℝ := ((K : ℝ) + 1) / r₀ + 1; have hM_pos : 0 < M := by positivity
  have hQ_negM_lt : Q (-M) < P (-M) := ((phaseVelocityProfile_le_of_large_damping hf_ref hLip_ref
    hM_pos (by simpa using hwBr (-M))).trans_lt ((div_lt_iff₀ hM_pos).mpr (by
      have : r₀ * M = (K : ℝ) + 1 + r₀ := by dsimp [M]; field_simp [hr₀_pos.ne']
      linarith))).trans_le (hP_info (-M) (by linarith)).2
  have hcont_g : ContinuousOn (fun c ↦ P c - Q c) (Icc (-M) 0) :=
    Metric.continuousOn_iff.mpr fun c hc ε hε ↦ ⟨ε / 2, half_pos hε, fun c' hc' hdist ↦ by
      rw [Real.dist_eq] at hdist ⊢
      have := hP_lip c' hc'.2 c hc.2; have := hQ_lip c' hc'.2 c hc.2
      have := abs_sub (P c' - P c) (Q c' - Q c)
      rw [show (P c' - Q c') - (P c - Q c) = (P c' - P c) - (Q c' - Q c) by ring]; linarith⟩
  obtain ⟨cStar, hcStar_mem, hcStar_eq⟩ := intermediate_value_Icc' (show -M ≤ 0 by linarith)
    hcont_g (show (0 : ℝ) ∈ Icc (P 0 - Q 0) (P (-M) - Q (-M)) from ⟨by linarith, by linarith⟩)
  have hw_mem : 1 - η ∈ wBr cStar '' saddleRisingDomain (wBr cStar) := by_contra fun hnot ↦ by
    have : Q cStar = 0 := by dsimp [Q]; rw [phaseVelocityProfile_def]; exact dite_eq_right hnot
    dsimp only at hcStar_eq; linarith [hr₀_pos.trans_le (hP_info cStar hcStar_mem.2).2]
  exact ⟨cStar, lt_of_le_of_ne hcStar_mem.2 fun h ↦ by rw [h] at hcStar_eq; linarith,
    glue_saddleBranches_at_eta hf hLip (huBr cStar) (hwBr cStar) (hP_info cStar hcStar_mem.2).1
      hw_mem (by dsimp only at hcStar_eq; linarith)⟩

/-- **Aronson–Weinberger / Fife–McLeod Existence Theorem**: every compact-interval bistable
nonlinearity `f` with threshold `η ∈ (0, 1)` admits a monotone bistable traveling wave `(c, U)`
normalized by `U 0 = η`. -/
theorem exists_isBistableTravelingWave {f : ℝ → ℝ} {η : ℝ}
    (hf : IsCompactIntervalBistable f η) :
    ∃ c : ℝ, ∃ U : ℝ → ℝ, IsBistableTravelingWave f c U ∧ U 0 = η := by
  let fExt := compactBistableExt f
  have hfExt := isAlleeBistableNonlinearity_compactBistableExt hf
  obtain ⟨K, hLip⟩ := exists_lipschitzWith_compactBistableExt hf.contDiffOn
  obtain ⟨c, U, hU_ext⟩ : ∃ c : ℝ, ∃ U : ℝ → ℝ, IsUnitIntervalTravelingWave fExt c U := by
    rcases lt_trichotomy (dampedPotential fExt 1) 0 with hneg | hzero | hpos
    · have hpos_ref : 0 < dampedPotential (reflectBistable fExt) 1 := by
        rw [dampedPotential_reflectBistable
          (isAlleeBistableNonlinearity_iff.mp hfExt).2.2.1.continuous]
        simp only [sub_self, dampedPotential_zero, zero_sub, neg_pos]; exact hneg
      obtain ⟨c, _, W, hW⟩ := exists_travelingWave_of_pos_potential
        (isAlleeBistableNonlinearity_reflectBistable_iff.mpr hfExt)
        (lipschitzWith_reflectBistable_iff.mpr hLip) hpos_ref
      exact ⟨-c, reflectWave W, reflectBistable_reflectBistable fExt ▸
        reflect_unitIntervalTravelingWave hW⟩
    · exact ⟨0, exists_travelingWave_of_balanced hfExt hLip hzero⟩
    · obtain ⟨c, _, U, hU⟩ := exists_travelingWave_of_pos_potential hfExt hLip hpos
      exact ⟨c, U, hU⟩
  have hU := (isBistableTravelingWave_iff_isUnitIntervalTravelingWave hf).mpr
    (hU_ext.congr_of_eqOn (eqOn_compactBistableExt f).symm)
  obtain ⟨s₀, _, hs₀⟩ := hU.image_saddleRisingDomain_eq_Ioo ▸ hf.eta_mem_Ioo
  exact ⟨c, fun s ↦ U (s + s₀), hU.translate s₀, by simpa using hs₀⟩

private lemma phaseVelocityProfile_reflectWave_eq {f : ℝ → ℝ} {c : ℝ} {U : ℝ → ℝ}
    (hU : IsBistableTravelingWave f c U) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    phaseVelocityProfile (reflectWave U) (1 - x) = phaseVelocityProfile U x := by
  obtain ⟨s, hs, hsu⟩ := hU.image_saddleRisingDomain_eq_Ioo ▸ hx
  have hs_ref : -s ∈ saddleRisingDomain (reflectWave U) := by
    rw [hU.reflect.saddleRisingDomain_eq_univ]; trivial
  rw [← show reflectWave U (-s) = 1 - x by rw [reflectWave_apply, neg_neg, hsu],
    phaseVelocityProfile_eq_deriv hU.reflect.sol.differentiable hs_ref,
    deriv_reflectWave (hU.sol.differentiable _), neg_neg, ← hsu,
    phaseVelocityProfile_eq_deriv hU.sol.differentiable hs]

/-- **Uniqueness of speed and profile up to unique shift**: for any compact-interval bistable
nonlinearity `f`, any two unit-interval traveling waves `(c₁, U₁)` and `(c₂, U₂)` have equal speed
`c₁ = c₂` and differ by a unique horizontal translation. -/
theorem eq_speed_and_exists_unique_shift_of_isUnitIntervalTravelingWave
    {f : ℝ → ℝ} {η c₁ c₂ : ℝ} {U₁ U₂ : ℝ → ℝ} (hf : IsCompactIntervalBistable f η)
    (hU₁ : IsUnitIntervalTravelingWave f c₁ U₁) (hU₂ : IsUnitIntervalTravelingWave f c₂ U₂) :
    c₁ = c₂ ∧ ∃! h : ℝ, ∀ s, U₂ s = U₁ (s + h) := by
  let fExt := compactBistableExt f
  have hfExt := isAlleeBistableNonlinearity_compactBistableExt hf
  obtain ⟨K, hLip⟩ := exists_lipschitzWith_compactBistableExt hf.contDiffOn
  have hB₁ := ((isBistableTravelingWave_iff_isUnitIntervalTravelingWave hf).mpr hU₁).congr_of_eqOn
    (eqOn_compactBistableExt f)
  have hB₂ := ((isBistableTravelingWave_iff_isUnitIntervalTravelingWave hf).mpr hU₂).congr_of_eqOn
    (eqOn_compactBistableExt f)
  have hlt_pv : ∀ {g : ℝ → ℝ} {θ d₁ d₂ : ℝ} {V₁ V₂ : ℝ → ℝ},
      IsAlleeBistableNonlinearity g θ → d₁ < d₂ →
      IsBistableTravelingWave g d₁ V₁ → IsBistableTravelingWave g d₂ V₂ →
      phaseVelocityProfile V₂ θ < phaseVelocityProfile V₁ θ :=
    fun {g θ _ _ _ _} hg hlt hV₁ hV₂ ↦
      have hθ := (isCompactIntervalBistable_of_isAlleeBistableNonlinearity hg).eta_mem_Ioo
      phaseVelocity_lt_of_damping_lt (isAlleeBistableNonlinearity_iff.mp hg).2.2.1
        (isAlleeBistableNonlinearity_iff.mp hg).2.2.2.1
        (isAlleeBistableNonlinearity_iff.mp hg).2.2.2.2.2.2.2.2.2.2.1 hlt
        hV₁.isUnstableSaddleBranch hV₂.isUnstableSaddleBranch
        (hV₁.image_saddleRisingDomain_eq_Ioo ▸ hθ) (hV₂.image_saddleRisingDomain_eq_Ioo ▸ hθ)
        θ ⟨hθ.1, le_rfl⟩
  have hcontra : ∀ {d₁ d₂ : ℝ} {V₁ V₂ : ℝ → ℝ}, IsBistableTravelingWave fExt d₁ V₁ →
      IsBistableTravelingWave fExt d₂ V₂ → d₁ < d₂ → False := fun hV₁ hV₂ hlt ↦ by
    have h1 := hlt_pv hfExt hlt hV₁ hV₂
    have h2 := hlt_pv (isAlleeBistableNonlinearity_reflectBistable_iff.mpr hfExt)
      (neg_lt_neg hlt) hV₂.reflect hV₁.reflect
    rw [phaseVelocityProfile_reflectWave_eq hV₁ hf.eta_mem_Ioo,
      phaseVelocityProfile_reflectWave_eq hV₂ hf.eta_mem_Ioo] at h2; linarith
  have hc_eq : c₁ = c₂ := (lt_trichotomy c₁ c₂).elim (fun h ↦ absurd h (hcontra hB₁ hB₂))
    fun h ↦ h.elim id fun h ↦ absurd h (hcontra hB₂ hB₁)
  subst hc_eq
  exact ⟨rfl, exists_unique_shift_of_isUnstableSaddleBranch hfExt hLip
    hB₁.isUnstableSaddleBranch hB₂.isUnstableSaddleBranch⟩

/-- **Existence and uniqueness of the normalized bistable traveling wave**: for every
compact-interval bistable nonlinearity `f` with threshold `η ∈ (0, 1)`, there is a unique pair
`(c, U)` such that `IsBistableTravelingWave f c U` and `U 0 = η`. -/
theorem exists_unique_bistableTravelingWave {f : ℝ → ℝ} {η : ℝ}
    (hf : IsCompactIntervalBistable f η) :
    ∃! p : ℝ × (ℝ → ℝ), IsBistableTravelingWave f p.1 p.2 ∧ p.2 0 = η := by
  obtain ⟨c, U, hU, hU0⟩ := exists_isBistableTravelingWave hf
  refine ⟨(c, U), ⟨hU, hU0⟩, fun ⟨c', U'⟩ ⟨hU', hU'0⟩ ↦ ?_⟩
  obtain ⟨hc, h, hh, _⟩ :=
    eq_speed_and_exists_unique_shift_of_isUnitIntervalTravelingWave hf hU.1 hU'.1
  have hh0 : h = 0 := hU.strictMono.injective (by simpa [hU0] using (hh 0).symm.trans hU'0)
  exact Prod.ext hc.symm (funext fun s ↦ by simpa [hh0] using hh s)

/-- The unique wave speed `c` of the bistable traveling wave for a compact-interval bistable
nonlinearity `f` with threshold `η` (totalized to `0` when `¬ IsCompactIntervalBistable f η`). -/
def bistableWaveSpeed (f : ℝ → ℝ) (η : ℝ) : ℝ :=
  @dite ℝ (IsCompactIntervalBistable f η) (Classical.propDecidable _)
    (fun hf ↦ (exists_isBistableTravelingWave hf).choose) (fun _ ↦ 0)

theorem bistableWaveSpeed_def (f : ℝ → ℝ) (η : ℝ) :
    bistableWaveSpeed f η = @dite ℝ (IsCompactIntervalBistable f η) (Classical.propDecidable _)
      (fun hf ↦ (exists_isBistableTravelingWave hf).choose) (fun _ ↦ 0) := rfl

/-- The unique bistable traveling-wave profile `U` normalized by `U 0 = η` for a compact-interval
bistable nonlinearity `f` (totalized to `0` when `¬ IsCompactIntervalBistable f η`). -/
def bistableWaveProfile (f : ℝ → ℝ) (η : ℝ) : ℝ → ℝ :=
  @dite (ℝ → ℝ) (IsCompactIntervalBistable f η) (Classical.propDecidable _)
    (fun hf ↦ (exists_isBistableTravelingWave hf).choose_spec.choose) (fun _ _ ↦ 0)

theorem bistableWaveProfile_def (f : ℝ → ℝ) (η : ℝ) :
    bistableWaveProfile f η = @dite (ℝ → ℝ) (IsCompactIntervalBistable f η)
      (Classical.propDecidable _)
      (fun hf ↦ (exists_isBistableTravelingWave hf).choose_spec.choose) (fun _ _ ↦ 0) := rfl

/-- For any compact-interval bistable nonlinearity `f`, `bistableWaveProfile f η` is a monotone
bistable traveling wave at speed `bistableWaveSpeed f η`. -/
theorem isBistableTravelingWave_bistableWaveProfile {f : ℝ → ℝ} {η : ℝ}
    (hf : IsCompactIntervalBistable f η) :
    IsBistableTravelingWave f (bistableWaveSpeed f η) (bistableWaveProfile f η) := by
  rw [bistableWaveSpeed_def, bistableWaveProfile_def, dite_eq_left hf, dite_eq_left hf]
  exact (exists_isBistableTravelingWave hf).choose_spec.choose_spec.1

/-- Normalization of the canonical profile: `bistableWaveProfile f η 0 = η`. -/
theorem bistableWaveProfile_zero {f : ℝ → ℝ} {η : ℝ} (hf : IsCompactIntervalBistable f η) :
    bistableWaveProfile f η 0 = η := by
  rw [bistableWaveProfile_def, dite_eq_left hf]
  exact (exists_isBistableTravelingWave hf).choose_spec.choose_spec.2

/-- Any unit-interval traveling wave for `f` has speed `bistableWaveSpeed f η`. -/
theorem eq_bistableWaveSpeed_of_isUnitIntervalTravelingWave {f : ℝ → ℝ} {η c : ℝ} {U : ℝ → ℝ}
    (hf : IsCompactIntervalBistable f η) (hU : IsUnitIntervalTravelingWave f c U) :
    c = bistableWaveSpeed f η :=
  (eq_speed_and_exists_unique_shift_of_isUnitIntervalTravelingWave hf hU
    (isBistableTravelingWave_bistableWaveProfile hf).1).1

/-- Any monotone bistable traveling wave for `f` has speed `bistableWaveSpeed f η`. -/
theorem eq_bistableWaveSpeed_of_isBistableTravelingWave {f : ℝ → ℝ} {η c : ℝ} {U : ℝ → ℝ}
    (hf : IsCompactIntervalBistable f η) (hU : IsBistableTravelingWave f c U) :
    c = bistableWaveSpeed f η := eq_bistableWaveSpeed_of_isUnitIntervalTravelingWave hf hU.1

/-- Any unit-interval traveling wave for `f` is a unique horizontal shift of
`bistableWaveProfile f η`. -/
theorem exists_shift_eq_bistableWaveProfile {f : ℝ → ℝ} {η c : ℝ} {U : ℝ → ℝ}
    (hf : IsCompactIntervalBistable f η) (hU : IsUnitIntervalTravelingWave f c U) :
    ∃! h : ℝ, ∀ s, U s = bistableWaveProfile f η (s + h) :=
  (eq_speed_and_exists_unique_shift_of_isUnitIntervalTravelingWave hf
    (isBistableTravelingWave_bistableWaveProfile hf).1 hU).2

/-- Any unit-interval traveling wave normalized by `U 0 = η` equals `bistableWaveProfile f η`. -/
theorem eq_bistableWaveProfile_of_zero_eq {f : ℝ → ℝ} {η c : ℝ} {U : ℝ → ℝ}
    (hf : IsCompactIntervalBistable f η) (hU : IsUnitIntervalTravelingWave f c U) (h0 : U 0 = η) :
    U = bistableWaveProfile f η := by
  obtain ⟨h, hh, _⟩ := exists_shift_eq_bistableWaveProfile hf hU
  have hh0 : h = 0 := (isBistableTravelingWave_bistableWaveProfile hf).strictMono.injective
    (by simpa [bistableWaveProfile_zero hf] using (hh 0).symm.trans h0)
  exact funext fun s ↦ by simpa [hh0] using hh s

/-- `bistableWaveSpeed` depends only on the values of `f` on `[0, 1]`. -/
theorem bistableWaveSpeed_congr {f g : ℝ → ℝ} {η : ℝ} (hf : IsCompactIntervalBistable f η)
    (hfg : EqOn f g (Icc (0 : ℝ) 1)) : bistableWaveSpeed g η = bistableWaveSpeed f η :=
  (eq_bistableWaveSpeed_of_isBistableTravelingWave ((IsCompactIntervalBistable.congr hfg).mp hf)
    ((isBistableTravelingWave_bistableWaveProfile hf).congr_of_eqOn
      (hfg.mono Ioo_subset_Icc_self))).symm

/-- Reflection symmetry negates the bistable wave speed:
`bistableWaveSpeed (reflectBistable f) (1 - η) = -bistableWaveSpeed f η`. -/
theorem bistableWaveSpeed_reflectBistable {f : ℝ → ℝ} {η : ℝ}
    (hf : IsAlleeBistableNonlinearity f η) :
    bistableWaveSpeed (reflectBistable f) (1 - η) = -bistableWaveSpeed f η :=
  (eq_bistableWaveSpeed_of_isBistableTravelingWave
    (isCompactIntervalBistable_of_isAlleeBistableNonlinearity
      (isAlleeBistableNonlinearity_reflectBistable_iff.mpr hf))
    (isBistableTravelingWave_bistableWaveProfile
      (isCompactIntervalBistable_of_isAlleeBistableNonlinearity hf)).reflect).symm

end ExistenceAndUniqueness

/-! ### 3. Exact Speed-Sign Characterization -/
section SpeedSign

/-- **Invading speed characterization**: `bistableWaveSpeed f η < 0 ↔ 0 < ∫₀¹ f`. -/
theorem bistableWaveSpeed_neg_iff {f : ℝ → ℝ} {η : ℝ} (hf : IsCompactIntervalBistable f η) :
    bistableWaveSpeed f η < 0 ↔ 0 < ∫ u in (0 : ℝ)..1, f u :=
  (isBistableTravelingWave_bistableWaveProfile hf).unitWave.speed_neg_iff_integral_pos
    hf.continuousOn

/-- **Extinguishing speed characterization**: `0 < bistableWaveSpeed f η ↔ ∫₀¹ f < 0`. -/
theorem bistableWaveSpeed_pos_iff {f : ℝ → ℝ} {η : ℝ} (hf : IsCompactIntervalBistable f η) :
    0 < bistableWaveSpeed f η ↔ ∫ u in (0 : ℝ)..1, f u < 0 :=
  (isBistableTravelingWave_bistableWaveProfile hf).unitWave.speed_pos_iff_integral_neg
    hf.continuousOn

/-- **Stationary (balanced) speed characterization**: `bistableWaveSpeed f η = 0 ↔ ∫₀¹ f = 0`. -/
theorem bistableWaveSpeed_eq_zero_iff {f : ℝ → ℝ} {η : ℝ} (hf : IsCompactIntervalBistable f η) :
    bistableWaveSpeed f η = 0 ↔ ∫ u in (0 : ℝ)..1, f u = 0 :=
  ⟨fun h ↦ IsUnitIntervalTravelingWave.integral_eq_zero_of_zero_speed hf.continuousOn
      (h ▸ (isBistableTravelingWave_bistableWaveProfile hf).unitWave),
   fun h ↦ (lt_trichotomy (bistableWaveSpeed f η) 0).elim
      (fun hlt ↦ absurd ((bistableWaveSpeed_neg_iff hf).mp hlt) (by linarith))
      fun h' ↦ h'.elim id fun hgt ↦ absurd ((bistableWaveSpeed_pos_iff hf).mp hgt) (by linarith)⟩

end SpeedSign

/-! ### 4. Monotone Comparison, `C¹([0, 1])` Continuity, and Linear Perturbation -/
section ComparisonAndPerturbation

private lemma tendsto_phaseVelocity_div_zero_of_wave {f : ℝ → ℝ} {η c : ℝ} {U : ℝ → ℝ}
    (hf : IsCompactIntervalBistable f η) (hU : IsBistableTravelingWave f c U) :
    Tendsto (fun x ↦ phaseVelocityProfile U x / x) (𝓝[>] 0)
      (𝓝 (dampedRoot1 c (derivWithin f (Icc 0 1) 0))) := by
  have hd0 := deriv_compactBistableExt_of_mem_Icc hf.contDiffOn (left_mem_Icc.mpr zero_le_one)
  rw [← hd0]
  exact tendsto_phaseVelocityProfile_div_zero (contDiff_compactBistableExt hf.contDiffOn)
    ((compactBistableExt_eq_of_mem_Icc f (left_mem_Icc.mpr zero_le_one)).trans hf.zero_eq_zero)
    (hd0.symm ▸ hf.deriv_neg_at_zero)
    (hU.congr_of_eqOn (eqOn_compactBistableExt f)).isUnstableSaddleBranch

private lemma tendsto_phaseVelocity_div_one_sub_of_wave {f : ℝ → ℝ} {η c : ℝ} {U : ℝ → ℝ}
    (hf : IsCompactIntervalBistable f η) (hU : IsBistableTravelingWave f c U) :
    Tendsto (fun y ↦ phaseVelocityProfile U (1 - y) / y) (𝓝[>] 0)
      (𝓝 (-dampedRoot2 c (derivWithin f (Icc 0 1) 1))) := by
  have hlim := tendsto_phaseVelocity_div_zero_of_wave (isCompactIntervalBistable_reflect_ext hf)
    (hU.congr_of_eqOn (eqOn_compactBistableExt f)).reflect
  rw [derivWithin_reflect_ext_zero hf.contDiffOn, dampedRoot1_neg_eq_neg_dampedRoot2] at hlim
  refine hlim.congr' (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun y hy ↦ ?_)
  have heq := phaseVelocityProfile_reflectWave_eq hU ⟨sub_pos.mpr hy.2, by linarith [hy.1]⟩
  rw [sub_sub_cancel] at heq; rw [heq]

private lemma not_phaseVelocity_crossing {f₁ f₂ : ℝ → ℝ} {η₁ η₂ c₁ c₂ : ℝ} {U₁ U₂ : ℝ → ℝ}
    (hf₁ : IsCompactIntervalBistable f₁ η₁) (hf₂ : IsCompactIntervalBistable f₂ η₂)
    (hU₁ : IsBistableTravelingWave f₁ c₁ U₁) (hU₂ : IsBistableTravelingWave f₂ c₂ U₂)
    (h0 : dampedRoot1 c₂ (derivWithin f₂ (Icc 0 1) 0) <
      dampedRoot1 c₁ (derivWithin f₁ (Icc 0 1) 0))
    (h1 : -dampedRoot2 c₁ (derivWithin f₁ (Icc 0 1) 1) <
      -dampedRoot2 c₂ (derivWithin f₂ (Icc 0 1) 1))
    (hcross : ∀ x ∈ Ioo (0 : ℝ) 1, phaseVelocityProfile U₁ x = phaseVelocityProfile U₂ x →
      0 < (c₂ - c₁) * phaseVelocityProfile U₁ x + (f₂ x - f₁ x)) : False := by
  let p₁ := phaseVelocityProfile U₁; let p₂ := phaseVelocityProfile U₂
  let h : ℝ → ℝ := fun x ↦ p₁ x ^ 2 / 2 - p₂ x ^ 2 / 2
  have hp₁ : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < p₁ x := fun _ hx ↦
    phaseVelocityProfile_pos hU₁.sol.differentiable (hU₁.image_saddleRisingDomain_eq_Ioo ▸ hx)
  have hp₂ : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < p₂ x := fun _ hx ↦
    phaseVelocityProfile_pos hU₂.sol.differentiable (hU₂.image_saddleRisingDomain_eq_Ioo ▸ hx)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (((tendsto_phaseVelocity_div_zero_of_wave hf₁ hU₁).sub
      (tendsto_phaseVelocity_div_zero_of_wave hf₂ hU₂)).eventually (Ioi_mem_nhds (sub_pos.mpr h0))))
  obtain ⟨y₁, hy₁_gt, hy₁_mem⟩ := ((((tendsto_phaseVelocity_div_one_sub_of_wave hf₂ hU₂).sub
    (tendsto_phaseVelocity_div_one_sub_of_wave hf₁ hU₁)).eventually
    (Ioi_mem_nhds (sub_pos.mpr h1))).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  let x₁ := 1 - y₁
  have hx₁_mem : x₁ ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hy₁_mem.2, by linarith [hy₁_mem.1]⟩
  have hh_x₁ : h x₁ < 0 := by
    rw [← sub_div] at hy₁_gt
    have : p₁ x₁ < p₂ x₁ := by linarith [(div_pos_iff_of_pos_right hy₁_mem.1).mp hy₁_gt]
    dsimp [h]; nlinarith [hp₁ x₁ hx₁_mem]
  have hh_der : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt h ((-c₁ * p₁ x - f₁ x) - (-c₂ * p₂ x - f₂ x)) x := fun x hx ↦
    (hasDerivAt_half_sq_phaseVelocityProfile hU₁.sol (hU₁.image_saddleRisingDomain_eq_Ioo ▸ hx)).sub
      (hasDerivAt_half_sq_phaseVelocityProfile hU₂.sol (hU₂.image_saddleRisingDomain_eq_Ioo ▸ hx))
  obtain ⟨xStar, hxStar_mem, hh_zero, hder_le⟩ := exists_first_zero_deriv_nonpos
    (lt_min hδ₀_pos zero_lt_one) (fun x hx ↦ by
      have hgt : 0 < (p₁ x - p₂ x) / x := by
        rw [sub_div]
        exact hδ₀ (by
          rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hx.1]
          exact hx.2.trans_le (min_le_left _ _)) hx.1
      have : p₂ x < p₁ x := by linarith [(div_pos_iff_of_pos_right hx.1).mp hgt]
      dsimp [h]; nlinarith [hp₂ x ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩])
    hx₁_mem.1 hh_x₁.le (fun x hx ↦ (hh_der x ⟨hx.1, hx.2.trans hx₁_mem.2⟩).continuousAt)
    (hh_der x₁ hx₁_mem).continuousAt
  have hxStar_oo : xStar ∈ Ioo (0 : ℝ) 1 :=
    ⟨(lt_min (lt_min hδ₀_pos zero_lt_one) hx₁_mem.1).trans_le hxStar_mem.1,
      hxStar_mem.2.trans_lt hx₁_mem.2⟩
  have hp_eq : p₁ xStar = p₂ xStar := by
    dsimp [h] at hh_zero; nlinarith [hp₁ xStar hxStar_oo, hp₂ xStar hxStar_oo]
  have hle := hder_le _ (hh_der xStar hxStar_oo)
  rw [← hp_eq] at hle; linarith [hcross xStar hxStar_oo hp_eq]

private lemma dampedRoot1_antitone_alpha (c : ℝ) {α₁ α₂ : ℝ} (hle : α₁ ≤ α₂) :
    dampedRoot1 c α₂ ≤ dampedRoot1 c α₁ := by
  simp only [dampedRoot1_apply]
  linarith [Real.sqrt_le_sqrt (show c ^ 2 - 4 * α₂ ≤ c ^ 2 - 4 * α₁ by linarith)]

/-- **Monotone comparison of bistable wave speeds**: if `f₁ ≤ f₂` on `[0, 1]`, then
`bistableWaveSpeed f₂ η₂ ≤ bistableWaveSpeed f₁ η₁` (larger growth drives faster invasion, i.e.,
more negative speed `c`). -/
theorem bistableWaveSpeed_le_of_le {f₁ f₂ : ℝ → ℝ} {η₁ η₂ : ℝ}
    (hf₁ : IsCompactIntervalBistable f₁ η₁) (hf₂ : IsCompactIntervalBistable f₂ η₂)
    (hle : ∀ u ∈ Icc (0 : ℝ) 1, f₁ u ≤ f₂ u) :
    bistableWaveSpeed f₂ η₂ ≤ bistableWaveSpeed f₁ η₁ := not_lt.mp fun hlt ↦ by
  have hd0_le : ∀ {g₁ g₂ : ℝ → ℝ} {θ₁ θ₂ : ℝ}, IsCompactIntervalBistable g₁ θ₁ →
      IsCompactIntervalBistable g₂ θ₂ → (∀ u ∈ Icc (0 : ℝ) 1, g₁ u ≤ g₂ u) →
      derivWithin g₁ (Icc 0 1) 0 ≤ derivWithin g₂ (Icc 0 1) 0 := fun hg₁ hg₂ hgle ↦ by
    have h0 := left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
    have : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc zero_ne_one]; exact h0
    have hsl : ∀ {g : ℝ → ℝ} {θ : ℝ}, IsCompactIntervalBistable g θ →
        Tendsto (slope g 0) (𝓝[Ioc (0 : ℝ) 1] 0) (𝓝 (derivWithin g (Icc 0 1) 0)) := fun hg ↦
      (hasDerivWithinAt_iff_tendsto_slope.mp
        (hg.contDiffOn.differentiableOn one_ne_zero 0 h0).hasDerivWithinAt).mono_left
        (nhdsWithin_mono _ fun _ hx ↦ ⟨⟨hx.1.le, hx.2⟩, hx.1.ne'⟩)
    exact le_of_tendsto_of_tendsto (hsl hg₁) (hsl hg₂)
      (eventually_of_mem self_mem_nhdsWithin fun x hx ↦ by
        simp only [slope_def_field, hg₁.zero_eq_zero, hg₂.zero_eq_zero, sub_zero]
        exact div_le_div_of_nonneg_right (hgle x ⟨hx.1.le, hx.2⟩) hx.1.le)
  have hd1_le : derivWithin f₂ (Icc 0 1) 1 ≤ derivWithin f₁ (Icc 0 1) 1 := by
    rw [← derivWithin_reflect_ext_zero hf₂.contDiffOn,
      ← derivWithin_reflect_ext_zero hf₁.contDiffOn]
    exact hd0_le (isCompactIntervalBistable_reflect_ext hf₂)
      (isCompactIntervalBistable_reflect_ext hf₁) fun u hu ↦ by
        have h1u : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
        simp only [reflectBistable_apply, compactBistableExt_eq_of_mem_Icc _ h1u]
        exact neg_le_neg (hle (1 - u) h1u)
  have hU₁ := isBistableTravelingWave_bistableWaveProfile hf₁
  exact not_phaseVelocity_crossing hf₁ hf₂ hU₁ (isBistableTravelingWave_bistableWaveProfile hf₂)
    ((strictAnti_dampedRoot1_of_neg hf₂.deriv_neg_at_zero hlt).trans_le
      (dampedRoot1_antitone_alpha _ (hd0_le hf₁ hf₂ hle)))
    (by rw [← dampedRoot1_neg_eq_neg_dampedRoot2, ← dampedRoot1_neg_eq_neg_dampedRoot2]
        exact (strictAnti_dampedRoot1_of_neg hf₁.deriv_neg_at_one (neg_lt_neg hlt)).trans_le
          (dampedRoot1_antitone_alpha _ hd1_le))
    fun x hx _ ↦ by
      have := phaseVelocityProfile_pos hU₁.sol.differentiable
        (hU₁.image_saddleRisingDomain_eq_Ioo ▸ hx)
      have := hle x ⟨hx.1.le, hx.2.le⟩; nlinarith

private lemma exists_phaseVelocity_lower_bound {f : ℝ → ℝ} {η c : ℝ} {U : ℝ → ℝ}
    (hf : IsCompactIntervalBistable f η) (hU : IsBistableTravelingWave f c U) :
    ∃ m > 0, ∀ x ∈ Ioo (0 : ℝ) 1, m * min x (1 - x) ≤ phaseVelocityProfile U x := by
  set p := phaseVelocityProfile U; set r₁ := dampedRoot1 c (derivWithin f (Icc 0 1) 0)
  set r₂ := -dampedRoot2 c (derivWithin f (Icc 0 1) 1)
  have hr₁ : 0 < r₁ := dampedRoot1_pos_of_neg c hf.deriv_neg_at_zero
  have hr₂ : 0 < r₂ := neg_pos.mpr (dampedRoot2_neg_of_neg c hf.deriv_neg_at_one)
  obtain ⟨δ_a, hδa_pos, hδa⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((tendsto_phaseVelocity_div_zero_of_wave hf hU).eventually (Ioi_mem_nhds (half_lt_self hr₁))))
  obtain ⟨δ_b, hδb_pos, hδb⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((tendsto_phaseVelocity_div_one_sub_of_wave hf hU).eventually
      (Ioi_mem_nhds (half_lt_self hr₂))))
  let d := min (min (δ_a / 2) (δ_b / 2)) (1 / 4)
  have hd_pos : 0 < d := lt_min (lt_min (half_pos hδa_pos) (half_pos hδb_pos)) (by norm_num)
  have hd_a : d ≤ δ_a / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hd_b : d ≤ δ_b / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hd_le : d ≤ 1 / 4 := min_le_right _ _
  obtain ⟨x_m, hxm_mem, hxm_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show d ≤ 1 - d by linarith)) fun x hx ↦
      (hasDerivAt_phaseVelocityProfile hU.sol (hU.image_saddleRisingDomain_eq_Ioo ▸
        ⟨hd_pos.trans_le hx.1, by linarith [hx.2]⟩)).continuousAt.continuousWithinAt
  have hxm_pos : 0 < p x_m := phaseVelocityProfile_pos hU.sol.differentiable
    (hU.image_saddleRisingDomain_eq_Ioo ▸ ⟨hd_pos.trans_le hxm_mem.1, by linarith [hxm_mem.2]⟩)
  let m := min (min (r₁ / 2) (r₂ / 2)) (p x_m)
  have hm_pos : 0 < m := lt_min (lt_min (half_pos hr₁) (half_pos hr₂)) hxm_pos
  refine ⟨m, hm_pos, fun x hx ↦ ?_⟩
  by_cases hxa : x < d
  · exact (mul_le_mul ((min_le_left _ _).trans (min_le_left _ _)) (min_le_left x (1 - x))
      (le_min hx.1.le (sub_pos.mpr hx.2).le) (half_pos hr₁).le).trans ((lt_div_iff₀ hx.1).mp
      (hδa (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hx.1]; linarith) hx.1)).le
  · by_cases hxb : 1 - d < x
    · have h1y : 0 < 1 - x := sub_pos.mpr hx.2
      exact (mul_le_mul ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right x (1 - x))
        (le_min hx.1.le h1y.le) (half_pos hr₂).le).trans ((lt_div_iff₀ h1y).mp (by
          simpa only [sub_sub_cancel] using hδb (y := 1 - x)
            (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos h1y]; linarith) h1y)).le
    · exact ((mul_le_of_le_one_right hm_pos.le
        ((min_le_left x (1 - x)).trans hx.2.le)).trans (min_le_right _ _)).trans
        (hxm_min ⟨not_lt.mp hxa, not_lt.mp hxb⟩)

private lemma exists_delta_dampedRoot1_pair (c α ε : ℝ) (hα : α < 0) (hε : 0 < ε) :
    ∃ δ > 0, ∀ β, |β - α| ≤ δ →
      dampedRoot1 (c + ε) β < dampedRoot1 c α ∧ dampedRoot1 c α < dampedRoot1 (c - ε) β := by
  have hex : ∀ d r, 0 < r → ∃ δ > 0, ∀ β, |β - α| ≤ δ →
      |dampedRoot1 d β - dampedRoot1 d α| < r := fun d r hr ↦ by
    have hc : Continuous (fun a ↦ dampedRoot1 d a) := by
      simp_rw [dampedRoot1_apply]; fun_prop
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hc.continuousAt r hr
    exact ⟨δ / 2, half_pos hδ, fun β hβ ↦ by
      simpa [Real.dist_eq] using h (by rw [Real.dist_eq]; linarith)⟩
  obtain ⟨δ₁, hδ₁, h1⟩ := hex (c + ε) _
    (sub_pos.mpr (strictAnti_dampedRoot1_of_neg hα (show c < c + ε by linarith)))
  obtain ⟨δ₂, hδ₂, h2⟩ := hex (c - ε) _
    (sub_pos.mpr (strictAnti_dampedRoot1_of_neg hα (show c - ε < c by linarith)))
  exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun β hβ ↦
    ⟨by linarith [(abs_lt.mp (h1 β (hβ.trans (min_le_left _ _)))).2],
     by linarith [(abs_lt.mp (h2 β (hβ.trans (min_le_right _ _)))).1]⟩⟩

/-- **`C¹([0, 1])` continuity of the bistable wave speed**: for any compact-interval bistable
nonlinearity `f` and any `ε > 0`, there exists `δ > 0` such that any compact-interval bistable
nonlinearity `g` with `|g'_{[0,1]} - f'_{[0,1]}| ≤ δ` on `[0, 1]` has wave speed within `ε` of
`bistableWaveSpeed f η`. -/
theorem exists_abs_sub_bistableWaveSpeed_le {f : ℝ → ℝ} {η : ℝ}
    (hf : IsCompactIntervalBistable f η) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (g : ℝ → ℝ) (η' : ℝ), IsCompactIntervalBistable g η' →
      (∀ u ∈ Icc (0 : ℝ) 1, |derivWithin g (Icc 0 1) u - derivWithin f (Icc 0 1) u| ≤ δ) →
      |bistableWaveSpeed g η' - bistableWaveSpeed f η| ≤ ε := by
  set c := bistableWaveSpeed f η; set U := bistableWaveProfile f η
  have hU := isBistableTravelingWave_bistableWaveProfile hf
  obtain ⟨m, hm_pos, hp_ge⟩ := exists_phaseVelocity_lower_bound hf hU
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := exists_delta_dampedRoot1_pair c (derivWithin f (Icc 0 1) 0) ε
    hf.deriv_neg_at_zero hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_delta_dampedRoot1_pair (-c) (derivWithin f (Icc 0 1) 1) ε
    hf.deriv_neg_at_one hε
  let δ := min (ε * m / 2) (min δ₀ δ₁)
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min hδ₀_pos hδ₁_pos)
  refine ⟨δ, hδ_pos, fun g η' hg hdg ↦ ?_⟩
  have hmvt : ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ 1 →
      |(g b - f b) - (g a - f a)| ≤ δ * (b - a) := fun {a b} ha hab hb ↦ by
    obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope (g - f) hab
      ((hg.continuousOn.sub hf.continuousOn).mono (Icc_subset_Icc ha hb))
      ((((hg.contDiffOn.differentiableOn one_ne_zero).sub
        (hf.contDiffOn.differentiableOn one_ne_zero)).mono Ioo_subset_Icc_self).mono
        (Ioo_subset_Ioo ha hb))
    have hξ01 : ξ ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_lt hξ.1, hξ.2.trans_le hb⟩
    have hξcc : ξ ∈ Icc (0 : ℝ) 1 := ⟨hξ01.1.le, hξ01.2.le⟩
    have h1 := ((hg.contDiffOn.differentiableOn one_ne_zero ξ hξcc).hasDerivWithinAt.sub
      (hf.contDiffOn.differentiableOn one_ne_zero ξ hξcc).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds hξ01.1 hξ01.2)
    rw [show (g b - f b) - (g a - f a) = deriv (g - f) ξ * (b - a) by
        rw [hsl, div_mul_cancel₀ _ (sub_pos.mpr hab).ne']; rfl,
      h1.deriv, abs_mul, abs_of_pos (sub_pos.mpr hab)]
    exact mul_le_mul_of_nonneg_right (hdg ξ hξcc) (sub_pos.mpr hab).le
  have hδ_lt : δ < ε * m := (min_le_left _ _).trans_lt (half_lt_self (mul_pos hε hm_pos))
  have h0_pair := hδ₀ _ ((hdg 0 (left_mem_Icc.mpr zero_le_one)).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have h1_pair := hδ₁ _ ((hdg 1 (right_mem_Icc.mpr zero_le_one)).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hUg := isBistableTravelingWave_bistableWaveProfile hg
  have hcross_pos : ∀ {x Δc : ℝ}, x ∈ Ioo (0 : ℝ) 1 → ε < Δc →
      |g x - f x| < Δc * phaseVelocityProfile U x := fun {x Δc} hx hΔc ↦ by
    have hbd : |g x - f x| ≤ δ * min x (1 - x) := by
      rw [mul_min_of_nonneg _ _ hδ_pos.le]
      exact le_min (by simpa [hg.zero_eq_zero, hf.zero_eq_zero] using hmvt le_rfl hx.1 hx.2.le)
        (by simpa [hg.one_eq_zero, hf.one_eq_zero, abs_sub_comm] using hmvt hx.1.le hx.2 le_rfl)
    have hmin_pos : 0 < min x (1 - x) := lt_min hx.1 (sub_pos.mpr hx.2)
    have := mul_le_mul hΔc.le (hp_ge x hx) (mul_nonneg hm_pos.le hmin_pos.le) (by linarith)
    exact hbd.trans_lt (lt_of_lt_of_le (mul_lt_mul_of_pos_right hδ_lt hmin_pos) (by linarith))
  refine abs_le.mpr ⟨not_lt.mp fun hlt ↦ not_phaseVelocity_crossing hg hf hUg hU
      (h0_pair.2.trans (strictAnti_dampedRoot1_of_neg hg.deriv_neg_at_zero (by linarith)))
      (by rw [← dampedRoot1_neg_eq_neg_dampedRoot2, ← dampedRoot1_neg_eq_neg_dampedRoot2]
          exact (strictAnti_dampedRoot1_of_neg hg.deriv_neg_at_one (by linarith)).trans h1_pair.1)
      fun x hx heq ↦ by
        rw [heq]; linarith [(abs_lt.mp (hcross_pos (Δc := c - bistableWaveSpeed g η') hx
          (by linarith))).2],
    not_lt.mp fun hgt ↦ not_phaseVelocity_crossing hf hg hU hUg
      ((strictAnti_dampedRoot1_of_neg hg.deriv_neg_at_zero (by linarith)).trans h0_pair.1)
      (by rw [← dampedRoot1_neg_eq_neg_dampedRoot2, ← dampedRoot1_neg_eq_neg_dampedRoot2]
          exact h1_pair.2.trans (strictAnti_dampedRoot1_of_neg hg.deriv_neg_at_one (by linarith)))
      fun x hx _ ↦ by linarith [(abs_lt.mp (hcross_pos (Δc := bistableWaveSpeed g η' - c) hx
        (by linarith))).1]⟩

private lemma integral_rescaled_linear_perturbation_pos {f : ℝ → ℝ} {η Mf δ β : ℝ}
    (hf : IsCompactIntervalBistable f η) (hpos : 0 < ∫ u in (0 : ℝ)..1, f u)
    (hMf : ∀ u ∈ Icc (0 : ℝ) 1, |f u| ≤ Mf) (hβ_pos : 0 < β) (hβ_lt1 : β < 1)
    (htail_lt : (1 - β) * Mf < (∫ u in (0 : ℝ)..1, f u) / 4)
    (hδ_pos : 0 < δ) (hδ_lt : δ < (∫ u in (0 : ℝ)..1, f u) / 2) :
    0 < ∫ w in (0 : ℝ)..1, (f (β * w) - δ * (β * w)) / β := by
  let fδ : ℝ → ℝ := fun u ↦ f u - δ * u
  change 0 < ∫ w in (0 : ℝ)..1, fδ (β * w) / β
  rw [show ∫ w in (0 : ℝ)..1, fδ (β * w) / β = (∫ u in (0 : ℝ)..β, fδ u) / β ^ 2 by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_mul_left fδ hβ_pos.ne',
      mul_zero, mul_one, smul_eq_mul]; field_simp [hβ_pos.ne']]
  refine div_pos ?_ (sq_pos_of_pos hβ_pos)
  have hint : ∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → IntervalIntegrable f volume a b :=
    fun _ _ ha hb ↦ (hf.continuousOn.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have h0β := hint 0 β (left_mem_Icc.mpr zero_le_one) ⟨hβ_pos.le, hβ_lt1.le⟩
  have h1 := intervalIntegral.integral_sub h0β
    ((continuous_const.mul continuous_id).intervalIntegrable 0 β :
      IntervalIntegrable (fun u : ℝ ↦ δ * u) volume 0 β)
  have h2 := intervalIntegral.integral_add_adjacent_intervals h0β
    (hint β 1 ⟨hβ_pos.le, hβ_lt1.le⟩ (right_mem_Icc.mpr zero_le_one))
  have h3 : ∫ u in (0 : ℝ)..β, δ * u = δ * β ^ 2 / 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  have htail_norm := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := β) (b := 1)
    (C := Mf) fun t ht ↦ by
      simpa [Real.norm_eq_abs] using
        hMf t ⟨hβ_pos.le.trans (uIoc_of_le hβ_lt1.le ▸ ht).1.le, (uIoc_of_le hβ_lt1.le ▸ ht).2⟩
  rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hβ_lt1), mul_comm] at htail_norm
  have : ∫ u in β..1, f u ≤ (1 - β) * Mf := (le_abs_self _).trans htail_norm
  have : β ^ 2 < 1 := by nlinarith
  dsimp [fδ] at h1 ⊢; nlinarith

/-- **Small linear perturbation preserves bistability and positive potential**: if `f` is
compact-interval bistable with `0 < ∫₀¹ f`, then for every target `r < 1` there exists `δ₀ > 0`
such that for every `δ ∈ (0, δ₀)`, the linearly perturbed nonlinearity `u ↦ f u - δ u` has unique
positive roots `η' ∈ (η, β)` and `β ∈ (r, 1)` whose rescaling `w ↦ (f (β w) - δ β w) / β` is
compact-interval bistable with strictly positive integral on `[0, 1]`. -/
theorem exists_rescaled_linear_perturbation_bistable {f : ℝ → ℝ} {η : ℝ}
    (hf : IsCompactIntervalBistable f η) (hpos : 0 < ∫ u in (0 : ℝ)..1, f u)
    {r : ℝ} (hr : r < 1) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
      ∃ η' β : ℝ, η < η' ∧ η' < β ∧ r < β ∧ β < 1 ∧
        IsCompactIntervalBistable (fun w ↦ (f (β * w) - δ * (β * w)) / β) (η' / β) ∧
        0 < ∫ w in (0 : ℝ)..1, (f (β * w) - δ * (β * w)) / β := by
  have hcont_d := hf.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  let Mf : ℝ := |M₀| + 1; have hMf_pos : 0 < Mf := by positivity
  have hMf : ∀ u ∈ Icc (0 : ℝ) 1, |f u| ≤ Mf := fun u hu ↦
    (by simpa [Real.norm_eq_abs] using hM₀ u hu : |f u| ≤ M₀).trans (by linarith [le_abs_self M₀])
  obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := Metric.continuousWithinAt_iff.mp
    (hcont_d η ⟨hf.eta_pos.le, hf.eta_lt_one.le⟩) _ (half_pos hf.derivWithin_eta_pos)
  obtain ⟨ρ₂, hρ₂_pos, hρ₂⟩ := Metric.continuousWithinAt_iff.mp
    (hcont_d 1 (right_mem_Icc.mpr zero_le_one)) _ (half_pos (neg_pos.mpr hf.deriv_neg_at_one))
  let d := min (min (min (ρ₁ / 2) (ρ₂ / 2)) ((1 - η) / 4))
    (min ((1 - r) / 2) ((∫ u in (0 : ℝ)..1, f u) / (4 * Mf)))
  have hd_pos : 0 < d := lt_min (lt_min (lt_min (half_pos hρ₁_pos) (half_pos hρ₂_pos))
    (by linarith [hf.eta_lt_one]))
    (lt_min (half_pos (sub_pos.mpr hr)) (div_pos hpos (by positivity)))
  have hgap : η + d < 1 - d := by
    have : d ≤ (1 - η) / 4 := (min_le_left _ _).trans (min_le_right _ _); linarith [hf.eta_lt_one]
  obtain ⟨u_m, hum_mem, hum_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hgap.le)
    (hf.continuousOn.mono fun u hu ↦ ⟨by linarith [hu.1, hf.eta_pos], by linarith [hu.2]⟩)
  let δ₀ := min (min (derivWithin f (Icc 0 1) η / 2) (f u_m)) ((∫ u in (0 : ℝ)..1, f u) / 2)
  refine ⟨δ₀, lt_min (lt_min (half_pos hf.derivWithin_eta_pos)
    (hf.pos_of_mem_Ioo_right ⟨by linarith [hum_mem.1], by linarith [hum_mem.2]⟩))
    (half_pos hpos), fun δ hδ ↦ ?_⟩
  let fδ : ℝ → ℝ := fun u ↦ f u - δ * u
  have hfδ_cd : ContDiffOn ℝ 1 fδ (Icc 0 1) :=
    hf.contDiffOn.sub (contDiffOn_const.mul contDiffOn_id)
  have hfδ_dw : ∀ u ∈ Icc (0 : ℝ) 1, derivWithin fδ (Icc 0 1) u = derivWithin f (Icc 0 1) u - δ :=
    fun u hu ↦ ((((hf.contDiffOn.differentiableOn one_ne_zero u hu).hasDerivWithinAt).sub
      (((hasDerivWithinAt_id u (Icc 0 1)).const_mul δ).congr_deriv (mul_one δ)))).derivWithin
        (uniqueDiffOn_Icc zero_lt_one u hu)
  have hfδ_mid : ∀ u ∈ Icc (η + d) (1 - d), 0 < fδ u := fun u hu ↦ by
    have := hδ.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hfm : f u_m ≤ f u := hum_min hu; have : u ≤ 1 := by linarith [hu.2]
    dsimp [fδ]; nlinarith [hδ.1]
  have hd_pos_l : ∀ u ∈ Ioo η (η + d), 0 < derivWithin f (Icc 0 1) u - δ := fun u hu ↦ by
    have : d ≤ ρ₁ / 2 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    have := hδ.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hd := hρ₁ ⟨(hf.eta_pos.trans hu.1).le, by linarith [hu.2]⟩
      (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]; linarith [hu.2, hρ₁_pos])
    rw [Real.dist_eq, abs_lt] at hd; linarith
  have hd_neg_r : ∀ u ∈ Ioo (1 - d) 1, derivWithin f (Icc 0 1) u - δ < 0 := fun u hu ↦ by
    have : d ≤ ρ₂ / 2 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    have hd := hρ₂ ⟨by linarith [hu.1, hf.eta_pos], hu.2.le⟩
      (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu.2)]; linarith [hu.1, hρ₂_pos])
    rw [Real.dist_eq, abs_lt] at hd; linarith [hδ.1]
  have hcont_l : ContinuousOn fδ (Icc η (η + d)) :=
    hfδ_cd.continuousOn.mono fun u hu ↦ ⟨by linarith [hu.1, hf.eta_pos], by linarith [hu.2]⟩
  have hcont_r : ContinuousOn fδ (Icc (1 - d) 1) :=
    hfδ_cd.continuousOn.mono fun u hu ↦ ⟨by linarith [hu.1, hf.eta_pos], hu.2⟩
  have hfδ_inc : StrictMonoOn fδ (Icc η (η + d)) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    hcont_l fun u hu ↦ by
      rw [interior_Icc] at hu
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds (hf.eta_pos.trans hu.1)
            (show u < 1 by linarith [hu.2])),
        hfδ_dw u ⟨(hf.eta_pos.trans hu.1).le, by linarith [hu.2]⟩]; exact hd_pos_l u hu
  have hfδ_dec : StrictAntiOn fδ (Icc (1 - d) 1) := strictAntiOn_of_deriv_neg (convex_Icc _ _)
    hcont_r fun u hu ↦ by
      rw [interior_Icc] at hu
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds (show 0 < u by linarith [hu.1, hf.eta_pos]) hu.2),
        hfδ_dw u ⟨by linarith [hu.1, hf.eta_pos], hu.2.le⟩]; exact hd_neg_r u hu
  obtain ⟨η', hη'_oo, hη'_eq⟩ := intermediate_value_Ioo (show η ≤ η + d by linarith) hcont_l
    ⟨by dsimp [fδ]; rw [hf.eta_eq_zero]; nlinarith [hf.eta_pos, hδ.1],
     hfδ_mid _ (left_mem_Icc.mpr hgap.le)⟩
  obtain ⟨β, hβ_oo, hβ_eq⟩ := intermediate_value_Ioo' (show 1 - d ≤ 1 by linarith) hcont_r
    ⟨by dsimp [fδ]; rw [hf.one_eq_zero]; linarith [hδ.1], hfδ_mid _ (right_mem_Icc.mpr hgap.le)⟩
  have hβ_pos : 0 < β := by linarith [hf.eta_pos, hη'_oo.1, hη'_oo.2, hβ_oo.1]
  have hη'_lt_β : η' < β := hη'_oo.2.trans (hgap.trans hβ_oo.1)
  let g : ℝ → ℝ := fun w ↦ fδ (β * w) / β
  have hmaps : MapsTo (fun w : ℝ ↦ β * w) (Icc 0 1) (Icc 0 1) := fun w hw ↦
    ⟨mul_nonneg hβ_pos.le hw.1, (mul_le_of_le_one_right hβ_pos.le hw.2).trans hβ_oo.2.le⟩
  have hg_dw : ∀ w ∈ Icc (0 : ℝ) 1,
      derivWithin g (Icc 0 1) w = derivWithin f (Icc 0 1) (β * w) - δ := fun w hw ↦ by
    have hc := ((hfδ_cd.differentiableOn one_ne_zero _ (hmaps hw)).hasDerivWithinAt.comp w
      (((hasDerivWithinAt_id w (Icc 0 1)).const_mul β).congr_deriv (mul_one β)) hmaps).div_const β
    rw [hfδ_dw _ (hmaps hw), mul_div_cancel_right₀ _ hβ_pos.ne'] at hc
    exact hc.derivWithin (uniqueDiffOn_Icc zero_lt_one w hw)
  refine ⟨η', β, hη'_oo.1, hη'_lt_β,
    by have : d ≤ (1 - r) / 2 := (min_le_right _ _).trans (min_le_left _ _); linarith [hβ_oo.1],
    hβ_oo.2, ?_, integral_rescaled_linear_perturbation_pos hf hpos hMf hβ_pos hβ_oo.2 (by
      have h2 : d ≤ (∫ u in (0 : ℝ)..1, f u) / (4 * Mf) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have : d * Mf ≤ (∫ u in (0 : ℝ)..1, f u) / 4 :=
        (mul_le_mul_of_nonneg_right h2 hMf_pos.le).trans_eq (by field_simp [hMf_pos.ne'])
      nlinarith [hβ_oo.1]) hδ.1 (hδ.2.trans_le (min_le_right _ _))⟩
  refine ⟨div_pos (hf.eta_pos.trans hη'_oo.1) hβ_pos, (div_lt_one hβ_pos).mpr hη'_lt_β,
    (hfδ_cd.comp (contDiffOn_const.mul contDiffOn_id) hmaps).div_const β, fun w hw ↦ ?_,
    by rw [hg_dw 0 (left_mem_Icc.mpr zero_le_one), mul_zero]; linarith [hf.deriv_neg_at_zero, hδ.1],
    by rw [hg_dw (η' / β) ⟨(div_pos (hf.eta_pos.trans hη'_oo.1) hβ_pos).le,
          ((div_lt_one hβ_pos).mpr hη'_lt_β).le⟩, mul_div_cancel₀ _ hβ_pos.ne']
       exact hd_pos_l η' hη'_oo,
    by rw [hg_dw 1 (right_mem_Icc.mpr zero_le_one), mul_one]; exact hd_neg_r β hβ_oo⟩
  refine ⟨fun hgw ↦ ?_, by
    rintro (rfl | rfl | rfl) <;> dsimp [g, fδ]
    · rw [mul_zero, hf.zero_eq_zero]; simp
    · rw [mul_div_cancel₀ _ hβ_pos.ne']; change fδ η' / β = 0; rw [hη'_eq, zero_div]
    · rw [mul_one]; change fδ β / β = 0; rw [hβ_eq, zero_div]⟩
  have hfz : fδ (β * w) = 0 := (div_eq_zero_iff.mp hgw).resolve_right hβ_pos.ne'
  rcases eq_or_lt_of_le hw.1 with rfl | hw0; · exact Or.inl rfl
  rcases eq_or_lt_of_le hw.2 with rfl | hw1; · exact Or.inr (Or.inr rfl)
  have hbw_pos : 0 < β * w := mul_pos hβ_pos hw0
  have hbw_ltβ : β * w < β := (mul_lt_iff_lt_one_right hβ_pos).mpr hw1
  by_cases h1 : β * w ≤ η
  · linarith [hf.nonpos_of_mem_Icc_left ⟨hbw_pos.le, h1⟩, mul_pos hδ.1 hbw_pos, hfz]
  · by_cases h2 : β * w ≤ η + d
    · exact Or.inr (Or.inl ((eq_div_iff hβ_pos.ne').mpr (mul_comm w β ▸
        hfδ_inc.injOn ⟨(not_le.mp h1).le, h2⟩ ⟨hη'_oo.1.le, hη'_oo.2.le⟩
          (hfz.trans hη'_eq.symm))))
    · by_cases h3 : β * w ≤ 1 - d
      · linarith [hfδ_mid (β * w) ⟨(not_le.mp h2).le, h3⟩]
      · exact absurd (hfδ_dec.injOn ⟨(not_le.mp h3).le, hbw_ltβ.le.trans hβ_oo.2.le⟩
          ⟨hβ_oo.1.le, hβ_oo.2.le⟩ (hfz.trans hβ_eq.symm)) hbw_ltβ.ne

/-- **Existence of invading traveling waves under small linear damping `f(u) - δ u`**: if `f` is
compact-interval bistable with `0 < ∫₀¹ f`, then for every target `r < 1` there exists `δ₀ > 0`
such that for every `δ ∈ (0, δ₀)`, the equation `-U'' - c U' = f(U) - δ U` admits a strictly
increasing invading traveling wave with `c < 0`, `U(-∞) = 0`, `U(+∞) = β ∈ (r, 1)`, and
`U'(±∞) = 0`. -/
theorem exists_invading_wave_linear_perturbation {f : ℝ → ℝ} {η : ℝ}
    (hf : IsCompactIntervalBistable f η) (hpos : 0 < ∫ u in (0 : ℝ)..1, f u)
    {r : ℝ} (hr : r < 1) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
      ∃ β ∈ Ioo r 1, ∃ c < 0, ∃ U : ℝ → ℝ,
        IsDampedSecondOrderSolution (fun u ↦ f u - δ * u) c U ∧
        (∀ s : ℝ, U s ∈ Ioo 0 β) ∧ (∀ s : ℝ, 0 < deriv U s) ∧
        Tendsto U atBot (𝓝 0) ∧ Tendsto U atTop (𝓝 β) ∧
        Tendsto (deriv U) atBot (𝓝 0) ∧ Tendsto (deriv U) atTop (𝓝 0) := by
  obtain ⟨δ₀, hδ₀, hper⟩ := exists_rescaled_linear_perturbation_bistable hf hpos hr
  refine ⟨δ₀, hδ₀, fun δ hδ ↦ ?_⟩
  obtain ⟨η', β, hη', hη'β, hrβ, hβ1, hg, hpos_g⟩ := hper δ hδ
  have hβ_pos : 0 < β := (hf.eta_pos.trans hη').trans hη'β
  set g : ℝ → ℝ := fun w ↦ (f (β * w) - δ * (β * w)) / β
  have hW := isBistableTravelingWave_bistableWaveProfile hg
  let U : ℝ → ℝ := fun s ↦ β * bistableWaveProfile g (η' / β) s
  have hdeq : deriv U = fun s ↦ β * deriv (bistableWaveProfile g (η' / β)) s :=
    funext fun s ↦ ((hW.sol.hasDerivAt s).const_mul β).deriv
  refine ⟨β, ⟨hrβ, hβ1⟩, bistableWaveSpeed g (η' / β), (bistableWaveSpeed_neg_iff hg).mpr hpos_g,
    U, fun s ↦ ⟨by rw [hdeq]; exact (hW.sol.hasDerivAt s).const_mul β, ?_⟩,
    fun s ↦ ⟨mul_pos hβ_pos (hW.mem_Ioo s).1,
      (mul_lt_iff_lt_one_right hβ_pos).mpr (hW.mem_Ioo s).2⟩,
    fun s ↦ by rw [hdeq]; exact mul_pos hβ_pos (hW.deriv_pos s),
    by simpa [U] using hW.tendsto_atBot.const_mul β,
    by simpa [U] using hW.tendsto_atTop.const_mul β,
    by rw [hdeq]; simpa using hW.tendsto_deriv_atBot.const_mul β,
    by rw [hdeq]; simpa using hW.tendsto_deriv_atTop.const_mul β⟩
  rw [hdeq]
  refine ((hW.sol.hasDerivAt_deriv s).const_mul β).congr_deriv ?_
  have hg_at : g (bistableWaveProfile g (η' / β) s) = (f (U s) - δ * U s) / β := rfl
  rw [hg_at, mul_sub, mul_div_cancel₀ _ hβ_pos.ne']; dsimp only [U]; ring

end ComparisonAndPerturbation

/-! ### 5. Concrete Allee Cubic / Huxley Witnesses and Non-Vacuity -/
section Witnesses

/-- For every `η : ℝ`, `huxleyWave` is a monotone bistable traveling wave for `alleeCubic η`
at speed `√2 * (η - 1 / 2)`. -/
theorem isBistableTravelingWave_huxleyWave (η : ℝ) :
    IsBistableTravelingWave (alleeCubic η) (Real.sqrt 2 * (η - 1 / 2)) huxleyWave :=
  ⟨isUnitIntervalTravelingWave_huxleyWave η, deriv_huxleyWave_pos,
    (isUnstableSaddleBranch_huxleyWave η).tendsto_deriv_atBot,
    (isStableSaddleBranch_huxleyWave η).tendsto_deriv_atTop⟩

/-- **Exact Allee cubic wave speed**: for every `η ∈ (0, 1)`,
`bistableWaveSpeed (alleeCubic η) η = √2 * (η - 1 / 2)`. -/
theorem bistableWaveSpeed_alleeCubic {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    bistableWaveSpeed (alleeCubic η) η = Real.sqrt 2 * (η - 1 / 2) :=
  (eq_bistableWaveSpeed_of_isBistableTravelingWave
    (isCompactIntervalBistable_alleeCubic h0 h1) (isBistableTravelingWave_huxleyWave η)).symm

/-- For the balanced Allee cubic (`η = 1 / 2`), the canonical normalized profile equals
`huxleyWave`. -/
theorem bistableWaveProfile_alleeCubic_half :
    bistableWaveProfile (alleeCubic (1 / 2)) (1 / 2) = huxleyWave :=
  (eq_bistableWaveProfile_of_zero_eq
    (isCompactIntervalBistable_alleeCubic (by norm_num) (by norm_num))
    (isUnitIntervalTravelingWave_huxleyWave (1 / 2)) huxleyWave_zero).symm

/-- Positive, negative, and speed-sign witnesses for `IsBistableTravelingWave` and
`bistableWaveSpeed`. -/
theorem exists_bistableTravelingWave_witness_and_counterexamples :
    IsBistableTravelingWave (alleeCubic (1 / 4)) (Real.sqrt 2 * (1 / 4 - 1 / 2)) huxleyWave ∧
      ¬ IsBistableTravelingWave (alleeCubic (1 / 2)) 0 (fun _ ↦ 0) ∧
      ¬ IsBistableTravelingWave (alleeCubic (1 / 2)) 0 (fun s ↦ 1 - huxleyWave s) ∧
      bistableWaveSpeed (alleeCubic (1 / 4)) (1 / 4) < 0 ∧
      bistableWaveSpeed (alleeCubic (1 / 2)) (1 / 2) = 0 ∧
      0 < bistableWaveSpeed (alleeCubic (3 / 4)) (3 / 4) := by
  have hs := Real.sqrt_pos.mpr two_pos
  refine ⟨isBistableTravelingWave_huxleyWave (1 / 4), fun h ↦ lt_irrefl 0 (h.mem_Ioo 0).1,
    fun h ↦ by
      have : (0 : ℝ) = 1 := tendsto_nhds_unique h.tendsto_atBot
        (by simpa using tendsto_const_nhds.sub tendsto_huxleyWave_atBot)
      norm_num at this,
    by rw [bistableWaveSpeed_alleeCubic (by norm_num) (by norm_num)]; nlinarith,
    by rw [bistableWaveSpeed_alleeCubic (by norm_num) (by norm_num)]; norm_num,
    by rw [bistableWaveSpeed_alleeCubic (by norm_num) (by norm_num)]; nlinarith⟩

end Witnesses

end ODE
