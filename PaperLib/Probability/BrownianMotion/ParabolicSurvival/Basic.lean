module

public import PaperLib.Probability.BrownianMotion.ParabolicSurvival.GrowthTubes

import Mathlib.Data.NNRat.Encodable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Canonical Parabolic-Drift Survival Functions, Dyadic Tails, Continuity, and Boundary Limits

This module defines the canonical finite-horizon and infinite-horizon parabolic-drift Brownian
survival functions `parabolicSurvivalHorizon` and `parabolicSurvival` on Wiener space and proves
their law invariance, monotonicity, strict `(0, 1)` bounds, quantitative `R⁻³` dyadic tail decay,
uniform boundary limits as `x ↓ 0` and `x → ∞`, and joint continuity on `ℝ × ℝ`.

## Main declarations

* `ProbabilityTheory.parabolicSurvivalHorizon`, `ProbabilityTheory.parabolicSurvivalHorizon_def`,
  `ProbabilityTheory.parabolicSurvivalHorizon_nonneg`,
  `ProbabilityTheory.parabolicSurvivalHorizon_le_one`,
  `ProbabilityTheory.parabolicSurvivalHorizon_antitone_horizon`,
  `ProbabilityTheory.parabolicSurvivalHorizon_mono_left`,
  `ProbabilityTheory.parabolicSurvivalHorizon_antitone_right`,
  `ProbabilityTheory.parabolicSurvivalHorizon_eq_of_isBrownianReal`
* `ProbabilityTheory.parabolicSurvival`, `ProbabilityTheory.parabolicSurvival_def`,
  `ProbabilityTheory.parabolicSurvival_of_nonpos`, `ProbabilityTheory.parabolicSurvival_nonneg`,
  `ProbabilityTheory.parabolicSurvival_le_one`,
  `ProbabilityTheory.parabolicSurvival_eq_of_isBrownianReal`,
  `ProbabilityTheory.parabolicSurvival_mono_left`,
  `ProbabilityTheory.parabolicSurvival_antitone_right`,
  `ProbabilityTheory.parabolicSurvival_pos_of_pos`, `ProbabilityTheory.parabolicSurvival_lt_one`
* `ProbabilityTheory.parabolicSurvivalHorizon_sub_le`,
  `ProbabilityTheory.tendsto_parabolicSurvivalHorizon_atTop`
* `ProbabilityTheory.tendsto_parabolicSurvival_zero_uniform`,
  `ProbabilityTheory.tendsto_parabolicSurvival_atTop_uniform`,
  `ProbabilityTheory.continuous_parabolicSurvival`
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section ParabolicSurvivalFunction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Finite-horizon parabolic-drift survival probability
`p_R(x, λ) = P(∀ s ∈ [0, R], 0 < x + B_s - λ s + s² / 2)` on the canonical Wiener space. -/
def parabolicSurvivalHorizon (R : ℝ≥0) (x lam : ℝ) : ℝ :=
  stdWienerInfinitePi.real
    {ω | ∀ s ∈ Icc 0 R, 0 < x + gluedWienerProcess s ω - lam * (s : ℝ) + (s : ℝ) ^ 2 / 2}

theorem parabolicSurvivalHorizon_def (R : ℝ≥0) (x lam : ℝ) :
    parabolicSurvivalHorizon R x lam =
      stdWienerInfinitePi.real
        {ω | ∀ s ∈ Icc 0 R, 0 < x + gluedWienerProcess s ω - lam * (s : ℝ) + (s : ℝ) ^ 2 / 2} :=
  rfl

/-- Infinite-horizon one-sided parabolic-drift Brownian survival probability `p(x, λ)`, equal to
`P(∀ s ≥ 0, 0 < x + B_s - λ s + s² / 2)` for `x > 0` and `0` for `x ≤ 0`. -/
def parabolicSurvival (x lam : ℝ) : ℝ :=
  if 0 < x then
    stdWienerInfinitePi.real
      {ω | ∀ s : ℝ≥0, 0 < x + gluedWienerProcess s ω - lam * (s : ℝ) + (s : ℝ) ^ 2 / 2}
  else 0

theorem parabolicSurvival_def (x lam : ℝ) :
    parabolicSurvival x lam =
      if 0 < x then
        stdWienerInfinitePi.real
          {ω | ∀ s : ℝ≥0, 0 < x + gluedWienerProcess s ω - lam * (s : ℝ) + (s : ℝ) ^ 2 / 2}
      else 0 :=
  rfl

@[simp]
theorem parabolicSurvival_of_nonpos {x : ℝ} (hx : x ≤ 0) (lam : ℝ) :
    parabolicSurvival x lam = 0 :=
  by simp [parabolicSurvival_def, hx.not_gt]

theorem parabolicSurvivalHorizon_nonneg (R : ℝ≥0) (x lam : ℝ) :
    0 ≤ parabolicSurvivalHorizon R x lam :=
  measureReal_nonneg

theorem parabolicSurvivalHorizon_le_one (R : ℝ≥0) (x lam : ℝ) :
    parabolicSurvivalHorizon R x lam ≤ 1 :=
  measureReal_le_one

theorem parabolicSurvival_nonneg (x lam : ℝ) : 0 ≤ parabolicSurvival x lam := by
  rw [parabolicSurvival_def]
  split_ifs with hx
  · exact measureReal_nonneg
  · exact le_rfl

theorem parabolicSurvival_le_one (x lam : ℝ) : parabolicSurvival x lam ≤ 1 := by
  rw [parabolicSurvival_def]
  split_ifs with hx
  · exact measureReal_le_one
  · exact zero_le_one

/-- On `x ≤ 0`, even the unguarded infinite-horizon positivity event has probability `0` for any
Brownian motion because `B_0 = 0` almost surely. -/
private lemma measureReal_forall_parabolic_pos_of_nonpos (hB : IsBrownianReal B P)
    {x : ℝ} (hx : x ≤ 0) (lam : ℝ) :
    P.real {ω | ∀ s : ℝ≥0, 0 < x + B s ω - lam * (s : ℝ) + (s : ℝ) ^ 2 / 2} = 0 := by
  have hnull : P {ω | ∀ s : ℝ≥0, 0 < x + B s ω - lam * (s : ℝ) + (s : ℝ) ^ 2 / 2} = 0 := by
    refine measure_mono_null (t := {ω | B 0 ω ≠ 0}) (fun ω hω h0 ↦ ?_)
      (ae_iff.mp hB.eval_zero_ae_eq_zero)
    have h := hω 0
    simp only [NNReal.coe_zero, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, add_zero, h0] at h
    exact hx.not_gt h
  simp [measureReal_def, hnull]

private lemma parabolicSurvival_eq_raw (x lam : ℝ) :
    parabolicSurvival x lam =
      stdWienerInfinitePi.real
        {ω | ∀ s : ℝ≥0, 0 < x + gluedWienerProcess s ω - lam * (s : ℝ) + (s : ℝ) ^ 2 / 2} := by
  rw [parabolicSurvival_def]
  split_ifs with hx
  · rfl
  · exact (measureReal_forall_parabolic_pos_of_nonpos isBrownianReal_gluedWienerProcess
      (not_lt.mp hx) lam).symm

/-- Openness of the strict positivity set `{γ | ∀ u, 0 < x + γ u + g (R * u)}` on `C(I, ℝ)`. -/
private lemma isOpen_pathSurvivalSet (R : ℝ≥0) (x lam : ℝ) :
    IsOpen {γ : C(unitInterval, ℝ) |
      ∀ u : unitInterval,
        0 < x + γ u - lam * (R * (u : ℝ).toNNReal : ℝ) + (R * (u : ℝ).toNNReal : ℝ) ^ 2 / 2} := by
  let d : C(unitInterval, ℝ) :=
    ⟨fun u ↦ x - lam * (R * (u : ℝ).toNNReal : ℝ) + (R * (u : ℝ).toNNReal : ℝ) ^ 2 / 2,
      by fun_prop⟩
  have heq : {γ : C(unitInterval, ℝ) | ∀ u : unitInterval,
      0 < x + γ u - lam * (R * (u : ℝ).toNNReal : ℝ) + (R * (u : ℝ).toNNReal : ℝ) ^ 2 / 2} =
      (fun γ : C(unitInterval, ℝ) ↦ γ + d) ⁻¹'
        {γ : C(unitInterval, ℝ) | ∀ u : unitInterval, -γ u < 0} := by
    ext γ; simp only [mem_preimage, mem_ofPred_eq, ContinuousMap.add_apply, ContinuousMap.coe_mk,
      neg_lt_zero, d]
    exact forall_congr' fun _ ↦ by constructor <;> intro h <;> linarith
  rw [heq]
  refine IsOpen.preimage (continuous_id.add continuous_const) (Metric.isOpen_iff.mpr fun γ hγ ↦ ?_)
  have hcont : Continuous (fun u : unitInterval ↦ -γ u) := γ.continuous.neg
  obtain ⟨u₀, _, hu₀⟩ := (isCompact_univ.image hcont).sSup_mem (Set.univ_nonempty.image _)
  set M := sSup ((fun u : unitInterval ↦ -γ u) '' univ)
  refine ⟨-M, neg_pos.mpr (hu₀ ▸ hγ u₀), fun γ' hγ' u ↦ ?_⟩
  have hd : |γ' u - γ u| < -M := (ContinuousMap.dist_apply_le_dist u).trans_lt hγ'
  have hγu : -γ u ≤ M := le_csSup (isCompact_univ.image hcont).bddAbove ⟨u, trivial, rfl⟩
  linarith [(abs_lt.mp hd).1]

private lemma ae_horizon_eq_preimage_pathOnIcc (hB : IsBrownianReal B P)
    {R : ℝ≥0} (hR : 0 < R) (x lam : ℝ) :
    {ω | ∀ s ∈ Icc 0 R, 0 < x + B s ω - lam * (s : ℝ) + (s : ℝ) ^ 2 / 2} =ᵐ[P]
      pathOnIcc R B ⁻¹' {γ : C(unitInterval, ℝ) | ∀ u : unitInterval,
        0 < x + γ u - lam * (R * (u : ℝ).toNNReal : ℝ) +
          (R * (u : ℝ).toNNReal : ℝ) ^ 2 / 2} := by
  filter_upwards [hB.cont] with ω hω
  refine ⟨fun h u ↦ ?_, fun h s hs ↦ ?_⟩
  · rw [pathOnIcc_apply_of_continuous hω]
    have hu1 : (u : ℝ).toNNReal ≤ 1 := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ u.2.1]; exact u.2.2
    exact h _ ⟨bot_le, by simpa using mul_le_mul_of_nonneg_left hu1 R.2⟩
  · let u : unitInterval := ⟨(s : ℝ) / R, div_nonneg s.2 R.2,
      (div_le_one (NNReal.coe_pos.mpr hR)).mpr (NNReal.coe_le_coe.mpr hs.2)⟩
    have hu := h u
    rw [pathOnIcc_apply_of_continuous hω] at hu
    have harg : R * (u : ℝ).toNNReal = s := by
      ext; simp [u, Real.coe_toNNReal _ u.2.1, mul_div_cancel₀ _ (NNReal.coe_pos.mpr hR).ne']
    have harg_r : (R : ℝ) * ((u : ℝ).toNNReal : ℝ) = (s : ℝ) := by
      simpa using congrArg NNReal.toReal harg
    rwa [harg, harg_r] at hu

private lemma nullMeasurableSet_horizon (hB : IsBrownianReal B P) (R : ℝ≥0) (x lam : ℝ) :
    NullMeasurableSet
      {ω | ∀ s ∈ Icc 0 R, 0 < x + B s ω - lam * (s : ℝ) + (s : ℝ) ^ 2 / 2} P := by
  by_cases hR : R = 0
  · subst hR
    have hae : {ω | ∀ s ∈ Icc (0 : ℝ≥0) 0,
        0 < x + B s ω - lam * (s : ℝ) + (s : ℝ) ^ 2 / 2} =ᵐ[P] {ω | 0 < x} := by
      filter_upwards [hB.eval_zero_ae_eq_zero] with ω h0; simp [Icc_self, h0]
    exact NullMeasurableSet.congr (by by_cases hx : 0 < x <;> simp [hx]) hae.symm
  · have hR_pos : 0 < R := pos_iff_ne_zero.mpr hR
    exact NullMeasurableSet.congr
      ((hB.hasLaw_pathOnIcc hR_pos).aemeasurable.nullMeasurable
        (isOpen_pathSurvivalSet R x lam).measurableSet)
      (ae_horizon_eq_preimage_pathOnIcc hB hR_pos x lam).symm

/-- **Law invariance of `parabolicSurvivalHorizon`**: for any `IsBrownianReal B P`,
`parabolicSurvivalHorizon R x lam` equals the `P`-probability of survival on `[0, R]`. -/
theorem parabolicSurvivalHorizon_eq_of_isBrownianReal (hB : IsBrownianReal B P)
    (R : ℝ≥0) (x lam : ℝ) :
    parabolicSurvivalHorizon R x lam =
      P.real {ω | ∀ s ∈ Icc 0 R, 0 < x + B s ω - lam * (s : ℝ) + (s : ℝ) ^ 2 / 2} := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  by_cases hR : R = 0
  · subst hR
    have hB0 : {ω | ∀ s ∈ Icc (0 : ℝ≥0) 0,
        0 < x + B s ω - lam * (s : ℝ) + (s : ℝ) ^ 2 / 2} =ᵐ[P] {ω | 0 < x} := by
      filter_upwards [hB.eval_zero_ae_eq_zero] with ω h0; simp [Icc_self, h0]
    have hG0 : {ω | ∀ s ∈ Icc (0 : ℝ≥0) 0,
        0 < x + gluedWienerProcess s ω - lam * (s : ℝ) + (s : ℝ) ^ 2 / 2} =ᵐ[stdWienerInfinitePi]
        {ω | 0 < x} := by
      filter_upwards [isBrownianReal_gluedWienerProcess.eval_zero_ae_eq_zero] with ω h0
      simp [Icc_self, h0]
    rw [parabolicSurvivalHorizon_def, measureReal_congr hG0, measureReal_congr hB0]
    by_cases hx : 0 < x <;> simp [hx]
  · have hR_pos : 0 < R := pos_iff_ne_zero.mpr hR
    have hA_meas := (isOpen_pathSurvivalSet R x lam).measurableSet
    rw [parabolicSurvivalHorizon_def,
      measureReal_congr
        (ae_horizon_eq_preimage_pathOnIcc isBrownianReal_gluedWienerProcess hR_pos x lam),
      measureReal_congr (ae_horizon_eq_preimage_pathOnIcc hB hR_pos x lam),
      measureReal_def, measureReal_def,
      ← Measure.map_apply_of_aemeasurable
        (isBrownianReal_gluedWienerProcess.hasLaw_pathOnIcc hR_pos).aemeasurable hA_meas,
      isBrownianReal_gluedWienerProcess.map_pathOnIcc_eq hB hR_pos,
      Measure.map_apply_of_aemeasurable (hB.hasLaw_pathOnIcc hR_pos).aemeasurable hA_meas]

/-- Monotonicity of `parabolicSurvivalHorizon` in `R` (antitone in horizon). -/
theorem parabolicSurvivalHorizon_antitone_horizon (x lam : ℝ) :
    Antitone fun R : ℝ≥0 ↦ parabolicSurvivalHorizon R x lam := fun _ _ hR ↦
  measureReal_mono fun _ hω s hs ↦ hω s ⟨hs.1, hs.2.trans hR⟩

theorem parabolicSurvivalHorizon_mono_left (R : ℝ≥0) (lam : ℝ) :
    Monotone fun x : ℝ ↦ parabolicSurvivalHorizon R x lam := fun _ _ hx ↦
  measureReal_mono fun _ hω s hs ↦ by linarith [hω s hs]

theorem parabolicSurvivalHorizon_antitone_right (R : ℝ≥0) (x : ℝ) :
    Antitone fun lam : ℝ ↦ parabolicSurvivalHorizon R x lam := fun lam₁ lam₂ hlam ↦
  measureReal_mono fun _ hω s hs ↦ by
    have : lam₁ * (s : ℝ) ≤ lam₂ * (s : ℝ) := mul_le_mul_of_nonneg_right hlam s.2
    linarith [hω s hs]

theorem parabolicSurvival_mono_left (lam : ℝ) :
    Monotone fun x : ℝ ↦ parabolicSurvival x lam := fun _ _ hx ↦ by
  dsimp only
  rw [parabolicSurvival_eq_raw, parabolicSurvival_eq_raw]
  exact measureReal_mono fun _ hω s ↦ by linarith [hω s]

theorem parabolicSurvival_antitone_right (x : ℝ) :
    Antitone fun lam : ℝ ↦ parabolicSurvival x lam := fun lam₁ lam₂ hlam ↦ by
  dsimp only
  rw [parabolicSurvival_eq_raw, parabolicSurvival_eq_raw]
  exact measureReal_mono fun _ hω s ↦ by
    have : lam₁ * (s : ℝ) ≤ lam₂ * (s : ℝ) := mul_le_mul_of_nonneg_right hlam s.2
    linarith [hω s]

private lemma tendsto_parabolicSurvivalHorizon_nat (x lam : ℝ) :
    Tendsto (fun n : ℕ ↦ parabolicSurvivalHorizon (n : ℝ≥0) x lam)
      atTop (𝓝 (parabolicSurvival x lam)) := by
  rw [parabolicSurvival_eq_raw]
  let S : ℕ → Set (ℕ → C(unitInterval, ℝ)) := fun n ↦
    {ω | ∀ s ∈ Icc 0 (n : ℝ≥0),
      0 < x + gluedWienerProcess s ω - lam * (s : ℝ) + (s : ℝ) ^ 2 / 2}
  have hS_inter : (⋂ n : ℕ, S n) =
      {ω | ∀ s : ℝ≥0, 0 < x + gluedWienerProcess s ω - lam * (s : ℝ) + (s : ℝ) ^ 2 / 2} := by
    ext ω; simp only [mem_iInter, S, mem_ofPred_eq]
    refine ⟨fun h s ↦ ?_, fun h _ s _ ↦ h s⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (s : ℝ)
    exact h n s ⟨bot_le, by exact_mod_cast hn⟩
  rw [← hS_inter]
  have hmeas : ∀ n, NullMeasurableSet (S n) stdWienerInfinitePi :=
    fun n ↦ nullMeasurableSet_horizon isBrownianReal_gluedWienerProcess (n : ℝ≥0) x lam
  have hanti : Antitone S := fun _ _ hmn _ hω s hs ↦
    hω s ⟨hs.1, hs.2.trans (by exact_mod_cast hmn)⟩
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top _ _⟩)

/-- **Law invariance of `parabolicSurvival`**: for any `IsBrownianReal B P` and `x, lam : ℝ`,
`parabolicSurvival x lam = P.real {ω | ∀ s : ℝ≥0, 0 < x + B s ω - lam * s + s² / 2}`. -/
theorem parabolicSurvival_eq_of_isBrownianReal (hB : IsBrownianReal B P) (x lam : ℝ) :
    parabolicSurvival x lam =
      P.real {ω | ∀ s : ℝ≥0, 0 < x + B s ω - lam * (s : ℝ) + (s : ℝ) ^ 2 / 2} := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let SB : ℕ → Set Ω := fun n ↦
    {ω | ∀ s ∈ Icc 0 (n : ℝ≥0), 0 < x + B s ω - lam * (s : ℝ) + (s : ℝ) ^ 2 / 2}
  have hSB_inter : (⋂ n : ℕ, SB n) =
      {ω | ∀ s : ℝ≥0, 0 < x + B s ω - lam * (s : ℝ) + (s : ℝ) ^ 2 / 2} := by
    ext ω; simp only [mem_iInter, SB, mem_ofPred_eq]
    refine ⟨fun h s ↦ ?_, fun h _ s _ ↦ h s⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (s : ℝ)
    exact h n s ⟨bot_le, by exact_mod_cast hn⟩
  have hanti : Antitone SB := fun _ _ hmn _ hω s hs ↦
    hω s ⟨hs.1, hs.2.trans (by exact_mod_cast hmn)⟩
  have htend_B : Tendsto (fun n : ℕ ↦ P.real (SB n)) atTop
      (𝓝 (P.real {ω | ∀ s : ℝ≥0, 0 < x + B s ω - lam * (s : ℝ) + (s : ℝ) ^ 2 / 2})) := by
    rw [← hSB_inter]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iInter_atTop (fun n ↦ nullMeasurableSet_horizon hB (n : ℝ≥0) x lam)
        hanti ⟨0, measure_ne_top _ _⟩)
  have heq_seq : (fun n : ℕ ↦ parabolicSurvivalHorizon (n : ℝ≥0) x lam) =
      fun n : ℕ ↦ P.real (SB n) :=
    funext fun n ↦ parabolicSurvivalHorizon_eq_of_isBrownianReal hB (n : ℝ≥0) x lam
  exact tendsto_nhds_unique (tendsto_parabolicSurvivalHorizon_nat x lam) (heq_seq ▸ htend_B)

private lemma exp_neg_le_six_div_cube {u : ℝ} (hu : 0 < u) :
    exp (-u) ≤ 6 / u ^ 3 := by
  have hpow := Real.pow_div_factorial_le_exp u hu.le 3
  have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfac, div_le_iff₀ (by norm_num : (0 : ℝ) < 6)] at hpow
  rw [exp_neg, ← one_div, div_le_div_iff₀ (exp_pos u) (pow_pos hu 3)]
  linarith

/-- **Quantitative dyadic tail bound for `parabolicSurvivalHorizon`**: for
`x ≥ 0`, `|λ| ≤ L`, and `R ≥ 4 * (L + 1)`,
`0 ≤ parabolicSurvivalHorizon R x lam - parabolicSurvival x lam ≤ 1800 / R³`. -/
theorem parabolicSurvivalHorizon_sub_le {R : ℝ≥0} {x lam L : ℝ}
    (hx : 0 ≤ x) (hlam : |lam| ≤ L) (hR : 4 * (L + 1) ≤ (R : ℝ)) :
    0 ≤ parabolicSurvivalHorizon R x lam - parabolicSurvival x lam ∧
      parabolicSurvivalHorizon R x lam - parabolicSurvival x lam ≤ 1800 / (R : ℝ) ^ 3 := by
  have hL_nonneg : 0 ≤ L := (abs_nonneg lam).trans hlam
  have hR_pos_r : (4 : ℝ) ≤ (R : ℝ) := by linarith
  have hR_pos : 0 < R := NNReal.coe_pos.mp (by linarith)
  refine ⟨sub_nonneg.mpr ?_, ?_⟩
  · rw [parabolicSurvivalHorizon_def, parabolicSurvival_eq_raw]
    exact measureReal_mono fun _ hω s _ ↦ hω s
  · let E : ℕ → Set (ℕ → C(unitInterval, ℝ)) := fun k ↦
      {ω | ∃ s ∈ Icc (0 : ℝ≥0) ((2 : ℝ≥0) ^ (k + 1) * R),
        ((2 : ℝ) ^ k * (R : ℝ)) ^ 2 / 4 ≤ |gluedWienerProcess s ω|}
    have hE_bound (k : ℕ) :
        stdWienerInfinitePi.real (E k) ≤ (1536 / (R : ℝ) ^ 3) * ((1 / 8 : ℝ)) ^ k := by
      set hk : ℝ≥0 := (2 : ℝ≥0) ^ (k + 1) * R
      have hhk : 0 < hk := mul_pos (pow_pos (by norm_num) _) hR_pos
      set rk : ℝ := (2 : ℝ) ^ k * (R : ℝ)
      have hrk_pos : 0 < rk := by positivity
      have hrk_ge : 4 ≤ rk := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        nlinarith
      have hhk_coe : (hk : ℝ) = 2 * rk := by
        simp only [hk, rk, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat, pow_succ']; ring
      have hexp := isBrownianReal_gluedWienerProcess.measureReal_exists_abs_ge_le_exp
        hhk (a := rk ^ 2 / 4) (by positivity)
      have harg_eq : -((rk ^ 2 / 4) ^ 2 / (2 * (hk : ℝ))) = -(rk ^ 3 / 64) := by
        rw [hhk_coe]; field_simp [hrk_pos.ne']; ring
      rw [harg_eq] at hexp
      have hcube : exp (-(rk ^ 3 / 64)) ≤ 6 / (rk ^ 3 / 64) ^ 3 :=
        exp_neg_le_six_div_cube (by positivity)
      have hsimp : 4 * (6 / (rk ^ 3 / 64) ^ 3) ≤ 1536 / rk ^ 3 := by
        have hrk6 : 4 ^ 6 ≤ rk ^ 6 := pow_le_pow_left₀ (by norm_num) hrk_ge 6
        rw [le_div_iff₀ (pow_pos hrk_pos 3)]
        have hdiv : 4 * (6 / (rk ^ 3 / 64) ^ 3) * rk ^ 3 = (4 * 6 * 64 ^ 3) / rk ^ 6 := by
          field_simp [hrk_pos.ne']
        rw [hdiv, div_le_iff₀ (pow_pos hrk_pos 6)]
        nlinarith [show (4 : ℝ) ^ 6 = 4096 by norm_num]
      have hrk_pow : 1536 / rk ^ 3 = (1536 / (R : ℝ) ^ 3) * ((1 / 8 : ℝ)) ^ k := by
        simp only [rk, mul_pow, ← pow_mul]
        have h8 : ((2 : ℝ) ^ (k * 3))⁻¹ = ((1 / 8 : ℝ)) ^ k := by
          rw [mul_comm k 3, pow_mul, show (2 : ℝ) ^ 3 = 8 by norm_num, ← inv_pow, one_div]
        rw [div_mul_eq_div_div_swap, div_eq_mul_inv (1536 / (R : ℝ) ^ 3), h8]
      exact hexp.trans
        ((mul_le_mul_of_nonneg_left hcube (by norm_num)).trans (hsimp.trans_eq hrk_pow))
    let S_R : Set (ℕ → C(unitInterval, ℝ)) :=
      {ω | ∀ s ∈ Icc 0 R, 0 < x + gluedWienerProcess s ω - lam * (s : ℝ) + (s : ℝ) ^ 2 / 2}
    let S_inf : Set (ℕ → C(unitInterval, ℝ)) :=
      {ω | ∀ s : ℝ≥0, 0 < x + gluedWienerProcess s ω - lam * (s : ℝ) + (s : ℝ) ^ 2 / 2}
    have hdiff_sub : S_R \ S_inf ⊆ ⋃ k : ℕ, E k := by
      rintro ω ⟨hSR, hnotS⟩
      simp only [S_inf, mem_ofPred_eq, not_forall, not_lt] at hnotS
      obtain ⟨s, hs⟩ := hnotS
      have hs_gt : R < s := by
        by_contra hle; exact (hSR s ⟨bot_le, not_lt.mp hle⟩).not_ge hs
      obtain ⟨N, hN⟩ := exists_nat_gt ((s : ℝ) / (R : ℝ))
      have hex_k : ∃ k : ℕ, (2 : ℝ) ^ k * (R : ℝ) ≤ (s : ℝ) ∧
          (s : ℝ) ≤ (2 : ℝ) ^ (k + 1) * (R : ℝ) := by
        suffices ∀ m : ℕ, (s : ℝ) ≤ (2 : ℝ) ^ m * (R : ℝ) →
            ∃ k : ℕ, (2 : ℝ) ^ k * (R : ℝ) ≤ (s : ℝ) ∧
              (s : ℝ) ≤ (2 : ℝ) ^ (k + 1) * (R : ℝ) by
          refine this N ?_
          have hpow : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
          have h1 : (s : ℝ) < (N : ℝ) * (R : ℝ) := (div_lt_iff₀ (by positivity)).mp hN
          nlinarith
        intro m
        induction m with
        | zero =>
          intro hm; simp only [pow_zero, one_mul] at hm
          exact absurd hs_gt (not_lt.mpr (NNReal.coe_le_coe.mp hm))
        | succ m ih =>
          intro hm
          by_cases hlow : (2 : ℝ) ^ m * (R : ℝ) ≤ (s : ℝ)
          · exact ⟨m, hlow, hm⟩
          · exact ih (le_of_not_ge hlow)
      obtain ⟨k, hk_low, hk_high⟩ := hex_k
      rw [mem_iUnion]
      refine ⟨k, s, ⟨bot_le, by rw [← NNReal.coe_le_coe]; push_cast; exact hk_high⟩, ?_⟩
      have hs_ge_4L : 4 * (L + 1) ≤ (s : ℝ) := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        nlinarith
      have hdrift : (s : ℝ) ^ 2 / 4 < x - lam * (s : ℝ) + (s : ℝ) ^ 2 / 2 := by
        have hlam_s : lam * (s : ℝ) ≤ L * (s : ℝ) :=
          mul_le_mul_of_nonneg_right ((le_abs_self lam).trans hlam) s.2
        nlinarith
      have hB_abs : (s : ℝ) ^ 2 / 4 ≤ |gluedWienerProcess s ω| := by
        linarith [neg_le_abs (gluedWienerProcess s ω)]
      have hsq : ((2 : ℝ) ^ k * (R : ℝ)) ^ 2 / 4 ≤ (s : ℝ) ^ 2 / 4 := by
        have : 0 ≤ (2 : ℝ) ^ k * (R : ℝ) := by positivity
        nlinarith
      exact hsq.trans hB_abs
    rw [parabolicSurvivalHorizon_def, parabolicSurvival_eq_raw]
    have hsub_le : stdWienerInfinitePi.real S_R - stdWienerInfinitePi.real S_inf ≤
        stdWienerInfinitePi.real (S_R \ S_inf) := by
      have hsub : S_R ⊆ S_inf ∪ (S_R \ S_inf) := fun ω hω ↦ by
        by_cases h : ω ∈ S_inf
        · exact Or.inl h
        · exact Or.inr ⟨hω, h⟩
      have hm := (measureReal_mono (μ := stdWienerInfinitePi) hsub).trans
        (measureReal_union_le S_inf (S_R \ S_inf))
      linarith
    have hunion_le : stdWienerInfinitePi.real (⋃ k : ℕ, E k) ≤
        ∑' k : ℕ, (1536 / (R : ℝ) ^ 3) * ((1 / 8 : ℝ)) ^ k := by
      have hsumm : Summable (fun k : ℕ ↦ (1536 / (R : ℝ) ^ 3) * ((1 / 8 : ℝ)) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hpartial (N : ℕ) :
          stdWienerInfinitePi.real (⋃ k ∈ Finset.range N, E k) ≤
            ∑' k : ℕ, (1536 / (R : ℝ) ^ 3) * ((1 / 8 : ℝ)) ^ k := by
        calc stdWienerInfinitePi.real (⋃ k ∈ Finset.range N, E k)
            ≤ ∑ k ∈ Finset.range N, stdWienerInfinitePi.real (E k) :=
              measureReal_biUnion_finset_le (Finset.range N) E
          _ ≤ ∑ k ∈ Finset.range N, (1536 / (R : ℝ) ^ 3) * ((1 / 8 : ℝ)) ^ k :=
              Finset.sum_le_sum fun k _ ↦ hE_bound k
          _ ≤ ∑' k : ℕ, (1536 / (R : ℝ) ^ 3) * ((1 / 8 : ℝ)) ^ k :=
              hsumm.sum_le_tsum (Finset.range N) fun k _ ↦ by positivity
      have hiUnion_eq : (⋃ k : ℕ, E k) = ⋃ N : ℕ, ⋃ k ∈ Finset.range N, E k := by
        ext ω; simp only [mem_iUnion, Finset.mem_range]
        exact ⟨fun ⟨k, hk⟩ ↦ ⟨k + 1, k, Nat.lt_succ_self k, hk⟩, fun ⟨_, k, _, hk⟩ ↦ ⟨k, hk⟩⟩
      have hmono_U : Monotone (fun N : ℕ ↦ ⋃ k ∈ Finset.range N, E k) :=
        fun _ _ hmn _ hω ↦ by
          simp only [mem_iUnion, Finset.mem_range] at hω ⊢
          obtain ⟨k, hkm, hk⟩ := hω; exact ⟨k, lt_of_lt_of_le hkm hmn, hk⟩
      have htend_U : Tendsto (fun N : ℕ ↦ stdWienerInfinitePi.real (⋃ k ∈ Finset.range N, E k))
          atTop (𝓝 (stdWienerInfinitePi.real (⋃ k : ℕ, E k))) := by
        rw [hiUnion_eq]
        exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
          (tendsto_measure_iUnion_atTop hmono_U)
      exact le_of_tendsto htend_U (Eventually.of_forall hpartial)
    have htsum_eq : (∑' k : ℕ, (1536 / (R : ℝ) ^ 3) * ((1 / 8 : ℝ)) ^ k) =
        (1536 * (8 / 7)) / (R : ℝ) ^ 3 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    calc stdWienerInfinitePi.real S_R - stdWienerInfinitePi.real S_inf
        ≤ stdWienerInfinitePi.real (S_R \ S_inf) := hsub_le
      _ ≤ stdWienerInfinitePi.real (⋃ k : ℕ, E k) := measureReal_mono hdiff_sub
      _ ≤ ∑' k : ℕ, (1536 / (R : ℝ) ^ 3) * ((1 / 8 : ℝ)) ^ k := hunion_le
      _ = (1536 * (8 / 7)) / (R : ℝ) ^ 3 := htsum_eq
      _ ≤ 1800 / (R : ℝ) ^ 3 := div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- Convergence `parabolicSurvivalHorizon R x lam → parabolicSurvival x lam` as `R → ∞`. -/
theorem tendsto_parabolicSurvivalHorizon_atTop (x lam : ℝ) :
    Tendsto (fun R : ℝ≥0 ↦ parabolicSurvivalHorizon R x lam)
      atTop (𝓝 (parabolicSurvival x lam)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_parabolicSurvivalHorizon_nat x lam) ε hε
  refine ⟨(N : ℝ≥0), fun R hR ↦ ?_⟩
  have hlow : parabolicSurvival x lam ≤ parabolicSurvivalHorizon R x lam := by
    rw [parabolicSurvivalHorizon_def, parabolicSurvival_eq_raw]
    exact measureReal_mono fun _ hω s _ ↦ hω s
  have hhi : parabolicSurvivalHorizon R x lam ≤ parabolicSurvivalHorizon (N : ℝ≥0) x lam :=
    parabolicSurvivalHorizon_antitone_horizon x lam hR
  have hN_lt := hN N le_rfl
  rw [Real.dist_eq] at hN_lt ⊢
  rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
  linarith [(abs_lt.mp hN_lt).2]

/-- **Strict positivity of `parabolicSurvival x lam` for `x > 0`**. -/
theorem parabolicSurvival_pos_of_pos {x : ℝ} (hx : 0 < x) (lam : ℝ) :
    0 < parabolicSurvival x lam := by
  simp only [parabolicSurvival_def, hx, ↓reduceIte]
  set R_val : ℝ := max (lam + 1) 1
  have hR_val_pos : 0 < R_val := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let R : ℝ≥0 := ⟨R_val, hR_val_pos.le⟩
  have hR_pos : 0 < R := hR_val_pos
  have hμ_pos : 0 < (R : ℝ) - lam := by
    change 0 < max (lam + 1) 1 - lam
    linarith [le_max_left (lam + 1) 1]
  let Q_R := {q : ℚ≥0 // (q : ℝ≥0) ≤ R}
  let φ₁ : (ℝ≥0 → ℝ) → (ℚ≥0 → ℝ) := fun f q ↦ f (q : ℝ≥0)
  let φ₂ : (Iic R → ℝ) → (Q_R → ℝ) := fun f q ↦ f ⟨(q.1 : ℝ≥0), q.2⟩
  have hφ₁ : Measurable φ₁ := measurable_pi_iff.mpr fun q ↦ measurable_pi_apply (q : ℝ≥0)
  have hφ₂ : Measurable φ₂ :=
    measurable_pi_iff.mpr fun q ↦ measurable_pi_apply (⟨(q.1 : ℝ≥0), q.2⟩ : Iic R)
  have hindep : IndepFun
      (fun ω (q : ℚ≥0) ↦ gluedWienerProcess (R + (q : ℝ≥0)) ω - gluedWienerProcess R ω)
      (fun ω (q : Q_R) ↦ gluedWienerProcess (q.1 : ℝ≥0) ω) stdWienerInfinitePi :=
    (isPreBrownianReal_gluedWienerProcess.indepFun_shift R).comp hφ₁ hφ₂
  let A_fut : Set (ℚ≥0 → ℝ) :=
    {f | ∀ q : ℚ≥0, -(x / 2) < f q + ((R : ℝ) - lam) * (q : ℝ)}
  let A_past : Set (Q_R → ℝ) :=
    {f | ∀ q : Q_R, |f q - lam * (q.1 : ℝ)| ≤ x / 2}
  have hAfut_meas : MeasurableSet A_fut := by
    have heq : A_fut = ⋂ q : ℚ≥0, {f : ℚ≥0 → ℝ | -(x / 2) < f q + ((R : ℝ) - lam) * (q : ℝ)} := by
      ext f; simp [A_fut]
    rw [heq]
    exact MeasurableSet.iInter fun q ↦
      measurableSet_lt measurable_const ((measurable_pi_apply q).add measurable_const)
  have hApast_meas : MeasurableSet A_past := by
    have : Countable Q_R := Subtype.countable
    have heq : A_past = ⋂ q : Q_R, {f : Q_R → ℝ | |f q - lam * (q.1 : ℝ)| ≤ x / 2} := by
      ext f; simp [A_past]
    rw [heq]
    exact MeasurableSet.iInter fun q ↦ measurableSet_le
      (continuous_abs.measurable.comp ((measurable_pi_apply q).sub measurable_const))
      measurable_const
  let E_fut := (fun ω (q : ℚ≥0) ↦ gluedWienerProcess (R + (q : ℝ≥0)) ω - gluedWienerProcess R ω) ⁻¹'
    A_fut
  let E_past := (fun ω (q : Q_R) ↦ gluedWienerProcess (q.1 : ℝ≥0) ω) ⁻¹' A_past
  have hsub : E_fut ∩ E_past ⊆
      {ω | ∀ s : ℝ≥0, 0 < x + gluedWienerProcess s ω - lam * (s : ℝ) + (s : ℝ) ^ 2 / 2} := by
    rintro ω ⟨hfut, hpast⟩
    have hcont := continuous_gluedWienerProcess ω
    have hpast_real : ∀ s ∈ Icc 0 R, |gluedWienerProcess s ω - lam * (s : ℝ)| ≤ x / 2 := by
      intro s hs
      by_cases hsR : s = R
      · subst hsR
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        have hc : ContinuousAt (fun u : ℝ≥0 ↦ |gluedWienerProcess u ω - lam * (u : ℝ)|) R :=
          ((hcont.sub (continuous_const.mul NNReal.continuous_coe)).abs).continuousAt
        obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hc δ hδ
        have hlow : max 0 ((R : ℝ) - ρ) < (R : ℝ) :=
          max_lt (NNReal.coe_pos.mpr hR_pos) (by linarith)
        obtain ⟨q_r, hq_low, hq_high⟩ := exists_rat_btwn hlow
        let q : ℚ≥0 := ⟨q_r, by exact_mod_cast ((le_max_left _ _).trans hq_low.le)⟩
        have hqR : (q : ℝ≥0) ≤ R := by rw [← NNReal.coe_le_coe]; exact hq_high.le
        have hd : dist (q : ℝ≥0) R < ρ := by
          have hqc : ((q : ℝ≥0) : ℝ) = (q_r : ℝ) := rfl
          rw [NNReal.dist_eq, hqc, abs_of_neg (sub_neg.mpr hq_high)]
          linarith [(le_max_right 0 ((R : ℝ) - ρ)).trans_lt hq_low]
        have hclose := abs_lt.mp (by simpa [Real.dist_eq] using hρ hd)
        have hqp := hpast ⟨q, hqR⟩
        change |gluedWienerProcess (q : ℝ≥0) ω - lam * ((q : ℝ≥0) : ℝ)| ≤ x / 2 at hqp
        linarith
      · have hs_lt : (s : ℝ) < (R : ℝ) := lt_of_le_of_ne hs.2 (NNReal.coe_injective.ne hsR)
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        have hc : ContinuousAt (fun u : ℝ≥0 ↦ |gluedWienerProcess u ω - lam * (u : ℝ)|) s :=
          ((hcont.sub (continuous_const.mul NNReal.continuous_coe)).abs).continuousAt
        obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hc δ hδ
        obtain ⟨q_r, hsq, hqr⟩ :=
          exists_rat_btwn (lt_min (lt_add_of_pos_right (s : ℝ) hρ_pos) hs_lt)
        let q : ℚ≥0 := ⟨q_r, by exact_mod_cast (s.2.trans hsq.le)⟩
        have hqR : (q : ℝ≥0) ≤ R := by
          rw [← NNReal.coe_le_coe]; exact (hqr.trans_le (min_le_right _ _)).le
        have hd : dist (q : ℝ≥0) s < ρ := by
          have hqc : ((q : ℝ≥0) : ℝ) = (q_r : ℝ) := rfl
          rw [NNReal.dist_eq, hqc, abs_of_pos (sub_pos.mpr hsq)]
          linarith [hqr.trans_le (min_le_left _ _)]
        have hclose := abs_lt.mp (by simpa [Real.dist_eq] using hρ hd)
        have hqp := hpast ⟨q, hqR⟩
        change |gluedWienerProcess (q : ℝ≥0) ω - lam * ((q : ℝ≥0) : ℝ)| ≤ x / 2 at hqp
        linarith
    have hfut_real : ∀ u : ℝ≥0,
        -(x / 2) ≤ (gluedWienerProcess (R + u) ω - gluedWienerProcess R ω) +
          ((R : ℝ) - lam) * (u : ℝ) := by
      intro u
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hc : ContinuousAt (fun v : ℝ≥0 ↦
          (gluedWienerProcess (R + v) ω - gluedWienerProcess R ω) +
            ((R : ℝ) - lam) * (v : ℝ)) u := by
        fun_prop
      obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hc δ hδ
      obtain ⟨q_r, huq, hqr⟩ := exists_rat_btwn (lt_add_of_pos_right (u : ℝ) hρ_pos)
      let q : ℚ≥0 := ⟨q_r, by exact_mod_cast (u.2.trans huq.le)⟩
      have hd : dist (q : ℝ≥0) u < ρ := by
        have hqc : ((q : ℝ≥0) : ℝ) = (q_r : ℝ) := rfl
        rw [NNReal.dist_eq, hqc, abs_of_pos (sub_pos.mpr huq)]
        linarith
      have hclose := abs_lt.mp (by simpa [Real.dist_eq] using hρ hd)
      have hqf := hfut q
      change -(x / 2) < (gluedWienerProcess (R + (q : ℝ≥0)) ω - gluedWienerProcess R ω) +
        ((R : ℝ) - lam) * ((q : ℝ≥0) : ℝ) at hqf
      linarith
    intro s
    by_cases hsR : s ≤ R
    · have h1 := (abs_le.mp (hpast_real s ⟨bot_le, hsR⟩)).1
      have h2 : 0 ≤ (s : ℝ) ^ 2 / 2 := by positivity
      linarith
    · have hgt : R < s := not_le.mp hsR
      set u : ℝ≥0 := s - R
      have hRu : R + u = s := add_tsub_cancel_of_le hgt.le
      have hu_coe : (u : ℝ) = (s : ℝ) - (R : ℝ) := NNReal.coe_sub hgt.le
      have hR_at := (abs_le.mp (hpast_real R ⟨bot_le, le_rfl⟩)).1
      have hf_at := hfut_real u
      rw [hRu, hu_coe] at hf_at
      have hR_sq_pos : 0 < (R : ℝ) ^ 2 / 2 := by positivity
      have hu_sq_nonneg : 0 ≤ ((s : ℝ) - (R : ℝ)) ^ 2 / 2 := by positivity
      have hid : x + gluedWienerProcess s ω - lam * (s : ℝ) + (s : ℝ) ^ 2 / 2 =
          (x + (gluedWienerProcess R ω - lam * (R : ℝ)) + (R : ℝ) ^ 2 / 2) +
          ((gluedWienerProcess s ω - gluedWienerProcess R ω) +
            ((R : ℝ) - lam) * ((s : ℝ) - (R : ℝ))) +
          ((s : ℝ) - (R : ℝ)) ^ 2 / 2 := by ring
      linarith
  have hpast_pos : 0 < stdWienerInfinitePi E_past := by
    have htube := isBrownianReal_gluedWienerProcess.measure_tube_drift_pos hR_pos
      (half_pos hx) (g := fun t ↦ lam * t) (by fun_prop) (mul_zero lam)
    refine htube.trans_le (measure_mono fun ω hω q ↦ ?_)
    exact (hω (q.1 : ℝ≥0) ⟨bot_le, q.2⟩).le
  have hfut_pos : 0 < stdWienerInfinitePi E_fut := by
    let W' : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ :=
      fun u ω ↦ gluedWienerProcess (R + u) ω - gluedWienerProcess R ω
    have hW' : IsBrownianReal W' stdWienerInfinitePi :=
      isBrownianReal_gluedWienerProcess.shift R
    have hit_le := hW'.measureReal_exists_linearDrift_le_le_exp hμ_pos (half_pos hx)
    have hexp_lt : exp (-2 * ((R : ℝ) - lam) * (x / 2)) < 1 :=
      exp_lt_one_iff.mpr (by nlinarith)
    have hhit_lt_one :
        stdWienerInfinitePi.real
          {ω | ∃ u : ℝ≥0, W' u ω + ((R : ℝ) - lam) * (u : ℝ) ≤ -(x / 2)} < 1 :=
      hit_le.trans_lt hexp_lt
    have hcompl_sub :
        {ω | ∃ u : ℝ≥0, W' u ω + ((R : ℝ) - lam) * (u : ℝ) ≤ -(x / 2)}ᶜ ⊆ E_fut := by
      intro ω hω q
      simp only [mem_compl_iff, mem_ofPred_eq, not_exists, not_le] at hω
      exact hω (q : ℝ≥0)
    by_contra hzero
    have hEf0 : stdWienerInfinitePi E_fut = 0 := le_antisymm (not_lt.mp hzero) zero_le
    have hhit_univ : stdWienerInfinitePi
        {ω | ∃ u : ℝ≥0, W' u ω + ((R : ℝ) - lam) * (u : ℝ) ≤ -(x / 2)} = 1 := by
      have hcompl0 : stdWienerInfinitePi
          {ω | ∃ u : ℝ≥0, W' u ω + ((R : ℝ) - lam) * (u : ℝ) ≤ -(x / 2)}ᶜ = 0 :=
        measure_mono_null hcompl_sub hEf0
      have huniv : stdWienerInfinitePi univ ≤
          stdWienerInfinitePi {ω | ∃ u : ℝ≥0, W' u ω + ((R : ℝ) - lam) * (u : ℝ) ≤ -(x / 2)} +
            stdWienerInfinitePi
              {ω | ∃ u : ℝ≥0, W' u ω + ((R : ℝ) - lam) * (u : ℝ) ≤ -(x / 2)}ᶜ := by
        rw [← union_compl_self {ω | ∃ u : ℝ≥0, W' u ω + ((R : ℝ) - lam) * (u : ℝ) ≤ -(x / 2)}]
        exact measure_union_le _ _
      rw [measure_univ, hcompl0, add_zero] at huniv
      exact le_antisymm (prob_le_one) huniv
    rw [measureReal_def, hhit_univ, ENNReal.toReal_one] at hhit_lt_one
    exact lt_irrefl _ hhit_lt_one
  have hinter_pos : 0 < stdWienerInfinitePi (E_fut ∩ E_past) := by
    rw [hindep.measure_inter_preimage_eq_mul _ _ hAfut_meas hApast_meas]
    exact ENNReal.mul_pos hfut_pos.ne' hpast_pos.ne'
  exact ENNReal.toReal_pos (hinter_pos.trans_le (measure_mono hsub)).ne' (measure_ne_top _ _)

/-- **Strict upper bound `parabolicSurvival x lam < 1`** for all `x, lam : ℝ`. -/
theorem parabolicSurvival_lt_one (x lam : ℝ) : parabolicSurvival x lam < 1 := by
  by_cases hx : x ≤ 0
  · rw [parabolicSurvival_of_nonpos hx]; exact zero_lt_one
  · have hle : parabolicSurvival x lam ≤ parabolicSurvivalHorizon 1 x lam := by
      rw [parabolicSurvivalHorizon_def, parabolicSurvival_eq_raw]
      exact measureReal_mono fun _ hω s _ ↦ hω s
    refine hle.trans_lt ?_
    rw [parabolicSurvivalHorizon_def]
    let B1 : (ℕ → C(unitInterval, ℝ)) → ℝ := gluedWienerProcess 1
    have hlaw1 : HasLaw B1 (gaussianReal 0 1) stdWienerInfinitePi :=
      isPreBrownianReal_gluedWienerProcess.hasLaw_eval 1
    let Bad : Set (ℕ → C(unitInterval, ℝ)) := B1 ⁻¹' Iic (-(x - lam + 1 / 2))
    have hBad_meas : MeasurableSet Bad :=
      measurableSet_Iic.preimage (measurable_gluedWienerProcess 1)
    have hBad_pos : 0 < stdWienerInfinitePi.real Bad := by
      rw [← map_measureReal_apply (measurable_gluedWienerProcess 1) measurableSet_Iic,
        hlaw1.map_eq, ← cdf_eq_real]
      exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
    have hdisj : Disjoint
        {ω | ∀ s ∈ Icc (0 : ℝ≥0) 1,
          0 < x + gluedWienerProcess s ω - lam * (s : ℝ) + (s : ℝ) ^ 2 / 2} Bad := by
      rw [Set.disjoint_left]
      intro ω hω hbad
      have h1 := hω 1 ⟨bot_le, le_rfl⟩
      simp only [NNReal.coe_one, mul_one, one_pow] at h1
      simp only [Bad, mem_preimage, mem_Iic, B1] at hbad
      linarith
    have hsum : stdWienerInfinitePi.real
        {ω | ∀ s ∈ Icc (0 : ℝ≥0) 1,
          0 < x + gluedWienerProcess s ω - lam * (s : ℝ) + (s : ℝ) ^ 2 / 2} +
        stdWienerInfinitePi.real Bad ≤ 1 := by
      rw [← measureReal_union hdisj hBad_meas]
      exact measureReal_le_one
    linarith

/-- **Uniform convergence `parabolicSurvival x lam → 0` as `x ↓ 0` on compact `λ` intervals**:
for every `L : ℝ` and `ε > 0`, there exists `δ > 0` such that `parabolicSurvival x lam < ε`
whenever `x < δ` and `lam ∈ Icc (-L) L`. -/
theorem tendsto_parabolicSurvival_zero_uniform (L : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x < δ, ∀ lam ∈ Icc (-L) L, parabolicSurvival x lam < ε := by
  let S : ℕ → Set (ℕ → C(unitInterval, ℝ)) := fun n ↦
    {ω | ∀ s ∈ Icc (0 : ℝ≥0) 1,
      0 < (1 / ((n : ℝ) + 1)) + gluedWienerProcess s ω + L * (s : ℝ) + (s : ℝ) ^ 2 / 2}
  have hmeas : ∀ n, NullMeasurableSet (S n) stdWienerInfinitePi := fun n ↦ by
    have heq : S n = {ω | ∀ s ∈ Icc (0 : ℝ≥0) 1,
        0 < (1 / ((n : ℝ) + 1)) + gluedWienerProcess s ω - (-L) * (s : ℝ) + (s : ℝ) ^ 2 / 2} := by
      ext ω; simp [S]
    rw [heq]
    exact nullMeasurableSet_horizon isBrownianReal_gluedWienerProcess 1 (1 / ((n : ℝ) + 1)) (-L)
  have hanti : Antitone S := fun m n hmn ω hω s hs ↦ by
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    linarith [hω s hs]
  have hinter_null : stdWienerInfinitePi (⋂ n : ℕ, S n) = 0 := by
    have hae_neg := isBrownianReal_gluedWienerProcess.ae_exists_lt_zero_add_drift
      (f := fun u ↦ L + u) (by fun_prop) (R := 1) zero_lt_one
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae_neg)
    simp only [mem_ofPred_eq, not_exists]
    rintro s ⟨hs, hlt⟩
    have hint : ∫ u in (0 : ℝ)..(s : ℝ), (L + u) = L * (s : ℝ) + (s : ℝ) ^ 2 / 2 := by
      rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun u : ℝ ↦ u).intervalIntegrable _ _),
        intervalIntegral.integral_const, integral_id]
      simp only [sub_zero, smul_eq_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      ring
    rw [hint] at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.mpr hlt)
    have hωn := (mem_iInter.mp hω n) s hs
    linarith
  have htend : Tendsto (fun n : ℕ ↦ stdWienerInfinitePi.real (S n)) atTop (𝓝 0) := by
    have h1 := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top _ _⟩)
    rwa [hinter_null, ENNReal.toReal_zero] at h1
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 ε hε)
  refine ⟨1 / ((N : ℝ) + 1), by positivity, fun x hx lam hlam ↦ ?_⟩
  by_cases hx0 : x ≤ 0
  · rw [parabolicSurvival_of_nonpos hx0]; exact hε
  · calc parabolicSurvival x lam
        ≤ parabolicSurvival x (-L) := parabolicSurvival_antitone_right x hlam.1
      _ ≤ parabolicSurvival (1 / ((N : ℝ) + 1)) (-L) := parabolicSurvival_mono_left (-L) hx.le
      _ ≤ parabolicSurvivalHorizon 1 (1 / ((N : ℝ) + 1)) (-L) := by
          rw [parabolicSurvivalHorizon_def, parabolicSurvival_eq_raw]
          exact measureReal_mono fun _ hω s _ ↦ hω s
      _ = stdWienerInfinitePi.real (S N) := by
          rw [parabolicSurvivalHorizon_def]; congr 1; ext ω; simp [S]
      _ < ε := hN N le_rfl

/-- **Uniform convergence `parabolicSurvival x lam → 1` as `x → ∞` on compact `λ` intervals**:
for every `L ≥ 0` and `ε > 0`, there exists `M > 0` such that `1 - ε < parabolicSurvival x lam`
whenever `M ≤ x` and `|lam| ≤ L`. -/
theorem tendsto_parabolicSurvival_atTop_uniform {L : ℝ} (hL : 0 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ M > 0, ∀ x ≥ M, ∀ lam ∈ Icc (-L) L, 1 - ε < parabolicSurvival x lam := by
  let U : ℕ → Set (ℕ → C(unitInterval, ℝ)) := fun n ↦
    {ω | ∀ s : ℝ≥0,
      0 < ((n : ℝ) + 1) + gluedWienerProcess s ω - L * (s : ℝ) + (s : ℝ) ^ 2 / 2}
  have hmono : Monotone U := fun m n hmn ω hω s ↦ by
    have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    linarith [hω s]
  have hunion_ae : ∀ᵐ ω ∂stdWienerInfinitePi, ω ∈ ⋃ n : ℕ, U n := by
    filter_upwards [isBrownianReal_gluedWienerProcess.ae_tendsto_div_sq_atTop_zero] with ω hω
    obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp
      ((Metric.tendsto_nhds.mp hω) (1 / 4) (by norm_num))
    set R : ℝ≥0 := max S₀ ⟨4 * (L + 1), by positivity⟩
    have hcont : Continuous (fun s : ℝ≥0 ↦
        gluedWienerProcess s ω - L * (s : ℝ) + (s : ℝ) ^ 2 / 2) :=
      ((continuous_gluedWienerProcess ω).sub
        (continuous_const.mul NNReal.continuous_coe)).add
        ((NNReal.continuous_coe.pow 2).div_const 2)
    have hK :=
      (isCompact_Icc (a := (0 : ℝ≥0)) (b := R)).image_of_continuousOn hcont.continuousOn
    obtain ⟨m₀, hm₀⟩ := hK.bddBelow
    obtain ⟨n, hn⟩ := exists_nat_gt (-m₀)
    rw [mem_iUnion]
    refine ⟨n, fun s ↦ ?_⟩
    by_cases hs : s ≤ R
    · have hmem : gluedWienerProcess s ω - L * (s : ℝ) + (s : ℝ) ^ 2 / 2 ≥ m₀ :=
        hm₀ ⟨s, ⟨bot_le, hs⟩, rfl⟩
      linarith
    · have hgt : R < s := not_le.mp hs
      have hsS₀ : S₀ ≤ s := (le_max_left _ _).trans hgt.le
      have hs4L : 4 * (L + 1) ≤ (s : ℝ) := by
        have : (⟨4 * (L + 1), by positivity⟩ : ℝ≥0) ≤ R := le_max_right _ _
        exact_mod_cast this.trans hgt.le
      have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
      have hdiv := hS₀ s hsS₀
      rw [Real.dist_eq, sub_zero, abs_div, abs_sq, div_lt_iff₀ (pow_pos hs_pos 2)] at hdiv
      have hB_low : -((1 / 4) * (s : ℝ) ^ 2) < gluedWienerProcess s ω :=
        neg_lt_of_abs_lt hdiv
      nlinarith
  have hunion_one : stdWienerInfinitePi (⋃ n : ℕ, U n) = 1 := by
    rw [← measure_univ (μ := stdWienerInfinitePi)]
    exact measure_congr (ae_eq_univ.mpr hunion_ae)
  have htend : Tendsto (fun n : ℕ ↦ stdWienerInfinitePi.real (U n)) atTop (𝓝 1) := by
    have h1 := (ENNReal.tendsto_toReal (measure_ne_top stdWienerInfinitePi _)).comp
      (tendsto_measure_iUnion_atTop (μ := stdWienerInfinitePi) hmono)
    rwa [hunion_one, ENNReal.toReal_one] at h1
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_order.mp htend).1 (1 - ε) (by linarith))
  refine ⟨(N : ℝ) + 1, by positivity, fun x hx lam hlam ↦ ?_⟩
  calc 1 - ε < stdWienerInfinitePi.real (U N) := hN N le_rfl
    _ = parabolicSurvival ((N : ℝ) + 1) L := by
        simp only [parabolicSurvival_def, show (0 : ℝ) < (N : ℝ) + 1 by positivity, ↓reduceIte]
        rfl
    _ ≤ parabolicSurvival x L := parabolicSurvival_mono_left L hx
    _ ≤ parabolicSurvival x lam := parabolicSurvival_antitone_right x hlam.2

/-- **Joint continuity of `parabolicSurvival` on `ℝ × ℝ`**:
`p(x, λ)` is jointly continuous on all of `ℝ × ℝ` (both on `{x > 0} × ℝ` via finite-horizon
anti-concentration and dyadic tail bounds, and across `x = 0` via uniform excursion decay). -/
theorem continuous_parabolicSurvival : Continuous (Function.uncurry parabolicSurvival) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, lam₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  rcases lt_trichotomy x₀ 0 with hx_neg | rfl | hx_pos
  · refine ⟨-x₀, neg_pos.mpr hx_neg, fun ⟨x, lam⟩ hd ↦ ?_⟩
    have hx_le : x ≤ 0 := by
      have : |x - x₀| < -x₀ := (le_max_left _ _).trans_lt hd
      linarith [(abs_lt.mp this).2]
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair,
      parabolicSurvival_of_nonpos hx_le, parabolicSurvival_of_nonpos hx_neg.le, dist_self]
    exact hε
  · obtain ⟨δ_x, hδ_x, hsmall⟩ :=
      tendsto_parabolicSurvival_zero_uniform (|lam₀| + 1) hε
    refine ⟨min δ_x 1, lt_min hδ_x zero_lt_one, fun ⟨x, lam⟩ hd ↦ ?_⟩
    have hx_lt : x < δ_x := by
      have h1 : |x - 0| < min δ_x 1 := (le_max_left _ _).trans_lt hd
      linarith [(abs_lt.mp h1).2, min_le_left δ_x 1]
    have hlam_mem : lam ∈ Icc (-(|lam₀| + 1)) (|lam₀| + 1) := by
      have h2 : |lam - lam₀| < 1 := ((le_max_right _ _).trans_lt hd).trans_le (min_le_right _ _)
      refine ⟨?_, ?_⟩ <;>
        linarith [(abs_lt.mp h2).1, (abs_lt.mp h2).2, neg_le_abs lam₀, le_abs_self lam₀]
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair,
      parabolicSurvival_of_nonpos le_rfl, Real.dist_eq, sub_zero,
      abs_of_nonneg (parabolicSurvival_nonneg x lam)]
    exact hsmall x hx_lt lam hlam_mem
  · set L : ℝ := |lam₀| + 1
    obtain ⟨R_nat, hR_nat⟩ := exists_nat_gt (max (4 * (L + 1)) ((5400 / ε) + 1))
    let R : ℝ≥0 := (R_nat : ℝ≥0)
    have hR_ge_4L : 4 * (L + 1) ≤ (R : ℝ) :=
      (le_max_left _ _).trans (by exact_mod_cast hR_nat.le)
    have hR_pos_r : (4 : ℝ) ≤ (R : ℝ) := by
      have : 0 ≤ L := by positivity
      linarith
    have hR_pos : 0 < R := NNReal.coe_pos.mp (by linarith)
    have htail_small : 1800 / (R : ℝ) ^ 3 < ε / 3 := by
      have hR_gt : 5400 / ε < (R : ℝ) :=
        lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans (by exact_mod_cast hR_nat.le))
      have hR3 : (R : ℝ) ≤ (R : ℝ) ^ 3 := by
        have hR2 : (1 : ℝ) ≤ (R : ℝ) ^ 2 := by nlinarith
        nlinarith
      rw [div_lt_iff₀ (pow_pos (by linarith) 3)]
      have h1 : 5400 < (R : ℝ) * ε := (div_lt_iff₀ hε).mp hR_gt
      nlinarith
    -- Choose k > 0 small enough that anti-concentration bound < ε / 3:
    set C_ac : ℝ := exp (parabolicDriftEnergy R lam₀ / 2)
    have hC_ac_pos : 0 < C_ac := exp_pos _
    set D_ac : ℝ := 2 * √(2 / (π * (R : ℝ)))
    have hD_ac_pos : 0 < D_ac := by positivity
    set k : ℝ := ((ε / (6 * C_ac)) ^ 2) / D_ac
    have hk_pos : 0 < k := by positivity
    have hac_bound :
        stdWienerInfinitePi.real
          {ω | sInf ((fun s : ℝ≥0 ↦
              x₀ + gluedWienerProcess s ω - lam₀ * (s : ℝ) + (s : ℝ) ^ 2 / 2) '' Icc 0 R) ∈
            Icc (-k) k} < ε / 3 := by
      have hle := (isBrownianReal_gluedWienerProcess.measureReal_sInf_parabolic_mem_Icc_le
        hR_pos x₀ lam₀ hk_pos.le).trans (min_le_right _ _)
      have heq : C_ac * √(2 * k * √(2 / (π * (R : ℝ)))) = ε / 6 := by
        have h2k : 2 * k * √(2 / (π * (R : ℝ))) = (ε / (6 * C_ac)) ^ 2 := by
          dsimp [k, D_ac]; field_simp [hD_ac_pos.ne']
        rw [h2k, Real.sqrt_sq (by positivity)]
        field_simp [hC_ac_pos.ne']
      linarith
    set δ : ℝ := min (min (x₀ / 2) 1) (k / (2 * ((R : ℝ) + 1)))
    have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hx_pos) zero_lt_one) (by positivity)
    refine ⟨δ, hδ_pos, fun ⟨x, lam⟩ hd ↦ ?_⟩
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq]
    have hx_dist : |x - x₀| < δ := (le_max_left _ _).trans_lt hd
    have hlam_dist : |lam - lam₀| < δ := (le_max_right _ _).trans_lt hd
    have hx_nonneg : 0 ≤ x := by
      have : δ ≤ x₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith [(abs_lt.mp hx_dist).1]
    have hlam_L : |lam| ≤ L := by
      have : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
      linarith [abs_sub_abs_le_abs_sub lam lam₀]
    have hlam0_L : |lam₀| ≤ L := by dsimp [L]; linarith
    have htail_x := parabolicSurvivalHorizon_sub_le hx_nonneg hlam_L hR_ge_4L
    have htail_0 := parabolicSurvivalHorizon_sub_le hx_pos.le hlam0_L hR_ge_4L
    have hpert : |x - x₀| + (R : ℝ) * |lam - lam₀| ≤ k := by
      have hδ_k : δ ≤ k / (2 * ((R : ℝ) + 1)) := min_le_right _ _
      have h1 : |x - x₀| + (R : ℝ) * |lam - lam₀| ≤ ((R : ℝ) + 1) * δ := by nlinarith
      have h2 : ((R : ℝ) + 1) * (k / (2 * ((R : ℝ) + 1))) = k / 2 := by
        field_simp [(by linarith : (0 : ℝ) < (R : ℝ) + 1).ne']
      nlinarith
    -- Bound |p_R(x, lam) - p_R(x₀, lam₀)| ≤ P(Z₀ ∈ [-k, k]):
    let Sx := {ω | ∀ s ∈ Icc 0 R,
      0 < x + gluedWienerProcess s ω - lam * (s : ℝ) + (s : ℝ) ^ 2 / 2}
    let S0 := {ω | ∀ s ∈ Icc 0 R,
      0 < x₀ + gluedWienerProcess s ω - lam₀ * (s : ℝ) + (s : ℝ) ^ 2 / 2}
    let Bad := {ω | sInf ((fun s : ℝ≥0 ↦
      x₀ + gluedWienerProcess s ω - lam₀ * (s : ℝ) + (s : ℝ) ^ 2 / 2) '' Icc 0 R) ∈ Icc (-k) k}
    have hhor_diff : |parabolicSurvivalHorizon R x lam - parabolicSurvivalHorizon R x₀ lam₀| ≤
        stdWienerInfinitePi.real Bad := by
      rw [parabolicSurvivalHorizon_def, parabolicSurvivalHorizon_def, abs_le]
      have hSx_sub : Sx ⊆ S0 ∪ Bad := by
        intro ω hω
        by_cases h0 : ω ∈ S0
        · exact Or.inl h0
        · right
          simp only [S0, mem_ofPred_eq, not_forall, not_lt] at h0
          obtain ⟨s₁, hs₁, hle₁⟩ := h0
          have hcont0 : Continuous (fun s : ℝ≥0 ↦
              x₀ + gluedWienerProcess s ω - lam₀ * (s : ℝ) + (s : ℝ) ^ 2 / 2) :=
            ((continuous_const.add (continuous_gluedWienerProcess ω)).sub
              (continuous_const.mul NNReal.continuous_coe)).add
              ((NNReal.continuous_coe.pow 2).div_const 2)
          have hK0 :=
            (isCompact_Icc (a := (0 : ℝ≥0)) (b := R)).image_of_continuousOn hcont0.continuousOn
          refine ⟨?_, (csInf_le hK0.bddBelow ⟨s₁, hs₁, rfl⟩).trans (hle₁.trans hk_pos.le)⟩
          refine le_csInf ((nonempty_Icc.mpr (bot_le : (0 : ℝ≥0) ≤ R)).image _) ?_
          rintro _ ⟨s, hs, rfl⟩
          have hxs := hω s hs
          have hdiff : |(x + gluedWienerProcess s ω - lam * (s : ℝ) + (s : ℝ) ^ 2 / 2) -
              (x₀ + gluedWienerProcess s ω - lam₀ * (s : ℝ) + (s : ℝ) ^ 2 / 2)| ≤ k := by
            have heq : (x + gluedWienerProcess s ω - lam * (s : ℝ) + (s : ℝ) ^ 2 / 2) -
                (x₀ + gluedWienerProcess s ω - lam₀ * (s : ℝ) + (s : ℝ) ^ 2 / 2) =
                (x - x₀) - (lam - lam₀) * (s : ℝ) := by ring
            rw [heq]
            have h1 := abs_sub (x - x₀) ((lam - lam₀) * (s : ℝ))
            rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg s)] at h1
            have h2 : |lam - lam₀| * (s : ℝ) ≤ (R : ℝ) * |lam - lam₀| := by
              have hsR : (s : ℝ) ≤ (R : ℝ) := NNReal.coe_le_coe.mpr hs.2
              nlinarith [abs_nonneg (lam - lam₀)]
            linarith
          linarith [(abs_le.mp hdiff).2]
      have hS0_sub : S0 ⊆ Sx ∪ Bad := by
        intro ω hω
        by_cases hx_in : ω ∈ Sx
        · exact Or.inl hx_in
        · right
          simp only [Sx, mem_ofPred_eq, not_forall, not_lt] at hx_in
          obtain ⟨s₁, hs₁, hle₁⟩ := hx_in
          have hcont0 : Continuous (fun s : ℝ≥0 ↦
              x₀ + gluedWienerProcess s ω - lam₀ * (s : ℝ) + (s : ℝ) ^ 2 / 2) :=
            ((continuous_const.add (continuous_gluedWienerProcess ω)).sub
              (continuous_const.mul NNReal.continuous_coe)).add
              ((NNReal.continuous_coe.pow 2).div_const 2)
          have hK0 :=
            (isCompact_Icc (a := (0 : ℝ≥0)) (b := R)).image_of_continuousOn hcont0.continuousOn
          refine ⟨?_, ?_⟩
          · refine (le_csInf ((nonempty_Icc.mpr (bot_le : (0 : ℝ≥0) ≤ R)).image _) ?_)
            rintro _ ⟨s, hs, rfl⟩
            linarith [hω s hs, hk_pos]
          · refine (csInf_le hK0.bddBelow ⟨s₁, hs₁, rfl⟩).trans ?_
            have hdiff : |(x₀ + gluedWienerProcess s₁ ω - lam₀ * (s₁ : ℝ) + (s₁ : ℝ) ^ 2 / 2) -
                (x + gluedWienerProcess s₁ ω - lam * (s₁ : ℝ) + (s₁ : ℝ) ^ 2 / 2)| ≤ k := by
              have heq : (x₀ + gluedWienerProcess s₁ ω - lam₀ * (s₁ : ℝ) + (s₁ : ℝ) ^ 2 / 2) -
                  (x + gluedWienerProcess s₁ ω - lam * (s₁ : ℝ) + (s₁ : ℝ) ^ 2 / 2) =
                  -(x - x₀) + (lam - lam₀) * (s₁ : ℝ) := by ring
              rw [heq]
              have h1 := abs_add_le (-(x - x₀)) ((lam - lam₀) * (s₁ : ℝ))
              rw [abs_neg, abs_mul, abs_of_nonneg (NNReal.coe_nonneg s₁)] at h1
              have h2 : |lam - lam₀| * (s₁ : ℝ) ≤ (R : ℝ) * |lam - lam₀| := by
                have hsR : (s₁ : ℝ) ≤ (R : ℝ) := NNReal.coe_le_coe.mpr hs₁.2
                nlinarith [abs_nonneg (lam - lam₀)]
              linarith
            linarith [(abs_le.mp hdiff).2]
      have hm1 := (measureReal_mono (μ := stdWienerInfinitePi) hS0_sub).trans
        (measureReal_union_le Sx Bad)
      have hm2 := (measureReal_mono (μ := stdWienerInfinitePi) hSx_sub).trans
        (measureReal_union_le S0 Bad)
      exact ⟨by linarith, by linarith⟩
    have htri : |parabolicSurvival x lam - parabolicSurvival x₀ lam₀| ≤
        (parabolicSurvivalHorizon R x lam - parabolicSurvival x lam) +
          |parabolicSurvivalHorizon R x lam - parabolicSurvivalHorizon R x₀ lam₀| +
          (parabolicSurvivalHorizon R x₀ lam₀ - parabolicSurvival x₀ lam₀) := by
      have h1 := abs_sub_le (parabolicSurvival x lam) (parabolicSurvivalHorizon R x lam)
        (parabolicSurvival x₀ lam₀)
      have h2 := abs_sub_le (parabolicSurvivalHorizon R x lam) (parabolicSurvivalHorizon R x₀ lam₀)
        (parabolicSurvival x₀ lam₀)
      have h3 : |parabolicSurvival x lam - parabolicSurvivalHorizon R x lam| =
          parabolicSurvivalHorizon R x lam - parabolicSurvival x lam := by
        rw [abs_sub_comm, abs_of_nonneg htail_x.1]
      have h4 : |parabolicSurvivalHorizon R x₀ lam₀ - parabolicSurvival x₀ lam₀| =
          parabolicSurvivalHorizon R x₀ lam₀ - parabolicSurvival x₀ lam₀ :=
        abs_of_nonneg htail_0.1
      linarith
    linarith [htail_x.2, htail_0.2]

end ParabolicSurvivalFunction

end ProbabilityTheory
