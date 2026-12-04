module

public import PaperLib.Analysis.RotationalWaterWaves.CriticalDiffAvg
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Crest-Aligned Uniqueness for Small-Amplitude Supercritical Solitary Waves

This module combines the difference-system weighted contraction
(`WaterWave.critical_diff_contraction`), the weighted $L^1$ flow-force averaging estimates
(`WaterWave.diff_flowForce_L1`, `WaterWave.diff_flowForce_deriv_L1`), and exponential kernel
averaging (`WaterWave.abs_expWeight_avg_sub_le`) to prove that any two small-amplitude supercritical
Dubreil--Jacotin height solutions at the same near-critical speed $s$ on the supercritical
flow-force level whose crests are aligned at $q = 0$ coincide identically on $\mathbb{R} \times
[0, 1]$.

## Main declarations

- `WaterWave.critical_crest_aligned_uniqueness`: crest-aligned uniqueness of small-amplitude
  supercritical height solutions on the supercritical flow-force level.
-/

@[expose] public section

namespace WaterWave

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

section CrestAlignedUniqueness

/-- Non-degeneracy of the reduced crest potential $a \mapsto -\mu a^2 + \beta a^3$ near the
homoclinic crest $a \approx \mu / \beta$. -/
private lemma crest_flowForce_diff_lower {μ β MH C_b a₁ a₂ : ℝ}
    (hμ : 0 < μ) (hβ : 0 < β) (hMH : 0 < MH) (hβ_hi : β ≤ 8 * MH ^ 5)
    (hCb_μ : C_b * μ ≤ 1 / 8)
    (ha₁ : |β * a₁ - μ| ≤ C_b * μ ^ 2) (ha₂ : |β * a₂ - μ| ≤ C_b * μ ^ 2) :
    (μ ^ 2 / (16 * MH ^ 5)) * |a₂ - a₁| ≤
      |(-μ * a₂ ^ 2 + β * a₂ ^ 3) - (-μ * a₁ ^ 2 + β * a₁ ^ 3)| := by
  set e₁ : ℝ := β * a₁ - μ
  set e₂ : ℝ := β * a₂ - μ
  set Q : ℝ := μ ^ 2 + 2 * μ * (e₁ + e₂) + (e₁ + e₂ / 2) ^ 2 + (3 / 4 : ℝ) * e₂ ^ 2
  have hid : β * ((-μ * a₂ ^ 2 + β * a₂ ^ 3) - (-μ * a₁ ^ 2 + β * a₁ ^ 3)) =
      (a₂ - a₁) * Q := by
    dsimp only [Q, e₁, e₂]; ring
  have he1 : |e₁| ≤ (1 / 8 : ℝ) * μ := by
    have := mul_le_mul_of_nonneg_right hCb_μ hμ.le
    linarith only [ha₁, this, show C_b * μ * μ = C_b * μ ^ 2 by ring]
  have he2 : |e₂| ≤ (1 / 8 : ℝ) * μ := by
    have := mul_le_mul_of_nonneg_right hCb_μ hμ.le
    linarith only [ha₂, this, show C_b * μ * μ = C_b * μ ^ 2 by ring]
  have he1_lo : -(1 / 8 : ℝ) * μ ≤ e₁ := by linarith only [(abs_le.mp he1).1]
  have he2_lo : -(1 / 8 : ℝ) * μ ≤ e₂ := by linarith only [(abs_le.mp he2).1]
  have hQ_lo : (1 / 2 : ℝ) * μ ^ 2 ≤ Q := by
    have h1 : -(1 / 2 : ℝ) * μ ^ 2 ≤ 2 * μ * (e₁ + e₂) := by
      have hm := mul_le_mul_of_nonneg_left (add_le_add he1_lo he2_lo)
        (show (0 : ℝ) ≤ 2 * μ by positivity)
      linarith only [hm, show 2 * μ * (-(1 / 8 : ℝ) * μ + -(1 / 8 : ℝ) * μ) =
        -(1 / 2 : ℝ) * μ ^ 2 by ring]
    have h2 : 0 ≤ (e₁ + e₂ / 2) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ (3 / 4 : ℝ) * e₂ ^ 2 := by positivity
    dsimp only [Q]; linarith only [h1, h2, h3]
  have hQ_pos : 0 < Q := lt_of_lt_of_le (by positivity) hQ_lo
  have hβ_abs : β * |(-μ * a₂ ^ 2 + β * a₂ ^ 3) - (-μ * a₁ ^ 2 + β * a₁ ^ 3)| =
      |a₂ - a₁| * Q := by
    calc β * |(-μ * a₂ ^ 2 + β * a₂ ^ 3) - (-μ * a₁ ^ 2 + β * a₁ ^ 3)|
        = |β| * |(-μ * a₂ ^ 2 + β * a₂ ^ 3) - (-μ * a₁ ^ 2 + β * a₁ ^ 3)| := by
          rw [abs_of_pos hβ]
      _ = |β * ((-μ * a₂ ^ 2 + β * a₂ ^ 3) - (-μ * a₁ ^ 2 + β * a₁ ^ 3))| := (abs_mul _ _).symm
      _ = |(a₂ - a₁) * Q| := by rw [hid]
      _ = |a₂ - a₁| * Q := by rw [abs_mul, abs_of_pos hQ_pos]
  have h1 : (1 / 2 : ℝ) * μ ^ 2 * |a₂ - a₁| ≤
      β * |(-μ * a₂ ^ 2 + β * a₂ ^ 3) - (-μ * a₁ ^ 2 + β * a₁ ^ 3)| := by
    rw [hβ_abs]
    have := mul_le_mul_of_nonneg_right hQ_lo (abs_nonneg (a₂ - a₁))
    linarith only [this]
  have h2 : β * |(-μ * a₂ ^ 2 + β * a₂ ^ 3) - (-μ * a₁ ^ 2 + β * a₁ ^ 3)| ≤
      (8 * MH ^ 5) * |(-μ * a₂ ^ 2 + β * a₂ ^ 3) - (-μ * a₁ ^ 2 + β * a₁ ^ 3)| :=
    mul_le_mul_of_nonneg_right hβ_hi (abs_nonneg _)
  have h3 : (1 / 2 : ℝ) * μ ^ 2 * |a₂ - a₁| ≤
      (8 * MH ^ 5) * |(-μ * a₂ ^ 2 + β * a₂ ^ 3) - (-μ * a₁ ^ 2 + β * a₁ ^ 3)| :=
    h1.trans h2
  have hdiv := div_le_div_of_nonneg_right h3 (show (0 : ℝ) ≤ 8 * MH ^ 5 by positivity)
  have hne : (8 * MH ^ 5 : ℝ) ≠ 0 := by positivity
  have hl : (1 / 2 : ℝ) * μ ^ 2 * |a₂ - a₁| / (8 * MH ^ 5) =
      (μ ^ 2 / (16 * MH ^ 5)) * |a₂ - a₁| := by ring
  have hr : 8 * MH ^ 5 * |(-μ * a₂ ^ 2 + β * a₂ ^ 3) - (-μ * a₁ ^ 2 + β * a₁ ^ 3)| /
      (8 * MH ^ 5) = |(-μ * a₂ ^ 2 + β * a₂ ^ 3) - (-μ * a₁ ^ 2 + β * a₁ ^ 3)| := by
    field_simp [hne]
  linarith only [hdiv, hl, hr]

/-- A continuous, bounded, nonnegative function with nonpositive exponentially weighted integral
vanishes identically on $\mathbb{R}$. -/
private lemma eq_zero_of_weighted_integral_le_zero {ν : ℝ} (hν : 0 < ν) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_bdd : ∃ B : ℝ, ∀ q : ℝ, |f q| ≤ B)
    (hf_nn : ∀ q : ℝ, 0 ≤ f q) (hle : (∫ q : ℝ, expWeight ν q * f q) ≤ 0) :
    ∀ q : ℝ, f q = 0 := by
  intro q₁
  by_contra hne
  have hpos : 0 < f q₁ := lt_of_le_of_ne (hf_nn q₁) (Ne.symm hne)
  have hg_cont : Continuous (fun q : ℝ ↦ expWeight ν q * f q) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id.abs)).mul hf_cont
  have hg_pos : 0 < expWeight ν q₁ * f q₁ := mul_pos (expWeight_pos _ _) hpos
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := q₁))
    ((expWeight ν q₁ * f q₁) / 2) (half_pos hg_pos)
  have hI : Integrable (fun q : ℝ ↦ expWeight ν q * f q) := by
    simpa only [sub_zero] using integrable_expWeight_shift_mul hν 0 hf_cont hf_bdd
  have hsub : (∫ q in Ioc (q₁ - δ / 2) (q₁ + δ / 2), expWeight ν q * f q) ≤
      ∫ q : ℝ, expWeight ν q * f q :=
    setIntegral_le_integral hI
      (Eventually.of_forall fun q ↦ mul_nonneg (expWeight_nonneg _ _) (hf_nn q))
  have hlo : δ * ((expWeight ν q₁ * f q₁) / 2) ≤
      ∫ q in Ioc (q₁ - δ / 2) (q₁ + δ / 2), expWeight ν q * f q := by
    have hconst : (∫ _ in Ioc (q₁ - δ / 2) (q₁ + δ / 2), (expWeight ν q₁ * f q₁) / 2) =
        δ * ((expWeight ν q₁ * f q₁) / 2) := by
      rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const,
        smul_eq_mul]
      ring
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hI.integrableOn
      measurableSet_Ioc fun q hq ↦ ?_
    have hdist : dist q q₁ < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2]
    have hbd := hball hdist
    rw [Real.dist_eq] at hbd
    linarith [(abs_lt.mp hbd).1]
  have hstrict : 0 < δ * ((expWeight ν q₁ * f q₁) / 2) := by positivity
  linarith only [hle, hsub, hlo, hstrict]

/-- If both the center amplitude difference $A_d$ and the transverse difference energy $E_{v,d}$
have nonpositive weighted integrals, then $u_2 = u_1$ everywhere on $\mathbb{R} \times [0, 1]$. -/
private lemma eq_on_strip_of_weighted_Ad_Evd_le_zero {γ s ν : ℝ} {ω : ℝ → ℝ}
    (hν : 0 < ν) (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₁)
    (hu₂ : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₂)
    (hAd_bdd : ∃ B : ℝ, ∀ q : ℝ, |waveAmp (vorticityPrimitive ω) s u₂ q -
      waveAmp (vorticityPrimitive ω) s u₁ q| ≤ B)
    (hEvd_bdd : ∃ B : ℝ, ∀ q : ℝ,
      waveDiffTransverseEnergy (vorticityPrimitive ω) s u₁ u₂ q ≤ B)
    (hAd_le : (∫ q : ℝ, expWeight ν q * (waveAmp (vorticityPrimitive ω) s u₂ q -
      waveAmp (vorticityPrimitive ω) s u₁ q) ^ 2) ≤ 0)
    (hEvd_le : (∫ q : ℝ, expWeight ν q *
      waveDiffTransverseEnergy (vorticityPrimitive ω) s u₁ u₂ q) ≤ 0) :
    ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, u₂ q p = u₁ q p := by
  let Ω := vorticityPrimitive ω
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hcψ := continuousOn_criticalMode hΩ hs
  have hHp_pos : ∀ p ∈ Icc (0 : ℝ) 1, 0 < laminarDerivProfile Ω s p :=
    fun _ hp ↦ laminarDerivProfile_pos (hs.radicand_pos hp)
  have hHp_ne : ∀ p ∈ Icc (0 : ℝ) 1, laminarDerivProfile Ω s p ≠ 0 :=
    fun p hp ↦ (hHp_pos p hp).ne'
  have hA₁_c := (single_wave_derivs_and_cont hω hs hu₁).2.2.2.2.1
  have hA₂_c := (single_wave_derivs_and_cont hω hs hu₂).2.2.2.2.1
  have hEvd_c := (diff_strip_linear_identities hω hs hu₁ hu₂).2.2.2.2.2.2
  have hEvd_nn : ∀ q : ℝ, 0 ≤ waveDiffTransverseEnergy Ω s u₁ u₂ q := fun q ↦ by
    rw [waveDiffTransverseEnergy_apply]
    exact integral_nonneg zero_le_one fun p hp ↦ add_nonneg (add_nonneg
      (div_nonneg (sq_nonneg _) (hHp_pos p hp).le)
      (div_nonneg (sq_nonneg _) (hHp_pos p hp).le))
      (div_nonneg (sq_nonneg _) (pow_nonneg (hHp_pos p hp).le 3))
  obtain ⟨B₁, hB₁⟩ := hAd_bdd
  obtain ⟨B₂, hB₂⟩ := hEvd_bdd
  have hAd_sq_c : Continuous (fun q ↦ (waveAmp Ω s u₂ q - waveAmp Ω s u₁ q) ^ 2) :=
    (hA₂_c.sub hA₁_c).pow 2
  have hAd_zero : ∀ q : ℝ, waveAmp Ω s u₂ q - waveAmp Ω s u₁ q = 0 := fun q ↦ by
    have hsq := eq_zero_of_weighted_integral_le_zero hν hAd_sq_c
      ⟨B₁ ^ 2, fun x ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB₁ x) 2⟩
      (fun _ ↦ sq_nonneg _) hAd_le q
    exact sq_eq_zero_iff.mp hsq
  have hEvd_zero : ∀ q : ℝ, waveDiffTransverseEnergy Ω s u₁ u₂ q = 0 :=
    eq_zero_of_weighted_integral_le_zero hν hEvd_c
      ⟨B₂, fun x ↦ by rw [abs_of_nonneg (hEvd_nn x)]; exact hB₂ x⟩ hEvd_nn hEvd_le
  intro q p₀ hp₀
  by_contra hne
  have hdiff_ne : u₂ q p₀ - u₁ q p₀ ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨hc1, hcQ1, hcP1⟩ := hu₁.continuousOn_slice_jet q
  obtain ⟨hc2, hcQ2, hcP2⟩ := hu₂.continuousOn_slice_jet q
  let Ad : ℝ := waveAmp Ω s u₂ q - waveAmp Ω s u₁ q
  let Aqd : ℝ := centerAmp Ω s (stripDerivQ u₂) q - centerAmp Ω s (stripDerivQ u₁) q
  let g : ℝ → ℝ := fun p ↦
    ((u₂ q p - u₁ q p) - Ad * criticalMode Ω s p) ^ 2 / laminarDerivProfile Ω s p +
    ((stripDerivQ u₂ q p - stripDerivQ u₁ q p) - Aqd * criticalMode Ω s p) ^ 2 /
      laminarDerivProfile Ω s p +
    ((stripDerivP u₂ q p - stripDerivP u₁ q p) -
      Ad * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 2 /
      (laminarDerivProfile Ω s p) ^ 3
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) :=
    (((((hc2.sub hc1).sub (continuousOn_const.mul hcψ)).pow 2).div hcHp hHp_ne).add
      ((((hcQ2.sub hcQ1).sub (continuousOn_const.mul hcψ)).pow 2).div hcHp hHp_ne)).add
      ((((hcP2.sub hcP1).sub (continuousOn_const.mul ((hcHp.pow 3).div_const _))).pow 2).div
        (hcHp.pow 3) fun p hp ↦ pow_ne_zero 3 (hHp_ne p hp))
  have hg_nn : ∀ p ∈ Ioc (0 : ℝ) 1, 0 ≤ g p := fun p hp ↦ add_nonneg (add_nonneg
    (div_nonneg (sq_nonneg _) (hHp_pos p (Ioc_subset_Icc_self hp)).le)
    (div_nonneg (sq_nonneg _) (hHp_pos p (Ioc_subset_Icc_self hp)).le))
    (div_nonneg (sq_nonneg _) (pow_nonneg (hHp_pos p (Ioc_subset_Icc_self hp)).le 3))
  have hg_pos : 0 < g p₀ := by
    have hAd0 : Ad = 0 := hAd_zero q
    have h1 : 0 < ((u₂ q p₀ - u₁ q p₀) - Ad * criticalMode Ω s p₀) ^ 2 /
        laminarDerivProfile Ω s p₀ := by
      rw [hAd0, zero_mul, sub_zero]
      exact div_pos (sq_pos_of_ne_zero hdiff_ne) (hHp_pos p₀ hp₀)
    have h2 : 0 ≤ ((stripDerivQ u₂ q p₀ - stripDerivQ u₁ q p₀) -
        Aqd * criticalMode Ω s p₀) ^ 2 / laminarDerivProfile Ω s p₀ :=
      div_nonneg (sq_nonneg _) (hHp_pos p₀ hp₀).le
    have h3 : 0 ≤ ((stripDerivP u₂ q p₀ - stripDerivP u₁ q p₀) -
        Ad * ((laminarDerivProfile Ω s p₀) ^ 3 / laminarDispersionIntegral Ω s)) ^ 2 /
        (laminarDerivProfile Ω s p₀) ^ 3 :=
      div_nonneg (sq_nonneg _) (pow_nonneg (hHp_pos p₀ hp₀).le 3)
    dsimp only [g]; linarith only [h1, h2, h3]
  have hint_pos : 0 < ∫ p in (0 : ℝ)..1, g p :=
    integral_pos zero_lt_one hg_cont hg_nn ⟨p₀, hp₀, hg_pos⟩
  have hint_eq : (∫ p in (0 : ℝ)..1, g p) = waveDiffTransverseEnergy Ω s u₁ u₂ q := by
    rw [waveDiffTransverseEnergy_apply]
  linarith only [hint_pos, hint_eq, hEvd_zero q]


/-- **Crest-aligned uniqueness**: any two small-amplitude supercritical Dubreil--Jacotin height
solutions at the same near-critical speed $s$ on the supercritical flow-force level whose crests
are aligned at $q = 0$ ($P_1(0) = P_2(0) = 0$ and $|\beta A_i(0) - \mu| \le C_b \mu^2$) and which
satisfy the uniform orbit and localized transverse-energy bounds must coincide identically on the
closed unit strip $\mathbb{R} \times [0, 1]$. -/
theorem critical_crest_aligned_uniqueness {mH MH m0Min cg B_A C_b : ℝ}
    (hmH : 0 < mH) (hMH : mH ≤ MH) (hm0Min : 0 < m0Min) (hcg : 0 < cg)
    (hBA : 0 < B_A) (hCb : 0 < C_b) :
    ∃ μ_u ε_u : ℝ, 0 < μ_u ∧ μ_u ≤ 1 ∧ 0 < ε_u ∧
      ε_u ≤ min (mH / 2) (min 1 (m0Min * mH ^ 2 / 4)) ∧
      ∀ {γ : ℝ} {ω : ℝ → ℝ}, ContinuousOn ω (Icc (0 : ℝ) 1) → ∀ {s : ℝ},
        IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s →
        (1 / 2 : ℝ) ≤ laminarDispersionIntegral (vorticityPrimitive ω) s →
        laminarDispersionIntegral (vorticityPrimitive ω) s ≤ 1 →
        (∀ p ∈ Icc (0 : ℝ) 1,
          mH ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
            laminarDerivProfile (vorticityPrimitive ω) s p ≤ MH) →
        m0Min ≤ criticalModeNorm (vorticityPrimitive ω) s →
        cg * (laminarDispersionIntegral (vorticityPrimitive ω) s *
          ∫ p in (0 : ℝ)..1,
            (laminarDerivProfile (vorticityPrimitive ω) s p)⁻¹) ≤ 1 / 2 →
        cg * (1 + (∫ p in (0 : ℝ)..1, (laminarDerivProfile (vorticityPrimitive ω) s p)⁻¹) /
          criticalModeNorm (vorticityPrimitive ω) s) ≤ 1 / 2 →
        0 < criticalExcess (vorticityPrimitive ω) s →
        criticalExcess (vorticityPrimitive ω) s ≤ μ_u →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ ε_u →
        ∀ {u₁ u₂ : ℝ → ℝ → ℝ},
        IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₁ →
        IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₂ →
        waveFlowForce ω (laminarBernoulli (vorticityPrimitive ω) s) u₁ =
          laminarAuxSigma (vorticityPrimitive ω) (laminarBernoulli (vorticityPrimitive ω) s) s →
        waveFlowForce ω (laminarBernoulli (vorticityPrimitive ω) s) u₂ =
          laminarAuxSigma (vorticityPrimitive ω) (laminarBernoulli (vorticityPrimitive ω) s) s →
        (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
          |u₁ q p - laminarHeightProfile (vorticityPrimitive ω) s p| + |stripDerivQ u₁ q p| +
            |stripDerivP u₁ q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε) →
        (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
          |u₂ q p - laminarHeightProfile (vorticityPrimitive ω) s p| + |stripDerivQ u₂ q p| +
            |stripDerivP u₂ q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε) →
        waveMomentum (vorticityPrimitive ω) s u₁ 0 = 0 →
        waveMomentum (vorticityPrimitive ω) s u₂ 0 = 0 →
        |criticalCubicCoeff (vorticityPrimitive ω) s * waveAmp (vorticityPrimitive ω) s u₁ 0 -
          criticalExcess (vorticityPrimitive ω) s| ≤
            C_b * criticalExcess (vorticityPrimitive ω) s ^ 2 →
        |criticalCubicCoeff (vorticityPrimitive ω) s * waveAmp (vorticityPrimitive ω) s u₂ 0 -
          criticalExcess (vorticityPrimitive ω) s| ≤
            C_b * criticalExcess (vorticityPrimitive ω) s ^ 2 →
        (∀ q : ℝ, |waveAmp (vorticityPrimitive ω) s u₁ q| ≤
          B_A * criticalExcess (vorticityPrimitive ω) s) →
        (∀ q : ℝ, |waveAmp (vorticityPrimitive ω) s u₂ q| ≤
          B_A * criticalExcess (vorticityPrimitive ω) s) →
        (∀ q : ℝ, |waveMomentum (vorticityPrimitive ω) s u₁ q| ≤
          C_b * criticalExcess (vorticityPrimitive ω) s *
            Real.sqrt (criticalExcess (vorticityPrimitive ω) s)) →
        (∀ q : ℝ, |waveMomentum (vorticityPrimitive ω) s u₂ q| ≤
          C_b * criticalExcess (vorticityPrimitive ω) s *
            Real.sqrt (criticalExcess (vorticityPrimitive ω) s)) →
        (∀ q₀ : ℝ, (∫ q : ℝ, expWeight (cg / 4) (q - q₀) *
          waveTransverseEnergy (vorticityPrimitive ω) s u₁ q) ≤
            C_b * criticalExcess (vorticityPrimitive ω) s ^ 4) →
        (∀ q₀ : ℝ, (∫ q : ℝ, expWeight (cg / 4) (q - q₀) *
          waveTransverseEnergy (vorticityPrimitive ω) s u₂ q) ≤
            C_b * criticalExcess (vorticityPrimitive ω) s ^ 4) →
        ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, u₂ q p = u₁ q p := by
  obtain ⟨μ_con, ε_con, C_d, hμcon_pos, hμcon_le1, hεcon_pos, hεcon_le, hCd_pos, hcon⟩ :=
    critical_diff_contraction hmH hMH hm0Min hcg hBA hCb
  obtain ⟨C_ff, hCff_pos, hff⟩ := diff_flowForce_slice_bound hmH hMH hm0Min hBA hCb
  obtain ⟨C₀, hC₀_pos, hbasic⟩ := single_wave_basic_bounds hmH hMH hm0Min
  obtain ⟨C_EA, hCEA_pos, hEA_b⟩ := single_wave_EA_bound hmH hMH hm0Min
  obtain ⟨C_EP, hCEP_pos, hEP_b⟩ := single_wave_EP_bound hmH hMH hm0Min
  have hMH_pos : 0 < MH := hmH.trans_le hMH
  let ν : ℝ := cg / 4
  have hν_pos : 0 < ν := by dsimp only [ν]; linarith only [hcg]
  let K₁ : ℝ := m0Min⁻¹ *
    (2 * C_b * Real.sqrt (ν⁻¹ * C_d) +
      2 * C_EP * ((1 + B_A + Real.sqrt C₀) * Real.sqrt (C_d * C_b) +
        (B_A ^ 3 + C_b ^ 2) * Real.sqrt (ν⁻¹ * C_d)) +
      (2 * B_A + 24 * MH ^ 5 * B_A ^ 2) * Real.sqrt (ν⁻¹ * C_d) +
      (2 + 48 * MH ^ 5 * B_A) * C_EA *
        (B_A * C_b * (2 / ν) + (B_A + C_b + Real.sqrt C₀) * (2 * Real.sqrt (ν⁻¹ * C_b))))
  let K₂ : ℝ := C_ff * (2 / ν + 4 * Real.sqrt (ν⁻¹ * C_b) +
    10 * Real.sqrt (C_d * C_b) + 4 * Real.sqrt (ν⁻¹ * C_d))
  let K : ℝ := ν * K₂ + (1 / 2 : ℝ) * K₁
  have hK₁_pos : 0 < K₁ := by dsimp only [K₁]; positivity
  have hK₂_pos : 0 < K₂ := by dsimp only [K₂]; positivity
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  let μ_u : ℝ := min μ_con (min (1 / (8 * C_b)) ((1 / (32 * MH ^ 5 * K)) ^ 2))
  have hμu_pos : 0 < μ_u := lt_min hμcon_pos (lt_min (by positivity) (by positivity))
  have hμu_le_con : μ_u ≤ μ_con := min_le_left _ _
  have hμu_le1 : μ_u ≤ 1 := hμu_le_con.trans hμcon_le1
  refine ⟨μ_u, ε_con, hμu_pos, hμu_le1, hεcon_pos, hεcon_le, ?_⟩
  intro γ ω hω s hs hI_lo hI_hi hHp_b hm0_lo hcg1 hcg2 hμ_pos hμ_hi ε hε_pos hε_hi u₁ u₂
    hu₁ hu₂ hS₁ hS₂ hsmall₁ hsmall₂ hP₁0 hP₂0 hcrest₁ hcrest₂
    hA₁_orb hA₂_orb hP₁_orb hP₂_orb hEv₁_loc hEv₂_loc
  let Ω := vorticityPrimitive ω
  let μ := criticalExcess Ω s
  let β := criticalCubicCoeff Ω s
  let m₀ := criticalModeNorm Ω s
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hβ_b := criticalCubicCoeff_bounds hΩ hs hmH hI_lo hI_hi hHp_b
  have hβ_pos : 0 < β := lt_of_lt_of_le (pow_pos hmH 5) hβ_b.1
  have hμ_le_con : μ ≤ μ_con := hμ_hi.trans hμu_le_con
  have hμ_le1 : μ ≤ 1 := hμ_hi.trans hμu_le1
  have hε_le : ε ≤ min (mH / 2) (min 1 (m0Min * mH ^ 2 / 4)) := hε_hi.trans hεcon_le
  have hε_1 : ε ≤ 1 := hε_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  -- Apply contraction theorem
  have hcon_res := hcon hω hs hI_lo hI_hi hHp_b hm0_lo hcg1 hcg2 hμ_pos hμ_le_con hε_pos hε_hi
    hu₁ hu₂ hsmall₁ hsmall₂ hP₁0 hP₂0
    hA₁_orb hA₂_orb hP₁_orb hP₂_orb hEv₁_loc hEv₂_loc
  dsimp only at hcon_res
  obtain ⟨hAd_int, hPd_int, hEvd_int, hEAd_int, hEPd_int, hAqd_int, hJ_int⟩ := hcon_res
  -- Basic single-wave bounds
  have hb₁ := hbasic hω hs hI_lo hI_hi hHp_b hm0_lo hε_pos hε_le hu₁ hsmall₁
  have hb₂ := hbasic hω hs hI_lo hI_hi hHp_b hm0_lo hε_pos hε_le hu₂ hsmall₂
  have hEA₁_b := hEA_b hω hs hI_lo hI_hi hHp_b hm0_lo hε_pos hε_le hu₁ hsmall₁
  have hEA₂_b := hEA_b hω hs hI_lo hI_hi hHp_b hm0_lo hε_pos hε_le hu₂ hsmall₂
  have hEP₁_b := hEP_b hω hs hI_lo hI_hi hHp_b hm0_lo hε_pos hε_le hu₁ hsmall₁
  have hEP₂_b := hEP_b hω hs hI_lo hI_hi hHp_b hm0_lo hε_pos hε_le hu₂ hsmall₂
  have hEv₁_le : ∀ q : ℝ, waveTransverseEnergy Ω s u₁ q ≤ C₀ * ε ^ 2 :=
    fun q ↦ (hb₁ q).2.2.2.2.1
  have hEv₂_le : ∀ q : ℝ, waveTransverseEnergy Ω s u₂ q ≤ C₀ * ε ^ 2 :=
    fun q ↦ (hb₂ q).2.2.2.2.1
  have hEv₁_0 : (∫ q : ℝ, expWeight ν q * waveTransverseEnergy Ω s u₁ q) ≤
      C_b * μ ^ 4 := by
    simpa only [sub_zero] using hEv₁_loc 0
  have hEv₂_0 : (∫ q : ℝ, expWeight ν q * waveTransverseEnergy Ω s u₂ q) ≤
      C_b * μ ^ 4 := by
    simpa only [sub_zero] using hEv₂_loc 0
  -- Uniform boundedness of EA₂, EP₂, EAd, Aqd
  have hEA₂_bdd : ∃ M : ℝ, ∀ q : ℝ, |waveAmpError Ω s u₂ q| ≤ M := by
    refine ⟨C_EA * ((C₀ * ε) * (C₀ * ε) + (2 * (C₀ * ε)) * Real.sqrt (C₀ * ε ^ 2) +
      C₀ * ε ^ 2), fun q ↦ (hEA₂_b q).trans (mul_le_mul_of_nonneg_left ?_ hCEA_pos.le)⟩
    have hA := (hb₂ q).2.1; have hP := (hb₂ q).2.2.2.1; have hEv := (hb₂ q).2.2.2.2.1
    have h1 := mul_le_mul hA hP (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul (add_le_add hA hP) (Real.sqrt_le_sqrt hEv)
      (Real.sqrt_nonneg _) (by positivity)
    linarith only [h1, h2, hEv]
  have hEP₂_bdd : ∃ M : ℝ, ∀ q : ℝ, |waveMomError Ω s u₂ q| ≤ M := by
    refine ⟨C_EP * ((μ + C₀ * ε) * Real.sqrt (C₀ * ε ^ 2) + C₀ * ε ^ 2 +
      (C₀ * ε) ^ 3 + (C₀ * ε) ^ 2), fun q ↦ (hEP₂_b q).trans
      (mul_le_mul_of_nonneg_left ?_ hCEP_pos.le)⟩
    have hA := (hb₂ q).2.1; have hP := (hb₂ q).2.2.2.1; have hEv := (hb₂ q).2.2.2.2.1
    have h1 := mul_le_mul (add_le_add (le_refl μ) hA) (Real.sqrt_le_sqrt hEv)
      (Real.sqrt_nonneg _) (by positivity)
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hA 3
    have h3 : waveMomentum Ω s u₂ q ^ 2 ≤ (C₀ * ε) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hP 2
    dsimp only [μ, Ω] at h1 h3 ⊢
    linarith only [h1, h2, h3, hEv]
  have hEA₁_bdd : ∃ M : ℝ, ∀ q : ℝ, |waveAmpError Ω s u₁ q| ≤ M := by
    refine ⟨C_EA * ((C₀ * ε) * (C₀ * ε) + (2 * (C₀ * ε)) * Real.sqrt (C₀ * ε ^ 2) +
      C₀ * ε ^ 2), fun q ↦ (hEA₁_b q).trans (mul_le_mul_of_nonneg_left ?_ hCEA_pos.le)⟩
    have hA := (hb₁ q).2.1; have hP := (hb₁ q).2.2.2.1; have hEv := (hb₁ q).2.2.2.2.1
    have h1 := mul_le_mul hA hP (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul (add_le_add hA hP) (Real.sqrt_le_sqrt hEv)
      (Real.sqrt_nonneg _) (by positivity)
    linarith only [h1, h2, hEv]
  have hEP₁_bdd : ∃ M : ℝ, ∀ q : ℝ, |waveMomError Ω s u₁ q| ≤ M := by
    refine ⟨C_EP * ((μ + C₀ * ε) * Real.sqrt (C₀ * ε ^ 2) + C₀ * ε ^ 2 +
      (C₀ * ε) ^ 3 + (C₀ * ε) ^ 2), fun q ↦ (hEP₁_b q).trans
      (mul_le_mul_of_nonneg_left ?_ hCEP_pos.le)⟩
    have hA := (hb₁ q).2.1; have hP := (hb₁ q).2.2.2.1; have hEv := (hb₁ q).2.2.2.2.1
    have h1 := mul_le_mul (add_le_add (le_refl μ) hA) (Real.sqrt_le_sqrt hEv)
      (Real.sqrt_nonneg _) (by positivity)
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hA 3
    have h3 : waveMomentum Ω s u₁ q ^ 2 ≤ (C₀ * ε) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hP 2
    dsimp only [μ, Ω] at h1 h3 ⊢
    linarith only [h1, h2, h3, hEv]
  have hEAd_bdd : ∃ M : ℝ, ∀ q : ℝ,
      |waveAmpError Ω s u₂ q - waveAmpError Ω s u₁ q| ≤ M := by
    obtain ⟨M₁, hM₁⟩ := hEA₁_bdd; obtain ⟨M₂, hM₂⟩ := hEA₂_bdd
    exact ⟨M₂ + M₁, fun q ↦ (abs_sub _ _).trans (add_le_add (hM₂ q) (hM₁ q))⟩
  have hAqd_bdd : ∃ M : ℝ, ∀ q : ℝ,
      |centerAmp Ω s (stripDerivQ u₂) q - centerAmp Ω s (stripDerivQ u₁) q| ≤ M :=
    ⟨2 * C₀ * ε, fun q ↦
      (abs_sub _ _).trans (by linarith only [(hb₁ q).2.2.1, (hb₂ q).2.2.1])⟩
  -- Weighted L1 bounds on fd and fd'
  let fd : ℝ → ℝ := fun q ↦
    (m₀⁻¹ * waveMomentum Ω s u₂ q ^ 2 - μ * waveAmp Ω s u₂ q ^ 2 +
      β * waveAmp Ω s u₂ q ^ 3) -
    (m₀⁻¹ * waveMomentum Ω s u₁ q ^ 2 - μ * waveAmp Ω s u₁ q ^ 2 +
      β * waveAmp Ω s u₁ q ^ 3)
  let fd' : ℝ → ℝ := fun q ↦
    2 * m₀⁻¹ * (waveMomentum Ω s u₂ q *
        (waveMomError Ω s u₂ q - waveMomError Ω s u₁ q) +
      (waveMomentum Ω s u₂ q - waveMomentum Ω s u₁ q) * waveMomError Ω s u₁ q) +
    m₀⁻¹ * ((-2 * μ * waveAmp Ω s u₂ q + 3 * β * waveAmp Ω s u₂ q ^ 2) *
        (waveAmpError Ω s u₂ q - waveAmpError Ω s u₁ q) +
      (-2 * μ + 3 * β * (waveAmp Ω s u₂ q + waveAmp Ω s u₁ q)) *
        (waveAmp Ω s u₂ q - waveAmp Ω s u₁ q) * waveAmpError Ω s u₁ q)
  have hfd_deriv : ∀ q : ℝ, HasDerivAt fd (fd' q) q := fun q ↦ by
    have hd1 := single_wave_hasDerivAt_reducedFlowForce hω hs hu₁ q
    have hd2 := single_wave_hasDerivAt_reducedFlowForce hω hs hu₂ q
    exact (HasDerivAt.sub hd2 hd1).congr_deriv (by dsimp only [fd', Ω, m₀, μ, β]; ring)
  have hsd₁ := single_wave_derivs_and_cont hω hs hu₁
  have hsd₂ := single_wave_derivs_and_cont hω hs hu₂
  have hfd_cont : Continuous fd :=
    (((continuous_const.mul (hsd₂.2.2.2.2.2.2.1.pow 2)).sub
      (continuous_const.mul (hsd₂.2.2.2.2.1.pow 2))).add
      (continuous_const.mul (hsd₂.2.2.2.2.1.pow 3))).sub
    (((continuous_const.mul (hsd₁.2.2.2.2.2.2.1.pow 2)).sub
      (continuous_const.mul (hsd₁.2.2.2.2.1.pow 2))).add
      (continuous_const.mul (hsd₁.2.2.2.2.1.pow 3)))
  have hfd'_cont : Continuous fd' :=
    (continuous_const.mul ((hsd₂.2.2.2.2.2.2.1.mul
      (hsd₂.2.2.2.2.2.2.2.2.1.sub hsd₁.2.2.2.2.2.2.2.2.1)).add
      ((hsd₂.2.2.2.2.2.2.1.sub hsd₁.2.2.2.2.2.2.1).mul hsd₁.2.2.2.2.2.2.2.2.1))).add
    (continuous_const.mul
      ((((continuous_const.mul hsd₂.2.2.2.2.1).add
        (continuous_const.mul (hsd₂.2.2.2.2.1.pow 2))).mul
        (hsd₂.2.2.2.2.2.2.2.1.sub hsd₁.2.2.2.2.2.2.2.1)).add
      (((continuous_const.add
        (continuous_const.mul (hsd₂.2.2.2.2.1.add hsd₁.2.2.2.2.1))).mul
        (hsd₂.2.2.2.2.1.sub hsd₁.2.2.2.2.1)).mul hsd₁.2.2.2.2.2.2.2.1)))
  have hm0_pos : 0 < m₀ := lt_of_lt_of_le hm0Min hm0_lo
  have hfd_bdd : ∃ M : ℝ, ∀ q : ℝ, |fd q| ≤ M := by
    refine ⟨2 * (m₀⁻¹ * (C₀ * ε) ^ 2 + μ * (C₀ * ε) ^ 2 + β * (C₀ * ε) ^ 3),
      fun q ↦ ?_⟩
    have hf1 : |m₀⁻¹ * waveMomentum Ω s u₁ q ^ 2 - μ * waveAmp Ω s u₁ q ^ 2 +
        β * waveAmp Ω s u₁ q ^ 3| ≤
        m₀⁻¹ * (C₀ * ε) ^ 2 + μ * (C₀ * ε) ^ 2 + β * (C₀ * ε) ^ 3 := by
      have h1 := abs_add_le
        (m₀⁻¹ * waveMomentum Ω s u₁ q ^ 2 - μ * waveAmp Ω s u₁ q ^ 2)
        (β * waveAmp Ω s u₁ q ^ 3)
      have h2 := abs_sub (m₀⁻¹ * waveMomentum Ω s u₁ q ^ 2) (μ * waveAmp Ω s u₁ q ^ 2)
      rw [abs_mul, abs_pow, abs_of_pos hβ_pos] at h1
      rw [abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hm0_pos),
        abs_mul, abs_pow, abs_of_pos hμ_pos] at h2
      have ha2 := pow_le_pow_left₀ (abs_nonneg _) (hb₁ q).2.1 2
      have ha3 := pow_le_pow_left₀ (abs_nonneg _) (hb₁ q).2.1 3
      have hp2 := pow_le_pow_left₀ (abs_nonneg _) (hb₁ q).2.2.2.1 2
      have m1 := mul_le_mul_of_nonneg_left hp2 (inv_nonneg.mpr hm0_pos.le)
      have m2 := mul_le_mul_of_nonneg_left ha2 hμ_pos.le
      have m3 := mul_le_mul_of_nonneg_left ha3 hβ_pos.le
      linarith only [h1, h2, m1, m2, m3]
    have hf2 : |m₀⁻¹ * waveMomentum Ω s u₂ q ^ 2 - μ * waveAmp Ω s u₂ q ^ 2 +
        β * waveAmp Ω s u₂ q ^ 3| ≤
        m₀⁻¹ * (C₀ * ε) ^ 2 + μ * (C₀ * ε) ^ 2 + β * (C₀ * ε) ^ 3 := by
      have h1 := abs_add_le
        (m₀⁻¹ * waveMomentum Ω s u₂ q ^ 2 - μ * waveAmp Ω s u₂ q ^ 2)
        (β * waveAmp Ω s u₂ q ^ 3)
      have h2 := abs_sub (m₀⁻¹ * waveMomentum Ω s u₂ q ^ 2) (μ * waveAmp Ω s u₂ q ^ 2)
      rw [abs_mul, abs_pow, abs_of_pos hβ_pos] at h1
      rw [abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hm0_pos),
        abs_mul, abs_pow, abs_of_pos hμ_pos] at h2
      have ha2 := pow_le_pow_left₀ (abs_nonneg _) (hb₂ q).2.1 2
      have ha3 := pow_le_pow_left₀ (abs_nonneg _) (hb₂ q).2.1 3
      have hp2 := pow_le_pow_left₀ (abs_nonneg _) (hb₂ q).2.2.2.1 2
      have m1 := mul_le_mul_of_nonneg_left hp2 (inv_nonneg.mpr hm0_pos.le)
      have m2 := mul_le_mul_of_nonneg_left ha2 hμ_pos.le
      have m3 := mul_le_mul_of_nonneg_left ha3 hβ_pos.le
      linarith only [h1, h2, m1, m2, m3]
    exact (abs_sub _ _).trans (by linarith only [hf1, hf2])
  have hfd'_bdd : ∃ M : ℝ, ∀ q : ℝ, |fd' q| ≤ M := by
    obtain ⟨MA1, hMA1⟩ := hEA₁_bdd; obtain ⟨MA2, hMA2⟩ := hEA₂_bdd
    obtain ⟨MP1, hMP1⟩ := hEP₁_bdd; obtain ⟨MP2, hMP2⟩ := hEP₂_bdd
    refine ⟨2 * m₀⁻¹ * ((C₀ * ε) * (MP2 + MP1) + 2 * (C₀ * ε) * MP1) +
      m₀⁻¹ * ((2 * μ * (C₀ * ε) + 3 * β * (C₀ * ε) ^ 2) * (MA2 + MA1) +
        (2 * μ + 6 * β * (C₀ * ε)) * (2 * (C₀ * ε)) * MA1), fun q ↦ ?_⟩
    have hA1 := (hb₁ q).2.1; have hA2 := (hb₂ q).2.1
    have hP1 := (hb₁ q).2.2.2.1; have hP2 := (hb₂ q).2.2.2.1
    have ht1 : |2 * m₀⁻¹ * (waveMomentum Ω s u₂ q * (waveMomError Ω s u₂ q -
        waveMomError Ω s u₁ q) + (waveMomentum Ω s u₂ q - waveMomentum Ω s u₁ q) *
        waveMomError Ω s u₁ q)| ≤
        2 * m₀⁻¹ * ((C₀ * ε) * (MP2 + MP1) + 2 * (C₀ * ε) * MP1) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * m₀⁻¹)]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (by positivity)
      · rw [abs_mul]; exact mul_le_mul hP2 ((abs_sub _ _).trans (add_le_add (hMP2 q) (hMP1 q)))
          (abs_nonneg _) (by positivity)
      · rw [abs_mul]; exact mul_le_mul ((abs_sub _ _).trans (by linarith only [hP1, hP2]))
          (hMP1 q) (abs_nonneg _) (by positivity)
    have ht2 : |m₀⁻¹ * ((-2 * μ * waveAmp Ω s u₂ q + 3 * β * waveAmp Ω s u₂ q ^ 2) *
        (waveAmpError Ω s u₂ q - waveAmpError Ω s u₁ q) +
        (-2 * μ + 3 * β * (waveAmp Ω s u₂ q + waveAmp Ω s u₁ q)) *
        (waveAmp Ω s u₂ q - waveAmp Ω s u₁ q) * waveAmpError Ω s u₁ q)| ≤
        m₀⁻¹ * ((2 * μ * (C₀ * ε) + 3 * β * (C₀ * ε) ^ 2) * (MA2 + MA1) +
          (2 * μ + 6 * β * (C₀ * ε)) * (2 * (C₀ * ε)) * MA1) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hm0_pos)]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (by positivity)
      · rw [abs_mul]
        have hc : |-2 * μ * waveAmp Ω s u₂ q + 3 * β * waveAmp Ω s u₂ q ^ 2| ≤
            2 * μ * (C₀ * ε) + 3 * β * (C₀ * ε) ^ 2 := by
          have h := abs_add_le (-2 * μ * waveAmp Ω s u₂ q) (3 * β * waveAmp Ω s u₂ q ^ 2)
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos hμ_pos, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
            abs_of_pos hβ_pos, abs_pow] at h
          have m1 := mul_le_mul_of_nonneg_left hA2 (show (0 : ℝ) ≤ 2 * μ by positivity)
          have m2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hA2 2)
            (show (0 : ℝ) ≤ 3 * β by positivity)
          linarith only [h, m1, m2]
        exact mul_le_mul hc ((abs_sub _ _).trans (add_le_add (hMA2 q) (hMA1 q)))
          (abs_nonneg _) (by positivity)
      · rw [abs_mul, abs_mul]
        have hc : |-2 * μ + 3 * β * (waveAmp Ω s u₂ q + waveAmp Ω s u₁ q)| ≤
            2 * μ + 6 * β * (C₀ * ε) := by
          have h := abs_add_le (-2 * μ) (3 * β * (waveAmp Ω s u₂ q + waveAmp Ω s u₁ q))
          rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hμ_pos,
            abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hβ_pos] at h
          have hs' : |waveAmp Ω s u₂ q + waveAmp Ω s u₁ q| ≤ 2 * (C₀ * ε) :=
            (abs_add_le _ _).trans (by linarith only [hA1, hA2])
          have m1 := mul_le_mul_of_nonneg_left hs' (show (0 : ℝ) ≤ 3 * β by positivity)
          linarith only [h, m1]
        have hd : |waveAmp Ω s u₂ q - waveAmp Ω s u₁ q| ≤ 2 * (C₀ * ε) :=
          (abs_sub _ _).trans (by linarith only [hA1, hA2])
        exact mul_le_mul (mul_le_mul hc hd (abs_nonneg _) (by positivity)) (hMA1 q)
          (abs_nonneg _) (by positivity)
    exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
  have hL1_fd' : (∫ q : ℝ, expWeight ν q * |fd' q|) ≤
      K₁ * μ ^ 2 * Real.sqrt μ * |waveAmp Ω s u₂ 0 - waveAmp Ω s u₁ 0| :=
    diff_flowForce_deriv_L1 hmH hMH hm0Min hcg hBA hCb hCd_pos hC₀_pos hCEA_pos
      hCEP_pos hω hs hI_lo hI_hi hHp_b hm0_lo hμ_pos hμ_le1 hε_pos hε_1 hu₁ hu₂
      hEv₁_le hEA₁_b hEP₁_b hA₁_orb hA₂_orb hP₁_orb hP₂_orb hEv₁_0
      hAd_int hPd_int hEAd_int hEPd_int hEA₂_bdd hEP₂_bdd
  have hslice := hff hω hs hI_lo hI_hi hHp_b hm0_lo hμ_pos hμ_le1 hε_pos hε_le hu₁ hu₂
    hS₁ hS₂ hsmall₁ hsmall₂ hA₁_orb hA₂_orb hP₁_orb hP₂_orb
  have hL1_fd : (∫ q : ℝ, expWeight ν q * |fd q|) ≤
      K₂ * μ ^ 2 * Real.sqrt μ * |waveAmp Ω s u₂ 0 - waveAmp Ω s u₁ 0| :=
    diff_flowForce_L1 hmH hcg hCb hCd_pos hCff_pos hC₀_pos hω hs hHp_b
      hμ_pos hμ_le1 hε_pos hε_1 hu₁ hu₂ hEv₁_le hEv₂_le
      hA₁_orb hA₂_orb hP₁_orb hP₂_orb
      hEAd_bdd hAqd_bdd hEv₁_0 hEv₂_0 hAd_int hPd_int hEvd_int hEAd_int hAqd_int hJ_int hslice
  -- Averaging bound at q₀ = 0
  have havg := abs_expWeight_avg_sub_le hν_pos 0 hfd_cont hfd'_cont hfd_bdd hfd'_bdd hfd_deriv
  simp only [sub_zero] at havg
  have hfd0_up : |fd 0| ≤
      K * μ ^ 2 * Real.sqrt μ * |waveAmp Ω s u₂ 0 - waveAmp Ω s u₁ 0| := by
    have htri : |fd 0| ≤ ν * |∫ t : ℝ, expWeight ν t * fd t| +
        |ν * (∫ t : ℝ, expWeight ν t * fd t) - fd 0| := by
      have h := abs_sub (ν * ∫ t : ℝ, expWeight ν t * fd t)
        (ν * (∫ t : ℝ, expWeight ν t * fd t) - fd 0)
      rw [sub_sub_cancel, abs_mul, abs_of_pos hν_pos] at h
      exact h
    have hint_abs : |∫ t : ℝ, expWeight ν t * fd t| ≤
        ∫ t : ℝ, expWeight ν t * |fd t| := by
      calc |∫ t : ℝ, expWeight ν t * fd t|
          = ‖∫ t : ℝ, expWeight ν t * fd t‖ := rfl
        _ ≤ ∫ t : ℝ, ‖expWeight ν t * fd t‖ := norm_integral_le_integral_norm _
        _ = ∫ t : ℝ, expWeight ν t * |fd t| :=
          integral_congr_ae (Eventually.of_forall fun t ↦ by
            dsimp only
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (expWeight_nonneg _ _)])
    have hm1 := mul_le_mul_of_nonneg_left (hint_abs.trans hL1_fd) hν_pos.le
    have hm2 := mul_le_mul_of_nonneg_left hL1_fd' (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hK_eq : (ν * K₂ + (1 / 2 : ℝ) * K₁) * μ ^ 2 * Real.sqrt μ *
        |waveAmp Ω s u₂ 0 - waveAmp Ω s u₁ 0| =
        ν * (K₂ * μ ^ 2 * Real.sqrt μ * |waveAmp Ω s u₂ 0 - waveAmp Ω s u₁ 0|) +
        (1 / 2 : ℝ) * (K₁ * μ ^ 2 * Real.sqrt μ *
          |waveAmp Ω s u₂ 0 - waveAmp Ω s u₁ 0|) := by ring
    dsimp only [K]; linarith only [htri, havg, hm1, hm2, hK_eq]
  -- Lower bound at q₀ = 0 from crest non-degeneracy
  have hCb_μ : C_b * μ ≤ 1 / 8 := by
    have hle : μ ≤ 1 / (8 * C_b) := hμ_hi.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hm := mul_le_mul_of_nonneg_left hle hCb.le
    have heq : C_b * (1 / (8 * C_b)) = 1 / 8 := by field_simp [hCb.ne']
    linarith only [hm, heq]
  have hfd0_eq : fd 0 = (-μ * waveAmp Ω s u₂ 0 ^ 2 + β * waveAmp Ω s u₂ 0 ^ 3) -
      (-μ * waveAmp Ω s u₁ 0 ^ 2 + β * waveAmp Ω s u₁ 0 ^ 3) := by
    dsimp only [fd]; rw [hP₁0, hP₂0]; ring
  have hfd0_lo : (μ ^ 2 / (16 * MH ^ 5)) *
      |waveAmp Ω s u₂ 0 - waveAmp Ω s u₁ 0| ≤ |fd 0| := by
    rw [hfd0_eq]
    exact crest_flowForce_diff_lower hμ_pos hβ_pos hMH_pos hβ_b.2 hCb_μ hcrest₁ hcrest₂
  -- Force Ad 0 = 0
  have hAd0_zero : waveAmp Ω s u₂ 0 - waveAmp Ω s u₁ 0 = 0 := by
    have hsqμ_small : Real.sqrt μ ≤ 1 / (32 * MH ^ 5 * K) := by
      have hle : μ ≤ (1 / (32 * MH ^ 5 * K)) ^ 2 :=
        hμ_hi.trans ((min_le_right _ _).trans (min_le_right _ _))
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
    have hKsq : K * Real.sqrt μ ≤ 1 / (32 * MH ^ 5) := by
      have hm := mul_le_mul_of_nonneg_left hsqμ_small hK_pos.le
      have heq : K * (1 / (32 * MH ^ 5 * K)) = 1 / (32 * MH ^ 5) := by
        field_simp [hK_pos.ne', hMH_pos.ne']
      linarith only [hm, heq]
    have hcomb := hfd0_lo.trans hfd0_up
    have hmul := mul_le_mul_of_nonneg_right hKsq
      (show (0 : ℝ) ≤ μ ^ 2 * |waveAmp Ω s u₂ 0 - waveAmp Ω s u₁ 0| by positivity)
    have hdiff_le : (μ ^ 2 / (32 * MH ^ 5)) *
        |waveAmp Ω s u₂ 0 - waveAmp Ω s u₁ 0| ≤ 0 := by
      have hr1 : K * μ ^ 2 * Real.sqrt μ * |waveAmp Ω s u₂ 0 - waveAmp Ω s u₁ 0| =
          K * Real.sqrt μ * (μ ^ 2 * |waveAmp Ω s u₂ 0 - waveAmp Ω s u₁ 0|) := by ring
      have hr2 : 1 / (32 * MH ^ 5) * (μ ^ 2 * |waveAmp Ω s u₂ 0 - waveAmp Ω s u₁ 0|) =
          (μ ^ 2 / (32 * MH ^ 5)) * |waveAmp Ω s u₂ 0 - waveAmp Ω s u₁ 0| := by ring
      have hr3 : (μ ^ 2 / (16 * MH ^ 5)) * |waveAmp Ω s u₂ 0 - waveAmp Ω s u₁ 0| =
          2 * ((μ ^ 2 / (32 * MH ^ 5)) * |waveAmp Ω s u₂ 0 - waveAmp Ω s u₁ 0|) := by ring
      linarith only [hcomb, hmul, hr1, hr2, hr3]
    have hcoef_pos : 0 < μ ^ 2 / (32 * MH ^ 5) := by positivity
    have habs_le : |waveAmp Ω s u₂ 0 - waveAmp Ω s u₁ 0| ≤ 0 :=
      nonpos_of_mul_nonpos_right hdiff_le hcoef_pos
    exact abs_eq_zero.mp (le_antisymm habs_le (abs_nonneg _))
  -- Conclude u₂ = u₁ everywhere on ℝ × [0, 1]
  rw [hAd0_zero, zero_pow two_ne_zero, mul_zero] at hAd_int hEvd_int
  have hAd_bdd : ∃ B : ℝ, ∀ q : ℝ, |waveAmp Ω s u₂ q - waveAmp Ω s u₁ q| ≤ B :=
    ⟨2 * B_A * μ, fun q ↦ (abs_sub _ _).trans (by linarith only [hA₁_orb q, hA₂_orb q])⟩
  have hEvd_bdd : ∃ B : ℝ, ∀ q : ℝ, waveDiffTransverseEnergy Ω s u₁ u₂ q ≤ B :=
    ⟨4 * C₀ * ε ^ 2, fun q ↦
      (diff_Ev_le_two_sum hω hs hu₁ hu₂ q).trans
        (by linarith only [hEv₁_le q, hEv₂_le q])⟩
  exact eq_on_strip_of_weighted_Ad_Evd_le_zero hν_pos hω hs hu₁ hu₂
    hAd_bdd hEvd_bdd hAd_int hEvd_int

end CrestAlignedUniqueness

end WaterWave
