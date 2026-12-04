module

public import PaperLib.Analysis.RotationalWaterWaves.CriticalBootstrap

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Localized Critical Energy, Positivity, and Local Energy Equivalence

This module introduces the exponentially localized reduced energy `waveLocalEnergy`, proves its
strict positivity for non-laminar near-critical waves, and upgrades the global amplitude bootstrap
to localized transverse slaving and local energy equivalence.

## Main declarations

- `WaterWave.waveLocalEnergy`: exponentially localized reduced energy
  $r^2(q_0) = \nu \int_{\mathbb{R}} e^{-2\nu|q - q_0|} (\mu A(q)^2 + P(q)^2)\,dq$.
- `WaterWave.waveLocalEnergy_pos_of_nonlaminar`: strict positivity $r^2(q_0) > 0$ for every
  non-laminar small-amplitude supercritical wave.
- `WaterWave.localized_slaving_and_energy_equiv`: localized transverse slaving and local energy
  equivalence $\frac{1}{2} r^2 \le \mu A^2 + P^2 \le \frac{3}{2} r^2$.
-/

open scoped Topology
open Set Filter MeasureTheory intervalIntegral

namespace WaterWave

public section LocalEnergyCritical

/-- Exponentially localized reduced center energy
$r^2(q_0) = \nu \int_{\mathbb{R}} e^{-2\nu|q - q_0|} (\mu A(q)^2 + P(q)^2)\,dq$. -/
@[expose] noncomputable def waveLocalEnergy (Ω : ℝ → ℝ) (s ν : ℝ) (h : ℝ → ℝ → ℝ) (q₀ : ℝ) : ℝ :=
  ν * ∫ q : ℝ, expWeight ν (q - q₀) *
    (criticalExcess Ω s * waveAmp Ω s h q ^ 2 + waveMomentum Ω s h q ^ 2)

/-- Definitional function formula for `waveLocalEnergy`. -/
lemma waveLocalEnergy_def (Ω : ℝ → ℝ) (s ν : ℝ) (h : ℝ → ℝ → ℝ) :
    waveLocalEnergy Ω s ν h = fun q₀ ↦ ν * ∫ q : ℝ, expWeight ν (q - q₀) *
      (criticalExcess Ω s * waveAmp Ω s h q ^ 2 + waveMomentum Ω s h q ^ 2) := rfl

/-- Pointwise evaluation of `waveLocalEnergy`. -/
@[simp, grind =] lemma waveLocalEnergy_apply (Ω : ℝ → ℝ) (s ν : ℝ) (h : ℝ → ℝ → ℝ) (q₀ : ℝ) :
    waveLocalEnergy Ω s ν h q₀ = ν * ∫ q : ℝ, expWeight ν (q - q₀) *
      (criticalExcess Ω s * waveAmp Ω s h q ^ 2 + waveMomentum Ω s h q ^ 2) := rfl

/-- Nonnegativity of `waveLocalEnergy` when $\nu \ge 0$ and $\mu(s) \ge 0$. -/
theorem waveLocalEnergy_nonneg {Ω : ℝ → ℝ} {s ν : ℝ} {h : ℝ → ℝ → ℝ}
    (hν : 0 ≤ ν) (hμ : 0 ≤ criticalExcess Ω s) (q₀ : ℝ) :
    0 ≤ waveLocalEnergy Ω s ν h q₀ :=
    mul_nonneg hν (integral_nonneg fun q ↦ mul_nonneg (expWeight_nonneg _ _) (by positivity))

/-- Horizontal translation equivariance of `waveLocalEnergy`. -/
theorem waveLocalEnergy_horizShift (Ω : ℝ → ℝ) (s ν q₁ : ℝ) (h : ℝ → ℝ → ℝ) (q₀ : ℝ) :
    waveLocalEnergy Ω s ν (horizShift q₁ h) q₀ = waveLocalEnergy Ω s ν h (q₀ + q₁) := by
  simp only [waveLocalEnergy_apply, waveAmp_horizShift, waveMomentum_horizShift]
  congr 1
  have hsub : (fun q : ℝ ↦ expWeight ν (q - q₀) *
      (criticalExcess Ω s * waveAmp Ω s h (q + q₁) ^ 2 + waveMomentum Ω s h (q + q₁) ^ 2)) =
      fun q : ℝ ↦ expWeight ν ((q + q₁) - (q₀ + q₁)) *
        (criticalExcess Ω s * waveAmp Ω s h (q + q₁) ^ 2 + waveMomentum Ω s h (q + q₁) ^ 2) := by
    ext q; congr 2; ring
  rw [hsub]
  exact MeasureTheory.integral_add_right_eq_self (fun u : ℝ ↦ expWeight ν (u - (q₀ + q₁)) *
    (criticalExcess Ω s * waveAmp Ω s h u ^ 2 + waveMomentum Ω s h u ^ 2)) q₁

/-- Horizontal reflection symmetry of `waveLocalEnergy`. -/
theorem waveLocalEnergy_horizReflect (Ω : ℝ → ℝ) (s ν : ℝ) (h : ℝ → ℝ → ℝ) (q₀ : ℝ) :
    waveLocalEnergy Ω s ν (horizReflect h) q₀ = waveLocalEnergy Ω s ν h (-q₀) := by
  simp only [waveLocalEnergy_apply, waveAmp_horizReflect, waveMomentum_horizReflect, neg_sq]
  congr 1
  have hneg : (fun q : ℝ ↦ expWeight ν (q - q₀) *
      (criticalExcess Ω s * waveAmp Ω s h (-q) ^ 2 + waveMomentum Ω s h (-q) ^ 2)) =
      fun q : ℝ ↦ expWeight ν (-q - (-q₀)) *
        (criticalExcess Ω s * waveAmp Ω s h (-q) ^ 2 + waveMomentum Ω s h (-q) ^ 2) := by
    ext q; congr 1
    rw [show -q - -q₀ = -(q - q₀) by ring, expWeight_neg]
  rw [hneg]
  exact MeasureTheory.integral_neg_eq_self (fun u : ℝ ↦ expWeight ν (u - (-q₀)) *
    (criticalExcess Ω s * waveAmp Ω s h u ^ 2 + waveMomentum Ω s h u ^ 2)) volume

/-- Harnack comparison for `waveLocalEnergy` across different centers. -/
theorem waveLocalEnergy_shift_le {Ω : ℝ → ℝ} {s ν : ℝ} {h : ℝ → ℝ → ℝ}
    (hν : 0 < ν) (hμ : 0 ≤ criticalExcess Ω s)
    (hA_cont : Continuous (waveAmp Ω s h)) (hP_cont : Continuous (waveMomentum Ω s h))
    (hA_bdd : ∃ B : ℝ, ∀ q : ℝ, |waveAmp Ω s h q| ≤ B)
    (hP_bdd : ∃ B : ℝ, ∀ q : ℝ, |waveMomentum Ω s h q| ≤ B) (q q₀ : ℝ) :
    waveLocalEnergy Ω s ν h q ≤ Real.exp (2 * ν * |q - q₀|) * waveLocalEnergy Ω s ν h q₀ := by
  simp only [waveLocalEnergy_apply]
  obtain ⟨BA, hBA⟩ := hA_bdd
  obtain ⟨BP, hBP⟩ := hP_bdd
  have hBA_nn : 0 ≤ BA := (abs_nonneg _).trans (hBA 0)
  have hBP_nn : 0 ≤ BP := (abs_nonneg _).trans (hBP 0)
  have hg_cont : Continuous (fun x : ℝ ↦
      criticalExcess Ω s * waveAmp Ω s h x ^ 2 + waveMomentum Ω s h x ^ 2) :=
    (continuous_const.mul (hA_cont.pow 2)).add (hP_cont.pow 2)
  have hg_bdd : ∃ B : ℝ, ∀ x : ℝ,
      |criticalExcess Ω s * waveAmp Ω s h x ^ 2 + waveMomentum Ω s h x ^ 2| ≤ B :=
    ⟨criticalExcess Ω s * BA ^ 2 + BP ^ 2, fun x ↦ by
      rw [abs_of_nonneg (by positivity)]
      have h1 : waveAmp Ω s h x ^ 2 ≤ BA ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hBA x) 2
      have h2 : waveMomentum Ω s h x ^ 2 ≤ BP ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hBP x) 2
      linarith [mul_le_mul_of_nonneg_left h1 hμ]⟩
  have hI1 := integrable_expWeight_shift_mul hν q hg_cont hg_bdd
  have hI2 := integrable_expWeight_shift_mul hν q₀ hg_cont hg_bdd
  have hmono : (∫ x : ℝ, expWeight ν (x - q) *
        (criticalExcess Ω s * waveAmp Ω s h x ^ 2 + waveMomentum Ω s h x ^ 2)) ≤
      Real.exp (2 * ν * |q - q₀|) * ∫ x : ℝ, expWeight ν (x - q₀) *
        (criticalExcess Ω s * waveAmp Ω s h x ^ 2 + waveMomentum Ω s h x ^ 2) := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_mono hI1 (hI2.const_mul _) fun x ↦ ?_
    have hw := expWeight_le_exp_mul_expWeight hν.le (x - q) (q - q₀)
    rw [show (x - q) + (q - q₀) = x - q₀ by ring] at hw
    have hm := mul_le_mul_of_nonneg_right hw
      (show (0 : ℝ) ≤ criticalExcess Ω s * waveAmp Ω s h x ^ 2 + waveMomentum Ω s h x ^ 2 by
        positivity)
    linarith
  have hm := mul_le_mul_of_nonneg_left hmono hν.le
  linarith

/-- Private helper: a continuous, bounded, nonnegative function on $\mathbb{R}$ whose exponentially
weighted integral is nonpositive must vanish identically. -/
private lemma eq_zero_of_weighted_integral_le_zero {ν q₀ : ℝ} (hν : 0 < ν) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_bdd : ∃ B : ℝ, ∀ q : ℝ, |f q| ≤ B)
    (hf_nn : ∀ q : ℝ, 0 ≤ f q) (hle : (∫ q : ℝ, expWeight ν (q - q₀) * f q) ≤ 0) :
    ∀ q : ℝ, f q = 0 := by
  intro q₁
  by_contra hne
  have hpos : 0 < f q₁ := lt_of_le_of_ne (hf_nn q₁) (Ne.symm hne)
  have hg_cont : Continuous (fun q : ℝ ↦ expWeight ν (q - q₀) * f q) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const).abs)).mul hf_cont
  have hg_pos : 0 < expWeight ν (q₁ - q₀) * f q₁ := mul_pos (expWeight_pos _ _) hpos
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := q₁))
    ((expWeight ν (q₁ - q₀) * f q₁) / 2) (half_pos hg_pos)
  have hI := integrable_expWeight_shift_mul hν q₀ hf_cont hf_bdd
  have hsub : (∫ q in Ioc (q₁ - δ / 2) (q₁ + δ / 2), expWeight ν (q - q₀) * f q) ≤
      ∫ q : ℝ, expWeight ν (q - q₀) * f q :=
    setIntegral_le_integral hI
      (Eventually.of_forall fun q ↦ mul_nonneg (expWeight_nonneg _ _) (hf_nn q))
  have hlo : δ * ((expWeight ν (q₁ - q₀) * f q₁) / 2) ≤
      ∫ q in Ioc (q₁ - δ / 2) (q₁ + δ / 2), expWeight ν (q - q₀) * f q := by
    have hconst : (∫ _ in Ioc (q₁ - δ / 2) (q₁ + δ / 2),
        (expWeight ν (q₁ - q₀) * f q₁) / 2) = δ * ((expWeight ν (q₁ - q₀) * f q₁) / 2) := by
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
  have hstrict : 0 < δ * ((expWeight ν (q₁ - q₀) * f q₁) / 2) := by positivity
  linarith

/-- Private helper: a continuous nonnegative function on $[0, 1]$ with zero integral vanishes
everywhere on $[0, 1]$. -/
private lemma eq_zero_on_Icc_of_integral_eq_zero {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (0 : ℝ) 1)) (hf_nn : ∀ p ∈ Icc (0 : ℝ) 1, 0 ≤ f p)
    (hzero : (∫ p in (0 : ℝ)..1, f p) = 0) :
    ∀ p ∈ Icc (0 : ℝ) 1, f p = 0 := by
  intro p₀ hp₀
  by_contra hne
  have hpos : 0 < f p₀ := lt_of_le_of_ne (hf_nn p₀ hp₀) (Ne.symm hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hf_cont p₀ hp₀)
    (f p₀ / 2) (half_pos hpos)
  let a : ℝ := max 0 (p₀ - δ / 2)
  let b : ℝ := min 1 (p₀ + δ / 2)
  have hab : a < b := by
    dsimp only [a, b]
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    refine ⟨⟨zero_lt_one, by linarith [hp₀.1]⟩, ⟨by linarith [hp₀.2], by linarith⟩⟩
  have hsub : Ioc a b ⊆ Ioc (0 : ℝ) 1 := fun p hp ↦
    ⟨lt_of_le_of_lt (le_max_left 0 _) hp.1, hp.2.trans (min_le_left 1 _)⟩
  have hI01 : IntegrableOn f (Ioc (0 : ℝ) 1) volume :=
    (hf_cont.intervalIntegrable_of_Icc zero_le_one).1
  have hmono1 : (∫ p in Ioc a b, f p) ≤ ∫ p in Ioc (0 : ℝ) 1, f p :=
    setIntegral_mono_set hI01
      (ae_restrict_of_forall_mem measurableSet_Ioc fun p hp ↦ hf_nn p ⟨hp.1.le, hp.2⟩)
      (Eventually.of_forall hsub)
  have hmono2 : (b - a) * (f p₀ / 2) ≤ ∫ p in Ioc a b, f p := by
    have hconst : (∫ _ in Ioc a b, f p₀ / 2) = (b - a) * (f p₀ / 2) := by
      rw [← intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hI01.mono_set hsub) measurableSet_Ioc fun p hp ↦ ?_
    have hp_Icc : p ∈ Icc (0 : ℝ) 1 := ⟨(hsub hp).1.le, (hsub hp).2⟩
    have hdist : dist p p₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have ha_ge : p₀ - δ / 2 ≤ a := le_max_right _ _
      have hb_le : b ≤ p₀ + δ / 2 := min_le_right _ _
      constructor <;> linarith [hp.1, hp.2]
    have hbd := hball hp_Icc hdist
    rw [Real.dist_eq] at hbd
    linarith [(abs_lt.mp hbd).1]
  rw [intervalIntegral.integral_of_le zero_le_one] at hzero
  have hstrict : 0 < (b - a) * (f p₀ / 2) := by positivity
  linarith

/-- Every non-laminar small-amplitude supercritical Dubreil–Jacotin height solution has strictly
positive localized reduced energy $r^2(q_0) > 0$ at every $q_0 \in \mathbb{R}$. -/
theorem waveLocalEnergy_pos_of_nonlaminar {mH MH m0Min cg : ℝ}
    (hmH : 0 < mH) (hMH : mH ≤ MH) (hm0Min : 0 < m0Min) (hcg : 0 < cg) :
    ∃ ε_pos : ℝ, 0 < ε_pos ∧ ε_pos ≤ min (mH / 2) (min 1 (m0Min * mH ^ 2 / 4)) ∧
      ∀ {γ : ℝ} {ω : ℝ → ℝ}, ContinuousOn ω (Icc (0 : ℝ) 1) → ∀ {s : ℝ},
        IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s →
        (1 / 2 : ℝ) ≤ laminarDispersionIntegral (vorticityPrimitive ω) s →
        laminarDispersionIntegral (vorticityPrimitive ω) s < 1 →
        (∀ p ∈ Icc (0 : ℝ) 1,
          mH ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
            laminarDerivProfile (vorticityPrimitive ω) s p ≤ MH) →
        m0Min ≤ criticalModeNorm (vorticityPrimitive ω) s →
        cg * (laminarDispersionIntegral (vorticityPrimitive ω) s *
          ∫ p in (0 : ℝ)..1, (laminarDerivProfile (vorticityPrimitive ω) s p)⁻¹) ≤ 1 / 2 →
        cg * (1 + (∫ p in (0 : ℝ)..1, (laminarDerivProfile (vorticityPrimitive ω) s p)⁻¹) /
          criticalModeNorm (vorticityPrimitive ω) s) ≤ 1 / 2 →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ ε_pos →
        ∀ {h : ℝ → ℝ → ℝ},
        IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) h →
        (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
          |h q p - laminarHeightProfile (vorticityPrimitive ω) s p| +
            |stripDerivQ h q p| +
            |stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε) →
        (∃ q : ℝ, ∃ p ∈ Icc (0 : ℝ) 1,
          h q p ≠ laminarHeightProfile (vorticityPrimitive ω) s p) →
        ∀ q₀ : ℝ, 0 < waveLocalEnergy (vorticityPrimitive ω) s (cg / 4) h q₀ := by
  obtain ⟨C₀, hC₀_pos, hbasic⟩ := single_wave_basic_bounds hmH hMH hm0Min
  obtain ⟨ε_sl, C_sl, hε_sl_pos, hε_sl_le, hC_sl_pos, hslav⟩ :=
    single_wave_pure_slaving hmH hMH hm0Min hcg
  refine ⟨ε_sl, hε_sl_pos, hε_sl_le, ?_⟩
  intro γ ω hω s hs hI_lo hI_lt hHp_b hm0_lo hcg1 hcg2 ε hε₀ hε_hi h hh hsmall hnonlam q₀
  let Ω := vorticityPrimitive ω
  let ν : ℝ := cg / 4
  let μ := criticalExcess Ω s
  let A := waveAmp Ω s h
  let P := waveMomentum Ω s h
  let Ev := waveTransverseEnergy Ω s h
  have hν_pos : 0 < ν := by positivity
  have hμ_pos : 0 < μ := by
    dsimp only [μ]; rw [criticalExcess_apply]
    have hIpos : 0 < laminarDispersionIntegral Ω s := by linarith only [hI_lo]
    have hgt : 1 < (laminarDispersionIntegral Ω s)⁻¹ := (one_lt_inv₀ hIpos).mpr hI_lt
    linarith only [hgt]
  have hε_cap : ε ≤ min (mH / 2) (min 1 (m0Min * mH ^ 2 / 4)) := hε_hi.trans hε_sl_le
  have hnn : 0 ≤ waveLocalEnergy Ω s ν h q₀ := waveLocalEnergy_nonneg hν_pos.le hμ_pos.le q₀
  by_contra hnot
  have hzero : waveLocalEnergy Ω s ν h q₀ = 0 := le_antisymm (not_lt.mp hnot) hnn
  have hint_le : (∫ q : ℝ, expWeight ν (q - q₀) * (μ * A q ^ 2 + P q ^ 2)) ≤ 0 := by
    rw [waveLocalEnergy_apply] at hzero
    rcases mul_eq_zero.mp hzero with hν0 | hi0
    · linarith
    · exact hi0.le
  obtain ⟨_, _, _, _, hA_cont, _, hP_cont, _, _, hEv_cont⟩ := single_wave_derivs_and_cont hω hs hh
  have hA_b : ∀ q : ℝ, |A q| ≤ C₀ * ε := fun q ↦
    (hbasic hω hs hI_lo hI_lt.le hHp_b hm0_lo hε₀ hε_cap hh hsmall q).2.1
  have hP_b : ∀ q : ℝ, |P q| ≤ C₀ * ε := fun q ↦
    (hbasic hω hs hI_lo hI_lt.le hHp_b hm0_lo hε₀ hε_cap hh hsmall q).2.2.2.1
  have hEv_b : ∀ q : ℝ, Ev q ≤ C₀ * ε ^ 2 := fun q ↦
    (hbasic hω hs hI_lo hI_lt.le hHp_b hm0_lo hε₀ hε_cap hh hsmall q).2.2.2.2.1
  have hEv_nn : ∀ q : ℝ, 0 ≤ Ev q := fun q ↦ (slice_v1_sq_le_Ev hω hs hmH hHp_b hh q).1
  have hg_zero : ∀ q : ℝ, μ * A q ^ 2 + P q ^ 2 = 0 :=
    eq_zero_of_weighted_integral_le_zero hν_pos
      ((continuous_const.mul (hA_cont.pow 2)).add (hP_cont.pow 2))
      ⟨μ * (C₀ * ε) ^ 2 + (C₀ * ε) ^ 2, fun q ↦ by
        rw [abs_of_nonneg (by positivity)]
        have h1 : A q ^ 2 ≤ (C₀ * ε) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hA_b q) 2
        have h2 : P q ^ 2 ≤ (C₀ * ε) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hP_b q) 2
        linarith [mul_le_mul_of_nonneg_left h1 hμ_pos.le]⟩
      (fun q ↦ by positivity) hint_le
  have hAP_zero : ∀ q : ℝ, A q = 0 ∧ P q = 0 := fun q ↦ by
    have hq := hg_zero q
    have hA2 : μ * A q ^ 2 = 0 := by linarith [sq_nonneg (P q), show 0 ≤ μ * A q ^ 2 by positivity]
    have hP2 : P q ^ 2 = 0 := by linarith
    exact ⟨sq_eq_zero_iff.mp ((mul_eq_zero.mp hA2).resolve_left hμ_pos.ne'),
      sq_eq_zero_iff.mp hP2⟩
  have hEv_int_le : (∫ q : ℝ, expWeight ν (q - q₀) * Ev q) ≤ 0 := by
    have hsl : (∫ q : ℝ, expWeight ν (q - q₀) * Ev q) ≤
        C_sl * ∫ q : ℝ, expWeight ν (q - q₀) * (μ ^ 2 * A q ^ 2 + A q ^ 4 + P q ^ 4) :=
      hslav hω hs hI_lo hI_lt.le hHp_b hm0_lo hcg1 hcg2 hε₀ hε_hi hh hsmall q₀
    have hrhs : (∫ q : ℝ, expWeight ν (q - q₀) * (μ ^ 2 * A q ^ 2 + A q ^ 4 + P q ^ 4)) = 0 := by
      have : (fun q : ℝ ↦ expWeight ν (q - q₀) * (μ ^ 2 * A q ^ 2 + A q ^ 4 + P q ^ 4)) =
          fun _ ↦ 0 := by
        ext q; rw [(hAP_zero q).1, (hAP_zero q).2]; ring
      rw [this, MeasureTheory.integral_zero]
    rw [hrhs, mul_zero] at hsl; exact hsl
  have hEv_zero : ∀ q : ℝ, Ev q = 0 :=
    eq_zero_of_weighted_integral_le_zero hν_pos hEv_cont
      ⟨C₀ * ε ^ 2, fun q ↦ by rw [abs_of_nonneg (hEv_nn q)]; exact hEv_b q⟩ hEv_nn hEv_int_le
  obtain ⟨q, p, hp, hne⟩ := hnonlam
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hcH := continuousOn_laminarHeightProfile hΩ hs
  have hcψ := continuousOn_criticalMode hΩ hs
  obtain ⟨hch, hcQ, hcP⟩ := hh.continuousOn_slice_jet q
  have hHp_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < laminarDerivProfile Ω s x :=
    fun x hx ↦ hmH.trans_le (hHp_b x hx).1
  let F : ℝ → ℝ := fun x ↦
    transversePart Ω s (fun y p' ↦ h y p' - laminarHeightProfile Ω s p') q x ^ 2 /
        laminarDerivProfile Ω s x +
      (stripDerivQ h q x - centerAmp Ω s (stripDerivQ h) q * criticalMode Ω s x) ^ 2 /
        laminarDerivProfile Ω s x +
      ((stripDerivP h q x - laminarDerivProfile Ω s x) -
        A q * ((laminarDerivProfile Ω s x) ^ 3 / laminarDispersionIntegral Ω s)) ^ 2 /
        (laminarDerivProfile Ω s x) ^ 3
  have hcF : ContinuousOn F (Icc (0 : ℝ) 1) := by
    have hcv : ContinuousOn (fun x ↦
        transversePart Ω s (fun y p' ↦ h y p' - laminarHeightProfile Ω s p') q x) (Icc (0 : ℝ) 1) :=
      (hch.sub hcH).sub (continuousOn_const.mul hcψ)
    have hcq : ContinuousOn (fun x ↦
        stripDerivQ h q x - centerAmp Ω s (stripDerivQ h) q * criticalMode Ω s x)
        (Icc (0 : ℝ) 1) := hcQ.sub (continuousOn_const.mul hcψ)
    have hcp : ContinuousOn (fun x ↦ (stripDerivP h q x - laminarDerivProfile Ω s x) -
        A q * ((laminarDerivProfile Ω s x) ^ 3 / laminarDispersionIntegral Ω s)) (Icc (0 : ℝ) 1) :=
      (hcP.sub hcHp).sub (continuousOn_const.mul ((hcHp.pow 3).div_const _))
    exact (((hcv.pow 2).div hcHp fun x hx ↦ (hHp_pos x hx).ne').add
      ((hcq.pow 2).div hcHp fun x hx ↦ (hHp_pos x hx).ne')).add
      ((hcp.pow 2).div (hcHp.pow 3) fun x hx ↦ pow_ne_zero 3 (hHp_pos x hx).ne')
  have hF_nn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ F x := fun x hx ↦ by
    have hHp := hHp_pos x hx
    dsimp only [F]; positivity
  have hFp : F p = 0 := eq_zero_on_Icc_of_integral_eq_zero hcF hF_nn (hEv_zero q) p hp
  have hHp := hHp_pos p hp
  have hv_sq : transversePart Ω s (fun y p' ↦ h y p' - laminarHeightProfile Ω s p') q p ^ 2 /
      laminarDerivProfile Ω s p = 0 := by
    dsimp only [F] at hFp
    have h1 : 0 ≤ transversePart Ω s (fun y p' ↦ h y p' - laminarHeightProfile Ω s p') q p ^ 2 /
        laminarDerivProfile Ω s p := by positivity
    have h2 : 0 ≤ (stripDerivQ h q p - centerAmp Ω s (stripDerivQ h) q *
        criticalMode Ω s p) ^ 2 / laminarDerivProfile Ω s p := by positivity
    have h3 : 0 ≤ ((stripDerivP h q p - laminarDerivProfile Ω s p) -
        A q * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 2 /
        (laminarDerivProfile Ω s p) ^ 3 := by positivity
    linarith
  have hv0 : transversePart Ω s (fun y p' ↦ h y p' - laminarHeightProfile Ω s p') q p = 0 := by
    have := (div_eq_zero_iff.mp hv_sq).resolve_right hHp.ne'
    exact sq_eq_zero_iff.mp this
  rw [transversePart_apply] at hv0
  have hAq0 : centerAmp Ω s (fun y p' ↦ h y p' - laminarHeightProfile Ω s p') q = 0 :=
    (hAP_zero q).1
  rw [hAq0, zero_mul, sub_zero] at hv0
  exact hne (sub_eq_zero.mp hv0)

/-- Weighted Cauchy–Schwarz between $\sqrt{\mu A^2 + P^2}$ and $\sqrt{E_v}$ given localized
transverse slaving. -/
theorem weighted_sqrt_g_Ev_le {Ω : ℝ → ℝ} {s ν C_e : ℝ} {h : ℝ → ℝ → ℝ}
    (hν : 0 < ν) (hCe : 0 < C_e) (hμ : 0 < criticalExcess Ω s)
    (hA_cont : Continuous (waveAmp Ω s h)) (hP_cont : Continuous (waveMomentum Ω s h))
    (hEv_cont : Continuous (waveTransverseEnergy Ω s h))
    (hA_bdd : ∃ B : ℝ, ∀ q : ℝ, |waveAmp Ω s h q| ≤ B)
    (hP_bdd : ∃ B : ℝ, ∀ q : ℝ, |waveMomentum Ω s h q| ≤ B)
    (hEv_nn : ∀ q : ℝ, 0 ≤ waveTransverseEnergy Ω s h q)
    (hEv_bdd : ∃ B : ℝ, ∀ q : ℝ, waveTransverseEnergy Ω s h q ≤ B)
    (q₀ : ℝ)
    (hIv : (∫ q : ℝ, expWeight ν (q - q₀) * waveTransverseEnergy Ω s h q) ≤
      C_e * criticalExcess Ω s * waveLocalEnergy Ω s ν h q₀) :
    (∫ q : ℝ, expWeight ν (q - q₀) *
        (Real.sqrt (criticalExcess Ω s * waveAmp Ω s h q ^ 2 + waveMomentum Ω s h q ^ 2) *
          Real.sqrt (waveTransverseEnergy Ω s h q))) ≤
      Real.sqrt (C_e / ν) * Real.sqrt (criticalExcess Ω s) * waveLocalEnergy Ω s ν h q₀ := by
  let μ := criticalExcess Ω s
  let g : ℝ → ℝ := fun q ↦ μ * waveAmp Ω s h q ^ 2 + waveMomentum Ω s h q ^ 2
  let Ev := waveTransverseEnergy Ω s h
  let rSq := waveLocalEnergy Ω s ν h
  obtain ⟨BA, hBA⟩ := hA_bdd
  obtain ⟨BP, hBP⟩ := hP_bdd
  obtain ⟨BE, hBE⟩ := hEv_bdd
  have hBA_nn : 0 ≤ BA := (abs_nonneg _).trans (hBA 0)
  have hBP_nn : 0 ≤ BP := (abs_nonneg _).trans (hBP 0)
  have hg_cont : Continuous g := (continuous_const.mul (hA_cont.pow 2)).add (hP_cont.pow 2)
  have hcs := abs_expWeight_mul_le_sqrt hν q₀ hg_cont.sqrt hEv_cont.sqrt
    ⟨Real.sqrt (μ * BA ^ 2 + BP ^ 2), fun q ↦ by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      have h1 : waveAmp Ω s h q ^ 2 ≤ BA ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hBA q) 2
      have h2 : waveMomentum Ω s h q ^ 2 ≤ BP ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hBP q) 2
      dsimp only [g]; linarith [mul_le_mul_of_nonneg_left h1 hμ.le]⟩
    ⟨Real.sqrt BE, fun q ↦ by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (hBE q)⟩
  have hnn : 0 ≤ ∫ q : ℝ, expWeight ν (q - q₀) * (Real.sqrt (g q) * Real.sqrt (Ev q)) :=
    integral_nonneg fun q ↦ mul_nonneg (expWeight_nonneg _ _) (by positivity)
  rw [abs_of_nonneg hnn] at hcs
  have h1 : (∫ q : ℝ, expWeight ν (q - q₀) * Real.sqrt (g q) ^ 2) = rSq q₀ / ν := by
    have heq : (∫ q : ℝ, expWeight ν (q - q₀) * Real.sqrt (g q) ^ 2) =
        ∫ q : ℝ, expWeight ν (q - q₀) * g q :=
      MeasureTheory.integral_congr_ae (Eventually.of_forall fun q ↦ by
        dsimp only [g]; rw [Real.sq_sqrt (by positivity)])
    rw [heq]; dsimp only [rSq, g]; rw [waveLocalEnergy_apply]
    exact (mul_div_cancel_left₀ _ hν.ne').symm
  have h2 : (∫ q : ℝ, expWeight ν (q - q₀) * Real.sqrt (Ev q) ^ 2) =
      ∫ q : ℝ, expWeight ν (q - q₀) * Ev q :=
    MeasureTheory.integral_congr_ae (Eventually.of_forall fun q ↦ by
      dsimp only; rw [Real.sq_sqrt (hEv_nn q)])
  rw [h1, h2] at hcs
  have h3 := hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hIv) (Real.sqrt_nonneg _))
  have hrSq_nn : 0 ≤ rSq q₀ := waveLocalEnergy_nonneg hν.le hμ.le q₀
  have hsimp : Real.sqrt (rSq q₀ / ν) * Real.sqrt (C_e * μ * rSq q₀) =
      Real.sqrt (C_e / ν) * Real.sqrt μ * rSq q₀ := by
    rw [Real.sqrt_div hrSq_nn, Real.sqrt_mul (by positivity), Real.sqrt_mul hCe.le,
      Real.sqrt_div hCe.le]
    have hsq : Real.sqrt (rSq q₀) * Real.sqrt (rSq q₀) = rSq q₀ := Real.mul_self_sqrt hrSq_nn
    calc Real.sqrt (rSq q₀) / Real.sqrt ν * (Real.sqrt C_e * Real.sqrt μ * Real.sqrt (rSq q₀))
        = (Real.sqrt C_e / Real.sqrt ν) * Real.sqrt μ *
            (Real.sqrt (rSq q₀) * Real.sqrt (rSq q₀)) := by ring
      _ = (Real.sqrt C_e / Real.sqrt ν) * Real.sqrt μ * rSq q₀ := by rw [hsq]
  linarith

private lemma localized_energy_deriv_bound {MH m0Min C_EA C_EP B_A C_b μ β m₀ a p ea ep ev : ℝ}
    (hMH_pos : 0 < MH) (hm0Min : 0 < m0Min) (hCEA_pos : 0 < C_EA) (hCEP_pos : 0 < C_EP)
    (hBA_pos : 0 < B_A) (hCb_pos : 0 < C_b) (hm0_lo : m0Min ≤ m₀) (hβ_pos : 0 < β)
    (hβ_hi : β ≤ 8 * MH ^ 5) (hμ_pos : 0 < μ) (hμ_le1 : μ ≤ 1) (hev_nn : 0 ≤ ev)
    (ha_b : |a| ≤ B_A * μ) (hp_b : |p| ≤ C_b * μ * Real.sqrt μ)
    (hea_b : |ea| ≤ C_EA * (|a| * |p| + (|a| + |p|) * Real.sqrt ev + ev))
    (hep_b : |ep| ≤ C_EP * ((μ + |a|) * Real.sqrt ev + ev + |a| ^ 3 + p ^ 2)) :
    let g := μ * a ^ 2 + p ^ 2
    let aG := 1 / m0Min + 1 + 12 * MH ^ 5 * B_A + (2 * C_EA / m0Min) * C_b +
      2 * C_EP * (B_A ^ 2 / 2 + C_b)
    let aSq := (2 * C_EA / m0Min) * (B_A + C_b) + 2 * C_EP * (1 + B_A)
    let aEv := (2 * C_EA / m0Min) * B_A + 2 * C_EP * C_b
    |2 * μ * a * ((p + ea) / m₀) + 2 * p * (μ * a - (3 / 2 : ℝ) * β * a ^ 2 + ep)| ≤
      Real.sqrt μ * aG * g + aSq * μ * (Real.sqrt g * Real.sqrt ev) + aEv * μ * ev := by
  dsimp only
  set g := μ * a ^ 2 + p ^ 2
  have hm0_pos : 0 < m₀ := hm0Min.trans_le hm0_lo
  have hsqrtμ_le1 : Real.sqrt μ ≤ 1 := (Real.sqrt_le_sqrt hμ_le1).trans_eq Real.sqrt_one
  have hp_μ : |p| ≤ C_b * μ := hp_b.trans (by
    have := mul_le_mul_of_nonneg_left hsqrtμ_le1 (show (0 : ℝ) ≤ C_b * μ by positivity)
    linarith only [this])
  have hg_nn : 0 ≤ g := by positivity
  have hμAP : 2 * μ * |a| * |p| ≤ Real.sqrt μ * g := by
    have h0 : 0 ≤ (Real.sqrt μ * |a| - |p|) ^ 2 := sq_nonneg _
    have hsq : (Real.sqrt μ * |a|) ^ 2 = μ * a ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hμ_pos.le, sq_abs]
    have h1 : 2 * (Real.sqrt μ * |a|) * |p| ≤ g := by
      have hp2 : |p| ^ 2 = p ^ 2 := sq_abs p
      nlinarith only [h0, hsq, hp2]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg μ)
    have h3 : Real.sqrt μ * (2 * (Real.sqrt μ * |a|) * |p|) = 2 * μ * |a| * |p| := by
      calc Real.sqrt μ * (2 * (Real.sqrt μ * |a|) * |p|)
          = 2 * (Real.sqrt μ * Real.sqrt μ) * |a| * |p| := by ring
        _ = 2 * μ * |a| * |p| := by rw [Real.mul_self_sqrt hμ_pos.le]
    linarith only [h2, h3]
  have hsqrt_A : Real.sqrt μ * |a| ≤ Real.sqrt g := by
    rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg μ) (abs_nonneg a))]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, Real.sq_sqrt hμ_pos.le, sq_abs]; linarith only [sq_nonneg p]
  have hsqrt_P : |p| ≤ Real.sqrt g := by
    rw [← Real.sqrt_sq (abs_nonneg p)]
    refine Real.sqrt_le_sqrt ?_
    rw [sq_abs]; linarith only [show 0 ≤ μ * a ^ 2 by positivity]
  have hinv : m₀⁻¹ ≤ m0Min⁻¹ := (inv_le_inv₀ hm0_pos hm0Min).mpr hm0_lo
  have ht1 : |2 * μ * a * (p / m₀)| ≤ Real.sqrt μ * (1 / m0Min) * g := by
    rw [abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hμ_pos, abs_of_pos hm0_pos]
    have h1 : 2 * μ * |a| * (|p| / m₀) = m₀⁻¹ * (2 * μ * |a| * |p|) := by ring
    have h2 := mul_le_mul hinv hμAP (by positivity) (inv_nonneg.mpr hm0Min.le)
    have h3 : m0Min⁻¹ * (Real.sqrt μ * g) = Real.sqrt μ * (1 / m0Min) * g := by ring
    linarith only [h1, h2, h3]
  have ht2 : |2 * μ * a * (ea / m₀)| ≤
      Real.sqrt μ * ((2 * C_EA / m0Min) * C_b) * g +
      (2 * C_EA / m0Min) * (B_A + C_b) * μ * (Real.sqrt g * Real.sqrt ev) +
      (2 * C_EA / m0Min) * B_A * μ * ev := by
    rw [abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hμ_pos, abs_of_pos hm0_pos]
    have hcoef : 2 * μ * |a| * (|ea| / m₀) ≤
        (2 * C_EA / m0Min) * (μ * |a| * (|a| * |p|) +
          μ * |a| * ((|a| + |p|) * Real.sqrt ev) + μ * |a| * ev) := by
      have h1 : 2 * μ * |a| * (|ea| / m₀) = 2 * m₀⁻¹ * (μ * |a| * |ea|) := by ring
      have h2 := mul_le_mul_of_nonneg_left hea_b (show (0 : ℝ) ≤ μ * |a| by positivity)
      have h3 := mul_le_mul (mul_le_mul_of_nonneg_left hinv zero_le_two) h2
        (by positivity) (by positivity)
      have h4 : 2 * m0Min⁻¹ * (μ * |a| * (C_EA * (|a| * |p| +
          (|a| + |p|) * Real.sqrt ev + ev))) =
        (2 * C_EA / m0Min) * (μ * |a| * (|a| * |p|) +
          μ * |a| * ((|a| + |p|) * Real.sqrt ev) + μ * |a| * ev) := by ring
      linarith only [h1, h3, h4]
    have ha1 : μ * |a| * (|a| * |p|) ≤ Real.sqrt μ * C_b * g := by
      have heq : μ * |a| * (|a| * |p|) = (μ * a ^ 2) * |p| := by rw [← sq_abs]; ring
      have h1 := mul_le_mul (show μ * a ^ 2 ≤ g by linarith only [sq_nonneg p])
        hp_b (abs_nonneg _) hg_nn
      have h2 := mul_le_mul_of_nonneg_left hμ_le1
        (show (0 : ℝ) ≤ Real.sqrt μ * C_b * g by positivity)
      have h3 : Real.sqrt μ * C_b * g * μ = g * (C_b * μ * Real.sqrt μ) := by ring
      linarith only [heq, h1, h2, h3]
    have ha2 : μ * |a| * ((|a| + |p|) * Real.sqrt ev) ≤
        (B_A + C_b) * μ * (Real.sqrt g * Real.sqrt ev) := by
      have hAP : |a| + |p| ≤ (B_A + C_b) * μ := by linarith only [ha_b, hp_μ]
      have h1 : Real.sqrt μ * (|a| + |p|) ≤ (B_A + C_b) * μ := by
        have h1a := mul_le_mul_of_nonneg_left hAP (Real.sqrt_nonneg μ)
        have h1b := mul_le_mul_of_nonneg_right hsqrtμ_le1
          (show (0 : ℝ) ≤ (B_A + C_b) * μ by positivity)
        linarith only [h1a, h1b]
      have h2 := mul_le_mul hsqrt_A h1 (by positivity) (Real.sqrt_nonneg _)
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg ev)
      have heq : Real.sqrt μ * |a| * (Real.sqrt μ * (|a| + |p|)) * Real.sqrt ev =
          μ * |a| * ((|a| + |p|) * Real.sqrt ev) := by
        calc Real.sqrt μ * |a| * (Real.sqrt μ * (|a| + |p|)) * Real.sqrt ev
            = (Real.sqrt μ * Real.sqrt μ) * |a| * ((|a| + |p|) * Real.sqrt ev) := by ring
          _ = μ * |a| * ((|a| + |p|) * Real.sqrt ev) := by rw [Real.mul_self_sqrt hμ_pos.le]
      have hr : Real.sqrt g * ((B_A + C_b) * μ) * Real.sqrt ev =
          (B_A + C_b) * μ * (Real.sqrt g * Real.sqrt ev) := by ring
      linarith only [h3, heq, hr]
    have ha3 : μ * |a| * ev ≤ B_A * μ * ev := by
      have h1 : μ * |a| ≤ B_A * μ := by
        have h1a := mul_le_mul_of_nonneg_left ha_b hμ_pos.le
        have h1b := mul_le_mul_of_nonneg_left hμ_le1 (show (0 : ℝ) ≤ B_A * μ by positivity)
        linarith only [h1a, h1b]
      exact mul_le_mul_of_nonneg_right h1 hev_nn
    have hmul := mul_le_mul_of_nonneg_left (by linarith only [ha1, ha2, ha3] :
      μ * |a| * (|a| * |p|) + μ * |a| * ((|a| + |p|) * Real.sqrt ev) + μ * |a| * ev ≤
      Real.sqrt μ * C_b * g + (B_A + C_b) * μ * (Real.sqrt g * Real.sqrt ev) +
        B_A * μ * ev) (show (0 : ℝ) ≤ 2 * C_EA / m0Min by positivity)
    linarith only [hcoef, hmul]
  have ht3 : |2 * p * (μ * a)| ≤ Real.sqrt μ * g := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hμ_pos]
    have heq : 2 * |p| * (μ * |a|) = 2 * μ * |a| * |p| := by ring
    linarith only [hμAP, heq]
  have ht4 : |2 * p * ((3 / 2 : ℝ) * β * a ^ 2)| ≤ Real.sqrt μ * (12 * MH ^ 5 * B_A) * g := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), abs_of_pos hβ_pos, abs_pow]
    have h1 : 2 * |p| * (3 / 2 * β * |a| ^ 2) = 3 * β * |a| * (|a| * |p|) := by ring
    have h2 : 3 * β * |a| ≤ 24 * MH ^ 5 * B_A * μ := by
      have h2a := mul_le_mul (mul_le_mul_of_nonneg_left hβ_hi (by norm_num : (0 : ℝ) ≤ 3))
        ha_b (abs_nonneg _) (by positivity)
      linarith only [h2a]
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (abs_nonneg a) (abs_nonneg p))
    have h4 : 24 * MH ^ 5 * B_A * μ * (|a| * |p|) =
        12 * MH ^ 5 * B_A * (2 * μ * |a| * |p|) := by ring
    have h5 := mul_le_mul_of_nonneg_left hμAP (show (0 : ℝ) ≤ 12 * MH ^ 5 * B_A by positivity)
    linarith only [h1, h3, h4, h5]
  have ht5 : |2 * p * ep| ≤
      Real.sqrt μ * (2 * C_EP * (B_A ^ 2 / 2 + C_b)) * g +
      2 * C_EP * (1 + B_A) * μ * (Real.sqrt g * Real.sqrt ev) +
      2 * C_EP * C_b * μ * ev := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcoef := mul_le_mul_of_nonneg_left hep_b (show (0 : ℝ) ≤ 2 * |p| by positivity)
    have hb1 : |p| * ((μ + |a|) * Real.sqrt ev) ≤
        (1 + B_A) * μ * (Real.sqrt g * Real.sqrt ev) := by
      have h1 : μ + |a| ≤ (1 + B_A) * μ := by linarith only [ha_b]
      have h2 := mul_le_mul hsqrt_P h1 (by positivity) (Real.sqrt_nonneg _)
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg ev)
      have heq1 : |p| * (μ + |a|) * Real.sqrt ev = |p| * ((μ + |a|) * Real.sqrt ev) := by ring
      have heq2 : Real.sqrt g * ((1 + B_A) * μ) * Real.sqrt ev =
          (1 + B_A) * μ * (Real.sqrt g * Real.sqrt ev) := by ring
      linarith only [h3, heq1, heq2]
    have hb2 : |p| * ev ≤ C_b * μ * ev := mul_le_mul_of_nonneg_right hp_μ hev_nn
    have hb3 : |p| * |a| ^ 3 ≤ Real.sqrt μ * (B_A ^ 2 / 2) * g := by
      have hA2 : |a| ^ 2 ≤ B_A ^ 2 * μ ^ 2 := by
        have hA2a := pow_le_pow_left₀ (abs_nonneg _) ha_b 2
        have hA2b : (B_A * μ) ^ 2 = B_A ^ 2 * μ ^ 2 := by ring
        linarith only [hA2a, hA2b]
      have h1 : |p| * |a| ^ 3 = |a| ^ 2 * (|a| * |p|) := by ring
      have h2 := mul_le_mul_of_nonneg_right hA2 (mul_nonneg (abs_nonneg a) (abs_nonneg p))
      have h3 : B_A ^ 2 * μ ^ 2 * (|a| * |p|) =
          (B_A ^ 2 / 2) * μ * (2 * μ * |a| * |p|) := by ring
      have h4 := mul_le_mul_of_nonneg_left hμAP (show (0 : ℝ) ≤ (B_A ^ 2 / 2) * μ by positivity)
      have h5 := mul_le_mul_of_nonneg_left hμ_le1
        (show (0 : ℝ) ≤ Real.sqrt μ * (B_A ^ 2 / 2) * g by positivity)
      have h6 : (B_A ^ 2 / 2) * μ * (Real.sqrt μ * g) =
          Real.sqrt μ * (B_A ^ 2 / 2) * g * μ := by ring
      linarith only [h1, h2, h3, h4, h5, h6]
    have hb4 : |p| * p ^ 2 ≤ Real.sqrt μ * C_b * g := by
      have hp2_le : p ^ 2 ≤ g := by linarith only [show 0 ≤ μ * a ^ 2 by positivity]
      have h1 := mul_le_mul hp_b hp2_le (sq_nonneg _) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hμ_le1
        (show (0 : ℝ) ≤ Real.sqrt μ * C_b * g by positivity)
      have h3 : C_b * μ * Real.sqrt μ * g = Real.sqrt μ * C_b * g * μ := by ring
      linarith only [h1, h2, h3]
    have hsum : |p| * ((μ + |a|) * Real.sqrt ev + ev + |a| ^ 3 + p ^ 2) ≤
        (1 + B_A) * μ * (Real.sqrt g * Real.sqrt ev) + C_b * μ * ev +
          Real.sqrt μ * (B_A ^ 2 / 2) * g + Real.sqrt μ * C_b * g := by
      linarith only [hb1, hb2, hb3, hb4]
    have hmul := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 2 * C_EP by positivity)
    have hr1 : 2 * |p| * (C_EP * ((μ + |a|) * Real.sqrt ev + ev + |a| ^ 3 + p ^ 2)) =
        2 * C_EP * (|p| * ((μ + |a|) * Real.sqrt ev + ev + |a| ^ 3 + p ^ 2)) := by ring
    linarith only [hcoef, hmul, hr1]
  have hdecomp : 2 * μ * a * ((p + ea) / m₀) + 2 * p * (μ * a - (3 / 2 : ℝ) * β * a ^ 2 + ep) =
      (2 * μ * a * (p / m₀) + 2 * μ * a * (ea / m₀)) +
      ((2 * p * (μ * a) - 2 * p * ((3 / 2 : ℝ) * β * a ^ 2)) + 2 * p * ep) := by ring
  rw [hdecomp]
  have htri1 := abs_add_le (2 * μ * a * (p / m₀) + 2 * μ * a * (ea / m₀))
    ((2 * p * (μ * a) - 2 * p * ((3 / 2 : ℝ) * β * a ^ 2)) + 2 * p * ep)
  have htri2 := abs_add_le (2 * μ * a * (p / m₀)) (2 * μ * a * (ea / m₀))
  have htri3 := abs_add_le (2 * p * (μ * a) - 2 * p * ((3 / 2 : ℝ) * β * a ^ 2)) (2 * p * ep)
  have htri4 := abs_sub (2 * p * (μ * a)) (2 * p * ((3 / 2 : ℝ) * β * a ^ 2))
  linarith only [ht1, ht2, ht3, ht4, ht5, htri1, htri2, htri3, htri4]

/-- Localized transverse slaving and local energy equivalence
$\frac{1}{2} r^2(q_0) \le \mu A(q_0)^2 + P(q_0)^2 \le \frac{3}{2} r^2(q_0)$ given the global
bootstrap bounds. -/
theorem localized_slaving_and_energy_equiv {mH MH m0Min cg C_b : ℝ}
    (hmH : 0 < mH) (hMH : mH ≤ MH) (hm0Min : 0 < m0Min) (hcg : 0 < cg) (hCb_pos : 0 < C_b) :
    ∃ μ_e ε_e C_e : ℝ, 0 < μ_e ∧ μ_e ≤ 1 ∧ 0 < ε_e ∧
      ε_e ≤ min (mH / 2) (min 1 (m0Min * mH ^ 2 / 4)) ∧ 0 < C_e ∧
      ∀ {γ : ℝ} {ω : ℝ → ℝ}, ContinuousOn ω (Icc (0 : ℝ) 1) → ∀ {s : ℝ},
        IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s →
        (1 / 2 : ℝ) ≤ laminarDispersionIntegral (vorticityPrimitive ω) s →
        laminarDispersionIntegral (vorticityPrimitive ω) s ≤ 1 →
        (∀ p ∈ Icc (0 : ℝ) 1,
          mH ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
            laminarDerivProfile (vorticityPrimitive ω) s p ≤ MH) →
        m0Min ≤ criticalModeNorm (vorticityPrimitive ω) s →
        cg * (laminarDispersionIntegral (vorticityPrimitive ω) s *
          ∫ p in (0 : ℝ)..1, (laminarDerivProfile (vorticityPrimitive ω) s p)⁻¹) ≤ 1 / 2 →
        cg * (1 + (∫ p in (0 : ℝ)..1, (laminarDerivProfile (vorticityPrimitive ω) s p)⁻¹) /
          criticalModeNorm (vorticityPrimitive ω) s) ≤ 1 / 2 →
        0 < criticalExcess (vorticityPrimitive ω) s →
        criticalExcess (vorticityPrimitive ω) s ≤ μ_e →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ ε_e →
        ∀ {h : ℝ → ℝ → ℝ},
        IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) h →
        (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
          |h q p - laminarHeightProfile (vorticityPrimitive ω) s p| +
            |stripDerivQ h q p| +
            |stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε) →
        (∀ q : ℝ, |waveAmp (vorticityPrimitive ω) s h q| ≤
          (4 / criticalCubicCoeff (vorticityPrimitive ω) s) *
            criticalExcess (vorticityPrimitive ω) s) →
        (∀ q : ℝ, |waveMomentum (vorticityPrimitive ω) s h q| ≤
          C_b * criticalExcess (vorticityPrimitive ω) s *
            Real.sqrt (criticalExcess (vorticityPrimitive ω) s)) →
        ∀ q₀ : ℝ,
        let Ω := vorticityPrimitive ω
        let ν := cg / 4
        let μ := criticalExcess Ω s
        let rSq := waveLocalEnergy Ω s ν h
        (∫ q : ℝ, expWeight ν (q - q₀) * waveTransverseEnergy Ω s h q) ≤ C_e * μ * rSq q₀ ∧
        (1 / 2 : ℝ) * rSq q₀ ≤ μ * waveAmp Ω s h q₀ ^ 2 + waveMomentum Ω s h q₀ ^ 2 ∧
        μ * waveAmp Ω s h q₀ ^ 2 + waveMomentum Ω s h q₀ ^ 2 ≤ (3 / 2 : ℝ) * rSq q₀ := by
  obtain ⟨C₀, hC₀_pos, hbasic⟩ := single_wave_basic_bounds hmH hMH hm0Min
  obtain ⟨C_EA, hCEA_pos, hEA_all⟩ := single_wave_EA_bound hmH hMH hm0Min
  obtain ⟨C_EP, hCEP_pos, hEP_all⟩ := single_wave_EP_bound hmH hMH hm0Min
  obtain ⟨ε_sl, C_sl, hε_sl_pos, hε_sl_le, hC_sl_pos, hslav⟩ :=
    single_wave_pure_slaving hmH hMH hm0Min hcg
  have hMH_pos : 0 < MH := hmH.trans_le hMH
  let ν : ℝ := cg / 4
  have hν_pos : 0 < ν := by positivity
  let B_A : ℝ := 4 / mH ^ 5
  have hBA_pos : 0 < B_A := by positivity
  let K_sl : ℝ := 1 + B_A ^ 2 + C_b ^ 2
  let C_e : ℝ := C_sl * K_sl / ν
  have hCe_pos : 0 < C_e := by positivity
  let aG : ℝ := 1 / m0Min + 1 + 12 * MH ^ 5 * B_A + (2 * C_EA / m0Min) * C_b +
    2 * C_EP * (B_A ^ 2 / 2 + C_b)
  let aSq : ℝ := (2 * C_EA / m0Min) * (B_A + C_b) + 2 * C_EP * (1 + B_A)
  let aEv : ℝ := (2 * C_EA / m0Min) * B_A + 2 * C_EP * C_b
  let K_g : ℝ := aG / (2 * ν) + aSq * Real.sqrt (C_e / ν) / 2 + aEv * C_e / 2
  have hKg_pos : 0 < K_g := by positivity
  let μ_e : ℝ := min 1 ((1 / (2 * K_g)) ^ 2)
  have hμe_pos : 0 < μ_e := lt_min zero_lt_one (by positivity)
  have hμe_le1 : μ_e ≤ 1 := min_le_left _ _
  refine ⟨μ_e, ε_sl, C_e, hμe_pos, hμe_le1, hε_sl_pos, hε_sl_le, hCe_pos, ?_⟩
  intro γ ω hω s hs hI_lo hI_hi hHp_b hm0_lo hcg1 hcg2 hμ_pos hμ_hi ε hε₀ hε_hi
    h hh hsmall hA_boot hP_boot q₀
  dsimp only
  let Ω := vorticityPrimitive ω
  let μ := criticalExcess Ω s
  let β := criticalCubicCoeff Ω s
  let m₀ := criticalModeNorm Ω s
  let A := waveAmp Ω s h
  let P := waveMomentum Ω s h
  let Ev := waveTransverseEnergy Ω s h
  let EA := waveAmpError Ω s h
  let EP := waveMomError Ω s h
  let rSq := waveLocalEnergy Ω s ν h
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hε_cap : ε ≤ min (mH / 2) (min 1 (m0Min * mH ^ 2 / 4)) := hε_hi.trans hε_sl_le
  have hm0_pos : 0 < m₀ := hm0Min.trans_le hm0_lo
  have hβ_b := criticalCubicCoeff_bounds hΩ hs hmH hI_lo hI_hi hHp_b
  have hβ_pos : 0 < β := lt_of_lt_of_le (pow_pos hmH 5) hβ_b.1
  have hμ_le1 : μ ≤ 1 := hμ_hi.trans hμe_le1
  have hsqrtμ_le1 : Real.sqrt μ ≤ 1 := (Real.sqrt_le_sqrt hμ_le1).trans_eq Real.sqrt_one
  have hμ_le_sqrtμ : μ ≤ Real.sqrt μ := by
    have := mul_le_mul_of_nonneg_left hsqrtμ_le1 (Real.sqrt_nonneg μ)
    rwa [Real.mul_self_sqrt hμ_pos.le, mul_one] at this
  have hA_BA : ∀ q : ℝ, |A q| ≤ B_A * μ := fun q ↦
    (hA_boot q).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) (pow_pos hmH 5) hβ_b.1) hμ_pos.le)
  have hP_Cb : ∀ q : ℝ, |P q| ≤ C_b * μ * Real.sqrt μ := hP_boot
  have hP_Cbμ : ∀ q : ℝ, |P q| ≤ C_b * μ := fun q ↦
    (hP_Cb q).trans (by
      have := mul_le_mul_of_nonneg_left hsqrtμ_le1 (show (0 : ℝ) ≤ C_b * μ by positivity)
      linarith only [this])
  obtain ⟨_, _, hdA, hdP, hA_cont, _, hP_cont, hEA_cont, hEP_cont, hEv_cont⟩ :=
    single_wave_derivs_and_cont hω hs hh
  have hEv_nn : ∀ q : ℝ, 0 ≤ Ev q := fun q ↦ (slice_v1_sq_le_Ev hω hs hmH hHp_b hh q).1
  have hEv_b : ∀ q : ℝ, Ev q ≤ C₀ * ε ^ 2 := fun q ↦
    (hbasic hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_cap hh hsmall q).2.2.2.2.1
  let g : ℝ → ℝ := fun q ↦ μ * A q ^ 2 + P q ^ 2
  have hg_cont : Continuous g := (continuous_const.mul (hA_cont.pow 2)).add (hP_cont.pow 2)
  have hrSq_eq : rSq q₀ = ν * ∫ q : ℝ, expWeight ν (q - q₀) * g q := rfl
  have hg_bdd_pt : ∀ q : ℝ, g q ≤ μ * (B_A * μ) ^ 2 + (C_b * μ) ^ 2 := fun q ↦ by
    have h1 : A q ^ 2 ≤ (B_A * μ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hA_BA q) 2
    have h2 : P q ^ 2 ≤ (C_b * μ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hP_Cbμ q) 2
    dsimp only [g]; linarith only [mul_le_mul_of_nonneg_left h1 hμ_pos.le, h2]
  have hg_bdd : ∃ B : ℝ, ∀ q : ℝ, |g q| ≤ B :=
    ⟨μ * (B_A * μ) ^ 2 + (C_b * μ) ^ 2, fun q ↦ by
      rw [abs_of_nonneg (by dsimp only [g]; positivity)]; exact hg_bdd_pt q⟩
  have hIg := integrable_expWeight_shift_mul hν_pos q₀ hg_cont hg_bdd
  -- Part 1: Localized transverse slaving
  have hIv_le : (∫ q : ℝ, expWeight ν (q - q₀) * Ev q) ≤ C_e * μ * rSq q₀ := by
    have hsl := hslav hω hs hI_lo hI_hi hHp_b hm0_lo hcg1 hcg2 hε₀ hε_hi hh hsmall q₀
    have hfun_c : Continuous (fun q : ℝ ↦ μ ^ 2 * A q ^ 2 + A q ^ 4 + P q ^ 4) :=
      ((continuous_const.mul (hA_cont.pow 2)).add (hA_cont.pow 4)).add (hP_cont.pow 4)
    have hpt : ∀ q : ℝ, μ ^ 2 * A q ^ 2 + A q ^ 4 + P q ^ 4 ≤ K_sl * μ * g q := fun q ↦ by
      have hA2 : A q ^ 2 ≤ B_A ^ 2 * μ ^ 2 := by
        rw [← sq_abs]; have hA2a := pow_le_pow_left₀ (abs_nonneg _) (hA_BA q) 2
        have hA2b : (B_A * μ) ^ 2 = B_A ^ 2 * μ ^ 2 := by ring
        linarith only [hA2a, hA2b]
      have hP2 : P q ^ 2 ≤ C_b ^ 2 * μ ^ 2 := by
        rw [← sq_abs]; have hP2a := pow_le_pow_left₀ (abs_nonneg _) (hP_Cbμ q) 2
        have hP2b : (C_b * μ) ^ 2 = C_b ^ 2 * μ ^ 2 := by ring
        linarith only [hP2a, hP2b]
      have hA4 : A q ^ 4 ≤ B_A ^ 2 * μ * (μ * A q ^ 2) := by
        have hA4a := mul_le_mul_of_nonneg_right hA2 (sq_nonneg (A q))
        have hA4b : A q ^ 2 * A q ^ 2 = A q ^ 4 := by ring
        have hA4c : B_A ^ 2 * μ ^ 2 * A q ^ 2 = B_A ^ 2 * μ * (μ * A q ^ 2) := by ring
        linarith only [hA4a, hA4b, hA4c]
      have hP4 : P q ^ 4 ≤ C_b ^ 2 * μ * P q ^ 2 := by
        have hP2' : P q ^ 2 ≤ C_b ^ 2 * μ := hP2.trans (by
          have := mul_le_mul_of_nonneg_left hμ_le1 (show (0 : ℝ) ≤ C_b ^ 2 * μ by positivity)
          linarith only [this])
        have hP4a := mul_le_mul_of_nonneg_right hP2' (sq_nonneg (P q))
        have hP4b : P q ^ 2 * P q ^ 2 = P q ^ 4 := by ring
        linarith only [hP4a, hP4b]
      have hnn1 : 0 ≤ B_A ^ 2 * μ * P q ^ 2 := by positivity
      have hnn2 : 0 ≤ C_b ^ 2 * μ * (μ * A q ^ 2) := by positivity
      have hnn3 : 0 ≤ μ * P q ^ 2 := by positivity
      dsimp only [K_sl, g]
      have hsq : μ ^ 2 * A q ^ 2 = μ * (μ * A q ^ 2) := by ring
      linarith only [hA4, hP4, hnn1, hnn2, hnn3, hsq]
    have hIfun := integrable_expWeight_shift_mul hν_pos q₀ hfun_c
      ⟨K_sl * μ * (μ * (B_A * μ) ^ 2 + (C_b * μ) ^ 2), fun q ↦ by
        rw [abs_of_nonneg (by positivity)]
        exact (hpt q).trans (mul_le_mul_of_nonneg_left (hg_bdd_pt q) (by positivity))⟩
    have hmono : (∫ q : ℝ, expWeight ν (q - q₀) * (μ ^ 2 * A q ^ 2 + A q ^ 4 + P q ^ 4)) ≤
        K_sl * μ * ∫ q : ℝ, expWeight ν (q - q₀) * g q := by
      rw [← MeasureTheory.integral_const_mul]
      refine integral_mono hIfun (hIg.const_mul _) fun q ↦ ?_
      have := mul_le_mul_of_nonneg_left (hpt q) (expWeight_nonneg ν (q - q₀))
      linarith only [this]
    have hmul := mul_le_mul_of_nonneg_left hmono hC_sl_pos.le
    have hr : C_sl * (K_sl * μ * ∫ q : ℝ, expWeight ν (q - q₀) * g q) = C_e * μ * rSq q₀ := by
      rw [hrSq_eq]; dsimp only [C_e]; field_simp [hν_pos.ne']
    exact hsl.trans (by linarith only [hmul, hr])
  -- Part 2: Local energy equivalence
  let g' : ℝ → ℝ := fun q ↦
    2 * μ * A q * ((P q + EA q) / m₀) + 2 * P q * (μ * A q - (3 / 2 : ℝ) * β * A q ^ 2 + EP q)
  have hg'_cont : Continuous g' :=
    ((continuous_const.mul hA_cont).mul ((hP_cont.add hEA_cont).div_const m₀)).add
      ((continuous_const.mul hP_cont).mul
        (((continuous_const.mul hA_cont).sub (continuous_const.mul (hA_cont.pow 2))).add hEP_cont))
  have hg_deriv : ∀ q : ℝ, HasDerivAt g (g' q) q := fun q ↦ by
    have h1 : HasDerivAt (fun x ↦ μ * A x ^ 2)
        (μ * (2 * A q ^ (2 - 1) * ((P q + EA q) / m₀))) q := ((hdA q).pow 2).const_mul μ
    have h2 : HasDerivAt (fun x ↦ P x ^ 2)
        (2 * P q ^ (2 - 1) * (μ * A q - (3 / 2 : ℝ) * β * A q ^ 2 + EP q)) q := (hdP q).pow 2
    refine (h1.add h2).congr_deriv ?_; dsimp only [g']; norm_num; ring
  have hCS := weighted_sqrt_g_Ev_le hν_pos hCe_pos hμ_pos hA_cont hP_cont hEv_cont
    ⟨B_A * μ, hA_BA⟩ ⟨C_b * μ, hP_Cbμ⟩ hEv_nn ⟨C₀ * ε ^ 2, hEv_b⟩ q₀ hIv_le
  have hg'_pt : ∀ q : ℝ, |g' q| ≤
      Real.sqrt μ * aG * g q + aSq * μ * (Real.sqrt (g q) * Real.sqrt (Ev q)) +
      aEv * μ * Ev q := fun q ↦
    localized_energy_deriv_bound hMH_pos hm0Min hCEA_pos hCEP_pos hBA_pos hCb_pos hm0_lo
      hβ_pos hβ_b.2 hμ_pos hμ_le1 (hEv_nn q) (hA_BA q) (hP_Cb q)
      (hEA_all hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_cap hh hsmall q)
      (hEP_all hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_cap hh hsmall q)
  have hg'_bdd : ∃ B : ℝ, ∀ q : ℝ, |g' q| ≤ B :=
    ⟨Real.sqrt μ * aG * (μ * (B_A * μ) ^ 2 + (C_b * μ) ^ 2) +
      aSq * μ * (Real.sqrt (μ * (B_A * μ) ^ 2 + (C_b * μ) ^ 2) * Real.sqrt (C₀ * ε ^ 2)) +
      aEv * μ * (C₀ * ε ^ 2), fun q ↦ (hg'_pt q).trans (by
      have h1 := mul_le_mul_of_nonneg_left (hg_bdd_pt q)
        (show (0 : ℝ) ≤ Real.sqrt μ * aG by positivity)
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt (hg_bdd_pt q))
        (Real.sqrt_le_sqrt (hEv_b q)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (show (0 : ℝ) ≤ aSq * μ by positivity)
      have h3 := mul_le_mul_of_nonneg_left (hEv_b q) (show (0 : ℝ) ≤ aEv * μ by positivity)
      linarith only [h1, h2, h3])⟩
  have havg := abs_expWeight_avg_sub_le hν_pos q₀ hg_cont hg'_cont hg_bdd hg'_bdd hg_deriv
  have hIg'_int := integrable_expWeight_shift_mul hν_pos q₀ hg'_cont.abs
    (hg'_bdd.imp fun B hB q ↦ by simpa only [abs_abs] using hB q)
  have hISq := integrable_expWeight_shift_mul hν_pos q₀
    (show Continuous (fun q ↦ Real.sqrt (g q) * Real.sqrt (Ev q)) from
      hg_cont.sqrt.mul hEv_cont.sqrt)
    ⟨Real.sqrt (μ * (B_A * μ) ^ 2 + (C_b * μ) ^ 2) * Real.sqrt (C₀ * ε ^ 2), fun q ↦ by
      rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      exact mul_le_mul (Real.sqrt_le_sqrt (hg_bdd_pt q)) (Real.sqrt_le_sqrt (hEv_b q))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)⟩
  have hIEv := integrable_expWeight_shift_mul hν_pos q₀ hEv_cont
    ⟨C₀ * ε ^ 2, fun q ↦ by rw [abs_of_nonneg (hEv_nn q)]; exact hEv_b q⟩
  have hmaj1 : Integrable (fun q : ℝ ↦ (Real.sqrt μ * aG) * (expWeight ν (q - q₀) * g q)) :=
    hIg.const_mul _
  have hmaj2 : Integrable (fun q : ℝ ↦
      (aSq * μ) * (expWeight ν (q - q₀) * (Real.sqrt (g q) * Real.sqrt (Ev q)))) :=
    hISq.const_mul _
  have hmaj3 : Integrable (fun q : ℝ ↦ (aEv * μ) * (expWeight ν (q - q₀) * Ev q)) :=
    hIEv.const_mul _
  have hmaj12 : Integrable (fun q : ℝ ↦
      (Real.sqrt μ * aG) * (expWeight ν (q - q₀) * g q) +
      (aSq * μ) * (expWeight ν (q - q₀) * (Real.sqrt (g q) * Real.sqrt (Ev q)))) :=
    hmaj1.add hmaj2
  have hIg'_le : (∫ q : ℝ, expWeight ν (q - q₀) * |g' q|) ≤
      Real.sqrt μ * aG * (rSq q₀ / ν) +
      aSq * μ * (Real.sqrt (C_e / ν) * Real.sqrt μ * rSq q₀) +
      aEv * μ * (C_e * μ * rSq q₀) := by
    have hmono : (∫ q : ℝ, expWeight ν (q - q₀) * |g' q|) ≤
        ∫ q : ℝ, ((Real.sqrt μ * aG) * (expWeight ν (q - q₀) * g q) +
          (aSq * μ) * (expWeight ν (q - q₀) * (Real.sqrt (g q) * Real.sqrt (Ev q))) +
          (aEv * μ) * (expWeight ν (q - q₀) * Ev q)) := by
      refine integral_mono hIg'_int (hmaj12.add hmaj3) fun q ↦ ?_
      have := mul_le_mul_of_nonneg_left (hg'_pt q) (expWeight_nonneg ν (q - q₀))
      linarith only [this]
    have heval : (∫ q : ℝ, ((Real.sqrt μ * aG) * (expWeight ν (q - q₀) * g q) +
          (aSq * μ) * (expWeight ν (q - q₀) * (Real.sqrt (g q) * Real.sqrt (Ev q))) +
          (aEv * μ) * (expWeight ν (q - q₀) * Ev q))) =
        (Real.sqrt μ * aG) * (rSq q₀ / ν) +
        (aSq * μ) * (∫ q : ℝ, expWeight ν (q - q₀) * (Real.sqrt (g q) * Real.sqrt (Ev q))) +
        (aEv * μ) * (∫ q : ℝ, expWeight ν (q - q₀) * Ev q) := by
      rw [MeasureTheory.integral_add hmaj12 hmaj3, MeasureTheory.integral_add hmaj1 hmaj2,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul]
      have hg_eq : (∫ q : ℝ, expWeight ν (q - q₀) * g q) = rSq q₀ / ν := by
        rw [hrSq_eq]; field_simp [hν_pos.ne']
      rw [hg_eq]
    have h1 := mul_le_mul_of_nonneg_left hCS (show (0 : ℝ) ≤ aSq * μ by positivity)
    have h2 := mul_le_mul_of_nonneg_left hIv_le (show (0 : ℝ) ≤ aEv * μ by positivity)
    linarith only [hmono, heval, h1, h2]
  have hrSq_nn : 0 ≤ rSq q₀ := waveLocalEnergy_nonneg hν_pos.le hμ_pos.le q₀
  have hhalf_le : (1 / 2 : ℝ) * (∫ q : ℝ, expWeight ν (q - q₀) * |g' q|) ≤
      K_g * Real.sqrt μ * rSq q₀ := by
    have h1 : Real.sqrt μ * aG * (rSq q₀ / ν) = 2 * (aG / (2 * ν)) * Real.sqrt μ * rSq q₀ := by
      field_simp [hν_pos.ne']
    have h2 : aSq * μ * (Real.sqrt (C_e / ν) * Real.sqrt μ * rSq q₀) ≤
        2 * (aSq * Real.sqrt (C_e / ν) / 2) * Real.sqrt μ * rSq q₀ := by
      have := mul_le_mul_of_nonneg_left hμ_le1
        (show (0 : ℝ) ≤ aSq * Real.sqrt (C_e / ν) * Real.sqrt μ * rSq q₀ by positivity)
      linarith only [this]
    have h3 : aEv * μ * (C_e * μ * rSq q₀) ≤ 2 * (aEv * C_e / 2) * Real.sqrt μ * rSq q₀ := by
      have hμ2 : μ * μ ≤ Real.sqrt μ := by
        have := mul_le_mul hμ_le1 hμ_le_sqrtμ hμ_pos.le zero_le_one; linarith only [this]
      have := mul_le_mul_of_nonneg_left hμ2 (show (0 : ℝ) ≤ aEv * C_e * rSq q₀ by positivity)
      linarith only [this]
    dsimp only [K_g]; linarith only [hIg'_le, h1, h2, h3]
  have hKg_sqrtμ : K_g * Real.sqrt μ ≤ 1 / 2 := by
    have hμ_sq : μ ≤ (1 / (2 * K_g)) ^ 2 := hμ_hi.trans (min_le_right _ _)
    have hsq := (Real.sqrt_le_sqrt hμ_sq).trans_eq (Real.sqrt_sq (by positivity))
    have hmul := mul_le_mul_of_nonneg_left hsq hKg_pos.le
    have hr : K_g * (1 / (2 * K_g)) = 1 / 2 := by field_simp [hKg_pos.ne']
    linarith only [hmul, hr]
  have hdiff : |rSq q₀ - g q₀| ≤ (1 / 2 : ℝ) * rSq q₀ := by
    rw [← hrSq_eq] at havg
    have h2 := mul_le_mul_of_nonneg_right hKg_sqrtμ hrSq_nn
    linarith only [havg, hhalf_le, h2]
  have habs := abs_le.mp hdiff
  exact ⟨hIv_le, by linarith only [habs.2], by linarith only [habs.1]⟩


end LocalEnergyCritical

end WaterWave
