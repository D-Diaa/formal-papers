module

public import PaperLib.Analysis.RotationalWaterWaves.CriticalOrbit

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Difference-System Transverse Slaving and Weighted Contraction

This module develops the two-wave difference analysis for two crest-aligned small-amplitude
supercritical Dubreil--Jacotin height solutions $u_1, u_2 \in C^{2,\gamma}(\overline{S})$ at the
same near-critical speed $s$ with $P_1(0) = P_2(0) = 0$.

## Main declarations

- `WaterWave.waveDiffTransverseEnergy`, `WaterWave.waveDiffR1`, `WaterWave.waveDiffR2`: slicewise
  transverse $H^1$ energy $E_{v,d}(q)$ and divergence-form flux remainders of $d = u_2 - u_1$.
- `WaterWave.diff_strip_linear_identities`: linearity of the strip derivatives, center amplitude,
  and transverse projection for $d = u_2 - u_1$, plus continuity of $E_{v,d}$.
- `WaterWave.diff_slice_Ev_bounds`: nonnegativity, top trace bound $v_d(q, 1)^2 \le M_H^3 E_{v,d}$,
  and slicewise $L^2$/$L^1$ control of $v_{q,d}$ and $v_{p,d}$.
- `WaterWave.diff_slice_Aq_EA_bound`: slicewise difference estimates for $A_{q,d}$ and $E_{A,d}$.
-/

@[expose] public section

namespace WaterWave

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

section DifferenceSystem

/-- Slicewise transverse $H^1$ energy $E_{v,d}(q)$ of the difference $d = u_2 - u_1$ of two
strip height solutions at parameter $s$. -/
noncomputable def waveDiffTransverseEnergy (Ω : ℝ → ℝ) (s : ℝ)
    (u₁ u₂ : ℝ → ℝ → ℝ) (q : ℝ) : ℝ :=
  let d : ℝ → ℝ → ℝ := fun x p ↦ u₂ x p - u₁ x p
  let Ad := waveAmp Ω s u₂ q - waveAmp Ω s u₁ q
  let Aqd := centerAmp Ω s (stripDerivQ u₂) q - centerAmp Ω s (stripDerivQ u₁) q
  ∫ p in (0 : ℝ)..1,
    ((d q p - Ad * criticalMode Ω s p) ^ 2 / laminarDerivProfile Ω s p +
      ((stripDerivQ u₂ q p - stripDerivQ u₁ q p) - Aqd * criticalMode Ω s p) ^ 2 /
        laminarDerivProfile Ω s p +
      ((stripDerivP u₂ q p - stripDerivP u₁ q p) -
        Ad * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 2 /
        (laminarDerivProfile Ω s p) ^ 3)

/-- Definitional function formula for `waveDiffTransverseEnergy`. -/
lemma waveDiffTransverseEnergy_def (Ω : ℝ → ℝ) (s : ℝ) (u₁ u₂ : ℝ → ℝ → ℝ) :
    waveDiffTransverseEnergy Ω s u₁ u₂ = fun q ↦
      let d : ℝ → ℝ → ℝ := fun x p ↦ u₂ x p - u₁ x p
      let Ad := waveAmp Ω s u₂ q - waveAmp Ω s u₁ q
      let Aqd := centerAmp Ω s (stripDerivQ u₂) q - centerAmp Ω s (stripDerivQ u₁) q
      ∫ p in (0 : ℝ)..1,
        ((d q p - Ad * criticalMode Ω s p) ^ 2 / laminarDerivProfile Ω s p +
          ((stripDerivQ u₂ q p - stripDerivQ u₁ q p) - Aqd * criticalMode Ω s p) ^ 2 /
            laminarDerivProfile Ω s p +
          ((stripDerivP u₂ q p - stripDerivP u₁ q p) -
            Ad * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 2 /
            (laminarDerivProfile Ω s p) ^ 3) := rfl

/-- Pointwise evaluation of `waveDiffTransverseEnergy`. -/
@[simp, grind =] lemma waveDiffTransverseEnergy_apply (Ω : ℝ → ℝ) (s : ℝ)
    (u₁ u₂ : ℝ → ℝ → ℝ) (q : ℝ) :
    waveDiffTransverseEnergy Ω s u₁ u₂ q =
      let d : ℝ → ℝ → ℝ := fun x p ↦ u₂ x p - u₁ x p
      let Ad := waveAmp Ω s u₂ q - waveAmp Ω s u₁ q
      let Aqd := centerAmp Ω s (stripDerivQ u₂) q - centerAmp Ω s (stripDerivQ u₁) q
      ∫ p in (0 : ℝ)..1,
        ((d q p - Ad * criticalMode Ω s p) ^ 2 / laminarDerivProfile Ω s p +
          ((stripDerivQ u₂ q p - stripDerivQ u₁ q p) - Aqd * criticalMode Ω s p) ^ 2 /
            laminarDerivProfile Ω s p +
          ((stripDerivP u₂ q p - stripDerivP u₁ q p) -
            Ad * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 2 /
            (laminarDerivProfile Ω s p) ^ 3) := rfl

/-- Horizontal divergence-form nonlinear flux difference $R_{1,d}(q, p)$ for $d = u_2 - u_1$. -/
noncomputable def waveDiffR1 (Ω : ℝ → ℝ) (s : ℝ) (u₁ u₂ : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ :=
  stripDerivQ u₁ q p * (stripDerivP u₁ q p - laminarDerivProfile Ω s p) /
      (laminarDerivProfile Ω s p * stripDerivP u₁ q p) -
    stripDerivQ u₂ q p * (stripDerivP u₂ q p - laminarDerivProfile Ω s p) /
      (laminarDerivProfile Ω s p * stripDerivP u₂ q p)

/-- Pointwise evaluation of `waveDiffR1`. -/
@[simp, grind =] lemma waveDiffR1_apply (Ω : ℝ → ℝ) (s : ℝ) (u₁ u₂ : ℝ → ℝ → ℝ) (q p : ℝ) :
    waveDiffR1 Ω s u₁ u₂ q p =
      stripDerivQ u₁ q p * (stripDerivP u₁ q p - laminarDerivProfile Ω s p) /
          (laminarDerivProfile Ω s p * stripDerivP u₁ q p) -
        stripDerivQ u₂ q p * (stripDerivP u₂ q p - laminarDerivProfile Ω s p) /
          (laminarDerivProfile Ω s p * stripDerivP u₂ q p) := rfl

/-- Vertical divergence-form nonlinear flux difference $R_{2,d}(q, p)$ for $d = u_2 - u_1$. -/
noncomputable def waveDiffR2 (Ω : ℝ → ℝ) (s : ℝ) (u₁ u₂ : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ :=
  djQuadFlux Ω s p (stripDerivQ u₁ q p) (stripDerivP u₁ q p - laminarDerivProfile Ω s p) -
    djQuadFlux Ω s p (stripDerivQ u₂ q p) (stripDerivP u₂ q p - laminarDerivProfile Ω s p)

/-- Pointwise evaluation of `waveDiffR2`. -/
@[simp, grind =] lemma waveDiffR2_apply (Ω : ℝ → ℝ) (s : ℝ) (u₁ u₂ : ℝ → ℝ → ℝ) (q p : ℝ) :
    waveDiffR2 Ω s u₁ u₂ q p =
      djQuadFlux Ω s p (stripDerivQ u₁ q p) (stripDerivP u₁ q p - laminarDerivProfile Ω s p) -
        djQuadFlux Ω s p (stripDerivQ u₂ q p) (stripDerivP u₂ q p - laminarDerivProfile Ω s p) :=
  rfl

private lemma uncurry_diff_cont_of_eq {F : ℝ → ℝ → ℝ} {G : ℝ × ℝ → ℝ}
    (h : ∀ q p, F q p = G (q, p)) (hG : ContinuousOn G closedUnitStrip) :
    ContinuousOn (Function.uncurry F) closedUnitStrip :=
  hG.congr fun ⟨q, p⟩ _ ↦ h q p

/-- Linearity of strip derivatives, center amplitude, and transverse projection for the difference
$d = u_2 - u_1$ of two Dubreil--Jacotin height solutions, together with continuity of
`waveDiffTransverseEnergy`. -/
theorem diff_strip_linear_identities {γ : ℝ} {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₁)
    (hu₂ : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₂) :
    let Ω := vorticityPrimitive ω
    let d : ℝ → ℝ → ℝ := fun q p ↦ u₂ q p - u₁ q p
    ContDiffOn ℝ 2 (Function.uncurry d) closedUnitStrip ∧
    (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, stripDerivQ d q p = stripDerivQ u₂ q p - stripDerivQ u₁ q p) ∧
    (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, stripDerivP d q p = stripDerivP u₂ q p - stripDerivP u₁ q p) ∧
    (∀ q : ℝ, centerAmp Ω s d q = waveAmp Ω s u₂ q - waveAmp Ω s u₁ q) ∧
    (∀ q : ℝ, centerAmp Ω s (stripDerivQ d) q =
      centerAmp Ω s (stripDerivQ u₂) q - centerAmp Ω s (stripDerivQ u₁) q) ∧
    (∀ q : ℝ, ∀ p : ℝ, transversePart Ω s d q p =
      transversePart Ω s (fun x p' ↦ u₂ x p' - laminarHeightProfile Ω s p') q p -
      transversePart Ω s (fun x p' ↦ u₁ x p' - laminarHeightProfile Ω s p') q p) ∧
    Continuous (waveDiffTransverseEnergy Ω s u₁ u₂) := by
  intro Ω d
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hcψ := continuousOn_criticalMode hΩ hs
  have hcH := continuousOn_laminarHeightProfile hΩ hs
  have hHp_ne : ∀ p ∈ Icc (0 : ℝ) 1, laminarDerivProfile Ω s p ≠ 0 :=
    fun _ hp ↦ (laminarDerivProfile_pos (hs.radicand_pos hp)).ne'
  have hcd₁ := hu₁.memStripC2Holder.contDiffOn
  have hcd₂ := hu₂.memStripC2Holder.contDiffOn
  have hcd_d : ContDiffOn ℝ 2 (Function.uncurry d) closedUnitStrip := hcd₂.sub hcd₁
  have hcd1₁ := hcd₁.of_le one_le_two
  have hcd1₂ := hcd₂.of_le one_le_two
  have hcd1_d := hcd_d.of_le one_le_two
  have hdQ : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      stripDerivQ d q p = stripDerivQ u₂ q p - stripDerivQ u₁ q p := fun q p hp ↦ by
    have h1 := hasDerivAt_stripDerivQ_of_contDiffOn_one hcd1₁ (q := q) hp
    have h2 := hasDerivAt_stripDerivQ_of_contDiffOn_one hcd1₂ (q := q) hp
    have hd := hasDerivAt_stripDerivQ_of_contDiffOn_one hcd1_d (q := q) hp
    rw [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hcd1₁ hp] at h1
    rw [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hcd1₂ hp] at h2
    rw [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hcd1_d hp] at hd
    exact hd.unique (h2.sub h1)
  have hdP : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      stripDerivP d q p = stripDerivP u₂ q p - stripDerivP u₁ q p := fun q p hp ↦ by
    have h1 := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hcd1₁ (q := q) hp
    have h2 := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hcd1₂ (q := q) hp
    rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hcd1₁ hp] at h1
    rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hcd1₂ hp] at h2
    rw [stripDerivP_apply]
    exact (h2.sub h1).derivWithin (uniqueDiffOn_Icc zero_lt_one p hp)
  have hAd : ∀ q : ℝ, centerAmp Ω s d q = waveAmp Ω s u₂ q - waveAmp Ω s u₁ q := fun q ↦ by
    obtain ⟨hcu₁, _, _⟩ := hu₁.continuousOn_slice_jet q
    obtain ⟨hcu₂, _, _⟩ := hu₂.continuousOn_slice_jet q
    have i₁ : IntervalIntegrable (fun p ↦ (u₁ q p - laminarHeightProfile Ω s p) *
        criticalMode Ω s p / laminarDerivProfile Ω s p) volume 0 1 :=
      (((hcu₁.sub hcH).mul hcψ).div hcHp hHp_ne).intervalIntegrable_of_Icc zero_le_one
    have i₂ : IntervalIntegrable (fun p ↦ (u₂ q p - laminarHeightProfile Ω s p) *
        criticalMode Ω s p / laminarDerivProfile Ω s p) volume 0 1 :=
      (((hcu₂.sub hcH).mul hcψ).div hcHp hHp_ne).intervalIntegrable_of_Icc zero_le_one
    simp only [centerAmp_apply, waveAmp_apply]
    rw [← mul_sub, ← integral_sub i₂ i₁]
    congr 1; refine integral_congr fun p _ ↦ ?_; dsimp only [d]; ring
  have hAqd : ∀ q : ℝ, centerAmp Ω s (stripDerivQ d) q =
      centerAmp Ω s (stripDerivQ u₂) q - centerAmp Ω s (stripDerivQ u₁) q := fun q ↦ by
    obtain ⟨_, hcQ₁, _⟩ := hu₁.continuousOn_slice_jet q
    obtain ⟨_, hcQ₂, _⟩ := hu₂.continuousOn_slice_jet q
    have i₁ : IntervalIntegrable (fun p ↦ stripDerivQ u₁ q p *
        criticalMode Ω s p / laminarDerivProfile Ω s p) volume 0 1 :=
      ((hcQ₁.mul hcψ).div hcHp hHp_ne).intervalIntegrable_of_Icc zero_le_one
    have i₂ : IntervalIntegrable (fun p ↦ stripDerivQ u₂ q p *
        criticalMode Ω s p / laminarDerivProfile Ω s p) volume 0 1 :=
      ((hcQ₂.mul hcψ).div hcHp hHp_ne).intervalIntegrable_of_Icc zero_le_one
    simp only [centerAmp_apply]
    rw [← mul_sub, ← integral_sub i₂ i₁]
    congr 1; refine integral_congr fun p hp ↦ ?_
    rw [uIcc_of_le zero_le_one] at hp
    rw [hdQ q p hp]; ring
  have hvd : ∀ q p : ℝ, transversePart Ω s d q p =
      transversePart Ω s (fun x p' ↦ u₂ x p' - laminarHeightProfile Ω s p') q p -
      transversePart Ω s (fun x p' ↦ u₁ x p' - laminarHeightProfile Ω s p') q p := fun q p ↦ by
    simp only [transversePart_apply, hAd q, waveAmp_apply]; dsimp only [d]; ring
  have hEv_cont : Continuous (waveDiffTransverseEnergy Ω s u₁ u₂) := by
    obtain ⟨_, _, _, _, hA₁_c, hAq₁_c, _, _, _, _⟩ := single_wave_derivs_and_cont hω hs hu₁
    obtain ⟨_, _, _, _, hA₂_c, hAq₂_c, _, _, _, _⟩ := single_wave_derivs_and_cont hω hs hu₂
    have hcQ₁ := continuousOn_stripDerivQ_of_contDiffOn_one hcd1₁
    have hcQ₂ := continuousOn_stripDerivQ_of_contDiffOn_one hcd1₂
    have hcP₁ := continuousOn_stripDerivP_of_contDiffOn_one hcd1₁
    have hcP₂ := continuousOn_stripDerivP_of_contDiffOn_one hcd1₂
    have hcHp_s : ContinuousOn (fun z : ℝ × ℝ ↦ laminarDerivProfile Ω s z.2) closedUnitStrip :=
      hcHp.comp continuousOn_snd fun _ hz ↦ mem_closedUnitStrip_iff.mp hz
    have hcψ_s : ContinuousOn (fun z : ℝ × ℝ ↦ criticalMode Ω s z.2) closedUnitStrip :=
      hcψ.comp continuousOn_snd fun _ hz ↦ mem_closedUnitStrip_iff.mp hz
    have hHp_ne_s : ∀ z ∈ closedUnitStrip, laminarDerivProfile Ω s z.2 ≠ 0 :=
      fun z hz ↦ hHp_ne _ (mem_closedUnitStrip_iff.mp hz)
    have hAd_c : Continuous (fun q ↦ waveAmp Ω s u₂ q - waveAmp Ω s u₁ q) := hA₂_c.sub hA₁_c
    have hAqd_c : Continuous (fun q ↦
        centerAmp Ω s (stripDerivQ u₂) q - centerAmp Ω s (stripDerivQ u₁) q) :=
      hAq₂_c.sub hAq₁_c
    have hv_s : ContinuousOn (fun z : ℝ × ℝ ↦
        (u₂ z.1 z.2 - u₁ z.1 z.2) -
          (waveAmp Ω s u₂ z.1 - waveAmp Ω s u₁ z.1) * criticalMode Ω s z.2) closedUnitStrip :=
      hcd1_d.continuousOn.sub ((hAd_c.comp continuous_fst).continuousOn.mul hcψ_s)
    have hvq_s : ContinuousOn (fun z : ℝ × ℝ ↦
        (stripDerivQ u₂ z.1 z.2 - stripDerivQ u₁ z.1 z.2) -
          (centerAmp Ω s (stripDerivQ u₂) z.1 - centerAmp Ω s (stripDerivQ u₁) z.1) *
            criticalMode Ω s z.2) closedUnitStrip :=
      (hcQ₂.sub hcQ₁).sub ((hAqd_c.comp continuous_fst).continuousOn.mul hcψ_s)
    have hvp_s : ContinuousOn (fun z : ℝ × ℝ ↦
        (stripDerivP u₂ z.1 z.2 - stripDerivP u₁ z.1 z.2) -
          (waveAmp Ω s u₂ z.1 - waveAmp Ω s u₁ z.1) *
            ((laminarDerivProfile Ω s z.2) ^ 3 / laminarDispersionIntegral Ω s))
        closedUnitStrip :=
      (hcP₂.sub hcP₁).sub ((hAd_c.comp continuous_fst).continuousOn.mul
        ((hcHp_s.pow 3).div_const _))
    rw [waveDiffTransverseEnergy_def]
    exact continuous_strip_integral (uncurry_diff_cont_of_eq (fun _ _ ↦ rfl)
      ((((hv_s.pow 2).div hcHp_s hHp_ne_s).add ((hvq_s.pow 2).div hcHp_s hHp_ne_s)).add
        ((hvp_s.pow 2).div (hcHp_s.pow 3) fun z hz ↦ pow_ne_zero 3 (hHp_ne_s z hz))))
  exact ⟨hcd_d, hdQ, hdP, hAd, hAqd, hvd, hEv_cont⟩

/-- Slicewise nonnegativity, top trace bound, and $L^2$/$L^1$ transverse derivative control for
`waveDiffTransverseEnergy`. -/
theorem diff_slice_Ev_bounds {γ : ℝ} {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {s mH MH : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) (hmH : 0 < mH) (hMH : mH ≤ MH)
    (hHp_b : ∀ p ∈ Icc (0 : ℝ) 1,
      mH ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
        laminarDerivProfile (vorticityPrimitive ω) s p ≤ MH)
    {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₁)
    (hu₂ : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₂)
    (q : ℝ) :
    let Ω := vorticityPrimitive ω
    let d : ℝ → ℝ → ℝ := fun x p ↦ u₂ x p - u₁ x p
    let Ad := waveAmp Ω s u₂ q - waveAmp Ω s u₁ q
    let Aqd := centerAmp Ω s (stripDerivQ u₂) q - centerAmp Ω s (stripDerivQ u₁) q
    let vq : ℝ → ℝ := fun p ↦ (stripDerivQ u₂ q p - stripDerivQ u₁ q p) - Aqd * criticalMode Ω s p
    let vp : ℝ → ℝ := fun p ↦ (stripDerivP u₂ q p - stripDerivP u₁ q p) -
      Ad * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)
    let Ev := waveDiffTransverseEnergy Ω s u₁ u₂ q
    0 ≤ Ev ∧
    (d q 1 - Ad * criticalMode Ω s 1) ^ 2 ≤ MH ^ 3 * Ev ∧
    (∫ p in (0 : ℝ)..1, vq p ^ 2) ≤ MH * Ev ∧
    (∫ p in (0 : ℝ)..1, vp p ^ 2) ≤ MH ^ 3 * Ev ∧
    (∫ p in (0 : ℝ)..1, |vq p|) ≤ Real.sqrt MH * Real.sqrt Ev ∧
    (∫ p in (0 : ℝ)..1, |vp p|) ≤ Real.sqrt (MH ^ 3) * Real.sqrt Ev := by
  intro Ω d Ad Aqd vq vp Ev
  have hMH_pos : 0 < MH := hmH.trans_le hMH
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hcψ := continuousOn_criticalMode hΩ hs
  have hHp_pos : ∀ p ∈ Icc (0 : ℝ) 1, 0 < laminarDerivProfile Ω s p :=
    fun p hp ↦ hmH.trans_le (hHp_b p hp).1
  have hHp_ne : ∀ p ∈ Icc (0 : ℝ) 1, laminarDerivProfile Ω s p ≠ 0 :=
    fun p hp ↦ (hHp_pos p hp).ne'
  obtain ⟨hcu₁, hcQ₁, hcP₁⟩ := hu₁.continuousOn_slice_jet q
  obtain ⟨hcu₂, hcQ₂, hcP₂⟩ := hu₂.continuousOn_slice_jet q
  set v : ℝ → ℝ := fun p ↦ d q p - Ad * criticalMode Ω s p
  have hcv : ContinuousOn v (Icc (0 : ℝ) 1) :=
    (hcu₂.sub hcu₁).sub (continuousOn_const.mul hcψ)
  have hcvq : ContinuousOn vq (Icc (0 : ℝ) 1) :=
    (hcQ₂.sub hcQ₁).sub (continuousOn_const.mul hcψ)
  have hcvp : ContinuousOn vp (Icc (0 : ℝ) 1) :=
    (hcP₂.sub hcP₁).sub (continuousOn_const.mul ((hcHp.pow 3).div_const _))
  have hEv_c : ContinuousOn (fun p ↦ v p ^ 2 / laminarDerivProfile Ω s p +
      vq p ^ 2 / laminarDerivProfile Ω s p + vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3)
      (Icc (0 : ℝ) 1) :=
    (((hcv.pow 2).div hcHp hHp_ne).add ((hcvq.pow 2).div hcHp hHp_ne)).add
      ((hcvp.pow 2).div (hcHp.pow 3) fun _ hp ↦ pow_ne_zero 3 (hHp_ne _ hp))
  have hEv_nn : 0 ≤ Ev := integral_nonneg zero_le_one fun p hp ↦ by
    have := hHp_pos p hp; positivity
  have hvq_l2 : (∫ p in (0 : ℝ)..1, vq p ^ 2) ≤ MH * Ev := by
    rw [show Ev = ∫ p in (0 : ℝ)..1, (v p ^ 2 / laminarDerivProfile Ω s p +
        vq p ^ 2 / laminarDerivProfile Ω s p + vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) from rfl,
      ← intervalIntegral.integral_const_mul]
    refine integral_mono_on zero_le_one ((hcvq.pow 2).intervalIntegrable_of_Icc zero_le_one)
      ((continuousOn_const.mul hEv_c).intervalIntegrable_of_Icc zero_le_one) fun p hp ↦ ?_
    have hp_pos := hHp_pos p hp
    have hrat : 1 ≤ MH / laminarDerivProfile Ω s p := (one_le_div hp_pos).mpr (hHp_b p hp).2
    have h1 := mul_le_mul_of_nonneg_left hrat (sq_nonneg (vq p))
    have hnn : 0 ≤ v p ^ 2 / laminarDerivProfile Ω s p +
        vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3 := by positivity
    have h2 := mul_le_mul_of_nonneg_left hnn hMH_pos.le
    have hr : vq p ^ 2 * (MH / laminarDerivProfile Ω s p) =
        MH * (vq p ^ 2 / laminarDerivProfile Ω s p) := by ring
    linarith only [h1, h2, hr]
  have hvp_l2 : (∫ p in (0 : ℝ)..1, vp p ^ 2) ≤ MH ^ 3 * Ev := by
    rw [show Ev = ∫ p in (0 : ℝ)..1, (v p ^ 2 / laminarDerivProfile Ω s p +
        vq p ^ 2 / laminarDerivProfile Ω s p + vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) from rfl,
      ← intervalIntegral.integral_const_mul]
    refine integral_mono_on zero_le_one ((hcvp.pow 2).intervalIntegrable_of_Icc zero_le_one)
      ((continuousOn_const.mul hEv_c).intervalIntegrable_of_Icc zero_le_one) fun p hp ↦ ?_
    have hp_pos := hHp_pos p hp
    have hrat : 1 ≤ MH ^ 3 / (laminarDerivProfile Ω s p) ^ 3 :=
      (one_le_div (pow_pos hp_pos 3)).mpr (pow_le_pow_left₀ hp_pos.le (hHp_b p hp).2 3)
    have h1 := mul_le_mul_of_nonneg_left hrat (sq_nonneg (vp p))
    have hnn : 0 ≤ v p ^ 2 / laminarDerivProfile Ω s p +
        vq p ^ 2 / laminarDerivProfile Ω s p := by positivity
    have h2 := mul_le_mul_of_nonneg_left hnn (pow_nonneg hMH_pos.le 3)
    have hr : vp p ^ 2 * (MH ^ 3 / (laminarDerivProfile Ω s p) ^ 3) =
        MH ^ 3 * (vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) := by ring
    linarith only [h1, h2, hr]
  have hv1_sq : v 1 ^ 2 ≤ MH ^ 3 * Ev := by
    have hcd1₁ := hu₁.memStripC2Holder.contDiffOn.of_le one_le_two
    have hcd1₂ := hu₂.memStripC2Holder.contDiffOn.of_le one_le_two
    have hdv : ∀ p ∈ Icc (0 : ℝ) 1, HasDerivWithinAt v (vp p) (Icc (0 : ℝ) 1) p := fun p hp ↦ by
      have h1 := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hcd1₁ (q := q) hp
      have h2 := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hcd1₂ (q := q) hp
      rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hcd1₁ hp] at h1
      rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hcd1₂ hp] at h2
      exact (h2.sub h1).sub ((hasDerivWithinAt_criticalMode hΩ hs hp).const_mul Ad)
    have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc zero_le_one hdv hcvp
    have hv0 : v 0 = 0 := by
      simp only [v, d, hu₁.bot_zero q, hu₂.bot_zero q, criticalMode_zero, sub_self, mul_zero]
    have hv1_eq : v 1 = ∫ p in (0 : ℝ)..1, (1 : ℝ) * vp p := by
      simp only [one_mul]; linarith only [hftc, hv0]
    have hcs := interval_cauchy_schwarz (continuousOn_const (c := (1 : ℝ))) hcvp
    rw [← hv1_eq] at hcs
    simp only [one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hcs
    exact hcs.trans hvp_l2
  have hvq_l1 : (∫ p in (0 : ℝ)..1, |vq p|) ≤ Real.sqrt MH * Real.sqrt Ev := by
    have hcs := abs_interval_mul_le_sqrt (continuousOn_const (c := (1 : ℝ))) hcvq.abs
    simp only [one_mul, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      Real.sqrt_one, sq_abs] at hcs
    rw [abs_of_nonneg (integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _)] at hcs
    exact hcs.trans ((Real.sqrt_le_sqrt hvq_l2).trans_eq (Real.sqrt_mul hMH_pos.le Ev))
  have hvp_l1 : (∫ p in (0 : ℝ)..1, |vp p|) ≤ Real.sqrt (MH ^ 3) * Real.sqrt Ev := by
    have hcs := abs_interval_mul_le_sqrt (continuousOn_const (c := (1 : ℝ))) hcvp.abs
    simp only [one_mul, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      Real.sqrt_one, sq_abs] at hcs
    rw [abs_of_nonneg (integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _)] at hcs
    exact hcs.trans ((Real.sqrt_le_sqrt hvp_l2).trans_eq
      (Real.sqrt_mul (pow_nonneg hMH_pos.le 3) Ev))
  exact ⟨hEv_nn, hv1_sq, hvq_l2, hvp_l2, hvq_l1, hvp_l1⟩

/-! ### Algebraic difference factorizations -/

/-- Exact factorization of the horizontal flux remainder difference
$-a_2 b_2 / (H h_2) - (-a_1 b_1 / (H h_1))$. -/
lemma diff_R1_identity {H a₁ a₂ b₁ b₂ : ℝ} (hH : H ≠ 0)
    (hh₁ : H + b₁ ≠ 0) (hh₂ : H + b₂ ≠ 0) :
    -(a₂ * b₂ / (H * (H + b₂))) - (-(a₁ * b₁ / (H * (H + b₁)))) =
      -((a₂ - a₁) * b₂ / (H * (H + b₂)) + a₁ * (b₂ - b₁) / ((H + b₁) * (H + b₂))) := by
  field_simp [hH, hh₁, hh₂]; ring

/-- Exact factorization of the cubic vertical flux difference $\psi_3(b_2) - \psi_3(b_1)$. -/
private lemma diff_psi3_bound {mH MH H b₁ b₂ : ℝ} (hmH : 0 < mH) (hMH : mH ≤ MH)
    (hH_lo : mH ≤ H) (hH_hi : H ≤ MH) (hb₁ : |b₁| ≤ 1) (hb₂ : |b₂| ≤ 1)
    (hh₁ : mH / 2 ≤ H + b₁) (hh₂ : mH / 2 ≤ H + b₂) :
    |-(b₂ ^ 3 * (4 * H + 3 * b₂) / (2 * (H + b₂) ^ 2 * H ^ 4)) -
      (-(b₁ ^ 3 * (4 * H + 3 * b₁) / (2 * (H + b₁) ^ 2 * H ^ 4)))| ≤
      (8 / mH ^ 8) * (8 * MH ^ 3 + 14 * MH ^ 2 + 16 * MH + 6) *
        (b₁ ^ 2 + b₂ ^ 2) * |b₂ - b₁| := by
  have hH_pos : 0 < H := hmH.trans_le hH_lo
  have hh₁_pos : 0 < H + b₁ := by linarith only [hmH, hh₁]
  have hh₂_pos : 0 < H + b₂ := by linarith only [hmH, hh₂]
  have hMH_pos : 0 < MH := hmH.trans_le hMH
  let N₃ : ℝ := 4 * H ^ 3 * (b₂ ^ 2 + b₂ * b₁ + b₁ ^ 2) +
    3 * H ^ 2 * (b₂ + b₁) * (b₂ ^ 2 + b₁ ^ 2) +
    8 * H ^ 2 * b₁ * b₂ * (b₂ + b₁) +
    6 * H * b₁ * b₂ * (b₂ ^ 2 + b₂ * b₁ + b₁ ^ 2) +
    4 * H * b₁ ^ 2 * b₂ ^ 2 + 3 * b₁ ^ 2 * b₂ ^ 2 * (b₂ + b₁)
  have hid : -(b₂ ^ 3 * (4 * H + 3 * b₂) / (2 * (H + b₂) ^ 2 * H ^ 4)) -
      (-(b₁ ^ 3 * (4 * H + 3 * b₁) / (2 * (H + b₁) ^ 2 * H ^ 4))) =
      -((b₂ - b₁) * N₃ / (2 * H ^ 4 * (H + b₁) ^ 2 * (H + b₂) ^ 2)) := by
    dsimp only [N₃]; field_simp [hH_pos.ne', hh₁_pos.ne', hh₂_pos.ne']; ring
  rw [hid, abs_neg, abs_div, abs_mul,
    abs_of_pos (show 0 < 2 * H ^ 4 * (H + b₁) ^ 2 * (H + b₂) ^ 2 by positivity)]
  have hb12 : |b₁ * b₂| ≤ (b₁ ^ 2 + b₂ ^ 2) / 2 := by
    have h0 : 0 ≤ (|b₁| - |b₂|) ^ 2 := sq_nonneg _
    rw [abs_mul]; nlinarith only [h0, sq_abs b₁, sq_abs b₂]
  have hb1_2 : b₁ ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hb₁ 2).trans_eq (one_pow 2)
  have hb2_2 : b₂ ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hb₂ 2).trans_eq (one_pow 2)
  have hsum : |b₂ + b₁| ≤ 2 := (abs_add_le _ _).trans (by linarith only [hb₁, hb₂])
  have hq : |b₂ ^ 2 + b₂ * b₁ + b₁ ^ 2| ≤ 2 * (b₁ ^ 2 + b₂ ^ 2) := by
    have h1 := abs_add_le (b₂ ^ 2 + b₂ * b₁) (b₁ ^ 2)
    have h2 := abs_add_le (b₂ ^ 2) (b₂ * b₁)
    rw [abs_of_nonneg (sq_nonneg b₁)] at h1
    rw [abs_of_nonneg (sq_nonneg b₂)] at h2
    have h3 : |b₂ * b₁| = |b₁ * b₂| := by rw [mul_comm]
    linarith only [h1, h2, h3, hb12, sq_nonneg b₁, sq_nonneg b₂]
  have hH2 : H ^ 2 ≤ MH ^ 2 := pow_le_pow_left₀ hH_pos.le hH_hi 2
  have hH3 : H ^ 3 ≤ MH ^ 3 := pow_le_pow_left₀ hH_pos.le hH_hi 3
  have hS_nn : 0 ≤ b₁ ^ 2 + b₂ ^ 2 := by positivity
  have ht1 : |4 * H ^ 3 * (b₂ ^ 2 + b₂ * b₁ + b₁ ^ 2)| ≤ 8 * MH ^ 3 * (b₁ ^ 2 + b₂ ^ 2) := by
    rw [abs_mul, abs_of_pos (show 0 < 4 * H ^ 3 by positivity)]
    have := mul_le_mul (mul_le_mul_of_nonneg_left hH3 (by norm_num : (0 : ℝ) ≤ 4)) hq
      (abs_nonneg _) (by positivity)
    linarith only [this]
  have ht2 : |3 * H ^ 2 * (b₂ + b₁) * (b₂ ^ 2 + b₁ ^ 2)| ≤ 6 * MH ^ 2 * (b₁ ^ 2 + b₂ ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_pos (show 0 < 3 * H ^ 2 by positivity),
      abs_of_nonneg (show 0 ≤ b₂ ^ 2 + b₁ ^ 2 by positivity)]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hH2 (by norm_num : (0 : ℝ) ≤ 3)) hsum
      (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ b₂ ^ 2 + b₁ ^ 2 by positivity)
    linarith only [h2]
  have ht3 : |8 * H ^ 2 * b₁ * b₂ * (b₂ + b₁)| ≤ 8 * MH ^ 2 * (b₁ ^ 2 + b₂ ^ 2) := by
    have heq : 8 * H ^ 2 * b₁ * b₂ * (b₂ + b₁) = (8 * H ^ 2) * (b₁ * b₂) * (b₂ + b₁) := by ring
    rw [heq, abs_mul, abs_mul, abs_of_pos (show 0 < 8 * H ^ 2 by positivity)]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hH2 (by norm_num : (0 : ℝ) ≤ 8)) hb12
      (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul h1 hsum (abs_nonneg _) (by positivity)
    linarith only [h2]
  have ht4 : |6 * H * b₁ * b₂ * (b₂ ^ 2 + b₂ * b₁ + b₁ ^ 2)| ≤ 12 * MH * (b₁ ^ 2 + b₂ ^ 2) := by
    have heq : 6 * H * b₁ * b₂ * (b₂ ^ 2 + b₂ * b₁ + b₁ ^ 2) =
        (6 * H) * (b₁ * b₂) * (b₂ ^ 2 + b₂ * b₁ + b₁ ^ 2) := by ring
    rw [heq, abs_mul, abs_mul, abs_of_pos (show 0 < 6 * H by positivity)]
    have h12_1 : |b₁ * b₂| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_mul hb₁ hb₂ (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hH_hi (by norm_num : (0 : ℝ) ≤ 6)) h12_1
      (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul h1 hq (abs_nonneg _) (by positivity)
    linarith only [h2]
  have ht5 : |4 * H * b₁ ^ 2 * b₂ ^ 2| ≤ 4 * MH * (b₁ ^ 2 + b₂ ^ 2) := by
    have heq : 4 * H * b₁ ^ 2 * b₂ ^ 2 = (4 * H) * (b₁ ^ 2 * b₂ ^ 2) := by ring
    rw [heq, abs_mul, abs_of_pos (show 0 < 4 * H by positivity),
      abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hprod : b₁ ^ 2 * b₂ ^ 2 ≤ b₁ ^ 2 + b₂ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hb2_2 (sq_nonneg b₁)
      linarith only [this, sq_nonneg b₂]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hH_hi (by norm_num : (0 : ℝ) ≤ 4)) hprod
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
    linarith only [h1]
  have ht6 : |3 * b₁ ^ 2 * b₂ ^ 2 * (b₂ + b₁)| ≤ 6 * (b₁ ^ 2 + b₂ ^ 2) := by
    have heq : 3 * b₁ ^ 2 * b₂ ^ 2 * (b₂ + b₁) = (3 * (b₁ ^ 2 * b₂ ^ 2)) * (b₂ + b₁) := by ring
    rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * (b₁ ^ 2 * b₂ ^ 2))]
    have hprod : b₁ ^ 2 * b₂ ^ 2 ≤ b₁ ^ 2 + b₂ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hb2_2 (sq_nonneg b₁)
      linarith only [this, sq_nonneg b₂]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 3)) hsum
      (abs_nonneg _) (by positivity)
    linarith only [h1]
  have hN3 : |N₃| ≤ (8 * MH ^ 3 + 14 * MH ^ 2 + 16 * MH + 6) * (b₁ ^ 2 + b₂ ^ 2) := by
    dsimp only [N₃]
    have h1 := abs_add_le (4 * H ^ 3 * (b₂ ^ 2 + b₂ * b₁ + b₁ ^ 2) +
      3 * H ^ 2 * (b₂ + b₁) * (b₂ ^ 2 + b₁ ^ 2) + 8 * H ^ 2 * b₁ * b₂ * (b₂ + b₁) +
      6 * H * b₁ * b₂ * (b₂ ^ 2 + b₂ * b₁ + b₁ ^ 2) + 4 * H * b₁ ^ 2 * b₂ ^ 2)
      (3 * b₁ ^ 2 * b₂ ^ 2 * (b₂ + b₁))
    have h2 := abs_add_le (4 * H ^ 3 * (b₂ ^ 2 + b₂ * b₁ + b₁ ^ 2) +
      3 * H ^ 2 * (b₂ + b₁) * (b₂ ^ 2 + b₁ ^ 2) + 8 * H ^ 2 * b₁ * b₂ * (b₂ + b₁) +
      6 * H * b₁ * b₂ * (b₂ ^ 2 + b₂ * b₁ + b₁ ^ 2)) (4 * H * b₁ ^ 2 * b₂ ^ 2)
    have h3 := abs_add_le (4 * H ^ 3 * (b₂ ^ 2 + b₂ * b₁ + b₁ ^ 2) +
      3 * H ^ 2 * (b₂ + b₁) * (b₂ ^ 2 + b₁ ^ 2) + 8 * H ^ 2 * b₁ * b₂ * (b₂ + b₁))
      (6 * H * b₁ * b₂ * (b₂ ^ 2 + b₂ * b₁ + b₁ ^ 2))
    have h4 := abs_add_le (4 * H ^ 3 * (b₂ ^ 2 + b₂ * b₁ + b₁ ^ 2) +
      3 * H ^ 2 * (b₂ + b₁) * (b₂ ^ 2 + b₁ ^ 2)) (8 * H ^ 2 * b₁ * b₂ * (b₂ + b₁))
    have h5 := abs_add_le (4 * H ^ 3 * (b₂ ^ 2 + b₂ * b₁ + b₁ ^ 2))
      (3 * H ^ 2 * (b₂ + b₁) * (b₂ ^ 2 + b₁ ^ 2))
    linarith only [h1, h2, h3, h4, h5, ht1, ht2, ht3, ht4, ht5, ht6]
  have hden : mH ^ 8 / 8 ≤ 2 * H ^ 4 * (H + b₁) ^ 2 * (H + b₂) ^ 2 := by
    have hd1 : mH ^ 4 ≤ H ^ 4 := pow_le_pow_left₀ hmH.le hH_lo 4
    have hd2 : (mH / 2) ^ 2 ≤ (H + b₁) ^ 2 := pow_le_pow_left₀ (by positivity) hh₁ 2
    have hd3 : (mH / 2) ^ 2 ≤ (H + b₂) ^ 2 := pow_le_pow_left₀ (by positivity) hh₂ 2
    have h12 := mul_le_mul (mul_le_mul_of_nonneg_left hd1 zero_le_two) hd2
      (by positivity) (by positivity)
    have h123 := mul_le_mul h12 hd3 (by positivity) (by positivity)
    have heq : 2 * mH ^ 4 * (mH / 2) ^ 2 * (mH / 2) ^ 2 = mH ^ 8 / 8 := by ring
    linarith only [h123, heq]
  have hnum := mul_le_mul_of_nonneg_left hN3 (abs_nonneg (b₂ - b₁))
  have hdiv := div_le_div₀ (by positivity) hnum (show 0 < mH ^ 8 / 8 by positivity) hden
  have hrew : |b₂ - b₁| * ((8 * MH ^ 3 + 14 * MH ^ 2 + 16 * MH + 6) * (b₁ ^ 2 + b₂ ^ 2)) /
      (mH ^ 8 / 8) =
      (8 / mH ^ 8) * (8 * MH ^ 3 + 14 * MH ^ 2 + 16 * MH + 6) * (b₁ ^ 2 + b₂ ^ 2) * |b₂ - b₁| := by
    field_simp [hmH.ne']
  linarith only [hdiv, hrew]

/-- Pointwise decomposition and bound for the `djQuadFlux` difference
$Q_s(p, a_2, b_2) - Q_s(p, a_1, b_1)$, both in raw form and after subtracting the leading
quadratic $A$-mode term $\frac{3}{2}(A_2^2 - A_1^2) H_p^2 / I^2$. -/
lemma diff_djQuadFlux_bounds {Ω : ℝ → ℝ} {s p mH MH a₁ a₂ b₁ b₂ A₁ A₂ vp₁ vp₂ : ℝ}
    (hmH : 0 < mH) (hMH : mH ≤ MH) (hI_lo : (1 / 2 : ℝ) ≤ laminarDispersionIntegral Ω s)
    (hH_lo : mH ≤ laminarDerivProfile Ω s p) (hH_hi : laminarDerivProfile Ω s p ≤ MH)
    (hb₁ : |b₁| ≤ 1) (hb₂ : |b₂| ≤ 1)
    (hh₁ : mH / 2 ≤ laminarDerivProfile Ω s p + b₁)
    (hh₂ : mH / 2 ≤ laminarDerivProfile Ω s p + b₂)
    (hh₁_hi : laminarDerivProfile Ω s p + b₁ ≤ MH + mH / 2)
    (hh₂_hi : laminarDerivProfile Ω s p + b₂ ≤ MH + mH / 2)
    (hvp₁ : vp₁ = b₁ - A₁ * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s))
    (hvp₂ : vp₂ = b₂ - A₂ * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) :
    let H := laminarDerivProfile Ω s p
    let I := laminarDispersionIntegral Ω s
    let c3 : ℝ := (8 / mH ^ 8) * (8 * MH ^ 3 + 14 * MH ^ 2 + 16 * MH + 6)
    let cQ : ℝ := max (2 / mH ^ 2)
      (max (8 * (2 * MH + mH) / mH ^ 4) (3 / (2 * mH ^ 4) + 2 * c3))
    |djQuadFlux Ω s p a₂ b₂ - djQuadFlux Ω s p a₁ b₁| ≤
      cQ * ((|a₁| + |a₂|) * |a₂ - a₁| + (a₁ ^ 2 + |b₁| + |b₂|) * |b₂ - b₁|) ∧
    |(djQuadFlux Ω s p a₂ b₂ - (3 / 2 : ℝ) * A₂ ^ 2 * (H ^ 2 / I ^ 2)) -
        (djQuadFlux Ω s p a₁ b₁ - (3 / 2 : ℝ) * A₁ ^ 2 * (H ^ 2 / I ^ 2))| ≤
      (2 / mH ^ 2) * (|a₁| + |a₂|) * |a₂ - a₁| +
      (8 * (2 * MH + mH) / mH ^ 4) * a₁ ^ 2 * |b₂ - b₁| +
      (6 / mH) * (|A₂ - A₁| * |vp₂| + |A₁| * |vp₂ - vp₁|) +
      (3 / (2 * mH ^ 4)) * (|vp₁| + |vp₂|) * |vp₂ - vp₁| +
      c3 * (b₁ ^ 2 + b₂ ^ 2) * |b₂ - b₁| := by
  intro H I c3 cQ
  have hH_pos : 0 < H := hmH.trans_le hH_lo
  have hI_pos : 0 < I := by linarith only [hI_lo]
  have hh₁_pos : 0 < H + b₁ := by linarith only [hmH, hh₁]
  have hh₂_pos : 0 < H + b₂ := by linarith only [hmH, hh₂]
  have hMH_pos : 0 < MH := hmH.trans_le hMH
  have hsplit_a : a₂ ^ 2 / (2 * (H + b₂) ^ 2) - a₁ ^ 2 / (2 * (H + b₁) ^ 2) =
      (a₂ + a₁) * (a₂ - a₁) / (2 * (H + b₂) ^ 2) -
        a₁ ^ 2 * ((H + b₁) + (H + b₂)) * (b₂ - b₁) / (2 * (H + b₁) ^ 2 * (H + b₂) ^ 2) := by
    field_simp [hh₁_pos.ne', hh₂_pos.ne']; ring
  have hsplit_b : ∀ b : ℝ, H + b ≠ 0 →
      b ^ 2 * (3 * H + 2 * b) / (2 * (H + b) ^ 2 * H ^ 3) =
        (3 / 2 : ℝ) * (b ^ 2 / H ^ 4) - b ^ 3 * (4 * H + 3 * b) / (2 * (H + b) ^ 2 * H ^ 4) :=
    fun b hne ↦ by field_simp [hH_pos.ne', hne]; ring
  have ha1 : |(a₂ + a₁) * (a₂ - a₁) / (2 * (H + b₂) ^ 2)| ≤
      (2 / mH ^ 2) * (|a₁| + |a₂|) * |a₂ - a₁| := by
    rw [abs_div, abs_mul, abs_of_pos (show 0 < 2 * (H + b₂) ^ 2 by positivity)]
    have hden : mH ^ 2 / 2 ≤ 2 * (H + b₂) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hh₂ 2; linarith only [this]
    have hnum : |a₂ + a₁| * |a₂ - a₁| ≤ (|a₁| + |a₂|) * |a₂ - a₁| :=
      mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith only)) (abs_nonneg _)
    have hdiv := div_le_div₀ (by positivity) hnum (show 0 < mH ^ 2 / 2 by positivity) hden
    have hr : (|a₁| + |a₂|) * |a₂ - a₁| / (mH ^ 2 / 2) =
        (2 / mH ^ 2) * (|a₁| + |a₂|) * |a₂ - a₁| := by field_simp [hmH.ne']
    linarith only [hdiv, hr]
  have ha2 : |a₁ ^ 2 * ((H + b₁) + (H + b₂)) * (b₂ - b₁) /
        (2 * (H + b₁) ^ 2 * (H + b₂) ^ 2)| ≤
      (8 * (2 * MH + mH) / mH ^ 4) * a₁ ^ 2 * |b₂ - b₁| := by
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg a₁),
      abs_of_pos (show 0 < (H + b₁) + (H + b₂) by linarith only [hh₁_pos, hh₂_pos]),
      abs_of_pos (show 0 < 2 * (H + b₁) ^ 2 * (H + b₂) ^ 2 by positivity)]
    have hden : mH ^ 4 / 8 ≤ 2 * (H + b₁) ^ 2 * (H + b₂) ^ 2 := by
      have hd1 := pow_le_pow_left₀ (by positivity) hh₁ 2
      have hd2 := pow_le_pow_left₀ (by positivity) hh₂ 2
      have h12 := mul_le_mul (mul_le_mul_of_nonneg_left hd1 zero_le_two) hd2
        (by positivity) (by positivity)
      have heq : 2 * (mH / 2) ^ 2 * (mH / 2) ^ 2 = mH ^ 4 / 8 := by ring
      linarith only [h12, heq]
    have hnum : a₁ ^ 2 * ((H + b₁) + (H + b₂)) * |b₂ - b₁| ≤
        a₁ ^ 2 * (2 * MH + mH) * |b₂ - b₁| :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hh₁_hi, hh₂_hi]) (sq_nonneg a₁))
        (abs_nonneg _)
    have hdiv := div_le_div₀ (by positivity) hnum (show 0 < mH ^ 4 / 8 by positivity) hden
    have hr : a₁ ^ 2 * (2 * MH + mH) * |b₂ - b₁| / (mH ^ 4 / 8) =
        (8 * (2 * MH + mH) / mH ^ 4) * a₁ ^ 2 * |b₂ - b₁| := by field_simp [hmH.ne']
    linarith only [hdiv, hr]
  have hpsi3 := diff_psi3_bound hmH hMH hH_lo hH_hi hb₁ hb₂ hh₁ hh₂
  have hdiff_eq : djQuadFlux Ω s p a₂ b₂ - djQuadFlux Ω s p a₁ b₁ =
      (a₂ ^ 2 / (2 * (H + b₂) ^ 2) - a₁ ^ 2 / (2 * (H + b₁) ^ 2)) +
      (3 / 2 : ℝ) * (b₂ ^ 2 / H ^ 4 - b₁ ^ 2 / H ^ 4) +
      (-(b₂ ^ 3 * (4 * H + 3 * b₂) / (2 * (H + b₂) ^ 2 * H ^ 4)) -
        (-(b₁ ^ 3 * (4 * H + 3 * b₁) / (2 * (H + b₁) ^ 2 * H ^ 4)))) := by
    simp only [djQuadFlux_apply]
    rw [hsplit_b b₂ hh₂_pos.ne', hsplit_b b₁ hh₁_pos.ne']; ring
  constructor
  · have hquad_b : |(3 / 2 : ℝ) * (b₂ ^ 2 / H ^ 4 - b₁ ^ 2 / H ^ 4)| ≤
        (3 / (2 * mH ^ 4)) * (|b₁| + |b₂|) * |b₂ - b₁| := by
      have heq : (3 / 2 : ℝ) * (b₂ ^ 2 / H ^ 4 - b₁ ^ 2 / H ^ 4) =
          3 * ((b₂ + b₁) * (b₂ - b₁)) / (2 * H ^ 4) := by field_simp [hH_pos.ne']; ring
      rw [heq, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_pos (show 0 < 2 * H ^ 4 by positivity)]
      have hnum : 3 * (|b₂ + b₁| * |b₂ - b₁|) ≤ 3 * ((|b₁| + |b₂|) * |b₂ - b₁|) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith only)) (abs_nonneg _))
          (by norm_num)
      have hden : 2 * mH ^ 4 ≤ 2 * H ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmH.le hH_lo 4) zero_le_two
      have hdiv := div_le_div₀ (by positivity) hnum (show 0 < 2 * mH ^ 4 by positivity) hden
      have hr : 3 * ((|b₁| + |b₂|) * |b₂ - b₁|) / (2 * mH ^ 4) =
          (3 / (2 * mH ^ 4)) * (|b₁| + |b₂|) * |b₂ - b₁| := by ring
      linarith only [hdiv, hr]
    have hpsi3_lin : c3 * (b₁ ^ 2 + b₂ ^ 2) * |b₂ - b₁| ≤
        (2 * c3) * (|b₁| + |b₂|) * |b₂ - b₁| := by
      have h1 : b₁ ^ 2 ≤ |b₁| := by
        rw [← sq_abs]; nlinarith only [hb₁, abs_nonneg b₁]
      have h2 : b₂ ^ 2 ≤ |b₂| := by
        rw [← sq_abs]; nlinarith only [hb₂, abs_nonneg b₂]
      have h3 : b₁ ^ 2 + b₂ ^ 2 ≤ 2 * (|b₁| + |b₂|) := by
        linarith only [h1, h2, abs_nonneg b₁, abs_nonneg b₂]
      have h4 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ c3 by positivity)) (abs_nonneg (b₂ - b₁))
      linarith only [h4]
    have hc1 : 2 / mH ^ 2 ≤ cQ := le_max_left _ _
    have hc2 : 8 * (2 * MH + mH) / mH ^ 4 ≤ cQ := (le_max_left _ _).trans (le_max_right _ _)
    have hc3 : 3 / (2 * mH ^ 4) + 2 * c3 ≤ cQ := (le_max_right _ _).trans (le_max_right _ _)
    rw [hdiff_eq, hsplit_a]
    have ht1 := abs_add_le
      (((a₂ + a₁) * (a₂ - a₁) / (2 * (H + b₂) ^ 2) -
          a₁ ^ 2 * ((H + b₁) + (H + b₂)) * (b₂ - b₁) / (2 * (H + b₁) ^ 2 * (H + b₂) ^ 2)) +
        (3 / 2 : ℝ) * (b₂ ^ 2 / H ^ 4 - b₁ ^ 2 / H ^ 4))
      (-(b₂ ^ 3 * (4 * H + 3 * b₂) / (2 * (H + b₂) ^ 2 * H ^ 4)) -
        (-(b₁ ^ 3 * (4 * H + 3 * b₁) / (2 * (H + b₁) ^ 2 * H ^ 4))))
    have ht2 := abs_add_le
      ((a₂ + a₁) * (a₂ - a₁) / (2 * (H + b₂) ^ 2) -
        a₁ ^ 2 * ((H + b₁) + (H + b₂)) * (b₂ - b₁) / (2 * (H + b₁) ^ 2 * (H + b₂) ^ 2))
      ((3 / 2 : ℝ) * (b₂ ^ 2 / H ^ 4 - b₁ ^ 2 / H ^ 4))
    have ht3 := abs_sub ((a₂ + a₁) * (a₂ - a₁) / (2 * (H + b₂) ^ 2))
      (a₁ ^ 2 * ((H + b₁) + (H + b₂)) * (b₂ - b₁) / (2 * (H + b₁) ^ 2 * (H + b₂) ^ 2))
    have hm1 := mul_le_mul_of_nonneg_right hc1
      (show 0 ≤ (|a₁| + |a₂|) * |a₂ - a₁| by positivity)
    have hm2 := mul_le_mul_of_nonneg_right hc2 (show 0 ≤ a₁ ^ 2 * |b₂ - b₁| by positivity)
    have hm3 := mul_le_mul_of_nonneg_right hc3
      (show 0 ≤ (|b₁| + |b₂|) * |b₂ - b₁| by positivity)
    linarith only [ht1, ht2, ht3, ha1, ha2, hquad_b, hpsi3, hpsi3_lin, hm1, hm2, hm3]
  · have hquad_cancel : (3 / 2 : ℝ) * (b₂ ^ 2 / H ^ 4 - b₁ ^ 2 / H ^ 4) -
        (3 / 2 : ℝ) * (A₂ ^ 2 - A₁ ^ 2) * (H ^ 2 / I ^ 2) =
        (3 / (H * I)) * ((A₂ - A₁) * vp₂ + A₁ * (vp₂ - vp₁)) +
          (3 / (2 * H ^ 4)) * (vp₁ + vp₂) * (vp₂ - vp₁) := by
      have hb1_eq : b₁ = A₁ * (H ^ 3 / I) + vp₁ := by linarith only [hvp₁]
      have hb2_eq : b₂ = A₂ * (H ^ 3 / I) + vp₂ := by linarith only [hvp₂]
      rw [hb1_eq, hb2_eq]; field_simp [hH_pos.ne', hI_pos.ne']; ring
    have hq1 : |(3 / (H * I)) * ((A₂ - A₁) * vp₂ + A₁ * (vp₂ - vp₁))| ≤
        (6 / mH) * (|A₂ - A₁| * |vp₂| + |A₁| * |vp₂ - vp₁|) := by
      rw [abs_mul, abs_of_pos (show 0 < 3 / (H * I) by positivity)]
      have hcoef : 3 / (H * I) ≤ 6 / mH := by
        have hHI : mH / 2 ≤ H * I := by
          have := mul_le_mul hH_lo hI_lo (by norm_num) hH_pos.le; linarith only [this]
        have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3)
          (show 0 < mH / 2 by positivity) hHI
        have hr : 3 / (mH / 2) = 6 / mH := by field_simp [hmH.ne']; ring
        linarith only [h1, hr]
      have htri : |(A₂ - A₁) * vp₂ + A₁ * (vp₂ - vp₁)| ≤
          |A₂ - A₁| * |vp₂| + |A₁| * |vp₂ - vp₁| := by
        simpa only [abs_mul] using abs_add_le ((A₂ - A₁) * vp₂) (A₁ * (vp₂ - vp₁))
      exact mul_le_mul hcoef htri (abs_nonneg _) (by positivity)
    have hq2 : |(3 / (2 * H ^ 4)) * (vp₁ + vp₂) * (vp₂ - vp₁)| ≤
        (3 / (2 * mH ^ 4)) * (|vp₁| + |vp₂|) * |vp₂ - vp₁| := by
      rw [abs_mul, abs_mul, abs_of_pos (show 0 < 3 / (2 * H ^ 4) by positivity)]
      have hcoef : 3 / (2 * H ^ 4) ≤ 3 / (2 * mH ^ 4) :=
        div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmH.le hH_lo 4) zero_le_two)
      have h1 := mul_le_mul hcoef (abs_add_le vp₁ vp₂) (abs_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg (vp₂ - vp₁))
    have hrew : (djQuadFlux Ω s p a₂ b₂ - (3 / 2 : ℝ) * A₂ ^ 2 * (H ^ 2 / I ^ 2)) -
        (djQuadFlux Ω s p a₁ b₁ - (3 / 2 : ℝ) * A₁ ^ 2 * (H ^ 2 / I ^ 2)) =
        ((a₂ + a₁) * (a₂ - a₁) / (2 * (H + b₂) ^ 2) -
          a₁ ^ 2 * ((H + b₁) + (H + b₂)) * (b₂ - b₁) / (2 * (H + b₁) ^ 2 * (H + b₂) ^ 2)) +
        ((3 / (H * I)) * ((A₂ - A₁) * vp₂ + A₁ * (vp₂ - vp₁)) +
          (3 / (2 * H ^ 4)) * (vp₁ + vp₂) * (vp₂ - vp₁)) +
        (-(b₂ ^ 3 * (4 * H + 3 * b₂) / (2 * (H + b₂) ^ 2 * H ^ 4)) -
          (-(b₁ ^ 3 * (4 * H + 3 * b₁) / (2 * (H + b₁) ^ 2 * H ^ 4)))) := by
      linear_combination hdiff_eq + hsplit_a + hquad_cancel
    rw [hrew]
    have ht1 := abs_add_le
      (((a₂ + a₁) * (a₂ - a₁) / (2 * (H + b₂) ^ 2) -
          a₁ ^ 2 * ((H + b₁) + (H + b₂)) * (b₂ - b₁) / (2 * (H + b₁) ^ 2 * (H + b₂) ^ 2)) +
        ((3 / (H * I)) * ((A₂ - A₁) * vp₂ + A₁ * (vp₂ - vp₁)) +
          (3 / (2 * H ^ 4)) * (vp₁ + vp₂) * (vp₂ - vp₁)))
      (-(b₂ ^ 3 * (4 * H + 3 * b₂) / (2 * (H + b₂) ^ 2 * H ^ 4)) -
        (-(b₁ ^ 3 * (4 * H + 3 * b₁) / (2 * (H + b₁) ^ 2 * H ^ 4))))
    have ht2 := abs_add_le
      ((a₂ + a₁) * (a₂ - a₁) / (2 * (H + b₂) ^ 2) -
        a₁ ^ 2 * ((H + b₁) + (H + b₂)) * (b₂ - b₁) / (2 * (H + b₁) ^ 2 * (H + b₂) ^ 2))
      ((3 / (H * I)) * ((A₂ - A₁) * vp₂ + A₁ * (vp₂ - vp₁)) +
        (3 / (2 * H ^ 4)) * (vp₁ + vp₂) * (vp₂ - vp₁))
    have ht3 := abs_sub ((a₂ + a₁) * (a₂ - a₁) / (2 * (H + b₂) ^ 2))
      (a₁ ^ 2 * ((H + b₁) + (H + b₂)) * (b₂ - b₁) / (2 * (H + b₁) ^ 2 * (H + b₂) ^ 2))
    have ht4 := abs_add_le ((3 / (H * I)) * ((A₂ - A₁) * vp₂ + A₁ * (vp₂ - vp₁)))
      ((3 / (2 * H ^ 4)) * (vp₁ + vp₂) * (vp₂ - vp₁))
    linarith only [ht1, ht2, ht3, ht4, ha1, ha2, hq1, hq2, hpsi3]

/-! ### Slicewise difference bounds for $A_{q,d}$, $E_{A,d}$, and $E_{P,d}$ -/

private lemma sqrt_add_le_sqrt_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  have h1 : x + y ≤ (Real.sqrt x + Real.sqrt y) ^ 2 := by
    have hsq : (Real.sqrt x + Real.sqrt y) ^ 2 = x + y + 2 * Real.sqrt x * Real.sqrt y := by
      calc (Real.sqrt x + Real.sqrt y) ^ 2
          = Real.sqrt x ^ 2 + Real.sqrt y ^ 2 + 2 * Real.sqrt x * Real.sqrt y := by ring
        _ = x + y + 2 * Real.sqrt x * Real.sqrt y := by
            rw [Real.sq_sqrt hx, Real.sq_sqrt hy]
    have hnn : 0 ≤ 2 * Real.sqrt x * Real.sqrt y := by positivity
    linarith only [hsq, hnn]
  exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))

/-- Slicewise $L^2$ and $L^1$ bounds on $w_q = h_q$, $w_p = h_p - H_p$, and $v_p$ for a single
height solution obeying the orbit amplitude and momentum bounds $|A| \le B_A \mu$ and
$|P| \le C_b \mu^{3/2}$. -/
lemma single_wave_slice_L2_ab {γ : ℝ} {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {s mH MH C₀ B_A C_b : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) (hmH : 0 < mH) (hMH : mH ≤ MH)
    (hC₀ : 0 < C₀)
    (hμ_pos : 0 < criticalExcess (vorticityPrimitive ω) s)
    {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) h)
    (q : ℝ)
    (hA_b : |waveAmp (vorticityPrimitive ω) s h q| ≤
      B_A * criticalExcess (vorticityPrimitive ω) s)
    (hP_b : |waveMomentum (vorticityPrimitive ω) s h q| ≤
      C_b * criticalExcess (vorticityPrimitive ω) s *
        Real.sqrt (criticalExcess (vorticityPrimitive ω) s))
    (hEv_nn : 0 ≤ waveTransverseEnergy (vorticityPrimitive ω) s h q)
    (hvp_l2 : (∫ p in (0 : ℝ)..1,
      ((stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p) -
        waveAmp (vorticityPrimitive ω) s h q *
          ((laminarDerivProfile (vorticityPrimitive ω) s p) ^ 3 /
            laminarDispersionIntegral (vorticityPrimitive ω) s)) ^ 2) ≤
      MH ^ 3 * waveTransverseEnergy (vorticityPrimitive ω) s h q)
    (hwq_l2 : (∫ p in (0 : ℝ)..1, stripDerivQ h q p ^ 2) ≤
      C₀ * (waveMomentum (vorticityPrimitive ω) s h q ^ 2 +
        waveTransverseEnergy (vorticityPrimitive ω) s h q))
    (hwp_l2 : (∫ p in (0 : ℝ)..1,
      (stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p) ^ 2) ≤
      C₀ * (waveAmp (vorticityPrimitive ω) s h q ^ 2 +
        waveTransverseEnergy (vorticityPrimitive ω) s h q)) :
    let Ω := vorticityPrimitive ω
    let μ := criticalExcess Ω s
    let Ev := waveTransverseEnergy Ω s h q
    let Ca : ℝ := C₀ * max (C_b ^ 2) 1
    let Cb' : ℝ := C₀ * max (B_A ^ 2) 1
    (∫ p in (0 : ℝ)..1, stripDerivQ h q p ^ 2) ≤ Ca * (μ ^ 3 + Ev) ∧
    (∫ p in (0 : ℝ)..1, |stripDerivQ h q p|) ≤ Real.sqrt Ca * (μ * Real.sqrt μ + Real.sqrt Ev) ∧
    (∫ p in (0 : ℝ)..1, (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2) ≤
      Cb' * (μ ^ 2 + Ev) ∧
    (∫ p in (0 : ℝ)..1, |stripDerivP h q p - laminarDerivProfile Ω s p|) ≤
      Real.sqrt Cb' * (μ + Real.sqrt Ev) ∧
    (∫ p in (0 : ℝ)..1,
      |(stripDerivP h q p - laminarDerivProfile Ω s p) -
        waveAmp Ω s h q * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)|) ≤
      Real.sqrt (MH ^ 3) * Real.sqrt Ev := by
  intro Ω μ Ev Ca Cb'
  have hMH_pos : 0 < MH := hmH.trans_le hMH
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  obtain ⟨_, hcQ, hcP⟩ := hh.continuousOn_slice_jet q
  have hCa_pos : 0 < Ca := mul_pos hC₀ (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hCb'_pos : 0 < Cb' := mul_pos hC₀ (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hP2 : waveMomentum Ω s h q ^ 2 ≤ C_b ^ 2 * μ ^ 3 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hP_b 2
    rw [sq_abs] at h1
    have hr : (C_b * μ * Real.sqrt μ) ^ 2 = C_b ^ 2 * μ ^ 3 := by
      have hsq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ_pos.le
      calc (C_b * μ * Real.sqrt μ) ^ 2 = C_b ^ 2 * μ ^ 2 * Real.sqrt μ ^ 2 := by ring
        _ = C_b ^ 2 * μ ^ 2 * μ := by rw [hsq]
        _ = C_b ^ 2 * μ ^ 3 := by ring
    linarith only [h1, hr]
  have hA2 : waveAmp Ω s h q ^ 2 ≤ B_A ^ 2 * μ ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hA_b 2
    rw [sq_abs] at h1
    linarith only [h1, show (B_A * μ) ^ 2 = B_A ^ 2 * μ ^ 2 by ring]
  have ha2 : (∫ p in (0 : ℝ)..1, stripDerivQ h q p ^ 2) ≤ Ca * (μ ^ 3 + Ev) := by
    have h1 : waveMomentum Ω s h q ^ 2 + Ev ≤ max (C_b ^ 2) 1 * (μ ^ 3 + Ev) := by
      have hm1 := mul_le_mul_of_nonneg_right (le_max_left (C_b ^ 2) 1) (pow_nonneg hμ_pos.le 3)
      have hm2 := mul_le_mul_of_nonneg_right (le_max_right (C_b ^ 2) 1) hEv_nn
      linarith only [hP2, hm1, hm2]
    have h2 := mul_le_mul_of_nonneg_left h1 hC₀.le
    exact hwq_l2.trans (by dsimp only [Ca]; linarith only [h2])
  have ha1 : (∫ p in (0 : ℝ)..1, |stripDerivQ h q p|) ≤
      Real.sqrt Ca * (μ * Real.sqrt μ + Real.sqrt Ev) := by
    have hcs := abs_interval_mul_le_sqrt (continuousOn_const (c := (1 : ℝ))) hcQ.abs
    simp only [one_mul, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      Real.sqrt_one, sq_abs] at hcs
    rw [abs_of_nonneg (integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _)] at hcs
    have hsq1 : Real.sqrt (Ca * (μ ^ 3 + Ev)) ≤
        Real.sqrt Ca * (μ * Real.sqrt μ + Real.sqrt Ev) := by
      rw [Real.sqrt_mul hCa_pos.le]
      have hsub := sqrt_add_le_sqrt_add_sqrt (pow_nonneg hμ_pos.le 3) hEv_nn
      have hμ3 : Real.sqrt (μ ^ 3) = μ * Real.sqrt μ := by
        rw [show μ ^ 3 = μ ^ 2 * μ by ring, Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ_pos.le]
      rw [hμ3] at hsub
      exact mul_le_mul_of_nonneg_left hsub (Real.sqrt_nonneg _)
    exact hcs.trans ((Real.sqrt_le_sqrt ha2).trans hsq1)
  have hb2 : (∫ p in (0 : ℝ)..1, (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2) ≤
      Cb' * (μ ^ 2 + Ev) := by
    have h1 : waveAmp Ω s h q ^ 2 + Ev ≤ max (B_A ^ 2) 1 * (μ ^ 2 + Ev) := by
      have hm1 := mul_le_mul_of_nonneg_right (le_max_left (B_A ^ 2) 1) (sq_nonneg μ)
      have hm2 := mul_le_mul_of_nonneg_right (le_max_right (B_A ^ 2) 1) hEv_nn
      linarith only [hA2, hm1, hm2]
    have h2 := mul_le_mul_of_nonneg_left h1 hC₀.le
    exact hwp_l2.trans (by dsimp only [Cb']; linarith only [h2])
  have hb1 : (∫ p in (0 : ℝ)..1, |stripDerivP h q p - laminarDerivProfile Ω s p|) ≤
      Real.sqrt Cb' * (μ + Real.sqrt Ev) := by
    have hcs := abs_interval_mul_le_sqrt (continuousOn_const (c := (1 : ℝ))) (hcP.sub hcHp).abs
    simp only [one_mul, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      Real.sqrt_one, sq_abs] at hcs
    rw [abs_of_nonneg (integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _)] at hcs
    have hsq1 : Real.sqrt (Cb' * (μ ^ 2 + Ev)) ≤ Real.sqrt Cb' * (μ + Real.sqrt Ev) := by
      rw [Real.sqrt_mul hCb'_pos.le]
      have hsub := sqrt_add_le_sqrt_add_sqrt (sq_nonneg μ) hEv_nn
      rw [Real.sqrt_sq hμ_pos.le] at hsub
      exact mul_le_mul_of_nonneg_left hsub (Real.sqrt_nonneg _)
    exact hcs.trans ((Real.sqrt_le_sqrt hb2).trans hsq1)
  have hvp1 : (∫ p in (0 : ℝ)..1,
      |(stripDerivP h q p - laminarDerivProfile Ω s p) -
        waveAmp Ω s h q * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)|) ≤
      Real.sqrt (MH ^ 3) * Real.sqrt Ev := by
    have hcvp : ContinuousOn (fun p ↦ (stripDerivP h q p - laminarDerivProfile Ω s p) -
        waveAmp Ω s h q * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s))
        (Icc (0 : ℝ) 1) :=
      (hcP.sub hcHp).sub (continuousOn_const.mul ((hcHp.pow 3).div_const _))
    have hcs := abs_interval_mul_le_sqrt (continuousOn_const (c := (1 : ℝ))) hcvp.abs
    simp only [one_mul, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      Real.sqrt_one, sq_abs] at hcs
    rw [abs_of_nonneg (integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _)] at hcs
    exact hcs.trans ((Real.sqrt_le_sqrt hvp_l2).trans_eq
      (Real.sqrt_mul (pow_nonneg hMH_pos.le 3) Ev))
  exact ⟨ha2, ha1, hb2, hb1, hvp1⟩

/-- Slicewise bounds on $|A_{q,d}(q)|$ and $|E_{A,d}(q)|$ for two near-critical solutions. -/
theorem diff_slice_Aq_EA_bound {γ : ℝ} {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {s mH MH m0Min Ca Cb' ε : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) (hmH : 0 < mH) (hMH : mH ≤ MH)
    (hm0Min : 0 < m0Min) (hCa : 0 < Ca) (hCb' : 0 < Cb')
    (hI_lo : (1 / 2 : ℝ) ≤ laminarDispersionIntegral (vorticityPrimitive ω) s)
    (hHp_b : ∀ p ∈ Icc (0 : ℝ) 1,
      mH ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
        laminarDerivProfile (vorticityPrimitive ω) s p ≤ MH)
    (hm0_lo : m0Min ≤ criticalModeNorm (vorticityPrimitive ω) s)
    (hμ_pos : 0 < criticalExcess (vorticityPrimitive ω) s)
    (hε₀ : 0 < ε) (hε_cap : ε ≤ min (mH / 2) (min 1 (m0Min * mH ^ 2 / 4)))
    {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₁)
    (hu₂ : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₂)
    (hsmall₁ : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      |u₁ q p - laminarHeightProfile (vorticityPrimitive ω) s p| + |stripDerivQ u₁ q p| +
        |stripDerivP u₁ q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε)
    (hsmall₂ : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      |u₂ q p - laminarHeightProfile (vorticityPrimitive ω) s p| + |stripDerivQ u₂ q p| +
        |stripDerivP u₂ q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε)
    (q : ℝ)
    (ha₁_l1 : (∫ p in (0 : ℝ)..1, |stripDerivQ u₁ q p|) ≤
      Real.sqrt Ca * (criticalExcess (vorticityPrimitive ω) s *
        Real.sqrt (criticalExcess (vorticityPrimitive ω) s) +
        Real.sqrt (waveTransverseEnergy (vorticityPrimitive ω) s u₁ q)))
    (hb₂_l1 : (∫ p in (0 : ℝ)..1,
      |stripDerivP u₂ q p - laminarDerivProfile (vorticityPrimitive ω) s p|) ≤
      Real.sqrt Cb' * (criticalExcess (vorticityPrimitive ω) s +
        Real.sqrt (waveTransverseEnergy (vorticityPrimitive ω) s u₂ q))) :
    let Ω := vorticityPrimitive ω
    let μ := criticalExcess Ω s
    let Ad := waveAmp Ω s u₂ q - waveAmp Ω s u₁ q
    let Aqd := centerAmp Ω s (stripDerivQ u₂) q - centerAmp Ω s (stripDerivQ u₁) q
    let Pd := waveMomentum Ω s u₂ q - waveMomentum Ω s u₁ q
    let EAd := waveAmpError Ω s u₂ q - waveAmpError Ω s u₁ q
    let Ev₁ := waveTransverseEnergy Ω s u₁ q
    let Ev₂ := waveTransverseEnergy Ω s u₂ q
    let Evd := waveDiffTransverseEnergy Ω s u₁ u₂ q
    let C_Aq : ℝ := (2 / m0Min) * max 1 (max (8 * MH ^ 3 * Real.sqrt Ca / mH ^ 2)
      ((2 * Real.sqrt MH + 4 * Real.sqrt (MH ^ 3)) / mH ^ 2))
    let C_EAd : ℝ := (2 / mH ^ 2) * C_Aq * (Real.sqrt Cb' + 1) +
      (8 * MH ^ 3 * Real.sqrt Ca) / mH ^ 2 +
      (2 * Real.sqrt MH + 4 * Real.sqrt (MH ^ 3)) / mH ^ 2
    |Aqd| ≤ C_Aq * (|Pd| + (μ * Real.sqrt μ + Real.sqrt Ev₁) * |Ad| + ε * Real.sqrt Evd) ∧
    |EAd| ≤ C_EAd * ((μ + Real.sqrt Ev₂) * |Pd| +
      (μ * Real.sqrt μ + Real.sqrt Ev₁) * |Ad| + ε * Real.sqrt Evd) := by
  intro Ω μ Ad Aqd Pd EAd Ev₁ Ev₂ Evd C_Aq C_EAd
  have hMH_pos : 0 < MH := hmH.trans_le hMH
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hcψ := continuousOn_criticalMode hΩ hs
  have hI_pos : 0 < laminarDispersionIntegral Ω s := by linarith only [hI_lo]
  have hε_half : ε ≤ mH / 2 := hε_cap.trans (min_le_left _ _)
  have hε_le1 : ε ≤ 1 := hε_cap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_m0 : ε ≤ m0Min * mH ^ 2 / 4 := hε_cap.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨_, hcQ₁, hcP₁⟩ := hu₁.continuousOn_slice_jet q
  obtain ⟨_, hcQ₂, hcP₂⟩ := hu₂.continuousOn_slice_jet q
  obtain ⟨hEvd_nn, _, _, _, hvq_l1, hvp_l1⟩ := diff_slice_Ev_bounds hω hs hmH hMH hHp_b hu₁ hu₂ q
  obtain ⟨_, hrel₁, _, _, _, _, _, _, _, _⟩ := single_wave_derivs_and_cont hω hs hu₁
  obtain ⟨_, hrel₂, _, _, _, _, _, _, _, _⟩ := single_wave_derivs_and_cont hω hs hu₂
  set a₁ : ℝ → ℝ := fun p ↦ stripDerivQ u₁ q p
  set a₂ : ℝ → ℝ := fun p ↦ stripDerivQ u₂ q p
  set b₁ : ℝ → ℝ := fun p ↦ stripDerivP u₁ q p - laminarDerivProfile Ω s p
  set b₂ : ℝ → ℝ := fun p ↦ stripDerivP u₂ q p - laminarDerivProfile Ω s p
  set vq : ℝ → ℝ := fun p ↦ (a₂ p - a₁ p) - Aqd * criticalMode Ω s p
  set vp : ℝ → ℝ := fun p ↦ (stripDerivP u₂ q p - stripDerivP u₁ q p) -
    Ad * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)
  have ha₁_b : ∀ p ∈ Icc (0 : ℝ) 1, |a₁ p| ≤ ε := fun p hp ↦ by
    have h := hsmall₁ q p hp; linarith only [h, abs_nonneg (u₁ q p - laminarHeightProfile Ω s p),
      abs_nonneg (b₁ p)]
  have hb₁_b : ∀ p ∈ Icc (0 : ℝ) 1, |b₁ p| ≤ ε := fun p hp ↦ by
    have h := hsmall₁ q p hp; linarith only [h, abs_nonneg (u₁ q p - laminarHeightProfile Ω s p),
      abs_nonneg (a₁ p)]
  have hb₂_b : ∀ p ∈ Icc (0 : ℝ) 1, |b₂ p| ≤ ε := fun p hp ↦ by
    have h := hsmall₂ q p hp; linarith only [h, abs_nonneg (u₂ q p - laminarHeightProfile Ω s p),
      abs_nonneg (a₂ p)]
  have hhp₁_lo : ∀ p ∈ Icc (0 : ℝ) 1, mH / 2 ≤ stripDerivP u₁ q p := fun p hp ↦ by
    have h1 := (abs_le.mp (hb₁_b p hp)).1
    linarith only [h1, (hHp_b p hp).1, hε_half]
  have hhp₂_lo : ∀ p ∈ Icc (0 : ℝ) 1, mH / 2 ≤ stripDerivP u₂ q p := fun p hp ↦ by
    have h1 := (abs_le.mp (hb₂_b p hp)).1
    linarith only [h1, (hHp_b p hp).1, hε_half]
  have hcvq : ContinuousOn vq (Icc (0 : ℝ) 1) :=
    (hcQ₂.sub hcQ₁).sub (continuousOn_const.mul hcψ)
  have hcvp : ContinuousOn vp (Icc (0 : ℝ) 1) :=
    (hcP₂.sub hcP₁).sub (continuousOn_const.mul ((hcHp.pow 3).div_const _))
  have hcb₂ : ContinuousOn b₂ (Icc (0 : ℝ) 1) := hcP₂.sub hcHp
  have hEAd_eq : EAd = ∫ p in (0 : ℝ)..1,
      criticalMode Ω s p *
        ((a₂ p - a₁ p) * b₂ p / (laminarDerivProfile Ω s p * stripDerivP u₂ q p) +
          a₁ p * (b₂ p - b₁ p) / (stripDerivP u₁ q p * stripDerivP u₂ q p)) := by
    have h1_c : ContinuousOn (fun p ↦ criticalMode Ω s p *
        (a₁ p * b₁ p / (stripDerivP u₁ q p * laminarDerivProfile Ω s p))) (Icc (0 : ℝ) 1) :=
      hcψ.mul ((hcQ₁.mul (hcP₁.sub hcHp)).div (hcP₁.mul hcHp) fun p hp ↦
        mul_ne_zero (by linarith only [hmH, hhp₁_lo p hp])
          (hmH.trans_le (hHp_b p hp).1).ne')
    have h2_c : ContinuousOn (fun p ↦ criticalMode Ω s p *
        (a₂ p * b₂ p / (stripDerivP u₂ q p * laminarDerivProfile Ω s p))) (Icc (0 : ℝ) 1) :=
      hcψ.mul ((hcQ₂.mul (hcP₂.sub hcHp)).div (hcP₂.mul hcHp) fun p hp ↦
        mul_ne_zero (by linarith only [hmH, hhp₂_lo p hp])
          (hmH.trans_le (hHp_b p hp).1).ne')
    dsimp only [EAd]
    rw [waveAmpError_apply, waveAmpError_apply,
      ← integral_sub (h2_c.intervalIntegrable_of_Icc zero_le_one)
        (h1_c.intervalIntegrable_of_Icc zero_le_one)]
    refine integral_congr fun p hp ↦ ?_
    rw [uIcc_of_le zero_le_one] at hp
    have hH_ne : laminarDerivProfile Ω s p ≠ 0 := (hmH.trans_le (hHp_b p hp).1).ne'
    have hh₁_eq : laminarDerivProfile Ω s p + b₁ p = stripDerivP u₁ q p := by dsimp only [b₁]; ring
    have hh₂_eq : laminarDerivProfile Ω s p + b₂ p = stripDerivP u₂ q p := by dsimp only [b₂]; ring
    have hh₁_ne : laminarDerivProfile Ω s p + b₁ p ≠ 0 := by
      rw [hh₁_eq]; linarith only [hmH, hhp₁_lo p hp]
    have hh₂_ne : laminarDerivProfile Ω s p + b₂ p ≠ 0 := by
      rw [hh₂_eq]; linarith only [hmH, hhp₂_lo p hp]
    have hid := diff_R1_identity (a₁ := a₁ p) (a₂ := a₂ p) hH_ne hh₁_ne hh₂_ne
    rw [hh₁_eq, hh₂_eq] at hid
    have hsub : a₂ p * b₂ p / (stripDerivP u₂ q p * laminarDerivProfile Ω s p) -
        a₁ p * b₁ p / (stripDerivP u₁ q p * laminarDerivProfile Ω s p) =
        (a₂ p - a₁ p) * b₂ p / (laminarDerivProfile Ω s p * stripDerivP u₂ q p) +
          a₁ p * (b₂ p - b₁ p) / (stripDerivP u₁ q p * stripDerivP u₂ q p) := by
      have hcomm1 : stripDerivP u₁ q p * laminarDerivProfile Ω s p =
          laminarDerivProfile Ω s p * stripDerivP u₁ q p := mul_comm _ _
      have hcomm2 : stripDerivP u₂ q p * laminarDerivProfile Ω s p =
          laminarDerivProfile Ω s p * stripDerivP u₂ q p := mul_comm _ _
      rw [hcomm1, hcomm2]; linarith only [hid]
    calc criticalMode Ω s p * (a₂ p * b₂ p / (stripDerivP u₂ q p * laminarDerivProfile Ω s p)) -
          criticalMode Ω s p * (a₁ p * b₁ p / (stripDerivP u₁ q p * laminarDerivProfile Ω s p))
        = criticalMode Ω s p * (a₂ p * b₂ p / (stripDerivP u₂ q p * laminarDerivProfile Ω s p) -
            a₁ p * b₁ p / (stripDerivP u₁ q p * laminarDerivProfile Ω s p)) := by ring
      _ = _ := by rw [hsub]
  have hEAd_int : |EAd| ≤
      (2 / mH ^ 2) * (|Aqd| * (∫ p in (0 : ℝ)..1, |b₂ p|) + ε * Real.sqrt MH * Real.sqrt Evd) +
      (4 / mH ^ 2) * (2 * MH ^ 3 * |Ad| * (∫ p in (0 : ℝ)..1, |a₁ p|) +
        ε * Real.sqrt (MH ^ 3) * Real.sqrt Evd) := by
    have hF_c : ContinuousOn (fun p ↦ criticalMode Ω s p *
        ((a₂ p - a₁ p) * b₂ p / (laminarDerivProfile Ω s p * stripDerivP u₂ q p) +
          a₁ p * (b₂ p - b₁ p) / (stripDerivP u₁ q p * stripDerivP u₂ q p))) (Icc (0 : ℝ) 1) :=
      hcψ.mul ((((hcQ₂.sub hcQ₁).mul hcb₂).div (hcHp.mul hcP₂) fun p hp ↦
        mul_ne_zero (hmH.trans_le (hHp_b p hp).1).ne' (by linarith only [hmH, hhp₂_lo p hp])).add
        ((hcQ₁.mul (hcb₂.sub (hcP₁.sub hcHp))).div (hcP₁.mul hcP₂) fun p hp ↦
          mul_ne_zero (by linarith only [hmH, hhp₁_lo p hp])
            (by linarith only [hmH, hhp₂_lo p hp])))
    have hmaj_c : ContinuousOn (fun p ↦
        (2 / mH ^ 2) * (|Aqd| * |b₂ p| + ε * |vq p|) +
          (4 / mH ^ 2) * (2 * MH ^ 3 * |Ad| * |a₁ p| + ε * |vp p|)) (Icc (0 : ℝ) 1) :=
      (continuousOn_const.mul ((continuousOn_const.mul hcb₂.abs).add
        (continuousOn_const.mul hcvq.abs))).add
        (continuousOn_const.mul ((continuousOn_const.mul hcQ₁.abs).add
          (continuousOn_const.mul hcvp.abs)))
    have hpt : ∀ p ∈ Icc (0 : ℝ) 1,
        |criticalMode Ω s p *
          ((a₂ p - a₁ p) * b₂ p / (laminarDerivProfile Ω s p * stripDerivP u₂ q p) +
            a₁ p * (b₂ p - b₁ p) / (stripDerivP u₁ q p * stripDerivP u₂ q p))| ≤
        (2 / mH ^ 2) * (|Aqd| * |b₂ p| + ε * |vq p|) +
          (4 / mH ^ 2) * (2 * MH ^ 3 * |Ad| * |a₁ p| + ε * |vp p|) := fun p hp ↦ by
      have hψ := criticalMode_mem_Icc hΩ hs hp
      have hH_pos : 0 < laminarDerivProfile Ω s p := hmH.trans_le (hHp_b p hp).1
      have hh₁_pos : 0 < stripDerivP u₁ q p := by linarith only [hmH, hhp₁_lo p hp]
      have hh₂_pos : 0 < stripDerivP u₂ q p := by linarith only [hmH, hhp₂_lo p hp]
      rw [abs_mul, abs_of_nonneg hψ.1]
      have had : |a₂ p - a₁ p| ≤ |Aqd| + |vq p| := by
        have heq : a₂ p - a₁ p = Aqd * criticalMode Ω s p + vq p := by dsimp only [vq]; ring
        rw [heq]
        have h1 := abs_add_le (Aqd * criticalMode Ω s p) (vq p)
        rw [abs_mul, abs_of_nonneg hψ.1] at h1
        have h2 := mul_le_of_le_one_right (abs_nonneg Aqd) hψ.2
        linarith only [h1, h2]
      have hbd : |b₂ p - b₁ p| ≤ 2 * MH ^ 3 * |Ad| + |vp p| := by
        have heq : b₂ p - b₁ p =
            Ad * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s) + vp p := by
          dsimp only [vp]; ring
        rw [heq]
        have h1 := abs_add_le
          (Ad * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) (vp p)
        have hrat : (laminarDerivProfile Ω s p) ^ 3 /
            laminarDispersionIntegral Ω s ≤ 2 * MH ^ 3 := by
          have hnum := pow_le_pow_left₀ hH_pos.le (hHp_b p hp).2 3
          have hdiv := div_le_div₀ (by positivity) hnum (by norm_num : (0 : ℝ) < 1 / 2) hI_lo
          linarith only [hdiv, show MH ^ 3 / (1 / 2 : ℝ) = 2 * MH ^ 3 by ring]
        rw [abs_mul, abs_of_pos (div_pos (pow_pos hH_pos 3) hI_pos)] at h1
        have h2 := mul_le_mul_of_nonneg_left hrat (abs_nonneg Ad)
        linarith only [h1, h2]
      have ht1 : |(a₂ p - a₁ p) * b₂ p / (laminarDerivProfile Ω s p * stripDerivP u₂ q p)| ≤
          (2 / mH ^ 2) * (|Aqd| * |b₂ p| + ε * |vq p|) := by
        rw [abs_div, abs_mul, abs_of_pos (mul_pos hH_pos hh₂_pos)]
        have hden : mH ^ 2 / 2 ≤ laminarDerivProfile Ω s p * stripDerivP u₂ q p := by
          have h1 := mul_le_mul (hHp_b p hp).1 (hhp₂_lo p hp) (by positivity) hH_pos.le
          linarith only [h1, show mH * (mH / 2) = mH ^ 2 / 2 by ring]
        have hnum : |a₂ p - a₁ p| * |b₂ p| ≤ |Aqd| * |b₂ p| + ε * |vq p| := by
          have h1 := mul_le_mul_of_nonneg_right had (abs_nonneg (b₂ p))
          have h2 := mul_le_mul_of_nonneg_left (hb₂_b p hp) (abs_nonneg (vq p))
          linarith only [h1, h2]
        have hdiv := div_le_div₀ (by positivity) hnum (show 0 < mH ^ 2 / 2 by positivity) hden
        have hr : (|Aqd| * |b₂ p| + ε * |vq p|) / (mH ^ 2 / 2) =
            (2 / mH ^ 2) * (|Aqd| * |b₂ p| + ε * |vq p|) := by field_simp [hmH.ne']
        linarith only [hdiv, hr]
      have ht2 : |a₁ p * (b₂ p - b₁ p) / (stripDerivP u₁ q p * stripDerivP u₂ q p)| ≤
          (4 / mH ^ 2) * (2 * MH ^ 3 * |Ad| * |a₁ p| + ε * |vp p|) := by
        rw [abs_div, abs_mul, abs_of_pos (mul_pos hh₁_pos hh₂_pos)]
        have hden : mH ^ 2 / 4 ≤ stripDerivP u₁ q p * stripDerivP u₂ q p := by
          have h1 := mul_le_mul (hhp₁_lo p hp) (hhp₂_lo p hp) (by positivity) hh₁_pos.le
          linarith only [h1, show (mH / 2) * (mH / 2) = mH ^ 2 / 4 by ring]
        have hnum : |a₁ p| * |b₂ p - b₁ p| ≤ 2 * MH ^ 3 * |Ad| * |a₁ p| + ε * |vp p| := by
          have h1 := mul_le_mul_of_nonneg_left hbd (abs_nonneg (a₁ p))
          have h2 := mul_le_mul_of_nonneg_right (ha₁_b p hp) (abs_nonneg (vp p))
          linarith only [h1, h2]
        have hdiv := div_le_div₀ (by positivity) hnum (show 0 < mH ^ 2 / 4 by positivity) hden
        have hr : (2 * MH ^ 3 * |Ad| * |a₁ p| + ε * |vp p|) / (mH ^ 2 / 4) =
            (4 / mH ^ 2) * (2 * MH ^ 3 * |Ad| * |a₁ p| + ε * |vp p|) := by
          field_simp [hmH.ne']
        linarith only [hdiv, hr]
      have htri := abs_add_le
        ((a₂ p - a₁ p) * b₂ p / (laminarDerivProfile Ω s p * stripDerivP u₂ q p))
        (a₁ p * (b₂ p - b₁ p) / (stripDerivP u₁ q p * stripDerivP u₂ q p))
      exact (mul_le_of_le_one_left (abs_nonneg _) hψ.2).trans (by linarith only [htri, ht1, ht2])
    have hint := (intervalIntegral.abs_integral_le_integral_abs (μ := volume) zero_le_one).trans
      (integral_mono_on zero_le_one (hF_c.abs.intervalIntegrable_of_Icc zero_le_one)
        (hmaj_c.intervalIntegrable_of_Icc zero_le_one) hpt)
    rw [← hEAd_eq] at hint
    have ib₂ : IntervalIntegrable (fun p ↦ |b₂ p|) volume 0 1 :=
      hcb₂.abs.intervalIntegrable_of_Icc zero_le_one
    have ivq : IntervalIntegrable (fun p ↦ |vq p|) volume 0 1 :=
      hcvq.abs.intervalIntegrable_of_Icc zero_le_one
    have ia₁ : IntervalIntegrable (fun p ↦ |a₁ p|) volume 0 1 :=
      hcQ₁.abs.intervalIntegrable_of_Icc zero_le_one
    have ivp : IntervalIntegrable (fun p ↦ |vp p|) volume 0 1 :=
      hcvp.abs.intervalIntegrable_of_Icc zero_le_one
    have heval : (∫ p in (0 : ℝ)..1,
        ((2 / mH ^ 2) * (|Aqd| * |b₂ p| + ε * |vq p|) +
          (4 / mH ^ 2) * (2 * MH ^ 3 * |Ad| * |a₁ p| + ε * |vp p|))) =
        (2 / mH ^ 2) * (|Aqd| * (∫ p in (0 : ℝ)..1, |b₂ p|) + ε * (∫ p in (0 : ℝ)..1, |vq p|)) +
        (4 / mH ^ 2) * (2 * MH ^ 3 * |Ad| * (∫ p in (0 : ℝ)..1, |a₁ p|) +
          ε * (∫ p in (0 : ℝ)..1, |vp p|)) := by
      rw [integral_add (((ib₂.const_mul _).add (ivq.const_mul _)).const_mul _)
          (((ia₁.const_mul _).add (ivp.const_mul _)).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_add (ib₂.const_mul _) (ivq.const_mul _),
        integral_add (ia₁.const_mul _) (ivp.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [heval] at hint
    have h1 := mul_le_mul_of_nonneg_left hvq_l1 hε₀.le
    have h2 := mul_le_mul_of_nonneg_left hvp_l1 hε₀.le
    have hm1 := mul_le_mul_of_nonneg_left
      (add_le_add_left h1 (|Aqd| * ∫ p in (0 : ℝ)..1, |b₂ p|))
      (show 0 ≤ 2 / mH ^ 2 by positivity)
    have hm2 := mul_le_mul_of_nonneg_left
      (add_le_add_left h2 (2 * MH ^ 3 * |Ad| * ∫ p in (0 : ℝ)..1, |a₁ p|))
      (show 0 ≤ 4 / mH ^ 2 by positivity)
    linarith only [hint, hm1, hm2]
  have hb₂_le_eps : (∫ p in (0 : ℝ)..1, |b₂ p|) ≤ ε := by
    calc (∫ p in (0 : ℝ)..1, |b₂ p|)
        ≤ ∫ _ in (0 : ℝ)..1, ε :=
          integral_mono_on zero_le_one (hcb₂.abs.intervalIntegrable_of_Icc zero_le_one)
            intervalIntegrable_const hb₂_b
      _ = ε := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  have hb₂_nn : 0 ≤ ∫ p in (0 : ℝ)..1, |b₂ p| :=
    integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  have hAqd_le : |Aqd| ≤
      C_Aq * (|Pd| + (μ * Real.sqrt μ + Real.sqrt Ev₁) * |Ad| + ε * Real.sqrt Evd) := by
    have hrel_d : criticalModeNorm Ω s * Aqd = Pd + EAd := by
      have h1 := hrel₁ q; have h2 := hrel₂ q
      dsimp only [Aqd, Pd, EAd]; linarith only [h1, h2]
    have hm0_pos : 0 < criticalModeNorm Ω s := hm0Min.trans_le hm0_lo
    have htri : criticalModeNorm Ω s * |Aqd| ≤ |Pd| + |EAd| := by
      have h1 : |criticalModeNorm Ω s * Aqd| ≤ |Pd| + |EAd| := by
        rw [hrel_d]; exact abs_add_le Pd EAd
      rwa [abs_mul, abs_of_pos hm0_pos] at h1
    have habs_b2 : (2 / mH ^ 2) * (|Aqd| * (∫ p in (0 : ℝ)..1, |b₂ p|)) ≤
        (criticalModeNorm Ω s / 2) * |Aqd| := by
      have hcoef : (2 / mH ^ 2) * (∫ p in (0 : ℝ)..1, |b₂ p|) ≤ criticalModeNorm Ω s / 2 := by
        have h1 := mul_le_mul_of_nonneg_left (hb₂_le_eps.trans hε_m0)
          (show 0 ≤ 2 / mH ^ 2 by positivity)
        have hr : (2 / mH ^ 2) * (m0Min * mH ^ 2 / 4) = m0Min / 2 := by
          field_simp [hmH.ne']; ring
        linarith only [h1, hr, hm0_lo]
      have h2 := mul_le_mul_of_nonneg_right hcoef (abs_nonneg Aqd)
      linarith only [h2]
    have ha1_term : (4 / mH ^ 2) * (2 * MH ^ 3 * |Ad| * (∫ p in (0 : ℝ)..1, |a₁ p|)) ≤
        (8 * MH ^ 3 * Real.sqrt Ca / mH ^ 2) * ((μ * Real.sqrt μ + Real.sqrt Ev₁) * |Ad|) := by
      have h1 := mul_le_mul_of_nonneg_left ha₁_l1
        (show 0 ≤ (4 / mH ^ 2) * (2 * MH ^ 3 * |Ad|) by positivity)
      have hr1 : (4 / mH ^ 2) * (2 * MH ^ 3 * |Ad| * (∫ p in (0 : ℝ)..1, |a₁ p|)) =
          (4 / mH ^ 2) * (2 * MH ^ 3 * |Ad|) * (∫ p in (0 : ℝ)..1, |a₁ p|) := by ring
      have hr2 : (4 / mH ^ 2) * (2 * MH ^ 3 * |Ad|) *
            (Real.sqrt Ca * (μ * Real.sqrt μ + Real.sqrt Ev₁)) =
          (8 * MH ^ 3 * Real.sqrt Ca / mH ^ 2) * ((μ * Real.sqrt μ + Real.sqrt Ev₁) * |Ad|) := by
        ring
      linarith only [h1, hr1, hr2]
    have hhalf : (m0Min / 2) * |Aqd| ≤ |Pd| +
        (8 * MH ^ 3 * Real.sqrt Ca / mH ^ 2) * ((μ * Real.sqrt μ + Real.sqrt Ev₁) * |Ad|) +
        ((2 * Real.sqrt MH + 4 * Real.sqrt (MH ^ 3)) / mH ^ 2) * (ε * Real.sqrt Evd) := by
      have hm_lo := mul_le_mul_of_nonneg_right (by linarith only [hm0_lo] :
        m0Min / 2 ≤ criticalModeNorm Ω s / 2) (abs_nonneg Aqd)
      have hrew : (2 / mH ^ 2) * (ε * Real.sqrt MH * Real.sqrt Evd) +
          (4 / mH ^ 2) * (ε * Real.sqrt (MH ^ 3) * Real.sqrt Evd) =
          ((2 * Real.sqrt MH + 4 * Real.sqrt (MH ^ 3)) / mH ^ 2) * (ε * Real.sqrt Evd) := by ring
      linarith only [htri, hEAd_int, habs_b2, ha1_term, hm_lo, hrew]
    set M := max 1 (max (8 * MH ^ 3 * Real.sqrt Ca / mH ^ 2)
      ((2 * Real.sqrt MH + 4 * Real.sqrt (MH ^ 3)) / mH ^ 2))
    have hM1 : 1 ≤ M := le_max_left _ _
    have hM2 : 8 * MH ^ 3 * Real.sqrt Ca / mH ^ 2 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hM3 : (2 * Real.sqrt MH + 4 * Real.sqrt (MH ^ 3)) / mH ^ 2 ≤ M :=
      (le_max_right _ _).trans (le_max_right _ _)
    have h1 := mul_le_mul_of_nonneg_right hM1 (abs_nonneg Pd)
    have h2 := mul_le_mul_of_nonneg_right hM2
      (show 0 ≤ (μ * Real.sqrt μ + Real.sqrt Ev₁) * |Ad| by positivity)
    have h3 := mul_le_mul_of_nonneg_right hM3
      (show 0 ≤ ε * Real.sqrt Evd by positivity)
    have hM_le : (m0Min / 2) * |Aqd| ≤
        M * (|Pd| + (μ * Real.sqrt μ + Real.sqrt Ev₁) * |Ad| + ε * Real.sqrt Evd) := by
      linarith only [hhalf, h1, h2, h3]
    have hmul := mul_le_mul_of_nonneg_left hM_le (show 0 ≤ 2 / m0Min by positivity)
    have hrL : (2 / m0Min) * ((m0Min / 2) * |Aqd|) = |Aqd| := by field_simp [hm0Min.ne']
    have hrR : (2 / m0Min) * (M * (|Pd| + (μ * Real.sqrt μ + Real.sqrt Ev₁) * |Ad| +
        ε * Real.sqrt Evd)) =
        C_Aq * (|Pd| + (μ * Real.sqrt μ + Real.sqrt Ev₁) * |Ad| + ε * Real.sqrt Evd) := by
      dsimp only [C_Aq, M]; ring
    linarith only [hmul, hrL, hrR]
  have hEAd_le : |EAd| ≤ C_EAd * ((μ + Real.sqrt Ev₂) * |Pd| +
      (μ * Real.sqrt μ + Real.sqrt Ev₁) * |Ad| + ε * Real.sqrt Evd) := by
    have hCAq_nn : 0 ≤ C_Aq := by
      have h1 : (1 : ℝ) ≤ max 1 (max (8 * MH ^ 3 * Real.sqrt Ca / mH ^ 2)
        ((2 * Real.sqrt MH + 4 * Real.sqrt (MH ^ 3)) / mH ^ 2)) := le_max_left _ _
      dsimp only [C_Aq]; positivity
    have hAqb2 : |Aqd| * (∫ p in (0 : ℝ)..1, |b₂ p|) ≤
        C_Aq * Real.sqrt Cb' * ((μ + Real.sqrt Ev₂) * |Pd|) +
        C_Aq * ((μ * Real.sqrt μ + Real.sqrt Ev₁) * |Ad| + ε * Real.sqrt Evd) := by
      have h1 := mul_le_mul_of_nonneg_right hAqd_le hb₂_nn
      have h2 := mul_le_mul_of_nonneg_left hb₂_l1 (show 0 ≤ C_Aq * |Pd| by positivity)
      have h3 := mul_le_mul_of_nonneg_left (hb₂_le_eps.trans hε_le1)
        (show 0 ≤ C_Aq * ((μ * Real.sqrt μ + Real.sqrt Ev₁) * |Ad| + ε * Real.sqrt Evd) by
          positivity)
      linarith only [h1, h2, h3]
    have ha1_term : (4 / mH ^ 2) * (2 * MH ^ 3 * |Ad| * (∫ p in (0 : ℝ)..1, |a₁ p|)) ≤
        (8 * MH ^ 3 * Real.sqrt Ca / mH ^ 2) * ((μ * Real.sqrt μ + Real.sqrt Ev₁) * |Ad|) := by
      have h1 := mul_le_mul_of_nonneg_left ha₁_l1
        (show 0 ≤ (4 / mH ^ 2) * (2 * MH ^ 3 * |Ad|) by positivity)
      have hr1 : (4 / mH ^ 2) * (2 * MH ^ 3 * |Ad| * (∫ p in (0 : ℝ)..1, |a₁ p|)) =
          (4 / mH ^ 2) * (2 * MH ^ 3 * |Ad|) * (∫ p in (0 : ℝ)..1, |a₁ p|) := by ring
      have hr2 : (4 / mH ^ 2) * (2 * MH ^ 3 * |Ad|) *
            (Real.sqrt Ca * (μ * Real.sqrt μ + Real.sqrt Ev₁)) =
          (8 * MH ^ 3 * Real.sqrt Ca / mH ^ 2) * ((μ * Real.sqrt μ + Real.sqrt Ev₁) * |Ad|) := by
        ring
      linarith only [h1, hr1, hr2]
    have hcomb := mul_le_mul_of_nonneg_left
      (add_le_add_right hAqb2 (ε * Real.sqrt MH * Real.sqrt Evd))
      (show 0 ≤ 2 / mH ^ 2 by positivity)
    have hrew : (2 / mH ^ 2) * (ε * Real.sqrt MH * Real.sqrt Evd) +
        (4 / mH ^ 2) * (ε * Real.sqrt (MH ^ 3) * Real.sqrt Evd) =
        ((2 * Real.sqrt MH + 4 * Real.sqrt (MH ^ 3)) / mH ^ 2) * (ε * Real.sqrt Evd) := by ring
    have hc1 : (2 / mH ^ 2) * (C_Aq * Real.sqrt Cb') ≤ C_EAd := by
      dsimp only [C_EAd]; have : 0 ≤ (2 / mH ^ 2) * C_Aq := by positivity
      have : 0 ≤ (8 * MH ^ 3 * Real.sqrt Ca) / mH ^ 2 := by positivity
      have : 0 ≤ (2 * Real.sqrt MH + 4 * Real.sqrt (MH ^ 3)) / mH ^ 2 := by positivity
      linarith
    have hc2 : (2 / mH ^ 2) * C_Aq + (8 * MH ^ 3 * Real.sqrt Ca / mH ^ 2) ≤ C_EAd := by
      dsimp only [C_EAd]; have : 0 ≤ (2 / mH ^ 2) * C_Aq * Real.sqrt Cb' := by positivity
      have : 0 ≤ (2 * Real.sqrt MH + 4 * Real.sqrt (MH ^ 3)) / mH ^ 2 := by positivity
      linarith
    have hc3 : (2 / mH ^ 2) * C_Aq + (2 * Real.sqrt MH + 4 * Real.sqrt (MH ^ 3)) / mH ^ 2 ≤
        C_EAd := by
      dsimp only [C_EAd]; have : 0 ≤ (2 / mH ^ 2) * C_Aq * Real.sqrt Cb' := by positivity
      have : 0 ≤ (8 * MH ^ 3 * Real.sqrt Ca) / mH ^ 2 := by positivity
      linarith
    have hm1 := mul_le_mul_of_nonneg_right hc1 (show 0 ≤ (μ + Real.sqrt Ev₂) * |Pd| by positivity)
    have hm2 := mul_le_mul_of_nonneg_right hc2
      (show 0 ≤ (μ * Real.sqrt μ + Real.sqrt Ev₁) * |Ad| by positivity)
    have hm3 := mul_le_mul_of_nonneg_right hc3 (show 0 ≤ ε * Real.sqrt Evd by positivity)
    linarith only [hEAd_int, hcomb, ha1_term, hrew, hm1, hm2, hm3]
  exact ⟨hAqd_le, hEAd_le⟩


end DifferenceSystem

end WaterWave
