module

public import PaperLib.Analysis.RotationalWaterWaves.CriticalDiffBounds
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Difference-System Transverse Slaving

This module establishes the pointwise transverse-energy comparison, continuity of the difference
nonlinear flux remainders, and the exponentially weighted difference-system transverse slaving
inequality for two small-amplitude supercritical Dubreil--Jacotin height solutions at the same
near-critical speed $s$.

## Main declarations

- `WaterWave.diff_Ev_le_two_sum`: pointwise comparison $E_{v,d}(q) \le 2(E_{v,1}(q) + E_{v,2}(q))$.
- `WaterWave.diff_R_continuousOn`: continuity of the difference nonlinear flux remainders $R_1, R_2$
  on the closed unit strip.
- `WaterWave.diff_master_slaving`: exponentially weighted difference-system transverse slaving
  inequality at $q_0 = 0$, $\nu = c_g / 4$.
-/

@[expose] public section

namespace WaterWave

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

section DifferenceSlaving

/-- Pointwise comparison $E_{v,d}(q) \le 2(E_{v,1}(q) + E_{v,2}(q))$ for any two height solutions
$u_1, u_2$ at the same speed $s$. -/
theorem diff_Ev_le_two_sum {γ : ℝ} {ω : ℝ → ℝ} (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₁)
    (hu₂ : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₂)
    (q : ℝ) :
    waveDiffTransverseEnergy (vorticityPrimitive ω) s u₁ u₂ q ≤
      2 * (waveTransverseEnergy (vorticityPrimitive ω) s u₁ q +
        waveTransverseEnergy (vorticityPrimitive ω) s u₂ q) := by
  let Ω := vorticityPrimitive ω
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hcH := continuousOn_laminarHeightProfile hΩ hs
  have hcψ := continuousOn_criticalMode hΩ hs
  have hHp_pos : ∀ p ∈ Icc (0 : ℝ) 1, 0 < laminarDerivProfile Ω s p :=
    fun _ hp ↦ laminarDerivProfile_pos (hs.radicand_pos hp)
  have hHp_ne : ∀ p ∈ Icc (0 : ℝ) 1, laminarDerivProfile Ω s p ≠ 0 :=
    fun p hp ↦ (hHp_pos p hp).ne'
  obtain ⟨hcu₁, hcQ₁, hcP₁⟩ := hu₁.continuousOn_slice_jet q
  obtain ⟨hcu₂, hcQ₂, hcP₂⟩ := hu₂.continuousOn_slice_jet q
  set A₁ := waveAmp Ω s u₁ q
  set A₂ := waveAmp Ω s u₂ q
  set Aq₁ := centerAmp Ω s (stripDerivQ u₁) q
  set Aq₂ := centerAmp Ω s (stripDerivQ u₂) q
  have hf_cont : ∀ (u : ℝ → ℝ → ℝ) (A Aq : ℝ),
      ContinuousOn (u q) (Icc (0 : ℝ) 1) →
      ContinuousOn (stripDerivQ u q) (Icc (0 : ℝ) 1) →
      ContinuousOn (stripDerivP u q) (Icc (0 : ℝ) 1) →
      ContinuousOn (fun p ↦
        (transversePart Ω s (fun x p' ↦ u x p' - laminarHeightProfile Ω s p') q p) ^ 2 /
            laminarDerivProfile Ω s p +
          (stripDerivQ u q p - Aq * criticalMode Ω s p) ^ 2 / laminarDerivProfile Ω s p +
          ((stripDerivP u q p - laminarDerivProfile Ω s p) -
              A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 2 /
            (laminarDerivProfile Ω s p) ^ 3) (Icc (0 : ℝ) 1) := fun u A Aq hcu hcQ hcP ↦ by
    have h1 : ContinuousOn (fun p ↦
        (u q p - laminarHeightProfile Ω s p) -
          centerAmp Ω s (fun x p' ↦ u x p' - laminarHeightProfile Ω s p') q *
            criticalMode Ω s p) (Icc (0 : ℝ) 1) :=
      (hcu.sub hcH).sub (continuousOn_const.mul hcψ)
    have h2 : ContinuousOn (fun p ↦ stripDerivQ u q p - Aq * criticalMode Ω s p) (Icc (0 : ℝ) 1) :=
      hcQ.sub (continuousOn_const.mul hcψ)
    have h3 : ContinuousOn (fun p ↦ (stripDerivP u q p - laminarDerivProfile Ω s p) -
        A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) (Icc (0 : ℝ) 1) :=
      (hcP.sub hcHp).sub (continuousOn_const.mul ((hcHp.pow 3).div_const _))
    exact (((h1.pow 2).div hcHp hHp_ne).add ((h2.pow 2).div hcHp hHp_ne)).add
      ((h3.pow 2).div (hcHp.pow 3) fun p hp ↦ pow_ne_zero 3 (hHp_ne p hp))
  have hc1 := hf_cont u₁ A₁ Aq₁ hcu₁ hcQ₁ hcP₁
  have hc2 := hf_cont u₂ A₂ Aq₂ hcu₂ hcQ₂ hcP₂
  have hcd_cont : ContinuousOn (fun p ↦
      ((u₂ q p - u₁ q p) - (A₂ - A₁) * criticalMode Ω s p) ^ 2 / laminarDerivProfile Ω s p +
        ((stripDerivQ u₂ q p - stripDerivQ u₁ q p) - (Aq₂ - Aq₁) * criticalMode Ω s p) ^ 2 /
          laminarDerivProfile Ω s p +
        ((stripDerivP u₂ q p - stripDerivP u₁ q p) -
          (A₂ - A₁) * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 2 /
          (laminarDerivProfile Ω s p) ^ 3) (Icc (0 : ℝ) 1) :=
    (((((hcu₂.sub hcu₁).sub (continuousOn_const.mul hcψ)).pow 2).div hcHp hHp_ne).add
      ((((hcQ₂.sub hcQ₁).sub (continuousOn_const.mul hcψ)).pow 2).div hcHp hHp_ne)).add
      ((((hcP₂.sub hcP₁).sub (continuousOn_const.mul ((hcHp.pow 3).div_const _))).pow 2).div
        (hcHp.pow 3) fun p hp ↦ pow_ne_zero 3 (hHp_ne p hp))
  rw [waveDiffTransverseEnergy_apply, waveTransverseEnergy_apply, waveTransverseEnergy_apply,
    ← integral_add (hc1.intervalIntegrable_of_Icc zero_le_one)
      (hc2.intervalIntegrable_of_Icc zero_le_one),
    ← intervalIntegral.integral_const_mul]
  refine integral_mono_on (μ := volume) zero_le_one
    (hcd_cont.intervalIntegrable_of_Icc zero_le_one)
    ((hc1.add hc2).const_mul 2 |>.intervalIntegrable_of_Icc zero_le_one) fun p hp ↦ ?_
  have hHp := hHp_pos p hp
  have hsq_le : ∀ x y : ℝ, (y - x) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := fun x y ↦ by
    have := sq_nonneg (x + y); linarith only [this]
  have hv_eq : (u₂ q p - u₁ q p) - (A₂ - A₁) * criticalMode Ω s p =
      transversePart Ω s (fun x p' ↦ u₂ x p' - laminarHeightProfile Ω s p') q p -
      transversePart Ω s (fun x p' ↦ u₁ x p' - laminarHeightProfile Ω s p') q p := by
    simp only [transversePart_apply, A₁, A₂, waveAmp_apply]; ring
  have hq_eq : (stripDerivQ u₂ q p - stripDerivQ u₁ q p) - (Aq₂ - Aq₁) * criticalMode Ω s p =
      (stripDerivQ u₂ q p - Aq₂ * criticalMode Ω s p) -
      (stripDerivQ u₁ q p - Aq₁ * criticalMode Ω s p) := by ring
  have hp_eq : (stripDerivP u₂ q p - stripDerivP u₁ q p) -
      (A₂ - A₁) * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s) =
      ((stripDerivP u₂ q p - laminarDerivProfile Ω s p) -
        A₂ * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) -
      ((stripDerivP u₁ q p - laminarDerivProfile Ω s p) -
        A₁ * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) := by ring
  have h1 := div_le_div_of_nonneg_right (hsq_le
    (transversePart Ω s (fun x p' ↦ u₁ x p' - laminarHeightProfile Ω s p') q p)
    (transversePart Ω s (fun x p' ↦ u₂ x p' - laminarHeightProfile Ω s p') q p)) hHp.le
  have h2 := div_le_div_of_nonneg_right (hsq_le
    (stripDerivQ u₁ q p - Aq₁ * criticalMode Ω s p)
    (stripDerivQ u₂ q p - Aq₂ * criticalMode Ω s p)) hHp.le
  have h3 := div_le_div_of_nonneg_right (hsq_le
    ((stripDerivP u₁ q p - laminarDerivProfile Ω s p) -
      A₁ * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s))
    ((stripDerivP u₂ q p - laminarDerivProfile Ω s p) -
      A₂ * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s))) (pow_pos hHp 3).le
  rw [hv_eq, hq_eq, hp_eq]
  have hr : ∀ a b c : ℝ, 2 * (a + b) / c = 2 * (a / c + b / c) := fun a b c ↦ by ring
  rw [hr] at h1
  rw [hr] at h2
  rw [hr] at h3
  linarith only [h1, h2, h3]

/-- Continuity on the closed unit strip of the difference nonlinear flux remainders $R_1, R_2$. -/
theorem diff_R_continuousOn {γ : ℝ} {ω : ℝ → ℝ} (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    {s : ℝ} (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₁)
    (hu₂ : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₂) :
    ContinuousOn (Function.uncurry (waveDiffR1 (vorticityPrimitive ω) s u₁ u₂)) closedUnitStrip ∧
    ContinuousOn (Function.uncurry (waveDiffR2 (vorticityPrimitive ω) s u₁ u₂))
      closedUnitStrip := by
  let Ω := vorticityPrimitive ω
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hcd1₁ := hu₁.memStripC2Holder.contDiffOn.of_le one_le_two
  have hcd1₂ := hu₂.memStripC2Holder.contDiffOn.of_le one_le_two
  have hcQ₁ := continuousOn_stripDerivQ_of_contDiffOn_one hcd1₁
  have hcQ₂ := continuousOn_stripDerivQ_of_contDiffOn_one hcd1₂
  have hcP₁ := continuousOn_stripDerivP_of_contDiffOn_one hcd1₁
  have hcP₂ := continuousOn_stripDerivP_of_contDiffOn_one hcd1₂
  have hcHp_s : ContinuousOn (fun z : ℝ × ℝ ↦ laminarDerivProfile Ω s z.2) closedUnitStrip :=
    hcHp.comp continuousOn_snd fun _ hz ↦ mem_closedUnitStrip_iff.mp hz
  have hHp_ne_s : ∀ z ∈ closedUnitStrip, laminarDerivProfile Ω s z.2 ≠ 0 :=
    fun z hz ↦ (laminarDerivProfile_pos (hs.radicand_pos (mem_closedUnitStrip_iff.mp hz))).ne'
  have hp₁_ne : ∀ z ∈ closedUnitStrip, stripDerivP u₁ z.1 z.2 ≠ 0 :=
    fun z hz ↦ hu₁.stripDerivP_ne_zero (mem_closedUnitStrip_iff.mp hz)
  have hp₂_ne : ∀ z ∈ closedUnitStrip, stripDerivP u₂ z.1 z.2 ≠ 0 :=
    fun z hz ↦ hu₂.stripDerivP_ne_zero (mem_closedUnitStrip_iff.mp hz)
  have hR₁ : ContinuousOn (Function.uncurry (waveDiffR1 Ω s u₁ u₂)) closedUnitStrip :=
    (((hcQ₁.mul (hcP₁.sub hcHp_s)).div (hcHp_s.mul hcP₁) fun z hz ↦
        mul_ne_zero (hHp_ne_s z hz) (hp₁_ne z hz)).sub
      ((hcQ₂.mul (hcP₂.sub hcHp_s)).div (hcHp_s.mul hcP₂) fun z hz ↦
        mul_ne_zero (hHp_ne_s z hz) (hp₂_ne z hz))).congr fun ⟨_, _⟩ _ ↦ rfl
  have hcQ_dj : ∀ (u : ℝ → ℝ → ℝ),
      ContinuousOn (fun z : ℝ × ℝ ↦ stripDerivQ u z.1 z.2) closedUnitStrip →
      ContinuousOn (fun z : ℝ × ℝ ↦ stripDerivP u z.1 z.2) closedUnitStrip →
      (∀ z ∈ closedUnitStrip, stripDerivP u z.1 z.2 ≠ 0) →
      ContinuousOn (fun z : ℝ × ℝ ↦
        djQuadFlux Ω s z.2 (stripDerivQ u z.1 z.2)
          (stripDerivP u z.1 z.2 - laminarDerivProfile Ω s z.2)) closedUnitStrip :=
    fun u hcQ hcP hne ↦ by
      have hcwp := hcP.sub hcHp_s
      have h1 : ContinuousOn (fun z : ℝ × ℝ ↦
          (stripDerivP u z.1 z.2 - laminarDerivProfile Ω s z.2) ^ 2 *
            (3 * laminarDerivProfile Ω s z.2 +
              2 * (stripDerivP u z.1 z.2 - laminarDerivProfile Ω s z.2)) /
            (2 * (stripDerivP u z.1 z.2) ^ 2 * (laminarDerivProfile Ω s z.2) ^ 3) +
          (stripDerivQ u z.1 z.2) ^ 2 / (2 * (stripDerivP u z.1 z.2) ^ 2)) closedUnitStrip :=
        (((hcwp.pow 2).mul ((continuousOn_const.mul hcHp_s).add
          (continuousOn_const.mul hcwp))).div
          ((continuousOn_const.mul (hcP.pow 2)).mul (hcHp_s.pow 3)) fun z hz ↦
          mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 (hne z hz)))
            (pow_ne_zero 3 (hHp_ne_s z hz))).add
        ((hcQ.pow 2).div (continuousOn_const.mul (hcP.pow 2)) fun z hz ↦
          mul_ne_zero two_ne_zero (pow_ne_zero 2 (hne z hz)))
      exact h1.congr fun ⟨_, _⟩ _ ↦ by simp only [djQuadFlux_apply, add_sub_cancel]
  have hR₂ : ContinuousOn (Function.uncurry (waveDiffR2 Ω s u₁ u₂)) closedUnitStrip :=
    ((hcQ_dj u₁ hcQ₁ hcP₁ hp₁_ne).sub (hcQ_dj u₂ hcQ₂ hcP₂ hp₂_ne)).congr fun ⟨_, _⟩ _ ↦ rfl
  exact ⟨hR₁, hR₂⟩

/-- Exponentially weighted difference-system transverse slaving inequality at $q_0 = 0$ with
exponential weight rate $\nu = c_g / 4$. -/
theorem diff_master_slaving {γ : ℝ} {ω : ℝ → ℝ} (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    {s mH MH m0Min cg ε : ℝ} (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hmH : 0 < mH) (hMH : mH ≤ MH) (hm0Min : 0 < m0Min) (hcg : 0 < cg)
    (hI_hi : laminarDispersionIntegral (vorticityPrimitive ω) s ≤ 1)
    (hHp_b : ∀ p ∈ Icc (0 : ℝ) 1,
      mH ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
        laminarDerivProfile (vorticityPrimitive ω) s p ≤ MH)
    (hm0_lo : m0Min ≤ criticalModeNorm (vorticityPrimitive ω) s)
    (hcg1 : cg * (laminarDispersionIntegral (vorticityPrimitive ω) s *
      ∫ p in (0 : ℝ)..1, (laminarDerivProfile (vorticityPrimitive ω) s p)⁻¹) ≤ 1 / 2)
    (hcg2 : cg * (1 + (∫ p in (0 : ℝ)..1, (laminarDerivProfile (vorticityPrimitive ω) s p)⁻¹) /
      criticalModeNorm (vorticityPrimitive ω) s) ≤ 1 / 2)
    (hε₀ : 0 < ε) (hε_cap : ε ≤ min (mH / 2) (min 1 (m0Min * mH ^ 2 / 4)))
    {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₁)
    (hu₂ : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₂)
    (hsmall₁ : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      |u₁ q p - laminarHeightProfile (vorticityPrimitive ω) s p| + |stripDerivQ u₁ q p| +
        |stripDerivP u₁ q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε)
    (hsmall₂ : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      |u₂ q p - laminarHeightProfile (vorticityPrimitive ω) s p| + |stripDerivQ u₂ q p| +
        |stripDerivP u₂ q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε) :
    let Ω := vorticityPrimitive ω
    (∫ q : ℝ, expWeight (cg / 4) q * waveDiffTransverseEnergy Ω s u₁ u₂ q) ≤
      (8 / cg ^ 2 + 8 / cg) * (criticalExcess Ω s ^ 2 *
          (∫ q : ℝ, expWeight (cg / 4) q * (waveAmp Ω s u₂ q - waveAmp Ω s u₁ q) ^ 2) +
        (MH + MH ^ 3) * ∫ q : ℝ, expWeight (cg / 4) q *
          ∫ p in (0 : ℝ)..1, (waveDiffR1 Ω s u₁ u₂ q p ^ 2 + waveDiffR2 Ω s u₁ u₂ q p ^ 2)) := by
  intro Ω
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hMH_pos : 0 < MH := hmH.trans_le hMH
  have hHp_pos : ∀ p ∈ Icc (0 : ℝ) 1, 0 < laminarDerivProfile Ω s p :=
    fun p hp ↦ hmH.trans_le (hHp_b p hp).1
  have hm0_pos : 0 < criticalModeNorm Ω s := hm0Min.trans_le hm0_lo
  have hν_pos : 0 < cg / 4 := by linarith only [hcg]
  have hcg_le_half : cg ≤ 1 / 2 := by
    have hinv_nn : 0 ≤ ∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p)⁻¹ :=
      integral_nonneg zero_le_one fun p hp ↦ inv_nonneg.mpr (hHp_pos p hp).le
    have hge1 : 1 ≤ 1 + (∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p)⁻¹) /
        criticalModeNorm Ω s := by
      have : 0 ≤ (∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p)⁻¹) / criticalModeNorm Ω s :=
        div_nonneg hinv_nn hm0_pos.le
      linarith only [this]
    have hm := mul_le_mul_of_nonneg_left hge1 hcg.le
    linarith only [hm, hcg2]
  have hν_small : 8 * (cg / 4) ^ 2 ≤ cg := by
    have hm := mul_le_mul_of_nonneg_right hcg_le_half hcg.le
    linarith only [hm, hcg, show 8 * (cg / 4) ^ 2 = (1 / 2 : ℝ) * (cg * cg) by ring]
  have hε_half : ε ≤ mH / 2 := hε_cap.trans (min_le_left _ _)
  have hε_le1 : ε ≤ 1 := hε_cap.trans ((min_le_right _ _).trans (min_le_left _ _))
  let d : ℝ → ℝ → ℝ := fun q p ↦ u₂ q p - u₁ q p
  let R₁ : ℝ → ℝ → ℝ := waveDiffR1 Ω s u₁ u₂
  let R₂ : ℝ → ℝ → ℝ := waveDiffR2 Ω s u₁ u₂
  obtain ⟨hd_c2, hdQ, hdP, hAd, hAqd, _, _⟩ := diff_strip_linear_identities hω hs hu₁ hu₂
  obtain ⟨hR₁_cont, hR₂_cont⟩ := diff_R_continuousOn hω hs hu₁ hu₂
  obtain ⟨hbot₁, htop₁, D₁, hD₁_cont, ⟨MD₁, hMD₁⟩, hdψ₁, hdΦ₁⟩ :=
    div_form_of_heightSolution_bdd hω hs hu₁
  obtain ⟨hbot₂, htop₂, D₂, hD₂_cont, ⟨MD₂, hMD₂⟩, hdψ₂, hdΦ₂⟩ :=
    div_form_of_heightSolution_bdd hω hs hu₂
  let D : ℝ → ℝ → ℝ := fun q p ↦ D₂ q p - D₁ q p
  have hD_cont : ContinuousOn (Function.uncurry D) closedUnitStrip := hD₂_cont.sub hD₁_cont
  have hD_bdd : ∃ M : ℝ, ∀ z ∈ closedUnitStrip, |D z.1 z.2| ≤ M :=
    ⟨MD₂ + MD₁, fun z hz ↦ (abs_sub (D₂ z.1 z.2) (D₁ z.1 z.2)).trans
      (add_le_add (hMD₂ z hz) (hMD₁ z hz))⟩
  have hsingle_flux : ∀ (u : ℝ → ℝ → ℝ),
      (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
        |u q p - laminarHeightProfile Ω s p| + |stripDerivQ u q p| +
          |stripDerivP u q p - laminarDerivProfile Ω s p| < ε) →
      ∀ z ∈ closedUnitStrip,
        |u z.1 z.2 - laminarHeightProfile Ω s z.2| ≤ ε ∧
        |stripDerivQ u z.1 z.2| ≤ ε ∧
        |stripDerivP u z.1 z.2 - laminarDerivProfile Ω s z.2| ≤ ε ∧
        |stripDerivQ u z.1 z.2 * (stripDerivP u z.1 z.2 - laminarDerivProfile Ω s z.2) /
          (laminarDerivProfile Ω s z.2 * stripDerivP u z.1 z.2)| ≤ 2 * ε ^ 2 / mH ^ 2 ∧
        |djQuadFlux Ω s z.2 (stripDerivQ u z.1 z.2)
          (stripDerivP u z.1 z.2 - laminarDerivProfile Ω s z.2)| ≤
          ((3 * MH + 2) / (mH ^ 5 / 2) + 2 / mH ^ 2) * ε ^ 2 := fun u hsm ⟨q, p⟩ hz ↦ by
    have hp : p ∈ Icc (0 : ℝ) 1 := mem_closedUnitStrip_iff.mp hz
    have hlt := hsm q p hp
    have hw_le : |u q p - laminarHeightProfile Ω s p| ≤ ε := by
      linarith only [hlt, abs_nonneg (stripDerivQ u q p),
        abs_nonneg (stripDerivP u q p - laminarDerivProfile Ω s p)]
    have hq_le : |stripDerivQ u q p| ≤ ε := by
      linarith only [hlt, abs_nonneg (u q p - laminarHeightProfile Ω s p),
        abs_nonneg (stripDerivP u q p - laminarDerivProfile Ω s p)]
    have hp_le : |stripDerivP u q p - laminarDerivProfile Ω s p| ≤ ε := by
      linarith only [hlt, abs_nonneg (u q p - laminarHeightProfile Ω s p),
        abs_nonneg (stripDerivQ u q p)]
    have hHp := hHp_pos p hp
    have hhp_lo : mH / 2 ≤ stripDerivP u q p := by
      have := (abs_le.mp hp_le).1; linarith only [this, (hHp_b p hp).1, hε_half]
    have hhp_pos : 0 < stripDerivP u q p := by linarith only [hmH, hhp_lo]
    have hR1 : |stripDerivQ u q p * (stripDerivP u q p - laminarDerivProfile Ω s p) /
        (laminarDerivProfile Ω s p * stripDerivP u q p)| ≤ 2 * ε ^ 2 / mH ^ 2 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hHp, abs_of_pos hhp_pos]
      have hnum : |stripDerivQ u q p| * |stripDerivP u q p - laminarDerivProfile Ω s p| ≤
          ε ^ 2 := by
        rw [sq]; exact mul_le_mul hq_le hp_le (abs_nonneg _) hε₀.le
      have hden : mH ^ 2 / 2 ≤ laminarDerivProfile Ω s p * stripDerivP u q p := by
        have := mul_le_mul (hHp_b p hp).1 hhp_lo (by positivity) hHp.le
        linarith only [this, show mH * (mH / 2) = mH ^ 2 / 2 by ring]
      have hdiv := div_le_div₀ (sq_nonneg _) hnum (by positivity) hden
      have hr : ε ^ 2 / (mH ^ 2 / 2) = 2 * ε ^ 2 / mH ^ 2 := by field_simp [hmH.ne']
      linarith only [hdiv, hr]
    have hR2 : |djQuadFlux Ω s p (stripDerivQ u q p)
        (stripDerivP u q p - laminarDerivProfile Ω s p)| ≤
        ((3 * MH + 2) / (mH ^ 5 / 2) + 2 / mH ^ 2) * ε ^ 2 := by
      rw [djQuadFlux_apply]
      set wp := stripDerivP u q p - laminarDerivProfile Ω s p
      set wq := stripDerivQ u q p
      have heq : laminarDerivProfile Ω s p + wp = stripDerivP u q p := by dsimp only [wp]; ring
      rw [heq]
      have hwp2 : wp ^ 2 ≤ ε ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp_le 2
      have hwq2 : wq ^ 2 ≤ ε ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hq_le 2
      have ht1 : |wp ^ 2 * (3 * laminarDerivProfile Ω s p + 2 * wp) /
          (2 * (stripDerivP u q p) ^ 2 * (laminarDerivProfile Ω s p) ^ 3)| ≤
          ((3 * MH + 2) / (mH ^ 5 / 2)) * ε ^ 2 := by
        rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg wp),
          abs_of_pos (by positivity : (0 : ℝ) < 2 * (stripDerivP u q p) ^ 2 *
            (laminarDerivProfile Ω s p) ^ 3)]
        have hlin : |3 * laminarDerivProfile Ω s p + 2 * wp| ≤ 3 * MH + 2 := by
          have h1 := abs_add_le (3 * laminarDerivProfile Ω s p) (2 * wp)
          rw [abs_mul 3, abs_mul 2, abs_of_pos (by norm_num : (0 : ℝ) < 3),
            abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hHp] at h1
          linarith only [h1, (hHp_b p hp).2, hp_le, hε_le1]
        have hden : mH ^ 5 / 2 ≤
            2 * (stripDerivP u q p) ^ 2 * (laminarDerivProfile Ω s p) ^ 3 := by
          have h1 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ mH / 2) hhp_lo 2
          have h2 := pow_le_pow_left₀ hmH.le (hHp_b p hp).1 3
          have h3 := mul_le_mul h1 h2 (by positivity) (sq_nonneg _)
          linarith only [h3, show 2 * ((mH / 2) ^ 2 * mH ^ 3) = mH ^ 5 / 2 by ring]
        have hdiv := div_le_div₀ (by positivity)
          (mul_le_mul hwp2 hlin (abs_nonneg _) (sq_nonneg _)) (by positivity) hden
        have hr : ε ^ 2 * (3 * MH + 2) / (mH ^ 5 / 2) =
            ((3 * MH + 2) / (mH ^ 5 / 2)) * ε ^ 2 := by ring
        linarith only [hdiv, hr]
      have ht2 : |wq ^ 2 / (2 * (stripDerivP u q p) ^ 2)| ≤ (2 / mH ^ 2) * ε ^ 2 := by
        rw [abs_of_nonneg (by positivity)]
        have hden : mH ^ 2 / 2 ≤ 2 * (stripDerivP u q p) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ mH / 2) hhp_lo 2
          linarith only [h1, show 2 * (mH / 2) ^ 2 = mH ^ 2 / 2 by ring]
        have hdiv := div_le_div₀ (sq_nonneg _) hwq2 (by positivity) hden
        have hr : ε ^ 2 / (mH ^ 2 / 2) = (2 / mH ^ 2) * ε ^ 2 := by field_simp [hmH.ne']
        linarith only [hdiv, hr]
      have htri := abs_add_le
        (wp ^ 2 * (3 * laminarDerivProfile Ω s p + 2 * wp) /
          (2 * (stripDerivP u q p) ^ 2 * (laminarDerivProfile Ω s p) ^ 3))
        (wq ^ 2 / (2 * (stripDerivP u q p) ^ 2))
      linarith only [htri, ht1, ht2]
    exact ⟨hw_le, hq_le, hp_le, hR1, hR2⟩
  have hd_bdd : ∃ M : ℝ, ∀ z ∈ closedUnitStrip,
      |d z.1 z.2| ≤ M ∧ |stripDerivQ d z.1 z.2| ≤ M ∧ |stripDerivP d z.1 z.2| ≤ M ∧
      |R₁ z.1 z.2| ≤ M ∧ |R₂ z.1 z.2| ≤ M := by
    let B : ℝ := 2 * ε + 4 * ε ^ 2 / mH ^ 2 +
      2 * ((3 * MH + 2) / (mH ^ 5 / 2) + 2 / mH ^ 2) * ε ^ 2
    refine ⟨B, fun ⟨q, p⟩ hz ↦ ?_⟩
    have hp : p ∈ Icc (0 : ℝ) 1 := mem_closedUnitStrip_iff.mp hz
    obtain ⟨hw₁, hq₁, hp₁, hr₁₁, hr₂₁⟩ := hsingle_flux u₁ hsmall₁ (q, p) hz
    obtain ⟨hw₂, hq₂, hp₂, hr₁₂, hr₂₂⟩ := hsingle_flux u₂ hsmall₂ (q, p) hz
    have hB1 : 2 * ε ≤ B := by
      dsimp only [B]
      have : 0 ≤ 4 * ε ^ 2 / mH ^ 2 := by positivity
      have : 0 ≤ 2 * ((3 * MH + 2) / (mH ^ 5 / 2) + 2 / mH ^ 2) * ε ^ 2 := by positivity
      linarith
    have hB2 : 4 * ε ^ 2 / mH ^ 2 ≤ B := by
      dsimp only [B]
      have : 0 ≤ 2 * ε := by positivity
      have : 0 ≤ 2 * ((3 * MH + 2) / (mH ^ 5 / 2) + 2 / mH ^ 2) * ε ^ 2 := by positivity
      linarith
    have hB3 : 2 * ((3 * MH + 2) / (mH ^ 5 / 2) + 2 / mH ^ 2) * ε ^ 2 ≤ B := by
      dsimp only [B]
      have : 0 ≤ 2 * ε := by positivity
      have : 0 ≤ 4 * ε ^ 2 / mH ^ 2 := by positivity
      linarith
    have hbd_d : |d q p| ≤ 2 * ε := by
      have heq : d q p = (u₂ q p - laminarHeightProfile Ω s p) -
          (u₁ q p - laminarHeightProfile Ω s p) := by dsimp only [d]; ring
      rw [heq]; linarith only [abs_sub (u₂ q p - laminarHeightProfile Ω s p)
        (u₁ q p - laminarHeightProfile Ω s p), hw₁, hw₂]
    have hbd_q : |stripDerivQ d q p| ≤ 2 * ε := by
      rw [hdQ q p hp]
      linarith only [abs_sub (stripDerivQ u₂ q p) (stripDerivQ u₁ q p), hq₁, hq₂]
    have hbd_p : |stripDerivP d q p| ≤ 2 * ε := by
      rw [hdP q p hp]
      have heq : stripDerivP u₂ q p - stripDerivP u₁ q p =
          (stripDerivP u₂ q p - laminarDerivProfile Ω s p) -
          (stripDerivP u₁ q p - laminarDerivProfile Ω s p) := by ring
      rw [heq]
      linarith only [abs_sub (stripDerivP u₂ q p - laminarDerivProfile Ω s p)
        (stripDerivP u₁ q p - laminarDerivProfile Ω s p), hp₁, hp₂]
    have hbd_r1 : |R₁ q p| ≤ 4 * ε ^ 2 / mH ^ 2 := by
      dsimp only [R₁]; rw [waveDiffR1_apply]
      have htri := abs_sub
        (stripDerivQ u₁ q p * (stripDerivP u₁ q p - laminarDerivProfile Ω s p) /
          (laminarDerivProfile Ω s p * stripDerivP u₁ q p))
        (stripDerivQ u₂ q p * (stripDerivP u₂ q p - laminarDerivProfile Ω s p) /
          (laminarDerivProfile Ω s p * stripDerivP u₂ q p))
      linarith only [htri, hr₁₁, hr₁₂,
        show 2 * ε ^ 2 / mH ^ 2 + 2 * ε ^ 2 / mH ^ 2 = 4 * ε ^ 2 / mH ^ 2 by ring]
    have hbd_r2 : |R₂ q p| ≤ 2 * ((3 * MH + 2) / (mH ^ 5 / 2) + 2 / mH ^ 2) * ε ^ 2 := by
      dsimp only [R₂]; rw [waveDiffR2_apply]
      have htri := abs_sub
        (djQuadFlux Ω s p (stripDerivQ u₁ q p) (stripDerivP u₁ q p - laminarDerivProfile Ω s p))
        (djQuadFlux Ω s p (stripDerivQ u₂ q p) (stripDerivP u₂ q p - laminarDerivProfile Ω s p))
      linarith only [htri, hr₂₁, hr₂₂]
    exact ⟨hbd_d.trans hB1, hbd_q.trans hB1, hbd_p.trans hB1, hbd_r1.trans hB2, hbd_r2.trans hB3⟩
  have hbot : ∀ q : ℝ, d q 0 = 0 := fun q ↦ by
    dsimp only [d]; have h1 := hbot₁ q; have h2 := hbot₂ q; linarith only [h1, h2]
  have htop : ∀ q : ℝ,
      stripDerivP d q 1 / (laminarDerivProfile Ω s 1) ^ 3 + R₂ q 1 = d q 1 := fun q ↦ by
    rw [hdP q 1 (right_mem_Icc.mpr zero_le_one)]
    dsimp only [d, R₂]; rw [waveDiffR2_apply]
    have h1 := htop₁ q; have h2 := htop₂ q
    have hne : (laminarDerivProfile Ω s 1) ^ 3 ≠ 0 :=
      pow_ne_zero 3 (hHp_pos 1 (right_mem_Icc.mpr zero_le_one)).ne'
    have hsub : (stripDerivP u₂ q 1 - stripDerivP u₁ q 1) / (laminarDerivProfile Ω s 1) ^ 3 =
        (stripDerivP u₂ q 1 - laminarDerivProfile Ω s 1) / (laminarDerivProfile Ω s 1) ^ 3 -
        (stripDerivP u₁ q 1 - laminarDerivProfile Ω s 1) / (laminarDerivProfile Ω s 1) ^ 3 := by
      field_simp [hne]; ring
    linarith only [h1, h2, hsub]
  have hdΨ : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun x ↦ stripDerivQ d x p / laminarDerivProfile Ω s p + R₁ x p) (D q p) q :=
    fun q p hp ↦ by
      have heq : (fun x ↦ stripDerivQ d x p / laminarDerivProfile Ω s p + R₁ x p) =
          fun x ↦ stripDerivQ u₂ x p / stripDerivP u₂ x p -
            stripDerivQ u₁ x p / stripDerivP u₁ x p := by
        ext x; rw [hdQ x p hp]; dsimp only [R₁]; rw [waveDiffR1_apply]
        have hH := (hHp_pos p hp).ne'
        have h1 := hu₁.stripDerivP_ne_zero (q := x) hp
        have h2 := hu₂.stripDerivP_ne_zero (q := x) hp
        field_simp [hH, h1, h2]; ring
      rw [heq]; exact (hdψ₂ q p hp).sub (hdψ₁ q p hp)
  have hdΦ : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun p' ↦ stripDerivP d q p' / (laminarDerivProfile Ω s p') ^ 3 + R₂ q p')
        (-D q p) (Icc (0 : ℝ) 1) p := fun q p hp ↦ by
    have hsub : HasDerivWithinAt _ (-D q p) (Icc (0 : ℝ) 1) p :=
      ((hdΦ₂ q p hp).sub (hdΦ₁ q p hp)).congr_deriv (by dsimp only [D]; ring)
    refine hsub.congr (fun p' hp' ↦ ?_) ?_
    · rw [hdP q p' hp']; dsimp only [Pi.sub_apply, R₂, Ω]; rw [waveDiffR2_apply]
      have hne : (laminarDerivProfile (vorticityPrimitive ω) s p') ^ 3 ≠ 0 :=
        pow_ne_zero 3 (hHp_pos p' hp').ne'
      field_simp [hne]; ring
    · rw [hdP q p hp]; dsimp only [Pi.sub_apply, R₂, Ω]; rw [waveDiffR2_apply]
      have hne : (laminarDerivProfile (vorticityPrimitive ω) s p) ^ 3 ≠ 0 :=
        pow_ne_zero 3 (hHp_pos p hp).ne'
      field_simp [hne]; ring
  have hms := master_slaving_inequality hΩ hs hmH hMH hcg hν_pos hI_hi hHp_b hcg1 hcg2 hν_small
    hd_c2 hR₁_cont hR₂_cont hD_cont hd_bdd hD_bdd hbot htop hdΨ hdΦ 0
  dsimp only at hms
  have hEv_eq : ∀ q : ℝ, (∫ p in (0 : ℝ)..1,
      (transversePart Ω s d q p ^ 2 / laminarDerivProfile Ω s p +
        (stripDerivQ d q p - centerAmp Ω s (stripDerivQ d) q * criticalMode Ω s p) ^ 2 /
          laminarDerivProfile Ω s p +
        (stripDerivP d q p - centerAmp Ω s d q *
          ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 2 /
          (laminarDerivProfile Ω s p) ^ 3)) = waveDiffTransverseEnergy Ω s u₁ u₂ q := fun q ↦ by
    rw [waveDiffTransverseEnergy_apply]
    refine integral_congr fun p hp ↦ ?_
    rw [uIcc_of_le zero_le_one] at hp
    rw [transversePart_apply, hdQ q p hp, hdP q p hp, hAd q, hAqd q]
  have hlhs : (∫ q : ℝ, expWeight (cg / 4) (q - 0) *
      ∫ p in (0 : ℝ)..1,
        (transversePart Ω s d q p ^ 2 / laminarDerivProfile Ω s p +
          (stripDerivQ d q p - centerAmp Ω s (stripDerivQ d) q * criticalMode Ω s p) ^ 2 /
            laminarDerivProfile Ω s p +
          (stripDerivP d q p - centerAmp Ω s d q *
            ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 2 /
            (laminarDerivProfile Ω s p) ^ 3)) =
      ∫ q : ℝ, expWeight (cg / 4) q * waveDiffTransverseEnergy Ω s u₁ u₂ q :=
    integral_congr_ae (Eventually.of_forall fun q ↦ by simp only [sub_zero, hEv_eq q])
  have hA_eq : (∫ q : ℝ, expWeight (cg / 4) (q - 0) * centerAmp Ω s d q ^ 2) =
      ∫ q : ℝ, expWeight (cg / 4) q * (waveAmp Ω s u₂ q - waveAmp Ω s u₁ q) ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun q ↦ by dsimp only [d]; rw [sub_zero, hAd q])
  have hR_eq : (∫ q : ℝ, expWeight (cg / 4) (q - 0) *
        ∫ p in (0 : ℝ)..1, (R₁ q p ^ 2 + R₂ q p ^ 2)) =
      ∫ q : ℝ, expWeight (cg / 4) q *
        ∫ p in (0 : ℝ)..1, (waveDiffR1 Ω s u₁ u₂ q p ^ 2 + waveDiffR2 Ω s u₁ u₂ q p ^ 2) :=
    integral_congr_ae (Eventually.of_forall fun q ↦ by simp only [sub_zero]; rfl)
  rw [hlhs, hA_eq, hR_eq] at hms
  exact hms

end DifferenceSlaving

end WaterWave
