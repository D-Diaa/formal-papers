module

public import PaperLib.Analysis.RotationalWaterWaves.CriticalEstimates

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Reduced Flow-Force Hamiltonian Identity and Remainder Estimate

This module derives the exact single-wave relative flow-force reduction bounding
$|m_0^{-1} P^2 - \mu A^2 + \beta A^3|$ in terms of $(A, P, E_v)$ for small-amplitude
near-critical Dubreil–Jacotin height solutions with laminar flow force.

## Main declarations

- `WaterWave.single_wave_flowForce_rem`: exact relative flow-force reduction bounding
  $|m_0^{-1} P^2 - \mu A^2 + \beta A^3|$ in terms of $(A, P, E_v)$.
-/

@[expose] public section

namespace WaterWave

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

section FlowForceReduction

/-- Private helper: exact quadratic-plus-boundary split in `relative_flowForce_eq`. -/
private lemma flowForce_quad_split {γ : ℝ} {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) h)
    (q : ℝ) :
    let Ω := vorticityPrimitive ω
    let A := waveAmp Ω s h q
    let v1 := transversePart Ω s (fun x p ↦ h x p - laminarHeightProfile Ω s p) q 1
    let vp : ℝ → ℝ := fun p ↦ (stripDerivP h q p - laminarDerivProfile Ω s p) -
      A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)
    (∫ p in (0 : ℝ)..1, (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2 /
        (laminarDerivProfile Ω s p) ^ 3) -
      (h q 1 - laminarHeightProfile Ω s 1) ^ 2 =
      criticalExcess Ω s * A ^ 2 + 2 * criticalExcess Ω s * A * v1 +
        (∫ p in (0 : ℝ)..1, vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) - v1 ^ 2 := by
  intro Ω A v1 vp
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hIpos : 0 < laminarDispersionIntegral Ω s := laminarDispersionIntegral_pos hΩ hs
  have hHp_ne : ∀ p ∈ Icc (0 : ℝ) 1, laminarDerivProfile Ω s p ≠ 0 :=
    fun _ hp ↦ (laminarDerivProfile_pos (hs.radicand_pos hp)).ne'
  have hcd1 := hh.memStripC2Holder.contDiffOn.of_le one_le_two
  have hcP := (hh.continuousOn_slice_jet q).2.2
  have hcvp : ContinuousOn vp (Icc (0 : ℝ) 1) :=
    (hcP.sub hcHp).sub (continuousOn_const.mul ((hcHp.pow 3).div_const _))
  have hv_deriv : ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun p' ↦
        transversePart Ω s (fun x p'' ↦ h x p'' - laminarHeightProfile Ω s p'') q p')
        (vp p) (Icc (0 : ℝ) 1) p := fun p hp ↦ by
    have hdh : HasDerivWithinAt (fun p' ↦ h q p') (stripDerivP h q p) (Icc (0 : ℝ) 1) p := by
      have h1 := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hcd1 (q := q) hp
      rwa [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hcd1 hp] at h1
    exact (hdh.sub (hasDerivWithinAt_laminarHeightProfile hΩ hs hp)).sub
      ((hasDerivWithinAt_criticalMode hΩ hs hp).const_mul A)
  have hvp_int : ∫ p in (0 : ℝ)..1, vp p = v1 := by
    have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc zero_le_one hv_deriv hcvp
    have hv0 : transversePart Ω s (fun x p'' ↦ h x p'' - laminarHeightProfile Ω s p'') q 0 = 0 := by
      simp only [transversePart_apply, hh.bot_zero q, laminarHeightProfile_zero,
        criticalMode_zero, sub_self, mul_zero]
    linarith
  have hi1 : IntervalIntegrable
      (fun p ↦ (A ^ 2 / laminarDispersionIntegral Ω s ^ 2) * (laminarDerivProfile Ω s p) ^ 3)
      volume 0 1 := (continuousOn_const.mul (hcHp.pow 3)).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun p ↦ (2 * A / laminarDispersionIntegral Ω s) * vp p)
      volume 0 1 := (continuousOn_const.mul hcvp).intervalIntegrable_of_Icc zero_le_one
  have hi3 : IntervalIntegrable (fun p ↦ vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) volume 0 1 :=
    ((hcvp.pow 2).div (hcHp.pow 3) fun _ hp ↦ pow_ne_zero 3 (hHp_ne _ hp)).intervalIntegrable_of_Icc
      zero_le_one
  have hcongr : EqOn (fun p ↦ (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2 /
      (laminarDerivProfile Ω s p) ^ 3)
      (fun p ↦ (A ^ 2 / laminarDispersionIntegral Ω s ^ 2) * (laminarDerivProfile Ω s p) ^ 3 +
        (2 * A / laminarDispersionIntegral Ω s) * vp p +
        vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]; intro p hp
    have hne := hHp_ne p hp
    dsimp only [vp]; field_simp [hne, hIpos.ne']; ring
  rw [integral_congr hcongr, integral_add (hi1.add hi2) hi3, integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← laminarDispersionIntegral_apply, hvp_int]
  have hw1 : h q 1 - laminarHeightProfile Ω s 1 = A + v1 := by
    dsimp only [A, v1]; rw [transversePart_apply, criticalMode_one hΩ hs, mul_one, waveAmp_apply]
    ring
  rw [hw1, criticalExcess_apply]
  field_simp [hIpos.ne']; ring

/-- Private helper: orthogonal horizontal-kinetic split
$\int_0^1 \frac{h_q^2}{H_p}\,dp = m_0(s) A'(q)^2 + \int_0^1 \frac{v_q^2}{H_p}\,dp$. -/
private lemma flowForce_kinetic_orth {γ : ℝ} {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) h)
    (q : ℝ) :
    let Ω := vorticityPrimitive ω
    let Aq := centerAmp Ω s (stripDerivQ h) q
    (∫ p in (0 : ℝ)..1, (stripDerivQ h q p) ^ 2 / laminarDerivProfile Ω s p) =
      criticalModeNorm Ω s * Aq ^ 2 +
        ∫ p in (0 : ℝ)..1,
          (stripDerivQ h q p - Aq * criticalMode Ω s p) ^ 2 / laminarDerivProfile Ω s p := by
  intro Ω Aq
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hcψ := continuousOn_criticalMode hΩ hs
  have hHp_pos : ∀ p ∈ Icc (0 : ℝ) 1, 0 < laminarDerivProfile Ω s p :=
    fun _ hp ↦ laminarDerivProfile_pos (hs.radicand_pos hp)
  have hHp_ne : ∀ p ∈ Icc (0 : ℝ) 1, laminarDerivProfile Ω s p ≠ 0 :=
    fun p hp ↦ (hHp_pos p hp).ne'
  have hm0_pos : 0 < criticalModeNorm Ω s := by
    rw [criticalModeNorm_apply]
    exact integral_pos zero_lt_one ((hcψ.pow 2).div hcHp hHp_ne)
      (fun p hp ↦ div_nonneg (sq_nonneg _) (hHp_pos p (Ioc_subset_Icc_self hp)).le)
      ⟨1, right_mem_Icc.mpr zero_le_one, by
        rw [criticalMode_one hΩ hs, one_pow]
        exact div_pos zero_lt_one (hHp_pos 1 (right_mem_Icc.mpr zero_le_one))⟩
  have hcQ := (hh.continuousOn_slice_jet q).2.1
  set vq : ℝ → ℝ := fun p ↦ stripDerivQ h q p - Aq * criticalMode Ω s p
  have hcvq : ContinuousOn vq (Icc (0 : ℝ) 1) := hcQ.sub (continuousOn_const.mul hcψ)
  have horth : (∫ p in (0 : ℝ)..1, vq p * criticalMode Ω s p / laminarDerivProfile Ω s p) = 0 := by
    have i1 : IntervalIntegrable
        (fun p ↦ stripDerivQ h q p * criticalMode Ω s p / laminarDerivProfile Ω s p) volume 0 1 :=
      ((hcQ.mul hcψ).div hcHp hHp_ne).intervalIntegrable_of_Icc zero_le_one
    have i2 : IntervalIntegrable
        (fun p ↦ Aq * (criticalMode Ω s p ^ 2 / laminarDerivProfile Ω s p)) volume 0 1 :=
      (continuousOn_const.mul ((hcψ.pow 2).div hcHp hHp_ne)).intervalIntegrable_of_Icc zero_le_one
    have hcongr : EqOn (fun p ↦ vq p * criticalMode Ω s p / laminarDerivProfile Ω s p)
        (fun p ↦ stripDerivQ h q p * criticalMode Ω s p / laminarDerivProfile Ω s p -
          Aq * (criticalMode Ω s p ^ 2 / laminarDerivProfile Ω s p)) (uIcc (0 : ℝ) 1) :=
      fun p _ ↦ by dsimp only [vq]; ring
    rw [integral_congr hcongr, integral_sub i1 i2, intervalIntegral.integral_const_mul,
      ← criticalModeNorm_apply]
    have hAq_eq : (∫ p in (0 : ℝ)..1, stripDerivQ h q p * criticalMode Ω s p /
        laminarDerivProfile Ω s p) = Aq * criticalModeNorm Ω s := by
      dsimp only [Aq]; rw [centerAmp_apply]; field_simp [hm0_pos.ne']
    linarith
  have i1 : IntervalIntegrable
      (fun p ↦ Aq ^ 2 * (criticalMode Ω s p ^ 2 / laminarDerivProfile Ω s p)) volume 0 1 :=
    (continuousOn_const.mul ((hcψ.pow 2).div hcHp hHp_ne)).intervalIntegrable_of_Icc zero_le_one
  have i2 : IntervalIntegrable
      (fun p ↦ (2 * Aq) * (vq p * criticalMode Ω s p / laminarDerivProfile Ω s p)) volume 0 1 :=
    (continuousOn_const.mul ((hcvq.mul hcψ).div hcHp hHp_ne)).intervalIntegrable_of_Icc zero_le_one
  have i3 : IntervalIntegrable (fun p ↦ vq p ^ 2 / laminarDerivProfile Ω s p) volume 0 1 :=
    ((hcvq.pow 2).div hcHp hHp_ne).intervalIntegrable_of_Icc zero_le_one
  have hcongr : EqOn (fun p ↦ (stripDerivQ h q p) ^ 2 / laminarDerivProfile Ω s p)
      (fun p ↦ Aq ^ 2 * (criticalMode Ω s p ^ 2 / laminarDerivProfile Ω s p) +
        (2 * Aq) * (vq p * criticalMode Ω s p / laminarDerivProfile Ω s p) +
        vq p ^ 2 / laminarDerivProfile Ω s p) (uIcc (0 : ℝ) 1) := fun p _ ↦ by
    dsimp only [vq]; ring
  rw [integral_congr hcongr, integral_add (i1.add i2) i3, integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← criticalModeNorm_apply, horth]
  ring

/-- Private helper: slice bound on the cubic integral remainder in `relative_flowForce_eq`. -/
private lemma flowForce_cubic_rem {mH MH C₀ γ s ε : ℝ} {ω : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hmH : 0 < mH) (hMH : mH ≤ MH) (hC₀_pos : 0 < C₀)
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hI_lo : (1 / 2 : ℝ) ≤ laminarDispersionIntegral (vorticityPrimitive ω) s)
    (hHp_b : ∀ p ∈ Icc (0 : ℝ) 1, mH ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
      laminarDerivProfile (vorticityPrimitive ω) s p ≤ MH)
    (hε_1 : ε ≤ 1)
    (hh : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) h)
    (hsmall : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      |h q p - laminarHeightProfile (vorticityPrimitive ω) s p| + |stripDerivQ h q p| +
        |stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε)
    (q : ℝ)
    (hhp_b : ∀ p ∈ Icc (0 : ℝ) 1, mH / 2 ≤ stripDerivP h q p ∧ stripDerivP h q p ≤ MH + mH / 2)
    (hA_C0 : |waveAmp (vorticityPrimitive ω) s h q| ≤ C₀)
    (hvp_le : (∫ p in (0 : ℝ)..1,
      ((stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p) -
        waveAmp (vorticityPrimitive ω) s h q *
          ((laminarDerivProfile (vorticityPrimitive ω) s p) ^ 3 /
            laminarDispersionIntegral (vorticityPrimitive ω) s)) ^ 2) ≤
      MH ^ 3 * waveTransverseEnergy (vorticityPrimitive ω) s h q)
    (hvp_int : (∫ p in (0 : ℝ)..1,
      |(stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p) -
        waveAmp (vorticityPrimitive ω) s h q *
          ((laminarDerivProfile (vorticityPrimitive ω) s p) ^ 3 /
            laminarDispersionIntegral (vorticityPrimitive ω) s)|) ≤
      Real.sqrt (MH ^ 3) * Real.sqrt (waveTransverseEnergy (vorticityPrimitive ω) s h q)) :
    let Ω := vorticityPrimitive ω
    let A := waveAmp Ω s h q
    let Ev := waveTransverseEnergy Ω s h q
    let Mvp : ℝ := 1 + 2 * MH ^ 3 * C₀
    |(∫ p in (0 : ℝ)..1, (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 3 /
        (stripDerivP h q p * (laminarDerivProfile Ω s p) ^ 3)) -
        criticalCubicCoeff Ω s * A ^ 3| ≤
      (1 / mH ^ 4) * (3 * Mvp * MH ^ 3 * Ev +
        20 * MH ^ 6 * Real.sqrt (MH ^ 3) * (A ^ 2 * Real.sqrt Ev)) +
      (2 / mH ^ 5) * (128 * MH ^ 12 * A ^ 4 + 8 * Mvp ^ 2 * MH ^ 3 * Ev) := by
  intro Ω A Ev Mvp
  have hMH_pos : 0 < MH := hmH.trans_le hMH
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hIpos : 0 < laminarDispersionIntegral Ω s := by linarith
  have hHp_pos : ∀ p ∈ Icc (0 : ℝ) 1, 0 < laminarDerivProfile Ω s p :=
    fun p hp ↦ hmH.trans_le (hHp_b p hp).1
  obtain ⟨_, _, hcP⟩ := hh.continuousOn_slice_jet q
  let k3a : ℝ := 1 / mH ^ 4
  let k3b : ℝ := 2 / mH ^ 5
  set vp : ℝ → ℝ := fun p ↦ (stripDerivP h q p - laminarDerivProfile Ω s p) -
    A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)
  have hcvp : ContinuousOn vp (Icc (0 : ℝ) 1) :=
    (hcP.sub hcHp).sub (continuousOn_const.mul ((hcHp.pow 3).div_const _))
  have hβ_int : criticalCubicCoeff Ω s * A ^ 3 =
      ∫ p in (0 : ℝ)..1, (A ^ 3 * (laminarDispersionIntegral Ω s)⁻¹ ^ 3) *
        (laminarDerivProfile Ω s p) ^ 5 := by
    rw [intervalIntegral.integral_const_mul, criticalCubicCoeff_apply]; ring
  have hcwp : ContinuousOn (fun p ↦ stripDerivP h q p - laminarDerivProfile Ω s p) (Icc 0 1) :=
    hcP.sub hcHp
  have i_cub : IntervalIntegrable (fun p ↦ (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 3 /
      (stripDerivP h q p * (laminarDerivProfile Ω s p) ^ 3)) volume 0 1 :=
    ((hcwp.pow 3).div (hcP.mul (hcHp.pow 3)) fun p hp ↦
      mul_ne_zero (hh.stripDerivP_ne_zero hp)
        (pow_ne_zero 3 (hHp_pos p hp).ne')).intervalIntegrable_of_Icc zero_le_one
  have i_lead : IntervalIntegrable (fun p ↦ (A ^ 3 * (laminarDispersionIntegral Ω s)⁻¹ ^ 3) *
      (laminarDerivProfile Ω s p) ^ 5) volume 0 1 :=
    (continuousOn_const.mul (hcHp.pow 5)).intervalIntegrable_of_Icc zero_le_one
  rw [hβ_int, ← integral_sub i_cub i_lead]
  have hdiff_cont : ContinuousOn (fun p ↦
      (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 3 /
        (stripDerivP h q p * (laminarDerivProfile Ω s p) ^ 3) -
      (A ^ 3 * (laminarDispersionIntegral Ω s)⁻¹ ^ 3) * (laminarDerivProfile Ω s p) ^ 5)
      (Icc (0 : ℝ) 1) :=
    ((hcwp.pow 3).div (hcP.mul (hcHp.pow 3)) fun p hp ↦
      mul_ne_zero (hh.stripDerivP_ne_zero hp) (pow_ne_zero 3 (hHp_pos p hp).ne')).sub
      (continuousOn_const.mul (hcHp.pow 5))
  have hmaj_c : ContinuousOn (fun p ↦
      k3a * (3 * Mvp * vp p ^ 2 + 20 * MH ^ 6 * A ^ 2 * |vp p|) +
      k3b * (128 * MH ^ 12 * A ^ 4 + 8 * Mvp ^ 2 * vp p ^ 2)) (Icc (0 : ℝ) 1) :=
    (continuousOn_const.mul ((continuousOn_const.mul (hcvp.pow 2)).add
      (continuousOn_const.mul hcvp.abs))).add
      (continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul (hcvp.pow 2))))
  have hpt : ∀ p ∈ Icc (0 : ℝ) 1,
      |(stripDerivP h q p - laminarDerivProfile Ω s p) ^ 3 /
        (stripDerivP h q p * (laminarDerivProfile Ω s p) ^ 3) -
        (A ^ 3 * (laminarDispersionIntegral Ω s)⁻¹ ^ 3) * (laminarDerivProfile Ω s p) ^ 5| ≤
      k3a * (3 * Mvp * vp p ^ 2 + 20 * MH ^ 6 * A ^ 2 * |vp p|) +
      k3b * (128 * MH ^ 12 * A ^ 4 + 8 * Mvp ^ 2 * vp p ^ 2) := fun p hp ↦ by
    have hHp := hHp_pos p hp
    have hhp_pos : 0 < stripDerivP h q p := by linarith [(hhp_b p hp).1]
    set wp := stripDerivP h q p - laminarDerivProfile Ω s p
    set a0 := A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)
    have hhp_eq : stripDerivP h q p = laminarDerivProfile Ω s p + wp := by dsimp only [wp]; ring
    have hwp_eq : wp = a0 + vp p := by dsimp only [wp, a0, vp]; ring
    have hident : wp ^ 3 / (stripDerivP h q p * (laminarDerivProfile Ω s p) ^ 3) -
        (A ^ 3 * (laminarDispersionIntegral Ω s)⁻¹ ^ 3) * (laminarDerivProfile Ω s p) ^ 5 =
        vp p * (wp ^ 2 + wp * a0 + a0 ^ 2) / (laminarDerivProfile Ω s p) ^ 4 -
        wp ^ 4 / (stripDerivP h q p * (laminarDerivProfile Ω s p) ^ 4) := by
      have hvpe : vp p = wp - a0 := by linarith [hwp_eq]
      rw [hvpe]; dsimp only [a0]
      field_simp [hhp_pos.ne', hHp.ne', hIpos.ne']; rw [hhp_eq]; ring
    rw [hident]
    have hrat : (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s ≤ 2 * MH ^ 3 := by
      rw [div_le_iff₀ hIpos]
      have h3 : (laminarDerivProfile Ω s p) ^ 3 ≤ MH ^ 3 :=
        pow_le_pow_left₀ hHp.le (hHp_b p hp).2 3
      have hm := mul_le_mul_of_nonneg_left hI_lo (show (0 : ℝ) ≤ 2 * MH ^ 3 by positivity)
      linarith
    have hrat_nn : 0 ≤ (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s :=
      div_nonneg (pow_nonneg hHp.le 3) hIpos.le
    have ha0_abs : |a0| ≤ 2 * MH ^ 3 * |A| := by
      dsimp only [a0]; rw [abs_mul, abs_of_nonneg hrat_nn]
      have := mul_le_mul_of_nonneg_left hrat (abs_nonneg A); linarith
    have ha0_sq : a0 ^ 2 ≤ 4 * MH ^ 6 * A ^ 2 := by
      rw [← sq_abs]
      have := pow_le_pow_left₀ (abs_nonneg _) ha0_abs 2
      have hr : (2 * MH ^ 3 * |A|) ^ 2 = 4 * MH ^ 6 * A ^ 2 := by rw [mul_pow, sq_abs]; ring
      linarith
    have hwp_sm : |wp| ≤ 1 := by
      have hlt := hsmall q p hp
      linarith [abs_nonneg (h q p - laminarHeightProfile Ω s p), abs_nonneg (stripDerivQ h q p)]
    have hvp_bdd : |vp p| ≤ Mvp := by
      have h1 := abs_sub wp a0
      have hm := mul_le_mul_of_nonneg_left hA_C0 (show (0 : ℝ) ≤ 2 * MH ^ 3 by positivity)
      dsimp only [vp, Mvp]; linarith
    have ht1 : |vp p * (wp ^ 2 + wp * a0 + a0 ^ 2) / (laminarDerivProfile Ω s p) ^ 4| ≤
        k3a * (3 * Mvp * vp p ^ 2 + 20 * MH ^ 6 * A ^ 2 * |vp p|) := by
      rw [abs_div, abs_mul, abs_of_pos (pow_pos hHp 4)]
      have hq_nn : 0 ≤ wp ^ 2 + wp * a0 + a0 ^ 2 := by
        have h0 : 0 ≤ (wp + a0 / 2) ^ 2 + (3 / 4 : ℝ) * a0 ^ 2 := by positivity
        linarith
      have hq_le : wp ^ 2 + wp * a0 + a0 ^ 2 ≤ 3 * vp p ^ 2 + 5 * a0 ^ 2 := by
        rw [hwp_eq]
        have h1 : 0 ≤ (vp p - a0 / 2) ^ 2 + (3 / 4 : ℝ) * a0 ^ 2 := by positivity
        have h2 : 0 ≤ (vp p - a0) ^ 2 := sq_nonneg _
        linarith
      rw [abs_of_nonneg hq_nn]
      have hnum : |vp p| * (wp ^ 2 + wp * a0 + a0 ^ 2) ≤
          3 * Mvp * vp p ^ 2 + 20 * MH ^ 6 * A ^ 2 * |vp p| := by
        have h1 := mul_le_mul_of_nonneg_left hq_le (abs_nonneg (vp p))
        have h2 : |vp p| * (3 * vp p ^ 2) ≤ 3 * Mvp * vp p ^ 2 := by
          have := mul_le_mul_of_nonneg_right hvp_bdd (show (0 : ℝ) ≤ 3 * vp p ^ 2 by positivity)
          linarith
        have h3 : |vp p| * (5 * a0 ^ 2) ≤ 20 * MH ^ 6 * A ^ 2 * |vp p| := by
          have := mul_le_mul_of_nonneg_left ha0_sq (show (0 : ℝ) ≤ 5 * |vp p| by positivity)
          linarith
        linarith
      have hdiv := div_le_div₀ (by positivity) hnum (pow_pos hmH 4)
        (pow_le_pow_left₀ hmH.le (hHp_b p hp).1 4)
      have hr : (3 * Mvp * vp p ^ 2 + 20 * MH ^ 6 * A ^ 2 * |vp p|) / mH ^ 4 =
          k3a * (3 * Mvp * vp p ^ 2 + 20 * MH ^ 6 * A ^ 2 * |vp p|) := by
        dsimp only [k3a]; ring
      linarith
    have ht2 : |wp ^ 4 / (stripDerivP h q p * (laminarDerivProfile Ω s p) ^ 4)| ≤
        k3b * (128 * MH ^ 12 * A ^ 4 + 8 * Mvp ^ 2 * vp p ^ 2) := by
      rw [abs_of_nonneg
        (div_nonneg (by positivity) (mul_nonneg hhp_pos.le (pow_nonneg hHp.le 4)))]
      have hwp_tri : |wp| ≤ 2 * MH ^ 3 * |A| + |vp p| := by
        rw [hwp_eq]; linarith [abs_add_le a0 (vp p), ha0_abs]
      have hwp4 : wp ^ 4 ≤ 128 * MH ^ 12 * A ^ 4 + 8 * Mvp ^ 2 * vp p ^ 2 := by
        have h1 : |wp| ^ 4 ≤ (2 * MH ^ 3 * |A| + |vp p|) ^ 4 :=
          pow_le_pow_left₀ (abs_nonneg _) hwp_tri 4
        have h2 : (2 * MH ^ 3 * |A| + |vp p|) ^ 4 ≤
            8 * (2 * MH ^ 3 * |A|) ^ 4 + 8 * |vp p| ^ 4 := by
          set x := 2 * MH ^ 3 * |A|
          set y := |vp p|
          have h0 : 0 ≤ (x - y) ^ 2 * (7 * x ^ 2 + 10 * x * y + 7 * y ^ 2) := by positivity
          linarith
        have hwp_e : |wp| ^ 4 = wp ^ 4 := by
          rw [← abs_pow, abs_of_nonneg (by positivity)]
        have hA4_e : 8 * (2 * MH ^ 3 * |A|) ^ 4 = 128 * MH ^ 12 * A ^ 4 := by
          calc 8 * (2 * MH ^ 3 * |A|) ^ 4 = 128 * MH ^ 12 * (|A| ^ 2) ^ 2 := by ring
            _ = 128 * MH ^ 12 * (A ^ 2) ^ 2 := by rw [sq_abs]
            _ = 128 * MH ^ 12 * A ^ 4 := by ring
        have hvp4 : |vp p| ^ 4 ≤ Mvp ^ 2 * vp p ^ 2 := by
          have hs' : vp p ^ 2 ≤ Mvp ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hvp_bdd 2
          have heq : |vp p| ^ 4 = vp p ^ 2 * vp p ^ 2 := by
            calc |vp p| ^ 4 = (|vp p| ^ 2) ^ 2 := by ring
              _ = (vp p ^ 2) ^ 2 := by rw [sq_abs]
              _ = vp p ^ 2 * vp p ^ 2 := by ring
          rw [heq]; exact mul_le_mul_of_nonneg_right hs' (sq_nonneg _)
        rw [hwp_e] at h1; linarith
      have hden : mH ^ 5 / 2 ≤ stripDerivP h q p * (laminarDerivProfile Ω s p) ^ 4 := by
        have h1 := pow_le_pow_left₀ hmH.le (hHp_b p hp).1 4
        have h2 := mul_le_mul (hhp_b p hp).1 h1 (by positivity) hhp_pos.le
        linarith [show mH / 2 * mH ^ 4 = mH ^ 5 / 2 by ring]
      have hdiv := div_le_div₀ (by positivity) hwp4 (by positivity) hden
      have hr : (128 * MH ^ 12 * A ^ 4 + 8 * Mvp ^ 2 * vp p ^ 2) / (mH ^ 5 / 2) =
          k3b * (128 * MH ^ 12 * A ^ 4 + 8 * Mvp ^ 2 * vp p ^ 2) := by
        dsimp only [k3b]; field_simp [hmH.ne']
      linarith
    linarith [abs_sub (vp p * (wp ^ 2 + wp * a0 + a0 ^ 2) / (laminarDerivProfile Ω s p) ^ 4)
      (wp ^ 4 / (stripDerivP h q p * (laminarDerivProfile Ω s p) ^ 4))]
  have hint1 := (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    (integral_mono_on zero_le_one
      (hdiff_cont.abs.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      (hmaj_c.intervalIntegrable_of_Icc (μ := volume) zero_le_one) hpt)
  have ivp2 : IntervalIntegrable (fun p ↦ vp p ^ 2) volume 0 1 :=
    (hcvp.pow 2).intervalIntegrable_of_Icc zero_le_one
  have ivpa : IntervalIntegrable (fun p ↦ |vp p|) volume 0 1 :=
    hcvp.abs.intervalIntegrable_of_Icc zero_le_one
  have heval : (∫ p in (0 : ℝ)..1,
      (k3a * (3 * Mvp * vp p ^ 2 + 20 * MH ^ 6 * A ^ 2 * |vp p|) +
        k3b * (128 * MH ^ 12 * A ^ 4 + 8 * Mvp ^ 2 * vp p ^ 2))) =
      k3a * (3 * Mvp * (∫ p in (0 : ℝ)..1, vp p ^ 2) +
        20 * MH ^ 6 * A ^ 2 * (∫ p in (0 : ℝ)..1, |vp p|)) +
      k3b * (128 * MH ^ 12 * A ^ 4 + 8 * Mvp ^ 2 * (∫ p in (0 : ℝ)..1, vp p ^ 2)) := by
    have iL : IntervalIntegrable (fun p ↦ 3 * Mvp * vp p ^ 2 + 20 * MH ^ 6 * A ^ 2 * |vp p|)
        volume 0 1 := (ivp2.const_mul _).add (ivpa.const_mul _)
    have iR : IntervalIntegrable (fun p ↦ 128 * MH ^ 12 * A ^ 4 + 8 * Mvp ^ 2 * vp p ^ 2)
        volume 0 1 := intervalIntegrable_const.add (ivp2.const_mul _)
    rw [integral_add (iL.const_mul k3a) (iR.const_mul k3b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_add (ivp2.const_mul _) (ivpa.const_mul _),
      integral_add intervalIntegrable_const (ivp2.const_mul _),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [heval] at hint1
  have hm1 := mul_le_mul_of_nonneg_left hvp_le (show (0 : ℝ) ≤ k3a * (3 * Mvp) by positivity)
  have hm2 := mul_le_mul_of_nonneg_left hvp_int
    (show (0 : ℝ) ≤ k3a * (20 * MH ^ 6 * A ^ 2) by positivity)
  have hm3 := mul_le_mul_of_nonneg_left hvp_le (show (0 : ℝ) ≤ k3b * (8 * Mvp ^ 2) by positivity)
  dsimp only [k3a, k3b] at hint1 hm1 hm2 hm3
  linarith

/-- Private helper: slice bound on the kinetic denominator perturbation integral
$\int_0^1 h_q^2 (h_p - H_p) / (h_p H_p)\,dp$. -/
private lemma flowForce_kin_diff_rem {mH MH C₀ γ s ε : ℝ} {ω : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hmH : 0 < mH) (hMH : mH ≤ MH) (hC₀_pos : 0 < C₀)
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hI_lo : (1 / 2 : ℝ) ≤ laminarDispersionIntegral (vorticityPrimitive ω) s)
    (hHp_b : ∀ p ∈ Icc (0 : ℝ) 1, mH ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
      laminarDerivProfile (vorticityPrimitive ω) s p ≤ MH)
    (hε_1 : ε ≤ 1)
    (hh : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) h)
    (hsmall : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      |h q p - laminarHeightProfile (vorticityPrimitive ω) s p| + |stripDerivQ h q p| +
        |stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε)
    (q : ℝ)
    (hhp_b : ∀ p ∈ Icc (0 : ℝ) 1, mH / 2 ≤ stripDerivP h q p ∧ stripDerivP h q p ≤ MH + mH / 2)
    (hA_C0 : |waveAmp (vorticityPrimitive ω) s h q| ≤ C₀)
    (hEv_nn : 0 ≤ waveTransverseEnergy (vorticityPrimitive ω) s h q)
    (hEv_C0 : waveTransverseEnergy (vorticityPrimitive ω) s h q ≤ C₀)
    (hvq_le : (∫ p in (0 : ℝ)..1,
      (stripDerivQ h q p - centerAmp (vorticityPrimitive ω) s (stripDerivQ h) q *
        criticalMode (vorticityPrimitive ω) s p) ^ 2) ≤
      MH * waveTransverseEnergy (vorticityPrimitive ω) s h q)
    (hvp_int : (∫ p in (0 : ℝ)..1,
      |(stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p) -
        waveAmp (vorticityPrimitive ω) s h q *
          ((laminarDerivProfile (vorticityPrimitive ω) s p) ^ 3 /
            laminarDispersionIntegral (vorticityPrimitive ω) s)|) ≤
      Real.sqrt (MH ^ 3) * Real.sqrt (waveTransverseEnergy (vorticityPrimitive ω) s h q))
    (hAq_P : |centerAmp (vorticityPrimitive ω) s (stripDerivQ h) q| ≤
      C₀ * (|waveMomentum (vorticityPrimitive ω) s h q| +
        ε * Real.sqrt (waveTransverseEnergy (vorticityPrimitive ω) s h q)))
    (hwq_sq : (∫ p in (0 : ℝ)..1, (stripDerivQ h q p) ^ 2) ≤
      C₀ * (waveMomentum (vorticityPrimitive ω) s h q ^ 2 +
        waveTransverseEnergy (vorticityPrimitive ω) s h q)) :
    let Ω := vorticityPrimitive ω
    let A := waveAmp Ω s h q
    let P := waveMomentum Ω s h q
    let Ev := waveTransverseEnergy Ω s h q
    let Mvp : ℝ := 1 + 2 * MH ^ 3 * C₀
    |∫ p in (0 : ℝ)..1, (stripDerivQ h q p) ^ 2 *
        (stripDerivP h q p - laminarDerivProfile Ω s p) /
          (stripDerivP h q p * laminarDerivProfile Ω s p)| ≤
      (2 / mH ^ 2) * (2 * MH ^ 3 * C₀ * (P ^ 2 * |A| + C₀ * Ev) +
        4 * C₀ ^ 2 * Real.sqrt (MH ^ 3) * (P ^ 2 * Real.sqrt Ev + Real.sqrt C₀ * Ev) +
        2 * Mvp * MH * Ev) := by
  intro Ω A P Ev Mvp
  have hMH_pos : 0 < MH := hmH.trans_le hMH
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hcψ := continuousOn_criticalMode hΩ hs
  have hIpos : 0 < laminarDispersionIntegral Ω s := by linarith
  have hHp_pos : ∀ p ∈ Icc (0 : ℝ) 1, 0 < laminarDerivProfile Ω s p :=
    fun p hp ↦ hmH.trans_le (hHp_b p hp).1
  obtain ⟨_, hcQ, hcP⟩ := hh.continuousOn_slice_jet q
  let k4 : ℝ := 2 / mH ^ 2
  set Aq := centerAmp Ω s (stripDerivQ h) q
  set vq : ℝ → ℝ := fun p ↦ stripDerivQ h q p - Aq * criticalMode Ω s p
  set vp : ℝ → ℝ := fun p ↦ (stripDerivP h q p - laminarDerivProfile Ω s p) -
    A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)
  have hcvq : ContinuousOn vq (Icc (0 : ℝ) 1) := hcQ.sub (continuousOn_const.mul hcψ)
  have hcvp : ContinuousOn vp (Icc (0 : ℝ) 1) :=
    (hcP.sub hcHp).sub (continuousOn_const.mul ((hcHp.pow 3).div_const _))
  have hdiff_c : ContinuousOn (fun p ↦ (stripDerivQ h q p) ^ 2 *
      (stripDerivP h q p - laminarDerivProfile Ω s p) /
        (stripDerivP h q p * laminarDerivProfile Ω s p)) (Icc (0 : ℝ) 1) :=
    ((hcQ.pow 2).mul (hcP.sub hcHp)).div (hcP.mul hcHp) fun p hp ↦
      mul_ne_zero (hh.stripDerivP_ne_zero hp) (hHp_pos p hp).ne'
  have hmaj_c : ContinuousOn (fun p ↦ k4 * (2 * MH ^ 3 * |A| * (stripDerivQ h q p) ^ 2 +
      2 * Aq ^ 2 * |vp p| + 2 * Mvp * vq p ^ 2)) (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (((continuousOn_const.mul (hcQ.pow 2)).add
      (continuousOn_const.mul hcvp.abs)).add (continuousOn_const.mul (hcvq.pow 2)))
  have hpt : ∀ p ∈ Icc (0 : ℝ) 1,
      |(stripDerivQ h q p) ^ 2 * (stripDerivP h q p - laminarDerivProfile Ω s p) /
        (stripDerivP h q p * laminarDerivProfile Ω s p)| ≤
      k4 * (2 * MH ^ 3 * |A| * (stripDerivQ h q p) ^ 2 +
        2 * Aq ^ 2 * |vp p| + 2 * Mvp * vq p ^ 2) := fun p hp ↦ by
    have hHp := hHp_pos p hp
    have hhp_pos : 0 < stripDerivP h q p := by linarith [(hhp_b p hp).1]
    have hψb : criticalMode Ω s p ∈ Icc (0 : ℝ) 1 := criticalMode_mem_Icc hΩ hs hp
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_pos hhp_pos,
      abs_of_pos hHp]
    have hrat : (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s ≤ 2 * MH ^ 3 := by
      rw [div_le_iff₀ hIpos]
      have h3 : (laminarDerivProfile Ω s p) ^ 3 ≤ MH ^ 3 :=
        pow_le_pow_left₀ hHp.le (hHp_b p hp).2 3
      have hm := mul_le_mul_of_nonneg_left hI_lo (show (0 : ℝ) ≤ 2 * MH ^ 3 by positivity)
      linarith
    have hrat_nn : 0 ≤ (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s :=
      div_nonneg (pow_nonneg hHp.le 3) hIpos.le
    have hwp_tri : |stripDerivP h q p - laminarDerivProfile Ω s p| ≤
        2 * MH ^ 3 * |A| + |vp p| := by
      have heq : stripDerivP h q p - laminarDerivProfile Ω s p =
          A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s) + vp p := by
        dsimp only [vp]; ring
      rw [heq]
      have h1 := abs_add_le (A * ((laminarDerivProfile Ω s p) ^ 3 /
        laminarDispersionIntegral Ω s)) (vp p)
      rw [abs_mul, abs_of_nonneg hrat_nn] at h1
      have := mul_le_mul_of_nonneg_left hrat (abs_nonneg A); linarith
    have hvp_bdd : |vp p| ≤ Mvp := by
      have hwp_sm : |stripDerivP h q p - laminarDerivProfile Ω s p| ≤ 1 := by
        have hlt := hsmall q p hp
        linarith [abs_nonneg (h q p - laminarHeightProfile Ω s p),
          abs_nonneg (stripDerivQ h q p)]
      have h1 := abs_sub (stripDerivP h q p - laminarDerivProfile Ω s p)
        (A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s))
      rw [abs_mul, abs_of_nonneg hrat_nn] at h1
      have h2 : |A| * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s) ≤
          2 * MH ^ 3 * C₀ := by
        have := mul_le_mul hA_C0 hrat hrat_nn hC₀_pos.le; linarith
      dsimp only [vp, Mvp]; linarith
    have hwq2 : (stripDerivQ h q p) ^ 2 ≤ 2 * Aq ^ 2 + 2 * vq p ^ 2 := by
      have heq : stripDerivQ h q p = Aq * criticalMode Ω s p + vq p := by dsimp only [vq]; ring
      rw [heq]
      have h0 := sq_nonneg (Aq * criticalMode Ω s p - vq p)
      have hd : (Aq * criticalMode Ω s p - vq p) ^ 2 =
          2 * (Aq * criticalMode Ω s p) ^ 2 + 2 * vq p ^ 2 -
            (Aq * criticalMode Ω s p + vq p) ^ 2 := by ring
      have hψ2 : criticalMode Ω s p ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ hψb.1 hψb.2 2; simpa using this
      have hmul : (Aq * criticalMode Ω s p) ^ 2 ≤ Aq ^ 2 := by
        rw [mul_pow]; have := mul_le_mul_of_nonneg_left hψ2 (sq_nonneg Aq); linarith
      linarith
    have hnum : (stripDerivQ h q p) ^ 2 * |stripDerivP h q p - laminarDerivProfile Ω s p| ≤
        2 * MH ^ 3 * |A| * (stripDerivQ h q p) ^ 2 + 2 * Aq ^ 2 * |vp p| +
          2 * Mvp * vq p ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hwp_tri (sq_nonneg (stripDerivQ h q p))
      have h2 := mul_le_mul_of_nonneg_right hwq2 (abs_nonneg (vp p))
      have h3 := mul_le_mul_of_nonneg_left hvp_bdd (show (0 : ℝ) ≤ 2 * vq p ^ 2 by positivity)
      linarith
    have hden : mH ^ 2 / 2 ≤ stripDerivP h q p * laminarDerivProfile Ω s p := by
      have := mul_le_mul (hhp_b p hp).1 (hHp_b p hp).1 hmH.le hhp_pos.le; linarith
    have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
    have hr : (2 * MH ^ 3 * |A| * (stripDerivQ h q p) ^ 2 + 2 * Aq ^ 2 * |vp p| +
        2 * Mvp * vq p ^ 2) / (mH ^ 2 / 2) =
        k4 * (2 * MH ^ 3 * |A| * (stripDerivQ h q p) ^ 2 + 2 * Aq ^ 2 * |vp p| +
          2 * Mvp * vq p ^ 2) := by dsimp only [k4]; field_simp [hmH.ne']
    linarith
  have hint1 := (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    (integral_mono_on zero_le_one
      (hdiff_c.abs.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      (hmaj_c.intervalIntegrable_of_Icc (μ := volume) zero_le_one) hpt)
  have iwq2 : IntervalIntegrable (fun p ↦ (stripDerivQ h q p) ^ 2) volume 0 1 :=
    (hcQ.pow 2).intervalIntegrable_of_Icc zero_le_one
  have ivpa : IntervalIntegrable (fun p ↦ |vp p|) volume 0 1 :=
    hcvp.abs.intervalIntegrable_of_Icc zero_le_one
  have ivq2 : IntervalIntegrable (fun p ↦ vq p ^ 2) volume 0 1 :=
    (hcvq.pow 2).intervalIntegrable_of_Icc zero_le_one
  have heval : (∫ p in (0 : ℝ)..1, k4 * (2 * MH ^ 3 * |A| * (stripDerivQ h q p) ^ 2 +
      2 * Aq ^ 2 * |vp p| + 2 * Mvp * vq p ^ 2)) =
      k4 * (2 * MH ^ 3 * |A| * (∫ p in (0 : ℝ)..1, (stripDerivQ h q p) ^ 2) +
        2 * Aq ^ 2 * (∫ p in (0 : ℝ)..1, |vp p|) +
        2 * Mvp * (∫ p in (0 : ℝ)..1, vq p ^ 2)) := by
    have iA : IntervalIntegrable (fun p ↦ 2 * MH ^ 3 * |A| * (stripDerivQ h q p) ^ 2 +
        2 * Aq ^ 2 * |vp p|) volume 0 1 :=
      (iwq2.const_mul _).add (ivpa.const_mul _)
    rw [intervalIntegral.integral_const_mul, integral_add iA (ivq2.const_mul _),
      integral_add (iwq2.const_mul _) (ivpa.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [heval] at hint1
  have hAq2 : Aq ^ 2 ≤ 2 * C₀ ^ 2 * (P ^ 2 + Ev) := by
    have h1 : |Aq| ≤ C₀ * (|P| + Real.sqrt Ev) := by
      have hεs := mul_le_mul_of_nonneg_right hε_1 (Real.sqrt_nonneg Ev)
      have hmul := mul_le_mul_of_nonneg_left (add_le_add_left hεs |P|) hC₀_pos.le
      linarith [hAq_P]
    have h2 : |Aq| ^ 2 ≤ (C₀ * (|P| + Real.sqrt Ev)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : (|P| + Real.sqrt Ev) ^ 2 ≤ 2 * |P| ^ 2 + 2 * (Real.sqrt Ev) ^ 2 := by
      have := sq_nonneg (|P| - Real.sqrt Ev)
      have hd : (|P| - Real.sqrt Ev) ^ 2 =
          2 * |P| ^ 2 + 2 * (Real.sqrt Ev) ^ 2 - (|P| + Real.sqrt Ev) ^ 2 := by ring
      linarith
    rw [sq_abs, Real.sq_sqrt hEv_nn] at h3; rw [sq_abs] at h2
    have hm := mul_le_mul_of_nonneg_left h3 (sq_nonneg C₀)
    linarith [show (C₀ * (|P| + Real.sqrt Ev)) ^ 2 = C₀ ^ 2 * (|P| + Real.sqrt Ev) ^ 2 by ring]
  have hs1 : 2 * MH ^ 3 * |A| * (∫ p in (0 : ℝ)..1, (stripDerivQ h q p) ^ 2) ≤
      2 * MH ^ 3 * C₀ * (P ^ 2 * |A| + C₀ * Ev) := by
    have h1 := mul_le_mul_of_nonneg_left hwq_sq (show (0 : ℝ) ≤ 2 * MH ^ 3 * |A| by positivity)
    have h2 := mul_le_mul_of_nonneg_right hA_C0
      (show (0 : ℝ) ≤ 2 * MH ^ 3 * C₀ * Ev by positivity)
    linarith
  have hs2 : 2 * Aq ^ 2 * (∫ p in (0 : ℝ)..1, |vp p|) ≤
      4 * C₀ ^ 2 * Real.sqrt (MH ^ 3) * (P ^ 2 * Real.sqrt Ev + Real.sqrt C₀ * Ev) := by
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hAq2 zero_le_two) hvp_int
      (integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _) (by positivity)
    have hEv_sq : Ev * Real.sqrt Ev ≤ Real.sqrt C₀ * Ev := by
      have hs' := Real.sqrt_le_sqrt hEv_C0
      have := mul_le_mul_of_nonneg_left hs' hEv_nn
      linarith
    have h2 := mul_le_mul_of_nonneg_left hEv_sq
      (show (0 : ℝ) ≤ 4 * C₀ ^ 2 * Real.sqrt (MH ^ 3) by positivity)
    linarith
  have hs3 : 2 * Mvp * (∫ p in (0 : ℝ)..1, vq p ^ 2) ≤ 2 * Mvp * MH * Ev := by
    have := mul_le_mul_of_nonneg_left hvq_le (show (0 : ℝ) ≤ 2 * Mvp by positivity)
    linarith
  have hk4_nn : 0 ≤ k4 := by positivity
  have hcomb := mul_le_mul_of_nonneg_left (by linarith :
    2 * MH ^ 3 * |A| * (∫ p in (0 : ℝ)..1, (stripDerivQ h q p) ^ 2) +
      2 * Aq ^ 2 * (∫ p in (0 : ℝ)..1, |vp p|) +
      2 * Mvp * (∫ p in (0 : ℝ)..1, vq p ^ 2) ≤
    2 * MH ^ 3 * C₀ * (P ^ 2 * |A| + C₀ * Ev) +
      4 * C₀ ^ 2 * Real.sqrt (MH ^ 3) * (P ^ 2 * Real.sqrt Ev + Real.sqrt C₀ * Ev) +
      2 * Mvp * MH * Ev) hk4_nn
  dsimp only [k4] at hint1 hcomb
  linarith

/-- Exact relative flow-force reduction for a small-amplitude height solution on the supercritical
flow-force level $\mathcal{S}(h) = \sigma(s; R(s))$:
$|m_0^{-1} P^2 - \mu A^2 + \beta A^3| \le C ((\mu |A| + A^2 + P^2)\sqrt{E_v} + E_v + A^4 +
P^2 |A|)$. -/
theorem single_wave_flowForce_rem {mH MH m0Min : ℝ}
    (hmH : 0 < mH) (hMH : mH ≤ MH) (hm0Min : 0 < m0Min) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {γ : ℝ} {ω : ℝ → ℝ}, ContinuousOn ω (Icc (0 : ℝ) 1) → ∀ {s : ℝ},
        IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s →
        (1 / 2 : ℝ) ≤ laminarDispersionIntegral (vorticityPrimitive ω) s →
        laminarDispersionIntegral (vorticityPrimitive ω) s ≤ 1 →
        (∀ p ∈ Icc (0 : ℝ) 1,
          mH ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
            laminarDerivProfile (vorticityPrimitive ω) s p ≤ MH) →
        m0Min ≤ criticalModeNorm (vorticityPrimitive ω) s →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ min (mH / 2) (min 1 (m0Min * mH ^ 2 / 4)) →
        ∀ {h : ℝ → ℝ → ℝ},
        IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) h →
        waveFlowForce ω (laminarBernoulli (vorticityPrimitive ω) s) h =
          laminarAuxSigma (vorticityPrimitive ω) (laminarBernoulli (vorticityPrimitive ω) s) s →
        (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
          |h q p - laminarHeightProfile (vorticityPrimitive ω) s p| +
            |stripDerivQ h q p| +
            |stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε) →
        ∀ q : ℝ,
        let Ω := vorticityPrimitive ω
        |(criticalModeNorm Ω s)⁻¹ * waveMomentum Ω s h q ^ 2 -
            criticalExcess Ω s * waveAmp Ω s h q ^ 2 +
            criticalCubicCoeff Ω s * waveAmp Ω s h q ^ 3| ≤
          C * ((criticalExcess Ω s * |waveAmp Ω s h q| +
              waveAmp Ω s h q ^ 2 + waveMomentum Ω s h q ^ 2) *
              Real.sqrt (waveTransverseEnergy Ω s h q) +
            waveTransverseEnergy Ω s h q + waveAmp Ω s h q ^ 4 +
            waveMomentum Ω s h q ^ 2 * |waveAmp Ω s h q|) := by
  obtain ⟨C₀, hC₀_pos, hbasic⟩ := single_wave_basic_bounds hmH hMH hm0Min
  obtain ⟨C_EA, hCEA_pos, hEA_b⟩ := single_wave_EA_bound hmH hMH hm0Min
  have hMH_pos : 0 < MH := hmH.trans_le hMH
  let Mvp : ℝ := 1 + 2 * MH ^ 3 * C₀
  let k3a : ℝ := 1 / mH ^ 4
  let k3b : ℝ := 2 / mH ^ 5
  let k4 : ℝ := 2 / mH ^ 2
  let cSqrt : ℝ := 2 * Real.sqrt (MH ^ 3) + k3a * (20 * MH ^ 6 * Real.sqrt (MH ^ 3)) +
    m0Min⁻¹ * (4 * C_EA) + k4 * (4 * C₀ ^ 2 * Real.sqrt (MH ^ 3))
  let cEv : ℝ := 2 + MH ^ 3 + k3a * (3 * Mvp * MH ^ 3) + k3b * (8 * Mvp ^ 2 * MH ^ 3) +
    m0Min⁻¹ * (2 * C_EA * C₀ + 3 * C_EA ^ 2 * (4 * C₀ ^ 2 + C₀)) +
    k4 * (2 * MH ^ 3 * C₀ ^ 2 + 4 * C₀ ^ 2 * Real.sqrt (MH ^ 3) * Real.sqrt C₀ + 2 * Mvp * MH)
  let cA4 : ℝ := k3b * (128 * MH ^ 12)
  let cP2A : ℝ := m0Min⁻¹ * (2 * C_EA + 3 * C_EA ^ 2 * C₀) + k4 * (2 * MH ^ 3 * C₀)
  let C : ℝ := max (max cSqrt cEv) (max cA4 cP2A) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ cP2A := by positivity
    linarith [le_max_right cA4 cP2A, le_max_right (max cSqrt cEv) (max cA4 cP2A)]
  refine ⟨C, hC_pos, ?_⟩
  intro γ ω hω s hs hI_lo hI_hi hHp_b hm0_lo ε hε₀ hε_hi h hh hS hsmall q Ω
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hcψ := continuousOn_criticalMode hΩ hs
  have hIpos : 0 < laminarDispersionIntegral Ω s := by linarith
  have hHp_pos : ∀ p ∈ Icc (0 : ℝ) 1, 0 < laminarDerivProfile Ω s p :=
    fun p hp ↦ hmH.trans_le (hHp_b p hp).1
  have hm0_pos : 0 < criticalModeNorm Ω s := hm0Min.trans_le hm0_lo
  obtain ⟨_, hcQ, hcP⟩ := hh.continuousOn_slice_jet q
  have hε_1 : ε ≤ 1 := hε_hi.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨hhp_b, hA_b, _, hP_b, hEv_b, hvq_le, hvp_le, hAq_P, hwq_sq, _⟩ :=
    hbasic hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_hi hh hsmall q
  obtain ⟨hEv_nn, hv1_sq⟩ := slice_v1_sq_le_Ev hω hs hmH hHp_b hh q
  have hEA := hEA_b hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_hi hh hsmall q
  set A := waveAmp Ω s h q
  set Aq := centerAmp Ω s (stripDerivQ h) q
  set P := waveMomentum Ω s h q
  set Ev := waveTransverseEnergy Ω s h q
  set μ := criticalExcess Ω s
  set β := criticalCubicCoeff Ω s
  set v1 := transversePart Ω s (fun x p ↦ h x p - laminarHeightProfile Ω s p) q 1
  set vq : ℝ → ℝ := fun p ↦ stripDerivQ h q p - Aq * criticalMode Ω s p
  set vp : ℝ → ℝ := fun p ↦ (stripDerivP h q p - laminarDerivProfile Ω s p) -
    A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)
  have hμ_nn : 0 ≤ μ := by
    dsimp only [μ]; rw [criticalExcess_apply]
    have : 1 ≤ (laminarDispersionIntegral Ω s)⁻¹ := one_le_inv₀ hIpos |>.mpr hI_hi
    linarith
  have hA_C0 : |A| ≤ C₀ :=
    hA_b.trans (by have := mul_le_mul_of_nonneg_left hε_1 hC₀_pos.le; linarith)
  have hP_C0 : |P| ≤ C₀ :=
    hP_b.trans (by have := mul_le_mul_of_nonneg_left hε_1 hC₀_pos.le; linarith)
  have hEv_C0 : Ev ≤ C₀ := by
    have hε2 : ε ^ 2 ≤ 1 := by have := pow_le_pow_left₀ hε₀.le hε_1 2; simpa using this
    have := mul_le_mul_of_nonneg_left hε2 hC₀_pos.le
    linarith
  have hcvq : ContinuousOn vq (Icc (0 : ℝ) 1) := hcQ.sub (continuousOn_const.mul hcψ)
  have hcvp : ContinuousOn vp (Icc (0 : ℝ) 1) :=
    (hcP.sub hcHp).sub (continuousOn_const.mul ((hcHp.pow 3).div_const _))
  have hvp_int : (∫ p in (0 : ℝ)..1, |vp p|) ≤ Real.sqrt (MH ^ 3) * Real.sqrt Ev := by
    have hcs := abs_interval_mul_le_sqrt hcvp.abs (continuousOn_const (c := (1 : ℝ)))
    simp only [mul_one, sq_abs, one_pow, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, Real.sqrt_one] at hcs
    have hnn : 0 ≤ ∫ p in (0 : ℝ)..1, |vp p| := integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
    rw [abs_of_nonneg hnn] at hcs
    rw [← Real.sqrt_mul (pow_nonneg hMH_pos.le 3)]
    exact hcs.trans (Real.sqrt_le_sqrt hvp_le)
  have hEv_vp : (∫ p in (0 : ℝ)..1, vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) ≤ Ev := by
    rw [show Ev = ∫ p in (0 : ℝ)..1,
        (transversePart Ω s (fun x p' ↦ h x p' - laminarHeightProfile Ω s p') q p ^ 2 /
          laminarDerivProfile Ω s p + vq p ^ 2 / laminarDerivProfile Ω s p +
          vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) from rfl]
    have hcv : ContinuousOn (fun p ↦
        transversePart Ω s (fun x p' ↦ h x p' - laminarHeightProfile Ω s p') q p) (Icc 0 1) :=
      ((hh.continuousOn_slice_jet q).1.sub (continuousOn_laminarHeightProfile hΩ hs)).sub
        (continuousOn_const.mul hcψ)
    have hEv_c : ContinuousOn (fun p ↦
        transversePart Ω s (fun x p' ↦ h x p' - laminarHeightProfile Ω s p') q p ^ 2 /
          laminarDerivProfile Ω s p + vq p ^ 2 / laminarDerivProfile Ω s p +
          vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) (Icc (0 : ℝ) 1) :=
      (((hcv.pow 2).div hcHp fun _ hp ↦ (hHp_pos _ hp).ne').add
        ((hcvq.pow 2).div hcHp fun _ hp ↦ (hHp_pos _ hp).ne')).add
        ((hcvp.pow 2).div (hcHp.pow 3) fun _ hp ↦ pow_ne_zero 3 (hHp_pos _ hp).ne')
    have hvp_i : IntervalIntegrable (fun p ↦ vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3)
        volume 0 1 :=
      ((hcvp.pow 2).div (hcHp.pow 3) fun _ hp ↦
        pow_ne_zero 3 (hHp_pos _ hp).ne').intervalIntegrable_of_Icc zero_le_one
    refine integral_mono_on zero_le_one hvp_i
      (hEv_c.intervalIntegrable_of_Icc zero_le_one) fun p hp ↦ ?_
    have hHp := hHp_pos p hp
    have hnn : 0 ≤ transversePart Ω s (fun x p' ↦ h x p' - laminarHeightProfile Ω s p') q p ^ 2 /
        laminarDerivProfile Ω s p + vq p ^ 2 / laminarDerivProfile Ω s p := by positivity
    linarith
  have hEv_vq : (∫ p in (0 : ℝ)..1, vq p ^ 2 / laminarDerivProfile Ω s p) ≤ Ev := by
    rw [show Ev = ∫ p in (0 : ℝ)..1,
        (transversePart Ω s (fun x p' ↦ h x p' - laminarHeightProfile Ω s p') q p ^ 2 /
          laminarDerivProfile Ω s p + vq p ^ 2 / laminarDerivProfile Ω s p +
          vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) from rfl]
    have hcv : ContinuousOn (fun p ↦
        transversePart Ω s (fun x p' ↦ h x p' - laminarHeightProfile Ω s p') q p) (Icc 0 1) :=
      ((hh.continuousOn_slice_jet q).1.sub (continuousOn_laminarHeightProfile hΩ hs)).sub
        (continuousOn_const.mul hcψ)
    have hEv_c : ContinuousOn (fun p ↦
        transversePart Ω s (fun x p' ↦ h x p' - laminarHeightProfile Ω s p') q p ^ 2 /
          laminarDerivProfile Ω s p + vq p ^ 2 / laminarDerivProfile Ω s p +
          vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) (Icc (0 : ℝ) 1) :=
      (((hcv.pow 2).div hcHp fun _ hp ↦ (hHp_pos _ hp).ne').add
        ((hcvq.pow 2).div hcHp fun _ hp ↦ (hHp_pos _ hp).ne')).add
        ((hcvp.pow 2).div (hcHp.pow 3) fun _ hp ↦ pow_ne_zero 3 (hHp_pos _ hp).ne')
    refine integral_mono_on zero_le_one
      (((hcvq.pow 2).div hcHp fun _ hp ↦ (hHp_pos _ hp).ne').intervalIntegrable_of_Icc zero_le_one)
      (hEv_c.intervalIntegrable_of_Icc zero_le_one) fun p hp ↦ ?_
    have hHp := hHp_pos p hp
    have hnn : 0 ≤ transversePart Ω s (fun x p' ↦ h x p' - laminarHeightProfile Ω s p') q p ^ 2 /
        laminarDerivProfile Ω s p + vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3 := by positivity
    linarith
  -- Step 1: exact relative flow-force identity = 0
  have hrel := relative_flowForce_eq hω hs hh q
  dsimp only at hrel
  rw [hS, sub_self, mul_zero] at hrel
  have hquad := flowForce_quad_split hω hs hh q
  have hkin := flowForce_kinetic_orth hω hs hh q
  -- Term 1+2 remainder
  have hrem12 : |2 * μ * A * v1 + (∫ p in (0 : ℝ)..1, vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) -
      v1 ^ 2| ≤ 2 * Real.sqrt (MH ^ 3) * (μ * |A| * Real.sqrt Ev) + (1 + MH ^ 3) * Ev := by
    have hv1_abs : |v1| ≤ Real.sqrt (MH ^ 3) * Real.sqrt Ev := by
      rw [← Real.sqrt_mul (pow_nonneg hMH_pos.le 3), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hv1_sq
    have h1 : |2 * μ * A * v1| ≤ 2 * Real.sqrt (MH ^ 3) * (μ * |A| * Real.sqrt Ev) := by
      rw [abs_mul (2 * μ * A), abs_mul (2 * μ), abs_mul 2,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hμ_nn]
      have := mul_le_mul_of_nonneg_left hv1_abs (show (0 : ℝ) ≤ 2 * μ * |A| by positivity)
      linarith
    have h2 : |∫ p in (0 : ℝ)..1, vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3| ≤ Ev := by
      rw [abs_of_nonneg (integral_nonneg zero_le_one fun p hp ↦
        div_nonneg (sq_nonneg _) (pow_nonneg (hHp_pos p hp).le 3))]
      exact hEv_vp
    have h3 : |v1 ^ 2| ≤ MH ^ 3 * Ev := by rw [abs_of_nonneg (sq_nonneg _)]; exact hv1_sq
    have htri1 := abs_sub (2 * μ * A * v1 + ∫ p in (0 : ℝ)..1, vp p ^ 2 /
      (laminarDerivProfile Ω s p) ^ 3) (v1 ^ 2)
    have htri2 := abs_add_le (2 * μ * A * v1)
      (∫ p in (0 : ℝ)..1, vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3)
    linarith
  -- Term 3 remainder: |(∫ wp^3 / (hp * Hp^3)) - β * A^3|
  have hrem3 : |(∫ p in (0 : ℝ)..1, (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 3 /
      (stripDerivP h q p * (laminarDerivProfile Ω s p) ^ 3)) - β * A ^ 3| ≤
      k3a * (3 * Mvp * MH ^ 3 * Ev + 20 * MH ^ 6 * Real.sqrt (MH ^ 3) * (A ^ 2 * Real.sqrt Ev)) +
      k3b * (128 * MH ^ 12 * A ^ 4 + 8 * Mvp ^ 2 * MH ^ 3 * Ev) :=
    flowForce_cubic_rem hmH hMH hC₀_pos hω hs hI_lo hHp_b hε_1 hh hsmall q hhp_b hA_C0 hvp_le
      hvp_int
  -- Term 4 remainder: |(∫ wq^2 / hp) - m₀⁻¹ * P^2|
  have hrem4 : |(∫ p in (0 : ℝ)..1, (stripDerivQ h q p) ^ 2 / stripDerivP h q p) -
      (criticalModeNorm Ω s)⁻¹ * P ^ 2| ≤
      Ev +
      m0Min⁻¹ * (2 * C_EA * (P ^ 2 * |A| + (A ^ 2 + 2 * P ^ 2) * Real.sqrt Ev + C₀ * Ev) +
        3 * C_EA ^ 2 * (C₀ * P ^ 2 * |A| + (4 * C₀ ^ 2 + C₀) * Ev)) +
      k4 * (2 * MH ^ 3 * C₀ * (P ^ 2 * |A| + C₀ * Ev) +
        4 * C₀ ^ 2 * Real.sqrt (MH ^ 3) * (P ^ 2 * Real.sqrt Ev + Real.sqrt C₀ * Ev) +
        2 * Mvp * MH * Ev) := by
    have i_hp : IntervalIntegrable (fun p ↦ (stripDerivQ h q p) ^ 2 / stripDerivP h q p)
        volume 0 1 := by
      have hc := (hcQ.pow 2).div hcP fun _ hp ↦ hh.stripDerivP_ne_zero hp
      exact hc.intervalIntegrable_of_Icc zero_le_one
    have i_Hp : IntervalIntegrable (fun p ↦ (stripDerivQ h q p) ^ 2 / laminarDerivProfile Ω s p)
        volume 0 1 :=
      ((hcQ.pow 2).div hcHp fun p hp ↦ (hHp_pos p hp).ne').intervalIntegrable_of_Icc zero_le_one
    have i_diff : IntervalIntegrable (fun p ↦ (stripDerivQ h q p) ^ 2 *
        (stripDerivP h q p - laminarDerivProfile Ω s p) /
          (stripDerivP h q p * laminarDerivProfile Ω s p)) volume 0 1 :=
      (((hcQ.pow 2).mul (hcP.sub hcHp)).div (hcP.mul hcHp) fun p hp ↦
        mul_ne_zero (hh.stripDerivP_ne_zero hp) (hHp_pos p hp).ne').intervalIntegrable_of_Icc
        zero_le_one
    have hsplit_kin : (∫ p in (0 : ℝ)..1, (stripDerivQ h q p) ^ 2 / stripDerivP h q p) =
        (∫ p in (0 : ℝ)..1, (stripDerivQ h q p) ^ 2 / laminarDerivProfile Ω s p) -
        (∫ p in (0 : ℝ)..1, (stripDerivQ h q p) ^ 2 *
          (stripDerivP h q p - laminarDerivProfile Ω s p) /
            (stripDerivP h q p * laminarDerivProfile Ω s p)) := by
      rw [← integral_sub i_Hp i_diff]
      refine integral_congr fun p hp ↦ ?_
      rw [uIcc_of_le zero_le_one] at hp
      have h1 := hh.stripDerivP_ne_zero (q := q) hp
      have h2 := (hHp_pos p hp).ne'
      field_simp [h1, h2]; ring
    have hm0eq := (single_wave_derivs_and_cont hω hs hh).2.1 q
    have hAq_diff : criticalModeNorm Ω s * Aq ^ 2 - (criticalModeNorm Ω s)⁻¹ * P ^ 2 =
        (criticalModeNorm Ω s)⁻¹ * (2 * P * waveAmpError Ω s h q + waveAmpError Ω s h q ^ 2) := by
      have h1 : criticalModeNorm Ω s * Aq = P + waveAmpError Ω s h q := hm0eq
      have h2 : criticalModeNorm Ω s * Aq ^ 2 =
          (criticalModeNorm Ω s)⁻¹ * (criticalModeNorm Ω s * Aq) ^ 2 := by
        field_simp [hm0_pos.ne']
      rw [h2, h1]; ring
    have hAq_err : |criticalModeNorm Ω s * Aq ^ 2 - (criticalModeNorm Ω s)⁻¹ * P ^ 2| ≤
        m0Min⁻¹ * (2 * C_EA * (P ^ 2 * |A| + (A ^ 2 + 2 * P ^ 2) * Real.sqrt Ev + C₀ * Ev) +
          3 * C_EA ^ 2 * (C₀ * P ^ 2 * |A| + (4 * C₀ ^ 2 + C₀) * Ev)) := by
      rw [hAq_diff, abs_mul, abs_of_pos (inv_pos.mpr hm0_pos)]
      have hinv : (criticalModeNorm Ω s)⁻¹ ≤ m0Min⁻¹ :=
        (inv_le_inv₀ hm0_pos hm0Min).mpr hm0_lo
      have h2P : |2 * P * waveAmpError Ω s h q| ≤
          2 * C_EA * (P ^ 2 * |A| + (A ^ 2 + 2 * P ^ 2) * Real.sqrt Ev + C₀ * Ev) := by
        rw [abs_mul (2 * P), abs_mul 2, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 := mul_le_mul_of_nonneg_left hEA (show (0 : ℝ) ≤ 2 * |P| by positivity)
        have hAP : |P| * ((|A| + |P|) * Real.sqrt Ev) ≤ (A ^ 2 + 2 * P ^ 2) * Real.sqrt Ev := by
          have h0 : |A| * |P| ≤ A ^ 2 + P ^ 2 := by
            have := sq_nonneg (|A| - |P|)
            have hd : (|A| - |P|) ^ 2 = A ^ 2 - 2 * |A| * |P| + P ^ 2 := by
              calc (|A| - |P|) ^ 2 = |A| ^ 2 - 2 * |A| * |P| + |P| ^ 2 := by ring
                _ = A ^ 2 - 2 * |A| * |P| + P ^ 2 := by rw [sq_abs, sq_abs]
            have : 0 ≤ A ^ 2 + P ^ 2 := by positivity
            linarith
          have hP2 : |P| * |P| = P ^ 2 := by rw [← sq, sq_abs]
          have hsum : |P| * (|A| + |P|) ≤ A ^ 2 + 2 * P ^ 2 := by linarith
          have := mul_le_mul_of_nonneg_right hsum (Real.sqrt_nonneg Ev)
          linarith
        have hPEv : |P| * Ev ≤ C₀ * Ev := mul_le_mul_of_nonneg_right hP_C0 hEv_nn
        have hP2A : |P| * (|A| * |P|) = P ^ 2 * |A| := by
          calc |P| * (|A| * |P|) = |P| ^ 2 * |A| := by ring
            _ = P ^ 2 * |A| := by rw [sq_abs]
        have h2C : 0 ≤ 2 * C_EA := by positivity
        have hcomb : |P| * (|A| * |P| + (|A| + |P|) * Real.sqrt Ev + Ev) ≤
            P ^ 2 * |A| + (A ^ 2 + 2 * P ^ 2) * Real.sqrt Ev + C₀ * Ev := by linarith
        have := mul_le_mul_of_nonneg_left hcomb h2C
        linarith
      have hEA2 : waveAmpError Ω s h q ^ 2 ≤
          3 * C_EA ^ 2 * (C₀ * P ^ 2 * |A| + (4 * C₀ ^ 2 + C₀) * Ev) := by
        rw [← sq_abs]
        have h1 : |waveAmpError Ω s h q| ^ 2 ≤
            (C_EA * (|A| * |P| + (|A| + |P|) * Real.sqrt Ev + Ev)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hEA 2
        have h3sq : ∀ x y z : ℝ, (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := fun x y z ↦ by
          have : 0 ≤ (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 := by positivity
          linarith
        have h2 := h3sq (|A| * |P|) ((|A| + |P|) * Real.sqrt Ev) Ev
        have ht1 : (|A| * |P|) ^ 2 ≤ C₀ * P ^ 2 * |A| := by
          have heq : (|A| * |P|) ^ 2 = |A| * (P ^ 2 * |A|) := by rw [mul_pow, sq_abs P]; ring
          have hm := mul_le_mul_of_nonneg_right hA_C0 (show (0 : ℝ) ≤ P ^ 2 * |A| by positivity)
          linarith only [heq, hm]
        have ht2 : ((|A| + |P|) * Real.sqrt Ev) ^ 2 ≤ 4 * C₀ ^ 2 * Ev := by
          rw [mul_pow, Real.sq_sqrt hEv_nn]
          have hsum : (|A| + |P|) ^ 2 ≤ (2 * C₀) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith only [hA_C0, hP_C0]) 2
          have := mul_le_mul_of_nonneg_right hsum hEv_nn
          linarith only [this, show (2 * C₀) ^ 2 = 4 * C₀ ^ 2 by ring]
        have ht3 : Ev ^ 2 ≤ C₀ * Ev := by
          have := mul_le_mul_of_nonneg_right hEv_C0 hEv_nn
          linarith only [this, show Ev * Ev = Ev ^ 2 by ring]
        have hc : 0 ≤ 3 * C_EA ^ 2 := by positivity
        have hcomb : (|A| * |P|) ^ 2 + ((|A| + |P|) * Real.sqrt Ev) ^ 2 + Ev ^ 2 ≤
            C₀ * P ^ 2 * |A| + (4 * C₀ ^ 2 + C₀) * Ev := by linarith only [ht1, ht2, ht3]
        have hmul := mul_le_mul_of_nonneg_left hcomb hc
        have heq1 : (C_EA * (|A| * |P| + (|A| + |P|) * Real.sqrt Ev + Ev)) ^ 2 =
            C_EA ^ 2 * (|A| * |P| + (|A| + |P|) * Real.sqrt Ev + Ev) ^ 2 := by ring
        have hmul2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg C_EA)
        linarith only [h1, heq1, hmul2, hmul]
      have htri := abs_add_le (2 * P * waveAmpError Ω s h q) (waveAmpError Ω s h q ^ 2)
      rw [abs_of_nonneg (sq_nonneg (waveAmpError Ω s h q))] at htri
      exact mul_le_mul hinv (by linarith only [htri, h2P, hEA2]) (abs_nonneg _)
        (inv_nonneg.mpr hm0Min.le)
    have hdiff_err : |∫ p in (0 : ℝ)..1, (stripDerivQ h q p) ^ 2 *
        (stripDerivP h q p - laminarDerivProfile Ω s p) /
          (stripDerivP h q p * laminarDerivProfile Ω s p)| ≤
        k4 * (2 * MH ^ 3 * C₀ * (P ^ 2 * |A| + C₀ * Ev) +
          4 * C₀ ^ 2 * Real.sqrt (MH ^ 3) * (P ^ 2 * Real.sqrt Ev + Real.sqrt C₀ * Ev) +
          2 * Mvp * MH * Ev) :=
      flowForce_kin_diff_rem hmH hMH hC₀_pos hω hs hI_lo hHp_b hε_1 hh hsmall q hhp_b hA_C0
        hEv_nn hEv_C0 hvq_le hvp_int hAq_P hwq_sq
    have heq4 : (∫ p in (0 : ℝ)..1, (stripDerivQ h q p) ^ 2 / stripDerivP h q p) -
        (criticalModeNorm Ω s)⁻¹ * P ^ 2 =
        (∫ p in (0 : ℝ)..1, vq p ^ 2 / laminarDerivProfile Ω s p) +
        (criticalModeNorm Ω s * Aq ^ 2 - (criticalModeNorm Ω s)⁻¹ * P ^ 2) -
        (∫ p in (0 : ℝ)..1, (stripDerivQ h q p) ^ 2 *
          (stripDerivP h q p - laminarDerivProfile Ω s p) /
            (stripDerivP h q p * laminarDerivProfile Ω s p)) := by
      rw [hsplit_kin, hkin]; ring
    rw [heq4]
    have htri1 := abs_sub ((∫ p in (0 : ℝ)..1, vq p ^ 2 / laminarDerivProfile Ω s p) +
      (criticalModeNorm Ω s * Aq ^ 2 - (criticalModeNorm Ω s)⁻¹ * P ^ 2))
      (∫ p in (0 : ℝ)..1, (stripDerivQ h q p) ^ 2 *
        (stripDerivP h q p - laminarDerivProfile Ω s p) /
          (stripDerivP h q p * laminarDerivProfile Ω s p))
    have htri2 := abs_add_le (∫ p in (0 : ℝ)..1, vq p ^ 2 / laminarDerivProfile Ω s p)
      (criticalModeNorm Ω s * Aq ^ 2 - (criticalModeNorm Ω s)⁻¹ * P ^ 2)
    have hvq_abs : |∫ p in (0 : ℝ)..1, vq p ^ 2 / laminarDerivProfile Ω s p| ≤ Ev := by
      rw [abs_of_nonneg (integral_nonneg zero_le_one fun p hp ↦
        div_nonneg (sq_nonneg _) (hHp_pos p hp).le)]
      exact hEv_vq
    linarith only [htri1, htri2, hvq_abs, hAq_err, hdiff_err]
  -- Combine all 4 terms
  have hmain : (criticalModeNorm Ω s)⁻¹ * P ^ 2 - μ * A ^ 2 + β * A ^ 3 =
      (2 * μ * A * v1 + (∫ p in (0 : ℝ)..1, vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) - v1 ^ 2) -
      ((∫ p in (0 : ℝ)..1, (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 3 /
        (stripDerivP h q p * (laminarDerivProfile Ω s p) ^ 3)) - β * A ^ 3) -
      ((∫ p in (0 : ℝ)..1, (stripDerivQ h q p) ^ 2 / stripDerivP h q p) -
        (criticalModeNorm Ω s)⁻¹ * P ^ 2) := by
    linarith only [hrel, hquad]
  have habs_all : |(criticalModeNorm Ω s)⁻¹ * P ^ 2 - μ * A ^ 2 + β * A ^ 3| ≤
      cSqrt * ((μ * |A| + A ^ 2 + P ^ 2) * Real.sqrt Ev) + cEv * Ev + cA4 * A ^ 4 +
      cP2A * (P ^ 2 * |A|) := by
    rw [hmain]
    have ht1 := abs_sub
      ((2 * μ * A * v1 + (∫ p in (0 : ℝ)..1, vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) - v1 ^ 2) -
        ((∫ p in (0 : ℝ)..1, (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 3 /
          (stripDerivP h q p * (laminarDerivProfile Ω s p) ^ 3)) - β * A ^ 3))
      ((∫ p in (0 : ℝ)..1, (stripDerivQ h q p) ^ 2 / stripDerivP h q p) -
        (criticalModeNorm Ω s)⁻¹ * P ^ 2)
    have ht2 := abs_sub
      (2 * μ * A * v1 + (∫ p in (0 : ℝ)..1, vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) - v1 ^ 2)
      ((∫ p in (0 : ℝ)..1, (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 3 /
        (stripDerivP h q p * (laminarDerivProfile Ω s p) ^ 3)) - β * A ^ 3)
    have hnn_μA : 0 ≤ μ * |A| * Real.sqrt Ev := by positivity
    have hnn_A2 : 0 ≤ A ^ 2 * Real.sqrt Ev := by positivity
    have hnn_P2 : 0 ≤ P ^ 2 * Real.sqrt Ev := by positivity
    have h1 : 0 ≤ 2 * Real.sqrt (MH ^ 3) := by positivity
    have h2 : 0 ≤ k3a * (20 * MH ^ 6 * Real.sqrt (MH ^ 3)) := by positivity
    have h4 : 0 ≤ k4 * (4 * C₀ ^ 2 * Real.sqrt (MH ^ 3)) := by positivity
    have hsqrt_le :
        2 * Real.sqrt (MH ^ 3) * (μ * |A| * Real.sqrt Ev) +
        k3a * (20 * MH ^ 6 * Real.sqrt (MH ^ 3) * (A ^ 2 * Real.sqrt Ev)) +
        m0Min⁻¹ * (2 * C_EA * ((A ^ 2 + 2 * P ^ 2) * Real.sqrt Ev)) +
        k4 * (4 * C₀ ^ 2 * Real.sqrt (MH ^ 3) * (P ^ 2 * Real.sqrt Ev)) ≤
        cSqrt * ((μ * |A| + A ^ 2 + P ^ 2) * Real.sqrt Ev) := by
      have ha1 : 2 * Real.sqrt (MH ^ 3) * (μ * |A| * Real.sqrt Ev) ≤
          2 * Real.sqrt (MH ^ 3) * ((μ * |A| + A ^ 2 + P ^ 2) * Real.sqrt Ev) :=
        mul_le_mul_of_nonneg_left (by linarith only [hnn_A2, hnn_P2]) h1
      have ha2 : k3a * (20 * MH ^ 6 * Real.sqrt (MH ^ 3) * (A ^ 2 * Real.sqrt Ev)) ≤
          k3a * (20 * MH ^ 6 * Real.sqrt (MH ^ 3)) *
            ((μ * |A| + A ^ 2 + P ^ 2) * Real.sqrt Ev) := by
        have := mul_le_mul_of_nonneg_left (by linarith only [hnn_μA, hnn_P2] :
          A ^ 2 * Real.sqrt Ev ≤ (μ * |A| + A ^ 2 + P ^ 2) * Real.sqrt Ev) h2
        linarith only [this]
      have ha3 : m0Min⁻¹ * (2 * C_EA * ((A ^ 2 + 2 * P ^ 2) * Real.sqrt Ev)) ≤
          m0Min⁻¹ * (4 * C_EA) * ((μ * |A| + A ^ 2 + P ^ 2) * Real.sqrt Ev) := by
        have hstep : (A ^ 2 + 2 * P ^ 2) * Real.sqrt Ev ≤
            2 * ((μ * |A| + A ^ 2 + P ^ 2) * Real.sqrt Ev) := by
          linarith only [hnn_μA, hnn_A2]
        have := mul_le_mul_of_nonneg_left hstep (show (0 : ℝ) ≤ m0Min⁻¹ * (2 * C_EA) by positivity)
        linarith only [this]
      have ha4 : k4 * (4 * C₀ ^ 2 * Real.sqrt (MH ^ 3) * (P ^ 2 * Real.sqrt Ev)) ≤
          k4 * (4 * C₀ ^ 2 * Real.sqrt (MH ^ 3)) * ((μ * |A| + A ^ 2 + P ^ 2) * Real.sqrt Ev) := by
        have := mul_le_mul_of_nonneg_left (by linarith only [hnn_μA, hnn_A2] :
          P ^ 2 * Real.sqrt Ev ≤ (μ * |A| + A ^ 2 + P ^ 2) * Real.sqrt Ev) h4
        linarith only [this]
      have hcS_eq : cSqrt * ((μ * |A| + A ^ 2 + P ^ 2) * Real.sqrt Ev) =
          (2 * Real.sqrt (MH ^ 3) + k3a * (20 * MH ^ 6 * Real.sqrt (MH ^ 3)) +
            m0Min⁻¹ * (4 * C_EA) + k4 * (4 * C₀ ^ 2 * Real.sqrt (MH ^ 3))) *
            ((μ * |A| + A ^ 2 + P ^ 2) * Real.sqrt Ev) := rfl
      linarith only [ha1, ha2, ha3, ha4, hcS_eq]
    have hcoeff_eq :
        (1 + MH ^ 3) * Ev + k3a * (3 * Mvp * MH ^ 3 * Ev) +
          k3b * (128 * MH ^ 12 * A ^ 4 + 8 * Mvp ^ 2 * MH ^ 3 * Ev) +
          (Ev + m0Min⁻¹ * (2 * C_EA * (P ^ 2 * |A| + C₀ * Ev) +
            3 * C_EA ^ 2 * (C₀ * P ^ 2 * |A| + (4 * C₀ ^ 2 + C₀) * Ev)) +
          k4 * (2 * MH ^ 3 * C₀ * (P ^ 2 * |A| + C₀ * Ev) +
            4 * C₀ ^ 2 * Real.sqrt (MH ^ 3) * (Real.sqrt C₀ * Ev) + 2 * Mvp * MH * Ev)) =
        cEv * Ev + cA4 * A ^ 4 + cP2A * (P ^ 2 * |A|) := by
      dsimp only [cEv, cA4, cP2A]; ring
    linarith only [ht1, ht2, hrem12, hrem3, hrem4, hsqrt_le, hcoeff_eq]
  have hcSqrt_le : cSqrt ≤ C :=
    (le_max_left cSqrt cEv).trans ((le_max_left _ (max cA4 cP2A)).trans (by linarith only))
  have hcEv_le : cEv ≤ C :=
    (le_max_right cSqrt cEv).trans ((le_max_left _ (max cA4 cP2A)).trans (by linarith only))
  have hcA4_le : cA4 ≤ C :=
    (le_max_left cA4 cP2A).trans ((le_max_right (max cSqrt cEv) _).trans (by linarith only))
  have hcP2A_le : cP2A ≤ C :=
    (le_max_right cA4 cP2A).trans ((le_max_right (max cSqrt cEv) _).trans (by linarith only))
  have h1 := mul_le_mul_of_nonneg_right hcSqrt_le
    (show (0 : ℝ) ≤ (μ * |A| + A ^ 2 + P ^ 2) * Real.sqrt Ev by positivity)
  have h2 := mul_le_mul_of_nonneg_right hcEv_le hEv_nn
  have h3 := mul_le_mul_of_nonneg_right hcA4_le (by positivity : (0 : ℝ) ≤ A ^ 4)
  have h4 := mul_le_mul_of_nonneg_right hcP2A_le (by positivity : (0 : ℝ) ≤ P ^ 2 * |A|)
  linarith only [habs_all, h1, h2, h3, h4,
    show C * ((μ * |A| + A ^ 2 + P ^ 2) * Real.sqrt Ev + Ev + A ^ 4 + P ^ 2 * |A|) =
      C * ((μ * |A| + A ^ 2 + P ^ 2) * Real.sqrt Ev) + C * Ev + C * A ^ 4 + C * (P ^ 2 * |A|) by
      ring]

end FlowForceReduction

end WaterWave
