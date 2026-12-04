module

public import PaperLib.Analysis.RotationalWaterWaves.CriticalDiffTerms

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Difference-System Flow-Force Remainder Bounds

This module derives the exact single-wave and two-wave difference flow-force Hamiltonian identities
for Dubreil--Jacotin height solutions at a near-critical speed $s$ on the supercritical flow-force
level, together with weighted $L^2$ Cauchy--Schwarz difference bounds and the slicewise remainder
estimate for two small-amplitude supercritical solutions.

## Main declarations

- `WaterWave.diff_flowForce_quad_split`: exact quadratic-plus-boundary decomposition of the
  relative flow-force integral.
- `WaterWave.diff_flowForce_kinetic_orth`: orthogonal decomposition of the horizontal kinetic
  energy into the critical mode and transverse remainder.
- `WaterWave.single_wave_flowForce_exact`: exact single-wave reduced flow-force identity on the
  supercritical flow-force level.
- `WaterWave.diff_flowForce_exact`: exact two-wave difference identity for the reduced flow-force
  Hamiltonian with no small-amplitude scaling assumptions.
- `WaterWave.diff_weighted_sq_integral_bound`: Cauchy--Schwarz bound for weighted $L^2$ integrals
  on $[0, 1]$.
- `WaterWave.diff_flowForce_slice_bound`: uniform slicewise remainder bound for the difference of
  the reduced flow-force Hamiltonians of two small-amplitude supercritical solutions.
-/

namespace WaterWave

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

section DifferenceFlowForce

/-- Exact quadratic-plus-boundary split in `relative_flowForce_eq`. -/
public theorem diff_flowForce_quad_split {γ : ℝ} {ω : ℝ → ℝ}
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
    have hv0 : transversePart Ω s
        (fun x p'' ↦ h x p'' - laminarHeightProfile Ω s p'') q 0 = 0 := by
      simp only [transversePart_apply, hh.bot_zero q, laminarHeightProfile_zero,
        criticalMode_zero, sub_self, mul_zero]
    linarith
  have hi1 : IntervalIntegrable
      (fun p ↦ (A ^ 2 / laminarDispersionIntegral Ω s ^ 2) * (laminarDerivProfile Ω s p) ^ 3)
      volume 0 1 := (continuousOn_const.mul (hcHp.pow 3)).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun p ↦ (2 * A / laminarDispersionIntegral Ω s) * vp p)
      volume 0 1 := (continuousOn_const.mul hcvp).intervalIntegrable_of_Icc zero_le_one
  have hi3 : IntervalIntegrable
      (fun p ↦ vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) volume 0 1 :=
    ((hcvp.pow 2).div (hcHp.pow 3) fun _ hp ↦ pow_ne_zero 3 (hHp_ne _ hp))
      |>.intervalIntegrable_of_Icc zero_le_one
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

/-- Orthogonal horizontal-kinetic split
$\int_0^1 \frac{h_q^2}{H_p}\,dp = m_0(s) A'(q)^2 + \int_0^1 \frac{v_q^2}{H_p}\,dp$. -/
public theorem diff_flowForce_kinetic_orth {γ : ℝ} {ω : ℝ → ℝ}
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
  have horth : (∫ p in (0 : ℝ)..1,
      vq p * criticalMode Ω s p / laminarDerivProfile Ω s p) = 0 := by
    have i1 : IntervalIntegrable (fun p ↦
        stripDerivQ h q p * criticalMode Ω s p / laminarDerivProfile Ω s p) volume 0 1 :=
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

/-- Exact single-wave reduced flow-force identity on the supercritical flow-force level. -/
public theorem single_wave_flowForce_exact {γ : ℝ} {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) h)
    (hS : waveFlowForce ω (laminarBernoulli (vorticityPrimitive ω) s) h =
      laminarAuxSigma (vorticityPrimitive ω) (laminarBernoulli (vorticityPrimitive ω) s) s)
    (q : ℝ) :
    let Ω := vorticityPrimitive ω
    let A := waveAmp Ω s h q
    let Aq := centerAmp Ω s (stripDerivQ h) q
    let P := waveMomentum Ω s h q
    let EA := waveAmpError Ω s h q
    let v1 := transversePart Ω s (fun x p ↦ h x p - laminarHeightProfile Ω s p) q 1
    let vp : ℝ → ℝ := fun p ↦ (stripDerivP h q p - laminarDerivProfile Ω s p) -
      A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)
    let vq : ℝ → ℝ := fun p ↦ stripDerivQ h q p - Aq * criticalMode Ω s p
    (criticalModeNorm Ω s)⁻¹ * P ^ 2 - criticalExcess Ω s * A ^ 2 +
        criticalCubicCoeff Ω s * A ^ 3 =
      2 * criticalExcess Ω s * A * v1 - v1 ^ 2 +
        (∫ p in (0 : ℝ)..1, vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) -
        (∫ p in (0 : ℝ)..1, vq p ^ 2 / laminarDerivProfile Ω s p) -
        (criticalModeNorm Ω s)⁻¹ * (2 * P * EA + EA ^ 2) -
        (∫ p in (0 : ℝ)..1, ((stripDerivP h q p - laminarDerivProfile Ω s p) ^ 3 -
          (A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 3) /
          (laminarDerivProfile Ω s p) ^ 4) +
        (∫ p in (0 : ℝ)..1, (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 4 /
          (stripDerivP h q p * (laminarDerivProfile Ω s p) ^ 4)) +
        (∫ p in (0 : ℝ)..1, (stripDerivQ h q p) ^ 2 *
          (stripDerivP h q p - laminarDerivProfile Ω s p) /
          (stripDerivP h q p * laminarDerivProfile Ω s p)) := by
  intro Ω A Aq P EA v1 vp vq
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hIpos : 0 < laminarDispersionIntegral Ω s := laminarDispersionIntegral_pos hΩ hs
  have hHp_pos : ∀ p ∈ Icc (0 : ℝ) 1, 0 < laminarDerivProfile Ω s p :=
    fun _ hp ↦ laminarDerivProfile_pos (hs.radicand_pos hp)
  have hHp_ne : ∀ p ∈ Icc (0 : ℝ) 1, laminarDerivProfile Ω s p ≠ 0 :=
    fun p hp ↦ (hHp_pos p hp).ne'
  have hm0_pos : 0 < criticalModeNorm Ω s := by
    rw [criticalModeNorm_apply]
    exact integral_pos zero_lt_one ((continuousOn_criticalMode hΩ hs |>.pow 2).div hcHp hHp_ne)
      (fun p hp ↦ div_nonneg (sq_nonneg _) (hHp_pos p (Ioc_subset_Icc_self hp)).le)
      ⟨1, right_mem_Icc.mpr zero_le_one, by
        rw [criticalMode_one hΩ hs, one_pow]
        exact div_pos zero_lt_one (hHp_pos 1 (right_mem_Icc.mpr zero_le_one))⟩
  obtain ⟨_, hcQ, hcP⟩ := hh.continuousOn_slice_jet q
  have hrel := relative_flowForce_eq hω hs hh q
  dsimp only at hrel
  rw [hS, sub_self, mul_zero] at hrel
  have hquad := diff_flowForce_quad_split hω hs hh q
  have hkin := diff_flowForce_kinetic_orth hω hs hh q
  have hm0_eq : criticalModeNorm Ω s * Aq = P + EA :=
    (single_wave_derivs_and_cont hω hs hh).2.1 q
  have hAq_id : criticalModeNorm Ω s * Aq ^ 2 =
      (criticalModeNorm Ω s)⁻¹ * P ^ 2 +
        (criticalModeNorm Ω s)⁻¹ * (2 * P * EA + EA ^ 2) := by
    have hsq : (criticalModeNorm Ω s * Aq) ^ 2 = (P + EA) ^ 2 := by rw [hm0_eq]
    have hne := hm0_pos.ne'
    field_simp [hne]
    nlinarith only [hsq]
  have hβ_int : (∫ p in (0 : ℝ)..1,
      (A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 3 /
        (laminarDerivProfile Ω s p) ^ 4) = criticalCubicCoeff Ω s * A ^ 3 := by
    have hcongr : EqOn (fun p ↦
        (A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 3 /
          (laminarDerivProfile Ω s p) ^ 4)
        (fun p ↦ (A ^ 3 * (laminarDispersionIntegral Ω s)⁻¹ ^ 3) *
          (laminarDerivProfile Ω s p) ^ 5) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]; intro p hp
      have hne := hHp_ne p hp
      field_simp [hne, hIpos.ne']
    rw [integral_congr hcongr, intervalIntegral.integral_const_mul, criticalCubicCoeff_apply]
    ring
  have hcub_split : (∫ p in (0 : ℝ)..1,
      (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 3 /
        (stripDerivP h q p * (laminarDerivProfile Ω s p) ^ 3)) =
      criticalCubicCoeff Ω s * A ^ 3 +
        (∫ p in (0 : ℝ)..1, ((stripDerivP h q p - laminarDerivProfile Ω s p) ^ 3 -
          (A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 3) /
          (laminarDerivProfile Ω s p) ^ 4) -
        (∫ p in (0 : ℝ)..1, (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 4 /
          (stripDerivP h q p * (laminarDerivProfile Ω s p) ^ 4)) := by
    have hc_c : ContinuousOn (fun p ↦ A *
        ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) (Icc (0 : ℝ) 1) :=
      continuousOn_const.mul ((hcHp.pow 3).div_const _)
    have hi1 : IntervalIntegrable (fun p ↦
        (A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 3 /
          (laminarDerivProfile Ω s p) ^ 4) volume 0 1 :=
      ((hc_c.pow 3).div (hcHp.pow 4) fun p hp ↦ pow_ne_zero 4 (hHp_ne p hp))
        |>.intervalIntegrable_of_Icc zero_le_one
    have hi2 : IntervalIntegrable (fun p ↦
        ((stripDerivP h q p - laminarDerivProfile Ω s p) ^ 3 -
          (A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 3) /
          (laminarDerivProfile Ω s p) ^ 4) volume 0 1 :=
      ((((hcP.sub hcHp).pow 3).sub (hc_c.pow 3)).div (hcHp.pow 4)
        fun p hp ↦ pow_ne_zero 4 (hHp_ne p hp)).intervalIntegrable_of_Icc zero_le_one
    have hi3 : IntervalIntegrable (fun p ↦
        (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 4 /
          (stripDerivP h q p * (laminarDerivProfile Ω s p) ^ 4)) volume 0 1 :=
      (((hcP.sub hcHp).pow 4).div (hcP.mul (hcHp.pow 4)) fun p hp ↦
        mul_ne_zero (hh.stripDerivP_ne_zero hp) (pow_ne_zero 4 (hHp_ne p hp)))
        |>.intervalIntegrable_of_Icc zero_le_one
    have hcongr : EqOn (fun p ↦ (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 3 /
          (stripDerivP h q p * (laminarDerivProfile Ω s p) ^ 3))
        (fun p ↦ (A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 3 /
            (laminarDerivProfile Ω s p) ^ 4 +
          ((stripDerivP h q p - laminarDerivProfile Ω s p) ^ 3 -
            (A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 3) /
            (laminarDerivProfile Ω s p) ^ 4 -
          (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 4 /
            (stripDerivP h q p * (laminarDerivProfile Ω s p) ^ 4)) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]; intro p hp
      have h1 := hh.stripDerivP_ne_zero (q := q) hp
      have h2 := hHp_ne p hp
      field_simp [h1, h2]; ring
    rw [integral_congr hcongr, integral_sub (hi1.add hi2) hi3, integral_add hi1 hi2, hβ_int]
  have hkin_split : (∫ p in (0 : ℝ)..1, (stripDerivQ h q p) ^ 2 / stripDerivP h q p) =
      (∫ p in (0 : ℝ)..1, (stripDerivQ h q p) ^ 2 / laminarDerivProfile Ω s p) -
        (∫ p in (0 : ℝ)..1, (stripDerivQ h q p) ^ 2 *
          (stripDerivP h q p - laminarDerivProfile Ω s p) /
          (stripDerivP h q p * laminarDerivProfile Ω s p)) := by
    have hi1 : IntervalIntegrable (fun p ↦ (stripDerivQ h q p) ^ 2 / laminarDerivProfile Ω s p)
        volume 0 1 :=
      ((hcQ.pow 2).div hcHp hHp_ne).intervalIntegrable_of_Icc zero_le_one
    have hi2 : IntervalIntegrable (fun p ↦ (stripDerivQ h q p) ^ 2 *
        (stripDerivP h q p - laminarDerivProfile Ω s p) /
        (stripDerivP h q p * laminarDerivProfile Ω s p)) volume 0 1 :=
      (((hcQ.pow 2).mul (hcP.sub hcHp)).div (hcP.mul hcHp) fun p hp ↦
        mul_ne_zero (hh.stripDerivP_ne_zero hp) (hHp_ne p hp)).intervalIntegrable_of_Icc zero_le_one
    have hcongr : EqOn (fun p ↦ (stripDerivQ h q p) ^ 2 / stripDerivP h q p)
        (fun p ↦ (stripDerivQ h q p) ^ 2 / laminarDerivProfile Ω s p -
          (stripDerivQ h q p) ^ 2 * (stripDerivP h q p - laminarDerivProfile Ω s p) /
            (stripDerivP h q p * laminarDerivProfile Ω s p)) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]; intro p hp
      have h1 := hh.stripDerivP_ne_zero (q := q) hp
      have h2 := hHp_ne p hp
      field_simp [h1, h2]; ring
    rw [integral_congr hcongr, integral_sub hi1 hi2]
  dsimp only [A, Aq, P, EA, v1, vp, vq] at hquad hkin hAq_id hcub_split hkin_split ⊢
  linarith only [hrel, hquad, hkin, hAq_id, hcub_split, hkin_split]

/-- Exact two-wave difference identity for the reduced flow-force Hamiltonian on the
supercritical flow-force level, with no small-amplitude scaling assumptions. -/
public theorem diff_flowForce_exact {γ : ℝ} {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₁)
    (hu₂ : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₂)
    (hS₁ : waveFlowForce ω (laminarBernoulli (vorticityPrimitive ω) s) u₁ =
      laminarAuxSigma (vorticityPrimitive ω) (laminarBernoulli (vorticityPrimitive ω) s) s)
    (hS₂ : waveFlowForce ω (laminarBernoulli (vorticityPrimitive ω) s) u₂ =
      laminarAuxSigma (vorticityPrimitive ω) (laminarBernoulli (vorticityPrimitive ω) s) s)
    (q : ℝ) :
    let Ω := vorticityPrimitive ω
    let μ := criticalExcess Ω s
    let β := criticalCubicCoeff Ω s
    let m₀ := criticalModeNorm Ω s
    let A₁ := waveAmp Ω s u₁ q
    let A₂ := waveAmp Ω s u₂ q
    let P₁ := waveMomentum Ω s u₁ q
    let P₂ := waveMomentum Ω s u₂ q
    let EA₁ := waveAmpError Ω s u₁ q
    let EA₂ := waveAmpError Ω s u₂ q
    let v1₁ := transversePart Ω s (fun x p ↦ u₁ x p - laminarHeightProfile Ω s p) q 1
    let v1₂ := transversePart Ω s (fun x p ↦ u₂ x p - laminarHeightProfile Ω s p) q 1
    let vp₁ : ℝ → ℝ := fun p ↦ (stripDerivP u₁ q p - laminarDerivProfile Ω s p) -
      A₁ * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)
    let vp₂ : ℝ → ℝ := fun p ↦ (stripDerivP u₂ q p - laminarDerivProfile Ω s p) -
      A₂ * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)
    let vq₁ : ℝ → ℝ := fun p ↦ stripDerivQ u₁ q p -
      centerAmp Ω s (stripDerivQ u₁) q * criticalMode Ω s p
    let vq₂ : ℝ → ℝ := fun p ↦ stripDerivQ u₂ q p -
      centerAmp Ω s (stripDerivQ u₂) q * criticalMode Ω s p
    (m₀⁻¹ * P₂ ^ 2 - μ * A₂ ^ 2 + β * A₂ ^ 3) -
      (m₀⁻¹ * P₁ ^ 2 - μ * A₁ ^ 2 + β * A₁ ^ 3) =
      (2 * μ * A₂ * v1₂ - 2 * μ * A₁ * v1₁ - (v1₂ ^ 2 - v1₁ ^ 2)) +
      ((∫ p in (0 : ℝ)..1, vp₂ p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) -
        ∫ p in (0 : ℝ)..1, vp₁ p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) -
      ((∫ p in (0 : ℝ)..1, vq₂ p ^ 2 / laminarDerivProfile Ω s p) -
        ∫ p in (0 : ℝ)..1, vq₁ p ^ 2 / laminarDerivProfile Ω s p) -
      (m₀⁻¹ * (2 * P₂ * EA₂ + EA₂ ^ 2) - m₀⁻¹ * (2 * P₁ * EA₁ + EA₁ ^ 2)) -
      ((∫ p in (0 : ℝ)..1, ((stripDerivP u₂ q p - laminarDerivProfile Ω s p) ^ 3 -
          (A₂ * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 3) /
          (laminarDerivProfile Ω s p) ^ 4) -
        ∫ p in (0 : ℝ)..1, ((stripDerivP u₁ q p - laminarDerivProfile Ω s p) ^ 3 -
          (A₁ * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 3) /
          (laminarDerivProfile Ω s p) ^ 4) +
      ((∫ p in (0 : ℝ)..1, (stripDerivP u₂ q p - laminarDerivProfile Ω s p) ^ 4 /
          (stripDerivP u₂ q p * (laminarDerivProfile Ω s p) ^ 4)) -
        ∫ p in (0 : ℝ)..1, (stripDerivP u₁ q p - laminarDerivProfile Ω s p) ^ 4 /
          (stripDerivP u₁ q p * (laminarDerivProfile Ω s p) ^ 4)) +
      ((∫ p in (0 : ℝ)..1, (stripDerivQ u₂ q p) ^ 2 *
          (stripDerivP u₂ q p - laminarDerivProfile Ω s p) /
          (stripDerivP u₂ q p * laminarDerivProfile Ω s p)) -
        ∫ p in (0 : ℝ)..1, (stripDerivQ u₁ q p) ^ 2 *
          (stripDerivP u₁ q p - laminarDerivProfile Ω s p) /
          (stripDerivP u₁ q p * laminarDerivProfile Ω s p)) := by
  intro Ω μ β m₀ A₁ A₂ P₁ P₂ EA₁ EA₂ v1₁ v1₂ vp₁ vp₂ vq₁ vq₂
  have hex₁ := single_wave_flowForce_exact hω hs hu₁ hS₁ q
  have hex₂ := single_wave_flowForce_exact hω hs hu₂ hS₂ q
  dsimp only at hex₁ hex₂
  dsimp only [Ω, μ, β, m₀, A₁, A₂, P₁, P₂, EA₁, EA₂, v1₁, v1₂, vp₁, vp₂, vq₁, vq₂]
  linarith only [hex₁, hex₂]

/-- Cauchy--Schwarz difference bound for weighted $L^2$ integrals
$\int_0^1 (f_2^2 - f_1^2) / w\,dp$. -/
public theorem diff_weighted_sq_integral_bound {f₁ f₂ w : ℝ → ℝ} {mw B E₁ E₂ Ed : ℝ}
    (hmw : 0 < mw) (hB : 0 ≤ B)
    (hf₁ : ContinuousOn f₁ (Icc (0 : ℝ) 1)) (hf₂ : ContinuousOn f₂ (Icc (0 : ℝ) 1))
    (hw : ContinuousOn w (Icc (0 : ℝ) 1)) (hw_lo : ∀ p ∈ Icc (0 : ℝ) 1, mw ≤ w p)
    (h1 : (∫ p in (0 : ℝ)..1, f₁ p ^ 2) ≤ B * E₁)
    (h2 : (∫ p in (0 : ℝ)..1, f₂ p ^ 2) ≤ B * E₂)
    (hd : (∫ p in (0 : ℝ)..1, (f₂ p - f₁ p) ^ 2) ≤ B * Ed) :
    |(∫ p in (0 : ℝ)..1, f₂ p ^ 2 / w p) - (∫ p in (0 : ℝ)..1, f₁ p ^ 2 / w p)| ≤
      (B / mw) * (Real.sqrt Ed * (Real.sqrt E₁ + Real.sqrt E₂)) := by
  have hw_pos : ∀ p ∈ Icc (0 : ℝ) 1, 0 < w p := fun p hp ↦ hmw.trans_le (hw_lo p hp)
  have hi2 : IntervalIntegrable (fun p ↦ f₂ p ^ 2 / w p) volume 0 1 :=
    ((hf₂.pow 2).div hw fun p hp ↦ (hw_pos p hp).ne').intervalIntegrable_of_Icc zero_le_one
  have hi1 : IntervalIntegrable (fun p ↦ f₁ p ^ 2 / w p) volume 0 1 :=
    ((hf₁.pow 2).div hw fun p hp ↦ (hw_pos p hp).ne').intervalIntegrable_of_Icc zero_le_one
  rw [← integral_sub hi2 hi1]
  have hdiff_c : ContinuousOn (fun p ↦ f₂ p ^ 2 / w p - f₁ p ^ 2 / w p) (Icc (0 : ℝ) 1) :=
    ((hf₂.pow 2).div hw fun p hp ↦ (hw_pos p hp).ne').sub
      ((hf₁.pow 2).div hw fun p hp ↦ (hw_pos p hp).ne')
  have hmaj_c : ContinuousOn (fun p ↦ (1 / mw) *
      (|f₂ p - f₁ p| * |f₂ p| + |f₂ p - f₁ p| * |f₁ p|)) (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (((hf₂.sub hf₁).abs.mul hf₂.abs).add
      ((hf₂.sub hf₁).abs.mul hf₁.abs))
  have hint := (intervalIntegral.abs_integral_le_integral_abs (μ := volume) zero_le_one).trans
    (integral_mono_on zero_le_one (hdiff_c.abs.intervalIntegrable_of_Icc zero_le_one)
      (hmaj_c.intervalIntegrable_of_Icc zero_le_one) fun p hp ↦ by
        have heq : f₂ p ^ 2 / w p - f₁ p ^ 2 / w p =
            ((f₂ p - f₁ p) * (f₂ p + f₁ p)) / w p := by ring
        rw [heq, abs_div, abs_mul, abs_of_pos (hw_pos p hp)]
        have hnum : |f₂ p - f₁ p| * |f₂ p + f₁ p| ≤
            |f₂ p - f₁ p| * |f₂ p| + |f₂ p - f₁ p| * |f₁ p| := by
          have := mul_le_mul_of_nonneg_left (abs_add_le (f₂ p) (f₁ p))
            (abs_nonneg (f₂ p - f₁ p))
          linarith only [this]
        have hdiv := div_le_div₀ (by positivity) hnum hmw (hw_lo p hp)
        exact hdiv.trans_eq (by rw [div_eq_mul_inv, mul_comm, ← one_div]))
  have i2' : IntervalIntegrable (fun p ↦ |f₂ p - f₁ p| * |f₂ p|) volume 0 1 :=
    ((hf₂.sub hf₁).abs.mul hf₂.abs).intervalIntegrable_of_Icc zero_le_one
  have i1' : IntervalIntegrable (fun p ↦ |f₂ p - f₁ p| * |f₁ p|) volume 0 1 :=
    ((hf₂.sub hf₁).abs.mul hf₁.abs).intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_const_mul, integral_add i2' i1'] at hint
  have hsq : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB
  have hcs2 : (∫ p in (0 : ℝ)..1, |f₂ p - f₁ p| * |f₂ p|) ≤
      B * (Real.sqrt Ed * Real.sqrt E₂) := by
    have hcs := abs_interval_mul_le_sqrt (hf₂.sub hf₁).abs hf₂.abs
    simp only [sq_abs, Pi.sub_apply] at hcs
    rw [abs_of_nonneg (integral_nonneg zero_le_one fun _ _ ↦
      mul_nonneg (abs_nonneg _) (abs_nonneg _))] at hcs
    have ha := (Real.sqrt_le_sqrt hd).trans_eq (Real.sqrt_mul hB Ed)
    have hb := (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_mul hB E₂)
    have hm := mul_le_mul ha hb (Real.sqrt_nonneg _) (by positivity)
    have hmul : Real.sqrt B * Real.sqrt Ed * (Real.sqrt B * Real.sqrt E₂) =
        B * (Real.sqrt Ed * Real.sqrt E₂) := by
      calc Real.sqrt B * Real.sqrt Ed * (Real.sqrt B * Real.sqrt E₂)
          = (Real.sqrt B * Real.sqrt B) * (Real.sqrt Ed * Real.sqrt E₂) := by ring
        _ = B * (Real.sqrt Ed * Real.sqrt E₂) := by rw [hsq]
    linarith only [hcs, hm, hmul]
  have hcs1 : (∫ p in (0 : ℝ)..1, |f₂ p - f₁ p| * |f₁ p|) ≤
      B * (Real.sqrt Ed * Real.sqrt E₁) := by
    have hcs := abs_interval_mul_le_sqrt (hf₂.sub hf₁).abs hf₁.abs
    simp only [sq_abs, Pi.sub_apply] at hcs
    rw [abs_of_nonneg (integral_nonneg zero_le_one fun _ _ ↦
      mul_nonneg (abs_nonneg _) (abs_nonneg _))] at hcs
    have ha := (Real.sqrt_le_sqrt hd).trans_eq (Real.sqrt_mul hB Ed)
    have hb := (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_mul hB E₁)
    have hm := mul_le_mul ha hb (Real.sqrt_nonneg _) (by positivity)
    have hmul : Real.sqrt B * Real.sqrt Ed * (Real.sqrt B * Real.sqrt E₁) =
        B * (Real.sqrt Ed * Real.sqrt E₁) := by
      calc Real.sqrt B * Real.sqrt Ed * (Real.sqrt B * Real.sqrt E₁)
          = (Real.sqrt B * Real.sqrt B) * (Real.sqrt Ed * Real.sqrt E₁) := by ring
        _ = B * (Real.sqrt Ed * Real.sqrt E₁) := by rw [hsq]
    linarith only [hcs, hm, hmul]
  have hm := mul_le_mul_of_nonneg_left (add_le_add hcs2 hcs1)
    (show (0 : ℝ) ≤ 1 / mw by positivity)
  linarith only [hint, hm, show (1 / mw) * (B * (Real.sqrt Ed * Real.sqrt E₂) +
      B * (Real.sqrt Ed * Real.sqrt E₁)) =
      (B / mw) * (Real.sqrt Ed * (Real.sqrt E₁ + Real.sqrt E₂)) by ring]

/-- Private helper: scalar algebraic bound for Term 5 of the flow-force difference identity. -/
private lemma diff_flowForce_T5
    {m₀ m0Min μ B_A C_b C₀ C_EA A₁ A₂ P₁ P₂ EA₁ EA₂ Ev₁ Ev₂ : ℝ}
    (hm0Min : 0 < m0Min) (hm0_lo : m0Min ≤ m₀) (hμ_pos : 0 < μ) (hμ_le1 : μ ≤ 1)
    (hBA : 0 < B_A) (hCb : 0 < C_b) (hCEA_pos : 0 < C_EA)
    (hEv₁_nn : 0 ≤ Ev₁) (hEv₂_nn : 0 ≤ Ev₂)
    (hEv₁_le : Ev₁ ≤ C₀) (hEv₂_le : Ev₂ ≤ C₀)
    (hA₁ : |A₁| ≤ B_A * μ) (hA₂ : |A₂| ≤ B_A * μ)
    (hP₁ : |P₁| ≤ C_b * μ * Real.sqrt μ) (hP₂ : |P₂| ≤ C_b * μ * Real.sqrt μ)
    (hEA₁ : |EA₁| ≤ C_EA * (|A₁| * |P₁| + (|A₁| + |P₁|) * Real.sqrt Ev₁ + Ev₁))
    (hEA₂ : |EA₂| ≤ C_EA * (|A₂| * |P₂| + (|A₂| + |P₂|) * Real.sqrt Ev₂ + Ev₂)) :
    |m₀⁻¹ * (2 * P₂ * EA₂ + EA₂ ^ 2) - m₀⁻¹ * (2 * P₁ * EA₁ + EA₁ ^ 2)| ≤
      m0Min⁻¹ * (2 * C_b + C_EA * (4 * B_A * C_b + 3 * B_A + 3 * C_b + 2 + Real.sqrt C₀)) *
        (μ * |P₂ - P₁| * (Real.sqrt Ev₁ + Real.sqrt Ev₂) +
          |P₂ - P₁| * (Ev₁ + Ev₂) +
          μ * Real.sqrt μ * (|P₂ - P₁| + |EA₂ - EA₁|) +
          |EA₂ - EA₁| * (Real.sqrt Ev₁ + Real.sqrt Ev₂)) := by
  set Pd := P₂ - P₁
  set EAd := EA₂ - EA₁
  have hm0_pos : 0 < m₀ := hm0Min.trans_le hm0_lo
  have hsqμ_le1 : Real.sqrt μ ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hμ_le1
  have hμ2sq_le : μ ^ 2 * Real.sqrt μ ≤ μ * Real.sqrt μ := by
    have := mul_le_mul_of_nonneg_left hμ_le1 (show (0 : ℝ) ≤ μ * Real.sqrt μ by positivity)
    linarith only [this, show μ * Real.sqrt μ * μ = μ ^ 2 * Real.sqrt μ by ring]
  have heq : m₀⁻¹ * (2 * P₂ * EA₂ + EA₂ ^ 2) -
      m₀⁻¹ * (2 * P₁ * EA₁ + EA₁ ^ 2) =
      m₀⁻¹ * (2 * P₂ * EAd + 2 * Pd * EA₁ + EAd * (EA₂ + EA₁)) := by
    dsimp only [Pd, EAd]; ring
  rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hm0_pos)]
  have hm0_inv : m₀⁻¹ ≤ m0Min⁻¹ := inv_anti₀ hm0Min hm0_lo
  have hEA1_orb : |EA₁| ≤ C_EA * (B_A * C_b * (μ * Real.sqrt μ) +
      (B_A + C_b) * μ * Real.sqrt Ev₁ + Ev₁) := by
    have h1 := mul_le_mul hA₁ hP₁ (abs_nonneg _) (by positivity)
    have h1' : |A₁| * |P₁| ≤ B_A * C_b * (μ * Real.sqrt μ) := by
      have hm := mul_le_mul_of_nonneg_left hμ2sq_le (show (0 : ℝ) ≤ B_A * C_b by positivity)
      linarith only [h1, hm]
    have h2 : |A₁| + |P₁| ≤ (B_A + C_b) * μ := by
      have hp : |P₁| ≤ C_b * μ := hP₁.trans (by
        have := mul_le_mul_of_nonneg_left hsqμ_le1 (show (0 : ℝ) ≤ C_b * μ by positivity)
        linarith only [this])
      linarith only [hA₁, hp]
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg Ev₁)
    exact hEA₁.trans (mul_le_mul_of_nonneg_left (by linarith only [h1', h3]) hCEA_pos.le)
  have hEA1_sqrt : |EA₁| ≤ C_EA * (B_A * C_b * (μ * Real.sqrt μ) +
      (B_A + C_b + Real.sqrt C₀) * Real.sqrt Ev₁) := by
    have h1 : Ev₁ ≤ Real.sqrt C₀ * Real.sqrt Ev₁ := by
      have := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hEv₁_le) (Real.sqrt_nonneg Ev₁)
      rwa [Real.mul_self_sqrt hEv₁_nn] at this
    have h2 := mul_le_mul_of_nonneg_left hμ_le1
      (show (0 : ℝ) ≤ (B_A + C_b) * Real.sqrt Ev₁ by positivity)
    exact hEA1_orb.trans (mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) hCEA_pos.le)
  have hEA2_sqrt : |EA₂| ≤ C_EA * (B_A * C_b * (μ * Real.sqrt μ) +
      (B_A + C_b + Real.sqrt C₀) * Real.sqrt Ev₂) := by
    have h1 := mul_le_mul hA₂ hP₂ (abs_nonneg _) (by positivity)
    have h1' : |A₂| * |P₂| ≤ B_A * C_b * (μ * Real.sqrt μ) := by
      have hm := mul_le_mul_of_nonneg_left hμ2sq_le (show (0 : ℝ) ≤ B_A * C_b by positivity)
      linarith only [h1, hm]
    have h2 : |A₂| + |P₂| ≤ (B_A + C_b) * μ := by
      have hp : |P₂| ≤ C_b * μ := hP₂.trans (by
        have := mul_le_mul_of_nonneg_left hsqμ_le1 (show (0 : ℝ) ≤ C_b * μ by positivity)
        linarith only [this])
      linarith only [hA₂, hp]
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg Ev₂)
    have h4 : Ev₂ ≤ Real.sqrt C₀ * Real.sqrt Ev₂ := by
      have := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hEv₂_le) (Real.sqrt_nonneg Ev₂)
      rwa [Real.mul_self_sqrt hEv₂_nn] at this
    have h5 := mul_le_mul_of_nonneg_left hμ_le1
      (show (0 : ℝ) ≤ (B_A + C_b) * Real.sqrt Ev₂ by positivity)
    exact hEA₂.trans
      (mul_le_mul_of_nonneg_left (by linarith only [h1', h3, h4, h5]) hCEA_pos.le)
  have ha : |2 * P₂ * EAd| ≤ 2 * C_b * (μ * Real.sqrt μ * |EAd|) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hP₂ (by norm_num : (0 : ℝ) ≤ 2)) (abs_nonneg EAd)
    linarith only [this]
  have hb : |2 * Pd * EA₁| ≤ 2 * C_EA * (B_A * C_b * (μ * Real.sqrt μ * |Pd|) +
      (B_A + C_b) * (μ * |Pd| * (Real.sqrt Ev₁ + Real.sqrt Ev₂)) +
      |Pd| * (Ev₁ + Ev₂)) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := mul_le_mul_of_nonneg_left hEA1_orb (show (0 : ℝ) ≤ 2 * |Pd| by positivity)
    have h2 : 0 ≤ 2 * C_EA * ((B_A + C_b) * μ * |Pd| * Real.sqrt Ev₂ + |Pd| * Ev₂) := by
      positivity
    linarith only [h1, h2]
  have hc : |EAd * (EA₂ + EA₁)| ≤ C_EA * (2 * B_A * C_b * (μ * Real.sqrt μ * |EAd|) +
      (B_A + C_b + Real.sqrt C₀) * (|EAd| * (Real.sqrt Ev₁ + Real.sqrt Ev₂))) := by
    rw [abs_mul]
    have hsum : |EA₂ + EA₁| ≤ C_EA * (2 * B_A * C_b * (μ * Real.sqrt μ) +
        (B_A + C_b + Real.sqrt C₀) * (Real.sqrt Ev₁ + Real.sqrt Ev₂)) :=
      (abs_add_le EA₂ EA₁).trans (by linarith only [hEA1_sqrt, hEA2_sqrt])
    have h1 := mul_le_mul_of_nonneg_left hsum (abs_nonneg EAd)
    linarith only [h1]
  have htri := (abs_add_le (2 * P₂ * EAd + 2 * Pd * EA₁) (EAd * (EA₂ + EA₁))).trans
    (add_le_add (abs_add_le (2 * P₂ * EAd) (2 * Pd * EA₁)) le_rfl)
  set S₅ : ℝ := μ * |Pd| * (Real.sqrt Ev₁ + Real.sqrt Ev₂) + |Pd| * (Ev₁ + Ev₂) +
    μ * Real.sqrt μ * (|Pd| + |EAd|) + |EAd| * (Real.sqrt Ev₁ + Real.sqrt Ev₂)
  have hinner : |2 * P₂ * EAd + 2 * Pd * EA₁ + EAd * (EA₂ + EA₁)| ≤
      (2 * C_b + C_EA * (4 * B_A * C_b + 3 * B_A + 3 * C_b + 2 + Real.sqrt C₀)) * S₅ := by
    have hn1 : 0 ≤ μ * |Pd| * (Real.sqrt Ev₁ + Real.sqrt Ev₂) := by positivity
    have hn2 : 0 ≤ |Pd| * (Ev₁ + Ev₂) := by positivity
    have hn3 : 0 ≤ μ * Real.sqrt μ * |Pd| := by positivity
    have hn4 : 0 ≤ μ * Real.sqrt μ * |EAd| := by positivity
    have hn5 : 0 ≤ |EAd| * (Real.sqrt Ev₁ + Real.sqrt Ev₂) := by positivity
    have ha' : |2 * P₂ * EAd| ≤ (2 * C_b) * S₅ :=
      ha.trans (mul_le_mul_of_nonneg_left (show μ * Real.sqrt μ * |EAd| ≤ S₅ by
        dsimp only [S₅]; linarith only [hn1, hn2, hn3, hn5]) (by positivity))
    have hb' : |2 * Pd * EA₁| ≤ (2 * C_EA * (B_A * C_b + (B_A + C_b) + 1)) * S₅ := by
      have h1 := mul_le_mul_of_nonneg_left (show μ * Real.sqrt μ * |Pd| ≤ S₅ by
        dsimp only [S₅]; linarith only [hn1, hn2, hn4, hn5])
        (show (0 : ℝ) ≤ B_A * C_b by positivity)
      have h2 := mul_le_mul_of_nonneg_left
        (show μ * |Pd| * (Real.sqrt Ev₁ + Real.sqrt Ev₂) ≤ S₅ by
          dsimp only [S₅]; linarith only [hn2, hn3, hn4, hn5])
        (show (0 : ℝ) ≤ B_A + C_b by positivity)
      have h3 : |Pd| * (Ev₁ + Ev₂) ≤ S₅ := by
        dsimp only [S₅]; linarith only [hn1, hn3, hn4, hn5]
      have h4 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3)
        (show (0 : ℝ) ≤ 2 * C_EA by positivity)
      linarith only [hb, h4]
    have hc' : |EAd * (EA₂ + EA₁)| ≤
        (C_EA * (2 * B_A * C_b + (B_A + C_b + Real.sqrt C₀))) * S₅ := by
      have h1 := mul_le_mul_of_nonneg_left (show μ * Real.sqrt μ * |EAd| ≤ S₅ by
        dsimp only [S₅]; linarith only [hn1, hn2, hn3, hn5])
        (show (0 : ℝ) ≤ 2 * B_A * C_b by positivity)
      have h2 := mul_le_mul_of_nonneg_left
        (show |EAd| * (Real.sqrt Ev₁ + Real.sqrt Ev₂) ≤ S₅ by
          dsimp only [S₅]; linarith only [hn1, hn2, hn3, hn4])
        (show (0 : ℝ) ≤ B_A + C_b + Real.sqrt C₀ by positivity)
      have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hCEA_pos.le
      linarith only [hc, h3]
    linarith only [htri, ha', hb', hc']
  have hm := mul_le_mul hm0_inv hinner (abs_nonneg _) (inv_nonneg.mpr hm0Min.le)
  linarith only [hm]

/-- Uniform slicewise remainder estimate for the difference of the reduced flow-force Hamiltonians
of two small-amplitude supercritical solutions on the supercritical flow-force level, specializing
`diff_flowForce_exact` under the small-amplitude amplitude and momentum bounds. -/
public theorem diff_flowForce_slice_bound {mH MH m0Min B_A C_b : ℝ}
    (hmH : 0 < mH) (hMH : mH ≤ MH) (hm0Min : 0 < m0Min) (hBA : 0 < B_A) (hCb : 0 < C_b) :
    ∃ C_ff : ℝ, 0 < C_ff ∧
      ∀ {γ : ℝ} {ω : ℝ → ℝ}, ContinuousOn ω (Icc (0 : ℝ) 1) → ∀ {s : ℝ},
        IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s →
        (1 / 2 : ℝ) ≤ laminarDispersionIntegral (vorticityPrimitive ω) s →
        laminarDispersionIntegral (vorticityPrimitive ω) s ≤ 1 →
        (∀ p ∈ Icc (0 : ℝ) 1,
          mH ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
            laminarDerivProfile (vorticityPrimitive ω) s p ≤ MH) →
        m0Min ≤ criticalModeNorm (vorticityPrimitive ω) s →
        0 < criticalExcess (vorticityPrimitive ω) s →
        criticalExcess (vorticityPrimitive ω) s ≤ 1 →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ min (mH / 2) (min 1 (m0Min * mH ^ 2 / 4)) →
        ∀ {u₁ u₂ : ℝ → ℝ → ℝ},
        IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₁ →
        IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₂ →
        waveFlowForce ω (laminarBernoulli (vorticityPrimitive ω) s) u₁ =
          laminarAuxSigma (vorticityPrimitive ω) (laminarBernoulli (vorticityPrimitive ω) s) s →
        waveFlowForce ω (laminarBernoulli (vorticityPrimitive ω) s) u₂ =
          laminarAuxSigma (vorticityPrimitive ω) (laminarBernoulli (vorticityPrimitive ω) s) s →
        (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
          |u₁ q p - laminarHeightProfile (vorticityPrimitive ω) s p| +
            |stripDerivQ u₁ q p| +
            |stripDerivP u₁ q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε) →
        (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
          |u₂ q p - laminarHeightProfile (vorticityPrimitive ω) s p| +
            |stripDerivQ u₂ q p| +
            |stripDerivP u₂ q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε) →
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
        ∀ q : ℝ,
        let Ω := vorticityPrimitive ω
        let μ := criticalExcess Ω s
        let β := criticalCubicCoeff Ω s
        let m₀ := criticalModeNorm Ω s
        let A₁ := waveAmp Ω s u₁ q
        let A₂ := waveAmp Ω s u₂ q
        let P₁ := waveMomentum Ω s u₁ q
        let P₂ := waveMomentum Ω s u₂ q
        let Ad := A₂ - A₁
        let Pd := P₂ - P₁
        let EAd := waveAmpError Ω s u₂ q - waveAmpError Ω s u₁ q
        let Aqd := centerAmp Ω s (stripDerivQ u₂) q - centerAmp Ω s (stripDerivQ u₁) q
        let Ev₁ := waveTransverseEnergy Ω s u₁ q
        let Ev₂ := waveTransverseEnergy Ω s u₂ q
        let Evd := waveDiffTransverseEnergy Ω s u₁ u₂ q
        |(m₀⁻¹ * P₂ ^ 2 - μ * A₂ ^ 2 + β * A₂ ^ 3) -
          (m₀⁻¹ * P₁ ^ 2 - μ * A₁ ^ 2 + β * A₁ ^ 3)| ≤
          C_ff * (μ ^ 3 * |Ad| +
            μ * (|Ad| + |Pd|) * (Real.sqrt Ev₁ + Real.sqrt Ev₂) +
            (|Ad| + |Pd|) * (Ev₁ + Ev₂) +
            μ * Real.sqrt μ * (|Pd| + |EAd| + |Aqd| + Real.sqrt Evd) +
            (|EAd| + |Aqd| + Real.sqrt Evd) * (Real.sqrt Ev₁ + Real.sqrt Ev₂)) := by
  obtain ⟨C₀, hC₀_pos, hbasic⟩ := single_wave_basic_bounds hmH hMH hm0Min
  obtain ⟨C_EA, hCEA_pos, hEA_b⟩ := single_wave_EA_bound hmH hMH hm0Min
  have hMH_pos : 0 < MH := hmH.trans_le hMH
  let Mvp : ℝ := 1 + 2 * MH ^ 3 * B_A
  let Cc : ℝ := 2 * MH ^ 3 * B_A
  let K₁₄ : ℝ := 2 * Real.sqrt (MH ^ 3) * (1 + B_A) + MH ^ 3 + MH ^ 3 / mH ^ 3 + MH / mH
  let K₅ : ℝ := m0Min⁻¹ *
    (2 * C_b + C_EA * (4 * B_A * C_b + 3 * B_A + 3 * C_b + 2 + Real.sqrt C₀))
  let K₆ : ℝ := (1 / mH ^ 4) * (3 * Cc ^ 2 * Real.sqrt (MH ^ 3) +
    12 * MH ^ 3 * Cc * Real.sqrt (MH ^ 3) +
    (6 * Cc + 2 * Mvp) * MH ^ 3 + 6 * MH ^ 6)
  let K₇ : ℝ := (1 / mH ^ 4) * (8 / mH + 4 / mH ^ 2) *
    (16 * MH ^ 3 * (2 * Cc ^ 3 + Mvp * MH ^ 3) +
      16 * Cc ^ 3 * Real.sqrt (MH ^ 3) + 8 * Mvp ^ 2 * MH ^ 3)
  let K₈ : ℝ := (4 / mH ^ 2) * (2 * MH ^ 3 * C₀ * (C_b ^ 2 + 1) +
    Real.sqrt C₀ * Real.sqrt (MH ^ 3) * (C_b + 1) +
    (Cc * Real.sqrt 2 * Real.sqrt C₀ * (2 * C_b + 1) +
      Real.sqrt 2 * Real.sqrt (MH ^ 3)) * (1 + Real.sqrt MH))
  let C_ff : ℝ := K₁₄ + K₅ + K₆ + K₇ + K₈ + 1
  have hK₅_nn : 0 ≤ K₅ := by positivity
  have hK₆_nn : 0 ≤ K₆ := by positivity
  have hK₇_nn : 0 ≤ K₇ := by positivity
  have hK₈_nn : 0 ≤ K₈ := by positivity
  have hCff_pos : 0 < C_ff := by positivity
  refine ⟨C_ff, hCff_pos, ?_⟩
  intro γ ω hω s hs hI_lo hI_hi hHp_b hm0_lo hμ_pos hμ_le1 ε hε₀ hε_cap
    u₁ u₂ hu₁ hu₂ hS₁ hS₂ hsmall₁ hsmall₂ hA₁_orb hA₂_orb hP₁_orb hP₂_orb q
    Ω μ β m₀ A₁ A₂ P₁ P₂ Ad Pd EAd Aqd Ev₁ Ev₂ Evd
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hcψ := continuousOn_criticalMode hΩ hs
  have hε_1 : ε ≤ 1 := hε_cap.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨hhp₁_b, _, _, _, hEv₁_b, hvq₁_sq, hvp₁_sq, _, hhq₁_sq, _⟩ :=
    hbasic hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_cap hu₁ hsmall₁ q
  obtain ⟨hhp₂_b, _, _, _, hEv₂_b, hvq₂_sq, hvp₂_sq, _, hhq₂_sq, _⟩ :=
    hbasic hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_cap hu₂ hsmall₂ q
  obtain ⟨hEv₁_nn, hv1₁_sq⟩ := slice_v1_sq_le_Ev hω hs hmH hHp_b hu₁ q
  obtain ⟨hEv₂_nn, hv1₂_sq⟩ := slice_v1_sq_le_Ev hω hs hmH hHp_b hu₂ q
  obtain ⟨_, hv1d_sq, hvqd_sq, hvpd_sq, _, _⟩ :=
    diff_slice_Ev_bounds hω hs hmH hMH hHp_b hu₁ hu₂ q
  have hEA₁_pt := hEA_b hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_cap hu₁ hsmall₁ q
  have hEA₂_pt := hEA_b hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_cap hu₂ hsmall₂ q
  have hsqμ_le1 : Real.sqrt μ ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hμ_le1
  have hμ2_le : μ ^ 2 ≤ μ * Real.sqrt μ := by
    have h1 : μ ≤ Real.sqrt μ := by
      have hm := mul_le_mul_of_nonneg_left hsqμ_le1 (Real.sqrt_nonneg μ)
      rw [Real.mul_self_sqrt hμ_pos.le, mul_one] at hm; exact hm
    have := mul_le_mul_of_nonneg_left h1 hμ_pos.le
    linarith only [this, show μ * μ = μ ^ 2 by ring]
  set v1₁ := transversePart Ω s (fun x p ↦ u₁ x p - laminarHeightProfile Ω s p) q 1
  set v1₂ := transversePart Ω s (fun x p ↦ u₂ x p - laminarHeightProfile Ω s p) q 1
  set vp₁ : ℝ → ℝ := fun p ↦ (stripDerivP u₁ q p - laminarDerivProfile Ω s p) -
    A₁ * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)
  set vp₂ : ℝ → ℝ := fun p ↦ (stripDerivP u₂ q p - laminarDerivProfile Ω s p) -
    A₂ * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)
  set vq₁ : ℝ → ℝ := fun p ↦ stripDerivQ u₁ q p -
    centerAmp Ω s (stripDerivQ u₁) q * criticalMode Ω s p
  set vq₂ : ℝ → ℝ := fun p ↦ stripDerivQ u₂ q p -
    centerAmp Ω s (stripDerivQ u₂) q * criticalMode Ω s p
  set EA₁ := waveAmpError Ω s u₁ q
  set EA₂ := waveAmpError Ω s u₂ q
  have hv1d_eq : v1₂ - v1₁ = (u₂ q 1 - u₁ q 1) - Ad * criticalMode Ω s 1 := by
    dsimp only [v1₁, v1₂, Ad, A₁, A₂]; simp only [transversePart_apply, waveAmp_apply]; ring
  have hv1₁_abs : |v1₁| ≤ Real.sqrt (MH ^ 3) * Real.sqrt Ev₁ := by
    rw [← Real.sqrt_mul (pow_nonneg hMH_pos.le 3), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hv1₁_sq
  have hv1₂_abs : |v1₂| ≤ Real.sqrt (MH ^ 3) * Real.sqrt Ev₂ := by
    rw [← Real.sqrt_mul (pow_nonneg hMH_pos.le 3), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hv1₂_sq
  have hv1d_abs : |v1₂ - v1₁| ≤ Real.sqrt (MH ^ 3) * Real.sqrt Evd := by
    rw [hv1d_eq, ← Real.sqrt_mul (pow_nonneg hMH_pos.le 3), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hv1d_sq
  -- Terms 1 + 2: 2 μ (A₂ v1₂ - A₁ v1₁) - (v1₂^2 - v1₁^2)
  have hT12 : |2 * μ * A₂ * v1₂ - 2 * μ * A₁ * v1₁ - (v1₂ ^ 2 - v1₁ ^ 2)| ≤
      2 * Real.sqrt (MH ^ 3) * (μ * |Ad| * Real.sqrt Ev₂ + B_A * μ ^ 2 * Real.sqrt Evd) +
      MH ^ 3 * (Real.sqrt Evd * (Real.sqrt Ev₁ + Real.sqrt Ev₂)) := by
    have h1eq : 2 * μ * A₂ * v1₂ - 2 * μ * A₁ * v1₁ =
        2 * μ * Ad * v1₂ + 2 * μ * A₁ * (v1₂ - v1₁) := by dsimp only [Ad]; ring
    have h2eq : v1₂ ^ 2 - v1₁ ^ 2 = (v1₂ - v1₁) * (v1₂ + v1₁) := by ring
    have ht1 : |2 * μ * A₂ * v1₂ - 2 * μ * A₁ * v1₁| ≤
        2 * Real.sqrt (MH ^ 3) * (μ * |Ad| * Real.sqrt Ev₂ + B_A * μ ^ 2 * Real.sqrt Evd) := by
      rw [h1eq]
      have htri := abs_add_le (2 * μ * Ad * v1₂) (2 * μ * A₁ * (v1₂ - v1₁))
      have ha : |2 * μ * Ad * v1₂| ≤
          2 * Real.sqrt (MH ^ 3) * (μ * |Ad| * Real.sqrt Ev₂) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos hμ_pos]
        have := mul_le_mul_of_nonneg_left hv1₂_abs
          (show (0 : ℝ) ≤ 2 * μ * |Ad| by positivity)
        linarith only [this]
      have hb : |2 * μ * A₁ * (v1₂ - v1₁)| ≤
          2 * Real.sqrt (MH ^ 3) * (B_A * μ ^ 2 * Real.sqrt Evd) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos hμ_pos]
        have hmul := mul_le_mul (hA₁_orb q) hv1d_abs (abs_nonneg _) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ 2 * μ by positivity)
        linarith only [h2]
      linarith only [htri, ha, hb]
    have ht2 : |v1₂ ^ 2 - v1₁ ^ 2| ≤
        MH ^ 3 * (Real.sqrt Evd * (Real.sqrt Ev₁ + Real.sqrt Ev₂)) := by
      rw [h2eq, abs_mul]
      have hsum : |v1₂ + v1₁| ≤ Real.sqrt (MH ^ 3) * (Real.sqrt Ev₁ + Real.sqrt Ev₂) :=
        (abs_add_le v1₂ v1₁).trans (by linarith only [hv1₁_abs, hv1₂_abs])
      have hm := mul_le_mul hv1d_abs hsum (abs_nonneg _) (by positivity)
      have hsq : Real.sqrt (MH ^ 3) * Real.sqrt (MH ^ 3) = MH ^ 3 :=
        Real.mul_self_sqrt (pow_nonneg hMH_pos.le 3)
      have hmul : Real.sqrt (MH ^ 3) * Real.sqrt Evd *
            (Real.sqrt (MH ^ 3) * (Real.sqrt Ev₁ + Real.sqrt Ev₂)) =
          MH ^ 3 * (Real.sqrt Evd * (Real.sqrt Ev₁ + Real.sqrt Ev₂)) := by
        calc Real.sqrt (MH ^ 3) * Real.sqrt Evd *
              (Real.sqrt (MH ^ 3) * (Real.sqrt Ev₁ + Real.sqrt Ev₂))
            = (Real.sqrt (MH ^ 3) * Real.sqrt (MH ^ 3)) *
                (Real.sqrt Evd * (Real.sqrt Ev₁ + Real.sqrt Ev₂)) := by ring
          _ = MH ^ 3 * (Real.sqrt Evd * (Real.sqrt Ev₁ + Real.sqrt Ev₂)) := by rw [hsq]
      linarith only [hm, hmul]
    have htri := abs_sub (2 * μ * A₂ * v1₂ - 2 * μ * A₁ * v1₁) (v1₂ ^ 2 - v1₁ ^ 2)
    linarith only [htri, ht1, ht2]
  -- Terms 3 & 4: transverse quadratic integrals
  obtain ⟨_, hcQ₁, hcP₁⟩ := hu₁.continuousOn_slice_jet q
  obtain ⟨_, hcQ₂, hcP₂⟩ := hu₂.continuousOn_slice_jet q
  have hcvp₁ : ContinuousOn vp₁ (Icc (0 : ℝ) 1) :=
    (hcP₁.sub hcHp).sub (continuousOn_const.mul ((hcHp.pow 3).div_const _))
  have hcvp₂ : ContinuousOn vp₂ (Icc (0 : ℝ) 1) :=
    (hcP₂.sub hcHp).sub (continuousOn_const.mul ((hcHp.pow 3).div_const _))
  have hcvq₁ : ContinuousOn vq₁ (Icc (0 : ℝ) 1) := hcQ₁.sub (continuousOn_const.mul hcψ)
  have hcvq₂ : ContinuousOn vq₂ (Icc (0 : ℝ) 1) := hcQ₂.sub (continuousOn_const.mul hcψ)
  have hT3 : |(∫ p in (0 : ℝ)..1, vp₂ p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) -
      (∫ p in (0 : ℝ)..1, vp₁ p ^ 2 / (laminarDerivProfile Ω s p) ^ 3)| ≤
      (MH ^ 3 / mH ^ 3) * (Real.sqrt Evd * (Real.sqrt Ev₁ + Real.sqrt Ev₂)) := by
    have hvpd_eq : ∀ p : ℝ, vp₂ p - vp₁ p = (stripDerivP u₂ q p - stripDerivP u₁ q p) -
        Ad * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s) := fun p ↦ by
      dsimp only [vp₁, vp₂, Ad]; ring
    exact diff_weighted_sq_integral_bound (pow_pos hmH 3) (pow_nonneg hMH_pos.le 3)
      hcvp₁ hcvp₂ (hcHp.pow 3) (fun p hp ↦ pow_le_pow_left₀ hmH.le (hHp_b p hp).1 3)
      hvp₁_sq hvp₂_sq (by simpa only [hvpd_eq] using hvpd_sq)
  have hT4 : |(∫ p in (0 : ℝ)..1, vq₂ p ^ 2 / laminarDerivProfile Ω s p) -
      (∫ p in (0 : ℝ)..1, vq₁ p ^ 2 / laminarDerivProfile Ω s p)| ≤
      (MH / mH) * (Real.sqrt Evd * (Real.sqrt Ev₁ + Real.sqrt Ev₂)) := by
    have hvqd_eq : ∀ p : ℝ, vq₂ p - vq₁ p = (stripDerivQ u₂ q p - stripDerivQ u₁ q p) -
        Aqd * criticalMode Ω s p := fun p ↦ by dsimp only [vq₁, vq₂, Aqd]; ring
    exact diff_weighted_sq_integral_bound hmH hMH_pos.le
      hcvq₁ hcvq₂ hcHp (fun p hp ↦ (hHp_b p hp).1)
      hvq₁_sq hvq₂_sq (by simpa only [hvqd_eq] using hvqd_sq)
  -- Term 5: m₀⁻¹ * ((2 P₂ EA₂ + EA₂^2) - (2 P₁ EA₁ + EA₁^2))
  have hT5 : |m₀⁻¹ * (2 * P₂ * EA₂ + EA₂ ^ 2) -
      m₀⁻¹ * (2 * P₁ * EA₁ + EA₁ ^ 2)| ≤
      K₅ * (μ * |Pd| * (Real.sqrt Ev₁ + Real.sqrt Ev₂) + |Pd| * (Ev₁ + Ev₂) +
        μ * Real.sqrt μ * (|Pd| + |EAd|) + |EAd| * (Real.sqrt Ev₁ + Real.sqrt Ev₂)) := by
    have hε2 : ε ^ 2 ≤ 1 := by have := pow_le_pow_left₀ hε₀.le hε_1 2; simpa using this
    have hEv₁_le : Ev₁ ≤ C₀ := hEv₁_b.trans
      (by have := mul_le_mul_of_nonneg_left hε2 hC₀_pos.le; linarith only [this])
    have hEv₂_le : Ev₂ ≤ C₀ := hEv₂_b.trans
      (by have := mul_le_mul_of_nonneg_left hε2 hC₀_pos.le; linarith only [this])
    exact diff_flowForce_T5 hm0Min hm0_lo hμ_pos hμ_le1 hBA hCb hCEA_pos
      hEv₁_nn hEv₂_nn hEv₁_le hEv₂_le (hA₁_orb q) (hA₂_orb q)
      (hP₁_orb q) (hP₂_orb q) hEA₁_pt hEA₂_pt
  -- Terms 6, 7, 8 via dedicated slice lemmas
  obtain ⟨hT6, hT7⟩ := diff_flowForce_cubic_quartic_slice hmH hMH hBA hω hs hI_lo hHp_b hμ_pos
    hμ_le1 hε_1 hu₁ hu₂ hsmall₁ hsmall₂ q
    (fun p hp ↦ (hhp₁_b p hp).1) (fun p hp ↦ (hhp₂_b p hp).1)
    (hA₁_orb q) (hA₂_orb q) hvp₁_sq hvp₂_sq
  have hT8 := diff_flowForce_kinetic_slice hmH hMH hBA hCb hC₀_pos hω hs hI_lo hHp_b
    hμ_pos hμ_le1 hε_1 hu₁ hu₂ hsmall₁ hsmall₂ q
    (fun p hp ↦ (hhp₁_b p hp).1) (fun p hp ↦ (hhp₂_b p hp).1)
    (hA₂_orb q) (hP₁_orb q) (hP₂_orb q) hvp₂_sq hhq₁_sq hhq₂_sq
  dsimp only at hT6 hT7 hT8
  -- Combine all 8 terms
  have hdiff_id : (m₀⁻¹ * P₂ ^ 2 - μ * A₂ ^ 2 + β * A₂ ^ 3) -
      (m₀⁻¹ * P₁ ^ 2 - μ * A₁ ^ 2 + β * A₁ ^ 3) =
      (2 * μ * A₂ * v1₂ - 2 * μ * A₁ * v1₁ - (v1₂ ^ 2 - v1₁ ^ 2)) +
      ((∫ p in (0 : ℝ)..1, vp₂ p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) -
        ∫ p in (0 : ℝ)..1, vp₁ p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) -
      ((∫ p in (0 : ℝ)..1, vq₂ p ^ 2 / laminarDerivProfile Ω s p) -
        ∫ p in (0 : ℝ)..1, vq₁ p ^ 2 / laminarDerivProfile Ω s p) -
      (m₀⁻¹ * (2 * P₂ * EA₂ + EA₂ ^ 2) - m₀⁻¹ * (2 * P₁ * EA₁ + EA₁ ^ 2)) -
      ((∫ p in (0 : ℝ)..1, ((stripDerivP u₂ q p - laminarDerivProfile Ω s p) ^ 3 -
          (A₂ * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 3) /
          (laminarDerivProfile Ω s p) ^ 4) -
        ∫ p in (0 : ℝ)..1, ((stripDerivP u₁ q p - laminarDerivProfile Ω s p) ^ 3 -
          (A₁ * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 3) /
          (laminarDerivProfile Ω s p) ^ 4) +
      ((∫ p in (0 : ℝ)..1, (stripDerivP u₂ q p - laminarDerivProfile Ω s p) ^ 4 /
          (stripDerivP u₂ q p * (laminarDerivProfile Ω s p) ^ 4)) -
        ∫ p in (0 : ℝ)..1, (stripDerivP u₁ q p - laminarDerivProfile Ω s p) ^ 4 /
          (stripDerivP u₁ q p * (laminarDerivProfile Ω s p) ^ 4)) +
      ((∫ p in (0 : ℝ)..1, (stripDerivQ u₂ q p) ^ 2 *
          (stripDerivP u₂ q p - laminarDerivProfile Ω s p) /
          (stripDerivP u₂ q p * laminarDerivProfile Ω s p)) -
        ∫ p in (0 : ℝ)..1, (stripDerivQ u₁ q p) ^ 2 *
          (stripDerivP u₁ q p - laminarDerivProfile Ω s p) /
          (stripDerivP u₁ q p * laminarDerivProfile Ω s p)) := by
    have h := diff_flowForce_exact hω hs hu₁ hu₂ hS₁ hS₂ q
    dsimp only at h
    dsimp only [Ω, μ, β, m₀, A₁, A₂, P₁, P₂, v1₁, v1₂, vp₁, vp₂, vq₁, vq₂, EA₁, EA₂]
    exact h
  set X : ℝ := μ ^ 3 * |Ad| +
    μ * (|Ad| + |Pd|) * (Real.sqrt Ev₁ + Real.sqrt Ev₂) +
    (|Ad| + |Pd|) * (Ev₁ + Ev₂) +
    μ * Real.sqrt μ * (|Pd| + |EAd| + |Aqd| + Real.sqrt Evd) +
    (|EAd| + |Aqd| + Real.sqrt Evd) * (Real.sqrt Ev₁ + Real.sqrt Ev₂)
  have hsqE_nn : 0 ≤ Real.sqrt Ev₁ + Real.sqrt Ev₂ :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hEsum_nn : 0 ≤ Ev₁ + Ev₂ := add_nonneg hEv₁_nn hEv₂_nn
  have hμsq_nn : 0 ≤ μ * Real.sqrt μ := mul_nonneg hμ_pos.le (Real.sqrt_nonneg _)
  have hx1 : 0 ≤ μ ^ 3 * |Ad| := mul_nonneg (pow_nonneg hμ_pos.le 3) (abs_nonneg _)
  have hx2a : 0 ≤ μ * |Ad| * Real.sqrt Ev₁ :=
    mul_nonneg (mul_nonneg hμ_pos.le (abs_nonneg _)) (Real.sqrt_nonneg _)
  have hx2b : 0 ≤ μ * |Ad| * Real.sqrt Ev₂ :=
    mul_nonneg (mul_nonneg hμ_pos.le (abs_nonneg _)) (Real.sqrt_nonneg _)
  have hx2c : 0 ≤ μ * |Pd| * (Real.sqrt Ev₁ + Real.sqrt Ev₂) :=
    mul_nonneg (mul_nonneg hμ_pos.le (abs_nonneg _)) hsqE_nn
  have hx3a : 0 ≤ |Ad| * (Ev₁ + Ev₂) := mul_nonneg (abs_nonneg _) hEsum_nn
  have hx3b : 0 ≤ |Pd| * (Ev₁ + Ev₂) := mul_nonneg (abs_nonneg _) hEsum_nn
  have hx4a : 0 ≤ μ * Real.sqrt μ * |Pd| := mul_nonneg hμsq_nn (abs_nonneg _)
  have hx4b : 0 ≤ μ * Real.sqrt μ * |EAd| := mul_nonneg hμsq_nn (abs_nonneg _)
  have hx4c : 0 ≤ μ * Real.sqrt μ * |Aqd| := mul_nonneg hμsq_nn (abs_nonneg _)
  have hx4d : 0 ≤ μ * Real.sqrt μ * Real.sqrt Evd := mul_nonneg hμsq_nn (Real.sqrt_nonneg _)
  have hx5a : 0 ≤ |EAd| * (Real.sqrt Ev₁ + Real.sqrt Ev₂) := mul_nonneg (abs_nonneg _) hsqE_nn
  have hx5b : 0 ≤ |Aqd| * (Real.sqrt Ev₁ + Real.sqrt Ev₂) := mul_nonneg (abs_nonneg _) hsqE_nn
  have hx5c : 0 ≤ Real.sqrt Evd * (Real.sqrt Ev₁ + Real.sqrt Ev₂) :=
    mul_nonneg (Real.sqrt_nonneg _) hsqE_nn
  have hX_nn : 0 ≤ X := by
    dsimp only [X]
    linarith only [hx1, hx2a, hx2b, hx2c, hx3a, hx3b, hx4a, hx4b, hx4c, hx4d, hx5a, hx5b, hx5c]
  have h14_le : |2 * μ * A₂ * v1₂ - 2 * μ * A₁ * v1₁ - (v1₂ ^ 2 - v1₁ ^ 2)| +
      |(∫ p in (0 : ℝ)..1, vp₂ p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) -
        ∫ p in (0 : ℝ)..1, vp₁ p ^ 2 / (laminarDerivProfile Ω s p) ^ 3| +
      |(∫ p in (0 : ℝ)..1, vq₂ p ^ 2 / laminarDerivProfile Ω s p) -
        ∫ p in (0 : ℝ)..1, vq₁ p ^ 2 / laminarDerivProfile Ω s p| ≤ K₁₄ * X := by
    have ha : μ * |Ad| * Real.sqrt Ev₂ ≤ X := by
      dsimp only [X]
      linarith only [hx1, hx2a, hx2c, hx3a, hx3b, hx4a, hx4b, hx4c, hx4d, hx5a, hx5b, hx5c]
    have hb : μ ^ 2 * Real.sqrt Evd ≤ X := by
      have h1 := mul_le_mul_of_nonneg_right hμ2_le (Real.sqrt_nonneg Evd)
      dsimp only [X]
      linarith only [h1, hx1, hx2a, hx2b, hx2c, hx3a, hx3b, hx4a, hx4b, hx4c, hx5a, hx5b, hx5c]
    have hc : Real.sqrt Evd * (Real.sqrt Ev₁ + Real.sqrt Ev₂) ≤ X := by
      dsimp only [X]
      linarith only [hx1, hx2a, hx2b, hx2c, hx3a, hx3b, hx4a, hx4b, hx4c, hx4d, hx5a, hx5b]
    have h1 := mul_le_mul_of_nonneg_left ha
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg (MH ^ 3)))
    have h2 := mul_le_mul_of_nonneg_left hb
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg (MH ^ 3))) hBA.le)
    have h3 := mul_le_mul_of_nonneg_left hc
      (add_nonneg (add_nonneg (pow_nonneg hMH_pos.le 3)
        (div_nonneg (pow_nonneg hMH_pos.le 3) (pow_nonneg hmH.le 3)))
        (div_nonneg hMH_pos.le hmH.le))
    dsimp only [K₁₄]; linarith only [hT12, hT3, hT4, h1, h2, h3]
  have h5_le : |m₀⁻¹ * (2 * P₂ * EA₂ + EA₂ ^ 2) -
      m₀⁻¹ * (2 * P₁ * EA₁ + EA₁ ^ 2)| ≤ K₅ * X := by
    refine hT5.trans (mul_le_mul_of_nonneg_left ?_ hK₅_nn)
    dsimp only [X]; linarith only [hx1, hx2a, hx2b, hx3a, hx4c, hx4d, hx5b, hx5c]
  have h6_le : |(∫ p in (0 : ℝ)..1, ((stripDerivP u₂ q p - laminarDerivProfile Ω s p) ^ 3 -
          (A₂ * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 3) /
          (laminarDerivProfile Ω s p) ^ 4) -
        ∫ p in (0 : ℝ)..1, ((stripDerivP u₁ q p - laminarDerivProfile Ω s p) ^ 3 -
          (A₁ * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 3) /
          (laminarDerivProfile Ω s p) ^ 4| ≤ K₆ * X := by
    refine hT6.trans (mul_le_mul_of_nonneg_left ?_ hK₆_nn)
    dsimp only [X]; linarith only [hx1, hx2c, hx3b, hx4a, hx4b, hx4c, hx5a, hx5b]
  have h7_le : |(∫ p in (0 : ℝ)..1, (stripDerivP u₂ q p - laminarDerivProfile Ω s p) ^ 4 /
          (stripDerivP u₂ q p * (laminarDerivProfile Ω s p) ^ 4)) -
        ∫ p in (0 : ℝ)..1, (stripDerivP u₁ q p - laminarDerivProfile Ω s p) ^ 4 /
          (stripDerivP u₁ q p * (laminarDerivProfile Ω s p) ^ 4)| ≤ K₇ * X := by
    refine hT7.trans (mul_le_mul_of_nonneg_left ?_ hK₇_nn)
    dsimp only [X]; linarith only [hx2a, hx2b, hx2c, hx3b, hx4a, hx4b, hx4c, hx5a, hx5b]
  have h8_le : |(∫ p in (0 : ℝ)..1, (stripDerivQ u₂ q p) ^ 2 *
          (stripDerivP u₂ q p - laminarDerivProfile Ω s p) /
          (stripDerivP u₂ q p * laminarDerivProfile Ω s p)) -
        ∫ p in (0 : ℝ)..1, (stripDerivQ u₁ q p) ^ 2 *
          (stripDerivP u₁ q p - laminarDerivProfile Ω s p) /
          (stripDerivP u₁ q p * laminarDerivProfile Ω s p)| ≤ K₈ * X := by
    refine hT8.trans (mul_le_mul_of_nonneg_left ?_ hK₈_nn)
    dsimp only [X]; linarith only [hx2a, hx2b, hx2c, hx3b, hx4a, hx4b, hx5a]
  rw [hdiff_id]
  set t12 := 2 * μ * A₂ * v1₂ - 2 * μ * A₁ * v1₁ - (v1₂ ^ 2 - v1₁ ^ 2)
  set t3 := (∫ p in (0 : ℝ)..1, vp₂ p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) -
    ∫ p in (0 : ℝ)..1, vp₁ p ^ 2 / (laminarDerivProfile Ω s p) ^ 3
  set t4 := (∫ p in (0 : ℝ)..1, vq₂ p ^ 2 / laminarDerivProfile Ω s p) -
    ∫ p in (0 : ℝ)..1, vq₁ p ^ 2 / laminarDerivProfile Ω s p
  set t5 := m₀⁻¹ * (2 * P₂ * EA₂ + EA₂ ^ 2) - m₀⁻¹ * (2 * P₁ * EA₁ + EA₁ ^ 2)
  set t6 := (∫ p in (0 : ℝ)..1, ((stripDerivP u₂ q p - laminarDerivProfile Ω s p) ^ 3 -
      (A₂ * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 3) /
      (laminarDerivProfile Ω s p) ^ 4) -
    ∫ p in (0 : ℝ)..1, ((stripDerivP u₁ q p - laminarDerivProfile Ω s p) ^ 3 -
      (A₁ * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 3) /
      (laminarDerivProfile Ω s p) ^ 4
  set t7 := (∫ p in (0 : ℝ)..1, (stripDerivP u₂ q p - laminarDerivProfile Ω s p) ^ 4 /
      (stripDerivP u₂ q p * (laminarDerivProfile Ω s p) ^ 4)) -
    ∫ p in (0 : ℝ)..1, (stripDerivP u₁ q p - laminarDerivProfile Ω s p) ^ 4 /
      (stripDerivP u₁ q p * (laminarDerivProfile Ω s p) ^ 4)
  set t8 := (∫ p in (0 : ℝ)..1, (stripDerivQ u₂ q p) ^ 2 *
      (stripDerivP u₂ q p - laminarDerivProfile Ω s p) /
      (stripDerivP u₂ q p * laminarDerivProfile Ω s p)) -
    ∫ p in (0 : ℝ)..1, (stripDerivQ u₁ q p) ^ 2 *
      (stripDerivP u₁ q p - laminarDerivProfile Ω s p) /
      (stripDerivP u₁ q p * laminarDerivProfile Ω s p)
  have htri1 := abs_add_le (t12 + t3 - t4 - t5 - t6 + t7) t8
  have htri2 := abs_add_le (t12 + t3 - t4 - t5 - t6) t7
  have htri3 := abs_sub (t12 + t3 - t4 - t5) t6
  have htri4 := abs_sub (t12 + t3 - t4) t5
  have htri5 := abs_sub (t12 + t3) t4
  have htri6 := abs_add_le t12 t3
  dsimp only [C_ff]
  linarith only [htri1, htri2, htri3, htri4, htri5, htri6,
    h14_le, h5_le, h6_le, h7_le, h8_le, hX_nn]

end DifferenceFlowForce

end WaterWave
