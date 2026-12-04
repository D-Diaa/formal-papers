module

public import PaperLib.Analysis.RotationalWaterWaves.CriticalLocalEnergy

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Localized Reduced Hamiltonian and Unit-Step Critical Estimates

This module builds on `CriticalLocalEnergy` to establish the localized reduced Hamiltonian bound,
unit-interval remainder and increment bounds, and the master `critical_localized_estimates` package
for small-amplitude near-critical waves with laminar flow force.

## Main declarations

- `WaterWave.critical_localized_estimates`: localized slaving, local energy equivalence
  $\frac{1}{2} r^2 \le \mu A^2 + P^2 \le \frac{3}{2} r^2$, localized reduced Hamiltonian
  $|m_0^{-1} P^2 - \mu A^2 + \beta A^3| \le C_{\mathrm{loc}} \mu r^2$, and unit-step remainder
  and increment bounds.
-/

open scoped Topology
open Set Filter MeasureTheory intervalIntegral

namespace WaterWave

public section LocalizedCritical

/-- Private helper: localized reduced Hamiltonian bound
$|m_0^{-1} P(q_0)^2 - \mu A(q_0)^2 + \beta A(q_0)^3| \le C_h \mu r^2(q_0)$. -/
private lemma localized_hamiltonian_bound {mH MH m0Min cg C_b C_e : ℝ}
    (hmH : 0 < mH) (hMH : mH ≤ MH) (hm0Min : 0 < m0Min) (hcg : 0 < cg)
    (hCb_pos : 0 < C_b) (hCe_pos : 0 < C_e) :
    ∃ C_h : ℝ, 0 < C_h ∧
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
        ∀ {h : ℝ → ℝ → ℝ},
        IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) h →
        waveFlowForce ω (laminarBernoulli (vorticityPrimitive ω) s) h =
          laminarAuxSigma (vorticityPrimitive ω) (laminarBernoulli (vorticityPrimitive ω) s) s →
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
        (∫ q : ℝ, expWeight (cg / 4) (q - q₀) * waveTransverseEnergy (vorticityPrimitive ω) s h q) ≤
          C_e * criticalExcess (vorticityPrimitive ω) s *
            waveLocalEnergy (vorticityPrimitive ω) s (cg / 4) h q₀ →
        let Ω := vorticityPrimitive ω
        |(criticalModeNorm Ω s)⁻¹ * waveMomentum Ω s h q₀ ^ 2 -
            criticalExcess Ω s * waveAmp Ω s h q₀ ^ 2 +
            criticalCubicCoeff Ω s * waveAmp Ω s h q₀ ^ 3| ≤
          C_h * criticalExcess Ω s * waveLocalEnergy Ω s (cg / 4) h q₀ := by
  obtain ⟨C₀, hC₀_pos, hbasic⟩ := single_wave_basic_bounds hmH hMH hm0Min
  obtain ⟨C_EA, hCEA_pos, hEA_all⟩ := single_wave_EA_bound hmH hMH hm0Min
  obtain ⟨C_EP, hCEP_pos, hEP_all⟩ := single_wave_EP_bound hmH hMH hm0Min
  obtain ⟨C_FF, hCFF_pos, hFF_all⟩ := single_wave_flowForce_rem hmH hMH hm0Min
  have hMH_pos : 0 < MH := hmH.trans_le hMH
  let ν : ℝ := cg / 4
  have hν_pos : 0 < ν := by positivity
  let B_A : ℝ := 4 / mH ^ 5
  have hBA_pos : 0 < B_A := by positivity
  let c_m : ℝ := (2 + 24 * MH ^ 5 * B_A) / m0Min
  let dG : ℝ := (2 * C_EP / m0Min) * (B_A * C_b + C_b) + c_m * C_EA * C_b
  let dSq : ℝ := (2 * C_EP / m0Min) * (1 + B_A) + c_m * C_EA * (B_A + C_b)
  let dEv : ℝ := (2 * C_EP / m0Min) * C_b + c_m * C_EA * B_A
  let C_h : ℝ := C_FF * (ν * (1 + B_A + C_b) * Real.sqrt (C_e / ν) + ν * C_e + B_A ^ 2 + B_A) +
    (dG / (2 * ν) + dSq * Real.sqrt (C_e / ν) / 2 + dEv * C_e / 2)
  have hCh_pos : 0 < C_h := by positivity
  refine ⟨C_h, hCh_pos, ?_⟩
  intro γ ω hω s hs hI_lo hI_hi hHp_b hm0_lo hμ_pos hμ_le1 ε hε₀ hε_cap
    h hh hS hsmall hA_boot hP_boot q₀ hIv_le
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
  let g : ℝ → ℝ := fun q ↦ μ * A q ^ 2 + P q ^ 2
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hm0_pos : 0 < m₀ := hm0Min.trans_le hm0_lo
  have hβ_b := criticalCubicCoeff_bounds hΩ hs hmH hI_lo hI_hi hHp_b
  have hβ_pos : 0 < β := lt_of_lt_of_le (pow_pos hmH 5) hβ_b.1
  have hsqrtμ_le1 : Real.sqrt μ ≤ 1 := (Real.sqrt_le_sqrt hμ_le1).trans_eq Real.sqrt_one
  have hA_BA : ∀ q : ℝ, |A q| ≤ B_A * μ := fun q ↦
    (hA_boot q).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) (pow_pos hmH 5) hβ_b.1) hμ_pos.le)
  have hP_Cb : ∀ q : ℝ, |P q| ≤ C_b * μ * Real.sqrt μ := hP_boot
  have hP_Cbμ : ∀ q : ℝ, |P q| ≤ C_b * μ := fun q ↦
    (hP_Cb q).trans (by
      have := mul_le_mul_of_nonneg_left hsqrtμ_le1 (show (0 : ℝ) ≤ C_b * μ by positivity)
      linarith)
  obtain ⟨_, _, hdA, hdP, hA_cont, _, hP_cont, hEA_cont, hEP_cont, hEv_cont⟩ :=
    single_wave_derivs_and_cont hω hs hh
  have hEv_nn : ∀ q : ℝ, 0 ≤ Ev q := fun q ↦ (slice_v1_sq_le_Ev hω hs hmH hHp_b hh q).1
  have hEv_b : ∀ q : ℝ, Ev q ≤ C₀ * ε ^ 2 := fun q ↦
    (hbasic hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_cap hh hsmall q).2.2.2.2.1
  have hg_cont : Continuous g := (continuous_const.mul (hA_cont.pow 2)).add (hP_cont.pow 2)
  have hg_bdd_pt : ∀ q : ℝ, g q ≤ μ * (B_A * μ) ^ 2 + (C_b * μ) ^ 2 := fun q ↦ by
    have h1 : A q ^ 2 ≤ (B_A * μ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hA_BA q) 2
    have h2 : P q ^ 2 ≤ (C_b * μ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hP_Cbμ q) 2
    dsimp only [g]; linarith [mul_le_mul_of_nonneg_left h1 hμ_pos.le]
  have hIg := integrable_expWeight_shift_mul hν_pos q₀ hg_cont
    ⟨μ * (B_A * μ) ^ 2 + (C_b * μ) ^ 2, fun q ↦ by
      rw [abs_of_nonneg (by dsimp only [g]; positivity)]; exact hg_bdd_pt q⟩
  have hISq := integrable_expWeight_shift_mul hν_pos q₀
    (show Continuous (fun q ↦ Real.sqrt (g q) * Real.sqrt (Ev q)) from
      hg_cont.sqrt.mul hEv_cont.sqrt)
    ⟨Real.sqrt (μ * (B_A * μ) ^ 2 + (C_b * μ) ^ 2) * Real.sqrt (C₀ * ε ^ 2), fun q ↦ by
      rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      exact mul_le_mul (Real.sqrt_le_sqrt (hg_bdd_pt q)) (Real.sqrt_le_sqrt (hEv_b q))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)⟩
  have hIEv := integrable_expWeight_shift_mul hν_pos q₀ hEv_cont
    ⟨C₀ * ε ^ 2, fun q ↦ by rw [abs_of_nonneg (hEv_nn q)]; exact hEv_b q⟩
  have hCS := weighted_sqrt_g_Ev_le hν_pos hCe_pos hμ_pos hA_cont hP_cont hEv_cont
    ⟨B_A * μ, hA_BA⟩ ⟨C_b * μ, hP_Cbμ⟩ hEv_nn ⟨C₀ * ε ^ 2, hEv_b⟩ q₀ hIv_le
  let f : ℝ → ℝ := fun q ↦ m₀⁻¹ * P q ^ 2 - μ * A q ^ 2 + β * A q ^ 3
  let f' : ℝ → ℝ := fun q ↦
    (2 / m₀) * P q * EP q + ((-2 * μ * A q + 3 * β * A q ^ 2) / m₀) * EA q
  have hf_cont : Continuous f :=
    ((continuous_const.mul (hP_cont.pow 2)).sub (continuous_const.mul (hA_cont.pow 2))).add
      (continuous_const.mul (hA_cont.pow 3))
  have hf'_cont : Continuous f' :=
    ((continuous_const.mul hP_cont).mul hEP_cont).add
      ((((continuous_const.mul hA_cont).add
        (continuous_const.mul (hA_cont.pow 2))).div_const m₀).mul hEA_cont)
  have hf_deriv : ∀ q : ℝ, HasDerivAt f (f' q) q := fun q ↦ by
    have h1 : HasDerivAt (fun x ↦ m₀⁻¹ * P x ^ 2)
        (m₀⁻¹ * (2 * P q ^ (2 - 1) * (μ * A q - (3 / 2 : ℝ) * β * A q ^ 2 + EP q))) q :=
      ((hdP q).pow 2).const_mul m₀⁻¹
    have h2 : HasDerivAt (fun x ↦ μ * A x ^ 2)
        (μ * (2 * A q ^ (2 - 1) * ((P q + EA q) / m₀))) q := ((hdA q).pow 2).const_mul μ
    have h3 : HasDerivAt (fun x ↦ β * A x ^ 3)
        (β * (3 * A q ^ (3 - 1) * ((P q + EA q) / m₀))) q := ((hdA q).pow 3).const_mul β
    refine ((h1.sub h2).add h3).congr_deriv ?_
    dsimp only [f']; norm_num; field_simp [hm0_pos.ne']; ring
  have hsqrt_A : ∀ q : ℝ, Real.sqrt μ * |A q| ≤ Real.sqrt (g q) := fun q ↦ by
    rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg μ) (abs_nonneg (A q)))]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, Real.sq_sqrt hμ_pos.le, sq_abs]; dsimp only [g]; linarith [sq_nonneg (P q)]
  have hsqrt_P : ∀ q : ℝ, |P q| ≤ Real.sqrt (g q) := fun q ↦ by
    rw [← Real.sqrt_sq (abs_nonneg (P q))]
    refine Real.sqrt_le_sqrt ?_
    rw [sq_abs]; dsimp only [g]; linarith [show 0 ≤ μ * A q ^ 2 by positivity]
  have hf_pt : ∀ q : ℝ, |f q| ≤ C_FF * ((1 + B_A + C_b) * Real.sqrt μ *
      (Real.sqrt (g q) * Real.sqrt (Ev q)) + Ev q + (B_A ^ 2 + B_A) * μ * g q) := fun q ↦ by
    have hff := hFF_all hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_cap hh hS hsmall q
    have h1 : μ * |A q| ≤ Real.sqrt μ * Real.sqrt (g q) := by
      have := mul_le_mul_of_nonneg_left (hsqrt_A q) (Real.sqrt_nonneg μ)
      have hr : Real.sqrt μ * (Real.sqrt μ * |A q|) = μ * |A q| := by
        rw [← mul_assoc, Real.mul_self_sqrt hμ_pos.le]
      linarith
    have h2 : A q ^ 2 ≤ B_A * Real.sqrt μ * Real.sqrt (g q) := by
      rw [← sq_abs]
      have h2a := mul_le_mul_of_nonneg_right (hA_BA q) (abs_nonneg (A q))
      have h2b := mul_le_mul_of_nonneg_left h1 hBA_pos.le
      linarith [show |A q| * |A q| = |A q| ^ 2 by ring,
        show B_A * μ * |A q| = B_A * (μ * |A q|) by ring]
    have h3 : P q ^ 2 ≤ C_b * Real.sqrt μ * Real.sqrt (g q) := by
      rw [← sq_abs]
      have h3a := mul_le_mul (hP_Cb q) (hsqrt_P q) (abs_nonneg _) (by positivity)
      have h3b := mul_le_mul_of_nonneg_left hμ_le1
        (show (0 : ℝ) ≤ C_b * Real.sqrt μ * Real.sqrt (g q) by positivity)
      linarith [show |P q| * |P q| = |P q| ^ 2 by ring]
    have h4 : A q ^ 4 ≤ B_A ^ 2 * μ * g q := by
      have h4a : A q ^ 2 ≤ B_A ^ 2 * μ ^ 2 := by
        rw [← sq_abs]; have := pow_le_pow_left₀ (abs_nonneg _) (hA_BA q) 2
        linarith [show (B_A * μ) ^ 2 = B_A ^ 2 * μ ^ 2 by ring]
      have h4b := mul_le_mul_of_nonneg_right h4a (sq_nonneg (A q))
      have h4c := mul_le_mul_of_nonneg_left
        (show μ * A q ^ 2 ≤ g q by dsimp only [g]; linarith [sq_nonneg (P q)])
        (show (0 : ℝ) ≤ B_A ^ 2 * μ by positivity)
      linarith [show A q ^ 2 * A q ^ 2 = A q ^ 4 by ring,
        show B_A ^ 2 * μ ^ 2 * A q ^ 2 = B_A ^ 2 * μ * (μ * A q ^ 2) by ring]
    have h5 : P q ^ 2 * |A q| ≤ B_A * μ * g q := by
      have h5a := mul_le_mul (show P q ^ 2 ≤ g q by
        dsimp only [g]; linarith [show 0 ≤ μ * A q ^ 2 by positivity]) (hA_BA q)
        (abs_nonneg _) (by dsimp only [g]; positivity)
      linarith
    have hsq := mul_le_mul_of_nonneg_right (by linarith : μ * |A q| + A q ^ 2 + P q ^ 2 ≤
      (1 + B_A + C_b) * Real.sqrt μ * Real.sqrt (g q)) (Real.sqrt_nonneg (Ev q))
    exact hff.trans (mul_le_mul_of_nonneg_left (by linarith) hCFF_pos.le)
  have hf'_pt : ∀ q : ℝ, |f' q| ≤
      dG * μ * g q + dSq * μ * (Real.sqrt (g q) * Real.sqrt (Ev q)) + dEv * μ * Ev q := fun q ↦ by
    have hEA := hEA_all hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_cap hh hsmall q
    have hEP := hEP_all hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_cap hh hsmall q
    have hinv : m₀⁻¹ ≤ m0Min⁻¹ := (inv_le_inv₀ hm0_pos hm0Min).mpr hm0_lo
    have ht1 : |(2 / m₀) * P q * EP q| ≤
        (2 * C_EP / m0Min) * ((1 + B_A) * μ * (Real.sqrt (g q) * Real.sqrt (Ev q)) +
          C_b * μ * Ev q + (B_A * C_b + C_b) * μ * g q) := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hm0_pos]
      have hc : (2 / m₀) * |P q| * |EP q| ≤ (2 * C_EP / m0Min) *
          (|P q| * ((μ + |A q|) * Real.sqrt (Ev q)) + |P q| * Ev q +
            |P q| * |A q| ^ 3 + |P q| * P q ^ 2) := by
        have h1 : 2 / m₀ ≤ 2 / m0Min := div_le_div_of_nonneg_left zero_le_two hm0Min hm0_lo
        have h2 := mul_le_mul_of_nonneg_left hEP (abs_nonneg (P q))
        have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
        linarith [show 2 / m0Min * (|P q| * (C_EP * ((μ + |A q|) * Real.sqrt (Ev q) + Ev q +
            |A q| ^ 3 + P q ^ 2))) = (2 * C_EP / m0Min) *
          (|P q| * ((μ + |A q|) * Real.sqrt (Ev q)) + |P q| * Ev q +
            |P q| * |A q| ^ 3 + |P q| * P q ^ 2) by ring]
      have ha1 : |P q| * ((μ + |A q|) * Real.sqrt (Ev q)) ≤
          (1 + B_A) * μ * (Real.sqrt (g q) * Real.sqrt (Ev q)) := by
        have := mul_le_mul (hsqrt_P q) (show μ + |A q| ≤ (1 + B_A) * μ by linarith [hA_BA q])
          (by positivity) (Real.sqrt_nonneg _)
        have := mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg (Ev q)); linarith
      have ha2 : |P q| * Ev q ≤ C_b * μ * Ev q := mul_le_mul_of_nonneg_right (hP_Cbμ q) (hEv_nn q)
      have ha3 : |P q| * |A q| ^ 3 ≤ B_A * C_b * μ * g q := by
        have h1 : |P q| * |A q| ≤ B_A * C_b * μ ^ 2 := by
          have := mul_le_mul (hP_Cbμ q) (hA_BA q) (abs_nonneg _) (by positivity); linarith
        have h2 : |P q| * |A q| ^ 3 = (|P q| * |A q|) * A q ^ 2 := by rw [← sq_abs]; ring
        have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (A q))
        have h4 := mul_le_mul_of_nonneg_left
          (show μ * A q ^ 2 ≤ g q by dsimp only [g]; linarith [sq_nonneg (P q)])
          (show (0 : ℝ) ≤ B_A * C_b * μ by positivity)
        linarith [show B_A * C_b * μ ^ 2 * A q ^ 2 = B_A * C_b * μ * (μ * A q ^ 2) by ring]
      have ha4 : |P q| * P q ^ 2 ≤ C_b * μ * g q := by
        have hp2 : P q ^ 2 ≤ g q := by
          dsimp only [g]; linarith [show 0 ≤ μ * A q ^ 2 by positivity]
        have := mul_le_mul (hP_Cbμ q) hp2 (sq_nonneg _) (by positivity)
        linarith
      exact hc.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have ht2 : |((-2 * μ * A q + 3 * β * A q ^ 2) / m₀) * EA q| ≤
        c_m * C_EA * (C_b * μ * g q + (B_A + C_b) * μ * (Real.sqrt (g q) * Real.sqrt (Ev q)) +
          B_A * μ * Ev q) := by
      rw [abs_mul, abs_div, abs_of_pos hm0_pos]
      have hcoef : |-2 * μ * A q + 3 * β * A q ^ 2| / m₀ ≤ c_m * (μ * |A q|) := by
        have h1 : |-2 * μ * A q| = 2 * (μ * |A q|) := by
          rw [show -2 * μ * A q = (-2) * (μ * A q) by ring, abs_mul, abs_mul,
            show |(-2 : ℝ)| = 2 by norm_num, abs_of_pos hμ_pos]
        have h2 : |3 * β * A q ^ 2| ≤ 24 * MH ^ 5 * B_A * (μ * |A q|) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hβ_pos, abs_pow]
          have h2a := mul_le_mul (mul_le_mul_of_nonneg_left hβ_b.2 (by norm_num : (0 : ℝ) ≤ 3))
            (hA_BA q) (abs_nonneg _) (by positivity)
          have h2b := mul_le_mul_of_nonneg_right h2a (abs_nonneg (A q))
          linarith [show 3 * β * |A q| * |A q| = 3 * β * |A q| ^ 2 by ring]
        have h3 : |-2 * μ * A q + 3 * β * A q ^ 2| ≤ (2 + 24 * MH ^ 5 * B_A) * (μ * |A q|) := by
          linarith [abs_add_le (-2 * μ * A q) (3 * β * A q ^ 2)]
        have h4 := div_le_div₀ (by positivity) h3 hm0Min hm0_lo
        dsimp only [c_m]; linarith [show (2 + 24 * MH ^ 5 * B_A) * (μ * |A q|) / m0Min =
          (2 + 24 * MH ^ 5 * B_A) / m0Min * (μ * |A q|) by ring]
      have hmul1 := mul_le_mul hcoef hEA (abs_nonneg _) (by positivity)
      have hb1 : μ * |A q| * (|A q| * |P q|) ≤ C_b * μ * g q := by
        have heq : μ * |A q| * (|A q| * |P q|) = (μ * A q ^ 2) * |P q| := by rw [← sq_abs]; ring
        have h1 := mul_le_mul (show μ * A q ^ 2 ≤ g q by dsimp only [g]; linarith [sq_nonneg (P q)])
          (hP_Cbμ q) (abs_nonneg _) (by dsimp only [g]; positivity)
        linarith
      have hb2 : μ * |A q| * ((|A q| + |P q|) * Real.sqrt (Ev q)) ≤
          (B_A + C_b) * μ * (Real.sqrt (g q) * Real.sqrt (Ev q)) := by
        have h1 : Real.sqrt μ * (|A q| + |P q|) ≤ (B_A + C_b) * μ := by
          have h1a := mul_le_mul_of_nonneg_left (show |A q| + |P q| ≤ (B_A + C_b) * μ by
            linarith [hA_BA q, hP_Cbμ q]) (Real.sqrt_nonneg μ)
          have h1b := mul_le_mul_of_nonneg_right hsqrtμ_le1
            (show (0 : ℝ) ≤ (B_A + C_b) * μ by positivity)
          linarith
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul (hsqrt_A q) h1 (by positivity)
          (Real.sqrt_nonneg _)) (Real.sqrt_nonneg (Ev q))
        have heq : Real.sqrt μ * |A q| * (Real.sqrt μ * (|A q| + |P q|)) * Real.sqrt (Ev q) =
            μ * |A q| * ((|A q| + |P q|) * Real.sqrt (Ev q)) := by
          calc Real.sqrt μ * |A q| * (Real.sqrt μ * (|A q| + |P q|)) * Real.sqrt (Ev q)
              = (Real.sqrt μ * Real.sqrt μ) * |A q| * ((|A q| + |P q|) * Real.sqrt (Ev q)) := by
                ring
            _ = μ * |A q| * ((|A q| + |P q|) * Real.sqrt (Ev q)) := by
                rw [Real.mul_self_sqrt hμ_pos.le]
        linarith
      have hb3 : μ * |A q| * Ev q ≤ B_A * μ * Ev q := by
        have h1 := mul_le_mul_of_nonneg_left (hA_BA q) hμ_pos.le
        have h2 := mul_le_mul_of_nonneg_left hμ_le1 (show (0 : ℝ) ≤ B_A * μ by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith) (hEv_nn q)
      have hmul2 := mul_le_mul_of_nonneg_left (by linarith :
        μ * |A q| * (|A q| * |P q| + (|A q| + |P q|) * Real.sqrt (Ev q) + Ev q) ≤
        C_b * μ * g q + (B_A + C_b) * μ * (Real.sqrt (g q) * Real.sqrt (Ev q)) +
          B_A * μ * Ev q) (show (0 : ℝ) ≤ c_m * C_EA by positivity)
      linarith [show c_m * (μ * |A q|) * (C_EA * (|A q| * |P q| +
          (|A q| + |P q|) * Real.sqrt (Ev q) + Ev q)) =
        c_m * C_EA * (μ * |A q| * (|A q| * |P q| + (|A q| + |P q|) * Real.sqrt (Ev q) + Ev q)) by
          ring]
    have htri := abs_add_le ((2 / m₀) * P q * EP q) (((-2 * μ * A q + 3 * β * A q ^ 2) / m₀) * EA q)
    dsimp only [dG, dSq, dEv]; linarith only [ht1, ht2, htri]
  have hf_bdd : ∃ B : ℝ, ∀ q : ℝ, |f q| ≤ B :=
    ⟨C_FF * ((1 + B_A + C_b) * Real.sqrt μ * (Real.sqrt (μ * (B_A * μ) ^ 2 + (C_b * μ) ^ 2) *
        Real.sqrt (C₀ * ε ^ 2)) + C₀ * ε ^ 2 +
        (B_A ^ 2 + B_A) * μ * (μ * (B_A * μ) ^ 2 + (C_b * μ) ^ 2)), fun q ↦
      (hf_pt q).trans (mul_le_mul_of_nonneg_left (by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt (hg_bdd_pt q))
          (Real.sqrt_le_sqrt (hEv_b q)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (show (0 : ℝ) ≤ (1 + B_A + C_b) * Real.sqrt μ by positivity)
        have h2 := mul_le_mul_of_nonneg_left (hg_bdd_pt q)
          (show (0 : ℝ) ≤ (B_A ^ 2 + B_A) * μ by positivity)
        linarith [hEv_b q]) hCFF_pos.le)⟩
  have hf'_bdd : ∃ B : ℝ, ∀ q : ℝ, |f' q| ≤ B :=
    ⟨dG * μ * (μ * (B_A * μ) ^ 2 + (C_b * μ) ^ 2) +
      dSq * μ * (Real.sqrt (μ * (B_A * μ) ^ 2 + (C_b * μ) ^ 2) * Real.sqrt (C₀ * ε ^ 2)) +
      dEv * μ * (C₀ * ε ^ 2), fun q ↦ (hf'_pt q).trans (by
      have h1 := mul_le_mul_of_nonneg_left (hg_bdd_pt q) (show (0 : ℝ) ≤ dG * μ by positivity)
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt (hg_bdd_pt q))
        (Real.sqrt_le_sqrt (hEv_b q)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (show (0 : ℝ) ≤ dSq * μ by positivity)
      have h3 := mul_le_mul_of_nonneg_left (hEv_b q) (show (0 : ℝ) ≤ dEv * μ by positivity)
      linarith)⟩
  have havg := abs_expWeight_avg_sub_le hν_pos q₀ hf_cont hf'_cont hf_bdd hf'_bdd hf_deriv
  have hrSq_nn : 0 ≤ rSq q₀ := waveLocalEnergy_nonneg hν_pos.le hμ_pos.le q₀
  have hg_int_eq : (∫ q : ℝ, expWeight ν (q - q₀) * g q) = rSq q₀ / ν := by
    dsimp only [rSq, g]; rw [waveLocalEnergy_apply]; field_simp [hν_pos.ne']; rfl
  have hIf_le : ν * |∫ q : ℝ, expWeight ν (q - q₀) * f q| ≤
      C_FF * (ν * (1 + B_A + C_b) * Real.sqrt (C_e / ν) + ν * C_e + B_A ^ 2 + B_A) *
        μ * rSq q₀ := by
    have hIf_int := integrable_expWeight_shift_mul hν_pos q₀ hf_cont hf_bdd
    have h1 : Integrable (fun q : ℝ ↦ (C_FF * ((1 + B_A + C_b) * Real.sqrt μ)) *
        (expWeight ν (q - q₀) * (Real.sqrt (g q) * Real.sqrt (Ev q)))) := hISq.const_mul _
    have h2 : Integrable (fun q : ℝ ↦ C_FF * (expWeight ν (q - q₀) * Ev q)) := hIEv.const_mul _
    have h3 : Integrable (fun q : ℝ ↦ (C_FF * ((B_A ^ 2 + B_A) * μ)) *
        (expWeight ν (q - q₀) * g q)) := hIg.const_mul _
    have h12 : Integrable (fun q : ℝ ↦ (C_FF * ((1 + B_A + C_b) * Real.sqrt μ)) *
          (expWeight ν (q - q₀) * (Real.sqrt (g q) * Real.sqrt (Ev q))) +
        C_FF * (expWeight ν (q - q₀) * Ev q)) := h1.add h2
    have habs_int : |∫ q : ℝ, expWeight ν (q - q₀) * f q| ≤
        ∫ q : ℝ, |expWeight ν (q - q₀) * f q| := by
      simpa only [Real.norm_eq_abs] using
        MeasureTheory.norm_integral_le_integral_norm (fun q : ℝ ↦ expWeight ν (q - q₀) * f q)
    have hmono : (∫ q : ℝ, |expWeight ν (q - q₀) * f q|) ≤
        ∫ q : ℝ, ((C_FF * ((1 + B_A + C_b) * Real.sqrt μ)) *
            (expWeight ν (q - q₀) * (Real.sqrt (g q) * Real.sqrt (Ev q))) +
          C_FF * (expWeight ν (q - q₀) * Ev q) +
          (C_FF * ((B_A ^ 2 + B_A) * μ)) * (expWeight ν (q - q₀) * g q)) := by
      refine integral_mono hIf_int.abs (h12.add h3) fun q ↦ ?_
      rw [abs_mul, abs_of_pos (expWeight_pos ν (q - q₀))]
      have := mul_le_mul_of_nonneg_left (hf_pt q) (expWeight_nonneg ν (q - q₀)); linarith
    have heval : (∫ q : ℝ, ((C_FF * ((1 + B_A + C_b) * Real.sqrt μ)) *
            (expWeight ν (q - q₀) * (Real.sqrt (g q) * Real.sqrt (Ev q))) +
          C_FF * (expWeight ν (q - q₀) * Ev q) +
          (C_FF * ((B_A ^ 2 + B_A) * μ)) * (expWeight ν (q - q₀) * g q))) =
        (C_FF * ((1 + B_A + C_b) * Real.sqrt μ)) *
            (∫ q : ℝ, expWeight ν (q - q₀) * (Real.sqrt (g q) * Real.sqrt (Ev q))) +
          C_FF * (∫ q : ℝ, expWeight ν (q - q₀) * Ev q) +
          (C_FF * ((B_A ^ 2 + B_A) * μ)) * (rSq q₀ / ν) := by
      rw [MeasureTheory.integral_add h12 h3, MeasureTheory.integral_add h1 h2,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul, hg_int_eq]
    have ha := mul_le_mul_of_nonneg_left hCS
      (show (0 : ℝ) ≤ C_FF * ((1 + B_A + C_b) * Real.sqrt μ) by positivity)
    have hb := mul_le_mul_of_nonneg_left hIv_le hCFF_pos.le
    have hmul := mul_le_mul_of_nonneg_left (by linarith only [habs_int, hmono, heval, ha, hb] :
      |∫ q : ℝ, expWeight ν (q - q₀) * f q| ≤
        C_FF * ((1 + B_A + C_b) * Real.sqrt μ) * (Real.sqrt (C_e / ν) * Real.sqrt μ * rSq q₀) +
        C_FF * (C_e * μ * rSq q₀) + C_FF * ((B_A ^ 2 + B_A) * μ) * (rSq q₀ / ν)) hν_pos.le
    have hr : ν * (C_FF * ((1 + B_A + C_b) * Real.sqrt μ) *
          (Real.sqrt (C_e / ν) * Real.sqrt μ * rSq q₀) +
        C_FF * (C_e * μ * rSq q₀) + C_FF * ((B_A ^ 2 + B_A) * μ) * (rSq q₀ / ν)) =
        C_FF * (ν * (1 + B_A + C_b) * Real.sqrt (C_e / ν) + ν * C_e + B_A ^ 2 + B_A) *
          μ * rSq q₀ := by
      have hsq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ_pos.le
      field_simp [hν_pos.ne']
      rw [hsq]
      ring
    linarith only [hmul, hr]
  have hIf'_le : (1 / 2 : ℝ) * (∫ q : ℝ, expWeight ν (q - q₀) * |f' q|) ≤
      (dG / (2 * ν) + dSq * Real.sqrt (C_e / ν) / 2 + dEv * C_e / 2) * μ * rSq q₀ := by
    have hIf'_int := integrable_expWeight_shift_mul hν_pos q₀ hf'_cont.abs
      (hf'_bdd.imp fun B hB q ↦ by simpa only [abs_abs] using hB q)
    have h1 : Integrable (fun q : ℝ ↦ (dG * μ) * (expWeight ν (q - q₀) * g q)) := hIg.const_mul _
    have h2 : Integrable (fun q : ℝ ↦ (dSq * μ) *
        (expWeight ν (q - q₀) * (Real.sqrt (g q) * Real.sqrt (Ev q)))) := hISq.const_mul _
    have h3 : Integrable (fun q : ℝ ↦ (dEv * μ) * (expWeight ν (q - q₀) * Ev q)) :=
      hIEv.const_mul _
    have h12 : Integrable (fun q : ℝ ↦ (dG * μ) * (expWeight ν (q - q₀) * g q) +
        (dSq * μ) * (expWeight ν (q - q₀) * (Real.sqrt (g q) * Real.sqrt (Ev q)))) := h1.add h2
    have hmono : (∫ q : ℝ, expWeight ν (q - q₀) * |f' q|) ≤
        ∫ q : ℝ, ((dG * μ) * (expWeight ν (q - q₀) * g q) +
          (dSq * μ) * (expWeight ν (q - q₀) * (Real.sqrt (g q) * Real.sqrt (Ev q))) +
          (dEv * μ) * (expWeight ν (q - q₀) * Ev q)) := by
      refine integral_mono hIf'_int (h12.add h3) fun q ↦ ?_
      have := mul_le_mul_of_nonneg_left (hf'_pt q) (expWeight_nonneg ν (q - q₀)); linarith
    have heval : (∫ q : ℝ, ((dG * μ) * (expWeight ν (q - q₀) * g q) +
          (dSq * μ) * (expWeight ν (q - q₀) * (Real.sqrt (g q) * Real.sqrt (Ev q))) +
          (dEv * μ) * (expWeight ν (q - q₀) * Ev q))) =
        (dG * μ) * (rSq q₀ / ν) +
        (dSq * μ) * (∫ q : ℝ, expWeight ν (q - q₀) * (Real.sqrt (g q) * Real.sqrt (Ev q))) +
        (dEv * μ) * (∫ q : ℝ, expWeight ν (q - q₀) * Ev q) := by
      rw [MeasureTheory.integral_add h12 h3, MeasureTheory.integral_add h1 h2,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul, hg_int_eq]
    have ha := mul_le_mul_of_nonneg_left hCS (show (0 : ℝ) ≤ dSq * μ by positivity)
    have hb := mul_le_mul_of_nonneg_left hIv_le (show (0 : ℝ) ≤ dEv * μ by positivity)
    have ht1 : (1 / 2 : ℝ) * ((dG * μ) * (rSq q₀ / ν)) = (dG / (2 * ν)) * μ * rSq q₀ := by
      field_simp [hν_pos.ne']
    have ht2 : (1 / 2 : ℝ) * ((dSq * μ) * (Real.sqrt (C_e / ν) * Real.sqrt μ * rSq q₀)) ≤
        (dSq * Real.sqrt (C_e / ν) / 2) * μ * rSq q₀ := by
      have := mul_le_mul_of_nonneg_left hsqrtμ_le1
        (show (0 : ℝ) ≤ (dSq * Real.sqrt (C_e / ν) / 2) * μ * rSq q₀ by positivity)
      linarith
    have ht3 : (1 / 2 : ℝ) * ((dEv * μ) * (C_e * μ * rSq q₀)) ≤ (dEv * C_e / 2) * μ * rSq q₀ := by
      have := mul_le_mul_of_nonneg_left hμ_le1
        (show (0 : ℝ) ≤ (dEv * C_e / 2) * μ * rSq q₀ by positivity)
      linarith
    linarith only [hmono, heval, ha, hb, ht1, ht2, ht3]
  have hf_q0 : |f q₀| ≤ ν * |∫ q : ℝ, expWeight ν (q - q₀) * f q| +
      (1 / 2 : ℝ) * ∫ q : ℝ, expWeight ν (q - q₀) * |f' q| := by
    have htri := abs_sub_abs_le_abs_sub (f q₀) (ν * ∫ q : ℝ, expWeight ν (q - q₀) * f q)
    rw [abs_sub_comm, abs_mul, abs_of_pos hν_pos] at htri
    linarith
  dsimp only [C_h]; linarith only [hf_q0, hIf_le, hIf'_le]

/-- Private helper: unit-interval bounds on $\int_a^b |E_A|$, $\int_a^b |E_P|$,
$|A(t) - A(q_0)|$, and $|P(t) - P(q_0)|$ in terms of $\sqrt{r^2(q_0)}$. -/
private lemma localized_unit_step_bounds {mH MH m0Min cg C_b C_e : ℝ}
    (hmH : 0 < mH) (hMH : mH ≤ MH) (hm0Min : 0 < m0Min) (hcg : 0 < cg)
    (hCb_pos : 0 < C_b) (hCe_pos : 0 < C_e) :
    ∃ C_u : ℝ, 0 < C_u ∧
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
        (∀ q : ℝ,
          (∫ x : ℝ, expWeight (cg / 4) (x - q) *
            waveTransverseEnergy (vorticityPrimitive ω) s h x) ≤
          C_e * criticalExcess (vorticityPrimitive ω) s *
            waveLocalEnergy (vorticityPrimitive ω) s (cg / 4) h q ∧
          criticalExcess (vorticityPrimitive ω) s * waveAmp (vorticityPrimitive ω) s h q ^ 2 +
            waveMomentum (vorticityPrimitive ω) s h q ^ 2 ≤
          (3 / 2 : ℝ) * waveLocalEnergy (vorticityPrimitive ω) s (cg / 4) h q) →
        ∀ q₀ : ℝ,
        let Ω := vorticityPrimitive ω
        let ν := cg / 4
        let μ := criticalExcess Ω s
        let rSq := waveLocalEnergy Ω s ν h
        (∀ a b : ℝ, q₀ ≤ a → a ≤ b → b ≤ q₀ + 1 →
          (∫ x in a..b, |waveAmpError Ω s h x|) ≤ C_u * μ * Real.sqrt (rSq q₀) ∧
          (∫ x in a..b, |waveMomError Ω s h x|) ≤
            C_u * μ * Real.sqrt μ * Real.sqrt (rSq q₀)) ∧
        (∀ t ∈ Icc q₀ (q₀ + 1),
          |waveAmp Ω s h t - waveAmp Ω s h q₀| ≤ C_u * Real.sqrt (rSq q₀) ∧
          |waveMomentum Ω s h t - waveMomentum Ω s h q₀| ≤
            C_u * Real.sqrt μ * Real.sqrt (rSq q₀)) := by
  obtain ⟨C₀, hC₀_pos, hbasic⟩ := single_wave_basic_bounds hmH hMH hm0Min
  obtain ⟨C_EA, hCEA_pos, hEA_all⟩ := single_wave_EA_bound hmH hMH hm0Min
  obtain ⟨C_EP, hCEP_pos, hEP_all⟩ := single_wave_EP_bound hmH hMH hm0Min
  have hMH_pos : 0 < MH := hmH.trans_le hMH
  let ν : ℝ := cg / 4
  have hν_pos : 0 < ν := by positivity
  let B_A : ℝ := 4 / mH ^ 5
  have hBA_pos : 0 < B_A := by positivity
  let E_w : ℝ := Real.exp (2 * ν)
  let c_loc : ℝ := Real.sqrt ((3 / 2 : ℝ) * E_w)
  let c_r : ℝ := Real.sqrt (B_A ^ 2 + C_b ^ 2)
  let c_sq : ℝ := E_w * Real.sqrt (C_e / ν)
  let c_ev : ℝ := E_w * C_e * c_r
  let K_EA : ℝ := C_EA * (B_A * c_loc + (B_A + C_b) * c_sq + c_ev)
  let K_EP : ℝ := C_EP * ((1 + B_A) * c_sq + c_ev + (B_A ^ 2 + C_b) * c_loc)
  let K_dA : ℝ := (c_loc + K_EA) / m0Min
  let K_dP : ℝ := (1 + 12 * MH ^ 5 * B_A) * c_loc + K_EP
  let C_u : ℝ := max (max K_EA K_EP) (max K_dA K_dP)
  have hCu_pos : 0 < C_u := lt_of_lt_of_le (by positivity : 0 < K_EA)
    ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨C_u, hCu_pos, ?_⟩
  intro γ ω hω s hs hI_lo hI_hi hHp_b hm0_lo hμ_pos hμ_le1 ε hε₀ hε_cap
    h hh hsmall hA_boot hP_boot hloc q₀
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
  have hm0_pos : 0 < m₀ := hm0Min.trans_le hm0_lo
  have hβ_b := criticalCubicCoeff_bounds hΩ hs hmH hI_lo hI_hi hHp_b
  have hβ_pos : 0 < β := lt_of_lt_of_le (pow_pos hmH 5) hβ_b.1
  have hsqrtμ_le1 : Real.sqrt μ ≤ 1 := (Real.sqrt_le_sqrt hμ_le1).trans_eq Real.sqrt_one
  have hA_BA : ∀ q : ℝ, |A q| ≤ B_A * μ := fun q ↦
    (hA_boot q).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) (pow_pos hmH 5) hβ_b.1) hμ_pos.le)
  have hP_Cb : ∀ q : ℝ, |P q| ≤ C_b * μ * Real.sqrt μ := hP_boot
  have hP_Cbμ : ∀ q : ℝ, |P q| ≤ C_b * μ := fun q ↦
    (hP_Cb q).trans (by
      have := mul_le_mul_of_nonneg_left hsqrtμ_le1 (show (0 : ℝ) ≤ C_b * μ by positivity)
      linarith)
  obtain ⟨_, _, hdA, hdP, hA_cont, _, hP_cont, hEA_cont, hEP_cont, hEv_cont⟩ :=
    single_wave_derivs_and_cont hω hs hh
  have hEv_nn : ∀ q : ℝ, 0 ≤ Ev q := fun q ↦ (slice_v1_sq_le_Ev hω hs hmH hHp_b hh q).1
  have hEv_b : ∀ q : ℝ, Ev q ≤ C₀ * ε ^ 2 := fun q ↦
    (hbasic hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_cap hh hsmall q).2.2.2.2.1
  have hrSq_nn : 0 ≤ rSq q₀ := waveLocalEnergy_nonneg hν_pos.le hμ_pos.le q₀
  have hrSq_ub : Real.sqrt (rSq q₀) ≤ c_r * μ * Real.sqrt μ := by
    have hg_pt : ∀ q : ℝ, μ * A q ^ 2 + P q ^ 2 ≤ (B_A ^ 2 + C_b ^ 2) * μ ^ 3 := fun q ↦ by
      have h1 : A q ^ 2 ≤ B_A ^ 2 * μ ^ 2 := by
        rw [← sq_abs]; have := pow_le_pow_left₀ (abs_nonneg _) (hA_BA q) 2
        linarith [show (B_A * μ) ^ 2 = B_A ^ 2 * μ ^ 2 by ring]
      have h2 : P q ^ 2 ≤ C_b ^ 2 * μ ^ 3 := by
        rw [← sq_abs]; have := pow_le_pow_left₀ (abs_nonneg _) (hP_Cb q) 2
        have hr : (C_b * μ * Real.sqrt μ) ^ 2 = C_b ^ 2 * μ ^ 2 * (Real.sqrt μ) ^ 2 := by ring
        rw [hr, Real.sq_sqrt hμ_pos.le] at this; linarith
      have h3 := mul_le_mul_of_nonneg_left h1 hμ_pos.le; linarith
    have hIw_int := integrable_expWeight_shift hν_pos q₀
    have hg_c : Continuous (fun q : ℝ ↦ μ * A q ^ 2 + P q ^ 2) :=
      (continuous_const.mul (hA_cont.pow 2)).add (hP_cont.pow 2)
    have hIg := integrable_expWeight_shift_mul hν_pos q₀ hg_c
      ⟨(B_A ^ 2 + C_b ^ 2) * μ ^ 3, fun q ↦ by rw [abs_of_nonneg (by positivity)]; exact hg_pt q⟩
    have hrSq_le : rSq q₀ ≤ (B_A ^ 2 + C_b ^ 2) * μ ^ 3 := by
      dsimp only [rSq]; rw [waveLocalEnergy_apply]
      have hmono : (∫ q : ℝ, expWeight ν (q - q₀) * (μ * A q ^ 2 + P q ^ 2)) ≤
          ((B_A ^ 2 + C_b ^ 2) * μ ^ 3) * ν⁻¹ := by
        rw [← integral_expWeight_shift hν_pos q₀, ← MeasureTheory.integral_const_mul]
        refine integral_mono hIg (hIw_int.const_mul _) fun q ↦ ?_
        have := mul_le_mul_of_nonneg_left (hg_pt q) (expWeight_nonneg ν (q - q₀)); linarith
      have hm := mul_le_mul_of_nonneg_left hmono hν_pos.le
      have hr : ν * ((B_A ^ 2 + C_b ^ 2) * μ ^ 3 * ν⁻¹) = (B_A ^ 2 + C_b ^ 2) * μ ^ 3 := by
        field_simp [hν_pos.ne']
      linarith
    have hsq := Real.sqrt_le_sqrt hrSq_le
    rw [Real.sqrt_mul (by positivity), show μ ^ 3 = μ ^ 2 * μ by ring,
      Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ_pos.le] at hsq
    dsimp only [c_r]; linarith
  have hunit_AP : ∀ x ∈ Icc q₀ (q₀ + 1),
      Real.sqrt μ * |A x| ≤ c_loc * Real.sqrt (rSq q₀) ∧ |P x| ≤ c_loc * Real.sqrt (rSq q₀) := by
    intro x hx
    have hshift := waveLocalEnergy_shift_le hν_pos hμ_pos.le hA_cont hP_cont
      ⟨B_A * μ, hA_BA⟩ ⟨C_b * μ, hP_Cbμ⟩ x q₀
    have hxq : |x - q₀| ≤ 1 := by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
    have hexp : Real.exp (2 * ν * |x - q₀|) ≤ E_w :=
      Real.exp_le_exp.mpr (by
        have := mul_le_mul_of_nonneg_left hxq (show (0 : ℝ) ≤ 2 * ν by positivity); linarith)
    have hr_x : rSq x ≤ E_w * rSq q₀ := hshift.trans (mul_le_mul_of_nonneg_right hexp hrSq_nn)
    have hg_x : μ * A x ^ 2 + P x ^ 2 ≤ (3 / 2 : ℝ) * E_w * rSq q₀ := by
      have h1 := (hloc x).2
      have h2 := mul_le_mul_of_nonneg_left hr_x (by norm_num : (0 : ℝ) ≤ 3 / 2)
      linarith
    constructor
    · rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg μ) (abs_nonneg (A x)))]
      have h1 : (Real.sqrt μ * |A x|) ^ 2 ≤ (3 / 2 : ℝ) * E_w * rSq q₀ := by
        rw [mul_pow, Real.sq_sqrt hμ_pos.le, sq_abs]; linarith [sq_nonneg (P x)]
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul (by positivity)] at h2; exact h2
    · rw [← Real.sqrt_sq (abs_nonneg (P x))]
      have h1 : |P x| ^ 2 ≤ (3 / 2 : ℝ) * E_w * rSq q₀ := by
        rw [sq_abs]; linarith [show 0 ≤ μ * A x ^ 2 by positivity]
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul (by positivity)] at h2; exact h2
  have hsqEv_int : ∀ a b : ℝ, q₀ ≤ a → a ≤ b → b ≤ q₀ + 1 →
      (∫ x in a..b, Real.sqrt (Ev x)) ≤ c_sq * Real.sqrt μ * Real.sqrt (rSq q₀) := by
    intro a b hqa hab hbq
    have hsub : (∫ x in a..b, Real.sqrt (Ev x)) ≤ ∫ x in q₀..(q₀ + 1), |Real.sqrt (Ev x)| := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le (by linarith)]
      have h1 : (∫ x in Ioc a b, Real.sqrt (Ev x)) ≤ ∫ x in Ioc q₀ (q₀ + 1), Real.sqrt (Ev x) :=
        setIntegral_mono_set hEv_cont.sqrt.integrableOn_Ioc
          (Eventually.of_forall fun x ↦ Real.sqrt_nonneg _)
          (Eventually.of_forall fun x hx ↦ ⟨lt_of_le_of_lt hqa hx.1, hx.2.trans hbq⟩)
      have h2 : (∫ x in Ioc q₀ (q₀ + 1), Real.sqrt (Ev x)) =
          ∫ x in Ioc q₀ (q₀ + 1), |Real.sqrt (Ev x)| :=
        setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ (abs_of_nonneg (Real.sqrt_nonneg _)).symm
      linarith
    have h1 := intervalIntegral_abs_le_exp_mul_expWeight hν_pos hEv_cont.sqrt
      ⟨Real.sqrt (C₀ * ε ^ 2), fun q ↦ by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (hEv_b q)⟩
      q₀ (by linarith : q₀ ≤ q₀ + 1) le_rfl
    have heq2 : (∫ q : ℝ, expWeight ν (q - q₀) * |Real.sqrt (Ev q)|) =
        ∫ q : ℝ, expWeight ν (q - q₀) * Real.sqrt (Ev q) :=
      MeasureTheory.integral_congr_ae (Eventually.of_forall fun q ↦ by
        dsimp only; rw [abs_of_nonneg (Real.sqrt_nonneg _)])
    rw [heq2] at h1
    have hcs := abs_expWeight_mul_le_sqrt hν_pos q₀ (continuous_const (y := (1 : ℝ)))
      hEv_cont.sqrt ⟨1, fun _ ↦ by norm_num⟩
      ⟨Real.sqrt (C₀ * ε ^ 2), fun q ↦ by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (hEv_b q)⟩
    have hnn : 0 ≤ ∫ q : ℝ, expWeight ν (q - q₀) * Real.sqrt (Ev q) :=
      integral_nonneg fun q ↦ mul_nonneg (expWeight_nonneg _ _) (Real.sqrt_nonneg _)
    simp only [one_mul, one_pow, mul_one] at hcs
    have hEv_sq : (∫ q : ℝ, expWeight ν (q - q₀) * Real.sqrt (Ev q) ^ 2) =
        ∫ q : ℝ, expWeight ν (q - q₀) * Ev q :=
      MeasureTheory.integral_congr_ae (Eventually.of_forall fun q ↦ by
        dsimp only; rw [Real.sq_sqrt (hEv_nn q)])
    rw [abs_of_nonneg hnn, integral_expWeight_shift hν_pos q₀, hEv_sq] at hcs
    have h2 := hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hloc q₀).1)
      (Real.sqrt_nonneg _))
    have hsimp : Real.sqrt ν⁻¹ * Real.sqrt (C_e * μ * rSq q₀) =
        Real.sqrt (C_e / ν) * Real.sqrt μ * Real.sqrt (rSq q₀) := by
      rw [Real.sqrt_inv, Real.sqrt_mul (by positivity), Real.sqrt_mul hCe_pos.le,
        Real.sqrt_div hCe_pos.le]; ring
    have h3 := h1.trans (mul_le_mul_of_nonneg_left (h2.trans_eq hsimp) (Real.exp_nonneg _))
    dsimp only [c_sq, E_w]; linarith
  have hEv_int : ∀ a b : ℝ, q₀ ≤ a → a ≤ b → b ≤ q₀ + 1 →
      (∫ x in a..b, Ev x) ≤ c_ev * μ ^ 2 * Real.sqrt μ * Real.sqrt (rSq q₀) := by
    intro a b hqa hab hbq
    have hsub : (∫ x in a..b, Ev x) ≤ ∫ x in q₀..(q₀ + 1), |Ev x| := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le (by linarith)]
      have h1 : (∫ x in Ioc a b, Ev x) ≤ ∫ x in Ioc q₀ (q₀ + 1), Ev x :=
        setIntegral_mono_set hEv_cont.integrableOn_Ioc (Eventually.of_forall hEv_nn)
          (Eventually.of_forall fun x hx ↦ ⟨lt_of_le_of_lt hqa hx.1, hx.2.trans hbq⟩)
      have h2 : (∫ x in Ioc q₀ (q₀ + 1), Ev x) = ∫ x in Ioc q₀ (q₀ + 1), |Ev x| :=
        setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ (abs_of_nonneg (hEv_nn x)).symm
      linarith
    have h1 := intervalIntegral_abs_le_exp_mul_expWeight hν_pos hEv_cont
      ⟨C₀ * ε ^ 2, fun q ↦ by rw [abs_of_nonneg (hEv_nn q)]; exact hEv_b q⟩
      q₀ (by linarith : q₀ ≤ q₀ + 1) le_rfl
    have heq2 : (∫ q : ℝ, expWeight ν (q - q₀) * |Ev q|) =
        ∫ q : ℝ, expWeight ν (q - q₀) * Ev q :=
      MeasureTheory.integral_congr_ae (Eventually.of_forall fun q ↦ by
        dsimp only; rw [abs_of_nonneg (hEv_nn q)])
    rw [heq2] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_left (hloc q₀).1 (Real.exp_nonneg _))
    have hr_sq : rSq q₀ ≤ c_r * μ * Real.sqrt μ * Real.sqrt (rSq q₀) := by
      have := mul_le_mul_of_nonneg_right hrSq_ub (Real.sqrt_nonneg (rSq q₀))
      rwa [Real.mul_self_sqrt hrSq_nn] at this
    have h3 := mul_le_mul_of_nonneg_left hr_sq (show (0 : ℝ) ≤ E_w * C_e * μ by positivity)
    dsimp only [c_ev, E_w] at h3 ⊢; linarith
  have hEA_step : ∀ a b : ℝ, q₀ ≤ a → a ≤ b → b ≤ q₀ + 1 →
      (∫ x in a..b, |EA x|) ≤ K_EA * μ * Real.sqrt (rSq q₀) := by
    intro a b hqa hab hbq
    have hmono : (∫ x in a..b, |EA x|) ≤
        ∫ x in a..b, C_EA * (B_A * c_loc * μ * Real.sqrt (rSq q₀) +
          (B_A + C_b) * μ * Real.sqrt (Ev x) + Ev x) := by
      refine integral_mono_on hab (hEA_cont.abs.intervalIntegrable a b)
        ((continuous_const.mul ((continuous_const.add
          (continuous_const.mul hEv_cont.sqrt)).add hEv_cont)).intervalIntegrable a b) fun x hx ↦ ?_
      have hx_Icc : x ∈ Icc q₀ (q₀ + 1) := ⟨hqa.trans hx.1, hx.2.trans hbq⟩
      have hEA_x := hEA_all hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_cap hh hsmall x
      have h1 : |A x| * |P x| ≤ B_A * c_loc * μ * Real.sqrt (rSq q₀) := by
        have := mul_le_mul (hA_BA x) (hunit_AP x hx_Icc).2 (abs_nonneg _) (by positivity)
        linarith
      have h2 := mul_le_mul_of_nonneg_right
        (show |A x| + |P x| ≤ (B_A + C_b) * μ by linarith [hA_BA x, hP_Cbμ x])
        (Real.sqrt_nonneg (Ev x))
      exact hEA_x.trans (mul_le_mul_of_nonneg_left (by linarith) hCEA_pos.le)
    have heval : (∫ x in a..b, C_EA * (B_A * c_loc * μ * Real.sqrt (rSq q₀) +
          (B_A + C_b) * μ * Real.sqrt (Ev x) + Ev x)) =
        C_EA * ((b - a) * (B_A * c_loc * μ * Real.sqrt (rSq q₀)) +
          (B_A + C_b) * μ * (∫ x in a..b, Real.sqrt (Ev x)) + ∫ x in a..b, Ev x) := by
      rw [intervalIntegral.integral_const_mul,
        integral_add
          (intervalIntegrable_const.add ((hEv_cont.sqrt.intervalIntegrable a b).const_mul _))
          (hEv_cont.intervalIntegrable a b),
        integral_add intervalIntegrable_const ((hEv_cont.sqrt.intervalIntegrable a b).const_mul _),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
    have ht1 : (b - a) * (B_A * c_loc * μ * Real.sqrt (rSq q₀)) ≤
        B_A * c_loc * μ * Real.sqrt (rSq q₀) := by
      have := mul_le_mul_of_nonneg_right (by linarith : b - a ≤ 1)
        (show (0 : ℝ) ≤ B_A * c_loc * μ * Real.sqrt (rSq q₀) by positivity); linarith
    have ht2 : (B_A + C_b) * μ * (∫ x in a..b, Real.sqrt (Ev x)) ≤
        (B_A + C_b) * c_sq * μ * Real.sqrt (rSq q₀) := by
      have h1 := mul_le_mul_of_nonneg_left (hsqEv_int a b hqa hab hbq)
        (show (0 : ℝ) ≤ (B_A + C_b) * μ by positivity)
      have h2 := mul_le_mul_of_nonneg_left hsqrtμ_le1
        (show (0 : ℝ) ≤ (B_A + C_b) * c_sq * μ * Real.sqrt (rSq q₀) by positivity)
      linarith
    have ht3 : (∫ x in a..b, Ev x) ≤ c_ev * μ * Real.sqrt (rSq q₀) := by
      have h1 := hEv_int a b hqa hab hbq
      have h2 : μ * Real.sqrt μ ≤ 1 := by
        have := mul_le_mul hμ_le1 hsqrtμ_le1 (Real.sqrt_nonneg μ) zero_le_one; linarith
      have h3 := mul_le_mul_of_nonneg_left h2
        (show (0 : ℝ) ≤ c_ev * μ * Real.sqrt (rSq q₀) by positivity)
      linarith [show c_ev * μ ^ 2 * Real.sqrt μ * Real.sqrt (rSq q₀) =
        c_ev * μ * Real.sqrt (rSq q₀) * (μ * Real.sqrt μ) by ring]
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      (b - a) * (B_A * c_loc * μ * Real.sqrt (rSq q₀)) +
        (B_A + C_b) * μ * (∫ x in a..b, Real.sqrt (Ev x)) + ∫ x in a..b, Ev x ≤
      (B_A * c_loc + (B_A + C_b) * c_sq + c_ev) * μ * Real.sqrt (rSq q₀)) hCEA_pos.le
    dsimp only [K_EA]; linarith only [hmono, heval, hmul]
  have hEP_step : ∀ a b : ℝ, q₀ ≤ a → a ≤ b → b ≤ q₀ + 1 →
      (∫ x in a..b, |EP x|) ≤ K_EP * μ * Real.sqrt μ * Real.sqrt (rSq q₀) := by
    intro a b hqa hab hbq
    have hmono : (∫ x in a..b, |EP x|) ≤
        ∫ x in a..b, C_EP * ((1 + B_A) * μ * Real.sqrt (Ev x) + Ev x +
          (B_A ^ 2 + C_b) * c_loc * μ * Real.sqrt μ * Real.sqrt (rSq q₀)) := by
      refine integral_mono_on hab (hEP_cont.abs.intervalIntegrable a b)
        ((continuous_const.mul ((((continuous_const.mul hEv_cont.sqrt).add hEv_cont).add
          continuous_const))).intervalIntegrable a b) fun x hx ↦ ?_
      have hx_Icc : x ∈ Icc q₀ (q₀ + 1) := ⟨hqa.trans hx.1, hx.2.trans hbq⟩
      have hEP_x := hEP_all hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_cap hh hsmall x
      have h1 := mul_le_mul_of_nonneg_right
        (show μ + |A x| ≤ (1 + B_A) * μ by linarith [hA_BA x]) (Real.sqrt_nonneg (Ev x))
      have h2 : |A x| ^ 3 ≤ B_A ^ 2 * c_loc * μ * Real.sqrt μ * Real.sqrt (rSq q₀) := by
        have hA2 : |A x| ^ 2 ≤ B_A ^ 2 * μ ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) (hA_BA x) 2
          linarith [show (B_A * μ) ^ 2 = B_A ^ 2 * μ ^ 2 by ring]
        have h2a : |A x| ^ 3 = (|A x| ^ 2 / Real.sqrt μ) * (Real.sqrt μ * |A x|) := by
          have hsqne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ_pos).ne'
          field_simp [hsqne]
        have h2b : |A x| ^ 2 / Real.sqrt μ ≤ B_A ^ 2 * μ * Real.sqrt μ := by
          rw [div_le_iff₀ (Real.sqrt_pos.mpr hμ_pos)]
          have hr : B_A ^ 2 * μ * Real.sqrt μ * Real.sqrt μ = B_A ^ 2 * μ ^ 2 := by
            rw [mul_assoc, Real.mul_self_sqrt hμ_pos.le]; ring
          linarith
        have h2c := mul_le_mul h2b (hunit_AP x hx_Icc).1 (by positivity) (by positivity)
        linarith
      have h3 : P x ^ 2 ≤ C_b * c_loc * μ * Real.sqrt μ * Real.sqrt (rSq q₀) := by
        rw [← sq_abs]
        have := mul_le_mul (hP_Cb x) (hunit_AP x hx_Icc).2 (abs_nonneg _) (by positivity)
        linarith [show |P x| * |P x| = |P x| ^ 2 by ring]
      exact hEP_x.trans (mul_le_mul_of_nonneg_left (by linarith) hCEP_pos.le)
    have heval : (∫ x in a..b, C_EP * ((1 + B_A) * μ * Real.sqrt (Ev x) + Ev x +
          (B_A ^ 2 + C_b) * c_loc * μ * Real.sqrt μ * Real.sqrt (rSq q₀))) =
        C_EP * ((1 + B_A) * μ * (∫ x in a..b, Real.sqrt (Ev x)) + (∫ x in a..b, Ev x) +
          (b - a) * ((B_A ^ 2 + C_b) * c_loc * μ * Real.sqrt μ * Real.sqrt (rSq q₀))) := by
      rw [intervalIntegral.integral_const_mul,
        integral_add (((hEv_cont.sqrt.intervalIntegrable a b).const_mul _).add
          (hEv_cont.intervalIntegrable a b)) intervalIntegrable_const,
        integral_add ((hEv_cont.sqrt.intervalIntegrable a b).const_mul _)
          (hEv_cont.intervalIntegrable a b),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
    have ht1 : (1 + B_A) * μ * (∫ x in a..b, Real.sqrt (Ev x)) ≤
        (1 + B_A) * c_sq * μ * Real.sqrt μ * Real.sqrt (rSq q₀) := by
      have := mul_le_mul_of_nonneg_left (hsqEv_int a b hqa hab hbq)
        (show (0 : ℝ) ≤ (1 + B_A) * μ by positivity); linarith
    have ht2 : (∫ x in a..b, Ev x) ≤ c_ev * μ * Real.sqrt μ * Real.sqrt (rSq q₀) := by
      have h1 := hEv_int a b hqa hab hbq
      have h2 := mul_le_mul_of_nonneg_left hμ_le1
        (show (0 : ℝ) ≤ c_ev * μ * Real.sqrt μ * Real.sqrt (rSq q₀) by positivity)
      linarith [show c_ev * μ ^ 2 * Real.sqrt μ * Real.sqrt (rSq q₀) =
        c_ev * μ * Real.sqrt μ * Real.sqrt (rSq q₀) * μ by ring]
    have ht3 : (b - a) * ((B_A ^ 2 + C_b) * c_loc * μ * Real.sqrt μ * Real.sqrt (rSq q₀)) ≤
        (B_A ^ 2 + C_b) * c_loc * μ * Real.sqrt μ * Real.sqrt (rSq q₀) := by
      have := mul_le_mul_of_nonneg_right (by linarith : b - a ≤ 1)
        (show (0 : ℝ) ≤ (B_A ^ 2 + C_b) * c_loc * μ * Real.sqrt μ * Real.sqrt (rSq q₀) by
          positivity); linarith
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      (1 + B_A) * μ * (∫ x in a..b, Real.sqrt (Ev x)) + (∫ x in a..b, Ev x) +
        (b - a) * ((B_A ^ 2 + C_b) * c_loc * μ * Real.sqrt μ * Real.sqrt (rSq q₀)) ≤
      ((1 + B_A) * c_sq + c_ev + (B_A ^ 2 + C_b) * c_loc) * μ * Real.sqrt μ *
        Real.sqrt (rSq q₀)) hCEP_pos.le
    dsimp only [K_EP]; linarith only [hmono, heval, hmul]
  constructor
  · intro a b hqa hab hbq
    have h1 : K_EA ≤ C_u := (le_max_left _ _).trans (le_max_left _ _)
    have h2 : K_EP ≤ C_u := (le_max_right _ _).trans (le_max_left _ _)
    exact ⟨(hEA_step a b hqa hab hbq).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hμ_pos.le)
          (Real.sqrt_nonneg _)),
      (hEP_step a b hqa hab hbq).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2 hμ_pos.le) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))⟩
  · intro t ht
    have h1 : K_dA ≤ C_u := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : K_dP ≤ C_u := (le_max_right _ _).trans (le_max_right _ _)
    constructor
    · have hftc := integral_eq_sub_of_hasDerivAt (fun x _ ↦ hdA x)
        (((hP_cont.add hEA_cont).div_const m₀).intervalIntegrable q₀ t)
      have habs : |A t - A q₀| ≤ ∫ x in q₀..t, |(P x + EA x) / m₀| := by
        rw [← hftc]; exact intervalIntegral.abs_integral_le_integral_abs ht.1
      have hmono : (∫ x in q₀..t, |(P x + EA x) / m₀|) ≤
          ∫ x in q₀..t, (c_loc * Real.sqrt (rSq q₀) + |EA x|) / m0Min := by
        refine integral_mono_on ht.1
          (((hP_cont.add hEA_cont).div_const m₀).abs.intervalIntegrable q₀ t)
          (((continuous_const.add hEA_cont.abs).div_const m0Min).intervalIntegrable q₀ t)
          fun x hx ↦ ?_
        rw [abs_div, abs_of_pos hm0_pos]
        have hnum : |P x + EA x| ≤ c_loc * Real.sqrt (rSq q₀) + |EA x| :=
          (abs_add_le _ _).trans (add_le_add (hunit_AP x ⟨hx.1, hx.2.trans ht.2⟩).2 le_rfl)
        exact div_le_div₀ (by positivity) hnum hm0Min hm0_lo
      have heval : (∫ x in q₀..t, (c_loc * Real.sqrt (rSq q₀) + |EA x|) / m0Min) =
          ((t - q₀) * (c_loc * Real.sqrt (rSq q₀)) + ∫ x in q₀..t, |EA x|) / m0Min := by
        simp only [div_eq_mul_inv]
        rw [intervalIntegral.integral_mul_const,
          integral_add intervalIntegrable_const (hEA_cont.abs.intervalIntegrable q₀ t),
          intervalIntegral.integral_const, smul_eq_mul]
      have hta : (t - q₀) * (c_loc * Real.sqrt (rSq q₀)) ≤ c_loc * Real.sqrt (rSq q₀) := by
        have := mul_le_mul_of_nonneg_right (by linarith [ht.2] : t - q₀ ≤ 1)
          (show (0 : ℝ) ≤ c_loc * Real.sqrt (rSq q₀) by positivity)
        linarith
      have hEA_le : (∫ x in q₀..t, |EA x|) ≤ K_EA * Real.sqrt (rSq q₀) := by
        have := hEA_step q₀ t le_rfl ht.1 ht.2
        have hμ1 := mul_le_mul_of_nonneg_left hμ_le1
          (show (0 : ℝ) ≤ K_EA * Real.sqrt (rSq q₀) by positivity)
        linarith
      have hdiv := div_le_div_of_nonneg_right (by linarith :
        (t - q₀) * (c_loc * Real.sqrt (rSq q₀)) + ∫ x in q₀..t, |EA x| ≤
          (c_loc + K_EA) * Real.sqrt (rSq q₀)) hm0Min.le
      have hfin : (c_loc + K_EA) * Real.sqrt (rSq q₀) / m0Min = K_dA * Real.sqrt (rSq q₀) := by
        dsimp only [K_dA]; ring
      have hCu := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (rSq q₀))
      linarith only [habs, hmono, heval, hdiv, hfin, hCu]
    · have hftc := integral_eq_sub_of_hasDerivAt (fun x _ ↦ hdP x)
        ((((continuous_const.mul hA_cont).sub
          (continuous_const.mul (hA_cont.pow 2))).add hEP_cont).intervalIntegrable q₀ t)
      have habs : |P t - P q₀| ≤ ∫ x in q₀..t, |μ * A x - (3 / 2 : ℝ) * β * A x ^ 2 + EP x| := by
        rw [← hftc]; exact intervalIntegral.abs_integral_le_integral_abs ht.1
      have hmono : (∫ x in q₀..t, |μ * A x - (3 / 2 : ℝ) * β * A x ^ 2 + EP x|) ≤
          ∫ x in q₀..t, ((1 + 12 * MH ^ 5 * B_A) * c_loc * Real.sqrt μ * Real.sqrt (rSq q₀) +
            |EP x|) := by
        refine integral_mono_on ht.1
          (((((continuous_const.mul hA_cont).sub
            (continuous_const.mul (hA_cont.pow 2))).add hEP_cont).abs).intervalIntegrable q₀ t)
          ((continuous_const.add hEP_cont.abs).intervalIntegrable q₀ t) fun x hx ↦ ?_
        have hx_Icc : x ∈ Icc q₀ (q₀ + 1) := ⟨hx.1, hx.2.trans ht.2⟩
        have hμA : |μ * A x| ≤ c_loc * Real.sqrt μ * Real.sqrt (rSq q₀) := by
          rw [abs_mul, abs_of_pos hμ_pos]
          have h1 := mul_le_mul_of_nonneg_left (hunit_AP x hx_Icc).1 (Real.sqrt_nonneg μ)
          have hr : Real.sqrt μ * (Real.sqrt μ * |A x|) = μ * |A x| := by
            rw [← mul_assoc, Real.mul_self_sqrt hμ_pos.le]
          linarith
        have hβA2 : |(3 / 2 : ℝ) * β * A x ^ 2| ≤
            12 * MH ^ 5 * B_A * c_loc * Real.sqrt μ * Real.sqrt (rSq q₀) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), abs_of_pos hβ_pos,
            abs_pow]
          have h1 : (3 / 2 : ℝ) * β * |A x| ≤ 12 * MH ^ 5 * B_A * μ := by
            have := mul_le_mul (mul_le_mul_of_nonneg_left hβ_b.2 (by norm_num : (0 : ℝ) ≤ 3 / 2))
              (hA_BA x) (abs_nonneg _) (by positivity)
            linarith
          have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (A x))
          have h3 : μ * |A x| ≤ c_loc * Real.sqrt μ * Real.sqrt (rSq q₀) := by
            rwa [abs_mul, abs_of_pos hμ_pos] at hμA
          have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 12 * MH ^ 5 * B_A by positivity)
          linarith [show (3 / 2 : ℝ) * β * |A x| * |A x| = 3 / 2 * β * |A x| ^ 2 by ring]
        have htri1 := abs_add_le (μ * A x - (3 / 2 : ℝ) * β * A x ^ 2) (EP x)
        have htri2 := abs_sub (μ * A x) ((3 / 2 : ℝ) * β * A x ^ 2)
        linarith
      have heval : (∫ x in q₀..t,
            ((1 + 12 * MH ^ 5 * B_A) * c_loc * Real.sqrt μ * Real.sqrt (rSq q₀) + |EP x|)) =
          (t - q₀) * ((1 + 12 * MH ^ 5 * B_A) * c_loc * Real.sqrt μ * Real.sqrt (rSq q₀)) +
            ∫ x in q₀..t, |EP x| := by
        rw [integral_add intervalIntegrable_const (hEP_cont.abs.intervalIntegrable q₀ t),
          intervalIntegral.integral_const, smul_eq_mul]
      have hta : (t - q₀) * ((1 + 12 * MH ^ 5 * B_A) * c_loc * Real.sqrt μ * Real.sqrt (rSq q₀)) ≤
          (1 + 12 * MH ^ 5 * B_A) * c_loc * Real.sqrt μ * Real.sqrt (rSq q₀) := by
        have := mul_le_mul_of_nonneg_right (by linarith [ht.2] : t - q₀ ≤ 1)
          (show (0 : ℝ) ≤ (1 + 12 * MH ^ 5 * B_A) * c_loc * Real.sqrt μ * Real.sqrt (rSq q₀) by
            positivity)
        linarith
      have hEP_le : (∫ x in q₀..t, |EP x|) ≤ K_EP * Real.sqrt μ * Real.sqrt (rSq q₀) := by
        have := hEP_step q₀ t le_rfl ht.1 ht.2
        have hμ1 := mul_le_mul_of_nonneg_left hμ_le1
          (show (0 : ℝ) ≤ K_EP * Real.sqrt μ * Real.sqrt (rSq q₀) by positivity)
        linarith [show K_EP * μ * Real.sqrt μ * Real.sqrt (rSq q₀) =
          K_EP * Real.sqrt μ * Real.sqrt (rSq q₀) * μ by ring]
      have hCu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg μ))
        (Real.sqrt_nonneg (rSq q₀))
      dsimp only [K_dP] at hCu
      linarith only [habs, hmono, heval, hta, hEP_le, hCu]

/-- Master localized center-manifold estimates for small-amplitude near-critical waves with laminar
flow force: carries forward the global bootstrap bounds alongside localized transverse slaving,
local energy equivalence, the localized reduced Hamiltonian bound, and unit-step remainder and
increment estimates. -/
theorem critical_localized_estimates {mH MH m0Min cg : ℝ}
    (hmH : 0 < mH) (hMH : mH ≤ MH) (hm0Min : 0 < m0Min) (hcg : 0 < cg) :
    ∃ μ_loc ε_loc C_loc : ℝ, 0 < μ_loc ∧ μ_loc ≤ 1 ∧ 0 < ε_loc ∧
      ε_loc ≤ min (mH / 2) (min 1 (m0Min * mH ^ 2 / 4)) ∧ 0 < C_loc ∧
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
        criticalExcess (vorticityPrimitive ω) s ≤ μ_loc →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ ε_loc →
        ∀ {h : ℝ → ℝ → ℝ},
        IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) h →
        waveFlowForce ω (laminarBernoulli (vorticityPrimitive ω) s) h =
          laminarAuxSigma (vorticityPrimitive ω) (laminarBernoulli (vorticityPrimitive ω) s) s →
        (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
          |h q p - laminarHeightProfile (vorticityPrimitive ω) s p| +
            |stripDerivQ h q p| +
            |stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε) →
        ∀ q₀ : ℝ,
        let Ω := vorticityPrimitive ω
        let ν := cg / 4
        let μ := criticalExcess Ω s
        let β := criticalCubicCoeff Ω s
        let m₀ := criticalModeNorm Ω s
        let rSq := waveLocalEnergy Ω s ν h
        (|waveAmp Ω s h q₀| ≤ (4 / β) * μ ∧ |waveMomentum Ω s h q₀| ≤ C_loc * μ * Real.sqrt μ) ∧
        (∫ q : ℝ, expWeight ν (q - q₀) * waveTransverseEnergy Ω s h q) ≤ C_loc * μ ^ 4 ∧
        (∫ q : ℝ, expWeight ν (q - q₀) * waveTransverseEnergy Ω s h q) ≤ C_loc * μ * rSq q₀ ∧
        ((1 / 2 : ℝ) * rSq q₀ ≤ μ * waveAmp Ω s h q₀ ^ 2 + waveMomentum Ω s h q₀ ^ 2 ∧
          μ * waveAmp Ω s h q₀ ^ 2 + waveMomentum Ω s h q₀ ^ 2 ≤ (3 / 2 : ℝ) * rSq q₀) ∧
        |m₀⁻¹ * waveMomentum Ω s h q₀ ^ 2 - μ * waveAmp Ω s h q₀ ^ 2 + β * waveAmp Ω s h q₀ ^ 3| ≤
          C_loc * μ * rSq q₀ ∧
        (∀ a b : ℝ, q₀ ≤ a → a ≤ b → b ≤ q₀ + 1 →
          (∫ x in a..b, |waveAmpError Ω s h x|) ≤ C_loc * μ * Real.sqrt (rSq q₀) ∧
          (∫ x in a..b, |waveMomError Ω s h x|) ≤
            C_loc * μ * Real.sqrt μ * Real.sqrt (rSq q₀)) ∧
        (∀ t ∈ Icc q₀ (q₀ + 1),
          |waveAmp Ω s h t - waveAmp Ω s h q₀| ≤ C_loc * Real.sqrt (rSq q₀) ∧
          |waveMomentum Ω s h t - waveMomentum Ω s h q₀| ≤
            C_loc * Real.sqrt μ * Real.sqrt (rSq q₀)) := by
  obtain ⟨μ_b, ε_b, C_b, hμb_pos, hεb_pos, hεb_le, hCb_pos, hboot⟩ :=
    critical_amplitude_bootstrap hmH hMH hm0Min hcg
  obtain ⟨μ_e, ε_e, C_e, hμe_pos, hμe_le1, hεe_pos, hεe_le, hCe_pos, hequiv⟩ :=
    localized_slaving_and_energy_equiv hmH hMH hm0Min hcg hCb_pos
  obtain ⟨C_h, hCh_pos, hham⟩ := localized_hamiltonian_bound hmH hMH hm0Min hcg hCb_pos hCe_pos
  obtain ⟨C_u, hCu_pos, hunit⟩ := localized_unit_step_bounds hmH hMH hm0Min hcg hCb_pos hCe_pos
  let μ_loc : ℝ := min μ_b μ_e
  let ε_loc : ℝ := min ε_b ε_e
  let C_loc : ℝ := max (max C_b C_e) (max C_h C_u)
  have hμloc_pos : 0 < μ_loc := lt_min hμb_pos hμe_pos
  have hμloc_le1 : μ_loc ≤ 1 := (min_le_right _ _).trans hμe_le1
  have hεloc_pos : 0 < ε_loc := lt_min hεb_pos hεe_pos
  have hεloc_le : ε_loc ≤ min (mH / 2) (min 1 (m0Min * mH ^ 2 / 4)) :=
    (min_le_left _ _).trans hεb_le
  have hCloc_pos : 0 < C_loc := lt_of_lt_of_le hCb_pos ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨μ_loc, ε_loc, C_loc, hμloc_pos, hμloc_le1, hεloc_pos, hεloc_le, hCloc_pos, ?_⟩
  intro γ ω hω s hs hI_lo hI_hi hHp_b hm0_lo hcg1 hcg2 hμ_pos hμ_hi ε hε₀ hε_hi h hh hS hsmall q₀
  dsimp only
  have hμ_b : criticalExcess (vorticityPrimitive ω) s ≤ μ_b := hμ_hi.trans (min_le_left _ _)
  have hμ_e : criticalExcess (vorticityPrimitive ω) s ≤ μ_e := hμ_hi.trans (min_le_right _ _)
  have hμ_le1 : criticalExcess (vorticityPrimitive ω) s ≤ 1 := hμ_hi.trans hμloc_le1
  have hε_b : ε ≤ ε_b := hε_hi.trans (min_le_left _ _)
  have hε_e : ε ≤ ε_e := hε_hi.trans (min_le_right _ _)
  have hε_cap : ε ≤ min (mH / 2) (min 1 (m0Min * mH ^ 2 / 4)) := hε_hi.trans hεloc_le
  obtain ⟨hA_boot, hP_boot, hIv_μ4⟩ :=
    hboot hω hs hI_lo hI_hi hHp_b hm0_lo hcg1 hcg2 hμ_b hε₀ hε_b hh hS hsmall
  have hloc_all := fun q ↦
    hequiv hω hs hI_lo hI_hi hHp_b hm0_lo hcg1 hcg2 hμ_pos hμ_e hε₀ hε_e hh hsmall hA_boot hP_boot q
  have hham_q := hham hω hs hI_lo hI_hi hHp_b hm0_lo hμ_pos hμ_le1 hε₀ hε_cap hh hS hsmall
    hA_boot hP_boot q₀ (hloc_all q₀).1
  have hunit_q := hunit hω hs hI_lo hI_hi hHp_b hm0_lo hμ_pos hμ_le1 hε₀ hε_cap hh hsmall
    hA_boot hP_boot (fun q ↦ ⟨(hloc_all q).1, (hloc_all q).2.2⟩) q₀
  have hCb_le : C_b ≤ C_loc := (le_max_left _ _).trans (le_max_left _ _)
  have hCe_le : C_e ≤ C_loc := (le_max_right _ _).trans (le_max_left _ _)
  have hCh_le : C_h ≤ C_loc := (le_max_left _ _).trans (le_max_right _ _)
  have hCu_le : C_u ≤ C_loc := (le_max_right _ _).trans (le_max_right _ _)
  have hrSq_nn : 0 ≤ waveLocalEnergy (vorticityPrimitive ω) s (cg / 4) h q₀ :=
    waveLocalEnergy_nonneg (by positivity) hμ_pos.le q₀
  refine ⟨⟨hA_boot q₀, (hP_boot q₀).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCb_le hμ_pos.le) (Real.sqrt_nonneg _))⟩,
    (hIv_μ4 q₀).trans (mul_le_mul_of_nonneg_right hCb_le (pow_nonneg hμ_pos.le 4)),
    (hloc_all q₀).1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCe_le hμ_pos.le)
      hrSq_nn),
    ⟨(hloc_all q₀).2.1, (hloc_all q₀).2.2⟩,
    hham_q.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCh_le hμ_pos.le) hrSq_nn),
    fun a b hqa hab hbq ↦
      ⟨(hunit_q.1 a b hqa hab hbq).1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCu_le hμ_pos.le) (Real.sqrt_nonneg _)),
       (hunit_q.1 a b hqa hab hbq).2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCu_le hμ_pos.le) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _))⟩,
    fun t ht ↦
      ⟨(hunit_q.2 t ht).1.trans (mul_le_mul_of_nonneg_right hCu_le (Real.sqrt_nonneg _)),
       (hunit_q.2 t ht).2.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCu_le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))⟩⟩

end LocalizedCritical

end WaterWave
