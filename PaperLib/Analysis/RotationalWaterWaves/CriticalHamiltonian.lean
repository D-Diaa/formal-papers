module

public import PaperLib.Analysis.RotationalWaterWaves.CriticalFlowForce

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Averaged Reduced Hamiltonian Bound Near Criticality

This module proves the exponentially averaged reduced Hamiltonian bound in terms of the global
amplitude and momentum suprema $(M, N)$ for small-amplitude near-critical Dubreil–Jacotin height
solutions with laminar flow force.

## Main declarations

- `WaterWave.criticalModeNorm_le_inv_mH`: upper bound $m_0 \le m_H^{-1}$ from $H_p \ge m_H$.
- `WaterWave.criticalCubicCoeff_bounds`: uniform bounds $m_H^5 \le \beta \le 8 M_H^5$.
- `WaterWave.intervalIntegral_abs_le_exp_mul_expWeight`: local-to-weighted $L^1$ comparison on
  $[q_1, t] \subseteq [q_1, q_1 + 1]$.
- `WaterWave.reduced_hamiltonian_MN_bound`: uniform pointwise reduced Hamiltonian bound
  $|m_0^{-1} P(q_0)^2 - \mu A(q_0)^2 + \beta A(q_0)^3| \le
    C_H (\mu^2 M^2 + M^4 + (\mu + \varepsilon) N^2)$.
-/

open scoped Topology
open Set Filter MeasureTheory intervalIntegral

namespace WaterWave

public section ReducedHamiltonian

/-- Upper bound on the center mode norm $m_0 = \int_0^1 \psi_s(p)^2 / H_p(p)\,dp \le m_H^{-1}$. -/
theorem criticalModeNorm_le_inv_mH {Ω : ℝ → ℝ} {s mH : ℝ}
    (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) (hs : IsAdmissibleLaminarSpeed Ω s)
    (hmH : 0 < mH) (hHp_lo : ∀ p ∈ Icc (0 : ℝ) 1, mH ≤ laminarDerivProfile Ω s p) :
    criticalModeNorm Ω s ≤ mH⁻¹ := by
  rw [criticalModeNorm_apply]
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hcψ := continuousOn_criticalMode hΩ hs
  have hcont : ContinuousOn (fun p ↦ (criticalMode Ω s p) ^ 2 / laminarDerivProfile Ω s p)
      (Icc (0 : ℝ) 1) :=
    (hcψ.pow 2).div hcHp fun p hp ↦ (hmH.trans_le (hHp_lo p hp)).ne'
  calc (∫ p in (0 : ℝ)..1, (criticalMode Ω s p) ^ 2 / laminarDerivProfile Ω s p)
      ≤ ∫ _ in (0 : ℝ)..1, mH⁻¹ := by
        refine integral_mono_on zero_le_one (hcont.intervalIntegrable_of_Icc zero_le_one)
          intervalIntegrable_const fun p hp ↦ ?_
        have hψ := criticalMode_mem_Icc hΩ hs hp
        have hsq : (criticalMode Ω s p) ^ 2 ≤ 1 := by
          have := pow_le_pow_left₀ hψ.1 hψ.2 2; simpa using this
        have hdiv := div_le_div₀ zero_le_one hsq hmH (hHp_lo p hp)
        simpa [one_div] using hdiv
    _ = mH⁻¹ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]

/-- Uniform two-sided bounds $m_H^5 \le \beta \le 8 M_H^5$ on the cubic coefficient
$\beta = I^{-3} \int_0^1 H_p(p)^5\,dp$. -/
theorem criticalCubicCoeff_bounds {Ω : ℝ → ℝ} {s mH MH : ℝ}
    (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) (hs : IsAdmissibleLaminarSpeed Ω s)
    (hmH : 0 < mH)
    (hI_lo : (1 / 2 : ℝ) ≤ laminarDispersionIntegral Ω s)
    (hI_hi : laminarDispersionIntegral Ω s ≤ 1)
    (hHp_b : ∀ p ∈ Icc (0 : ℝ) 1, mH ≤ laminarDerivProfile Ω s p ∧
      laminarDerivProfile Ω s p ≤ MH) :
    mH ^ 5 ≤ criticalCubicCoeff Ω s ∧ criticalCubicCoeff Ω s ≤ 8 * MH ^ 5 := by
  rw [criticalCubicCoeff_apply]
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hIpos : 0 < laminarDispersionIntegral Ω s := by linarith
  have hinv_lo : 1 ≤ (laminarDispersionIntegral Ω s)⁻¹ := (one_le_inv₀ hIpos).mpr hI_hi
  have hinv_hi : (laminarDispersionIntegral Ω s)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hIpos zero_lt_two]; linarith
  have hinv3_lo : 1 ≤ (laminarDispersionIntegral Ω s)⁻¹ ^ 3 := by
    have := pow_le_pow_left₀ zero_le_one hinv_lo 3; simpa using this
  have hinv3_hi : (laminarDispersionIntegral Ω s)⁻¹ ^ 3 ≤ 8 := by
    have h1 := pow_le_pow_left₀ (inv_nonneg.mpr hIpos.le) hinv_hi 3
    linarith [show (2 : ℝ) ^ 3 = 8 by norm_num]
  have hint_lo : mH ^ 5 ≤ ∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p) ^ 5 := by
    calc mH ^ 5 = ∫ _ in (0 : ℝ)..1, mH ^ 5 := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
      _ ≤ ∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p) ^ 5 :=
          integral_mono_on zero_le_one intervalIntegrable_const
            ((hcHp.pow 5).intervalIntegrable_of_Icc zero_le_one) fun p hp ↦
            pow_le_pow_left₀ hmH.le (hHp_b p hp).1 5
  have hint_hi : (∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p) ^ 5) ≤ MH ^ 5 := by
    calc (∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p) ^ 5)
        ≤ ∫ _ in (0 : ℝ)..1, MH ^ 5 :=
          integral_mono_on zero_le_one ((hcHp.pow 5).intervalIntegrable_of_Icc zero_le_one)
            intervalIntegrable_const fun p hp ↦
            pow_le_pow_left₀ (hmH.trans_le (hHp_b p hp).1).le (hHp_b p hp).2 5
      _ = MH ^ 5 := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  constructor
  · have := mul_le_mul hinv3_lo hint_lo (pow_nonneg hmH.le 5) (by positivity)
    linarith
  · have hnn : 0 ≤ ∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p) ^ 5 :=
      (pow_nonneg hmH.le 5).trans hint_lo
    have := mul_le_mul hinv3_hi hint_hi hnn (by positivity)
    linarith

/-- Integrability of the shifted exponential weight $q \mapsto e^{-2\nu|q - q_0|}$. -/
theorem integrable_expWeight_shift {ν : ℝ} (hν : 0 < ν) (q₀ : ℝ) :
    Integrable (fun q : ℝ ↦ expWeight ν (q - q₀)) := by
  simpa only [mul_one] using
    integrable_expWeight_shift_mul hν q₀ (continuous_const (y := (1 : ℝ))) ⟨1, fun _ ↦ by norm_num⟩

/-- Local-to-weighted $L^1$ bound on $[q_1, t] \subseteq [q_1, q_1 + 1]$:
$\int_{q_1}^t |g(x)|\,dx \le e^{2\nu} \int_{\mathbb{R}} e^{-2\nu|q - q_1|} |g(q)|\,dq$. -/
theorem intervalIntegral_abs_le_exp_mul_expWeight {ν : ℝ} (hν : 0 < ν) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∃ B : ℝ, ∀ q : ℝ, |g q| ≤ B)
    (q₁ : ℝ) {t : ℝ} (ht_lo : q₁ ≤ t) (ht_hi : t ≤ q₁ + 1) :
    (∫ x in q₁..t, |g x|) ≤ Real.exp (2 * ν) * ∫ q : ℝ, expWeight ν (q - q₁) * |g q| := by
  rw [intervalIntegral.integral_of_le ht_lo]
  have hIg_abs : Integrable (fun q : ℝ ↦ expWeight ν (q - q₁) * |g q|) :=
    integrable_expWeight_shift_mul hν q₁ hg_cont.abs
      (hg_bdd.imp fun B hB q ↦ by simpa only [abs_abs] using hB q)
  have h1 : (∫ x in Ioc q₁ t, |g x|) ≤
      ∫ x in Ioc q₁ t, Real.exp (2 * ν) * (expWeight ν (x - q₁) * |g x|) := by
    refine setIntegral_mono_on hg_cont.abs.integrableOn_Ioc
      (hIg_abs.const_mul (Real.exp (2 * ν))).integrableOn measurableSet_Ioc fun x hx ↦ ?_
    have hxq : |x - q₁| ≤ 1 := by
      rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
    have hw : 1 ≤ Real.exp (2 * ν) * expWeight ν (x - q₁) := by
      have htri := expWeight_le_exp_mul_expWeight hν.le 0 (x - q₁)
      rw [expWeight_zero, zero_add] at htri
      have hexp : Real.exp (2 * ν * |x - q₁|) ≤ Real.exp (2 * ν) :=
        Real.exp_le_exp.mpr (by
          have := mul_le_mul_of_nonneg_left hxq (by positivity : (0 : ℝ) ≤ 2 * ν)
          linarith)
      exact htri.trans (mul_le_mul_of_nonneg_right hexp (expWeight_nonneg ν _))
    have hm := mul_le_mul_of_nonneg_right hw (abs_nonneg (g x))
    linarith
  have h2 : (∫ x in Ioc q₁ t, Real.exp (2 * ν) * (expWeight ν (x - q₁) * |g x|)) ≤
      Real.exp (2 * ν) * ∫ q : ℝ, expWeight ν (q - q₁) * |g q| := by
    rw [← MeasureTheory.integral_const_mul]
    exact setIntegral_le_integral (hIg_abs.const_mul (Real.exp (2 * ν)))
      (Eventually.of_forall fun q ↦
        mul_nonneg (Real.exp_nonneg _) (mul_nonneg (expWeight_nonneg _ _) (abs_nonneg _)))
  exact h1.trans h2

/-- Private core reduced-Hamiltonian bound given global bounds $(M, N)$ on $(|A|, |P|)$ and a
uniform bound $I_v^B$ on the exponentially weighted transverse energy integral. -/
private lemma reduced_hamiltonian_of_Iv_bound {mH MH m0Min cg : ℝ}
    (hmH : 0 < mH) (hMH : mH ≤ MH) (hm0Min : 0 < m0Min) (hcg : 0 < cg) :
    ∃ K_core : ℝ, 0 < K_core ∧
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
        ∀ {M N IvB : ℝ}, 0 ≤ M → (∀ q : ℝ, |waveAmp (vorticityPrimitive ω) s h q| ≤ M) →
        0 ≤ N → (∀ q : ℝ, |waveMomentum (vorticityPrimitive ω) s h q| ≤ N) →
        0 ≤ IvB →
        (∀ q₀ : ℝ, (∫ q : ℝ, expWeight (cg / 4) (q - q₀) *
          waveTransverseEnergy (vorticityPrimitive ω) s h q) ≤ IvB) →
        ∀ q₀ : ℝ,
        let Ω := vorticityPrimitive ω
        let μ := criticalExcess Ω s
        let m₀ := criticalModeNorm Ω s
        let β := criticalCubicCoeff Ω s
        |m₀⁻¹ * waveMomentum Ω s h q₀ ^ 2 - μ * waveAmp Ω s h q₀ ^ 2 +
            β * waveAmp Ω s h q₀ ^ 3| ≤
          K_core * ((μ * M + M ^ 2 + N ^ 2 + N * (μ + M) + (μ * M + M ^ 2) * (M + N)) *
              Real.sqrt IvB +
            IvB + M ^ 4 + N ^ 2 * M + N * M ^ 3 + N ^ 3 + (μ * M + M ^ 2) * (M * N)) := by
  obtain ⟨C₀, hC₀_pos, hbasic⟩ := single_wave_basic_bounds hmH hMH hm0Min
  obtain ⟨C_EA, hCEA_pos, hEA_all⟩ := single_wave_EA_bound hmH hMH hm0Min
  obtain ⟨C_EP, hCEP_pos, hEP_all⟩ := single_wave_EP_bound hmH hMH hm0Min
  obtain ⟨C_FF, hCFF_pos, hFF_all⟩ := single_wave_flowForce_rem hmH hMH hm0Min
  have hMH_pos : 0 < MH := hmH.trans_le hMH
  let ν : ℝ := cg / 4
  have hν_pos : 0 < ν := by dsimp only [ν]; linarith
  let cβ : ℝ := 2 + 24 * MH ^ 5
  let cP : ℝ := C_EP / m0Min
  let cA : ℝ := (cβ / (2 * m0Min)) * C_EA
  let cSq : ℝ := (ν * C_FF + cP + cA) * Real.sqrt ν⁻¹
  let cEv : ℝ := ν * C_FF + cP * C₀ + cA * (C₀ + C₀ ^ 2)
  let cPoly : ℝ := C_FF + (cP + cA) * ν⁻¹
  let K_core : ℝ := max (max cSq cEv) cPoly + 1
  have hK_pos : 0 < K_core := by
    have : 0 ≤ cPoly := by positivity
    linarith [le_max_right (max cSq cEv) cPoly]
  refine ⟨K_core, hK_pos, ?_⟩
  intro γ ω hω s hs hI_lo hI_hi hHp_b hm0_lo ε hε₀ hε_hi h hh hS hsmall
    M N IvB hM_nn hA_M hN_nn hP_N hIv_nn hIv_le q₀ Ω μ m₀ β
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hIpos : 0 < laminarDispersionIntegral Ω s := by linarith
  have hm0_pos : 0 < m₀ := hm0Min.trans_le hm0_lo
  have hμ_nn : 0 ≤ μ := by
    dsimp only [μ]; rw [criticalExcess_apply]
    have : 1 ≤ (laminarDispersionIntegral Ω s)⁻¹ := (one_le_inv₀ hIpos).mpr hI_hi
    linarith
  have hμ_le1 : μ ≤ 1 := by
    dsimp only [μ]; rw [criticalExcess_apply]
    have : (laminarDispersionIntegral Ω s)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hIpos zero_lt_two]; linarith
    linarith
  have hβ_b := criticalCubicCoeff_bounds hΩ hs hmH hI_lo hI_hi hHp_b
  have hε_1 : ε ≤ 1 := hε_hi.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨_, _, hdA, hdP, hA_cont, _, hP_cont, hEA_cont, hEP_cont, hEv_cont⟩ :=
    single_wave_derivs_and_cont hω hs hh
  let A := waveAmp Ω s h
  let P := waveMomentum Ω s h
  let EA := waveAmpError Ω s h
  let EP := waveMomError Ω s h
  let Ev := waveTransverseEnergy Ω s h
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
        (μ * (2 * A q ^ (2 - 1) * ((P q + EA q) / m₀))) q :=
      ((hdA q).pow 2).const_mul μ
    have h3 : HasDerivAt (fun x ↦ β * A x ^ 3)
        (β * (3 * A q ^ (3 - 1) * ((P q + EA q) / m₀))) q :=
      ((hdA q).pow 3).const_mul β
    refine ((h1.sub h2).add h3).congr_deriv ?_
    dsimp only [f']; norm_num; field_simp [hm0_pos.ne']; ring
  have hEv_nn : ∀ q : ℝ, 0 ≤ Ev q := fun q ↦ (slice_v1_sq_le_Ev hω hs hmH hHp_b hh q).1
  have hEv_b : ∀ q : ℝ, Ev q ≤ C₀ * ε ^ 2 := fun q ↦
    (hbasic hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_hi hh hsmall q).2.2.2.2.1
  have hf_pt : ∀ q : ℝ, |f q| ≤ C_FF * ((μ * M + M ^ 2 + N ^ 2) * Real.sqrt (Ev q) +
      Ev q + M ^ 4 + N ^ 2 * M) := fun q ↦ by
    have hff := hFF_all hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_hi hh hS hsmall q
    have hA2 : A q ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hA_M q) 2
    have hP2 : P q ^ 2 ≤ N ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hP_N q) 2
    have hA4 : A q ^ 4 ≤ M ^ 4 := by
      have : |A q| ^ 4 ≤ M ^ 4 := pow_le_pow_left₀ (abs_nonneg _) (hA_M q) 4
      have heq : |A q| ^ 4 = A q ^ 4 := by
        calc |A q| ^ 4 = (|A q| ^ 2) ^ 2 := by ring
          _ = (A q ^ 2) ^ 2 := by rw [sq_abs]
          _ = A q ^ 4 := by ring
      linarith
    have hP2A : P q ^ 2 * |A q| ≤ N ^ 2 * M :=
      mul_le_mul hP2 (hA_M q) (abs_nonneg _) (sq_nonneg N)
    have hμA : μ * |A q| ≤ μ * M := mul_le_mul_of_nonneg_left (hA_M q) hμ_nn
    have hsq := mul_le_mul_of_nonneg_right (by linarith : μ * |A q| + A q ^ 2 + P q ^ 2 ≤
      μ * M + M ^ 2 + N ^ 2) (Real.sqrt_nonneg (Ev q))
    have hmul := mul_le_mul_of_nonneg_left (by linarith : (μ * |A q| + A q ^ 2 + P q ^ 2) *
      Real.sqrt (Ev q) + Ev q + A q ^ 4 + P q ^ 2 * |A q| ≤
      (μ * M + M ^ 2 + N ^ 2) * Real.sqrt (Ev q) + Ev q + M ^ 4 + N ^ 2 * M) hCFF_pos.le
    exact hff.trans hmul
  have hf'_pt : ∀ q : ℝ, |f' q| ≤
      2 * (cP * (N * (μ + M) * Real.sqrt (Ev q) + C₀ * Ev q + N * M ^ 3 + N ^ 3) +
        cA * ((μ * M + M ^ 2) * (M + N) * Real.sqrt (Ev q) + (C₀ + C₀ ^ 2) * Ev q +
          (μ * M + M ^ 2) * (M * N))) := fun q ↦ by
    have hEA := hEA_all hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_hi hh hsmall q
    have hEP := hEP_all hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_hi hh hsmall q
    have hA2 : A q ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hA_M q) 2
    have hP2 : P q ^ 2 ≤ N ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hP_N q) 2
    have hA3 : |A q| ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (hA_M q) 3
    have hinv : m₀⁻¹ ≤ m0Min⁻¹ := (inv_le_inv₀ hm0_pos hm0Min).mpr hm0_lo
    have hEA_m : |EA q| ≤ C_EA * (M * N + (M + N) * Real.sqrt (Ev q) + Ev q) := by
      have hMN : |A q| * |P q| ≤ M * N := mul_le_mul (hA_M q) (hP_N q) (abs_nonneg _) hM_nn
      have hsq := mul_le_mul_of_nonneg_right (add_le_add (hA_M q) (hP_N q))
        (Real.sqrt_nonneg (Ev q))
      exact hEA.trans (mul_le_mul_of_nonneg_left (by linarith) hCEA_pos.le)
    have hEP_m : |EP q| ≤ C_EP * ((μ + M) * Real.sqrt (Ev q) + Ev q + M ^ 3 + N ^ 2) := by
      have hsq := mul_le_mul_of_nonneg_right (add_le_add_left (hA_M q) μ) (Real.sqrt_nonneg (Ev q))
      exact hEP.trans (mul_le_mul_of_nonneg_left (by linarith) hCEP_pos.le)
    have hA_C0 : |A q| ≤ C₀ := by
      have h0 := (hbasic hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_hi hh hsmall q).2.1
      have h1 := mul_le_mul_of_nonneg_left hε_1 hC₀_pos.le
      linarith
    have hP_C0 : |P q| ≤ C₀ := by
      have h0 := (hbasic hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_hi hh hsmall q).2.2.2.1
      have h1 := mul_le_mul_of_nonneg_left hε_1 hC₀_pos.le
      linarith
    have ht1 : |(2 / m₀) * P q * EP q| ≤
        2 * cP * (N * (μ + M) * Real.sqrt (Ev q) + C₀ * Ev q + N * M ^ 3 + N ^ 3) := by
      rw [abs_mul, abs_mul, abs_of_pos (div_pos zero_lt_two hm0_pos)]
      have hc : 2 / m₀ ≤ 2 / m0Min := div_le_div_of_nonneg_left zero_le_two hm0Min hm0_lo
      have h1 := mul_le_mul_of_nonneg_left hEP_m (abs_nonneg (P q))
      have hPEv : |P q| * Ev q ≤ C₀ * Ev q := mul_le_mul_of_nonneg_right hP_C0 (hEv_nn q)
      have hPrest : |P q| * ((μ + M) * Real.sqrt (Ev q) + M ^ 3 + N ^ 2) ≤
          N * ((μ + M) * Real.sqrt (Ev q) + M ^ 3 + N ^ 2) :=
        mul_le_mul_of_nonneg_right (hP_N q) (by positivity)
      have hbr : |P q| * ((μ + M) * Real.sqrt (Ev q) + Ev q + M ^ 3 + N ^ 2) ≤
          N * (μ + M) * Real.sqrt (Ev q) + C₀ * Ev q + N * M ^ 3 + N ^ 3 := by
        linarith [show |P q| * ((μ + M) * Real.sqrt (Ev q) + Ev q + M ^ 3 + N ^ 2) =
          |P q| * ((μ + M) * Real.sqrt (Ev q) + M ^ 3 + N ^ 2) + |P q| * Ev q by ring,
          show N * ((μ + M) * Real.sqrt (Ev q) + M ^ 3 + N ^ 2) =
          N * (μ + M) * Real.sqrt (Ev q) + N * M ^ 3 + N ^ 3 by ring]
      have h2 : |P q| * |EP q| ≤
          C_EP * (N * (μ + M) * Real.sqrt (Ev q) + C₀ * Ev q + N * M ^ 3 + N ^ 3) := by
        have hm := mul_le_mul_of_nonneg_left hbr hCEP_pos.le
        linarith [show |P q| * (C_EP * ((μ + M) * Real.sqrt (Ev q) + Ev q + M ^ 3 + N ^ 2)) =
          C_EP * (|P q| * ((μ + M) * Real.sqrt (Ev q) + Ev q + M ^ 3 + N ^ 2)) by ring]
      have h3 := mul_le_mul hc h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      have hr2 : (2 / m0Min) * (C_EP * (N * (μ + M) * Real.sqrt (Ev q) + C₀ * Ev q +
          N * M ^ 3 + N ^ 3)) =
          2 * cP * (N * (μ + M) * Real.sqrt (Ev q) + C₀ * Ev q + N * M ^ 3 + N ^ 3) := by
        dsimp only [cP]; ring
      linarith [show 2 / m₀ * |P q| * |EP q| = 2 / m₀ * (|P q| * |EP q|) by ring]
    have ht2 : |((-2 * μ * A q + 3 * β * A q ^ 2) / m₀) * EA q| ≤
        2 * cA * ((μ * M + M ^ 2) * (M + N) * Real.sqrt (Ev q) + (C₀ + C₀ ^ 2) * Ev q +
          (μ * M + M ^ 2) * (M * N)) := by
      rw [abs_mul, abs_div, abs_of_pos hm0_pos]
      have hcoef_pt : |-2 * μ * A q + 3 * β * A q ^ 2| ≤ cβ * (μ * |A q| + A q ^ 2) := by
        have htri := abs_add_le (-2 * μ * A q) (3 * β * A q ^ 2)
        have h1 : |-2 * μ * A q| = 2 * (μ * |A q|) := by
          rw [abs_mul (-2 * μ), abs_mul (-2), abs_neg,
            abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hμ_nn]; ring
        have h2 : |3 * β * A q ^ 2| ≤ 24 * MH ^ 5 * A q ^ 2 := by
          have hβ_pos : 0 < β := (pow_pos hmH 5).trans_le hβ_b.1
          rw [abs_of_nonneg (by positivity)]
          have hm1 := mul_le_mul_of_nonneg_left hβ_b.2 (by norm_num : (0 : ℝ) ≤ 3)
          have hm2 := mul_le_mul_of_nonneg_right hm1 (sq_nonneg (A q))
          linarith
        have h3 : 2 * (μ * |A q|) ≤ cβ * (μ * |A q|) := by
          dsimp only [cβ]
          have : 0 ≤ 24 * MH ^ 5 := by positivity
          exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hμ_nn (abs_nonneg _))
        have h4 : 24 * MH ^ 5 * A q ^ 2 ≤ cβ * A q ^ 2 := by
          dsimp only [cβ]
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        linarith [show cβ * (μ * |A q| + A q ^ 2) = cβ * (μ * |A q|) + cβ * A q ^ 2 by ring]
      have hμA_M : μ * |A q| + A q ^ 2 ≤ μ * M + M ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left (hA_M q) hμ_nn) hA2
      have hμA_C0 : μ * |A q| + A q ^ 2 ≤ C₀ + C₀ ^ 2 := by
        have h1' : μ * |A q| ≤ 1 * C₀ := mul_le_mul hμ_le1 hA_C0 (abs_nonneg _) zero_le_one
        have h2' : A q ^ 2 ≤ C₀ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hA_C0 2
        linarith
      have hdiv : |-2 * μ * A q + 3 * β * A q ^ 2| / m₀ ≤
          (cβ / m0Min) * (μ * |A q| + A q ^ 2) := by
        have := div_le_div₀ (by positivity) hcoef_pt hm0Min hm0_lo
        linarith [show cβ * (μ * |A q| + A q ^ 2) / m0Min =
          (cβ / m0Min) * (μ * |A q| + A q ^ 2) by ring]
      have h1 := mul_le_mul hdiv hEA_m (abs_nonneg _) (by positivity)
      have hEv_t : (μ * |A q| + A q ^ 2) * Ev q ≤ (C₀ + C₀ ^ 2) * Ev q :=
        mul_le_mul_of_nonneg_right hμA_C0 (hEv_nn q)
      have hrest_t : (μ * |A q| + A q ^ 2) * (M * N + (M + N) * Real.sqrt (Ev q)) ≤
          (μ * M + M ^ 2) * (M * N + (M + N) * Real.sqrt (Ev q)) :=
        mul_le_mul_of_nonneg_right hμA_M (by positivity)
      have hbr : (μ * |A q| + A q ^ 2) * (M * N + (M + N) * Real.sqrt (Ev q) + Ev q) ≤
          (μ * M + M ^ 2) * (M + N) * Real.sqrt (Ev q) + (C₀ + C₀ ^ 2) * Ev q +
            (μ * M + M ^ 2) * (M * N) := by
        linarith [show (μ * |A q| + A q ^ 2) * (M * N + (M + N) * Real.sqrt (Ev q) + Ev q) =
          (μ * |A q| + A q ^ 2) * (M * N + (M + N) * Real.sqrt (Ev q)) +
            (μ * |A q| + A q ^ 2) * Ev q by ring,
          show (μ * M + M ^ 2) * (M * N + (M + N) * Real.sqrt (Ev q)) =
          (μ * M + M ^ 2) * (M + N) * Real.sqrt (Ev q) + (μ * M + M ^ 2) * (M * N) by ring]
      have h2 := mul_le_mul_of_nonneg_left hbr (show (0 : ℝ) ≤ (cβ / m0Min) * C_EA by positivity)
      have hr1 : (cβ / m0Min) * (μ * |A q| + A q ^ 2) *
          (C_EA * (M * N + (M + N) * Real.sqrt (Ev q) + Ev q)) =
          (cβ / m0Min) * C_EA * ((μ * |A q| + A q ^ 2) *
            (M * N + (M + N) * Real.sqrt (Ev q) + Ev q)) := by ring
      have hr2 : (cβ / m0Min) * C_EA = 2 * cA := by dsimp only [cA]; ring
      rw [hr2] at hr1 h2
      linarith
    have htri := abs_add_le ((2 / m₀) * P q * EP q) (((-2 * μ * A q + 3 * β * A q ^ 2) / m₀) * EA q)
    linarith
  have hsqrt_bdd : ∀ q : ℝ, Real.sqrt (Ev q) ≤ Real.sqrt (C₀ * ε ^ 2) :=
    fun q ↦ Real.sqrt_le_sqrt (hEv_b q)
  have hf_bdd : ∃ B : ℝ, ∀ q : ℝ, |f q| ≤ B :=
    ⟨C_FF * ((μ * M + M ^ 2 + N ^ 2) * Real.sqrt (C₀ * ε ^ 2) + C₀ * ε ^ 2 + M ^ 4 + N ^ 2 * M),
      fun q ↦ (hf_pt q).trans (mul_le_mul_of_nonneg_left (by
        have h1 := mul_le_mul_of_nonneg_left (hsqrt_bdd q)
          (by positivity : 0 ≤ μ * M + M ^ 2 + N ^ 2)
        linarith [hEv_b q]) hCFF_pos.le)⟩
  have hf'_bdd : ∃ B : ℝ, ∀ q : ℝ, |f' q| ≤ B :=
    ⟨2 * (cP * (N * (μ + M) * Real.sqrt (C₀ * ε ^ 2) + C₀ * (C₀ * ε ^ 2) + N * M ^ 3 + N ^ 3) +
        cA * ((μ * M + M ^ 2) * (M + N) * Real.sqrt (C₀ * ε ^ 2) + (C₀ + C₀ ^ 2) * (C₀ * ε ^ 2) +
          (μ * M + M ^ 2) * (M * N))), fun q ↦ (hf'_pt q).trans (by
      have h1 := mul_le_mul_of_nonneg_left (hsqrt_bdd q) (by positivity : 0 ≤ N * (μ + M))
      have h2 := mul_le_mul_of_nonneg_left (hEv_b q) hC₀_pos.le
      have h3 := mul_le_mul_of_nonneg_left (hsqrt_bdd q)
        (by positivity : 0 ≤ (μ * M + M ^ 2) * (M + N))
      have h4 := mul_le_mul_of_nonneg_left (hEv_b q) (by positivity : 0 ≤ C₀ + C₀ ^ 2)
      have h5 := mul_le_mul_of_nonneg_left (by linarith :
        N * (μ + M) * Real.sqrt (Ev q) + C₀ * Ev q + N * M ^ 3 + N ^ 3 ≤
        N * (μ + M) * Real.sqrt (C₀ * ε ^ 2) + C₀ * (C₀ * ε ^ 2) + N * M ^ 3 + N ^ 3)
        (by positivity : 0 ≤ cP)
      have h6 := mul_le_mul_of_nonneg_left (by linarith :
        (μ * M + M ^ 2) * (M + N) * Real.sqrt (Ev q) + (C₀ + C₀ ^ 2) * Ev q +
          (μ * M + M ^ 2) * (M * N) ≤
        (μ * M + M ^ 2) * (M + N) * Real.sqrt (C₀ * ε ^ 2) + (C₀ + C₀ ^ 2) * (C₀ * ε ^ 2) +
          (μ * M + M ^ 2) * (M * N)) (by positivity : 0 ≤ cA)
      linarith)⟩
  have havg := abs_expWeight_avg_sub_le hν_pos q₀ hf_cont hf'_cont hf_bdd hf'_bdd hf_deriv
  have hIw : (∫ q : ℝ, expWeight ν (q - q₀)) = ν⁻¹ := integral_expWeight_shift hν_pos q₀
  have hIw_int : Integrable (fun q : ℝ ↦ expWeight ν (q - q₀)) :=
    integrable_expWeight_shift hν_pos q₀
  have hIEv : Integrable (fun q : ℝ ↦ expWeight ν (q - q₀) * Ev q) :=
    integrable_expWeight_shift_mul hν_pos q₀ hEv_cont
      ⟨C₀ * ε ^ 2, fun q ↦ by rw [abs_of_nonneg (hEv_nn q)]; exact hEv_b q⟩
  have hIsq : Integrable (fun q : ℝ ↦ expWeight ν (q - q₀) * Real.sqrt (Ev q)) :=
    integrable_expWeight_shift_mul hν_pos q₀ hEv_cont.sqrt
      ⟨Real.sqrt (C₀ * ε ^ 2), fun q ↦ by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hsqrt_bdd q⟩
  have hIsq_le : (∫ q : ℝ, expWeight ν (q - q₀) * Real.sqrt (Ev q)) ≤
      Real.sqrt ν⁻¹ * Real.sqrt IvB := by
    have hcs := abs_expWeight_mul_le_sqrt hν_pos q₀ (continuous_const (y := (1 : ℝ)))
      hEv_cont.sqrt ⟨1, fun _ ↦ by norm_num⟩
      ⟨Real.sqrt (C₀ * ε ^ 2), fun q ↦ by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hsqrt_bdd q⟩
    have hlhs : (∫ q : ℝ, expWeight ν (q - q₀) * (1 * Real.sqrt (Ev q))) =
        ∫ q : ℝ, expWeight ν (q - q₀) * Real.sqrt (Ev q) := by
      simp only [one_mul]
    have hnn : 0 ≤ ∫ q : ℝ, expWeight ν (q - q₀) * Real.sqrt (Ev q) :=
      integral_nonneg fun q ↦ mul_nonneg (expWeight_nonneg _ _) (Real.sqrt_nonneg _)
    rw [hlhs, abs_of_nonneg hnn] at hcs
    have h1 : (∫ q : ℝ, expWeight ν (q - q₀) * (1 : ℝ) ^ 2) = ν⁻¹ := by
      simp only [one_pow, mul_one]; exact hIw
    have h2 : (∫ q : ℝ, expWeight ν (q - q₀) * Real.sqrt (Ev q) ^ 2) =
        ∫ q : ℝ, expWeight ν (q - q₀) * Ev q :=
      integral_congr_ae (Eventually.of_forall fun q ↦ by dsimp only; rw [Real.sq_sqrt (hEv_nn q)])
    rw [h1, h2] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hIv_le q₀)) (Real.sqrt_nonneg _))
  have hIf_int : Integrable (fun q : ℝ ↦ expWeight ν (q - q₀) * f q) :=
    integrable_expWeight_shift_mul hν_pos q₀ hf_cont hf_bdd
  have hIf_abs : |∫ q : ℝ, expWeight ν (q - q₀) * f q| ≤
      C_FF * ((μ * M + M ^ 2 + N ^ 2) * (Real.sqrt ν⁻¹ * Real.sqrt IvB) +
        IvB + (M ^ 4 + N ^ 2 * M) * ν⁻¹) := by
    have hmaj1 : Integrable (fun q : ℝ ↦
        C_FF * (μ * M + M ^ 2 + N ^ 2) * (expWeight ν (q - q₀) * Real.sqrt (Ev q))) :=
      hIsq.const_mul _
    have hmaj2 : Integrable (fun q : ℝ ↦ C_FF * (expWeight ν (q - q₀) * Ev q)) :=
      hIEv.const_mul _
    have hmaj3 : Integrable (fun q : ℝ ↦
        C_FF * (M ^ 4 + N ^ 2 * M) * expWeight ν (q - q₀)) :=
      hIw_int.const_mul _
    have hmaj12 : Integrable (fun q : ℝ ↦
        C_FF * (μ * M + M ^ 2 + N ^ 2) * (expWeight ν (q - q₀) * Real.sqrt (Ev q)) +
        C_FF * (expWeight ν (q - q₀) * Ev q)) := hmaj1.add hmaj2
    have hmaj : Integrable (fun q : ℝ ↦
        C_FF * (μ * M + M ^ 2 + N ^ 2) * (expWeight ν (q - q₀) * Real.sqrt (Ev q)) +
        C_FF * (expWeight ν (q - q₀) * Ev q) +
        C_FF * (M ^ 4 + N ^ 2 * M) * expWeight ν (q - q₀)) := hmaj12.add hmaj3
    have hmono : (∫ q : ℝ, |expWeight ν (q - q₀) * f q|) ≤
        ∫ q : ℝ, (C_FF * (μ * M + M ^ 2 + N ^ 2) * (expWeight ν (q - q₀) * Real.sqrt (Ev q)) +
          C_FF * (expWeight ν (q - q₀) * Ev q) +
          C_FF * (M ^ 4 + N ^ 2 * M) * expWeight ν (q - q₀)) := by
      refine integral_mono hIf_int.abs hmaj fun q ↦ ?_
      rw [abs_mul, abs_of_pos (expWeight_pos ν (q - q₀))]
      have hm := mul_le_mul_of_nonneg_left (hf_pt q) (expWeight_nonneg ν (q - q₀))
      linarith
    have heval : (∫ q : ℝ, (C_FF * (μ * M + M ^ 2 + N ^ 2) *
          (expWeight ν (q - q₀) * Real.sqrt (Ev q)) +
          C_FF * (expWeight ν (q - q₀) * Ev q) +
          C_FF * (M ^ 4 + N ^ 2 * M) * expWeight ν (q - q₀))) =
        C_FF * (μ * M + M ^ 2 + N ^ 2) * (∫ q : ℝ, expWeight ν (q - q₀) * Real.sqrt (Ev q)) +
        C_FF * (∫ q : ℝ, expWeight ν (q - q₀) * Ev q) +
        C_FF * (M ^ 4 + N ^ 2 * M) * ν⁻¹ := by
      rw [MeasureTheory.integral_add hmaj12 hmaj3, MeasureTheory.integral_add hmaj1 hmaj2,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul, hIw]
    have habs_int : |∫ q : ℝ, expWeight ν (q - q₀) * f q| ≤
        ∫ q : ℝ, |expWeight ν (q - q₀) * f q| := by
      simpa only [Real.norm_eq_abs] using
        MeasureTheory.norm_integral_le_integral_norm (fun q : ℝ ↦ expWeight ν (q - q₀) * f q)
    have hs1 := mul_le_mul_of_nonneg_left hIsq_le
      (show (0 : ℝ) ≤ C_FF * (μ * M + M ^ 2 + N ^ 2) by positivity)
    have hs2 := mul_le_mul_of_nonneg_left (hIv_le q₀) hCFF_pos.le
    linarith
  have hIf'_int : Integrable (fun q : ℝ ↦ expWeight ν (q - q₀) * |f' q|) :=
    integrable_expWeight_shift_mul hν_pos q₀ hf'_cont.abs
      (hf'_bdd.imp fun B hB q ↦ by simpa only [abs_abs] using hB q)
  have hIf'_le : (1 / 2 : ℝ) * (∫ q : ℝ, expWeight ν (q - q₀) * |f' q|) ≤
      (cP * (N * (μ + M)) + cA * ((μ * M + M ^ 2) * (M + N))) * (Real.sqrt ν⁻¹ * Real.sqrt IvB) +
      (cP * C₀ + cA * (C₀ + C₀ ^ 2)) * IvB +
      (cP * (N * M ^ 3 + N ^ 3) + cA * ((μ * M + M ^ 2) * (M * N))) * ν⁻¹ := by
    let aSq := 2 * (cP * (N * (μ + M)) + cA * ((μ * M + M ^ 2) * (M + N)))
    let aEv := 2 * (cP * C₀ + cA * (C₀ + C₀ ^ 2))
    let aPl := 2 * (cP * (N * M ^ 3 + N ^ 3) + cA * ((μ * M + M ^ 2) * (M * N)))
    have hmaj1 : Integrable (fun q : ℝ ↦ aSq * (expWeight ν (q - q₀) * Real.sqrt (Ev q))) :=
      hIsq.const_mul _
    have hmaj2 : Integrable (fun q : ℝ ↦ aEv * (expWeight ν (q - q₀) * Ev q)) :=
      hIEv.const_mul _
    have hmaj3 : Integrable (fun q : ℝ ↦ aPl * expWeight ν (q - q₀)) := hIw_int.const_mul _
    have hmaj12 : Integrable (fun q : ℝ ↦
        aSq * (expWeight ν (q - q₀) * Real.sqrt (Ev q)) +
        aEv * (expWeight ν (q - q₀) * Ev q)) := hmaj1.add hmaj2
    have hmaj : Integrable (fun q : ℝ ↦
        aSq * (expWeight ν (q - q₀) * Real.sqrt (Ev q)) +
        aEv * (expWeight ν (q - q₀) * Ev q) +
        aPl * expWeight ν (q - q₀)) := hmaj12.add hmaj3
    have hmono : (∫ q : ℝ, expWeight ν (q - q₀) * |f' q|) ≤
        ∫ q : ℝ, (aSq * (expWeight ν (q - q₀) * Real.sqrt (Ev q)) +
          aEv * (expWeight ν (q - q₀) * Ev q) +
          aPl * expWeight ν (q - q₀)) := by
      refine integral_mono hIf'_int hmaj fun q ↦ ?_
      have hm := mul_le_mul_of_nonneg_left (hf'_pt q) (expWeight_nonneg ν (q - q₀))
      dsimp only [aSq, aEv, aPl]; linarith
    have heval : (∫ q : ℝ, (aSq * (expWeight ν (q - q₀) * Real.sqrt (Ev q)) +
          aEv * (expWeight ν (q - q₀) * Ev q) +
          aPl * expWeight ν (q - q₀))) =
        aSq * (∫ q : ℝ, expWeight ν (q - q₀) * Real.sqrt (Ev q)) +
        aEv * (∫ q : ℝ, expWeight ν (q - q₀) * Ev q) + aPl * ν⁻¹ := by
      rw [MeasureTheory.integral_add hmaj12 hmaj3, MeasureTheory.integral_add hmaj1 hmaj2,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul, hIw]
    have hs1 := mul_le_mul_of_nonneg_left hIsq_le (show (0 : ℝ) ≤ aSq by positivity)
    have hs2 := mul_le_mul_of_nonneg_left (hIv_le q₀) (show (0 : ℝ) ≤ aEv by positivity)
    dsimp only [aSq, aEv, aPl] at hs1 hs2 heval hmono
    linarith
  have hf_q0 : |f q₀| ≤ ν * |∫ q : ℝ, expWeight ν (q - q₀) * f q| +
      (1 / 2 : ℝ) * ∫ q : ℝ, expWeight ν (q - q₀) * |f' q| := by
    have htri := abs_sub_abs_le_abs_sub (ν * ∫ q : ℝ, expWeight ν (q - q₀) * f q) (f q₀)
    have htri2 := abs_sub_abs_le_abs_sub (f q₀) (ν * ∫ q : ℝ, expWeight ν (q - q₀) * f q)
    rw [abs_sub_comm] at htri2
    rw [abs_mul, abs_of_pos hν_pos] at htri2
    linarith
  have hν_If := mul_le_mul_of_nonneg_left hIf_abs hν_pos.le
  have hν_inv : ν * (C_FF * ((M ^ 4 + N ^ 2 * M) * ν⁻¹)) = C_FF * (M ^ 4 + N ^ 2 * M) := by
    field_simp [hν_pos.ne']
  have hSq_le : (ν * C_FF * (μ * M + M ^ 2 + N ^ 2) + cP * (N * (μ + M)) +
      cA * ((μ * M + M ^ 2) * (M + N))) * (Real.sqrt ν⁻¹ * Real.sqrt IvB) ≤
      cSq * ((μ * M + M ^ 2 + N ^ 2 + N * (μ + M) + (μ * M + M ^ 2) * (M + N)) *
        Real.sqrt IvB) := by
    have h1 : ν * C_FF * (μ * M + M ^ 2 + N ^ 2) + cP * (N * (μ + M)) +
        cA * ((μ * M + M ^ 2) * (M + N)) ≤
        (ν * C_FF + cP + cA) * (μ * M + M ^ 2 + N ^ 2 + N * (μ + M) +
          (μ * M + M ^ 2) * (M + N)) := by
      have ha : 0 ≤ (cP + cA) * (μ * M + M ^ 2 + N ^ 2) := by positivity
      have hb : 0 ≤ (ν * C_FF + cA) * (N * (μ + M)) := by positivity
      have hc : 0 ≤ (ν * C_FF + cP) * ((μ * M + M ^ 2) * (M + N)) := by positivity
      linarith
    have hm := mul_le_mul_of_nonneg_right h1
      (mul_nonneg (Real.sqrt_nonneg ν⁻¹) (Real.sqrt_nonneg IvB))
    have heq : (ν * C_FF + cP + cA) * (μ * M + M ^ 2 + N ^ 2 + N * (μ + M) +
          (μ * M + M ^ 2) * (M + N)) * (Real.sqrt ν⁻¹ * Real.sqrt IvB) =
        cSq * ((μ * M + M ^ 2 + N ^ 2 + N * (μ + M) + (μ * M + M ^ 2) * (M + N)) *
          Real.sqrt IvB) := by dsimp only [cSq]; ring
    linarith only [hm, heq]
  have hPoly_le : C_FF * (M ^ 4 + N ^ 2 * M) +
      (cP * (N * M ^ 3 + N ^ 3) + cA * ((μ * M + M ^ 2) * (M * N))) * ν⁻¹ ≤
      cPoly * (M ^ 4 + N ^ 2 * M + N * M ^ 3 + N ^ 3 + (μ * M + M ^ 2) * (M * N)) := by
    have ha : 0 ≤ (cP + cA) * ν⁻¹ * (M ^ 4 + N ^ 2 * M) := by positivity
    have hb : 0 ≤ (C_FF + cA * ν⁻¹) * (N * M ^ 3 + N ^ 3) := by positivity
    have hc : 0 ≤ (C_FF + cP * ν⁻¹) * ((μ * M + M ^ 2) * (M * N)) := by positivity
    dsimp only [cPoly]; linarith only [ha, hb, hc]
  have hcSq_le : cSq ≤ K_core := by
    dsimp only [K_core]; linarith only [le_max_left cSq cEv, le_max_left (max cSq cEv) cPoly]
  have hcEv_le : cEv ≤ K_core := by
    dsimp only [K_core]; linarith only [le_max_right cSq cEv, le_max_left (max cSq cEv) cPoly]
  have hcPoly_le : cPoly ≤ K_core := by
    dsimp only [K_core]; linarith only [le_max_right (max cSq cEv) cPoly]
  have hm1 := mul_le_mul_of_nonneg_right hcSq_le
    (show (0 : ℝ) ≤ (μ * M + M ^ 2 + N ^ 2 + N * (μ + M) + (μ * M + M ^ 2) * (M + N)) *
      Real.sqrt IvB by positivity)
  have hm2 := mul_le_mul_of_nonneg_right hcEv_le hIv_nn
  have hm3 := mul_le_mul_of_nonneg_right hcPoly_le
    (show (0 : ℝ) ≤ M ^ 4 + N ^ 2 * M + N * M ^ 3 + N ^ 3 + (μ * M + M ^ 2) * (M * N) by
      positivity)
  have hEv_eq : ν * (C_FF * IvB) + (cP * C₀ + cA * (C₀ + C₀ ^ 2)) * IvB = cEv * IvB := by
    dsimp only [cEv]; ring
  have hK_exp : K_core * ((μ * M + M ^ 2 + N ^ 2 + N * (μ + M) + (μ * M + M ^ 2) * (M + N)) *
        Real.sqrt IvB + IvB + M ^ 4 + N ^ 2 * M + N * M ^ 3 + N ^ 3 +
        (μ * M + M ^ 2) * (M * N)) =
      K_core * ((μ * M + M ^ 2 + N ^ 2 + N * (μ + M) + (μ * M + M ^ 2) * (M + N)) *
        Real.sqrt IvB) + K_core * IvB +
      K_core * (M ^ 4 + N ^ 2 * M + N * M ^ 3 + N ^ 3 + (μ * M + M ^ 2) * (M * N)) := by ring
  have hν_exp : ν * (C_FF * ((μ * M + M ^ 2 + N ^ 2) * (Real.sqrt ν⁻¹ * Real.sqrt IvB) +
        IvB + (M ^ 4 + N ^ 2 * M) * ν⁻¹)) =
      ν * C_FF * (μ * M + M ^ 2 + N ^ 2) * (Real.sqrt ν⁻¹ * Real.sqrt IvB) +
      ν * (C_FF * IvB) + ν * (C_FF * ((M ^ 4 + N ^ 2 * M) * ν⁻¹)) := by ring
  have hSq_sum : ν * C_FF * (μ * M + M ^ 2 + N ^ 2) * (Real.sqrt ν⁻¹ * Real.sqrt IvB) +
      (cP * (N * (μ + M)) + cA * ((μ * M + M ^ 2) * (M + N))) * (Real.sqrt ν⁻¹ * Real.sqrt IvB) =
      (ν * C_FF * (μ * M + M ^ 2 + N ^ 2) + cP * (N * (μ + M)) +
        cA * ((μ * M + M ^ 2) * (M + N))) * (Real.sqrt ν⁻¹ * Real.sqrt IvB) := by ring
  linarith only [hf_q0, hν_If, hIf'_le, hν_exp, hν_inv, hEv_eq, hSq_sum, hSq_le, hPoly_le,
    hm1, hm2, hm3, hK_exp]

/-- Uniform pointwise reduced Hamiltonian bound in terms of any global bounds $(M, N)$ on
$(|A|, |P|)$:
$|m_0^{-1} P(q_0)^2 - \mu A(q_0)^2 + \beta A(q_0)^3| \le
  C_H (\mu^2 M^2 + M^4 + (\mu + \varepsilon) N^2)$. -/
theorem reduced_hamiltonian_MN_bound {mH MH m0Min cg : ℝ}
    (hmH : 0 < mH) (hMH : mH ≤ MH) (hm0Min : 0 < m0Min) (hcg : 0 < cg) :
    ∃ ε_H C_H : ℝ, 0 < ε_H ∧ ε_H ≤ min (mH / 2) (min 1 (m0Min * mH ^ 2 / 4)) ∧ 0 < C_H ∧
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
        ∀ {ε : ℝ}, 0 < ε → ε ≤ ε_H →
        ∀ {h : ℝ → ℝ → ℝ},
        IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) h →
        waveFlowForce ω (laminarBernoulli (vorticityPrimitive ω) s) h =
          laminarAuxSigma (vorticityPrimitive ω) (laminarBernoulli (vorticityPrimitive ω) s) s →
        (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
          |h q p - laminarHeightProfile (vorticityPrimitive ω) s p| +
            |stripDerivQ h q p| +
            |stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε) →
        ∀ {M N : ℝ}, 0 ≤ M → (∀ q : ℝ, |waveAmp (vorticityPrimitive ω) s h q| ≤ M) →
        0 ≤ N → (∀ q : ℝ, |waveMomentum (vorticityPrimitive ω) s h q| ≤ N) →
        ∀ q₀ : ℝ,
        let Ω := vorticityPrimitive ω
        let μ := criticalExcess Ω s
        let m₀ := criticalModeNorm Ω s
        let β := criticalCubicCoeff Ω s
        |m₀⁻¹ * waveMomentum Ω s h q₀ ^ 2 - μ * waveAmp Ω s h q₀ ^ 2 +
            β * waveAmp Ω s h q₀ ^ 3| ≤
          C_H * (μ ^ 2 * M ^ 2 + M ^ 4 + (μ + ε) * N ^ 2) := by
  obtain ⟨C₀, hC₀_pos, hbasic⟩ := single_wave_basic_bounds hmH hMH hm0Min
  obtain ⟨ε_sl, C_sl, hε_sl_pos, hε_sl_le, hC_sl_pos, hslav⟩ :=
    single_wave_pure_slaving hmH hMH hm0Min hcg
  obtain ⟨K_core, hK_pos, hcore⟩ := reduced_hamiltonian_of_Iv_bound hmH hMH hm0Min hcg
  let ν : ℝ := cg / 4
  have hν_pos : 0 < ν := by dsimp only [ν]; linarith
  let K_v : ℝ := C_sl * ν⁻¹ * (1 + C₀ ^ 2)
  have hKv_pos : 0 < K_v := by positivity
  let C_H : ℝ := K_core * ((3 + 6 * C₀) * Real.sqrt K_v + K_v + 1 + 5 * C₀)
  have hCH_pos : 0 < C_H := by positivity
  refine ⟨ε_sl, C_H, hε_sl_pos, hε_sl_le, hCH_pos, ?_⟩
  intro γ ω hω s hs hI_lo hI_hi hHp_b hm0_lo hcg1 hcg2 ε hε₀ hε_hi h hh hS hsmall
    M N hM_nn hA_M hN_nn hP_N q₀ Ω μ m₀ β
  have hε_cap : ε ≤ min (mH / 2) (min 1 (m0Min * mH ^ 2 / 4)) := hε_hi.trans hε_sl_le
  have hε_1 : ε ≤ 1 := hε_cap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hIpos : 0 < laminarDispersionIntegral Ω s := by linarith
  have hμ_nn : 0 ≤ μ := by
    dsimp only [μ]; rw [criticalExcess_apply]
    have : 1 ≤ (laminarDispersionIntegral Ω s)⁻¹ := (one_le_inv₀ hIpos).mpr hI_hi
    linarith
  have hμ_le1 : μ ≤ 1 := by
    dsimp only [μ]; rw [criticalExcess_apply]
    have : (laminarDispersionIntegral Ω s)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hIpos zero_lt_two]; linarith
    linarith
  let M' : ℝ := min M (C₀ * ε)
  let N' : ℝ := min N (C₀ * ε)
  have hM'_nn : 0 ≤ M' := le_min hM_nn (by positivity)
  have hN'_nn : 0 ≤ N' := le_min hN_nn (by positivity)
  have hM'_le_M : M' ≤ M := min_le_left _ _
  have hN'_le_N : N' ≤ N := min_le_left _ _
  have hM'_C0ε : M' ≤ C₀ * ε := min_le_right _ _
  have hN'_C0ε : N' ≤ C₀ * ε := min_le_right _ _
  have hM'_C0 : M' ≤ C₀ := hM'_C0ε.trans (by
    have := mul_le_mul_of_nonneg_left hε_1 hC₀_pos.le; linarith)
  have hN'_C0 : N' ≤ C₀ := hN'_C0ε.trans (by
    have := mul_le_mul_of_nonneg_left hε_1 hC₀_pos.le; linarith)
  have hA_M' : ∀ q : ℝ, |waveAmp Ω s h q| ≤ M' := fun q ↦
    le_min (hA_M q) (hbasic hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_cap hh hsmall q).2.1
  have hP_N' : ∀ q : ℝ, |waveMomentum Ω s h q| ≤ N' := fun q ↦
    le_min (hP_N q) (hbasic hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_cap hh hsmall q).2.2.2.1
  let Q' : ℝ := μ ^ 2 * M' ^ 2 + M' ^ 4 + (μ + ε) * N' ^ 2
  have hQ'_nn : 0 ≤ Q' := by positivity
  have hεN_sq : (ε * N') ^ 2 ≤ Q' := by
    have hε2 : ε ^ 2 ≤ ε := by
      have := mul_le_mul_of_nonneg_left hε_1 hε₀.le; linarith [show ε * ε = ε ^ 2 by ring]
    have h1 : ε ^ 2 * N' ^ 2 ≤ (μ + ε) * N' ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg N')
    have h2 : (ε * N') ^ 2 = ε ^ 2 * N' ^ 2 := by ring
    dsimp only [Q']; linarith [show 0 ≤ μ ^ 2 * M' ^ 2 + M' ^ 4 by positivity]
  have hεN_le : ε * N' ≤ Real.sqrt Q' := Real.le_sqrt_of_sq_le hεN_sq
  have hN4_le : N' ^ 4 ≤ C₀ ^ 2 * Q' := by
    have h1 : N' ^ 2 ≤ (C₀ * ε) ^ 2 := pow_le_pow_left₀ hN'_nn hN'_C0ε 2
    have h2 : N' ^ 4 ≤ (C₀ * ε) ^ 2 * N' ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1 (sq_nonneg N')
      linarith [show N' ^ 2 * N' ^ 2 = N' ^ 4 by ring]
    have h3 : (C₀ * ε) ^ 2 * N' ^ 2 = C₀ ^ 2 * (ε * N') ^ 2 := by ring
    have h4 := mul_le_mul_of_nonneg_left hεN_sq (sq_nonneg C₀)
    linarith
  have hIv_le : ∀ q₁ : ℝ, (∫ q : ℝ, expWeight ν (q - q₁) *
      waveTransverseEnergy Ω s h q) ≤ K_v * Q' := fun q₁ ↦ by
    have hsl := hslav hω hs hI_lo hI_hi hHp_b hm0_lo hcg1 hcg2 hε₀ hε_hi hh hsmall q₁
    obtain ⟨_, _, _, _, hA_c, _, hP_c, _, _, _⟩ := single_wave_derivs_and_cont hω hs hh
    have hIw_int : Integrable (fun q : ℝ ↦ expWeight ν (q - q₁)) :=
      integrable_expWeight_shift hν_pos q₁
    have hIw : (∫ q : ℝ, expWeight ν (q - q₁)) = ν⁻¹ := integral_expWeight_shift hν_pos q₁
    have hfun_c : Continuous (fun q : ℝ ↦
        μ ^ 2 * waveAmp Ω s h q ^ 2 + waveAmp Ω s h q ^ 4 + waveMomentum Ω s h q ^ 4) :=
      ((continuous_const.mul (hA_c.pow 2)).add (hA_c.pow 4)).add (hP_c.pow 4)
    have hpt : ∀ q : ℝ, μ ^ 2 * waveAmp Ω s h q ^ 2 + waveAmp Ω s h q ^ 4 +
        waveMomentum Ω s h q ^ 4 ≤ (1 + C₀ ^ 2) * Q' := fun q ↦ by
      have hA2 : waveAmp Ω s h q ^ 2 ≤ M' ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hA_M' q) 2
      have hA4 : waveAmp Ω s h q ^ 4 ≤ M' ^ 4 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hA_M' q) 4
        rwa [← abs_pow, abs_of_nonneg (by positivity)] at h
      have hP4 : waveMomentum Ω s h q ^ 4 ≤ N' ^ 4 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hP_N' q) 4
        rwa [← abs_pow, abs_of_nonneg (by positivity)] at h
      have hm := mul_le_mul_of_nonneg_left hA2 (sq_nonneg μ)
      have hnn : 0 ≤ (μ + ε) * N' ^ 2 := by positivity
      dsimp only [Q']; linarith [hN4_le]
    have hI_fun : Integrable (fun q : ℝ ↦ expWeight ν (q - q₁) *
        (μ ^ 2 * waveAmp Ω s h q ^ 2 + waveAmp Ω s h q ^ 4 + waveMomentum Ω s h q ^ 4)) :=
      integrable_expWeight_shift_mul hν_pos q₁ hfun_c
        ⟨(1 + C₀ ^ 2) * Q', fun q ↦ by rw [abs_of_nonneg (by positivity)]; exact hpt q⟩
    have hmono : (∫ q : ℝ, expWeight ν (q - q₁) *
        (μ ^ 2 * waveAmp Ω s h q ^ 2 + waveAmp Ω s h q ^ 4 + waveMomentum Ω s h q ^ 4)) ≤
        (1 + C₀ ^ 2) * Q' * ν⁻¹ := by
      calc (∫ q : ℝ, expWeight ν (q - q₁) *
              (μ ^ 2 * waveAmp Ω s h q ^ 2 + waveAmp Ω s h q ^ 4 + waveMomentum Ω s h q ^ 4))
          ≤ ∫ q : ℝ, ((1 + C₀ ^ 2) * Q') * expWeight ν (q - q₁) :=
            integral_mono hI_fun (hIw_int.const_mul _) fun q ↦ by
              have := mul_le_mul_of_nonneg_left (hpt q) (expWeight_nonneg ν (q - q₁)); linarith
        _ = (1 + C₀ ^ 2) * Q' * ν⁻¹ := by rw [MeasureTheory.integral_const_mul, hIw]
    have hm := mul_le_mul_of_nonneg_left hmono hC_sl_pos.le
    have hr : C_sl * ((1 + C₀ ^ 2) * Q' * ν⁻¹) = K_v * Q' := by dsimp only [K_v]; ring
    exact hsl.trans (by linarith)
  have hbase := hcore hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_cap hh hS hsmall hM'_nn hA_M'
    hN'_nn hP_N' (mul_nonneg hKv_pos.le hQ'_nn) hIv_le q₀
  have hμM : μ * M' ≤ Real.sqrt Q' := Real.le_sqrt_of_sq_le (by
    dsimp only [Q']
    linarith [show (μ * M') ^ 2 = μ ^ 2 * M' ^ 2 by ring,
      show 0 ≤ M' ^ 4 + (μ + ε) * N' ^ 2 by positivity])
  have hM2 : M' ^ 2 ≤ Real.sqrt Q' := Real.le_sqrt_of_sq_le (by
    dsimp only [Q']
    linarith [show (M' ^ 2) ^ 2 = M' ^ 4 by ring,
      show 0 ≤ μ ^ 2 * M' ^ 2 + (μ + ε) * N' ^ 2 by positivity])
  have hN2 : N' ^ 2 ≤ C₀ * Real.sqrt Q' := by
    have h1 : N' ^ 2 ≤ C₀ * (ε * N') := by
      have := mul_le_mul_of_nonneg_right hN'_C0ε hN'_nn
      linarith [show N' * N' = N' ^ 2 by ring]
    exact h1.trans (mul_le_mul_of_nonneg_left hεN_le hC₀_pos.le)
  have hμN : μ * N' ≤ Real.sqrt Q' := Real.le_sqrt_of_sq_le (by
    have hμ2 : μ ^ 2 ≤ μ := by
      have := mul_le_mul_of_nonneg_left hμ_le1 hμ_nn; linarith [show μ * μ = μ ^ 2 by ring]
    have h1 : μ ^ 2 * N' ^ 2 ≤ (μ + ε) * N' ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg N')
    dsimp only [Q']
    linarith [show (μ * N') ^ 2 = μ ^ 2 * N' ^ 2 by ring,
      show 0 ≤ μ ^ 2 * M' ^ 2 + M' ^ 4 by positivity])
  have hMN : M' * N' ≤ C₀ * Real.sqrt Q' := by
    have h1 : M' * N' ≤ C₀ * (ε * N') := by
      have := mul_le_mul_of_nonneg_right hM'_C0ε hN'_nn; linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hεN_le hC₀_pos.le)
  have hprod : (μ * M' + M' ^ 2) * (M' + N') ≤ 4 * C₀ * Real.sqrt Q' := by
    have h1 := mul_le_mul (by linarith : μ * M' + M' ^ 2 ≤ 2 * Real.sqrt Q')
      (by linarith : M' + N' ≤ 2 * C₀) (by positivity) (by positivity)
    linarith
  have hS_le : (μ * M' + M' ^ 2 + N' ^ 2 + N' * (μ + M') + (μ * M' + M' ^ 2) * (M' + N')) *
      Real.sqrt (K_v * Q') ≤ (3 + 6 * C₀) * Real.sqrt K_v * Q' := by
    have hS1 : μ * M' + M' ^ 2 + N' ^ 2 + N' * (μ + M') + (μ * M' + M' ^ 2) * (M' + N') ≤
        (3 + 6 * C₀) * Real.sqrt Q' := by
      linarith [show N' * (μ + M') = μ * N' + M' * N' by ring]
    rw [Real.sqrt_mul hKv_pos.le]
    have h2 := mul_le_mul_of_nonneg_right hS1
      (mul_nonneg (Real.sqrt_nonneg K_v) (Real.sqrt_nonneg Q'))
    have hsq : Real.sqrt Q' * (Real.sqrt K_v * Real.sqrt Q') = Real.sqrt K_v * Q' := by
      calc Real.sqrt Q' * (Real.sqrt K_v * Real.sqrt Q')
          = Real.sqrt K_v * (Real.sqrt Q' * Real.sqrt Q') := by ring
        _ = Real.sqrt K_v * Q' := by rw [Real.mul_self_sqrt hQ'_nn]
    have hr : (3 + 6 * C₀) * Real.sqrt Q' * (Real.sqrt K_v * Real.sqrt Q') =
        (3 + 6 * C₀) * Real.sqrt K_v * Q' := by
      rw [mul_assoc, hsq]; ring
    linarith
  have hP_le : M' ^ 4 + N' ^ 2 * M' + N' * M' ^ 3 + N' ^ 3 + (μ * M' + M' ^ 2) * (M' * N') ≤
      (1 + 5 * C₀) * Q' := by
    have ht1 : M' ^ 4 ≤ Q' := by
      dsimp only [Q']; linarith [show 0 ≤ μ ^ 2 * M' ^ 2 + (μ + ε) * N' ^ 2 by positivity]
    have ht2 : N' ^ 2 * M' ≤ C₀ * Q' := by
      have h1 : N' ^ 2 * M' ≤ C₀ * (ε * N' ^ 2) := by
        have := mul_le_mul_of_nonneg_left hM'_C0ε (sq_nonneg N'); linarith
      have h2 : ε * N' ^ 2 ≤ Q' := by
        dsimp only [Q']
        have := mul_le_mul_of_nonneg_right (by linarith : ε ≤ μ + ε) (sq_nonneg N')
        linarith [show 0 ≤ μ ^ 2 * M' ^ 2 + M' ^ 4 by positivity]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hC₀_pos.le)
    have ht3 : N' * M' ^ 3 ≤ C₀ * Q' := by
      have h1 := mul_le_mul hM2 hMN (by positivity) (Real.sqrt_nonneg Q')
      have h2 : Real.sqrt Q' * (C₀ * Real.sqrt Q') = C₀ * Q' := by
        calc Real.sqrt Q' * (C₀ * Real.sqrt Q') = C₀ * (Real.sqrt Q' * Real.sqrt Q') := by ring
          _ = C₀ * Q' := by rw [Real.mul_self_sqrt hQ'_nn]
      linarith [show N' * M' ^ 3 = M' ^ 2 * (M' * N') by ring]
    have ht4 : N' ^ 3 ≤ C₀ * Q' := by
      have h1 : N' ^ 3 ≤ C₀ * (ε * N' ^ 2) := by
        have := mul_le_mul_of_nonneg_right hN'_C0ε (sq_nonneg N')
        linarith [show N' * N' ^ 2 = N' ^ 3 by ring]
      have h2 : ε * N' ^ 2 ≤ Q' := by
        dsimp only [Q']
        have := mul_le_mul_of_nonneg_right (by linarith : ε ≤ μ + ε) (sq_nonneg N')
        linarith [show 0 ≤ μ ^ 2 * M' ^ 2 + M' ^ 4 by positivity]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hC₀_pos.le)
    have ht5 : (μ * M' + M' ^ 2) * (M' * N') ≤ 2 * C₀ * Q' := by
      have h1 := mul_le_mul (by linarith : μ * M' + M' ^ 2 ≤ 2 * Real.sqrt Q') hMN
        (by positivity) (by positivity)
      have h2 : 2 * Real.sqrt Q' * (C₀ * Real.sqrt Q') = 2 * C₀ * Q' := by
        calc 2 * Real.sqrt Q' * (C₀ * Real.sqrt Q') =
            2 * C₀ * (Real.sqrt Q' * Real.sqrt Q') := by ring
          _ = 2 * C₀ * Q' := by rw [Real.mul_self_sqrt hQ'_nn]
      linarith
    linarith
  have hQ'_le_Q : Q' ≤ μ ^ 2 * M ^ 2 + M ^ 4 + (μ + ε) * N ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM'_nn hM'_le_M 2) (sq_nonneg μ)
    have h2 := pow_le_pow_left₀ hM'_nn hM'_le_M 4
    have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN'_nn hN'_le_N 2)
      (show (0 : ℝ) ≤ μ + ε by positivity)
    dsimp only [Q']; linarith
  have hcomb := mul_le_mul_of_nonneg_left (by linarith :
    (μ * M' + M' ^ 2 + N' ^ 2 + N' * (μ + M') + (μ * M' + M' ^ 2) * (M' + N')) *
      Real.sqrt (K_v * Q') + K_v * Q' +
      M' ^ 4 + N' ^ 2 * M' + N' * M' ^ 3 + N' ^ 3 + (μ * M' + M' ^ 2) * (M' * N') ≤
    ((3 + 6 * C₀) * Real.sqrt K_v + K_v + 1 + 5 * C₀) * Q') hK_pos.le
  have hQ_mul := mul_le_mul_of_nonneg_left hQ'_le_Q hCH_pos.le
  have hCH_eq : K_core * (((3 + 6 * C₀) * Real.sqrt K_v + K_v + 1 + 5 * C₀) * Q') = C_H * Q' := by
    dsimp only [C_H]; ring
  exact hbase.trans (by linarith)


end ReducedHamiltonian

end WaterWave
