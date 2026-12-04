module

public import PaperLib.Analysis.RotationalWaterWaves.CriticalDiffForce
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Weighted Averaging Bounds for the Difference Flow-Force Hamiltonian

This module proves the exact single-wave Hamiltonian derivative cancellation and derives the
exponentially weighted $L^1$ estimates for the reduced flow-force difference $f_d = f_2 - f_1$ and
its derivative $f_d'$ under the contraction bounds of `WaterWave.critical_diff_contraction`.

## Main declarations

- `WaterWave.single_wave_hasDerivAt_reducedFlowForce`: exact derivative of the reduced flow-force
  Hamiltonian with leading-order cancellation.
- `WaterWave.diff_flowForce_deriv_L1`: weighted $L^1$ estimate on $f_d'$.
- `WaterWave.diff_flowForce_L1`: weighted $L^1$ estimate on $f_d$.
-/

@[expose] public section

namespace WaterWave

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

section DifferenceFlowForceAveraging

/-- Exponentially weighted $L^1$ bound from weighted $L^2$:
$\int e^{-2\nu |q|} |f(q)|\,dq \le \nu^{-1/2} \left(\int e^{-2\nu |q|} f(q)^2\,dq\right)^{1/2}$. -/
private lemma expWeight_L1_le_sqrt {ν : ℝ} (hν : 0 < ν) {f : ℝ → ℝ}
    (hf : Continuous f) (hf_bdd : ∃ M : ℝ, ∀ q : ℝ, |f q| ≤ M) :
    (∫ q : ℝ, expWeight ν q * |f q|) ≤
      Real.sqrt ν⁻¹ * Real.sqrt (∫ q : ℝ, expWeight ν q * f q ^ 2) := by
  obtain ⟨M, hM⟩ := hf_bdd
  have hcs := abs_expWeight_mul_le_sqrt hν 0 (f := fun _ ↦ (1 : ℝ)) (g := fun q ↦ |f q|)
    continuous_const hf.abs ⟨1, fun _ ↦ by norm_num⟩
    ⟨M, fun q ↦ by rw [abs_abs]; exact hM q⟩
  simp only [sub_zero, one_mul, one_pow, mul_one, sq_abs] at hcs
  rw [integral_expWeight hν,
    abs_of_nonneg (integral_nonneg fun q ↦ mul_nonneg (expWeight_nonneg _ _) (abs_nonneg _))]
    at hcs
  exact hcs

/-- Exponentially weighted Cauchy--Schwarz bound on $|f| \cdot |g|$. -/
private lemma expWeight_abs_mul_le_sqrt {ν : ℝ} (hν : 0 < ν) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf_bdd : ∃ M : ℝ, ∀ q : ℝ, |f q| ≤ M)
    (hg_bdd : ∃ M : ℝ, ∀ q : ℝ, |g q| ≤ M) :
    (∫ q : ℝ, expWeight ν q * (|f q| * |g q|)) ≤
      Real.sqrt (∫ q : ℝ, expWeight ν q * f q ^ 2) *
        Real.sqrt (∫ q : ℝ, expWeight ν q * g q ^ 2) := by
  obtain ⟨Mf, hMf⟩ := hf_bdd
  obtain ⟨Mg, hMg⟩ := hg_bdd
  have hcs := abs_expWeight_mul_le_sqrt hν 0 (f := fun q ↦ |f q|) (g := fun q ↦ |g q|)
    hf.abs hg.abs ⟨Mf, fun q ↦ by rw [abs_abs]; exact hMf q⟩
    ⟨Mg, fun q ↦ by rw [abs_abs]; exact hMg q⟩
  simp only [sub_zero, sq_abs] at hcs
  rw [abs_of_nonneg (integral_nonneg fun q ↦
    mul_nonneg (expWeight_nonneg _ _) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))] at hcs
  exact hcs

/-- Exponentially weighted $L^1$ bound on $\sqrt{g}$ for nonnegative continuous bounded $g$. -/
private lemma expWeight_sqrt_L1_le {ν : ℝ} (hν : 0 < ν) {g : ℝ → ℝ}
    (hg : Continuous g) (hg_nn : ∀ q : ℝ, 0 ≤ g q)
    (hg_bdd : ∃ M : ℝ, ∀ q : ℝ, g q ≤ M) :
    (∫ q : ℝ, expWeight ν q * Real.sqrt (g q)) ≤
      Real.sqrt ν⁻¹ * Real.sqrt (∫ q : ℝ, expWeight ν q * g q) := by
  obtain ⟨M, hM⟩ := hg_bdd
  have h1 := expWeight_L1_le_sqrt hν (Real.continuous_sqrt.comp hg)
    ⟨Real.sqrt M, fun q ↦ by
      dsimp only [Function.comp_apply]
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (hM q)⟩
  dsimp only [Function.comp_apply] at h1
  have heq1 : (fun q : ℝ ↦ expWeight ν q * |Real.sqrt (g q)|) =
      fun q ↦ expWeight ν q * Real.sqrt (g q) := by
    ext q; rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have heq2 : (fun q : ℝ ↦ expWeight ν q * Real.sqrt (g q) ^ 2) =
      fun q ↦ expWeight ν q * g q := by
    ext q; rw [Real.sq_sqrt (hg_nn q)]
  rwa [heq1, heq2] at h1

/-- Exponentially weighted Cauchy--Schwarz bound on $|f| \cdot \sqrt{g}$. -/
private lemma expWeight_abs_mul_sqrt_le {ν : ℝ} (hν : 0 < ν) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hg_nn : ∀ q : ℝ, 0 ≤ g q)
    (hf_bdd : ∃ M : ℝ, ∀ q : ℝ, |f q| ≤ M)
    (hg_bdd : ∃ M : ℝ, ∀ q : ℝ, g q ≤ M) :
    (∫ q : ℝ, expWeight ν q * (|f q| * Real.sqrt (g q))) ≤
      Real.sqrt (∫ q : ℝ, expWeight ν q * f q ^ 2) *
        Real.sqrt (∫ q : ℝ, expWeight ν q * g q) := by
  obtain ⟨Mg, hMg⟩ := hg_bdd
  have h1 := expWeight_abs_mul_le_sqrt hν hf (Real.continuous_sqrt.comp hg) hf_bdd
    ⟨Real.sqrt Mg, fun q ↦ by
      dsimp only [Function.comp_apply]
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (hMg q)⟩
  dsimp only [Function.comp_apply] at h1
  have heq1 : (fun q : ℝ ↦ expWeight ν q * (|f q| * |Real.sqrt (g q)|)) =
      fun q ↦ expWeight ν q * (|f q| * Real.sqrt (g q)) := by
    ext q; rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have heq2 : (fun q : ℝ ↦ expWeight ν q * Real.sqrt (g q) ^ 2) =
      fun q ↦ expWeight ν q * g q := by
    ext q; rw [Real.sq_sqrt (hg_nn q)]
  rwa [heq1, heq2] at h1

/-- Exponentially weighted Cauchy--Schwarz bound on $\sqrt{f} \cdot \sqrt{g}$. -/
private lemma expWeight_sqrt_mul_sqrt_le {ν : ℝ} (hν : 0 < ν) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf_nn : ∀ q : ℝ, 0 ≤ f q) (hg_nn : ∀ q : ℝ, 0 ≤ g q)
    (hf_bdd : ∃ M : ℝ, ∀ q : ℝ, f q ≤ M) (hg_bdd : ∃ M : ℝ, ∀ q : ℝ, g q ≤ M) :
    (∫ q : ℝ, expWeight ν q * (Real.sqrt (f q) * Real.sqrt (g q))) ≤
      Real.sqrt (∫ q : ℝ, expWeight ν q * f q) *
        Real.sqrt (∫ q : ℝ, expWeight ν q * g q) := by
  obtain ⟨Mf, hMf⟩ := hf_bdd
  have h1 := expWeight_abs_mul_sqrt_le hν (Real.continuous_sqrt.comp hf) hg hg_nn
    ⟨Real.sqrt Mf, fun q ↦ by
      dsimp only [Function.comp_apply]
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (hMf q)⟩ hg_bdd
  dsimp only [Function.comp_apply] at h1
  have heq1 : (fun q : ℝ ↦ expWeight ν q * (|Real.sqrt (f q)| * Real.sqrt (g q))) =
      fun q ↦ expWeight ν q * (Real.sqrt (f q) * Real.sqrt (g q)) := by
    ext q; rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have heq2 : (fun q : ℝ ↦ expWeight ν q * Real.sqrt (f q) ^ 2) =
      fun q ↦ expWeight ν q * f q := by
    ext q; rw [Real.sq_sqrt (hf_nn q)]
  rwa [heq1, heq2] at h1

/-- Single-wave reduced flow-force derivative: the leading Hamiltonian terms cancel identically,
leaving $f'(q) = 2 m_0^{-1} P E_P + m_0^{-1} (-2\mu A + 3\beta A^2) E_A$. -/
theorem single_wave_hasDerivAt_reducedFlowForce {γ : ℝ} {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) h)
    (q : ℝ) :
    let Ω := vorticityPrimitive ω
    let m₀ := criticalModeNorm Ω s
    let μ := criticalExcess Ω s
    let β := criticalCubicCoeff Ω s
    let A := waveAmp Ω s h
    let P := waveMomentum Ω s h
    let EA := waveAmpError Ω s h
    let EP := waveMomError Ω s h
    HasDerivAt (fun x ↦ m₀⁻¹ * P x ^ 2 - μ * A x ^ 2 + β * A x ^ 3)
      (2 * m₀⁻¹ * P q * EP q + m₀⁻¹ * (-2 * μ * A q + 3 * β * A q ^ 2) * EA q) q := by
  intro Ω m₀ μ β A P EA EP
  have hsd := single_wave_derivs_and_cont hω hs hh
  have hAd : HasDerivAt A ((P q + EA q) / m₀) q := hsd.2.2.1 q
  have hPd : HasDerivAt P (μ * A q - (3 / 2 : ℝ) * β * A q ^ 2 + EP q) q := hsd.2.2.2.1 q
  have h1 := (hPd.pow 2).const_mul m₀⁻¹
  have h2 := (hAd.pow 2).const_mul μ
  have h3 := (hAd.pow 3).const_mul β
  convert (h1.sub h2).add h3 using 1
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, div_eq_mul_inv]
  ring

/-- Weighted $L^1$ estimate on the derivative of the reduced flow-force difference $f_d = f_2 - f_1$
under the contraction bounds from `WaterWave.critical_diff_contraction`. -/
theorem diff_flowForce_deriv_L1 {mH MH m0Min cg B_A C_b C_d C₀ C_EA C_EP γ s ε : ℝ}
    {ω : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hmH : 0 < mH) (hMH : mH ≤ MH) (hm0Min : 0 < m0Min) (hcg : 0 < cg)
    (hBA : 0 < B_A) (hCb : 0 < C_b) (hCd : 0 < C_d)
    (hC₀ : 0 < C₀) (hCEA : 0 < C_EA) (hCEP : 0 < C_EP)
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hI_lo : (1 / 2 : ℝ) ≤ laminarDispersionIntegral (vorticityPrimitive ω) s)
    (hI_hi : laminarDispersionIntegral (vorticityPrimitive ω) s ≤ 1)
    (hHp_b : ∀ p ∈ Icc (0 : ℝ) 1,
      mH ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
        laminarDerivProfile (vorticityPrimitive ω) s p ≤ MH)
    (hm0_lo : m0Min ≤ criticalModeNorm (vorticityPrimitive ω) s)
    (hμ_pos : 0 < criticalExcess (vorticityPrimitive ω) s)
    (hμ_le1 : criticalExcess (vorticityPrimitive ω) s ≤ 1)
    (hε_pos : 0 < ε) (hε_1 : ε ≤ 1)
    (hu₁ : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₁)
    (hu₂ : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₂)
    (hEv₁_le : ∀ q : ℝ,
      waveTransverseEnergy (vorticityPrimitive ω) s u₁ q ≤ C₀ * ε ^ 2)
    (hEA₁_b : ∀ q : ℝ, |waveAmpError (vorticityPrimitive ω) s u₁ q| ≤
      C_EA * (|waveAmp (vorticityPrimitive ω) s u₁ q| *
          |waveMomentum (vorticityPrimitive ω) s u₁ q| +
        (|waveAmp (vorticityPrimitive ω) s u₁ q| +
          |waveMomentum (vorticityPrimitive ω) s u₁ q|) *
          Real.sqrt (waveTransverseEnergy (vorticityPrimitive ω) s u₁ q) +
        waveTransverseEnergy (vorticityPrimitive ω) s u₁ q))
    (hEP₁_b : ∀ q : ℝ, |waveMomError (vorticityPrimitive ω) s u₁ q| ≤
      C_EP * ((criticalExcess (vorticityPrimitive ω) s +
          |waveAmp (vorticityPrimitive ω) s u₁ q|) *
          Real.sqrt (waveTransverseEnergy (vorticityPrimitive ω) s u₁ q) +
        waveTransverseEnergy (vorticityPrimitive ω) s u₁ q +
        |waveAmp (vorticityPrimitive ω) s u₁ q| ^ 3 +
        waveMomentum (vorticityPrimitive ω) s u₁ q ^ 2))
    (hA₁_orb : ∀ q : ℝ, |waveAmp (vorticityPrimitive ω) s u₁ q| ≤
      B_A * criticalExcess (vorticityPrimitive ω) s)
    (hA₂_orb : ∀ q : ℝ, |waveAmp (vorticityPrimitive ω) s u₂ q| ≤
      B_A * criticalExcess (vorticityPrimitive ω) s)
    (hP₁_orb : ∀ q : ℝ, |waveMomentum (vorticityPrimitive ω) s u₁ q| ≤
      C_b * criticalExcess (vorticityPrimitive ω) s *
        Real.sqrt (criticalExcess (vorticityPrimitive ω) s))
    (hP₂_orb : ∀ q : ℝ, |waveMomentum (vorticityPrimitive ω) s u₂ q| ≤
      C_b * criticalExcess (vorticityPrimitive ω) s *
        Real.sqrt (criticalExcess (vorticityPrimitive ω) s))
    (hEv₁_int : (∫ q : ℝ, expWeight (cg / 4) q *
      waveTransverseEnergy (vorticityPrimitive ω) s u₁ q) ≤
      C_b * criticalExcess (vorticityPrimitive ω) s ^ 4)
    (hAd_int : (∫ q : ℝ, expWeight (cg / 4) q *
      (waveAmp (vorticityPrimitive ω) s u₂ q - waveAmp (vorticityPrimitive ω) s u₁ q) ^ 2) ≤
      (4 / (cg / 4)) *
        (waveAmp (vorticityPrimitive ω) s u₂ 0 - waveAmp (vorticityPrimitive ω) s u₁ 0) ^ 2)
    (hPd_int : (∫ q : ℝ, expWeight (cg / 4) q *
      (waveMomentum (vorticityPrimitive ω) s u₂ q -
        waveMomentum (vorticityPrimitive ω) s u₁ q) ^ 2) ≤
      C_d * criticalExcess (vorticityPrimitive ω) s ^ 2 *
        (waveAmp (vorticityPrimitive ω) s u₂ 0 - waveAmp (vorticityPrimitive ω) s u₁ 0) ^ 2)
    (hEAd_int : (∫ q : ℝ, expWeight (cg / 4) q *
      (waveAmpError (vorticityPrimitive ω) s u₂ q -
        waveAmpError (vorticityPrimitive ω) s u₁ q) ^ 2) ≤
      C_d * criticalExcess (vorticityPrimitive ω) s ^ 2 *
        (waveAmp (vorticityPrimitive ω) s u₂ 0 - waveAmp (vorticityPrimitive ω) s u₁ 0) ^ 2)
    (hEPd_int : (∫ q : ℝ, expWeight (cg / 4) q *
      (waveMomError (vorticityPrimitive ω) s u₂ q -
        waveMomError (vorticityPrimitive ω) s u₁ q) ^ 2) ≤
      C_d * criticalExcess (vorticityPrimitive ω) s ^ 2 *
        (waveAmp (vorticityPrimitive ω) s u₂ 0 - waveAmp (vorticityPrimitive ω) s u₁ 0) ^ 2)
    (hEA₂_bdd : ∃ M : ℝ, ∀ q : ℝ, |waveAmpError (vorticityPrimitive ω) s u₂ q| ≤ M)
    (hEP₂_bdd : ∃ M : ℝ, ∀ q : ℝ, |waveMomError (vorticityPrimitive ω) s u₂ q| ≤ M) :
    let Ω := vorticityPrimitive ω
    let ν := cg / 4
    let m₀ := criticalModeNorm Ω s
    let μ := criticalExcess Ω s
    let β := criticalCubicCoeff Ω s
    let A₁ := waveAmp Ω s u₁
    let A₂ := waveAmp Ω s u₂
    let P₁ := waveMomentum Ω s u₁
    let P₂ := waveMomentum Ω s u₂
    let EA₁ := waveAmpError Ω s u₁
    let EA₂ := waveAmpError Ω s u₂
    let EP₁ := waveMomError Ω s u₁
    let EP₂ := waveMomError Ω s u₂
    let fd' : ℝ → ℝ := fun q ↦
      2 * m₀⁻¹ * (P₂ q * (EP₂ q - EP₁ q) + (P₂ q - P₁ q) * EP₁ q) +
      m₀⁻¹ * ((-2 * μ * A₂ q + 3 * β * A₂ q ^ 2) * (EA₂ q - EA₁ q) +
        (-2 * μ + 3 * β * (A₂ q + A₁ q)) * (A₂ q - A₁ q) * EA₁ q)
    let K₁ : ℝ := m0Min⁻¹ *
      (2 * C_b * Real.sqrt (ν⁻¹ * C_d) +
        2 * C_EP * ((1 + B_A + Real.sqrt C₀) * Real.sqrt (C_d * C_b) +
          (B_A ^ 3 + C_b ^ 2) * Real.sqrt (ν⁻¹ * C_d)) +
        (2 * B_A + 24 * MH ^ 5 * B_A ^ 2) * Real.sqrt (ν⁻¹ * C_d) +
        (2 + 48 * MH ^ 5 * B_A) * C_EA *
          (B_A * C_b * (2 / ν) + (B_A + C_b + Real.sqrt C₀) * (2 * Real.sqrt (ν⁻¹ * C_b))))
    (∫ q : ℝ, expWeight ν q * |fd' q|) ≤
      K₁ * μ ^ 2 * Real.sqrt μ * |A₂ 0 - A₁ 0| := by
  intro Ω ν m₀ μ β A₁ A₂ P₁ P₂ EA₁ EA₂ EP₁ EP₂ fd' K₁
  have hν : 0 < ν := by dsimp only [ν]; linarith only [hcg]
  have hMH_pos : 0 < MH := hmH.trans_le hMH
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hβ_b := criticalCubicCoeff_bounds hΩ hs hmH hI_lo hI_hi hHp_b
  have hβ_pos : 0 < β := lt_of_lt_of_le (pow_pos hmH 5) hβ_b.1
  have hm0_pos : 0 < m₀ := lt_of_lt_of_le hm0Min hm0_lo
  have hm0_inv : m₀⁻¹ ≤ m0Min⁻¹ := inv_anti₀ hm0Min hm0_lo
  have hsqμ_le1 : Real.sqrt μ ≤ 1 := (Real.sqrt_le_sqrt hμ_le1).trans_eq Real.sqrt_one
  have hμ_le_sq : μ ≤ Real.sqrt μ := by
    have := mul_le_mul_of_nonneg_left hsqμ_le1 (Real.sqrt_nonneg μ)
    rwa [Real.mul_self_sqrt hμ_pos.le, mul_one] at this
  have hμ3_le : μ ^ 3 ≤ μ ^ 2 * Real.sqrt μ := by
    have := mul_le_mul_of_nonneg_left hμ_le_sq (sq_nonneg μ)
    linarith only [this, show μ ^ 2 * μ = μ ^ 3 by ring]
  have hμ4_le : μ ^ 4 ≤ μ ^ 2 * Real.sqrt μ := by
    have h1 : μ ^ 4 ≤ μ ^ 3 := by
      have := mul_le_mul_of_nonneg_left hμ_le1 (pow_nonneg hμ_pos.le 3)
      linarith only [this, show μ ^ 3 * μ = μ ^ 4 by ring]
    exact h1.trans hμ3_le
  have hμ72_le : μ ^ 3 * Real.sqrt μ ≤ μ ^ 2 * Real.sqrt μ := by
    have := mul_le_mul_of_nonneg_right hμ_le1
      (show (0 : ℝ) ≤ μ ^ 2 * Real.sqrt μ by positivity)
    linarith only [this, show μ * (μ ^ 2 * Real.sqrt μ) = μ ^ 3 * Real.sqrt μ by ring]
  have hsd₁ := single_wave_derivs_and_cont hω hs hu₁
  have hsd₂ := single_wave_derivs_and_cont hω hs hu₂
  set Ad : ℝ → ℝ := fun q ↦ A₂ q - A₁ q
  set Pd : ℝ → ℝ := fun q ↦ P₂ q - P₁ q
  set EAd : ℝ → ℝ := fun q ↦ EA₂ q - EA₁ q
  set EPd : ℝ → ℝ := fun q ↦ EP₂ q - EP₁ q
  set Ev₁ : ℝ → ℝ := waveTransverseEnergy Ω s u₁
  have hAd_c : Continuous Ad := hsd₂.2.2.2.2.1.sub hsd₁.2.2.2.2.1
  have hPd_c : Continuous Pd := hsd₂.2.2.2.2.2.2.1.sub hsd₁.2.2.2.2.2.2.1
  have hEAd_c : Continuous EAd := hsd₂.2.2.2.2.2.2.2.1.sub hsd₁.2.2.2.2.2.2.2.1
  have hEPd_c : Continuous EPd := hsd₂.2.2.2.2.2.2.2.2.1.sub hsd₁.2.2.2.2.2.2.2.2.1
  have hEv₁_c : Continuous Ev₁ := hsd₁.2.2.2.2.2.2.2.2.2
  have hEv₁_nn : ∀ q : ℝ, 0 ≤ Ev₁ q := fun q ↦ by
    dsimp only [Ev₁]; rw [waveTransverseEnergy_apply]
    exact integral_nonneg zero_le_one fun p hp ↦ by
      have hHp : 0 < laminarDerivProfile Ω s p := hmH.trans_le (hHp_b p hp).1
      exact add_nonneg (add_nonneg (div_nonneg (sq_nonneg _) hHp.le)
        (div_nonneg (sq_nonneg _) hHp.le)) (div_nonneg (sq_nonneg _) (pow_nonneg hHp.le 3))
  have hε2 : ε ^ 2 ≤ 1 := (pow_le_pow_left₀ hε_pos.le hε_1 2).trans_eq (one_pow 2)
  have hEv₁_C0 : ∀ q : ℝ, Ev₁ q ≤ C₀ := fun q ↦
    (hEv₁_le q).trans (by have := mul_le_mul_of_nonneg_left hε2 hC₀.le; linarith only [this])
  have hEv₁_sqrt : ∀ q : ℝ, Ev₁ q ≤ Real.sqrt C₀ * Real.sqrt (Ev₁ q) := fun q ↦ by
    have := mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (hEv₁_C0 q)) (Real.sqrt_nonneg (Ev₁ q))
    rwa [Real.mul_self_sqrt (hEv₁_nn q)] at this
  have hAd_bdd : ∃ M : ℝ, ∀ q : ℝ, |Ad q| ≤ M :=
    ⟨2 * B_A * μ, fun q ↦
      (abs_sub (A₂ q) (A₁ q)).trans (by linarith only [hA₁_orb q, hA₂_orb q])⟩
  have hPd_bdd : ∃ M : ℝ, ∀ q : ℝ, |Pd q| ≤ M :=
    ⟨2 * C_b * μ * Real.sqrt μ, fun q ↦ (abs_sub (P₂ q) (P₁ q)).trans
      (by linarith only [hP₁_orb q, hP₂_orb q])⟩
  have hEA₁_pt : ∀ q : ℝ, |EA₁ q| ≤ C_EA * (B_A * C_b * (μ ^ 2 * Real.sqrt μ) +
      (B_A + C_b + Real.sqrt C₀) * Real.sqrt (Ev₁ q)) := fun q ↦ by
    have h1 : |A₁ q| * |P₁ q| ≤ B_A * C_b * (μ ^ 2 * Real.sqrt μ) := by
      have := mul_le_mul (hA₁_orb q) (hP₁_orb q) (abs_nonneg _) (by positivity)
      linarith only [this, show B_A * μ * (C_b * μ * Real.sqrt μ) =
        B_A * C_b * (μ ^ 2 * Real.sqrt μ) by ring]
    have h2 : (|A₁ q| + |P₁ q|) * Real.sqrt (Ev₁ q) ≤
        (B_A + C_b) * Real.sqrt (Ev₁ q) := by
      have hp : |P₁ q| ≤ C_b * μ := (hP₁_orb q).trans
        (by have := mul_le_mul_of_nonneg_left hsqμ_le1 (show (0 : ℝ) ≤ C_b * μ by positivity)
            linarith only [this])
      have hs1 : |A₁ q| + |P₁ q| ≤ B_A + C_b := by
        have := mul_le_mul_of_nonneg_left hμ_le1 (show (0 : ℝ) ≤ B_A + C_b by positivity)
        linarith only [hA₁_orb q, hp, this]
      exact mul_le_mul_of_nonneg_right hs1 (Real.sqrt_nonneg _)
    exact (hEA₁_b q).trans (mul_le_mul_of_nonneg_left
      (by linarith only [h1, h2, hEv₁_sqrt q]) hCEA.le)
  have hEP₁_pt : ∀ q : ℝ, |EP₁ q| ≤ C_EP *
      ((1 + B_A + Real.sqrt C₀) * Real.sqrt (Ev₁ q) +
        (B_A ^ 3 + C_b ^ 2) * μ ^ 3) := fun q ↦ by
    have h1 : (μ + |A₁ q|) * Real.sqrt (Ev₁ q) ≤ (1 + B_A) * Real.sqrt (Ev₁ q) := by
      have hμa : μ + |A₁ q| ≤ 1 + B_A := by
        have := mul_le_mul_of_nonneg_left hμ_le1 hBA.le
        linarith only [hμ_le1, hA₁_orb q, this]
      exact mul_le_mul_of_nonneg_right hμa (Real.sqrt_nonneg _)
    have h2 : |A₁ q| ^ 3 ≤ B_A ^ 3 * μ ^ 3 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hA₁_orb q) 3
      linarith only [this, show (B_A * μ) ^ 3 = B_A ^ 3 * μ ^ 3 by ring]
    have h3 : P₁ q ^ 2 ≤ C_b ^ 2 * μ ^ 3 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hP₁_orb q) 2
      rw [sq_abs] at this
      have heq : (C_b * μ * Real.sqrt μ) ^ 2 = C_b ^ 2 * μ ^ 3 := by
        calc (C_b * μ * Real.sqrt μ) ^ 2 = C_b ^ 2 * μ ^ 2 * Real.sqrt μ ^ 2 := by ring
          _ = C_b ^ 2 * μ ^ 2 * μ := by rw [Real.sq_sqrt hμ_pos.le]
          _ = C_b ^ 2 * μ ^ 3 := by ring
      linarith only [this, heq]
    exact (hEP₁_b q).trans (mul_le_mul_of_nonneg_left
      (by linarith only [h1, hEv₁_sqrt q, h2, h3]) hCEP.le)
  have hEAd_bdd : ∃ M : ℝ, ∀ q : ℝ, |EAd q| ≤ M := by
    obtain ⟨M₂, hM₂⟩ := hEA₂_bdd
    refine ⟨M₂ + C_EA * (B_A * C_b * (μ ^ 2 * Real.sqrt μ) +
      (B_A + C_b + Real.sqrt C₀) * Real.sqrt C₀), fun q ↦ ?_⟩
    have h1 := (hEA₁_pt q).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hEv₁_C0 q))
        (by positivity))) hCEA.le)
    exact (abs_sub (EA₂ q) (EA₁ q)).trans (by linarith only [hM₂ q, h1])
  have hEPd_bdd : ∃ M : ℝ, ∀ q : ℝ, |EPd q| ≤ M := by
    obtain ⟨M₂, hM₂⟩ := hEP₂_bdd
    refine ⟨M₂ + C_EP * ((1 + B_A + Real.sqrt C₀) * Real.sqrt C₀ +
      (B_A ^ 3 + C_b ^ 2) * μ ^ 3), fun q ↦ ?_⟩
    have h1 := (hEP₁_pt q).trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hEv₁_C0 q))
        (by positivity)) le_rfl) hCEP.le)
    exact (abs_sub (EP₂ q) (EP₁ q)).trans (by linarith only [hM₂ q, h1])
  -- Pointwise majorant on |fd' q|
  have hfd'_c : Continuous fd' :=
    (continuous_const.mul ((hsd₂.2.2.2.2.2.2.1.mul hEPd_c).add
      (hPd_c.mul hsd₁.2.2.2.2.2.2.2.2.1))).add
    (continuous_const.mul
      ((((continuous_const.mul hsd₂.2.2.2.2.1).add
        (continuous_const.mul (hsd₂.2.2.2.2.1.pow 2))).mul hEAd_c).add
      (((continuous_const.add
        (continuous_const.mul (hsd₂.2.2.2.2.1.add hsd₁.2.2.2.2.1))).mul hAd_c).mul
        hsd₁.2.2.2.2.2.2.2.1)))
  have hpt : ∀ q : ℝ, |fd' q| ≤ m0Min⁻¹ *
      (2 * C_b * μ * Real.sqrt μ * |EPd q| +
        2 * C_EP * (1 + B_A + Real.sqrt C₀) * (|Pd q| * Real.sqrt (Ev₁ q)) +
        2 * C_EP * (B_A ^ 3 + C_b ^ 2) * μ ^ 3 * |Pd q| +
        (2 * B_A + 24 * MH ^ 5 * B_A ^ 2) * μ ^ 2 * |EAd q| +
        (2 + 48 * MH ^ 5 * B_A) * C_EA * B_A * C_b * (μ ^ 3 * Real.sqrt μ) * |Ad q| +
        (2 + 48 * MH ^ 5 * B_A) * C_EA * (B_A + C_b + Real.sqrt C₀) * μ *
          (|Ad q| * Real.sqrt (Ev₁ q))) := fun q ↦ by
    have ht1 : |2 * m₀⁻¹ * (P₂ q * EPd q)| ≤
        m0Min⁻¹ * (2 * C_b * μ * Real.sqrt μ * |EPd q|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (inv_pos.mpr hm0_pos)]
      have h1 := mul_le_mul_of_nonneg_right (hP₂_orb q) (abs_nonneg (EPd q))
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hm0_inv (by norm_num : (0 : ℝ) ≤ 2)) h1
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      linarith only [h2]
    have ht2 : |2 * m₀⁻¹ * (Pd q * EP₁ q)| ≤ m0Min⁻¹ *
        (2 * C_EP * (1 + B_A + Real.sqrt C₀) * (|Pd q| * Real.sqrt (Ev₁ q)) +
          2 * C_EP * (B_A ^ 3 + C_b ^ 2) * μ ^ 3 * |Pd q|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (inv_pos.mpr hm0_pos)]
      have h1 := mul_le_mul_of_nonneg_left (hEP₁_pt q) (abs_nonneg (Pd q))
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hm0_inv (by norm_num : (0 : ℝ) ≤ 2)) h1
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      linarith only [h2]
    have ht3 : |m₀⁻¹ * ((-2 * μ * A₂ q + 3 * β * A₂ q ^ 2) * EAd q)| ≤
        m0Min⁻¹ * ((2 * B_A + 24 * MH ^ 5 * B_A ^ 2) * μ ^ 2 * |EAd q|) := by
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hm0_pos)]
      have hc : |-2 * μ * A₂ q + 3 * β * A₂ q ^ 2| ≤
          (2 * B_A + 24 * MH ^ 5 * B_A ^ 2) * μ ^ 2 := by
        have htri := abs_add_le (-2 * μ * A₂ q) (3 * β * A₂ q ^ 2)
        have ha : |-2 * μ * A₂ q| ≤ 2 * B_A * μ ^ 2 := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos hμ_pos]
          have := mul_le_mul_of_nonneg_left (hA₂_orb q) (show (0 : ℝ) ≤ 2 * μ by positivity)
          linarith only [this, show 2 * μ * (B_A * μ) = 2 * B_A * μ ^ 2 by ring]
        have hb : |3 * β * A₂ q ^ 2| ≤ 24 * MH ^ 5 * B_A ^ 2 * μ ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hβ_pos,
            abs_pow]
          have hsq := pow_le_pow_left₀ (abs_nonneg _) (hA₂_orb q) 2
          have hm := mul_le_mul (mul_le_mul_of_nonneg_left hβ_b.2 (by norm_num : (0 : ℝ) ≤ 3))
            hsq (sq_nonneg _) (by positivity)
          linarith only [hm, show 3 * (8 * MH ^ 5) * (B_A * μ) ^ 2 =
            24 * MH ^ 5 * B_A ^ 2 * μ ^ 2 by ring]
        linarith only [htri, ha, hb]
      have h1 := mul_le_mul_of_nonneg_right hc (abs_nonneg (EAd q))
      exact mul_le_mul hm0_inv h1 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (inv_nonneg.mpr hm0Min.le)
    have ht4 : |m₀⁻¹ * ((-2 * μ + 3 * β * (A₂ q + A₁ q)) * Ad q * EA₁ q)| ≤
        m0Min⁻¹ *
          ((2 + 48 * MH ^ 5 * B_A) * C_EA * B_A * C_b * (μ ^ 3 * Real.sqrt μ) * |Ad q| +
            (2 + 48 * MH ^ 5 * B_A) * C_EA * (B_A + C_b + Real.sqrt C₀) * μ *
              (|Ad q| * Real.sqrt (Ev₁ q))) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hm0_pos)]
      have hc : |-2 * μ + 3 * β * (A₂ q + A₁ q)| ≤ (2 + 48 * MH ^ 5 * B_A) * μ := by
        have htri := abs_add_le (-2 * μ) (3 * β * (A₂ q + A₁ q))
        have ha : |-2 * μ| = 2 * μ := by
          rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hμ_pos]
        have hb : |3 * β * (A₂ q + A₁ q)| ≤ 48 * MH ^ 5 * B_A * μ := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hβ_pos]
          have hsum : |A₂ q + A₁ q| ≤ 2 * B_A * μ :=
            (abs_add_le _ _).trans (by linarith only [hA₁_orb q, hA₂_orb q])
          have hm := mul_le_mul (mul_le_mul_of_nonneg_left hβ_b.2 (by norm_num : (0 : ℝ) ≤ 3))
            hsum (abs_nonneg _) (by positivity)
          linarith only [hm, show 3 * (8 * MH ^ 5) * (2 * B_A * μ) =
            48 * MH ^ 5 * B_A * μ by ring]
        linarith only [htri, ha, hb]
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hc (abs_nonneg (Ad q))) (hEA₁_pt q)
        (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul hm0_inv h1 (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (abs_nonneg _)) (inv_nonneg.mpr hm0Min.le)
      linarith only [h2]
    have hsplit : fd' q = 2 * m₀⁻¹ * (P₂ q * EPd q) + 2 * m₀⁻¹ * (Pd q * EP₁ q) +
        m₀⁻¹ * ((-2 * μ * A₂ q + 3 * β * A₂ q ^ 2) * EAd q) +
        m₀⁻¹ * ((-2 * μ + 3 * β * (A₂ q + A₁ q)) * Ad q * EA₁ q) := by
      dsimp only [fd', Ad, Pd, EAd, EPd]; ring
    rw [hsplit]
    have h1 := abs_add_le (2 * m₀⁻¹ * (P₂ q * EPd q) + 2 * m₀⁻¹ * (Pd q * EP₁ q) +
      m₀⁻¹ * ((-2 * μ * A₂ q + 3 * β * A₂ q ^ 2) * EAd q))
      (m₀⁻¹ * ((-2 * μ + 3 * β * (A₂ q + A₁ q)) * Ad q * EA₁ q))
    have h2 := abs_add_le (2 * m₀⁻¹ * (P₂ q * EPd q) + 2 * m₀⁻¹ * (Pd q * EP₁ q))
      (m₀⁻¹ * ((-2 * μ * A₂ q + 3 * β * A₂ q ^ 2) * EAd q))
    have h3 := abs_add_le (2 * m₀⁻¹ * (P₂ q * EPd q)) (2 * m₀⁻¹ * (Pd q * EP₁ q))
    linarith only [h1, h2, h3, ht1, ht2, ht3, ht4]
  -- Integrability of each piece
  have i_EPd : Integrable (fun q : ℝ ↦ expWeight ν q * |EPd q|) := by
    obtain ⟨M, hM⟩ := hEPd_bdd
    simpa only [sub_zero] using integrable_expWeight_shift_mul hν 0 hEPd_c.abs
      ⟨M, fun q ↦ by rw [abs_abs]; exact hM q⟩
  have i_PdEv : Integrable (fun q : ℝ ↦ expWeight ν q * (|Pd q| * Real.sqrt (Ev₁ q))) := by
    obtain ⟨M, hM⟩ := hPd_bdd
    simpa only [sub_zero, Pi.mul_apply, Function.comp_apply] using
      integrable_expWeight_shift_mul hν 0
      (hPd_c.abs.mul (Real.continuous_sqrt.comp hEv₁_c))
      ⟨M * Real.sqrt C₀, fun q ↦ by
        simp only [Pi.mul_apply, Function.comp_apply]
        rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))]
        exact mul_le_mul (hM q) (Real.sqrt_le_sqrt (hEv₁_C0 q))
          (Real.sqrt_nonneg _) (by linarith only [abs_nonneg (Pd q), hM q])⟩
  have i_Pd : Integrable (fun q : ℝ ↦ expWeight ν q * |Pd q|) := by
    obtain ⟨M, hM⟩ := hPd_bdd
    simpa only [sub_zero] using integrable_expWeight_shift_mul hν 0 hPd_c.abs
      ⟨M, fun q ↦ by rw [abs_abs]; exact hM q⟩
  have i_EAd : Integrable (fun q : ℝ ↦ expWeight ν q * |EAd q|) := by
    obtain ⟨M, hM⟩ := hEAd_bdd
    simpa only [sub_zero] using integrable_expWeight_shift_mul hν 0 hEAd_c.abs
      ⟨M, fun q ↦ by rw [abs_abs]; exact hM q⟩
  have i_Ad : Integrable (fun q : ℝ ↦ expWeight ν q * |Ad q|) := by
    obtain ⟨M, hM⟩ := hAd_bdd
    simpa only [sub_zero] using integrable_expWeight_shift_mul hν 0 hAd_c.abs
      ⟨M, fun q ↦ by rw [abs_abs]; exact hM q⟩
  have i_AdEv : Integrable (fun q : ℝ ↦ expWeight ν q * (|Ad q| * Real.sqrt (Ev₁ q))) := by
    obtain ⟨M, hM⟩ := hAd_bdd
    simpa only [sub_zero, Pi.mul_apply, Function.comp_apply] using
      integrable_expWeight_shift_mul hν 0
      (hAd_c.abs.mul (Real.continuous_sqrt.comp hEv₁_c))
      ⟨M * Real.sqrt C₀, fun q ↦ by
        simp only [Pi.mul_apply, Function.comp_apply]
        rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))]
        exact mul_le_mul (hM q) (Real.sqrt_le_sqrt (hEv₁_C0 q))
          (Real.sqrt_nonneg _) (by linarith only [abs_nonneg (Ad q), hM q])⟩
  have hfd'_bdd : ∃ M : ℝ, ∀ q : ℝ, |fd' q| ≤ M := by
    obtain ⟨M1, hM1⟩ := hEPd_bdd
    obtain ⟨M2, hM2⟩ := hPd_bdd
    obtain ⟨M3, hM3⟩ := hEAd_bdd
    obtain ⟨M4, hM4⟩ := hAd_bdd
    have hM1_nn : 0 ≤ M1 := (abs_nonneg _).trans (hM1 0)
    have hM2_nn : 0 ≤ M2 := (abs_nonneg _).trans (hM2 0)
    have hM3_nn : 0 ≤ M3 := (abs_nonneg _).trans (hM3 0)
    have hM4_nn : 0 ≤ M4 := (abs_nonneg _).trans (hM4 0)
    refine ⟨m0Min⁻¹ *
      (2 * C_b * μ * Real.sqrt μ * M1 +
        2 * C_EP * (1 + B_A + Real.sqrt C₀) * (M2 * Real.sqrt C₀) +
        2 * C_EP * (B_A ^ 3 + C_b ^ 2) * μ ^ 3 * M2 +
        (2 * B_A + 24 * MH ^ 5 * B_A ^ 2) * μ ^ 2 * M3 +
        (2 + 48 * MH ^ 5 * B_A) * C_EA * B_A * C_b * (μ ^ 3 * Real.sqrt μ) * M4 +
        (2 + 48 * MH ^ 5 * B_A) * C_EA * (B_A + C_b + Real.sqrt C₀) * μ *
          (M4 * Real.sqrt C₀)), fun q ↦ (hpt q).trans (mul_le_mul_of_nonneg_left ?_
        (inv_nonneg.mpr hm0Min.le))⟩
    have s1 := mul_le_mul_of_nonneg_left (hM1 q) (show (0 : ℝ) ≤ 2 * C_b * μ * Real.sqrt μ by
      positivity)
    have s2 := mul_le_mul_of_nonneg_left (mul_le_mul (hM2 q) (Real.sqrt_le_sqrt (hEv₁_C0 q))
      (Real.sqrt_nonneg _) hM2_nn) (show (0 : ℝ) ≤ 2 * C_EP * (1 + B_A + Real.sqrt C₀) by
      positivity)
    have s3 := mul_le_mul_of_nonneg_left (hM2 q)
      (show (0 : ℝ) ≤ 2 * C_EP * (B_A ^ 3 + C_b ^ 2) * μ ^ 3 by positivity)
    have s4 := mul_le_mul_of_nonneg_left (hM3 q)
      (show (0 : ℝ) ≤ (2 * B_A + 24 * MH ^ 5 * B_A ^ 2) * μ ^ 2 by positivity)
    have s5 := mul_le_mul_of_nonneg_left (hM4 q)
      (show (0 : ℝ) ≤ (2 + 48 * MH ^ 5 * B_A) * C_EA * B_A * C_b * (μ ^ 3 * Real.sqrt μ) by
        positivity)
    have s6 := mul_le_mul_of_nonneg_left (mul_le_mul (hM4 q) (Real.sqrt_le_sqrt (hEv₁_C0 q))
      (Real.sqrt_nonneg _) hM4_nn)
      (show (0 : ℝ) ≤ (2 + 48 * MH ^ 5 * B_A) * C_EA * (B_A + C_b + Real.sqrt C₀) * μ by
        positivity)
    linarith only [s1, s2, s3, s4, s5, s6]
  have i_fd' : Integrable (fun q : ℝ ↦ expWeight ν q * |fd' q|) := by
    obtain ⟨M, hM⟩ := hfd'_bdd
    simpa only [sub_zero] using integrable_expWeight_shift_mul hν 0 hfd'_c.abs
      ⟨M, fun q ↦ by rw [abs_abs]; exact hM q⟩
  -- Integrate the pointwise majorant
  set c1 : ℝ := 2 * C_b * μ * Real.sqrt μ
  set c2 : ℝ := 2 * C_EP * (1 + B_A + Real.sqrt C₀)
  set c3 : ℝ := 2 * C_EP * (B_A ^ 3 + C_b ^ 2) * μ ^ 3
  set c4 : ℝ := (2 * B_A + 24 * MH ^ 5 * B_A ^ 2) * μ ^ 2
  set c5 : ℝ := (2 + 48 * MH ^ 5 * B_A) * C_EA * B_A * C_b * (μ ^ 3 * Real.sqrt μ)
  set c6 : ℝ := (2 + 48 * MH ^ 5 * B_A) * C_EA * (B_A + C_b + Real.sqrt C₀) * μ
  have i_maj : Integrable (fun q : ℝ ↦ m0Min⁻¹ *
      (c1 * (expWeight ν q * |EPd q|) +
        c2 * (expWeight ν q * (|Pd q| * Real.sqrt (Ev₁ q))) +
        c3 * (expWeight ν q * |Pd q|) +
        c4 * (expWeight ν q * |EAd q|) +
        c5 * (expWeight ν q * |Ad q|) +
        c6 * (expWeight ν q * (|Ad q| * Real.sqrt (Ev₁ q))))) :=
    (((((i_EPd.const_mul c1).add (i_PdEv.const_mul c2)).add
      (i_Pd.const_mul c3)).add (i_EAd.const_mul c4)).add
      (i_Ad.const_mul c5)).add (i_AdEv.const_mul c6) |>.const_mul m0Min⁻¹
  have hmono : (∫ q : ℝ, expWeight ν q * |fd' q|) ≤
      m0Min⁻¹ * (c1 * (∫ q : ℝ, expWeight ν q * |EPd q|) +
        c2 * (∫ q : ℝ, expWeight ν q * (|Pd q| * Real.sqrt (Ev₁ q))) +
        c3 * (∫ q : ℝ, expWeight ν q * |Pd q|) +
        c4 * (∫ q : ℝ, expWeight ν q * |EAd q|) +
        c5 * (∫ q : ℝ, expWeight ν q * |Ad q|) +
        c6 * (∫ q : ℝ, expWeight ν q * (|Ad q| * Real.sqrt (Ev₁ q)))) := by
    have h1 := integral_mono i_fd' i_maj fun q ↦ by
      have hm := mul_le_mul_of_nonneg_left (hpt q) (expWeight_nonneg ν q)
      linarith only [hm]
    have h12 : Integrable (fun q : ℝ ↦ c1 * (expWeight ν q * |EPd q|) +
        c2 * (expWeight ν q * (|Pd q| * Real.sqrt (Ev₁ q)))) :=
      (i_EPd.const_mul c1).add (i_PdEv.const_mul c2)
    have h13 : Integrable (fun q : ℝ ↦ c1 * (expWeight ν q * |EPd q|) +
        c2 * (expWeight ν q * (|Pd q| * Real.sqrt (Ev₁ q))) +
        c3 * (expWeight ν q * |Pd q|)) := h12.add (i_Pd.const_mul c3)
    have h14 : Integrable (fun q : ℝ ↦ c1 * (expWeight ν q * |EPd q|) +
        c2 * (expWeight ν q * (|Pd q| * Real.sqrt (Ev₁ q))) +
        c3 * (expWeight ν q * |Pd q|) +
        c4 * (expWeight ν q * |EAd q|)) := h13.add (i_EAd.const_mul c4)
    have h15 : Integrable (fun q : ℝ ↦ c1 * (expWeight ν q * |EPd q|) +
        c2 * (expWeight ν q * (|Pd q| * Real.sqrt (Ev₁ q))) +
        c3 * (expWeight ν q * |Pd q|) +
        c4 * (expWeight ν q * |EAd q|) +
        c5 * (expWeight ν q * |Ad q|)) := h14.add (i_Ad.const_mul c5)
    rw [MeasureTheory.integral_const_mul, integral_add h15 (i_AdEv.const_mul c6),
      integral_add h14 (i_Ad.const_mul c5), integral_add h13 (i_EAd.const_mul c4),
      integral_add h12 (i_Pd.const_mul c3),
      integral_add (i_EPd.const_mul c1) (i_PdEv.const_mul c2),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at h1
    exact h1
  -- Bound each of the 6 integrals via Cauchy--Schwarz and contraction
  have hAd0_sq : Real.sqrt ((4 / ν) * Ad 0 ^ 2) = 2 * Real.sqrt ν⁻¹ * |Ad 0| := by
    have heq : (4 / ν) * Ad 0 ^ 2 = (2 * Real.sqrt ν⁻¹) ^ 2 * Ad 0 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hν.le)]; ring
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_sq_eq_abs]
  have hCd_sq : Real.sqrt (C_d * μ ^ 2 * Ad 0 ^ 2) = Real.sqrt C_d * μ * |Ad 0| := by
    have heq : C_d * μ ^ 2 * Ad 0 ^ 2 = C_d * (μ * |Ad 0|) ^ 2 := by
      rw [mul_pow, sq_abs]; ring
    rw [heq, Real.sqrt_mul hCd.le, Real.sqrt_sq (by positivity)]; ring
  have hEv1_sq : Real.sqrt (C_b * μ ^ 4) = Real.sqrt C_b * μ ^ 2 := by
    have heq : C_b * μ ^ 4 = C_b * (μ ^ 2) ^ 2 := by ring
    rw [heq, Real.sqrt_mul hCb.le, Real.sqrt_sq (sq_nonneg μ)]
  have hL1_Ad : (∫ q : ℝ, expWeight ν q * |Ad q|) ≤ (2 / ν) * |Ad 0| := by
    have h1 := (expWeight_L1_le_sqrt hν hAd_c hAd_bdd).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hAd_int) (Real.sqrt_nonneg _))
    rw [hAd0_sq] at h1
    have h2 : Real.sqrt ν⁻¹ * (2 * Real.sqrt ν⁻¹ * |Ad 0|) = (2 / ν) * |Ad 0| := by
      calc Real.sqrt ν⁻¹ * (2 * Real.sqrt ν⁻¹ * |Ad 0|)
          = 2 * (Real.sqrt ν⁻¹ * Real.sqrt ν⁻¹) * |Ad 0| := by ring
        _ = 2 * ν⁻¹ * |Ad 0| := by rw [Real.mul_self_sqrt (inv_nonneg.mpr hν.le)]
        _ = (2 / ν) * |Ad 0| := by ring
    linarith only [h1, h2]
  have hL1_Pd : (∫ q : ℝ, expWeight ν q * |Pd q|) ≤
      Real.sqrt (ν⁻¹ * C_d) * μ * |Ad 0| := by
    have h1 := (expWeight_L1_le_sqrt hν hPd_c hPd_bdd).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hPd_int) (Real.sqrt_nonneg _))
    rw [hCd_sq] at h1; rw [Real.sqrt_mul (inv_nonneg.mpr hν.le)]
    linarith only [h1]
  have hL1_EAd : (∫ q : ℝ, expWeight ν q * |EAd q|) ≤
      Real.sqrt (ν⁻¹ * C_d) * μ * |Ad 0| := by
    have h1 := (expWeight_L1_le_sqrt hν hEAd_c hEAd_bdd).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hEAd_int) (Real.sqrt_nonneg _))
    rw [hCd_sq] at h1; rw [Real.sqrt_mul (inv_nonneg.mpr hν.le)]
    linarith only [h1]
  have hL1_EPd : (∫ q : ℝ, expWeight ν q * |EPd q|) ≤
      Real.sqrt (ν⁻¹ * C_d) * μ * |Ad 0| := by
    have h1 := (expWeight_L1_le_sqrt hν hEPd_c hEPd_bdd).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hEPd_int) (Real.sqrt_nonneg _))
    rw [hCd_sq] at h1; rw [Real.sqrt_mul (inv_nonneg.mpr hν.le)]
    linarith only [h1]
  have hL1_PdEv : (∫ q : ℝ, expWeight ν q * (|Pd q| * Real.sqrt (Ev₁ q))) ≤
      Real.sqrt (C_d * C_b) * μ ^ 3 * |Ad 0| := by
    have h1 := (expWeight_abs_mul_sqrt_le hν hPd_c hEv₁_c hEv₁_nn hPd_bdd
        ⟨C₀, hEv₁_C0⟩).trans
      (mul_le_mul (Real.sqrt_le_sqrt hPd_int) (Real.sqrt_le_sqrt hEv₁_int)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [hCd_sq, hEv1_sq] at h1; rw [Real.sqrt_mul hCd.le]
    linarith only [h1]
  have hL1_AdEv : (∫ q : ℝ, expWeight ν q * (|Ad q| * Real.sqrt (Ev₁ q))) ≤
      2 * Real.sqrt (ν⁻¹ * C_b) * μ ^ 2 * |Ad 0| := by
    have h1 := (expWeight_abs_mul_sqrt_le hν hAd_c hEv₁_c hEv₁_nn hAd_bdd
        ⟨C₀, hEv₁_C0⟩).trans
      (mul_le_mul (Real.sqrt_le_sqrt hAd_int) (Real.sqrt_le_sqrt hEv₁_int)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [hAd0_sq, hEv1_sq] at h1; rw [Real.sqrt_mul (inv_nonneg.mpr hν.le)]
    linarith only [h1]
  -- Combine all 6 bounds
  have b1 : c1 * (∫ q : ℝ, expWeight ν q * |EPd q|) ≤
      (2 * C_b * Real.sqrt (ν⁻¹ * C_d)) * (μ ^ 2 * Real.sqrt μ * |Ad 0|) := by
    have := mul_le_mul_of_nonneg_left hL1_EPd (show (0 : ℝ) ≤ c1 by dsimp only [c1]; positivity)
    dsimp only [c1] at this; linarith only [this]
  have b2 : c2 * (∫ q : ℝ, expWeight ν q * (|Pd q| * Real.sqrt (Ev₁ q))) ≤
      (2 * C_EP * (1 + B_A + Real.sqrt C₀) * Real.sqrt (C_d * C_b)) *
        (μ ^ 2 * Real.sqrt μ * |Ad 0|) := by
    have h1 := mul_le_mul_of_nonneg_left hL1_PdEv
      (show (0 : ℝ) ≤ c2 by dsimp only [c2]; positivity)
    have h2 := mul_le_mul_of_nonneg_right hμ3_le
      (show (0 : ℝ) ≤ c2 * Real.sqrt (C_d * C_b) * |Ad 0| by dsimp only [c2]; positivity)
    dsimp only [c2] at h1 h2; linarith only [h1, h2]
  have b3 : c3 * (∫ q : ℝ, expWeight ν q * |Pd q|) ≤
      (2 * C_EP * (B_A ^ 3 + C_b ^ 2) * Real.sqrt (ν⁻¹ * C_d)) *
        (μ ^ 2 * Real.sqrt μ * |Ad 0|) := by
    have h1 := mul_le_mul_of_nonneg_left hL1_Pd
      (show (0 : ℝ) ≤ c3 by dsimp only [c3]; positivity)
    have h2 := mul_le_mul_of_nonneg_right hμ4_le
      (show (0 : ℝ) ≤ 2 * C_EP * (B_A ^ 3 + C_b ^ 2) * Real.sqrt (ν⁻¹ * C_d) * |Ad 0| by
        positivity)
    dsimp only [c3] at h1; linarith only [h1, h2]
  have b4 : c4 * (∫ q : ℝ, expWeight ν q * |EAd q|) ≤
      ((2 * B_A + 24 * MH ^ 5 * B_A ^ 2) * Real.sqrt (ν⁻¹ * C_d)) *
        (μ ^ 2 * Real.sqrt μ * |Ad 0|) := by
    have h1 := mul_le_mul_of_nonneg_left hL1_EAd
      (show (0 : ℝ) ≤ c4 by dsimp only [c4]; positivity)
    have h2 := mul_le_mul_of_nonneg_right hμ3_le
      (show (0 : ℝ) ≤ (2 * B_A + 24 * MH ^ 5 * B_A ^ 2) * Real.sqrt (ν⁻¹ * C_d) * |Ad 0| by
        positivity)
    dsimp only [c4] at h1; linarith only [h1, h2]
  have b5 : c5 * (∫ q : ℝ, expWeight ν q * |Ad q|) ≤
      ((2 + 48 * MH ^ 5 * B_A) * C_EA * B_A * C_b * (2 / ν)) *
        (μ ^ 2 * Real.sqrt μ * |Ad 0|) := by
    have h1 := mul_le_mul_of_nonneg_left hL1_Ad
      (show (0 : ℝ) ≤ c5 by dsimp only [c5]; positivity)
    have h2 := mul_le_mul_of_nonneg_right hμ72_le
      (show (0 : ℝ) ≤ (2 + 48 * MH ^ 5 * B_A) * C_EA * B_A * C_b * (2 / ν) * |Ad 0| by
        positivity)
    dsimp only [c5] at h1; linarith only [h1, h2]
  have b6 : c6 * (∫ q : ℝ, expWeight ν q * (|Ad q| * Real.sqrt (Ev₁ q))) ≤
      ((2 + 48 * MH ^ 5 * B_A) * C_EA * (B_A + C_b + Real.sqrt C₀) *
        (2 * Real.sqrt (ν⁻¹ * C_b))) * (μ ^ 2 * Real.sqrt μ * |Ad 0|) := by
    have h1 := mul_le_mul_of_nonneg_left hL1_AdEv
      (show (0 : ℝ) ≤ c6 by dsimp only [c6]; positivity)
    have h2 := mul_le_mul_of_nonneg_right hμ3_le
      (show (0 : ℝ) ≤ (2 + 48 * MH ^ 5 * B_A) * C_EA * (B_A + C_b + Real.sqrt C₀) *
        (2 * Real.sqrt (ν⁻¹ * C_b)) * |Ad 0| by positivity)
    dsimp only [c6] at h1; linarith only [h1, h2]
  have hsum := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add b1 b2) b3) b4) b5) b6)
    (inv_nonneg.mpr hm0Min.le)
  have hfin := hmono.trans hsum
  dsimp only [K₁, Ad] at hfin ⊢
  linarith only [hfin]

/-- Weighted $L^1$ estimate on the reduced flow-force difference $f_d = f_2 - f_1$ from
`WaterWave.diff_flowForce_slice_bound` and `WaterWave.critical_diff_contraction`. -/
theorem diff_flowForce_L1 {mH MH cg B_A C_b C_d C_ff C₀ γ s ε : ℝ}
    {ω : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hmH : 0 < mH) (hcg : 0 < cg)
    (hCb : 0 < C_b) (hCd : 0 < C_d) (hCff : 0 < C_ff) (hC₀ : 0 < C₀)
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hHp_b : ∀ p ∈ Icc (0 : ℝ) 1,
      mH ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
        laminarDerivProfile (vorticityPrimitive ω) s p ≤ MH)
    (hμ_pos : 0 < criticalExcess (vorticityPrimitive ω) s)
    (hμ_le1 : criticalExcess (vorticityPrimitive ω) s ≤ 1)
    (hε_pos : 0 < ε) (hε_1 : ε ≤ 1)
    (hu₁ : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₁)
    (hu₂ : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₂)
    (hEv₁_le : ∀ q : ℝ,
      waveTransverseEnergy (vorticityPrimitive ω) s u₁ q ≤ C₀ * ε ^ 2)
    (hEv₂_le : ∀ q : ℝ,
      waveTransverseEnergy (vorticityPrimitive ω) s u₂ q ≤ C₀ * ε ^ 2)
    (hA₁_orb : ∀ q : ℝ, |waveAmp (vorticityPrimitive ω) s u₁ q| ≤
      B_A * criticalExcess (vorticityPrimitive ω) s)
    (hA₂_orb : ∀ q : ℝ, |waveAmp (vorticityPrimitive ω) s u₂ q| ≤
      B_A * criticalExcess (vorticityPrimitive ω) s)
    (hP₁_orb : ∀ q : ℝ, |waveMomentum (vorticityPrimitive ω) s u₁ q| ≤
      C_b * criticalExcess (vorticityPrimitive ω) s *
        Real.sqrt (criticalExcess (vorticityPrimitive ω) s))
    (hP₂_orb : ∀ q : ℝ, |waveMomentum (vorticityPrimitive ω) s u₂ q| ≤
      C_b * criticalExcess (vorticityPrimitive ω) s *
        Real.sqrt (criticalExcess (vorticityPrimitive ω) s))
    (hEAd_bdd : ∃ M : ℝ, ∀ q : ℝ, |waveAmpError (vorticityPrimitive ω) s u₂ q -
      waveAmpError (vorticityPrimitive ω) s u₁ q| ≤ M)
    (hAqd_bdd : ∃ M : ℝ, ∀ q : ℝ,
      |centerAmp (vorticityPrimitive ω) s (stripDerivQ u₂) q -
        centerAmp (vorticityPrimitive ω) s (stripDerivQ u₁) q| ≤ M)
    (hEv₁_int : (∫ q : ℝ, expWeight (cg / 4) q *
      waveTransverseEnergy (vorticityPrimitive ω) s u₁ q) ≤
      C_b * criticalExcess (vorticityPrimitive ω) s ^ 4)
    (hEv₂_int : (∫ q : ℝ, expWeight (cg / 4) q *
      waveTransverseEnergy (vorticityPrimitive ω) s u₂ q) ≤
      C_b * criticalExcess (vorticityPrimitive ω) s ^ 4)
    (hAd_int : (∫ q : ℝ, expWeight (cg / 4) q *
      (waveAmp (vorticityPrimitive ω) s u₂ q - waveAmp (vorticityPrimitive ω) s u₁ q) ^ 2) ≤
      (4 / (cg / 4)) *
        (waveAmp (vorticityPrimitive ω) s u₂ 0 - waveAmp (vorticityPrimitive ω) s u₁ 0) ^ 2)
    (hPd_int : (∫ q : ℝ, expWeight (cg / 4) q *
      (waveMomentum (vorticityPrimitive ω) s u₂ q -
        waveMomentum (vorticityPrimitive ω) s u₁ q) ^ 2) ≤
      C_d * criticalExcess (vorticityPrimitive ω) s ^ 2 *
        (waveAmp (vorticityPrimitive ω) s u₂ 0 - waveAmp (vorticityPrimitive ω) s u₁ 0) ^ 2)
    (hEvd_int : (∫ q : ℝ, expWeight (cg / 4) q *
      waveDiffTransverseEnergy (vorticityPrimitive ω) s u₁ u₂ q) ≤
      C_d * criticalExcess (vorticityPrimitive ω) s ^ 2 *
        (waveAmp (vorticityPrimitive ω) s u₂ 0 - waveAmp (vorticityPrimitive ω) s u₁ 0) ^ 2)
    (hEAd_int : (∫ q : ℝ, expWeight (cg / 4) q *
      (waveAmpError (vorticityPrimitive ω) s u₂ q -
        waveAmpError (vorticityPrimitive ω) s u₁ q) ^ 2) ≤
      C_d * criticalExcess (vorticityPrimitive ω) s ^ 2 *
        (waveAmp (vorticityPrimitive ω) s u₂ 0 - waveAmp (vorticityPrimitive ω) s u₁ 0) ^ 2)
    (hAqd_int : (∫ q : ℝ, expWeight (cg / 4) q *
      (centerAmp (vorticityPrimitive ω) s (stripDerivQ u₂) q -
        centerAmp (vorticityPrimitive ω) s (stripDerivQ u₁) q) ^ 2) ≤
      C_d * criticalExcess (vorticityPrimitive ω) s ^ 2 *
        (waveAmp (vorticityPrimitive ω) s u₂ 0 - waveAmp (vorticityPrimitive ω) s u₁ 0) ^ 2)
    (hJ_int : (∫ q : ℝ, expWeight (cg / 4) q *
      (waveTransverseEnergy (vorticityPrimitive ω) s u₁ q +
        waveTransverseEnergy (vorticityPrimitive ω) s u₂ q) *
      ((waveAmp (vorticityPrimitive ω) s u₂ q - waveAmp (vorticityPrimitive ω) s u₁ q) ^ 2 +
        (waveMomentum (vorticityPrimitive ω) s u₂ q -
          waveMomentum (vorticityPrimitive ω) s u₁ q) ^ 2)) ≤
      C_d * criticalExcess (vorticityPrimitive ω) s ^ 4 *
        (waveAmp (vorticityPrimitive ω) s u₂ 0 - waveAmp (vorticityPrimitive ω) s u₁ 0) ^ 2)
    (hslice : ∀ q : ℝ,
      let Ω := vorticityPrimitive ω
      let μ := criticalExcess Ω s
      let β := criticalCubicCoeff Ω s
      let m₀ := criticalModeNorm Ω s
      let Ad := waveAmp Ω s u₂ q - waveAmp Ω s u₁ q
      let Pd := waveMomentum Ω s u₂ q - waveMomentum Ω s u₁ q
      let EAd := waveAmpError Ω s u₂ q - waveAmpError Ω s u₁ q
      let Aqd := centerAmp Ω s (stripDerivQ u₂) q - centerAmp Ω s (stripDerivQ u₁) q
      let Ev₁ := waveTransverseEnergy Ω s u₁ q
      let Ev₂ := waveTransverseEnergy Ω s u₂ q
      let Evd := waveDiffTransverseEnergy Ω s u₁ u₂ q
      |(m₀⁻¹ * waveMomentum Ω s u₂ q ^ 2 - μ * waveAmp Ω s u₂ q ^ 2 +
          β * waveAmp Ω s u₂ q ^ 3) -
        (m₀⁻¹ * waveMomentum Ω s u₁ q ^ 2 - μ * waveAmp Ω s u₁ q ^ 2 +
          β * waveAmp Ω s u₁ q ^ 3)| ≤
        C_ff * (μ ^ 3 * |Ad| +
          μ * (|Ad| + |Pd|) * (Real.sqrt Ev₁ + Real.sqrt Ev₂) +
          (|Ad| + |Pd|) * (Ev₁ + Ev₂) +
          μ * Real.sqrt μ * (|Pd| + |EAd| + |Aqd| + Real.sqrt Evd) +
          (|EAd| + |Aqd| + Real.sqrt Evd) * (Real.sqrt Ev₁ + Real.sqrt Ev₂))) :
    let Ω := vorticityPrimitive ω
    let ν := cg / 4
    let μ := criticalExcess Ω s
    let β := criticalCubicCoeff Ω s
    let m₀ := criticalModeNorm Ω s
    let fd : ℝ → ℝ := fun q ↦
      (m₀⁻¹ * waveMomentum Ω s u₂ q ^ 2 - μ * waveAmp Ω s u₂ q ^ 2 +
        β * waveAmp Ω s u₂ q ^ 3) -
      (m₀⁻¹ * waveMomentum Ω s u₁ q ^ 2 - μ * waveAmp Ω s u₁ q ^ 2 +
        β * waveAmp Ω s u₁ q ^ 3)
    let K₂ : ℝ := C_ff * (2 / ν + 4 * Real.sqrt (ν⁻¹ * C_b) +
      10 * Real.sqrt (C_d * C_b) + 4 * Real.sqrt (ν⁻¹ * C_d))
    (∫ q : ℝ, expWeight ν q * |fd q|) ≤
      K₂ * μ ^ 2 * Real.sqrt μ * |waveAmp Ω s u₂ 0 - waveAmp Ω s u₁ 0| := by
  intro Ω ν μ β m₀ fd K₂
  have hν : 0 < ν := by dsimp only [ν]; linarith only [hcg]
  have hsqμ_le1 : Real.sqrt μ ≤ 1 := (Real.sqrt_le_sqrt hμ_le1).trans_eq Real.sqrt_one
  have hμ_le_sq : μ ≤ Real.sqrt μ := by
    have := mul_le_mul_of_nonneg_left hsqμ_le1 (Real.sqrt_nonneg μ)
    rwa [Real.mul_self_sqrt hμ_pos.le, mul_one] at this
  have hμ3_le : μ ^ 3 ≤ μ ^ 2 * Real.sqrt μ := by
    have := mul_le_mul_of_nonneg_left hμ_le_sq (sq_nonneg μ)
    linarith only [this, show μ ^ 2 * μ = μ ^ 3 by ring]
  have hμ4_le : μ ^ 4 ≤ μ ^ 2 * Real.sqrt μ := by
    have h1 : μ ^ 4 ≤ μ ^ 3 := by
      have := mul_le_mul_of_nonneg_left hμ_le1 (pow_nonneg hμ_pos.le 3)
      linarith only [this, show μ ^ 3 * μ = μ ^ 4 by ring]
    exact h1.trans hμ3_le
  have hsd₁ := single_wave_derivs_and_cont hω hs hu₁
  have hsd₂ := single_wave_derivs_and_cont hω hs hu₂
  set Ad : ℝ → ℝ := fun q ↦ waveAmp Ω s u₂ q - waveAmp Ω s u₁ q
  set Pd : ℝ → ℝ := fun q ↦ waveMomentum Ω s u₂ q - waveMomentum Ω s u₁ q
  set EAd : ℝ → ℝ := fun q ↦ waveAmpError Ω s u₂ q - waveAmpError Ω s u₁ q
  set Aqd : ℝ → ℝ := fun q ↦
    centerAmp Ω s (stripDerivQ u₂) q - centerAmp Ω s (stripDerivQ u₁) q
  set Ev₁ : ℝ → ℝ := waveTransverseEnergy Ω s u₁
  set Ev₂ : ℝ → ℝ := waveTransverseEnergy Ω s u₂
  set Evd : ℝ → ℝ := waveDiffTransverseEnergy Ω s u₁ u₂
  have hAd_c : Continuous Ad := hsd₂.2.2.2.2.1.sub hsd₁.2.2.2.2.1
  have hAqd_c : Continuous Aqd := hsd₂.2.2.2.2.2.1.sub hsd₁.2.2.2.2.2.1
  have hPd_c : Continuous Pd := hsd₂.2.2.2.2.2.2.1.sub hsd₁.2.2.2.2.2.2.1
  have hEAd_c : Continuous EAd := hsd₂.2.2.2.2.2.2.2.1.sub hsd₁.2.2.2.2.2.2.2.1
  have hEv₁_c : Continuous Ev₁ := hsd₁.2.2.2.2.2.2.2.2.2
  have hEv₂_c : Continuous Ev₂ := hsd₂.2.2.2.2.2.2.2.2.2
  have hEvd_c : Continuous Evd := (diff_strip_linear_identities hω hs hu₁ hu₂).2.2.2.2.2.2
  have hEv₁_nn : ∀ q : ℝ, 0 ≤ Ev₁ q := fun q ↦ by
    dsimp only [Ev₁]; rw [waveTransverseEnergy_apply]
    exact integral_nonneg zero_le_one fun p hp ↦ by
      have hHp : 0 < laminarDerivProfile Ω s p := hmH.trans_le (hHp_b p hp).1
      exact add_nonneg (add_nonneg (div_nonneg (sq_nonneg _) hHp.le)
        (div_nonneg (sq_nonneg _) hHp.le)) (div_nonneg (sq_nonneg _) (pow_nonneg hHp.le 3))
  have hEv₂_nn : ∀ q : ℝ, 0 ≤ Ev₂ q := fun q ↦ by
    dsimp only [Ev₂]; rw [waveTransverseEnergy_apply]
    exact integral_nonneg zero_le_one fun p hp ↦ by
      have hHp : 0 < laminarDerivProfile Ω s p := hmH.trans_le (hHp_b p hp).1
      exact add_nonneg (add_nonneg (div_nonneg (sq_nonneg _) hHp.le)
        (div_nonneg (sq_nonneg _) hHp.le)) (div_nonneg (sq_nonneg _) (pow_nonneg hHp.le 3))
  have hEvd_nn : ∀ q : ℝ, 0 ≤ Evd q := fun q ↦ by
    dsimp only [Evd]; rw [waveDiffTransverseEnergy_apply]
    exact integral_nonneg zero_le_one fun p hp ↦ by
      have hHp : 0 < laminarDerivProfile Ω s p := hmH.trans_le (hHp_b p hp).1
      exact add_nonneg (add_nonneg (div_nonneg (sq_nonneg _) hHp.le)
        (div_nonneg (sq_nonneg _) hHp.le)) (div_nonneg (sq_nonneg _) (pow_nonneg hHp.le 3))
  have hε2 : ε ^ 2 ≤ 1 := (pow_le_pow_left₀ hε_pos.le hε_1 2).trans_eq (one_pow 2)
  have hEv₁_C0 : ∀ q : ℝ, Ev₁ q ≤ C₀ := fun q ↦
    (hEv₁_le q).trans (by have := mul_le_mul_of_nonneg_left hε2 hC₀.le; linarith only [this])
  have hEv₂_C0 : ∀ q : ℝ, Ev₂ q ≤ C₀ := fun q ↦
    (hEv₂_le q).trans (by have := mul_le_mul_of_nonneg_left hε2 hC₀.le; linarith only [this])
  have hEvd_C0 : ∀ q : ℝ, Evd q ≤ 4 * C₀ := fun q ↦
    (diff_Ev_le_two_sum hω hs hu₁ hu₂ q).trans (by linarith only [hEv₁_C0 q, hEv₂_C0 q])
  have hAd_bdd : ∃ M : ℝ, ∀ q : ℝ, |Ad q| ≤ M :=
    ⟨2 * B_A * μ, fun q ↦ (abs_sub _ _).trans (by linarith only [hA₁_orb q, hA₂_orb q])⟩
  have hPd_bdd : ∃ M : ℝ, ∀ q : ℝ, |Pd q| ≤ M :=
    ⟨2 * C_b * μ * Real.sqrt μ, fun q ↦ (abs_sub _ _).trans
      (by linarith only [hP₁_orb q, hP₂_orb q])⟩
  -- Continuity and integrability of fd and the 5 groups
  have hfd_c : Continuous fd :=
    (((continuous_const.mul (hsd₂.2.2.2.2.2.2.1.pow 2)).sub
      (continuous_const.mul (hsd₂.2.2.2.2.1.pow 2))).add
      (continuous_const.mul (hsd₂.2.2.2.2.1.pow 3))).sub
    (((continuous_const.mul (hsd₁.2.2.2.2.2.2.1.pow 2)).sub
      (continuous_const.mul (hsd₁.2.2.2.2.1.pow 2))).add
      (continuous_const.mul (hsd₁.2.2.2.2.1.pow 3)))
  have hfd_bdd : ∃ M : ℝ, ∀ q : ℝ, |fd q| ≤ M := by
    obtain ⟨MA, hMA⟩ := hAd_bdd
    obtain ⟨MP, hMP⟩ := hPd_bdd
    obtain ⟨ME, hME⟩ := hEAd_bdd
    obtain ⟨MQ, hMQ⟩ := hAqd_bdd
    have hMA_nn : 0 ≤ MA := (abs_nonneg _).trans (hMA 0)
    have hMP_nn : 0 ≤ MP := (abs_nonneg _).trans (hMP 0)
    have hME_nn : 0 ≤ ME := (abs_nonneg _).trans (hME 0)
    have hMQ_nn : 0 ≤ MQ := (abs_nonneg _).trans (hMQ 0)
    refine ⟨C_ff * (μ ^ 3 * MA + μ * (MA + MP) * (2 * Real.sqrt C₀) + (MA + MP) * (2 * C₀) +
      μ * Real.sqrt μ * (MP + ME + MQ + Real.sqrt (4 * C₀)) +
      (ME + MQ + Real.sqrt (4 * C₀)) * (2 * Real.sqrt C₀)), fun q ↦
      (hslice q).trans (mul_le_mul_of_nonneg_left ?_ hCff.le)⟩
    have hv1 := Real.sqrt_le_sqrt (hEv₁_C0 q)
    have hv2 := Real.sqrt_le_sqrt (hEv₂_C0 q)
    have hvd := Real.sqrt_le_sqrt (hEvd_C0 q)
    have g1 := mul_le_mul_of_nonneg_left (hMA q) (pow_nonneg hμ_pos.le 3)
    have g2 := mul_le_mul_of_nonneg_left (mul_le_mul (add_le_add (hMA q) (hMP q))
      (by linarith only [hv1, hv2] : Real.sqrt (Ev₁ q) + Real.sqrt (Ev₂ q) ≤ 2 * Real.sqrt C₀)
      (by positivity) (by positivity)) hμ_pos.le
    have g3 := mul_le_mul (add_le_add (hMA q) (hMP q))
      (by linarith only [hEv₁_C0 q, hEv₂_C0 q] : Ev₁ q + Ev₂ q ≤ 2 * C₀)
      (by linarith only [hEv₁_nn q, hEv₂_nn q]) (by positivity)
    have g4 := mul_le_mul_of_nonneg_left
      (by linarith only [hMP q, hME q, hMQ q, hvd] :
        |Pd q| + |EAd q| + |Aqd q| + Real.sqrt (Evd q) ≤ MP + ME + MQ + Real.sqrt (4 * C₀))
      (show (0 : ℝ) ≤ μ * Real.sqrt μ by positivity)
    have g5 := mul_le_mul (by linarith only [hME q, hMQ q, hvd] :
        |EAd q| + |Aqd q| + Real.sqrt (Evd q) ≤ ME + MQ + Real.sqrt (4 * C₀))
      (by linarith only [hv1, hv2] : Real.sqrt (Ev₁ q) + Real.sqrt (Ev₂ q) ≤ 2 * Real.sqrt C₀)
      (by positivity) (by positivity)
    dsimp only [Ad, Pd, EAd, Aqd, Ev₁, Ev₂, Evd, μ, Ω] at g1 g2 g3 g4 g5 ⊢
    linarith only [g1, g2, g3, g4, g5]
  have i_fd : Integrable (fun q : ℝ ↦ expWeight ν q * |fd q|) := by
    obtain ⟨M, hM⟩ := hfd_bdd
    simpa only [sub_zero] using integrable_expWeight_shift_mul hν 0 hfd_c.abs
      ⟨M, fun q ↦ by rw [abs_abs]; exact hM q⟩
  -- Helper: integrability of expWeight * (continuous bounded)
  have mk_int : ∀ {f : ℝ → ℝ}, Continuous f → (∃ M : ℝ, ∀ q : ℝ, |f q| ≤ M) →
      Integrable (fun q : ℝ ↦ expWeight ν q * f q) := fun hf hbdd ↦ by
    simpa only [sub_zero] using integrable_expWeight_shift_mul hν 0 hf hbdd
  have i_g1 : Integrable (fun q : ℝ ↦ expWeight ν q * (μ ^ 3 * |Ad q|)) := by
    obtain ⟨MA, hMA⟩ := hAd_bdd
    exact mk_int (continuous_const.mul hAd_c.abs) ⟨μ ^ 3 * MA, fun q ↦ by
      rw [abs_of_nonneg (mul_nonneg (pow_nonneg hμ_pos.le 3) (abs_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hMA q) (pow_nonneg hμ_pos.le 3)⟩
  have i_g2 : Integrable (fun q : ℝ ↦ expWeight ν q *
      (μ * (|Ad q| + |Pd q|) * (Real.sqrt (Ev₁ q) + Real.sqrt (Ev₂ q)))) := by
    obtain ⟨MA, hMA⟩ := hAd_bdd; obtain ⟨MP, hMP⟩ := hPd_bdd
    have hM_nn : 0 ≤ MA + MP := by
      linarith only [hMA 0, hMP 0, abs_nonneg (Ad 0), abs_nonneg (Pd 0)]
    exact mk_int ((continuous_const.mul (hAd_c.abs.add hPd_c.abs)).mul
      ((Real.continuous_sqrt.comp hEv₁_c).add (Real.continuous_sqrt.comp hEv₂_c)))
      ⟨μ * (MA + MP) * (2 * Real.sqrt C₀), fun q ↦ by
        rw [abs_of_nonneg (by positivity)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (hMA q) (hMP q)) hμ_pos.le)
          (by linarith only [Real.sqrt_le_sqrt (hEv₁_C0 q), Real.sqrt_le_sqrt (hEv₂_C0 q)])
          (by positivity) (mul_nonneg hμ_pos.le hM_nn)⟩
  have i_g3 : Integrable (fun q : ℝ ↦ expWeight ν q *
      ((|Ad q| + |Pd q|) * (Ev₁ q + Ev₂ q))) := by
    obtain ⟨MA, hMA⟩ := hAd_bdd; obtain ⟨MP, hMP⟩ := hPd_bdd
    have hM_nn : 0 ≤ MA + MP := by
      linarith only [hMA 0, hMP 0, abs_nonneg (Ad 0), abs_nonneg (Pd 0)]
    exact mk_int ((hAd_c.abs.add hPd_c.abs).mul (hEv₁_c.add hEv₂_c))
      ⟨(MA + MP) * (2 * C₀), fun q ↦ by
        rw [abs_of_nonneg (mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
          (add_nonneg (hEv₁_nn q) (hEv₂_nn q)))]
        exact mul_le_mul (add_le_add (hMA q) (hMP q))
          (by linarith only [hEv₁_C0 q, hEv₂_C0 q] : Ev₁ q + Ev₂ q ≤ 2 * C₀)
          (add_nonneg (hEv₁_nn q) (hEv₂_nn q)) hM_nn⟩
  have i_g4 : Integrable (fun q : ℝ ↦ expWeight ν q *
      (μ * Real.sqrt μ * (|Pd q| + |EAd q| + |Aqd q| + Real.sqrt (Evd q)))) := by
    obtain ⟨MP, hMP⟩ := hPd_bdd; obtain ⟨ME, hME⟩ := hEAd_bdd
    obtain ⟨MQ, hMQ⟩ := hAqd_bdd
    exact mk_int (continuous_const.mul
      (((hPd_c.abs.add hEAd_c.abs).add hAqd_c.abs).add (Real.continuous_sqrt.comp hEvd_c)))
      ⟨μ * Real.sqrt μ * (MP + ME + MQ + Real.sqrt (4 * C₀)), fun q ↦ by
        rw [abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (by linarith only [hMP q, hME q, hMQ q, Real.sqrt_le_sqrt (hEvd_C0 q)])
          (by positivity)⟩
  have i_g5 : Integrable (fun q : ℝ ↦ expWeight ν q *
      ((|EAd q| + |Aqd q| + Real.sqrt (Evd q)) * (Real.sqrt (Ev₁ q) + Real.sqrt (Ev₂ q)))) := by
    obtain ⟨ME, hME⟩ := hEAd_bdd; obtain ⟨MQ, hMQ⟩ := hAqd_bdd
    have hM_nn : 0 ≤ ME + MQ + Real.sqrt (4 * C₀) := by
      linarith only [hME 0, hMQ 0, abs_nonneg (EAd 0), abs_nonneg (Aqd 0),
        Real.sqrt_nonneg (4 * C₀)]
    exact mk_int (((hEAd_c.abs.add hAqd_c.abs).add (Real.continuous_sqrt.comp hEvd_c)).mul
      ((Real.continuous_sqrt.comp hEv₁_c).add (Real.continuous_sqrt.comp hEv₂_c)))
      ⟨(ME + MQ + Real.sqrt (4 * C₀)) * (2 * Real.sqrt C₀), fun q ↦ by
        rw [abs_of_nonneg (by positivity)]
        exact mul_le_mul (by linarith only [hME q, hMQ q, Real.sqrt_le_sqrt (hEvd_C0 q)])
          (by linarith only [Real.sqrt_le_sqrt (hEv₁_C0 q), Real.sqrt_le_sqrt (hEv₂_C0 q)])
          (by positivity) hM_nn⟩
  have hmono : (∫ q : ℝ, expWeight ν q * |fd q|) ≤ C_ff *
      ((∫ q : ℝ, expWeight ν q * (μ ^ 3 * |Ad q|)) +
        (∫ q : ℝ, expWeight ν q *
          (μ * (|Ad q| + |Pd q|) * (Real.sqrt (Ev₁ q) + Real.sqrt (Ev₂ q)))) +
        (∫ q : ℝ, expWeight ν q * ((|Ad q| + |Pd q|) * (Ev₁ q + Ev₂ q))) +
        (∫ q : ℝ, expWeight ν q *
          (μ * Real.sqrt μ * (|Pd q| + |EAd q| + |Aqd q| + Real.sqrt (Evd q)))) +
        (∫ q : ℝ, expWeight ν q * ((|EAd q| + |Aqd q| + Real.sqrt (Evd q)) *
          (Real.sqrt (Ev₁ q) + Real.sqrt (Ev₂ q))))) := by
    have i_sum : Integrable (fun q : ℝ ↦ C_ff *
        (expWeight ν q * (μ ^ 3 * |Ad q|) +
          expWeight ν q * (μ * (|Ad q| + |Pd q|) * (Real.sqrt (Ev₁ q) + Real.sqrt (Ev₂ q))) +
          expWeight ν q * ((|Ad q| + |Pd q|) * (Ev₁ q + Ev₂ q)) +
          expWeight ν q * (μ * Real.sqrt μ * (|Pd q| + |EAd q| + |Aqd q| + Real.sqrt (Evd q))) +
          expWeight ν q * ((|EAd q| + |Aqd q| + Real.sqrt (Evd q)) *
            (Real.sqrt (Ev₁ q) + Real.sqrt (Ev₂ q))))) :=
      ((((i_g1.add i_g2).add i_g3).add i_g4).add i_g5).const_mul C_ff
    have h1 := integral_mono i_fd i_sum fun q ↦ by
      have hm := mul_le_mul_of_nonneg_left (hslice q) (expWeight_nonneg ν q)
      dsimp only [Ad, Pd, EAd, Aqd, Ev₁, Ev₂, Evd, fd] at hm ⊢
      linarith only [hm]
    have i12 : Integrable (fun q : ℝ ↦ expWeight ν q * (μ ^ 3 * |Ad q|) +
        expWeight ν q * (μ * (|Ad q| + |Pd q|) * (Real.sqrt (Ev₁ q) + Real.sqrt (Ev₂ q)))) :=
      i_g1.add i_g2
    have i13 : Integrable (fun q : ℝ ↦ expWeight ν q * (μ ^ 3 * |Ad q|) +
        expWeight ν q * (μ * (|Ad q| + |Pd q|) * (Real.sqrt (Ev₁ q) + Real.sqrt (Ev₂ q))) +
        expWeight ν q * ((|Ad q| + |Pd q|) * (Ev₁ q + Ev₂ q))) := i12.add i_g3
    have i14 : Integrable (fun q : ℝ ↦ expWeight ν q * (μ ^ 3 * |Ad q|) +
        expWeight ν q * (μ * (|Ad q| + |Pd q|) * (Real.sqrt (Ev₁ q) + Real.sqrt (Ev₂ q))) +
        expWeight ν q * ((|Ad q| + |Pd q|) * (Ev₁ q + Ev₂ q)) +
        expWeight ν q * (μ * Real.sqrt μ * (|Pd q| + |EAd q| + |Aqd q| + Real.sqrt (Evd q)))) :=
      i13.add i_g4
    rw [MeasureTheory.integral_const_mul, integral_add i14 i_g5, integral_add i13 i_g4,
      integral_add i12 i_g3, integral_add i_g1 i_g2] at h1
    exact h1
  -- Fundamental sqrt evaluations
  have hAd0_sq : Real.sqrt ((4 / ν) * Ad 0 ^ 2) = 2 * Real.sqrt ν⁻¹ * |Ad 0| := by
    have heq : (4 / ν) * Ad 0 ^ 2 = (2 * Real.sqrt ν⁻¹) ^ 2 * Ad 0 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hν.le)]; ring
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_sq_eq_abs]
  have hCd_sq : Real.sqrt (C_d * μ ^ 2 * Ad 0 ^ 2) = Real.sqrt C_d * μ * |Ad 0| := by
    have heq : C_d * μ ^ 2 * Ad 0 ^ 2 = C_d * (μ * |Ad 0|) ^ 2 := by
      rw [mul_pow, sq_abs]; ring
    rw [heq, Real.sqrt_mul hCd.le, Real.sqrt_sq (by positivity)]; ring
  have hEv_sq : Real.sqrt (C_b * μ ^ 4) = Real.sqrt C_b * μ ^ 2 := by
    have heq : C_b * μ ^ 4 = C_b * (μ ^ 2) ^ 2 := by ring
    rw [heq, Real.sqrt_mul hCb.le, Real.sqrt_sq (sq_nonneg μ)]
  -- Group 1: μ^3 * ∫ w |Ad|
  have hG1 : (∫ q : ℝ, expWeight ν q * (μ ^ 3 * |Ad q|)) ≤
      (2 / ν) * (μ ^ 2 * Real.sqrt μ * |Ad 0|) := by
    have heq : (fun q : ℝ ↦ expWeight ν q * (μ ^ 3 * |Ad q|)) =
        fun q ↦ μ ^ 3 * (expWeight ν q * |Ad q|) := by ext q; ring
    rw [heq, MeasureTheory.integral_const_mul]
    have hL1 : (∫ q : ℝ, expWeight ν q * |Ad q|) ≤ (2 / ν) * |Ad 0| := by
      have h1 := (expWeight_L1_le_sqrt hν hAd_c hAd_bdd).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hAd_int) (Real.sqrt_nonneg _))
      rw [hAd0_sq] at h1
      have h2 : Real.sqrt ν⁻¹ * (2 * Real.sqrt ν⁻¹ * |Ad 0|) = (2 / ν) * |Ad 0| := by
        calc Real.sqrt ν⁻¹ * (2 * Real.sqrt ν⁻¹ * |Ad 0|)
            = 2 * (Real.sqrt ν⁻¹ * Real.sqrt ν⁻¹) * |Ad 0| := by ring
          _ = 2 * ν⁻¹ * |Ad 0| := by rw [Real.mul_self_sqrt (inv_nonneg.mpr hν.le)]
          _ = (2 / ν) * |Ad 0| := by ring
      linarith only [h1, h2]
    have h1 := mul_le_mul_of_nonneg_left hL1 (pow_nonneg hμ_pos.le 3)
    have h2 := mul_le_mul_of_nonneg_right hμ3_le
      (show (0 : ℝ) ≤ (2 / ν) * |Ad 0| by positivity)
    linarith only [h1, h2]
  -- Group 2: μ * ∫ w (|Ad| + |Pd|)(√Ev₁ + √Ev₂)
  have hG2 : (∫ q : ℝ, expWeight ν q *
        (μ * (|Ad q| + |Pd q|) * (Real.sqrt (Ev₁ q) + Real.sqrt (Ev₂ q)))) ≤
      (4 * Real.sqrt (ν⁻¹ * C_b) + 2 * Real.sqrt (C_d * C_b)) *
        (μ ^ 2 * Real.sqrt μ * |Ad 0|) := by
    have mk_as : ∀ {f g : ℝ → ℝ}, Continuous f → (∃ M, ∀ q, |f q| ≤ M) →
        Continuous g → (∀ q, 0 ≤ g q) → (∀ q, g q ≤ C₀) →
        Integrable (fun q : ℝ ↦ expWeight ν q * (|f q| * Real.sqrt (g q))) :=
      fun hf hfb hg _ hgb ↦ by
        obtain ⟨M, hM⟩ := hfb
        exact mk_int (hf.abs.mul (Real.continuous_sqrt.comp hg)) ⟨M * Real.sqrt C₀, fun q ↦ by
          rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))]
          exact mul_le_mul (hM q) (Real.sqrt_le_sqrt (hgb q)) (Real.sqrt_nonneg _)
            ((abs_nonneg _).trans (hM 0))⟩
    have i1 := mk_as hAd_c hAd_bdd hEv₁_c hEv₁_nn hEv₁_C0
    have i2 := mk_as hAd_c hAd_bdd hEv₂_c hEv₂_nn hEv₂_C0
    have i3 := mk_as hPd_c hPd_bdd hEv₁_c hEv₁_nn hEv₁_C0
    have i4 := mk_as hPd_c hPd_bdd hEv₂_c hEv₂_nn hEv₂_C0
    have heq : (fun q : ℝ ↦ expWeight ν q *
          (μ * (|Ad q| + |Pd q|) * (Real.sqrt (Ev₁ q) + Real.sqrt (Ev₂ q)))) =
        fun q ↦ μ * (((expWeight ν q * (|Ad q| * Real.sqrt (Ev₁ q)) +
          expWeight ν q * (|Ad q| * Real.sqrt (Ev₂ q))) +
          expWeight ν q * (|Pd q| * Real.sqrt (Ev₁ q))) +
          expWeight ν q * (|Pd q| * Real.sqrt (Ev₂ q))) := by ext q; ring
    have i12 : Integrable (fun q : ℝ ↦ expWeight ν q * (|Ad q| * Real.sqrt (Ev₁ q)) +
        expWeight ν q * (|Ad q| * Real.sqrt (Ev₂ q))) := i1.add i2
    have i13 : Integrable (fun q : ℝ ↦ expWeight ν q * (|Ad q| * Real.sqrt (Ev₁ q)) +
        expWeight ν q * (|Ad q| * Real.sqrt (Ev₂ q)) +
        expWeight ν q * (|Pd q| * Real.sqrt (Ev₁ q))) := i12.add i3
    rw [heq, MeasureTheory.integral_const_mul, integral_add i13 i4, integral_add i12 i3,
      integral_add i1 i2]
    have b1 : (∫ q : ℝ, expWeight ν q * (|Ad q| * Real.sqrt (Ev₁ q))) ≤
        2 * Real.sqrt (ν⁻¹ * C_b) * μ ^ 2 * |Ad 0| := by
      have h := (expWeight_abs_mul_sqrt_le hν hAd_c hEv₁_c hEv₁_nn hAd_bdd
          ⟨C₀, hEv₁_C0⟩).trans
        (mul_le_mul (Real.sqrt_le_sqrt hAd_int) (Real.sqrt_le_sqrt hEv₁_int)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      rw [hAd0_sq, hEv_sq] at h; rw [Real.sqrt_mul (inv_nonneg.mpr hν.le)]; linarith only [h]
    have b2 : (∫ q : ℝ, expWeight ν q * (|Ad q| * Real.sqrt (Ev₂ q))) ≤
        2 * Real.sqrt (ν⁻¹ * C_b) * μ ^ 2 * |Ad 0| := by
      have h := (expWeight_abs_mul_sqrt_le hν hAd_c hEv₂_c hEv₂_nn hAd_bdd
          ⟨C₀, hEv₂_C0⟩).trans
        (mul_le_mul (Real.sqrt_le_sqrt hAd_int) (Real.sqrt_le_sqrt hEv₂_int)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      rw [hAd0_sq, hEv_sq] at h; rw [Real.sqrt_mul (inv_nonneg.mpr hν.le)]; linarith only [h]
    have b3 : (∫ q : ℝ, expWeight ν q * (|Pd q| * Real.sqrt (Ev₁ q))) ≤
        Real.sqrt (C_d * C_b) * μ ^ 3 * |Ad 0| := by
      have h := (expWeight_abs_mul_sqrt_le hν hPd_c hEv₁_c hEv₁_nn hPd_bdd
          ⟨C₀, hEv₁_C0⟩).trans
        (mul_le_mul (Real.sqrt_le_sqrt hPd_int) (Real.sqrt_le_sqrt hEv₁_int)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      rw [hCd_sq, hEv_sq] at h; rw [Real.sqrt_mul hCd.le]; linarith only [h]
    have b4 : (∫ q : ℝ, expWeight ν q * (|Pd q| * Real.sqrt (Ev₂ q))) ≤
        Real.sqrt (C_d * C_b) * μ ^ 3 * |Ad 0| := by
      have h := (expWeight_abs_mul_sqrt_le hν hPd_c hEv₂_c hEv₂_nn hPd_bdd
          ⟨C₀, hEv₂_C0⟩).trans
        (mul_le_mul (Real.sqrt_le_sqrt hPd_int) (Real.sqrt_le_sqrt hEv₂_int)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      rw [hCd_sq, hEv_sq] at h; rw [Real.sqrt_mul hCd.le]; linarith only [h]
    have hsum := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add b1 b2) b3) b4)
      hμ_pos.le
    have h1 := mul_le_mul_of_nonneg_right hμ3_le
      (show (0 : ℝ) ≤ 4 * Real.sqrt (ν⁻¹ * C_b) * |Ad 0| by positivity)
    have h2 := mul_le_mul_of_nonneg_right hμ4_le
      (show (0 : ℝ) ≤ 2 * Real.sqrt (C_d * C_b) * |Ad 0| by positivity)
    linarith only [hsum, h1, h2]
  -- Group 3: ∫ w (|Ad| + |Pd|)(Ev₁ + Ev₂) via bound #7 (hJ_int)
  have hG3 : (∫ q : ℝ, expWeight ν q * ((|Ad q| + |Pd q|) * (Ev₁ q + Ev₂ q))) ≤
      (2 * Real.sqrt (C_d * C_b)) * (μ ^ 2 * Real.sqrt μ * |Ad 0|) := by
    let g1 : ℝ → ℝ := fun q ↦ Real.sqrt (Ev₁ q + Ev₂ q)
    let g2 : ℝ → ℝ := fun q ↦ (|Ad q| + |Pd q|) * Real.sqrt (Ev₁ q + Ev₂ q)
    have hg1_c : Continuous g1 := Real.continuous_sqrt.comp (hEv₁_c.add hEv₂_c)
    have hg2_c : Continuous g2 := (hAd_c.abs.add hPd_c.abs).mul hg1_c
    have hg1_bdd : ∃ M : ℝ, ∀ q : ℝ, |g1 q| ≤ M :=
      ⟨Real.sqrt (2 * C₀), fun q ↦ by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (by linarith only [hEv₁_C0 q, hEv₂_C0 q])⟩
    have hg2_bdd : ∃ M : ℝ, ∀ q : ℝ, |g2 q| ≤ M := by
      obtain ⟨MA, hMA⟩ := hAd_bdd; obtain ⟨MP, hMP⟩ := hPd_bdd
      refine ⟨(MA + MP) * Real.sqrt (2 * C₀), fun q ↦ ?_⟩
      rw [abs_of_nonneg (mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
        (Real.sqrt_nonneg _))]
      exact mul_le_mul (add_le_add (hMA q) (hMP q))
        (Real.sqrt_le_sqrt (by linarith only [hEv₁_C0 q, hEv₂_C0 q]))
        (Real.sqrt_nonneg _) (by linarith only [hMA 0, hMP 0, abs_nonneg (Ad 0), abs_nonneg (Pd 0)])
    have hcs := expWeight_abs_mul_le_sqrt hν hg1_c hg2_c hg1_bdd hg2_bdd
    have heq_lhs : (fun q : ℝ ↦ expWeight ν q * (|g1 q| * |g2 q|)) =
        fun q ↦ expWeight ν q * ((|Ad q| + |Pd q|) * (Ev₁ q + Ev₂ q)) := by
      ext q
      rw [abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
          (Real.sqrt_nonneg _))]
      calc expWeight ν q * (Real.sqrt (Ev₁ q + Ev₂ q) *
              ((|Ad q| + |Pd q|) * Real.sqrt (Ev₁ q + Ev₂ q)))
          = expWeight ν q * ((|Ad q| + |Pd q|) *
              (Real.sqrt (Ev₁ q + Ev₂ q) * Real.sqrt (Ev₁ q + Ev₂ q))) := by ring
        _ = expWeight ν q * ((|Ad q| + |Pd q|) * (Ev₁ q + Ev₂ q)) := by
            rw [Real.mul_self_sqrt (add_nonneg (hEv₁_nn q) (hEv₂_nn q))]
    rw [heq_lhs] at hcs
    have hI1 : (∫ q : ℝ, expWeight ν q * g1 q ^ 2) ≤ 2 * C_b * μ ^ 4 := by
      have i1 := mk_int hEv₁_c
        ⟨C₀, fun q ↦ by rw [abs_of_nonneg (hEv₁_nn q)]; exact hEv₁_C0 q⟩
      have i2 := mk_int hEv₂_c
        ⟨C₀, fun q ↦ by rw [abs_of_nonneg (hEv₂_nn q)]; exact hEv₂_C0 q⟩
      have heq : (fun q : ℝ ↦ expWeight ν q * g1 q ^ 2) =
          fun q ↦ expWeight ν q * Ev₁ q + expWeight ν q * Ev₂ q := by
        ext q; dsimp only [g1]; rw [Real.sq_sqrt (add_nonneg (hEv₁_nn q) (hEv₂_nn q))]; ring
      rw [heq, integral_add i1 i2]
      linarith only [hEv₁_int, hEv₂_int]
    have hI2 : (∫ q : ℝ, expWeight ν q * g2 q ^ 2) ≤ 2 * C_d * μ ^ 4 * Ad 0 ^ 2 := by
      have i_l : Integrable (fun q : ℝ ↦ expWeight ν q * g2 q ^ 2) := by
        obtain ⟨M, hM⟩ := hg2_bdd
        exact mk_int (hg2_c.pow 2) ⟨M ^ 2, fun q ↦ by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hM q) 2⟩
      have i_r : Integrable (fun q : ℝ ↦ 2 * (expWeight ν q * (Ev₁ q + Ev₂ q) *
          (Ad q ^ 2 + Pd q ^ 2))) := by
        obtain ⟨MA, hMA⟩ := hAd_bdd; obtain ⟨MP, hMP⟩ := hPd_bdd
        have i_j := mk_int ((hEv₁_c.add hEv₂_c).mul ((hAd_c.pow 2).add (hPd_c.pow 2)))
          ⟨(2 * C₀) * (MA ^ 2 + MP ^ 2), fun q ↦ by
            simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
            rw [abs_of_nonneg (mul_nonneg (add_nonneg (hEv₁_nn q) (hEv₂_nn q))
              (add_nonneg (sq_nonneg _) (sq_nonneg _)))]
            have h1 := pow_le_pow_left₀ (abs_nonneg _) (hMA q) 2
            have h2 := pow_le_pow_left₀ (abs_nonneg _) (hMP q) 2
            rw [sq_abs] at h1 h2
            exact mul_le_mul (by linarith only [hEv₁_C0 q, hEv₂_C0 q] : Ev₁ q + Ev₂ q ≤ 2 * C₀)
              (add_le_add h1 h2) (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)⟩
        have heq : (fun q : ℝ ↦ 2 * (expWeight ν q * (Ev₁ q + Ev₂ q) *
              (Ad q ^ 2 + Pd q ^ 2))) =
            fun q ↦ 2 * (expWeight ν q * ((Ev₁ q + Ev₂ q) * (Ad q ^ 2 + Pd q ^ 2))) := by
          ext q; ring
        rw [heq]; exact i_j.const_mul 2
      have hle := integral_mono i_l i_r fun q ↦ by
        dsimp only [g2]
        rw [mul_pow, Real.sq_sqrt (add_nonneg (hEv₁_nn q) (hEv₂_nn q))]
        have hsq : (|Ad q| + |Pd q|) ^ 2 ≤ 2 * (Ad q ^ 2 + Pd q ^ 2) := by
          have h0 := sq_nonneg (|Ad q| - |Pd q|)
          have ha := sq_abs (Ad q); have hb := sq_abs (Pd q)
          nlinarith only [h0, ha, hb]
        have hm := mul_le_mul_of_nonneg_right hsq
          (mul_nonneg (expWeight_nonneg ν q) (add_nonneg (hEv₁_nn q) (hEv₂_nn q)))
        linarith only [hm]
      rw [MeasureTheory.integral_const_mul] at hle
      exact hle.trans (by linarith only [hJ_int])
    have hprod := hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hI1) (Real.sqrt_le_sqrt hI2)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hsq1 : Real.sqrt (2 * C_b * μ ^ 4) = Real.sqrt 2 * Real.sqrt C_b * μ ^ 2 := by
      have heq : 2 * C_b * μ ^ 4 = (2 * C_b) * (μ ^ 2) ^ 2 := by ring
      rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_sq (sq_nonneg μ)]
    have hsq2 : Real.sqrt (2 * C_d * μ ^ 4 * Ad 0 ^ 2) =
        Real.sqrt 2 * Real.sqrt C_d * μ ^ 2 * |Ad 0| := by
      have heq : 2 * C_d * μ ^ 4 * Ad 0 ^ 2 = (2 * C_d) * (μ ^ 2 * |Ad 0|) ^ 2 := by
        rw [mul_pow, sq_abs]; ring
      rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_sq (by positivity)]; ring
    rw [hsq1, hsq2] at hprod
    have heq_p : Real.sqrt 2 * Real.sqrt C_b * μ ^ 2 *
        (Real.sqrt 2 * Real.sqrt C_d * μ ^ 2 * |Ad 0|) =
        2 * Real.sqrt (C_d * C_b) * μ ^ 4 * |Ad 0| := by
      rw [Real.sqrt_mul hCd.le]
      calc Real.sqrt 2 * Real.sqrt C_b * μ ^ 2 *
              (Real.sqrt 2 * Real.sqrt C_d * μ ^ 2 * |Ad 0|)
          = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt C_d * Real.sqrt C_b) * μ ^ 4 * |Ad 0| := by
            ring
        _ = 2 * (Real.sqrt C_d * Real.sqrt C_b) * μ ^ 4 * |Ad 0| := by
            rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [heq_p] at hprod
    have h2 := mul_le_mul_of_nonneg_right hμ4_le
      (show (0 : ℝ) ≤ 2 * Real.sqrt (C_d * C_b) * |Ad 0| by positivity)
    linarith only [hprod, h2]
  -- Group 4: μ √μ * ∫ w (|Pd| + |EAd| + |Aqd| + √Evd)
  have hG4 : (∫ q : ℝ, expWeight ν q *
        (μ * Real.sqrt μ * (|Pd q| + |EAd q| + |Aqd q| + Real.sqrt (Evd q)))) ≤
      (4 * Real.sqrt (ν⁻¹ * C_d)) * (μ ^ 2 * Real.sqrt μ * |Ad 0|) := by
    have i1 : Integrable (fun q : ℝ ↦ expWeight ν q * |Pd q|) := by
      obtain ⟨M, hM⟩ := hPd_bdd
      exact mk_int hPd_c.abs ⟨M, fun q ↦ by rw [abs_abs]; exact hM q⟩
    have i2 : Integrable (fun q : ℝ ↦ expWeight ν q * |EAd q|) := by
      obtain ⟨M, hM⟩ := hEAd_bdd
      exact mk_int hEAd_c.abs ⟨M, fun q ↦ by rw [abs_abs]; exact hM q⟩
    have i3 : Integrable (fun q : ℝ ↦ expWeight ν q * |Aqd q|) := by
      obtain ⟨M, hM⟩ := hAqd_bdd
      exact mk_int hAqd_c.abs ⟨M, fun q ↦ by rw [abs_abs]; exact hM q⟩
    have i4 : Integrable (fun q : ℝ ↦ expWeight ν q * Real.sqrt (Evd q)) :=
      mk_int (Real.continuous_sqrt.comp hEvd_c) ⟨Real.sqrt (4 * C₀), fun q ↦ by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (hEvd_C0 q)⟩
    have heq : (fun q : ℝ ↦ expWeight ν q *
          (μ * Real.sqrt μ * (|Pd q| + |EAd q| + |Aqd q| + Real.sqrt (Evd q)))) =
        fun q ↦ (μ * Real.sqrt μ) * (((expWeight ν q * |Pd q| + expWeight ν q * |EAd q|) +
          expWeight ν q * |Aqd q|) + expWeight ν q * Real.sqrt (Evd q)) := by ext q; ring
    have i12 : Integrable (fun q : ℝ ↦ expWeight ν q * |Pd q| + expWeight ν q * |EAd q|) :=
      i1.add i2
    have i13 : Integrable (fun q : ℝ ↦ expWeight ν q * |Pd q| + expWeight ν q * |EAd q| +
        expWeight ν q * |Aqd q|) := i12.add i3
    rw [heq, MeasureTheory.integral_const_mul, integral_add i13 i4, integral_add i12 i3,
      integral_add i1 i2]
    have b1 : (∫ q : ℝ, expWeight ν q * |Pd q|) ≤
        Real.sqrt (ν⁻¹ * C_d) * μ * |Ad 0| := by
      have h := (expWeight_L1_le_sqrt hν hPd_c hPd_bdd).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hPd_int) (Real.sqrt_nonneg _))
      rw [hCd_sq] at h; rw [Real.sqrt_mul (inv_nonneg.mpr hν.le)]; linarith only [h]
    have b2 : (∫ q : ℝ, expWeight ν q * |EAd q|) ≤
        Real.sqrt (ν⁻¹ * C_d) * μ * |Ad 0| := by
      have h := (expWeight_L1_le_sqrt hν hEAd_c hEAd_bdd).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hEAd_int) (Real.sqrt_nonneg _))
      rw [hCd_sq] at h; rw [Real.sqrt_mul (inv_nonneg.mpr hν.le)]; linarith only [h]
    have b3 : (∫ q : ℝ, expWeight ν q * |Aqd q|) ≤
        Real.sqrt (ν⁻¹ * C_d) * μ * |Ad 0| := by
      have h := (expWeight_L1_le_sqrt hν hAqd_c hAqd_bdd).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hAqd_int) (Real.sqrt_nonneg _))
      rw [hCd_sq] at h; rw [Real.sqrt_mul (inv_nonneg.mpr hν.le)]; linarith only [h]
    have b4 : (∫ q : ℝ, expWeight ν q * Real.sqrt (Evd q)) ≤
        Real.sqrt (ν⁻¹ * C_d) * μ * |Ad 0| := by
      have h := (expWeight_sqrt_L1_le hν hEvd_c hEvd_nn ⟨4 * C₀, hEvd_C0⟩).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hEvd_int) (Real.sqrt_nonneg _))
      rw [hCd_sq] at h; rw [Real.sqrt_mul (inv_nonneg.mpr hν.le)]; linarith only [h]
    have hsum := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add b1 b2) b3) b4)
      (show (0 : ℝ) ≤ μ * Real.sqrt μ by positivity)
    linarith only [hsum]
  -- Group 5: ∫ w (|EAd| + |Aqd| + √Evd)(√Ev₁ + √Ev₂)
  have hG5 : (∫ q : ℝ, expWeight ν q *
        ((|EAd q| + |Aqd q| + Real.sqrt (Evd q)) * (Real.sqrt (Ev₁ q) + Real.sqrt (Ev₂ q)))) ≤
      (6 * Real.sqrt (C_d * C_b)) * (μ ^ 2 * Real.sqrt μ * |Ad 0|) := by
    have mk_as : ∀ {f g : ℝ → ℝ}, Continuous f → (∃ M, ∀ q, |f q| ≤ M) →
        Continuous g → (∀ q, 0 ≤ g q) → (∀ q, g q ≤ C₀) →
        Integrable (fun q : ℝ ↦ expWeight ν q * (|f q| * Real.sqrt (g q))) :=
      fun hf hfb hg _ hgb ↦ by
        obtain ⟨M, hM⟩ := hfb
        exact mk_int (hf.abs.mul (Real.continuous_sqrt.comp hg)) ⟨M * Real.sqrt C₀, fun q ↦ by
          rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))]
          exact mul_le_mul (hM q) (Real.sqrt_le_sqrt (hgb q)) (Real.sqrt_nonneg _)
            ((abs_nonneg _).trans (hM 0))⟩
    have mk_ss : ∀ {g : ℝ → ℝ}, Continuous g → (∀ q, 0 ≤ g q) →
        (∀ q, g q ≤ C₀) →
        Integrable (fun q : ℝ ↦ expWeight ν q * (Real.sqrt (Evd q) * Real.sqrt (g q))) :=
      fun hg _ hgb ↦ mk_int
        ((Real.continuous_sqrt.comp hEvd_c).mul (Real.continuous_sqrt.comp hg))
        ⟨Real.sqrt (4 * C₀) * Real.sqrt C₀, fun q ↦ by
          rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
          exact mul_le_mul (Real.sqrt_le_sqrt (hEvd_C0 q)) (Real.sqrt_le_sqrt (hgb q))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)⟩
    have i1 := mk_as hEAd_c hEAd_bdd hEv₁_c hEv₁_nn hEv₁_C0
    have i2 := mk_as hEAd_c hEAd_bdd hEv₂_c hEv₂_nn hEv₂_C0
    have i3 := mk_as hAqd_c hAqd_bdd hEv₁_c hEv₁_nn hEv₁_C0
    have i4 := mk_as hAqd_c hAqd_bdd hEv₂_c hEv₂_nn hEv₂_C0
    have i5 := mk_ss hEv₁_c hEv₁_nn hEv₁_C0
    have i6 := mk_ss hEv₂_c hEv₂_nn hEv₂_C0
    have heq : (fun q : ℝ ↦ expWeight ν q *
          ((|EAd q| + |Aqd q| + Real.sqrt (Evd q)) * (Real.sqrt (Ev₁ q) + Real.sqrt (Ev₂ q)))) =
        fun q ↦ (((((expWeight ν q * (|EAd q| * Real.sqrt (Ev₁ q)) +
          expWeight ν q * (|EAd q| * Real.sqrt (Ev₂ q))) +
          expWeight ν q * (|Aqd q| * Real.sqrt (Ev₁ q))) +
          expWeight ν q * (|Aqd q| * Real.sqrt (Ev₂ q))) +
          expWeight ν q * (Real.sqrt (Evd q) * Real.sqrt (Ev₁ q))) +
          expWeight ν q * (Real.sqrt (Evd q) * Real.sqrt (Ev₂ q))) := by ext q; ring
    have i12 : Integrable (fun q : ℝ ↦ expWeight ν q * (|EAd q| * Real.sqrt (Ev₁ q)) +
        expWeight ν q * (|EAd q| * Real.sqrt (Ev₂ q))) := i1.add i2
    have i13 : Integrable (fun q : ℝ ↦ expWeight ν q * (|EAd q| * Real.sqrt (Ev₁ q)) +
        expWeight ν q * (|EAd q| * Real.sqrt (Ev₂ q)) +
        expWeight ν q * (|Aqd q| * Real.sqrt (Ev₁ q))) := i12.add i3
    have i14 : Integrable (fun q : ℝ ↦ expWeight ν q * (|EAd q| * Real.sqrt (Ev₁ q)) +
        expWeight ν q * (|EAd q| * Real.sqrt (Ev₂ q)) +
        expWeight ν q * (|Aqd q| * Real.sqrt (Ev₁ q)) +
        expWeight ν q * (|Aqd q| * Real.sqrt (Ev₂ q))) := i13.add i4
    have i15 : Integrable (fun q : ℝ ↦ expWeight ν q * (|EAd q| * Real.sqrt (Ev₁ q)) +
        expWeight ν q * (|EAd q| * Real.sqrt (Ev₂ q)) +
        expWeight ν q * (|Aqd q| * Real.sqrt (Ev₁ q)) +
        expWeight ν q * (|Aqd q| * Real.sqrt (Ev₂ q)) +
        expWeight ν q * (Real.sqrt (Evd q) * Real.sqrt (Ev₁ q))) := i14.add i5
    rw [heq, integral_add i15 i6, integral_add i14 i5, integral_add i13 i4,
      integral_add i12 i3, integral_add i1 i2]
    have b1 : (∫ q : ℝ, expWeight ν q * (|EAd q| * Real.sqrt (Ev₁ q))) ≤
        Real.sqrt (C_d * C_b) * μ ^ 3 * |Ad 0| := by
      have h := (expWeight_abs_mul_sqrt_le hν hEAd_c hEv₁_c hEv₁_nn hEAd_bdd
          ⟨C₀, hEv₁_C0⟩).trans
        (mul_le_mul (Real.sqrt_le_sqrt hEAd_int) (Real.sqrt_le_sqrt hEv₁_int)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      rw [hCd_sq, hEv_sq] at h; rw [Real.sqrt_mul hCd.le]; linarith only [h]
    have b2 : (∫ q : ℝ, expWeight ν q * (|EAd q| * Real.sqrt (Ev₂ q))) ≤
        Real.sqrt (C_d * C_b) * μ ^ 3 * |Ad 0| := by
      have h := (expWeight_abs_mul_sqrt_le hν hEAd_c hEv₂_c hEv₂_nn hEAd_bdd
          ⟨C₀, hEv₂_C0⟩).trans
        (mul_le_mul (Real.sqrt_le_sqrt hEAd_int) (Real.sqrt_le_sqrt hEv₂_int)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      rw [hCd_sq, hEv_sq] at h; rw [Real.sqrt_mul hCd.le]; linarith only [h]
    have b3 : (∫ q : ℝ, expWeight ν q * (|Aqd q| * Real.sqrt (Ev₁ q))) ≤
        Real.sqrt (C_d * C_b) * μ ^ 3 * |Ad 0| := by
      have h := (expWeight_abs_mul_sqrt_le hν hAqd_c hEv₁_c hEv₁_nn hAqd_bdd
          ⟨C₀, hEv₁_C0⟩).trans
        (mul_le_mul (Real.sqrt_le_sqrt hAqd_int) (Real.sqrt_le_sqrt hEv₁_int)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      rw [hCd_sq, hEv_sq] at h; rw [Real.sqrt_mul hCd.le]; linarith only [h]
    have b4 : (∫ q : ℝ, expWeight ν q * (|Aqd q| * Real.sqrt (Ev₂ q))) ≤
        Real.sqrt (C_d * C_b) * μ ^ 3 * |Ad 0| := by
      have h := (expWeight_abs_mul_sqrt_le hν hAqd_c hEv₂_c hEv₂_nn hAqd_bdd
          ⟨C₀, hEv₂_C0⟩).trans
        (mul_le_mul (Real.sqrt_le_sqrt hAqd_int) (Real.sqrt_le_sqrt hEv₂_int)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      rw [hCd_sq, hEv_sq] at h; rw [Real.sqrt_mul hCd.le]; linarith only [h]
    have b5 : (∫ q : ℝ, expWeight ν q * (Real.sqrt (Evd q) * Real.sqrt (Ev₁ q))) ≤
        Real.sqrt (C_d * C_b) * μ ^ 3 * |Ad 0| := by
      have h := (expWeight_sqrt_mul_sqrt_le hν hEvd_c hEv₁_c hEvd_nn hEv₁_nn
          ⟨4 * C₀, hEvd_C0⟩ ⟨C₀, hEv₁_C0⟩).trans
        (mul_le_mul (Real.sqrt_le_sqrt hEvd_int) (Real.sqrt_le_sqrt hEv₁_int)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      rw [hCd_sq, hEv_sq] at h; rw [Real.sqrt_mul hCd.le]; linarith only [h]
    have b6 : (∫ q : ℝ, expWeight ν q * (Real.sqrt (Evd q) * Real.sqrt (Ev₂ q))) ≤
        Real.sqrt (C_d * C_b) * μ ^ 3 * |Ad 0| := by
      have h := (expWeight_sqrt_mul_sqrt_le hν hEvd_c hEv₂_c hEvd_nn hEv₂_nn
          ⟨4 * C₀, hEvd_C0⟩ ⟨C₀, hEv₂_C0⟩).trans
        (mul_le_mul (Real.sqrt_le_sqrt hEvd_int) (Real.sqrt_le_sqrt hEv₂_int)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      rw [hCd_sq, hEv_sq] at h; rw [Real.sqrt_mul hCd.le]; linarith only [h]
    have h2 := mul_le_mul_of_nonneg_right hμ3_le
      (show (0 : ℝ) ≤ 6 * Real.sqrt (C_d * C_b) * |Ad 0| by positivity)
    linarith only [b1, b2, b3, b4, b5, b6, h2]
  have hsum := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add (add_le_add hG1 hG2) hG3) hG4) hG5) hCff.le
  have hfin := hmono.trans hsum
  dsimp only [K₂, Ad] at hfin ⊢
  linarith only [hfin]

end DifferenceFlowForceAveraging

end WaterWave
