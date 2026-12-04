module

public import PaperLib.Analysis.RotationalWaterWaves.CriticalHamiltonian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharp Near-Critical Amplitude Bootstrap

This module proves the sharp near-critical amplitude bootstrap $|A(q)| \le (4 / \beta)\mu$,
$|P(q)| \le C_b \mu \sqrt{\mu}$, and
$\int_{\mathbb{R}} e^{-2\nu|q - q_0|} E_v(q)\,dq \le C_b \mu^4$ for small-amplitude
near-critical Dubreil–Jacotin height solutions with laminar flow force.

## Main declarations

- `WaterWave.critical_amplitude_bootstrap`: sharp near-critical amplitude bootstrap
  $|A(q)| \le (4/\beta)\mu$, $|P(q)| \le C_b \mu \sqrt{\mu}$, and $I_v(q_0) \le C_b \mu^4$.
-/

open scoped Topology
open Set Filter MeasureTheory intervalIntegral

namespace WaterWave

public section AmplitudeBootstrap

/-- Private 1D ODE blow-up contradiction: if a bounded solution of $A' = (P + E_A)/m_0$,
$P' = \mu A - \frac{3}{2} \beta A^2 + E_P$ with $|A| \le M$, $|P| \le N$ starts in the negative
quadrant $A(q_0) \le -\frac{7}{8} M$, $P(q_0) \le -c_P M \sqrt{M}$ with sufficiently small
unit-interval remainder integrals, then unit-step iteration drives $A(q_0 + k) < -M$. -/
private lemma bootstrap_negative_contradiction
    {A P EA EP : ℝ → ℝ} {m₀ mH β μ M N cP EA_b EP_b q₀ : ℝ}
    (hm₀ : 0 < m₀) (hm₀_le : m₀ ≤ mH⁻¹) (hmH : 0 < mH) (hβ : mH ^ 5 ≤ β)
    (hμ_nn : 0 ≤ μ) (hM_pos : 0 < M) (hcP_pos : 0 < cP)
    (hA_cont : Continuous A) (hP_cont : Continuous P)
    (hEA_cont : Continuous EA) (hEP_cont : Continuous EP)
    (hdA : ∀ q : ℝ, HasDerivAt A ((P q + EA q) / m₀) q)
    (hdP : ∀ q : ℝ, HasDerivAt P (μ * A q - (3 / 2 : ℝ) * β * A q ^ 2 + EP q) q)
    (hA_M : ∀ q : ℝ, |A q| ≤ M) (hP_N : ∀ q : ℝ, |P q| ≤ N)
    (hEA_int : ∀ a b : ℝ, a ≤ b → b ≤ a + 1 → (∫ x in a..b, |EA x|) ≤ EA_b)
    (hEP_int : ∀ a b : ℝ, a ≤ b → b ≤ a + 1 → (∫ x in a..b, |EP x|) ≤ EP_b)
    (hN_step : (N + EA_b) / m₀ ≤ M / 4)
    (hEP_drift : EP_b ≤ (mH ^ 5 / 2) * M ^ 2)
    (hEP_mom : EP_b ≤ (cP / 2) * M * Real.sqrt M)
    (hEA_mom : EA_b ≤ (cP / 4) * M * Real.sqrt M)
    (hA0 : A q₀ ≤ -(7 / 8 : ℝ) * M)
    (hP0 : P q₀ ≤ -cP * M * Real.sqrt M) :
    False := by
  have hN_nn : 0 ≤ N := (abs_nonneg (P 0)).trans (hP_N 0)
  have hδ_pos : 0 < (mH * cP / 4) * M * Real.sqrt M := by positivity
  let δ : ℝ := (mH * cP / 4) * M * Real.sqrt M
  have hinv_mH : mH ≤ m₀⁻¹ := by
    have := (inv_le_inv₀ (inv_pos.mpr hmH) hm₀).mpr hm₀_le
    rwa [inv_inv] at this
  have hstep : ∀ k : ℕ, A (q₀ + (k : ℝ)) ≤ -(7 / 8 : ℝ) * M - (k : ℝ) * δ ∧
      P (q₀ + (k : ℝ)) ≤ -cP * M * Real.sqrt M := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, add_zero, zero_mul, sub_zero]
      exact ⟨hA0, hP0⟩
    | succ k ih =>
      set qk : ℝ := q₀ + (k : ℝ)
      have hqk1 : q₀ + ((k + 1 : ℕ) : ℝ) = qk + 1 := by push_cast; dsimp only [qk]; ring
      rw [hqk1]
      have hAk_le : A qk ≤ -(7 / 8 : ℝ) * M := by
        have : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ_pos.le
        linarith [ih.1]
      have hA_on : ∀ t ∈ Icc qk (qk + 1), A t ≤ -(5 / 8 : ℝ) * M := fun t ht ↦ by
        have hftc : (∫ x in qk..t, (P x + EA x) / m₀) = A t - A qk :=
          integral_eq_sub_of_hasDerivAt (fun x _ ↦ hdA x)
            (((hP_cont.add hEA_cont).div_const m₀).intervalIntegrable qk t)
        have hmono : (∫ x in qk..t, (P x + EA x) / m₀) ≤
            ∫ x in qk..t, (N / m₀ + |EA x| / m₀) := by
          refine integral_mono_on ht.1
            (((hP_cont.add hEA_cont).div_const m₀).intervalIntegrable qk t)
            ((continuous_const.add (hEA_cont.abs.div_const m₀)).intervalIntegrable qk t)
            fun x _ ↦ ?_
          have h1 : P x ≤ N := (le_abs_self (P x)).trans (hP_N x)
          have h2 : EA x ≤ |EA x| := le_abs_self (EA x)
          have h3 : (P x + EA x) / m₀ ≤ (N + |EA x|) / m₀ :=
            div_le_div_of_nonneg_right (by linarith) hm₀.le
          linarith [show (N + |EA x|) / m₀ = N / m₀ + |EA x| / m₀ by ring]
        have heval : (∫ x in qk..t, (N / m₀ + |EA x| / m₀)) =
            (t - qk) * (N / m₀) + (∫ x in qk..t, |EA x|) / m₀ := by
          rw [integral_add intervalIntegrable_const
              ((hEA_cont.abs.div_const m₀).intervalIntegrable qk t),
            intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_div]
        have hI1 : (t - qk) * (N / m₀) ≤ N / m₀ := by
          have := mul_le_mul_of_nonneg_right (by linarith [ht.2] : t - qk ≤ 1)
            (div_nonneg hN_nn hm₀.le)
          linarith
        have hI2 : (∫ x in qk..t, |EA x|) / m₀ ≤ EA_b / m₀ :=
          div_le_div_of_nonneg_right (hEA_int qk t ht.1 ht.2) hm₀.le
        linarith [show (N + EA_b) / m₀ = N / m₀ + EA_b / m₀ by ring]
      have hP_on : ∀ t ∈ Icc qk (qk + 1),
          P t - P qk ≤ -(t - qk) * ((mH ^ 5 / 2) * M ^ 2) + EP_b := fun t ht ↦ by
        have hftc : (∫ x in qk..t, (μ * A x - (3 / 2 : ℝ) * β * A x ^ 2 + EP x)) =
            P t - P qk :=
          integral_eq_sub_of_hasDerivAt (fun x _ ↦ hdP x)
            ((((continuous_const.mul hA_cont).sub
              (continuous_const.mul (hA_cont.pow 2))).add hEP_cont).intervalIntegrable qk t)
        have hmono : (∫ x in qk..t, (μ * A x - (3 / 2 : ℝ) * β * A x ^ 2 + EP x)) ≤
            ∫ x in qk..t, (-((mH ^ 5 / 2) * M ^ 2) + |EP x|) := by
          refine integral_mono_on ht.1
            ((((continuous_const.mul hA_cont).sub
              (continuous_const.mul (hA_cont.pow 2))).add hEP_cont).intervalIntegrable qk t)
            ((continuous_const.add hEP_cont.abs).intervalIntegrable qk t) fun x hx ↦ ?_
          have hAx : A x ≤ -(5 / 8 : ℝ) * M := hA_on x ⟨hx.1, hx.2.trans ht.2⟩
          have hμAx : μ * A x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ_nn (by linarith)
          have hAx2 : (25 / 64 : ℝ) * M ^ 2 ≤ A x ^ 2 := by
            have h1 : (5 / 8 : ℝ) * M ≤ -A x := by linarith
            have h2 := pow_le_pow_left₀ (by positivity) h1 2
            linarith [show ((5 / 8 : ℝ) * M) ^ 2 = (25 / 64 : ℝ) * M ^ 2 by ring,
              show (-A x) ^ 2 = A x ^ 2 by ring]
          have hβA2 : (mH ^ 5 / 2) * M ^ 2 ≤ (3 / 2 : ℝ) * β * A x ^ 2 := by
            have hβ_nn : 0 ≤ β := (pow_nonneg hmH.le 5).trans hβ
            have h1 := mul_le_mul hβ hAx2 (by positivity) hβ_nn
            have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3 / 2)
            have h3 : (mH ^ 5 / 2) * M ^ 2 ≤ (3 / 2 : ℝ) * (mH ^ 5 * ((25 / 64 : ℝ) * M ^ 2)) := by
              have : 0 ≤ mH ^ 5 * M ^ 2 := by positivity
              linarith
            linarith
          linarith [le_abs_self (EP x)]
        have heval : (∫ x in qk..t, (-((mH ^ 5 / 2) * M ^ 2) + |EP x|)) =
            -(t - qk) * ((mH ^ 5 / 2) * M ^ 2) + ∫ x in qk..t, |EP x| := by
          rw [integral_add intervalIntegrable_const (hEP_cont.abs.intervalIntegrable qk t),
            intervalIntegral.integral_const, smul_eq_mul]
          ring
        linarith [hEP_int qk t ht.1 ht.2]
      have hP_next : P (qk + 1) ≤ -cP * M * Real.sqrt M := by
        have h1 := hP_on (qk + 1) ⟨by linarith, le_rfl⟩
        linarith [ih.2]
      have hP_half : ∀ x ∈ Icc qk (qk + 1), P x ≤ -(cP / 2) * M * Real.sqrt M := fun x hx ↦ by
        have h1 := hP_on x hx
        have h2 : 0 ≤ (x - qk) * ((mH ^ 5 / 2) * M ^ 2) :=
          mul_nonneg (by linarith [hx.1]) (by positivity)
        linarith [ih.2]
      have hA_next : A (qk + 1) ≤ -(7 / 8 : ℝ) * M - ((k + 1 : ℕ) : ℝ) * δ := by
        have hftc : (∫ x in qk..(qk + 1), (P x + EA x) / m₀) = A (qk + 1) - A qk :=
          integral_eq_sub_of_hasDerivAt (fun x _ ↦ hdA x)
            (((hP_cont.add hEA_cont).div_const m₀).intervalIntegrable qk (qk + 1))
        have hmono : (∫ x in qk..(qk + 1), (P x + EA x) / m₀) ≤
            ∫ x in qk..(qk + 1), ((-(cP / 2) * M * Real.sqrt M) / m₀ + |EA x| / m₀) := by
          refine integral_mono_on (by linarith)
            (((hP_cont.add hEA_cont).div_const m₀).intervalIntegrable qk (qk + 1))
            ((continuous_const.add (hEA_cont.abs.div_const m₀)).intervalIntegrable qk (qk + 1))
            fun x hx ↦ ?_
          have h1 := hP_half x hx
          have h2 : (P x + EA x) / m₀ ≤ (-(cP / 2) * M * Real.sqrt M + |EA x|) / m₀ :=
            div_le_div_of_nonneg_right (by linarith [le_abs_self (EA x)]) hm₀.le
          linarith [show (-(cP / 2) * M * Real.sqrt M + |EA x|) / m₀ =
            (-(cP / 2) * M * Real.sqrt M) / m₀ + |EA x| / m₀ by ring]
        have heval : (∫ x in qk..(qk + 1), ((-(cP / 2) * M * Real.sqrt M) / m₀ + |EA x| / m₀)) =
            (-(cP / 2) * M * Real.sqrt M) / m₀ + (∫ x in qk..(qk + 1), |EA x|) / m₀ := by
          rw [integral_add intervalIntegrable_const
              ((hEA_cont.abs.div_const m₀).intervalIntegrable qk (qk + 1)),
            intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_div]
          ring
        have hEA1 : (∫ x in qk..(qk + 1), |EA x|) / m₀ ≤ ((cP / 4) * M * Real.sqrt M) / m₀ :=
          div_le_div_of_nonneg_right ((hEA_int qk (qk + 1) (by linarith) le_rfl).trans hEA_mom)
            hm₀.le
        have hδ_le : δ ≤ ((cP / 4) * M * Real.sqrt M) / m₀ := by
          have := mul_le_mul_of_nonneg_right hinv_mH (show (0 : ℝ) ≤ (cP / 4) * M * Real.sqrt M by
            positivity)
          rw [div_eq_inv_mul]; dsimp only [δ]; linarith
        have hcast : ((k + 1 : ℕ) : ℝ) * δ = (k : ℝ) * δ + δ := by push_cast; ring
        have hdiff : (-(cP / 2) * M * Real.sqrt M) / m₀ + ((cP / 4) * M * Real.sqrt M) / m₀ =
            -(((cP / 4) * M * Real.sqrt M) / m₀) := by ring
        linarith [ih.1]
      exact ⟨hA_next, hP_next⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (M / δ)
  have hkδ : M < (k : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hk
  have hAk := (hstep k).1
  have hlow : -M ≤ A (q₀ + (k : ℝ)) := (neg_le_of_abs_le (hA_M (q₀ + (k : ℝ))))
  linarith

/-- Private helper: unit-interval bounds on $\int_a^b |E_A|$ and $\int_a^b |E_P|$ in terms of
$M = \sup |A|$ when $\mu \le 2 M_H^5 M$ and $N^2 \le K_{N1} M^3$. -/
private lemma bootstrap_step_integrals
    {MH ν C₀ C_EA C_EP C_sl K_N1 μ ε M N : ℝ}
    {A P EA EP Ev : ℝ → ℝ}
    (hMH_pos : 0 < MH) (hν_pos : 0 < ν) (hC₀_pos : 0 < C₀) (hCEA_pos : 0 < C_EA)
    (hCEP_pos : 0 < C_EP) (hC_sl_pos : 0 < C_sl) (hKN1_pos : 0 < K_N1)
    (hμ_nn : 0 ≤ μ) (hM_pos : 0 < M) (hN_nn : 0 ≤ N)
    (hM_C0 : M ≤ C₀) (hμ_le_2MH : μ ≤ 2 * MH ^ 5 * M)
    (hN2_M3 : N ^ 2 ≤ K_N1 * M ^ 3) (hN_M32 : N ≤ Real.sqrt K_N1 * M * Real.sqrt M)
    (hA_cont : Continuous A) (hP_cont : Continuous P)
    (hEA_cont : Continuous EA) (hEP_cont : Continuous EP) (hEv_cont : Continuous Ev)
    (hA_M : ∀ q : ℝ, |A q| ≤ M) (hP_N : ∀ q : ℝ, |P q| ≤ N)
    (hEv_nn : ∀ q : ℝ, 0 ≤ Ev q) (hEv_b : ∀ q : ℝ, Ev q ≤ C₀ * ε ^ 2)
    (hEA_pt : ∀ q : ℝ, |EA q| ≤ C_EA * (|A q| * |P q| + (|A q| + |P q|) * Real.sqrt (Ev q) + Ev q))
    (hEP_pt : ∀ q : ℝ, |EP q| ≤
      C_EP * ((μ + |A q|) * Real.sqrt (Ev q) + Ev q + |A q| ^ 3 + P q ^ 2))
    (hslav : ∀ q₁ : ℝ, (∫ q : ℝ, expWeight ν (q - q₁) * Ev q) ≤
      C_sl * ∫ q : ℝ, expWeight ν (q - q₁) * (μ ^ 2 * A q ^ 2 + A q ^ 4 + P q ^ 4)) :
    let K_v1 : ℝ := C_sl * ν⁻¹ * ((2 * MH ^ 5) ^ 2 + 1 + K_N1 ^ 2 * C₀ ^ 2)
    let S_ev : ℝ := Real.exp (2 * ν) * Real.sqrt ν⁻¹ * Real.sqrt K_v1
    let C_A_step : ℝ := C_EA * (Real.sqrt K_N1 +
      (1 + Real.sqrt K_N1 * Real.sqrt C₀) * S_ev * Real.sqrt C₀ +
      Real.exp (2 * ν) * K_v1 * C₀ * Real.sqrt C₀)
    let C_P_step : ℝ := C_EP * ((2 * MH ^ 5 + 1) * S_ev +
      Real.exp (2 * ν) * K_v1 * C₀ + 1 + K_N1)
    (∀ a b : ℝ, a ≤ b → b ≤ a + 1 → (∫ x in a..b, |EA x|) ≤ C_A_step * M ^ 2 * Real.sqrt M) ∧
    (∀ a b : ℝ, a ≤ b → b ≤ a + 1 → (∫ x in a..b, |EP x|) ≤ C_P_step * M ^ 3) := by
  intro K_v1 S_ev C_A_step C_P_step
  have hKv1_pos : 0 < K_v1 := by positivity
  have hSev_pos : 0 < S_ev := by positivity
  have hIv_M4 : ∀ q₁ : ℝ, (∫ q : ℝ, expWeight ν (q - q₁) * Ev q) ≤ K_v1 * M ^ 4 := fun q₁ ↦ by
    have hsl := hslav q₁
    have hIw_int : Integrable (fun q : ℝ ↦ expWeight ν (q - q₁)) :=
      integrable_expWeight_shift hν_pos q₁
    have hIw : (∫ q : ℝ, expWeight ν (q - q₁)) = ν⁻¹ := integral_expWeight_shift hν_pos q₁
    have hfun_c : Continuous (fun q : ℝ ↦ μ ^ 2 * A q ^ 2 + A q ^ 4 + P q ^ 4) :=
      ((continuous_const.mul (hA_cont.pow 2)).add (hA_cont.pow 4)).add (hP_cont.pow 4)
    have hpt : ∀ q : ℝ, μ ^ 2 * A q ^ 2 + A q ^ 4 + P q ^ 4 ≤
        ((2 * MH ^ 5) ^ 2 + 1 + K_N1 ^ 2 * C₀ ^ 2) * M ^ 4 := fun q ↦ by
      have hA2 : A q ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hA_M q) 2
      have hA4 : A q ^ 4 ≤ M ^ 4 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hA_M q) 4
        rwa [← abs_pow, abs_of_nonneg (by positivity)] at h
      have hP4 : P q ^ 4 ≤ N ^ 4 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hP_N q) 4
        rwa [← abs_pow, abs_of_nonneg (by positivity)] at h
      have ht1 : μ ^ 2 * A q ^ 2 ≤ (2 * MH ^ 5) ^ 2 * M ^ 4 := by
        have h1 := pow_le_pow_left₀ hμ_nn hμ_le_2MH 2
        have h2 := mul_le_mul h1 hA2 (sq_nonneg _) (by positivity)
        linarith only [h2, show (2 * MH ^ 5 * M) ^ 2 * M ^ 2 = (2 * MH ^ 5) ^ 2 * M ^ 4 by ring]
      have ht3 : N ^ 4 ≤ K_N1 ^ 2 * C₀ ^ 2 * M ^ 4 := by
        have h1 := pow_le_pow_left₀ (sq_nonneg N) hN2_M3 2
        have h2 : M ^ 2 ≤ C₀ ^ 2 := pow_le_pow_left₀ hM_pos.le hM_C0 2
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (sq_nonneg K_N1))
          (pow_nonneg hM_pos.le 4)
        linarith only [h1, h3, show (N ^ 2) ^ 2 = N ^ 4 by ring,
          show (K_N1 * M ^ 3) ^ 2 = K_N1 ^ 2 * M ^ 2 * M ^ 4 by ring]
      linarith only [ht1, hA4, hP4, ht3]
    have hI_fun : Integrable (fun q : ℝ ↦ expWeight ν (q - q₁) *
        (μ ^ 2 * A q ^ 2 + A q ^ 4 + P q ^ 4)) :=
      integrable_expWeight_shift_mul hν_pos q₁ hfun_c
        ⟨((2 * MH ^ 5) ^ 2 + 1 + K_N1 ^ 2 * C₀ ^ 2) * M ^ 4, fun q ↦ by
          rw [abs_of_nonneg (by positivity)]; exact hpt q⟩
    have hmono : (∫ q : ℝ, expWeight ν (q - q₁) * (μ ^ 2 * A q ^ 2 + A q ^ 4 + P q ^ 4)) ≤
        ((2 * MH ^ 5) ^ 2 + 1 + K_N1 ^ 2 * C₀ ^ 2) * M ^ 4 * ν⁻¹ := by
      calc (∫ q : ℝ, expWeight ν (q - q₁) * (μ ^ 2 * A q ^ 2 + A q ^ 4 + P q ^ 4))
          ≤ ∫ q : ℝ, (((2 * MH ^ 5) ^ 2 + 1 + K_N1 ^ 2 * C₀ ^ 2) * M ^ 4) *
              expWeight ν (q - q₁) :=
            integral_mono hI_fun (hIw_int.const_mul _) fun q ↦ by
              have ha := mul_le_mul_of_nonneg_left (hpt q) (expWeight_nonneg ν (q - q₁))
              linarith only [ha]
        _ = ((2 * MH ^ 5) ^ 2 + 1 + K_N1 ^ 2 * C₀ ^ 2) * M ^ 4 * ν⁻¹ := by
            rw [MeasureTheory.integral_const_mul, hIw]
    have hm := mul_le_mul_of_nonneg_left hmono hC_sl_pos.le
    have hr : C_sl * (((2 * MH ^ 5) ^ 2 + 1 + K_N1 ^ 2 * C₀ ^ 2) * M ^ 4 * ν⁻¹) =
        K_v1 * M ^ 4 := by dsimp only [K_v1]; ring
    exact hsl.trans (by linarith only [hm, hr])
  have hsqrt_int : ∀ a b : ℝ, a ≤ b → b ≤ a + 1 →
      (∫ x in a..b, Real.sqrt (Ev x)) ≤ S_ev * M ^ 2 := fun a b hab hba ↦ by
    have h1 := intervalIntegral_abs_le_exp_mul_expWeight hν_pos hEv_cont.sqrt
      ⟨Real.sqrt (C₀ * ε ^ 2), fun q ↦ by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (hEv_b q)⟩ a hab hba
    have heq1 : (∫ x in a..b, |Real.sqrt (Ev x)|) = ∫ x in a..b, Real.sqrt (Ev x) :=
      integral_congr fun x _ ↦ abs_of_nonneg (Real.sqrt_nonneg _)
    have heq2 : (∫ q : ℝ, expWeight ν (q - a) * |Real.sqrt (Ev q)|) =
        ∫ q : ℝ, expWeight ν (q - a) * Real.sqrt (Ev q) :=
      MeasureTheory.integral_congr_ae (Eventually.of_forall fun q ↦ by
        dsimp only; rw [abs_of_nonneg (Real.sqrt_nonneg _)])
    rw [heq1, heq2] at h1
    have hcs := abs_expWeight_mul_le_sqrt hν_pos a (continuous_const (y := (1 : ℝ)))
      hEv_cont.sqrt ⟨1, fun _ ↦ by norm_num⟩
      ⟨Real.sqrt (C₀ * ε ^ 2), fun q ↦ by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (hEv_b q)⟩
    have hnn : 0 ≤ ∫ q : ℝ, expWeight ν (q - a) * Real.sqrt (Ev q) :=
      integral_nonneg fun q ↦ mul_nonneg (expWeight_nonneg _ _) (Real.sqrt_nonneg _)
    simp only [one_mul, one_pow, mul_one] at hcs
    have hEv_sq : (∫ q : ℝ, expWeight ν (q - a) * Real.sqrt (Ev q) ^ 2) =
        ∫ q : ℝ, expWeight ν (q - a) * Ev q :=
      MeasureTheory.integral_congr_ae (Eventually.of_forall fun q ↦ by
        dsimp only; rw [Real.sq_sqrt (hEv_nn q)])
    rw [abs_of_nonneg hnn, integral_expWeight_shift hν_pos a, hEv_sq] at hcs
    have h2 := hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hIv_M4 a))
      (Real.sqrt_nonneg _))
    have hsqM4 : Real.sqrt (K_v1 * M ^ 4) = Real.sqrt K_v1 * M ^ 2 := by
      rw [Real.sqrt_mul hKv1_pos.le, show M ^ 4 = (M ^ 2) ^ 2 by ring,
        Real.sqrt_sq (sq_nonneg M)]
    rw [hsqM4] at h2
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _))
    have hr : Real.exp (2 * ν) * (Real.sqrt ν⁻¹ * (Real.sqrt K_v1 * M ^ 2)) = S_ev * M ^ 2 := by
      dsimp only [S_ev]; ring
    linarith only [h3, hr]
  have hEv_int : ∀ a b : ℝ, a ≤ b → b ≤ a + 1 →
      (∫ x in a..b, Ev x) ≤ Real.exp (2 * ν) * K_v1 * M ^ 4 := fun a b hab hba ↦ by
    have h1 := intervalIntegral_abs_le_exp_mul_expWeight hν_pos hEv_cont
      ⟨C₀ * ε ^ 2, fun q ↦ by rw [abs_of_nonneg (hEv_nn q)]; exact hEv_b q⟩ a hab hba
    have heq1 : (∫ x in a..b, |Ev x|) = ∫ x in a..b, Ev x :=
      integral_congr fun x _ ↦ abs_of_nonneg (hEv_nn x)
    have heq2 : (∫ q : ℝ, expWeight ν (q - a) * |Ev q|) =
        ∫ q : ℝ, expWeight ν (q - a) * Ev q :=
      MeasureTheory.integral_congr_ae (Eventually.of_forall fun q ↦ by
        dsimp only; rw [abs_of_nonneg (hEv_nn q)])
    rw [heq1, heq2] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_left (hIv_M4 a) (Real.exp_nonneg _))
    linarith only [h2, show Real.exp (2 * ν) * (K_v1 * M ^ 4) =
      Real.exp (2 * ν) * K_v1 * M ^ 4 by ring]
  have hsqrtM_C0 : Real.sqrt M ≤ Real.sqrt C₀ := Real.sqrt_le_sqrt hM_C0
  refine ⟨fun a b hab hba ↦ ?_, fun a b hab hba ↦ ?_⟩
  · have hmono : (∫ x in a..b, |EA x|) ≤
        ∫ x in a..b, C_EA * (M * N + (M + N) * Real.sqrt (Ev x) + Ev x) := by
      refine integral_mono_on hab (hEA_cont.abs.intervalIntegrable a b)
        ((continuous_const.mul ((continuous_const.add
          (continuous_const.mul hEv_cont.sqrt)).add hEv_cont)).intervalIntegrable a b)
        fun x _ ↦ ?_
      have h1 : |A x| * |P x| ≤ M * N := mul_le_mul (hA_M x) (hP_N x) (abs_nonneg _) hM_pos.le
      have h2 := mul_le_mul_of_nonneg_right (add_le_add (hA_M x) (hP_N x))
        (Real.sqrt_nonneg (Ev x))
      exact (hEA_pt x).trans (mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) hCEA_pos.le)
    have heval : (∫ x in a..b, C_EA * (M * N + (M + N) * Real.sqrt (Ev x) + Ev x)) =
        C_EA * ((b - a) * (M * N) + (M + N) * (∫ x in a..b, Real.sqrt (Ev x)) +
          ∫ x in a..b, Ev x) := by
      rw [intervalIntegral.integral_const_mul,
        integral_add ((intervalIntegrable_const).add
          ((hEv_cont.sqrt.intervalIntegrable a b).const_mul _))
          (hEv_cont.intervalIntegrable a b),
        integral_add intervalIntegrable_const
          ((hEv_cont.sqrt.intervalIntegrable a b).const_mul _),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
    have ht1 : (b - a) * (M * N) ≤ Real.sqrt K_N1 * (M ^ 2 * Real.sqrt M) := by
      have h1 : (b - a) * (M * N) ≤ M * N := by
        have ha := mul_le_mul_of_nonneg_right (by linarith only [hba] : b - a ≤ 1)
          (mul_nonneg hM_pos.le hN_nn)
        linarith only [ha]
      have h2 := mul_le_mul_of_nonneg_left hN_M32 hM_pos.le
      linarith only [h1, h2, show M * (Real.sqrt K_N1 * M * Real.sqrt M) =
        Real.sqrt K_N1 * (M ^ 2 * Real.sqrt M) by ring]
    have ht2 : (M + N) * (∫ x in a..b, Real.sqrt (Ev x)) ≤
        (1 + Real.sqrt K_N1 * Real.sqrt C₀) * S_ev * Real.sqrt C₀ * (M ^ 2 * Real.sqrt M) := by
      have hMN_le : M + N ≤ (1 + Real.sqrt K_N1 * Real.sqrt C₀) * M := by
        have h1 := mul_le_mul_of_nonneg_left hsqrtM_C0
          (show (0 : ℝ) ≤ Real.sqrt K_N1 * M by positivity)
        linarith only [h1, hN_M32]
      have h1 := mul_le_mul hMN_le (hsqrt_int a b hab hba)
        (integral_nonneg hab fun _ _ ↦ Real.sqrt_nonneg _) (by positivity)
      have hM3 : M ^ 3 ≤ Real.sqrt C₀ * (M ^ 2 * Real.sqrt M) := by
        have h2 := mul_le_mul_of_nonneg_left hsqrtM_C0 (show (0 : ℝ) ≤ M ^ 2 * Real.sqrt M by
          positivity)
        have hr : M ^ 2 * Real.sqrt M * Real.sqrt M = M ^ 3 := by
          calc M ^ 2 * Real.sqrt M * Real.sqrt M = M ^ 2 * (Real.sqrt M * Real.sqrt M) := by ring
            _ = M ^ 2 * M := by rw [Real.mul_self_sqrt hM_pos.le]
            _ = M ^ 3 := by ring
        linarith only [h2, hr]
      have h2 := mul_le_mul_of_nonneg_left hM3
        (show (0 : ℝ) ≤ (1 + Real.sqrt K_N1 * Real.sqrt C₀) * S_ev by positivity)
      linarith only [h1, h2, show (1 + Real.sqrt K_N1 * Real.sqrt C₀) * M * (S_ev * M ^ 2) =
        (1 + Real.sqrt K_N1 * Real.sqrt C₀) * S_ev * M ^ 3 by ring,
        show (1 + Real.sqrt K_N1 * Real.sqrt C₀) * S_ev * (Real.sqrt C₀ * (M ^ 2 * Real.sqrt M)) =
        (1 + Real.sqrt K_N1 * Real.sqrt C₀) * S_ev * Real.sqrt C₀ * (M ^ 2 * Real.sqrt M) by ring]
    have ht3 : (∫ x in a..b, Ev x) ≤
        Real.exp (2 * ν) * K_v1 * C₀ * Real.sqrt C₀ * (M ^ 2 * Real.sqrt M) := by
      have hM4 : M ^ 4 ≤ C₀ * Real.sqrt C₀ * (M ^ 2 * Real.sqrt M) := by
        have h1 := mul_le_mul hM_C0 hsqrtM_C0 (Real.sqrt_nonneg M) hC₀_pos.le
        have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ M ^ 2 * Real.sqrt M by
          positivity)
        have hr : M * Real.sqrt M * (M ^ 2 * Real.sqrt M) = M ^ 4 := by
          calc M * Real.sqrt M * (M ^ 2 * Real.sqrt M)
              = M ^ 3 * (Real.sqrt M * Real.sqrt M) := by ring
            _ = M ^ 3 * M := by rw [Real.mul_self_sqrt hM_pos.le]
            _ = M ^ 4 := by ring
        linarith only [h2, hr]
      have h2 := mul_le_mul_of_nonneg_left hM4 (show (0 : ℝ) ≤ Real.exp (2 * ν) * K_v1 by
        positivity)
      have h3 := hEv_int a b hab hba
      have hr : Real.exp (2 * ν) * K_v1 * (C₀ * Real.sqrt C₀ * (M ^ 2 * Real.sqrt M)) =
          Real.exp (2 * ν) * K_v1 * C₀ * Real.sqrt C₀ * (M ^ 2 * Real.sqrt M) := by ring
      linarith only [h2, h3, hr]
    have hcomb := mul_le_mul_of_nonneg_left (by linarith only [ht1, ht2, ht3] :
      (b - a) * (M * N) + (M + N) * (∫ x in a..b, Real.sqrt (Ev x)) + (∫ x in a..b, Ev x) ≤
      (Real.sqrt K_N1 + (1 + Real.sqrt K_N1 * Real.sqrt C₀) * S_ev * Real.sqrt C₀ +
        Real.exp (2 * ν) * K_v1 * C₀ * Real.sqrt C₀) * (M ^ 2 * Real.sqrt M)) hCEA_pos.le
    rw [heval] at hmono
    have hr : C_EA * ((Real.sqrt K_N1 +
          (1 + Real.sqrt K_N1 * Real.sqrt C₀) * S_ev * Real.sqrt C₀ +
          Real.exp (2 * ν) * K_v1 * C₀ * Real.sqrt C₀) * (M ^ 2 * Real.sqrt M)) =
        C_A_step * M ^ 2 * Real.sqrt M := by dsimp only [C_A_step]; ring
    linarith only [hmono, hcomb, hr]
  · have hmono : (∫ x in a..b, |EP x|) ≤
        ∫ x in a..b, C_EP * ((μ + M) * Real.sqrt (Ev x) + Ev x + M ^ 3 + N ^ 2) := by
      have hcont_rhs : Continuous (fun x : ℝ ↦
          C_EP * ((μ + M) * Real.sqrt (Ev x) + Ev x + M ^ 3 + N ^ 2)) :=
        continuous_const.mul ((((continuous_const.mul hEv_cont.sqrt).add hEv_cont).add
          continuous_const).add continuous_const)
      refine integral_mono_on hab (hEP_cont.abs.intervalIntegrable a b)
        (hcont_rhs.intervalIntegrable a b) fun x _ ↦ ?_
      have h1 := mul_le_mul_of_nonneg_right (add_le_add_left (hA_M x) μ) (Real.sqrt_nonneg (Ev x))
      have h2 : |A x| ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (hA_M x) 3
      have h3 : P x ^ 2 ≤ N ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hP_N x) 2
      exact (hEP_pt x).trans (mul_le_mul_of_nonneg_left (by linarith only [h1, h2, h3]) hCEP_pos.le)
    have heval : (∫ x in a..b, C_EP * ((μ + M) * Real.sqrt (Ev x) + Ev x + M ^ 3 + N ^ 2)) =
        C_EP * ((μ + M) * (∫ x in a..b, Real.sqrt (Ev x)) + (∫ x in a..b, Ev x) +
          (b - a) * (M ^ 3 + N ^ 2)) := by
      have heq : (fun x ↦ C_EP * ((μ + M) * Real.sqrt (Ev x) + Ev x + M ^ 3 + N ^ 2)) =
          fun x ↦ C_EP * (((μ + M) * Real.sqrt (Ev x) + Ev x) + (M ^ 3 + N ^ 2)) := by
        ext x; ring
      rw [heq, intervalIntegral.integral_const_mul,
        integral_add (((hEv_cont.sqrt.intervalIntegrable a b).const_mul _).add
          (hEv_cont.intervalIntegrable a b)) intervalIntegrable_const,
        integral_add ((hEv_cont.sqrt.intervalIntegrable a b).const_mul _)
          (hEv_cont.intervalIntegrable a b),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    have ht1 : (μ + M) * (∫ x in a..b, Real.sqrt (Ev x)) ≤ (2 * MH ^ 5 + 1) * S_ev * M ^ 3 := by
      have h1 := mul_le_mul (by linarith only [hμ_le_2MH] : μ + M ≤ (2 * MH ^ 5 + 1) * M)
        (hsqrt_int a b hab hba) (integral_nonneg hab fun _ _ ↦ Real.sqrt_nonneg _) (by positivity)
      linarith only [h1, show (2 * MH ^ 5 + 1) * M * (S_ev * M ^ 2) =
        (2 * MH ^ 5 + 1) * S_ev * M ^ 3 by ring]
    have ht2 : (∫ x in a..b, Ev x) ≤ Real.exp (2 * ν) * K_v1 * C₀ * M ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_right hM_C0 (pow_nonneg hM_pos.le 3)
      have h2 := mul_le_mul_of_nonneg_left (by
          linarith only [h1, show M * M ^ 3 = M ^ 4 by ring] : M ^ 4 ≤ C₀ * M ^ 3)
        (show (0 : ℝ) ≤ Real.exp (2 * ν) * K_v1 by positivity)
      have h3 := hEv_int a b hab hba
      have hr : Real.exp (2 * ν) * K_v1 * (C₀ * M ^ 3) =
          Real.exp (2 * ν) * K_v1 * C₀ * M ^ 3 := by ring
      linarith only [h2, h3, hr]
    have ht3 : (b - a) * (M ^ 3 + N ^ 2) ≤ (1 + K_N1) * M ^ 3 := by
      have h1 : (b - a) * (M ^ 3 + N ^ 2) ≤ M ^ 3 + N ^ 2 := by
        have ha := mul_le_mul_of_nonneg_right (by linarith only [hba] : b - a ≤ 1)
          (show (0 : ℝ) ≤ M ^ 3 + N ^ 2 by positivity)
        linarith only [ha]
      linarith only [h1, hN2_M3]
    have hcomb := mul_le_mul_of_nonneg_left (by linarith only [ht1, ht2, ht3] :
      (μ + M) * (∫ x in a..b, Real.sqrt (Ev x)) + (∫ x in a..b, Ev x) +
        (b - a) * (M ^ 3 + N ^ 2) ≤
      ((2 * MH ^ 5 + 1) * S_ev + Real.exp (2 * ν) * K_v1 * C₀ + 1 + K_N1) * M ^ 3) hCEP_pos.le
    rw [heval] at hmono
    have hr : C_EP * (((2 * MH ^ 5 + 1) * S_ev + Real.exp (2 * ν) * K_v1 * C₀ + 1 + K_N1) *
        M ^ 3) = C_P_step * M ^ 3 := by dsimp only [C_P_step]; ring
    linarith only [hmono, hcomb, hr]

/-- Private helper: verify the four step-size threshold inequalities for the bootstrap
contradiction from $M \le a_{\mathrm{cap}}^2$. -/
private lemma bootstrap_threshold_checks
    {mH m0Min m₀ M N K_N1 C_A_step C_P_step cP a_cap : ℝ}
    (hmH : 0 < mH) (hm0Min : 0 < m0Min) (hm0_lo : m0Min ≤ m₀)
    (hM_pos : 0 < M) (hCAs_pos : 0 < C_A_step) (hCPs_pos : 0 < C_P_step)
    (hcP_pos : 0 < cP) (ha_pos : 0 < a_cap)
    (hM_a2 : M ≤ a_cap ^ 2)
    (ha_eq : a_cap = min 1 (min (m0Min / (8 * Real.sqrt K_N1 + 1))
      (min (m0Min / (8 * C_A_step + 1)) (min (mH ^ 5 / (2 * C_P_step + 1))
        (min (cP / (2 * C_P_step + 1)) (cP / (4 * C_A_step + 1)))))))
    (hN_M32 : N ≤ Real.sqrt K_N1 * M * Real.sqrt M) :
    (N + C_A_step * M ^ 2 * Real.sqrt M) / m₀ ≤ M / 4 ∧
    C_P_step * M ^ 3 ≤ (mH ^ 5 / 2) * M ^ 2 ∧
    C_P_step * M ^ 3 ≤ (cP / 2) * M * Real.sqrt M ∧
    C_A_step * M ^ 2 * Real.sqrt M ≤ (cP / 4) * M * Real.sqrt M := by
  have ha_le1 : a_cap ≤ 1 := by rw [ha_eq]; exact min_le_left _ _
  have hM_a : M ≤ a_cap := hM_a2.trans (by
    have ha := mul_le_mul_of_nonneg_left ha_le1 ha_pos.le
    linarith only [ha, show a_cap * a_cap = a_cap ^ 2 by ring])
  have hsqrtM_a : Real.sqrt M ≤ a_cap :=
    (Real.sqrt_le_sqrt hM_a2).trans_eq (Real.sqrt_sq ha_pos.le)
  have hM_le1 : M ≤ 1 := hM_a.trans ha_le1
  have hM32_a : M * Real.sqrt M ≤ a_cap := by
    have ha := mul_le_mul hM_le1 hsqrtM_a (Real.sqrt_nonneg M) zero_le_one
    linarith only [ha]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : N ≤ (m0Min / 8) * M := by
      have ha1 : a_cap ≤ m0Min / (8 * Real.sqrt K_N1 + 1) := by
        rw [ha_eq]; exact (min_le_right _ _).trans (min_le_left _ _)
      have h2 : Real.sqrt K_N1 * Real.sqrt M ≤ m0Min / 8 := by
        have hb := mul_le_mul_of_nonneg_left (hsqrtM_a.trans ha1) (Real.sqrt_nonneg K_N1)
        have hden : 0 < 8 * Real.sqrt K_N1 + 1 := by positivity
        have hc : Real.sqrt K_N1 * (m0Min / (8 * Real.sqrt K_N1 + 1)) ≤ m0Min / 8 := by
          rw [← mul_div_assoc, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 8)]
          linarith only [hm0Min]
        exact hb.trans hc
      have h3 := mul_le_mul_of_nonneg_right h2 hM_pos.le
      have hr : Real.sqrt K_N1 * Real.sqrt M * M = Real.sqrt K_N1 * M * Real.sqrt M := by ring
      linarith only [h3, hr, hN_M32]
    have h2 : C_A_step * M ^ 2 * Real.sqrt M ≤ (m0Min / 8) * M := by
      have ha2 : a_cap ≤ m0Min / (8 * C_A_step + 1) := by
        rw [ha_eq]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have h3 : C_A_step * (M * Real.sqrt M) ≤ m0Min / 8 := by
        have hb := mul_le_mul_of_nonneg_left (hM32_a.trans ha2) hCAs_pos.le
        have hden : 0 < 8 * C_A_step + 1 := by positivity
        have hc : C_A_step * (m0Min / (8 * C_A_step + 1)) ≤ m0Min / 8 := by
          rw [← mul_div_assoc, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 8)]
          linarith only [hm0Min]
        exact hb.trans hc
      have h4 := mul_le_mul_of_nonneg_right h3 hM_pos.le
      linarith only [h4,
        show C_A_step * (M * Real.sqrt M) * M = C_A_step * M ^ 2 * Real.sqrt M by ring]
    have hdiv := div_le_div₀ (by positivity) (by linarith only [h1, h2] :
      N + C_A_step * M ^ 2 * Real.sqrt M ≤ (m0Min / 4) * M) hm0Min hm0_lo
    have hr : (m0Min / 4) * M / m0Min = M / 4 := by field_simp [hm0Min.ne']
    linarith only [hdiv, hr]
  · have ha3 : a_cap ≤ mH ^ 5 / (2 * C_P_step + 1) := by
      rw [ha_eq]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
    have h1 : C_P_step * M ≤ mH ^ 5 / 2 := by
      have hb := mul_le_mul_of_nonneg_left (hM_a.trans ha3) hCPs_pos.le
      have hden : 0 < 2 * C_P_step + 1 := by positivity
      have hc : C_P_step * (mH ^ 5 / (2 * C_P_step + 1)) ≤ mH ^ 5 / 2 := by
        rw [← mul_div_assoc, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
        linarith only [pow_pos hmH 5]
      exact hb.trans hc
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg M)
    linarith only [h2, show C_P_step * M * M ^ 2 = C_P_step * M ^ 3 by ring]
  · have ha4 : a_cap ≤ cP / (2 * C_P_step + 1) := by
      rw [ha_eq]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have h1 : C_P_step * (M * Real.sqrt M) ≤ cP / 2 := by
      have hb := mul_le_mul_of_nonneg_left (hM32_a.trans ha4) hCPs_pos.le
      have hden : 0 < 2 * C_P_step + 1 := by positivity
      have hc : C_P_step * (cP / (2 * C_P_step + 1)) ≤ cP / 2 := by
        rw [← mul_div_assoc, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
        linarith only [hcP_pos]
      exact hb.trans hc
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ M * Real.sqrt M by positivity)
    have hr : C_P_step * (M * Real.sqrt M) * (M * Real.sqrt M) = C_P_step * M ^ 3 := by
      calc C_P_step * (M * Real.sqrt M) * (M * Real.sqrt M)
          = C_P_step * M ^ 2 * (Real.sqrt M * Real.sqrt M) := by ring
        _ = C_P_step * M ^ 2 * M := by rw [Real.mul_self_sqrt hM_pos.le]
        _ = C_P_step * M ^ 3 := by ring
    have hr2 : cP / 2 * (M * Real.sqrt M) = cP / 2 * M * Real.sqrt M := by ring
    linarith only [h2, hr, hr2]
  · have ha5 : a_cap ≤ cP / (4 * C_A_step + 1) := by
      rw [ha_eq]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
    have h1 : C_A_step * M ≤ cP / 4 := by
      have hb := mul_le_mul_of_nonneg_left (hM_a.trans ha5) hCAs_pos.le
      have hden : 0 < 4 * C_A_step + 1 := by positivity
      have hc : C_A_step * (cP / (4 * C_A_step + 1)) ≤ cP / 4 := by
        rw [← mul_div_assoc, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
        linarith only [hcP_pos]
      exact hb.trans hc
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ M * Real.sqrt M by positivity)
    have hr2 : cP / 4 * (M * Real.sqrt M) = cP / 4 * M * Real.sqrt M := by ring
    linarith only [h2, hr2,
      show C_A_step * M * (M * Real.sqrt M) = C_A_step * M ^ 2 * Real.sqrt M by ring]

/-- Private helper: derive a contradiction from $M = \sup |A| > (4/\beta)\mu$ using the reduced
Hamiltonian bound and `bootstrap_negative_contradiction`. -/
private lemma bootstrap_step2_contradiction
    {m₀ m0Min mH β μ M N cP C_A_step C_P_step : ℝ} {A P EA EP : ℝ → ℝ}
    (hm0_pos : 0 < m₀) (hm0_lo : m0Min ≤ m₀) (hm0_le : m₀ ≤ mH⁻¹) (hmH : 0 < mH)
    (hm0Min : 0 < m0Min) (hβ_lo : mH ^ 5 ≤ β) (hμ_nn : 0 ≤ μ) (hM_pos : 0 < M)
    (hcP_eq : cP = Real.sqrt (m0Min * mH ^ 5 / 2))
    (hμ_lt_βM : μ < (β / 4) * M)
    (hA_cont : Continuous A) (hP_cont : Continuous P)
    (hEA_cont : Continuous EA) (hEP_cont : Continuous EP)
    (hdA : ∀ q : ℝ, HasDerivAt A ((P q + EA q) / m₀) q)
    (hdP : ∀ q : ℝ, HasDerivAt P (μ * A q - (3 / 2 : ℝ) * β * A q ^ 2 + EP q) q)
    (hM_sup : M = sSup (range fun q ↦ |A q|))
    (hA_M : ∀ q : ℝ, |A q| ≤ M) (hP_N : ∀ q : ℝ, |P q| ≤ N)
    (hHam : ∀ q : ℝ, |m₀⁻¹ * P q ^ 2 - μ * A q ^ 2 + β * A q ^ 3| ≤ (β / 32) * M ^ 3)
    (hEA_int : ∀ a b : ℝ, a ≤ b → b ≤ a + 1 →
      (∫ t in a..b, |EA t|) ≤ C_A_step * M ^ 2 * Real.sqrt M)
    (hEP_int : ∀ a b : ℝ, a ≤ b → b ≤ a + 1 →
      (∫ t in a..b, |EP t|) ≤ C_P_step * M ^ 3)
    (hN_step : (N + C_A_step * M ^ 2 * Real.sqrt M) / m₀ ≤ M / 4)
    (hEP_drift : C_P_step * M ^ 3 ≤ (mH ^ 5 / 2) * M ^ 2)
    (hEP_mom : C_P_step * M ^ 3 ≤ (cP / 2) * M * Real.sqrt M)
    (hEA_mom : C_A_step * M ^ 2 * Real.sqrt M ≤ (cP / 4) * M * Real.sqrt M) :
    False := by
  have hβ_pos : 0 < β := (pow_pos hmH 5).trans_le hβ_lo
  have hcP_pos : 0 < cP := by rw [hcP_eq]; positivity
  have hex : ∃ q₀ : ℝ, (7 / 8 : ℝ) * M < |A q₀| := by
    have hlt : (7 / 8 : ℝ) * M < sSup (range fun q ↦ |A q|) := by
      rw [← hM_sup]; linarith only [hM_pos]
    obtain ⟨_, ⟨q₀, rfl⟩, hq₀⟩ := exists_lt_of_lt_csSup (range_nonempty _) hlt
    exact ⟨q₀, hq₀⟩
  obtain ⟨q₀, hq₀_abs⟩ := hex
  have hHam_q₀ := hHam q₀
  have hA0 : A q₀ ≤ -(7 / 8 : ℝ) * M := by
    by_contra hnot
    push Not at hnot
    have hAq₀_gt : (7 / 8 : ℝ) * M < A q₀ := by
      rcases le_or_gt 0 (A q₀) with hge | hlt
      · rwa [abs_of_nonneg hge] at hq₀_abs
      · rw [abs_of_neg hlt] at hq₀_abs; linarith only [hq₀_abs, hnot]
    have hμ_lt_Aq : μ < (2 / 7 : ℝ) * β * A q₀ := by
      have ha := mul_lt_mul_of_pos_left hAq₀_gt hβ_pos
      linarith only [hμ_lt_βM, ha]
    have hcub : (1 / 4 : ℝ) * β * M ^ 3 < β * A q₀ ^ 3 - μ * A q₀ ^ 2 := by
      have hA_pos : 0 < A q₀ := lt_trans (by positivity) hAq₀_gt
      have h1 : (5 / 7 : ℝ) * β * A q₀ < β * A q₀ - μ := by linarith only [hμ_lt_Aq]
      have h2 := mul_lt_mul_of_pos_left h1 (sq_pos_of_pos hA_pos)
      have h3 : (343 / 512 : ℝ) * M ^ 3 < A q₀ ^ 3 := by
        have ha := pow_lt_pow_left₀ hAq₀_gt (by positivity) (by norm_num : 3 ≠ 0)
        linarith only [ha, show ((7 / 8 : ℝ) * M) ^ 3 = (343 / 512 : ℝ) * M ^ 3 by ring]
      have h4 := mul_lt_mul_of_pos_left h3 (show (0 : ℝ) < (5 / 7 : ℝ) * β by positivity)
      have h5 : (1 / 4 : ℝ) * β * M ^ 3 ≤ (5 / 7 : ℝ) * β * ((343 / 512 : ℝ) * M ^ 3) := by
        have hbm : 0 ≤ β * M ^ 3 := by positivity
        linarith only [hbm]
      linarith only [h2, h4, h5,
        show A q₀ ^ 2 * (β * A q₀ - μ) = β * A q₀ ^ 3 - μ * A q₀ ^ 2 by ring,
        show A q₀ ^ 2 * ((5 / 7 : ℝ) * β * A q₀) = (5 / 7 : ℝ) * β * A q₀ ^ 3 by ring]
    have hP_nn : 0 ≤ m₀⁻¹ * P q₀ ^ 2 := by positivity
    have hup := (le_abs_self _).trans hHam_q₀
    linarith only [hcub, hP_nn, hup, show 0 < β * M ^ 3 by positivity]
  have hP0_abs : cP * M * Real.sqrt M ≤ |P q₀| := by
    have hA3_neg : β * A q₀ ^ 3 ≤ -(343 / 512 : ℝ) * β * M ^ 3 := by
      have h1 : (7 / 8 : ℝ) * M ≤ -A q₀ := by linarith only [hA0]
      have h2 := pow_le_pow_left₀ (by positivity) h1 3
      have h3 := mul_le_mul_of_nonneg_left h2 hβ_pos.le
      linarith only [h3, show ((7 / 8 : ℝ) * M) ^ 3 = (343 / 512 : ℝ) * M ^ 3 by ring,
        show (-A q₀) ^ 3 = -A q₀ ^ 3 by ring]
    have hlo := neg_le_of_abs_le hHam_q₀
    have hP2_lo : (1 / 2 : ℝ) * β * M ^ 3 ≤ m₀⁻¹ * P q₀ ^ 2 := by
      have hμA2 : 0 ≤ μ * A q₀ ^ 2 := by positivity
      have hβM3 : 0 ≤ β * M ^ 3 := by positivity
      linarith only [hA3_neg, hlo, hμA2, hβM3]
    have hP2_m0 : (m0Min * mH ^ 5 / 2) * M ^ 3 ≤ P q₀ ^ 2 := by
      have h1 : (m0Min * mH ^ 5 / 2) * M ^ 3 ≤ m₀ * ((1 / 2 : ℝ) * β * M ^ 3) := by
        have ha := mul_le_mul hm0_lo hβ_lo (by positivity) hm0_pos.le
        have hb := mul_le_mul_of_nonneg_right ha
          (show (0 : ℝ) ≤ (1 / 2 : ℝ) * M ^ 3 by positivity)
        have hc : m₀ * β * ((1 / 2 : ℝ) * M ^ 3) = m₀ * ((1 / 2 : ℝ) * β * M ^ 3) := by ring
        have hd : m0Min * mH ^ 5 * ((1 / 2 : ℝ) * M ^ 3) = (m0Min * mH ^ 5 / 2) * M ^ 3 := by ring
        linarith only [hb, hc, hd]
      have h2 := mul_le_mul_of_nonneg_left hP2_lo hm0_pos.le
      have hr : m₀ * (m₀⁻¹ * P q₀ ^ 2) = P q₀ ^ 2 := by field_simp [hm0_pos.ne']
      linarith only [h1, h2, hr]
    have hsq : (cP * M * Real.sqrt M) ^ 2 ≤ |P q₀| ^ 2 := by
      rw [sq_abs]
      have hcP_sq : cP ^ 2 = m0Min * mH ^ 5 / 2 := by
        rw [hcP_eq]; exact Real.sq_sqrt (by positivity)
      have hM_sq : (Real.sqrt M) ^ 2 = M := Real.sq_sqrt hM_pos.le
      have hr : (cP * M * Real.sqrt M) ^ 2 = (m0Min * mH ^ 5 / 2) * M ^ 3 := by
        calc (cP * M * Real.sqrt M) ^ 2 = cP ^ 2 * M ^ 2 * (Real.sqrt M) ^ 2 := by ring
          _ = (m0Min * mH ^ 5 / 2) * M ^ 2 * M := by rw [hcP_sq, hM_sq]
          _ = (m0Min * mH ^ 5 / 2) * M ^ 3 := by ring
      linarith only [hP2_m0, hr]
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (abs_nonneg _)] at h1
  rcases le_or_gt (P q₀) 0 with hP_le0 | hP_gt0
  · rw [abs_of_nonpos hP_le0] at hP0_abs
    exact bootstrap_negative_contradiction hm0_pos hm0_le hmH hβ_lo hμ_nn hM_pos hcP_pos
      hA_cont hP_cont hEA_cont hEP_cont hdA hdP hA_M hP_N hEA_int hEP_int
      hN_step hEP_drift hEP_mom hEA_mom hA0 (by linarith only [hP0_abs])
  · rw [abs_of_pos hP_gt0] at hP0_abs
    refine bootstrap_negative_contradiction (A := fun t ↦ A (-t)) (P := fun t ↦ -P (-t))
      (EA := fun t ↦ -EA (-t)) (EP := fun t ↦ EP (-t)) (q₀ := -q₀)
      hm0_pos hm0_le hmH hβ_lo hμ_nn hM_pos hcP_pos
      (hA_cont.comp continuous_neg) (hP_cont.comp continuous_neg).neg
      (hEA_cont.comp continuous_neg).neg (hEP_cont.comp continuous_neg)
      (fun t ↦ ?_) (fun t ↦ ?_)
      (fun t ↦ hA_M (-t)) (fun t ↦ by rw [abs_neg]; exact hP_N (-t))
      (fun a b hab hba ↦ ?_) (fun a b hab hba ↦ ?_)
      hN_step hEP_drift hEP_mom hEA_mom (by simpa only [neg_neg] using hA0)
      (by simp only [neg_neg]; linarith only [hP0_abs])
    · have h := (hdA (-t)).comp t (hasDerivAt_neg t)
      refine h.congr_deriv ?_; ring
    · have h := ((hdP (-t)).comp t (hasDerivAt_neg t)).neg
      refine h.congr_deriv ?_; ring
    · simp only [abs_neg]
      rw [intervalIntegral.integral_comp_neg (f := fun x ↦ |EA x|)]
      exact hEA_int (-b) (-a) (by linarith only [hab]) (by linarith only [hba])
    · rw [intervalIntegral.integral_comp_neg (f := fun x ↦ |EP x|)]
      exact hEP_int (-b) (-a) (by linarith only [hab]) (by linarith only [hba])

/-- Sharp near-critical amplitude bootstrap: for small-amplitude Dubreil–Jacotin height solutions
with supercritical speed $\mu = I(s)^{-1} - 1 \le \mu_b$ and laminar flow force
$\mathcal{S}(h) = \sigma(s; R(s))$, the center amplitude, momentum, and weighted transverse
energy satisfy $|A(q)| \le (4/\beta)\mu$, $|P(q)| \le C_b \mu \sqrt{\mu}$, and
$\int_{\mathbb{R}} e^{-2\nu|q - q_0|} E_v(q)\,dq \le C_b \mu^4$. -/
theorem critical_amplitude_bootstrap {mH MH m0Min cg : ℝ}
    (hmH : 0 < mH) (hMH : mH ≤ MH) (hm0Min : 0 < m0Min) (hcg : 0 < cg) :
    ∃ μ_b ε_b C_b : ℝ, 0 < μ_b ∧ 0 < ε_b ∧
      ε_b ≤ min (mH / 2) (min 1 (m0Min * mH ^ 2 / 4)) ∧ 0 < C_b ∧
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
        criticalExcess (vorticityPrimitive ω) s ≤ μ_b →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ ε_b →
        ∀ {h : ℝ → ℝ → ℝ},
        IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) h →
        waveFlowForce ω (laminarBernoulli (vorticityPrimitive ω) s) h =
          laminarAuxSigma (vorticityPrimitive ω) (laminarBernoulli (vorticityPrimitive ω) s) s →
        (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
          |h q p - laminarHeightProfile (vorticityPrimitive ω) s p| +
            |stripDerivQ h q p| +
            |stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε) →
        let Ω := vorticityPrimitive ω
        let μ := criticalExcess Ω s
        let β := criticalCubicCoeff Ω s
        (∀ q : ℝ, |waveAmp Ω s h q| ≤ (4 / β) * μ) ∧
          (∀ q : ℝ, |waveMomentum Ω s h q| ≤ C_b * μ * Real.sqrt μ) ∧
          (∀ q₀ : ℝ, (∫ q : ℝ, expWeight (cg / 4) (q - q₀) *
            waveTransverseEnergy Ω s h q) ≤ C_b * μ ^ 4) := by
  obtain ⟨C₀, hC₀_pos, hbasic⟩ := single_wave_basic_bounds hmH hMH hm0Min
  obtain ⟨C_EA, hCEA_pos, hEA_all⟩ := single_wave_EA_bound hmH hMH hm0Min
  obtain ⟨C_EP, hCEP_pos, hEP_all⟩ := single_wave_EP_bound hmH hMH hm0Min
  obtain ⟨ε_sl, C_sl, hε_sl_pos, hε_sl_le, hC_sl_pos, hslav⟩ :=
    single_wave_pure_slaving hmH hMH hm0Min hcg
  obtain ⟨ε_H, C_H, hε_H_pos, hε_H_le, hCH_pos, hHam⟩ :=
    reduced_hamiltonian_MN_bound hmH hMH hm0Min hcg
  have hMH_pos : 0 < MH := hmH.trans_le hMH
  let ν : ℝ := cg / 4
  have hν_pos : 0 < ν := by dsimp only [ν]; linarith
  let K_N : ℝ := (4 / mH) * max 1 (8 * MH ^ 5)
  have hKN_pos : 0 < K_N := by
    have : (0 : ℝ) < max 1 (8 * MH ^ 5) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  let K_N1 : ℝ := K_N * (2 * MH ^ 5 + 1)
  have hKN1_pos : 0 < K_N1 := by positivity
  let K_v1 : ℝ := C_sl * ν⁻¹ * ((2 * MH ^ 5) ^ 2 + 1 + K_N1 ^ 2 * C₀ ^ 2)
  have hKv1_pos : 0 < K_v1 := by positivity
  let S_ev : ℝ := Real.exp (2 * ν) * Real.sqrt ν⁻¹ * Real.sqrt K_v1
  have hSev_pos : 0 < S_ev := by positivity
  let C_A_step : ℝ := C_EA * (Real.sqrt K_N1 +
    (1 + Real.sqrt K_N1 * Real.sqrt C₀) * S_ev * Real.sqrt C₀ +
    Real.exp (2 * ν) * K_v1 * C₀ * Real.sqrt C₀)
  have hCAs_pos : 0 < C_A_step := by positivity
  let C_P_step : ℝ := C_EP * ((2 * MH ^ 5 + 1) * S_ev +
    Real.exp (2 * ν) * K_v1 * C₀ + 1 + K_N1)
  have hCPs_pos : 0 < C_P_step := by positivity
  let cP : ℝ := Real.sqrt (m0Min * mH ^ 5 / 2)
  have hcP_pos : 0 < cP := Real.sqrt_pos.mpr (by positivity)
  let a_cap : ℝ := min 1 (min (m0Min / (8 * Real.sqrt K_N1 + 1))
    (min (m0Min / (8 * C_A_step + 1))
      (min (mH ^ 5 / (2 * C_P_step + 1))
        (min (cP / (2 * C_P_step + 1)) (cP / (4 * C_A_step + 1))))))
  have ha_pos : 0 < a_cap := by
    refine lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  let b_cap : ℝ := min 1 (min (mH / (4 * C_H))
    (min (1 / C_H) (min (mH ^ 5 / (96 * C_H * (2 * MH ^ 5)))
      (mH ^ 5 / (192 * C_H * K_N1)))))
  have hb_pos : 0 < b_cap := by
    refine lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))))
  let μ_b : ℝ := b_cap
  let ε_b : ℝ := min ε_sl (min ε_H (min b_cap
    (min (mH ^ 5 / (96 * C_H * C₀)) (a_cap ^ 2 / C₀))))
  have hεb_pos : 0 < ε_b :=
    lt_min hε_sl_pos (lt_min hε_H_pos (lt_min hb_pos (lt_min (by positivity) (by positivity))))
  have hεb_le : ε_b ≤ min (mH / 2) (min 1 (m0Min * mH ^ 2 / 4)) :=
    (min_le_left _ _).trans hε_sl_le
  let B_A : ℝ := 4 / mH ^ 5
  let L_N : ℝ := K_N * (B_A ^ 2 + B_A ^ 3)
  let C_b : ℝ := max (Real.sqrt L_N) (C_sl * ν⁻¹ * (B_A ^ 2 + B_A ^ 4 + L_N ^ 2)) + 1
  have hCb_pos : 0 < C_b := by
    have : 0 ≤ Real.sqrt L_N := Real.sqrt_nonneg _
    linarith [le_max_left (Real.sqrt L_N) (C_sl * ν⁻¹ * (B_A ^ 2 + B_A ^ 4 + L_N ^ 2))]
  refine ⟨μ_b, ε_b, C_b, hb_pos, hεb_pos, hεb_le, hCb_pos, ?_⟩
  intro γ ω hω s hs hI_lo hI_hi hHp_b hm0_lo hcg1 hcg2 hμ_hi ε hε₀ hε_hi h hh hS hsmall Ω μ β
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hIpos : 0 < laminarDispersionIntegral Ω s := by linarith
  have hε_sl' : ε ≤ ε_sl := hε_hi.trans (min_le_left _ _)
  have hε_H' : ε ≤ ε_H := hε_hi.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_cap : ε ≤ min (mH / 2) (min 1 (m0Min * mH ^ 2 / 4)) := hε_hi.trans hεb_le
  have hε_1 : ε ≤ 1 := hε_cap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_bcap : ε ≤ b_cap :=
    hε_hi.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε_CH : ε ≤ mH ^ 5 / (96 * C_H * C₀) := hε_hi.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hε_acap : ε ≤ a_cap ^ 2 / C₀ := hε_hi.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hμ_nn : 0 ≤ μ := by
    dsimp only [μ]; rw [criticalExcess_apply]
    have : 1 ≤ (laminarDispersionIntegral Ω s)⁻¹ := (one_le_inv₀ hIpos).mpr hI_hi
    linarith
  have hμ_le1 : μ ≤ 1 := hμ_hi.trans (min_le_left _ _)
  have hm0_pos : 0 < criticalModeNorm Ω s := hm0Min.trans_le hm0_lo
  have hm0_le : criticalModeNorm Ω s ≤ mH⁻¹ :=
    criticalModeNorm_le_inv_mH hΩ hs hmH fun p hp ↦ (hHp_b p hp).1
  have hinv_mH : mH ≤ (criticalModeNorm Ω s)⁻¹ := by
    have := (inv_le_inv₀ (inv_pos.mpr hmH) hm0_pos).mpr hm0_le
    rwa [inv_inv] at this
  have hβ_b := criticalCubicCoeff_bounds hΩ hs hmH hI_lo hI_hi hHp_b
  have hβ_pos : 0 < β := (pow_pos hmH 5).trans_le hβ_b.1
  let A := waveAmp Ω s h
  let P := waveMomentum Ω s h
  let EA := waveAmpError Ω s h
  let EP := waveMomError Ω s h
  let Ev := waveTransverseEnergy Ω s h
  have hA_C0ε : ∀ q : ℝ, |A q| ≤ C₀ * ε := fun q ↦
    (hbasic hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_cap hh hsmall q).2.1
  have hP_C0ε : ∀ q : ℝ, |P q| ≤ C₀ * ε := fun q ↦
    (hbasic hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_cap hh hsmall q).2.2.2.1
  let M : ℝ := sSup (range fun q : ℝ ↦ |A q|)
  let N : ℝ := sSup (range fun q : ℝ ↦ |P q|)
  have hA_bddAbove : BddAbove (range fun q : ℝ ↦ |A q|) :=
    ⟨C₀ * ε, by rintro _ ⟨q, rfl⟩; exact hA_C0ε q⟩
  have hP_bddAbove : BddAbove (range fun q : ℝ ↦ |P q|) :=
    ⟨C₀ * ε, by rintro _ ⟨q, rfl⟩; exact hP_C0ε q⟩
  have hA_M : ∀ q : ℝ, |A q| ≤ M := fun q ↦ le_csSup hA_bddAbove ⟨q, rfl⟩
  have hP_N : ∀ q : ℝ, |P q| ≤ N := fun q ↦ le_csSup hP_bddAbove ⟨q, rfl⟩
  have hM_nn : 0 ≤ M := (abs_nonneg (A 0)).trans (hA_M 0)
  have hN_nn : 0 ≤ N := (abs_nonneg (P 0)).trans (hP_N 0)
  have hM_C0ε : M ≤ C₀ * ε := csSup_le (range_nonempty _) (by rintro _ ⟨q, rfl⟩; exact hA_C0ε q)
  have hM_C0 : M ≤ C₀ := hM_C0ε.trans (by
    have := mul_le_mul_of_nonneg_left hε_1 hC₀_pos.le; linarith)
  -- Step 1: Global momentum bound N^2 ≤ K_N * (μ * M^2 + M^3)
  have hN2_le : N ^ 2 ≤ K_N * (μ * M ^ 2 + M ^ 3) := by
    have hRHS_nn : 0 ≤ μ * M ^ 2 + 8 * MH ^ 5 * M ^ 3 +
        C_H * (μ ^ 2 * M ^ 2 + M ^ 4 + (μ + ε) * N ^ 2) := by positivity
    have hP_sq_all : ∀ q : ℝ, mH * P q ^ 2 ≤ μ * M ^ 2 + 8 * MH ^ 5 * M ^ 3 +
        C_H * (μ ^ 2 * M ^ 2 + M ^ 4 + (μ + ε) * N ^ 2) := fun q ↦ by
      have hh_q := hHam hω hs hI_lo hI_hi hHp_b hm0_lo hcg1 hcg2 hε₀ hε_H' hh hS hsmall
        hM_nn hA_M hN_nn hP_N q
      have h1 : mH * P q ^ 2 ≤ (criticalModeNorm Ω s)⁻¹ * P q ^ 2 :=
        mul_le_mul_of_nonneg_right hinv_mH (sq_nonneg _)
      have h2 : (criticalModeNorm Ω s)⁻¹ * P q ^ 2 - μ * A q ^ 2 + β * A q ^ 3 ≤
          C_H * (μ ^ 2 * M ^ 2 + M ^ 4 + (μ + ε) * N ^ 2) := (le_abs_self _).trans hh_q
      have hA2 : μ * A q ^ 2 ≤ μ * M ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hμ_nn
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hA_M q) 2
      have hA3 : -β * A q ^ 3 ≤ 8 * MH ^ 5 * M ^ 3 := by
        have h3a : |A q ^ 3| ≤ M ^ 3 := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hA_M q) 3
        have h3b : -A q ^ 3 ≤ M ^ 3 := (neg_le_abs _).trans h3a
        have h3d : -β * A q ^ 3 ≤ β * M ^ 3 := by
          have := mul_le_mul_of_nonneg_left h3b hβ_pos.le; linarith
        have h3e := mul_le_mul_of_nonneg_right hβ_b.2 (pow_nonneg hM_nn 3)
        linarith
      linarith
    have hN_le_sqrt : N ≤ Real.sqrt ((μ * M ^ 2 + 8 * MH ^ 5 * M ^ 3 +
        C_H * (μ ^ 2 * M ^ 2 + M ^ 4 + (μ + ε) * N ^ 2)) / mH) := by
      refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨q, rfl⟩
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq_abs, le_div_iff₀ hmH]
      linarith [hP_sq_all q]
    have hmH_N2 : mH * N ^ 2 ≤ μ * M ^ 2 + 8 * MH ^ 5 * M ^ 3 +
        C_H * (μ ^ 2 * M ^ 2 + M ^ 4 + (μ + ε) * N ^ 2) := by
      have hsq := (pow_le_pow_left₀ hN_nn hN_le_sqrt 2).trans_eq
        (Real.sq_sqrt (div_nonneg hRHS_nn hmH.le))
      rwa [le_div_iff₀ hmH, mul_comm] at hsq
    have hCH_με : C_H * (μ + ε) ≤ mH / 2 := by
      have h1 : b_cap ≤ mH / (4 * C_H) := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : μ + ε ≤ 2 * (mH / (4 * C_H)) := by linarith [hμ_hi, hε_bcap]
      have h3 := mul_le_mul_of_nonneg_left h2 hCH_pos.le
      have hr : C_H * (2 * (mH / (4 * C_H))) = mH / 2 := by field_simp [hCH_pos.ne']; ring
      linarith
    have hCH_μ : C_H * μ ≤ 1 := by
      have h1 : b_cap ≤ 1 / C_H :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have h2 := mul_le_mul_of_nonneg_left (hμ_hi.trans h1) hCH_pos.le
      have hr : C_H * (1 / C_H) = 1 := by field_simp [hCH_pos.ne']
      linarith
    have hCH_M : C_H * M ≤ 8 * MH ^ 5 := by
      have h1 : C_H * M ≤ C_H * (C₀ * (mH ^ 5 / (96 * C_H * C₀))) :=
        mul_le_mul_of_nonneg_left (hM_C0ε.trans (mul_le_mul_of_nonneg_left hε_CH hC₀_pos.le))
          hCH_pos.le
      have hr : C_H * (C₀ * (mH ^ 5 / (96 * C_H * C₀))) = mH ^ 5 / 96 := by
        field_simp [hCH_pos.ne', hC₀_pos.ne']
      have hmH5 : mH ^ 5 ≤ MH ^ 5 := pow_le_pow_left₀ hmH.le hMH 5
      have hmH5_nn : 0 ≤ mH ^ 5 := by positivity
      linarith
    have ht_N : C_H * ((μ + ε) * N ^ 2) ≤ (mH / 2) * N ^ 2 := by
      have := mul_le_mul_of_nonneg_right hCH_με (sq_nonneg N); linarith
    have ht_μ : C_H * (μ ^ 2 * M ^ 2) ≤ μ * M ^ 2 := by
      have := mul_le_mul_of_nonneg_right hCH_μ (mul_nonneg hμ_nn (sq_nonneg M))
      linarith [show C_H * μ * (μ * M ^ 2) = C_H * (μ ^ 2 * M ^ 2) by ring]
    have ht_M : C_H * M ^ 4 ≤ 8 * MH ^ 5 * M ^ 3 := by
      have := mul_le_mul_of_nonneg_right hCH_M (pow_nonneg hM_nn 3)
      linarith [show C_H * M * M ^ 3 = C_H * M ^ 4 by ring]
    have hhalf : (mH / 2) * N ^ 2 ≤ 2 * (μ * M ^ 2 + 8 * MH ^ 5 * M ^ 3) := by
      have hring : C_H * (μ ^ 2 * M ^ 2 + M ^ 4 + (μ + ε) * N ^ 2) =
          C_H * (μ ^ 2 * M ^ 2) + C_H * M ^ 4 + C_H * ((μ + ε) * N ^ 2) := by ring
      linarith
    have hmax : μ * M ^ 2 + 8 * MH ^ 5 * M ^ 3 ≤ max 1 (8 * MH ^ 5) * (μ * M ^ 2 + M ^ 3) := by
      have h1 := mul_le_mul_of_nonneg_right (le_max_left 1 (8 * MH ^ 5))
        (mul_nonneg hμ_nn (sq_nonneg M))
      have h2 := mul_le_mul_of_nonneg_right (le_max_right 1 (8 * MH ^ 5)) (pow_nonneg hM_nn 3)
      linarith
    have hfinal := mul_le_mul_of_nonneg_left (by linarith : (mH / 2) * N ^ 2 ≤
      2 * (max 1 (8 * MH ^ 5) * (μ * M ^ 2 + M ^ 3))) (show (0 : ℝ) ≤ 2 / mH by positivity)
    have hrL : 2 / mH * (mH / 2 * N ^ 2) = N ^ 2 := by field_simp [hmH.ne']
    have hrR : 2 / mH * (2 * (max 1 (8 * MH ^ 5) * (μ * M ^ 2 + M ^ 3))) =
        K_N * (μ * M ^ 2 + M ^ 3) := by dsimp only [K_N]; ring
    linarith
  -- Step 2: Prove M ≤ (4 / β) * μ by contradiction via bootstrap_negative_contradiction
  have hM_le : M ≤ (4 / β) * μ := by
    by_contra hM_gt
    push Not at hM_gt
    have hM_pos : 0 < M := lt_of_le_of_lt (by positivity) hM_gt
    have hμ_lt_βM : μ < (β / 4) * M := by
      have h1 := mul_lt_mul_of_pos_left hM_gt hβ_pos
      have hr : β * ((4 / β) * μ) = 4 * μ := by field_simp [hβ_pos.ne']
      linarith only [h1, hr]
    have hμ_le_2MH : μ ≤ 2 * MH ^ 5 * M := by
      have h1 := mul_le_mul_of_nonneg_right hβ_b.2 hM_pos.le
      linarith only [hμ_lt_βM, h1]
    have hN2_M3 : N ^ 2 ≤ K_N1 * M ^ 3 := by
      have h1 : μ * M ^ 2 ≤ 2 * MH ^ 5 * M ^ 3 := by
        have ha := mul_le_mul_of_nonneg_right hμ_le_2MH (sq_nonneg M)
        linarith only [ha, show 2 * MH ^ 5 * M * M ^ 2 = 2 * MH ^ 5 * M ^ 3 by ring]
      have h2 := mul_le_mul_of_nonneg_left (by linarith only [h1] : μ * M ^ 2 + M ^ 3 ≤
        (2 * MH ^ 5 + 1) * M ^ 3) hKN_pos.le
      have hr : K_N * ((2 * MH ^ 5 + 1) * M ^ 3) = K_N1 * M ^ 3 := by dsimp only [K_N1]; ring
      linarith only [hN2_le, h2, hr]
    have hN_M32 : N ≤ Real.sqrt K_N1 * M * Real.sqrt M := by
      have hsq : N ^ 2 ≤ (Real.sqrt K_N1 * M * Real.sqrt M) ^ 2 := by
        have hr : (Real.sqrt K_N1 * M * Real.sqrt M) ^ 2 =
            (Real.sqrt K_N1) ^ 2 * M ^ 2 * (Real.sqrt M) ^ 2 := by ring
        rw [hr, Real.sq_sqrt hKN1_pos.le, Real.sq_sqrt hM_pos.le]
        linarith only [hN2_M3, show K_N1 * M ^ 2 * M = K_N1 * M ^ 3 by ring]
      have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq hN_nn, Real.sqrt_sq (by positivity)] at h1
    -- Reduced Hamiltonian error ≤ (β / 32) * M^3
    have hHam_err : C_H * (μ ^ 2 * M ^ 2 + M ^ 4 + (μ + ε) * N ^ 2) ≤ (β / 32) * M ^ 3 := by
      have ht1 : C_H * (μ ^ 2 * M ^ 2) ≤ (mH ^ 5 / 96) * M ^ 3 := by
        have h1 : b_cap ≤ mH ^ 5 / (96 * C_H * (2 * MH ^ 5)) :=
          (min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _)))
        have h2 : C_H * (2 * MH ^ 5) * μ ≤ mH ^ 5 / 96 := by
          have ha := mul_le_mul_of_nonneg_left (hμ_hi.trans h1)
            (show (0 : ℝ) ≤ C_H * (2 * MH ^ 5) by positivity)
          have hr : C_H * (2 * MH ^ 5) * (mH ^ 5 / (96 * C_H * (2 * MH ^ 5))) = mH ^ 5 / 96 := by
            field_simp [hCH_pos.ne', hMH_pos.ne']
          linarith only [ha, hr]
        have h3 : μ ^ 2 * M ^ 2 ≤ 2 * MH ^ 5 * μ * M ^ 3 := by
          have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ_le_2MH hμ_nn)
            (sq_nonneg M)
          linarith only [ha, show μ * μ * M ^ 2 = μ ^ 2 * M ^ 2 by ring,
            show μ * (2 * MH ^ 5 * M) * M ^ 2 = 2 * MH ^ 5 * μ * M ^ 3 by ring]
        have h4 := mul_le_mul_of_nonneg_left h3 hCH_pos.le
        have h5 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hM_pos.le 3)
        have h6 : C_H * (2 * MH ^ 5 * μ * M ^ 3) = C_H * (2 * MH ^ 5) * μ * M ^ 3 := by ring
        linarith only [h4, h5, h6]
      have ht2 : C_H * M ^ 4 ≤ (mH ^ 5 / 96) * M ^ 3 := by
        have h1 : C_H * M ≤ mH ^ 5 / 96 := by
          have ha := mul_le_mul_of_nonneg_left
            (hM_C0ε.trans (mul_le_mul_of_nonneg_left hε_CH hC₀_pos.le)) hCH_pos.le
          have hr : C_H * (C₀ * (mH ^ 5 / (96 * C_H * C₀))) = mH ^ 5 / 96 := by
            field_simp [hCH_pos.ne', hC₀_pos.ne']
          linarith only [ha, hr]
        have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hM_pos.le 3)
        linarith only [h2, show C_H * M * M ^ 3 = C_H * M ^ 4 by ring]
      have ht3 : C_H * ((μ + ε) * N ^ 2) ≤ (mH ^ 5 / 96) * M ^ 3 := by
        have h1 : b_cap ≤ mH ^ 5 / (192 * C_H * K_N1) :=
          (min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_right _ _)))
        have h2 : C_H * (μ + ε) * K_N1 ≤ mH ^ 5 / 96 := by
          have hsum : μ + ε ≤ 2 * (mH ^ 5 / (192 * C_H * K_N1)) := by
            linarith only [hμ_hi, hε_bcap, h1]
          have ha := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ C_H * K_N1 by positivity)
          have hr : C_H * K_N1 * (2 * (mH ^ 5 / (192 * C_H * K_N1))) = mH ^ 5 / 96 := by
            field_simp [hCH_pos.ne', hKN1_pos.ne']; ring
          have hb : C_H * K_N1 * (μ + ε) = C_H * (μ + ε) * K_N1 := by ring
          linarith only [ha, hr, hb]
        have h3 := mul_le_mul_of_nonneg_left hN2_M3 (show (0 : ℝ) ≤ C_H * (μ + ε) by positivity)
        have h4 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hM_pos.le 3)
        have h5 : C_H * (μ + ε) * (K_N1 * M ^ 3) = C_H * (μ + ε) * K_N1 * M ^ 3 := by ring
        linarith only [h3, h4, h5]
      have hβ_le : (mH ^ 5 / 32) * M ^ 3 ≤ (β / 32) * M ^ 3 :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hβ_b.1 (by norm_num))
          (pow_nonneg hM_pos.le 3)
      have hring : C_H * (μ ^ 2 * M ^ 2 + M ^ 4 + (μ + ε) * N ^ 2) =
          C_H * (μ ^ 2 * M ^ 2) + C_H * M ^ 4 + C_H * ((μ + ε) * N ^ 2) := by ring
      linarith only [ht1, ht2, ht3, hβ_le, hring]
    obtain ⟨_, _, hdA, hdP, hA_cont, _, hP_cont, hEA_cont, hEP_cont, hEv_cont⟩ :=
      single_wave_derivs_and_cont hω hs hh
    have hEv_nn : ∀ q : ℝ, 0 ≤ Ev q := fun q ↦ (slice_v1_sq_le_Ev hω hs hmH hHp_b hh q).1
    have hEv_b : ∀ q : ℝ, Ev q ≤ C₀ * ε ^ 2 := fun q ↦
      (hbasic hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_cap hh hsmall q).2.2.2.2.1
    obtain ⟨hEA_int, hEP_int⟩ := bootstrap_step_integrals hMH_pos hν_pos hC₀_pos hCEA_pos hCEP_pos
      hC_sl_pos hKN1_pos hμ_nn hM_pos hN_nn hM_C0 hμ_le_2MH hN2_M3 hN_M32
      hA_cont hP_cont hEA_cont hEP_cont hEv_cont hA_M hP_N hEv_nn hEv_b
      (fun q ↦ hEA_all hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_cap hh hsmall q)
      (fun q ↦ hEP_all hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_cap hh hsmall q)
      (fun q₁ ↦ hslav hω hs hI_lo hI_hi hHp_b hm0_lo hcg1 hcg2 hε₀ hε_sl' hh hsmall q₁)
    have hM_a2 : M ≤ a_cap ^ 2 := by
      have h1 := hM_C0ε.trans (mul_le_mul_of_nonneg_left hε_acap hC₀_pos.le)
      have hr : C₀ * (a_cap ^ 2 / C₀) = a_cap ^ 2 := by field_simp [hC₀_pos.ne']
      linarith only [h1, hr]
    obtain ⟨hN_step, hEP_drift, hEP_mom, hEA_mom⟩ := bootstrap_threshold_checks hmH hm0Min hm0_lo
      hM_pos hCAs_pos hCPs_pos hcP_pos ha_pos hM_a2 rfl hN_M32
    exact bootstrap_step2_contradiction hm0_pos hm0_lo hm0_le hmH hm0Min hβ_b.1 hμ_nn hM_pos rfl
      hμ_lt_βM hA_cont hP_cont hEA_cont hEP_cont hdA hdP rfl hA_M hP_N
      (fun q ↦ (hHam hω hs hI_lo hI_hi hHp_b hm0_lo hcg1 hcg2 hε₀ hε_H' hh hS hsmall
        hM_nn hA_M hN_nn hP_N q).trans hHam_err)
      hEA_int hEP_int hN_step hEP_drift hEP_mom hEA_mom
  -- Step 3: Deduce the three sharp bootstrap conclusions from M ≤ (4 / β) * μ
  have hM_BA : M ≤ B_A * μ := by
    have h1 : 4 / β ≤ B_A := div_le_div_of_nonneg_left (by norm_num) (pow_pos hmH 5) hβ_b.1
    exact hM_le.trans (mul_le_mul_of_nonneg_right h1 hμ_nn)
  have hN2_μ3 : N ^ 2 ≤ L_N * μ ^ 3 := by
    have h1 : μ * M ^ 2 ≤ B_A ^ 2 * μ ^ 3 := by
      have ha := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM_nn hM_BA 2) hμ_nn
      linarith only [ha, show μ * (B_A * μ) ^ 2 = B_A ^ 2 * μ ^ 3 by ring]
    have h2 : M ^ 3 ≤ B_A ^ 3 * μ ^ 3 := by
      have ha := pow_le_pow_left₀ hM_nn hM_BA 3
      linarith only [ha, show (B_A * μ) ^ 3 = B_A ^ 3 * μ ^ 3 by ring]
    have h3 := mul_le_mul_of_nonneg_left (by linarith only [h1, h2] :
      μ * M ^ 2 + M ^ 3 ≤ (B_A ^ 2 + B_A ^ 3) * μ ^ 3) hKN_pos.le
    have hr : K_N * ((B_A ^ 2 + B_A ^ 3) * μ ^ 3) = L_N * μ ^ 3 := by dsimp only [L_N]; ring
    linarith only [hN2_le, h3, hr]
  refine ⟨fun q ↦ (hA_M q).trans hM_le, fun q ↦ ?_, fun q₀ ↦ ?_⟩
  · have hN_le : N ≤ Real.sqrt L_N * μ * Real.sqrt μ := by
      have hsq : N ^ 2 ≤ (Real.sqrt L_N * μ * Real.sqrt μ) ^ 2 := by
        have hr : (Real.sqrt L_N * μ * Real.sqrt μ) ^ 2 =
            (Real.sqrt L_N) ^ 2 * μ ^ 2 * (Real.sqrt μ) ^ 2 := by ring
        rw [hr, Real.sq_sqrt (by positivity), Real.sq_sqrt hμ_nn]
        linarith only [hN2_μ3, show L_N * μ ^ 2 * μ = L_N * μ ^ 3 by ring]
      have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq hN_nn, Real.sqrt_sq (by positivity)] at h1
    have hL_Cb : Real.sqrt L_N ≤ C_b := by
      have hm := le_max_left (Real.sqrt L_N) (C_sl * ν⁻¹ * (B_A ^ 2 + B_A ^ 4 + L_N ^ 2))
      dsimp only [C_b]
      linarith only [hm]
    have hm := mul_le_mul_of_nonneg_right hL_Cb (show (0 : ℝ) ≤ μ * Real.sqrt μ by positivity)
    have hr1 : Real.sqrt L_N * (μ * Real.sqrt μ) = Real.sqrt L_N * μ * Real.sqrt μ := by ring
    have hr2 : C_b * (μ * Real.sqrt μ) = C_b * μ * Real.sqrt μ := by ring
    exact (hP_N q).trans (by linarith only [hN_le, hm, hr1, hr2])
  · have hsl := hslav hω hs hI_lo hI_hi hHp_b hm0_lo hcg1 hcg2 hε₀ hε_sl' hh hsmall q₀
    obtain ⟨_, _, _, _, hA_c, _, hP_c, _, _, _⟩ := single_wave_derivs_and_cont hω hs hh
    have hIw_int : Integrable (fun q : ℝ ↦ expWeight ν (q - q₀)) :=
      integrable_expWeight_shift hν_pos q₀
    have hIw : (∫ q : ℝ, expWeight ν (q - q₀)) = ν⁻¹ := integral_expWeight_shift hν_pos q₀
    have hfun_c : Continuous (fun q : ℝ ↦ μ ^ 2 * A q ^ 2 + A q ^ 4 + P q ^ 4) :=
      ((continuous_const.mul (hA_c.pow 2)).add (hA_c.pow 4)).add (hP_c.pow 4)
    have hpt : ∀ q : ℝ, μ ^ 2 * A q ^ 2 + A q ^ 4 + P q ^ 4 ≤
        (B_A ^ 2 + B_A ^ 4 + L_N ^ 2) * μ ^ 4 := fun q ↦ by
      have hA2 : A q ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hA_M q) 2
      have hA4 : A q ^ 4 ≤ M ^ 4 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hA_M q) 4
        rwa [← abs_pow, abs_of_nonneg (by positivity)] at h
      have hP4 : P q ^ 4 ≤ N ^ 4 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hP_N q) 4
        rwa [← abs_pow, abs_of_nonneg (by positivity)] at h
      have ht1 : μ ^ 2 * A q ^ 2 ≤ B_A ^ 2 * μ ^ 4 := by
        have h1 := mul_le_mul_of_nonneg_left (hA2.trans (pow_le_pow_left₀ hM_nn hM_BA 2))
          (sq_nonneg μ)
        linarith only [h1, show μ ^ 2 * (B_A * μ) ^ 2 = B_A ^ 2 * μ ^ 4 by ring]
      have ht2 : A q ^ 4 ≤ B_A ^ 4 * μ ^ 4 := by
        have h1 := hA4.trans (pow_le_pow_left₀ hM_nn hM_BA 4)
        linarith only [h1, show (B_A * μ) ^ 4 = B_A ^ 4 * μ ^ 4 by ring]
      have ht3 : N ^ 4 ≤ L_N ^ 2 * μ ^ 4 := by
        have h1 := pow_le_pow_left₀ (sq_nonneg N) hN2_μ3 2
        have hμ2 : μ ^ 2 ≤ 1 := by
          have ha := pow_le_pow_left₀ hμ_nn hμ_le1 2; simpa using ha
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ2 (sq_nonneg L_N))
          (pow_nonneg hμ_nn 4)
        linarith only [h1, h2, show (N ^ 2) ^ 2 = N ^ 4 by ring,
          show (L_N * μ ^ 3) ^ 2 = L_N ^ 2 * μ ^ 2 * μ ^ 4 by ring]
      linarith only [ht1, ht2, hP4, ht3]
    have hI_fun : Integrable (fun q : ℝ ↦ expWeight ν (q - q₀) *
        (μ ^ 2 * A q ^ 2 + A q ^ 4 + P q ^ 4)) :=
      integrable_expWeight_shift_mul hν_pos q₀ hfun_c
        ⟨(B_A ^ 2 + B_A ^ 4 + L_N ^ 2) * μ ^ 4, fun q ↦ by
          rw [abs_of_nonneg (by positivity)]; exact hpt q⟩
    have hmono : (∫ q : ℝ, expWeight ν (q - q₀) * (μ ^ 2 * A q ^ 2 + A q ^ 4 + P q ^ 4)) ≤
        (B_A ^ 2 + B_A ^ 4 + L_N ^ 2) * μ ^ 4 * ν⁻¹ := by
      calc (∫ q : ℝ, expWeight ν (q - q₀) * (μ ^ 2 * A q ^ 2 + A q ^ 4 + P q ^ 4))
          ≤ ∫ q : ℝ, ((B_A ^ 2 + B_A ^ 4 + L_N ^ 2) * μ ^ 4) * expWeight ν (q - q₀) :=
            integral_mono hI_fun (hIw_int.const_mul _) fun q ↦ by
              have ha := mul_le_mul_of_nonneg_left (hpt q) (expWeight_nonneg ν (q - q₀))
              linarith only [ha]
        _ = (B_A ^ 2 + B_A ^ 4 + L_N ^ 2) * μ ^ 4 * ν⁻¹ := by
            rw [MeasureTheory.integral_const_mul, hIw]
    have hCb_ge : C_sl * ν⁻¹ * (B_A ^ 2 + B_A ^ 4 + L_N ^ 2) ≤ C_b := by
      have hm := le_max_right (Real.sqrt L_N) (C_sl * ν⁻¹ * (B_A ^ 2 + B_A ^ 4 + L_N ^ 2))
      dsimp only [C_b]
      linarith only [hm]
    have hm1 := mul_le_mul_of_nonneg_left hmono hC_sl_pos.le
    have hm2 := mul_le_mul_of_nonneg_right hCb_ge (pow_nonneg hμ_nn 4)
    have hr : C_sl * ((B_A ^ 2 + B_A ^ 4 + L_N ^ 2) * μ ^ 4 * ν⁻¹) =
        C_sl * ν⁻¹ * (B_A ^ 2 + B_A ^ 4 + L_N ^ 2) * μ ^ 4 := by ring
    exact hsl.trans (by linarith only [hm1, hm2, hr])

end AmplitudeBootstrap

end WaterWave
