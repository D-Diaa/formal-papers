module

public import PaperLib.Analysis.RotationalWaterWaves.CriticalReduction

/-!
# Single-Wave Nonlinear Error Estimates and Pure Transverse Slaving

This module establishes the sharp slice bounds on the single-wave ODE remainders $E_A(q)$ and
$E_P(q)$, the nonlinear flux remainder energy $\int_0^1 (R_1^2 + R_2^2)\,dp$, and the pure
$(A, P)$-controlled exponentially weighted transverse slaving inequality $I_v(q_0) \le
C_{\mathrm{sl}} \int e^{-2\nu|q-q_0|}(\mu^2 A^2 + A^4 + P^4)\,dq$.

## Main declarations

- `WaterWave.single_wave_EA_bound`: sharp slice bound on $|E_A(q)|$.
- `WaterWave.single_wave_EP_bound`: sharp slice bound on $|E_P(q)|$.
- `WaterWave.single_wave_Rsq_bound`: slice bound on $\int_0^1 (R_1^2 + R_2^2)\,dp$ without
  quadratic $\varepsilon^2 (A^2 + P^2)$ leakage.
- `WaterWave.single_wave_pure_slaving`: pure $(A, P)$-controlled exponentially weighted transverse
  slaving inequality.
-/

@[expose] public section

namespace WaterWave

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

section SingleWaveNonlinearBounds

/-- Private helper: $(a + b)^3 \le 4(a^3 + b^3)$ for $a, b \ge 0$. -/
private lemma add_cube_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  have h : 0 ≤ 3 * (a + b) * (a - b) ^ 2 := by positivity
  linarith

/-- Private helper: $(a + b)^4 \le 8(a^4 + b^4)$ for $a, b \ge 0$. -/
private lemma add_pow_four_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h : 0 ≤ (a - b) ^ 2 * (7 * a ^ 2 + 10 * a * b + 7 * b ^ 2) := by positivity
  linarith

/-- Private helper collecting slice continuity and positivity bounds. -/
private lemma slice_setup {mH MH m0Min γ s ε : ℝ} {ω : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hmH : 0 < mH) (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hI_lo : (1 / 2 : ℝ) ≤ laminarDispersionIntegral (vorticityPrimitive ω) s)
    (hHp_b : ∀ p ∈ Icc (0 : ℝ) 1, mH ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
      laminarDerivProfile (vorticityPrimitive ω) s p ≤ MH)
    (hε_hi : ε ≤ min (mH / 2) (min 1 (m0Min * mH ^ 2 / 4)))
    (hh : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) h)
    (q : ℝ) :
    let Ω := vorticityPrimitive ω
    ContinuousOn Ω (Icc (0 : ℝ) 1) ∧ ContinuousOn (laminarDerivProfile Ω s) (Icc (0 : ℝ) 1) ∧
      ContinuousOn (criticalMode Ω s) (Icc (0 : ℝ) 1) ∧ 0 < laminarDispersionIntegral Ω s ∧
      (∀ p ∈ Icc (0 : ℝ) 1, 0 < laminarDerivProfile Ω s p) ∧
      ContinuousOn (stripDerivQ h q) (Icc (0 : ℝ) 1) ∧
      ContinuousOn (stripDerivP h q) (Icc (0 : ℝ) 1) ∧ ε ≤ 1 := by
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  exact ⟨hΩ, continuousOn_laminarDerivProfile hΩ hs, continuousOn_criticalMode hΩ hs,
    by linarith, fun p hp ↦ hmH.trans_le (hHp_b p hp).1, (hh.continuousOn_slice_jet q).2.1,
    (hh.continuousOn_slice_jet q).2.2, hε_hi.trans ((min_le_right _ _).trans (min_le_left _ _))⟩

/-- Sharp slice bound on the amplitude ODE remainder $E_A(q)$:
$|E_A(q)| \le C (|A(q)| |P(q)| + (|A(q)| + |P(q)|) \sqrt{E_v(q)} + E_v(q))$. -/
theorem single_wave_EA_bound {mH MH m0Min : ℝ}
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
        (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
          |h q p - laminarHeightProfile (vorticityPrimitive ω) s p| +
            |stripDerivQ h q p| +
            |stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε) →
        ∀ q : ℝ,
        let Ω := vorticityPrimitive ω
        |waveAmpError Ω s h q| ≤
          C * (|waveAmp Ω s h q| * |waveMomentum Ω s h q| +
            (|waveAmp Ω s h q| + |waveMomentum Ω s h q|) *
              Real.sqrt (waveTransverseEnergy Ω s h q) +
            waveTransverseEnergy Ω s h q) := by
  obtain ⟨C₀, hC₀_pos, hbasic⟩ := single_wave_basic_bounds hmH hMH hm0Min
  have hMH_pos : 0 < MH := hmH.trans_le hMH
  let k : ℝ := 2 / mH ^ 2
  let c1 : ℝ := k * (2 * MH ^ 3 * C₀)
  let c2 : ℝ := k * (2 * MH ^ 3 * (C₀ + Real.sqrt MH) + C₀ * Real.sqrt (MH ^ 3))
  let c3 : ℝ := k * (C₀ * Real.sqrt (MH ^ 3) + MH ^ 2)
  let C : ℝ := max (max c1 c2) c3 + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ c3 := by positivity
    linarith [le_max_right (max c1 c2) c3]
  refine ⟨C, hC_pos, ?_⟩
  intro γ ω hω s hs hI_lo hI_hi hHp_b hm0_lo ε hε₀ hε_hi h hh hsmall q Ω
  obtain ⟨hΩ, hcHp, hcψ, hIpos, hHp_pos, hcQ, hcP, hε_1⟩ :=
    slice_setup hmH hω hs hI_lo hHp_b hε_hi hh q
  obtain ⟨hhp_b, _, _, _, _, hvq_le, hvp_le, hAq_P, _, _⟩ :=
    hbasic hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_hi hh hsmall q
  have hEv_nn : 0 ≤ waveTransverseEnergy Ω s h q := (slice_v1_sq_le_Ev hω hs hmH hHp_b hh q).1
  set A := waveAmp Ω s h q
  set Aq := centerAmp Ω s (stripDerivQ h) q
  set P := waveMomentum Ω s h q
  set Ev := waveTransverseEnergy Ω s h q
  set vq : ℝ → ℝ := fun p ↦ stripDerivQ h q p - Aq * criticalMode Ω s p
  set vp : ℝ → ℝ := fun p ↦ (stripDerivP h q p - laminarDerivProfile Ω s p) -
    A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)
  have hcvq : ContinuousOn vq (Icc (0 : ℝ) 1) := hcQ.sub (continuousOn_const.mul hcψ)
  have hcvp : ContinuousOn vp (Icc (0 : ℝ) 1) :=
    (hcP.sub hcHp).sub (continuousOn_const.mul ((hcHp.pow 3).div_const _))
  have hAq_le : |Aq| ≤ C₀ * (|P| + Real.sqrt Ev) := by
    have hmul : ε * Real.sqrt Ev ≤ Real.sqrt Ev := by nlinarith [Real.sqrt_nonneg Ev]
    nlinarith [hAq_P, hC₀_pos]
  have hvq_int : (∫ p in (0 : ℝ)..1, |vq p|) ≤ Real.sqrt MH * Real.sqrt Ev := by
    have hcs := abs_interval_mul_le_sqrt hcvq.abs (continuousOn_const (c := (1 : ℝ)))
    simp only [mul_one, sq_abs, one_pow, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, Real.sqrt_one] at hcs
    have hnn : 0 ≤ ∫ p in (0 : ℝ)..1, |vq p| := integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
    rw [abs_of_nonneg hnn] at hcs
    rw [← Real.sqrt_mul hMH_pos.le]
    exact hcs.trans (Real.sqrt_le_sqrt hvq_le)
  have hvp_int : (∫ p in (0 : ℝ)..1, |vp p|) ≤ Real.sqrt (MH ^ 3) * Real.sqrt Ev := by
    have hcs := abs_interval_mul_le_sqrt hcvp.abs (continuousOn_const (c := (1 : ℝ)))
    simp only [mul_one, sq_abs, one_pow, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, Real.sqrt_one] at hcs
    have hnn : 0 ≤ ∫ p in (0 : ℝ)..1, |vp p| := integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
    rw [abs_of_nonneg hnn] at hcs
    rw [← Real.sqrt_mul (pow_nonneg hMH_pos.le 3)]
    exact hcs.trans (Real.sqrt_le_sqrt hvp_le)
  have hvqvp_int : (∫ p in (0 : ℝ)..1, |vq p| * |vp p|) ≤ MH ^ 2 * Ev := by
    have hcs := abs_interval_mul_le_sqrt hcvq.abs hcvp.abs
    simp only [sq_abs] at hcs
    have hnn : 0 ≤ ∫ p in (0 : ℝ)..1, |vq p| * |vp p| :=
      integral_nonneg zero_le_one fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [abs_of_nonneg hnn] at hcs
    have hmul := mul_le_mul (Real.sqrt_le_sqrt hvq_le) (Real.sqrt_le_sqrt hvp_le)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsq : Real.sqrt (MH * Ev) * Real.sqrt (MH ^ 3 * Ev) = MH ^ 2 * Ev := by
      rw [← Real.sqrt_mul (by positivity)]
      have heq : MH * Ev * (MH ^ 3 * Ev) = (MH ^ 2 * Ev) ^ 2 := by ring
      rw [heq, Real.sqrt_sq (by positivity)]
    linarith
  have hEA_cont : ContinuousOn (fun p ↦ criticalMode Ω s p *
      (stripDerivQ h q p * (stripDerivP h q p - laminarDerivProfile Ω s p) /
        (stripDerivP h q p * laminarDerivProfile Ω s p))) (Icc (0 : ℝ) 1) :=
    hcψ.mul ((hcQ.mul (hcP.sub hcHp)).div (hcP.mul hcHp) fun _ hp ↦
      mul_ne_zero (hh.stripDerivP_ne_zero hp) (hHp_pos _ hp).ne')
  have hmaj_cont : ContinuousOn (fun p ↦
      k * (2 * MH ^ 3 * |A| * |Aq| + |Aq| * |vp p| + 2 * MH ^ 3 * |A| * |vq p| +
        |vq p| * |vp p|)) (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (((continuousOn_const.add (continuousOn_const.mul hcvp.abs)).add
      (continuousOn_const.mul hcvq.abs)).add (hcvq.abs.mul hcvp.abs))
  have hEA_le : |waveAmpError Ω s h q| ≤
      k * (2 * MH ^ 3 * |A| * |Aq| + |Aq| * (∫ p in (0 : ℝ)..1, |vp p|) +
        2 * MH ^ 3 * |A| * (∫ p in (0 : ℝ)..1, |vq p|) +
        (∫ p in (0 : ℝ)..1, |vq p| * |vp p|)) := by
    have hrhs_eq : k * (2 * MH ^ 3 * |A| * |Aq| + |Aq| * (∫ p in (0 : ℝ)..1, |vp p|) +
        2 * MH ^ 3 * |A| * (∫ p in (0 : ℝ)..1, |vq p|) +
        (∫ p in (0 : ℝ)..1, |vq p| * |vp p|)) =
        ∫ p in (0 : ℝ)..1, k * (2 * MH ^ 3 * |A| * |Aq| + |Aq| * |vp p| +
          2 * MH ^ 3 * |A| * |vq p| + |vq p| * |vp p|) := by
      have i1 : IntervalIntegrable (fun _ : ℝ ↦ 2 * MH ^ 3 * |A| * |Aq|) volume 0 1 :=
        intervalIntegrable_const
      have i2 : IntervalIntegrable (fun p ↦ |Aq| * |vp p|) volume 0 1 :=
        (continuousOn_const.mul hcvp.abs).intervalIntegrable_of_Icc zero_le_one
      have i3 : IntervalIntegrable (fun p ↦ 2 * MH ^ 3 * |A| * |vq p|) volume 0 1 :=
        (continuousOn_const.mul hcvq.abs).intervalIntegrable_of_Icc zero_le_one
      have i4 : IntervalIntegrable (fun p ↦ |vq p| * |vp p|) volume 0 1 :=
        (hcvq.abs.mul hcvp.abs).intervalIntegrable_of_Icc zero_le_one
      rw [intervalIntegral.integral_const_mul, integral_add ((i1.add i2).add i3) i4,
        integral_add (i1.add i2) i3, integral_add i1 i2,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [waveAmpError_apply, hrhs_eq]
    calc |∫ p in (0 : ℝ)..1, criticalMode Ω s p *
          (stripDerivQ h q p * (stripDerivP h q p - laminarDerivProfile Ω s p) /
            (stripDerivP h q p * laminarDerivProfile Ω s p))|
        ≤ ∫ p in (0 : ℝ)..1, |criticalMode Ω s p *
            (stripDerivQ h q p * (stripDerivP h q p - laminarDerivProfile Ω s p) /
              (stripDerivP h q p * laminarDerivProfile Ω s p))| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ p in (0 : ℝ)..1, k * (2 * MH ^ 3 * |A| * |Aq| + |Aq| * |vp p| +
            2 * MH ^ 3 * |A| * |vq p| + |vq p| * |vp p|) := by
          refine integral_mono_on zero_le_one
            (hEA_cont.abs.intervalIntegrable_of_Icc zero_le_one)
            (hmaj_cont.intervalIntegrable_of_Icc zero_le_one) fun p hp ↦ ?_
          have hψb : criticalMode Ω s p ∈ Icc (0 : ℝ) 1 := criticalMode_mem_Icc hΩ hs hp
          have hhp_pos : 0 < stripDerivP h q p := by linarith [(hhp_b p hp).1]
          rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_nonneg hψb.1,
            abs_of_pos hhp_pos, abs_of_pos (hHp_pos p hp)]
          have hwq_le : |stripDerivQ h q p| ≤ |Aq| + |vq p| := by
            have heq : stripDerivQ h q p = Aq * criticalMode Ω s p + vq p := by
              dsimp only [vq]; ring
            rw [heq]
            have h1 := abs_add_le (Aq * criticalMode Ω s p) (vq p)
            rw [abs_mul, abs_of_nonneg hψb.1] at h1
            have h2 : |Aq| * criticalMode Ω s p ≤ |Aq| * 1 :=
              mul_le_mul_of_nonneg_left hψb.2 (abs_nonneg Aq)
            linarith
          have hwp_le : |stripDerivP h q p - laminarDerivProfile Ω s p| ≤
              2 * MH ^ 3 * |A| + |vp p| := by
            have heq : stripDerivP h q p - laminarDerivProfile Ω s p =
                A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s) + vp p := by
              dsimp only [vp]; ring
            rw [heq]
            have h1 := abs_add_le (A * ((laminarDerivProfile Ω s p) ^ 3 /
              laminarDispersionIntegral Ω s)) (vp p)
            have hrat : (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s ≤
                2 * MH ^ 3 := by
              rw [div_le_iff₀ hIpos]
              have h3 : (laminarDerivProfile Ω s p) ^ 3 ≤ MH ^ 3 :=
                pow_le_pow_left₀ (hHp_pos p hp).le (hHp_b p hp).2 3
              have hm := mul_le_mul_of_nonneg_left hI_lo (show (0 : ℝ) ≤ 2 * MH ^ 3 by positivity)
              linarith
            have hrat_nn : 0 ≤ (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s :=
              div_nonneg (pow_nonneg (hHp_pos p hp).le 3) hIpos.le
            rw [abs_mul, abs_of_nonneg hrat_nn] at h1
            have hm := mul_le_mul_of_nonneg_left hrat (abs_nonneg A)
            linarith
          have hprod : |stripDerivQ h q p| * |stripDerivP h q p - laminarDerivProfile Ω s p| ≤
              2 * MH ^ 3 * |A| * |Aq| + |Aq| * |vp p| + 2 * MH ^ 3 * |A| * |vq p| +
                |vq p| * |vp p| := by
            have h := mul_le_mul hwq_le hwp_le (abs_nonneg _) (by positivity)
            linarith
          have hden : mH ^ 2 / 2 ≤ stripDerivP h q p * laminarDerivProfile Ω s p := by
            have := mul_le_mul (hhp_b p hp).1 (hHp_b p hp).1 hmH.le hhp_pos.le
            linarith
          have hdiv := div_le_div₀ (by positivity) hprod (by positivity) hden
          have hdivk : ∀ x : ℝ, x / (mH ^ 2 / 2) = k * x := fun x ↦ by
            dsimp only [k]; field_simp [hmH.ne']
          have hdiv' : |stripDerivQ h q p| * |stripDerivP h q p - laminarDerivProfile Ω s p| /
              (stripDerivP h q p * laminarDerivProfile Ω s p) ≤
              k * (2 * MH ^ 3 * |A| * |Aq| + |Aq| * |vp p| + 2 * MH ^ 3 * |A| * |vq p| +
                |vq p| * |vp p|) := by rw [← hdivk]; exact hdiv
          have hnn : 0 ≤ |stripDerivQ h q p| * |stripDerivP h q p - laminarDerivProfile Ω s p| /
              (stripDerivP h q p * laminarDerivProfile Ω s p) :=
            div_nonneg (by positivity) (mul_nonneg hhp_pos.le (hHp_pos p hp).le)
          have hmul := mul_le_mul hψb.2 hdiv' hnn zero_le_one
          linarith
  have hstep : k * (2 * MH ^ 3 * |A| * |Aq| + |Aq| * (∫ p in (0 : ℝ)..1, |vp p|) +
      2 * MH ^ 3 * |A| * (∫ p in (0 : ℝ)..1, |vq p|) + (∫ p in (0 : ℝ)..1, |vq p| * |vp p|)) ≤
      c1 * (|A| * |P|) + c2 * ((|A| + |P|) * Real.sqrt Ev) + c3 * Ev := by
    have hk_nn : 0 ≤ k := by positivity
    have h1 : 2 * MH ^ 3 * |A| * |Aq| ≤ 2 * MH ^ 3 * C₀ * (|A| * |P| + |A| * Real.sqrt Ev) := by
      have := mul_le_mul_of_nonneg_left hAq_le (show (0 : ℝ) ≤ 2 * MH ^ 3 * |A| by positivity)
      linarith
    have h2 : |Aq| * (∫ p in (0 : ℝ)..1, |vp p|) ≤
        C₀ * Real.sqrt (MH ^ 3) * (|P| * Real.sqrt Ev + Ev) := by
      have ha := mul_le_mul hAq_le hvp_int (integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _)
        (by positivity)
      have hsq : Real.sqrt Ev * Real.sqrt Ev = Ev := Real.mul_self_sqrt hEv_nn
      calc |Aq| * (∫ p in (0 : ℝ)..1, |vp p|)
          ≤ C₀ * (|P| + Real.sqrt Ev) * (Real.sqrt (MH ^ 3) * Real.sqrt Ev) := ha
        _ = C₀ * Real.sqrt (MH ^ 3) * (|P| * Real.sqrt Ev + Real.sqrt Ev * Real.sqrt Ev) := by ring
        _ = C₀ * Real.sqrt (MH ^ 3) * (|P| * Real.sqrt Ev + Ev) := by rw [hsq]
    have h3 : 2 * MH ^ 3 * |A| * (∫ p in (0 : ℝ)..1, |vq p|) ≤
        2 * MH ^ 3 * Real.sqrt MH * (|A| * Real.sqrt Ev) := by
      have := mul_le_mul_of_nonneg_left hvq_int (show (0 : ℝ) ≤ 2 * MH ^ 3 * |A| by positivity)
      linarith
    have hcomb : 2 * MH ^ 3 * |A| * |Aq| + |Aq| * (∫ p in (0 : ℝ)..1, |vp p|) +
        2 * MH ^ 3 * |A| * (∫ p in (0 : ℝ)..1, |vq p|) + (∫ p in (0 : ℝ)..1, |vq p| * |vp p|) ≤
        (2 * MH ^ 3 * C₀) * (|A| * |P|) +
        (2 * MH ^ 3 * (C₀ + Real.sqrt MH) + C₀ * Real.sqrt (MH ^ 3)) *
          ((|A| + |P|) * Real.sqrt Ev) +
        (C₀ * Real.sqrt (MH ^ 3) + MH ^ 2) * Ev := by
      have hA_nn : 0 ≤ |A| * Real.sqrt Ev := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
      have hP_nn : 0 ≤ |P| * Real.sqrt Ev := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
      have ha1 := mul_le_mul_of_nonneg_left (show |A| * Real.sqrt Ev ≤ (|A| + |P|) * Real.sqrt Ev by
        linarith) (show (0 : ℝ) ≤ 2 * MH ^ 3 * (C₀ + Real.sqrt MH) by positivity)
      have ha2 := mul_le_mul_of_nonneg_left (show |P| * Real.sqrt Ev ≤ (|A| + |P|) * Real.sqrt Ev by
        linarith) (show (0 : ℝ) ≤ C₀ * Real.sqrt (MH ^ 3) by positivity)
      linarith [h1, h2, h3, hvqvp_int]
    have hmul := mul_le_mul_of_nonneg_left hcomb hk_nn
    dsimp only [c1, c2, c3]; linarith
  have hc1_le : c1 ≤ C := by
    dsimp only [C]; linarith [le_max_left c1 c2, le_max_left (max c1 c2) c3]
  have hc2_le : c2 ≤ C := by
    dsimp only [C]; linarith [le_max_right c1 c2, le_max_left (max c1 c2) c3]
  have hc3_le : c3 ≤ C := by dsimp only [C]; linarith [le_max_right (max c1 c2) c3]
  have hfinal : c1 * (|A| * |P|) + c2 * ((|A| + |P|) * Real.sqrt Ev) + c3 * Ev ≤
      C * (|A| * |P| + (|A| + |P|) * Real.sqrt Ev + Ev) := by
    have h1 := mul_le_mul_of_nonneg_right hc1_le (mul_nonneg (abs_nonneg A) (abs_nonneg P))
    have h2 := mul_le_mul_of_nonneg_right hc2_le
      (mul_nonneg (add_nonneg (abs_nonneg A) (abs_nonneg P)) (Real.sqrt_nonneg Ev))
    have h3 := mul_le_mul_of_nonneg_right hc3_le hEv_nn
    linarith
  exact (hEA_le.trans hstep).trans hfinal

/-- Sharp slice bound on the momentum ODE remainder $E_P(q)$:
$|E_P(q)| \le C ((\mu + |A(q)|)\sqrt{E_v(q)} + E_v(q) + |A(q)|^3 + P(q)^2)$. -/
theorem single_wave_EP_bound {mH MH m0Min : ℝ}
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
        (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
          |h q p - laminarHeightProfile (vorticityPrimitive ω) s p| +
            |stripDerivQ h q p| +
            |stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε) →
        ∀ q : ℝ,
        let Ω := vorticityPrimitive ω
        |waveMomError Ω s h q| ≤
          C * ((criticalExcess Ω s + |waveAmp Ω s h q|) *
              Real.sqrt (waveTransverseEnergy Ω s h q) +
            waveTransverseEnergy Ω s h q + |waveAmp Ω s h q| ^ 3 +
            waveMomentum Ω s h q ^ 2) := by
  obtain ⟨C₀, hC₀_pos, hbasic⟩ := single_wave_basic_bounds hmH hMH hm0Min
  have hMH_pos : 0 < MH := hmH.trans_le hMH
  let Mvp : ℝ := 1 + 2 * MH ^ 3 * C₀
  let k1 : ℝ := 2 * MH ^ 3 * (3 / (2 * mH ^ 4))
  let k2 : ℝ := 2 * MH ^ 3 * ((4 * MH + 3) / (mH ^ 6 / 2))
  let k3 : ℝ := 2 * MH ^ 3 * (2 / mH ^ 2)
  let cSqrt : ℝ := Real.sqrt (MH ^ 3) + k1 * (4 * MH ^ 3 * Real.sqrt (MH ^ 3))
  let cEv : ℝ := k1 * MH ^ 3 + k2 * (4 * Mvp * MH ^ 3) + k3 * C₀
  let cA3 : ℝ := k2 * (32 * MH ^ 9)
  let cP2 : ℝ := k3 * C₀
  let C : ℝ := max (max cSqrt cEv) (max cA3 cP2) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ cP2 := by positivity
    linarith [le_max_right cA3 cP2, le_max_right (max cSqrt cEv) (max cA3 cP2)]
  refine ⟨C, hC_pos, ?_⟩
  intro γ ω hω s hs hI_lo hI_hi hHp_b hm0_lo ε hε₀ hε_hi h hh hsmall q Ω
  obtain ⟨hΩ, hcHp, _, hIpos, hHp_pos, hcQ, hcP, hε_1⟩ :=
    slice_setup hmH hω hs hI_lo hHp_b hε_hi hh q
  obtain ⟨hhp_b, hA_b, _, _, _, _, hvp_le, _, hwq_sq, _⟩ :=
    hbasic hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_hi hh hsmall q
  obtain ⟨hEv_nn, hv1_sq⟩ := slice_v1_sq_le_Ev hω hs hmH hHp_b hh q
  set A := waveAmp Ω s h q
  set P := waveMomentum Ω s h q
  set Ev := waveTransverseEnergy Ω s h q
  set μ := criticalExcess Ω s
  set vp : ℝ → ℝ := fun p ↦ (stripDerivP h q p - laminarDerivProfile Ω s p) -
    A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)
  have hμ_nn : 0 ≤ μ := by
    dsimp only [μ]; rw [criticalExcess_apply]
    have : 1 ≤ (laminarDispersionIntegral Ω s)⁻¹ := one_le_inv₀ hIpos |>.mpr hI_hi
    linarith
  have hcvp : ContinuousOn vp (Icc (0 : ℝ) 1) :=
    (hcP.sub hcHp).sub (continuousOn_const.mul ((hcHp.pow 3).div_const _))
  have hv1_abs : |μ * transversePart Ω s (fun x p ↦ h x p - laminarHeightProfile Ω s p) q 1| ≤
      Real.sqrt (MH ^ 3) * (μ * Real.sqrt Ev) := by
    rw [abs_mul, abs_of_nonneg hμ_nn]
    have h1 : |transversePart Ω s (fun x p ↦ h x p - laminarHeightProfile Ω s p) q 1| ≤
        Real.sqrt (MH ^ 3) * Real.sqrt Ev := by
      rw [← Real.sqrt_mul (pow_nonneg hMH_pos.le 3), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hv1_sq
    have hm := mul_le_mul_of_nonneg_left h1 hμ_nn
    linarith
  have hvp_int : (∫ p in (0 : ℝ)..1, |vp p|) ≤ Real.sqrt (MH ^ 3) * Real.sqrt Ev := by
    have hcs := abs_interval_mul_le_sqrt hcvp.abs (continuousOn_const (c := (1 : ℝ)))
    simp only [mul_one, sq_abs, one_pow, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, Real.sqrt_one] at hcs
    have hnn : 0 ≤ ∫ p in (0 : ℝ)..1, |vp p| := integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
    rw [abs_of_nonneg hnn] at hcs
    rw [← Real.sqrt_mul (pow_nonneg hMH_pos.le 3)]
    exact hcs.trans (Real.sqrt_le_sqrt hvp_le)
  have hF_cont : ContinuousOn (fun p ↦ (laminarDerivProfile Ω s p) ^ 3 /
      laminarDispersionIntegral Ω s *
        (djQuadFlux Ω s p (stripDerivQ h q p) (stripDerivP h q p - laminarDerivProfile Ω s p) -
          (3 / 2 : ℝ) * A ^ 2 *
            ((laminarDerivProfile Ω s p) ^ 2 / (laminarDispersionIntegral Ω s) ^ 2)))
      (Icc (0 : ℝ) 1) := by
    have hcwp : ContinuousOn (fun p ↦ stripDerivP h q p - laminarDerivProfile Ω s p) (Icc 0 1) :=
      hcP.sub hcHp
    have hdj : ContinuousOn (fun p ↦ djQuadFlux Ω s p (stripDerivQ h q p)
        (stripDerivP h q p - laminarDerivProfile Ω s p)) (Icc (0 : ℝ) 1) := by
      have hden1 : ∀ p ∈ Icc (0 : ℝ) 1,
          2 * (laminarDerivProfile Ω s p + (stripDerivP h q p - laminarDerivProfile Ω s p)) ^ 2 *
            (laminarDerivProfile Ω s p) ^ 3 ≠ 0 := fun p hp ↦ by
        rw [add_sub_cancel]
        exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 (hh.stripDerivP_ne_zero hp)))
          (pow_ne_zero 3 (hHp_pos p hp).ne')
      have hden2 : ∀ p ∈ Icc (0 : ℝ) 1,
          2 * (laminarDerivProfile Ω s p + (stripDerivP h q p - laminarDerivProfile Ω s p)) ^ 2 ≠
            0 := fun p hp ↦ by
        rw [add_sub_cancel]
        exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (hh.stripDerivP_ne_zero hp))
      exact (((hcwp.pow 2).mul ((continuousOn_const.mul hcHp).add
        (continuousOn_const.mul hcwp))).div
        ((continuousOn_const.mul ((hcHp.add hcwp).pow 2)).mul (hcHp.pow 3)) hden1).add
        ((hcQ.pow 2).div (continuousOn_const.mul ((hcHp.add hcwp).pow 2)) hden2)
    exact ((hcHp.pow 3).div_const _).mul
      (hdj.sub (continuousOn_const.mul ((hcHp.pow 2).div_const _)))
  have hmaj_cont : ContinuousOn (fun p ↦
      k1 * (vp p ^ 2 + 4 * MH ^ 3 * |A| * |vp p|) +
      k2 * (32 * MH ^ 9 * |A| ^ 3 + 4 * Mvp * vp p ^ 2) +
      k3 * (stripDerivQ h q p) ^ 2) (Icc (0 : ℝ) 1) :=
    ((continuousOn_const.mul ((hcvp.pow 2).add (continuousOn_const.mul hcvp.abs))).add
      (continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul (hcvp.pow 2))))).add
      (continuousOn_const.mul (hcQ.pow 2))
  have hint_le : |∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p) ^ 3 /
      laminarDispersionIntegral Ω s *
        (djQuadFlux Ω s p (stripDerivQ h q p) (stripDerivP h q p - laminarDerivProfile Ω s p) -
          (3 / 2 : ℝ) * A ^ 2 *
            ((laminarDerivProfile Ω s p) ^ 2 / (laminarDispersionIntegral Ω s) ^ 2))| ≤
      k1 * (MH ^ 3 * Ev + 4 * MH ^ 3 * |A| * (Real.sqrt (MH ^ 3) * Real.sqrt Ev)) +
      k2 * (32 * MH ^ 9 * |A| ^ 3 + 4 * Mvp * (MH ^ 3 * Ev)) +
      k3 * (C₀ * (P ^ 2 + Ev)) := by
    have hpt : ∀ p ∈ Icc (0 : ℝ) 1,
        |(laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s *
          (djQuadFlux Ω s p (stripDerivQ h q p) (stripDerivP h q p - laminarDerivProfile Ω s p) -
            (3 / 2 : ℝ) * A ^ 2 *
              ((laminarDerivProfile Ω s p) ^ 2 / (laminarDispersionIntegral Ω s) ^ 2))| ≤
        k1 * (vp p ^ 2 + 4 * MH ^ 3 * |A| * |vp p|) +
        k2 * (32 * MH ^ 9 * |A| ^ 3 + 4 * Mvp * vp p ^ 2) +
        k3 * (stripDerivQ h q p) ^ 2 := fun p hp ↦ by
      have hHp : 0 < laminarDerivProfile Ω s p := hHp_pos p hp
      have hIpos' : 0 < laminarDispersionIntegral Ω s := hIpos
      have hhp_pos : 0 < stripDerivP h q p := by linarith [(hhp_b p hp).1]
      have hwp_sm : |stripDerivP h q p - laminarDerivProfile Ω s p| ≤ 1 := by
        have hlt := hsmall q p hp
        linarith [abs_nonneg (h q p - laminarHeightProfile Ω s p), abs_nonneg (stripDerivQ h q p)]
      have hrat : (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s ≤ 2 * MH ^ 3 := by
        rw [div_le_iff₀ hIpos']
        have h3 : (laminarDerivProfile Ω s p) ^ 3 ≤ MH ^ 3 :=
          pow_le_pow_left₀ hHp.le (hHp_b p hp).2 3
        have hm := mul_le_mul_of_nonneg_left hI_lo (show (0 : ℝ) ≤ 2 * MH ^ 3 by positivity)
        linarith
      have hrat_nn : 0 ≤ (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s :=
        div_nonneg (pow_nonneg hHp.le 3) hIpos'.le
      set wp := stripDerivP h q p - laminarDerivProfile Ω s p
      set wq := stripDerivQ h q p
      have hhp_eq : laminarDerivProfile Ω s p + wp = stripDerivP h q p := by dsimp only [wp]; ring
      have hident : djQuadFlux Ω s p wq wp -
          (3 / 2 : ℝ) * A ^ 2 * ((laminarDerivProfile Ω s p) ^ 2 /
            (laminarDispersionIntegral Ω s) ^ 2) =
          3 / (2 * (laminarDerivProfile Ω s p) ^ 4) *
            (vp p * (vp p + 2 * A * ((laminarDerivProfile Ω s p) ^ 3 /
              laminarDispersionIntegral Ω s))) -
          wp ^ 3 * (4 * laminarDerivProfile Ω s p + 3 * wp) /
            (2 * (stripDerivP h q p) ^ 2 * (laminarDerivProfile Ω s p) ^ 4) +
          wq ^ 2 / (2 * (stripDerivP h q p) ^ 2) := by
        rw [djQuadFlux_apply, hhp_eq]; dsimp only [vp]
        field_simp [hHp.ne', hhp_pos.ne', hIpos'.ne']; ring
      rw [hident, abs_mul, abs_of_nonneg hrat_nn]
      have ht1 : |3 / (2 * (laminarDerivProfile Ω s p) ^ 4) *
          (vp p * (vp p + 2 * A * ((laminarDerivProfile Ω s p) ^ 3 /
            laminarDispersionIntegral Ω s)))| ≤
          (3 / (2 * mH ^ 4)) * (vp p ^ 2 + 4 * MH ^ 3 * |A| * |vp p|) := by
        rw [abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 3 / (2 * (laminarDerivProfile Ω s p) ^ 4)),
          abs_mul]
        have hcoef : 3 / (2 * (laminarDerivProfile Ω s p) ^ 4) ≤ 3 / (2 * mH ^ 4) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmH.le (hHp_b p hp).1 4) zero_le_two)
        have hfac : |vp p + 2 * A * ((laminarDerivProfile Ω s p) ^ 3 /
            laminarDispersionIntegral Ω s)| ≤ |vp p| + 4 * MH ^ 3 * |A| := by
          have h1 := abs_add_le (vp p)
            (2 * A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s))
          rw [abs_mul (2 * A), abs_mul 2 A, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_nonneg hrat_nn] at h1
          have hm := mul_le_mul_of_nonneg_left hrat (show (0 : ℝ) ≤ 2 * |A| by positivity)
          linarith
        have hmul := mul_le_mul_of_nonneg_left hfac (abs_nonneg (vp p))
        have hsq : |vp p| * (|vp p| + 4 * MH ^ 3 * |A|) = vp p ^ 2 + 4 * MH ^ 3 * |A| * |vp p| := by
          rw [mul_add, ← sq, sq_abs]; ring
        exact (mul_le_mul hcoef (by linarith) (by positivity) (by positivity))
      have ht2 : |wp ^ 3 * (4 * laminarDerivProfile Ω s p + 3 * wp) /
          (2 * (stripDerivP h q p) ^ 2 * (laminarDerivProfile Ω s p) ^ 4)| ≤
          ((4 * MH + 3) / (mH ^ 6 / 2)) * (32 * MH ^ 9 * |A| ^ 3 + 4 * Mvp * vp p ^ 2) := by
        rw [abs_div, abs_mul, abs_pow,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * (stripDerivP h q p) ^ 2 *
            (laminarDerivProfile Ω s p) ^ 4)]
        have hlin : |4 * laminarDerivProfile Ω s p + 3 * wp| ≤ 4 * MH + 3 := by
          have h1 := abs_add_le (4 * laminarDerivProfile Ω s p) (3 * wp)
          rw [abs_mul 4, abs_mul 3, abs_of_pos (by norm_num : (0 : ℝ) < 4),
            abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hHp] at h1
          linarith [(hHp_b p hp).2]
        have hden : mH ^ 6 / 2 ≤ 2 * (stripDerivP h q p) ^ 2 * (laminarDerivProfile Ω s p) ^ 4 := by
          have h1 : (mH / 2) ^ 2 ≤ (stripDerivP h q p) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (hhp_b p hp).1 2
          have h2 : mH ^ 4 ≤ (laminarDerivProfile Ω s p) ^ 4 :=
            pow_le_pow_left₀ hmH.le (hHp_b p hp).1 4
          have h3 := mul_le_mul h1 h2 (by positivity) (sq_nonneg _)
          linarith [show 2 * ((mH / 2) ^ 2 * mH ^ 4) = mH ^ 6 / 2 by ring]
        have hwp_tri : |wp| ≤ 2 * MH ^ 3 * |A| + |vp p| := by
          have heq : wp = A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s) +
              vp p := by dsimp only [vp, wp]; ring
          rw [heq]
          have h1 := abs_add_le (A * ((laminarDerivProfile Ω s p) ^ 3 /
            laminarDispersionIntegral Ω s)) (vp p)
          rw [abs_mul, abs_of_nonneg hrat_nn] at h1
          have hm := mul_le_mul_of_nonneg_left hrat (abs_nonneg A)
          linarith
        have hvp_bdd : |vp p| ≤ Mvp := by
          have h1 := abs_sub wp (A * ((laminarDerivProfile Ω s p) ^ 3 /
            laminarDispersionIntegral Ω s))
          rw [abs_mul, abs_of_nonneg hrat_nn] at h1
          have hA_le1 : |A| ≤ C₀ :=
            hA_b.trans (by have := mul_le_mul_of_nonneg_left hε_1 hC₀_pos.le; linarith)
          have hm := mul_le_mul hA_le1 hrat hrat_nn hC₀_pos.le
          have heq : C₀ * (2 * MH ^ 3) = 2 * MH ^ 3 * C₀ := by ring
          dsimp only [vp, Mvp]; linarith
        have hwp3 : |wp| ^ 3 ≤ 32 * MH ^ 9 * |A| ^ 3 + 4 * Mvp * vp p ^ 2 := by
          have h1 : |wp| ^ 3 ≤ (2 * MH ^ 3 * |A| + |vp p|) ^ 3 :=
            pow_le_pow_left₀ (abs_nonneg _) hwp_tri 3
          have h2 := add_cube_le (show (0 : ℝ) ≤ 2 * MH ^ 3 * |A| by positivity) (abs_nonneg (vp p))
          have h3 : |vp p| ^ 3 ≤ Mvp * vp p ^ 2 := by
            have heq : |vp p| ^ 3 = |vp p| * vp p ^ 2 := by rw [pow_succ', sq_abs]
            rw [heq]; exact mul_le_mul_of_nonneg_right hvp_bdd (sq_nonneg _)
          have h4 : 4 * (2 * MH ^ 3 * |A|) ^ 3 = 32 * MH ^ 9 * |A| ^ 3 := by ring
          linarith
        have hnum := mul_le_mul hwp3 hlin (abs_nonneg _) (by positivity)
        have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
        have hr : (32 * MH ^ 9 * |A| ^ 3 + 4 * Mvp * vp p ^ 2) * (4 * MH + 3) / (mH ^ 6 / 2) =
            ((4 * MH + 3) / (mH ^ 6 / 2)) * (32 * MH ^ 9 * |A| ^ 3 + 4 * Mvp * vp p ^ 2) := by
          ring
        linarith
      have ht3 : |wq ^ 2 / (2 * (stripDerivP h q p) ^ 2)| ≤ (2 / mH ^ 2) * wq ^ 2 := by
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ wq ^ 2 / (2 * (stripDerivP h q p) ^ 2))]
        have hden : mH ^ 2 / 2 ≤ 2 * (stripDerivP h q p) ^ 2 := by
          have h1 : (mH / 2) ^ 2 ≤ (stripDerivP h q p) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (hhp_b p hp).1 2
          linarith [show 2 * (mH / 2) ^ 2 = mH ^ 2 / 2 by ring]
        have hdiv := div_le_div_of_nonneg_left (sq_nonneg wq) (by positivity) hden
        have hr : wq ^ 2 / (mH ^ 2 / 2) = (2 / mH ^ 2) * wq ^ 2 := by
          rw [div_div_eq_mul_div, div_mul_eq_mul_div, mul_comm]
        linarith
      have htri1 := abs_add_le
        (3 / (2 * (laminarDerivProfile Ω s p) ^ 4) *
          (vp p * (vp p + 2 * A * ((laminarDerivProfile Ω s p) ^ 3 /
            laminarDispersionIntegral Ω s))) -
          wp ^ 3 * (4 * laminarDerivProfile Ω s p + 3 * wp) /
            (2 * (stripDerivP h q p) ^ 2 * (laminarDerivProfile Ω s p) ^ 4))
        (wq ^ 2 / (2 * (stripDerivP h q p) ^ 2))
      have htri2 := abs_sub
        (3 / (2 * (laminarDerivProfile Ω s p) ^ 4) *
          (vp p * (vp p + 2 * A * ((laminarDerivProfile Ω s p) ^ 3 /
            laminarDispersionIntegral Ω s))))
        (wp ^ 3 * (4 * laminarDerivProfile Ω s p + 3 * wp) /
          (2 * (stripDerivP h q p) ^ 2 * (laminarDerivProfile Ω s p) ^ 4))
      have hsum_le : |3 / (2 * (laminarDerivProfile Ω s p) ^ 4) *
          (vp p * (vp p + 2 * A * ((laminarDerivProfile Ω s p) ^ 3 /
            laminarDispersionIntegral Ω s))) -
          wp ^ 3 * (4 * laminarDerivProfile Ω s p + 3 * wp) /
            (2 * (stripDerivP h q p) ^ 2 * (laminarDerivProfile Ω s p) ^ 4) +
          wq ^ 2 / (2 * (stripDerivP h q p) ^ 2)| ≤
          (3 / (2 * mH ^ 4)) * (vp p ^ 2 + 4 * MH ^ 3 * |A| * |vp p|) +
          ((4 * MH + 3) / (mH ^ 6 / 2)) * (32 * MH ^ 9 * |A| ^ 3 + 4 * Mvp * vp p ^ 2) +
          (2 / mH ^ 2) * wq ^ 2 := by linarith
      have hmul := mul_le_mul hrat hsum_le (abs_nonneg _) (by positivity)
      dsimp only [k1, k2, k3]; linarith
    have hint1 : |∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p) ^ 3 /
        laminarDispersionIntegral Ω s *
          (djQuadFlux Ω s p (stripDerivQ h q p) (stripDerivP h q p - laminarDerivProfile Ω s p) -
            (3 / 2 : ℝ) * A ^ 2 *
              ((laminarDerivProfile Ω s p) ^ 2 / (laminarDispersionIntegral Ω s) ^ 2))| ≤
        ∫ p in (0 : ℝ)..1, (k1 * (vp p ^ 2 + 4 * MH ^ 3 * |A| * |vp p|) +
          k2 * (32 * MH ^ 9 * |A| ^ 3 + 4 * Mvp * vp p ^ 2) +
          k3 * (stripDerivQ h q p) ^ 2) :=
      (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
        (integral_mono_on zero_le_one (hF_cont.abs.intervalIntegrable_of_Icc zero_le_one)
          (hmaj_cont.intervalIntegrable_of_Icc zero_le_one) hpt)
    have hvp2_i : IntervalIntegrable (fun p ↦ vp p ^ 2) volume 0 1 :=
      (hcvp.pow 2).intervalIntegrable_of_Icc zero_le_one
    have hvpa_i : IntervalIntegrable (fun p ↦ 4 * MH ^ 3 * |A| * |vp p|) volume 0 1 :=
      (continuousOn_const.mul hcvp.abs).intervalIntegrable_of_Icc zero_le_one
    have hwq2_i : IntervalIntegrable (fun p ↦ (stripDerivQ h q p) ^ 2) volume 0 1 :=
      (hcQ.pow 2).intervalIntegrable_of_Icc zero_le_one
    have heval : (∫ p in (0 : ℝ)..1, (k1 * (vp p ^ 2 + 4 * MH ^ 3 * |A| * |vp p|) +
        k2 * (32 * MH ^ 9 * |A| ^ 3 + 4 * Mvp * vp p ^ 2) +
        k3 * (stripDerivQ h q p) ^ 2)) =
        k1 * ((∫ p in (0 : ℝ)..1, vp p ^ 2) + 4 * MH ^ 3 * |A| * (∫ p in (0 : ℝ)..1, |vp p|)) +
        k2 * (32 * MH ^ 9 * |A| ^ 3 + 4 * Mvp * (∫ p in (0 : ℝ)..1, vp p ^ 2)) +
        k3 * (∫ p in (0 : ℝ)..1, (stripDerivQ h q p) ^ 2) := by
      rw [integral_add (((hvp2_i.add hvpa_i).const_mul k1).add
          ((intervalIntegrable_const.add (hvp2_i.const_mul (4 * Mvp))).const_mul k2))
          (hwq2_i.const_mul k3),
        integral_add ((hvp2_i.add hvpa_i).const_mul k1)
          ((intervalIntegrable_const.add (hvp2_i.const_mul (4 * Mvp))).const_mul k2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_add hvp2_i hvpa_i,
        integral_add intervalIntegrable_const (hvp2_i.const_mul (4 * Mvp)),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [heval] at hint1
    have h1 := mul_le_mul_of_nonneg_left hvp_int (show (0 : ℝ) ≤ 4 * MH ^ 3 * |A| by positivity)
    have h2 := mul_le_mul_of_nonneg_left hvp_le (show (0 : ℝ) ≤ 4 * Mvp by positivity)
    have hk1 := mul_le_mul_of_nonneg_left (add_le_add hvp_le h1) (show (0 : ℝ) ≤ k1 by positivity)
    have hk2 := mul_le_mul_of_nonneg_left
      (add_le_add_left h2 (32 * MH ^ 9 * |A| ^ 3)) (show (0 : ℝ) ≤ k2 by positivity)
    have hk3 := mul_le_mul_of_nonneg_left hwq_sq (show (0 : ℝ) ≤ k3 by positivity)
    linarith
  have hEP_tri : |waveMomError Ω s h q| ≤
      |μ * transversePart Ω s (fun x p ↦ h x p - laminarHeightProfile Ω s p) q 1| +
      |∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s *
        (djQuadFlux Ω s p (stripDerivQ h q p) (stripDerivP h q p - laminarDerivProfile Ω s p) -
          (3 / 2 : ℝ) * A ^ 2 *
            ((laminarDerivProfile Ω s p) ^ 2 / (laminarDispersionIntegral Ω s) ^ 2))| := by
    rw [waveMomError_apply]; exact abs_sub _ _
  have hcSqrt_le : cSqrt ≤ C := by
    dsimp only [C]; linarith [le_max_left cSqrt cEv, le_max_left (max cSqrt cEv) (max cA3 cP2)]
  have hcEv_le : cEv ≤ C := by
    dsimp only [C]; linarith [le_max_right cSqrt cEv, le_max_left (max cSqrt cEv) (max cA3 cP2)]
  have hcA3_le : cA3 ≤ C := by
    dsimp only [C]; linarith [le_max_left cA3 cP2, le_max_right (max cSqrt cEv) (max cA3 cP2)]
  have hcP2_le : cP2 ≤ C := by
    dsimp only [C]; linarith [le_max_right cA3 cP2, le_max_right (max cSqrt cEv) (max cA3 cP2)]
  have hcomb : Real.sqrt (MH ^ 3) * (μ * Real.sqrt Ev) +
      (k1 * (MH ^ 3 * Ev + 4 * MH ^ 3 * |A| * (Real.sqrt (MH ^ 3) * Real.sqrt Ev)) +
        k2 * (32 * MH ^ 9 * |A| ^ 3 + 4 * Mvp * (MH ^ 3 * Ev)) + k3 * (C₀ * (P ^ 2 + Ev))) ≤
      cSqrt * ((μ + |A|) * Real.sqrt Ev) + cEv * Ev + cA3 * |A| ^ 3 + cP2 * P ^ 2 := by
    have h1 : Real.sqrt (MH ^ 3) * (μ * Real.sqrt Ev) ≤ cSqrt * (μ * Real.sqrt Ev) := by
      dsimp only [cSqrt]
      have hpos : 0 ≤ k1 * (4 * MH ^ 3 * Real.sqrt (MH ^ 3)) := by positivity
      exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hμ_nn (Real.sqrt_nonneg _))
    have h2 : k1 * (4 * MH ^ 3 * |A| * (Real.sqrt (MH ^ 3) * Real.sqrt Ev)) ≤
        cSqrt * (|A| * Real.sqrt Ev) := by
      have heq : k1 * (4 * MH ^ 3 * |A| * (Real.sqrt (MH ^ 3) * Real.sqrt Ev)) =
          k1 * (4 * MH ^ 3 * Real.sqrt (MH ^ 3)) * (|A| * Real.sqrt Ev) := by ring
      rw [heq]; dsimp only [cSqrt]
      have hpos : 0 ≤ Real.sqrt (MH ^ 3) := Real.sqrt_nonneg _
      exact mul_le_mul_of_nonneg_right (by linarith)
        (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
    have heq_rest : k1 * (MH ^ 3 * Ev) + k2 * (4 * Mvp * (MH ^ 3 * Ev)) + k3 * (C₀ * Ev) =
        cEv * Ev := by dsimp only [cEv]; ring
    have heq_A3 : k2 * (32 * MH ^ 9 * |A| ^ 3) = cA3 * |A| ^ 3 := by dsimp only [cA3]; ring
    have heq_P2 : k3 * (C₀ * P ^ 2) = cP2 * P ^ 2 := by dsimp only [cP2]; ring
    linarith
  have hfin : cSqrt * ((μ + |A|) * Real.sqrt Ev) + cEv * Ev + cA3 * |A| ^ 3 + cP2 * P ^ 2 ≤
      C * ((μ + |A|) * Real.sqrt Ev + Ev + |A| ^ 3 + P ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_right hcSqrt_le
      (mul_nonneg (add_nonneg hμ_nn (abs_nonneg A)) (Real.sqrt_nonneg Ev))
    have h2 := mul_le_mul_of_nonneg_right hcEv_le hEv_nn
    have h3 := mul_le_mul_of_nonneg_right hcA3_le (pow_nonneg (abs_nonneg A) 3)
    have h4 := mul_le_mul_of_nonneg_right hcP2_le (sq_nonneg P)
    linarith
  linarith

/-- Slice bound on the nonlinear divergence-form remainder energy $\int_0^1 (R_1^2 + R_2^2)\,dp$:
$\int_0^1 (R_1^2 + R_2^2)\,dp \le C (A^4 + P^4) + C \varepsilon^2 E_v$, with no quadratic
$\varepsilon^2 (A^2 + P^2)$ leakage. -/
theorem single_wave_Rsq_bound {mH MH m0Min : ℝ}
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
        (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
          |h q p - laminarHeightProfile (vorticityPrimitive ω) s p| +
            |stripDerivQ h q p| +
            |stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε) →
        ∀ q : ℝ,
        let Ω := vorticityPrimitive ω
        (∫ p in (0 : ℝ)..1,
          (-(stripDerivQ h q p) * (stripDerivP h q p - laminarDerivProfile Ω s p) /
            (stripDerivP h q p * laminarDerivProfile Ω s p)) ^ 2 +
          (-djQuadFlux Ω s p (stripDerivQ h q p)
            (stripDerivP h q p - laminarDerivProfile Ω s p)) ^ 2) ≤
          C * (waveAmp Ω s h q ^ 4 + waveMomentum Ω s h q ^ 4) +
            C * ε ^ 2 * waveTransverseEnergy Ω s h q := by
  obtain ⟨C₀, hC₀_pos, hbasic⟩ := single_wave_basic_bounds hmH hMH hm0Min
  have hMH_pos : 0 < MH := hmH.trans_le hMH
  let k1 : ℝ := 4 / mH ^ 4
  let cR2 : ℝ := max ((3 * MH + 2) / (mH ^ 5 / 2)) (2 / mH ^ 2)
  let k2 : ℝ := 2 * cR2 ^ 2
  let Mvp : ℝ := 1 + 2 * MH ^ 3 * C₀
  let Mvq : ℝ := 1 + C₀
  let cAqP : ℝ := 8 * C₀ ^ 4
  let cAqE : ℝ := 8 * C₀ ^ 5
  let cA4 : ℝ := k1 * (8 * MH ^ 6) + k2 * (128 * MH ^ 12)
  let cP4 : ℝ := (k1 * (8 * MH ^ 6) + k2 * 8) * cAqP
  let cEv : ℝ := k1 * (2 * MH + 4 * C₀ ^ 2 * MH ^ 3) +
    k2 * (8 * Mvp ^ 2 * MH ^ 3 + 8 * Mvq ^ 2 * MH) +
    (k1 * (8 * MH ^ 6) + k2 * 8) * cAqE
  let C : ℝ := max (max cA4 cP4) cEv + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ cEv := by positivity
    linarith [le_max_right (max cA4 cP4) cEv]
  refine ⟨C, hC_pos, ?_⟩
  intro γ ω hω s hs hI_lo hI_hi hHp_b hm0_lo ε hε₀ hε_hi h hh hsmall q Ω
  obtain ⟨hΩ, hcHp, hcψ, hIpos, hHp_pos, hcQ, hcP, hε_1⟩ :=
    slice_setup hmH hω hs hI_lo hHp_b hε_hi hh q
  obtain ⟨hhp_b, hA_b, hAq_b, _, hEv_b, hvq_le, hvp_le, hAq_P, _, _⟩ :=
    hbasic hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_hi hh hsmall q
  have hEv_nn : 0 ≤ waveTransverseEnergy Ω s h q := (slice_v1_sq_le_Ev hω hs hmH hHp_b hh q).1
  set A := waveAmp Ω s h q
  set Aq := centerAmp Ω s (stripDerivQ h) q
  set P := waveMomentum Ω s h q
  set Ev := waveTransverseEnergy Ω s h q
  set vq : ℝ → ℝ := fun p ↦ stripDerivQ h q p - Aq * criticalMode Ω s p
  set vp : ℝ → ℝ := fun p ↦ (stripDerivP h q p - laminarDerivProfile Ω s p) -
    A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)
  have hcvq : ContinuousOn vq (Icc (0 : ℝ) 1) := hcQ.sub (continuousOn_const.mul hcψ)
  have hcvp : ContinuousOn vp (Icc (0 : ℝ) 1) :=
    (hcP.sub hcHp).sub (continuousOn_const.mul ((hcHp.pow 3).div_const _))
  have hAq4 : Aq ^ 4 ≤ cAqP * P ^ 4 + cAqE * ε ^ 2 * Ev := by
    have h1 : |Aq| ^ 4 ≤ (C₀ * |P| + C₀ * (ε * Real.sqrt Ev)) ^ 4 := by
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 4
      linarith [hAq_P]
    have h2 := add_pow_four_le (show (0 : ℝ) ≤ C₀ * |P| by positivity)
      (show (0 : ℝ) ≤ C₀ * (ε * Real.sqrt Ev) by positivity)
    have h4_eq : |Aq| ^ 4 = Aq ^ 4 := by
      calc |Aq| ^ 4 = (|Aq| ^ 2) ^ 2 := by ring
        _ = (Aq ^ 2) ^ 2 := by rw [sq_abs]
        _ = Aq ^ 4 := by ring
    have hP4 : (C₀ * |P|) ^ 4 = C₀ ^ 4 * P ^ 4 := by
      calc (C₀ * |P|) ^ 4 = C₀ ^ 4 * (|P| ^ 2) ^ 2 := by ring
        _ = C₀ ^ 4 * (P ^ 2) ^ 2 := by rw [sq_abs]
        _ = C₀ ^ 4 * P ^ 4 := by ring
    have hE4 : (C₀ * (ε * Real.sqrt Ev)) ^ 4 ≤ C₀ ^ 5 * ε ^ 2 * Ev := by
      have heq : (C₀ * (ε * Real.sqrt Ev)) ^ 4 = C₀ ^ 4 * ε ^ 4 * ((Real.sqrt Ev) ^ 2) ^ 2 := by
        ring
      rw [heq, Real.sq_sqrt hEv_nn]
      have hε2 : ε ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ hε₀.le hε_1 2; linarith
      have hEv2 : ε ^ 2 * Ev ^ 2 ≤ C₀ * Ev := by
        have h3 : Ev ^ 2 ≤ C₀ * ε ^ 2 * Ev := by
          have := mul_le_mul_of_nonneg_right hEv_b hEv_nn
          linarith [show Ev * Ev = Ev ^ 2 by ring]
        have hε4 : ε ^ 4 ≤ 1 := by
          have := pow_le_pow_left₀ (sq_nonneg ε) hε2 2; linarith
        have h4 : ε ^ 2 * (C₀ * ε ^ 2 * Ev) ≤ C₀ * Ev := by
          have hm := mul_le_mul_of_nonneg_right hε4 (mul_nonneg hC₀_pos.le hEv_nn)
          linarith [show ε ^ 2 * (C₀ * ε ^ 2 * Ev) = ε ^ 4 * (C₀ * Ev) by ring]
        have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg ε)
        linarith
      have hmul := mul_le_mul_of_nonneg_left hEv2 (show (0 : ℝ) ≤ C₀ ^ 4 * ε ^ 2 by positivity)
      linarith [show C₀ ^ 4 * ε ^ 2 * (ε ^ 2 * Ev ^ 2) = C₀ ^ 4 * ε ^ 4 * Ev ^ 2 by ring,
        show C₀ ^ 4 * ε ^ 2 * (C₀ * Ev) = C₀ ^ 5 * ε ^ 2 * Ev by ring]
    rw [h4_eq] at h1; dsimp only [cAqP, cAqE]; linarith
  have hR_cont : ContinuousOn (fun p ↦
      (-(stripDerivQ h q p) * (stripDerivP h q p - laminarDerivProfile Ω s p) /
        (stripDerivP h q p * laminarDerivProfile Ω s p)) ^ 2 +
      (-djQuadFlux Ω s p (stripDerivQ h q p)
        (stripDerivP h q p - laminarDerivProfile Ω s p)) ^ 2) (Icc (0 : ℝ) 1) := by
    have hcwp : ContinuousOn (fun p ↦ stripDerivP h q p - laminarDerivProfile Ω s p) (Icc 0 1) :=
      hcP.sub hcHp
    have hR1 : ContinuousOn (fun p ↦ -(stripDerivQ h q p) *
        (stripDerivP h q p - laminarDerivProfile Ω s p) /
        (stripDerivP h q p * laminarDerivProfile Ω s p)) (Icc (0 : ℝ) 1) :=
      (hcQ.neg.mul hcwp).div (hcP.mul hcHp) fun p hp ↦
        mul_ne_zero (hh.stripDerivP_ne_zero hp) (hHp_pos p hp).ne'
    have hden1 : ∀ p ∈ Icc (0 : ℝ) 1,
        2 * (laminarDerivProfile Ω s p + (stripDerivP h q p - laminarDerivProfile Ω s p)) ^ 2 *
          (laminarDerivProfile Ω s p) ^ 3 ≠ 0 := fun p hp ↦ by
      rw [add_sub_cancel]
      exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 (hh.stripDerivP_ne_zero hp)))
        (pow_ne_zero 3 (hHp_pos p hp).ne')
    have hden2 : ∀ p ∈ Icc (0 : ℝ) 1,
        2 * (laminarDerivProfile Ω s p + (stripDerivP h q p - laminarDerivProfile Ω s p)) ^ 2 ≠
          0 := fun p hp ↦ by
      rw [add_sub_cancel]
      exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (hh.stripDerivP_ne_zero hp))
    have hR2 : ContinuousOn (fun p ↦ -djQuadFlux Ω s p (stripDerivQ h q p)
        (stripDerivP h q p - laminarDerivProfile Ω s p)) (Icc (0 : ℝ) 1) :=
      ((((hcwp.pow 2).mul ((continuousOn_const.mul hcHp).add
        (continuousOn_const.mul hcwp))).div
        ((continuousOn_const.mul ((hcHp.add hcwp).pow 2)).mul (hcHp.pow 3)) hden1).add
        ((hcQ.pow 2).div (continuousOn_const.mul ((hcHp.add hcwp).pow 2)) hden2)).neg
    exact (hR1.pow 2).add (hR2.pow 2)
  have hmaj_cont : ContinuousOn (fun p ↦
      (k1 * (8 * MH ^ 6) + k2 * (128 * MH ^ 12)) * A ^ 4 +
      (k1 * (8 * MH ^ 6) + k2 * 8) * Aq ^ 4 +
      (k1 * 2 + k2 * (8 * Mvq ^ 2)) * ε ^ 2 * vq p ^ 2 +
      (k1 * (4 * C₀ ^ 2) + k2 * (8 * Mvp ^ 2)) * ε ^ 2 * vp p ^ 2) (Icc (0 : ℝ) 1) :=
    ((continuousOn_const.add (continuousOn_const.mul (hcvq.pow 2))).add
      (continuousOn_const.mul (hcvp.pow 2)))
  have hpt : ∀ p ∈ Icc (0 : ℝ) 1,
      (-(stripDerivQ h q p) * (stripDerivP h q p - laminarDerivProfile Ω s p) /
        (stripDerivP h q p * laminarDerivProfile Ω s p)) ^ 2 +
      (-djQuadFlux Ω s p (stripDerivQ h q p)
        (stripDerivP h q p - laminarDerivProfile Ω s p)) ^ 2 ≤
      (k1 * (8 * MH ^ 6) + k2 * (128 * MH ^ 12)) * A ^ 4 +
      (k1 * (8 * MH ^ 6) + k2 * 8) * Aq ^ 4 +
      (k1 * 2 + k2 * (8 * Mvq ^ 2)) * ε ^ 2 * vq p ^ 2 +
      (k1 * (4 * C₀ ^ 2) + k2 * (8 * Mvp ^ 2)) * ε ^ 2 * vp p ^ 2 := fun p hp ↦ by
    have hHp := hHp_pos p hp
    have hhp_pos : 0 < stripDerivP h q p := by linarith [(hhp_b p hp).1]
    have hψb : criticalMode Ω s p ∈ Icc (0 : ℝ) 1 := criticalMode_mem_Icc hΩ hs hp
    have hsm_lt := hsmall q p hp
    have hwq_sm : |stripDerivQ h q p| ≤ ε := by
      linarith [abs_nonneg (h q p - laminarHeightProfile Ω s p),
        abs_nonneg (stripDerivP h q p - laminarDerivProfile Ω s p)]
    have hwp_sm : |stripDerivP h q p - laminarDerivProfile Ω s p| ≤ ε := by
      linarith [abs_nonneg (h q p - laminarHeightProfile Ω s p), abs_nonneg (stripDerivQ h q p)]
    set wq := stripDerivQ h q p
    set wp := stripDerivP h q p - laminarDerivProfile Ω s p
    have hrat : (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s ≤ 2 * MH ^ 3 := by
      rw [div_le_iff₀ hIpos]
      have h3 : (laminarDerivProfile Ω s p) ^ 3 ≤ MH ^ 3 :=
        pow_le_pow_left₀ hHp.le (hHp_b p hp).2 3
      have hm := mul_le_mul_of_nonneg_left hI_lo (show (0 : ℝ) ≤ 2 * MH ^ 3 by positivity)
      linarith
    have hrat_nn : 0 ≤ (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s :=
      div_nonneg (pow_nonneg hHp.le 3) hIpos.le
    have hwq_tri : |wq| ≤ |Aq| + |vq p| := by
      have heq : wq = Aq * criticalMode Ω s p + vq p := by dsimp only [vq, wq]; ring
      rw [heq]
      have h1 := abs_add_le (Aq * criticalMode Ω s p) (vq p)
      rw [abs_mul, abs_of_nonneg hψb.1] at h1
      have hm := mul_le_mul_of_nonneg_left hψb.2 (abs_nonneg Aq)
      linarith
    have hwp_tri : |wp| ≤ 2 * MH ^ 3 * |A| + |vp p| := by
      have heq : wp = A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s) +
          vp p := by dsimp only [vp, wp]; ring
      rw [heq]
      have h1 := abs_add_le (A * ((laminarDerivProfile Ω s p) ^ 3 /
        laminarDispersionIntegral Ω s)) (vp p)
      rw [abs_mul, abs_of_nonneg hrat_nn] at h1
      have hm := mul_le_mul_of_nonneg_left hrat (abs_nonneg A)
      linarith
    have hvq_sm : |vq p| ≤ Mvq * ε := by
      have h1 := abs_sub wq (Aq * criticalMode Ω s p)
      rw [abs_mul, abs_of_nonneg hψb.1] at h1
      have hm := mul_le_mul hAq_b hψb.2 hψb.1 (mul_nonneg hC₀_pos.le hε₀.le)
      dsimp only [vq, Mvq]; linarith
    have hvp_sm : |vp p| ≤ Mvp * ε := by
      have h1 := abs_sub wp (A * ((laminarDerivProfile Ω s p) ^ 3 /
        laminarDispersionIntegral Ω s))
      rw [abs_mul, abs_of_nonneg hrat_nn] at h1
      have hm := mul_le_mul hA_b hrat hrat_nn (mul_nonneg hC₀_pos.le hε₀.le)
      have heq : (1 + 2 * MH ^ 3 * C₀) * ε = ε + (C₀ * ε) * (2 * MH ^ 3) := by ring
      dsimp only [vp, Mvp]; linarith
    have hwq2 : wq ^ 2 ≤ 2 * Aq ^ 2 + 2 * vq p ^ 2 := by
      have h1 : |wq| ^ 2 ≤ (|Aq| + |vq p|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hwq_tri 2
      have h2 : (|Aq| + |vq p|) ^ 2 ≤ 2 * |Aq| ^ 2 + 2 * |vq p| ^ 2 := by
        have h0 := sq_nonneg (|Aq| - |vq p|)
        linarith [show (|Aq| - |vq p|) ^ 2 = 2 * |Aq| ^ 2 + 2 * |vq p| ^ 2 -
          (|Aq| + |vq p|) ^ 2 by ring]
      rw [sq_abs] at h1; rw [sq_abs, sq_abs] at h2; linarith
    have hwp2 : wp ^ 2 ≤ 8 * MH ^ 6 * A ^ 2 + 2 * vp p ^ 2 := by
      have h1 : |wp| ^ 2 ≤ (2 * MH ^ 3 * |A| + |vp p|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hwp_tri 2
      have h2 : (2 * MH ^ 3 * |A| + |vp p|) ^ 2 ≤
          2 * (2 * MH ^ 3 * |A|) ^ 2 + 2 * |vp p| ^ 2 := by
        have h0 := sq_nonneg (2 * MH ^ 3 * |A| - |vp p|)
        linarith [show (2 * MH ^ 3 * |A| - |vp p|) ^ 2 =
          2 * (2 * MH ^ 3 * |A|) ^ 2 + 2 * |vp p| ^ 2 -
            (2 * MH ^ 3 * |A| + |vp p|) ^ 2 by ring]
      have h3 : 2 * (2 * MH ^ 3 * |A|) ^ 2 = 8 * MH ^ 6 * A ^ 2 := by
        rw [mul_pow, sq_abs]; ring
      rw [sq_abs] at h1; rw [sq_abs] at h2; linarith
    have hR1_sq : (-wq * wp / (stripDerivP h q p * laminarDerivProfile Ω s p)) ^ 2 ≤
        k1 * (8 * MH ^ 6 * A ^ 4 + 8 * MH ^ 6 * Aq ^ 4 + 2 * ε ^ 2 * vq p ^ 2 +
          4 * C₀ ^ 2 * ε ^ 2 * vp p ^ 2) := by
      have hden : mH ^ 4 / 4 ≤ (stripDerivP h q p * laminarDerivProfile Ω s p) ^ 2 := by
        have h1 : mH ^ 2 / 2 ≤ stripDerivP h q p * laminarDerivProfile Ω s p := by
          have := mul_le_mul (hhp_b p hp).1 (hHp_b p hp).1 hmH.le hhp_pos.le
          linarith
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        linarith [show (mH ^ 2 / 2) ^ 2 = mH ^ 4 / 4 by ring]
      have hsq_eq : (-wq * wp / (stripDerivP h q p * laminarDerivProfile Ω s p)) ^ 2 =
          (wq ^ 2 * wp ^ 2) / (stripDerivP h q p * laminarDerivProfile Ω s p) ^ 2 := by ring
      rw [hsq_eq]
      have hprod : wq ^ 2 * wp ^ 2 ≤
          8 * MH ^ 6 * A ^ 4 + 8 * MH ^ 6 * Aq ^ 4 + 2 * ε ^ 2 * vq p ^ 2 +
            4 * C₀ ^ 2 * ε ^ 2 * vp p ^ 2 := by
        have h1 : wq ^ 2 * wp ^ 2 ≤ (2 * Aq ^ 2 + 2 * vq p ^ 2) * wp ^ 2 :=
          mul_le_mul_of_nonneg_right hwq2 (sq_nonneg _)
        have h2 : 2 * vq p ^ 2 * wp ^ 2 ≤ 2 * ε ^ 2 * vq p ^ 2 := by
          have hwp_e : wp ^ 2 ≤ ε ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hwp_sm 2
          have hm := mul_le_mul_of_nonneg_left hwp_e (show (0 : ℝ) ≤ 2 * vq p ^ 2 by positivity)
          linarith
        have h3 : 2 * Aq ^ 2 * wp ^ 2 ≤ 16 * MH ^ 6 * Aq ^ 2 * A ^ 2 + 4 * Aq ^ 2 * vp p ^ 2 := by
          have := mul_le_mul_of_nonneg_left hwp2 (show (0 : ℝ) ≤ 2 * Aq ^ 2 by positivity)
          linarith
        have h4 : 16 * MH ^ 6 * Aq ^ 2 * A ^ 2 ≤ 8 * MH ^ 6 * A ^ 4 + 8 * MH ^ 6 * Aq ^ 4 := by
          have h0 : 0 ≤ 8 * MH ^ 6 * (A ^ 2 - Aq ^ 2) ^ 2 := by positivity
          linarith [show 8 * MH ^ 6 * (A ^ 2 - Aq ^ 2) ^ 2 =
            8 * MH ^ 6 * A ^ 4 + 8 * MH ^ 6 * Aq ^ 4 - 16 * MH ^ 6 * Aq ^ 2 * A ^ 2 by ring]
        have h5 : 4 * Aq ^ 2 * vp p ^ 2 ≤ 4 * C₀ ^ 2 * ε ^ 2 * vp p ^ 2 := by
          have hAq_e : Aq ^ 2 ≤ (C₀ * ε) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hAq_b 2
          have heq : (C₀ * ε) ^ 2 = C₀ ^ 2 * ε ^ 2 := by ring
          have hm := mul_le_mul_of_nonneg_right (by linarith : Aq ^ 2 ≤ C₀ ^ 2 * ε ^ 2)
            (show (0 : ℝ) ≤ 4 * vp p ^ 2 by positivity)
          linarith
        linarith
      have hdiv := div_le_div₀ (by positivity) hprod (by positivity) hden
      have hdivk : ∀ x : ℝ, x / (mH ^ 4 / 4) = k1 * x := fun x ↦ by
        dsimp only [k1]; field_simp [hmH.ne']
      rw [hdivk] at hdiv; exact hdiv
    have hR2_sq : (-djQuadFlux Ω s p wq wp) ^ 2 ≤
        k2 * (128 * MH ^ 12 * A ^ 4 + 8 * Aq ^ 4 + 8 * Mvq ^ 2 * ε ^ 2 * vq p ^ 2 +
          8 * Mvp ^ 2 * ε ^ 2 * vp p ^ 2) := by
      have hhp_eq : laminarDerivProfile Ω s p + wp = stripDerivP h q p := by dsimp only [wp]; ring
      have hdj_abs : |djQuadFlux Ω s p wq wp| ≤ cR2 * (wp ^ 2 + wq ^ 2) := by
        rw [djQuadFlux_apply, hhp_eq]
        have ht1 : |wp ^ 2 * (3 * laminarDerivProfile Ω s p + 2 * wp) /
            (2 * (stripDerivP h q p) ^ 2 * (laminarDerivProfile Ω s p) ^ 3)| ≤
            ((3 * MH + 2) / (mH ^ 5 / 2)) * wp ^ 2 := by
          rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg wp),
            abs_of_pos (by positivity : (0 : ℝ) < 2 * (stripDerivP h q p) ^ 2 *
              (laminarDerivProfile Ω s p) ^ 3)]
          have hlin : |3 * laminarDerivProfile Ω s p + 2 * wp| ≤ 3 * MH + 2 := by
            have h1 := abs_add_le (3 * laminarDerivProfile Ω s p) (2 * wp)
            rw [abs_mul 3, abs_mul 2, abs_of_pos (by norm_num : (0 : ℝ) < 3),
              abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hHp] at h1
            linarith [(hHp_b p hp).2]
          have hden : mH ^ 5 / 2 ≤ 2 * (stripDerivP h q p) ^ 2 *
              (laminarDerivProfile Ω s p) ^ 3 := by
            have h1 : (mH / 2) ^ 2 ≤ (stripDerivP h q p) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (hhp_b p hp).1 2
            have h2 : mH ^ 3 ≤ (laminarDerivProfile Ω s p) ^ 3 :=
              pow_le_pow_left₀ hmH.le (hHp_b p hp).1 3
            have h3 := mul_le_mul h1 h2 (by positivity) (sq_nonneg _)
            linarith [show 2 * ((mH / 2) ^ 2 * mH ^ 3) = mH ^ 5 / 2 by ring]
          have hdiv := div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hlin (sq_nonneg wp)) (by positivity) hden
          have hr : wp ^ 2 * (3 * MH + 2) / (mH ^ 5 / 2) =
              ((3 * MH + 2) / (mH ^ 5 / 2)) * wp ^ 2 := by ring
          linarith
        have ht2 : |wq ^ 2 / (2 * (stripDerivP h q p) ^ 2)| ≤ (2 / mH ^ 2) * wq ^ 2 := by
          rw [abs_of_nonneg (by positivity)]
          have hden : mH ^ 2 / 2 ≤ 2 * (stripDerivP h q p) ^ 2 := by
            have h1 : (mH / 2) ^ 2 ≤ (stripDerivP h q p) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (hhp_b p hp).1 2
            linarith [show 2 * (mH / 2) ^ 2 = mH ^ 2 / 2 by ring]
          have hdiv := div_le_div_of_nonneg_left (sq_nonneg wq) (by positivity) hden
          have hr : wq ^ 2 / (mH ^ 2 / 2) = (2 / mH ^ 2) * wq ^ 2 := by field_simp [hmH.ne']
          linarith
        have htri := abs_add_le
          (wp ^ 2 * (3 * laminarDerivProfile Ω s p + 2 * wp) /
            (2 * (stripDerivP h q p) ^ 2 * (laminarDerivProfile Ω s p) ^ 3))
          (wq ^ 2 / (2 * (stripDerivP h q p) ^ 2))
        have hm1 : (3 * MH + 2) / (mH ^ 5 / 2) * wp ^ 2 ≤ cR2 * wp ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left ((3 * MH + 2) / (mH ^ 5 / 2))
            (2 / mH ^ 2)) (sq_nonneg wp)
        have hm2 : 2 / mH ^ 2 * wq ^ 2 ≤ cR2 * wq ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right ((3 * MH + 2) / (mH ^ 5 / 2))
            (2 / mH ^ 2)) (sq_nonneg wq)
        linarith [show cR2 * (wp ^ 2 + wq ^ 2) = cR2 * wp ^ 2 + cR2 * wq ^ 2 by ring]
      have hsq : (-djQuadFlux Ω s p wq wp) ^ 2 ≤ k2 * (wp ^ 4 + wq ^ 4) := by
        rw [neg_sq, ← sq_abs]
        have h1 : |djQuadFlux Ω s p wq wp| ^ 2 ≤ (cR2 * (wp ^ 2 + wq ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hdj_abs 2
        have h2 : (wp ^ 2 + wq ^ 2) ^ 2 ≤ 2 * (wp ^ 4 + wq ^ 4) := by
          have h0 := sq_nonneg (wp ^ 2 - wq ^ 2)
          linarith [show (wp ^ 2 - wq ^ 2) ^ 2 = 2 * (wp ^ 4 + wq ^ 4) - (wp ^ 2 + wq ^ 2) ^ 2 by
            ring]
        have hm := mul_le_mul_of_nonneg_left h2 (sq_nonneg cR2)
        have hr : (cR2 * (wp ^ 2 + wq ^ 2)) ^ 2 = cR2 ^ 2 * (wp ^ 2 + wq ^ 2) ^ 2 := by ring
        dsimp only [k2]; linarith
      have hwp4 : wp ^ 4 ≤ 128 * MH ^ 12 * A ^ 4 + 8 * Mvp ^ 2 * ε ^ 2 * vp p ^ 2 := by
        have h1 : |wp| ^ 4 ≤ (2 * MH ^ 3 * |A| + |vp p|) ^ 4 :=
          pow_le_pow_left₀ (abs_nonneg _) hwp_tri 4
        have h2 := add_pow_four_le (show (0 : ℝ) ≤ 2 * MH ^ 3 * |A| by positivity)
          (abs_nonneg (vp p))
        have hwp_eq : |wp| ^ 4 = wp ^ 4 := by
          calc |wp| ^ 4 = (|wp| ^ 2) ^ 2 := by ring
            _ = (wp ^ 2) ^ 2 := by rw [sq_abs]
            _ = wp ^ 4 := by ring
        have hA4_eq : 8 * (2 * MH ^ 3 * |A|) ^ 4 = 128 * MH ^ 12 * A ^ 4 := by
          calc 8 * (2 * MH ^ 3 * |A|) ^ 4 = 128 * MH ^ 12 * (|A| ^ 2) ^ 2 := by ring
            _ = 128 * MH ^ 12 * (A ^ 2) ^ 2 := by rw [sq_abs]
            _ = 128 * MH ^ 12 * A ^ 4 := by ring
        have hvp4 : |vp p| ^ 4 ≤ Mvp ^ 2 * ε ^ 2 * vp p ^ 2 := by
          have hs : vp p ^ 2 ≤ (Mvp * ε) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hvp_sm 2
          have heq : |vp p| ^ 4 = vp p ^ 2 * vp p ^ 2 := by
            calc |vp p| ^ 4 = (|vp p| ^ 2) ^ 2 := by ring
              _ = (vp p ^ 2) ^ 2 := by rw [sq_abs]
              _ = vp p ^ 2 * vp p ^ 2 := by ring
          rw [heq]
          have := mul_le_mul_of_nonneg_right hs (sq_nonneg (vp p))
          linarith [show (Mvp * ε) ^ 2 * vp p ^ 2 = Mvp ^ 2 * ε ^ 2 * vp p ^ 2 by ring]
        rw [hwp_eq] at h1; linarith
      have hwq4 : wq ^ 4 ≤ 8 * Aq ^ 4 + 8 * Mvq ^ 2 * ε ^ 2 * vq p ^ 2 := by
        have h1 : |wq| ^ 4 ≤ (|Aq| + |vq p|) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hwq_tri 4
        have h2 := add_pow_four_le (abs_nonneg Aq) (abs_nonneg (vq p))
        have hwq_eq : |wq| ^ 4 = wq ^ 4 := by
          calc |wq| ^ 4 = (|wq| ^ 2) ^ 2 := by ring
            _ = (wq ^ 2) ^ 2 := by rw [sq_abs]
            _ = wq ^ 4 := by ring
        have hAq_eq : |Aq| ^ 4 = Aq ^ 4 := by
          calc |Aq| ^ 4 = (|Aq| ^ 2) ^ 2 := by ring
            _ = (Aq ^ 2) ^ 2 := by rw [sq_abs]
            _ = Aq ^ 4 := by ring
        have hvq4 : |vq p| ^ 4 ≤ Mvq ^ 2 * ε ^ 2 * vq p ^ 2 := by
          have hs : vq p ^ 2 ≤ (Mvq * ε) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hvq_sm 2
          have heq : |vq p| ^ 4 = vq p ^ 2 * vq p ^ 2 := by
            calc |vq p| ^ 4 = (|vq p| ^ 2) ^ 2 := by ring
              _ = (vq p ^ 2) ^ 2 := by rw [sq_abs]
              _ = vq p ^ 2 * vq p ^ 2 := by ring
          rw [heq]
          have := mul_le_mul_of_nonneg_right hs (sq_nonneg (vq p))
          linarith [show (Mvq * ε) ^ 2 * vq p ^ 2 = Mvq ^ 2 * ε ^ 2 * vq p ^ 2 by ring]
        rw [hwq_eq] at h1; rw [hAq_eq] at h2; linarith
      have hk2_nn : 0 ≤ k2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left (add_le_add hwp4 hwq4) hk2_nn
      linarith
    linarith
  have hint : (∫ p in (0 : ℝ)..1,
      (-(stripDerivQ h q p) * (stripDerivP h q p - laminarDerivProfile Ω s p) /
        (stripDerivP h q p * laminarDerivProfile Ω s p)) ^ 2 +
      (-djQuadFlux Ω s p (stripDerivQ h q p)
        (stripDerivP h q p - laminarDerivProfile Ω s p)) ^ 2) ≤
      (k1 * (8 * MH ^ 6) + k2 * (128 * MH ^ 12)) * A ^ 4 +
      (k1 * (8 * MH ^ 6) + k2 * 8) * Aq ^ 4 +
      (k1 * 2 + k2 * (8 * Mvq ^ 2)) * ε ^ 2 * (∫ p in (0 : ℝ)..1, vq p ^ 2) +
      (k1 * (4 * C₀ ^ 2) + k2 * (8 * Mvp ^ 2)) * ε ^ 2 * (∫ p in (0 : ℝ)..1, vp p ^ 2) := by
    have h1 := integral_mono_on (μ := volume) zero_le_one
      (hR_cont.intervalIntegrable_of_Icc zero_le_one)
      (hmaj_cont.intervalIntegrable_of_Icc zero_le_one) hpt
    have ivq : IntervalIntegrable (fun p ↦ vq p ^ 2) volume 0 1 :=
      (hcvq.pow 2).intervalIntegrable_of_Icc zero_le_one
    have ivp : IntervalIntegrable (fun p ↦ vp p ^ 2) volume 0 1 :=
      (hcvp.pow 2).intervalIntegrable_of_Icc zero_le_one
    have heval : (∫ p in (0 : ℝ)..1,
        ((k1 * (8 * MH ^ 6) + k2 * (128 * MH ^ 12)) * A ^ 4 +
          (k1 * (8 * MH ^ 6) + k2 * 8) * Aq ^ 4 +
          (k1 * 2 + k2 * (8 * Mvq ^ 2)) * ε ^ 2 * vq p ^ 2 +
          (k1 * (4 * C₀ ^ 2) + k2 * (8 * Mvp ^ 2)) * ε ^ 2 * vp p ^ 2)) =
        (k1 * (8 * MH ^ 6) + k2 * (128 * MH ^ 12)) * A ^ 4 +
        (k1 * (8 * MH ^ 6) + k2 * 8) * Aq ^ 4 +
        (k1 * 2 + k2 * (8 * Mvq ^ 2)) * ε ^ 2 * (∫ p in (0 : ℝ)..1, vq p ^ 2) +
        (k1 * (4 * C₀ ^ 2) + k2 * (8 * Mvp ^ 2)) * ε ^ 2 * (∫ p in (0 : ℝ)..1, vp p ^ 2) := by
      have ha : IntervalIntegrable (fun p ↦ (k1 * (8 * MH ^ 6) + k2 * (128 * MH ^ 12)) * A ^ 4 +
          (k1 * (8 * MH ^ 6) + k2 * 8) * Aq ^ 4 +
          (k1 * 2 + k2 * (8 * Mvq ^ 2)) * ε ^ 2 * vq p ^ 2) volume 0 1 :=
        intervalIntegrable_const.add (ivq.const_mul _)
      rw [integral_add ha (ivp.const_mul _),
        integral_add intervalIntegrable_const (ivq.const_mul _),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  have h1 := mul_le_mul_of_nonneg_left hAq4
    (show (0 : ℝ) ≤ k1 * (8 * MH ^ 6) + k2 * 8 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hvq_le
    (show (0 : ℝ) ≤ (k1 * 2 + k2 * (8 * Mvq ^ 2)) * ε ^ 2 by positivity)
  have h3 := mul_le_mul_of_nonneg_left hvp_le
    (show (0 : ℝ) ≤ (k1 * (4 * C₀ ^ 2) + k2 * (8 * Mvp ^ 2)) * ε ^ 2 by positivity)
  have hcA4_le : cA4 ≤ C := by
    dsimp only [C]; linarith [le_max_left cA4 cP4, le_max_left (max cA4 cP4) cEv]
  have hcP4_le : cP4 ≤ C := by
    dsimp only [C]; linarith [le_max_right cA4 cP4, le_max_left (max cA4 cP4) cEv]
  have hcEv_le : cEv ≤ C := by
    dsimp only [C]; linarith [le_max_right (max cA4 cP4) cEv]
  have hA4_nn : 0 ≤ A ^ 4 := by positivity
  have hP4_nn : 0 ≤ P ^ 4 := by positivity
  have hεE_nn : 0 ≤ ε ^ 2 * Ev := mul_nonneg (sq_nonneg _) hEv_nn
  have hfin1 := mul_le_mul_of_nonneg_right hcA4_le hA4_nn
  have hfin2 := mul_le_mul_of_nonneg_right hcP4_le hP4_nn
  have hfin3 := mul_le_mul_of_nonneg_right hcEv_le hεE_nn
  have hcomb : (k1 * (8 * MH ^ 6) + k2 * (128 * MH ^ 12)) * A ^ 4 +
      (k1 * (8 * MH ^ 6) + k2 * 8) * (cAqP * P ^ 4 + cAqE * ε ^ 2 * Ev) +
      (k1 * 2 + k2 * (8 * Mvq ^ 2)) * ε ^ 2 * (MH * Ev) +
      (k1 * (4 * C₀ ^ 2) + k2 * (8 * Mvp ^ 2)) * ε ^ 2 * (MH ^ 3 * Ev) =
      cA4 * A ^ 4 + cP4 * P ^ 4 + cEv * (ε ^ 2 * Ev) := by
    dsimp only [cA4, cP4, cEv]; ring
  linarith [show C * (A ^ 4 + P ^ 4) + C * ε ^ 2 * Ev =
    C * A ^ 4 + C * P ^ 4 + C * (ε ^ 2 * Ev) by ring]

/-- Pure $(A, P)$-controlled exponentially weighted transverse slaving for a single small-amplitude
height solution $h$, with exponential rate $\nu = c_g / 4$. -/
theorem single_wave_pure_slaving {mH MH m0Min cg : ℝ}
    (hmH : 0 < mH) (hMH : mH ≤ MH) (hm0Min : 0 < m0Min) (hcg : 0 < cg) :
    ∃ ε_sl C_sl : ℝ, 0 < ε_sl ∧ ε_sl ≤ min (mH / 2) (min 1 (m0Min * mH ^ 2 / 4)) ∧ 0 < C_sl ∧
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
        ∀ {ε : ℝ}, 0 < ε → ε ≤ ε_sl →
        ∀ {h : ℝ → ℝ → ℝ},
        IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) h →
        (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
          |h q p - laminarHeightProfile (vorticityPrimitive ω) s p| +
            |stripDerivQ h q p| +
            |stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε) →
        ∀ q₀ : ℝ,
        let Ω := vorticityPrimitive ω
        (∫ q : ℝ, expWeight (cg / 4) (q - q₀) * waveTransverseEnergy Ω s h q) ≤
          C_sl * ∫ q : ℝ, expWeight (cg / 4) (q - q₀) *
            (criticalExcess Ω s ^ 2 * waveAmp Ω s h q ^ 2 +
              waveAmp Ω s h q ^ 4 + waveMomentum Ω s h q ^ 4) := by
  obtain ⟨C₀, hC₀_pos, hbasic⟩ := single_wave_basic_bounds hmH hMH hm0Min
  obtain ⟨C_R, hCR_pos, hRsq⟩ := single_wave_Rsq_bound hmH hMH hm0Min
  have hMH_pos : 0 < MH := hmH.trans_le hMH
  let K : ℝ := 8 / cg ^ 2 + 8 / cg
  let M : ℝ := K * (MH + MH ^ 3) * C_R
  have hK_pos : 0 < K := by positivity
  have hM_pos : 0 < M := by positivity
  let ε_cap : ℝ := min (mH / 2) (min 1 (m0Min * mH ^ 2 / 4))
  have hε_cap_pos : 0 < ε_cap := lt_min (half_pos hmH) (lt_min zero_lt_one (by positivity))
  let ε_sl : ℝ := min ε_cap (Real.sqrt (1 / (2 * M)))
  have hε_sl_pos : 0 < ε_sl := lt_min hε_cap_pos (Real.sqrt_pos.mpr (by positivity))
  have hε_sl_le : ε_sl ≤ ε_cap := min_le_left _ _
  let C_sl : ℝ := 2 * max K M
  have hC_sl_pos : 0 < C_sl := by positivity
  refine ⟨ε_sl, C_sl, hε_sl_pos, hε_sl_le, hC_sl_pos, ?_⟩
  intro γ ω hω s hs hI_lo hI_hi hHp_b hm0_lo hcg1 hcg2 ε hε₀ hε_hi h hh hsmall q₀ Ω
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hHp_pos : ∀ p ∈ Icc (0 : ℝ) 1, 0 < laminarDerivProfile Ω s p :=
    fun p hp ↦ hmH.trans_le (hHp_b p hp).1
  have hm0_pos : 0 < criticalModeNorm Ω s := hm0Min.trans_le hm0_lo
  have hν_pos : 0 < cg / 4 := by linarith
  have hcg_le_half : cg ≤ 1 / 2 := by
    have hinv_nn : 0 ≤ ∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p)⁻¹ :=
      integral_nonneg zero_le_one fun p hp ↦ inv_nonneg.mpr (hHp_pos p hp).le
    have hge1 : 1 ≤ 1 + (∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p)⁻¹) /
        criticalModeNorm Ω s := by
      have : 0 ≤ (∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p)⁻¹) / criticalModeNorm Ω s :=
        div_nonneg hinv_nn hm0_pos.le
      linarith
    have hm := mul_le_mul_of_nonneg_left hge1 hcg.le
    linarith
  have hν_small : 8 * (cg / 4) ^ 2 ≤ cg := by
    have hm := mul_le_mul_of_nonneg_right hcg_le_half hcg.le
    linarith [show 8 * (cg / 4) ^ 2 = (1 / 2 : ℝ) * (cg * cg) by ring]
  have hε_cap' : ε ≤ ε_cap := hε_hi.trans hε_sl_le
  let w : ℝ → ℝ → ℝ := fun q p ↦ h q p - laminarHeightProfile Ω s p
  let R₁ : ℝ → ℝ → ℝ := fun q p ↦
    -(stripDerivQ h q p) * (stripDerivP h q p - laminarDerivProfile Ω s p) /
      (stripDerivP h q p * laminarDerivProfile Ω s p)
  let R₂ : ℝ → ℝ → ℝ := fun q p ↦
    -djQuadFlux Ω s p (stripDerivQ h q p) (stripDerivP h q p - laminarDerivProfile Ω s p)
  have hw_c2 := contDiffOn_sub_laminar hω hs hh
  have hh_c1 := hh.memStripC2Holder.contDiffOn.of_le one_le_two
  have hcQ := continuousOn_stripDerivQ_of_contDiffOn_one hh_c1
  have hcP := continuousOn_stripDerivP_of_contDiffOn_one hh_c1
  have hcHp_s : ContinuousOn (fun z : ℝ × ℝ ↦ laminarDerivProfile Ω s z.2) closedUnitStrip :=
    hcHp.comp continuousOn_snd fun _ hz ↦ mem_closedUnitStrip_iff.mp hz
  have hhp_ne_s : ∀ z ∈ closedUnitStrip, stripDerivP h z.1 z.2 ≠ 0 :=
    fun z hz ↦ hh.stripDerivP_ne_zero (mem_closedUnitStrip_iff.mp hz)
  have hHp_ne_s : ∀ z ∈ closedUnitStrip, laminarDerivProfile Ω s z.2 ≠ 0 :=
    fun z hz ↦ (hHp_pos _ (mem_closedUnitStrip_iff.mp hz)).ne'
  have hR₁_cont : ContinuousOn (Function.uncurry R₁) closedUnitStrip :=
    ((hcQ.neg.mul (hcP.sub hcHp_s)).div (hcP.mul hcHp_s) fun z hz ↦
      mul_ne_zero (hhp_ne_s z hz) (hHp_ne_s z hz)).congr fun ⟨_, _⟩ _ ↦ rfl
  have hR₂_cont : ContinuousOn (Function.uncurry R₂) closedUnitStrip := by
    have hcwp : ContinuousOn (fun z : ℝ × ℝ ↦ stripDerivP h z.1 z.2 - laminarDerivProfile Ω s z.2)
        closedUnitStrip := hcP.sub hcHp_s
    have hden1 : ∀ z ∈ closedUnitStrip,
        2 * (laminarDerivProfile Ω s z.2 +
          (stripDerivP h z.1 z.2 - laminarDerivProfile Ω s z.2)) ^ 2 *
          (laminarDerivProfile Ω s z.2) ^ 3 ≠ 0 := fun z hz ↦ by
      rw [add_sub_cancel]
      exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 (hhp_ne_s z hz)))
        (pow_ne_zero 3 (hHp_ne_s z hz))
    have hden2 : ∀ z ∈ closedUnitStrip,
        2 * (laminarDerivProfile Ω s z.2 +
          (stripDerivP h z.1 z.2 - laminarDerivProfile Ω s z.2)) ^ 2 ≠ 0 := fun z hz ↦ by
      rw [add_sub_cancel]
      exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (hhp_ne_s z hz))
    have hG_cont : ContinuousOn (fun z : ℝ × ℝ ↦
        -((stripDerivP h z.1 z.2 - laminarDerivProfile Ω s z.2) ^ 2 *
          (3 * laminarDerivProfile Ω s z.2 +
            2 * (stripDerivP h z.1 z.2 - laminarDerivProfile Ω s z.2)) /
          (2 * (laminarDerivProfile Ω s z.2 +
            (stripDerivP h z.1 z.2 - laminarDerivProfile Ω s z.2)) ^ 2 *
            (laminarDerivProfile Ω s z.2) ^ 3) +
        (stripDerivQ h z.1 z.2) ^ 2 /
          (2 * (laminarDerivProfile Ω s z.2 +
            (stripDerivP h z.1 z.2 - laminarDerivProfile Ω s z.2)) ^ 2))) closedUnitStrip :=
      ((((hcwp.pow 2).mul ((continuousOn_const.mul hcHp_s).add
        (continuousOn_const.mul hcwp))).div
        ((continuousOn_const.mul ((hcHp_s.add hcwp).pow 2)).mul (hcHp_s.pow 3)) hden1).add
        ((hcQ.pow 2).div (continuousOn_const.mul ((hcHp_s.add hcwp).pow 2)) hden2)).neg
    exact hG_cont.congr fun ⟨_, _⟩ _ ↦ by dsimp only [Function.uncurry, R₂]; rw [djQuadFlux_apply]
  obtain ⟨hbot, htop, D, hD_cont, hD_bdd, hdψ, hdΦ⟩ := div_form_of_heightSolution_bdd hω hs hh
  have hd_bdd : ∃ B : ℝ, ∀ z ∈ closedUnitStrip,
      |w z.1 z.2| ≤ B ∧ |stripDerivQ w z.1 z.2| ≤ B ∧ |stripDerivP w z.1 z.2| ≤ B ∧
      |R₁ z.1 z.2| ≤ B ∧ |R₂ z.1 z.2| ≤ B := by
    let B : ℝ := max ε (max (2 * ε ^ 2 / mH ^ 2)
      (((3 * MH + 2) / (mH ^ 5 / 2) + 2 / mH ^ 2) * ε ^ 2)) + 1
    refine ⟨B, fun ⟨q, p⟩ hz ↦ ?_⟩
    have hp : p ∈ Icc (0 : ℝ) 1 := mem_closedUnitStrip_iff.mp hz
    have hsm_lt := hsmall q p hp
    have hw_le : |w q p| ≤ ε := by
      dsimp only [w]
      linarith [abs_nonneg (stripDerivQ h q p),
        abs_nonneg (stripDerivP h q p - laminarDerivProfile Ω s p)]
    have hwq_le : |stripDerivQ w q p| ≤ ε := by
      rw [stripDerivQ_sub_laminar]
      linarith [abs_nonneg (h q p - laminarHeightProfile Ω s p),
        abs_nonneg (stripDerivP h q p - laminarDerivProfile Ω s p)]
    have hwp_le : |stripDerivP w q p| ≤ ε := by
      rw [stripDerivP_sub_laminar hΩ hs hh_c1 hp]
      linarith [abs_nonneg (h q p - laminarHeightProfile Ω s p), abs_nonneg (stripDerivQ h q p)]
    have hhp_lo : mH / 2 ≤ stripDerivP h q p :=
      (hbasic hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_cap' hh hsmall q).1 p hp |>.1
    have hhp_pos : 0 < stripDerivP h q p := by linarith
    have hHp : 0 < laminarDerivProfile Ω s p := hHp_pos p hp
    have hR1_le : |R₁ q p| ≤ 2 * ε ^ 2 / mH ^ 2 := by
      dsimp only [R₁]; rw [abs_div, abs_mul, abs_neg, abs_mul, abs_of_pos hhp_pos,
        abs_of_pos hHp]
      have hnum : |stripDerivQ h q p| *
          |stripDerivP h q p - laminarDerivProfile Ω s p| ≤ ε ^ 2 := by
        rw [stripDerivQ_sub_laminar] at hwq_le
        rw [stripDerivP_sub_laminar hΩ hs hh_c1 hp] at hwp_le
        rw [sq]; exact mul_le_mul hwq_le hwp_le (abs_nonneg _) hε₀.le
      have hden : mH ^ 2 / 2 ≤ stripDerivP h q p * laminarDerivProfile Ω s p := by
        have := mul_le_mul hhp_lo (hHp_b p hp).1 hmH.le hhp_pos.le; linarith
      have hd := div_le_div₀ (sq_nonneg _) hnum (by positivity) hden
      have hr : ε ^ 2 / (mH ^ 2 / 2) = 2 * ε ^ 2 / mH ^ 2 := by field_simp [hmH.ne']
      linarith
    have hR2_le : |R₂ q p| ≤ ((3 * MH + 2) / (mH ^ 5 / 2) + 2 / mH ^ 2) * ε ^ 2 := by
      dsimp only [R₂]; rw [abs_neg, djQuadFlux_apply]
      set wp := stripDerivP h q p - laminarDerivProfile Ω s p
      set wq := stripDerivQ h q p
      have hhp_eq : laminarDerivProfile Ω s p + wp = stripDerivP h q p := by dsimp only [wp]; ring
      rw [hhp_eq]
      rw [stripDerivQ_sub_laminar] at hwq_le
      rw [stripDerivP_sub_laminar hΩ hs hh_c1 hp] at hwp_le
      have hε_1 : ε ≤ 1 := hε_cap'.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hwp2 : wp ^ 2 ≤ ε ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hwp_le 2
      have hwq2 : wq ^ 2 ≤ ε ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hwq_le 2
      have ht1 : |wp ^ 2 * (3 * laminarDerivProfile Ω s p + 2 * wp) /
          (2 * (stripDerivP h q p) ^ 2 * (laminarDerivProfile Ω s p) ^ 3)| ≤
          ((3 * MH + 2) / (mH ^ 5 / 2)) * ε ^ 2 := by
        rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg wp),
          abs_of_pos (by positivity : (0 : ℝ) < 2 * (stripDerivP h q p) ^ 2 *
            (laminarDerivProfile Ω s p) ^ 3)]
        have hlin : |3 * laminarDerivProfile Ω s p + 2 * wp| ≤ 3 * MH + 2 := by
          have h1 := abs_add_le (3 * laminarDerivProfile Ω s p) (2 * wp)
          rw [abs_mul 3, abs_mul 2, abs_of_pos (by norm_num : (0 : ℝ) < 3),
            abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hHp] at h1
          linarith [(hHp_b p hp).2]
        have hden : mH ^ 5 / 2 ≤ 2 * (stripDerivP h q p) ^ 2 * (laminarDerivProfile Ω s p) ^ 3 := by
          have h1 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ mH / 2) hhp_lo 2
          have h2 := pow_le_pow_left₀ hmH.le (hHp_b p hp).1 3
          have h3 := mul_le_mul h1 h2 (by positivity) (sq_nonneg _)
          linarith [show 2 * ((mH / 2) ^ 2 * mH ^ 3) = mH ^ 5 / 2 by ring]
        have hdiv := div_le_div₀ (by positivity) (mul_le_mul hwp2 hlin (abs_nonneg _) (sq_nonneg _))
          (by positivity) hden
        have hr : ε ^ 2 * (3 * MH + 2) / (mH ^ 5 / 2) = ((3 * MH + 2) / (mH ^ 5 / 2)) * ε ^ 2 := by
          ring
        linarith
      have ht2 : |wq ^ 2 / (2 * (stripDerivP h q p) ^ 2)| ≤ (2 / mH ^ 2) * ε ^ 2 := by
        rw [abs_of_nonneg (by positivity)]
        have hden : mH ^ 2 / 2 ≤ 2 * (stripDerivP h q p) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ mH / 2) hhp_lo 2
          linarith [show 2 * (mH / 2) ^ 2 = mH ^ 2 / 2 by ring]
        have hdiv := div_le_div₀ (sq_nonneg _) hwq2 (by positivity) hden
        have hr : ε ^ 2 / (mH ^ 2 / 2) = (2 / mH ^ 2) * ε ^ 2 := by field_simp [hmH.ne']
        linarith
      linarith [abs_add_le
        (wp ^ 2 * (3 * laminarDerivProfile Ω s p + 2 * wp) /
          (2 * (stripDerivP h q p) ^ 2 * (laminarDerivProfile Ω s p) ^ 3))
        (wq ^ 2 / (2 * (stripDerivP h q p) ^ 2))]
    have hb1 : ε ≤ B := by
      dsimp only [B]
      linarith [le_max_left ε
        (max (2 * ε ^ 2 / mH ^ 2) (((3 * MH + 2) / (mH ^ 5 / 2) + 2 / mH ^ 2) * ε ^ 2))]
    have hb2 : 2 * ε ^ 2 / mH ^ 2 ≤ B := by
      dsimp only [B]
      linarith [le_max_left (2 * ε ^ 2 / mH ^ 2)
          (((3 * MH + 2) / (mH ^ 5 / 2) + 2 / mH ^ 2) * ε ^ 2),
        le_max_right ε
          (max (2 * ε ^ 2 / mH ^ 2) (((3 * MH + 2) / (mH ^ 5 / 2) + 2 / mH ^ 2) * ε ^ 2))]
    have hb3 : ((3 * MH + 2) / (mH ^ 5 / 2) + 2 / mH ^ 2) * ε ^ 2 ≤ B := by
      dsimp only [B]
      linarith [le_max_right (2 * ε ^ 2 / mH ^ 2)
          (((3 * MH + 2) / (mH ^ 5 / 2) + 2 / mH ^ 2) * ε ^ 2),
        le_max_right ε
          (max (2 * ε ^ 2 / mH ^ 2) (((3 * MH + 2) / (mH ^ 5 / 2) + 2 / mH ^ 2) * ε ^ 2))]
    exact ⟨hw_le.trans hb1, hwq_le.trans hb1, hwp_le.trans hb1, hR1_le.trans hb2, hR2_le.trans hb3⟩
  have htop' : ∀ q : ℝ, stripDerivP w q 1 / (laminarDerivProfile Ω s 1) ^ 3 + R₂ q 1 = w q 1 := by
    intro q; rw [stripDerivP_sub_laminar hΩ hs hh_c1 (right_mem_Icc.mpr zero_le_one)]
    simpa only [Ω, w, R₂, sub_eq_add_neg] using htop q
  have hdΨ : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun x ↦ stripDerivQ w x p / laminarDerivProfile Ω s p + R₁ x p) (D q p) q := by
    intro q p hp
    have heq : (fun x ↦ stripDerivQ w x p / laminarDerivProfile Ω s p + R₁ x p) =
        fun x ↦ stripDerivQ h x p / stripDerivP h x p := by
      ext x; rw [stripDerivQ_sub_laminar]; dsimp only [R₁]
      have h1 := hh.stripDerivP_ne_zero (q := x) hp
      have h2 := (hHp_pos p hp).ne'
      field_simp [h1, h2]; ring
    rw [heq]; exact hdψ q p hp
  have hdΦ' : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun p' ↦ stripDerivP w q p' / (laminarDerivProfile Ω s p') ^ 3 + R₂ q p')
        (-D q p) (Icc (0 : ℝ) 1) p := by
    intro q p hp
    refine (hdΦ q p hp).congr (fun p' hp' ↦ ?_) ?_
    · rw [stripDerivP_sub_laminar hΩ hs hh_c1 hp']; dsimp only [R₂]; ring
    · rw [stripDerivP_sub_laminar hΩ hs hh_c1 hp]; dsimp only [R₂]; ring
  have hms := master_slaving_inequality hΩ hs hmH hMH hcg hν_pos hI_hi hHp_b hcg1 hcg2 hν_small
    hw_c2 hR₁_cont hR₂_cont hD_cont hd_bdd hD_bdd hbot htop' hdΨ hdΦ' q₀
  have hEv_eq : ∀ q : ℝ, (∫ p in (0 : ℝ)..1,
      (transversePart Ω s w q p ^ 2 / laminarDerivProfile Ω s p +
        (stripDerivQ w q p - centerAmp Ω s (stripDerivQ w) q * criticalMode Ω s p) ^ 2 /
          laminarDerivProfile Ω s p +
        (stripDerivP w q p - centerAmp Ω s w q *
          ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 2 /
          (laminarDerivProfile Ω s p) ^ 3)) = waveTransverseEnergy Ω s h q := fun q ↦ by
    rw [waveTransverseEnergy_apply]
    have hsw : stripDerivQ w = stripDerivQ h := funext fun x ↦ funext fun p ↦
      stripDerivQ_sub_laminar Ω s h x p
    refine integral_congr fun p hp ↦ ?_
    rw [uIcc_of_le zero_le_one] at hp
    rw [hsw, stripDerivP_sub_laminar hΩ hs hh_c1 hp]; rfl
  have hlhs_eq : (∫ q : ℝ, expWeight (cg / 4) (q - q₀) *
      ∫ p in (0 : ℝ)..1,
        (transversePart Ω s w q p ^ 2 / laminarDerivProfile Ω s p +
          (stripDerivQ w q p - centerAmp Ω s (stripDerivQ w) q * criticalMode Ω s p) ^ 2 /
            laminarDerivProfile Ω s p +
          (stripDerivP w q p - centerAmp Ω s w q *
            ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 2 /
            (laminarDerivProfile Ω s p) ^ 3)) =
      ∫ q : ℝ, expWeight (cg / 4) (q - q₀) * waveTransverseEnergy Ω s h q :=
    integral_congr_ae (Eventually.of_forall fun q ↦ by dsimp only; rw [hEv_eq q])
  dsimp only at hms
  change (∫ q : ℝ, expWeight (cg / 4) (q - q₀) *
      ∫ p in (0 : ℝ)..1,
        (transversePart Ω s w q p ^ 2 / laminarDerivProfile Ω s p +
          (stripDerivQ w q p - centerAmp Ω s (stripDerivQ w) q * criticalMode Ω s p) ^ 2 /
            laminarDerivProfile Ω s p +
          (stripDerivP w q p - centerAmp Ω s w q *
            ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 2 /
            (laminarDerivProfile Ω s p) ^ 3)) ≤
      K * (criticalExcess Ω s ^ 2 *
          (∫ q : ℝ, expWeight (cg / 4) (q - q₀) * waveAmp Ω s h q ^ 2) +
        (MH + MH ^ 3) * ∫ q : ℝ, expWeight (cg / 4) (q - q₀) *
          ∫ p in (0 : ℝ)..1, (R₁ q p ^ 2 + R₂ q p ^ 2)) at hms
  rw [hlhs_eq] at hms
  obtain ⟨_, _, _, _, hA_cont, _, hP_cont, _, _, hEv_cont⟩ := single_wave_derivs_and_cont hω hs hh
  have hEv_bdd : ∃ B : ℝ, ∀ q : ℝ, |waveTransverseEnergy Ω s h q| ≤ B :=
    ⟨C₀ * ε ^ 2, fun q ↦ by
      rw [abs_of_nonneg (slice_v1_sq_le_Ev hω hs hmH hHp_b hh q).1]
      exact (hbasic hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_cap' hh hsmall q).2.2.2.2.1⟩
  have hIA2 : Integrable (fun q ↦ expWeight (cg / 4) (q - q₀) * waveAmp Ω s h q ^ 2) :=
    integrable_expWeight_shift_mul hν_pos q₀ (hA_cont.pow 2)
      ⟨(C₀ * ε) ^ 2, fun q ↦ by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((hbasic hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_cap' hh hsmall q).2.1) 2⟩
  have hIA4P4 : Integrable (fun q ↦ expWeight (cg / 4) (q - q₀) *
      (waveAmp Ω s h q ^ 4 + waveMomentum Ω s h q ^ 4)) :=
    integrable_expWeight_shift_mul hν_pos q₀ ((hA_cont.pow 4).add (hP_cont.pow 4))
      ⟨2 * (C₀ * ε) ^ 4, fun q ↦ by
        have h1 : |waveAmp Ω s h q| ^ 4 ≤ (C₀ * ε) ^ 4 := pow_le_pow_left₀ (abs_nonneg _)
          ((hbasic hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_cap' hh hsmall q).2.1) 4
        have h2 : |waveMomentum Ω s h q| ^ 4 ≤ (C₀ * ε) ^ 4 := pow_le_pow_left₀ (abs_nonneg _)
          ((hbasic hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_cap' hh hsmall q).2.2.2.1) 4
        rw [← abs_pow, abs_of_nonneg (by positivity)] at h1 h2
        rw [abs_of_nonneg (by positivity)]; linarith⟩
  have hIEv : Integrable (fun q ↦ expWeight (cg / 4) (q - q₀) * waveTransverseEnergy Ω s h q) :=
    integrable_expWeight_shift_mul hν_pos q₀ hEv_cont hEv_bdd
  have hIR : Integrable (fun q ↦ expWeight (cg / 4) (q - q₀) *
      ∫ p in (0 : ℝ)..1, (R₁ q p ^ 2 + R₂ q p ^ 2)) := by
    obtain ⟨B, hB⟩ := hd_bdd
    have hR12_c : ContinuousOn (Function.uncurry fun q p ↦ R₁ q p ^ 2 + R₂ q p ^ 2)
        closedUnitStrip := ((hR₁_cont.pow 2).add (hR₂_cont.pow 2)).congr fun ⟨_, _⟩ _ ↦ rfl
    refine integrable_expWeight_shift_mul hν_pos q₀ (continuous_strip_integral hR12_c)
      ⟨2 * max B 0 ^ 2, fun q ↦ ?_⟩
    rw [abs_of_nonneg (integral_nonneg zero_le_one fun _ _ ↦ by positivity)]
    have hcont_q : ContinuousOn (fun p ↦ R₁ q p ^ 2 + R₂ q p ^ 2) (Icc (0 : ℝ) 1) :=
      (hR12_c.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hp ↦ ⟨mem_univ q, hp⟩).congr fun _ _ ↦ rfl
    calc (∫ p in (0 : ℝ)..1, (R₁ q p ^ 2 + R₂ q p ^ 2))
        ≤ ∫ _ in (0 : ℝ)..1, (2 * max B 0 ^ 2) := by
          refine integral_mono_on zero_le_one (hcont_q.intervalIntegrable_of_Icc zero_le_one)
            intervalIntegrable_const fun p hp ↦ ?_
          have hb := hB (q, p) ⟨mem_univ q, hp⟩
          have h1 : R₁ q p ^ 2 ≤ max B 0 ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hb.2.2.2.1.trans (le_max_left _ _)) 2
          have h2 : R₂ q p ^ 2 ≤ max B 0 ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hb.2.2.2.2.trans (le_max_left _ _)) 2
          linarith
      _ = 2 * max B 0 ^ 2 := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  have hR_int : (∫ q : ℝ, expWeight (cg / 4) (q - q₀) *
      ∫ p in (0 : ℝ)..1, (R₁ q p ^ 2 + R₂ q p ^ 2)) ≤
      C_R * (∫ q : ℝ, expWeight (cg / 4) (q - q₀) *
        (waveAmp Ω s h q ^ 4 + waveMomentum Ω s h q ^ 4)) +
      C_R * ε ^ 2 * (∫ q : ℝ, expWeight (cg / 4) (q - q₀) * waveTransverseEnergy Ω s h q) := by
    have hsum_int : Integrable (fun q ↦
        C_R * (expWeight (cg / 4) (q - q₀) * (waveAmp Ω s h q ^ 4 + waveMomentum Ω s h q ^ 4)) +
        (C_R * ε ^ 2) * (expWeight (cg / 4) (q - q₀) * waveTransverseEnergy Ω s h q)) :=
      (hIA4P4.const_mul C_R).add (hIEv.const_mul (C_R * ε ^ 2))
    calc (∫ q : ℝ, expWeight (cg / 4) (q - q₀) * ∫ p in (0 : ℝ)..1, (R₁ q p ^ 2 + R₂ q p ^ 2))
        ≤ ∫ q : ℝ, (C_R * (expWeight (cg / 4) (q - q₀) *
            (waveAmp Ω s h q ^ 4 + waveMomentum Ω s h q ^ 4)) +
          (C_R * ε ^ 2) * (expWeight (cg / 4) (q - q₀) * waveTransverseEnergy Ω s h q)) := by
          refine integral_mono hIR hsum_int fun q ↦ ?_
          have hq := hRsq hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_cap' hh hsmall q
          have hmul := mul_le_mul_of_nonneg_left hq (expWeight_nonneg (cg / 4) (q - q₀))
          linarith
      _ = C_R * (∫ q : ℝ, expWeight (cg / 4) (q - q₀) *
            (waveAmp Ω s h q ^ 4 + waveMomentum Ω s h q ^ 4)) +
          C_R * ε ^ 2 * (∫ q : ℝ, expWeight (cg / 4) (q - q₀) * waveTransverseEnergy Ω s h q) := by
          rw [integral_add (hIA4P4.const_mul C_R) (hIEv.const_mul (C_R * ε ^ 2)),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hM_eps : M * ε ^ 2 ≤ 1 / 2 := by
    have h2 : ε ^ 2 ≤ 1 / (2 * M) :=
      (pow_le_pow_left₀ hε₀.le (hε_hi.trans (min_le_right _ _)) 2).trans_eq
        (Real.sq_sqrt (by positivity))
    have h3 := mul_le_mul_of_nonneg_left h2 hM_pos.le
    have hr : M * (1 / (2 * M)) = 1 / 2 := by field_simp [hM_pos.ne']
    linarith
  have hIv_nn : 0 ≤ ∫ q : ℝ, expWeight (cg / 4) (q - q₀) * waveTransverseEnergy Ω s h q :=
    integral_nonneg fun q ↦ mul_nonneg (expWeight_nonneg _ _)
      (slice_v1_sq_le_Ev hω hs hmH hHp_b hh q).1
  have hhalf : (1 / 2 : ℝ) * (∫ q : ℝ, expWeight (cg / 4) (q - q₀) *
      waveTransverseEnergy Ω s h q) ≤
      K * (criticalExcess Ω s ^ 2 * ∫ q : ℝ, expWeight (cg / 4) (q - q₀) * waveAmp Ω s h q ^ 2) +
      M * ∫ q : ℝ, expWeight (cg / 4) (q - q₀) *
        (waveAmp Ω s h q ^ 4 + waveMomentum Ω s h q ^ 4) := by
    have hcomb := mul_le_mul_of_nonneg_left hR_int (show (0 : ℝ) ≤ K * (MH + MH ^ 3) by positivity)
    have habsorb : M * ε ^ 2 * (∫ q : ℝ, expWeight (cg / 4) (q - q₀) *
        waveTransverseEnergy Ω s h q) ≤
        (1 / 2 : ℝ) * (∫ q : ℝ, expWeight (cg / 4) (q - q₀) * waveTransverseEnergy Ω s h q) :=
      mul_le_mul_of_nonneg_right hM_eps hIv_nn
    have hring1 : K * (criticalExcess Ω s ^ 2 *
          (∫ q : ℝ, expWeight (cg / 4) (q - q₀) * waveAmp Ω s h q ^ 2) +
        (MH + MH ^ 3) * ∫ q : ℝ, expWeight (cg / 4) (q - q₀) *
          ∫ p in (0 : ℝ)..1, (R₁ q p ^ 2 + R₂ q p ^ 2)) =
        K * (criticalExcess Ω s ^ 2 *
          ∫ q : ℝ, expWeight (cg / 4) (q - q₀) * waveAmp Ω s h q ^ 2) +
        K * (MH + MH ^ 3) * ∫ q : ℝ, expWeight (cg / 4) (q - q₀) *
          ∫ p in (0 : ℝ)..1, (R₁ q p ^ 2 + R₂ q p ^ 2) := by ring
    have hring2 : K * (MH + MH ^ 3) * (C_R * (∫ q : ℝ, expWeight (cg / 4) (q - q₀) *
          (waveAmp Ω s h q ^ 4 + waveMomentum Ω s h q ^ 4)) +
        C_R * ε ^ 2 * (∫ q : ℝ, expWeight (cg / 4) (q - q₀) * waveTransverseEnergy Ω s h q)) =
        M * (∫ q : ℝ, expWeight (cg / 4) (q - q₀) *
          (waveAmp Ω s h q ^ 4 + waveMomentum Ω s h q ^ 4)) +
        M * ε ^ 2 * (∫ q : ℝ, expWeight (cg / 4) (q - q₀) * waveTransverseEnergy Ω s h q) := by
      dsimp only [M]; ring
    linarith
  have hRHS_eq : (∫ q : ℝ, expWeight (cg / 4) (q - q₀) *
      (criticalExcess Ω s ^ 2 * waveAmp Ω s h q ^ 2 +
        waveAmp Ω s h q ^ 4 + waveMomentum Ω s h q ^ 4)) =
      criticalExcess Ω s ^ 2 * (∫ q : ℝ, expWeight (cg / 4) (q - q₀) * waveAmp Ω s h q ^ 2) +
      ∫ q : ℝ, expWeight (cg / 4) (q - q₀) *
        (waveAmp Ω s h q ^ 4 + waveMomentum Ω s h q ^ 4) := by
    have heq : (fun q ↦ expWeight (cg / 4) (q - q₀) *
        (criticalExcess Ω s ^ 2 * waveAmp Ω s h q ^ 2 +
          waveAmp Ω s h q ^ 4 + waveMomentum Ω s h q ^ 4)) =
        fun q ↦ criticalExcess Ω s ^ 2 * (expWeight (cg / 4) (q - q₀) * waveAmp Ω s h q ^ 2) +
          expWeight (cg / 4) (q - q₀) * (waveAmp Ω s h q ^ 4 + waveMomentum Ω s h q ^ 4) := by
      ext q; ring
    rw [heq, integral_add (hIA2.const_mul _) hIA4P4, MeasureTheory.integral_const_mul]
  rw [hRHS_eq]
  have h1_nn : 0 ≤ criticalExcess Ω s ^ 2 *
      ∫ q : ℝ, expWeight (cg / 4) (q - q₀) * waveAmp Ω s h q ^ 2 :=
    mul_nonneg (sq_nonneg _)
      (integral_nonneg fun q ↦ mul_nonneg (expWeight_nonneg _ _) (sq_nonneg _))
  have h2_nn : 0 ≤ ∫ q : ℝ, expWeight (cg / 4) (q - q₀) *
      (waveAmp Ω s h q ^ 4 + waveMomentum Ω s h q ^ 4) :=
    integral_nonneg fun q ↦ mul_nonneg (expWeight_nonneg _ _) (by positivity)
  have hle1 := mul_le_mul_of_nonneg_right (le_max_left K M) h1_nn
  have hle2 := mul_le_mul_of_nonneg_right (le_max_right K M) h2_nn
  dsimp only [C_sl]; linarith

end SingleWaveNonlinearBounds

end WaterWave
