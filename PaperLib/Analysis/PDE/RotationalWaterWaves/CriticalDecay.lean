/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.RotationalWaterWaves.CriticalLocalized

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform Strip Decay from Vanishing Localized Critical Energy

This module develops two-dimensional strip Lipschitz and exponentially weighted $L^2$
box-interpolation bounds on the closed unit strip $\overline{S} = \mathbb{R} \times [0, 1]$, and
applies them to upgrade asymptotic vanishing of the localized reduced energy
`WaterWave.waveLocalEnergy` as $|q_0| \to \infty$ (together with slice derivative control and
localized transverse slaving) to uniform $C^1(\overline{S})$ convergence
`WaterWave.TendstoLaminarInStripAtInfty`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `PaperLib.Analysis.RotationalWaterWaves.strip_lipschitz_of_derivs_bdd`: uniform strip Lipschitz
  estimate from uniform bounds on horizontal and vertical partial derivatives.
- `PaperLib.Analysis.RotationalWaterWaves.abs_lt_of_lipschitz_expWeight_l2`: 2D Lipschitz
  box-interpolation upgrade from exponentially weighted strip $L^2$ smallness to pointwise
  supremum bounds on vertical slices $\{q_0\} \times [0, 1]$.
- `PaperLib.Analysis.RotationalWaterWaves.tendstoLaminarInStripAtInfty_of_waveLocalEnergy_vanish`:
  upgrades asymptotic decay of `WaterWave.waveLocalEnergy` as $|q_0| \to \infty$ (with slice $L^2$
  control and localized transverse slaving) to `WaterWave.TendstoLaminarInStripAtInfty`.

## References

- A. Constantin, *Nonlinear Water Waves with Applications to Wave-Current Interactions and
  Tsunamis*, CBMS-NSF Reg. Conf. Ser. Appl. Math. 81, SIAM, 2011,
  DOI `10.1137/1.9781611971873`.
- D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, DOI `10.1007/978-3-642-61798-0`.
- M. D. Groves and E. Wahlén, *Small-amplitude Stokes and solitary gravity water waves with an
  arbitrary distribution of vorticity*, Phys. D 237 (2008), 1530–1538,
  DOI `10.1016/j.physd.2008.03.015`.
- V. M. Hur, *Exact solitary water waves with vorticity*, Arch. Ration. Mech. Anal. 188 (2008),
  213–244, DOI `10.1007/s00205-007-0064-6`.
-/

open scoped Topology
open Set Filter MeasureTheory intervalIntegral
open WaterWave

namespace PaperLib.Analysis.RotationalWaterWaves

public section CriticalStripDecay

/-! ### 2D strip Lipschitz bounds and exponentially weighted $L^2$ box interpolation -/

/-- Uniform strip Lipschitz estimate on $\overline{S} = \mathbb{R} \times [0, 1]$ from uniform
bounds on both strip partial derivatives. -/
theorem strip_lipschitz_of_derivs_bdd {F Fq Fp : ℝ → ℝ → ℝ} {L : ℝ}
    (hdq : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivAt (fun x ↦ F x p) (Fq q p) q)
    (hdp : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (F q) (Fp q p) (Icc (0 : ℝ) 1) p)
    (hFq : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, |Fq q p| ≤ L)
    (hFp : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, |Fp q p| ≤ L) :
    ∀ q₁ q₂ : ℝ, ∀ p₁ ∈ Icc (0 : ℝ) 1, ∀ p₂ ∈ Icc (0 : ℝ) 1,
      |F q₁ p₁ - F q₂ p₂| ≤ L * (|q₁ - q₂| + |p₁ - p₂|) := by
  intro q₁ q₂ p₁ hp₁ p₂ hp₂
  have h1 : |F q₁ p₁ - F q₂ p₁| ≤ L * |q₁ - q₂| := by
    have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x ↦ F x p₁) (f' := fun x ↦ Fq x p₁) (C := L)
      (fun x _ ↦ (hdq x p₁ hp₁).hasDerivWithinAt)
      (fun x _ ↦ by simpa only [Real.norm_eq_abs] using hFq x p₁ hp₁)
      (mem_univ q₂) (mem_univ q₁)
    simpa only [Real.norm_eq_abs] using hmvt
  have h2 : |F q₂ p₁ - F q₂ p₂| ≤ L * |p₁ - p₂| := by
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := F q₂) (f' := Fp q₂) (C := L) (fun p hp ↦ hdp q₂ p hp)
      (fun p hp ↦ by simpa only [Real.norm_eq_abs] using hFp q₂ p hp) hp₂ hp₁
    simpa only [Real.norm_eq_abs] using hmvt
  have htri : |F q₁ p₁ - F q₂ p₂| ≤ |F q₁ p₁ - F q₂ p₁| + |F q₂ p₁ - F q₂ p₂| := by
    have heq : F q₁ p₁ - F q₂ p₂ = (F q₁ p₁ - F q₂ p₁) + (F q₂ p₁ - F q₂ p₂) := by ring
    rw [heq]; exact abs_add_le _ _
  linarith only [htri, h1, h2]

/-- Two-dimensional Lipschitz box interpolation: if $F$ is continuous, uniformly bounded, and
$L$-Lipschitz on $\overline{S} = \mathbb{R} \times [0, 1]$, and its exponentially weighted strip
$L^2$ norm centered at $q_0$ is strictly smaller than
$e^{-2\nu}\delta_\varepsilon^2 (\varepsilon^2 / 4)$ with
$\delta_\varepsilon = \min\bigl(\tfrac{1}{2}, \tfrac{\varepsilon}{4(L+1)}\bigr)$, then
$|F(q_0, p_0)| < \varepsilon$ for every $p_0 \in [0, 1]$. -/
theorem abs_lt_of_lipschitz_expWeight_l2 {F : ℝ → ℝ → ℝ} {ν L ε q₀ : ℝ}
    (hν : 0 < ν) (hL : 0 ≤ L) (hε : 0 < ε)
    (hF_cont : ContinuousOn (Function.uncurry F) closedUnitStrip)
    (hF_bdd : ∃ M : ℝ, ∀ z ∈ closedUnitStrip, |F z.1 z.2| ≤ M)
    (hF_lip : ∀ q₁ q₂ : ℝ, ∀ p₁ ∈ Icc (0 : ℝ) 1, ∀ p₂ ∈ Icc (0 : ℝ) 1,
      |F q₁ p₁ - F q₂ p₂| ≤ L * (|q₁ - q₂| + |p₁ - p₂|))
    (hlt : (∫ q : ℝ, expWeight ν (q - q₀) * ∫ p in (0 : ℝ)..1, F q p ^ 2) <
      Real.exp (-2 * ν) * (min (1 / 2 : ℝ) (ε / (4 * (L + 1)))) ^ 2 * (ε ^ 2 / 4)) :
    ∀ p₀ ∈ Icc (0 : ℝ) 1, |F q₀ p₀| < ε := by
  intro p₀ hp₀
  by_contra hge
  push Not at hge
  let δ : ℝ := min (1 / 2 : ℝ) (ε / (4 * (L + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_lip : 2 * L * δ ≤ ε / 2 := by
    have h1 : δ ≤ ε / (4 * (L + 1)) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * L by positivity)
    have hden : 0 < 4 * (L + 1) := by positivity
    have h3 : 2 * L * (ε / (4 * (L + 1))) ≤ ε / 2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ hden zero_lt_two]
      have : 0 ≤ ε := hε.le
      nlinarith
    exact h2.trans h3
  have hex_I : ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ b - a = δ ∧
      ∀ p ∈ Icc a b, |p - p₀| ≤ δ := by
    rcases le_or_gt p₀ (1 / 2 : ℝ) with hlo | hhi
    · refine ⟨p₀, p₀ + δ, hp₀.1, by linarith only [hδ_pos], by linarith only [hlo, hδ_le_half],
        by ring, fun p hp ↦ ?_⟩
      rw [abs_of_nonneg (by linarith only [hp.1])]; linarith only [hp.2]
    · refine ⟨p₀ - δ, p₀, by linarith only [hhi, hδ_le_half], by linarith only [hδ_pos], hp₀.2,
        by ring, fun p hp ↦ ?_⟩
      rw [abs_of_nonpos (by linarith only [hp.2])]; linarith only [hp.1]
  obtain ⟨a, b, ha0, hab, hb1, hba, hp_dist⟩ := hex_I
  have hF2_cont : ContinuousOn (Function.uncurry fun q p ↦ F q p ^ 2) closedUnitStrip :=
    hF_cont.pow 2
  have hIF_cont : Continuous (fun q : ℝ ↦ ∫ p in (0 : ℝ)..1, F q p ^ 2) :=
    continuous_strip_integral hF2_cont
  obtain ⟨MF, hMF⟩ := hF_bdd
  have hMF_nn : 0 ≤ MF :=
    (abs_nonneg _).trans (hMF (0, 0) ⟨mem_univ 0, left_mem_Icc.mpr zero_le_one⟩)
  have hIF_bdd : ∃ B : ℝ, ∀ q : ℝ, |∫ p in (0 : ℝ)..1, F q p ^ 2| ≤ B := by
    refine ⟨MF ^ 2, fun q ↦ ?_⟩
    have hnn : 0 ≤ ∫ p in (0 : ℝ)..1, F q p ^ 2 :=
      integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    rw [abs_of_nonneg hnn]
    calc (∫ p in (0 : ℝ)..1, F q p ^ 2)
        ≤ ∫ _ in (0 : ℝ)..1, MF ^ 2 :=
          integral_mono_on zero_le_one
            ((hF2_cont.comp (continuous_const.prodMk continuous_id).continuousOn
              fun p hp ↦ ⟨mem_univ q, hp⟩).intervalIntegrable_of_Icc zero_le_one)
            intervalIntegrable_const fun p hp ↦ by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hMF (q, p) ⟨mem_univ q, hp⟩) 2
      _ = MF ^ 2 := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  have hI_all := integrable_expWeight_shift_mul hν q₀ hIF_cont hIF_bdd
  have hslice_lo : ∀ q ∈ Icc q₀ (q₀ + δ), δ * (ε ^ 2 / 4) ≤ ∫ p in (0 : ℝ)..1, F q p ^ 2 := by
    intro q hq
    have hslice_cont : ContinuousOn (fun p ↦ F q p ^ 2) (Icc (0 : ℝ) 1) :=
      hF2_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun p hp ↦ ⟨mem_univ q, hp⟩
    have hI01 : IntegrableOn (fun p ↦ F q p ^ 2) (Ioc (0 : ℝ) 1) volume :=
      (hslice_cont.intervalIntegrable_of_Icc zero_le_one).1
    have hsub : Ioc a b ⊆ Ioc (0 : ℝ) 1 := fun p hp ↦ ⟨lt_of_le_of_lt ha0 hp.1, hp.2.trans hb1⟩
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hm1 : (∫ p in Ioc a b, F q p ^ 2) ≤ ∫ p in Ioc (0 : ℝ) 1, F q p ^ 2 :=
      setIntegral_mono_set hI01 (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall hsub)
    have hm2 : δ * (ε ^ 2 / 4) ≤ ∫ p in Ioc a b, F q p ^ 2 := by
      have hconst : (∫ _ in Ioc a b, (ε ^ 2 / 4)) = δ * (ε ^ 2 / 4) := by
        rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const, smul_eq_mul,
          hba]
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hI01.mono_set hsub) measurableSet_Ioc fun p hp ↦ ?_
      have hp_Icc : p ∈ Icc (0 : ℝ) 1 := ⟨ha0.trans hp.1.le, hp.2.trans hb1⟩
      have hq_dist : |q - q₀| ≤ δ := by
        rw [abs_of_nonneg (by linarith only [hq.1])]; linarith only [hq.2]
      have hlip := hF_lip q q₀ p hp_Icc p₀ hp₀
      have hdiff : |F q p - F q₀ p₀| ≤ ε / 2 := by
        have h1 := mul_le_mul_of_nonneg_left (add_le_add hq_dist (hp_dist p ⟨hp.1.le, hp.2⟩)) hL
        linarith only [hlip, h1, hδ_lip]
      have habs_lo : ε / 2 ≤ |F q p| := by
        have htri : |F q₀ p₀| - |F q p| ≤ |F q p - F q₀ p₀| := by
          rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub (F q₀ p₀) (F q p)
        linarith only [hge, hdiff, htri]
      have hsq := pow_le_pow_left₀ (by positivity) habs_lo 2
      rw [sq_abs] at hsq
      linarith only [hsq, show (ε / 2) ^ 2 = ε ^ 2 / 4 by ring]
    exact hm2.trans hm1
  have hfull_lo : Real.exp (-2 * ν) * δ ^ 2 * (ε ^ 2 / 4) ≤
      ∫ q : ℝ, expWeight ν (q - q₀) * ∫ p in (0 : ℝ)..1, F q p ^ 2 := by
    have hm1 : (∫ q in Ioc q₀ (q₀ + δ), expWeight ν (q - q₀) * ∫ p in (0 : ℝ)..1, F q p ^ 2) ≤
        ∫ q : ℝ, expWeight ν (q - q₀) * ∫ p in (0 : ℝ)..1, F q p ^ 2 :=
      setIntegral_le_integral hI_all (Eventually.of_forall fun q ↦
        mul_nonneg (expWeight_nonneg _ _) (integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _))
    have hm2 : Real.exp (-2 * ν) * δ ^ 2 * (ε ^ 2 / 4) ≤
        ∫ q in Ioc q₀ (q₀ + δ), expWeight ν (q - q₀) * ∫ p in (0 : ℝ)..1, F q p ^ 2 := by
      have hconst : (∫ _ in Ioc q₀ (q₀ + δ), Real.exp (-2 * ν) * (δ * (ε ^ 2 / 4))) =
          Real.exp (-2 * ν) * δ ^ 2 * (ε ^ 2 / 4) := by
        rw [← intervalIntegral.integral_of_le (by linarith only [hδ_pos]),
          intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        hI_all.integrableOn measurableSet_Ioc fun q hq ↦ ?_
      have hw : Real.exp (-2 * ν) ≤ expWeight ν (q - q₀) := by
        rw [expWeight_apply]
        apply Real.exp_le_exp.mpr
        have hxq : |q - q₀| ≤ 1 := by
          rw [abs_of_nonneg (by linarith only [hq.1])]; linarith only [hq.2, hδ_le_half]
        have h1 := mul_le_mul_of_nonneg_left hxq (show (0 : ℝ) ≤ 2 * ν by positivity)
        linarith only [h1]
      exact mul_le_mul hw (hslice_lo q ⟨hq.1.le, hq.2⟩) (by positivity) (expWeight_nonneg _ _)
    exact hm2.trans hm1
  linarith only [hfull_lo, hlt]

/-! ### Uniform strip decay from vanishing localized reduced energy -/

private lemma abs_centerAmp_le_of_bdd {Ω : ℝ → ℝ} {s mH M : ℝ}
    (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) (hs : IsAdmissibleLaminarSpeed Ω s)
    (hmH : 0 < mH) (hM : 0 ≤ M)
    (hHp_lo : ∀ p ∈ Icc (0 : ℝ) 1, mH ≤ laminarDerivProfile Ω s p)
    {u : ℝ → ℝ → ℝ} (hu_cont : ContinuousOn (Function.uncurry u) closedUnitStrip)
    (hu_bdd : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, |u q p| ≤ M) (q : ℝ) :
    |centerAmp Ω s u q| ≤ |(criticalModeNorm Ω s)⁻¹| * (M / mH) := by
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hcψ := continuousOn_criticalMode hΩ hs
  have hHp_pos : ∀ p ∈ Icc (0 : ℝ) 1, 0 < laminarDerivProfile Ω s p :=
    fun p hp ↦ hmH.trans_le (hHp_lo p hp)
  have hu_q : ContinuousOn (u q) (Icc (0 : ℝ) 1) :=
    hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun p hp ↦ ⟨mem_univ q, hp⟩
  have hcont : ContinuousOn (fun p ↦ u q p * criticalMode Ω s p / laminarDerivProfile Ω s p)
      (Icc (0 : ℝ) 1) :=
    (hu_q.mul hcψ).div hcHp fun _ hp ↦ (hHp_pos _ hp).ne'
  have hint : |∫ p in (0 : ℝ)..1, u q p * criticalMode Ω s p / laminarDerivProfile Ω s p| ≤
      M / mH := by
    calc |∫ p in (0 : ℝ)..1, u q p * criticalMode Ω s p / laminarDerivProfile Ω s p|
        ≤ ∫ p in (0 : ℝ)..1, |u q p * criticalMode Ω s p / laminarDerivProfile Ω s p| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _ in (0 : ℝ)..1, (M / mH) := by
          refine integral_mono_on zero_le_one (hcont.abs.intervalIntegrable_of_Icc zero_le_one)
            intervalIntegrable_const fun p hp ↦ ?_
          have hψb := criticalMode_mem_Icc hΩ hs hp
          rw [abs_div, abs_mul, abs_of_pos (hHp_pos p hp), abs_of_nonneg hψb.1]
          have hnum : |u q p| * criticalMode Ω s p ≤ M := by
            nlinarith [hu_bdd q p hp, hψb.1, hψb.2]
          exact div_le_div₀ hM hnum hmH (hHp_lo p hp)
      _ = M / mH := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  rw [centerAmp_apply, abs_mul]
  exact mul_le_mul_of_nonneg_left hint (abs_nonneg _)

/-- Upgrade asymptotic vanishing of `waveLocalEnergy Ω s ν h q₀` as $|q_0| \to \infty$ (together
with slice-$L^2$ derivative control and localized transverse slaving) to uniform $C^1(\overline{S})$
convergence `TendstoLaminarInStripAtInfty`. -/
theorem tendstoLaminarInStripAtInfty_of_waveLocalEnergy_vanish
    {ν C_loc C_slice : ℝ} (hν : 0 < ν) (hCloc : 0 ≤ C_loc)
    {γ : ℝ} {ω : ℝ → ℝ} (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hμ_pos : 0 < criticalExcess (vorticityPrimitive ω) s)
    {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) h)
    (hslice_q : ∀ q : ℝ,
      (∫ p in (0 : ℝ)..1, stripDerivQ h q p ^ 2) ≤
        C_slice * (waveAmp (vorticityPrimitive ω) s h q ^ 2 +
          waveMomentum (vorticityPrimitive ω) s h q ^ 2 +
          waveTransverseEnergy (vorticityPrimitive ω) s h q))
    (hslice_p : ∀ q : ℝ,
      (∫ p in (0 : ℝ)..1,
          (stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p) ^ 2) ≤
        C_slice * (waveAmp (vorticityPrimitive ω) s h q ^ 2 +
          waveMomentum (vorticityPrimitive ω) s h q ^ 2 +
          waveTransverseEnergy (vorticityPrimitive ω) s h q))
    (hslav : ∀ q₀ : ℝ,
      (∫ q : ℝ, expWeight ν (q - q₀) * waveTransverseEnergy (vorticityPrimitive ω) s h q) ≤
        C_loc * waveLocalEnergy (vorticityPrimitive ω) s ν h q₀)
    (hvanish : ∀ η > 0, ∃ Q : ℝ, ∀ q : ℝ, Q ≤ |q| →
      waveLocalEnergy (vorticityPrimitive ω) s ν h q < η) :
    TendstoLaminarInStripAtInfty (vorticityPrimitive ω) s h := by
  let Ω := vorticityPrimitive ω
  let μ : ℝ := criticalExcess Ω s
  let w : ℝ → ℝ → ℝ := fun q p ↦ h q p - laminarHeightProfile Ω s p
  let wq : ℝ → ℝ → ℝ := stripDerivQ h
  let wp : ℝ → ℝ → ℝ := fun q p ↦ stripDerivP h q p - laminarDerivProfile Ω s p
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hcH := continuousOn_laminarHeightProfile hΩ hs
  have hcψ := continuousOn_criticalMode hΩ hs
  have hI_pos : 0 < laminarDispersionIntegral Ω s := laminarDispersionIntegral_pos hΩ hs
  have hHp_pos : ∀ p ∈ Icc (0 : ℝ) 1, 0 < laminarDerivProfile Ω s p :=
    fun p hp ↦ laminarDerivProfile_pos (hs.radicand_pos hp)
  have hIcc_ne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨p_min, hp_min_mem, hp_min⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hcHp
  let mH : ℝ := laminarDerivProfile Ω s p_min
  have hmH_pos : 0 < mH := hHp_pos p_min hp_min_mem
  have hHp_lo : ∀ p ∈ Icc (0 : ℝ) 1, mH ≤ laminarDerivProfile Ω s p := fun p hp ↦ hp_min hp
  obtain ⟨MH0, hMH0⟩ := isCompact_Icc.exists_bound_of_continuousOn hcHp
  let MH : ℝ := max MH0 mH
  have hMH_pos : 0 < MH := lt_of_lt_of_le hmH_pos (le_max_right _ _)
  have hHp_hi : ∀ p ∈ Icc (0 : ℝ) 1, laminarDerivProfile Ω s p ≤ MH := fun p hp ↦ by
    have h1 : |laminarDerivProfile Ω s p| ≤ MH0 := by
      simpa only [Real.norm_eq_abs] using hMH0 p hp
    exact (le_abs_self _).trans (h1.trans (le_max_left _ _))
  have hHp_b : ∀ p ∈ Icc (0 : ℝ) 1,
      mH ≤ laminarDerivProfile Ω s p ∧ laminarDerivProfile Ω s p ≤ MH :=
    fun p hp ↦ ⟨hHp_lo p hp, hHp_hi p hp⟩
  obtain ⟨MHval0, hMHval0⟩ := isCompact_Icc.exists_bound_of_continuousOn hcH
  let MHval : ℝ := max MHval0 0
  have hMHval_nn : 0 ≤ MHval := le_max_right _ _
  have hH_b : ∀ p ∈ Icc (0 : ℝ) 1, |laminarHeightProfile Ω s p| ≤ MHval := fun p hp ↦ by
    have h1 : |laminarHeightProfile Ω s p| ≤ MHval0 := by
      simpa only [Real.norm_eq_abs] using hMHval0 p hp
    exact h1.trans (le_max_left _ _)
  have hcd2 := hh.memStripC2Holder.contDiffOn
  have hcd1 := hcd2.of_le one_le_two
  have hQ1 := contDiffOn_stripDerivQ_of_contDiffOn_two hcd2
  have hP1 := contDiffOn_stripDerivP_of_contDiffOn_two hcd2
  obtain ⟨B, _, hB_nn, _, hbdd, _⟩ := hh.memStripC2Holder.exists_common_bounds
  obtain ⟨δP, hδP_pos, hδP⟩ := hh.exists_pos_le_stripDerivP
  obtain ⟨Mω0, hMω0⟩ := isCompact_Icc.exists_bound_of_continuousOn hω
  let Mω : ℝ := max Mω0 0
  have hMω_nn : 0 ≤ Mω := le_max_right _ _
  have hMω_b : ∀ p ∈ Icc (0 : ℝ) 1, |ω p| ≤ Mω := fun p hp ↦ by
    have h1 : |ω p| ≤ Mω0 := by simpa only [Real.norm_eq_abs] using hMω0 p hp
    exact h1.trans (le_max_left _ _)
  let L : ℝ := B + MH + Mω * MH ^ 3
  have hL_nn : 0 ≤ L := by positivity
  -- Uniform L-Lipschitz bounds for w, wq, wp on closedUnitStrip
  have hlip_w : ∀ q₁ q₂ : ℝ, ∀ p₁ ∈ Icc (0 : ℝ) 1, ∀ p₂ ∈ Icc (0 : ℝ) 1,
      |w q₁ p₁ - w q₂ p₂| ≤ L * (|q₁ - q₂| + |p₁ - p₂|) := by
    refine strip_lipschitz_of_derivs_bdd (Fq := stripDerivQ h)
      (Fp := fun q p ↦ stripDerivP h q p - laminarDerivProfile Ω s p)
      (fun q p hp ↦ ?_) (fun q p hp ↦ ?_) (fun q p hp ↦ ?_) (fun q p hp ↦ ?_)
    · have h1 := hasDerivAt_stripDerivQ_of_contDiffOn_one hcd1 (q := q) hp
      rw [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hcd1 hp] at h1
      exact h1.sub_const (laminarHeightProfile Ω s p)
    · have h1 := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hcd1 (q := q) hp
      rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hcd1 hp] at h1
      exact h1.sub (hasDerivWithinAt_laminarHeightProfile hΩ hs hp)
    · have h1 := (hbdd (q, p) ⟨mem_univ q, hp⟩).2.1
      dsimp only [L]; linarith only [h1, hMH_pos, show 0 ≤ Mω * MH ^ 3 by positivity]
    · have h1 := (hbdd (q, p) ⟨mem_univ q, hp⟩).2.2.1
      have h2 : |laminarDerivProfile Ω s p| ≤ MH := by
        rw [abs_of_pos (hHp_pos p hp)]; exact hHp_hi p hp
      have htri := abs_sub (stripDerivP h q p) (laminarDerivProfile Ω s p)
      dsimp only [L]; linarith only [htri, h1, h2, show 0 ≤ Mω * MH ^ 3 by positivity]
  have hlip_wq : ∀ q₁ q₂ : ℝ, ∀ p₁ ∈ Icc (0 : ℝ) 1, ∀ p₂ ∈ Icc (0 : ℝ) 1,
      |wq q₁ p₁ - wq q₂ p₂| ≤ L * (|q₁ - q₂| + |p₁ - p₂|) := by
    refine strip_lipschitz_of_derivs_bdd (Fq := stripDerivQQ h) (Fp := stripDerivQP h)
      (fun q p hp ↦ ?_) (fun q p hp ↦ ?_) (fun q p hp ↦ ?_) (fun q p hp ↦ ?_)
    · have h1 := hasDerivAt_stripDerivQ_of_contDiffOn_one hQ1 (q := q) hp
      rwa [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hQ1 hp] at h1
    · have h1 := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hQ1 (q := q) hp
      rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hQ1 hp] at h1
      have heq : stripDerivP (stripDerivQ h) q p = stripDerivQP h q p :=
        derivWithin_stripDerivQ_eq_stripDerivQP hcd2 hp
      rwa [heq] at h1
    · have h1 := (hbdd (q, p) ⟨mem_univ q, hp⟩).2.2.2.1
      dsimp only [L]; linarith only [h1, hMH_pos, show 0 ≤ Mω * MH ^ 3 by positivity]
    · have h1 := (hbdd (q, p) ⟨mem_univ q, hp⟩).2.2.2.2.1
      dsimp only [L]; linarith only [h1, hMH_pos, show 0 ≤ Mω * MH ^ 3 by positivity]
  have hlip_wp : ∀ q₁ q₂ : ℝ, ∀ p₁ ∈ Icc (0 : ℝ) 1, ∀ p₂ ∈ Icc (0 : ℝ) 1,
      |wp q₁ p₁ - wp q₂ p₂| ≤ L * (|q₁ - q₂| + |p₁ - p₂|) := by
    refine strip_lipschitz_of_derivs_bdd (Fq := stripDerivQP h)
      (Fp := fun q p ↦ stripDerivPP h q p - ω p * (laminarDerivProfile Ω s p) ^ 3)
      (fun q p hp ↦ ?_) (fun q p hp ↦ ?_) (fun q p hp ↦ ?_) (fun q p hp ↦ ?_)
    · have h1 := hasDerivAt_stripDerivQ_of_contDiffOn_one hP1 (q := q) hp
      rw [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hP1 hp] at h1
      exact h1.sub_const (laminarDerivProfile Ω s p)
    · have h1 := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hP1 (q := q) hp
      rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hP1 hp] at h1
      exact h1.sub (hasDerivWithinAt_laminarDerivProfile_Icc hω hs hp)
    · have h1 := (hbdd (q, p) ⟨mem_univ q, hp⟩).2.2.2.2.1
      dsimp only [L]; linarith only [h1, hMH_pos, show 0 ≤ Mω * MH ^ 3 by positivity]
    · have h1 := (hbdd (q, p) ⟨mem_univ q, hp⟩).2.2.2.2.2
      have h2 : |ω p * (laminarDerivProfile Ω s p) ^ 3| ≤ Mω * MH ^ 3 := by
        rw [abs_mul, abs_pow, abs_of_pos (hHp_pos p hp)]
        exact mul_le_mul (hMω_b p hp) (pow_le_pow_left₀ (hHp_pos p hp).le (hHp_hi p hp) 3)
          (pow_nonneg (hHp_pos p hp).le 3) hMω_nn
      have htri := abs_sub (stripDerivPP h q p) (ω p * (laminarDerivProfile Ω s p) ^ 3)
      dsimp only [L]; linarith only [htri, h1, h2, hMH_pos]
  -- Continuity and uniform boundedness of w, wq, wp on closedUnitStrip
  have hw_cont : ContinuousOn (Function.uncurry w) closedUnitStrip :=
    hcd1.continuousOn.sub (hcH.comp continuousOn_snd fun _ hz ↦ mem_closedUnitStrip_iff.mp hz)
  have hwq_cont : ContinuousOn (Function.uncurry wq) closedUnitStrip :=
    continuousOn_stripDerivQ_of_contDiffOn_one hcd1
  have hwp_cont : ContinuousOn (Function.uncurry wp) closedUnitStrip :=
    (continuousOn_stripDerivP_of_contDiffOn_one hcd1).sub
      (hcHp.comp continuousOn_snd fun _ hz ↦ mem_closedUnitStrip_iff.mp hz)
  let Mw : ℝ := B + MHval
  have hMw_nn : 0 ≤ Mw := by positivity
  have hw_pt : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, |w q p| ≤ Mw := fun q p hp ↦ by
    have h1 := (hbdd (q, p) ⟨mem_univ q, hp⟩).1
    have h2 := hH_b p hp
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hw_bdd : ∃ M : ℝ, ∀ z ∈ closedUnitStrip, |w z.1 z.2| ≤ M :=
    ⟨Mw, fun z hz ↦ hw_pt z.1 z.2 (mem_closedUnitStrip_iff.mp hz)⟩
  have hwq_bdd : ∃ M : ℝ, ∀ z ∈ closedUnitStrip, |wq z.1 z.2| ≤ M :=
    ⟨B, fun z hz ↦ (hbdd z hz).2.1⟩
  let Mwp : ℝ := B + MH
  have hMwp_nn : 0 ≤ Mwp := by positivity
  have hwp_pt : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, |wp q p| ≤ Mwp := fun q p hp ↦ by
    have h1 := (hbdd (q, p) ⟨mem_univ q, hp⟩).2.2.1
    have h2 : |laminarDerivProfile Ω s p| ≤ MH := by
      rw [abs_of_pos (hHp_pos p hp)]; exact hHp_hi p hp
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hwp_bdd : ∃ M : ℝ, ∀ z ∈ closedUnitStrip, |wp z.1 z.2| ≤ M :=
    ⟨Mwp, fun z hz ↦ hwp_pt z.1 z.2 (mem_closedUnitStrip_iff.mp hz)⟩
  -- Pointwise slice L² bounds in terms of A², P², Ev
  obtain ⟨_, _, _, _, hA_cont, _, hP_cont, _, _, hEv_cont⟩ := single_wave_derivs_and_cont hω hs hh
  let K : ℝ := max (2 + 2 * MH) C_slice
  have hK_pos : 0 < K := lt_of_lt_of_le (by linarith only [hMH_pos]) (le_max_left _ _)
  have hEv_nn : ∀ q : ℝ, 0 ≤ waveTransverseEnergy Ω s h q :=
    fun q ↦ (slice_v1_sq_le_Ev hω hs hmH_pos hHp_b hh q).1
  have hslice_w : ∀ q : ℝ, (∫ p in (0 : ℝ)..1, w q p ^ 2) ≤
      K * (waveAmp Ω s h q ^ 2 + waveMomentum Ω s h q ^ 2 + waveTransverseEnergy Ω s h q) := by
    intro q
    let A := waveAmp Ω s h q
    let v : ℝ → ℝ := fun p ↦ w q p - A * criticalMode Ω s p
    have hw_c : ContinuousOn (w q) (Icc (0 : ℝ) 1) :=
      hw_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun p hp ↦ ⟨mem_univ q, hp⟩
    have hv_c : ContinuousOn v (Icc (0 : ℝ) 1) := hw_c.sub (continuousOn_const.mul hcψ)
    have hpt : ∀ p ∈ Icc (0 : ℝ) 1, w q p ^ 2 ≤
        2 * A ^ 2 + 2 * MH * (v p ^ 2 / laminarDerivProfile Ω s p) := fun p hp ↦ by
      have hψ := criticalMode_mem_Icc hΩ hs hp
      have hψ2 : criticalMode Ω s p ^ 2 ≤ 1 :=
        (pow_le_pow_left₀ hψ.1 hψ.2 2).trans_eq (one_pow 2)
      have hHp_p : 0 < laminarDerivProfile Ω s p := hHp_pos p hp
      have h1 : w q p ^ 2 ≤ 2 * (A * criticalMode Ω s p) ^ 2 + 2 * v p ^ 2 := by
        have hsq : 0 ≤ (A * criticalMode Ω s p - v p) ^ 2 := sq_nonneg _
        have heq : w q p = A * criticalMode Ω s p + v p := by dsimp only [v]; ring
        rw [heq]; nlinarith
      have h2 : (A * criticalMode Ω s p) ^ 2 ≤ A ^ 2 := by
        rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg A) hψ2
      have h3 : v p ^ 2 ≤ MH * (v p ^ 2 / laminarDerivProfile Ω s p) := by
        have ha := mul_le_mul_of_nonneg_right (hHp_hi p hp)
          (div_nonneg (sq_nonneg (v p)) hHp_p.le)
        have hr : laminarDerivProfile Ω s p * (v p ^ 2 / laminarDerivProfile Ω s p) = v p ^ 2 :=
          mul_div_cancel₀ _ hHp_p.ne'
        linarith only [ha, hr]
      linarith only [h1, h2, h3]
    have hI_v : (∫ p in (0 : ℝ)..1, v p ^ 2 / laminarDerivProfile Ω s p) ≤
        waveTransverseEnergy Ω s h q := by
      rw [waveTransverseEnergy_apply]
      have h1 : ContinuousOn (fun p ↦ v p ^ 2 / laminarDerivProfile Ω s p) (Icc (0 : ℝ) 1) :=
        (hv_c.pow 2).div hcHp fun p hp ↦ (hHp_pos p hp).ne'
      have h2 : ContinuousOn (fun p ↦
          (stripDerivQ h q p - centerAmp Ω s (stripDerivQ h) q * criticalMode Ω s p) ^ 2 /
            laminarDerivProfile Ω s p) (Icc (0 : ℝ) 1) :=
        (((hwq_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun p hp ↦ ⟨mem_univ q, hp⟩).sub (continuousOn_const.mul hcψ)).pow 2).div hcHp
          fun p hp ↦ (hHp_pos p hp).ne'
      have h3 : ContinuousOn (fun p ↦
          ((stripDerivP h q p - laminarDerivProfile Ω s p) -
            waveAmp Ω s h q * ((laminarDerivProfile Ω s p) ^ 3 /
              laminarDispersionIntegral Ω s)) ^ 2 /
            (laminarDerivProfile Ω s p) ^ 3) (Icc (0 : ℝ) 1) :=
        (((hwp_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun p hp ↦ ⟨mem_univ q, hp⟩).sub (continuousOn_const.mul
            ((hcHp.pow 3).div_const _))).pow 2).div (hcHp.pow 3)
          fun p hp ↦ pow_ne_zero 3 (hHp_pos p hp).ne'
      refine integral_mono_on zero_le_one (h1.intervalIntegrable_of_Icc zero_le_one)
        (((h1.add h2).add h3).intervalIntegrable_of_Icc zero_le_one) fun p hp ↦ ?_
      have hHp_p : 0 < laminarDerivProfile Ω s p := hHp_pos p hp
      have hv_eq : transversePart Ω s (fun x p' ↦ h x p' - laminarHeightProfile Ω s p') q p =
          v p := rfl
      rw [hv_eq]
      have hn2 : 0 ≤ (stripDerivQ h q p - centerAmp Ω s (stripDerivQ h) q *
          criticalMode Ω s p) ^ 2 / laminarDerivProfile Ω s p :=
        div_nonneg (sq_nonneg _) hHp_p.le
      have hn3 : 0 ≤ ((stripDerivP h q p - laminarDerivProfile Ω s p) -
          waveAmp Ω s h q * ((laminarDerivProfile Ω s p) ^ 3 /
            laminarDispersionIntegral Ω s)) ^ 2 / (laminarDerivProfile Ω s p) ^ 3 :=
        div_nonneg (sq_nonneg _) (pow_pos hHp_p 3).le
      linarith only [hn2, hn3]
    have hI_v_c : ContinuousOn (fun p ↦ v p ^ 2 / laminarDerivProfile Ω s p) (Icc (0 : ℝ) 1) :=
      (hv_c.pow 2).div hcHp fun p hp ↦ (hHp_pos p hp).ne'
    have hmono : (∫ p in (0 : ℝ)..1, w q p ^ 2) ≤
        2 * A ^ 2 + 2 * MH * waveTransverseEnergy Ω s h q := by
      calc (∫ p in (0 : ℝ)..1, w q p ^ 2)
          ≤ ∫ p in (0 : ℝ)..1, (2 * A ^ 2 + 2 * MH * (v p ^ 2 / laminarDerivProfile Ω s p)) :=
            integral_mono_on zero_le_one ((hw_c.pow 2).intervalIntegrable_of_Icc zero_le_one)
              ((continuousOn_const.add (continuousOn_const.mul hI_v_c)).intervalIntegrable_of_Icc
                zero_le_one) hpt
        _ = 2 * A ^ 2 + 2 * MH * ∫ p in (0 : ℝ)..1, v p ^ 2 / laminarDerivProfile Ω s p := by
            rw [integral_add intervalIntegrable_const
              ((hI_v_c.intervalIntegrable_of_Icc zero_le_one).const_mul _),
              intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
              intervalIntegral.integral_const_mul]
        _ ≤ 2 * A ^ 2 + 2 * MH * waveTransverseEnergy Ω s h q := by
            linarith only [mul_le_mul_of_nonneg_left hI_v (show (0 : ℝ) ≤ 2 * MH by positivity)]
    have hK1 : 2 ≤ K := by
      have := le_max_left (2 + 2 * MH) C_slice
      dsimp only [K]; linarith only [this, hMH_pos]
    have hK2 : 2 * MH ≤ K := by
      have := le_max_left (2 + 2 * MH) C_slice
      dsimp only [K]; linarith only [this]
    have h1 := mul_le_mul_of_nonneg_right hK1 (sq_nonneg A)
    have h2 := mul_le_mul_of_nonneg_right hK2 (hEv_nn q)
    have hP2 : 0 ≤ K * waveMomentum Ω s h q ^ 2 := by positivity
    linarith only [hmono, h1, h2, hP2]
  have hslice_wq : ∀ q : ℝ, (∫ p in (0 : ℝ)..1, wq q p ^ 2) ≤
      K * (waveAmp Ω s h q ^ 2 + waveMomentum Ω s h q ^ 2 + waveTransverseEnergy Ω s h q) := by
    intro q
    have hK : C_slice ≤ K := le_max_right _ _
    have hnn : 0 ≤ waveAmp Ω s h q ^ 2 + waveMomentum Ω s h q ^ 2 +
        waveTransverseEnergy Ω s h q := by
      have := hEv_nn q; positivity
    exact (hslice_q q).trans (mul_le_mul_of_nonneg_right hK hnn)
  have hslice_wp : ∀ q : ℝ, (∫ p in (0 : ℝ)..1, wp q p ^ 2) ≤
      K * (waveAmp Ω s h q ^ 2 + waveMomentum Ω s h q ^ 2 + waveTransverseEnergy Ω s h q) := by
    intro q
    have hK : C_slice ≤ K := le_max_right _ _
    have hnn : 0 ≤ waveAmp Ω s h q ^ 2 + waveMomentum Ω s h q ^ 2 +
        waveTransverseEnergy Ω s h q := by
      have := hEv_nn q; positivity
    exact (hslice_p q).trans (mul_le_mul_of_nonneg_right hK hnn)
  -- Uniform boundedness of A, P, Ev on ℝ and weighted integral bound via waveLocalEnergy
  let BA : ℝ := |(criticalModeNorm Ω s)⁻¹| * (Mw / mH)
  let BAq : ℝ := |(criticalModeNorm Ω s)⁻¹| * (B / mH)
  let BP : ℝ := B / δP
  have hA_bdd : ∃ M : ℝ, ∀ q : ℝ, |waveAmp Ω s h q| ≤ M :=
    ⟨BA, fun q ↦ abs_centerAmp_le_of_bdd hΩ hs hmH_pos hMw_nn hHp_lo hw_cont hw_pt q⟩
  have hAq_bdd : ∀ q : ℝ, |centerAmp Ω s (stripDerivQ h) q| ≤ BAq := fun q ↦
    abs_centerAmp_le_of_bdd hΩ hs hmH_pos hB_nn hHp_lo hwq_cont
      (fun q' p hp ↦ (hbdd (q', p) ⟨mem_univ q', hp⟩).2.1) q
  have hP_bdd : ∃ M : ℝ, ∀ q : ℝ, |waveMomentum Ω s h q| ≤ M := by
    refine ⟨BP, fun q ↦ ?_⟩
    obtain ⟨_, hcQ, hcP⟩ := hh.continuousOn_slice_jet q
    have hcont : ContinuousOn (fun p ↦ criticalMode Ω s p * (stripDerivQ h q p / stripDerivP h q p))
        (Icc (0 : ℝ) 1) :=
      hcψ.mul (hcQ.div hcP fun p hp ↦ (hh.stripDerivP_pos hp).ne')
    rw [waveMomentum_apply, centerMomentum_apply]
    calc |∫ p in (0 : ℝ)..1, criticalMode Ω s p * (stripDerivQ h q p / stripDerivP h q p)|
        ≤ ∫ p in (0 : ℝ)..1, |criticalMode Ω s p * (stripDerivQ h q p / stripDerivP h q p)| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _ in (0 : ℝ)..1, BP := by
          refine integral_mono_on zero_le_one (hcont.abs.intervalIntegrable_of_Icc zero_le_one)
            intervalIntegrable_const fun p hp ↦ ?_
          have hψb := criticalMode_mem_Icc hΩ hs hp
          have hhp_pos : 0 < stripDerivP h q p := hh.stripDerivP_pos hp
          rw [abs_mul, abs_div, abs_of_nonneg hψb.1, abs_of_pos hhp_pos]
          have hrat : |stripDerivQ h q p| / stripDerivP h q p ≤ BP :=
            div_le_div₀ hB_nn (hbdd (q, p) ⟨mem_univ q, hp⟩).2.1 hδP_pos
              (hδP (q, p) ⟨mem_univ q, hp⟩)
          exact (mul_le_mul_of_nonneg_right hψb.2 (div_nonneg (abs_nonneg _) hhp_pos.le)).trans
            (by simpa only [one_mul] using hrat)
      _ = BP := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  let BEv : ℝ := (Mw + BA) ^ 2 / mH + (B + BAq) ^ 2 / mH +
    (Mwp + BA * (MH ^ 3 / laminarDispersionIntegral Ω s)) ^ 2 / mH ^ 3
  have hEv_bdd : ∃ M : ℝ, ∀ q : ℝ, |waveTransverseEnergy Ω s h q| ≤ M := by
    refine ⟨BEv, fun q ↦ ?_⟩
    rw [abs_of_nonneg (hEv_nn q), waveTransverseEnergy_apply]
    obtain ⟨_, hcQ, hcP⟩ := hh.continuousOn_slice_jet q
    have hw_q : ContinuousOn (w q) (Icc (0 : ℝ) 1) :=
      hw_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun p hp ↦ ⟨mem_univ q, hp⟩
    have hwp_q : ContinuousOn (wp q) (Icc (0 : ℝ) 1) :=
      hwp_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun p hp ↦ ⟨mem_univ q, hp⟩
    have hcv : ContinuousOn (fun p ↦
        transversePart Ω s (fun x p' ↦ h x p' - laminarHeightProfile Ω s p') q p)
        (Icc (0 : ℝ) 1) :=
      hw_q.sub (continuousOn_const.mul hcψ)
    have hcvq : ContinuousOn (fun p ↦
        stripDerivQ h q p - centerAmp Ω s (stripDerivQ h) q * criticalMode Ω s p)
        (Icc (0 : ℝ) 1) :=
      hcQ.sub (continuousOn_const.mul hcψ)
    have hcvp : ContinuousOn (fun p ↦
        (stripDerivP h q p - laminarDerivProfile Ω s p) -
          waveAmp Ω s h q * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s))
        (Icc (0 : ℝ) 1) :=
      hwp_q.sub (continuousOn_const.mul ((hcHp.pow 3).div_const _))
    have hcont : ContinuousOn (fun p ↦
        transversePart Ω s (fun x p' ↦ h x p' - laminarHeightProfile Ω s p') q p ^ 2 /
            laminarDerivProfile Ω s p +
          (stripDerivQ h q p - centerAmp Ω s (stripDerivQ h) q * criticalMode Ω s p) ^ 2 /
            laminarDerivProfile Ω s p +
          ((stripDerivP h q p - laminarDerivProfile Ω s p) -
            waveAmp Ω s h q * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^
              2 / (laminarDerivProfile Ω s p) ^ 3) (Icc (0 : ℝ) 1) :=
      (((hcv.pow 2).div hcHp fun p hp ↦ (hHp_pos p hp).ne').add
        ((hcvq.pow 2).div hcHp fun p hp ↦ (hHp_pos p hp).ne')).add
        ((hcvp.pow 2).div (hcHp.pow 3) fun p hp ↦ pow_ne_zero 3 (hHp_pos p hp).ne')
    calc (∫ p in (0 : ℝ)..1,
          transversePart Ω s (fun x p' ↦ h x p' - laminarHeightProfile Ω s p') q p ^ 2 /
              laminarDerivProfile Ω s p +
            (stripDerivQ h q p - centerAmp Ω s (stripDerivQ h) q * criticalMode Ω s p) ^ 2 /
              laminarDerivProfile Ω s p +
            ((stripDerivP h q p - laminarDerivProfile Ω s p) -
              waveAmp Ω s h q *
                ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 2 /
              (laminarDerivProfile Ω s p) ^ 3)
        ≤ ∫ _ in (0 : ℝ)..1, BEv := by
          refine integral_mono_on zero_le_one (hcont.intervalIntegrable_of_Icc zero_le_one)
            intervalIntegrable_const fun p hp ↦ ?_
          have hψb := criticalMode_mem_Icc hΩ hs hp
          have hHp_p := hHp_pos p hp
          have hA_q : |waveAmp Ω s h q| ≤ BA :=
            abs_centerAmp_le_of_bdd hΩ hs hmH_pos hMw_nn hHp_lo hw_cont hw_pt q
          have hv1 : |transversePart Ω s (fun x p' ↦ h x p' - laminarHeightProfile Ω s p') q p| ≤
              Mw + BA := by
            rw [transversePart_apply, ← waveAmp_apply]
            have htri := abs_sub (w q p) (waveAmp Ω s h q * criticalMode Ω s p)
            have hmul : |waveAmp Ω s h q * criticalMode Ω s p| ≤ BA := by
              rw [abs_mul, abs_of_nonneg hψb.1]
              exact (mul_le_mul hA_q hψb.2 hψb.1 (by positivity)).trans_eq (mul_one _)
            exact htri.trans (add_le_add (hw_pt q p hp) hmul)
          have hv2 : |stripDerivQ h q p - centerAmp Ω s (stripDerivQ h) q * criticalMode Ω s p| ≤
              B + BAq := by
            have htri := abs_sub (stripDerivQ h q p)
              (centerAmp Ω s (stripDerivQ h) q * criticalMode Ω s p)
            have hmul : |centerAmp Ω s (stripDerivQ h) q * criticalMode Ω s p| ≤ BAq := by
              rw [abs_mul, abs_of_nonneg hψb.1]
              exact (mul_le_mul (hAq_bdd q) hψb.2 hψb.1 (by positivity)).trans_eq (mul_one _)
            exact htri.trans (add_le_add (hbdd (q, p) ⟨mem_univ q, hp⟩).2.1 hmul)
          have hv3 : |(stripDerivP h q p - laminarDerivProfile Ω s p) -
              waveAmp Ω s h q * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)| ≤
              Mwp + BA * (MH ^ 3 / laminarDispersionIntegral Ω s) := by
            have htri := abs_sub (wp q p)
              (waveAmp Ω s h q * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s))
            have hrat : |(laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s| ≤
                MH ^ 3 / laminarDispersionIntegral Ω s := by
              rw [abs_of_pos (div_pos (pow_pos hHp_p 3) hI_pos)]
              exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hHp_p.le (hHp_hi p hp) 3) hI_pos.le
            have hmul : |waveAmp Ω s h q *
                ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)| ≤
                BA * (MH ^ 3 / laminarDispersionIntegral Ω s) := by
              rw [abs_mul]
              exact mul_le_mul hA_q hrat (abs_nonneg _) (by positivity)
            exact htri.trans (add_le_add (hwp_pt q p hp) hmul)
          have hq1 : transversePart Ω s (fun x p' ↦ h x p' - laminarHeightProfile Ω s p') q p ^ 2 /
              laminarDerivProfile Ω s p ≤ (Mw + BA) ^ 2 / mH := by
            have hs1 : transversePart Ω s
                (fun x p' ↦ h x p' - laminarHeightProfile Ω s p') q p ^ 2 ≤ (Mw + BA) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hv1 2
            exact div_le_div₀ (sq_nonneg _) hs1 hmH_pos (hHp_lo p hp)
          have hq2 : (stripDerivQ h q p - centerAmp Ω s (stripDerivQ h) q *
              criticalMode Ω s p) ^ 2 / laminarDerivProfile Ω s p ≤ (B + BAq) ^ 2 / mH := by
            have hs2 : (stripDerivQ h q p - centerAmp Ω s (stripDerivQ h) q *
                criticalMode Ω s p) ^ 2 ≤ (B + BAq) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hv2 2
            exact div_le_div₀ (sq_nonneg _) hs2 hmH_pos (hHp_lo p hp)
          have hq3 : ((stripDerivP h q p - laminarDerivProfile Ω s p) -
              waveAmp Ω s h q * ((laminarDerivProfile Ω s p) ^ 3 /
                laminarDispersionIntegral Ω s)) ^ 2 / (laminarDerivProfile Ω s p) ^ 3 ≤
              (Mwp + BA * (MH ^ 3 / laminarDispersionIntegral Ω s)) ^ 2 / mH ^ 3 := by
            have hs3 : ((stripDerivP h q p - laminarDerivProfile Ω s p) -
                waveAmp Ω s h q * ((laminarDerivProfile Ω s p) ^ 3 /
                  laminarDispersionIntegral Ω s)) ^ 2 ≤
                (Mwp + BA * (MH ^ 3 / laminarDispersionIntegral Ω s)) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hv3 2
            exact div_le_div₀ (sq_nonneg _) hs3 (pow_pos hmH_pos 3)
              (pow_le_pow_left₀ hmH_pos.le (hHp_lo p hp) 3)
          exact add_le_add (add_le_add hq1 hq2) hq3
      _ = BEv := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  let C_s : ℝ := K * ((μ * ν)⁻¹ + ν⁻¹ + C_loc)
  have hCs_pos : 0 < C_s := by positivity
  have hweighted_sum : ∀ q₀ : ℝ,
      (∫ q : ℝ, expWeight ν (q - q₀) *
        (K * (waveAmp Ω s h q ^ 2 + waveMomentum Ω s h q ^ 2 +
          waveTransverseEnergy Ω s h q))) ≤
        C_s * waveLocalEnergy Ω s ν h q₀ := by
    intro q₀
    obtain ⟨MA, hMA⟩ := hA_bdd
    obtain ⟨MP, hMP⟩ := hP_bdd
    have hIA : Integrable (fun q : ℝ ↦ expWeight ν (q - q₀) * waveAmp Ω s h q ^ 2) :=
      integrable_expWeight_shift_mul hν q₀
        (show Continuous (fun q ↦ waveAmp Ω s h q ^ 2) from hA_cont.pow 2)
        ⟨MA ^ 2, fun q ↦ by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hMA q) 2⟩
    have hIP : Integrable (fun q : ℝ ↦ expWeight ν (q - q₀) * waveMomentum Ω s h q ^ 2) :=
      integrable_expWeight_shift_mul hν q₀
        (show Continuous (fun q ↦ waveMomentum Ω s h q ^ 2) from hP_cont.pow 2)
        ⟨MP ^ 2, fun q ↦ by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hMP q) 2⟩
    have hIEv : Integrable (fun q : ℝ ↦
        expWeight ν (q - q₀) * waveTransverseEnergy Ω s h q) :=
      integrable_expWeight_shift_mul hν q₀ hEv_cont hEv_bdd
    have hI_AP : Integrable (fun q : ℝ ↦ expWeight ν (q - q₀) *
        (μ * waveAmp Ω s h q ^ 2 + waveMomentum Ω s h q ^ 2)) := by
      have heq : (fun q : ℝ ↦ expWeight ν (q - q₀) *
            (μ * waveAmp Ω s h q ^ 2 + waveMomentum Ω s h q ^ 2)) =
          fun q : ℝ ↦ μ * (expWeight ν (q - q₀) * waveAmp Ω s h q ^ 2) +
            expWeight ν (q - q₀) * waveMomentum Ω s h q ^ 2 := by
        ext q; ring
      rw [heq]; exact (hIA.const_mul μ).add hIP
    have hA_rSq : (∫ q : ℝ, expWeight ν (q - q₀) * waveAmp Ω s h q ^ 2) ≤
        (μ * ν)⁻¹ * waveLocalEnergy Ω s ν h q₀ := by
      have h1 : (∫ q : ℝ, expWeight ν (q - q₀) * (μ * waveAmp Ω s h q ^ 2)) ≤
          ∫ q : ℝ, expWeight ν (q - q₀) *
            (μ * waveAmp Ω s h q ^ 2 + waveMomentum Ω s h q ^ 2) := by
        refine integral_mono (by
          simpa only [mul_left_comm] using hIA.const_mul μ) hI_AP fun q ↦ ?_
        have := mul_nonneg (expWeight_nonneg ν (q - q₀)) (sq_nonneg (waveMomentum Ω s h q))
        linarith only [this]
      have h2 : (∫ q : ℝ, expWeight ν (q - q₀) * (μ * waveAmp Ω s h q ^ 2)) =
          μ * ∫ q : ℝ, expWeight ν (q - q₀) * waveAmp Ω s h q ^ 2 := by
        rw [← MeasureTheory.integral_const_mul]; congr 1; ext q; ring
      have h3 := mul_le_mul_of_nonneg_left (h2 ▸ h1) (inv_nonneg.mpr hμ_pos.le)
      rw [waveLocalEnergy_apply]
      have hμ_ne : μ ≠ 0 := hμ_pos.ne'
      have hrL : μ⁻¹ * (μ * ∫ q : ℝ, expWeight ν (q - q₀) * waveAmp Ω s h q ^ 2) =
          ∫ q : ℝ, expWeight ν (q - q₀) * waveAmp Ω s h q ^ 2 := inv_mul_cancel_left₀ hμ_ne _
      have hrR : (μ * ν)⁻¹ * (ν * ∫ q : ℝ, expWeight ν (q - q₀) *
            (μ * waveAmp Ω s h q ^ 2 + waveMomentum Ω s h q ^ 2)) =
          μ⁻¹ * ∫ q : ℝ, expWeight ν (q - q₀) *
            (μ * waveAmp Ω s h q ^ 2 + waveMomentum Ω s h q ^ 2) := by
        field_simp [hμ_ne, hν.ne']
      linarith only [h3, hrL, hrR]
    have hP_rSq : (∫ q : ℝ, expWeight ν (q - q₀) * waveMomentum Ω s h q ^ 2) ≤
        ν⁻¹ * waveLocalEnergy Ω s ν h q₀ := by
      have h1 : (∫ q : ℝ, expWeight ν (q - q₀) * waveMomentum Ω s h q ^ 2) ≤
          ∫ q : ℝ, expWeight ν (q - q₀) *
            (μ * waveAmp Ω s h q ^ 2 + waveMomentum Ω s h q ^ 2) := by
        refine integral_mono hIP hI_AP fun q ↦ ?_
        have := mul_nonneg (expWeight_nonneg ν (q - q₀))
          (mul_nonneg hμ_pos.le (sq_nonneg (waveAmp Ω s h q)))
        linarith only [this]
      rw [waveLocalEnergy_apply]
      have hrR : ν⁻¹ * (ν * ∫ q : ℝ, expWeight ν (q - q₀) *
            (μ * waveAmp Ω s h q ^ 2 + waveMomentum Ω s h q ^ 2)) =
          ∫ q : ℝ, expWeight ν (q - q₀) *
            (μ * waveAmp Ω s h q ^ 2 + waveMomentum Ω s h q ^ 2) := by field_simp [hν.ne']
      linarith only [h1, hrR]
    have hIAP : Integrable (fun q : ℝ ↦
        expWeight ν (q - q₀) * waveAmp Ω s h q ^ 2 +
          expWeight ν (q - q₀) * waveMomentum Ω s h q ^ 2) := hIA.add hIP
    have heq : (fun q : ℝ ↦ expWeight ν (q - q₀) *
          (K * (waveAmp Ω s h q ^ 2 + waveMomentum Ω s h q ^ 2 +
            waveTransverseEnergy Ω s h q))) =
        fun q : ℝ ↦ K * ((expWeight ν (q - q₀) * waveAmp Ω s h q ^ 2 +
            expWeight ν (q - q₀) * waveMomentum Ω s h q ^ 2) +
            expWeight ν (q - q₀) * waveTransverseEnergy Ω s h q) := by
      ext q; ring
    rw [heq, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add hIAP hIEv, MeasureTheory.integral_add hIA hIP]
    have hsum := add_le_add (add_le_add hA_rSq hP_rSq) (hslav q₀)
    have hmul := mul_le_mul_of_nonneg_left hsum hK_pos.le
    have hr : K * ((μ * ν)⁻¹ * waveLocalEnergy Ω s ν h q₀ +
        ν⁻¹ * waveLocalEnergy Ω s ν h q₀ +
        C_loc * waveLocalEnergy Ω s ν h q₀) = C_s * waveLocalEnergy Ω s ν h q₀ := by
      dsimp only [C_s]; ring
    linarith only [hmul, hr]
  -- Conclude TendstoLaminarInStripAtInfty
  intro δ hδ
  let thresh : ℝ := Real.exp (-2 * ν) * (min (1 / 2 : ℝ) (δ / (4 * (L + 1)))) ^ 2 * (δ ^ 2 / 4)
  have hthresh_pos : 0 < thresh := by
    have : 0 < min (1 / 2 : ℝ) (δ / (4 * (L + 1))) := lt_min (by norm_num) (by positivity)
    positivity
  obtain ⟨Q, hQ⟩ := hvanish (thresh / C_s) (div_pos hthresh_pos hCs_pos)
  refine ⟨Q, fun q₀ hq₀ p hp ↦ ?_⟩
  have hrSq_lt : C_s * waveLocalEnergy Ω s ν h q₀ < thresh := by
    have h1 := mul_lt_mul_of_pos_left (hQ q₀ hq₀) hCs_pos
    have hr : C_s * (thresh / C_s) = thresh := by field_simp [hCs_pos.ne']
    linarith only [h1, hr]
  have hI_sum_int : Integrable (fun q : ℝ ↦ expWeight ν (q - q₀) *
      (K * (waveAmp Ω s h q ^ 2 + waveMomentum Ω s h q ^ 2 +
        waveTransverseEnergy Ω s h q))) := by
    have hc : Continuous (fun q : ℝ ↦ K * (waveAmp Ω s h q ^ 2 + waveMomentum Ω s h q ^ 2 +
        waveTransverseEnergy Ω s h q)) :=
      continuous_const.mul (((hA_cont.pow 2).add (hP_cont.pow 2)).add hEv_cont)
    obtain ⟨MA, hMA⟩ := hA_bdd
    obtain ⟨MP, hMP⟩ := hP_bdd
    obtain ⟨MEv, hMEv⟩ := hEv_bdd
    exact integrable_expWeight_shift_mul hν q₀ hc
      ⟨K * (MA ^ 2 + MP ^ 2 + MEv), fun q ↦ by
        have hnn := hEv_nn q
        rw [abs_of_nonneg (by positivity)]
        have h1 : waveAmp Ω s h q ^ 2 ≤ MA ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hMA q) 2
        have h2 : waveMomentum Ω s h q ^ 2 ≤ MP ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hMP q) 2
        have h3 : waveTransverseEnergy Ω s h q ≤ MEv := (le_abs_self _).trans (hMEv q)
        exact mul_le_mul_of_nonneg_left (by linarith only [h1, h2, h3]) hK_pos.le⟩
  have hbound_F : ∀ {F : ℝ → ℝ → ℝ},
      ContinuousOn (Function.uncurry F) closedUnitStrip →
      (∃ M : ℝ, ∀ z ∈ closedUnitStrip, |F z.1 z.2| ≤ M) →
      (∀ q : ℝ, (∫ p' in (0 : ℝ)..1, F q p' ^ 2) ≤
        K * (waveAmp Ω s h q ^ 2 + waveMomentum Ω s h q ^ 2 +
          waveTransverseEnergy Ω s h q)) →
      (∫ q : ℝ, expWeight ν (q - q₀) * ∫ p' in (0 : ℝ)..1, F q p' ^ 2) < thresh := by
    intro F hFc hFb hFsl
    obtain ⟨MF, hMF⟩ := hFb
    have hIF_c : Continuous (fun q : ℝ ↦ ∫ p' in (0 : ℝ)..1, F q p' ^ 2) :=
      continuous_strip_integral (hFc.pow 2)
    have hIF_b : ∃ B : ℝ, ∀ q : ℝ, |∫ p' in (0 : ℝ)..1, F q p' ^ 2| ≤ B := by
      refine ⟨MF ^ 2, fun q ↦ ?_⟩
      rw [abs_of_nonneg (integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)]
      calc (∫ p' in (0 : ℝ)..1, F q p' ^ 2)
          ≤ ∫ _ in (0 : ℝ)..1, MF ^ 2 :=
            integral_mono_on zero_le_one
              (((hFc.pow 2).comp (continuous_const.prodMk continuous_id).continuousOn
                fun p' hp' ↦ ⟨mem_univ q, hp'⟩).intervalIntegrable_of_Icc zero_le_one)
              intervalIntegrable_const fun p' hp' ↦ by
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hMF (q, p') ⟨mem_univ q, hp'⟩) 2
        _ = MF ^ 2 := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    have hmono : (∫ q : ℝ, expWeight ν (q - q₀) * ∫ p' in (0 : ℝ)..1, F q p' ^ 2) ≤
        ∫ q : ℝ, expWeight ν (q - q₀) * (K * (waveAmp Ω s h q ^ 2 + waveMomentum Ω s h q ^ 2 +
          waveTransverseEnergy Ω s h q)) :=
      integral_mono (integrable_expWeight_shift_mul hν q₀ hIF_c hIF_b) hI_sum_int
        fun q ↦ mul_le_mul_of_nonneg_left (hFsl q) (expWeight_nonneg _ _)
    exact lt_of_le_of_lt (hmono.trans (hweighted_sum q₀)) hrSq_lt
  exact ⟨abs_lt_of_lipschitz_expWeight_l2 hν hL_nn hδ hw_cont hw_bdd hlip_w
      (hbound_F hw_cont hw_bdd hslice_w) p hp,
    abs_lt_of_lipschitz_expWeight_l2 hν hL_nn hδ hwq_cont hwq_bdd hlip_wq
      (hbound_F hwq_cont hwq_bdd hslice_wq) p hp,
    abs_lt_of_lipschitz_expWeight_l2 hν hL_nn hδ hwp_cont hwp_bdd hlip_wp
      (hbound_F hwp_cont hwp_bdd hslice_wp) p hp⟩

/-! ### Non-vacuity witness for the supercritical decay upgrade -/

example :
    TendstoLaminarInStripAtInfty (vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ))) 2
      (laminarStripHeight (vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ))) 2) := by
  have hω_cont : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc (0 : ℝ) 1) := continuousOn_const
  have hΩ_eq : vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 :=
    funext vorticityPrimitive_const_zero
  have hs : IsAdmissibleLaminarSpeed (vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ))) 2 := by
    rw [hΩ_eq, isAdmissibleLaminarSpeed_zero_iff]; norm_num
  have hμ : 0 < criticalExcess (vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ))) 2 := by
    rw [criticalExcess_apply, hΩ_eq, laminarDispersionIntegral_zero_vorticity (by norm_num)]
    norm_num
  have hω_hold : IsStripHolderVorticity (1 / 2) (fun _ : ℝ ↦ (0 : ℝ)) :=
    ⟨by norm_num, by norm_num, 0, le_rfl, fun _ _ _ _ ↦ by simp⟩
  have hh : IsDubreilJacotinHeightSolution (1 / 2) (fun _ : ℝ ↦ (0 : ℝ))
      (laminarBernoulli (vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ))) 2)
      (laminarStripHeight (vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ))) 2) :=
    isDubreilJacotinHeightSolution_laminarStripHeight hω_hold hs
  have hA : ∀ q : ℝ, waveAmp (vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ))) 2
      (laminarStripHeight (vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ))) 2) q = 0 := fun q ↦ by
    simp [waveAmp_apply, centerAmp_apply, laminarStripHeight_apply]
  have hP : ∀ q : ℝ, waveMomentum (vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ))) 2
      (laminarStripHeight (vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ))) 2) q = 0 := fun q ↦ by
    simp [waveMomentum_apply, centerMomentum_apply]
  have hEv : ∀ q : ℝ, waveTransverseEnergy (vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ))) 2
      (laminarStripHeight (vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ))) 2) q = 0 := fun q ↦ by
    rw [waveTransverseEnergy_apply]
    have hzero : ∫ p in (0 : ℝ)..1,
        (transversePart (vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ))) 2
            (fun x p' ↦ laminarStripHeight (vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ))) 2 x p' -
              laminarHeightProfile (vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ))) 2 p') q p ^ 2 /
            laminarDerivProfile (vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ))) 2 p +
          (stripDerivQ (laminarStripHeight (vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ))) 2) q p -
            centerAmp (vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ))) 2
              (stripDerivQ (laminarStripHeight (vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ))) 2)) q *
              criticalMode (vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ))) 2 p) ^ 2 /
            laminarDerivProfile (vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ))) 2 p +
          ((stripDerivP (laminarStripHeight (vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ))) 2) q p -
              laminarDerivProfile (vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ))) 2 p) -
            waveAmp (vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ))) 2
              (laminarStripHeight (vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ))) 2) q *
              ((laminarDerivProfile (vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ))) 2 p) ^ 3 /
                laminarDispersionIntegral (vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ))) 2)) ^ 2 /
            (laminarDerivProfile (vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ))) 2 p) ^ 3) =
        ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun p hp ↦ ?_
      have hp_Icc : p ∈ Icc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le zero_le_one] at hp
        exact hp
      have hsp := stripDerivP_laminarStripHeight (continuousOn_vorticityPrimitive_Icc hω_cont) hs
        q hp_Icc
      simp [transversePart_apply, laminarStripHeight_apply, hsp, centerAmp_apply]
    simpa only [intervalIntegral.integral_zero] using hzero
  have hloc : ∀ q₀ : ℝ, waveLocalEnergy (vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ))) 2 1
      (laminarStripHeight (vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ))) 2) q₀ = 0 := fun q₀ ↦ by
    simp [waveLocalEnergy_apply]
  refine tendstoLaminarInStripAtInfty_of_waveLocalEnergy_vanish (C_slice := 0) zero_lt_one le_rfl
    hω_cont hs hμ hh
    (fun q ↦ by simp)
    (fun q ↦ by
      rw [hA q, hP q, hEv q]
      have hzero : ∫ p in (0 : ℝ)..1,
          (stripDerivP (laminarStripHeight (vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ))) 2) q p -
            laminarDerivProfile (vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ))) 2 p) ^ 2 =
          ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun p hp ↦ ?_
        have hp_Icc : p ∈ Icc (0 : ℝ) 1 := by
          rw [Set.uIcc_of_le zero_le_one] at hp
          exact hp
        have hsp := stripDerivP_laminarStripHeight (continuousOn_vorticityPrimitive_Icc hω_cont)
          hs q hp_Icc
        rw [hsp, sub_self, zero_pow two_ne_zero]
      rw [hzero, intervalIntegral.integral_zero]
      norm_num)
    (fun q₀ ↦ by
      have hzero_ev : (fun q : ℝ ↦ expWeight 1 (q - q₀) *
          waveTransverseEnergy (vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ))) 2
            (laminarStripHeight (vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ))) 2) q) =
          fun _ ↦ 0 := funext fun q ↦ by rw [hEv q, mul_zero]
      rw [hzero_ev, MeasureTheory.integral_zero, hloc q₀, mul_zero])
    (fun η hη ↦ ⟨0, fun q _ ↦ by rw [hloc q]; exact hη⟩)

end CriticalStripDecay

end PaperLib.Analysis.RotationalWaterWaves
