/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.RotationalWaterWaves.CriticalDifference

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Slicewise Difference Bounds for Momentum Error and Flux Remainders

This module proves slicewise difference estimates for $E_{P,d}(q)$ and
$\int_0^1 (R_{1,d}(q, p)^2 + R_{2,d}(q, p)^2)\,dp$, and packages all four slicewise
difference estimates ($A_{q,d}$, $E_{A,d}$, $E_{P,d}$, and $R_{1,d}^2 + R_{2,d}^2$) into
`PaperLib.WaterWave.diff_slice_R_EA_EP_bounds`.

## Main definitions

- `PaperLib.WaterWave.NearCriticalLaminarRegime`: bundled near-critical laminar background
  regime hypotheses.
- `PaperLib.WaterWave.NearCriticalWaveSlice`: bundled near-critical single-wave slice
  hypotheses.

## Main results

- `PaperLib.WaterWave.diff_slice_EP_bound`: slicewise bound on $|E_{P,d}(q)|$.
- `PaperLib.WaterWave.diff_slice_Rsq_bound`: slicewise $L^2$ bound on $R_{1,d}^2 + R_{2,d}^2$.
- `PaperLib.WaterWave.diff_slice_R_EA_EP_bounds`: unified slicewise difference estimates.
-/

public section

open Filter MeasureTheory Set intervalIntegral WaterWave
open scoped Topology

namespace PaperLib.WaterWave

/-- Near-critical laminar background regime for vorticity `ω` and wave speed `s`,
recording derivative bounds `[mH, MH]`, dispersion lower bound `1 / 2 ≤ I(s)`,
and supercritical excess `0 < μ(s) ≤ μMax`. -/
structure NearCriticalLaminarRegime (ω : ℝ → ℝ) (s mH MH μMax : ℝ) : Prop where
  /-- Continuity of the vorticity on `[0, 1]`. -/
  continuousOn_ω : ContinuousOn ω (Icc (0 : ℝ) 1)
  /-- Admissibility of the laminar speed `s`. -/
  admissible : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s
  /-- Strict positivity of the lower shear bound `mH`. -/
  mH_pos : 0 < mH
  /-- Ordering `mH ≤ MH` between the shear bounds. -/
  mH_le_MH : mH ≤ MH
  /-- Strict positivity of the excess upper bound `μMax`. -/
  μMax_pos : 0 < μMax
  /-- Pointwise shear profile bounds `mH ≤ H_p(p; s) ≤ MH` on `[0, 1]`. -/
  deriv_mem_Icc : ∀ p ∈ Icc (0 : ℝ) 1,
    mH ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
      laminarDerivProfile (vorticityPrimitive ω) s p ≤ MH
  /-- Lower bound `1 / 2 ≤ I(s)` on the laminar dispersion integral. -/
  dispersionIntegral_ge : (1 / 2 : ℝ) ≤ laminarDispersionIntegral (vorticityPrimitive ω) s
  /-- Strict positivity `0 < μ(s)` of the critical excess. -/
  criticalExcess_pos : 0 < criticalExcess (vorticityPrimitive ω) s
  /-- Upper bound `μ(s) ≤ μMax` on the critical excess. -/
  criticalExcess_le : criticalExcess (vorticityPrimitive ω) s ≤ μMax

/-- Near-critical single-wave slice assumptions for a Dubreil–Jacotin height solution `u` at
slice `q`, bundling `C^{2,γ}` solution regularity, `ε`-smallness, and slicewise `L^2` bounds
on `u_q` and `u_p - H_p`. -/
structure NearCriticalWaveSlice (γ : ℝ) (ω : ℝ → ℝ) (s mH Ca Cb' ε : ℝ)
    (u : ℝ → ℝ → ℝ) (q : ℝ) : Prop where
  /-- `u` is a `C^{2,γ}` Dubreil–Jacotin height solution at laminar Bernoulli constant `R(s)`. -/
  sol : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u
  /-- Strict positivity of the amplitude threshold `ε`. -/
  ε_pos : 0 < ε
  /-- Upper bound `ε ≤ mH / 2` preventing stagnation. -/
  ε_le_half_mH : ε ≤ mH / 2
  /-- Upper bound `ε ≤ 1`. -/
  ε_le_one : ε ≤ 1
  /-- Uniform `C^1` smallness of `u - H` across the closed unit strip. -/
  small : ∀ q' : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
    |u q' p - laminarHeightProfile (vorticityPrimitive ω) s p| + |stripDerivQ u q' p| +
      |stripDerivP u q' p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε
  /-- Slicewise `L^2` bound on `u_q(q, ·)`. -/
  derivQ_L2_le : (∫ p in (0 : ℝ)..1, stripDerivQ u q p ^ 2) ≤
    Ca * (criticalExcess (vorticityPrimitive ω) s ^ 3 +
      waveTransverseEnergy (vorticityPrimitive ω) s u q)
  /-- Slicewise `L^2` bound on `u_p(q, ·) - H_p(·; s)`. -/
  derivP_L2_le : (∫ p in (0 : ℝ)..1,
      (stripDerivP u q p - laminarDerivProfile (vorticityPrimitive ω) s p) ^ 2) ≤
    Cb' * (criticalExcess (vorticityPrimitive ω) s ^ 2 +
      waveTransverseEnergy (vorticityPrimitive ω) s u q)

section DifferenceBounds

private noncomputable def diffEPK_AP (mH MH μMax C₀ Ca Cb' C_Aq : ℝ) : ℝ :=
  let c3 : ℝ := (8 / mH ^ 8) * (8 * MH ^ 3 + 14 * MH ^ 2 + 16 * MH + 6)
  2 * MH ^ 3 *
    ((2 / mH ^ 2) * C_Aq * (2 * Real.sqrt Ca + 2) +
      (8 * (2 * MH + mH) / mH ^ 4) * (2 * MH ^ 3 * Real.sqrt Ca) +
      (6 / mH) * Real.sqrt (MH ^ 3) +
      c3 * (2 * MH ^ 3 * Cb' * (2 * Real.sqrt μMax + Real.sqrt C₀)))

private noncomputable def diffEPK_Ev (mH MH C₀ B_A C_Aq : ℝ) : ℝ :=
  let Mvp : ℝ := 1 + 2 * MH ^ 3 * C₀
  let c3 : ℝ := (8 / mH ^ 8) * (8 * MH ^ 3 + 14 * MH ^ 2 + 16 * MH + 6)
  Real.sqrt (MH ^ 3) + 2 * MH ^ 3 *
    ((2 / mH ^ 2) * (2 * C_Aq + 2 * Real.sqrt MH) +
      (8 * (2 * MH + mH) / mH ^ 4) * Real.sqrt (MH ^ 3) +
      (6 / mH) * (B_A * Real.sqrt (MH ^ 3)) +
      (3 * Mvp * Real.sqrt (MH ^ 3) / mH ^ 4) +
      c3 * (2 * Real.sqrt (MH ^ 3)))

/-- Private scalar algebra helper bounding the integrated majorant in `diff_slice_EP_bound`. -/
private lemma diff_slice_EP_alg {mH MH μMax C₀ B_A Ca Cb' C_Aq μ ε Ad Pd Aqd A₁ Ev₁ Ev₂ Evd
    Ia₁ Ia₂ Ivq Ivp Ivp₂ Ib₁ Ib₂ : ℝ}
    (hmH : 0 < mH) (hMH : mH ≤ MH) (hμMax : 0 < μMax) (hC₀ : 0 < C₀) (hBA : 0 < B_A)
    (hCa : 0 < Ca) (hCb' : 0 < Cb') (hCAq : 0 < C_Aq)
    (hμ_pos : 0 < μ) (hμ_le : μ ≤ μMax) (hε₀ : 0 < ε) (hε_le1 : ε ≤ 1)
    (hA₁_orb : |A₁| ≤ B_A * μ)
    (hEv₁_nn : 0 ≤ Ev₁) (hEv₂_nn : 0 ≤ Ev₂)
    (hEv₁_C0 : Ev₁ ≤ C₀ * ε ^ 2) (hEv₂_C0 : Ev₂ ≤ C₀ * ε ^ 2)
    (hIa₁_nn : 0 ≤ Ia₁) (hIa₂_nn : 0 ≤ Ia₂) (hIvp_nn : 0 ≤ Ivp)
    (hIa₁_le1 : Ia₁ ≤ 1) (hIa₂_le1 : Ia₂ ≤ 1)
    (ha₁_l1 : Ia₁ ≤ Real.sqrt Ca * (μ * Real.sqrt μ + Real.sqrt Ev₁))
    (ha₂_l1 : Ia₂ ≤ Real.sqrt Ca * (μ * Real.sqrt μ + Real.sqrt Ev₂))
    (hb₁_l2 : Ib₁ ≤ Cb' * (μ ^ 2 + Ev₁)) (hb₂_l2 : Ib₂ ≤ Cb' * (μ ^ 2 + Ev₂))
    (hvq_l1 : Ivq ≤ Real.sqrt MH * Real.sqrt Evd)
    (hvp_l1 : Ivp ≤ Real.sqrt (MH ^ 3) * Real.sqrt Evd)
    (hvp₂_l1 : Ivp₂ ≤ Real.sqrt (MH ^ 3) * Real.sqrt Ev₂)
    (hAqd_le : |Aqd| ≤ C_Aq * (|Pd| + (μ * Real.sqrt μ + Real.sqrt Ev₁) * |Ad| +
      ε * Real.sqrt Evd)) :
    let Mvp : ℝ := 1 + 2 * MH ^ 3 * C₀
    let c3 : ℝ := (8 / mH ^ 8) * (8 * MH ^ 3 + 14 * MH ^ 2 + 16 * MH + 6)
    2 * MH ^ 3 * ((2 / mH ^ 2) * (|Aqd| * (Ia₁ + Ia₂) + 2 * ε * Ivq) +
        (8 * (2 * MH + mH) / mH ^ 4) * (2 * MH ^ 3 * |Ad| * Ia₁ + ε * Ivp) +
        (6 / mH) * (|Ad| * Ivp₂ + |A₁| * Ivp) +
        (3 * Mvp / mH ^ 4) * (ε * Ivp) +
        c3 * (2 * MH ^ 3 * |Ad| * (Ib₁ + Ib₂) + 2 * ε * Ivp)) ≤
      diffEPK_AP mH MH μMax C₀ Ca Cb' C_Aq *
          ((μ * Real.sqrt μ + Real.sqrt Ev₁ + Real.sqrt Ev₂) * (|Ad| + |Pd|)) +
        (diffEPK_Ev mH MH C₀ B_A C_Aq - Real.sqrt (MH ^ 3)) * ((μ + ε) * Real.sqrt Evd) := by
  intro Mvp c3
  have hMH_pos : 0 < MH := hmH.trans_le hMH
  set S_ev := μ * Real.sqrt μ + Real.sqrt Ev₁ + Real.sqrt Ev₂
  have hS_nn : 0 ≤ S_ev := by positivity
  have ha12_le2 : Ia₁ + Ia₂ ≤ 2 := by linarith only [hIa₁_le1, hIa₂_le1]
  have ha12_nn : 0 ≤ Ia₁ + Ia₂ := add_nonneg hIa₁_nn hIa₂_nn
  have hAq_a12 : |Aqd| * (Ia₁ + Ia₂) ≤
      C_Aq * (2 * Real.sqrt Ca + 2) * (S_ev * (|Ad| + |Pd|)) +
        2 * C_Aq * ((μ + ε) * Real.sqrt Evd) := by
    have h1 := mul_le_mul_of_nonneg_right hAqd_le ha12_nn
    have ha12_S : Ia₁ + Ia₂ ≤ 2 * Real.sqrt Ca * S_ev := by
      have hsum : Real.sqrt Ca * (μ * Real.sqrt μ + Real.sqrt Ev₁) +
          Real.sqrt Ca * (μ * Real.sqrt μ + Real.sqrt Ev₂) ≤ 2 * Real.sqrt Ca * S_ev := by
        dsimp only [S_ev]
        have : 0 ≤ Real.sqrt Ca * Real.sqrt Ev₁ := by positivity
        have : 0 ≤ Real.sqrt Ca * Real.sqrt Ev₂ := by positivity
        linarith
      linarith only [ha₁_l1, ha₂_l1, hsum]
    have hp1 := mul_le_mul_of_nonneg_left ha12_S (show 0 ≤ C_Aq * |Pd| by positivity)
    have hp2 := mul_le_mul_of_nonneg_left ha12_le2
      (show 0 ≤ C_Aq * ((μ * Real.sqrt μ + Real.sqrt Ev₁) * |Ad| + ε * Real.sqrt Evd) by
        positivity)
    have hPd_le : S_ev * |Pd| ≤ S_ev * (|Ad| + |Pd|) :=
      mul_le_mul_of_nonneg_left (by linarith only [abs_nonneg Ad]) hS_nn
    have hAd_le : (μ * Real.sqrt μ + Real.sqrt Ev₁) * |Ad| ≤ S_ev * (|Ad| + |Pd|) :=
      mul_le_mul (by dsimp only [S_ev]; linarith only [Real.sqrt_nonneg Ev₂])
        (by linarith only [abs_nonneg Pd]) (abs_nonneg Ad) hS_nn
    have hε_le : ε * Real.sqrt Evd ≤ (μ + ε) * Real.sqrt Evd :=
      mul_le_mul_of_nonneg_right (by linarith only [hμ_pos]) (Real.sqrt_nonneg _)
    have hm1 := mul_le_mul_of_nonneg_left hPd_le (show 0 ≤ 2 * C_Aq * Real.sqrt Ca by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hAd_le (show 0 ≤ 2 * C_Aq by positivity)
    have hm3 := mul_le_mul_of_nonneg_left hε_le (show 0 ≤ 2 * C_Aq by positivity)
    linarith only [h1, hp1, hp2, hm1, hm2, hm3]
  have hb12_S : Ib₁ + Ib₂ ≤ Cb' * (2 * Real.sqrt μMax + Real.sqrt C₀) * S_ev := by
    have hμ2 : μ ^ 2 ≤ Real.sqrt μMax * (μ * Real.sqrt μ) := by
      have hsq : Real.sqrt μ ≤ Real.sqrt μMax := Real.sqrt_le_sqrt hμ_le
      have h1 := mul_le_mul_of_nonneg_left hsq (show 0 ≤ μ * Real.sqrt μ by positivity)
      have h2 : μ * Real.sqrt μ * Real.sqrt μ = μ ^ 2 := by
        calc μ * Real.sqrt μ * Real.sqrt μ = μ * (Real.sqrt μ ^ 2) := by ring
          _ = μ * μ := by rw [Real.sq_sqrt hμ_pos.le]
          _ = μ ^ 2 := by ring
      linarith only [h1, h2]
    have hEv_le : ∀ E : ℝ, 0 ≤ E → E ≤ C₀ * ε ^ 2 → E ≤ Real.sqrt C₀ * Real.sqrt E :=
      fun E hEnn hEC ↦ by
        have hε2 : ε ^ 2 ≤ 1 := (pow_le_pow_left₀ hε₀.le hε_le1 2).trans_eq (one_pow 2)
        have hEC' : E ≤ C₀ := hEC.trans (by nlinarith only [hC₀, hε2])
        have h1 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hEC') (Real.sqrt_nonneg E)
        rw [Real.mul_self_sqrt hEnn] at h1; exact h1
    have he1 := hEv_le Ev₁ hEv₁_nn hEv₁_C0
    have he2 := hEv_le Ev₂ hEv₂_nn hEv₂_C0
    have hsum : 2 * μ ^ 2 + Ev₁ + Ev₂ ≤ (2 * Real.sqrt μMax + Real.sqrt C₀) * S_ev := by
      dsimp only [S_ev]
      have : 0 ≤ Real.sqrt C₀ * (μ * Real.sqrt μ) := by positivity
      have : 0 ≤ 2 * Real.sqrt μMax * Real.sqrt Ev₁ := by positivity
      have : 0 ≤ 2 * Real.sqrt μMax * Real.sqrt Ev₂ := by positivity
      linarith only [hμ2, he1, he2, ‹0 ≤ Real.sqrt C₀ * (μ * Real.sqrt μ)›,
        ‹0 ≤ 2 * Real.sqrt μMax * Real.sqrt Ev₁›, ‹0 ≤ 2 * Real.sqrt μMax * Real.sqrt Ev₂›]
    have hm := mul_le_mul_of_nonneg_left hsum hCb'.le
    linarith only [hb₁_l2, hb₂_l2, hm]
  have hε_le : ε * Real.sqrt Evd ≤ (μ + ε) * Real.sqrt Evd :=
    mul_le_mul_of_nonneg_right (by linarith only [hμ_pos]) (Real.sqrt_nonneg _)
  have hμ_le' : μ * Real.sqrt Evd ≤ (μ + ε) * Real.sqrt Evd :=
    mul_le_mul_of_nonneg_right (by linarith only [hε₀]) (Real.sqrt_nonneg _)
  have hP1 : (2 / mH ^ 2) * (|Aqd| * (Ia₁ + Ia₂) + 2 * ε * Ivq) ≤
      (2 / mH ^ 2) * C_Aq * (2 * Real.sqrt Ca + 2) * (S_ev * (|Ad| + |Pd|)) +
        (2 / mH ^ 2) * (2 * C_Aq + 2 * Real.sqrt MH) * ((μ + ε) * Real.sqrt Evd) := by
    have hv1 : 2 * ε * Ivq ≤ 2 * Real.sqrt MH * ((μ + ε) * Real.sqrt Evd) := by
      have h1 := mul_le_mul_of_nonneg_left hvq_l1 (show 0 ≤ 2 * ε by positivity)
      have h2 := mul_le_mul_of_nonneg_left hε_le (show 0 ≤ 2 * Real.sqrt MH by positivity)
      linarith only [h1, h2]
    have hcomb := mul_le_mul_of_nonneg_left (add_le_add hAq_a12 hv1)
      (show 0 ≤ 2 / mH ^ 2 by positivity)
    linarith only [hcomb]
  have hP2 : (8 * (2 * MH + mH) / mH ^ 4) * (2 * MH ^ 3 * |Ad| * Ia₁ + ε * Ivp) ≤
      (8 * (2 * MH + mH) / mH ^ 4) * (2 * MH ^ 3 * Real.sqrt Ca) * (S_ev * (|Ad| + |Pd|)) +
        (8 * (2 * MH + mH) / mH ^ 4) * Real.sqrt (MH ^ 3) * ((μ + ε) * Real.sqrt Evd) := by
    have ha_s : (μ * Real.sqrt μ + Real.sqrt Ev₁) * |Ad| ≤ S_ev * (|Ad| + |Pd|) :=
      mul_le_mul (by dsimp only [S_ev]; linarith only [Real.sqrt_nonneg Ev₂])
        (by linarith only [abs_nonneg Pd]) (abs_nonneg Ad) hS_nn
    have h1 := mul_le_mul_of_nonneg_left ha₁_l1 (show 0 ≤ 2 * MH ^ 3 * |Ad| by positivity)
    have h1' := mul_le_mul_of_nonneg_left ha_s (show 0 ≤ 2 * MH ^ 3 * Real.sqrt Ca by positivity)
    have h2 := mul_le_mul_of_nonneg_left hvp_l1 hε₀.le
    have h2' := mul_le_mul_of_nonneg_left hε_le (Real.sqrt_nonneg (MH ^ 3))
    have hcomb := mul_le_mul_of_nonneg_left (show
        2 * MH ^ 3 * |Ad| * Ia₁ + ε * Ivp ≤
          2 * MH ^ 3 * Real.sqrt Ca * (S_ev * (|Ad| + |Pd|)) +
            Real.sqrt (MH ^ 3) * ((μ + ε) * Real.sqrt Evd) by
        linarith only [h1, h1', h2, h2'])
      (show 0 ≤ 8 * (2 * MH + mH) / mH ^ 4 by positivity)
    linarith only [hcomb]
  have hP3 : (6 / mH) * (|Ad| * Ivp₂ + |A₁| * Ivp) ≤
      (6 / mH) * Real.sqrt (MH ^ 3) * (S_ev * (|Ad| + |Pd|)) +
        (6 / mH) * (B_A * Real.sqrt (MH ^ 3)) * ((μ + ε) * Real.sqrt Evd) := by
    have h1 := mul_le_mul_of_nonneg_left hvp₂_l1 (abs_nonneg Ad)
    have hnn : 0 ≤ μ * Real.sqrt μ + Real.sqrt Ev₁ := by positivity
    have h1s : Real.sqrt Ev₂ * |Ad| ≤ S_ev * (|Ad| + |Pd|) :=
      mul_le_mul (by dsimp only [S_ev]; linarith only [hnn])
        (by linarith only [abs_nonneg Pd]) (abs_nonneg Ad) hS_nn
    have h1' := mul_le_mul_of_nonneg_left h1s (Real.sqrt_nonneg (MH ^ 3))
    have h2 := mul_le_mul hA₁_orb hvp_l1 hIvp_nn (by positivity)
    have h2' := mul_le_mul_of_nonneg_left hμ_le' (show 0 ≤ B_A * Real.sqrt (MH ^ 3) by positivity)
    have hcomb := mul_le_mul_of_nonneg_left (show
        |Ad| * Ivp₂ + |A₁| * Ivp ≤
          Real.sqrt (MH ^ 3) * (S_ev * (|Ad| + |Pd|)) +
            B_A * Real.sqrt (MH ^ 3) * ((μ + ε) * Real.sqrt Evd) by
        linarith only [h1, h1', h2, h2']) (show 0 ≤ 6 / mH by positivity)
    linarith only [hcomb]
  have hP4 : (3 * Mvp / mH ^ 4) * (ε * Ivp) ≤
      (3 * Mvp * Real.sqrt (MH ^ 3) / mH ^ 4) * ((μ + ε) * Real.sqrt Evd) := by
    have h1 := mul_le_mul_of_nonneg_left hvp_l1 hε₀.le
    have h2 := mul_le_mul_of_nonneg_left hε_le (Real.sqrt_nonneg (MH ^ 3))
    have h3 := mul_le_mul_of_nonneg_left (by linarith only [h1, h2] :
      ε * Ivp ≤ Real.sqrt (MH ^ 3) * ((μ + ε) * Real.sqrt Evd))
      (show 0 ≤ 3 * Mvp / mH ^ 4 by positivity)
    have hr : (3 * Mvp / mH ^ 4) * (Real.sqrt (MH ^ 3) * ((μ + ε) * Real.sqrt Evd)) =
        (3 * Mvp * Real.sqrt (MH ^ 3) / mH ^ 4) * ((μ + ε) * Real.sqrt Evd) := by ring
    linarith only [h3, hr]
  have hP5 : c3 * (2 * MH ^ 3 * |Ad| * (Ib₁ + Ib₂) + 2 * ε * Ivp) ≤
      c3 * (2 * MH ^ 3 * Cb' * (2 * Real.sqrt μMax + Real.sqrt C₀)) * (S_ev * (|Ad| + |Pd|)) +
        c3 * (2 * Real.sqrt (MH ^ 3)) * ((μ + ε) * Real.sqrt Evd) := by
    have h1 := mul_le_mul_of_nonneg_left hb12_S (show 0 ≤ 2 * MH ^ 3 * |Ad| by positivity)
    have h1s : S_ev * |Ad| ≤ S_ev * (|Ad| + |Pd|) :=
      mul_le_mul_of_nonneg_left (by linarith only [abs_nonneg Pd]) hS_nn
    have h1' := mul_le_mul_of_nonneg_left h1s
      (show 0 ≤ 2 * MH ^ 3 * Cb' * (2 * Real.sqrt μMax + Real.sqrt C₀) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hvp_l1 (show 0 ≤ 2 * ε by positivity)
    have h2' := mul_le_mul_of_nonneg_left hε_le (show 0 ≤ 2 * Real.sqrt (MH ^ 3) by positivity)
    have hcomb := mul_le_mul_of_nonneg_left (show
        2 * MH ^ 3 * |Ad| * (Ib₁ + Ib₂) + 2 * ε * Ivp ≤
          2 * MH ^ 3 * Cb' * (2 * Real.sqrt μMax + Real.sqrt C₀) * (S_ev * (|Ad| + |Pd|)) +
            2 * Real.sqrt (MH ^ 3) * ((μ + ε) * Real.sqrt Evd) by
        linarith only [h1, h1', h2, h2']) (show 0 ≤ c3 by positivity)
    linarith only [hcomb]
  have hsum := mul_le_mul_of_nonneg_left (by linarith only [hP1, hP2, hP3, hP4, hP5] :
      (2 / mH ^ 2) * (|Aqd| * (Ia₁ + Ia₂) + 2 * ε * Ivq) +
      (8 * (2 * MH + mH) / mH ^ 4) * (2 * MH ^ 3 * |Ad| * Ia₁ + ε * Ivp) +
      (6 / mH) * (|Ad| * Ivp₂ + |A₁| * Ivp) +
      (3 * Mvp / mH ^ 4) * (ε * Ivp) +
      c3 * (2 * MH ^ 3 * |Ad| * (Ib₁ + Ib₂) + 2 * ε * Ivp) ≤
      ((2 / mH ^ 2) * C_Aq * (2 * Real.sqrt Ca + 2) +
        (8 * (2 * MH + mH) / mH ^ 4) * (2 * MH ^ 3 * Real.sqrt Ca) +
        (6 / mH) * Real.sqrt (MH ^ 3) +
        c3 * (2 * MH ^ 3 * Cb' * (2 * Real.sqrt μMax + Real.sqrt C₀))) * (S_ev * (|Ad| + |Pd|)) +
      ((2 / mH ^ 2) * (2 * C_Aq + 2 * Real.sqrt MH) +
        (8 * (2 * MH + mH) / mH ^ 4) * Real.sqrt (MH ^ 3) +
        (6 / mH) * (B_A * Real.sqrt (MH ^ 3)) +
        (3 * Mvp * Real.sqrt (MH ^ 3) / mH ^ 4) +
        c3 * (2 * Real.sqrt (MH ^ 3))) * ((μ + ε) * Real.sqrt Evd))
    (show 0 ≤ 2 * MH ^ 3 by positivity)
  dsimp only [diffEPK_AP, diffEPK_Ev, S_ev] at *; linarith only [hsum]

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

private lemma slice_derivQ_L1_of_L2 {γ : ℝ} {ω : ℝ → ℝ} {s mH MH μMax Ca Cb' ε : ℝ}
    {u : ℝ → ℝ → ℝ} {q : ℝ}
    (hreg : NearCriticalLaminarRegime ω s mH MH μMax)
    (hslice : NearCriticalWaveSlice γ ω s mH Ca Cb' ε u q)
    (hCa : 0 < Ca) (hEv_nn : 0 ≤ waveTransverseEnergy (vorticityPrimitive ω) s u q) :
    (∫ p in (0 : ℝ)..1, |stripDerivQ u q p|) ≤
      Real.sqrt Ca * (criticalExcess (vorticityPrimitive ω) s *
        Real.sqrt (criticalExcess (vorticityPrimitive ω) s) +
        Real.sqrt (waveTransverseEnergy (vorticityPrimitive ω) s u q)) := by
  obtain ⟨_, hcQ, _⟩ := hslice.sol.continuousOn_slice_jet q
  have hcs := abs_interval_mul_le_sqrt (continuousOn_const (c := (1 : ℝ))) hcQ.abs
  simp only [one_mul, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    Real.sqrt_one, sq_abs] at hcs
  rw [abs_of_nonneg (integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _)] at hcs
  have hμ_pos := hreg.criticalExcess_pos
  have hsq1 : Real.sqrt (Ca * (criticalExcess (vorticityPrimitive ω) s ^ 3 +
      waveTransverseEnergy (vorticityPrimitive ω) s u q)) ≤
      Real.sqrt Ca * (criticalExcess (vorticityPrimitive ω) s *
        Real.sqrt (criticalExcess (vorticityPrimitive ω) s) +
        Real.sqrt (waveTransverseEnergy (vorticityPrimitive ω) s u q)) := by
    rw [Real.sqrt_mul hCa.le]
    have hsub := sqrt_add_le_sqrt_add_sqrt (pow_nonneg hμ_pos.le 3) hEv_nn
    have hμ3 : Real.sqrt (criticalExcess (vorticityPrimitive ω) s ^ 3) =
        criticalExcess (vorticityPrimitive ω) s *
          Real.sqrt (criticalExcess (vorticityPrimitive ω) s) := by
      rw [show criticalExcess (vorticityPrimitive ω) s ^ 3 =
          criticalExcess (vorticityPrimitive ω) s ^ 2 * criticalExcess (vorticityPrimitive ω) s by
            ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hμ_pos.le]
    rw [hμ3] at hsub
    exact mul_le_mul_of_nonneg_left hsub (Real.sqrt_nonneg _)
  exact hcs.trans ((Real.sqrt_le_sqrt hslice.derivQ_L2_le).trans hsq1)

private lemma slice_vp_L1_le_sqrt_Ev {γ : ℝ} {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {s mH MH : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) (hmH : 0 < mH) (hMH : mH ≤ MH)
    (hHp_b : ∀ p ∈ Icc (0 : ℝ) 1,
      mH ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
        laminarDerivProfile (vorticityPrimitive ω) s p ≤ MH)
    {u : ℝ → ℝ → ℝ}
    (hu : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u)
    (q : ℝ) :
    (∫ p in (0 : ℝ)..1,
      |(stripDerivP u q p - laminarDerivProfile (vorticityPrimitive ω) s p) -
        waveAmp (vorticityPrimitive ω) s u q *
          ((laminarDerivProfile (vorticityPrimitive ω) s p) ^ 3 /
            laminarDispersionIntegral (vorticityPrimitive ω) s)|) ≤
      Real.sqrt (MH ^ 3) * Real.sqrt (waveTransverseEnergy (vorticityPrimitive ω) s u q) := by
  set Ω := vorticityPrimitive ω
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  obtain ⟨_, hcQ, hcP⟩ := hu.continuousOn_slice_jet q
  have hHp_pos : ∀ p ∈ Icc (0 : ℝ) 1, 0 < laminarDerivProfile Ω s p :=
    fun p hp ↦ hmH.trans_le (hHp_b p hp).1
  have hMH_pos : 0 < MH := hmH.trans_le hMH
  set A := waveAmp Ω s u q
  set v : ℝ → ℝ := fun p ↦
    transversePart Ω s (fun x p' ↦ u x p' - laminarHeightProfile Ω s p') q p
  set vp : ℝ → ℝ := fun p ↦ (stripDerivP u q p - laminarDerivProfile Ω s p) -
    A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)
  have hcvp : ContinuousOn vp (Icc (0 : ℝ) 1) :=
    (hcP.sub hcHp).sub (continuousOn_const.mul ((hcHp.pow 3).div_const _))
  have hEv_cont : ContinuousOn (fun p ↦
      v p ^ 2 / laminarDerivProfile Ω s p +
        (stripDerivQ u q p - centerAmp Ω s (stripDerivQ u) q * criticalMode Ω s p) ^ 2 /
          laminarDerivProfile Ω s p +
        vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) (Icc (0 : ℝ) 1) := by
    have hcv : ContinuousOn v (Icc (0 : ℝ) 1) :=
      ((hu.continuousOn_slice_jet q).1.sub (continuousOn_laminarHeightProfile hΩ hs)).sub
        (continuousOn_const.mul (continuousOn_criticalMode hΩ hs))
    have hcvq : ContinuousOn (fun p ↦ stripDerivQ u q p -
        centerAmp Ω s (stripDerivQ u) q * criticalMode Ω s p) (Icc (0 : ℝ) 1) :=
      hcQ.sub (continuousOn_const.mul (continuousOn_criticalMode hΩ hs))
    exact (((hcv.pow 2).div hcHp fun _ hp ↦ (hHp_pos _ hp).ne').add
      ((hcvq.pow 2).div hcHp fun _ hp ↦ (hHp_pos _ hp).ne')).add
      ((hcvp.pow 2).div (hcHp.pow 3) fun _ hp ↦ pow_ne_zero 3 (hHp_pos _ hp).ne')
  have hvp_le : (∫ p in (0 : ℝ)..1, vp p ^ 2) ≤ MH ^ 3 * waveTransverseEnergy Ω s u q := by
    rw [waveTransverseEnergy_apply, ← intervalIntegral.integral_const_mul]
    refine integral_mono_on zero_le_one ((hcvp.pow 2).intervalIntegrable_of_Icc zero_le_one)
      ((continuousOn_const.mul hEv_cont).intervalIntegrable_of_Icc zero_le_one) fun p hp ↦ ?_
    have hp_pos := hHp_pos p hp
    have hHp_le : laminarDerivProfile Ω s p ≤ MH := (hHp_b p hp).2
    have h1 : vp p ^ 2 ≤ MH ^ 3 * (vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) := by
      have hrat : 1 ≤ MH ^ 3 / (laminarDerivProfile Ω s p) ^ 3 :=
        (one_le_div (pow_pos hp_pos 3)).mpr (pow_le_pow_left₀ hp_pos.le hHp_le 3)
      have hmul := mul_le_mul_of_nonneg_left hrat (sq_nonneg (vp p))
      have hr : vp p ^ 2 * (MH ^ 3 / (laminarDerivProfile Ω s p) ^ 3) =
          MH ^ 3 * (vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) := by ring
      linarith
    have hnn1 : 0 ≤ v p ^ 2 / laminarDerivProfile Ω s p +
        (stripDerivQ u q p - centerAmp Ω s (stripDerivQ u) q * criticalMode Ω s p) ^ 2 /
          laminarDerivProfile Ω s p := by positivity
    have h2 := mul_le_mul_of_nonneg_left hnn1 (pow_nonneg hMH_pos.le 3)
    linarith
  have hcs := abs_interval_mul_le_sqrt (continuousOn_const (c := (1 : ℝ))) hcvp.abs
  simp only [one_mul, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    Real.sqrt_one, sq_abs] at hcs
  rw [abs_of_nonneg (integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _)] at hcs
  exact hcs.trans ((Real.sqrt_le_sqrt hvp_le).trans_eq
    (Real.sqrt_mul (pow_nonneg hMH_pos.le 3) _))

private lemma continuousOn_djQuadFlux_slice {Ω : ℝ → ℝ} {s : ℝ} {u : ℝ → ℝ → ℝ} {q : ℝ}
    (hcHp : ContinuousOn (laminarDerivProfile Ω s) (Icc (0 : ℝ) 1))
    (hHp_ne : ∀ p ∈ Icc (0 : ℝ) 1, laminarDerivProfile Ω s p ≠ 0)
    (hQ : ContinuousOn (stripDerivQ u q) (Icc (0 : ℝ) 1))
    (hP : ContinuousOn (stripDerivP u q) (Icc (0 : ℝ) 1))
    (hPne : ∀ p ∈ Icc (0 : ℝ) 1, stripDerivP u q p ≠ 0) :
    ContinuousOn (fun p ↦ djQuadFlux Ω s p (stripDerivQ u q p)
      (stripDerivP u q p - laminarDerivProfile Ω s p)) (Icc (0 : ℝ) 1) := by
  have h1 : ContinuousOn (fun p ↦ (stripDerivQ u q p) ^ 2 / (2 * (stripDerivP u q p) ^ 2) +
      (stripDerivP u q p - laminarDerivProfile Ω s p) ^ 2 *
        (3 * laminarDerivProfile Ω s p + 2 * (stripDerivP u q p - laminarDerivProfile Ω s p)) /
        (2 * (stripDerivP u q p) ^ 2 * (laminarDerivProfile Ω s p) ^ 3)) (Icc (0 : ℝ) 1) :=
    ((hQ.pow 2).div (continuousOn_const.mul (hP.pow 2)) fun p hp ↦
      mul_ne_zero two_ne_zero (pow_ne_zero 2 (hPne p hp))).add
    ((((hP.sub hcHp).pow 2).mul ((continuousOn_const.mul hcHp).add
      (continuousOn_const.mul (hP.sub hcHp)))).div
      ((continuousOn_const.mul (hP.pow 2)).mul (hcHp.pow 3)) fun p hp ↦
      mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 (hPne p hp)))
        (pow_ne_zero 3 (hHp_ne p hp)))
  refine h1.congr fun p _ ↦ ?_
  simp only [djQuadFlux_apply, add_sub_cancel]; ring

private lemma slice_small_ab_bounds {Ω : ℝ → ℝ} {s ε : ℝ} {u : ℝ → ℝ → ℝ} {q : ℝ}
    (hsmall : ∀ q' : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      |u q' p - laminarHeightProfile Ω s p| + |stripDerivQ u q' p| +
        |stripDerivP u q' p - laminarDerivProfile Ω s p| < ε) :
    ∀ p ∈ Icc (0 : ℝ) 1,
      |stripDerivQ u q p| ≤ ε ∧ |stripDerivP u q p - laminarDerivProfile Ω s p| ≤ ε :=
  fun p hp ↦ by
    have h := hsmall q p hp
    exact ⟨by linarith only [h, abs_nonneg (u q p - laminarHeightProfile Ω s p),
        abs_nonneg (stripDerivP u q p - laminarDerivProfile Ω s p)],
      by linarith only [h, abs_nonneg (u q p - laminarHeightProfile Ω s p),
        abs_nonneg (stripDerivQ u q p)]⟩

private lemma slice_hp_bounds {Ω : ℝ → ℝ} {s mH MH ε : ℝ} {u : ℝ → ℝ → ℝ} {q : ℝ}
    (hHp_b : ∀ p ∈ Icc (0 : ℝ) 1,
      mH ≤ laminarDerivProfile Ω s p ∧ laminarDerivProfile Ω s p ≤ MH)
    (hε_half : ε ≤ mH / 2)
    (hsm : ∀ p ∈ Icc (0 : ℝ) 1,
      |stripDerivQ u q p| ≤ ε ∧ |stripDerivP u q p - laminarDerivProfile Ω s p| ≤ ε) :
    ∀ p ∈ Icc (0 : ℝ) 1,
      mH / 2 ≤ laminarDerivProfile Ω s p + (stripDerivP u q p - laminarDerivProfile Ω s p) ∧
        laminarDerivProfile Ω s p + (stripDerivP u q p - laminarDerivProfile Ω s p) ≤
          MH + mH / 2 :=
  fun p hp ↦ by
    have hb := abs_le.mp (hsm p hp).2
    exact ⟨by linarith only [hb.1, (hHp_b p hp).1, hε_half],
      by linarith only [hb.2, (hHp_b p hp).2, hε_half]⟩

private lemma interval_sq_le_one {f : ℝ → ℝ} {ε : ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hε_le1 : ε ≤ 1)
    (hb : ∀ p ∈ Icc (0 : ℝ) 1, |f p| ≤ ε) : (∫ p in (0 : ℝ)..1, f p ^ 2) ≤ 1 :=
  (integral_mono_on (μ := volume) zero_le_one
    ((hf.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    intervalIntegrable_const fun p hp ↦ by
      dsimp only [Pi.pow_apply]; rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) ((hb p hp).trans hε_le1) 2).trans_eq
        (one_pow 2)).trans_eq
    (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul])

private lemma interval_abs_le_one {f : ℝ → ℝ} {ε : ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hε_le1 : ε ≤ 1)
    (hb : ∀ p ∈ Icc (0 : ℝ) 1, |f p| ≤ ε) : (∫ p in (0 : ℝ)..1, |f p|) ≤ 1 :=
  (integral_mono_on (μ := volume) zero_le_one (hf.abs.intervalIntegrable_of_Icc zero_le_one)
    intervalIntegrable_const fun p hp ↦ (hb p hp).trans hε_le1).trans_eq
    (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul])

private lemma intervalIntegrable_sq_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    IntervalIntegrable (fun p ↦ f p ^ 2) volume 0 1 :=
  (hf.pow 2).intervalIntegrable_of_Icc zero_le_one

/-- Slicewise bound on $|E_{P,d}(q)| = |E_P(u_2)(q) - E_P(u_1)(q)|$ for two near-critical
solutions obeying orbit amplitude and transverse energy bounds. -/
theorem diff_slice_EP_bound {mH MH μMax C₀ B_A Ca Cb' C_Aq : ℝ}
    (hmH : 0 < mH) (hMH : mH ≤ MH) (hμMax : 0 < μMax)
    (hC₀ : 0 < C₀) (hBA : 0 < B_A) (hCa : 0 < Ca) (hCb' : 0 < Cb') (hCAq : 0 < C_Aq) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {γ : ℝ} {ω : ℝ → ℝ} {s ε : ℝ} {u₁ u₂ : ℝ → ℝ → ℝ} (q : ℝ),
        NearCriticalLaminarRegime ω s mH MH μMax →
        NearCriticalWaveSlice γ ω s mH Ca Cb' ε u₁ q →
        NearCriticalWaveSlice γ ω s mH Ca Cb' ε u₂ q →
        |waveAmp (vorticityPrimitive ω) s u₁ q| ≤
          B_A * criticalExcess (vorticityPrimitive ω) s →
        |waveAmp (vorticityPrimitive ω) s u₁ q| ≤ C₀ * ε →
        |waveAmp (vorticityPrimitive ω) s u₂ q| ≤ C₀ * ε →
        waveTransverseEnergy (vorticityPrimitive ω) s u₁ q ≤ C₀ * ε ^ 2 →
        waveTransverseEnergy (vorticityPrimitive ω) s u₂ q ≤ C₀ * ε ^ 2 →
        |centerAmp (vorticityPrimitive ω) s (stripDerivQ u₂) q -
            centerAmp (vorticityPrimitive ω) s (stripDerivQ u₁) q| ≤
          C_Aq * (|waveMomentum (vorticityPrimitive ω) s u₂ q -
              waveMomentum (vorticityPrimitive ω) s u₁ q| +
            (criticalExcess (vorticityPrimitive ω) s *
                Real.sqrt (criticalExcess (vorticityPrimitive ω) s) +
              Real.sqrt (waveTransverseEnergy (vorticityPrimitive ω) s u₁ q)) *
              |waveAmp (vorticityPrimitive ω) s u₂ q - waveAmp (vorticityPrimitive ω) s u₁ q| +
            ε * Real.sqrt (waveDiffTransverseEnergy (vorticityPrimitive ω) s u₁ u₂ q)) →
        let Ω := vorticityPrimitive ω
        let μ := criticalExcess Ω s
        let Ad := waveAmp Ω s u₂ q - waveAmp Ω s u₁ q
        let Pd := waveMomentum Ω s u₂ q - waveMomentum Ω s u₁ q
        let EPd := waveMomError Ω s u₂ q - waveMomError Ω s u₁ q
        let Ev₁ := waveTransverseEnergy Ω s u₁ q
        let Ev₂ := waveTransverseEnergy Ω s u₂ q
        let Evd := waveDiffTransverseEnergy Ω s u₁ u₂ q
        |EPd| ≤ K *
          ((μ * Real.sqrt μ + Real.sqrt Ev₁ + Real.sqrt Ev₂) * (|Ad| + |Pd|) +
            (μ + ε) * Real.sqrt Evd) := by
  have hMH_pos : 0 < MH := hmH.trans_le hMH
  refine ⟨diffEPK_AP mH MH μMax C₀ Ca Cb' C_Aq + diffEPK_Ev mH MH C₀ B_A C_Aq, ?_, ?_⟩
  · have hk1 : 0 ≤ diffEPK_AP mH MH μMax C₀ Ca Cb' C_Aq := by
      dsimp only [diffEPK_AP]; positivity
    have hk2 : 0 < diffEPK_Ev mH MH C₀ B_A C_Aq := by
      dsimp only [diffEPK_Ev]
      have h1 : 0 < Real.sqrt (MH ^ 3) := Real.sqrt_pos.mpr (pow_pos hMH_pos 3)
      have h2 : 0 ≤ 2 * MH ^ 3 *
          ((2 / mH ^ 2) * (2 * C_Aq + 2 * Real.sqrt MH) +
            (8 * (2 * MH + mH) / mH ^ 4) * Real.sqrt (MH ^ 3) +
            (6 / mH) * (B_A * Real.sqrt (MH ^ 3)) +
            (3 * (1 + 2 * MH ^ 3 * C₀) * Real.sqrt (MH ^ 3) / mH ^ 4) +
            (8 / mH ^ 8) * (8 * MH ^ 3 + 14 * MH ^ 2 + 16 * MH + 6) *
              (2 * Real.sqrt (MH ^ 3))) := by positivity
      linarith
    linarith
  intro γ ω s ε u₁ u₂ q hreg hs₁ hs₂ hA₁_orb hA₁_C0 hA₂_C0 hEv₁_C0 hEv₂_C0 hAqd_le
    Ω μ Ad Pd EPd Ev₁ Ev₂ Evd
  set Mvp : ℝ := 1 + 2 * MH ^ 3 * C₀
  set c3 : ℝ := (8 / mH ^ 8) * (8 * MH ^ 3 + 14 * MH ^ 2 + 16 * MH + 6)
  set k_AP : ℝ := diffEPK_AP mH MH μMax C₀ Ca Cb' C_Aq
  set k_Ev : ℝ := diffEPK_Ev mH MH C₀ B_A C_Aq
  have hω := hreg.continuousOn_ω
  have hs := hreg.admissible
  have hHp_b := hreg.deriv_mem_Icc
  have hI_lo := hreg.dispersionIntegral_ge
  have hμ_pos := hreg.criticalExcess_pos
  have hμ_le := hreg.criticalExcess_le
  have hε₀ := hs₁.ε_pos
  have hε_half := hs₁.ε_le_half_mH
  have hε_le1 := hs₁.ε_le_one
  have hu₁ := hs₁.sol
  have hu₂ := hs₂.sol
  have hsmall₁ := hs₁.small
  have hsmall₂ := hs₂.small
  have hb₁_l2 := hs₁.derivP_L2_le
  have hb₂_l2 := hs₂.derivP_L2_le
  have hEv₁_nn : 0 ≤ waveTransverseEnergy (vorticityPrimitive ω) s u₁ q :=
    (slice_v1_sq_le_Ev hω hs hmH hHp_b hu₁ q).1
  have hEv₂_nn : 0 ≤ waveTransverseEnergy (vorticityPrimitive ω) s u₂ q :=
    (slice_v1_sq_le_Ev hω hs hmH hHp_b hu₂ q).1
  have ha₁_l1 := slice_derivQ_L1_of_L2 hreg hs₁ hCa hEv₁_nn
  have ha₂_l1 := slice_derivQ_L1_of_L2 hreg hs₂ hCa hEv₂_nn
  have hvp₂_l1 := slice_vp_L1_le_sqrt_Ev hω hs hmH hMH hHp_b hu₂ q
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hcψ := continuousOn_criticalMode hΩ hs
  have hI_pos : 0 < laminarDispersionIntegral Ω s := by linarith only [hI_lo]
  obtain ⟨_, hcQ₁, hcP₁⟩ := hu₁.continuousOn_slice_jet q
  obtain ⟨_, hcQ₂, hcP₂⟩ := hu₂.continuousOn_slice_jet q
  obtain ⟨hEvd_nn, hv1_sq, _, _, hvq_l1, hvp_l1⟩ :=
    diff_slice_Ev_bounds hω hs hmH hMH hHp_b hu₁ hu₂ q
  set A₁ := waveAmp Ω s u₁ q
  set A₂ := waveAmp Ω s u₂ q
  set Aqd := centerAmp Ω s (stripDerivQ u₂) q - centerAmp Ω s (stripDerivQ u₁) q
  set a₁ : ℝ → ℝ := fun p ↦ stripDerivQ u₁ q p
  set a₂ : ℝ → ℝ := fun p ↦ stripDerivQ u₂ q p
  set b₁ : ℝ → ℝ := fun p ↦ stripDerivP u₁ q p - laminarDerivProfile Ω s p
  set b₂ : ℝ → ℝ := fun p ↦ stripDerivP u₂ q p - laminarDerivProfile Ω s p
  set vp₁ : ℝ → ℝ := fun p ↦ b₁ p - A₁ * ((laminarDerivProfile Ω s p) ^ 3 /
    laminarDispersionIntegral Ω s)
  set vp₂ : ℝ → ℝ := fun p ↦ b₂ p - A₂ * ((laminarDerivProfile Ω s p) ^ 3 /
    laminarDispersionIntegral Ω s)
  set vq : ℝ → ℝ := fun p ↦ (a₂ p - a₁ p) - Aqd * criticalMode Ω s p
  set vp : ℝ → ℝ := fun p ↦ (stripDerivP u₂ q p - stripDerivP u₁ q p) -
    Ad * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)
  have hsm₁ := slice_small_ab_bounds (Ω := Ω) (s := s) (q := q) hsmall₁
  have hsm₂ := slice_small_ab_bounds (Ω := Ω) (s := s) (q := q) hsmall₂
  have hHrat : ∀ p ∈ Icc (0 : ℝ) 1,
      (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s ≤ 2 * MH ^ 3 := fun p hp ↦ by
    have hH_pos : 0 < laminarDerivProfile Ω s p := hmH.trans_le (hHp_b p hp).1
    have hnum := pow_le_pow_left₀ hH_pos.le (hHp_b p hp).2 3
    have hdiv := div_le_div₀ (by positivity) hnum (by norm_num : (0 : ℝ) < 1 / 2) hI_lo
    linarith only [hdiv, show MH ^ 3 / (1 / 2 : ℝ) = 2 * MH ^ 3 by ring]
  have hhp₁_b := slice_hp_bounds hHp_b hε_half hsm₁
  have hhp₂_b := slice_hp_bounds hHp_b hε_half hsm₂
  have hvp_b : ∀ p ∈ Icc (0 : ℝ) 1, |vp₁ p| + |vp₂ p| ≤ 2 * Mvp * ε := fun p hp ↦ by
    have hH_pos : 0 < laminarDerivProfile Ω s p := hmH.trans_le (hHp_b p hp).1
    have h1 : |vp₁ p| ≤ Mvp * ε := by
      have htri := abs_sub (b₁ p)
        (A₁ * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s))
      rw [abs_mul, abs_of_pos (div_pos (pow_pos hH_pos 3) hI_pos)] at htri
      have hm := mul_le_mul hA₁_C0 (hHrat p hp) (by positivity) (by positivity)
      dsimp only [vp₁, Mvp]; linarith only [htri, (hsm₁ p hp).2, hm]
    have h2 : |vp₂ p| ≤ Mvp * ε := by
      have htri := abs_sub (b₂ p)
        (A₂ * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s))
      rw [abs_mul, abs_of_pos (div_pos (pow_pos hH_pos 3) hI_pos)] at htri
      have hm := mul_le_mul hA₂_C0 (hHrat p hp) (by positivity) (by positivity)
      dsimp only [vp₂, Mvp]; linarith only [htri, (hsm₂ p hp).2, hm]
    linarith only [h1, h2]
  have htop : |μ * (transversePart Ω s (fun x p ↦ u₂ x p - laminarHeightProfile Ω s p) q 1 -
      transversePart Ω s (fun x p ↦ u₁ x p - laminarHeightProfile Ω s p) q 1)| ≤
      Real.sqrt (MH ^ 3) * (μ * Real.sqrt Evd) := by
    have hdiff_v : transversePart Ω s (fun x p ↦ u₂ x p - laminarHeightProfile Ω s p) q 1 -
        transversePart Ω s (fun x p ↦ u₁ x p - laminarHeightProfile Ω s p) q 1 =
        (u₂ q 1 - u₁ q 1) - Ad * criticalMode Ω s 1 := by
      simp only [transversePart_apply, ← waveAmp_apply]; dsimp only [Ad]; ring
    rw [hdiff_v, abs_mul, abs_of_pos hμ_pos]
    have hv1 : |(u₂ q 1 - u₁ q 1) - Ad * criticalMode Ω s 1| ≤
        Real.sqrt (MH ^ 3) * Real.sqrt Evd := by
      have hsq : |((u₂ q 1 - u₁ q 1) - Ad * criticalMode Ω s 1)| =
          Real.sqrt (((u₂ q 1 - u₁ q 1) - Ad * criticalMode Ω s 1) ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
      rw [hsq]
      exact (Real.sqrt_le_sqrt hv1_sq).trans_eq (Real.sqrt_mul (pow_nonneg hMH_pos.le 3) Evd)
    have hmul := mul_le_mul_of_nonneg_left hv1 hμ_pos.le
    linarith only [hmul]
  -- Continuity of the integrands appearing in waveMomError
  have hcb₁ : ContinuousOn b₁ (Icc (0 : ℝ) 1) := hcP₁.sub hcHp
  have hcb₂ : ContinuousOn b₂ (Icc (0 : ℝ) 1) := hcP₂.sub hcHp
  have hcvp₂ : ContinuousOn vp₂ (Icc (0 : ℝ) 1) :=
    hcb₂.sub (continuousOn_const.mul ((hcHp.pow 3).div_const _))
  have hcvq : ContinuousOn vq (Icc (0 : ℝ) 1) :=
    (hcQ₂.sub hcQ₁).sub (continuousOn_const.mul hcψ)
  have hcvp : ContinuousOn vp (Icc (0 : ℝ) 1) :=
    (hcP₂.sub hcP₁).sub (continuousOn_const.mul ((hcHp.pow 3).div_const _))
  have hHp_ne : ∀ p ∈ Icc (0 : ℝ) 1, laminarDerivProfile Ω s p ≠ 0 :=
    fun p hp ↦ (hmH.trans_le (hHp_b p hp).1).ne'
  have hcQ_cont : ∀ (u : ℝ → ℝ → ℝ), ContinuousOn (stripDerivQ u q) (Icc (0 : ℝ) 1) →
      ContinuousOn (stripDerivP u q) (Icc (0 : ℝ) 1) →
      (∀ p ∈ Icc (0 : ℝ) 1, stripDerivP u q p ≠ 0) →
      ContinuousOn (fun p ↦ (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s *
        (djQuadFlux Ω s p (stripDerivQ u q p) (stripDerivP u q p - laminarDerivProfile Ω s p) -
          (3 / 2 : ℝ) * waveAmp Ω s u q ^ 2 *
            ((laminarDerivProfile Ω s p) ^ 2 / (laminarDispersionIntegral Ω s) ^ 2)))
        (Icc (0 : ℝ) 1) := fun u hQ hP hPne ↦
    ((hcHp.pow 3).div_const _).mul
      ((continuousOn_djQuadFlux_slice hcHp hHp_ne hQ hP hPne).sub
        (continuousOn_const.mul ((hcHp.pow 2).div_const _)))
  have hc1 := hcQ_cont u₁ hcQ₁ hcP₁ fun p hp ↦ by
    have := (hhp₁_b p hp).1; linarith only [hmH, this]
  have hc2 := hcQ_cont u₂ hcQ₂ hcP₂ fun p hp ↦ by
    have := (hhp₂_b p hp).1; linarith only [hmH, this]
  set F : ℝ → ℝ := fun p ↦
    (2 / mH ^ 2) * (|Aqd| * (|a₁ p| + |a₂ p|) + 2 * ε * |vq p|) +
    (8 * (2 * MH + mH) / mH ^ 4) * (2 * MH ^ 3 * |Ad| * |a₁ p| + ε * |vp p|) +
    (6 / mH) * (|Ad| * |vp₂ p| + |A₁| * |vp p|) +
    (3 * Mvp / mH ^ 4) * (ε * |vp p|) +
    c3 * (2 * MH ^ 3 * |Ad| * (b₁ p ^ 2 + b₂ p ^ 2) + 2 * ε * |vp p|)
  have hcF : ContinuousOn F (Icc (0 : ℝ) 1) :=
    ((((continuousOn_const.mul ((continuousOn_const.mul (hcQ₁.abs.add hcQ₂.abs)).add
          (continuousOn_const.mul hcvq.abs))).add
        (continuousOn_const.mul ((continuousOn_const.mul hcQ₁.abs).add
          (continuousOn_const.mul hcvp.abs)))).add
      (continuousOn_const.mul ((continuousOn_const.mul hcvp₂.abs).add
        (continuousOn_const.mul hcvp.abs)))).add
      (continuousOn_const.mul (continuousOn_const.mul hcvp.abs))).add
    (continuousOn_const.mul ((continuousOn_const.mul ((hcb₁.pow 2).add (hcb₂.pow 2))).add
      (continuousOn_const.mul hcvp.abs)))
  have hpt : ∀ p ∈ Icc (0 : ℝ) 1,
      |(laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s *
          (djQuadFlux Ω s p (a₂ p) (b₂ p) - (3 / 2 : ℝ) * A₂ ^ 2 *
            ((laminarDerivProfile Ω s p) ^ 2 / (laminarDispersionIntegral Ω s) ^ 2)) -
        (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s *
          (djQuadFlux Ω s p (a₁ p) (b₁ p) - (3 / 2 : ℝ) * A₁ ^ 2 *
            ((laminarDerivProfile Ω s p) ^ 2 / (laminarDispersionIntegral Ω s) ^ 2))| ≤
        2 * MH ^ 3 * F p := fun p hp ↦ by
    have hH_pos : 0 < laminarDerivProfile Ω s p := hmH.trans_le (hHp_b p hp).1
    have hψ := criticalMode_mem_Icc hΩ hs hp
    have hdq := (diff_djQuadFlux_bounds (Ω := Ω) (s := s) (p := p) (a₁ := a₁ p) (a₂ := a₂ p)
      (b₁ := b₁ p) (b₂ := b₂ p) (A₁ := A₁) (A₂ := A₂) (vp₁ := vp₁ p) (vp₂ := vp₂ p)
      hmH hMH hI_lo (hHp_b p hp).1 (hHp_b p hp).2
      ((hsm₁ p hp).2.trans hε_le1) ((hsm₂ p hp).2.trans hε_le1)
      (hhp₁_b p hp).1 (hhp₂_b p hp).1 (hhp₁_b p hp).2 (hhp₂_b p hp).2 rfl rfl).2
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
      rw [abs_mul, abs_of_pos (div_pos (pow_pos hH_pos 3) hI_pos)] at h1
      have h2 := mul_le_mul_of_nonneg_left (hHrat p hp) (abs_nonneg Ad)
      linarith only [h1, h2]
    have hvp_eq : vp₂ p - vp₁ p = vp p := by dsimp only [vp₁, vp₂, vp, Ad]; ring
    have ha1_sq : a₁ p ^ 2 ≤ |a₁ p| := by
      rw [← sq_abs]; nlinarith only [(hsm₁ p hp).1, hε_le1, abs_nonneg (a₁ p)]
    have ha1_sq_eps : a₁ p ^ 2 ≤ ε := by
      rw [← sq_abs]; nlinarith only [(hsm₁ p hp).1, hε_le1, abs_nonneg (a₁ p)]
    have hb_sq_eps : b₁ p ^ 2 + b₂ p ^ 2 ≤ 2 * ε := by
      have h1 : b₁ p ^ 2 ≤ ε := by
        rw [← sq_abs]; nlinarith only [(hsm₁ p hp).2, hε_le1, abs_nonneg (b₁ p)]
      have h2 : b₂ p ^ 2 ≤ ε := by
        rw [← sq_abs]; nlinarith only [(hsm₂ p hp).2, hε_le1, abs_nonneg (b₂ p)]
      linarith only [h1, h2]
    have hT1 : (|a₁ p| + |a₂ p|) * |a₂ p - a₁ p| ≤ |Aqd| * (|a₁ p| + |a₂ p|) + 2 * ε * |vq p| := by
      have h1 := mul_le_mul_of_nonneg_left had (show 0 ≤ |a₁ p| + |a₂ p| by positivity)
      have h2 := mul_le_mul_of_nonneg_right
        (show |a₁ p| + |a₂ p| ≤ 2 * ε by linarith only [(hsm₁ p hp).1, (hsm₂ p hp).1])
        (abs_nonneg (vq p))
      linarith only [h1, h2]
    have hT2 : a₁ p ^ 2 * |b₂ p - b₁ p| ≤ 2 * MH ^ 3 * |Ad| * |a₁ p| + ε * |vp p| := by
      have h1 := mul_le_mul_of_nonneg_left hbd (sq_nonneg (a₁ p))
      have h2 := mul_le_mul_of_nonneg_right ha1_sq (show 0 ≤ 2 * MH ^ 3 * |Ad| by positivity)
      have h3 := mul_le_mul_of_nonneg_right ha1_sq_eps (abs_nonneg (vp p))
      linarith only [h1, h2, h3]
    have hT4 : (3 / (2 * mH ^ 4)) * (|vp₁ p| + |vp₂ p|) * |vp p| ≤
        (3 * Mvp / mH ^ 4) * (ε * |vp p|) := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hvp_b p hp)
        (show 0 ≤ 3 / (2 * mH ^ 4) by positivity)) (abs_nonneg (vp p))
      have hr : (3 / (2 * mH ^ 4)) * (2 * Mvp * ε) * |vp p| =
          (3 * Mvp / mH ^ 4) * (ε * |vp p|) := by ring
      linarith only [h1, hr]
    have hT5 : (b₁ p ^ 2 + b₂ p ^ 2) * |b₂ p - b₁ p| ≤
        2 * MH ^ 3 * |Ad| * (b₁ p ^ 2 + b₂ p ^ 2) + 2 * ε * |vp p| := by
      have h1 := mul_le_mul_of_nonneg_left hbd (show 0 ≤ b₁ p ^ 2 + b₂ p ^ 2 by positivity)
      have h2 := mul_le_mul_of_nonneg_right hb_sq_eps (abs_nonneg (vp p))
      linarith only [h1, h2]
    have hinner : |(djQuadFlux Ω s p (a₂ p) (b₂ p) - (3 / 2 : ℝ) * A₂ ^ 2 *
          ((laminarDerivProfile Ω s p) ^ 2 / (laminarDispersionIntegral Ω s) ^ 2)) -
        (djQuadFlux Ω s p (a₁ p) (b₁ p) - (3 / 2 : ℝ) * A₁ ^ 2 *
          ((laminarDerivProfile Ω s p) ^ 2 / (laminarDispersionIntegral Ω s) ^ 2))| ≤ F p := by
      rw [hvp_eq] at hdq
      have hm1 := mul_le_mul_of_nonneg_left hT1 (show 0 ≤ 2 / mH ^ 2 by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hT2 (show 0 ≤ 8 * (2 * MH + mH) / mH ^ 4 by positivity)
      have hm5 := mul_le_mul_of_nonneg_left hT5 (show 0 ≤ c3 by positivity)
      dsimp only [F, Ad, c3] at *
      linarith only [hdq, hm1, hm2, hT4, hm5]
    rw [← mul_sub, abs_mul, abs_of_pos (div_pos (pow_pos hH_pos 3) hI_pos)]
    exact mul_le_mul (hHrat p hp) hinner (abs_nonneg _) (by positivity)
  set I_ep : ℝ := ∫ p in (0 : ℝ)..1,
    ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s *
        (djQuadFlux Ω s p (a₂ p) (b₂ p) - (3 / 2 : ℝ) * A₂ ^ 2 *
          ((laminarDerivProfile Ω s p) ^ 2 / (laminarDispersionIntegral Ω s) ^ 2)) -
      (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s *
        (djQuadFlux Ω s p (a₁ p) (b₁ p) - (3 / 2 : ℝ) * A₁ ^ 2 *
          ((laminarDerivProfile Ω s p) ^ 2 / (laminarDispersionIntegral Ω s) ^ 2)))
  have hint : |I_ep| ≤ 2 * MH ^ 3 * ∫ p in (0 : ℝ)..1, F p := by
    rw [← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.abs_integral_le_integral_abs (μ := volume) zero_le_one).trans
      (integral_mono_on zero_le_one ((hc2.sub hc1).abs.intervalIntegrable_of_Icc zero_le_one)
        ((continuousOn_const.mul hcF).intervalIntegrable_of_Icc zero_le_one) hpt)
  have hEP_tri : |EPd| ≤ Real.sqrt (MH ^ 3) * (μ * Real.sqrt Evd) +
      2 * MH ^ 3 * ∫ p in (0 : ℝ)..1, F p := by
    have hEP_eq : EPd =
        μ * (transversePart Ω s (fun x p ↦ u₂ x p - laminarHeightProfile Ω s p) q 1 -
          transversePart Ω s (fun x p ↦ u₁ x p - laminarHeightProfile Ω s p) q 1) - I_ep := by
      dsimp only [EPd, μ, A₁, A₂, a₁, a₂, b₁, b₂, I_ep]
      rw [waveMomError_apply, waveMomError_apply,
        integral_sub (hc2.intervalIntegrable_of_Icc zero_le_one)
          (hc1.intervalIntegrable_of_Icc zero_le_one)]
      ring
    rw [hEP_eq]
    have htri := abs_sub
      (μ * (transversePart Ω s (fun x p ↦ u₂ x p - laminarHeightProfile Ω s p) q 1 -
        transversePart Ω s (fun x p ↦ u₁ x p - laminarHeightProfile Ω s p) q 1)) I_ep
    linarith only [htri, htop, hint]
  -- Evaluate ∫ F and bound each of the 5 pieces
  have ia₁ := hcQ₁.abs.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have ia₂ := hcQ₂.abs.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have ivq := hcvq.abs.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have ivp := hcvp.abs.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have ivp₂ := hcvp₂.abs.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have ib₁ := intervalIntegrable_sq_Icc hcb₁
  have ib₂ := intervalIntegrable_sq_Icc hcb₂
  have hF_eval : (∫ p in (0 : ℝ)..1, F p) =
      (2 / mH ^ 2) * (|Aqd| * ((∫ p in (0 : ℝ)..1, |a₁ p|) + (∫ p in (0 : ℝ)..1, |a₂ p|)) +
        2 * ε * (∫ p in (0 : ℝ)..1, |vq p|)) +
      (8 * (2 * MH + mH) / mH ^ 4) * (2 * MH ^ 3 * |Ad| * (∫ p in (0 : ℝ)..1, |a₁ p|) +
        ε * (∫ p in (0 : ℝ)..1, |vp p|)) +
      (6 / mH) * (|Ad| * (∫ p in (0 : ℝ)..1, |vp₂ p|) + |A₁| * (∫ p in (0 : ℝ)..1, |vp p|)) +
      (3 * Mvp / mH ^ 4) * (ε * (∫ p in (0 : ℝ)..1, |vp p|)) +
      c3 * (2 * MH ^ 3 * |Ad| * ((∫ p in (0 : ℝ)..1, b₁ p ^ 2) + (∫ p in (0 : ℝ)..1, b₂ p ^ 2)) +
        2 * ε * (∫ p in (0 : ℝ)..1, |vp p|)) := by
    dsimp only [F]
    have i1 := (((ia₁.add ia₂).const_mul |Aqd|).add (ivq.const_mul (2 * ε))).const_mul (2 / mH ^ 2)
    have i2 := ((ia₁.const_mul (2 * MH ^ 3 * |Ad|)).add (ivp.const_mul ε)).const_mul
      (8 * (2 * MH + mH) / mH ^ 4)
    have i3 := ((ivp₂.const_mul |Ad|).add (ivp.const_mul |A₁|)).const_mul (6 / mH)
    have i4 := (ivp.const_mul ε).const_mul (3 * Mvp / mH ^ 4)
    have i5 := (((ib₁.add ib₂).const_mul (2 * MH ^ 3 * |Ad|)).add
      (ivp.const_mul (2 * ε))).const_mul c3
    rw [integral_add (((i1.add i2).add i3).add i4) i5,
      integral_add ((i1.add i2).add i3) i4,
      integral_add (i1.add i2) i3, integral_add i1 i2]
    simp only [intervalIntegral.integral_const_mul]
    rw [integral_add ((ia₁.add ia₂).const_mul |Aqd|) (ivq.const_mul (2 * ε)),
      integral_add (ia₁.const_mul (2 * MH ^ 3 * |Ad|)) (ivp.const_mul ε),
      integral_add (ivp₂.const_mul |Ad|) (ivp.const_mul |A₁|),
      integral_add ((ib₁.add ib₂).const_mul (2 * MH ^ 3 * |Ad|)) (ivp.const_mul (2 * ε))]
    simp only [intervalIntegral.integral_const_mul]
    rw [integral_add ia₁ ia₂, integral_add ib₁ ib₂]
  have hIa₁_le1 := interval_abs_le_one hcQ₁ hε_le1 fun p hp ↦ (hsm₁ p hp).1
  have hIa₂_le1 := interval_abs_le_one hcQ₂ hε_le1 fun p hp ↦ (hsm₂ p hp).1
  have hF_le : 2 * MH ^ 3 * (∫ p in (0 : ℝ)..1, F p) ≤
      k_AP * ((μ * Real.sqrt μ + Real.sqrt Ev₁ + Real.sqrt Ev₂) * (|Ad| + |Pd|)) +
        (k_Ev - Real.sqrt (MH ^ 3)) * ((μ + ε) * Real.sqrt Evd) := by
    rw [hF_eval]
    exact diff_slice_EP_alg hmH hMH hμMax hC₀ hBA hCa hCb' hCAq hμ_pos hμ_le hε₀ hε_le1 hA₁_orb
      hEv₁_nn hEv₂_nn hEv₁_C0 hEv₂_C0
      (integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _)
      (integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _)
      (integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _)
      hIa₁_le1 hIa₂_le1 ha₁_l1 ha₂_l1 hb₁_l2 hb₂_l2 hvq_l1 hvp_l1 hvp₂_l1 hAqd_le
  set S_ev := μ * Real.sqrt μ + Real.sqrt Ev₁ + Real.sqrt Ev₂
  have hS_nn : 0 ≤ S_ev := by positivity
  have hμ_le' : Real.sqrt (MH ^ 3) * (μ * Real.sqrt Evd) ≤
      Real.sqrt (MH ^ 3) * ((μ + ε) * Real.sqrt Evd) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith only [hε₀]) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  have hkAP_nn : 0 ≤ k_AP := by dsimp only [k_AP, diffEPK_AP]; positivity
  have hkEv_nn : 0 ≤ k_Ev := by dsimp only [k_Ev, diffEPK_Ev]; positivity
  have hfin1 := mul_le_mul_of_nonneg_right (by linarith only [hkEv_nn] : k_AP ≤ k_AP + k_Ev)
    (show 0 ≤ S_ev * (|Ad| + |Pd|) by positivity)
  have hfin2 := mul_le_mul_of_nonneg_right (by linarith only [hkAP_nn] : k_Ev ≤ k_AP + k_Ev)
    (show 0 ≤ (μ + ε) * Real.sqrt Evd by positivity)
  linarith only [hEP_tri, hF_le, hμ_le', hfin1, hfin2]

private noncomputable def diffRK_AP (mH MH μMax Ca Cb' C_Aq : ℝ) : ℝ :=
  let M₁ : ℝ := max μMax 1
  let c3 : ℝ := (8 / mH ^ 8) * (8 * MH ^ 3 + 14 * MH ^ 2 + 16 * MH + 6)
  let cQ : ℝ := max (2 / mH ^ 2)
    (max (8 * (2 * MH + mH) / mH ^ 4) (3 / (2 * mH ^ 4) + 2 * c3))
  (16 / mH ^ 4) * (3 * C_Aq ^ 2 * (Cb' + 2 * M₁)) +
    (256 * MH ^ 6 / mH ^ 4) * (Ca * M₁) +
    2 * cQ ^ 2 * (12 * C_Aq ^ 2 * ((2 * Ca + 4) * M₁) +
      24 * MH ^ 6 * (Ca * M₁ + 2 * Cb'))

private noncomputable def diffRK_Ev (mH MH C_Aq : ℝ) : ℝ :=
  let c3 : ℝ := (8 / mH ^ 8) * (8 * MH ^ 3 + 14 * MH ^ 2 + 16 * MH + 6)
  let cQ : ℝ := max (2 / mH ^ 2)
    (max (8 * (2 * MH + mH) / mH ^ 4) (3 / (2 * mH ^ 4) + 2 * c3))
  (16 / mH ^ 4) * (3 * C_Aq ^ 2 + MH) + (64 * MH ^ 3 / mH ^ 4) +
    2 * cQ ^ 2 * (24 * C_Aq ^ 2 + 8 * MH + 18 * MH ^ 3)

/-- Private scalar algebra helper bounding the integrated majorant in `diff_slice_Rsq_bound`. -/
private lemma diff_slice_Rsq_alg {mH MH μMax Ca Cb' C_Aq μ ε Ad Pd Aqd Ev₁ Ev₂ Evd
    Ia₁ Ia₂ Ib₁ Ib₂ Ivq Ivp : ℝ}
    (hmH : 0 < mH) (hMH : mH ≤ MH) (hμMax : 0 < μMax) (hCa : 0 < Ca) (hCb' : 0 < Cb')
    (hμ_pos : 0 < μ) (hμ_le : μ ≤ μMax)
    (hEv₁_nn : 0 ≤ Ev₁) (hEv₂_nn : 0 ≤ Ev₂) (hEvd_nn : 0 ≤ Evd)
    (hIa₁_nn : 0 ≤ Ia₁) (hIa₂_nn : 0 ≤ Ia₂) (hIb₂_nn : 0 ≤ Ib₂)
    (hIa₁_le1 : Ia₁ ≤ 1) (hIa₂_le1 : Ia₂ ≤ 1) (hIb₂_le1 : Ib₂ ≤ 1)
    (ha₁_l2 : Ia₁ ≤ Ca * (μ ^ 3 + Ev₁)) (ha₂_l2 : Ia₂ ≤ Ca * (μ ^ 3 + Ev₂))
    (hb₁_l2 : Ib₁ ≤ Cb' * (μ ^ 2 + Ev₁)) (hb₂_l2 : Ib₂ ≤ Cb' * (μ ^ 2 + Ev₂))
    (hvq_l2 : Ivq ≤ MH * Evd) (hvp_l2 : Ivp ≤ MH ^ 3 * Evd)
    (hAqd_le : |Aqd| ≤ C_Aq * (|Pd| + (μ * Real.sqrt μ + Real.sqrt Ev₁) * |Ad| +
      ε * Real.sqrt Evd)) :
    let c3 : ℝ := (8 / mH ^ 8) * (8 * MH ^ 3 + 14 * MH ^ 2 + 16 * MH + 6)
    let cQ : ℝ := max (2 / mH ^ 2)
      (max (8 * (2 * MH + mH) / mH ^ 4) (3 / (2 * mH ^ 4) + 2 * c3))
    (16 / mH ^ 4) * (Aqd ^ 2 * Ib₂ + ε ^ 2 * Ivq) +
      (32 / mH ^ 4) * (8 * MH ^ 6 * Ad ^ 2 * Ia₁ + 2 * ε ^ 2 * Ivp) +
      2 * cQ ^ 2 * (4 * Aqd ^ 2 * (Ia₁ + Ia₂) + 8 * ε ^ 2 * Ivq +
        24 * MH ^ 6 * Ad ^ 2 * (Ia₁ + Ib₁ + Ib₂) + 18 * ε ^ 2 * Ivp) ≤
      diffRK_AP mH MH μMax Ca Cb' C_Aq * ((μ ^ 2 + Ev₁ + Ev₂) * (Ad ^ 2 + Pd ^ 2)) +
        diffRK_Ev mH MH C_Aq * (ε ^ 2 * Evd) := by
  intro c3 cQ
  have hMH_pos : 0 < MH := hmH.trans_le hMH
  set M₁ : ℝ := max μMax 1
  have hM1_ge1 : 1 ≤ M₁ := le_max_right _ _
  have hM1_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one hM1_ge1
  have hμ_le_M1 : μ ≤ M₁ := hμ_le.trans (le_max_left _ _)
  set W := μ ^ 2 + Ev₁ + Ev₂
  have hW_nn : 0 ≤ W := by positivity
  have hμ3_le : μ ^ 3 ≤ M₁ * μ ^ 2 := by nlinarith only [hμ_pos, hμ_le_M1]
  have hEv1_M1 : Ev₁ ≤ M₁ * Ev₁ := le_mul_of_one_le_left hEv₁_nn hM1_ge1
  have hEv2_M1 : Ev₂ ≤ M₁ * Ev₂ := le_mul_of_one_le_left hEv₂_nn hM1_ge1
  have hM1Ev1_nn : 0 ≤ M₁ * Ev₁ := mul_nonneg hM1_pos.le hEv₁_nn
  have hM1Ev2_nn : 0 ≤ M₁ * Ev₂ := mul_nonneg hM1_pos.le hEv₂_nn
  have hAqd2 : Aqd ^ 2 ≤ 3 * C_Aq ^ 2 * (Pd ^ 2 + 2 * M₁ * W * Ad ^ 2 + ε ^ 2 * Evd) := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hAqd_le 2
    rw [sq_abs, mul_pow] at h1
    set x := |Pd|
    set y := (μ * Real.sqrt μ + Real.sqrt Ev₁) * |Ad|
    set z := ε * Real.sqrt Evd
    have h3 : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
      have h0 : 0 ≤ (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 := by positivity
      linarith only [h0]
    have hx2 : x ^ 2 = Pd ^ 2 := sq_abs Pd
    have hz2 : z ^ 2 = ε ^ 2 * Evd := by dsimp only [z]; rw [mul_pow, Real.sq_sqrt hEvd_nn]
    have hy2 : y ^ 2 ≤ 2 * M₁ * W * Ad ^ 2 := by
      dsimp only [y]; rw [mul_pow, sq_abs]
      have h0 : 0 ≤ (μ * Real.sqrt μ - Real.sqrt Ev₁) ^ 2 := sq_nonneg _
      have hsq : (μ * Real.sqrt μ) ^ 2 = μ ^ 3 := by
        calc (μ * Real.sqrt μ) ^ 2 = μ ^ 2 * Real.sqrt μ ^ 2 := by ring
          _ = μ ^ 2 * μ := by rw [Real.sq_sqrt hμ_pos.le]
          _ = μ ^ 3 := by ring
      have hsub : (μ * Real.sqrt μ + Real.sqrt Ev₁) ^ 2 ≤ 2 * M₁ * W := by
        dsimp only [W]
        linarith only [h0, hsq, Real.sq_sqrt hEv₁_nn, hμ3_le, hEv1_M1, hM1Ev2_nn]
      exact mul_le_mul_of_nonneg_right hsub (sq_nonneg Ad)
    have hsum := mul_le_mul_of_nonneg_left (show (x + y + z) ^ 2 ≤
        3 * (Pd ^ 2 + 2 * M₁ * W * Ad ^ 2 + ε ^ 2 * Evd) by
        linarith only [h3, hx2, hy2, hz2])
      (sq_nonneg C_Aq)
    linarith only [h1, hsum]
  have ha12_le2 : Ia₁ + Ia₂ ≤ 2 := by linarith only [hIa₁_le1, hIa₂_le1]
  have hb2_W : Ib₂ ≤ Cb' * W :=
    hb₂_l2.trans (mul_le_mul_of_nonneg_left (by dsimp only [W]; linarith only [hEv₁_nn]) hCb'.le)
  have hb1_W : Ib₁ ≤ Cb' * W :=
    hb₁_l2.trans (mul_le_mul_of_nonneg_left (by dsimp only [W]; linarith only [hEv₂_nn]) hCb'.le)
  have hμ3Ev1 : μ ^ 3 + Ev₁ ≤ M₁ * W := by
    dsimp only [W]; linarith only [hμ3_le, hEv1_M1, hM1Ev2_nn]
  have hμ3Ev2 : μ ^ 3 + Ev₂ ≤ M₁ * W := by
    dsimp only [W]; linarith only [hμ3_le, hEv2_M1, hM1Ev1_nn]
  have ha1_W : Ia₁ ≤ Ca * M₁ * W :=
    ha₁_l2.trans (by nlinarith only [hCa, hμ3Ev1])
  have ha2_W : Ia₂ ≤ Ca * M₁ * W :=
    ha₂_l2.trans (by nlinarith only [hCa, hμ3Ev2])
  have hAq_b2 : Aqd ^ 2 * Ib₂ ≤
      3 * C_Aq ^ 2 * (Cb' + 2 * M₁) * (W * (Ad ^ 2 + Pd ^ 2)) + 3 * C_Aq ^ 2 * (ε ^ 2 * Evd) := by
    have h1 := mul_le_mul_of_nonneg_right hAqd2 hIb₂_nn
    have h2 := mul_le_mul_of_nonneg_left hb2_W (show 0 ≤ 3 * C_Aq ^ 2 * Pd ^ 2 by positivity)
    have h3 := mul_le_mul_of_nonneg_left hIb₂_le1
      (show 0 ≤ 3 * C_Aq ^ 2 * (2 * M₁ * W * Ad ^ 2 + ε ^ 2 * Evd) by positivity)
    have hPd_le : 3 * C_Aq ^ 2 * Cb' * (W * Pd ^ 2) ≤
        3 * C_Aq ^ 2 * Cb' * (W * (Ad ^ 2 + Pd ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg Ad]) hW_nn)
        (by positivity)
    have hAd_le : 6 * C_Aq ^ 2 * M₁ * (W * Ad ^ 2) ≤
        6 * C_Aq ^ 2 * M₁ * (W * (Ad ^ 2 + Pd ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg Pd]) hW_nn)
        (by positivity)
    linarith only [h1, h2, h3, hPd_le, hAd_le]
  have hAq_a12 : Aqd ^ 2 * (Ia₁ + Ia₂) ≤
      3 * C_Aq ^ 2 * ((2 * Ca + 4) * M₁) * (W * (Ad ^ 2 + Pd ^ 2)) +
        6 * C_Aq ^ 2 * (ε ^ 2 * Evd) := by
    have h1 := mul_le_mul_of_nonneg_right hAqd2 (add_nonneg hIa₁_nn hIa₂_nn)
    have h2 := mul_le_mul_of_nonneg_left (show Ia₁ + Ia₂ ≤ 2 * Ca * M₁ * W by
        linarith only [ha1_W, ha2_W])
      (show 0 ≤ 3 * C_Aq ^ 2 * Pd ^ 2 by positivity)
    have h3 := mul_le_mul_of_nonneg_left ha12_le2
      (show 0 ≤ 3 * C_Aq ^ 2 * (2 * M₁ * W * Ad ^ 2 + ε ^ 2 * Evd) by positivity)
    have hPd_le : 6 * C_Aq ^ 2 * (Ca * M₁) * (W * Pd ^ 2) ≤
        6 * C_Aq ^ 2 * (Ca * M₁) * (W * (Ad ^ 2 + Pd ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg Ad]) hW_nn)
        (by positivity)
    have hAd_le : 12 * C_Aq ^ 2 * M₁ * (W * Ad ^ 2) ≤
        12 * C_Aq ^ 2 * M₁ * (W * (Ad ^ 2 + Pd ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg Pd]) hW_nn)
        (by positivity)
    linarith only [h1, h2, h3, hPd_le, hAd_le]
  have hAd_a1 : 8 * MH ^ 6 * Ad ^ 2 * Ia₁ ≤
      8 * MH ^ 6 * (Ca * M₁) * (W * (Ad ^ 2 + Pd ^ 2)) := by
    have h1 := mul_le_mul_of_nonneg_left ha1_W (show 0 ≤ 8 * MH ^ 6 * Ad ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg Pd] : Ad ^ 2 ≤ Ad ^ 2 + Pd ^ 2) hW_nn)
      (show 0 ≤ 8 * MH ^ 6 * (Ca * M₁) by positivity)
    linarith only [h1, h2]
  have hAd_ab : 24 * MH ^ 6 * Ad ^ 2 * (Ia₁ + Ib₁ + Ib₂) ≤
      24 * MH ^ 6 * (Ca * M₁ + 2 * Cb') * (W * (Ad ^ 2 + Pd ^ 2)) := by
    have h1 := mul_le_mul_of_nonneg_left (show Ia₁ + Ib₁ + Ib₂ ≤ (Ca * M₁ + 2 * Cb') * W by
        linarith only [ha1_W, hb1_W, hb2_W])
      (show 0 ≤ 24 * MH ^ 6 * Ad ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg Pd] : Ad ^ 2 ≤ Ad ^ 2 + Pd ^ 2) hW_nn)
      (show 0 ≤ 24 * MH ^ 6 * (Ca * M₁ + 2 * Cb') by positivity)
    linarith only [h1, h2]
  have hvq_e : ε ^ 2 * Ivq ≤ MH * (ε ^ 2 * Evd) := by
    have h1 := mul_le_mul_of_nonneg_left hvq_l2 (sq_nonneg ε); linarith only [h1]
  have hvp_e : ε ^ 2 * Ivp ≤ MH ^ 3 * (ε ^ 2 * Evd) := by
    have h1 := mul_le_mul_of_nonneg_left hvp_l2 (sq_nonneg ε); linarith only [h1]
  have hT1 := mul_le_mul_of_nonneg_left (add_le_add hAq_b2 hvq_e)
    (show 0 ≤ 16 / mH ^ 4 by positivity)
  have hT2 := mul_le_mul_of_nonneg_left (show
      8 * MH ^ 6 * Ad ^ 2 * Ia₁ + 2 * ε ^ 2 * Ivp ≤
        8 * MH ^ 6 * (Ca * M₁) * (W * (Ad ^ 2 + Pd ^ 2)) + 2 * MH ^ 3 * (ε ^ 2 * Evd) by
      linarith only [hAd_a1, hvp_e])
    (show 0 ≤ 32 / mH ^ 4 by positivity)
  have hT3 := mul_le_mul_of_nonneg_left (show
      4 * Aqd ^ 2 * (Ia₁ + Ia₂) + 8 * ε ^ 2 * Ivq +
        24 * MH ^ 6 * Ad ^ 2 * (Ia₁ + Ib₁ + Ib₂) + 18 * ε ^ 2 * Ivp ≤
      (12 * C_Aq ^ 2 * ((2 * Ca + 4) * M₁) + 24 * MH ^ 6 * (Ca * M₁ + 2 * Cb')) *
          (W * (Ad ^ 2 + Pd ^ 2)) +
        (24 * C_Aq ^ 2 + 8 * MH + 18 * MH ^ 3) * (ε ^ 2 * Evd) by
      linarith only [hAq_a12, hvq_e, hAd_ab, hvp_e])
    (show 0 ≤ 2 * cQ ^ 2 by positivity)
  have hr2 : (32 / mH ^ 4) * (8 * MH ^ 6 * (Ca * M₁) * (W * (Ad ^ 2 + Pd ^ 2)) +
        2 * MH ^ 3 * (ε ^ 2 * Evd)) =
      (256 * MH ^ 6 / mH ^ 4) * (Ca * M₁) * (W * (Ad ^ 2 + Pd ^ 2)) +
        (64 * MH ^ 3 / mH ^ 4) * (ε ^ 2 * Evd) := by ring
  dsimp only [diffRK_AP, diffRK_Ev, M₁, W] at *; linarith only [hT1, hT2, hT3, hr2]

private lemma diff_aq_sq_pt {a₁ a₂ Aqd ψ vq : ℝ}
    (hψ_lo : 0 ≤ ψ) (hψ_hi : ψ ≤ 1) (hvq_eq : a₂ - a₁ = Aqd * ψ + vq) :
    (a₂ - a₁) ^ 2 ≤ 2 * Aqd ^ 2 + 2 * vq ^ 2 := by
  have hψ2 : ψ ^ 2 ≤ 1 := (pow_le_pow_left₀ hψ_lo hψ_hi 2).trans_eq (one_pow 2)
  have h0 : 0 ≤ (Aqd * ψ - vq) ^ 2 := sq_nonneg _
  have hm := mul_le_mul_of_nonneg_left hψ2 (sq_nonneg Aqd)
  rw [hvq_eq]; nlinarith only [h0, hm]

private lemma diff_bd_sq_pt {MH I Hp b₁ b₂ Ad vp : ℝ}
    (hI_lo : (1 / 2 : ℝ) ≤ I) (hHp_pos : 0 < Hp) (hHp_hi : Hp ≤ MH)
    (hvp_eq : b₂ - b₁ = Ad * (Hp ^ 3 / I) + vp) :
    (b₂ - b₁) ^ 2 ≤ 8 * MH ^ 6 * Ad ^ 2 + 2 * vp ^ 2 := by
  have hMH_pos : 0 < MH := hHp_pos.trans_le hHp_hi
  have hrat : Hp ^ 3 / I ≤ 2 * MH ^ 3 := by
    have hnum := pow_le_pow_left₀ hHp_pos.le hHp_hi 3
    have hdiv := div_le_div₀ (by positivity) hnum (by norm_num : (0 : ℝ) < 1 / 2) hI_lo
    linarith only [hdiv, show MH ^ 3 / (1 / 2 : ℝ) = 2 * MH ^ 3 by ring]
  have hrat2 : (Hp ^ 3 / I) ^ 2 ≤ 4 * MH ^ 6 := by
    have h1 := pow_le_pow_left₀ (by positivity) hrat 2
    linarith only [h1, show (2 * MH ^ 3) ^ 2 = 4 * MH ^ 6 by ring]
  have h0 : 0 ≤ (Ad * (Hp ^ 3 / I) - vp) ^ 2 := sq_nonneg _
  have hm := mul_le_mul_of_nonneg_left hrat2 (sq_nonneg Ad)
  rw [hvp_eq]; nlinarith only [h0, hm]

/-- Private helper: pointwise squared bound for $R_{1,d}(q, p)^2$. -/
private lemma diff_slice_R1_sq_pt {mH MH I Hp Hp₁ Hp₂ ψ a₁ a₂ b₁ b₂ Aqd Ad vq vp ε : ℝ}
    (hmH : 0 < mH) (hI_lo : (1 / 2 : ℝ) ≤ I)
    (hHp_lo : mH ≤ Hp) (hHp_hi : Hp ≤ MH) (hHp₁_lo : mH / 2 ≤ Hp₁) (hHp₂_lo : mH / 2 ≤ Hp₂)
    (hHp₁_eq : Hp + b₁ = Hp₁) (hHp₂_eq : Hp + b₂ = Hp₂)
    (hψ_lo : 0 ≤ ψ) (hψ_hi : ψ ≤ 1) (ha₁_le : |a₁| ≤ ε) (hb₂_le : |b₂| ≤ ε)
    (hvq_eq : a₂ - a₁ = Aqd * ψ + vq) (hvp_eq : b₂ - b₁ = Ad * (Hp ^ 3 / I) + vp) :
    (a₁ * b₁ / (Hp * Hp₁) - a₂ * b₂ / (Hp * Hp₂)) ^ 2 ≤
      (16 / mH ^ 4) * (Aqd ^ 2 * b₂ ^ 2 + ε ^ 2 * vq ^ 2) +
      (32 / mH ^ 4) * (8 * MH ^ 6 * Ad ^ 2 * a₁ ^ 2 + 2 * ε ^ 2 * vp ^ 2) := by
  have hHp_pos : 0 < Hp := hmH.trans_le hHp_lo
  have hHp₁_pos : 0 < Hp₁ := by linarith only [hmH, hHp₁_lo]
  have hHp₂_pos : 0 < Hp₂ := by linarith only [hmH, hHp₂_lo]
  have had2 := diff_aq_sq_pt hψ_lo hψ_hi hvq_eq
  have hbd2 := diff_bd_sq_pt hI_lo hHp_pos hHp_hi hvp_eq
  have ha₁2_le : a₁ ^ 2 ≤ ε ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha₁_le 2
  have hb₂2_le : b₂ ^ 2 ≤ ε ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb₂_le 2
  have hid := diff_R1_identity (a₁ := a₁) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂)
    hHp_pos.ne' (by rw [hHp₁_eq]; exact hHp₁_pos.ne') (by rw [hHp₂_eq]; exact hHp₂_pos.ne')
  rw [hHp₁_eq, hHp₂_eq] at hid
  have hR1_eq : a₁ * b₁ / (Hp * Hp₁) - a₂ * b₂ / (Hp * Hp₂) =
      -((a₂ - a₁) * b₂ / (Hp * Hp₂) + a₁ * (b₂ - b₁) / (Hp₁ * Hp₂)) := by linarith only [hid]
  have ht1 : ((a₂ - a₁) * b₂ / (Hp * Hp₂)) ^ 2 ≤ (4 / mH ^ 4) * ((a₂ - a₁) ^ 2 * b₂ ^ 2) := by
    have hden : mH ^ 4 / 4 ≤ (Hp * Hp₂) ^ 2 := by
      have h1 : mH ^ 2 / 2 ≤ Hp * Hp₂ := by
        have := mul_le_mul hHp_lo hHp₂_lo (by positivity) hHp_pos.le
        linarith only [this, show mH * (mH / 2) = mH ^ 2 / 2 by ring]
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      linarith only [h2, show (mH ^ 2 / 2) ^ 2 = mH ^ 4 / 4 by ring]
    rw [div_pow, mul_pow]
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ (a₂ - a₁) ^ 2 * b₂ ^ 2)
      (show 0 < mH ^ 4 / 4 by positivity) hden
    have hr : (a₂ - a₁) ^ 2 * b₂ ^ 2 / (mH ^ 4 / 4) =
        (4 / mH ^ 4) * ((a₂ - a₁) ^ 2 * b₂ ^ 2) := by field_simp [hmH.ne']
    linarith only [hdiv, hr]
  have ht2 : (a₁ * (b₂ - b₁) / (Hp₁ * Hp₂)) ^ 2 ≤ (16 / mH ^ 4) * (a₁ ^ 2 * (b₂ - b₁) ^ 2) := by
    have hden : mH ^ 4 / 16 ≤ (Hp₁ * Hp₂) ^ 2 := by
      have h1 : mH ^ 2 / 4 ≤ Hp₁ * Hp₂ := by
        have := mul_le_mul hHp₁_lo hHp₂_lo (by positivity) hHp₁_pos.le
        linarith only [this, show (mH / 2) * (mH / 2) = mH ^ 2 / 4 by ring]
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      linarith only [h2, show (mH ^ 2 / 4) ^ 2 = mH ^ 4 / 16 by ring]
    rw [div_pow, mul_pow]
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ a₁ ^ 2 * (b₂ - b₁) ^ 2)
      (show 0 < mH ^ 4 / 16 by positivity) hden
    have hr : a₁ ^ 2 * (b₂ - b₁) ^ 2 / (mH ^ 4 / 16) =
        (16 / mH ^ 4) * (a₁ ^ 2 * (b₂ - b₁) ^ 2) := by field_simp [hmH.ne']
    linarith only [hdiv, hr]
  have hsq : (a₁ * b₁ / (Hp * Hp₁) - a₂ * b₂ / (Hp * Hp₂)) ^ 2 ≤
      2 * ((a₂ - a₁) * b₂ / (Hp * Hp₂)) ^ 2 + 2 * (a₁ * (b₂ - b₁) / (Hp₁ * Hp₂)) ^ 2 := by
    rw [hR1_eq, neg_sq]
    have h0 := sq_nonneg ((a₂ - a₁) * b₂ / (Hp * Hp₂) - a₁ * (b₂ - b₁) / (Hp₁ * Hp₂))
    linarith only [h0]
  have hm1 : (a₂ - a₁) ^ 2 * b₂ ^ 2 ≤ 2 * (Aqd ^ 2 * b₂ ^ 2 + ε ^ 2 * vq ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_right had2 (sq_nonneg b₂)
    have h2 := mul_le_mul_of_nonneg_left hb₂2_le (show 0 ≤ 2 * vq ^ 2 by positivity)
    linarith only [h1, h2]
  have hm2 : a₁ ^ 2 * (b₂ - b₁) ^ 2 ≤ 8 * MH ^ 6 * Ad ^ 2 * a₁ ^ 2 + 2 * ε ^ 2 * vp ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hbd2 (sq_nonneg a₁)
    have h2 := mul_le_mul_of_nonneg_right ha₁2_le (show 0 ≤ 2 * vp ^ 2 by positivity)
    linarith only [h1, h2]
  have hc1 := mul_le_mul_of_nonneg_left hm1 (show 0 ≤ 8 / mH ^ 4 by positivity)
  have hc2 := mul_le_mul_of_nonneg_left hm2 (show 0 ≤ 32 / mH ^ 4 by positivity)
  have hr1 : 2 * ((4 / mH ^ 4) * ((a₂ - a₁) ^ 2 * b₂ ^ 2)) =
      (8 / mH ^ 4) * ((a₂ - a₁) ^ 2 * b₂ ^ 2) := by ring
  have hr2 : 2 * ((16 / mH ^ 4) * (a₁ ^ 2 * (b₂ - b₁) ^ 2)) =
      (32 / mH ^ 4) * (a₁ ^ 2 * (b₂ - b₁) ^ 2) := by ring
  have hr3 : (8 / mH ^ 4) * (2 * (Aqd ^ 2 * b₂ ^ 2 + ε ^ 2 * vq ^ 2)) =
      (16 / mH ^ 4) * (Aqd ^ 2 * b₂ ^ 2 + ε ^ 2 * vq ^ 2) := by ring
  linarith only [hsq, ht1, ht2, hc1, hc2, hr1, hr2, hr3]

/-- Private helper: pointwise squared bound for $R_{2,d}(q, p)^2$. -/
private lemma diff_slice_R2_sq_pt {mH MH I Hp ψ a₁ a₂ b₁ b₂ Aqd Ad vq vp ε cQ r2 : ℝ}
    (hmH : 0 < mH) (hI_lo : (1 / 2 : ℝ) ≤ I) (hHp_lo : mH ≤ Hp) (hHp_hi : Hp ≤ MH)
    (hψ_lo : 0 ≤ ψ) (hψ_hi : ψ ≤ 1) (hε_le1 : ε ≤ 1)
    (ha₁_le : |a₁| ≤ ε) (ha₂_le : |a₂| ≤ ε) (hb₁_le : |b₁| ≤ ε) (hb₂_le : |b₂| ≤ ε)
    (hvq_eq : a₂ - a₁ = Aqd * ψ + vq) (hvp_eq : b₂ - b₁ = Ad * (Hp ^ 3 / I) + vp)
    (hr2_abs : |r2| ≤ cQ * ((|a₁| + |a₂|) * |a₂ - a₁| + (a₁ ^ 2 + |b₁| + |b₂|) * |b₂ - b₁|)) :
    r2 ^ 2 ≤ 2 * cQ ^ 2 * (4 * Aqd ^ 2 * (a₁ ^ 2 + a₂ ^ 2) + 8 * ε ^ 2 * vq ^ 2 +
      24 * MH ^ 6 * Ad ^ 2 * (a₁ ^ 2 + b₁ ^ 2 + b₂ ^ 2) + 18 * ε ^ 2 * vp ^ 2) := by
  have hHp_pos : 0 < Hp := hmH.trans_le hHp_lo
  have had2 := diff_aq_sq_pt hψ_lo hψ_hi hvq_eq
  have hbd2 := diff_bd_sq_pt hI_lo hHp_pos hHp_hi hvp_eq
  have hR2_2 : r2 ^ 2 ≤ 2 * cQ ^ 2 * ((|a₁| + |a₂|) ^ 2 * (a₂ - a₁) ^ 2 +
      (a₁ ^ 2 + |b₁| + |b₂|) ^ 2 * (b₂ - b₁) ^ 2) := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hr2_abs 2
    rw [sq_abs, mul_pow] at h1
    have h0 := sq_nonneg ((|a₁| + |a₂|) * |a₂ - a₁| - (a₁ ^ 2 + |b₁| + |b₂|) * |b₂ - b₁|)
    have hs1 : ((|a₁| + |a₂|) * |a₂ - a₁|) ^ 2 = (|a₁| + |a₂|) ^ 2 * (a₂ - a₁) ^ 2 := by
      rw [mul_pow, sq_abs]
    have hs2 : ((a₁ ^ 2 + |b₁| + |b₂|) * |b₂ - b₁|) ^ 2 =
        (a₁ ^ 2 + |b₁| + |b₂|) ^ 2 * (b₂ - b₁) ^ 2 := by rw [mul_pow, sq_abs]
    have h2 : ((|a₁| + |a₂|) * |a₂ - a₁| + (a₁ ^ 2 + |b₁| + |b₂|) * |b₂ - b₁|) ^ 2 ≤
        2 * ((|a₁| + |a₂|) ^ 2 * (a₂ - a₁) ^ 2 +
          (a₁ ^ 2 + |b₁| + |b₂|) ^ 2 * (b₂ - b₁) ^ 2) := by linarith only [h0, hs1, hs2]
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg cQ)
    linarith only [h1, h3]
  have ha12_sq : (|a₁| + |a₂|) ^ 2 ≤ 2 * (a₁ ^ 2 + a₂ ^ 2) := by
    have h0 := sq_nonneg (|a₁| - |a₂|)
    nlinarith only [h0, sq_abs a₁, sq_abs a₂]
  have ha12_eps : (|a₁| + |a₂|) ^ 2 ≤ 4 * ε ^ 2 := by
    have h1 : |a₁| + |a₂| ≤ 2 * ε := by linarith only [ha₁_le, ha₂_le]
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    linarith only [h2, show (2 * ε) ^ 2 = 4 * ε ^ 2 by ring]
  have hab_sq : (a₁ ^ 2 + |b₁| + |b₂|) ^ 2 ≤ 3 * (a₁ ^ 2 + b₁ ^ 2 + b₂ ^ 2) := by
    have h0 : 0 ≤ (a₁ ^ 2 - |b₁|) ^ 2 + (|b₁| - |b₂|) ^ 2 + (|b₂| - a₁ ^ 2) ^ 2 := by positivity
    have ha4 : a₁ ^ 4 ≤ a₁ ^ 2 := by
      have h1 : a₁ ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (ha₁_le.trans hε_le1) 2).trans_eq (one_pow 2)
      nlinarith only [h1, sq_nonneg a₁]
    nlinarith only [h0, ha4, sq_abs b₁, sq_abs b₂]
  have hab_eps : (a₁ ^ 2 + |b₁| + |b₂|) ^ 2 ≤ 9 * ε ^ 2 := by
    have ha_e : a₁ ^ 2 ≤ ε := by rw [← sq_abs]; nlinarith only [ha₁_le, hε_le1, abs_nonneg a₁]
    have h1 : a₁ ^ 2 + |b₁| + |b₂| ≤ 3 * ε := by linarith only [ha_e, hb₁_le, hb₂_le]
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    linarith only [h2, show (3 * ε) ^ 2 = 9 * ε ^ 2 by ring]
  have hu1 : (|a₁| + |a₂|) ^ 2 * (a₂ - a₁) ^ 2 ≤
      4 * Aqd ^ 2 * (a₁ ^ 2 + a₂ ^ 2) + 8 * ε ^ 2 * vq ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left had2 (sq_nonneg (|a₁| + |a₂|))
    have h2 := mul_le_mul_of_nonneg_right ha12_sq (show 0 ≤ 2 * Aqd ^ 2 by positivity)
    have h3 := mul_le_mul_of_nonneg_right ha12_eps (show 0 ≤ 2 * vq ^ 2 by positivity)
    linarith only [h1, h2, h3]
  have hu2 : (a₁ ^ 2 + |b₁| + |b₂|) ^ 2 * (b₂ - b₁) ^ 2 ≤
      24 * MH ^ 6 * Ad ^ 2 * (a₁ ^ 2 + b₁ ^ 2 + b₂ ^ 2) + 18 * ε ^ 2 * vp ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hbd2 (sq_nonneg (a₁ ^ 2 + |b₁| + |b₂|))
    have h2 := mul_le_mul_of_nonneg_right hab_sq (show 0 ≤ 8 * MH ^ 6 * Ad ^ 2 by positivity)
    have h3 := mul_le_mul_of_nonneg_right hab_eps (show 0 ≤ 2 * vp ^ 2 by positivity)
    linarith only [h1, h2, h3]
  have hcomb := mul_le_mul_of_nonneg_left (add_le_add hu1 hu2) (show 0 ≤ 2 * cQ ^ 2 by positivity)
  linarith only [hR2_2, hcomb]

/-- Slicewise $L^2$ bound on the divergence-form nonlinear flux difference
$\int_0^1 (R_{1,d}(q, p)^2 + R_{2,d}(q, p)^2)\,dp$. -/
theorem diff_slice_Rsq_bound {mH MH μMax Ca Cb' C_Aq : ℝ}
    (hmH : 0 < mH) (hMH : mH ≤ MH) (hμMax : 0 < μMax)
    (hCa : 0 < Ca) (hCb' : 0 < Cb') (hCAq : 0 < C_Aq) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {γ : ℝ} {ω : ℝ → ℝ} {s ε : ℝ} {u₁ u₂ : ℝ → ℝ → ℝ} (q : ℝ),
        NearCriticalLaminarRegime ω s mH MH μMax →
        NearCriticalWaveSlice γ ω s mH Ca Cb' ε u₁ q →
        NearCriticalWaveSlice γ ω s mH Ca Cb' ε u₂ q →
        |centerAmp (vorticityPrimitive ω) s (stripDerivQ u₂) q -
            centerAmp (vorticityPrimitive ω) s (stripDerivQ u₁) q| ≤
          C_Aq * (|waveMomentum (vorticityPrimitive ω) s u₂ q -
              waveMomentum (vorticityPrimitive ω) s u₁ q| +
            (criticalExcess (vorticityPrimitive ω) s *
                Real.sqrt (criticalExcess (vorticityPrimitive ω) s) +
              Real.sqrt (waveTransverseEnergy (vorticityPrimitive ω) s u₁ q)) *
              |waveAmp (vorticityPrimitive ω) s u₂ q - waveAmp (vorticityPrimitive ω) s u₁ q| +
            ε * Real.sqrt (waveDiffTransverseEnergy (vorticityPrimitive ω) s u₁ u₂ q)) →
        let Ω := vorticityPrimitive ω
        let μ := criticalExcess Ω s
        let Ad := waveAmp Ω s u₂ q - waveAmp Ω s u₁ q
        let Pd := waveMomentum Ω s u₂ q - waveMomentum Ω s u₁ q
        let Ev₁ := waveTransverseEnergy Ω s u₁ q
        let Ev₂ := waveTransverseEnergy Ω s u₂ q
        let Evd := waveDiffTransverseEnergy Ω s u₁ u₂ q
        (∫ p in (0 : ℝ)..1,
          (waveDiffR1 Ω s u₁ u₂ q p ^ 2 + waveDiffR2 Ω s u₁ u₂ q p ^ 2)) ≤
          K * ((μ ^ 2 + Ev₁ + Ev₂) * (Ad ^ 2 + Pd ^ 2) + ε ^ 2 * Evd) := by
  have hMH_pos : 0 < MH := hmH.trans_le hMH
  refine ⟨diffRK_AP mH MH μMax Ca Cb' C_Aq + diffRK_Ev mH MH C_Aq, ?_, ?_⟩
  · have h1 : 0 ≤ diffRK_AP mH MH μMax Ca Cb' C_Aq := by
      dsimp only [diffRK_AP]; positivity
    have h2 : 0 < diffRK_Ev mH MH C_Aq := by
      dsimp only [diffRK_Ev]
      have h16 : 0 < (16 / mH ^ 4) * (3 * C_Aq ^ 2 + MH) := by positivity
      have h64 : 0 < 64 * MH ^ 3 / mH ^ 4 := by positivity
      have hcQ : 0 ≤ 2 * (max (2 / mH ^ 2) (max (8 * (2 * MH + mH) / mH ^ 4)
          (3 / (2 * mH ^ 4) + 2 * ((8 / mH ^ 8) * (8 * MH ^ 3 + 14 * MH ^ 2 + 16 * MH + 6))))) ^ 2 *
          (24 * C_Aq ^ 2 + 8 * MH + 18 * MH ^ 3) := by positivity
      linarith
    linarith
  intro γ ω s ε u₁ u₂ q hreg hs₁ hs₂ hAqd_le Ω μ Ad Pd Ev₁ Ev₂ Evd
  set c3 : ℝ := (8 / mH ^ 8) * (8 * MH ^ 3 + 14 * MH ^ 2 + 16 * MH + 6)
  set cQ : ℝ := max (2 / mH ^ 2)
    (max (8 * (2 * MH + mH) / mH ^ 4) (3 / (2 * mH ^ 4) + 2 * c3))
  set kR_AP : ℝ := diffRK_AP mH MH μMax Ca Cb' C_Aq
  set kR_Ev : ℝ := diffRK_Ev mH MH C_Aq
  have hω := hreg.continuousOn_ω
  have hs := hreg.admissible
  have hHp_b := hreg.deriv_mem_Icc
  have hI_lo := hreg.dispersionIntegral_ge
  have hμ_pos := hreg.criticalExcess_pos
  have hμ_le := hreg.criticalExcess_le
  have hε_half := hs₁.ε_le_half_mH
  have hε_le1 := hs₁.ε_le_one
  have hu₁ := hs₁.sol
  have hu₂ := hs₂.sol
  have hsmall₁ := hs₁.small
  have hsmall₂ := hs₂.small
  have ha₁_l2 := hs₁.derivQ_L2_le
  have ha₂_l2 := hs₂.derivQ_L2_le
  have hb₁_l2 := hs₁.derivP_L2_le
  have hb₂_l2 := hs₂.derivP_L2_le
  have hEv₁_nn : 0 ≤ waveTransverseEnergy (vorticityPrimitive ω) s u₁ q :=
    (slice_v1_sq_le_Ev hω hs hmH hHp_b hu₁ q).1
  have hEv₂_nn : 0 ≤ waveTransverseEnergy (vorticityPrimitive ω) s u₂ q :=
    (slice_v1_sq_le_Ev hω hs hmH hHp_b hu₂ q).1
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hcψ := continuousOn_criticalMode hΩ hs
  obtain ⟨_, hcQ₁, hcP₁⟩ := hu₁.continuousOn_slice_jet q
  obtain ⟨_, hcQ₂, hcP₂⟩ := hu₂.continuousOn_slice_jet q
  obtain ⟨hEvd_nn, _, hvq_l2, hvp_l2, _, _⟩ :=
    diff_slice_Ev_bounds hω hs hmH hMH hHp_b hu₁ hu₂ q
  set Aqd := centerAmp Ω s (stripDerivQ u₂) q - centerAmp Ω s (stripDerivQ u₁) q
  set a₁ : ℝ → ℝ := fun p ↦ stripDerivQ u₁ q p
  set a₂ : ℝ → ℝ := fun p ↦ stripDerivQ u₂ q p
  set b₁ : ℝ → ℝ := fun p ↦ stripDerivP u₁ q p - laminarDerivProfile Ω s p
  set b₂ : ℝ → ℝ := fun p ↦ stripDerivP u₂ q p - laminarDerivProfile Ω s p
  set vq : ℝ → ℝ := fun p ↦ (a₂ p - a₁ p) - Aqd * criticalMode Ω s p
  set vp : ℝ → ℝ := fun p ↦ (stripDerivP u₂ q p - stripDerivP u₁ q p) -
    Ad * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)
  have hcb₁ : ContinuousOn b₁ (Icc (0 : ℝ) 1) := hcP₁.sub hcHp
  have hcb₂ : ContinuousOn b₂ (Icc (0 : ℝ) 1) := hcP₂.sub hcHp
  have hcvq : ContinuousOn vq (Icc (0 : ℝ) 1) :=
    (hcQ₂.sub hcQ₁).sub (continuousOn_const.mul hcψ)
  have hcvp : ContinuousOn vp (Icc (0 : ℝ) 1) :=
    (hcP₂.sub hcP₁).sub (continuousOn_const.mul ((hcHp.pow 3).div_const _))
  have hsm₁ := slice_small_ab_bounds (Ω := Ω) (s := s) (q := q) hsmall₁
  have hsm₂ := slice_small_ab_bounds (Ω := Ω) (s := s) (q := q) hsmall₂
  have hhp₁_b := slice_hp_bounds hHp_b hε_half hsm₁
  have hhp₂_b := slice_hp_bounds hHp_b hε_half hsm₂
  have hHp_ne : ∀ p ∈ Icc (0 : ℝ) 1, laminarDerivProfile Ω s p ≠ 0 :=
    fun p hp ↦ (hmH.trans_le (hHp_b p hp).1).ne'
  have hP₁_ne : ∀ p ∈ Icc (0 : ℝ) 1, stripDerivP u₁ q p ≠ 0 := fun p hp ↦ by
    have := (hhp₁_b p hp).1; linarith only [hmH, this]
  have hP₂_ne : ∀ p ∈ Icc (0 : ℝ) 1, stripDerivP u₂ q p ≠ 0 := fun p hp ↦ by
    have := (hhp₂_b p hp).1; linarith only [hmH, this]
  have hcR1 : ContinuousOn (fun p ↦ waveDiffR1 Ω s u₁ u₂ q p) (Icc (0 : ℝ) 1) :=
    ((hcQ₁.mul hcb₁).div (hcHp.mul hcP₁) fun p hp ↦
      mul_ne_zero (hHp_ne p hp) (hP₁_ne p hp)).sub
    ((hcQ₂.mul hcb₂).div (hcHp.mul hcP₂) fun p hp ↦
      mul_ne_zero (hHp_ne p hp) (hP₂_ne p hp))
  have hcR2 : ContinuousOn (fun p ↦ waveDiffR2 Ω s u₁ u₂ q p) (Icc (0 : ℝ) 1) :=
    (continuousOn_djQuadFlux_slice hcHp hHp_ne hcQ₁ hcP₁ hP₁_ne).sub
      (continuousOn_djQuadFlux_slice hcHp hHp_ne hcQ₂ hcP₂ hP₂_ne)
  set G : ℝ → ℝ := fun p ↦
    (16 / mH ^ 4) * (Aqd ^ 2 * b₂ p ^ 2 + ε ^ 2 * vq p ^ 2) +
    (32 / mH ^ 4) * (8 * MH ^ 6 * Ad ^ 2 * a₁ p ^ 2 + 2 * ε ^ 2 * vp p ^ 2) +
    2 * cQ ^ 2 * (4 * Aqd ^ 2 * (a₁ p ^ 2 + a₂ p ^ 2) + 8 * ε ^ 2 * vq p ^ 2 +
      24 * MH ^ 6 * Ad ^ 2 * (a₁ p ^ 2 + b₁ p ^ 2 + b₂ p ^ 2) + 18 * ε ^ 2 * vp p ^ 2)
  have hcG : ContinuousOn G (Icc (0 : ℝ) 1) :=
    ((continuousOn_const.mul ((continuousOn_const.mul (hcb₂.pow 2)).add
        (continuousOn_const.mul (hcvq.pow 2)))).add
      (continuousOn_const.mul ((continuousOn_const.mul (hcQ₁.pow 2)).add
        (continuousOn_const.mul (hcvp.pow 2))))).add
    (continuousOn_const.mul ((((continuousOn_const.mul ((hcQ₁.pow 2).add (hcQ₂.pow 2))).add
        (continuousOn_const.mul (hcvq.pow 2))).add
      (continuousOn_const.mul (((hcQ₁.pow 2).add (hcb₁.pow 2)).add (hcb₂.pow 2)))).add
      (continuousOn_const.mul (hcvp.pow 2))))
  have hpt : ∀ p ∈ Icc (0 : ℝ) 1,
      waveDiffR1 Ω s u₁ u₂ q p ^ 2 + waveDiffR2 Ω s u₁ u₂ q p ^ 2 ≤ G p := fun p hp ↦ by
    have hψ := criticalMode_mem_Icc hΩ hs hp
    have hh₁_eq : laminarDerivProfile Ω s p + b₁ p = stripDerivP u₁ q p := by dsimp only [b₁]; ring
    have hh₂_eq : laminarDerivProfile Ω s p + b₂ p = stripDerivP u₂ q p := by dsimp only [b₂]; ring
    have hR1_sq : waveDiffR1 Ω s u₁ u₂ q p ^ 2 ≤
        (16 / mH ^ 4) * (Aqd ^ 2 * b₂ p ^ 2 + ε ^ 2 * vq p ^ 2) +
        (32 / mH ^ 4) * (8 * MH ^ 6 * Ad ^ 2 * a₁ p ^ 2 + 2 * ε ^ 2 * vp p ^ 2) := by
      rw [waveDiffR1_apply]
      exact diff_slice_R1_sq_pt hmH hI_lo (hHp_b p hp).1 (hHp_b p hp).2
        (by linarith only [(hhp₁_b p hp).1, hh₁_eq]) (by linarith only [(hhp₂_b p hp).1, hh₂_eq])
        hh₁_eq hh₂_eq hψ.1 hψ.2 (hsm₁ p hp).1 (hsm₂ p hp).2
        (by dsimp only [vq]; ring) (by dsimp only [b₁, b₂, vp]; ring)
    have hR2_sq : waveDiffR2 Ω s u₁ u₂ q p ^ 2 ≤
        2 * cQ ^ 2 * (4 * Aqd ^ 2 * (a₁ p ^ 2 + a₂ p ^ 2) + 8 * ε ^ 2 * vq p ^ 2 +
          24 * MH ^ 6 * Ad ^ 2 * (a₁ p ^ 2 + b₁ p ^ 2 + b₂ p ^ 2) + 18 * ε ^ 2 * vp p ^ 2) := by
      have hdq := (diff_djQuadFlux_bounds (Ω := Ω) (s := s) (p := p) (a₁ := a₁ p) (a₂ := a₂ p)
        (b₁ := b₁ p) (b₂ := b₂ p) (A₁ := waveAmp Ω s u₁ q) (A₂ := waveAmp Ω s u₂ q)
        (vp₁ := b₁ p - waveAmp Ω s u₁ q *
          ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s))
        (vp₂ := b₂ p - waveAmp Ω s u₂ q *
          ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s))
        hmH hMH hI_lo (hHp_b p hp).1 (hHp_b p hp).2
        ((hsm₁ p hp).2.trans hε_le1) ((hsm₂ p hp).2.trans hε_le1)
        (hhp₁_b p hp).1 (hhp₂_b p hp).1 (hhp₁_b p hp).2 (hhp₂_b p hp).2 rfl rfl).1
      have hR2_abs : |waveDiffR2 Ω s u₁ u₂ q p| ≤
          cQ * ((|a₁ p| + |a₂ p|) * |a₂ p - a₁ p| +
            (a₁ p ^ 2 + |b₁ p| + |b₂ p|) * |b₂ p - b₁ p|) := by
        rw [waveDiffR2_apply, abs_sub_comm]; exact hdq
      exact diff_slice_R2_sq_pt hmH hI_lo (hHp_b p hp).1 (hHp_b p hp).2 hψ.1 hψ.2 hε_le1
        (hsm₁ p hp).1 (hsm₂ p hp).1 (hsm₁ p hp).2 (hsm₂ p hp).2
        (by dsimp only [vq]; ring) (by dsimp only [b₁, b₂, vp]; ring) hR2_abs
    dsimp only [G]; linarith only [hR1_sq, hR2_sq]
  have hint : (∫ p in (0 : ℝ)..1,
      (waveDiffR1 Ω s u₁ u₂ q p ^ 2 + waveDiffR2 Ω s u₁ u₂ q p ^ 2)) ≤ ∫ p in (0 : ℝ)..1, G p :=
    integral_mono_on (μ := volume) zero_le_one
      (((hcR1.pow 2).add (hcR2.pow 2)).intervalIntegrable_of_Icc zero_le_one)
      (hcG.intervalIntegrable_of_Icc zero_le_one) hpt
  have ia₁ := intervalIntegrable_sq_Icc hcQ₁
  have ia₂ := intervalIntegrable_sq_Icc hcQ₂
  have ib₁ := intervalIntegrable_sq_Icc hcb₁
  have ib₂ := intervalIntegrable_sq_Icc hcb₂
  have ivq := intervalIntegrable_sq_Icc hcvq
  have ivp := intervalIntegrable_sq_Icc hcvp
  have hG_eval : (∫ p in (0 : ℝ)..1, G p) =
      (16 / mH ^ 4) * (Aqd ^ 2 * (∫ p in (0 : ℝ)..1, b₂ p ^ 2) +
        ε ^ 2 * (∫ p in (0 : ℝ)..1, vq p ^ 2)) +
      (32 / mH ^ 4) * (8 * MH ^ 6 * Ad ^ 2 * (∫ p in (0 : ℝ)..1, a₁ p ^ 2) +
        2 * ε ^ 2 * (∫ p in (0 : ℝ)..1, vp p ^ 2)) +
      2 * cQ ^ 2 * (4 * Aqd ^ 2 * ((∫ p in (0 : ℝ)..1, a₁ p ^ 2) + (∫ p in (0 : ℝ)..1, a₂ p ^ 2)) +
        8 * ε ^ 2 * (∫ p in (0 : ℝ)..1, vq p ^ 2) +
        24 * MH ^ 6 * Ad ^ 2 * ((∫ p in (0 : ℝ)..1, a₁ p ^ 2) +
          (∫ p in (0 : ℝ)..1, b₁ p ^ 2) + (∫ p in (0 : ℝ)..1, b₂ p ^ 2)) +
        18 * ε ^ 2 * (∫ p in (0 : ℝ)..1, vp p ^ 2)) := by
    dsimp only [G]
    have i1 := ((ib₂.const_mul (Aqd ^ 2)).add (ivq.const_mul (ε ^ 2))).const_mul (16 / mH ^ 4)
    have i2 := ((ia₁.const_mul (8 * MH ^ 6 * Ad ^ 2)).add
      (ivp.const_mul (2 * ε ^ 2))).const_mul (32 / mH ^ 4)
    have i3a := ((ia₁.add ia₂).const_mul (4 * Aqd ^ 2)).add (ivq.const_mul (8 * ε ^ 2))
    have i3c := ((ia₁.add ib₁).add ib₂).const_mul (24 * MH ^ 6 * Ad ^ 2)
    have i3 := (i3a.add i3c).add (ivp.const_mul (18 * ε ^ 2))
    rw [integral_add (i1.add i2) (i3.const_mul (2 * cQ ^ 2)), integral_add i1 i2]
    simp only [intervalIntegral.integral_const_mul]
    rw [integral_add (ib₂.const_mul (Aqd ^ 2)) (ivq.const_mul (ε ^ 2)),
      integral_add (ia₁.const_mul (8 * MH ^ 6 * Ad ^ 2)) (ivp.const_mul (2 * ε ^ 2)),
      integral_add (i3a.add i3c) (ivp.const_mul (18 * ε ^ 2)),
      integral_add i3a i3c,
      integral_add ((ia₁.add ia₂).const_mul (4 * Aqd ^ 2)) (ivq.const_mul (8 * ε ^ 2))]
    simp only [intervalIntegral.integral_const_mul]
    rw [integral_add ia₁ ia₂, integral_add (ia₁.add ib₁) ib₂, integral_add ia₁ ib₁]
  have hIa₁_le1 := interval_sq_le_one hcQ₁ hε_le1 fun p hp ↦ (hsm₁ p hp).1
  have hIa₂_le1 := interval_sq_le_one hcQ₂ hε_le1 fun p hp ↦ (hsm₂ p hp).1
  have hIb₂_le1 := interval_sq_le_one hcb₂ hε_le1 fun p hp ↦ (hsm₂ p hp).2
  have hG_bound : (∫ p in (0 : ℝ)..1, G p) ≤
      kR_AP * ((μ ^ 2 + Ev₁ + Ev₂) * (Ad ^ 2 + Pd ^ 2)) + kR_Ev * (ε ^ 2 * Evd) := by
    rw [hG_eval]
    exact diff_slice_Rsq_alg hmH hMH hμMax hCa hCb' hμ_pos hμ_le hEv₁_nn hEv₂_nn hEvd_nn
      (integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
      (integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
      (integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
      hIa₁_le1 hIa₂_le1 hIb₂_le1 ha₁_l2 ha₂_l2 hb₁_l2 hb₂_l2 hvq_l2 hvp_l2 hAqd_le
  have hW_nn : 0 ≤ μ ^ 2 + Ev₁ + Ev₂ := add_nonneg (add_nonneg (sq_nonneg μ) hEv₁_nn) hEv₂_nn
  have hkAP_nn : 0 ≤ kR_AP := by dsimp only [kR_AP, diffRK_AP]; positivity
  have hkEv_nn : 0 ≤ kR_Ev := by dsimp only [kR_Ev, diffRK_Ev]; positivity
  have hf1 := mul_le_mul_of_nonneg_right (by linarith only [hkEv_nn] : kR_AP ≤ kR_AP + kR_Ev)
    (mul_nonneg hW_nn (add_nonneg (sq_nonneg Ad) (sq_nonneg Pd)))
  have hf2 : kR_Ev * (ε ^ 2 * Evd) ≤ (kR_AP + kR_Ev) * (ε ^ 2 * Evd) :=
    mul_le_mul_of_nonneg_right (by linarith only [hkAP_nn] : kR_Ev ≤ kR_AP + kR_Ev)
      (mul_nonneg (sq_nonneg ε) hEvd_nn)
  linarith only [hint, hG_bound, hf1, hf2]

/-- Unified slicewise difference bounds for $A_{q,d}$, $E_{A,d}$, $E_{P,d}$, and
$\int_0^1 (R_{1,d}^2 + R_{2,d}^2)\,dp$ for two small-amplitude supercritical height solutions
obeying the uniform orbit bounds $|A_i| \le B_A \mu$ and $|P_i| \le C_b \mu^{3/2}$. -/
theorem diff_slice_R_EA_EP_bounds {mH MH m0Min μMax B_A C_b : ℝ}
    (hmH : 0 < mH) (hMH : mH ≤ MH) (hm0Min : 0 < m0Min)
    (hμMax : 0 < μMax) (hBA : 0 < B_A) :
    ∃ C_diff : ℝ, 0 < C_diff ∧
      ∀ {γ : ℝ} {ω : ℝ → ℝ} {s : ℝ},
        NearCriticalLaminarRegime ω s mH MH μMax →
        laminarDispersionIntegral (vorticityPrimitive ω) s ≤ 1 →
        m0Min ≤ criticalModeNorm (vorticityPrimitive ω) s →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ min (mH / 2) (min 1 (m0Min * mH ^ 2 / 4)) →
        ∀ {u₁ u₂ : ℝ → ℝ → ℝ},
        IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₁ →
        IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₂ →
        (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
          |u₁ q p - laminarHeightProfile (vorticityPrimitive ω) s p| + |stripDerivQ u₁ q p| +
            |stripDerivP u₁ q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε) →
        (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
          |u₂ q p - laminarHeightProfile (vorticityPrimitive ω) s p| + |stripDerivQ u₂ q p| +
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
        let Ad := waveAmp Ω s u₂ q - waveAmp Ω s u₁ q
        let Aqd := centerAmp Ω s (stripDerivQ u₂) q - centerAmp Ω s (stripDerivQ u₁) q
        let Pd := waveMomentum Ω s u₂ q - waveMomentum Ω s u₁ q
        let EAd := waveAmpError Ω s u₂ q - waveAmpError Ω s u₁ q
        let EPd := waveMomError Ω s u₂ q - waveMomError Ω s u₁ q
        let Ev₁ := waveTransverseEnergy Ω s u₁ q
        let Ev₂ := waveTransverseEnergy Ω s u₂ q
        let Evd := waveDiffTransverseEnergy Ω s u₁ u₂ q
        |Aqd| ≤ C_diff * (|Pd| + (μ * Real.sqrt μ + Real.sqrt Ev₁) * |Ad| + ε * Real.sqrt Evd) ∧
        |EAd| ≤ C_diff * ((μ + Real.sqrt Ev₂) * |Pd| +
          (μ * Real.sqrt μ + Real.sqrt Ev₁) * |Ad| + ε * Real.sqrt Evd) ∧
        |EPd| ≤ C_diff * ((μ * Real.sqrt μ + Real.sqrt Ev₁ + Real.sqrt Ev₂) * (|Ad| + |Pd|) +
          (μ + ε) * Real.sqrt Evd) ∧
        (∫ p in (0 : ℝ)..1,
          (waveDiffR1 Ω s u₁ u₂ q p ^ 2 + waveDiffR2 Ω s u₁ u₂ q p ^ 2)) ≤
          C_diff * ((μ ^ 2 + Ev₁ + Ev₂) * (Ad ^ 2 + Pd ^ 2) + ε ^ 2 * Evd) := by
  obtain ⟨C₀, hC₀_pos, hbasic⟩ := single_wave_basic_bounds hmH hMH hm0Min
  have hMH_pos : 0 < MH := hmH.trans_le hMH
  let Ca : ℝ := C₀ * max (C_b ^ 2) 1
  let Cb' : ℝ := C₀ * max (B_A ^ 2) 1
  have hCa_pos : 0 < Ca := mul_pos hC₀_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hCb'_pos : 0 < Cb' := mul_pos hC₀_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  let C_Aq : ℝ := (2 / m0Min) * max 1 (max (8 * MH ^ 3 * Real.sqrt Ca / mH ^ 2)
    ((2 * Real.sqrt MH + 4 * Real.sqrt (MH ^ 3)) / mH ^ 2))
  let C_EAd : ℝ := (2 / mH ^ 2) * C_Aq * (Real.sqrt Cb' + 1) +
    (8 * MH ^ 3 * Real.sqrt Ca) / mH ^ 2 +
    (2 * Real.sqrt MH + 4 * Real.sqrt (MH ^ 3)) / mH ^ 2
  have hCAq_pos : 0 < C_Aq := by
    have h1 : (1 : ℝ) ≤ max 1 (max (8 * MH ^ 3 * Real.sqrt Ca / mH ^ 2)
      ((2 * Real.sqrt MH + 4 * Real.sqrt (MH ^ 3)) / mH ^ 2)) := le_max_left _ _
    dsimp only [C_Aq]; positivity
  obtain ⟨K_EP, hKEP_pos, hEP_bound⟩ :=
    diff_slice_EP_bound hmH hMH hμMax hC₀_pos hBA hCa_pos hCb'_pos hCAq_pos
  obtain ⟨K_R, hKR_pos, hR_bound⟩ :=
    diff_slice_Rsq_bound hmH hMH hμMax hCa_pos hCb'_pos hCAq_pos
  let C_diff : ℝ := max (max C_Aq C_EAd) (max K_EP K_R)
  have hCdiff_pos : 0 < C_diff :=
    lt_of_lt_of_le hCAq_pos ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨C_diff, hCdiff_pos, ?_⟩
  intro γ ω s hreg hI_hi hm0_lo ε hε₀ hε_cap u₁ u₂ hu₁ hu₂
    hsmall₁ hsmall₂ hA₁_orb hA₂_orb hP₁_orb hP₂_orb q
  dsimp only
  have hω := hreg.continuousOn_ω
  have hs := hreg.admissible
  have hI_lo := hreg.dispersionIntegral_ge
  have hHp_b := hreg.deriv_mem_Icc
  have hμ_pos := hreg.criticalExcess_pos
  have hε_half : ε ≤ mH / 2 := hε_cap.trans (min_le_left _ _)
  have hε_le1 : ε ≤ 1 := hε_cap.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨_, hA₁_C0, _, _, hEv₁_C0, _, hvp₁_l2, _, hwq₁_l2, hwp₁_l2⟩ :=
    hbasic hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_cap hu₁ hsmall₁ q
  obtain ⟨_, hA₂_C0, _, _, hEv₂_C0, _, hvp₂_l2, _, hwq₂_l2, hwp₂_l2⟩ :=
    hbasic hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_cap hu₂ hsmall₂ q
  have hEv₁_nn : 0 ≤ waveTransverseEnergy (vorticityPrimitive ω) s u₁ q :=
    (slice_v1_sq_le_Ev hω hs hmH hHp_b hu₁ q).1
  have hEv₂_nn : 0 ≤ waveTransverseEnergy (vorticityPrimitive ω) s u₂ q :=
    (slice_v1_sq_le_Ev hω hs hmH hHp_b hu₂ q).1
  obtain ⟨ha₁_l2, ha₁_l1, hb₁_l2, _, _⟩ :=
    single_wave_slice_L2_ab hω hs hmH hMH hC₀_pos hμ_pos hu₁ q (hA₁_orb q) (hP₁_orb q)
      hEv₁_nn hvp₁_l2 hwq₁_l2 hwp₁_l2
  obtain ⟨ha₂_l2, _, hb₂_l2, hb₂_l1, _⟩ :=
    single_wave_slice_L2_ab hω hs hmH hMH hC₀_pos hμ_pos hu₂ q (hA₂_orb q) (hP₂_orb q)
      hEv₂_nn hvp₂_l2 hwq₂_l2 hwp₂_l2
  have hs₁ : NearCriticalWaveSlice γ ω s mH Ca Cb' ε u₁ q :=
    ⟨hu₁, hε₀, hε_half, hε_le1, hsmall₁, ha₁_l2, hb₁_l2⟩
  have hs₂ : NearCriticalWaveSlice γ ω s mH Ca Cb' ε u₂ q :=
    ⟨hu₂, hε₀, hε_half, hε_le1, hsmall₂, ha₂_l2, hb₂_l2⟩
  obtain ⟨hAqd_le, hEAd_le⟩ :=
    diff_slice_Aq_EA_bound hω hs hmH hMH hm0Min hCa_pos hCb'_pos hI_lo hHp_b hm0_lo hμ_pos
      hε₀ hε_cap hu₁ hu₂ hsmall₁ hsmall₂ q ha₁_l1 hb₂_l1
  have hEPd_le := hEP_bound q hreg hs₁ hs₂ (hA₁_orb q) hA₁_C0 hA₂_C0 hEv₁_C0 hEv₂_C0 hAqd_le
  have hR_le := hR_bound q hreg hs₁ hs₂ hAqd_le
  have hEvd_nn : 0 ≤ waveDiffTransverseEnergy (vorticityPrimitive ω) s u₁ u₂ q :=
    (diff_slice_Ev_bounds hω hs hmH hMH hHp_b hu₁ hu₂ q).1
  have h1 : C_Aq ≤ C_diff := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : C_EAd ≤ C_diff := (le_max_right _ _).trans (le_max_left _ _)
  have h3 : K_EP ≤ C_diff := (le_max_left _ _).trans (le_max_right _ _)
  have h4 : K_R ≤ C_diff := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨hAqd_le.trans (mul_le_mul_of_nonneg_right h1 (by positivity)),
    hEAd_le.trans (mul_le_mul_of_nonneg_right h2 (by positivity)),
    hEPd_le.trans (mul_le_mul_of_nonneg_right h3 (by positivity)),
    hR_le.trans (mul_le_mul_of_nonneg_right h4 (by positivity))⟩

end DifferenceBounds

end PaperLib.WaterWave
