module

public import PaperLib.Analysis.PDE.RotationalWaterWaves.CriticalDecay

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Critical Center-Manifold Orbit Classification and Asymptotic Decay

This module proves the four dynamical dominos for small-amplitude non-laminar near-critical
Dubreil–Jacotin height solutions on the supercritical flow-force level
$\mathcal{S}(h) = \sigma(s; R(s))$:

1. Strict positivity of the center amplitude: $A(q) > 0$ for all $q \in \mathbb{R}$.
2. Existence of a crest point $q_* \in \mathbb{R}$ with $P(q_*) = 0$ and
   $|\beta A(q_*) - \mu| \le C_{\mathrm{orb}} \mu^2$.
3. Asymptotic vanishing of the localized reduced energy $r^2(q_0) \to 0$ as $|q_0| \to \infty$.
4. Upgrade from $r^2(q_0) \to 0$ to uniform $C^1(\overline{S})$ convergence
   `TendstoLaminarInStripAtInfty`.

## Main declarations

- `WaterWave.critical_orbit_classification`: combined positivity, crest existence with sharp
  amplitude estimate, uniform $C^1(\overline{S})$ decay at infinity, and global amplitude/energy
  bounds for all non-laminar near-critical waves with laminar flow force.
-/

open scoped Topology
open Set Filter MeasureTheory intervalIntegral

namespace WaterWave

public section CriticalOrbitClassification

/-! ### Private 1D reduced-ODE orbit lemmas -/

/-- Private helper: when $A(q_0) \le \frac{7}{8}(\mu/\beta)$, the reduced Hamiltonian forces the
lower momentum bound $|P(q_0)| \ge c_0 \sqrt{r^2(q_0)}$. -/
private lemma orbit_momentum_lower_bound {m0Min m₀ μ β C_loc A P rSq : ℝ}
    (hm0Min : 0 < m0Min) (hm0_lo : m0Min ≤ m₀) (hμ_pos : 0 < μ) (hβ_pos : 0 < β)
    (hrSq_nn : 0 ≤ rSq) (hCμ : C_loc * μ ≤ 1 / 32)
    (hA_le : A ≤ (7 / 8 : ℝ) * (μ / β))
    (hrSq_lo : (1 / 2 : ℝ) * rSq ≤ μ * A ^ 2 + P ^ 2)
    (hHam : |m₀⁻¹ * P ^ 2 - μ * A ^ 2 + β * A ^ 3| ≤ C_loc * μ * rSq) :
    Real.sqrt (m0Min / (4 * (8 + m0Min))) * Real.sqrt rSq ≤ |P| := by
  have hm0_pos : 0 < m₀ := hm0Min.trans_le hm0_lo
  have hcub : (1 / 8 : ℝ) * μ * A ^ 2 ≤ μ * A ^ 2 - β * A ^ 3 := by
    rcases le_or_gt A 0 with hA_le0 | hA_pos
    · have hA3 : β * A ^ 3 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hβ_pos.le (Odd.pow_nonpos (by decide) hA_le0)
      have hμA2 : 0 ≤ μ * A ^ 2 := by positivity
      linarith only [hA3, hμA2]
    · have hβA : β * A ≤ (7 / 8 : ℝ) * μ := by
        have h1 := mul_le_mul_of_nonneg_left hA_le hβ_pos.le
        have hr : β * ((7 / 8 : ℝ) * (μ / β)) = (7 / 8 : ℝ) * μ := by field_simp [hβ_pos.ne']
        linarith only [h1, hr]
      have h2 := mul_le_mul_of_nonneg_right hβA (sq_nonneg A)
      linarith only [h2, show β * A * A ^ 2 = β * A ^ 3 by ring]
  have hlo := neg_le_of_abs_le hHam
  have hstep1 : (1 / 32 : ℝ) * rSq ≤ (m₀⁻¹ + 1 / 8) * P ^ 2 := by
    have hC := mul_le_mul_of_nonneg_right hCμ hrSq_nn
    have hr1 : (m₀⁻¹ + 1 / 8) * P ^ 2 = m₀⁻¹ * P ^ 2 + (1 / 8 : ℝ) * P ^ 2 := by ring
    linarith only [hcub, hlo, hrSq_lo, hC, hr1]
  have hinv_le : m₀⁻¹ + 1 / 8 ≤ (8 + m0Min) / (8 * m0Min) := by
    have h1 : m₀⁻¹ ≤ m0Min⁻¹ := inv_anti₀ hm0Min hm0_lo
    have hr : m0Min⁻¹ + 1 / 8 = (8 + m0Min) / (8 * m0Min) := by field_simp [hm0Min.ne']
    linarith only [h1, hr]
  have hstep2 : (1 / 32 : ℝ) * rSq ≤ ((8 + m0Min) / (8 * m0Min)) * P ^ 2 :=
    hstep1.trans (mul_le_mul_of_nonneg_right hinv_le (sq_nonneg P))
  have hP2 : (m0Min / (4 * (8 + m0Min))) * rSq ≤ P ^ 2 := by
    have hpos : 0 < 8 * m0Min / (8 + m0Min) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hstep2 hpos.le
    have hrL : (8 * m0Min / (8 + m0Min)) * ((1 / 32 : ℝ) * rSq) =
        (m0Min / (4 * (8 + m0Min))) * rSq := by
      field_simp [show (8 + m0Min : ℝ) ≠ 0 by linarith only [hm0Min]]; ring
    have hrR : (8 * m0Min / (8 + m0Min)) * (((8 + m0Min) / (8 * m0Min)) * P ^ 2) = P ^ 2 := by
      field_simp [hm0Min.ne', show (8 + m0Min : ℝ) ≠ 0 by linarith only [hm0Min]]
    linarith only [h1, hrL, hrR]
  have hsq : (Real.sqrt (m0Min / (4 * (8 + m0Min))) * Real.sqrt rSq) ^ 2 ≤ |P| ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hrSq_nn]
    exact hP2
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (abs_nonneg P)] at hrt

/-- Private helper: when $A(q_0) \ge 0$, the reduced Hamiltonian yields the upper local energy
bound $r^2(q_0) \le 4(1 + m_H^{-1})\mu A(q_0)^2$. -/
private lemma orbit_rSq_upper_of_nonneg {mH m₀ μ β C_loc A P rSq : ℝ}
    (_hmH : 0 < mH) (hm0_pos : 0 < m₀) (hm0_le : m₀ ≤ mH⁻¹) (hμ_pos : 0 < μ) (hβ_pos : 0 < β)
    (hrSq_nn : 0 ≤ rSq) (hA_nn : 0 ≤ A) (hmHCμ : mH⁻¹ * C_loc * μ ≤ 1 / 4)
    (hrSq_lo : (1 / 2 : ℝ) * rSq ≤ μ * A ^ 2 + P ^ 2)
    (hHam : |m₀⁻¹ * P ^ 2 - μ * A ^ 2 + β * A ^ 3| ≤ C_loc * μ * rSq) :
    rSq ≤ 4 * (1 + mH⁻¹) * μ * A ^ 2 := by
  have hup := (le_abs_self _).trans hHam
  have hβA3 : 0 ≤ β * A ^ 3 := mul_nonneg hβ_pos.le (pow_nonneg hA_nn 3)
  have hP2_div : m₀⁻¹ * P ^ 2 ≤ μ * A ^ 2 + C_loc * μ * rSq := by linarith only [hup, hβA3]
  have hP2 : P ^ 2 ≤ mH⁻¹ * μ * A ^ 2 + mH⁻¹ * C_loc * μ * rSq := by
    have h1 := mul_le_mul_of_nonneg_left hP2_div hm0_pos.le
    have hr : m₀ * (m₀⁻¹ * P ^ 2) = P ^ 2 := by field_simp [hm0_pos.ne']
    have h2 : m₀ * (μ * A ^ 2 + C_loc * μ * rSq) ≤ mH⁻¹ * (μ * A ^ 2 + C_loc * μ * rSq) := by
      have hC_nn : 0 ≤ C_loc * μ * rSq := (abs_nonneg _).trans hHam
      exact mul_le_mul_of_nonneg_right hm0_le (by linarith only [show 0 ≤ μ * A ^ 2 by positivity,
        hC_nn])
    have hr2 : mH⁻¹ * (μ * A ^ 2 + C_loc * μ * rSq) =
        mH⁻¹ * μ * A ^ 2 + mH⁻¹ * C_loc * μ * rSq := by ring
    linarith only [h1, hr, h2, hr2]
  have hcut := mul_le_mul_of_nonneg_right hmHCμ hrSq_nn
  have hr3 : (1 + mH⁻¹) * μ * A ^ 2 = μ * A ^ 2 + mH⁻¹ * μ * A ^ 2 := by ring
  linarith only [hrSq_lo, hP2, hcut, hr3]

/-- Private helper: relative and global unit-step increment bounds on $A$ when $A(q_0) \ge 0$. -/
private lemma orbit_amp_step_of_nonneg {mH m₀ μ β C_loc rSq A₀ At P : ℝ}
    (hmH : 0 < mH) (hm0_pos : 0 < m₀) (hm0_le : m₀ ≤ mH⁻¹) (hμ_pos : 0 < μ) (hβ_pos : 0 < β)
    (hCloc_pos : 0 < C_loc) (hrSq_nn : 0 ≤ rSq) (hA0_nn : 0 ≤ A₀) (hA0_hi : A₀ ≤ (4 / β) * μ)
    (hmHCμ : mH⁻¹ * C_loc * μ ≤ 1 / 4)
    (hCKr : C_loc * (2 * Real.sqrt (1 + mH⁻¹)) * Real.sqrt μ ≤ 1 / 64)
    (hrSq_lo : (1 / 2 : ℝ) * rSq ≤ μ * A₀ ^ 2 + P ^ 2)
    (hHam : |m₀⁻¹ * P ^ 2 - μ * A₀ ^ 2 + β * A₀ ^ 3| ≤ C_loc * μ * rSq)
    (hinc : |At - A₀| ≤ C_loc * Real.sqrt rSq) :
    |At - A₀| ≤ (1 / 64 : ℝ) * A₀ ∧ |At - A₀| ≤ (1 / 16 : ℝ) * (μ / β) := by
  have hrSq_up := orbit_rSq_upper_of_nonneg hmH hm0_pos hm0_le hμ_pos hβ_pos hrSq_nn hA0_nn
    hmHCμ hrSq_lo hHam
  have hsqrt : Real.sqrt rSq ≤ 2 * Real.sqrt (1 + mH⁻¹) * Real.sqrt μ * A₀ := by
    have hsq : rSq ≤ (2 * Real.sqrt (1 + mH⁻¹) * Real.sqrt μ * A₀) ^ 2 := by
      have hr : (2 * Real.sqrt (1 + mH⁻¹) * Real.sqrt μ * A₀) ^ 2 =
          4 * (Real.sqrt (1 + mH⁻¹)) ^ 2 * (Real.sqrt μ) ^ 2 * A₀ ^ 2 := by ring
      rw [hr, Real.sq_sqrt (by positivity), Real.sq_sqrt hμ_pos.le]
      exact hrSq_up
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hrel : |At - A₀| ≤ (1 / 64 : ℝ) * A₀ := by
    have h1 := hinc.trans (mul_le_mul_of_nonneg_left hsqrt hCloc_pos.le)
    have h2 := mul_le_mul_of_nonneg_right hCKr hA0_nn
    have hr : C_loc * (2 * Real.sqrt (1 + mH⁻¹) * Real.sqrt μ * A₀) =
        C_loc * (2 * Real.sqrt (1 + mH⁻¹)) * Real.sqrt μ * A₀ := by ring
    linarith only [h1, h2, hr]
  have hglob : |At - A₀| ≤ (1 / 16 : ℝ) * (μ / β) := by
    have h1 := hrel.trans (mul_le_mul_of_nonneg_left hA0_hi (by norm_num : (0 : ℝ) ≤ 1 / 64))
    have hr : (1 / 64 : ℝ) * ((4 / β) * μ) = (1 / 16 : ℝ) * (μ / β) := by ring
    linarith only [h1, hr]
  exact ⟨hrel, hglob⟩

/-- Private helper: at a crest point $P(q_*) = 0$ with $A(q_*) > 0$, the reduced Hamiltonian
gives $|\beta A(q_*) - \mu| \le 4(1 + m_H^{-1}) C_{\mathrm{loc}} \mu^2$ and
$A(q_*) \in [\frac{15}{16}\frac{\mu}{\beta}, \frac{17}{16}\frac{\mu}{\beta}]$. -/
private lemma orbit_crest_amp_bounds {mH m₀ μ β C_loc A P rSq : ℝ}
    (hmH : 0 < mH) (hm0_pos : 0 < m₀) (hm0_le : m₀ ≤ mH⁻¹) (hμ_pos : 0 < μ) (hβ_pos : 0 < β)
    (hCloc_pos : 0 < C_loc) (hrSq_nn : 0 ≤ rSq) (hA_pos : 0 < A) (hP0 : P = 0)
    (hmHCμ : mH⁻¹ * C_loc * μ ≤ 1 / 4) (h4Cμ : 4 * (1 + mH⁻¹) * C_loc * μ ≤ 1 / 16)
    (hrSq_lo : (1 / 2 : ℝ) * rSq ≤ μ * A ^ 2 + P ^ 2)
    (hHam : |m₀⁻¹ * P ^ 2 - μ * A ^ 2 + β * A ^ 3| ≤ C_loc * μ * rSq) :
    |β * A - μ| ≤ 4 * (1 + mH⁻¹) * C_loc * μ ^ 2 ∧
    (15 / 16 : ℝ) * (μ / β) ≤ A ∧ A ≤ (17 / 16 : ℝ) * (μ / β) := by
  have hrSq_up := orbit_rSq_upper_of_nonneg hmH hm0_pos hm0_le hμ_pos hβ_pos hrSq_nn hA_pos.le
    hmHCμ hrSq_lo hHam
  rw [hP0] at hHam
  have hfac : |m₀⁻¹ * (0 : ℝ) ^ 2 - μ * A ^ 2 + β * A ^ 3| = A ^ 2 * |β * A - μ| := by
    rw [show m₀⁻¹ * (0 : ℝ) ^ 2 - μ * A ^ 2 + β * A ^ 3 = A ^ 2 * (β * A - μ) by ring,
      abs_mul, abs_of_pos (sq_pos_of_pos hA_pos)]
  rw [hfac] at hHam
  have hmul : A ^ 2 * |β * A - μ| ≤ A ^ 2 * (4 * (1 + mH⁻¹) * C_loc * μ ^ 2) := by
    have h1 := hHam.trans (mul_le_mul_of_nonneg_left hrSq_up (by positivity))
    have hr : C_loc * μ * (4 * (1 + mH⁻¹) * μ * A ^ 2) =
        A ^ 2 * (4 * (1 + mH⁻¹) * C_loc * μ ^ 2) := by ring
    linarith only [h1, hr]
  have hdiff : |β * A - μ| ≤ 4 * (1 + mH⁻¹) * C_loc * μ ^ 2 :=
    le_of_mul_le_mul_left hmul (sq_pos_of_pos hA_pos)
  have h16 : |β * A - μ| ≤ (1 / 16 : ℝ) * μ := by
    have h1 := mul_le_mul_of_nonneg_right h4Cμ hμ_pos.le
    have hr : 4 * (1 + mH⁻¹) * C_loc * μ * μ = 4 * (1 + mH⁻¹) * C_loc * μ ^ 2 := by ring
    linarith only [hdiff, h1, hr]
  have hlo : (15 / 16 : ℝ) * (μ / β) ≤ A := by
    have h1 : (15 / 16 : ℝ) * μ ≤ β * A := by linarith only [(abs_le.mp h16).1]
    have h2 := div_le_div_of_nonneg_right h1 hβ_pos.le
    have hrL : (15 / 16 : ℝ) * μ / β = (15 / 16 : ℝ) * (μ / β) := by ring
    have hrR : β * A / β = A := mul_div_cancel_left₀ A hβ_pos.ne'
    linarith only [h2, hrL, hrR]
  have hhi : A ≤ (17 / 16 : ℝ) * (μ / β) := by
    have h1 : β * A ≤ (17 / 16 : ℝ) * μ := by linarith only [(abs_le.mp h16).2]
    have h2 := div_le_div_of_nonneg_right h1 hβ_pos.le
    have hrL : β * A / β = A := mul_div_cancel_left₀ A hβ_pos.ne'
    have hrR : (17 / 16 : ℝ) * μ / β = (17 / 16 : ℝ) * (μ / β) := by ring
    linarith only [h2, hrL, hrR]
  exact ⟨hdiff, hlo, hhi⟩

/-- Private helper: unit-step downward drift when $A(q_0) \le \frac{7}{8}(\mu/\beta)$ and
$P(q_0) < 0$. -/
private lemma orbit_step_down_of_P_neg {mH m0Min m₀ μ β C_loc : ℝ} {A P EA rSq : ℝ → ℝ} {q₀ : ℝ}
    (_hmH : 0 < mH) (hm0Min : 0 < m0Min) (hm0_lo : m0Min ≤ m₀) (hm0_le : m₀ ≤ mH⁻¹)
    (hμ_pos : 0 < μ) (hβ_pos : 0 < β) (hrSq_pos : 0 < rSq q₀)
    (hCμ : C_loc * μ ≤ 1 / 32)
    (hC_sq : C_loc * Real.sqrt μ ≤ Real.sqrt (m0Min / (4 * (8 + m0Min))) / 2)
    (hC_EA : C_loc * μ ≤ Real.sqrt (m0Min / (4 * (8 + m0Min))) / 4)
    (hP_cont : Continuous P) (hEA_cont : Continuous EA)
    (hdA : ∀ q : ℝ, HasDerivAt A ((P q + EA q) / m₀) q)
    (hA_le : A q₀ ≤ (7 / 8 : ℝ) * (μ / β)) (hP_neg : P q₀ < 0)
    (hrSq_lo : (1 / 2 : ℝ) * rSq q₀ ≤ μ * A q₀ ^ 2 + P q₀ ^ 2)
    (hHam : |m₀⁻¹ * P q₀ ^ 2 - μ * A q₀ ^ 2 + β * A q₀ ^ 3| ≤ C_loc * μ * rSq q₀)
    (hEA_int : (∫ t in q₀..(q₀ + 1), |EA t|) ≤ C_loc * μ * Real.sqrt (rSq q₀))
    (hP_inc : ∀ t ∈ Icc q₀ (q₀ + 1), |P t - P q₀| ≤ C_loc * Real.sqrt μ * Real.sqrt (rSq q₀)) :
    (∀ t ∈ Icc q₀ (q₀ + 1),
      P t ≤ -(Real.sqrt (m0Min / (4 * (8 + m0Min))) / 2) * Real.sqrt (rSq q₀)) ∧
    A (q₀ + 1) ≤ A q₀ - (Real.sqrt (m0Min / (4 * (8 + m0Min))) * mH / 4) *
      Real.sqrt (rSq q₀) := by
  let c₀ : ℝ := Real.sqrt (m0Min / (4 * (8 + m0Min)))
  have hm0_pos : 0 < m₀ := hm0Min.trans_le hm0_lo
  have hP0_abs := orbit_momentum_lower_bound hm0Min hm0_lo hμ_pos hβ_pos hrSq_pos.le hCμ hA_le
    hrSq_lo hHam
  rw [abs_of_neg hP_neg] at hP0_abs
  have hP_step : ∀ t ∈ Icc q₀ (q₀ + 1), P t ≤ -(c₀ / 2) * Real.sqrt (rSq q₀) := fun t ht ↦ by
    have h1 := (le_abs_self _).trans (hP_inc t ht)
    have h2 := mul_le_mul_of_nonneg_right hC_sq (Real.sqrt_nonneg (rSq q₀))
    linarith only [hP0_abs, h1, h2]
  refine ⟨hP_step, ?_⟩
  have hftc := integral_eq_sub_of_hasDerivAt (a := q₀) (b := q₀ + 1) (fun x _ ↦ hdA x)
    (((hP_cont.add hEA_cont).div_const m₀).intervalIntegrable q₀ (q₀ + 1))
  have hInt_P : (∫ t in q₀..(q₀ + 1), P t) ≤ -(c₀ / 2) * Real.sqrt (rSq q₀) := by
    have hle : q₀ ≤ q₀ + 1 := by linarith
    calc (∫ t in q₀..(q₀ + 1), P t)
        ≤ ∫ _ in q₀..(q₀ + 1), (-(c₀ / 2) * Real.sqrt (rSq q₀)) :=
          integral_mono_on hle (hP_cont.intervalIntegrable _ _) intervalIntegrable_const hP_step
      _ = -(c₀ / 2) * Real.sqrt (rSq q₀) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hInt_EA : (∫ t in q₀..(q₀ + 1), EA t) ≤ (c₀ / 4) * Real.sqrt (rSq q₀) := by
    have h1 : (∫ t in q₀..(q₀ + 1), EA t) ≤ ∫ t in q₀..(q₀ + 1), |EA t| :=
      integral_mono_on (by linarith) (hEA_cont.intervalIntegrable _ _)
        (hEA_cont.abs.intervalIntegrable _ _) fun t _ ↦ le_abs_self (EA t)
    have h2 := mul_le_mul_of_nonneg_right hC_EA (Real.sqrt_nonneg (rSq q₀))
    linarith only [h1, hEA_int, h2]
  have hsum : (∫ t in q₀..(q₀ + 1), (P t + EA t)) ≤ -(c₀ / 4) * Real.sqrt (rSq q₀) := by
    rw [integral_add (hP_cont.intervalIntegrable _ _) (hEA_cont.intervalIntegrable _ _)]
    linarith only [hInt_P, hInt_EA]
  have hdiv_eq : A (q₀ + 1) - A q₀ = m₀⁻¹ * ∫ t in q₀..(q₀ + 1), (P t + EA t) := by
    rw [← hftc]
    simp only [div_eq_mul_inv, mul_comm _ m₀⁻¹]
    exact intervalIntegral.integral_const_mul m₀⁻¹ (fun x ↦ P x + EA x)
  have hmH_le_inv : mH ≤ m₀⁻¹ := by
    have h1 := inv_anti₀ hm0_pos hm0_le
    rwa [inv_inv] at h1
  have hstep1 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm0_pos.le)
  have hstep2 := mul_le_mul_of_nonneg_right hmH_le_inv
    (show (0 : ℝ) ≤ (c₀ / 4) * Real.sqrt (rSq q₀) by positivity)
  have hr1 : m₀⁻¹ * (-(c₀ / 4) * Real.sqrt (rSq q₀)) =
      -(m₀⁻¹ * ((c₀ / 4) * Real.sqrt (rSq q₀))) := by ring
  have hr2 : mH * ((c₀ / 4) * Real.sqrt (rSq q₀)) = (c₀ * mH / 4) * Real.sqrt (rSq q₀) := by ring
  linarith only [hdiv_eq, hstep1, hstep2, hr1, hr2]

/-- Private helper: unit-step upward drift when $A(q_0) \le \frac{7}{8}(\mu/\beta)$ and
$P(q_0) > 0$. -/
private lemma orbit_step_up_of_P_pos {mH m0Min m₀ μ β C_loc : ℝ} {A P EA rSq : ℝ → ℝ} {q₀ : ℝ}
    (_hmH : 0 < mH) (hm0Min : 0 < m0Min) (hm0_lo : m0Min ≤ m₀) (hm0_le : m₀ ≤ mH⁻¹)
    (hμ_pos : 0 < μ) (hβ_pos : 0 < β) (hrSq_pos : 0 < rSq q₀)
    (hCμ : C_loc * μ ≤ 1 / 32)
    (hC_sq : C_loc * Real.sqrt μ ≤ Real.sqrt (m0Min / (4 * (8 + m0Min))) / 2)
    (hC_EA : C_loc * μ ≤ Real.sqrt (m0Min / (4 * (8 + m0Min))) / 4)
    (hP_cont : Continuous P) (hEA_cont : Continuous EA)
    (hdA : ∀ q : ℝ, HasDerivAt A ((P q + EA q) / m₀) q)
    (hA_le : A q₀ ≤ (7 / 8 : ℝ) * (μ / β)) (hP_pos : 0 < P q₀)
    (hrSq_lo : (1 / 2 : ℝ) * rSq q₀ ≤ μ * A q₀ ^ 2 + P q₀ ^ 2)
    (hHam : |m₀⁻¹ * P q₀ ^ 2 - μ * A q₀ ^ 2 + β * A q₀ ^ 3| ≤ C_loc * μ * rSq q₀)
    (hEA_int : (∫ t in q₀..(q₀ + 1), |EA t|) ≤ C_loc * μ * Real.sqrt (rSq q₀))
    (hP_inc : ∀ t ∈ Icc q₀ (q₀ + 1), |P t - P q₀| ≤ C_loc * Real.sqrt μ * Real.sqrt (rSq q₀)) :
    (∀ t ∈ Icc q₀ (q₀ + 1),
      (Real.sqrt (m0Min / (4 * (8 + m0Min))) / 2) * Real.sqrt (rSq q₀) ≤ P t) ∧
    A q₀ + (Real.sqrt (m0Min / (4 * (8 + m0Min))) * mH / 4) * Real.sqrt (rSq q₀) ≤
      A (q₀ + 1) := by
  let c₀ : ℝ := Real.sqrt (m0Min / (4 * (8 + m0Min)))
  have hm0_pos : 0 < m₀ := hm0Min.trans_le hm0_lo
  have hP0_abs := orbit_momentum_lower_bound hm0Min hm0_lo hμ_pos hβ_pos hrSq_pos.le hCμ hA_le
    hrSq_lo hHam
  rw [abs_of_pos hP_pos] at hP0_abs
  have hP_step : ∀ t ∈ Icc q₀ (q₀ + 1), (c₀ / 2) * Real.sqrt (rSq q₀) ≤ P t := fun t ht ↦ by
    have h1 := neg_le_of_abs_le (hP_inc t ht)
    have h2 := mul_le_mul_of_nonneg_right hC_sq (Real.sqrt_nonneg (rSq q₀))
    linarith only [hP0_abs, h1, h2]
  refine ⟨hP_step, ?_⟩
  have hftc := integral_eq_sub_of_hasDerivAt (a := q₀) (b := q₀ + 1) (fun x _ ↦ hdA x)
    (((hP_cont.add hEA_cont).div_const m₀).intervalIntegrable q₀ (q₀ + 1))
  have hInt_P : (c₀ / 2) * Real.sqrt (rSq q₀) ≤ ∫ t in q₀..(q₀ + 1), P t := by
    have hle : q₀ ≤ q₀ + 1 := by linarith
    calc (c₀ / 2) * Real.sqrt (rSq q₀)
        = ∫ _ in q₀..(q₀ + 1), (c₀ / 2) * Real.sqrt (rSq q₀) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ t in q₀..(q₀ + 1), P t :=
          integral_mono_on hle intervalIntegrable_const (hP_cont.intervalIntegrable _ _) hP_step
  have hInt_EA : -(c₀ / 4) * Real.sqrt (rSq q₀) ≤ ∫ t in q₀..(q₀ + 1), EA t := by
    have h1 : -(∫ t in q₀..(q₀ + 1), |EA t|) ≤ ∫ t in q₀..(q₀ + 1), EA t := by
      have habs :=
        intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := EA)
          (by linarith : q₀ ≤ q₀ + 1)
      exact neg_le_of_abs_le habs
    have h2 := mul_le_mul_of_nonneg_right hC_EA (Real.sqrt_nonneg (rSq q₀))
    linarith only [h1, hEA_int, h2]
  have hsum : (c₀ / 4) * Real.sqrt (rSq q₀) ≤ ∫ t in q₀..(q₀ + 1), (P t + EA t) := by
    rw [integral_add (hP_cont.intervalIntegrable _ _) (hEA_cont.intervalIntegrable _ _)]
    linarith only [hInt_P, hInt_EA]
  have hdiv_eq : A (q₀ + 1) - A q₀ = m₀⁻¹ * ∫ t in q₀..(q₀ + 1), (P t + EA t) := by
    rw [← hftc]
    simp only [div_eq_mul_inv, mul_comm _ m₀⁻¹]
    exact intervalIntegral.integral_const_mul m₀⁻¹ (fun x ↦ P x + EA x)
  have hmH_le_inv : mH ≤ m₀⁻¹ := by
    have h1 := inv_anti₀ hm0_pos hm0_le
    rwa [inv_inv] at h1
  have hstep1 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm0_pos.le)
  have hstep2 := mul_le_mul_of_nonneg_right hmH_le_inv
    (show (0 : ℝ) ≤ (c₀ / 4) * Real.sqrt (rSq q₀) by positivity)
  have hr2 : mH * ((c₀ / 4) * Real.sqrt (rSq q₀)) = (c₀ * mH / 4) * Real.sqrt (rSq q₀) := by ring
  linarith only [hdiv_eq, hstep1, hstep2, hr2]

/-- Private helper: high-amplitude unit-step downward momentum drift when
$A(q_0) \ge \frac{3}{4}(\mu/\beta)$. -/
private lemma orbit_high_amp_P_drift {mH m₀ μ β C_loc : ℝ} {A P EP rSq : ℝ → ℝ} {q₀ : ℝ}
    (hmH : 0 < mH) (hm0_pos : 0 < m₀) (hm0_le : m₀ ≤ mH⁻¹) (hμ_pos : 0 < μ) (hβ_pos : 0 < β)
    (hCloc_pos : 0 < C_loc) (hrSq_nn : 0 ≤ rSq q₀)
    (hmHCμ : mH⁻¹ * C_loc * μ ≤ 1 / 4)
    (hCKr : C_loc * (2 * Real.sqrt (1 + mH⁻¹)) * Real.sqrt μ ≤ 1 / 64)
    (h4CKr : 4 * C_loc * (2 * Real.sqrt (1 + mH⁻¹)) * μ ≤ 11 / 1024)
    (hA_cont : Continuous A) (hEP_cont : Continuous EP)
    (hdP : ∀ q : ℝ, HasDerivAt P (μ * A q - (3 / 2 : ℝ) * β * A q ^ 2 + EP q) q)
    (hA0_lo : (3 / 4 : ℝ) * (μ / β) ≤ A q₀) (hA0_hi : A q₀ ≤ (4 / β) * μ)
    (hrSq_lo : (1 / 2 : ℝ) * rSq q₀ ≤ μ * A q₀ ^ 2 + P q₀ ^ 2)
    (hHam : |m₀⁻¹ * P q₀ ^ 2 - μ * A q₀ ^ 2 + β * A q₀ ^ 3| ≤ C_loc * μ * rSq q₀)
    (hEP_int : (∫ t in q₀..(q₀ + 1), |EP t|) ≤ C_loc * μ * Real.sqrt μ * Real.sqrt (rSq q₀))
    (hA_inc : ∀ t ∈ Icc q₀ (q₀ + 1), |A t - A q₀| ≤ C_loc * Real.sqrt (rSq q₀)) :
    P (q₀ + 1) ≤ P q₀ - (11 / 1024 : ℝ) * (μ ^ 2 / β) := by
  have hA0_nn : 0 ≤ A q₀ := le_trans (by positivity) hA0_lo
  have hA_on : ∀ t ∈ Icc q₀ (q₀ + 1), (11 / 16 : ℝ) * (μ / β) ≤ A t := fun t ht ↦ by
    have hglob := (orbit_amp_step_of_nonneg hmH hm0_pos hm0_le hμ_pos hβ_pos hCloc_pos hrSq_nn
      hA0_nn hA0_hi hmHCμ hCKr hrSq_lo hHam (hA_inc t ht)).2
    linarith only [hA0_lo, (abs_le.mp hglob).1]
  have hdrift_pt : ∀ t ∈ Icc q₀ (q₀ + 1),
      μ * A t - (3 / 2 : ℝ) * β * A t ^ 2 ≤ -(11 / 512 : ℝ) * (μ ^ 2 / β) := fun t ht ↦ by
    have hAt := hA_on t ht
    have hβAt : (11 / 16 : ℝ) * μ ≤ β * A t := by
      have h1 := mul_le_mul_of_nonneg_left hAt hβ_pos.le
      have hr : β * ((11 / 16 : ℝ) * (μ / β)) = (11 / 16 : ℝ) * μ := by field_simp [hβ_pos.ne']
      linarith only [h1, hr]
    have hfac : μ - (3 / 2 : ℝ) * β * A t ≤ -(1 / 32 : ℝ) * μ := by linarith only [hβAt]
    have h1 := mul_le_mul_of_nonneg_left hfac (le_trans (by positivity) hAt)
    have h2 := mul_le_mul_of_nonneg_right hAt (show (0 : ℝ) ≤ (1 / 32 : ℝ) * μ by positivity)
    have hr1 : A t * (μ - (3 / 2 : ℝ) * β * A t) = μ * A t - (3 / 2 : ℝ) * β * A t ^ 2 := by ring
    have hr2 : A t * (-(1 / 32 : ℝ) * μ) = -(A t * ((1 / 32 : ℝ) * μ)) := by ring
    have hr3 : (11 / 16 : ℝ) * (μ / β) * ((1 / 32 : ℝ) * μ) = (11 / 512 : ℝ) * (μ ^ 2 / β) := by
      ring
    linarith only [h1, h2, hr1, hr2, hr3]
  have hrSq_up := orbit_rSq_upper_of_nonneg hmH hm0_pos hm0_le hμ_pos hβ_pos hrSq_nn hA0_nn
    hmHCμ hrSq_lo hHam
  have hsqrt : Real.sqrt (rSq q₀) ≤ 4 * (2 * Real.sqrt (1 + mH⁻¹)) * Real.sqrt μ * (μ / β) := by
    have hsq : rSq q₀ ≤ (2 * Real.sqrt (1 + mH⁻¹) * Real.sqrt μ * A q₀) ^ 2 := by
      have hr : (2 * Real.sqrt (1 + mH⁻¹) * Real.sqrt μ * A q₀) ^ 2 =
          4 * (Real.sqrt (1 + mH⁻¹)) ^ 2 * (Real.sqrt μ) ^ 2 * A q₀ ^ 2 := by ring
      rw [hr, Real.sq_sqrt (by positivity), Real.sq_sqrt hμ_pos.le]
      exact hrSq_up
    have h1 := (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have h2 := mul_le_mul_of_nonneg_left hA0_hi (by positivity :
      (0 : ℝ) ≤ 2 * Real.sqrt (1 + mH⁻¹) * Real.sqrt μ)
    have hr : 2 * Real.sqrt (1 + mH⁻¹) * Real.sqrt μ * ((4 / β) * μ) =
        4 * (2 * Real.sqrt (1 + mH⁻¹)) * Real.sqrt μ * (μ / β) := by ring
    linarith only [h1, h2, hr]
  have hEP_le : (∫ t in q₀..(q₀ + 1), EP t) ≤ (11 / 1024 : ℝ) * (μ ^ 2 / β) := by
    have h1 : (∫ t in q₀..(q₀ + 1), EP t) ≤ ∫ t in q₀..(q₀ + 1), |EP t| :=
      integral_mono_on (by linarith) (hEP_cont.intervalIntegrable _ _)
        (hEP_cont.abs.intervalIntegrable _ _) fun t _ ↦ le_abs_self (EP t)
    have h2 := hEP_int.trans (mul_le_mul_of_nonneg_left hsqrt (by positivity))
    have hr : C_loc * μ * Real.sqrt μ * (4 * (2 * Real.sqrt (1 + mH⁻¹)) * Real.sqrt μ * (μ / β)) =
        (4 * C_loc * (2 * Real.sqrt (1 + mH⁻¹)) * μ) * (μ ^ 2 / β) := by
      calc C_loc * μ * Real.sqrt μ * (4 * (2 * Real.sqrt (1 + mH⁻¹)) * Real.sqrt μ * (μ / β))
          = 4 * C_loc * (2 * Real.sqrt (1 + mH⁻¹)) * μ * (Real.sqrt μ * Real.sqrt μ) *
              (μ / β) := by ring
        _ = 4 * C_loc * (2 * Real.sqrt (1 + mH⁻¹)) * μ * μ * (μ / β) := by
              rw [Real.mul_self_sqrt hμ_pos.le]
        _ = (4 * C_loc * (2 * Real.sqrt (1 + mH⁻¹)) * μ) * (μ ^ 2 / β) := by ring
    have h3 := mul_le_mul_of_nonneg_right h4CKr (show (0 : ℝ) ≤ μ ^ 2 / β by positivity)
    linarith only [h1, h2, hr, h3]
  have hftc := integral_eq_sub_of_hasDerivAt (a := q₀) (b := q₀ + 1) (fun x _ ↦ hdP x)
    ((((continuous_const.mul hA_cont).sub
      (continuous_const.mul (hA_cont.pow 2))).add hEP_cont).intervalIntegrable q₀ (q₀ + 1))
  have hInt_drift : (∫ t in q₀..(q₀ + 1), (μ * A t - (3 / 2 : ℝ) * β * A t ^ 2)) ≤
      -(11 / 512 : ℝ) * (μ ^ 2 / β) := by
    calc (∫ t in q₀..(q₀ + 1), (μ * A t - (3 / 2 : ℝ) * β * A t ^ 2))
        ≤ ∫ _ in q₀..(q₀ + 1), (-(11 / 512 : ℝ) * (μ ^ 2 / β)) :=
          integral_mono_on (by linarith)
            (((continuous_const.mul hA_cont).sub
              (continuous_const.mul (hA_cont.pow 2))).intervalIntegrable _ _)
            intervalIntegrable_const hdrift_pt
      _ = -(11 / 512 : ℝ) * (μ ^ 2 / β) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hdrift_int : IntervalIntegrable (fun t ↦ μ * A t - (3 / 2 : ℝ) * β * A t ^ 2)
      volume q₀ (q₀ + 1) :=
    ((continuous_const.mul hA_cont).sub
      (continuous_const.mul (hA_cont.pow 2))).intervalIntegrable _ _
  rw [integral_add hdrift_int (hEP_cont.intervalIntegrable _ _)] at hftc
  linarith only [hftc, hInt_drift, hEP_le]

/-- Private helper: Domino 1 (one-sided) — if $A(q_0) \le 0$ and $P(q_0) < 0$, then $A(q_0 + 1 + k)$
drifts linearly to $-\infty$, contradicting $|A| \le (4/\beta)\mu$. -/
private lemma orbit_domino1_contradiction {mH m0Min m₀ μ β C_loc : ℝ} {A P EA rSq : ℝ → ℝ} {q₀ : ℝ}
    (hmH : 0 < mH) (hm0Min : 0 < m0Min) (hm0_lo : m0Min ≤ m₀) (hm0_le : m₀ ≤ mH⁻¹)
    (hμ_pos : 0 < μ) (hβ_pos : 0 < β)
    (hCμ : C_loc * μ ≤ 1 / 32)
    (hC_sq : C_loc * Real.sqrt μ ≤ Real.sqrt (m0Min / (4 * (8 + m0Min))) / 2)
    (hC_EA : C_loc * μ ≤ Real.sqrt (m0Min / (4 * (8 + m0Min))) / 4)
    (hP_cont : Continuous P) (hEA_cont : Continuous EA)
    (hdA : ∀ q : ℝ, HasDerivAt A ((P q + EA q) / m₀) q)
    (hrSq_pos : ∀ q : ℝ, 0 < rSq q)
    (hA_bdd : ∀ q : ℝ, |A q| ≤ (4 / β) * μ)
    (hrSq_eq : ∀ q : ℝ, (1 / 2 : ℝ) * rSq q ≤ μ * A q ^ 2 + P q ^ 2 ∧
      μ * A q ^ 2 + P q ^ 2 ≤ (3 / 2 : ℝ) * rSq q)
    (hHam : ∀ q : ℝ, |m₀⁻¹ * P q ^ 2 - μ * A q ^ 2 + β * A q ^ 3| ≤ C_loc * μ * rSq q)
    (hEA_int : ∀ q : ℝ, (∫ t in q..(q + 1), |EA t|) ≤ C_loc * μ * Real.sqrt (rSq q))
    (hP_inc : ∀ q : ℝ, ∀ t ∈ Icc q (q + 1),
      |P t - P q| ≤ C_loc * Real.sqrt μ * Real.sqrt (rSq q))
    (hA0 : A q₀ ≤ 0) (hP0 : P q₀ < 0) :
    False := by
  let c₀ : ℝ := Real.sqrt (m0Min / (4 * (8 + m0Min)))
  have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr (by positivity)
  have hrSq0_pos : 0 < rSq q₀ := hrSq_pos q₀
  have hstep0 := orbit_step_down_of_P_neg hmH hm0Min hm0_lo hm0_le hμ_pos hβ_pos hrSq0_pos
    hCμ hC_sq hC_EA hP_cont hEA_cont hdA (hA0.trans (by positivity)) hP0 (hrSq_eq q₀).1 (hHam q₀)
    (hEA_int q₀) (hP_inc q₀)
  have hP1_neg : P (q₀ + 1) < 0 := lt_of_le_of_lt (hstep0.1 (q₀ + 1) ⟨by linarith, le_rfl⟩) (by
    have : 0 < (c₀ / 2) * Real.sqrt (rSq q₀) := by positivity
    linarith only [this])
  have hA1_neg : A (q₀ + 1) < 0 := by
    have : 0 < (c₀ * mH / 4) * Real.sqrt (rSq q₀) := by positivity
    linarith only [hA0, hstep0.2, this]
  let a₁ : ℝ := -A (q₀ + 1)
  have ha₁_pos : 0 < a₁ := by dsimp only [a₁]; linarith only [hA1_neg]
  let d : ℝ := (c₀ * mH / 4) * Real.sqrt ((2 / 3 : ℝ) * μ) * a₁
  have hd_pos : 0 < d := by positivity
  have hind : ∀ k : ℕ, P (q₀ + 1 + (k : ℝ)) < 0 ∧ A (q₀ + 1 + (k : ℝ)) ≤ -a₁ - (k : ℝ) * d := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, add_zero, zero_mul, sub_zero]
      exact ⟨hP1_neg, by dsimp only [a₁]; linarith⟩
    | succ k ih =>
      set qk : ℝ := q₀ + 1 + (k : ℝ)
      have hrSqk_pos : 0 < rSq qk := hrSq_pos qk
      have hAk_le : A qk ≤ -a₁ := by
        have hkd : 0 ≤ (k : ℝ) * d := mul_nonneg (Nat.cast_nonneg k) hd_pos.le
        linarith only [ih.2, hkd]
      have hstepk := orbit_step_down_of_P_neg hmH hm0Min hm0_lo hm0_le hμ_pos hβ_pos hrSqk_pos
        hCμ hC_sq hC_EA hP_cont hEA_cont hdA
        (by linarith only [hAk_le, ha₁_pos, show (0 : ℝ) < (7 / 8 : ℝ) * (μ / β) by positivity])
        ih.1 (hrSq_eq qk).1 (hHam qk) (hEA_int qk) (hP_inc qk)
      have hsq_rt : Real.sqrt ((2 / 3 : ℝ) * μ) * a₁ ≤ Real.sqrt (rSq qk) := by
        have hA2 : a₁ ^ 2 ≤ A qk ^ 2 := by
          have h1 : a₁ ≤ -A qk := by linarith only [hAk_le]
          have h2 := pow_le_pow_left₀ ha₁_pos.le h1 2
          linarith only [h2, show (-A qk) ^ 2 = A qk ^ 2 by ring]
        have hr1 : (2 / 3 : ℝ) * μ * a₁ ^ 2 ≤ rSq qk := by
          have h1 := mul_le_mul_of_nonneg_left hA2 (show (0 : ℝ) ≤ μ by positivity)
          have hP2 : 0 ≤ P qk ^ 2 := sq_nonneg _
          linarith only [(hrSq_eq qk).2, h1, hP2]
        have hsq : (Real.sqrt ((2 / 3 : ℝ) * μ) * a₁) ^ 2 ≤ rSq qk := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hr1
        exact (Real.sqrt_le_sqrt hsq).trans' (Real.sqrt_sq (by positivity)).ge
      have hq_eq : q₀ + 1 + ((k + 1 : ℕ) : ℝ) = qk + 1 := by
        dsimp only [qk]; push_cast; ring
      rw [hq_eq]
      refine ⟨lt_of_le_of_lt (hstepk.1 (qk + 1) ⟨by linarith, le_rfl⟩) (by
          have : 0 < (c₀ / 2) * Real.sqrt (rSq qk) := by positivity
          linarith only [this]), ?_⟩
      have hdm := mul_le_mul_of_nonneg_left hsq_rt (show (0 : ℝ) ≤ c₀ * mH / 4 by positivity)
      have hcast : ((k + 1 : ℕ) : ℝ) * d = (k : ℝ) * d + d := by push_cast; ring
      have hd_eq : (c₀ * mH / 4) * (Real.sqrt ((2 / 3 : ℝ) * μ) * a₁) = d := by
        dsimp only [d]; ring
      linarith only [ih.2, hstepk.2, hdm, hcast, hd_eq]
  obtain ⟨k, hk⟩ := exists_nat_gt ((4 / β) * μ / d)
  have hkd : (4 / β) * μ < (k : ℝ) * d := (div_lt_iff₀ hd_pos).mp hk
  have hAk := (hind k).2
  have hlo := (abs_le.mp (hA_bdd (q₀ + 1 + (k : ℝ)))).1
  linarith only [hAk, hlo, hkd, ha₁_pos]

/-- Private helper: Domino 2 (one-sided) — if $A > 0$ and $P > 0$ everywhere on $\mathbb{R}$,
then $A$ enters $[\frac{3}{4}(\mu/\beta), \infty)$ and $P$ subsequently drifts to $-\infty$,
contradicting $P > 0$. -/
private lemma orbit_domino2_contradiction {mH m0Min m₀ μ β C_loc : ℝ} {A P EA EP rSq : ℝ → ℝ}
    (hmH : 0 < mH) (hm0Min : 0 < m0Min) (hm0_lo : m0Min ≤ m₀) (hm0_le : m₀ ≤ mH⁻¹)
    (hμ_pos : 0 < μ) (hβ_pos : 0 < β) (hCloc_pos : 0 < C_loc)
    (hCμ : C_loc * μ ≤ 1 / 32) (hmHCμ : mH⁻¹ * C_loc * μ ≤ 1 / 4)
    (hCKr : C_loc * (2 * Real.sqrt (1 + mH⁻¹)) * Real.sqrt μ ≤ 1 / 64)
    (h4CKr : 4 * C_loc * (2 * Real.sqrt (1 + mH⁻¹)) * μ ≤ 11 / 1024)
    (hC_sq : C_loc * Real.sqrt μ ≤ Real.sqrt (m0Min / (4 * (8 + m0Min))) / 2)
    (hC_EA : C_loc * μ ≤ Real.sqrt (m0Min / (4 * (8 + m0Min))) / 4)
    (hA_cont : Continuous A) (hP_cont : Continuous P)
    (hEA_cont : Continuous EA) (hEP_cont : Continuous EP)
    (hdA : ∀ q : ℝ, HasDerivAt A ((P q + EA q) / m₀) q)
    (hdP : ∀ q : ℝ, HasDerivAt P (μ * A q - (3 / 2 : ℝ) * β * A q ^ 2 + EP q) q)
    (hrSq_pos : ∀ q : ℝ, 0 < rSq q)
    (hA_pos : ∀ q : ℝ, 0 < A q) (hP_pos : ∀ q : ℝ, 0 < P q)
    (hA_bdd : ∀ q : ℝ, |A q| ≤ (4 / β) * μ)
    (hrSq_eq : ∀ q : ℝ, (1 / 2 : ℝ) * rSq q ≤ μ * A q ^ 2 + P q ^ 2 ∧
      μ * A q ^ 2 + P q ^ 2 ≤ (3 / 2 : ℝ) * rSq q)
    (hHam : ∀ q : ℝ, |m₀⁻¹ * P q ^ 2 - μ * A q ^ 2 + β * A q ^ 3| ≤ C_loc * μ * rSq q)
    (hEA_int : ∀ q : ℝ, (∫ t in q..(q + 1), |EA t|) ≤ C_loc * μ * Real.sqrt (rSq q))
    (hEP_int : ∀ q : ℝ, (∫ t in q..(q + 1), |EP t|) ≤
      C_loc * μ * Real.sqrt μ * Real.sqrt (rSq q))
    (hA_inc : ∀ q : ℝ, ∀ t ∈ Icc q (q + 1), |A t - A q| ≤ C_loc * Real.sqrt (rSq q))
    (hP_inc : ∀ q : ℝ, ∀ t ∈ Icc q (q + 1),
      |P t - P q| ≤ C_loc * Real.sqrt μ * Real.sqrt (rSq q)) :
    False := by
  let c₀ : ℝ := Real.sqrt (m0Min / (4 * (8 + m0Min)))
  have hm0_pos : 0 < m₀ := hm0Min.trans_le hm0_lo
  have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr (by positivity)
  have hex_hi : ∃ q₁ : ℝ, (3 / 4 : ℝ) * (μ / β) ≤ A q₁ := by
    by_contra hnot
    push Not at hnot
    let a₀ : ℝ := A 0
    have ha₀_pos : 0 < a₀ := hA_pos 0
    let d : ℝ := (c₀ * mH / 4) * Real.sqrt ((2 / 3 : ℝ) * μ) * a₀
    have hd_pos : 0 < d := by positivity
    have hind : ∀ k : ℕ, a₀ + (k : ℝ) * d ≤ A (k : ℝ) := by
      intro k
      induction k with
      | zero => simp [a₀]
      | succ k ih =>
        have hAk_ge : a₀ ≤ A (k : ℝ) := by
          have hkd : 0 ≤ (k : ℝ) * d := mul_nonneg (Nat.cast_nonneg k) hd_pos.le
          linarith only [ih, hkd]
        have hstep := orbit_step_up_of_P_pos hmH hm0Min hm0_lo hm0_le hμ_pos hβ_pos
          (hrSq_pos (k : ℝ)) hCμ hC_sq hC_EA hP_cont hEA_cont hdA
          ((hnot (k : ℝ)).le.trans (by
            have : (0 : ℝ) < μ / β := by positivity
            linarith only [this]))
          (hP_pos (k : ℝ)) (hrSq_eq (k : ℝ)).1 (hHam (k : ℝ))
          (hEA_int (k : ℝ)) (hP_inc (k : ℝ))
        have hsq_rt : Real.sqrt ((2 / 3 : ℝ) * μ) * a₀ ≤ Real.sqrt (rSq (k : ℝ)) := by
          have hA2 : a₀ ^ 2 ≤ A (k : ℝ) ^ 2 := pow_le_pow_left₀ ha₀_pos.le hAk_ge 2
          have hr1 : (2 / 3 : ℝ) * μ * a₀ ^ 2 ≤ rSq (k : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_left hA2 hμ_pos.le
            have hP2 : 0 ≤ P (k : ℝ) ^ 2 := sq_nonneg _
            linarith only [(hrSq_eq (k : ℝ)).2, h1, hP2]
          have hsq : (Real.sqrt ((2 / 3 : ℝ) * μ) * a₀) ^ 2 ≤ rSq (k : ℝ) := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hr1
          exact (Real.sqrt_le_sqrt hsq).trans' (Real.sqrt_sq (by positivity)).ge
        have hdm := mul_le_mul_of_nonneg_left hsq_rt (show (0 : ℝ) ≤ c₀ * mH / 4 by positivity)
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        have hcastd : ((k + 1 : ℕ) : ℝ) * d = (k : ℝ) * d + d := by push_cast; ring
        have hd_eq : (c₀ * mH / 4) * (Real.sqrt ((2 / 3 : ℝ) * μ) * a₀) = d := by
          dsimp only [d]; ring
        rw [hcast]
        linarith only [ih, hstep.2, hdm, hcastd, hd_eq]
    obtain ⟨k, hk⟩ := exists_nat_gt ((3 / 4 : ℝ) * (μ / β) / d)
    have hkd : (3 / 4 : ℝ) * (μ / β) < (k : ℝ) * d := (div_lt_iff₀ hd_pos).mp hk
    linarith only [hind k, hnot (k : ℝ), hkd, ha₀_pos]
  obtain ⟨q₁, hq₁⟩ := hex_hi
  have hind2 : ∀ k : ℕ, (3 / 4 : ℝ) * (μ / β) ≤ A (q₁ + (k : ℝ)) ∧
      P (q₁ + (k : ℝ)) ≤ P q₁ - (k : ℝ) * ((11 / 1024 : ℝ) * (μ ^ 2 / β)) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, add_zero, zero_mul, sub_zero]
      exact ⟨hq₁, le_rfl⟩
    | succ k ih =>
      set qk : ℝ := q₁ + (k : ℝ)
      have hAk_hi : A qk ≤ (4 / β) * μ := (abs_le.mp (hA_bdd qk)).2
      have hP_drift := orbit_high_amp_P_drift hmH hm0_pos hm0_le hμ_pos hβ_pos hCloc_pos
        (hrSq_pos qk).le hmHCμ hCKr h4CKr hA_cont hEP_cont hdP ih.1 hAk_hi (hrSq_eq qk).1
        (hHam qk) (hEP_int qk) (hA_inc qk)
      have hA_next : (3 / 4 : ℝ) * (μ / β) ≤ A (qk + 1) := by
        rcases le_or_gt (A qk) ((7 / 8 : ℝ) * (μ / β)) with hle | hgt
        · have hup := orbit_step_up_of_P_pos hmH hm0Min hm0_lo hm0_le hμ_pos hβ_pos (hrSq_pos qk)
            hCμ hC_sq hC_EA hP_cont hEA_cont hdA hle (hP_pos qk) (hrSq_eq qk).1 (hHam qk)
            (hEA_int qk) (hP_inc qk)
          have hpos_step : 0 ≤ (c₀ * mH / 4) * Real.sqrt (rSq qk) := by positivity
          linarith only [ih.1, hup.2, hpos_step]
        · have hglob := (orbit_amp_step_of_nonneg hmH hm0_pos hm0_le hμ_pos hβ_pos hCloc_pos
            (hrSq_pos qk).le (hA_pos qk).le hAk_hi hmHCμ hCKr (hrSq_eq qk).1 (hHam qk)
            (hA_inc qk (qk + 1) ⟨by linarith, le_rfl⟩)).2
          linarith only [hgt, (abs_le.mp hglob).1, show (0 : ℝ) < μ / β by positivity]
      have hq_eq : q₁ + ((k + 1 : ℕ) : ℝ) = qk + 1 := by dsimp only [qk]; push_cast; ring
      have hcast : ((k + 1 : ℕ) : ℝ) * ((11 / 1024 : ℝ) * (μ ^ 2 / β)) =
          (k : ℝ) * ((11 / 1024 : ℝ) * (μ ^ 2 / β)) + (11 / 1024 : ℝ) * (μ ^ 2 / β) := by
        push_cast; ring
      rw [hq_eq]
      exact ⟨hA_next, by linarith only [ih.2, hP_drift, hcast]⟩
  have hstep_pos : 0 < (11 / 1024 : ℝ) * (μ ^ 2 / β) := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (P q₁ / ((11 / 1024 : ℝ) * (μ ^ 2 / β)))
  have hkd : P q₁ < (k : ℝ) * ((11 / 1024 : ℝ) * (μ ^ 2 / β)) := (div_lt_iff₀ hstep_pos).mp hk
  linarith only [(hind2 k).2, hP_pos (q₁ + (k : ℝ)), hkd]

/-- Private helper: general barrier on $[q_0, \infty)$ when $P < 0$ everywhere on $[q_0, \infty)$:
if $A(q_0) \le \delta \le \frac{3}{4}(\mu/\beta)$, then $A(q) < \frac{7}{6}\delta$ for all
$q \ge q_0$. -/
private lemma orbit_amp_barrier {mH m0Min m₀ μ β C_loc δ q₀ : ℝ} {A P EA rSq : ℝ → ℝ}
    (hmH : 0 < mH) (hm0Min : 0 < m0Min) (hm0_lo : m0Min ≤ m₀) (hm0_le : m₀ ≤ mH⁻¹)
    (hμ_pos : 0 < μ) (hβ_pos : 0 < β) (hCloc_pos : 0 < C_loc)
    (hCμ : C_loc * μ ≤ 1 / 32) (hmHCμ : mH⁻¹ * C_loc * μ ≤ 1 / 4)
    (hCKr : C_loc * (2 * Real.sqrt (1 + mH⁻¹)) * Real.sqrt μ ≤ 1 / 64)
    (hC_sq : C_loc * Real.sqrt μ ≤ Real.sqrt (m0Min / (4 * (8 + m0Min))) / 2)
    (hC_EA : C_loc * μ ≤ Real.sqrt (m0Min / (4 * (8 + m0Min))) / 4)
    (hA_cont : Continuous A) (hP_cont : Continuous P) (hEA_cont : Continuous EA)
    (hdA : ∀ q : ℝ, HasDerivAt A ((P q + EA q) / m₀) q)
    (hrSq_pos : ∀ q : ℝ, 0 < rSq q)
    (hA_pos : ∀ q : ℝ, 0 < A q) (hA_bdd : ∀ q : ℝ, |A q| ≤ (4 / β) * μ)
    (hrSq_eq : ∀ q : ℝ, (1 / 2 : ℝ) * rSq q ≤ μ * A q ^ 2 + P q ^ 2 ∧
      μ * A q ^ 2 + P q ^ 2 ≤ (3 / 2 : ℝ) * rSq q)
    (hHam : ∀ q : ℝ, |m₀⁻¹ * P q ^ 2 - μ * A q ^ 2 + β * A q ^ 3| ≤ C_loc * μ * rSq q)
    (hEA_int : ∀ q : ℝ, (∫ t in q..(q + 1), |EA t|) ≤ C_loc * μ * Real.sqrt (rSq q))
    (hA_inc : ∀ q : ℝ, ∀ t ∈ Icc q (q + 1), |A t - A q| ≤ C_loc * Real.sqrt (rSq q))
    (hP_inc : ∀ q : ℝ, ∀ t ∈ Icc q (q + 1),
      |P t - P q| ≤ C_loc * Real.sqrt μ * Real.sqrt (rSq q))
    (hP_neg : ∀ q : ℝ, q₀ ≤ q → P q < 0)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ (3 / 4 : ℝ) * (μ / β)) (hAq₀ : A q₀ ≤ δ) :
    ∀ q : ℝ, q₀ ≤ q → A q < (7 / 6 : ℝ) * δ := by
  have hm0_pos : 0 < m₀ := hm0Min.trans_le hm0_lo
  intro q hq
  by_contra hnot
  push Not at hnot
  let T : Set ℝ := Icc q₀ q ∩ {x : ℝ | A x ≤ δ}
  have hT_ne : T.Nonempty := ⟨q₀, ⟨le_rfl, hq⟩, hAq₀⟩
  have hT_bdd : BddAbove T := ⟨q, fun _ hx ↦ hx.1.2⟩
  have hT_cl : IsClosed T := isClosed_Icc.inter (isClosed_le hA_cont continuous_const)
  let q₃ : ℝ := sSup T
  have hq₃_mem : q₃ ∈ T := hT_cl.csSup_mem hT_ne hT_bdd
  have hq₃_ge : q₀ ≤ q₃ := hq₃_mem.1.1
  have hq₃_le : q₃ ≤ q := hq₃_mem.1.2
  have hAq₃ : A q₃ ≤ δ := hq₃_mem.2
  have hgt_after : ∀ x : ℝ, q₃ < x → x ≤ q → δ < A x := fun x h1 h2 ↦ by
    by_contra hle
    push Not at hle
    have hmem : x ∈ T := ⟨⟨hq₃_ge.trans h1.le, h2⟩, hle⟩
    exact not_lt_of_ge (le_csSup hT_bdd hmem) h1
  have hstep_in : q₃ + 1 < q := by
    by_contra hle
    push Not at hle
    have hrel := (orbit_amp_step_of_nonneg hmH hm0_pos hm0_le hμ_pos hβ_pos hCloc_pos
      (hrSq_pos q₃).le (hA_pos q₃).le (abs_le.mp (hA_bdd q₃)).2 hmHCμ hCKr (hrSq_eq q₃).1
      (hHam q₃) (hA_inc q₃ q ⟨hq₃_le, hle⟩)).1
    have hAq_le : A q ≤ (65 / 64 : ℝ) * δ := by linarith only [(abs_le.mp hrel).2, hAq₃]
    linarith only [hAq_le, hnot, hδ_pos]
  have hAq3_gt : δ < A (q₃ + 1) := hgt_after (q₃ + 1) (by linarith) hstep_in.le
  have hdown := orbit_step_down_of_P_neg hmH hm0Min hm0_lo hm0_le hμ_pos hβ_pos (hrSq_pos q₃)
    hCμ hC_sq hC_EA hP_cont hEA_cont hdA
    (hAq₃.trans (hδ_le.trans (by
      have : (0 : ℝ) < μ / β := by positivity
      linarith only [this])))
    (hP_neg q₃ hq₃_ge) (hrSq_eq q₃).1 (hHam q₃) (hEA_int q₃) (hP_inc q₃)
  have hrSq3_pos : 0 < rSq q₃ := hrSq_pos q₃
  have hpos_step : 0 < (Real.sqrt (m0Min / (4 * (8 + m0Min))) * mH / 4) *
      Real.sqrt (rSq q₃) := by positivity
  linarith only [hAq₃, hAq3_gt, hdown.2, hpos_step]

/-- Private helper: Domino 3 (one-sided) — from $A > 0$ everywhere and a crest $P(q_*) = 0$, the
localized reduced energy satisfies $r^2(q) \to 0$ as $q \to +\infty$. -/
private lemma orbit_domino3_atTop {mH m0Min m₀ μ β C_loc qStar : ℝ} {A P EA EP rSq : ℝ → ℝ}
    (hmH : 0 < mH) (hm0Min : 0 < m0Min) (hm0_lo : m0Min ≤ m₀) (hm0_le : m₀ ≤ mH⁻¹)
    (hμ_pos : 0 < μ) (hβ_pos : 0 < β) (hCloc_pos : 0 < C_loc)
    (hCμ : C_loc * μ ≤ 1 / 32) (hmHCμ : mH⁻¹ * C_loc * μ ≤ 1 / 4)
    (h4Cμ : 4 * (1 + mH⁻¹) * C_loc * μ ≤ 1 / 16)
    (hCKr : C_loc * (2 * Real.sqrt (1 + mH⁻¹)) * Real.sqrt μ ≤ 1 / 64)
    (h4CKr : 4 * C_loc * (2 * Real.sqrt (1 + mH⁻¹)) * μ ≤ 11 / 1024)
    (hC_sq : C_loc * Real.sqrt μ ≤ Real.sqrt (m0Min / (4 * (8 + m0Min))) / 2)
    (hC_EA : C_loc * μ ≤ Real.sqrt (m0Min / (4 * (8 + m0Min))) / 4)
    (hA_cont : Continuous A) (hP_cont : Continuous P)
    (hEA_cont : Continuous EA) (hEP_cont : Continuous EP)
    (hdA : ∀ q : ℝ, HasDerivAt A ((P q + EA q) / m₀) q)
    (hdP : ∀ q : ℝ, HasDerivAt P (μ * A q - (3 / 2 : ℝ) * β * A q ^ 2 + EP q) q)
    (hrSq_pos : ∀ q : ℝ, 0 < rSq q) (hA_pos : ∀ q : ℝ, 0 < A q)
    (hA_bdd : ∀ q : ℝ, |A q| ≤ (4 / β) * μ) (hP_bdd : ∃ BP : ℝ, ∀ q : ℝ, |P q| ≤ BP)
    (hrSq_eq : ∀ q : ℝ, (1 / 2 : ℝ) * rSq q ≤ μ * A q ^ 2 + P q ^ 2 ∧
      μ * A q ^ 2 + P q ^ 2 ≤ (3 / 2 : ℝ) * rSq q)
    (hHam : ∀ q : ℝ, |m₀⁻¹ * P q ^ 2 - μ * A q ^ 2 + β * A q ^ 3| ≤ C_loc * μ * rSq q)
    (hEA_int : ∀ q : ℝ, (∫ t in q..(q + 1), |EA t|) ≤ C_loc * μ * Real.sqrt (rSq q))
    (hEP_int : ∀ q : ℝ, (∫ t in q..(q + 1), |EP t|) ≤
      C_loc * μ * Real.sqrt μ * Real.sqrt (rSq q))
    (hA_inc : ∀ q : ℝ, ∀ t ∈ Icc q (q + 1), |A t - A q| ≤ C_loc * Real.sqrt (rSq q))
    (hP_inc : ∀ q : ℝ, ∀ t ∈ Icc q (q + 1),
      |P t - P q| ≤ C_loc * Real.sqrt μ * Real.sqrt (rSq q))
    (hP_crest : P qStar = 0) :
    ∀ η > 0, ∃ Q : ℝ, ∀ q : ℝ, Q ≤ q → rSq q < η := by
  have hm0_pos : 0 < m₀ := hm0Min.trans_le hm0_lo
  obtain ⟨BP, hBP⟩ := hP_bdd
  -- Step 3a: Find q₁ ≥ qStar with A q₁ < (3/4)(μ/β) and P q₁ < 0
  have hex_exit : ∃ k : ℕ, A (qStar + (k : ℝ)) < (3 / 4 : ℝ) * (μ / β) := by
    by_contra hnot
    push Not at hnot
    have hdrift : ∀ k : ℕ, P (qStar + (k : ℝ)) ≤ -(k : ℝ) * ((11 / 1024 : ℝ) * (μ ^ 2 / β)) := by
      intro k
      induction k with
      | zero => simp [hP_crest]
      | succ k ih =>
        set qk : ℝ := qStar + (k : ℝ)
        have hd := orbit_high_amp_P_drift hmH hm0_pos hm0_le hμ_pos hβ_pos hCloc_pos
          (hrSq_pos qk).le hmHCμ hCKr h4CKr hA_cont hEP_cont hdP (hnot k)
          (abs_le.mp (hA_bdd qk)).2 (hrSq_eq qk).1 (hHam qk) (hEP_int qk) (hA_inc qk)
        have hq_eq : qStar + ((k + 1 : ℕ) : ℝ) = qk + 1 := by dsimp only [qk]; push_cast; ring
        have hcast : ((k + 1 : ℕ) : ℝ) * ((11 / 1024 : ℝ) * (μ ^ 2 / β)) =
            (k : ℝ) * ((11 / 1024 : ℝ) * (μ ^ 2 / β)) + (11 / 1024 : ℝ) * (μ ^ 2 / β) := by
          push_cast; ring
        rw [hq_eq]
        linarith only [ih, hd, hcast]
    have hstep_pos : 0 < (11 / 1024 : ℝ) * (μ ^ 2 / β) := by positivity
    obtain ⟨k, hk⟩ := exists_nat_gt (BP / ((11 / 1024 : ℝ) * (μ ^ 2 / β)))
    have hkd : BP < (k : ℝ) * ((11 / 1024 : ℝ) * (μ ^ 2 / β)) := (div_lt_iff₀ hstep_pos).mp hk
    have hlo := (abs_le.mp (hBP (qStar + (k : ℝ)))).1
    linarith only [hdrift k, hlo, hkd]
  classical
  let k₀ : ℕ := Nat.find hex_exit
  have hk₀_lt : A (qStar + (k₀ : ℝ)) < (3 / 4 : ℝ) * (μ / β) := Nat.find_spec hex_exit
  have hk₀_min : ∀ j < k₀, (3 / 4 : ℝ) * (μ / β) ≤ A (qStar + (j : ℝ)) := fun j hj ↦
    le_of_not_gt (Nat.find_min hex_exit hj)
  have hA_crest := (orbit_crest_amp_bounds hmH hm0_pos hm0_le hμ_pos hβ_pos hCloc_pos
    (hrSq_pos qStar).le (hA_pos qStar) hP_crest hmHCμ h4Cμ (hrSq_eq qStar).1 (hHam qStar)).2.1
  have hk₀_pos : 0 < k₀ := by
    rcases Nat.eq_zero_or_pos k₀ with h0 | hpos
    · rw [h0, Nat.cast_zero, add_zero] at hk₀_lt
      linarith only [hk₀_lt, hA_crest, show (0 : ℝ) < μ / β by positivity]
    · exact hpos
  have hP_drift_k : ∀ j ≤ k₀, P (qStar + (j : ℝ)) ≤ -(j : ℝ) * ((11 / 1024 : ℝ) * (μ ^ 2 / β)) := by
    intro j hj
    induction j with
    | zero => simp [hP_crest]
    | succ j ih =>
      set qj : ℝ := qStar + (j : ℝ)
      have hd := orbit_high_amp_P_drift hmH hm0_pos hm0_le hμ_pos hβ_pos hCloc_pos
        (hrSq_pos qj).le hmHCμ hCKr h4CKr hA_cont hEP_cont hdP (hk₀_min j (Nat.lt_of_succ_le hj))
        (abs_le.mp (hA_bdd qj)).2 (hrSq_eq qj).1 (hHam qj) (hEP_int qj) (hA_inc qj)
      have hq_eq : qStar + ((j + 1 : ℕ) : ℝ) = qj + 1 := by dsimp only [qj]; push_cast; ring
      have hcast : ((j + 1 : ℕ) : ℝ) * ((11 / 1024 : ℝ) * (μ ^ 2 / β)) =
          (j : ℝ) * ((11 / 1024 : ℝ) * (μ ^ 2 / β)) + (11 / 1024 : ℝ) * (μ ^ 2 / β) := by
        push_cast; ring
      rw [hq_eq]
      linarith only [ih (Nat.le_of_succ_le hj), hd, hcast]
  let q₁ : ℝ := qStar + (k₀ : ℝ)
  have hAq₁ : A q₁ < (3 / 4 : ℝ) * (μ / β) := hk₀_lt
  have hPq₁ : P q₁ < 0 := by
    have h1 := hP_drift_k k₀ le_rfl
    have hk_ge1 : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀_pos
    have h2 : (0 : ℝ) < (k₀ : ℝ) * ((11 / 1024 : ℝ) * (μ ^ 2 / β)) := by positivity
    linarith only [h1, h2]
  -- Step 3b: Barrier 1: P q < 0 for all q ≥ q₁
  have hP_neg : ∀ q : ℝ, q₁ ≤ q → P q < 0 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨q_bad, hq_bad_ge, hPq_bad⟩ := hnot
    let S : Set ℝ := Ici q₁ ∩ {x : ℝ | (0 : ℝ) ≤ P x}
    have hS_ne : S.Nonempty := ⟨q_bad, hq_bad_ge, hPq_bad⟩
    have hS_bdd : BddBelow S := ⟨q₁, fun _ hx ↦ hx.1⟩
    have hS_cl : IsClosed S := isClosed_Ici.inter (isClosed_le continuous_const hP_cont)
    let q₂ : ℝ := sInf S
    have hq₂_mem : q₂ ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
    have hPq₂_nn : 0 ≤ P q₂ := hq₂_mem.2
    have hq₁_lt_q₂ : q₁ < q₂ := lt_of_le_of_ne hq₂_mem.1 (fun h ↦ by
      rw [← h] at hPq₂_nn; linarith only [hPq₁, hPq₂_nn])
    have hP_lt_before : ∀ x : ℝ, q₁ ≤ x → x < q₂ → P x < 0 := fun x hx1 hx2 ↦ by
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (csInf_le hS_bdd ⟨hx1, hge⟩) hx2
    have hPq₂_eq0 : P q₂ = 0 := by
      refine le_antisymm ?_ hPq₂_nn
      by_contra hpos
      push Not at hpos
      obtain ⟨r, hr_pos, hball⟩ := Metric.continuousAt_iff.mp hP_cont.continuousAt (P q₂ / 2)
        (half_pos hpos)
      let x₀ : ℝ := max q₁ (q₂ - r / 2)
      have hx₀_lt : x₀ < q₂ := max_lt hq₁_lt_q₂ (by linarith only [hr_pos])
      have hx₀_dist : dist x₀ q₂ < r := by
        rw [Real.dist_eq, abs_lt]
        have h1 : q₂ - r / 2 ≤ x₀ := le_max_right _ _
        constructor <;> linarith only [hx₀_lt, h1, hr_pos]
      have hbd := hball hx₀_dist
      rw [Real.dist_eq] at hbd
      have hPx₀_pos : 0 < P x₀ := by linarith only [(abs_lt.mp hbd).1, hpos]
      linarith only [hP_lt_before x₀ (le_max_left _ _) hx₀_lt, hPx₀_pos]
    have hAq₂ := (orbit_crest_amp_bounds hmH hm0_pos hm0_le hμ_pos hβ_pos hCloc_pos
      (hrSq_pos q₂).le (hA_pos q₂) hPq₂_eq0 hmHCμ h4Cμ (hrSq_eq q₂).1 (hHam q₂)).2.1
    let T : Set ℝ := Icc q₁ q₂ ∩ {x : ℝ | A x ≤ (3 / 4 : ℝ) * (μ / β)}
    have hT_ne : T.Nonempty := ⟨q₁, ⟨le_rfl, hq₁_lt_q₂.le⟩, hAq₁.le⟩
    have hT_bdd : BddAbove T := ⟨q₂, fun _ hx ↦ hx.1.2⟩
    have hT_cl : IsClosed T := isClosed_Icc.inter (isClosed_le hA_cont continuous_const)
    let q₃ : ℝ := sSup T
    have hq₃_mem : q₃ ∈ T := hT_cl.csSup_mem hT_ne hT_bdd
    have hAq₃_le : A q₃ ≤ (3 / 4 : ℝ) * (μ / β) := hq₃_mem.2
    have hq₃_lt : q₃ < q₂ := lt_of_le_of_ne hq₃_mem.1.2 (fun h ↦ by
      rw [h] at hAq₃_le
      linarith only [hAq₃_le, hAq₂, show (0 : ℝ) < μ / β by positivity])
    have hstep_in : q₃ + 1 < q₂ := by
      by_contra hle
      push Not at hle
      have hglob := (orbit_amp_step_of_nonneg hmH hm0_pos hm0_le hμ_pos hβ_pos hCloc_pos
        (hrSq_pos q₃).le (hA_pos q₃).le (abs_le.mp (hA_bdd q₃)).2 hmHCμ hCKr (hrSq_eq q₃).1
        (hHam q₃) (hA_inc q₃ q₂ ⟨hq₃_lt.le, hle⟩)).2
      linarith only [hAq₃_le, hAq₂, (abs_le.mp hglob).2, show (0 : ℝ) < μ / β by positivity]
    have hAq3_gt : (3 / 4 : ℝ) * (μ / β) < A (q₃ + 1) := by
      by_contra hle
      push Not at hle
      have hmem : q₃ + 1 ∈ T := ⟨⟨by linarith only [hq₃_mem.1.1], hstep_in.le⟩, hle⟩
      linarith only [le_csSup hT_bdd hmem]
    have hrSq3_pos : 0 < rSq q₃ := hrSq_pos q₃
    have hdown := orbit_step_down_of_P_neg hmH hm0Min hm0_lo hm0_le hμ_pos hβ_pos hrSq3_pos
      hCμ hC_sq hC_EA hP_cont hEA_cont hdA
      (hAq₃_le.trans (by
        have : (0 : ℝ) < μ / β := by positivity
        linarith only [this]))
      (hP_lt_before q₃ hq₃_mem.1.1 hq₃_lt) (hrSq_eq q₃).1 (hHam q₃) (hEA_int q₃) (hP_inc q₃)
    have hpos_step : 0 < (Real.sqrt (m0Min / (4 * (8 + m0Min))) * mH / 4) *
        Real.sqrt (rSq q₃) := by positivity
    linarith only [hAq₃_le, hAq3_gt, hdown.2, hpos_step]
  -- Step 3c: Barrier 2: A q < (7/8)(μ/β) for all q ≥ q₁
  have hA_lt78 : ∀ q : ℝ, q₁ ≤ q → A q < (7 / 8 : ℝ) * (μ / β) := fun q hq ↦ by
    have hb := orbit_amp_barrier hmH hm0Min hm0_lo hm0_le hμ_pos hβ_pos hCloc_pos hCμ hmHCμ hCKr
      hC_sq hC_EA hA_cont hP_cont hEA_cont hdA hrSq_pos hA_pos hA_bdd hrSq_eq hHam hEA_int hA_inc
      hP_inc hP_neg (by positivity : (0 : ℝ) < (3 / 4 : ℝ) * (μ / β)) le_rfl hAq₁.le q hq
    linarith only [hb]
  -- Step 3d: Arbitrary decay of A and rSq as q → +∞
  intro η hη
  let δ : ℝ := min ((3 / 4 : ℝ) * (μ / β)) (Real.sqrt (η / (8 * (1 + mH⁻¹) * μ)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hδ_le : δ ≤ (3 / 4 : ℝ) * (μ / β) := min_le_left _ _
  have hδ_η : 8 * (1 + mH⁻¹) * μ * δ ^ 2 ≤ η := by
    have h1 : δ ≤ Real.sqrt (η / (8 * (1 + mH⁻¹) * μ)) := min_le_right _ _
    have h2 : δ ^ 2 ≤ η / (8 * (1 + mH⁻¹) * μ) := by
      have ha := pow_le_pow_left₀ hδ_pos.le h1 2
      rwa [Real.sq_sqrt (by positivity)] at ha
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 8 * (1 + mH⁻¹) * μ by positivity)
    have hr : 8 * (1 + mH⁻¹) * μ * (η / (8 * (1 + mH⁻¹) * μ)) = η := by
      field_simp [show (8 * (1 + mH⁻¹) * μ : ℝ) ≠ 0 by positivity]
    linarith only [h3, hr]
  have hex_δ : ∃ k : ℕ, A (q₁ + (k : ℝ)) ≤ δ := by
    by_contra hnot
    push Not at hnot
    let c₀ : ℝ := Real.sqrt (m0Min / (4 * (8 + m0Min)))
    let d : ℝ := (c₀ * mH / 4) * Real.sqrt ((2 / 3 : ℝ) * μ) * δ
    have hd_pos : 0 < d := by positivity
    have hind : ∀ k : ℕ, A (q₁ + (k : ℝ)) ≤ A q₁ - (k : ℝ) * d := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        set qk : ℝ := q₁ + (k : ℝ)
        have hqk_ge : q₁ ≤ qk := by dsimp only [qk]; linarith [Nat.cast_nonneg (α := ℝ) k]
        have hdown := orbit_step_down_of_P_neg hmH hm0Min hm0_lo hm0_le hμ_pos hβ_pos (hrSq_pos qk)
          hCμ hC_sq hC_EA hP_cont hEA_cont hdA (hA_lt78 qk hqk_ge).le (hP_neg qk hqk_ge)
          (hrSq_eq qk).1 (hHam qk) (hEA_int qk) (hP_inc qk)
        have hsq_rt : Real.sqrt ((2 / 3 : ℝ) * μ) * δ ≤ Real.sqrt (rSq qk) := by
          have hA2 : δ ^ 2 ≤ A qk ^ 2 := pow_le_pow_left₀ hδ_pos.le (hnot k).le 2
          have hr1 : (2 / 3 : ℝ) * μ * δ ^ 2 ≤ rSq qk := by
            have h1 := mul_le_mul_of_nonneg_left hA2 hμ_pos.le
            have hP2 : 0 ≤ P qk ^ 2 := sq_nonneg _
            linarith only [(hrSq_eq qk).2, h1, hP2]
          have hsq : (Real.sqrt ((2 / 3 : ℝ) * μ) * δ) ^ 2 ≤ rSq qk := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hr1
          exact (Real.sqrt_le_sqrt hsq).trans' (Real.sqrt_sq (by positivity)).ge
        have hdm := mul_le_mul_of_nonneg_left hsq_rt (show (0 : ℝ) ≤ c₀ * mH / 4 by positivity)
        have hq_eq : q₁ + ((k + 1 : ℕ) : ℝ) = qk + 1 := by dsimp only [qk]; push_cast; ring
        have hcast : ((k + 1 : ℕ) : ℝ) * d = (k : ℝ) * d + d := by push_cast; ring
        have hd_eq : (c₀ * mH / 4) * (Real.sqrt ((2 / 3 : ℝ) * μ) * δ) = d := by
          dsimp only [d]; ring
        rw [hq_eq]
        linarith only [ih, hdown.2, hdm, hcast, hd_eq]
    obtain ⟨k, hk⟩ := exists_nat_gt (A q₁ / d)
    have hkd : A q₁ < (k : ℝ) * d := (div_lt_iff₀ hd_pos).mp hk
    linarith only [hind k, hA_pos (q₁ + (k : ℝ)), hkd]
  obtain ⟨k_δ, hk_δ⟩ := hex_δ
  let q_δ : ℝ := q₁ + (k_δ : ℝ)
  have hq_δ_ge : q₁ ≤ q_δ := by dsimp only [q_δ]; linarith [Nat.cast_nonneg (α := ℝ) k_δ]
  refine ⟨q_δ, fun q hq ↦ ?_⟩
  have hAq_lt := orbit_amp_barrier hmH hm0Min hm0_lo hm0_le hμ_pos hβ_pos hCloc_pos hCμ hmHCμ hCKr
    hC_sq hC_EA hA_cont hP_cont hEA_cont hdA hrSq_pos hA_pos hA_bdd hrSq_eq hHam hEA_int hA_inc
    hP_inc (fun x hx ↦ hP_neg x (hq_δ_ge.trans hx)) hδ_pos hδ_le hk_δ q hq
  have hrSq_up := orbit_rSq_upper_of_nonneg hmH hm0_pos hm0_le hμ_pos hβ_pos (hrSq_pos q).le
    (hA_pos q).le hmHCμ (hrSq_eq q).1 (hHam q)
  have hAq2 : A q ^ 2 < 2 * δ ^ 2 := by
    have h1 := pow_lt_pow_left₀ hAq_lt (hA_pos q).le (by norm_num : 2 ≠ 0)
    have hr : ((7 / 6 : ℝ) * δ) ^ 2 = (49 / 36 : ℝ) * δ ^ 2 := by ring
    linarith only [h1, hr, sq_pos_of_pos hδ_pos]
  have hlt := mul_lt_mul_of_pos_left hAq2 (show (0 : ℝ) < 4 * (1 + mH⁻¹) * μ by positivity)
  have hr : 4 * (1 + mH⁻¹) * μ * (2 * δ ^ 2) = 8 * (1 + mH⁻¹) * μ * δ ^ 2 := by ring
  linarith only [hrSq_up, hlt, hr, hδ_η]

/-! ### Public orbit classification theorem -/

/-- Master critical center-manifold orbit classification: for every non-laminar small-amplitude
supercritical Dubreil–Jacotin height solution with laminar flow force
$\mathcal{S}(h) = \sigma(s; R(s))$, the center amplitude is strictly positive everywhere, there
exists a crest $q_* \in \mathbb{R}$ with $P(q_*) = 0$ and
$|\beta A(q_*) - \mu| \le C_{\mathrm{orb}} \mu^2$, the wave converges uniformly in
$C^1(\overline{S})$ to $H(\cdot; s)$ at infinity (`TendstoLaminarInStripAtInfty`), and the sharp
global amplitude, momentum, and localized transverse energy bounds hold. -/
theorem critical_orbit_classification {mH MH m0Min cg : ℝ}
    (hmH : 0 < mH) (hMH : mH ≤ MH) (hm0Min : 0 < m0Min) (hcg : 0 < cg) :
    ∃ μ_orb ε_orb C_orb : ℝ, 0 < μ_orb ∧ μ_orb ≤ 1 ∧ 0 < ε_orb ∧
      ε_orb ≤ min (mH / 2) (min 1 (m0Min * mH ^ 2 / 4)) ∧ 0 < C_orb ∧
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
        criticalExcess (vorticityPrimitive ω) s ≤ μ_orb →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ ε_orb →
        ∀ {h : ℝ → ℝ → ℝ},
        IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) h →
        waveFlowForce ω (laminarBernoulli (vorticityPrimitive ω) s) h =
          laminarAuxSigma (vorticityPrimitive ω) (laminarBernoulli (vorticityPrimitive ω) s) s →
        (∃ q : ℝ, ∃ p ∈ Icc (0 : ℝ) 1,
          h q p ≠ laminarHeightProfile (vorticityPrimitive ω) s p) →
        (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
          |h q p - laminarHeightProfile (vorticityPrimitive ω) s p| +
            |stripDerivQ h q p| +
            |stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε) →
        let Ω := vorticityPrimitive ω
        let ν := cg / 4
        let μ := criticalExcess Ω s
        let β := criticalCubicCoeff Ω s
        (∀ q : ℝ, 0 < waveAmp Ω s h q) ∧
        (∃ qStar : ℝ, waveMomentum Ω s h qStar = 0 ∧
          |β * waveAmp Ω s h qStar - μ| ≤ C_orb * μ ^ 2) ∧
        TendstoLaminarInStripAtInfty Ω s h ∧
        (∀ q₀ : ℝ,
          |waveAmp Ω s h q₀| ≤ (4 / β) * μ ∧
          |waveMomentum Ω s h q₀| ≤ C_orb * μ * Real.sqrt μ ∧
          (∫ q : ℝ, expWeight ν (q - q₀) * waveTransverseEnergy Ω s h q) ≤ C_orb * μ ^ 4) := by
  obtain ⟨μ_loc, ε_loc, C_loc, hμloc_pos, hμloc_le1, hεloc_pos, hεloc_le, hCloc_pos, hloc⟩ :=
    critical_localized_estimates hmH hMH hm0Min hcg
  obtain ⟨ε_pos, hεpos_pos, _, hpos⟩ := waveLocalEnergy_pos_of_nonlaminar hmH hMH hm0Min hcg
  let c₀ : ℝ := Real.sqrt (m0Min / (4 * (8 + m0Min)))
  let K_r : ℝ := 2 * Real.sqrt (1 + mH⁻¹)
  have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr (by positivity)
  have hKr_pos : 0 < K_r := by positivity
  let μ_orb : ℝ := min μ_loc (min (1 / (32 * C_loc)) (min (mH / (4 * C_loc))
    (min (1 / (64 * (1 + mH⁻¹) * C_loc)) (min ((1 / (64 * C_loc * K_r)) ^ 2)
      (min (11 / (4096 * C_loc * K_r)) (min ((c₀ / (2 * C_loc)) ^ 2) (c₀ / (4 * C_loc))))))))
  let ε_orb : ℝ := min ε_loc ε_pos
  let C_orb : ℝ := max C_loc (4 * (1 + mH⁻¹) * C_loc)
  have hμorb_pos : 0 < μ_orb := by
    dsimp only [μ_orb]
    refine lt_min hμloc_pos (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity)
        (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))))
  have hμorb_le1 : μ_orb ≤ 1 := (min_le_left _ _).trans hμloc_le1
  have hεorb_pos : 0 < ε_orb := lt_min hεloc_pos hεpos_pos
  have hεorb_le : ε_orb ≤ min (mH / 2) (min 1 (m0Min * mH ^ 2 / 4)) :=
    (min_le_left _ _).trans hεloc_le
  have hCorb_pos : 0 < C_orb := lt_of_lt_of_le hCloc_pos (le_max_left _ _)
  refine ⟨μ_orb, ε_orb, C_orb, hμorb_pos, hμorb_le1, hεorb_pos, hεorb_le, hCorb_pos, ?_⟩
  intro γ ω hω s hs hI_lo hI_hi hHp_b hm0_lo hcg1 hcg2 hμ_pos hμ_hi ε hε₀ hε_hi h hh hS hnon hsmall
  dsimp only
  let Ω := vorticityPrimitive ω
  let ν : ℝ := cg / 4
  let μ : ℝ := criticalExcess Ω s
  let β : ℝ := criticalCubicCoeff Ω s
  let m₀ : ℝ := criticalModeNorm Ω s
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hm0_pos : 0 < m₀ := hm0Min.trans_le hm0_lo
  have hm0_le : m₀ ≤ mH⁻¹ := criticalModeNorm_le_inv_mH hΩ hs hmH fun p hp ↦ (hHp_b p hp).1
  have hβ_b := criticalCubicCoeff_bounds hΩ hs hmH hI_lo hI_hi hHp_b
  have hβ_pos : 0 < β := (pow_pos hmH 5).trans_le hβ_b.1
  have hI_lt : laminarDispersionIntegral Ω s < 1 := by
    have hIpos : 0 < laminarDispersionIntegral Ω s := by linarith only [hI_lo]
    have hμeq : criticalExcess Ω s = (laminarDispersionIntegral Ω s)⁻¹ - 1 := rfl
    have hgt : 1 < (laminarDispersionIntegral Ω s)⁻¹ := by linarith only [hμ_pos, hμeq]
    exact (one_lt_inv₀ hIpos).mp hgt
  -- Extract the 7 smallness thresholds from μ ≤ μ_orb
  have hμ_loc : μ ≤ μ_loc := hμ_hi.trans (min_le_left _ _)
  have hε_loc : ε ≤ ε_loc := hε_hi.trans (min_le_left _ _)
  have hε_pos' : ε ≤ ε_pos := hε_hi.trans (min_le_right _ _)
  have hCμ : C_loc * μ ≤ 1 / 32 := by
    have h1 : μ ≤ 1 / (32 * C_loc) := hμ_hi.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := mul_le_mul_of_nonneg_left h1 hCloc_pos.le
    have hr : C_loc * (1 / (32 * C_loc)) = 1 / 32 := by field_simp [hCloc_pos.ne']
    linarith only [h2, hr]
  have hmHCμ : mH⁻¹ * C_loc * μ ≤ 1 / 4 := by
    have h1 : μ ≤ mH / (4 * C_loc) :=
      hμ_hi.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ mH⁻¹ * C_loc by positivity)
    have hr : mH⁻¹ * C_loc * (mH / (4 * C_loc)) = 1 / 4 := by field_simp [hmH.ne', hCloc_pos.ne']
    linarith only [h2, hr]
  have h4Cμ : 4 * (1 + mH⁻¹) * C_loc * μ ≤ 1 / 16 := by
    have h1 : μ ≤ 1 / (64 * (1 + mH⁻¹) * C_loc) := hμ_hi.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 * (1 + mH⁻¹) * C_loc by positivity)
    have hr : 4 * (1 + mH⁻¹) * C_loc * (1 / (64 * (1 + mH⁻¹) * C_loc)) = 1 / 16 := by
      field_simp [hCloc_pos.ne', show (1 + mH⁻¹ : ℝ) ≠ 0 by positivity]; ring
    linarith only [h2, hr]
  have hCKr : C_loc * K_r * Real.sqrt μ ≤ 1 / 64 := by
    have h1 : μ ≤ (1 / (64 * C_loc * K_r)) ^ 2 := hμ_hi.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))))
    have hrt := (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    have h2 := mul_le_mul_of_nonneg_left hrt (show (0 : ℝ) ≤ C_loc * K_r by positivity)
    have hr : C_loc * K_r * (1 / (64 * C_loc * K_r)) = 1 / 64 := by
      field_simp [hCloc_pos.ne', hKr_pos.ne']
    linarith only [h2, hr]
  have h4CKr : 4 * C_loc * K_r * μ ≤ 11 / 1024 := by
    have h1 : μ ≤ 11 / (4096 * C_loc * K_r) := hμ_hi.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))))
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 * C_loc * K_r by positivity)
    have hr : 4 * C_loc * K_r * (11 / (4096 * C_loc * K_r)) = 11 / 1024 := by
      field_simp [hCloc_pos.ne', hKr_pos.ne']; ring
    linarith only [h2, hr]
  have hC_sq : C_loc * Real.sqrt μ ≤ c₀ / 2 := by
    have h1 : μ ≤ (c₀ / (2 * C_loc)) ^ 2 := hμ_hi.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))
    have hrt := (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    have h2 := mul_le_mul_of_nonneg_left hrt hCloc_pos.le
    have hr : C_loc * (c₀ / (2 * C_loc)) = c₀ / 2 := by field_simp [hCloc_pos.ne']
    linarith only [h2, hr]
  have hC_EA : C_loc * μ ≤ c₀ / 4 := by
    have h1 : μ ≤ c₀ / (4 * C_loc) := hμ_hi.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))))
    have h2 := mul_le_mul_of_nonneg_left h1 hCloc_pos.le
    have hr : C_loc * (c₀ / (4 * C_loc)) = c₀ / 4 := by field_simp [hCloc_pos.ne']
    linarith only [h2, hr]
  -- Reflection preserves all wave hypotheses
  have href_hh : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli Ω s) (horizReflect h) :=
    hh.horizReflect
  have href_S : waveFlowForce ω (laminarBernoulli Ω s) (horizReflect h) =
      laminarAuxSigma Ω (laminarBernoulli Ω s) s := by
    rw [waveFlowForce_horizReflect]; exact hS
  have href_non : ∃ q : ℝ, ∃ p ∈ Icc (0 : ℝ) 1,
      horizReflect h q p ≠ laminarHeightProfile Ω s p := by
    obtain ⟨q, p, hp, hne⟩ := hnon
    exact ⟨-q, p, hp, by simpa only [horizReflect_apply, neg_neg] using hne⟩
  have href_small : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      |horizReflect h q p - laminarHeightProfile Ω s p| +
        |stripDerivQ (horizReflect h) q p| +
        |stripDerivP (horizReflect h) q p - laminarDerivProfile Ω s p| < ε := fun q p hp ↦ by
    simpa only [horizReflect_apply, stripDerivQ_horizReflect, stripDerivP_horizReflect, abs_neg]
      using hsmall (-q) p hp
  have hloc_h := hloc hω hs hI_lo hI_hi hHp_b hm0_lo hcg1 hcg2 hμ_pos hμ_loc hε₀ hε_loc hh hS hsmall
  have hloc_r := hloc hω hs hI_lo hI_hi hHp_b hm0_lo hcg1 hcg2 hμ_pos hμ_loc hε₀ hε_loc href_hh
    href_S href_small
  have hrSq_pos_h := hpos hω hs hI_lo hI_lt hHp_b hm0_lo hcg1 hcg2 hε₀ hε_pos' hh hsmall hnon
  have hrSq_pos_r := hpos hω hs hI_lo hI_lt hHp_b hm0_lo hcg1 hcg2 hε₀ hε_pos' href_hh href_small
    href_non
  obtain ⟨_, _, hdA_h, hdP_h, hA_c_h, _, hP_c_h, hEA_c_h, hEP_c_h, _⟩ :=
    single_wave_derivs_and_cont hω hs hh
  obtain ⟨_, _, hdA_r, hdP_r, hA_c_r, _, hP_c_r, hEA_c_r, hEP_c_r, _⟩ :=
    single_wave_derivs_and_cont hω hs href_hh
  -- Domino 1: ∀ q, 0 < waveAmp Ω s h q
  have hA_pos : ∀ q : ℝ, 0 < waveAmp Ω s h q := by
    intro q₀
    by_contra hle
    push Not at hle
    have hP0_ne : waveMomentum Ω s h q₀ ≠ 0 := by
      have hrSq0_pos : 0 < waveLocalEnergy Ω s ν h q₀ := hrSq_pos_h q₀
      have hlb := orbit_momentum_lower_bound hm0Min hm0_lo hμ_pos hβ_pos hrSq0_pos.le hCμ
        (hle.trans (by positivity)) (hloc_h q₀).2.2.2.1.1 (hloc_h q₀).2.2.2.2.1
      have hpos_lb : 0 < c₀ * Real.sqrt (waveLocalEnergy Ω s ν h q₀) := by positivity
      intro h0; rw [h0, abs_zero] at hlb; linarith only [hlb, hpos_lb]
    rcases lt_or_gt_of_ne hP0_ne with hP_neg | hP_pos
    · exact orbit_domino1_contradiction hmH hm0Min hm0_lo hm0_le hμ_pos hβ_pos hCμ hC_sq hC_EA
        hP_c_h hEA_c_h hdA_h hrSq_pos_h (fun q ↦ (hloc_h q).1.1) (fun q ↦ (hloc_h q).2.2.2.1)
        (fun q ↦ (hloc_h q).2.2.2.2.1)
        (fun q ↦ ((hloc_h q).2.2.2.2.2.1 q (q + 1) le_rfl (by linarith) le_rfl).1)
        (fun q t ht ↦ ((hloc_h q).2.2.2.2.2.2 t ht).2) hle hP_neg
    · exact orbit_domino1_contradiction (q₀ := -q₀) hmH hm0Min hm0_lo hm0_le hμ_pos hβ_pos hCμ
        hC_sq hC_EA hP_c_r hEA_c_r hdA_r hrSq_pos_r (fun q ↦ (hloc_r q).1.1)
        (fun q ↦ (hloc_r q).2.2.2.1) (fun q ↦ (hloc_r q).2.2.2.2.1)
        (fun q ↦ ((hloc_r q).2.2.2.2.2.1 q (q + 1) le_rfl (by linarith) le_rfl).1)
        (fun q t ht ↦ ((hloc_r q).2.2.2.2.2.2 t ht).2)
        (by simpa only [waveAmp_horizReflect, neg_neg] using hle)
        (by simp only [waveMomentum_horizReflect, neg_neg]; linarith only [hP_pos])
  -- Domino 2: ∃ qStar, P qStar = 0 ∧ |β A qStar - μ| ≤ C_orb μ²
  have hex_crest : ∃ qStar : ℝ, waveMomentum Ω s h qStar = 0 := by
    by_contra hnot
    push Not at hnot
    have hconst_sign : (∀ q : ℝ, 0 < waveMomentum Ω s h q) ∨
        (∀ q : ℝ, waveMomentum Ω s h q < 0) := by
      rcases lt_or_gt_of_ne (hnot 0) with h0 | h0
      · right; intro q
        rcases lt_or_gt_of_ne (hnot q) with hq | hq
        · exact hq
        · exfalso
          rcases le_or_gt 0 q with h0q | hq0
          · obtain ⟨c, _, hc⟩ := intermediate_value_Icc h0q hP_c_h.continuousOn
              ⟨h0.le, hq.le⟩
            exact hnot c hc
          · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' hq0.le hP_c_h.continuousOn
              ⟨h0.le, hq.le⟩
            exact hnot c hc
      · left; intro q
        rcases lt_or_gt_of_ne (hnot q) with hq | hq
        · exfalso
          rcases le_or_gt 0 q with h0q | hq0
          · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' h0q hP_c_h.continuousOn
              ⟨hq.le, h0.le⟩
            exact hnot c hc
          · obtain ⟨c, _, hc⟩ := intermediate_value_Icc hq0.le hP_c_h.continuousOn
              ⟨hq.le, h0.le⟩
            exact hnot c hc
        · exact hq
    rcases hconst_sign with hP_all_pos | hP_all_neg
    · exact orbit_domino2_contradiction hmH hm0Min hm0_lo hm0_le hμ_pos hβ_pos hCloc_pos hCμ hmHCμ
        hCKr h4CKr hC_sq hC_EA hA_c_h hP_c_h hEA_c_h hEP_c_h hdA_h hdP_h hrSq_pos_h hA_pos
        hP_all_pos (fun q ↦ (hloc_h q).1.1) (fun q ↦ (hloc_h q).2.2.2.1)
        (fun q ↦ (hloc_h q).2.2.2.2.1)
        (fun q ↦ ((hloc_h q).2.2.2.2.2.1 q (q + 1) le_rfl (by linarith) le_rfl).1)
        (fun q ↦ ((hloc_h q).2.2.2.2.2.1 q (q + 1) le_rfl (by linarith) le_rfl).2)
        (fun q t ht ↦ ((hloc_h q).2.2.2.2.2.2 t ht).1)
        (fun q t ht ↦ ((hloc_h q).2.2.2.2.2.2 t ht).2)
    · exact orbit_domino2_contradiction hmH hm0Min hm0_lo hm0_le hμ_pos hβ_pos hCloc_pos hCμ hmHCμ
        hCKr h4CKr hC_sq hC_EA hA_c_r hP_c_r hEA_c_r hEP_c_r hdA_r hdP_r hrSq_pos_r
        (fun q ↦ by rw [waveAmp_horizReflect]; exact hA_pos (-q))
        (fun q ↦ by rw [waveMomentum_horizReflect]; linarith only [hP_all_neg (-q)])
        (fun q ↦ (hloc_r q).1.1) (fun q ↦ (hloc_r q).2.2.2.1) (fun q ↦ (hloc_r q).2.2.2.2.1)
        (fun q ↦ ((hloc_r q).2.2.2.2.2.1 q (q + 1) le_rfl (by linarith) le_rfl).1)
        (fun q ↦ ((hloc_r q).2.2.2.2.2.1 q (q + 1) le_rfl (by linarith) le_rfl).2)
        (fun q t ht ↦ ((hloc_r q).2.2.2.2.2.2 t ht).1)
        (fun q t ht ↦ ((hloc_r q).2.2.2.2.2.2 t ht).2)
  obtain ⟨qStar, hP_crest⟩ := hex_crest
  have hcrest_est := (orbit_crest_amp_bounds hmH hm0_pos hm0_le hμ_pos hβ_pos hCloc_pos
    (hrSq_pos_h qStar).le (hA_pos qStar) hP_crest hmHCμ h4Cμ (hloc_h qStar).2.2.2.1.1
    (hloc_h qStar).2.2.2.2.1).1
  -- Domino 3: rSq q → 0 as |q| → ∞
  have hvanish_pos := orbit_domino3_atTop hmH hm0Min hm0_lo hm0_le hμ_pos hβ_pos hCloc_pos hCμ
    hmHCμ h4Cμ hCKr h4CKr hC_sq hC_EA hA_c_h hP_c_h hEA_c_h hEP_c_h hdA_h hdP_h hrSq_pos_h
    hA_pos (fun q ↦ (hloc_h q).1.1) ⟨C_loc * μ * Real.sqrt μ, fun q ↦ (hloc_h q).1.2⟩
    (fun q ↦ (hloc_h q).2.2.2.1) (fun q ↦ (hloc_h q).2.2.2.2.1)
    (fun q ↦ ((hloc_h q).2.2.2.2.2.1 q (q + 1) le_rfl (by linarith) le_rfl).1)
    (fun q ↦ ((hloc_h q).2.2.2.2.2.1 q (q + 1) le_rfl (by linarith) le_rfl).2)
    (fun q t ht ↦ ((hloc_h q).2.2.2.2.2.2 t ht).1)
    (fun q t ht ↦ ((hloc_h q).2.2.2.2.2.2 t ht).2) hP_crest
  have hvanish_neg := orbit_domino3_atTop (qStar := -qStar) hmH hm0Min hm0_lo hm0_le hμ_pos hβ_pos
    hCloc_pos hCμ hmHCμ h4Cμ hCKr h4CKr hC_sq hC_EA hA_c_r hP_c_r hEA_c_r hEP_c_r hdA_r hdP_r
    hrSq_pos_r (fun q ↦ by rw [waveAmp_horizReflect]; exact hA_pos (-q))
    (fun q ↦ (hloc_r q).1.1) ⟨C_loc * μ * Real.sqrt μ, fun q ↦ (hloc_r q).1.2⟩
    (fun q ↦ (hloc_r q).2.2.2.1) (fun q ↦ (hloc_r q).2.2.2.2.1)
    (fun q ↦ ((hloc_r q).2.2.2.2.2.1 q (q + 1) le_rfl (by linarith) le_rfl).1)
    (fun q ↦ ((hloc_r q).2.2.2.2.2.1 q (q + 1) le_rfl (by linarith) le_rfl).2)
    (fun q t ht ↦ ((hloc_r q).2.2.2.2.2.2 t ht).1)
    (fun q t ht ↦ ((hloc_r q).2.2.2.2.2.2 t ht).2)
    (by
      rw [waveMomentum_horizReflect, neg_neg]
      change -waveMomentum Ω s h qStar = 0
      rw [hP_crest, neg_zero])
  have hvanish : ∀ η > 0, ∃ Q : ℝ, ∀ q : ℝ, Q ≤ |q| → waveLocalEnergy Ω s ν h q < η := by
    intro η hη
    obtain ⟨Q₁, hQ₁⟩ := hvanish_pos η hη
    obtain ⟨Q₂, hQ₂⟩ := hvanish_neg η hη
    refine ⟨max (max Q₁ Q₂) 0, fun q hq ↦ ?_⟩
    have h1 : Q₁ ≤ |q| := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hq
    have h2 : Q₂ ≤ |q| := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hq
    rcases le_or_gt 0 q with hnn | hneg
    · rw [abs_of_nonneg hnn] at h1; exact hQ₁ q h1
    · rw [abs_of_neg hneg] at h2
      simpa only [waveLocalEnergy_horizReflect, neg_neg] using hQ₂ (-q) h2
  -- Domino 4: TendstoLaminarInStripAtInfty
  obtain ⟨C₀, hC₀_pos, hbasic⟩ := single_wave_basic_bounds hmH hMH hm0Min
  have hbasic_h : ∀ q : ℝ,
      (∫ p in (0 : ℝ)..1, stripDerivQ h q p ^ 2) ≤
        C₀ * (waveAmp Ω s h q ^ 2 + waveMomentum Ω s h q ^ 2 +
          waveTransverseEnergy Ω s h q) ∧
      (∫ p in (0 : ℝ)..1, (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2) ≤
        C₀ * (waveAmp Ω s h q ^ 2 + waveMomentum Ω s h q ^ 2 +
          waveTransverseEnergy Ω s h q) := by
    intro q
    have hb := hbasic hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ (hε_hi.trans hεorb_le) hh hsmall q
    refine ⟨hb.2.2.2.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_left ?_ hC₀_pos.le),
      hb.2.2.2.2.2.2.2.2.2.trans (mul_le_mul_of_nonneg_left ?_ hC₀_pos.le)⟩
    · linarith only [sq_nonneg (waveAmp Ω s h q)]
    · linarith only [sq_nonneg (waveMomentum Ω s h q)]
  have htend :=
    PaperLib.Analysis.RotationalWaterWaves.tendstoLaminarInStripAtInfty_of_waveLocalEnergy_vanish
      (by positivity : 0 < ν) (mul_nonneg hCloc_pos.le hμ_pos.le) hω hs hμ_pos hh
      (fun q ↦ (hbasic_h q).1) (fun q ↦ (hbasic_h q).2) (fun q₀ ↦ (hloc_h q₀).2.2.1) hvanish
  refine ⟨hA_pos, ⟨qStar, hP_crest, hcrest_est.trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (sq_nonneg μ))⟩, htend, fun q₀ ↦ ⟨(hloc_h q₀).1.1,
    (hloc_h q₀).1.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left _ _) hμ_pos.le) (Real.sqrt_nonneg μ)),
    (hloc_h q₀).2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg hμ_pos.le 4))⟩⟩

end CriticalOrbitClassification

end WaterWave
