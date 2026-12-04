/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Scalar Riccati Blow-Up, Superlinear Power Blow-Up, and Two-Sided Exact Blow-Up Rates

This module develops finite-time blow-up comparison theorems, explicit supersolutions, lifespan
upper bounds, and exact asymptotic blow-up rates for scalar Riccati and superlinear power-law
differential inequalities:

1. **Riccati comparison blow-up (`m'(t) ≤ -c * m(t) ^ 2 + K`)**: equilibrium threshold `√(K / c)`,
   logarithmic ratio, blow-up time, hyperbolic comparison supersolution, antitonicity below
   threshold, pointwise comparison, lifespan bounds (`K > 0` and `K = 0`), and positive dual.
2. **Fractional-power superlinear blow-up (`y'(t) ≤ -a * (-y(t)) ^ p + K`, `p > 1`)**: power-law
   blow-up time and supersolution, unperturbed/perturbed comparison and lifespan bounds, and dual.
3. **Two-sided perturbed Riccati exact blow-up rate (`|m'(t) + c * m(t) ^ 2| ≤ K`)**: conversion of
   unboundedness below into blow-up to `-∞`, reciprocal sandwich estimates, exact blow-up rate
   `(T - t) * m(t) → -c⁻¹` (and `c = 1`), vanishing rate for bounded/slow-growth envelopes, and
   positive blow-up dual, in both everywhere-differentiable and locally AC / a.e. formulations.
4. **Positive witnesses and sharpness counterexamples**: exact Riccati blow-up at `(1 / 2) * log 3`
   with rate `-1`, constant equilibrium sharpness at `-√(K / c)`, power-law blow-up at `T = 1`,
   and a cornered non-`C¹` locally AC witness `min (-(1 - t)⁻¹) (-3)` on `[0, 1)`.

## Main declarations

* `ODE.riccatiThreshold`, `ODE.riccatiRatio`, `ODE.riccatiBlowUpTime`, `ODE.riccatiSupersolution`,
  `ODE.riccatiThreshold_pos`, `ODE.one_lt_riccatiRatio`, `ODE.riccatiBlowUpTime_pos`,
  `ODE.riccatiSupersolution_zero`, `ODE.hasDerivAt_riccatiSupersolution`,
  `ODE.tendsto_riccatiSupersolution_atBot`: Riccati supersolution API.
* `ODE.riccati_subsolution_antitoneOn`, `ODE.riccati_subsolution_le_supersolution`,
  `ODE.riccati_subsolution_lifespan_le`, `ODE.pure_riccati_subsolution_le`,
  `ODE.pure_riccati_subsolution_lifespan_le`, `ODE.positive_riccati_lifespan_le`: Riccati
  comparison, finite-time blow-up, pure quadratic case, and positive-sign dual.
* `ODE.powerBlowUpTime`, `ODE.powerSupersolution`, `ODE.powerBlowUpTime_pos`,
  `ODE.powerSupersolution_zero`, `ODE.hasDerivAt_powerSupersolution`,
  `ODE.tendsto_powerSupersolution_atBot`, `ODE.power_subsolution_le_supersolution`,
  `ODE.power_subsolution_lifespan_le`, `ODE.perturbed_power_subsolution_lifespan_le`,
  `ODE.positive_power_lifespan_le`: fractional-power supersolution and blow-up bounds.
* `ODE.tendsto_atBot_of_unbounded_below_of_riccati_upper`,
  `ODE.exists_inv_deriv_and_sandwich_of_perturbed_riccati`,
  `ODE.tendsto_sub_mul_eq_neg_inv_of_perturbed_riccati`,
  `ODE.tendsto_sub_mul_eq_neg_one_of_perturbed_riccati`,
  `ODE.tendsto_sub_mul_eq_zero_of_bounded`,
  `ODE.tendsto_sub_mul_eq_inv_of_perturbed_riccati_pos`,
  `ODE.tendsto_atBot_of_unbounded_below_of_ae_riccati_upper`,
  `ODE.exists_inv_sandwich_of_ae_perturbed_riccati`,
  `ODE.tendsto_sub_mul_eq_neg_inv_of_ae_perturbed_riccati`,
  `ODE.tendsto_sub_mul_eq_neg_one_of_ae_perturbed_riccati`,
  `ODE.tendsto_sub_mul_eq_zero_of_ae_upper`: exact blow-up rates under everywhere and a.e.
  two-sided Riccati perturbations.
* `ODE.riccatiSupersolution_witness`, `ODE.riccati_threshold_sharpness`,
  `ODE.powerSupersolution_witness`, `ODE.ae_perturbed_riccati_corner_witness`: active witnesses
  and threshold sharpness counterexample.
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace ODE

/-! ### 0. Shared comparison and barrier helpers -/

/-- If `m` is continuous on `[0, T)`, differentiable on `(0, T)`, and satisfies `m' t ≤ 0`
whenever `m t < M` for some threshold `M > m 0`, then `m` is antitone on `[0, T)` and stays
at or below `m 0` throughout `[0, T)`. -/
private lemma antitoneOn_of_deriv_nonpos_below {T M : ℝ} {m m' : ℝ → ℝ}
    (hm_cont : ContinuousOn m (Ico 0 T))
    (hm_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt m (m' t) t)
    (hm₀ : m 0 < M)
    (hm_neg : ∀ t ∈ Ioo 0 T, m t < M → m' t ≤ 0) :
    AntitoneOn m (Ico 0 T) ∧ ∀ t ∈ Ico 0 T, m t ≤ m 0 := by
  have hstay : ∀ t ∈ Ico 0 T, m t ≤ m 0 := by
    intro t ht
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := Icc 0 t ∩ m ⁻¹' Iic (m 0)
    have hcont_Icc : ContinuousOn m (Icc 0 t) := hm_cont.mono (Icc_subset_Ico_right ht.2)
    have hS_closed : IsClosed S :=
      hcont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_ne : S.Nonempty := ⟨0, left_mem_Icc.mpr ht.1, le_rfl⟩
    have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
    let s : ℝ := sSup S
    have hs_mem : s ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have hs_lt_t : s < t := lt_of_le_of_ne hs_mem.1.2 fun hst ↦ by
      have : m t ≤ m 0 := hst ▸ hs_mem.2
      linarith
    have hm_gt : ∀ u ∈ Ioc s t, m 0 < m u := by
      intro u hu
      by_contra hle
      push Not at hle
      exact (le_csSup hS_bdd ⟨⟨hs_mem.1.1.trans hu.1.le, hu.2⟩, hle⟩).not_gt hu.1
    have hsub_st : Ioc s t ⊆ Icc 0 t := fun u hu ↦ ⟨hs_mem.1.1.trans hu.1.le, hu.2⟩
    have htend_r : Tendsto m (𝓝[>] s) (𝓝 (m s)) :=
      ((hcont_Icc s hs_mem.1).mono hsub_st).tendsto.mono_left
        (nhdsWithin_le_iff.mpr (Ioc_mem_nhdsGT hs_lt_t))
    have hs_eq : m s = m 0 := by
      refine le_antisymm hs_mem.2 (ge_of_tendsto htend_r ?_)
      filter_upwards [Ioc_mem_nhdsGT hs_lt_t] with u hu
      exact (hm_gt u hu).le
    have hEv : ∀ᶠ u in 𝓝[>] s, m u < M := by
      rw [hs_eq] at htend_r
      exact htend_r.eventually (Iio_mem_nhds hm₀)
    obtain ⟨u, hsu, hu_lt⟩ :=
      (nhdsGT_basis s).eventually_iff.mp hEv
    let w : ℝ := min ((s + t) / 2) ((s + u) / 2)
    have hs_lt_w : s < w := lt_min (by linarith) (by linarith)
    have hw_lt_t : w < t := (min_le_left _ _).trans_lt (by linarith)
    have hw_lt_u : w < u := (min_le_right _ _).trans_lt (by linarith)
    have hanti_w : AntitoneOn m (Icc s w) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s w)
        (hcont_Icc.mono fun x hx ↦ ⟨hs_mem.1.1.trans hx.1, hx.2.trans hw_lt_t.le⟩)
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          exact (hm_deriv x ⟨hs_mem.1.1.trans_lt hx.1,
            hx.2.trans (hw_lt_t.trans ht.2)⟩).hasDerivWithinAt)
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          have hx_mem : x ∈ Ioo 0 T :=
            ⟨hs_mem.1.1.trans_lt hx.1, hx.2.trans (hw_lt_t.trans ht.2)⟩
          exact hm_neg x hx_mem (hu_lt ⟨hx.1, hx.2.trans hw_lt_u⟩))
    have hmw_le : m w ≤ m s := hanti_w (left_mem_Icc.mpr hs_lt_w.le)
      (right_mem_Icc.mpr hs_lt_w.le) hs_lt_w.le
    linarith [hm_gt w ⟨hs_lt_w, hw_lt_t.le⟩]
  refine ⟨antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T) hm_cont
    (fun t ht ↦ by rw [interior_Ico] at ht; exact (hm_deriv t ht).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [interior_Ico] at ht
      exact hm_neg t ht ((hstay t (Ioo_subset_Ico_self ht)).trans_lt hm₀)), hstay⟩

/-- If `m` is continuous on `[0, T)` and dominated on `[0, min T tStar)` by a barrier `u`
with `u(t) → -∞` as `t → tStar⁻` (`tStar > 0`), then `T ≤ tStar`. -/
private lemma lifespan_le_of_comparison_atBot {T tStar : ℝ} {m u : ℝ → ℝ}
    (htStar : 0 < tStar) (hm_cont : ContinuousOn m (Ico 0 T))
    (hcomp : ∀ t ∈ Ico 0 (min T tStar), m t ≤ u t)
    (hu_atBot : Tendsto u (𝓝[<] tStar) atBot) :
    T ≤ tStar := by
  by_contra hlt
  push Not at hlt
  have hmin : min T tStar = tStar := min_eq_right hlt.le
  have hm_tend : Tendsto m (𝓝[<] tStar) (𝓝 (m tStar)) :=
    (hm_cont.continuousAt (Ico_mem_nhds htStar hlt)).tendsto.mono_left nhdsWithin_le_nhds
  have hle_ev : ∀ᶠ t in 𝓝[<] tStar, m t ≤ u t := by
    filter_upwards [Ioo_mem_nhdsLT htStar] with t ht
    exact hcomp t ⟨ht.1.le, hmin.symm ▸ ht.2⟩
  have hm_atBot : Tendsto m (𝓝[<] tStar) atBot :=
    tendsto_atBot_mono' (𝓝[<] tStar) hle_ev hu_atBot
  have hgt_ev : ∀ᶠ t in 𝓝[<] tStar, m tStar - 1 < m t :=
    hm_tend.eventually (Ioi_mem_nhds (by linarith : m tStar - 1 < m tStar))
  obtain ⟨t, ht1, ht2⟩ :=
    ((hm_atBot.eventually (eventually_lt_atBot (m tStar - 1))).and hgt_ev).exists
  linarith

/-! ### 1. Riccati comparison blow-up (`m' ≤ -c * m ^ 2 + K`) -/

section RiccatiDefs

/-- Critical equilibrium magnitude `√(K / c)` for the Riccati inequality
`m'(t) ≤ -c * m(t) ^ 2 + K`. -/
def riccatiThreshold (c K : ℝ) : ℝ := Real.sqrt (K / c)

/-- Explicit defining formula for `ODE.riccatiThreshold`. -/
theorem riccatiThreshold_def (c : ℝ) : riccatiThreshold c = fun K ↦ Real.sqrt (K / c) := rfl

/-- Pointwise evaluation formula for `ODE.riccatiThreshold`. -/
@[simp, grind =]
theorem riccatiThreshold_apply (c K : ℝ) : riccatiThreshold c K = Real.sqrt (K / c) := rfl

/-- Logarithmic ratio `(m₀ - √(K / c)) / (m₀ + √(K / c))` entering the exact blow-up time of the
Riccati comparison equation `u'(t) = -c * u(t) ^ 2 + K` with `u(0) = m₀ < -√(K / c)`. -/
def riccatiRatio (c K m₀ : ℝ) : ℝ := (m₀ - Real.sqrt (K / c)) / (m₀ + Real.sqrt (K / c))

/-- Explicit defining formula for `ODE.riccatiRatio`. -/
theorem riccatiRatio_def (c K : ℝ) :
    riccatiRatio c K = fun m₀ ↦ (m₀ - Real.sqrt (K / c)) / (m₀ + Real.sqrt (K / c)) := rfl

/-- Pointwise evaluation formula for `ODE.riccatiRatio`. -/
@[simp, grind =]
theorem riccatiRatio_apply (c K m₀ : ℝ) :
    riccatiRatio c K m₀ = (m₀ - Real.sqrt (K / c)) / (m₀ + Real.sqrt (K / c)) := rfl

/-- Explicit finite blow-up time `(1 / (2 * √(c * K))) * log (riccatiRatio c K m₀)` for the
Riccati equation `u'(t) = -c * u(t) ^ 2 + K` with initial datum `m₀ < -√(K / c)`. -/
def riccatiBlowUpTime (c K m₀ : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt (c * K))) * Real.log (riccatiRatio c K m₀)

/-- Explicit defining formula for `ODE.riccatiBlowUpTime`. -/
theorem riccatiBlowUpTime_def (c K : ℝ) :
    riccatiBlowUpTime c K = fun m₀ ↦
      (1 / (2 * Real.sqrt (c * K))) * Real.log (riccatiRatio c K m₀) := rfl

/-- Pointwise evaluation formula for `ODE.riccatiBlowUpTime`. -/
@[simp, grind =]
theorem riccatiBlowUpTime_apply (c K m₀ : ℝ) :
    riccatiBlowUpTime c K m₀ =
      (1 / (2 * Real.sqrt (c * K))) * Real.log (riccatiRatio c K m₀) := rfl

/-- Explicit comparison supersolution solving `u'(t) = -c * u(t) ^ 2 + K` with `u(0) = m₀` on
`[0, riccatiBlowUpTime c K m₀)`. -/
def riccatiSupersolution (c K m₀ t : ℝ) : ℝ :=
  Real.sqrt (K / c) *
    ((1 + riccatiRatio c K m₀ * Real.exp (-2 * Real.sqrt (c * K) * t)) /
      (1 - riccatiRatio c K m₀ * Real.exp (-2 * Real.sqrt (c * K) * t)))

/-- Explicit defining formula for `ODE.riccatiSupersolution`. -/
theorem riccatiSupersolution_def (c K m₀ : ℝ) :
    riccatiSupersolution c K m₀ = fun t ↦
      Real.sqrt (K / c) *
        ((1 + riccatiRatio c K m₀ * Real.exp (-2 * Real.sqrt (c * K) * t)) /
          (1 - riccatiRatio c K m₀ * Real.exp (-2 * Real.sqrt (c * K) * t))) := rfl

/-- Pointwise evaluation formula for `ODE.riccatiSupersolution`. -/
@[simp, grind =]
theorem riccatiSupersolution_apply (c K m₀ t : ℝ) :
    riccatiSupersolution c K m₀ t =
      Real.sqrt (K / c) *
        ((1 + riccatiRatio c K m₀ * Real.exp (-2 * Real.sqrt (c * K) * t)) /
          (1 - riccatiRatio c K m₀ * Real.exp (-2 * Real.sqrt (c * K) * t))) := rfl

/-- Strict positivity of `ODE.riccatiThreshold c K` for `c > 0` and `K > 0`. -/
theorem riccatiThreshold_pos {c K : ℝ} (hc : 0 < c) (hK : 0 < K) :
    0 < riccatiThreshold c K := by
  rw [riccatiThreshold_apply]
  exact Real.sqrt_pos.mpr (div_pos hK hc)

/-- For `c > 0`, `K > 0`, and `m₀ < -√(K / c)`, the Riccati ratio exceeds `1`. -/
theorem one_lt_riccatiRatio {c K m₀ : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hm₀ : m₀ < -riccatiThreshold c K) :
    1 < riccatiRatio c K m₀ := by
  rw [riccatiRatio_apply]
  have ha : 0 < Real.sqrt (K / c) := Real.sqrt_pos.mpr (div_pos hK hc)
  have hden : m₀ + Real.sqrt (K / c) < 0 := by linarith [riccatiThreshold_apply c K]
  rw [one_lt_div_of_neg hden]
  linarith

/-- Strict positivity of `ODE.riccatiBlowUpTime c K m₀` for `c > 0`, `K > 0`, and
`m₀ < -√(K / c)`. -/
theorem riccatiBlowUpTime_pos {c K m₀ : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hm₀ : m₀ < -riccatiThreshold c K) :
    0 < riccatiBlowUpTime c K m₀ := by
  rw [riccatiBlowUpTime_apply]
  have hlog : 0 < Real.log (riccatiRatio c K m₀) := Real.log_pos (one_lt_riccatiRatio hc hK hm₀)
  have hsq : 0 < Real.sqrt (c * K) := Real.sqrt_pos.mpr (mul_pos hc hK)
  positivity

/-- Initial value `riccatiSupersolution c K m₀ 0 = m₀` when `c > 0`, `K > 0`, and
`m₀ < -√(K / c)`. -/
theorem riccatiSupersolution_zero {c K m₀ : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hm₀ : m₀ < -riccatiThreshold c K) :
    riccatiSupersolution c K m₀ 0 = m₀ := by
  rw [riccatiSupersolution_apply, riccatiRatio_apply]
  set α : ℝ := Real.sqrt (K / c)
  have hα : α ≠ 0 := (Real.sqrt_pos.mpr (div_pos hK hc)).ne'
  have hden : m₀ + α ≠ 0 := by linarith [riccatiThreshold_apply c K]
  simp only [mul_zero, Real.exp_zero, mul_one]
  have h1 : 1 + (m₀ - α) / (m₀ + α) = 2 * m₀ / (m₀ + α) := by field_simp [hden]; ring
  have h2 : 1 - (m₀ - α) / (m₀ + α) = 2 * α / (m₀ + α) := by field_simp [hden]; ring
  rw [h1, h2]
  field_simp [hden, hα]

private lemma riccatiSupersolution_exp_gt_one {c K m₀ t : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hm₀ : m₀ < -riccatiThreshold c K) (ht : t < riccatiBlowUpTime c K m₀) :
    1 < riccatiRatio c K m₀ * Real.exp (-2 * Real.sqrt (c * K) * t) := by
  have hRpos : 0 < riccatiRatio c K m₀ := zero_lt_one.trans (one_lt_riccatiRatio hc hK hm₀)
  have hsq : 0 < Real.sqrt (c * K) := Real.sqrt_pos.mpr (mul_pos hc hK)
  have h2 : 0 < 2 * Real.sqrt (c * K) := by positivity
  have hmul : 2 * Real.sqrt (c * K) * t < Real.log (riccatiRatio c K m₀) := by
    rw [riccatiBlowUpTime_apply] at ht
    calc
      2 * Real.sqrt (c * K) * t
          < 2 * Real.sqrt (c * K) *
              ((1 / (2 * Real.sqrt (c * K))) * Real.log (riccatiRatio c K m₀)) :=
        mul_lt_mul_of_pos_left ht h2
      _ = Real.log (riccatiRatio c K m₀) := by field_simp [h2.ne']
  have hexp : Real.exp (2 * Real.sqrt (c * K) * t) < riccatiRatio c K m₀ := by
    calc
      Real.exp (2 * Real.sqrt (c * K) * t)
          < Real.exp (Real.log (riccatiRatio c K m₀)) := Real.exp_lt_exp.mpr hmul
      _ = riccatiRatio c K m₀ := Real.exp_log hRpos
  have hneg : -2 * Real.sqrt (c * K) * t = -(2 * Real.sqrt (c * K) * t) := by ring
  rw [hneg, Real.exp_neg, ← div_eq_mul_inv]
  exact (one_lt_div (Real.exp_pos _)).mpr hexp

/-- Pointwise derivative of `ODE.riccatiSupersolution` prior to blow-up: it solves the exact
Riccati ODE `u'(t) = -c * u(t) ^ 2 + K`. -/
theorem hasDerivAt_riccatiSupersolution {c K m₀ t : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hm₀ : m₀ < -riccatiThreshold c K) (ht : t < riccatiBlowUpTime c K m₀) :
    HasDerivAt (riccatiSupersolution c K m₀)
      (-c * (riccatiSupersolution c K m₀ t) ^ 2 + K) t := by
  have hgt : 1 < riccatiRatio c K m₀ * Real.exp (-2 * Real.sqrt (c * K) * t) :=
    riccatiSupersolution_exp_gt_one hc hK hm₀ ht
  let α : ℝ := Real.sqrt (K / c)
  let β : ℝ := -2 * Real.sqrt (c * K)
  let R : ℝ := riccatiRatio c K m₀
  let E : ℝ := R * Real.exp (β * t)
  have hden : 1 - E ≠ 0 := by linarith
  have hE : HasDerivAt (fun s ↦ R * Real.exp (β * s)) (E * β) t := by
    have h1 : HasDerivAt (fun s ↦ β * s) β t := by simpa using (hasDerivAt_id t).const_mul β
    simpa only [E, mul_assoc] using h1.exp.const_mul R
  have hnum : HasDerivAt (fun s ↦ 1 + R * Real.exp (β * s)) (E * β) t := by
    simpa using hE.const_add 1
  have hdenD : HasDerivAt (fun s ↦ 1 - R * Real.exp (β * s)) (-(E * β)) t :=
    hE.const_sub 1
  have hq : HasDerivAt (fun s ↦ α * ((1 + R * Real.exp (β * s)) / (1 - R * Real.exp (β * s))))
      (α * ((E * β * (1 - E) - (1 + E) * -(E * β)) / (1 - E) ^ 2)) t := by
    exact ((hnum.div hdenD hden).const_mul α).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hαsq : α ^ 2 = K / c := Real.sq_sqrt (div_nonneg hK.le hc.le)
  have hαβ : α * β = -2 * K := by
    have hmul : Real.sqrt (K / c) * Real.sqrt (c * K) = K := by
      rw [← Real.sqrt_mul (div_nonneg hK.le hc.le)]
      have hsimp : K / c * (c * K) = K ^ 2 := by field_simp [hc.ne']
      rw [hsimp, Real.sqrt_sq hK.le]
    dsimp only [α, β]
    linarith
  have hcαsq : c * α ^ 2 = K := by rw [hαsq]; field_simp [hc.ne']
  have heq : α * ((E * β * (1 - E) - (1 + E) * -(E * β)) / (1 - E) ^ 2) =
      -c * (α * ((1 + E) / (1 - E))) ^ 2 + K := by
    have hnum_eq : α * (E * β * (1 - E) - (1 + E) * -(E * β)) =
        -c * (α * (1 + E)) ^ 2 + K * (1 - E) ^ 2 := by
      calc
        α * (E * β * (1 - E) - (1 + E) * -(E * β))
            = (α * β) * (2 * E) := by ring
        _ = (-2 * K) * (2 * E) := by rw [hαβ]
        _ = -K * (1 + E) ^ 2 + K * (1 - E) ^ 2 := by ring
        _ = -(c * α ^ 2) * (1 + E) ^ 2 + K * (1 - E) ^ 2 := by rw [hcαsq]
        _ = -c * (α * (1 + E)) ^ 2 + K * (1 - E) ^ 2 := by ring
    calc
      α * ((E * β * (1 - E) - (1 + E) * -(E * β)) / (1 - E) ^ 2)
          = (α * (E * β * (1 - E) - (1 + E) * -(E * β))) / (1 - E) ^ 2 := by ring
      _ = (-c * (α * (1 + E)) ^ 2 + K * (1 - E) ^ 2) / (1 - E) ^ 2 := by rw [hnum_eq]
      _ = -c * (α * ((1 + E) / (1 - E))) ^ 2 + K := by field_simp [hden]
  rw [riccatiSupersolution_apply, riccatiSupersolution_def]
  rw [heq] at hq
  exact hq

/-- As `t → riccatiBlowUpTime c K m₀` from below, `ODE.riccatiSupersolution c K m₀ t → -∞`. -/
theorem tendsto_riccatiSupersolution_atBot {c K m₀ : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hm₀ : m₀ < -riccatiThreshold c K) :
    Tendsto (riccatiSupersolution c K m₀) (𝓝[<] (riccatiBlowUpTime c K m₀)) atBot := by
  let tStar : ℝ := riccatiBlowUpTime c K m₀
  let R : ℝ := riccatiRatio c K m₀
  let α : ℝ := Real.sqrt (K / c)
  have hα : 0 < α := Real.sqrt_pos.mpr (div_pos hK hc)
  have hRpos : 0 < R := zero_lt_one.trans (one_lt_riccatiRatio hc hK hm₀)
  have hsq : 0 < Real.sqrt (c * K) := Real.sqrt_pos.mpr (mul_pos hc hK)
  have hE_at : R * Real.exp (-2 * Real.sqrt (c * K) * tStar) = 1 := by
    have harg : -2 * Real.sqrt (c * K) * tStar = -Real.log R := by
      dsimp only [tStar, R]
      rw [riccatiBlowUpTime_apply]
      field_simp [hsq.ne']
    rw [harg, Real.exp_neg, Real.exp_log hRpos, mul_inv_cancel₀ hRpos.ne']
  have hE_tend : Tendsto (fun t ↦ R * Real.exp (-2 * Real.sqrt (c * K) * t))
      (𝓝[<] tStar) (𝓝 1) := by
    have hcont : Continuous (fun t ↦ R * Real.exp (-2 * Real.sqrt (c * K) * t)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have h1 := (hcont.continuousAt (x := tStar)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio tStar))
    rwa [hE_at] at h1
  have hnum_tend : Tendsto (fun t ↦ α * (1 + R * Real.exp (-2 * Real.sqrt (c * K) * t)))
      (𝓝[<] tStar) (𝓝 (α * 2)) := by
    simpa [one_add_one_eq_two] using (hE_tend.const_add 1).const_mul α
  have hden_zero : Tendsto (fun t ↦ 1 - R * Real.exp (-2 * Real.sqrt (c * K) * t))
      (𝓝[<] tStar) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hE_tend, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 1 - R * Real.exp (-2 * Real.sqrt (c * K) * t) < 0
    linarith [riccatiSupersolution_exp_gt_one hc hK hm₀ ht]
  have hinv_atBot : Tendsto (fun t ↦ (1 - R * Real.exp (-2 * Real.sqrt (c * K) * t))⁻¹)
      (𝓝[<] tStar) atBot :=
    tendsto_inv_nhdsLT_zero.comp hden_zero
  have hprod := Tendsto.pos_mul_atBot (by positivity : 0 < α * 2) hnum_tend hinv_atBot
  refine hprod.congr fun t ↦ ?_
  rw [riccatiSupersolution_apply]
  dsimp only [α, R]
  ring

end RiccatiDefs

section RiccatiComparison

/-- **Antitonicity below the negative Riccati equilibrium.**
If `m` is continuous on `[0, T)`, satisfies `m'(t) ≤ -c * m(t) ^ 2 + K` on `(0, T)` with
`c > 0`, `K > 0`, and starts strictly below `-√(K / c)`, then `m` is antitone on `[0, T)` and stays
at or below `m 0` throughout `[0, T)`. -/
theorem riccati_subsolution_antitoneOn {c K T : ℝ} {m m' : ℝ → ℝ}
    (hc : 0 < c) (hK : 0 < K)
    (hm_cont : ContinuousOn m (Ico 0 T))
    (hm_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt m (m' t) t)
    (hm_ineq : ∀ t ∈ Ioo 0 T, m' t ≤ -c * (m t) ^ 2 + K)
    (hm₀ : m 0 < -riccatiThreshold c K) :
    AntitoneOn m (Ico 0 T) ∧ ∀ t ∈ Ico 0 T, m t ≤ m 0 := by
  refine antitoneOn_of_deriv_nonpos_below hm_cont hm_deriv hm₀ fun t ht hmt ↦ ?_
  have ha_pos : 0 < Real.sqrt (K / c) := Real.sqrt_pos.mpr (div_pos hK hc)
  have hneg : Real.sqrt (K / c) < -m t := by linarith [riccatiThreshold_apply c K]
  have hsq_gt : K / c < (m t) ^ 2 := by
    have h1 : (Real.sqrt (K / c)) ^ 2 < (-m t) ^ 2 := by nlinarith
    rwa [Real.sq_sqrt (div_nonneg hK.le hc.le), neg_sq] at h1
  have hK_lt : K < c * (m t) ^ 2 := by
    have := mul_lt_mul_of_pos_left hsq_gt hc
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  linarith [hm_ineq t ht]

/-- **Riccati subsolution comparison.**
If `m` is continuous on `[0, T)`, satisfies `m'(t) ≤ -c * m(t) ^ 2 + K` on `(0, T)` with
`c > 0`, `K > 0`, and `m 0 < -√(K / c)`, then `m t ≤ riccatiSupersolution c K (m 0) t` for all
`t ∈ [0, min T (riccatiBlowUpTime c K (m 0)))`. -/
theorem riccati_subsolution_le_supersolution {c K T : ℝ} {m m' : ℝ → ℝ}
    (hc : 0 < c) (hK : 0 < K)
    (hm_cont : ContinuousOn m (Ico 0 T))
    (hm_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt m (m' t) t)
    (hm_ineq : ∀ t ∈ Ioo 0 T, m' t ≤ -c * (m t) ^ 2 + K)
    (hm₀ : m 0 < -riccatiThreshold c K) :
    ∀ t ∈ Ico 0 (min T (riccatiBlowUpTime c K (m 0))),
      m t ≤ riccatiSupersolution c K (m 0) t := by
  have hstay := (riccati_subsolution_antitoneOn hc hK hm_cont hm_deriv hm_ineq hm₀).2
  let α : ℝ := Real.sqrt (K / c)
  have hα : 0 < α := Real.sqrt_pos.mpr (div_pos hK hc)
  have hαsq : α ^ 2 = K / c := Real.sq_sqrt (div_nonneg hK.le hc.le)
  have hcα : 2 * c * α = 2 * Real.sqrt (c * K) := by
    have hmul : c * Real.sqrt (K / c) = Real.sqrt (c * K) := by
      have hsq_eq : (c * Real.sqrt (K / c)) ^ 2 = c * K := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hK.le hc.le)]
        field_simp [hc.ne']
      rw [← hsq_eq, Real.sqrt_sq (mul_nonneg hc.le (Real.sqrt_nonneg _))]
    dsimp only [α]; linarith
  let g : ℝ → ℝ := fun t ↦ Real.log ((m t - α) / (m t + α)) + 2 * Real.sqrt (c * K) * t
  have hms_lt : ∀ s ∈ Ico 0 T, m s < -α := fun s hs ↦
    (hstay s hs).trans_lt (by simpa [riccatiThreshold_apply] using hm₀)
  have hrat_pos : ∀ s ∈ Ico 0 T, 0 < (m s - α) / (m s + α) := fun s hs ↦
    div_pos_of_neg_of_neg (by linarith [hms_lt s hs]) (by linarith [hms_lt s hs])
  have hg_cont : ContinuousOn g (Ico 0 T) := by
    have hq_cont : ContinuousOn (fun s ↦ (m s - α) / (m s + α)) (Ico 0 T) :=
      (hm_cont.sub continuousOn_const).div (hm_cont.add continuousOn_const)
        (fun s hs ↦ by linarith [hms_lt s hs])
    have hlog_cont : ContinuousOn (fun s ↦ Real.log ((m s - α) / (m s + α))) (Ico 0 T) :=
      fun s hs ↦ (Real.continuousAt_log (hrat_pos s hs).ne').comp_continuousWithinAt
        (f := fun x ↦ (m x - α) / (m x + α)) (hq_cont s hs)
    exact hlog_cont.add (continuousOn_const.mul continuousOn_id)
  have hg_deriv : ∀ s ∈ Ioo 0 T,
      HasDerivAt g (2 * α * m' s / ((m s) ^ 2 - α ^ 2) + 2 * Real.sqrt (c * K)) s := by
    intro s hs
    have hs_Ico : s ∈ Ico 0 T := Ioo_subset_Ico_self hs
    have hlt := hms_lt s hs_Ico
    have hnum_ne : m s - α ≠ 0 := by linarith
    have hden_s : m s + α ≠ 0 := by linarith
    have hsq_pos : 0 < (m s) ^ 2 - α ^ 2 := by nlinarith
    have hq_d : HasDerivAt (fun x ↦ (m x - α) / (m x + α))
        ((m' s * (m s + α) - (m s - α) * m' s) / (m s + α) ^ 2) s :=
      (((hm_deriv s hs).sub_const α).div ((hm_deriv s hs).add_const α) hden_s).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hlog_d : HasDerivAt (fun x ↦ Real.log ((m x - α) / (m x + α)))
        (((m' s * (m s + α) - (m s - α) * m' s) / (m s + α) ^ 2) /
          ((m s - α) / (m s + α))) s :=
      hq_d.log (hrat_pos s hs_Ico).ne'
    have hlin_d : HasDerivAt (fun x ↦ 2 * Real.sqrt (c * K) * x) (2 * Real.sqrt (c * K)) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * Real.sqrt (c * K))
    have hsimp : ((m' s * (m s + α) - (m s - α) * m' s) / (m s + α) ^ 2) /
        ((m s - α) / (m s + α)) = 2 * α * m' s / ((m s) ^ 2 - α ^ 2) := by
      field_simp [hden_s, hnum_ne, hsq_pos.ne']
      ring
    rw [hsimp] at hlog_d
    exact (hlog_d.add hlin_d).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hg_anti : AntitoneOn g (Ico 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T) hg_cont
      (fun s hs ↦ by rw [interior_Ico] at hs; exact (hg_deriv s hs).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [interior_Ico] at hs
        have hlt := hms_lt s (Ioo_subset_Ico_self hs)
        have hsq_pos : 0 < (m s) ^ 2 - α ^ 2 := by nlinarith
        have hK_eq : K = c * α ^ 2 := by rw [hαsq]; field_simp [hc.ne']
        have hmul_ineq : 2 * α * m' s ≤ -(2 * Real.sqrt (c * K)) * ((m s) ^ 2 - α ^ 2) := by
          calc
            2 * α * m' s ≤ 2 * α * (-c * (m s) ^ 2 + K) :=
              mul_le_mul_of_nonneg_left (hm_ineq s hs) (by positivity)
            _ = -(2 * c * α) * ((m s) ^ 2 - α ^ 2) := by rw [hK_eq]; ring
            _ = -(2 * Real.sqrt (c * K)) * ((m s) ^ 2 - α ^ 2) := by rw [hcα]
        linarith [(div_le_iff₀ hsq_pos).mpr hmul_ineq])
  intro t ht
  have htT : t ∈ Ico 0 T := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  have htB : t < riccatiBlowUpTime c K (m 0) := ht.2.trans_le (min_le_right _ _)
  have hgt : g t ≤ g 0 := hg_anti (left_mem_Ico.mpr (ht.1.trans_lt htT.2)) htT ht.1
  have hlog_le : Real.log ((m t - α) / (m t + α)) ≤
      Real.log (riccatiRatio c K (m 0)) + (-2 * Real.sqrt (c * K) * t) := by
    dsimp only [g] at hgt; rw [riccatiRatio_apply]; linarith
  have hE_le : (m t - α) / (m t + α) ≤
      riccatiRatio c K (m 0) * Real.exp (-2 * Real.sqrt (c * K) * t) := by
    have hRpos : 0 < riccatiRatio c K (m 0) :=
      zero_lt_one.trans (one_lt_riccatiRatio hc hK hm₀)
    have h1 := Real.exp_le_exp.mpr hlog_le
    rwa [Real.exp_log (hrat_pos t htT), Real.exp_add, Real.exp_log hRpos] at h1
  set E : ℝ := riccatiRatio c K (m 0) * Real.exp (-2 * Real.sqrt (c * K) * t)
  have hE_gt : 1 < E := riccatiSupersolution_exp_gt_one hc hK hm₀ htB
  have hden_neg : m t + α < 0 := by linarith [hms_lt t htT]
  have h1 : E * (m t + α) ≤ m t - α := (div_le_iff_of_neg hden_neg).mp hE_le
  have h3 : m t ≤ -α * (E + 1) / (E - 1) :=
    (le_div_iff₀ (by linarith : 0 < E - 1)).mpr (by linarith)
  rw [riccatiSupersolution_apply]
  have heq : α * ((1 + E) / (1 - E)) = -α * (E + 1) / (E - 1) := by
    have hne1 : 1 - E ≠ 0 := by linarith
    have hne2 : E - 1 ≠ 0 := by linarith
    field_simp [hne1, hne2]; ring
  simpa only [α, E, heq] using h3

/-- **Finite-time Riccati blow-up bound.**
Under the hypotheses of `ODE.riccati_subsolution_le_supersolution`, the interval length `T` cannot
exceed `ODE.riccatiBlowUpTime c K (m 0)`. -/
theorem riccati_subsolution_lifespan_le {c K T : ℝ} {m m' : ℝ → ℝ}
    (hc : 0 < c) (hK : 0 < K)
    (hm_cont : ContinuousOn m (Ico 0 T))
    (hm_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt m (m' t) t)
    (hm_ineq : ∀ t ∈ Ioo 0 T, m' t ≤ -c * (m t) ^ 2 + K)
    (hm₀ : m 0 < -riccatiThreshold c K) :
    T ≤ riccatiBlowUpTime c K (m 0) :=
  lifespan_le_of_comparison_atBot (riccatiBlowUpTime_pos hc hK hm₀) hm_cont
    (riccati_subsolution_le_supersolution hc hK hm_cont hm_deriv hm_ineq hm₀)
    (tendsto_riccatiSupersolution_atBot hc hK hm₀)

/-- **Pure quadratic Riccati comparison (`K = 0`).**
If `m` is continuous on `[0, T)`, satisfies `m'(t) ≤ -c * m(t) ^ 2` on `(0, T)` with `c > 0`, and
starts at `m 0 < 0`, then `m t ≤ m 0 / (1 + c * m 0 * t)` on `[0, min T (-1 / (c * m 0)))`. -/
theorem pure_riccati_subsolution_le {c T : ℝ} {m m' : ℝ → ℝ}
    (hc : 0 < c)
    (hm_cont : ContinuousOn m (Ico 0 T))
    (hm_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt m (m' t) t)
    (hm_ineq : ∀ t ∈ Ioo 0 T, m' t ≤ -c * (m t) ^ 2)
    (hm₀ : m 0 < 0) :
    ∀ t ∈ Ico 0 (min T (-1 / (c * m 0))), m t ≤ m 0 / (1 + c * m 0 * t) := by
  have hstay : ∀ t ∈ Ico 0 T, m t ≤ m 0 :=
    (antitoneOn_of_deriv_nonpos_below hm_cont hm_deriv hm₀ fun t ht _ ↦
      (hm_ineq t ht).trans (by nlinarith [sq_nonneg (m t)])).2
  have hm_neg : ∀ s ∈ Ico 0 T, m s < 0 := fun s hs ↦ (hstay s hs).trans_lt hm₀
  let g : ℝ → ℝ := fun t ↦ (m t)⁻¹ - c * t
  have hg_cont : ContinuousOn g (Ico 0 T) :=
    (hm_cont.inv₀ fun s hs ↦ (hm_neg s hs).ne).sub (continuousOn_const.mul continuousOn_id)
  have hg_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt g (-(m' s) / (m s) ^ 2 - c) s := fun s hs ↦ by
    have hd1 := (hm_deriv s hs).inv (hm_neg s (Ioo_subset_Ico_self hs)).ne
    have hd2 : HasDerivAt (fun x ↦ c * x) c s := by simpa using (hasDerivAt_id s).const_mul c
    exact (hd1.sub hd2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hg_mono : MonotoneOn g (Ico 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 T) hg_cont
      (fun s hs ↦ by rw [interior_Ico] at hs; exact (hg_deriv s hs).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [interior_Ico] at hs
        have hsq : 0 < (m s) ^ 2 := sq_pos_of_ne_zero (hm_neg s (Ioo_subset_Ico_self hs)).ne
        have hdiv : c ≤ -(m' s) / (m s) ^ 2 := (le_div_iff₀ hsq).mpr (by linarith [hm_ineq s hs])
        linarith)
  intro t ht
  have htT : t ∈ Ico 0 T := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  have htB : t < -1 / (c * m 0) := ht.2.trans_le (min_le_right _ _)
  have hge : g 0 ≤ g t := hg_mono (left_mem_Ico.mpr (ht.1.trans_lt htT.2)) htT ht.1
  have hinv : (1 + c * m 0 * t) / m 0 ≤ (m t)⁻¹ := by
    have h1 : (m 0)⁻¹ + c * t ≤ (m t)⁻¹ := by dsimp only [g] at hge; linarith
    have hlhs : (m 0)⁻¹ + c * t = (1 + c * m 0 * t) / m 0 := by field_simp [hm₀.ne]
    rwa [hlhs] at h1
  have hcm_neg : c * m 0 < 0 := mul_neg_of_pos_of_neg hc hm₀
  have hden_pos : 0 < 1 + c * m 0 * t := by
    have hmul := mul_lt_mul_of_neg_left htB hcm_neg
    have hsimp : (c * m 0) * (-1 / (c * m 0)) = -1 := by
      rw [mul_div_cancel₀ (-1) hcm_neg.ne]
    linarith
  have hmt_neg : m t < 0 := hm_neg t htT
  have hmul_le : 1 ≤ m t * ((1 + c * m 0 * t) / m 0) := by
    have h1 := mul_le_mul_of_nonpos_left hinv hmt_neg.le
    rwa [mul_inv_cancel₀ hmt_neg.ne] at h1
  have hmul_m0 : m t * (1 + c * m 0 * t) ≤ m 0 := by
    have h1 := mul_le_mul_of_nonpos_right hmul_le hm₀.le
    have h2 : m t * ((1 + c * m 0 * t) / m 0) * m 0 = m t * (1 + c * m 0 * t) := by
      field_simp [hm₀.ne]
    linarith
  exact (le_div_iff₀ hden_pos).mpr hmul_m0

/-- **Pure quadratic Riccati lifespan bound (`K = 0`).**
If `m` is continuous on `[0, T)`, satisfies `m'(t) ≤ -c * m(t) ^ 2` on `(0, T)` with `c > 0`, and
starts at `m 0 < 0`, then `T ≤ -1 / (c * m 0)`. -/
theorem pure_riccati_subsolution_lifespan_le {c T : ℝ} {m m' : ℝ → ℝ}
    (hc : 0 < c)
    (hm_cont : ContinuousOn m (Ico 0 T))
    (hm_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt m (m' t) t)
    (hm_ineq : ∀ t ∈ Ioo 0 T, m' t ≤ -c * (m t) ^ 2)
    (hm₀ : m 0 < 0) :
    T ≤ -1 / (c * m 0) := by
  let tStar : ℝ := -1 / (c * m 0)
  have hcm_neg : c * m 0 < 0 := mul_neg_of_pos_of_neg hc hm₀
  have htStar_pos : 0 < tStar := div_pos_of_neg_of_neg (by norm_num) hcm_neg
  have hcm_mul : (c * m 0) * tStar = -1 := by
    dsimp only [tStar]; exact mul_div_cancel₀ (-1) hcm_neg.ne
  have hden_tend : Tendsto (fun t ↦ 1 + c * m 0 * t) (𝓝[<] tStar) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun t ↦ 1 + c * m 0 * t) :=
        continuous_const.add (continuous_const.mul continuous_id)
      have hval : 1 + c * m 0 * tStar = 0 := by linarith
      simpa [hval] using
        (hcont.continuousAt (x := tStar)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio tStar))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change 0 < 1 + c * m 0 * t
      have hmul := mul_lt_mul_of_neg_left ht hcm_neg
      linarith
  have hu_tend : Tendsto (fun t ↦ m 0 / (1 + c * m 0 * t)) (𝓝[<] tStar) atBot :=
    (Tendsto.neg_mul_atTop hm₀ tendsto_const_nhds
      (tendsto_inv_nhdsGT_zero.comp hden_tend)).congr fun t ↦ (div_eq_mul_inv _ _).symm
  exact lifespan_le_of_comparison_atBot htStar_pos hm_cont
    (pure_riccati_subsolution_le hc hm_cont hm_deriv hm_ineq hm₀) hu_tend

/-- **Positive-sign dual Riccati lifespan bound.**
If `M` is continuous on `[0, T)`, satisfies `M'(t) ≥ c * M(t) ^ 2 - K` on `(0, T)` with
`c > 0`, `K > 0`, and `M 0 > √(K / c)`, then `T ≤ riccatiBlowUpTime c K (-M 0)`. -/
theorem positive_riccati_lifespan_le {c K T : ℝ} {M M' : ℝ → ℝ}
    (hc : 0 < c) (hK : 0 < K)
    (hM_cont : ContinuousOn M (Ico 0 T))
    (hM_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt M (M' t) t)
    (hM_ineq : ∀ t ∈ Ioo 0 T, c * (M t) ^ 2 - K ≤ M' t)
    (hM₀ : riccatiThreshold c K < M 0) :
    T ≤ riccatiBlowUpTime c K (-M 0) :=
  riccati_subsolution_lifespan_le (m := fun t ↦ -M t) (m' := fun t ↦ -M' t) hc hK
    hM_cont.neg (fun t ht ↦ (hM_deriv t ht).neg)
    (fun t ht ↦ by nlinarith [hM_ineq t ht]) (by linarith)

end RiccatiComparison

/-! ### 2. Fractional-power / superlinear blow-up (`y' ≤ -a * (-y) ^ p + K`) -/

section PowerDefs

/-- Explicit finite blow-up time `(-y₀) ^ (1 - p) / (a * (p - 1))` for the superlinear scalar ODE
`u'(t) = -a * (-u(t)) ^ p` with `a > 0`, `p > 1`, and `y₀ < 0`. -/
def powerBlowUpTime (a p y₀ : ℝ) : ℝ := (-y₀) ^ (1 - p) / (a * (p - 1))

/-- Explicit defining formula for `ODE.powerBlowUpTime`. -/
theorem powerBlowUpTime_def (a p : ℝ) :
    powerBlowUpTime a p = fun y₀ ↦ (-y₀) ^ (1 - p) / (a * (p - 1)) := rfl

/-- Pointwise evaluation formula for `ODE.powerBlowUpTime`. -/
@[simp, grind =]
theorem powerBlowUpTime_apply (a p y₀ : ℝ) :
    powerBlowUpTime a p y₀ = (-y₀) ^ (1 - p) / (a * (p - 1)) := rfl

/-- Explicit comparison supersolution solving `u'(t) = -a * (-u(t)) ^ p` with `u(0) = y₀ < 0` on
`[0, powerBlowUpTime a p y₀)`. -/
def powerSupersolution (a p y₀ t : ℝ) : ℝ :=
  -((-y₀) ^ (1 - p) - a * (p - 1) * t) ^ (1 / (1 - p))

/-- Explicit defining formula for `ODE.powerSupersolution`. -/
theorem powerSupersolution_def (a p y₀ : ℝ) :
    powerSupersolution a p y₀ = fun t ↦
      -((-y₀) ^ (1 - p) - a * (p - 1) * t) ^ (1 / (1 - p)) := rfl

/-- Pointwise evaluation formula for `ODE.powerSupersolution`. -/
@[simp, grind =]
theorem powerSupersolution_apply (a p y₀ t : ℝ) :
    powerSupersolution a p y₀ t =
      -((-y₀) ^ (1 - p) - a * (p - 1) * t) ^ (1 / (1 - p)) := rfl

/-- Strict positivity of `ODE.powerBlowUpTime a p y₀` for `a > 0`, `p > 1`, and `y₀ < 0`. -/
theorem powerBlowUpTime_pos {a p y₀ : ℝ} (ha : 0 < a) (hp : 1 < p) (hy₀ : y₀ < 0) :
    0 < powerBlowUpTime a p y₀ := by
  rw [powerBlowUpTime_apply]
  exact div_pos (Real.rpow_pos_of_pos (by linarith) _) (mul_pos ha (by linarith))

/-- Initial value `powerSupersolution a p y₀ 0 = y₀` for `p > 1` and `y₀ < 0`. -/
theorem powerSupersolution_zero {a p y₀ : ℝ} (hp : 1 < p) (hy₀ : y₀ < 0) :
    powerSupersolution a p y₀ 0 = y₀ := by
  rw [powerSupersolution_apply]
  have hpos : 0 < -y₀ := by linarith
  simp only [mul_zero, sub_zero]
  rw [← Real.rpow_mul hpos.le, mul_one_div_cancel (by linarith : 1 - p ≠ 0),
    Real.rpow_one, neg_neg]

private lemma powerSupersolution_base_pos {a p y₀ t : ℝ} (ha : 0 < a) (hp : 1 < p)
    (hy₀ : y₀ < 0) (ht : t < powerBlowUpTime a p y₀) :
    0 < (-y₀) ^ (1 - p) - a * (p - 1) * t := by
  have _hy₀ : 0 < -y₀ := neg_pos.mpr hy₀
  rw [powerBlowUpTime_apply] at ht
  have hden : 0 < a * (p - 1) := mul_pos ha (by linarith)
  have hmul := mul_lt_mul_of_pos_left ht hden
  rw [mul_div_cancel₀ _ hden.ne'] at hmul
  linarith [Real.rpow_pos_of_pos _hy₀ (1 - p)]

/-- Pointwise derivative of `ODE.powerSupersolution` prior to blow-up: for `y₀ < 0`, it solves the
exact superlinear ODE `u'(t) = -a * (-u(t)) ^ p`. -/
theorem hasDerivAt_powerSupersolution {a p y₀ t : ℝ} (ha : 0 < a) (hp : 1 < p) (hy₀ : y₀ < 0)
    (ht : t < powerBlowUpTime a p y₀) :
    HasDerivAt (powerSupersolution a p y₀)
      (-a * (-powerSupersolution a p y₀ t) ^ p) t := by
  have hbase : 0 < (-y₀) ^ (1 - p) - a * (p - 1) * t :=
    powerSupersolution_base_pos ha hp hy₀ ht
  have hne : 1 - p ≠ 0 := by linarith
  let B : ℝ → ℝ := fun s ↦ (-y₀) ^ (1 - p) - a * (p - 1) * s
  have hB : HasDerivAt B (-(a * (p - 1))) t := by
    have h1 : HasDerivAt (fun s ↦ a * (p - 1) * s) (a * (p - 1)) t := by
      simpa using (hasDerivAt_id t).const_mul (a * (p - 1))
    exact h1.const_sub ((-y₀) ^ (1 - p))
  have hrpow : HasDerivAt (fun s ↦ (B s) ^ (1 / (1 - p)))
      ((1 / (1 - p)) * (B t) ^ (1 / (1 - p) - 1) * -(a * (p - 1))) t :=
    ((Real.hasDerivAt_rpow_const (Or.inl hbase.ne') (p := 1 / (1 - p))).comp t
      hB).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hneg : HasDerivAt (fun s ↦ -(B s) ^ (1 / (1 - p)))
      (-((1 / (1 - p)) * (B t) ^ (1 / (1 - p) - 1) * -(a * (p - 1)))) t :=
    hrpow.neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hcoeff : -((1 / (1 - p)) * (B t) ^ (1 / (1 - p) - 1) * -(a * (p - 1))) =
      -a * (-powerSupersolution a p y₀ t) ^ p := by
    rw [powerSupersolution_apply, neg_neg, ← Real.rpow_mul hbase.le]
    have hmul_exp : (1 / (1 - p)) * p = 1 / (1 - p) - 1 := by field_simp [hne]; ring
    have hcancel : (1 / (1 - p)) * (p - 1) = -1 := by field_simp [hne]; ring
    rw [hmul_exp]
    calc
      -((1 / (1 - p)) * (B t) ^ (1 / (1 - p) - 1) * -(a * (p - 1)))
          = a * ((1 / (1 - p)) * (p - 1)) * (B t) ^ (1 / (1 - p) - 1) := by ring
      _ = -a * (B t) ^ (1 / (1 - p) - 1) := by rw [hcancel]; ring
  rw [powerSupersolution_def]
  rw [hcoeff] at hneg
  exact hneg

/-- As `t → powerBlowUpTime a p y₀` from below (for `y₀ < 0`),
`ODE.powerSupersolution a p y₀ t → -∞`. -/
theorem tendsto_powerSupersolution_atBot {a p y₀ : ℝ} (ha : 0 < a) (hp : 1 < p) (hy₀ : y₀ < 0) :
    Tendsto (powerSupersolution a p y₀) (𝓝[<] (powerBlowUpTime a p y₀)) atBot := by
  let tStar : ℝ := powerBlowUpTime a p y₀
  have hden : 0 < a * (p - 1) := mul_pos ha (by linarith)
  have hB_tend : Tendsto (fun t ↦ (-y₀) ^ (1 - p) - a * (p - 1) * t) (𝓝[<] tStar) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun t ↦ (-y₀) ^ (1 - p) - a * (p - 1) * t) :=
        continuous_const.sub (continuous_const.mul continuous_id)
      have hval : (-y₀) ^ (1 - p) - a * (p - 1) * tStar = 0 := by
        dsimp only [tStar]; rw [powerBlowUpTime_apply, mul_div_cancel₀ _ hden.ne', sub_self]
      simpa [hval] using
        (hcont.continuousAt (x := tStar)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio tStar))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact powerSupersolution_base_pos ha hp hy₀ ht
  have hexp_pos : 0 < 1 / (p - 1) := div_pos zero_lt_one (by linarith)
  have hinv_tend : Tendsto (fun t ↦ ((-y₀) ^ (1 - p) - a * (p - 1) * t) ^ (1 / (p - 1)))
      (𝓝[<] tStar) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun x : ℝ ↦ x ^ (1 / (p - 1))) (𝓝 0) (𝓝 ((0 : ℝ) ^ (1 / (p - 1)))) :=
        (Real.continuous_rpow_const hexp_pos.le).continuousAt.tendsto
      rw [Real.zero_rpow hexp_pos.ne'] at h0
      exact h0.comp (hB_tend.mono_right nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Real.rpow_pos_of_pos (powerSupersolution_base_pos ha hp hy₀ ht) _
  have hrpow_atTop :
      Tendsto (fun t ↦ ((-y₀) ^ (1 - p) - a * (p - 1) * t) ^ (1 / (1 - p)))
        (𝓝[<] tStar) atTop := by
    refine (tendsto_inv_nhdsGT_zero.comp hinv_tend).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hbase := powerSupersolution_base_pos ha hp hy₀ ht
    have heq : 1 / (1 - p) = -(1 / (p - 1)) := by
      field_simp [show 1 - p ≠ 0 by linarith, show p - 1 ≠ 0 by linarith]; ring
    change (((-y₀) ^ (1 - p) - a * (p - 1) * t) ^ (1 / (p - 1)))⁻¹ = _
    rw [heq, Real.rpow_neg hbase.le]
  exact (tendsto_neg_atTop_atBot.comp hrpow_atTop).congr fun t ↦ (powerSupersolution_apply ..).symm

end PowerDefs

section PowerComparison

/-- **Fractional-power subsolution comparison.**
If `y` is continuous on `[0, T)`, satisfies `y'(t) ≤ -a * (-y(t)) ^ p` on `(0, T)` with `a > 0`,
`p > 1`, and `y 0 < 0`, then `y t ≤ powerSupersolution a p (y 0) t` for all
`t ∈ [0, min T (powerBlowUpTime a p (y 0)))`. -/
theorem power_subsolution_le_supersolution {a p T : ℝ} {y y' : ℝ → ℝ}
    (ha : 0 < a) (hp : 1 < p)
    (hy_cont : ContinuousOn y (Ico 0 T))
    (hy_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt y (y' t) t)
    (hy_ineq : ∀ t ∈ Ioo 0 T, y' t ≤ -a * (-y t) ^ p)
    (hy₀ : y 0 < 0) :
    ∀ t ∈ Ico 0 (min T (powerBlowUpTime a p (y 0))),
      y t ≤ powerSupersolution a p (y 0) t := by
  have hstay : ∀ t ∈ Ico 0 T, y t ≤ y 0 :=
    (antitoneOn_of_deriv_nonpos_below hy_cont hy_deriv hy₀ fun t ht hyt ↦
      (hy_ineq t ht).trans (by
        have : 0 ≤ a * (-y t) ^ p := mul_nonneg ha.le (Real.rpow_nonneg (by linarith) p)
        linarith)).2
  have hy_pos : ∀ s ∈ Ico 0 T, 0 < -y s := fun s hs ↦ by linarith [hstay s hs]
  let g : ℝ → ℝ := fun t ↦ (-y t) ^ (1 - p) + a * (p - 1) * t
  have hg_cont : ContinuousOn g (Ico 0 T) := by
    have hneg_cont : ContinuousOn (fun s ↦ -y s) (Ico 0 T) := hy_cont.neg
    have h1 : ContinuousOn (fun s ↦ (-y s) ^ (1 - p)) (Ico 0 T) :=
      fun s hs ↦ (Real.continuousAt_rpow_const (-y s) (1 - p)
        (Or.inl (hy_pos s hs).ne')).comp_continuousWithinAt (f := fun x ↦ -y x) (hneg_cont s hs)
    exact h1.add (continuousOn_const.mul continuousOn_id)
  have hg_deriv : ∀ s ∈ Ioo 0 T,
      HasDerivAt g ((1 - p) * (-y s) ^ (-p) * (-y' s) + a * (p - 1)) s := fun s hs ↦ by
    have hpos := hy_pos s (Ioo_subset_Ico_self hs)
    have h1 : HasDerivAt (fun x ↦ (-y x) ^ (1 - p))
        ((1 - p) * (-y s) ^ (-p) * (-y' s)) s := by
      have h := ((Real.hasDerivAt_rpow_const (Or.inl hpos.ne') (p := 1 - p)).comp s
        (hy_deriv s hs).neg).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      have hexp : (1 - p) - 1 = -p := by ring
      rwa [hexp] at h
    have h2 : HasDerivAt (fun x ↦ a * (p - 1) * x) (a * (p - 1)) s := by
      simpa using (hasDerivAt_id s).const_mul (a * (p - 1))
    exact (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hg_anti : AntitoneOn g (Ico 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T) hg_cont
      (fun s hs ↦ by rw [interior_Ico] at hs; exact (hg_deriv s hs).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [interior_Ico] at hs
        have hpos := hy_pos s (Ioo_subset_Ico_self hs)
        have hmul := mul_le_mul_of_nonpos_left (by linarith [hy_ineq s hs] : a * (-y s) ^ p ≤ -y' s)
          (mul_nonpos_of_nonpos_of_nonneg (by linarith : 1 - p ≤ 0)
            (Real.rpow_nonneg hpos.le (-p)))
        have hcancel : (-y s) ^ (-p) * (-y s) ^ p = 1 := by
          rw [← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero]
        have heq : (1 - p) * (-y s) ^ (-p) * (a * (-y s) ^ p) = -(a * (p - 1)) := by
          calc
            (1 - p) * (-y s) ^ (-p) * (a * (-y s) ^ p)
                = (1 - p) * a * ((-y s) ^ (-p) * (-y s) ^ p) := by ring
            _ = -(a * (p - 1)) := by rw [hcancel]; ring
        linarith)
  intro t ht
  have htT : t ∈ Ico 0 T := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  have htB : t < powerBlowUpTime a p (y 0) := ht.2.trans_le (min_le_right _ _)
  have hgt : g t ≤ g 0 := hg_anti (left_mem_Ico.mpr (ht.1.trans_lt htT.2)) htT ht.1
  have hle : (-y t) ^ (1 - p) ≤ (-y 0) ^ (1 - p) - a * (p - 1) * t := by
    dsimp only [g] at hgt; linarith
  have hbase := powerSupersolution_base_pos ha hp hy₀ htB
  have hyt_pos := hy_pos t htT
  have hrpow_ge : ((-y 0) ^ (1 - p) - a * (p - 1) * t) ^ (1 / (1 - p)) ≤
      ((-y t) ^ (1 - p)) ^ (1 / (1 - p)) := by
    have h1 : 0 < 1 / (p - 1) := div_pos zero_lt_one (by linarith)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hyt_pos.le _) hle h1.le
    have h3 := inv_anti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hyt_pos _) _) h2
    have heq : 1 / (1 - p) = -(1 / (p - 1)) := by
      field_simp [show 1 - p ≠ 0 by linarith, show p - 1 ≠ 0 by linarith]; ring
    rwa [heq, Real.rpow_neg hbase.le, Real.rpow_neg (Real.rpow_nonneg hyt_pos.le _)]
  rw [← Real.rpow_mul hyt_pos.le, mul_one_div_cancel (by linarith : 1 - p ≠ 0),
    Real.rpow_one] at hrpow_ge
  rw [powerSupersolution_apply]
  linarith

/-- **Unperturbed fractional-power blow-up lifespan bound.**
If `y` is continuous on `[0, T)`, satisfies `y'(t) ≤ -a * (-y(t)) ^ p` on `(0, T)` with `a > 0`,
`p > 1`, and `y 0 < 0`, then `T ≤ powerBlowUpTime a p (y 0)`. -/
theorem power_subsolution_lifespan_le {a p T : ℝ} {y y' : ℝ → ℝ}
    (ha : 0 < a) (hp : 1 < p)
    (hy_cont : ContinuousOn y (Ico 0 T))
    (hy_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt y (y' t) t)
    (hy_ineq : ∀ t ∈ Ioo 0 T, y' t ≤ -a * (-y t) ^ p)
    (hy₀ : y 0 < 0) :
    T ≤ powerBlowUpTime a p (y 0) :=
  lifespan_le_of_comparison_atBot (powerBlowUpTime_pos ha hp hy₀) hy_cont
    (power_subsolution_le_supersolution ha hp hy_cont hy_deriv hy_ineq hy₀)
    (tendsto_powerSupersolution_atBot ha hp hy₀)

/-- **Perturbed fractional-power monotonicity and finite-time blow-up.**
If `y` is continuous on `[0, T)`, satisfies `y'(t) ≤ -a * (-y(t)) ^ p + K` on `(0, T)` with
`a > 0`, `K ≥ 0`, `p > 1`, `y 0 < 0`, and `K < a * (-y 0) ^ p`, then `y` is antitone on `[0, T)`
and `T ≤ (-y 0) / ((p - 1) * (a * (-y 0) ^ p - K))`. -/
theorem perturbed_power_subsolution_lifespan_le {a K p T : ℝ} {y y' : ℝ → ℝ}
    (ha : 0 < a) (hK : 0 ≤ K) (hp : 1 < p)
    (hy_cont : ContinuousOn y (Ico 0 T))
    (hy_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt y (y' t) t)
    (hy_ineq : ∀ t ∈ Ioo 0 T, y' t ≤ -a * (-y t) ^ p + K)
    (hy₀ : y 0 < 0) (hdom : K < a * (-y 0) ^ p) :
    AntitoneOn y (Ico 0 T) ∧ T ≤ (-y 0) / ((p - 1) * (a * (-y 0) ^ p - K)) := by
  have hy₀_pos : 0 < -y 0 := by linarith
  have hp_pos : 0 < p := by linarith
  have hKa_lt : (K / a) ^ (1 / p) < -y 0 := by
    have h1 := Real.rpow_lt_rpow (div_nonneg hK ha.le)
      ((div_lt_iff₀ ha).mpr (by linarith : K < (-y 0) ^ p * a))
      (div_pos zero_lt_one hp_pos)
    rwa [← Real.rpow_mul hy₀_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h1
  have hbar := antitoneOn_of_deriv_nonpos_below hy_cont hy_deriv (M := -((K / a) ^ (1 / p)))
    (by linarith) fun t ht hyt ↦ by
      have hpow : K / a < (-y t) ^ p := by
        have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (div_nonneg hK ha.le) _)
          (by linarith : (K / a) ^ (1 / p) < -y t) hp_pos
        rwa [← Real.rpow_mul (div_nonneg hK ha.le), one_div_mul_cancel hp_pos.ne',
          Real.rpow_one] at h1
      have hK_lt : K < a * (-y t) ^ p := by
        have := mul_lt_mul_of_pos_left hpow ha
        rwa [mul_div_cancel₀ _ ha.ne'] at this
      linarith [hy_ineq t ht]
  refine ⟨hbar.1, ?_⟩
  let a' : ℝ := a - K / (-y 0) ^ p
  have hpow0_pos : 0 < (-y 0) ^ p := Real.rpow_pos_of_pos hy₀_pos p
  have ha' : 0 < a' := by
    dsimp only [a']
    linarith [(div_lt_iff₀ hpow0_pos).mpr (by linarith : K < a * (-y 0) ^ p)]
  have hT_le : T ≤ powerBlowUpTime a' p (y 0) :=
    power_subsolution_lifespan_le ha' hp hy_cont hy_deriv (fun t ht ↦ by
      have hpow_le : (-y 0) ^ p ≤ (-y t) ^ p :=
        Real.rpow_le_rpow hy₀_pos.le (by linarith [hbar.2 t (Ioo_subset_Ico_self ht)]) hp_pos.le
      have hK_le : K ≤ (K / (-y 0) ^ p) * (-y t) ^ p := by
        calc
          K = (K / (-y 0) ^ p) * (-y 0) ^ p := by field_simp [hpow0_pos.ne']
          _ ≤ (K / (-y 0) ^ p) * (-y t) ^ p :=
            mul_le_mul_of_nonneg_left hpow_le (div_nonneg hK hpow0_pos.le)
      dsimp only [a']; linarith [hy_ineq t ht]) hy₀
  have heq : powerBlowUpTime a' p (y 0) = (-y 0) / ((p - 1) * (a * (-y 0) ^ p - K)) := by
    rw [powerBlowUpTime_apply]
    dsimp only [a']
    have hsplit : (-y 0) ^ (1 - p) = (-y 0) / (-y 0) ^ p := by
      rw [Real.rpow_sub hy₀_pos, Real.rpow_one]
    rw [hsplit]
    field_simp [hpow0_pos.ne', (show a * (-y 0) ^ p - K ≠ 0 by linarith),
      (show p - 1 ≠ 0 by linarith), ha'.ne']
  rwa [heq] at hT_le

/-- **Positive-sign dual superlinear blow-up lifespan bound.**
If `z` is continuous on `[0, T)`, satisfies `z'(t) ≥ a * z(t) ^ p` on `(0, T)` with `a > 0`,
`p > 1`, and `z 0 > 0`, then `T ≤ z 0 ^ (1 - p) / (a * (p - 1))`. -/
theorem positive_power_lifespan_le {a p T : ℝ} {z z' : ℝ → ℝ}
    (ha : 0 < a) (hp : 1 < p)
    (hz_cont : ContinuousOn z (Ico 0 T))
    (hz_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt z (z' t) t)
    (hz_ineq : ∀ t ∈ Ioo 0 T, a * (z t) ^ p ≤ z' t)
    (hz₀ : 0 < z 0) :
    T ≤ (z 0) ^ (1 - p) / (a * (p - 1)) := by
  have h := power_subsolution_lifespan_le (y := fun t ↦ -z t) (y' := fun t ↦ -z' t) ha hp
    hz_cont.neg (fun t ht ↦ (hz_deriv t ht).neg)
    (fun t ht ↦ by
      have h1 := hz_ineq t ht
      rw [neg_neg]
      linarith)
    (by linarith)
  simpa only [powerBlowUpTime_apply, neg_neg] using h

end PowerComparison

/-! ### 3. Two-sided perturbed Riccati exact blow-up rate (`|m' + c * m ^ 2| ≤ K`) -/

section PerturbedRiccatiRate

/-- **Unboundedness below implies blow-up to `-∞` under an upper Riccati bound.**
If `m` is continuous on `[0, T)`, satisfies `m'(t) ≤ -c * m(t) ^ 2 + K` on `(0, T)` with
`c > 0`, `K ≥ 0`, and `m` is unbounded below on `[0, T)`, then `m t → -∞` as `t → T⁻`. -/
theorem tendsto_atBot_of_unbounded_below_of_riccati_upper {c K T : ℝ} {m m' : ℝ → ℝ}
    (hc : 0 < c) (hK : 0 ≤ K)
    (hm_cont : ContinuousOn m (Ico 0 T))
    (hm_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt m (m' t) t)
    (hm_ineq : ∀ t ∈ Ioo 0 T, m' t ≤ -c * (m t) ^ 2 + K)
    (hunbdd : ∀ M : ℝ, ∃ t ∈ Ico 0 T, m t < M) :
    Tendsto m (𝓝[<] T) atBot := by
  rw [tendsto_atBot]
  intro B
  let K' : ℝ := K + 1
  have hK' : 0 < K' := by dsimp only [K']; linarith
  obtain ⟨t₀, ht₀_mem, ht₀_lt⟩ := hunbdd (min B (-riccatiThreshold c K' - 1))
  have hshift_cont : ContinuousOn (fun s ↦ m (t₀ + s)) (Ico 0 (T - t₀)) :=
    hm_cont.comp (continuousOn_const.add continuousOn_id) fun s hs ↦
      ⟨by linarith [ht₀_mem.1, hs.1], by linarith [hs.2]⟩
  have hshift_deriv : ∀ s ∈ Ioo 0 (T - t₀), HasDerivAt (fun x ↦ m (t₀ + x)) (m' (t₀ + s)) s :=
    fun s hs ↦
      (hm_deriv (t₀ + s) ⟨by linarith [ht₀_mem.1, hs.1], by linarith [hs.2]⟩).comp_const_add t₀ s
  have hstay := (riccati_subsolution_antitoneOn hc hK' hshift_cont hshift_deriv
    (fun s hs ↦ by
      have hmem : t₀ + s ∈ Ioo 0 T := ⟨by linarith [ht₀_mem.1, hs.1], by linarith [hs.2]⟩
      dsimp only [K']; linarith [hm_ineq (t₀ + s) hmem])
    (by rw [add_zero]; exact ht₀_lt.trans_le ((min_le_right _ _).trans (by linarith)))).2
  filter_upwards [Ioo_mem_nhdsLT ht₀_mem.2] with t ht
  have hmt_le : m t ≤ m t₀ := by
    simpa [add_sub_cancel, add_zero] using
      hstay (t - t₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact hmt_le.trans (ht₀_lt.le.trans (min_le_left _ _))

private lemma div_sq_bounds_of_riccati_bound {c K ε m d : ℝ} (hK : 0 ≤ K) (hε : 0 < ε)
    (hm : m < -max 1 (Real.sqrt (K / ε) + 1)) (hbd : |d + c * m ^ 2| ≤ K) :
    -(c + ε) ≤ d / m ^ 2 ∧ d / m ^ 2 ≤ -(c - ε) := by
  have hm_neg : m < 0 := hm.trans (by linarith [le_max_left (1 : ℝ) (Real.sqrt (K / ε) + 1)])
  have hsq_pos : 0 < m ^ 2 := sq_pos_of_ne_zero hm_neg.ne
  have hK_div : K / m ^ 2 ≤ ε := by
    have h1 : Real.sqrt (K / ε) < -m := by
      linarith [le_max_right (1 : ℝ) (Real.sqrt (K / ε) + 1)]
    have hsq : K / ε < m ^ 2 := by
      have h2 : (Real.sqrt (K / ε)) ^ 2 < (-m) ^ 2 := by nlinarith [Real.sqrt_nonneg (K / ε)]
      rwa [Real.sq_sqrt (div_nonneg hK hε.le), neg_sq] at h2
    exact (div_le_iff₀ hsq_pos).mpr
      (by simpa [mul_div_cancel₀ _ hε.ne'] using (mul_lt_mul_of_pos_left hsq hε).le)
  have habs := abs_le.mp hbd
  have hsplit : (d + c * m ^ 2) / m ^ 2 = d / m ^ 2 + c := by
    rw [add_div, mul_div_cancel_right₀ c hsq_pos.ne']
  have hdiv1 := div_le_div_of_nonneg_right habs.1 hsq_pos.le
  have hdiv2 := div_le_div_of_nonneg_right habs.2 hsq_pos.le
  rw [hsplit, neg_div] at hdiv1; rw [hsplit] at hdiv2
  exact ⟨by linarith, by linarith⟩

/-- **Reciprocal sandwich under a two-sided perturbed Riccati inequality.**
If `m` is continuous on `[0, T)`, satisfies `|m'(t) + c * m(t) ^ 2| ≤ K` on `(0, T)` with
`K ≥ 0`, `T > 0`, and `m t → -∞` as `t → T⁻`, then for every `ε ∈ (0, c)` there exists
`t₀ ∈ [0, T)` such that for all `t ∈ [t₀, T)`, `m t < 0` and
`(c - ε) * (T - t) ≤ -(m t)⁻¹ ≤ (c + ε) * (T - t)`. -/
theorem exists_inv_deriv_and_sandwich_of_perturbed_riccati {c K T : ℝ} {m m' : ℝ → ℝ}
    (hK : 0 ≤ K) (hT : 0 < T)
    (hm_cont : ContinuousOn m (Ico 0 T))
    (hm_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt m (m' t) t)
    (hm_bound : ∀ t ∈ Ioo 0 T, |m' t + c * (m t) ^ 2| ≤ K)
    (hm_atBot : Tendsto m (𝓝[<] T) atBot) :
    ∀ ε ∈ Ioo 0 c, ∃ t₀ ∈ Ico 0 T, ∀ t ∈ Ico t₀ T,
      m t < 0 ∧ (c - ε) * (T - t) ≤ -(m t)⁻¹ ∧ -(m t)⁻¹ ≤ (c + ε) * (T - t) := by
  intro ε hε
  let M : ℝ := max 1 (Real.sqrt (K / ε) + 1)
  obtain ⟨u, hu_lt_T, hu_sub⟩ :=
    (nhdsLT_basis T).eventually_iff.mp (hm_atBot.eventually (eventually_lt_atBot (-M)))
  let t₀ : ℝ := max 0 ((u + T) / 2)
  have ht₀_mem : t₀ ∈ Ico 0 T := ⟨le_max_left _ _, max_lt hT (by linarith)⟩
  have hmt_lt : ∀ t ∈ Ico t₀ T, m t < -M := fun t ht ↦
    hu_sub ⟨by linarith [(le_max_right 0 ((u + T) / 2)).trans ht.1], ht.2⟩
  have hmt_neg : ∀ t ∈ Ico t₀ T, m t < 0 := fun t ht ↦
    (hmt_lt t ht).trans (by linarith [le_max_left (1 : ℝ) (Real.sqrt (K / ε) + 1)])
  have hinv_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt (fun x ↦ -(m x)⁻¹) (m' t / (m t) ^ 2) t :=
    fun t ht ↦ by
      have h2 : HasDerivAt (fun x ↦ -(m x)⁻¹) (-(-(m' t) / (m t) ^ 2)) t :=
        ((hm_deriv t ⟨ht₀_mem.1.trans_lt ht.1, ht.2⟩).inv
          (hmt_neg t (Ioo_subset_Ico_self ht)).ne).neg
      simpa [neg_div] using h2
  have hinv_bounds : ∀ t ∈ Ioo t₀ T,
      -(c + ε) ≤ m' t / (m t) ^ 2 ∧ m' t / (m t) ^ 2 ≤ -(c - ε) := fun t ht ↦
    div_sq_bounds_of_riccati_bound hK hε.1 (hmt_lt t (Ioo_subset_Ico_self ht))
      (hm_bound t ⟨ht₀_mem.1.trans_lt ht.1, ht.2⟩)
  have hinv_cont : ContinuousOn (fun x ↦ -(m x)⁻¹) (Ico t₀ T) :=
    ((hm_cont.mono (Ico_subset_Ico_left ht₀_mem.1)).inv₀ (fun x hx ↦ (hmt_neg x hx).ne)).neg
  have hlin_deriv (a : ℝ) (x : ℝ) (hx : x ∈ interior (Ico t₀ T)) :
      HasDerivWithinAt (fun y ↦ -(m y)⁻¹ + a * y) (m' x / (m x) ^ 2 + a)
        (interior (Ico t₀ T)) x := by
    rw [interior_Ico] at hx
    have hlin : HasDerivAt (fun y ↦ a * y) a x := by simpa using (hasDerivAt_id x).const_mul a
    exact (((hinv_deriv x hx).add hlin).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).hasDerivWithinAt
  have hlower_mono : MonotoneOn (fun x ↦ -(m x)⁻¹ + (c + ε) * x) (Ico t₀ T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico t₀ T)
      (hinv_cont.add (continuousOn_const.mul continuousOn_id)) (hlin_deriv (c + ε))
      fun x hx ↦ by rw [interior_Ico] at hx; linarith [(hinv_bounds x hx).1]
  have hupper_anti : AntitoneOn (fun x ↦ -(m x)⁻¹ + (c - ε) * x) (Ico t₀ T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico t₀ T)
      (hinv_cont.add (continuousOn_const.mul continuousOn_id)) (hlin_deriv (c - ε))
      fun x hx ↦ by rw [interior_Ico] at hx; linarith [(hinv_bounds x hx).2]
  have hlim (a : ℝ) : Tendsto (fun x ↦ -(m x)⁻¹ + a * x) (𝓝[<] T) (𝓝 (a * T)) := by
    have h0 : Tendsto (fun x ↦ -(m x)⁻¹) (𝓝[<] T) (𝓝 0) := by
      simpa using (tendsto_inv_atBot_zero.comp hm_atBot).neg
    simpa using h0.add (((continuous_const.mul continuous_id).continuousAt
      (x := T)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio T)))
  refine ⟨t₀, ht₀_mem, fun t ht ↦ ⟨hmt_neg t ht, ?_, ?_⟩⟩
  · have hle := le_of_tendsto (hlim (c - ε)) (by
      filter_upwards [Ioo_mem_nhdsLT ht.2] with x hx
      exact hupper_anti ht ⟨ht.1.trans hx.1.le, hx.2⟩ hx.1.le)
    linarith
  · have hge := ge_of_tendsto (hlim (c + ε)) (by
      filter_upwards [Ioo_mem_nhdsLT ht.2] with x hx
      exact hlower_mono ht ⟨ht.1.trans hx.1.le, hx.2⟩ hx.1.le)
    linarith

private lemma tendsto_sub_mul_eq_neg_inv_of_inv_sandwich {c T : ℝ} {m : ℝ → ℝ} (hc : 0 < c)
    (hsand : ∀ ε ∈ Ioo 0 c, ∃ t₀ < T, ∀ t ∈ Ico t₀ T,
      (c - ε) * (T - t) ≤ -(m t)⁻¹ ∧ -(m t)⁻¹ ≤ (c + ε) * (T - t)) :
    Tendsto (fun t ↦ (T - t) * m t) (𝓝[<] T) (𝓝 (-c⁻¹)) := by
  have hinv_tend : Tendsto (fun t ↦ -((T - t) * m t)⁻¹) (𝓝[<] T) (𝓝 c) := by
    rw [Metric.tendsto_nhds]; intro η hη
    let ε : ℝ := min (c / 2) (η / 2)
    obtain ⟨t₀, ht₀_lt, ht₀⟩ := hsand ε
      ⟨lt_min (by linarith) (by linarith), (min_le_left _ _).trans_lt (by linarith)⟩
    filter_upwards [Ioo_mem_nhdsLT ht₀_lt] with t ht
    obtain ⟨hlo, hhi⟩ := ht₀ t ⟨ht.1.le, ht.2⟩
    have hTt : 0 < T - t := sub_pos.mpr ht.2
    have hrew : -((T - t) * m t)⁻¹ = -(m t)⁻¹ / (T - t) := by rw [mul_inv, div_eq_mul_inv]; ring
    have hε_lt : ε < η := (min_le_right _ _).trans_lt (by linarith)
    rw [Real.dist_eq, hrew, abs_lt]
    exact ⟨by linarith [(le_div_iff₀ hTt).mpr hlo], by linarith [(div_le_iff₀ hTt).mpr hhi]⟩
  exact ((hinv_tend.inv₀ hc.ne').neg).congr'
    (Eventually.of_forall fun t ↦ by simp only [inv_neg, neg_neg, inv_inv])

/-- **Exact blow-up rate under a two-sided perturbed Riccati inequality.**
If `m` is continuous on `[0, T)`, satisfies `|m'(t) + c * m(t) ^ 2| ≤ K` on `(0, T)` with
`c > 0`, `K ≥ 0`, and `m t → -∞` as `t → T⁻`, then `(T - t) * m t → -c⁻¹` as `t → T⁻`. -/
theorem tendsto_sub_mul_eq_neg_inv_of_perturbed_riccati {c K T : ℝ} {m m' : ℝ → ℝ}
    (hc : 0 < c) (hK : 0 ≤ K) (hT : 0 < T)
    (hm_cont : ContinuousOn m (Ico 0 T))
    (hm_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt m (m' t) t)
    (hm_bound : ∀ t ∈ Ioo 0 T, |m' t + c * (m t) ^ 2| ≤ K)
    (hm_atBot : Tendsto m (𝓝[<] T) atBot) :
    Tendsto (fun t ↦ (T - t) * m t) (𝓝[<] T) (𝓝 (-c⁻¹)) :=
  tendsto_sub_mul_eq_neg_inv_of_inv_sandwich hc fun ε hε ↦ by
    obtain ⟨t₀, ht₀, h⟩ :=
      exists_inv_deriv_and_sandwich_of_perturbed_riccati hK hT hm_cont hm_deriv hm_bound hm_atBot
        ε hε
    exact ⟨t₀, ht₀.2, fun t ht ↦ ⟨(h t ht).2.1, (h t ht).2.2⟩⟩

/-- **Unit-coefficient specialization (`c = 1`) of the exact perturbed Riccati blow-up rate.** -/
theorem tendsto_sub_mul_eq_neg_one_of_perturbed_riccati {K T : ℝ} {m m' : ℝ → ℝ}
    (hK : 0 ≤ K) (hT : 0 < T)
    (hm_cont : ContinuousOn m (Ico 0 T))
    (hm_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt m (m' t) t)
    (hm_bound : ∀ t ∈ Ioo 0 T, |m' t + (m t) ^ 2| ≤ K)
    (hm_atBot : Tendsto m (𝓝[<] T) atBot) :
    Tendsto (fun t ↦ (T - t) * m t) (𝓝[<] T) (𝓝 (-1)) := by
  simpa using tendsto_sub_mul_eq_neg_inv_of_perturbed_riccati (c := 1) zero_lt_one hK hT
    hm_cont hm_deriv (by simpa using hm_bound) hm_atBot

/-- **Vanishing blow-up rate for bounded functions.**
If `M` is bounded on `[t₀, T)` with `t₀ < T`, then `(T - t) * M t → 0` as `t → T⁻`. -/
theorem tendsto_sub_mul_eq_zero_of_bounded {t₀ T C : ℝ} {M : ℝ → ℝ}
    (ht₀ : t₀ < T) (hM : ∀ t ∈ Ico t₀ T, |M t| ≤ C) :
    Tendsto (fun t ↦ (T - t) * M t) (𝓝[<] T) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (by
    have hcont : Continuous (fun t ↦ (T - t) * C) :=
      (continuous_const.sub continuous_id).mul continuous_const
    simpa using (hcont.continuousAt (x := T)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio T)))
  filter_upwards [Ioo_mem_nhdsLT ht₀] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (sub_pos.mpr ht.2)]
  exact mul_le_mul_of_nonneg_left (hM t ⟨ht.1.le, ht.2⟩) (sub_pos.mpr ht.2).le

/-- **Positive-sign dual of the exact perturbed Riccati blow-up rate.**
If `M` is continuous on `[0, T)`, satisfies `|M'(t) - c * M(t) ^ 2| ≤ K` on `(0, T)` with
`c > 0`, `K ≥ 0`, and `M t → +∞` as `t → T⁻`, then `(T - t) * M t → c⁻¹` as `t → T⁻`. -/
theorem tendsto_sub_mul_eq_inv_of_perturbed_riccati_pos {c K T : ℝ} {M M' : ℝ → ℝ}
    (hc : 0 < c) (hK : 0 ≤ K) (hT : 0 < T)
    (hM_cont : ContinuousOn M (Ico 0 T))
    (hM_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt M (M' t) t)
    (hM_bound : ∀ t ∈ Ioo 0 T, |M' t - c * (M t) ^ 2| ≤ K)
    (hM_atTop : Tendsto M (𝓝[<] T) atTop) :
    Tendsto (fun t ↦ (T - t) * M t) (𝓝[<] T) (𝓝 c⁻¹) := by
  have h := tendsto_sub_mul_eq_neg_inv_of_perturbed_riccati (m := fun t ↦ -M t)
    (m' := fun t ↦ -M' t) hc hK hT hM_cont.neg (fun t ht ↦ (hM_deriv t ht).neg)
    (fun t ht ↦ by
      have h1 : |-M' t + c * (-M t) ^ 2| = |M' t - c * (M t) ^ 2| := by
        rw [neg_sq, ← abs_neg]; congr 1; ring
      rw [h1]; exact hM_bound t ht)
    (tendsto_neg_atTop_atBot.comp hM_atTop)
  simpa [mul_neg] using h.neg

/-- **Unboundedness below implies blow-up to `-∞` for locally AC upper Riccati subsolutions.**
If `m` is locally absolutely continuous on `[0, T)`, satisfies `deriv m t ≤ -c * (m t) ^ 2 + K`
for a.e. `t ∈ (0, T)` with `c > 0`, `K ≥ 0`, `T > 0`, and `m` is unbounded below on `[0, T)`,
then `m t → -∞` as `t → T⁻`. -/
theorem tendsto_atBot_of_unbounded_below_of_ae_riccati_upper {c K T : ℝ} {m : ℝ → ℝ}
    (hc : 0 < c) (hK : 0 ≤ K) (hT : 0 < T)
    (hm_ac : ∀ a ∈ Ico 0 T, ∀ b ∈ Ico 0 T, AbsolutelyContinuousOnInterval m a b)
    (hm_ineq : ∀ᵐ t, t ∈ Ioo 0 T → deriv m t ≤ -c * (m t) ^ 2 + K)
    (hunbdd : ∀ M : ℝ, ∃ t ∈ Ico 0 T, m t < M) :
    Tendsto m (𝓝[<] T) atBot := by
  rw [tendsto_atBot]; intro B
  let K' : ℝ := K + 1
  have hK' : 0 < K' := by dsimp only [K']; linarith
  obtain ⟨t₀, ht₀_mem, ht₀_lt⟩ := hunbdd (min B (-riccatiThreshold c K' - 1))
  have hstay : ∀ t ∈ Ico t₀ T, m t ≤ m t₀ := by
    intro t ht; by_contra hnot; push Not at hnot
    have hm_cont : ContinuousOn m (Icc t₀ t) :=
      (uIcc_of_le (ht₀_mem.1.trans ht.1) ▸ (hm_ac 0 ⟨le_rfl, hT⟩ t
        ⟨ht₀_mem.1.trans ht.1, ht.2⟩).continuousOn).mono (Icc_subset_Icc_left ht₀_mem.1)
    let S : Set ℝ := Icc t₀ t ∩ m ⁻¹' Iic (m t₀)
    have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
    let s : ℝ := sSup S
    have hs_mem : s ∈ S :=
      (hm_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csSup_mem
        ⟨t₀, left_mem_Icc.mpr ht.1, le_rfl⟩ hS_bdd
    have hs_lt_t : s < t :=
      lt_of_le_of_ne hs_mem.1.2 fun hst ↦ hnot.not_ge (hst ▸ hs_mem.2)
    have hms_lt : m s < -riccatiThreshold c K' :=
      hs_mem.2.trans_lt (ht₀_lt.trans_le ((min_le_right _ _).trans (by linarith)))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hm_cont s hs_mem.1).preimage_mem_nhdsWithin (Iio_mem_nhds hms_lt))
    let u : ℝ := min ((s + t) / 2) (s + δ / 2)
    have hsu : s < u := lt_min (by linarith) (by linarith)
    have hut : u < t := (min_le_left _ _).trans_lt (by linarith)
    have hsub_ac := hm_ac s ⟨ht₀_mem.1.trans hs_mem.1.1, hs_lt_t.trans ht.2⟩
      u ⟨ht₀_mem.1.trans (hs_mem.1.1.trans hsu.le), hut.trans ht.2⟩
    have hint_le : ∫ x in s..u, deriv m x ≤ ∫ _ in s..u, (0 : ℝ) := by
      refine intervalIntegral.integral_mono_ae_restrict hsu.le
        hsub_ac.intervalIntegrable_deriv intervalIntegrable_const ?_
      rw [Filter.EventuallyLE, ← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hm_ineq] with x hx_ineq hx_Ioo
      have hx_below : m x < -riccatiThreshold c K' := hδ ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hx_Ioo.1)]
        linarith [hx_Ioo.2, min_le_right ((s + t) / 2) (s + δ / 2)],
        ⟨hs_mem.1.1.trans hx_Ioo.1.le, hx_Ioo.2.le.trans hut.le⟩⟩
      have hsq : K' / c < (m x) ^ 2 := by
        have h1 : (riccatiThreshold c K') ^ 2 < (-m x) ^ 2 := by
          nlinarith [riccatiThreshold_pos hc hK']
        rwa [riccatiThreshold_apply, Real.sq_sqrt (div_nonneg hK'.le hc.le), neg_sq] at h1
      have hK'_lt : K' < c * (m x) ^ 2 := by
        simpa [mul_div_cancel₀ _ hc.ne'] using mul_lt_mul_of_pos_left hsq hc
      dsimp only [K'] at hK'_lt
      linarith [hx_ineq ⟨(ht₀_mem.1.trans hs_mem.1.1).trans_lt hx_Ioo.1,
        hx_Ioo.2.trans (hut.trans ht.2)⟩]
    rw [hsub_ac.integral_deriv_eq_sub, intervalIntegral.integral_zero] at hint_le
    have hms_le : m s ≤ m t₀ := hs_mem.2
    have hmu_gt : m t₀ < m u := by
      by_contra hle; push Not at hle
      exact (le_csSup hS_bdd ⟨⟨hs_mem.1.1.trans hsu.le, hut.le⟩, hle⟩).not_gt hsu
    linarith
  filter_upwards [Ioo_mem_nhdsLT ht₀_mem.2] with t ht
  exact (hstay t ⟨ht.1.le, ht.2⟩).trans (ht₀_lt.le.trans (min_le_left _ _))

/-- **Reciprocal sandwich for locally AC solutions of a two-sided a.e. Riccati inequality.**
If `m` is locally absolutely continuous on `(0, T)`, satisfies `|deriv m t + c * (m t) ^ 2| ≤ K`
for a.e. `t ∈ (0, T)` with `K ≥ 0`, `T > 0`, and `m t → -∞` as `t → T⁻`, then for every
`ε ∈ (0, c)` there exists `t₀ ∈ (0, T)` such that for all `t ∈ [t₀, T)`, `m t < 0` and
`(c - ε) * (T - t) ≤ -(m t)⁻¹ ≤ (c + ε) * (T - t)`. -/
theorem exists_inv_sandwich_of_ae_perturbed_riccati {c K T : ℝ} {m : ℝ → ℝ}
    (hK : 0 ≤ K) (hT : 0 < T)
    (hm_ac : ∀ a ∈ Ioo 0 T, ∀ b ∈ Ioo 0 T, AbsolutelyContinuousOnInterval m a b)
    (hm_bound : ∀ᵐ t, t ∈ Ioo 0 T → |deriv m t + c * (m t) ^ 2| ≤ K)
    (hm_atBot : Tendsto m (𝓝[<] T) atBot) :
    ∀ ε ∈ Ioo 0 c, ∃ t₀ ∈ Ioo 0 T, ∀ t ∈ Ico t₀ T,
      m t < 0 ∧ (c - ε) * (T - t) ≤ -(m t)⁻¹ ∧ -(m t)⁻¹ ≤ (c + ε) * (T - t) := by
  intro ε hε
  let M : ℝ := max 1 (Real.sqrt (K / ε) + 1)
  obtain ⟨u, hu_lt_T, hu_sub⟩ :=
    (nhdsLT_basis T).eventually_iff.mp (hm_atBot.eventually (eventually_lt_atBot (-M)))
  let t₀ : ℝ := max (T / 2) ((u + T) / 2)
  have ht₀_mem : t₀ ∈ Ioo 0 T :=
    ⟨lt_of_lt_of_le (half_pos hT) (le_max_left _ _), max_lt (half_lt_self hT) (by linarith)⟩
  have hmt_lt : ∀ t ∈ Ico t₀ T, m t < -M := fun t ht ↦
    hu_sub ⟨by linarith [(le_max_right (T / 2) ((u + T) / 2)).trans ht.1], ht.2⟩
  have hmt_neg : ∀ t ∈ Ico t₀ T, m t < 0 := fun t ht ↦
    (hmt_lt t ht).trans (by linarith [le_max_left (1 : ℝ) (Real.sqrt (K / ε) + 1)])
  let g : ℝ → ℝ := fun τ ↦ -(m τ)⁻¹
  have hlip : LipschitzOnWith 1 (fun x : ℝ ↦ -x⁻¹) (Iic (-1)) :=
    LipschitzOnWith.of_dist_le_mul fun x (hx : x ≤ -1) y (hy : y ≤ -1) ↦ by
      have hxy : 1 ≤ |x * y| := by
        rw [abs_mul, abs_of_neg (by linarith), abs_of_neg (by linarith)]; nlinarith
      have hsub : -x⁻¹ - -y⁻¹ = (x - y) / (x * y) := by
        field_simp [show x ≠ 0 by linarith, show y ≠ 0 by linarith]; ring
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, hsub, abs_div]
      exact div_le_self (abs_nonneg _) hxy
  have hdiff_bounds : ∀ t ∈ Ico t₀ T, ∀ s ∈ Ioo t T,
      -(c + ε) * (s - t) ≤ g s - g t ∧ g s - g t ≤ -(c - ε) * (s - t) := by
    intro t ht s hs
    have ht_Ioo : t ∈ Ioo 0 T := ⟨ht₀_mem.1.trans_le ht.1, ht.2⟩
    have hm_ts := hm_ac t ht_Ioo s ⟨ht_Ioo.1.trans hs.1, hs.2⟩
    have hg_ts : AbsolutelyContinuousOnInterval g t s :=
      hlip.comp_absolutelyContinuousOnInterval (fun τ hτ ↦ by
        rw [uIcc_of_le hs.1.le] at hτ
        exact (hmt_lt τ ⟨ht.1.trans hτ.1, hτ.2.trans_lt hs.2⟩).le.trans
          (by linarith [le_max_left (1 : ℝ) (Real.sqrt (K / ε) + 1)])) hm_ts
    have hae : ∀ᵐ τ ∂volume.restrict (Icc t s),
        -(c + ε) ≤ deriv g τ ∧ deriv g τ ≤ -(c - ε) := by
      rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hm_ts.ae_differentiableAt, hm_bound] with τ hdiff hbd hτ
      have hτ_t₀ : τ ∈ Ico t₀ T := ⟨ht.1.trans hτ.1.le, hτ.2.trans hs.2⟩
      have hdg : deriv g τ = deriv m τ / (m τ) ^ 2 := by
        have h1 : HasDerivAt g (-(-(deriv m τ) / (m τ) ^ 2)) τ :=
          ((hdiff (uIcc_of_le hs.1.le ▸ Ioo_subset_Icc_self hτ)).hasDerivAt.inv
            (hmt_neg τ hτ_t₀).ne).neg
        simpa [neg_div] using h1.deriv
      rw [hdg]
      exact div_sq_bounds_of_riccati_bound hK hε.1 (hmt_lt τ hτ_t₀)
        (hbd ⟨ht₀_mem.1.trans_le hτ_t₀.1, hτ_t₀.2⟩)
    have hlo := intervalIntegral.integral_mono_ae_restrict hs.1.le intervalIntegrable_const
      hg_ts.intervalIntegrable_deriv (hae.mono fun _ h ↦ h.1)
    have hhi := intervalIntegral.integral_mono_ae_restrict hs.1.le hg_ts.intervalIntegrable_deriv
      intervalIntegrable_const (hae.mono fun _ h ↦ h.2)
    rw [hg_ts.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
    exact ⟨by linarith, by linarith⟩
  have hlim (t a : ℝ) : Tendsto (fun s ↦ g s + a * (s - t)) (𝓝[<] T) (𝓝 (a * (T - t))) := by
    have hg0 : Tendsto g (𝓝[<] T) (𝓝 0) := by
      simpa [g] using (tendsto_inv_atBot_zero.comp hm_atBot).neg
    simpa using hg0.add ((((continuous_id.sub continuous_const).const_mul a).continuousAt
      (x := T)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio T)))
  refine ⟨t₀, ht₀_mem, fun t ht ↦ ⟨hmt_neg t ht,
    le_of_tendsto (hlim t (c - ε)) (by
      filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs; linarith [(hdiff_bounds t ht s hs).2]),
    ge_of_tendsto (hlim t (c + ε)) (by
      filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs; linarith [(hdiff_bounds t ht s hs).1])⟩⟩

/-- **Exact blow-up rate for locally AC solutions of a two-sided a.e. Riccati inequality.**
If `m` is locally absolutely continuous on `(0, T)`, satisfies `|deriv m t + c * (m t) ^ 2| ≤ K`
for a.e. `t ∈ (0, T)` with `c > 0`, `K ≥ 0`, `T > 0`, and `m t → -∞` as `t → T⁻`, then
`(T - t) * m t → -c⁻¹` as `t → T⁻`. -/
theorem tendsto_sub_mul_eq_neg_inv_of_ae_perturbed_riccati {c K T : ℝ} {m : ℝ → ℝ}
    (hc : 0 < c) (hK : 0 ≤ K) (hT : 0 < T)
    (hm_ac : ∀ a ∈ Ioo 0 T, ∀ b ∈ Ioo 0 T, AbsolutelyContinuousOnInterval m a b)
    (hm_bound : ∀ᵐ t, t ∈ Ioo 0 T → |deriv m t + c * (m t) ^ 2| ≤ K)
    (hm_atBot : Tendsto m (𝓝[<] T) atBot) :
    Tendsto (fun t ↦ (T - t) * m t) (𝓝[<] T) (𝓝 (-c⁻¹)) :=
  tendsto_sub_mul_eq_neg_inv_of_inv_sandwich hc fun ε hε ↦ by
    obtain ⟨t₀, ht₀, h⟩ :=
      exists_inv_sandwich_of_ae_perturbed_riccati hK hT hm_ac hm_bound hm_atBot ε hε
    exact ⟨t₀, ht₀.2, fun t ht ↦ ⟨(h t ht).2.1, (h t ht).2.2⟩⟩

/-- **Unit-coefficient specialization (`c = 1`) of the locally AC perturbed Riccati rate.** -/
theorem tendsto_sub_mul_eq_neg_one_of_ae_perturbed_riccati {K T : ℝ} {m : ℝ → ℝ}
    (hK : 0 ≤ K) (hT : 0 < T)
    (hm_ac : ∀ a ∈ Ioo 0 T, ∀ b ∈ Ioo 0 T, AbsolutelyContinuousOnInterval m a b)
    (hm_bound : ∀ᵐ t, t ∈ Ioo 0 T → |deriv m t + (m t) ^ 2| ≤ K)
    (hm_atBot : Tendsto m (𝓝[<] T) atBot) :
    Tendsto (fun t ↦ (T - t) * m t) (𝓝[<] T) (𝓝 (-1)) := by
  simpa using tendsto_sub_mul_eq_neg_inv_of_ae_perturbed_riccati (c := 1) zero_lt_one hK hT
    hm_ac (by simpa using hm_bound) hm_atBot

/-- **Vanishing blow-up rate for nonnegative locally AC envelopes with a.e. bounded growth.**
If `M` is locally absolutely continuous and nonnegative on `(0, T)` with `deriv M t ≤ K` for a.e.
`t ∈ (0, T)` (`K ≥ 0`, `T > 0`), then `(T - t) * M t → 0` as `t → T⁻`. -/
theorem tendsto_sub_mul_eq_zero_of_ae_upper {K T : ℝ} {M : ℝ → ℝ}
    (hK : 0 ≤ K) (hT : 0 < T)
    (hM_ac : ∀ a ∈ Ioo 0 T, ∀ b ∈ Ioo 0 T, AbsolutelyContinuousOnInterval M a b)
    (hM_nonneg : ∀ t ∈ Ioo 0 T, 0 ≤ M t)
    (hM_ineq : ∀ᵐ t, t ∈ Ioo 0 T → deriv M t ≤ K) :
    Tendsto (fun t ↦ (T - t) * M t) (𝓝[<] T) (𝓝 0) := by
  refine tendsto_sub_mul_eq_zero_of_bounded (t₀ := T / 2) (C := M (T / 2) + K * T)
    (half_lt_self hT) fun t ht ↦ ?_
  have ht_Ioo : t ∈ Ioo 0 T := ⟨(half_pos hT).trans_le ht.1, ht.2⟩
  have hM_sub := hM_ac (T / 2) ⟨half_pos hT, half_lt_self hT⟩ t ht_Ioo
  have hle : ∫ x in T / 2..t, deriv M x ≤ ∫ _ in T / 2..t, K := by
    refine intervalIntegral.integral_mono_ae_restrict ht.1 hM_sub.intervalIntegrable_deriv
      intervalIntegrable_const ?_
    rw [Filter.EventuallyLE, ← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hM_ineq] with x hx hx_Ioo
    exact hx ⟨(half_pos hT).trans hx_Ioo.1, hx_Ioo.2.trans ht.2⟩
  rw [hM_sub.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul] at hle
  rw [abs_of_nonneg (hM_nonneg t ht_Ioo)]
  nlinarith [ht.1, ht.2]

end PerturbedRiccatiRate

/-! ### 4. Positive witnesses and sharpness counterexamples -/

section Witnesses

/-- **Active Riccati blow-up witness.**
For `c = 1`, `K = 1`, `m₀ = -2`, the explicit supersolution `ODE.riccatiSupersolution 1 1 (-2)`
has exact blow-up time `(1 / 2) * Real.log 3`, solves `u' = -u ^ 2 + 1` on `(0, (1/2) log 3)` with
`u(0) = -2`, blows up to `-∞`, and satisfies `((1 / 2) * log 3 - t) * u(t) → -1`. -/
theorem riccatiSupersolution_witness :
    riccatiBlowUpTime 1 1 (-2) = (1 / 2) * Real.log 3 ∧
      riccatiSupersolution 1 1 (-2) 0 = -2 ∧
      (∀ t ∈ Ioo 0 ((1 / 2) * Real.log 3),
        HasDerivAt (riccatiSupersolution 1 1 (-2))
          (-(riccatiSupersolution 1 1 (-2) t) ^ 2 + 1) t) ∧
      Tendsto (riccatiSupersolution 1 1 (-2)) (𝓝[<] ((1 / 2) * Real.log 3)) atBot ∧
      Tendsto (fun t ↦ ((1 / 2) * Real.log 3 - t) * riccatiSupersolution 1 1 (-2) t)
        (𝓝[<] ((1 / 2) * Real.log 3)) (𝓝 (-1)) := by
  have hm₀ : (-2 : ℝ) < -riccatiThreshold 1 1 := by rw [riccatiThreshold_apply]; norm_num
  have hT : riccatiBlowUpTime 1 1 (-2) = (1 / 2) * Real.log 3 := by
    rw [riccatiBlowUpTime_apply, riccatiRatio_apply]; norm_num
  have hT_pos : 0 < (1 / 2) * Real.log 3 := by
    rw [← hT]; exact riccatiBlowUpTime_pos zero_lt_one zero_lt_one hm₀
  have hderiv : ∀ t ∈ Ioo 0 ((1 / 2) * Real.log 3),
      HasDerivAt (riccatiSupersolution 1 1 (-2))
        (-(riccatiSupersolution 1 1 (-2) t) ^ 2 + 1) t := fun t ht ↦ by
    simpa using hasDerivAt_riccatiSupersolution zero_lt_one zero_lt_one hm₀ (hT.symm ▸ ht.2)
  have hcont : ContinuousOn (riccatiSupersolution 1 1 (-2)) (Ico 0 ((1 / 2) * Real.log 3)) :=
    fun t ht ↦ (hasDerivAt_riccatiSupersolution zero_lt_one zero_lt_one hm₀
      (hT.symm ▸ ht.2)).continuousAt.continuousWithinAt
  have hatBot : Tendsto (riccatiSupersolution 1 1 (-2)) (𝓝[<] ((1 / 2) * Real.log 3)) atBot := by
    rw [← hT]; exact tendsto_riccatiSupersolution_atBot zero_lt_one zero_lt_one hm₀
  have hrate := tendsto_sub_mul_eq_neg_one_of_perturbed_riccati zero_le_one hT_pos hcont hderiv
    (fun t _ ↦ by
      have : -(riccatiSupersolution 1 1 (-2) t) ^ 2 + 1 +
          (riccatiSupersolution 1 1 (-2) t) ^ 2 = 1 := by ring
      rw [this, abs_one])
    hatBot
  exact ⟨hT, riccatiSupersolution_zero zero_lt_one zero_lt_one hm₀, hderiv, hatBot, hrate⟩

/-- **Threshold sharpness counterexample.**
When the strict threshold hypothesis `m 0 < -√(K / c)` is weakened to equality `m 0 = -√(K / c)`,
finite-time blow-up fails: the constant equilibrium `fun _ ↦ -riccatiThreshold c K` solves
`m'(t) = -c * m(t) ^ 2 + K` globally for every `t : ℝ`. -/
theorem riccati_threshold_sharpness {c K : ℝ} (hc : 0 < c) (hK : 0 < K) :
    ∃ m : ℝ → ℝ, m 0 = -riccatiThreshold c K ∧
      (∀ t : ℝ, HasDerivAt m (-c * (m t) ^ 2 + K) t) ∧
      ∀ T > 0, ContinuousOn m (Ico 0 T) := by
  refine ⟨fun _ ↦ -riccatiThreshold c K, rfl, fun t ↦ ?_, fun _ _ ↦ continuousOn_const⟩
  have hzero : -c * (-riccatiThreshold c K) ^ 2 + K = 0 := by
    rw [riccatiThreshold_apply, neg_sq, Real.sq_sqrt (div_nonneg hK.le hc.le)]
    field_simp [hc.ne']; ring
  rw [hzero]
  exact hasDerivAt_const t (-riccatiThreshold c K)

/-- **Active fractional-power blow-up witness.**
For `a = 1`, `p = 2`, `y₀ = -1`, `ODE.powerSupersolution 1 2 (-1)` blows up at `T = 1`, satisfies
`u(0) = -1`, solves `u' = -(-u) ^ 2` on `(0, 1)`, and satisfies `u(t) → -∞` as `t → 1⁻`. -/
theorem powerSupersolution_witness :
    powerBlowUpTime 1 2 (-1) = 1 ∧
      powerSupersolution 1 2 (-1) 0 = -1 ∧
      (∀ t ∈ Ioo 0 1,
        HasDerivAt (powerSupersolution 1 2 (-1))
          (-(-powerSupersolution 1 2 (-1) t) ^ (2 : ℝ)) t) ∧
      Tendsto (powerSupersolution 1 2 (-1)) (𝓝[<] 1) atBot := by
  have hT : powerBlowUpTime 1 2 (-1) = 1 := by rw [powerBlowUpTime_apply]; norm_num
  have h12 : (1 : ℝ) < 2 := one_lt_two
  refine ⟨hT, powerSupersolution_zero h12 (by norm_num), fun t ht ↦ ?_, ?_⟩
  · simpa using hasDerivAt_powerSupersolution (a := 1) (p := 2) (y₀ := -1)
      zero_lt_one h12 (by norm_num) (hT.symm ▸ ht.2)
  · have h := tendsto_powerSupersolution_atBot (a := 1) (p := 2) (y₀ := -1)
      zero_lt_one h12 (by norm_num)
    rwa [hT] at h

/-- **Active non-`C¹` cornered Riccati blow-up witness.**
The locally absolutely continuous envelope `m(t) = min (-(1 - t)⁻¹) (-3)` on `[0, 1)` fails to be
differentiable at the corner `t = 2 / 3`, yet satisfies `|deriv m t + (m t) ^ 2| ≤ 9` a.e. on
`(0, 1)` and hence obeys `(1 - t) * m(t) → -1` as `t → 1⁻`. -/
theorem ae_perturbed_riccati_corner_witness :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ min (-(1 - t)⁻¹) (-3)) (2 / 3) ∧
      Tendsto (fun t : ℝ ↦ (1 - t) * min (-(1 - t)⁻¹) (-3)) (𝓝[<] 1) (𝓝 (-1)) := by
  let f : ℝ → ℝ := fun t ↦ -(1 - t)⁻¹
  let m : ℝ → ℝ := fun t ↦ min (f t) (-3)
  have hf_deriv : ∀ t < 1, HasDerivAt f (-(1 - t)⁻¹ ^ 2) t := fun t ht ↦ by
    have h2 : HasDerivAt f (-(-(-1) / (1 - t) ^ 2)) t :=
      (((hasDerivAt_id t).const_sub (1 : ℝ)).inv (by linarith : 1 - t ≠ 0)).neg
    convert h2 using 1; field_simp [show 1 - t ≠ 0 by linarith]
  have hm_le : ∀ t ≤ 2 / 3, m t = -3 := fun t ht ↦ min_eq_right <| by
    have : (1 - t)⁻¹ ≤ 3 := by simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 3) (by linarith)
    linarith
  have hm_ge : ∀ t ∈ Ico (2 / 3) 1, m t = f t := fun t ht ↦ min_eq_left <| by
    have : (3 : ℝ) ≤ (1 - t)⁻¹ := by
      simpa using inv_anti₀ (by linarith [ht.2] : (0 : ℝ) < 1 - t)
        (by linarith [ht.1] : 1 - t ≤ 1 / 3)
    linarith
  refine ⟨fun hdiff ↦ ?_, ?_⟩
  · have hL : HasDerivWithinAt m 0 (Iic (2 / 3)) (2 / 3) :=
      (hasDerivWithinAt_const (2 / 3 : ℝ) _ (-3)).congr (fun x hx ↦ hm_le x hx) (hm_le _ le_rfl)
    have hR : HasDerivWithinAt m (-9) (Icc (2 / 3) (5 / 6)) (2 / 3) :=
      (by convert (hf_deriv (2 / 3) (by norm_num)).hasDerivWithinAt using 1; norm_num :
        HasDerivWithinAt f (-9) _ (2 / 3)).congr
        (fun x hx ↦ hm_ge x ⟨hx.1, hx.2.trans_lt (by norm_num)⟩) (hm_ge _ ⟨le_rfl, by norm_num⟩)
    have huR := uniqueDiffOn_Icc (by norm_num : (2 / 3 : ℝ) < 5 / 6) (2 / 3)
      (left_mem_Icc.mpr (by norm_num))
    have h0 := (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic _)).symm.trans
      (hL.derivWithin (uniqueDiffWithinAt_Iic _))
    have h9 := (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin huR).symm.trans (hR.derivWithin huR)
    linarith
  · have hlip : LipschitzWith 1 (fun x : ℝ ↦ min x (-3)) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_le]
        rcases le_total x (-3) with hx | hx <;> rcases le_total y (-3) with hy | hy <;>
          simp only [min_eq_left, min_eq_right, hx, hy] <;>
          constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
    have hm_ac : ∀ a ∈ Ioo 0 1, ∀ b ∈ Ioo 0 1, AbsolutelyContinuousOnInterval m a b :=
      fun a ha b hb ↦ hlip.comp_absolutelyContinuousOnInterval <|
        ContDiffOn.absolutelyContinuousOnInterval (show ContDiffOn ℝ 1 f (uIcc a b) from
          ((contDiffOn_const.sub contDiffOn_id).inv fun x hx ↦
            sub_ne_zero.mpr (hx.2.trans_lt (max_lt ha.2 hb.2)).ne').neg)
    have hm_bound : ∀ᵐ t, t ∈ Ioo 0 1 → |deriv m t + (m t) ^ 2| ≤ 9 := by
      filter_upwards [show ∀ᵐ t : ℝ, t ≠ 2 / 3 by simp [ae_iff]] with t hne ht
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have heq : m =ᶠ[𝓝 t] fun _ ↦ -3 :=
          Filter.eventually_of_mem (Iio_mem_nhds hlt) fun x hx ↦ hm_le x (le_of_lt hx)
        rw [heq.deriv_eq, deriv_const, hm_le t hlt.le]; norm_num
      · have heq : m =ᶠ[𝓝 t] f :=
          Filter.eventually_of_mem (Ioo_mem_nhds hgt ht.2) fun x hx ↦ hm_ge x ⟨hx.1.le, hx.2⟩
        rw [heq.deriv_eq, (hf_deriv t ht.2).deriv, hm_ge t ⟨hgt.le, ht.2⟩]
        dsimp only [f]; rw [neg_sq, neg_add_cancel, abs_zero]; norm_num
    have hsub : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_id (x := 𝓝 (1 : ℝ))).mono_left nhdsWithin_le_nhds),
        by filter_upwards [self_mem_nhdsWithin] with t ht; exact sub_pos.mpr ht⟩
    exact tendsto_sub_mul_eq_neg_one_of_ae_perturbed_riccati (K := 9) (by norm_num) zero_lt_one
      hm_ac hm_bound ((tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.comp hsub)).congr'
        (by filter_upwards [Ioo_mem_nhdsLT (by norm_num : (2 / 3 : ℝ) < 1)] with t ht
            exact (hm_ge t ⟨ht.1.le, ht.2⟩).symm))

end Witnesses

end ODE
