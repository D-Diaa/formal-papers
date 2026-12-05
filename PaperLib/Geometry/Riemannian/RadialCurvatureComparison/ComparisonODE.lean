/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.SecondOrderFundamental
public import PaperLib.Geometry.Riemannian.BishopGromov

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial Comparison Differential Equation

Develops global `C²` well-posedness, positivity, Riccati identity, initial asymptotics,
Sturm--Wronskian monotonicity in the potential, and constant-potential evaluations for the
radial comparison differential equation `ψ''(t) = c(max t 0) * ψ(t)`, `ψ(0) = 0`, `ψ'(0) = 1`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Geometry.Riemannian.radialComparisonFunction`: unique global `C²` solution `ψ_c` on
  `ℝ` to `ψ''(t) = c(max t 0) * ψ(t)`, `ψ(0) = 0`, `ψ'(0) = 1`.
* `PaperLib.Geometry.Riemannian.radialComparisonLogDeriv`: radial comparison logarithmic
  derivative `φ_c(t) = ψ_c'(t) / ψ_c(t)`.

## Main results

* `PaperLib.Geometry.Riemannian.contDiff_radialComparisonFunction`,
  `PaperLib.Geometry.Riemannian.eqOn_radialComparisonFunction_of_hasDerivAt_Ioi`:
  global `C²` regularity and uniqueness on `ℝ` and `[0, ∞)`.
* `PaperLib.Geometry.Riemannian.radialComparisonFunction_pos`,
  `PaperLib.Geometry.Riemannian.le_radialComparisonFunction`,
  `PaperLib.Geometry.Riemannian.lt_radialComparisonFunction`:
  positivity and linear lower bounds for `c ≥ 0` and `c > 0`.
* `PaperLib.Geometry.Riemannian.hasDerivAt_radialComparisonLogDeriv`,
  `PaperLib.Geometry.Riemannian.tendsto_radialComparisonFunction_div_self`,
  `PaperLib.Geometry.Riemannian.tendsto_mul_radialComparisonLogDeriv`:
  Riccati ODE `φ_c' = c - φ_c²` and initial asymptotics as `t → 0⁺`.
* `PaperLib.Geometry.Riemannian.radialComparison_wronskian_nonneg`,
  `PaperLib.Geometry.Riemannian.monotoneOn_radialComparisonFunction_div`,
  `PaperLib.Geometry.Riemannian.radialComparisonFunction_le_of_le`,
  `PaperLib.Geometry.Riemannian.radialComparisonLogDeriv_le_of_le`:
  Sturm--Wronskian comparison in the potential `c₁ ≤ c₂`.
* `PaperLib.Geometry.Riemannian.radialComparisonFunction_zero_fun`,
  `PaperLib.Geometry.Riemannian.radialComparisonFunction_const_pos`,
  `PaperLib.Geometry.Riemannian.radialComparisonFunction_const_eq_modelSine`:
  constant-potential evaluations and identification with `modelSine`.

## References

* I. Chavel, *Riemannian Geometry: A Modern Introduction*, 2nd ed., Cambridge University Press,
  2006, Section III.4, doi:10.1017/cbo9780511616822.
* L. J. Alías, G. P. Bessa, and M. Dajczer, *The mean curvature of equidistant hypersurfaces*,
  2019 (variable radial curvature comparison framework).

## Tags

Riemannian comparison geometry, radial comparison ODE, Riccati equation, Sturm comparison
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti TauCeti.Manifold
open scoped Topology

namespace PaperLib.Geometry.Riemannian

section ComparisonODE

/-- The **radial comparison function** `ψ_c : ℝ → ℝ` associated with `c : ℝ → ℝ`, defined as the
unique global solution to `ψ''(t) = c(max t 0) * ψ(t)` with `ψ(0) = 0` and `ψ'(0) = 1`. -/
@[expose] def radialComparisonFunction (c : ℝ → ℝ) (t : ℝ) : ℝ :=
  ODE.secondOrderCauchySol (fun _ ↦ 0) (fun s ↦ -c (max s 0)) 0 1 0 t

/-- Definitional formula for `radialComparisonFunction`. -/
theorem radialComparisonFunction_def (c : ℝ → ℝ) (t : ℝ) :
    radialComparisonFunction c t =
      ODE.secondOrderCauchySol (fun _ ↦ 0) (fun s ↦ -c (max s 0)) 0 1 0 t :=
  rfl

/-- The **radial comparison logarithmic derivative** `φ_c(t) = ψ_c'(t) / ψ_c(t)`. -/
@[expose] def radialComparisonLogDeriv (c : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (radialComparisonFunction c) t / radialComparisonFunction c t

/-- Definitional formula for `radialComparisonLogDeriv`. -/
theorem radialComparisonLogDeriv_def (c : ℝ → ℝ) (t : ℝ) :
    radialComparisonLogDeriv c t =
      deriv (radialComparisonFunction c) t / radialComparisonFunction c t :=
  rfl

private theorem continuous_max_zero (c : ℝ → ℝ) (hc : ContinuousOn c (Ici 0)) :
    Continuous (fun s : ℝ ↦ c (max s 0)) :=
  hc.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _

private theorem isSecondOrderDampedMildSol_radialComparisonFunction {c : ℝ → ℝ}
    (hc : ContinuousOn c (Ici 0)) :
    ODE.IsSecondOrderDampedMildSol (fun _ ↦ 0) (fun s ↦ -c (max s 0)) 0
      (radialComparisonFunction c) :=
  ODE.isSecondOrderDampedMildSol_secondOrderCauchySol continuous_zero.locallyIntegrable
    (continuous_max_zero c hc).neg.locallyIntegrable 0 1 0

/-- Initial value `radialComparisonFunction c 0 = 0`. -/
@[simp]
theorem radialComparisonFunction_zero {c : ℝ → ℝ} (hc : ContinuousOn c (Ici 0)) :
    radialComparisonFunction c 0 = 0 :=
  ODE.secondOrderCauchySol_self continuous_zero.locallyIntegrable
    (continuous_max_zero c hc).neg.locallyIntegrable 0 1 0

/-- Initial derivative `deriv (radialComparisonFunction c) 0 = 1`. -/
@[simp]
theorem deriv_radialComparisonFunction_zero {c : ℝ → ℝ} (hc : ContinuousOn c (Ici 0)) :
    deriv (radialComparisonFunction c) 0 = 1 :=
  ODE.deriv_secondOrderCauchySol_self continuous_zero.locallyIntegrable
    (continuous_max_zero c hc).neg.locallyIntegrable 0 1 0

/-- The radial comparison function `ψ_c` is differentiable everywhere with derivative
`deriv (radialComparisonFunction c) t`. -/
theorem hasDerivAt_radialComparisonFunction {c : ℝ → ℝ} (hc : ContinuousOn c (Ici 0)) (t : ℝ) :
    HasDerivAt (radialComparisonFunction c) (deriv (radialComparisonFunction c) t) t :=
  (isSecondOrderDampedMildSol_radialComparisonFunction hc).hasDerivAt t

/-- Integral identity for the first derivative of `radialComparisonFunction`:
`ψ_c'(t) = 1 + ∫_0^t c(max s 0) * ψ_c(s) ds`. -/
theorem deriv_radialComparisonFunction_eq_one_add_integral {c : ℝ → ℝ}
    (hc : ContinuousOn c (Ici 0)) (t : ℝ) :
    deriv (radialComparisonFunction c) t =
      1 + ∫ s in (0 : ℝ)..t, c (max s 0) * radialComparisonFunction c s := by
  have h := (isSecondOrderDampedMildSol_radialComparisonFunction hc).deriv_eq_add_intervalIntegral t
  rw [deriv_radialComparisonFunction_zero hc] at h
  simpa only [zero_mul, neg_zero, zero_sub, neg_mul, neg_neg, add_zero, Pi.zero_apply] using h

/-- The derivative `deriv (radialComparisonFunction c)` is differentiable everywhere on `ℝ` with
derivative `c (max t 0) * radialComparisonFunction c t`. -/
theorem hasDerivAt_deriv_radialComparisonFunction {c : ℝ → ℝ} (hc : ContinuousOn c (Ici 0))
    (t : ℝ) :
    HasDerivAt (deriv (radialComparisonFunction c))
      (c (max t 0) * radialComparisonFunction c t) t := by
  have hcont : Continuous (fun s ↦ c (max s 0) * radialComparisonFunction c s) :=
    (continuous_max_zero c hc).mul
      (isSecondOrderDampedMildSol_radialComparisonFunction hc).continuous
  have hftc := intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 t) (hcont.stronglyMeasurableAtFilter volume (𝓝 t))
    hcont.continuousAt
  have heq : deriv (radialComparisonFunction c) =
      fun r ↦ 1 + ∫ s in (0 : ℝ)..r, c (max s 0) * radialComparisonFunction c s :=
    funext (deriv_radialComparisonFunction_eq_one_add_integral hc)
  rw [heq]
  exact hftc.const_add 1

/-- For `0 ≤ t`, `deriv (radialComparisonFunction c)` satisfies `ψ_c''(t) = c(t) * ψ_c(t)`. -/
theorem hasDerivAt_deriv_radialComparisonFunction_of_nonneg {c : ℝ → ℝ}
    (hc : ContinuousOn c (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (deriv (radialComparisonFunction c)) (c t * radialComparisonFunction c t) t := by
  simpa only [max_eq_left ht] using hasDerivAt_deriv_radialComparisonFunction hc t

/-- Global `C²(ℝ)` regularity of `radialComparisonFunction c`. -/
theorem contDiff_radialComparisonFunction {c : ℝ → ℝ} (hc : ContinuousOn c (Ici 0)) :
    ContDiff ℝ 2 (radialComparisonFunction c) := by
  have hm := isSecondOrderDampedMildSol_radialComparisonFunction hc
  have h1 : ContDiff ℝ 1 (radialComparisonFunction c) := hm.contDiff
  have hd_eq : deriv (deriv (radialComparisonFunction c)) =
      fun t ↦ c (max t 0) * radialComparisonFunction c t :=
    funext fun t ↦ (hasDerivAt_deriv_radialComparisonFunction hc t).deriv
  have h2 : ContDiff ℝ 1 (deriv (radialComparisonFunction c)) :=
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_deriv_radialComparisonFunction hc
      t).differentiableAt, hd_eq ▸ (continuous_max_zero c hc).mul hm.continuous⟩
  exact contDiff_succ_iff_deriv.mpr ⟨h1.differentiable one_ne_zero, by simp, h2⟩

/-- Continuity of `radialComparisonFunction c` on `ℝ`. -/
theorem continuous_radialComparisonFunction {c : ℝ → ℝ} (hc : ContinuousOn c (Ici 0)) :
    Continuous (radialComparisonFunction c) :=
  (isSecondOrderDampedMildSol_radialComparisonFunction hc).continuous

/-- Continuity of `deriv (radialComparisonFunction c)` on `ℝ`. -/
theorem continuous_deriv_radialComparisonFunction {c : ℝ → ℝ} (hc : ContinuousOn c (Ici 0)) :
    Continuous (deriv (radialComparisonFunction c)) :=
  (isSecondOrderDampedMildSol_radialComparisonFunction hc).continuous_deriv

/-- Global uniqueness on `ℝ` for `C¹` mild / `C²` solutions of `ψ''(t) = c(max t 0) * ψ(t)` with
`ψ(0) = 0`, `ψ'(0) = 1`. -/
theorem eq_radialComparisonFunction_of_hasDerivAt {c φ : ℝ → ℝ} (hc : ContinuousOn c (Ici 0))
    (hφ1 : ContDiff ℝ 1 φ) (hφ0 : φ 0 = 0) (hd0 : deriv φ 0 = 1)
    (hode : ∀ t : ℝ, HasDerivAt (deriv φ) (c (max t 0) * φ t) t) (t : ℝ) :
    φ t = radialComparisonFunction c t := by
  have hcont : Continuous (fun s ↦ c (max s 0) * φ s) :=
    (continuous_max_zero c hc).mul hφ1.continuous
  have hm_φ : ODE.IsSecondOrderDampedMildSol (fun _ ↦ 0) (fun s ↦ -c (max s 0)) 0 φ := by
    refine ⟨hφ1, ?_, fun s ↦ ?_⟩
    · refine (hcont.congr fun r ↦ ?_).locallyIntegrable
      simp only [zero_mul, neg_zero, zero_sub, neg_mul, neg_neg, add_zero, Pi.zero_apply]
    · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hode r)
        (hcont.intervalIntegrable 0 s)
      simp only [zero_mul, neg_zero, zero_sub, neg_mul, neg_neg, add_zero, Pi.zero_apply]
      linarith
  exact ODE.eq_of_isSecondOrderDampedMildSol_eq_at continuous_zero.locallyIntegrable
    (continuous_max_zero c hc).neg.locallyIntegrable hm_φ
    (isSecondOrderDampedMildSol_radialComparisonFunction hc) 0
    (hφ0.trans (radialComparisonFunction_zero hc).symm)
    (hd0.trans (deriv_radialComparisonFunction_zero hc).symm) t

/-- One-sided uniqueness on `[0, ∞)` using the mild integral equation on `[0, ∞)`. -/
theorem eqOn_radialComparisonFunction_of_integral {c φ φ' : ℝ → ℝ}
    (hc : ContinuousOn c (Ici 0)) (hφc : ContinuousOn φ (Ici 0))
    (hφ'c : ContinuousOn φ' (Ici 0))
    (hφ_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt φ (φ' t) (Ici 0) t)
    (hφ0 : φ 0 = 0)
    (hφ'_int : ∀ t ∈ Ici (0 : ℝ), φ' t = 1 + ∫ s in (0 : ℝ)..t, c s * φ s) :
    EqOn φ (radialComparisonFunction c) (Ici 0) := by
  let ψ := radialComparisonFunction c
  let w : ℝ → ℝ := fun t ↦ φ (max t 0) - ψ (max t 0)
  let w' : ℝ → ℝ := fun t ↦ φ' (max t 0) - deriv ψ (max t 0)
  have hm := isSecondOrderDampedMildSol_radialComparisonFunction hc
  have hψ0 : ψ 0 = 0 := radialComparisonFunction_zero hc
  have hdψ0 : deriv ψ 0 = 1 := deriv_radialComparisonFunction_zero hc
  have hφ'0 : φ' 0 = 1 := by simpa using hφ'_int 0 self_mem_Ici
  have hw_zero_le : ∀ {t : ℝ}, t ≤ 0 → w t = 0 := fun ht ↦ by
    simp [w, max_eq_right ht, hφ0, hψ0]
  have hw'_zero_le : ∀ {t : ℝ}, t ≤ 0 → w' t = 0 := fun ht ↦ by
    simp [w', max_eq_right ht, hφ'0, hdψ0]
  have hw_cont : Continuous w :=
    (hφc.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _).sub
      (hm.continuous.comp (continuous_id.max continuous_const))
  have hw'_cont : Continuous w' :=
    (hφ'c.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _).sub
      (hm.continuous_deriv.comp (continuous_id.max continuous_const))
  have hw_deriv : ∀ t : ℝ, HasDerivAt w (w' t) t := fun t ↦ by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.mono (Iio_mem_nhds ht) fun s hs ↦ hw_zero_le hs.le)).congr_deriv
        (hw'_zero_le ht.le).symm
    · have hleft : HasDerivWithinAt w (0 : ℝ) (Iic 0) 0 :=
        (hasDerivWithinAt_const 0 (Iic 0) 0).congr (fun s hs ↦ hw_zero_le hs) (hw_zero_le le_rfl)
      have hright : HasDerivWithinAt w (0 : ℝ) (Ici 0) 0 := by
        have h0 := (hφ_deriv 0 self_mem_Ici).sub (hm.hasDerivAt 0).hasDerivWithinAt
        rw [hφ'0, hdψ0, sub_self] at h0
        exact h0.congr (fun s hs ↦ by dsimp only [w, ψ]; rw [max_eq_left hs]; rfl)
          (by dsimp only [w, ψ]; rw [max_eq_left le_rfl]; rfl)
      have hboth := hleft.union hright
      rw [Iic_union_Ici] at hboth
      simpa [hw'_zero_le le_rfl] using hboth.hasDerivAt Filter.univ_mem
    · have h0 := ((hφ_deriv t ht.le).sub (hm.hasDerivAt t).hasDerivWithinAt).hasDerivAt
        (Ici_mem_nhds ht)
      exact (h0.congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦ by
        dsimp only [w, ψ]; rw [max_eq_left hs.le]; rfl)).congr_deriv
        (by dsimp only [w', ψ]; rw [max_eq_left ht.le])
  have hderiv_w : deriv w = w' := funext fun t ↦ (hw_deriv t).deriv
  have hdw_eq : ∀ s : ℝ, deriv w s = w' s := fun s ↦ congrFun hderiv_w s
  have hw_c1 : ContDiff ℝ 1 w :=
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hw_deriv t).differentiableAt, hderiv_w ▸ hw'_cont⟩
  have hm_w : ODE.IsSecondOrderDampedMildSol (fun _ ↦ 0) (fun s ↦ -c (max s 0)) 0 w := by
    refine ⟨hw_c1, ?_, fun t ↦ ?_⟩
    · refine (((continuous_max_zero c hc).mul hw_cont).congr fun s ↦ ?_).locallyIntegrable
      simp only [zero_mul, neg_zero, zero_sub, neg_mul, neg_neg, add_zero, Pi.zero_apply,
        Pi.mul_apply]
    · simp_rw [hdw_eq]
      rw [hw'_zero_le le_rfl, zero_add]
      simp only [zero_mul, neg_zero, zero_sub, neg_mul, neg_neg, add_zero, Pi.zero_apply]
      by_cases ht : 0 ≤ t
      · simp only [w', max_eq_left ht]
        rw [hφ'_int t ht, deriv_radialComparisonFunction_eq_one_add_integral hc t]
        have hint1 : IntervalIntegrable (fun s ↦ c s * φ s) volume 0 t :=
          ((hc.mul hφc).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
        have hint2 : IntervalIntegrable (fun s ↦ c (max s 0) * ψ s) volume 0 t :=
          ((continuous_max_zero c hc).mul hm.continuous).intervalIntegrable 0 t
        have heq_int : ∫ s in (0 : ℝ)..t, c (max s 0) * w s =
            (∫ s in (0 : ℝ)..t, c s * φ s) - ∫ s in (0 : ℝ)..t, c (max s 0) * ψ s := by
          rw [← intervalIntegral.integral_sub hint1 hint2]
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le ht] at hs
          dsimp only [w]
          rw [max_eq_left hs.1]
          ring
        dsimp only [ψ] at heq_int ⊢
        rw [heq_int]
        ring
      · have ht_lt : t < 0 := not_le.mp ht
        rw [hw'_zero_le ht_lt.le]
        have heq0 : ∫ s in (0 : ℝ)..t, c (max s 0) * w s = 0 := by
          refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_).trans
            intervalIntegral.integral_zero
          rw [uIcc_of_ge ht_lt.le] at hs
          simp [hw_zero_le hs.2]
        exact heq0.symm
  intro t ht
  have hw0 := ODE.eq_zero_of_isSecondOrderDampedMildSol_eq_zero_at continuous_zero.locallyIntegrable
    (continuous_max_zero c hc).neg.locallyIntegrable hm_w 0
    (hw_zero_le le_rfl) (hderiv_w ▸ hw'_zero_le le_rfl) t
  dsimp only [w] at hw0
  rw [max_eq_left ht, sub_eq_zero] at hw0
  exact hw0

/-- One-sided uniqueness on `[0, ∞)` using `HasDerivAt φ' (c t * φ t) t` on `(0, ∞)`. -/
theorem eqOn_radialComparisonFunction_of_hasDerivAt_Ioi {c φ φ' : ℝ → ℝ}
    (hc : ContinuousOn c (Ici 0)) (hφc : ContinuousOn φ (Ici 0))
    (hφ'c : ContinuousOn φ' (Ici 0))
    (hφ_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt φ (φ' t) (Ici 0) t)
    (hφ0 : φ 0 = 0) (hφ'0 : φ' 0 = 1)
    (hφ'_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt φ' (c t * φ t) t) :
    EqOn φ (radialComparisonFunction c) (Ici 0) := by
  refine eqOn_radialComparisonFunction_of_integral hc hφc hφ'c hφ_deriv hφ0 fun t ht ↦ ?_
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [hφ'0]
  have hcont_cf : ContinuousOn (fun s ↦ c s * φ s) (Icc 0 t) :=
    (hc.mul hφc).mono Icc_subset_Ici_self
  have hint_cf : IntervalIntegrable (fun s ↦ c s * φ s) volume 0 t :=
    hcont_cf.intervalIntegrable_of_Icc ht_pos.le
  have htend_lhs : Tendsto (fun ε : ℝ ↦ φ' t - φ' ε) (𝓝[>] 0) (𝓝 (φ' t - 1)) := by
    have h0 : ContinuousWithinAt φ' (Ioi 0) 0 :=
      (hφ'c 0 self_mem_Ici).mono Ioi_subset_Ici_self
    rw [ContinuousWithinAt, hφ'0] at h0
    exact tendsto_const_nhds.sub h0
  have htend_rhs : Tendsto (fun ε : ℝ ↦ ∫ s in ε..t, c s * φ s) (𝓝[>] 0)
      (𝓝 (∫ s in (0 : ℝ)..t, c s * φ s)) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval' hint_cf left_mem_uIcc
    have hprim_t := (hprim 0 left_mem_uIcc).tendsto
    rw [intervalIntegral.integral_same] at hprim_t
    have htend0 : Tendsto (fun ε : ℝ ↦ ∫ s in (0 : ℝ)..ε, c s * φ s) (𝓝[>] 0) (𝓝 0) :=
      hprim_t.mono_left (nhdsWithin_le_iff.mpr
        (Filter.mem_of_superset (Ioo_mem_nhdsGT ht_pos) fun s hs ↦
          uIcc_of_le ht_pos.le ▸ Ioo_subset_Icc_self hs))
    have hsub : Tendsto (fun ε : ℝ ↦ (∫ s in (0 : ℝ)..t, c s * φ s) -
        ∫ s in (0 : ℝ)..ε, c s * φ s) (𝓝[>] 0) (𝓝 ((∫ s in (0 : ℝ)..t, c s * φ s) - 0)) :=
      tendsto_const_nhds.sub htend0
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht_pos] with ε hε
    rw [sub_eq_iff_eq_add, add_comm]
    have h0ε : IntervalIntegrable (fun s ↦ c s * φ s) volume 0 ε := by
      refine hint_cf.mono_set ?_
      rw [uIcc_of_le hε.1.le, uIcc_of_le ht_pos.le]
      exact Icc_subset_Icc le_rfl hε.2.le
    have hεt : IntervalIntegrable (fun s ↦ c s * φ s) volume ε t := by
      refine hint_cf.mono_set ?_
      rw [uIcc_of_le hε.2.le, uIcc_of_le ht_pos.le]
      exact Icc_subset_Icc hε.1.le le_rfl
    exact (intervalIntegral.integral_add_adjacent_intervals h0ε hεt).symm
  have hev_eq : (fun ε : ℝ ↦ φ' t - φ' ε) =ᶠ[𝓝[>] 0] fun ε : ℝ ↦ ∫ s in ε..t, c s * φ s := by
    filter_upwards [Ioo_mem_nhdsGT ht_pos] with ε hε
    have hint_et : IntervalIntegrable (fun s ↦ c s * φ s) volume ε t :=
      (hcont_cf.mono (Icc_subset_Icc hε.1.le le_rfl)).intervalIntegrable_of_Icc hε.2.le
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ ?_) hint_et).symm
    rw [uIcc_of_le hε.2.le] at hs
    exact hφ'_deriv s (hε.1.trans_le hs.1)
  have heq : φ' t - 1 = ∫ s in (0 : ℝ)..t, c s * φ s :=
    tendsto_nhds_unique htend_lhs (htend_rhs.congr' hev_eq.symm)
  linarith

/-- Initial asymptotic `lim_{t → 0⁺} ψ_c(t) / t = 1`. -/
theorem tendsto_radialComparisonFunction_div_self {c : ℝ → ℝ} (hc : ContinuousOn c (Ici 0)) :
    Tendsto (fun t : ℝ ↦ radialComparisonFunction c t / t) (𝓝[>] 0) (𝓝 1) := by
  have hd := (hasDerivAt_radialComparisonFunction hc 0).tendsto_slope_zero
  rw [radialComparisonFunction_zero hc, deriv_radialComparisonFunction_zero hc] at hd
  refine (hd.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  simp [div_eq_inv_mul]

section NonnegPotential

variable {c : ℝ → ℝ} (hc : ContinuousOn c (Ici 0)) (hc_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ c t)
include hc hc_nn

/-- Strict positivity of `radialComparisonFunction c` on `(0, ∞)` when `c ≥ 0` on `[0, ∞)`. -/
theorem radialComparisonFunction_pos {t : ℝ} (ht : 0 < t) :
    0 < radialComparisonFunction c t := by
  let ψ := radialComparisonFunction c
  by_contra! hle
  let S : Set ℝ := {s : ℝ | 0 < s ∧ ψ s ≤ 0}
  have hS_ne : S.Nonempty := ⟨t, ht, hle⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_radialComparisonFunction_div_self hc) (1 / 2) (by norm_num)
  have hS_bdd : ∀ s ∈ S, δ ≤ s := fun s hs ↦ by
    by_contra! hs_lt
    have hdist : dist s 0 < δ := by simpa [Real.dist_eq, abs_of_pos hs.1] using hs_lt
    have hval := hδ hs.1 hdist
    rw [Real.dist_eq, abs_lt] at hval
    have hpos : 0 < ψ s / s := by linarith
    have hψ_pos : 0 < ψ s := (div_pos_iff_of_pos_right hs.1).mp hpos
    exact absurd hs.2 hψ_pos.not_ge
  let t₀ : ℝ := sInf S
  have ht₀_ge : δ ≤ t₀ := le_csInf hS_ne hS_bdd
  have ht₀_pos : 0 < t₀ := hδ_pos.trans_le ht₀_ge
  have ht₀_le : ψ t₀ ≤ 0 := by
    by_contra! ht₀_pos_val
    have hcont : ContinuousAt ψ t₀ := (continuous_radialComparisonFunction hc).continuousAt
    obtain ⟨η, hη_pos, hη⟩ := (Metric.continuousAt_iff.mp hcont) (ψ t₀) ht₀_pos_val
    obtain ⟨s, hs_S, hs_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right t₀ hη_pos)
    have hst₀ : t₀ ≤ s := csInf_le ⟨δ, hS_bdd⟩ hs_S
    have hdist : dist s t₀ < η := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst₀)]
      linarith
    have hval := hη hdist
    rw [Real.dist_eq, abs_lt] at hval
    linarith [hs_S.2]
  have hψ_nn : ∀ s ∈ Icc (0 : ℝ) t₀, 0 ≤ ψ s := fun s hs ↦ by
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · exact (radialComparisonFunction_zero hc).ge
    · rcases hs.2.eq_or_lt with rfl | hs_lt
      · have htend_l : Tendsto ψ (𝓝[<] t₀) (𝓝 (ψ t₀)) :=
          (continuous_radialComparisonFunction hc).continuousWithinAt
        refine ge_of_tendsto htend_l ?_
        filter_upwards [Ioo_mem_nhdsLT hs_pos] with u hu
        have hu_not : u ∉ S := fun hu_S ↦ (csInf_le ⟨δ, hS_bdd⟩ hu_S).not_gt hu.2
        by_contra! hu_neg
        exact hu_not ⟨hu.1, hu_neg.le⟩
      · have hs_not : s ∉ S := fun hs_S ↦ (csInf_le ⟨δ, hS_bdd⟩ hs_S).not_gt hs_lt
        by_contra! hs_neg
        exact hs_not ⟨hs_pos, hs_neg.le⟩
  have hd_ge : ∀ s ∈ Icc (0 : ℝ) t₀, 1 ≤ deriv ψ s := fun s hs ↦ by
    rw [deriv_radialComparisonFunction_eq_one_add_integral hc s]
    refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg hs.1 fun u hu ↦ ?_)
    rw [max_eq_left hu.1]
    exact mul_nonneg (hc_nn u hu.1) (hψ_nn u ⟨hu.1, hu.2.trans hs.2⟩)
  have hderiv_cont : ContinuousOn (deriv ψ) (Icc 0 t₀) :=
    (continuous_deriv_radialComparisonFunction hc).continuousOn
  have hftc : ∫ s in (0 : ℝ)..t₀, deriv ψ s = ψ t₀ - ψ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_radialComparisonFunction hc s)
      (hderiv_cont.intervalIntegrable_of_Icc ht₀_pos.le)
  have hint_ge : ∫ s in (0 : ℝ)..t₀, (1 : ℝ) ≤ ∫ s in (0 : ℝ)..t₀, deriv ψ s :=
    intervalIntegral.integral_mono_on ht₀_pos.le
      intervalIntegrable_const (hderiv_cont.intervalIntegrable_of_Icc ht₀_pos.le) hd_ge
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hint_ge
  have hψ0 : ψ 0 = 0 := radialComparisonFunction_zero hc
  linarith

/-- Nonnegativity of `radialComparisonFunction c` on `[0, ∞)` when `c ≥ 0` on `[0, ∞)`. -/
theorem radialComparisonFunction_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ radialComparisonFunction c t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · exact (radialComparisonFunction_zero hc).ge
  · exact (radialComparisonFunction_pos hc hc_nn ht_pos).le

/-- Second derivative nonnegativity `0 ≤ ψ_c''(t)` on `[0, ∞)` when `c ≥ 0` on `[0, ∞)`. -/
theorem deriv_deriv_radialComparisonFunction_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ deriv (deriv (radialComparisonFunction c)) t := by
  rw [(hasDerivAt_deriv_radialComparisonFunction_of_nonneg hc ht).deriv]
  exact mul_nonneg (hc_nn t ht) (radialComparisonFunction_nonneg hc hc_nn ht)

/-- Lower bound `1 ≤ ψ_c'(t)` on `[0, ∞)` when `c ≥ 0` on `[0, ∞)`. -/
theorem one_le_deriv_radialComparisonFunction {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ deriv (radialComparisonFunction c) t := by
  rw [deriv_radialComparisonFunction_eq_one_add_integral hc t]
  refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht fun s hs ↦ ?_)
  rw [max_eq_left hs.1]
  exact mul_nonneg (hc_nn s hs.1) (radialComparisonFunction_nonneg hc hc_nn hs.1)

/-- Linear lower bound `t ≤ ψ_c(t)` on `[0, ∞)` when `c ≥ 0` on `[0, ∞)`. -/
theorem le_radialComparisonFunction {t : ℝ} (ht : 0 ≤ t) :
    t ≤ radialComparisonFunction c t := by
  have hderiv_cont : ContinuousOn (deriv (radialComparisonFunction c)) (Icc 0 t) :=
    (continuous_deriv_radialComparisonFunction hc).continuousOn
  have hftc : ∫ s in (0 : ℝ)..t, deriv (radialComparisonFunction c) s =
      radialComparisonFunction c t - radialComparisonFunction c 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_radialComparisonFunction hc s)
      (hderiv_cont.intervalIntegrable_of_Icc ht)
  have hint_ge : ∫ s in (0 : ℝ)..t, (1 : ℝ) ≤
      ∫ s in (0 : ℝ)..t, deriv (radialComparisonFunction c) s :=
    intervalIntegral.integral_mono_on ht intervalIntegrable_const
      (hderiv_cont.intervalIntegrable_of_Icc ht) fun s hs ↦
      one_le_deriv_radialComparisonFunction hc hc_nn hs.1
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hint_ge
  rw [radialComparisonFunction_zero hc, sub_zero] at hftc
  linarith

/-- Positive first derivative `0 < ψ_c'(t)` on `[0, ∞)` when `c ≥ 0` on `[0, ∞)`. -/
theorem deriv_radialComparisonFunction_pos {t : ℝ} (ht : 0 ≤ t) :
    0 < deriv (radialComparisonFunction c) t :=
  zero_lt_one.trans_le (one_le_deriv_radialComparisonFunction hc hc_nn ht)

/-- Nonnegativity of `radialComparisonLogDeriv c` on `(0, ∞)` when `c ≥ 0` on `[0, ∞)`. -/
theorem radialComparisonLogDeriv_nonneg {t : ℝ} (ht : 0 < t) :
    0 ≤ radialComparisonLogDeriv c t :=
  div_nonneg (deriv_radialComparisonFunction_pos hc hc_nn ht.le).le
    (radialComparisonFunction_pos hc hc_nn ht).le

/-- Continuous differentiability of `radialComparisonLogDeriv c` on `(0, ∞)`. -/
theorem contDiffOn_radialComparisonLogDeriv :
    ContDiffOn ℝ 1 (radialComparisonLogDeriv c) (Ioi 0) := by
  have hc2 := contDiff_radialComparisonFunction hc
  have hd : ContDiff ℝ 1 (deriv (radialComparisonFunction c)) :=
    (contDiff_succ_iff_deriv.mp hc2).2.2
  exact hd.contDiffOn.div (hc2.of_le (by simp)).contDiffOn fun t ht ↦
    (radialComparisonFunction_pos hc hc_nn ht).ne'

/-- Riccati ODE `φ_c'(t) = c(t) - φ_c(t)^2` on `(0, ∞)` when `c ≥ 0` on `[0, ∞)`. -/
theorem hasDerivAt_radialComparisonLogDeriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (radialComparisonLogDeriv c) (c t - radialComparisonLogDeriv c t ^ 2) t := by
  have hψ_ne : radialComparisonFunction c t ≠ 0 :=
    (radialComparisonFunction_pos hc hc_nn ht).ne'
  have hdiv := (hasDerivAt_deriv_radialComparisonFunction_of_nonneg hc ht.le).div
    (hasDerivAt_radialComparisonFunction hc t) hψ_ne
  refine hdiv.congr_deriv ?_
  rw [radialComparisonLogDeriv_def]
  field_simp

end NonnegPotential

/-- Initial asymptotic `lim_{t → 0⁺} t * φ_c(t) = 1`. -/
theorem tendsto_mul_radialComparisonLogDeriv {c : ℝ → ℝ} (hc : ContinuousOn c (Ici 0)) :
    Tendsto (fun t : ℝ ↦ t * radialComparisonLogDeriv c t) (𝓝[>] 0) (𝓝 1) := by
  have hd_cont : Tendsto (deriv (radialComparisonFunction c)) (𝓝[>] 0) (𝓝 1) := by
    have h0 := (continuous_deriv_radialComparisonFunction hc).continuousAt (x := 0)
    rw [ContinuousAt, deriv_radialComparisonFunction_zero hc] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hdiv := hd_cont.div (tendsto_radialComparisonFunction_div_self hc) one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [radialComparisonLogDeriv_def]
  simp only [Pi.div_apply]
  have ht0 : t ≠ 0 := ne_of_gt ht
  field_simp

section PosPotential

variable {c : ℝ → ℝ} (hc : ContinuousOn c (Ici 0)) (hc_pos : ∀ t ∈ Ici (0 : ℝ), 0 < c t)
include hc hc_pos

/-- Strict first-derivative lower bound `1 < ψ_c'(t)` on `(0, ∞)` when `c > 0` on `[0, ∞)`. -/
theorem one_lt_deriv_radialComparisonFunction {t : ℝ} (ht : 0 < t) :
    1 < deriv (radialComparisonFunction c) t := by
  have hc_nn : ∀ s ∈ Ici (0 : ℝ), 0 ≤ c s := fun s hs ↦ (hc_pos s hs).le
  rw [deriv_radialComparisonFunction_eq_one_add_integral hc t]
  refine lt_add_of_pos_right 1 ?_
  have hcont : ContinuousOn (fun s ↦ c (max s 0) * radialComparisonFunction c s) (Icc 0 t) :=
    ((continuous_max_zero c hc).mul (continuous_radialComparisonFunction hc)).continuousOn
  refine intervalIntegral.integral_pos ht hcont (fun s hs ↦ ?_) ⟨t, right_mem_Icc.mpr ht.le, ?_⟩
  · rw [max_eq_left hs.1.le]
    exact mul_nonneg (hc_nn s hs.1.le) (radialComparisonFunction_nonneg hc hc_nn hs.1.le)
  · rw [max_eq_left ht.le]
    exact mul_pos (hc_pos t ht.le) (radialComparisonFunction_pos hc hc_nn ht)

/-- Strict linear lower bound `t < ψ_c(t)` on `(0, ∞)` when `c > 0` on `[0, ∞)`. -/
theorem lt_radialComparisonFunction {t : ℝ} (ht : 0 < t) :
    t < radialComparisonFunction c t := by
  have hderiv_cont : ContinuousOn (deriv (radialComparisonFunction c)) (Icc 0 t) :=
    (continuous_deriv_radialComparisonFunction hc).continuousOn
  have hftc : ∫ s in (0 : ℝ)..t, deriv (radialComparisonFunction c) s =
      radialComparisonFunction c t - radialComparisonFunction c 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_radialComparisonFunction hc s)
      (hderiv_cont.intervalIntegrable_of_Icc ht.le)
  have hint_pos : 0 < ∫ s in (0 : ℝ)..t, (deriv (radialComparisonFunction c) s - 1) := by
    refine intervalIntegral.integral_pos ht (hderiv_cont.sub continuousOn_const)
      (fun s hs ↦ sub_nonneg.mpr (one_le_deriv_radialComparisonFunction hc
        (fun u hu ↦ (hc_pos u hu).le) hs.1.le))
      ⟨t, right_mem_Icc.mpr ht.le, sub_pos.mpr (one_lt_deriv_radialComparisonFunction hc hc_pos ht)⟩
  rw [intervalIntegral.integral_sub (hderiv_cont.intervalIntegrable_of_Icc ht.le)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, mul_one,
    sub_zero, hftc, radialComparisonFunction_zero hc, sub_zero] at hint_pos
  linarith

/-- Strict convexity `0 < ψ_c''(t)` on `(0, ∞)` when `c > 0` on `[0, ∞)`. -/
theorem deriv_deriv_radialComparisonFunction_pos {t : ℝ} (ht : 0 < t) :
    0 < deriv (deriv (radialComparisonFunction c)) t := by
  rw [(hasDerivAt_deriv_radialComparisonFunction_of_nonneg hc ht.le).deriv]
  exact mul_pos (hc_pos t ht.le)
    (radialComparisonFunction_pos hc (fun s hs ↦ (hc_pos s hs).le) ht)

end PosPotential

section PotentialComparison

variable {c₁ c₂ : ℝ → ℝ}
  (hc₁ : ContinuousOn c₁ (Ici 0)) (hc₁_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ c₁ t)
  (hc₂ : ContinuousOn c₂ (Ici 0)) (hle : ∀ t ∈ Ici (0 : ℝ), c₁ t ≤ c₂ t)
include hc₁ hc₁_nn hc₂ hle

omit hc₁ hc₂ in
private theorem hc₂_nn_aux : ∀ t ∈ Ici (0 : ℝ), 0 ≤ c₂ t :=
  fun t ht ↦ (hc₁_nn t ht).trans (hle t ht)

/-- Sturm--Wronskian positivity: if `0 ≤ c₁ ≤ c₂` on `[0, ∞)`, then
`ψ_{c₂}'(t) * ψ_{c₁}(t) - ψ_{c₂}(t) * ψ_{c₁}'(t) ≥ 0` for all `t ≥ 0`. -/
theorem radialComparison_wronskian_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ deriv (radialComparisonFunction c₂) t * radialComparisonFunction c₁ t -
      radialComparisonFunction c₂ t * deriv (radialComparisonFunction c₁) t := by
  let ψ₁ := radialComparisonFunction c₁
  let ψ₂ := radialComparisonFunction c₂
  let W : ℝ → ℝ := fun s ↦ deriv ψ₂ s * ψ₁ s - ψ₂ s * deriv ψ₁ s
  have hderiv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt W ((c₂ s - c₁ s) * ψ₂ s * ψ₁ s) (Ici 0) s := fun s hs ↦ by
    have hd1 := ((hasDerivAt_deriv_radialComparisonFunction_of_nonneg hc₂ hs).mul
      (hasDerivAt_radialComparisonFunction hc₁ s)).sub
      ((hasDerivAt_radialComparisonFunction hc₂ s).mul
        (hasDerivAt_deriv_radialComparisonFunction_of_nonneg hc₁ hs))
    refine (hd1.congr_deriv ?_).hasDerivWithinAt
    ring
  have hmono : MonotoneOn W (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s _ ↦ ((continuous_deriv_radialComparisonFunction hc₂).mul
        (continuous_radialComparisonFunction hc₁) |>.sub
        ((continuous_radialComparisonFunction hc₂).mul
          (continuous_deriv_radialComparisonFunction hc₁))
        ).continuousWithinAt)
      (fun s hs ↦ (hderiv s (interior_subset hs)).mono interior_subset)
      fun s hs ↦ by
        have hs0 : s ∈ Ici (0 : ℝ) := interior_subset hs
        exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (hle s hs0))
          (radialComparisonFunction_nonneg hc₂ (hc₂_nn_aux hc₁_nn hle) hs0))
          (radialComparisonFunction_nonneg hc₁ hc₁_nn hs0)
  have hW0 : W 0 = 0 := by
    have h1 : ψ₁ 0 = 0 := radialComparisonFunction_zero hc₁
    have h2 : ψ₂ 0 = 0 := radialComparisonFunction_zero hc₂
    simp [W, h1, h2]
  rw [← hW0]
  exact hmono self_mem_Ici ht ht

/-- Monotonicity of the ratio `t ↦ ψ_{c₂}(t) / ψ_{c₁}(t)` on `(0, ∞)` when `0 ≤ c₁ ≤ c₂`. -/
theorem monotoneOn_radialComparisonFunction_div :
    MonotoneOn (fun t : ℝ ↦ radialComparisonFunction c₂ t / radialComparisonFunction c₁ t)
      (Ioi 0) := by
  let ψ₁ := radialComparisonFunction c₁
  let ψ₂ := radialComparisonFunction c₂
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun s ↦ ψ₂ s / ψ₁ s)
        ((deriv ψ₂ t * ψ₁ t - ψ₂ t * deriv ψ₁ t) / ψ₁ t ^ 2) (Ioi 0) t := fun t ht ↦
    ((hasDerivAt_radialComparisonFunction hc₂ t).div
      (hasDerivAt_radialComparisonFunction hc₁ t)
      (radialComparisonFunction_pos hc₁ hc₁_nn ht).ne').hasDerivWithinAt
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
    (fun t ht ↦ (hderiv t ht).continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).mono interior_subset)
    fun t ht ↦ div_nonneg
      (radialComparison_wronskian_nonneg hc₁ hc₁_nn hc₂ hle (le_of_lt (interior_subset ht)))
      (sq_nonneg _)

/-- Comparison of radial comparison functions: `ψ_{c₁}(t) ≤ ψ_{c₂}(t)` for `t ≥ 0` when
`0 ≤ c₁ ≤ c₂`. -/
theorem radialComparisonFunction_le_of_le {t : ℝ} (ht : 0 ≤ t) :
    radialComparisonFunction c₁ t ≤ radialComparisonFunction c₂ t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [radialComparisonFunction_zero hc₁, radialComparisonFunction_zero hc₂]
  · have hlim : Tendsto (fun s : ℝ ↦ radialComparisonFunction c₂ s / radialComparisonFunction c₁ s)
        (𝓝[>] 0) (𝓝 1) := by
      have hdiv := (tendsto_radialComparisonFunction_div_self hc₂).div
        (tendsto_radialComparisonFunction_div_self hc₁) one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [Pi.div_apply]
      have hs0 : s ≠ 0 := ne_of_gt hs
      field_simp
    have h1 : 1 ≤ radialComparisonFunction c₂ t / radialComparisonFunction c₁ t :=
      le_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT ht_pos) fun s hs ↦
        monotoneOn_radialComparisonFunction_div hc₁ hc₁_nn hc₂ hle hs.1 ht_pos hs.2.le)
    exact (one_le_div (radialComparisonFunction_pos hc₁ hc₁_nn ht_pos)).mp h1

/-- Comparison of logarithmic derivatives: `φ_{c₁}(t) ≤ φ_{c₂}(t)` for `t > 0` when
`0 ≤ c₁ ≤ c₂`. -/
theorem radialComparisonLogDeriv_le_of_le {t : ℝ} (ht : 0 < t) :
    radialComparisonLogDeriv c₁ t ≤ radialComparisonLogDeriv c₂ t := by
  have hψ₁ : 0 < radialComparisonFunction c₁ t := radialComparisonFunction_pos hc₁ hc₁_nn ht
  have hψ₂ : 0 < radialComparisonFunction c₂ t :=
    radialComparisonFunction_pos hc₂ (hc₂_nn_aux hc₁_nn hle) ht
  have hW := radialComparison_wronskian_nonneg hc₁ hc₁_nn hc₂ hle ht.le
  rw [radialComparisonLogDeriv_def, radialComparisonLogDeriv_def, div_le_div_iff₀ hψ₁ hψ₂]
  linarith

end PotentialComparison

section ConstantPotentials

/-- Evaluation at zero potential: `radialComparisonFunction (fun _ ↦ 0) t = t` for all `t : ℝ`. -/
@[simp]
theorem radialComparisonFunction_zero_fun (t : ℝ) :
    radialComparisonFunction (fun _ ↦ 0) t = t := by
  refine (eq_radialComparisonFunction_of_hasDerivAt (c := fun _ ↦ 0) (φ := id)
    continuousOn_const (contDiff_id (n := 1)) rfl (by simp) (fun s ↦ ?_) t).symm
  have hd : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := deriv_id''
  rw [hd]
  simpa only [zero_mul] using hasDerivAt_const s (1 : ℝ)

/-- Evaluation at positive constant potential `b > 0`:
`radialComparisonFunction (fun _ ↦ b) t = Real.sinh (Real.sqrt b * t) / Real.sqrt b`. -/
theorem radialComparisonFunction_const_pos {b : ℝ} (hb : 0 < b) (t : ℝ) :
    radialComparisonFunction (fun _ ↦ b) t = Real.sinh (Real.sqrt b * t) / Real.sqrt b := by
  let φ : ℝ → ℝ := fun s ↦ Real.sinh (Real.sqrt b * s) / Real.sqrt b
  have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have hφ_d : ∀ s : ℝ, HasDerivAt φ (Real.cosh (Real.sqrt b * s)) s := fun s ↦ by
    have h1 := ((Real.hasDerivAt_sinh (Real.sqrt b * s)).comp s
      ((hasDerivAt_id s).const_mul (Real.sqrt b))).div_const (Real.sqrt b)
    refine h1.congr_deriv ?_
    simp only [mul_one]
    field_simp
  have hderiv_eq : deriv φ = fun s ↦ Real.cosh (Real.sqrt b * s) := funext fun s ↦ (hφ_d s).deriv
  have hφ_c1 : ContDiff ℝ 1 φ :=
    contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hφ_d s).differentiableAt,
      hderiv_eq ▸ Real.continuous_cosh.comp (continuous_const.mul continuous_id)⟩
  refine (eq_radialComparisonFunction_of_hasDerivAt (c := fun _ ↦ b) (φ := φ)
    continuousOn_const hφ_c1 (by simp [φ]) (by simp [hderiv_eq]) (fun s ↦ ?_) t).symm
  rw [hderiv_eq]
  have h2 := (Real.hasDerivAt_cosh (Real.sqrt b * s)).comp s
    ((hasDerivAt_id s).const_mul (Real.sqrt b))
  refine h2.congr_deriv ?_
  dsimp only [φ, Function.comp_apply]
  simp only [mul_one]
  calc Real.sinh (Real.sqrt b * s) * Real.sqrt b
      = (Real.sqrt b * Real.sqrt b) * (Real.sinh (Real.sqrt b * s) / Real.sqrt b) := by
        field_simp
    _ = b * (Real.sinh (Real.sqrt b * s) / Real.sqrt b) := by rw [Real.mul_self_sqrt hb.le]

/-- Evaluation at constant nonpositive curvature `-b` (`b ≥ 0`):
`radialComparisonFunction (fun _ ↦ b) t = modelSine (-b) t`. -/
theorem radialComparisonFunction_const_eq_modelSine {b : ℝ} (hb : 0 ≤ b) (t : ℝ) :
    radialComparisonFunction (fun _ ↦ b) t = modelSine (-b) t := by
  rcases hb.eq_or_lt with rfl | hb_pos
  · simp [radialComparisonFunction_zero_fun]
  · rw [radialComparisonFunction_const_pos hb_pos, modelSine_of_neg (neg_lt_zero.mpr hb_pos),
      neg_neg]

end ConstantPotentials

end ComparisonODE

end PaperLib.Geometry.Riemannian

end
