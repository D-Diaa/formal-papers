/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Pachpatte's Iterated Double-Integral Inequality

This module establishes Pachpatte's iterated linear double-integral Grönwall-type inequality on
compact intervals `[a, b]` and forward rays `[a, ∞)` and `[0, ∞)` unconditionally under standard
Lean axioms, together with sharpness counterexamples isolating monotonicity of the forcing term and
nonnegativity of the integral kernels, as well as concrete exponential saturation and
double-integral evaluation examples:

1. **Positive monotone forcing (`PaperLib.ODE.pachpatte_Icc_of_pos`)**: if `x, p, q, η : ℝ → ℝ`
   are continuous on `[a, b]` with `0 ≤ x, p, q`, `0 < η`, and `η` nondecreasing on `[a, b]`, and
   `x t ≤ η t + ∫ s in a..t, p s * (x s + ∫ σ in a..s, q σ * x σ)` for all `t ∈ [a, b]`, then
   `x t ≤ η t * (1 + ∫ s in a..t, p s * Real.exp (∫ σ in a..s, (p σ + q σ)))` on `[a, b]`.
2. **Nonnegative forcing and unbounded rays (`PaperLib.ODE.pachpatte_Icc`,
   `PaperLib.ODE.pachpatte_Ici`, `PaperLib.ODE.pachpatte_Ici_zero`)**: regularization `η + ε`
   (`ε → 0⁺`) extends the compact-interval inequality to `0 ≤ η`, and interval restriction lifts
   it to `[a, ∞)` and `[0, ∞)`.
3. **Sharpness counterexamples and sanity examples**:
   * `PaperLib.ODE.exists_counterexample_pachpatte_without_monotoneOn`: dropping `MonotoneOn η`
     fails at `t = 1` (`10 > Real.exp 1`).
   * `PaperLib.ODE.exists_counterexample_pachpatte_without_nonneg`: dropping `0 ≤ p` and `0 ≤ q`
     fails at `t = 2` (`1 > (1 + Real.exp (-4)) / 2`).
   * Unnamed examples verify exact saturation for `x t = Real.exp t` with `p ≡ 1, q ≡ 0, η ≡ 1`
     and closed-form double-integral evaluation for `x ≡ 1, p ≡ 1, q ≡ 1, η ≡ 1`.

## Main results

* `PaperLib.ODE.pachpatte_Icc_of_pos`: Pachpatte's inequality on `Icc a b` for strictly positive
  monotone forcing `η`.
* `PaperLib.ODE.pachpatte_Icc`: Pachpatte's inequality on `Icc a b` for nonnegative monotone
  forcing `η`.
* `PaperLib.ODE.pachpatte_Ici`: Pachpatte's inequality on the forward ray `Ici a`.
* `PaperLib.ODE.pachpatte_Ici_zero`: specialization of `PaperLib.ODE.pachpatte_Ici` to
  `Ici (0 : ℝ)`.
* `PaperLib.ODE.exists_counterexample_pachpatte_without_monotoneOn`: sharpness counterexample
  for `MonotoneOn η`.
* `PaperLib.ODE.exists_counterexample_pachpatte_without_nonneg`: sharpness counterexample for
  `0 ≤ p` and `0 ≤ q`.

## References

* B. G. Pachpatte, *A note on Gronwall-Bellman inequality*, J. Math. Anal. Appl. **44** (1973).
* B. G. Pachpatte, *Inequalities for Differential and Integral Equations*, Academic Press, 1998.
* [T. H. Gronwall, *Note on the derivatives with respect to a parameter of the solutions of a
  system of differential equations*][Gronwall_1919] (1919), Annals of Mathematics. Second Series
  20(4), 292-296, doi:10.2307/1967124.
* [J. H. Hubbard and B. H. West, *Differential Equations: A Dynamical Systems
  Approach*][HubbardWest-ode] (1991), Springer, Sec. 4.5, doi:10.1007/978-1-4612-4192-8,
  ISBN 978-1-4612-8693-6.

## Tags

gronwall inequality, pachpatte inequality, volterra integral inequality, differential inequality
-/

public section

namespace PaperLib.ODE

open Filter MeasureTheory Set
open scoped Topology

/-! ### Interval-integral calculus helpers -/

section Helpers

private lemma continuousOn_primitive_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (fun r ↦ ∫ s in a..r, g s) (Icc a b) :=
  uIcc_of_le hab ▸
    intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hab ▸ hg.integrableOn_Icc)

private lemma hasDerivWithinAt_primitive_Ici {g : ℝ → ℝ} {a b r : ℝ}
    (hg : ContinuousOn g (Icc a b)) (hr : r ∈ Ico a b) :
    HasDerivWithinAt (fun u ↦ ∫ s in a..u, g s) (g r) (Ici r) r := by
  have hmem : Icc a b ∈ 𝓝[>] r := Icc_mem_nhdsGT_of_mem hr
  have hsub : uIcc a r ⊆ Icc a b := by
    rw [uIcc_of_le hr.1]
    exact Icc_subset_Icc_right hr.2.le
  exact intervalIntegral.integral_hasDerivWithinAt_right
    (hg.integrableOn_Icc.mono_set hsub).intervalIntegrable
    ((hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r).filter_mono
      (nhdsWithin_le_of_mem hmem))
    ((hg r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin hmem)

private lemma intervalIntegrable_of_continuousOn_Icc {g : ℝ → ℝ} {a b r s : ℝ}
    (hg : ContinuousOn g (Icc a b)) (hr : r ∈ Icc a b) (hs : s ∈ Icc a b) :
    IntervalIntegrable g volume r s :=
  (hg.mono (uIcc_subset_Icc hr hs)).intervalIntegrable

private lemma integral_zero_eq_of_hasDerivAt {F f : ℝ → ℝ} {t : ℝ}
    (hF : ∀ s, HasDerivAt F (f s) s) (hf : Continuous f) :
    ∫ s in (0 : ℝ)..t, f s = F t - F 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF s) (hf.intervalIntegrable 0 t)

end Helpers

/-! ### Pachpatte's integral inequalities -/

section Pachpatte

private lemma pachpatte_unit_Icc {u p q : ℝ → ℝ} {a b : ℝ}
    (hu : ContinuousOn u (Icc a b)) (hu₀ : ∀ t ∈ Icc a b, 0 ≤ u t)
    (hp : ContinuousOn p (Icc a b)) (hp₀ : ∀ t ∈ Icc a b, 0 ≤ p t)
    (hq : ContinuousOn q (Icc a b)) (hq₀ : ∀ t ∈ Icc a b, 0 ≤ q t)
    (hle : ∀ t ∈ Icc a b, u t ≤ 1 + ∫ s in a..t, p s * (u s + ∫ σ in a..s, q σ * u σ)) :
    ∀ t ∈ Icc a b,
      u t ≤ 1 + ∫ s in a..t, p s * Real.exp (∫ σ in a..s, (p σ + q σ)) := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  -- Step 1: Define auxiliary primitives and integrating-factor functions and verify continuity.
  let IQu : ℝ → ℝ := fun r ↦ ∫ σ in a..r, q σ * u σ
  let z : ℝ → ℝ := fun r ↦ 1 + ∫ s in a..r, p s * (u s + IQu s)
  let m : ℝ → ℝ := fun r ↦ z r + IQu r
  let P : ℝ → ℝ := fun r ↦ ∫ σ in a..r, (p σ + q σ)
  let F : ℝ → ℝ := fun r ↦ Real.exp (-P r) * m r
  let G : ℝ → ℝ := fun r ↦ 1 + ∫ s in a..r, p s * Real.exp (P s)
  have hqu_cont : ContinuousOn (fun σ ↦ q σ * u σ) (Icc a b) := hq.mul hu
  have hIQu_cont : ContinuousOn IQu (Icc a b) := continuousOn_primitive_Icc hab hqu_cont
  have hpu_cont : ContinuousOn (fun s ↦ p s * (u s + IQu s)) (Icc a b) :=
    hp.mul (hu.add hIQu_cont)
  have hz_cont : ContinuousOn z (Icc a b) :=
    continuousOn_const.add (continuousOn_primitive_Icc hab hpu_cont)
  have hm_cont : ContinuousOn m (Icc a b) := hz_cont.add hIQu_cont
  have hpq_cont : ContinuousOn (fun σ ↦ p σ + q σ) (Icc a b) := hp.add hq
  have hP_cont : ContinuousOn P (Icc a b) := continuousOn_primitive_Icc hab hpq_cont
  have hF_cont : ContinuousOn F (Icc a b) :=
    (Real.continuous_exp.comp_continuousOn hP_cont.neg).mul hm_cont
  have hpe_cont : ContinuousOn (fun s ↦ p s * Real.exp (P s)) (Icc a b) :=
    hp.mul (Real.continuous_exp.comp_continuousOn hP_cont)
  have hG_cont : ContinuousOn G (Icc a b) :=
    continuousOn_const.add (continuousOn_primitive_Icc hab hpe_cont)
  have hIQu_nonneg : ∀ r ∈ Icc a b, 0 ≤ IQu r := fun r hr ↦
    intervalIntegral.integral_nonneg hr.1 fun σ hσ ↦
      mul_nonneg (hq₀ σ ⟨hσ.1, hσ.2.trans hr.2⟩) (hu₀ σ ⟨hσ.1, hσ.2.trans hr.2⟩)
  -- Step 2: Compute right-hand derivatives and bound the integrating factor `F ≤ 1`.
  have hdz : ∀ r ∈ Ico a b, HasDerivWithinAt z (p r * (u r + IQu r)) (Ici r) r :=
    fun r hr ↦ (hasDerivWithinAt_primitive_Ici hpu_cont hr).const_add 1
  have hdm : ∀ r ∈ Ico a b, HasDerivWithinAt m (p r * (u r + IQu r) + q r * u r) (Ici r) r :=
    fun r hr ↦ (hdz r hr).add (hasDerivWithinAt_primitive_Ici hqu_cont hr)
  have hdF : ∀ r ∈ Ico a b,
      HasDerivWithinAt F
        (Real.exp (-P r) * (p r * (u r + IQu r) + q r * u r - (p r + q r) * m r)) (Ici r) r :=
    fun r hr ↦
      (((hasDerivWithinAt_primitive_Ici hpq_cont hr).neg.exp).mul (hdm r hr)).congr_deriv
        (by simp only [Pi.neg_apply]; ring)
  have hF_le_one : ∀ s ∈ Icc a b, F s ≤ 1 := by
    intro s hs
    refine image_le_of_deriv_right_le_deriv_boundary hF_cont hdF ?_ continuousOn_const
      (fun r _ ↦ hasDerivWithinAt_const r (Ici r) (1 : ℝ)) ?_ hs
    · simp only [F, P, m, z, IQu, intervalIntegral.integral_same, neg_zero, Real.exp_zero,
        add_zero, one_mul, le_rfl]
    · intro r hr
      have hr' : r ∈ Icc a b := Ico_subset_Icc_self hr
      have hur : u r ≤ z r := hle r hr'
      have hIq : 0 ≤ IQu r := hIQu_nonneg r hr'
      have h1 : p r * (u r + IQu r) ≤ p r * m r :=
        mul_le_mul_of_nonneg_left (by dsimp only [m]; linarith) (hp₀ r hr')
      have h2 : q r * u r ≤ q r * m r :=
        mul_le_mul_of_nonneg_left (by dsimp only [m]; linarith) (hq₀ r hr')
      have hdiff : p r * (u r + IQu r) + q r * u r - (p r + q r) * m r ≤ 0 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-P r)).le hdiff
  have hm_le_exp : ∀ s ∈ Icc a b, m s ≤ Real.exp (P s) := fun s hs ↦ by
    have hmul := mul_le_mul_of_nonneg_left (hF_le_one s hs) (Real.exp_pos (P s)).le
    have hlhs : Real.exp (P s) * F s = m s := by
      simp only [F, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    linarith
  -- Step 3: Compare `z` against the explicit exponential bound `G` via right derivatives.
  have hz_le_G : z t ≤ G t := by
    refine image_le_of_deriv_right_le_deriv_boundary hz_cont hdz ?_ hG_cont
      (fun r hr ↦ (hasDerivWithinAt_primitive_Ici hpe_cont hr).const_add 1) ?_ ht
    · simp only [z, G, intervalIntegral.integral_same, add_zero, le_refl]
    · intro r hr
      have hr' : r ∈ Icc a b := Ico_subset_Icc_self hr
      have hle_m : u r + IQu r ≤ m r := by
        dsimp only [m]
        linarith [hle r hr']
      exact mul_le_mul_of_nonneg_left (hle_m.trans (hm_le_exp r hr')) (hp₀ r hr')
  exact (hle t ht).trans hz_le_G

/-- **Pachpatte's integral inequality on `[a, b]` for strictly positive monotone forcing.**
If `x, p, q, η : ℝ → ℝ` are continuous on `[a, b]` with `0 ≤ x`, `0 ≤ p`, `0 ≤ q`, `0 < η`, and
`η` nondecreasing on `[a, b]`, and if for every `t ∈ [a, b]`,
`x t ≤ η t + ∫ s in a..t, p s * (x s + ∫ σ in a..s, q σ * x σ)`, then for every `t ∈ [a, b]`,
`x t ≤ η t * (1 + ∫ s in a..t, p s * Real.exp (∫ σ in a..s, (p σ + q σ)))`. -/
theorem pachpatte_Icc_of_pos {x p q η : ℝ → ℝ} {a b : ℝ}
    (hx : ContinuousOn x (Icc a b)) (hx₀ : ∀ t ∈ Icc a b, 0 ≤ x t)
    (hp : ContinuousOn p (Icc a b)) (hp₀ : ∀ t ∈ Icc a b, 0 ≤ p t)
    (hq : ContinuousOn q (Icc a b)) (hq₀ : ∀ t ∈ Icc a b, 0 ≤ q t)
    (hη : ContinuousOn η (Icc a b)) (hη₀ : ∀ t ∈ Icc a b, 0 < η t)
    (hηm : MonotoneOn η (Icc a b))
    (hle : ∀ t ∈ Icc a b, x t ≤ η t + ∫ s in a..t, p s * (x s + ∫ σ in a..s, q σ * x σ)) :
    ∀ t ∈ Icc a b,
      x t ≤ η t * (1 + ∫ s in a..t, p s * Real.exp (∫ σ in a..s, (p σ + q σ))) := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  -- Step 1: Normalize `u := x / η` and verify continuity and nonnegativity of the integrands.
  let u : ℝ → ℝ := fun s ↦ x s / η s
  have hu_cont : ContinuousOn u (Icc a b) := hx.div hη fun s hs ↦ (hη₀ s hs).ne'
  have hu₀ : ∀ s ∈ Icc a b, 0 ≤ u s := fun s hs ↦ div_nonneg (hx₀ s hs) (hη₀ s hs).le
  have hqx_cont : ContinuousOn (fun σ ↦ q σ * x σ) (Icc a b) := hq.mul hx
  have hqu_cont : ContinuousOn (fun σ ↦ q σ * u σ) (Icc a b) := hq.mul hu_cont
  have hIQx_cont : ContinuousOn (fun s ↦ ∫ σ in a..s, q σ * x σ) (Icc a b) :=
    continuousOn_primitive_Icc hab hqx_cont
  have hIQu_cont : ContinuousOn (fun s ↦ ∫ σ in a..s, q σ * u σ) (Icc a b) :=
    continuousOn_primitive_Icc hab hqu_cont
  have hpx_cont : ContinuousOn (fun s ↦ p s * (x s + ∫ σ in a..s, q σ * x σ)) (Icc a b) :=
    hp.mul (hx.add hIQx_cont)
  have hpu_cont : ContinuousOn (fun s ↦ p s * (u s + ∫ σ in a..s, q σ * u σ)) (Icc a b) :=
    hp.mul (hu_cont.add hIQu_cont)
  -- Step 2: Divide the hypothesis by `η r > 0` and propagate `η⁻¹` monotonicity into the integrals.
  have hule : ∀ r ∈ Icc a b,
      u r ≤ 1 + ∫ s in a..r, p s * (u s + ∫ σ in a..s, q σ * u σ) := by
    intro r hr
    have ha_ab : a ∈ Icc a b := left_mem_Icc.mpr hab
    have hηr : 0 < η r := hη₀ r hr
    have hdiv : u r ≤ 1 + (η r)⁻¹ * ∫ s in a..r, p s * (x s + ∫ σ in a..s, q σ * x σ) := by
      have h1 : x r / η r ≤ (η r + ∫ s in a..r, p s * (x s + ∫ σ in a..s, q σ * x σ)) / η r :=
        div_le_div_of_nonneg_right (hle r hr) hηr.le
      rw [add_div, div_self hηr.ne', div_eq_inv_mul] at h1
      simpa [u, div_eq_inv_mul] using h1
    rw [← intervalIntegral.integral_const_mul] at hdiv
    have hint_le :
        (∫ s in a..r, (η r)⁻¹ * (p s * (x s + ∫ σ in a..s, q σ * x σ))) ≤
          ∫ s in a..r, p s * (u s + ∫ σ in a..s, q σ * u σ) := by
      refine intervalIntegral.integral_mono_on hr.1
        ((intervalIntegrable_of_continuousOn_Icc hpx_cont ha_ab hr).const_mul (η r)⁻¹)
        (intervalIntegrable_of_continuousOn_Icc hpu_cont ha_ab hr) fun s hs ↦ ?_
      have hs_ab : s ∈ Icc a b := ⟨hs.1, hs.2.trans hr.2⟩
      have hηs : 0 < η s := hη₀ s hs_ab
      have hinv_sr : (η r)⁻¹ ≤ (η s)⁻¹ := inv_anti₀ hηs (hηm hs_ab hr hs.2)
      have hIQx_nn : 0 ≤ ∫ σ in a..s, q σ * x σ :=
        intervalIntegral.integral_nonneg hs.1 fun σ hσ ↦
          mul_nonneg (hq₀ σ ⟨hσ.1, hσ.2.trans hs_ab.2⟩) (hx₀ σ ⟨hσ.1, hσ.2.trans hs_ab.2⟩)
      have hstep1 :
          (η r)⁻¹ * (p s * (x s + ∫ σ in a..s, q σ * x σ)) ≤
            p s * (u s + (η s)⁻¹ * ∫ σ in a..s, q σ * x σ) := by
        have hmul : (η r)⁻¹ * (x s + ∫ σ in a..s, q σ * x σ) ≤
            (η s)⁻¹ * (x s + ∫ σ in a..s, q σ * x σ) :=
          mul_le_mul_of_nonneg_right hinv_sr (add_nonneg (hx₀ s hs_ab) hIQx_nn)
        calc (η r)⁻¹ * (p s * (x s + ∫ σ in a..s, q σ * x σ))
            = p s * ((η r)⁻¹ * (x s + ∫ σ in a..s, q σ * x σ)) := by ring
          _ ≤ p s * ((η s)⁻¹ * (x s + ∫ σ in a..s, q σ * x σ)) :=
              mul_le_mul_of_nonneg_left hmul (hp₀ s hs_ab)
          _ = p s * (u s + (η s)⁻¹ * ∫ σ in a..s, q σ * x σ) := by
              simp only [u, div_eq_inv_mul]; ring
      have hstep2 : (η s)⁻¹ * (∫ σ in a..s, q σ * x σ) ≤ ∫ σ in a..s, q σ * u σ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hs.1
          ((intervalIntegrable_of_continuousOn_Icc hqx_cont ha_ab hs_ab).const_mul (η s)⁻¹)
          (intervalIntegrable_of_continuousOn_Icc hqu_cont ha_ab hs_ab) fun σ hσ ↦ ?_
        have hσ_ab : σ ∈ Icc a b := ⟨hσ.1, hσ.2.trans hs_ab.2⟩
        have hinv_σs : (η s)⁻¹ ≤ (η σ)⁻¹ := inv_anti₀ (hη₀ σ hσ_ab) (hηm hσ_ab hs_ab hσ.2)
        have hmul := mul_le_mul_of_nonneg_right hinv_σs
          (mul_nonneg (hq₀ σ hσ_ab) (hx₀ σ hσ_ab))
        calc (η s)⁻¹ * (q σ * x σ) ≤ (η σ)⁻¹ * (q σ * x σ) := hmul
          _ = q σ * u σ := by simp only [u, div_eq_inv_mul]; ring
      exact hstep1.trans
        (mul_le_mul_of_nonneg_left (add_le_add_right hstep2 (u s)) (hp₀ s hs_ab))
    linarith
  -- Step 3: Apply the unit-forcing bound `pachpatte_unit_Icc` and multiply back by `η t > 0`.
  have hu_bound := pachpatte_unit_Icc hu_cont hu₀ hp hp₀ hq hq₀ hule t ht
  rw [show u t = x t / η t from rfl, div_le_iff₀ (hη₀ t ht)] at hu_bound
  linarith [mul_comm (1 + ∫ s in a..t, p s * Real.exp (∫ σ in a..s, (p σ + q σ))) (η t)]

/-- **Pachpatte's integral inequality on `[a, b]` for nonnegative monotone forcing.**
Extends `PaperLib.ODE.pachpatte_Icc_of_pos` from `0 < η` to `0 ≤ η` on `[a, b]` by applying the
positive bound to `η + ε` and passing to the limit `ε → 0⁺`. -/
theorem pachpatte_Icc {x p q η : ℝ → ℝ} {a b : ℝ}
    (hx : ContinuousOn x (Icc a b)) (hx₀ : ∀ t ∈ Icc a b, 0 ≤ x t)
    (hp : ContinuousOn p (Icc a b)) (hp₀ : ∀ t ∈ Icc a b, 0 ≤ p t)
    (hq : ContinuousOn q (Icc a b)) (hq₀ : ∀ t ∈ Icc a b, 0 ≤ q t)
    (hη : ContinuousOn η (Icc a b)) (hη₀ : ∀ t ∈ Icc a b, 0 ≤ η t)
    (hηm : MonotoneOn η (Icc a b))
    (hle : ∀ t ∈ Icc a b, x t ≤ η t + ∫ s in a..t, p s * (x s + ∫ σ in a..s, q σ * x σ)) :
    ∀ t ∈ Icc a b,
      x t ≤ η t * (1 + ∫ s in a..t, p s * Real.exp (∫ σ in a..s, (p σ + q σ))) := by
  intro t ht
  let C : ℝ := 1 + ∫ s in a..t, p s * Real.exp (∫ σ in a..s, (p σ + q σ))
  have hlim : Tendsto (fun ε : ℝ ↦ (η t + ε) * C) (𝓝[>] 0) (𝓝 (η t * C)) := by
    have hcont : Continuous (fun ε : ℝ ↦ (η t + ε) * C) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact pachpatte_Icc_of_pos (η := fun s ↦ η s + ε) hx hx₀ hp hp₀ hq hq₀
    (hη.add continuousOn_const)
    (fun s hs ↦ add_pos_of_nonneg_of_pos (hη₀ s hs) hε)
    (fun r hr s hs hrs ↦ add_le_add_left (hηm hr hs hrs) ε)
    (fun s hs ↦ by linarith [hle s hs]) t ht

/-- **Pachpatte's integral inequality on a forward ray `[a, ∞)`.**
If `x, p, q, η : ℝ → ℝ` are continuous on `[a, ∞)` with `0 ≤ x`, `0 ≤ p`, `0 ≤ q`, `0 ≤ η`, and
`η` nondecreasing on `[a, ∞)`, and `x t ≤ η t + ∫ s in a..t, p s * (x s + ∫ σ in a..s, q σ * x σ)`
for all `t ∈ [a, ∞)`, then
`x t ≤ η t * (1 + ∫ s in a..t, p s * Real.exp (∫ σ in a..s, (p σ + q σ)))` on `[a, ∞)`. -/
theorem pachpatte_Ici {x p q η : ℝ → ℝ} {a : ℝ}
    (hx : ContinuousOn x (Ici a)) (hx₀ : ∀ t ∈ Ici a, 0 ≤ x t)
    (hp : ContinuousOn p (Ici a)) (hp₀ : ∀ t ∈ Ici a, 0 ≤ p t)
    (hq : ContinuousOn q (Ici a)) (hq₀ : ∀ t ∈ Ici a, 0 ≤ q t)
    (hη : ContinuousOn η (Ici a)) (hη₀ : ∀ t ∈ Ici a, 0 ≤ η t)
    (hηm : MonotoneOn η (Ici a))
    (hle : ∀ t ∈ Ici a, x t ≤ η t + ∫ s in a..t, p s * (x s + ∫ σ in a..s, q σ * x σ)) :
    ∀ t ∈ Ici a,
      x t ≤ η t * (1 + ∫ s in a..t, p s * Real.exp (∫ σ in a..s, (p σ + q σ))) := by
  intro t ht
  exact pachpatte_Icc (a := a) (b := t)
    (hx.mono Icc_subset_Ici_self) (fun s hs ↦ hx₀ s hs.1)
    (hp.mono Icc_subset_Ici_self) (fun s hs ↦ hp₀ s hs.1)
    (hq.mono Icc_subset_Ici_self) (fun s hs ↦ hq₀ s hs.1)
    (hη.mono Icc_subset_Ici_self) (fun s hs ↦ hη₀ s hs.1)
    (hηm.mono Icc_subset_Ici_self)
    (fun s hs ↦ hle s hs.1) t ⟨ht, le_rfl⟩

/-- **Pachpatte's integral inequality on `[0, ∞)`.**
Specialization of `PaperLib.ODE.pachpatte_Ici` to basepoint `a = 0`. -/
theorem pachpatte_Ici_zero {x p q η : ℝ → ℝ}
    (hx : ContinuousOn x (Ici 0)) (hx₀ : ∀ t ∈ Ici (0 : ℝ), 0 ≤ x t)
    (hp : ContinuousOn p (Ici 0)) (hp₀ : ∀ t ∈ Ici (0 : ℝ), 0 ≤ p t)
    (hq : ContinuousOn q (Ici 0)) (hq₀ : ∀ t ∈ Ici (0 : ℝ), 0 ≤ q t)
    (hη : ContinuousOn η (Ici 0)) (hη₀ : ∀ t ∈ Ici (0 : ℝ), 0 ≤ η t)
    (hηm : MonotoneOn η (Ici 0))
    (hle : ∀ t ∈ Ici (0 : ℝ),
      x t ≤ η t + ∫ s in (0 : ℝ)..t, p s * (x s + ∫ σ in (0 : ℝ)..s, q σ * x σ)) :
    ∀ t ∈ Ici (0 : ℝ),
      x t ≤ η t * (1 + ∫ s in (0 : ℝ)..t, p s * Real.exp (∫ σ in (0 : ℝ)..s, (p σ + q σ))) :=
  pachpatte_Ici hx hx₀ hp hp₀ hq hq₀ hη hη₀ hηm hle

end Pachpatte

/-! ### Hypothesis sharpness counterexamples -/

section Sharpness

/-- **Sharpness counterexample: `MonotoneOn η` cannot be omitted.**
On `[0, 1]`, taking `x ≡ 10`, `η t = 10 - 9 * t`, `p ≡ 1`, and `q ≡ 0` satisfies continuity,
nonnegativity of `x, p, q`, strict positivity `0 < η`, and the integral inequality on `[0, 1]`,
yet `η 1 * (1 + ∫ s in (0 : ℝ)..1, p s * Real.exp (∫ σ in (0 : ℝ)..s, (p σ + q σ))) = Real.exp 1`
while `x 1 = 10 > Real.exp 1`. -/
theorem exists_counterexample_pachpatte_without_monotoneOn :
    ∃ x p q η : ℝ → ℝ,
      ContinuousOn x (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ x t) ∧
      ContinuousOn p (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t) ∧
      ContinuousOn q (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ q t) ∧
      ContinuousOn η (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 < η t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        x t ≤ η t + ∫ s in (0 : ℝ)..t, p s * (x s + ∫ σ in (0 : ℝ)..s, q σ * x σ)) ∧
      η 1 * (1 + ∫ s in (0 : ℝ)..1, p s * Real.exp (∫ σ in (0 : ℝ)..s, (p σ + q σ))) =
        Real.exp 1 ∧
      x 1 = 10 ∧
      η 1 * (1 + ∫ s in (0 : ℝ)..1, p s * Real.exp (∫ σ in (0 : ℝ)..s, (p σ + q σ))) < x 1 := by
  let x : ℝ → ℝ := fun _ ↦ 10
  let p : ℝ → ℝ := fun _ ↦ 1
  let q : ℝ → ℝ := fun _ ↦ 0
  let η : ℝ → ℝ := fun t ↦ 10 - 9 * t
  refine ⟨x, p, q, η, continuousOn_const, fun _ _ ↦ by norm_num,
    continuousOn_const, fun _ _ ↦ zero_le_one,
    continuousOn_const, fun _ _ ↦ le_rfl,
    Continuous.continuousOn (by fun_prop), fun t ht ↦ by dsimp only [η]; linarith [ht.2],
    ?_, ?_, rfl, ?_⟩
  · intro t ht
    simp only [x, p, q, η, zero_mul, intervalIntegral.integral_zero, add_zero, one_mul,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    linarith [ht.1]
  · simp only [p, q, η, add_zero, one_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      mul_one, integral_exp, Real.exp_zero]
    ring
  · simp only [p, q, η, add_zero, one_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      mul_one, integral_exp, Real.exp_zero, x]
    linarith [Real.exp_one_lt_d9]

/-- **Sharpness counterexample: nonnegativity of `p` and `q` cannot be omitted.**
On `[0, 2]`, taking `x t = 1 - t + t ^ 2 / 2`, `η ≡ 1`, `p ≡ -1`, and `q ≡ -1` satisfies
continuity, `0 ≤ x`, `0 < η`, `MonotoneOn η`, and the integral inequality on `[0, 2]`, yet at
`t = 2` Pachpatte's bound evaluates to `(1 + Real.exp (-4)) / 2 < 1 = x 2`. -/
theorem exists_counterexample_pachpatte_without_nonneg :
    ∃ x p q η : ℝ → ℝ,
      ContinuousOn x (Icc 0 2) ∧ (∀ t ∈ Icc (0 : ℝ) 2, 0 ≤ x t) ∧
      ContinuousOn p (Icc 0 2) ∧ ContinuousOn q (Icc 0 2) ∧
      ContinuousOn η (Icc 0 2) ∧ (∀ t ∈ Icc (0 : ℝ) 2, 0 < η t) ∧ MonotoneOn η (Icc 0 2) ∧
      (∀ t ∈ Icc (0 : ℝ) 2,
        x t ≤ η t + ∫ s in (0 : ℝ)..t, p s * (x s + ∫ σ in (0 : ℝ)..s, q σ * x σ)) ∧
      η 2 * (1 + ∫ s in (0 : ℝ)..2, p s * Real.exp (∫ σ in (0 : ℝ)..s, (p σ + q σ))) =
        (1 + Real.exp (-4)) / 2 ∧
      x 2 = 1 ∧
      η 2 * (1 + ∫ s in (0 : ℝ)..2, p s * Real.exp (∫ σ in (0 : ℝ)..s, (p σ + q σ))) < x 2 := by
  let x : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2
  let p : ℝ → ℝ := fun _ ↦ -1
  let q : ℝ → ℝ := fun _ ↦ -1
  let η : ℝ → ℝ := fun _ ↦ 1
  -- Step 1: Evaluate Pachpatte's upper bound at `t = 2`.
  have hrhs_eval :
      η 2 * (1 + ∫ s in (0 : ℝ)..2, p s * Real.exp (∫ σ in (0 : ℝ)..s, (p σ + q σ))) =
        (1 + Real.exp (-4)) / 2 := by
    simp only [p, q, η, one_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hderiv : ∀ s : ℝ,
        HasDerivAt (fun r : ℝ ↦ Real.exp (-2 * r) / 2) (-1 * Real.exp (s * (-1 + -1))) s :=
      fun s ↦ by
        have hd : HasDerivAt (fun r : ℝ ↦ -2 * r) (-2) s := by
          simpa using (hasDerivAt_id s).const_mul (-2)
        exact ((hd.exp).div_const 2).congr_deriv (by ring_nf)
    rw [integral_zero_eq_of_hasDerivAt hderiv (by fun_prop)]
    norm_num
    ring
  refine ⟨x, p, q, η, Continuous.continuousOn (by fun_prop), ?_,
    continuousOn_const, continuousOn_const, continuousOn_const, fun _ _ ↦ zero_lt_one,
    monotoneOn_const, ?_, hrhs_eval, by dsimp only [x]; norm_num, ?_⟩
  · -- Step 2: Check `0 ≤ x t` via `1 - t + t^2 / 2 = (t - 1)^2 / 2 + 1 / 2`.
    intro t _
    dsimp only [x]
    nlinarith [sq_nonneg (t - 1)]
  · -- Step 3: Evaluate the iterated integral on `[0, 2]` and check `x t ≤ RHS`.
    intro t ht
    have hinner : ∀ s : ℝ, ∫ σ in (0 : ℝ)..s, q σ * x σ = -s + s ^ 2 / 2 - s ^ 3 / 6 := by
      intro s
      have hd : ∀ σ : ℝ,
          HasDerivAt (fun r : ℝ ↦ -r + r ^ 2 / 2 - r ^ 3 / 6) (q σ * x σ) σ := fun σ ↦ by
        dsimp only [q, x]
        exact (((hasDerivAt_id σ).neg.add ((hasDerivAt_pow 2 σ).div_const 2)).sub
          ((hasDerivAt_pow 3 σ).div_const 6)).congr_deriv (by ring)
      rw [integral_zero_eq_of_hasDerivAt hd (by fun_prop)]
      ring
    have houter : ∫ s in (0 : ℝ)..t, p s * (x s + ∫ σ in (0 : ℝ)..s, q σ * x σ) =
        -t + t ^ 2 - t ^ 3 / 3 + t ^ 4 / 24 := by
      have hcongr : (∫ s in (0 : ℝ)..t, p s * (x s + ∫ σ in (0 : ℝ)..s, q σ * x σ)) =
          ∫ s in (0 : ℝ)..t, p s * (x s + (-s + s ^ 2 / 2 - s ^ 3 / 6)) :=
        intervalIntegral.integral_congr fun s _ ↦ by rw [hinner s]
      have hd : ∀ s : ℝ,
          HasDerivAt (fun r : ℝ ↦ -r + r ^ 2 - r ^ 3 / 3 + r ^ 4 / 24)
            (p s * (x s + (-s + s ^ 2 / 2 - s ^ 3 / 6))) s := fun s ↦ by
        dsimp only [p, x]
        exact ((((hasDerivAt_id s).neg.add (hasDerivAt_pow 2 s)).sub
          ((hasDerivAt_pow 3 s).div_const 3)).add
          ((hasDerivAt_pow 4 s).div_const 24)).congr_deriv (by ring)
      rw [hcongr, integral_zero_eq_of_hasDerivAt hd (by fun_prop)]
      ring
    rw [houter]
    dsimp only [x, η]
    have hfac :
        (1 + (-t + t ^ 2 - t ^ 3 / 3 + t ^ 4 / 24)) - (1 - t + t ^ 2 / 2) =
          t ^ 2 * (2 - t) * (6 - t) / 24 := by ring
    have hnonneg : 0 ≤ t ^ 2 * (2 - t) * (6 - t) / 24 := by
      have h2 : 0 ≤ 2 - t := sub_nonneg.mpr ht.2
      have h6 : 0 ≤ 6 - t := by linarith [ht.2]
      positivity
    linarith
  · rw [hrhs_eval]
    dsimp only [x]
    have hexp : Real.exp (-4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith

end Sharpness

/-! ### Exact saturation and double-integral examples -/

section Examples

-- Exact-equality saturation example for `PaperLib.ODE.pachpatte_Ici_zero`:
-- with `a = 0`, `p ≡ 1`, `q ≡ 0`, `η ≡ 1`, and `x t = Real.exp t`, both the integral forcing and
-- Pachpatte's upper bound match `x t` identically on `[0, ∞)`.
example :
    let x : ℝ → ℝ := Real.exp
    let p : ℝ → ℝ := fun _ ↦ 1
    let q : ℝ → ℝ := fun _ ↦ 0
    let η : ℝ → ℝ := fun _ ↦ 1
    ContinuousOn x (Ici 0) ∧ (∀ t ∈ Ici (0 : ℝ), 0 ≤ x t) ∧
    ContinuousOn p (Ici 0) ∧ (∀ t ∈ Ici (0 : ℝ), 0 ≤ p t) ∧
    ContinuousOn q (Ici 0) ∧ (∀ t ∈ Ici (0 : ℝ), 0 ≤ q t) ∧
    ContinuousOn η (Ici 0) ∧ (∀ t ∈ Ici (0 : ℝ), 0 ≤ η t) ∧ MonotoneOn η (Ici 0) ∧
    ∀ t ∈ Ici (0 : ℝ),
      x t = η t + ∫ s in (0 : ℝ)..t, p s * (x s + ∫ σ in (0 : ℝ)..s, q σ * x σ) ∧
      x t = η t * (1 + ∫ s in (0 : ℝ)..t, p s * Real.exp (∫ σ in (0 : ℝ)..s, (p σ + q σ))) := by
  intro x p q η
  refine ⟨Real.continuous_exp.continuousOn, fun t _ ↦ (Real.exp_pos t).le,
    continuousOn_const, fun _ _ ↦ zero_le_one,
    continuousOn_const, fun _ _ ↦ le_rfl,
    continuousOn_const, fun _ _ ↦ zero_le_one, monotoneOn_const, fun t _ ↦ ?_⟩
  simp only [x, p, q, η, zero_mul, intervalIntegral.integral_zero, add_zero, one_mul,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, integral_exp, Real.exp_zero]
  exact ⟨by ring, by ring⟩

-- Nontrivial double-integral evaluation example on `[0, ∞)`:
-- with `a = 0`, `x ≡ 1`, `p ≡ 1`, `q ≡ 1`, and `η ≡ 1`, the double-integral forcing evaluates to
-- `1 + t + t ^ 2 / 2` and Pachpatte's upper bound evaluates to `(1 + Real.exp (2 * t)) / 2 ≥ 1`.
example :
    let x : ℝ → ℝ := fun _ ↦ 1
    let p : ℝ → ℝ := fun _ ↦ 1
    let q : ℝ → ℝ := fun _ ↦ 1
    let η : ℝ → ℝ := fun _ ↦ 1
    ContinuousOn x (Ici 0) ∧ (∀ t ∈ Ici (0 : ℝ), 0 ≤ x t) ∧
    ContinuousOn p (Ici 0) ∧ (∀ t ∈ Ici (0 : ℝ), 0 ≤ p t) ∧
    ContinuousOn q (Ici 0) ∧ (∀ t ∈ Ici (0 : ℝ), 0 ≤ q t) ∧
    ContinuousOn η (Ici 0) ∧ (∀ t ∈ Ici (0 : ℝ), 0 ≤ η t) ∧ MonotoneOn η (Ici 0) ∧
    (∀ t ∈ Ici (0 : ℝ),
      η t + ∫ s in (0 : ℝ)..t, p s * (x s + ∫ σ in (0 : ℝ)..s, q σ * x σ) =
        1 + t + t ^ 2 / 2 ∧
      x t ≤ η t + ∫ s in (0 : ℝ)..t, p s * (x s + ∫ σ in (0 : ℝ)..s, q σ * x σ)) ∧
    ∀ t ∈ Ici (0 : ℝ),
      η t * (1 + ∫ s in (0 : ℝ)..t, p s * Real.exp (∫ σ in (0 : ℝ)..s, (p σ + q σ))) =
        (1 + Real.exp (2 * t)) / 2 ∧
      x t ≤ η t * (1 + ∫ s in (0 : ℝ)..t, p s * Real.exp (∫ σ in (0 : ℝ)..s, (p σ + q σ))) := by
  intro x p q η
  have h1 : ∀ t ∈ Ici (0 : ℝ),
      η t + ∫ s in (0 : ℝ)..t, p s * (x s + ∫ σ in (0 : ℝ)..s, q σ * x σ) =
        1 + t + t ^ 2 / 2 := by
    intro t _
    simp only [x, p, q, η, mul_one, one_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hderiv : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ r + r ^ 2 / 2) (1 + s) s :=
      fun s ↦ ((hasDerivAt_id s).add ((hasDerivAt_pow 2 s).div_const 2)).congr_deriv (by ring)
    rw [integral_zero_eq_of_hasDerivAt hderiv (by fun_prop)]
    ring
  have h2 : ∀ t ∈ Ici (0 : ℝ),
      η t * (1 + ∫ s in (0 : ℝ)..t, p s * Real.exp (∫ σ in (0 : ℝ)..s, (p σ + q σ))) =
        (1 + Real.exp (2 * t)) / 2 := by
    intro t _
    simp only [p, q, η, one_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hderiv : ∀ s : ℝ,
        HasDerivAt (fun r : ℝ ↦ Real.exp (2 * r) / 2) (Real.exp (2 * s)) s := fun s ↦ by
      have hd : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 s := by
        simpa using (hasDerivAt_id s).const_mul 2
      exact ((hd.exp).div_const 2).congr_deriv (by ring)
    have hcongr : (∫ s in (0 : ℝ)..t, Real.exp (s * (1 + 1))) =
        ∫ s in (0 : ℝ)..t, Real.exp (2 * s) :=
      intervalIntegral.integral_congr fun s _ ↦ by ring_nf
    rw [hcongr, integral_zero_eq_of_hasDerivAt hderiv (by fun_prop)]
    simp only [mul_zero, Real.exp_zero]
    ring
  have hle_hyp : ∀ t ∈ Ici (0 : ℝ),
      x t ≤ η t + ∫ s in (0 : ℝ)..t, p s * (x s + ∫ σ in (0 : ℝ)..s, q σ * x σ) := by
    intro t ht
    have ht₀ : 0 ≤ t := ht
    rw [h1 t ht]
    dsimp only [x]
    have hsq : 0 ≤ t ^ 2 / 2 := by positivity
    linarith
  have hbound := pachpatte_Ici_zero continuousOn_const (fun _ _ ↦ zero_le_one)
    continuousOn_const (fun _ _ ↦ zero_le_one) continuousOn_const (fun _ _ ↦ zero_le_one)
    continuousOn_const (fun _ _ ↦ zero_le_one) monotoneOn_const hle_hyp
  exact ⟨continuousOn_const, fun _ _ ↦ zero_le_one,
    continuousOn_const, fun _ _ ↦ zero_le_one,
    continuousOn_const, fun _ _ ↦ zero_le_one,
    continuousOn_const, fun _ _ ↦ zero_le_one, monotoneOn_const,
    fun t ht ↦ ⟨h1 t ht, hle_hyp t ht⟩,
    fun t ht ↦ ⟨h2 t ht, hbound t ht⟩⟩

end Examples

end PaperLib.ODE
