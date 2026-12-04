/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Temam's Uniform Grönwall Lemma and Exponential-Damping Integral Decay

This module develops scalar differential-integral comparison estimates on compact intervals and
forward rays `[t₀, ∞)`, together with exact saturation and sharpness witnesses:

1. **Exponential-damping variation-of-constants and sliding-window decay**: pointwise
   integrating-factor bound
   `y b ≤ Real.exp (-α * (b - s)) * y s + ∫ τ in s..b, Real.exp (-α * (b - τ)) * h τ`
   for `y' + α * y ≤ h`, endpoint decay
   `y (t + r) ≤ Real.exp (-α * r) * y t + ∫ τ in t..(t + r), h τ`, and half-window and full-window
   averaged decay inequalities on `[t, t + r]`.
2. **Temam's Uniform Grönwall Lemma**: single-window (`[t, t + r]`) and forward-ray (`Ici t₀`)
   estimates `y (t + r) ≤ (a₃ / r + a₂) * Real.exp a₁` under uniform sliding-window integral bounds
   `∫ g ≤ a₁`, `∫ h ≤ a₂`, `∫ y ≤ a₃` (R. Temam, *Infinite-Dimensional Dynamical Systems in
   Mechanics and Physics*, 2nd ed., 1997, Chapter III, Lemma 1.1), automatic nonnegativity of
   `a₁, a₂, a₃`, and the constant-coefficient specialization.
3. **Exact saturation and sharpness witnesses**: constant-trajectory saturation of uniform Grönwall,
   exponential-trajectory saturation of damping decay, and an exponential counterexample showing
   unboundedness of `y(t + 1)` when the local integral bound on `y` is omitted.

## Main declarations

* `ODE.le_mul_exp_neg_sub_add_integral_of_hasDerivAt_add_mul`: integrating-factor bound.
* `ODE.le_exp_neg_mul_integral_add_of_hasDerivAt`: endpoint exponential decay on `[t, t + r]`.
* `ODE.le_two_mul_exp_neg_half_div_mul_integral_add_of_hasDerivAt_add_mul`: half-window averaged
  exponential decay on `[t, t + r]`.
* `ODE.le_inv_mul_integral_add_of_hasDerivAt_add_mul`: sliding-window averaged decay.
* `ODE.uniform_gronwall_on_Icc_of_hasDerivAt`: single-window uniform Grönwall bound on `[t, t + r]`.
* `ODE.uniform_gronwall_of_hasDerivAt`: Temam's uniform Grönwall inequality on `[t₀, ∞)`.
* `ODE.uniform_gronwall_constants_nonneg`: nonnegativity of the integral upper bounds.
* `ODE.uniform_gronwall_of_hasDerivAt_const`: constant-coefficient uniform Grönwall bound.
* `ODE.uniformGronwall_const_saturation`, `ODE.exp_damping_decay_saturation`,
  `ODE.exists_counterexample_uniformGronwall_without_integral_bound`: saturation & sharpness
  witnesses.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace ODE

/-! ### Local interval-integral helpers -/

section Helpers

private lemma continuousOn_primitive_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) : ContinuousOn (fun u ↦ ∫ τ in a..u, g τ) (Icc a b) :=
  uIcc_of_le hab ▸
    intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hab ▸ hg.integrableOn_Icc)

private lemma hasDerivAt_primitive_Ioo {g : ℝ → ℝ} {a b u : ℝ}
    (hg : ContinuousOn g (Icc a b)) (hu : u ∈ Ioo a b) :
    HasDerivAt (fun r ↦ ∫ τ in a..r, g τ) (g u) u :=
  intervalIntegral.integral_hasDerivAt_right
    ((hg.mono (uIcc_subset_Icc (left_mem_Icc.mpr (hu.1.le.trans hu.2.le))
      (Ioo_subset_Icc_self hu))).intervalIntegrable)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg.mono Ioo_subset_Icc_self) u hu)
    ((hg.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hu.1 hu.2))

private lemma integral_nonneg_of_continuousOn {g : ℝ → ℝ} {a b s t : ℝ}
    (hg₀ : ∀ u ∈ Icc a b, 0 ≤ g u) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    0 ≤ ∫ u in s..t, g u :=
  intervalIntegral.integral_nonneg hst fun u hu ↦ hg₀ u ⟨hs.trans hu.1, hu.2.trans ht⟩

private lemma integral_sub_le_integral_of_continuousOn {g : ℝ → ℝ} {a b s : ℝ}
    (hg : ContinuousOn g (Icc a b)) (hg₀ : ∀ u ∈ Icc a b, 0 ≤ g u) (hs : s ∈ Icc a b) :
    ∫ τ in s..b, g τ ≤ ∫ τ in a..b, g τ := by
  have h1 : IntervalIntegrable g volume a s :=
    (hg.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
  have h2 : IntervalIntegrable g volume s b :=
    (hg.mono (Icc_subset_Icc_left hs.1)).intervalIntegrable_of_Icc hs.2
  have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hnn : 0 ≤ ∫ τ in a..s, g τ := integral_nonneg_of_continuousOn hg₀ le_rfl hs.1 hs.2
  linarith

private lemma integral_left_sub_le_integral_of_continuousOn {g : ℝ → ℝ} {a b s : ℝ}
    (hg : ContinuousOn g (Icc a b)) (hg₀ : ∀ u ∈ Icc a b, 0 ≤ g u) (hs : s ∈ Icc a b) :
    ∫ τ in a..s, g τ ≤ ∫ τ in a..b, g τ := by
  have h1 : IntervalIntegrable g volume a s :=
    (hg.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
  have h2 : IntervalIntegrable g volume s b :=
    (hg.mono (Icc_subset_Icc_left hs.1)).intervalIntegrable_of_Icc hs.2
  have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hnn : 0 ≤ ∫ τ in s..b, g τ := integral_nonneg_of_continuousOn hg₀ hs.1 hs.2 le_rfl
  linarith

end Helpers

/-! ### Exponential-damping differential-integral decay estimates -/

section ExpDampingDecay

/-- **Integrating-factor variation-of-constants bound for `y' + α * y ≤ h`.**
For `s ≤ b`, arbitrary damping rate `α : ℝ`, and continuous functions `y, h : ℝ → ℝ` on `[s, b]`
such that `y` has derivative `y' u` on `(s, b)` with `y' u + α * y u ≤ h u`, the terminal value
satisfies `y b ≤ Real.exp (-α * (b - s)) * y s + ∫ τ in s..b, Real.exp (-α * (b - τ)) * h τ`. -/
theorem le_mul_exp_neg_sub_add_integral_of_hasDerivAt_add_mul
    {s b α : ℝ} {y y' h : ℝ → ℝ}
    (hsb : s ≤ b)
    (hy : ContinuousOn y (Icc s b))
    (hh : ContinuousOn h (Icc s b))
    (hy_deriv : ∀ u ∈ Ioo s b, HasDerivAt y (y' u) u)
    (hineq : ∀ u ∈ Ioo s b, y' u + α * y u ≤ h u) :
    y b ≤ Real.exp (-α * (b - s)) * y s +
      ∫ τ in s..b, Real.exp (-α * (b - τ)) * h τ := by
  let e : ℝ → ℝ := fun u ↦ Real.exp (α * u)
  let g : ℝ → ℝ := fun τ ↦ e τ * h τ
  have he_cont : Continuous e := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hg_cont : ContinuousOn g (Icc s b) := he_cont.continuousOn.mul hh
  let F : ℝ → ℝ := fun u ↦ y u * e u - ∫ τ in s..u, g τ
  have hF_cont : ContinuousOn F (Icc s b) :=
    (hy.mul he_cont.continuousOn).sub (continuousOn_primitive_Icc hsb hg_cont)
  have hF_deriv : ∀ u ∈ Ioo s b, HasDerivAt F ((y' u + α * y u - h u) * e u) u := by
    intro u hu
    have he_d : HasDerivAt e (α * e u) u := by
      simpa [e, mul_comm] using ((hasDerivAt_id u).const_mul α).exp
    have hprod : HasDerivAt (fun r ↦ y r * e r) ((y' u + α * y u) * e u) u := by
      convert (hy_deriv u hu).mul he_d using 1
      ring
    have hint_d : HasDerivAt (fun r ↦ ∫ τ in s..r, g τ) (g u) u :=
      hasDerivAt_primitive_Ioo hg_cont hu
    convert hprod.sub hint_d using 1
    dsimp only [g]
    ring
  have hF_anti : AntitoneOn F (Icc s b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s b) hF_cont
      (fun u hu ↦
        (hF_deriv u (by simpa [interior_Icc] using hu)).hasDerivWithinAt)
      (fun u hu ↦ ?_)
    have hu' : u ∈ Ioo s b := by simpa [interior_Icc] using hu
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hineq u hu')) (Real.exp_pos _).le
  have hFb : F b ≤ F s := hF_anti (left_mem_Icc.mpr hsb) (right_mem_Icc.mpr hsb) hsb
  have hFs : F s = y s * e s := by simp [F]
  rw [hFs] at hFb
  have hmul : (y b * e b - ∫ τ in s..b, g τ) * Real.exp (-α * b) ≤
      (y s * e s) * Real.exp (-α * b) :=
    mul_le_mul_of_nonneg_right hFb (Real.exp_pos _).le
  have h_lhs : (y b * e b - ∫ τ in s..b, g τ) * Real.exp (-α * b) =
      y b - ∫ τ in s..b, Real.exp (-α * (b - τ)) * h τ := by
    have heb : e b * Real.exp (-α * b) = 1 := by
      dsimp only [e]
      rw [← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    rw [sub_mul, mul_assoc, heb, mul_one, mul_comm (∫ τ in s..b, g τ),
      ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    dsimp only [g, e]
    rw [← mul_assoc, ← Real.exp_add]
    congr 1
    ring_nf
  have h_rhs : (y s * e s) * Real.exp (-α * b) = Real.exp (-α * (b - s)) * y s := by
    dsimp only [e]
    rw [mul_assoc, ← Real.exp_add, mul_comm (y s)]
    congr 2
    ring
  linarith

/-- **Endpoint exponential decay inequality on `[t, t + r]`.**
If `0 ≤ r`, `0 ≤ α`, `y, h : ℝ → ℝ` are continuous on `[t, t + r]` with `0 ≤ h` on `[t, t + r]`,
and `y` has derivative `y' u` on `(t, t + r)` satisfying `y' u + α * y u ≤ h u`, then
`y (t + r) ≤ Real.exp (-α * r) * y t + ∫ τ in t..(t + r), h τ`. -/
theorem le_exp_neg_mul_integral_add_of_hasDerivAt
    {t r α : ℝ} {y y' h : ℝ → ℝ}
    (hr : 0 ≤ r) (hα : 0 ≤ α)
    (hy : ContinuousOn y (Icc t (t + r)))
    (hh : ContinuousOn h (Icc t (t + r)))
    (hh₀ : ∀ τ ∈ Icc t (t + r), 0 ≤ h τ)
    (hy_deriv : ∀ u ∈ Ioo t (t + r), HasDerivAt y (y' u) u)
    (hineq : ∀ u ∈ Ioo t (t + r), y' u + α * y u ≤ h u) :
    y (t + r) ≤ Real.exp (-α * r) * y t + ∫ τ in t..(t + r), h τ := by
  have htr : t ≤ t + r := le_add_of_nonneg_right hr
  have hbase := le_mul_exp_neg_sub_add_integral_of_hasDerivAt_add_mul htr hy hh hy_deriv hineq
  have hsub : t + r - t = r := add_sub_cancel_left t r
  rw [hsub] at hbase
  have hexp_cont : Continuous (fun τ ↦ Real.exp (-α * (t + r - τ))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hint_le : ∫ τ in t..(t + r), Real.exp (-α * (t + r - τ)) * h τ ≤
      ∫ τ in t..(t + r), h τ := by
    refine intervalIntegral.integral_mono_on htr
      (hexp_cont.continuousOn.mul hh |>.intervalIntegrable_of_Icc htr)
      (hh.intervalIntegrable_of_Icc htr) fun τ hτ ↦ ?_
    have hexp_le : Real.exp (-α * (t + r - τ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [hτ.2]
    exact mul_le_of_le_one_left (hh₀ τ hτ) hexp_le
  linarith

/-- **Half-interval averaged exponential-damping decay estimate on `[t, t + r]`.**
For `0 < r`, `0 ≤ α`, and continuous nonnegative functions `y, h : ℝ → ℝ` on `[t, t + r]` with
`y' u + α * y u ≤ h u` on `(t, t + r)`, averaging the variation-of-constants estimate over
`s ∈ [t, t + r / 2]` yields
`y (t + r) ≤ (2 * Real.exp (-α * r / 2) / r) * (∫ s in t..(t + r), y s) +
  ∫ τ in t..(t + r), h τ`. -/
theorem le_two_mul_exp_neg_half_div_mul_integral_add_of_hasDerivAt_add_mul
    {t r α : ℝ} {y y' h : ℝ → ℝ}
    (hr : 0 < r) (hα : 0 ≤ α)
    (hy : ContinuousOn y (Icc t (t + r)))
    (hy₀ : ∀ s ∈ Icc t (t + r), 0 ≤ y s)
    (hh : ContinuousOn h (Icc t (t + r)))
    (hh₀ : ∀ τ ∈ Icc t (t + r), 0 ≤ h τ)
    (hy_deriv : ∀ u ∈ Ioo t (t + r), HasDerivAt y (y' u) u)
    (hineq : ∀ u ∈ Ioo t (t + r), y' u + α * y u ≤ h u) :
    y (t + r) ≤ (2 * Real.exp (-α * r / 2) / r) * (∫ s in t..(t + r), y s) +
      ∫ τ in t..(t + r), h τ := by
  have hhalf : t ≤ t + r / 2 := by linarith
  have hhalf_le : t + r / 2 ≤ t + r := by linarith
  have hpt : ∀ s ∈ Icc t (t + r / 2),
      y (t + r) ≤ Real.exp (-α * r / 2) * y s + ∫ τ in t..(t + r), h τ := by
    intro s hs
    have hs_icc : s ∈ Icc t (t + r) := ⟨hs.1, hs.2.trans hhalf_le⟩
    have hsb : s ≤ t + r := hs_icc.2
    have hbase := le_mul_exp_neg_sub_add_integral_of_hasDerivAt_add_mul hsb
      (hy.mono (Icc_subset_Icc_left hs.1))
      (hh.mono (Icc_subset_Icc_left hs.1))
      (fun u hu ↦ hy_deriv u ⟨hs.1.trans_lt hu.1, hu.2⟩)
      (fun u hu ↦ hineq u ⟨hs.1.trans_lt hu.1, hu.2⟩)
    have hexp_le : Real.exp (-α * (t + r - s)) ≤ Real.exp (-α * r / 2) := by
      rw [Real.exp_le_exp]
      nlinarith [hs.2]
    have hy_term : Real.exp (-α * (t + r - s)) * y s ≤ Real.exp (-α * r / 2) * y s :=
      mul_le_mul_of_nonneg_right hexp_le (hy₀ s hs_icc)
    have hexp_cont : Continuous (fun τ ↦ Real.exp (-α * (t + r - τ))) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
    have hh_sub_le : ∫ τ in s..(t + r), Real.exp (-α * (t + r - τ)) * h τ ≤
        ∫ τ in s..(t + r), h τ := by
      refine intervalIntegral.integral_mono_on hsb
        (hexp_cont.continuousOn.mul (hh.mono (Icc_subset_Icc_left hs.1))
          |>.intervalIntegrable_of_Icc hsb)
        ((hh.mono (Icc_subset_Icc_left hs.1)).intervalIntegrable_of_Icc hsb) fun τ hτ ↦ ?_
      have h1 : Real.exp (-α * (t + r - τ)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith [hτ.2]
      exact mul_le_of_le_one_left (hh₀ τ ⟨hs.1.trans hτ.1, hτ.2⟩) h1
    have hh_tot_le : ∫ τ in s..(t + r), h τ ≤ ∫ τ in t..(t + r), h τ :=
      integral_sub_le_integral_of_continuousOn hh hh₀ hs_icc
    linarith
  have hint_mono :
      ∫ _ in t..(t + r / 2), y (t + r) ≤
        ∫ s in t..(t + r / 2), (Real.exp (-α * r / 2) * y s + ∫ τ in t..(t + r), h τ) := by
    refine intervalIntegral.integral_mono_on hhalf intervalIntegrable_const
      ((continuousOn_const.mul (hy.mono (Icc_subset_Icc_right hhalf_le))).add
        continuousOn_const |>.intervalIntegrable_of_Icc hhalf) hpt
  have hlhs_eval : ∫ _ in t..(t + r / 2), y (t + r) = (r / 2) * y (t + r) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hrhs_eval :
      ∫ s in t..(t + r / 2), (Real.exp (-α * r / 2) * y s + ∫ τ in t..(t + r), h τ) =
        Real.exp (-α * r / 2) * (∫ s in t..(t + r / 2), y s) +
          (r / 2) * ∫ τ in t..(t + r), h τ := by
    rw [intervalIntegral.integral_add
      (f := fun s ↦ Real.exp (-α * r / 2) * y s)
      (g := fun _ ↦ ∫ τ in t..(t + r), h τ)
      ((continuousOn_const.mul (hy.mono (Icc_subset_Icc_right hhalf_le))).intervalIntegrable_of_Icc
        hhalf)
      intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hy_half_le : ∫ s in t..(t + r / 2), y s ≤ ∫ s in t..(t + r), y s :=
    integral_left_sub_le_integral_of_continuousOn hy hy₀ ⟨hhalf, hhalf_le⟩
  set Iy : ℝ := ∫ s in t..(t + r), y s
  set Ih : ℝ := ∫ τ in t..(t + r), h τ
  have hcomb : (r / 2) * y (t + r) ≤ Real.exp (-α * r / 2) * Iy + (r / 2) * Ih := by
    have hmul := mul_le_mul_of_nonneg_left hy_half_le (Real.exp_pos (-α * r / 2)).le
    linarith
  have hr2 : 0 < r / 2 := half_pos hr
  rw [← le_div_iff₀' hr2] at hcomb
  calc y (t + r) ≤ (Real.exp (-α * r / 2) * Iy + (r / 2) * Ih) / (r / 2) := hcomb
    _ = (2 * Real.exp (-α * r / 2) / r) * Iy + Ih := by
      field_simp [hr.ne']

end ExpDampingDecay

/-! ### Temam's Uniform Grönwall Lemma -/

section UniformGronwall

private lemma uniformGronwall_pointwise
    {t r : ℝ} {y y' g h : ℝ → ℝ}
    (hy : ContinuousOn y (Icc t (t + r)))
    (hg : ContinuousOn g (Icc t (t + r)))
    (hg₀ : ∀ u ∈ Icc t (t + r), 0 ≤ g u)
    (hh : ContinuousOn h (Icc t (t + r)))
    (hh₀ : ∀ u ∈ Icc t (t + r), 0 ≤ h u)
    (hy_deriv : ∀ u ∈ Ioo t (t + r), HasDerivAt y (y' u) u)
    (hineq : ∀ u ∈ Ioo t (t + r), y' u ≤ g u * y u + h u)
    {s : ℝ} (hs : s ∈ Icc t (t + r)) :
    y (t + r) * Real.exp (- ∫ τ in s..(t + r), g τ) ≤ y s + ∫ τ in s..(t + r), h τ := by
  have hsb : s ≤ t + r := hs.2
  let G : ℝ → ℝ := fun u ↦ ∫ τ in s..u, g τ
  let E : ℝ → ℝ := fun u ↦ Real.exp (-G u)
  let F : ℝ → ℝ := fun u ↦ y u * E u - ∫ τ in s..u, h τ
  have hg_sub : ContinuousOn g (Icc s (t + r)) := hg.mono (Icc_subset_Icc_left hs.1)
  have hh_sub : ContinuousOn h (Icc s (t + r)) := hh.mono (Icc_subset_Icc_left hs.1)
  have hy_sub : ContinuousOn y (Icc s (t + r)) := hy.mono (Icc_subset_Icc_left hs.1)
  have hG_cont : ContinuousOn G (Icc s (t + r)) := continuousOn_primitive_Icc hsb hg_sub
  have hE_cont : ContinuousOn E (Icc s (t + r)) :=
    Real.continuous_exp.comp_continuousOn hG_cont.neg
  have hF_cont : ContinuousOn F (Icc s (t + r)) :=
    (hy_sub.mul hE_cont).sub (continuousOn_primitive_Icc hsb hh_sub)
  have hF_deriv : ∀ u ∈ Ioo s (t + r),
      HasDerivAt F ((y' u - g u * y u) * E u - h u) u := by
    intro u hu
    have hu_ioo : u ∈ Ioo t (t + r) := ⟨hs.1.trans_lt hu.1, hu.2⟩
    have hG_d : HasDerivAt G (g u) u := hasDerivAt_primitive_Ioo hg_sub hu
    have hE_d : HasDerivAt E (-g u * E u) u := by
      simpa [E, mul_comm] using hG_d.neg.exp
    have hprod : HasDerivAt (fun r' ↦ y r' * E r') ((y' u - g u * y u) * E u) u := by
      convert (hy_deriv u hu_ioo).mul hE_d using 1
      ring
    have hh_d : HasDerivAt (fun r' ↦ ∫ τ in s..r', h τ) (h u) u :=
      hasDerivAt_primitive_Ioo hh_sub hu
    exact hprod.sub hh_d
  have hF_anti : AntitoneOn F (Icc s (t + r)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s (t + r)) hF_cont
      (fun u hu ↦
        (hF_deriv u (by simpa [interior_Icc] using hu)).hasDerivWithinAt)
      (fun u hu ↦ ?_)
    have hu' : u ∈ Ioo s (t + r) := by simpa [interior_Icc] using hu
    have hu_ioo : u ∈ Ioo t (t + r) := ⟨hs.1.trans_lt hu'.1, hu'.2⟩
    have hu_icc : u ∈ Icc t (t + r) := ⟨hu_ioo.1.le, hu_ioo.2.le⟩
    have hG_nn : 0 ≤ G u :=
      integral_nonneg_of_continuousOn hg₀ hs.1 hu'.1.le hu'.2.le
    have hE_le_one : E u ≤ 1 := by
      dsimp only [E]
      rw [Real.exp_le_one_iff]
      linarith
    have h1 : (y' u - g u * y u) * E u ≤ h u * E u :=
      mul_le_mul_of_nonneg_right (by linarith [hineq u hu_ioo]) (Real.exp_pos _).le
    have h2 : h u * E u ≤ h u := mul_le_of_le_one_right (hh₀ u hu_icc) hE_le_one
    linarith
  have hFb : F (t + r) ≤ F s :=
    hF_anti (left_mem_Icc.mpr hsb) (right_mem_Icc.mpr hsb) hsb
  have hFs : F s = y s := by simp [F, E, G]
  rw [hFs] at hFb
  dsimp only [F, E, G] at hFb
  linarith

/-- **Single-window Uniform Grönwall inequality on `[t, t + r]`.**
Let `0 < r`, and let `y, y', g, h : ℝ → ℝ` be continuous on `[t, t + r]` with `0 ≤ y`, `0 ≤ g`,
`0 ≤ h` on `[t, t + r]`, `HasDerivAt y (y' s) s` and `y' s ≤ g s * y s + h s` for `s ∈ (t, t + r)`.
If `∫ s in t..(t + r), g s ≤ a₁`, `∫ s in t..(t + r), h s ≤ a₂`, and `∫ s in t..(t + r), y s ≤ a₃`,
then `y (t + r) ≤ (a₃ / r + a₂) * Real.exp a₁`. -/
theorem uniform_gronwall_on_Icc_of_hasDerivAt
    {t r a₁ a₂ a₃ : ℝ} {y y' g h : ℝ → ℝ}
    (hr : 0 < r)
    (hy : ContinuousOn y (Icc t (t + r)))
    (hy₀ : ∀ s ∈ Icc t (t + r), 0 ≤ y s)
    (hg : ContinuousOn g (Icc t (t + r)))
    (hg₀ : ∀ s ∈ Icc t (t + r), 0 ≤ g s)
    (hh : ContinuousOn h (Icc t (t + r)))
    (hh₀ : ∀ s ∈ Icc t (t + r), 0 ≤ h s)
    (hy_deriv : ∀ s ∈ Ioo t (t + r), HasDerivAt y (y' s) s)
    (hineq : ∀ s ∈ Ioo t (t + r), y' s ≤ g s * y s + h s)
    (hga : ∫ s in t..(t + r), g s ≤ a₁)
    (hha : ∫ s in t..(t + r), h s ≤ a₂)
    (hya : ∫ s in t..(t + r), y s ≤ a₃) :
    y (t + r) ≤ (a₃ / r + a₂) * Real.exp a₁ := by
  have htr : t ≤ t + r := by linarith
  have hpt : ∀ s ∈ Icc t (t + r), y (t + r) * Real.exp (-a₁) ≤ y s + a₂ := by
    intro s hs
    have hbase := uniformGronwall_pointwise hy hg hg₀ hh hh₀ hy_deriv hineq hs
    have hg_le : ∫ τ in s..(t + r), g τ ≤ a₁ :=
      (integral_sub_le_integral_of_continuousOn hg hg₀ hs).trans hga
    have hh_le : ∫ τ in s..(t + r), h τ ≤ a₂ :=
      (integral_sub_le_integral_of_continuousOn hh hh₀ hs).trans hha
    have hexp_le : Real.exp (-a₁) ≤ Real.exp (- ∫ τ in s..(t + r), g τ) := by
      rw [Real.exp_le_exp]
      linarith
    have hy_mul : y (t + r) * Real.exp (-a₁) ≤
        y (t + r) * Real.exp (- ∫ τ in s..(t + r), g τ) :=
      mul_le_mul_of_nonneg_left hexp_le (hy₀ (t + r) (right_mem_Icc.mpr htr))
    linarith
  have hint_mono :
      ∫ _ in t..(t + r), y (t + r) * Real.exp (-a₁) ≤
        ∫ s in t..(t + r), (y s + a₂) :=
    intervalIntegral.integral_mono_on htr intervalIntegrable_const
      ((hy.add continuousOn_const).intervalIntegrable_of_Icc htr) hpt
  have hlhs_eval : ∫ _ in t..(t + r), y (t + r) * Real.exp (-a₁) =
      r * (y (t + r) * Real.exp (-a₁)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hrhs_eval : ∫ s in t..(t + r), (y s + a₂) = (∫ s in t..(t + r), y s) + r * a₂ := by
    rw [intervalIntegral.integral_add (hy.intervalIntegrable_of_Icc htr) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hcomb : r * (y (t + r) * Real.exp (-a₁)) ≤ a₃ + r * a₂ := by linarith
  rw [← le_div_iff₀' hr] at hcomb
  have hdiv_eq : (a₃ + r * a₂) / r = a₃ / r + a₂ := by
    field_simp [hr.ne']
  rw [hdiv_eq] at hcomb
  have hmul_exp : y (t + r) * Real.exp (-a₁) * Real.exp a₁ ≤ (a₃ / r + a₂) * Real.exp a₁ :=
    mul_le_mul_of_nonneg_right hcomb (Real.exp_pos _).le
  have hexp_cancel : y (t + r) * Real.exp (-a₁) * Real.exp a₁ = y (t + r) := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rwa [hexp_cancel] at hmul_exp

/-- **Averaged integral decay inequality on `[t, t + r]`.**
For `0 < r`, `0 ≤ α`, and continuous nonnegative functions `y, h : ℝ → ℝ` on `[t, t + r]` with
`y' u + α * y u ≤ h u` on `(t, t + r)`, one has
`y (t + r) ≤ r⁻¹ * (∫ s in t..(t + r), y s) + ∫ τ in t..(t + r), h τ`. -/
theorem le_inv_mul_integral_add_of_hasDerivAt_add_mul
    {t r α : ℝ} {y y' h : ℝ → ℝ}
    (hr : 0 < r) (hα : 0 ≤ α)
    (hy : ContinuousOn y (Icc t (t + r)))
    (hy₀ : ∀ s ∈ Icc t (t + r), 0 ≤ y s)
    (hh : ContinuousOn h (Icc t (t + r)))
    (hh₀ : ∀ τ ∈ Icc t (t + r), 0 ≤ h τ)
    (hy_deriv : ∀ u ∈ Ioo t (t + r), HasDerivAt y (y' u) u)
    (hineq : ∀ u ∈ Ioo t (t + r), y' u + α * y u ≤ h u) :
    y (t + r) ≤ r⁻¹ * (∫ s in t..(t + r), y s) + ∫ τ in t..(t + r), h τ := by
  have hug := uniform_gronwall_on_Icc_of_hasDerivAt hr hy hy₀ continuousOn_const
    (fun _ _ ↦ le_rfl) hh hh₀ hy_deriv
    (fun u hu ↦ by
      have hu_icc : u ∈ Icc t (t + r) := Ioo_subset_Icc_self hu
      have hαy : 0 ≤ α * y u := mul_nonneg hα (hy₀ u hu_icc)
      linarith [hineq u hu])
    (a₁ := 0) (a₂ := ∫ τ in t..(t + r), h τ) (a₃ := ∫ s in t..(t + r), y s)
    (by simp) le_rfl le_rfl
  simpa [Real.exp_zero, div_eq_inv_mul] using hug

/-- **Temam's Uniform Grönwall Lemma.**
Let `t₀ r a₁ a₂ a₃ : ℝ` with `0 < r`, and let `y, y', g, h : ℝ → ℝ` be continuous on `[t₀, ∞)`
with `0 ≤ y s`, `0 ≤ g s`, `0 ≤ h s` for all `s ≥ t₀`, `HasDerivAt y (y' s) s` and
`y' s ≤ g s * y s + h s` for all `s > t₀`. If for every `t ≥ t₀`,
`∫ s in t..(t + r), g s ≤ a₁`, `∫ s in t..(t + r), h s ≤ a₂`, and `∫ s in t..(t + r), y s ≤ a₃`,
then `y (t + r) ≤ (a₃ / r + a₂) * Real.exp a₁` for every `t ≥ t₀` (R. Temam,
*Infinite-Dimensional Dynamical Systems in Mechanics and Physics*, 2nd ed., 1997,
Chapter III, Lemma 1.1). -/
theorem uniform_gronwall_of_hasDerivAt
    {t₀ r a₁ a₂ a₃ : ℝ} {y y' g h : ℝ → ℝ}
    (hr : 0 < r)
    (hy : ContinuousOn y (Ici t₀))
    (hy₀ : ∀ s ∈ Ici t₀, 0 ≤ y s)
    (hg : ContinuousOn g (Ici t₀))
    (hg₀ : ∀ s ∈ Ici t₀, 0 ≤ g s)
    (hh : ContinuousOn h (Ici t₀))
    (hh₀ : ∀ s ∈ Ici t₀, 0 ≤ h s)
    (hy_deriv : ∀ s ∈ Ioi t₀, HasDerivAt y (y' s) s)
    (hineq : ∀ s ∈ Ioi t₀, y' s ≤ g s * y s + h s)
    (hga : ∀ t ∈ Ici t₀, ∫ s in t..(t + r), g s ≤ a₁)
    (hha : ∀ t ∈ Ici t₀, ∫ s in t..(t + r), h s ≤ a₂)
    (hya : ∀ t ∈ Ici t₀, ∫ s in t..(t + r), y s ≤ a₃) :
    ∀ t ∈ Ici t₀, y (t + r) ≤ (a₃ / r + a₂) * Real.exp a₁ := by
  intro t ht
  have hsub_icc : Icc t (t + r) ⊆ Ici t₀ := fun s hs ↦ ht.trans hs.1
  have hsub_ioo : Ioo t (t + r) ⊆ Ioi t₀ := fun s hs ↦ lt_of_le_of_lt ht hs.1
  exact uniform_gronwall_on_Icc_of_hasDerivAt hr
    (hy.mono hsub_icc) (fun s hs ↦ hy₀ s (hsub_icc hs))
    (hg.mono hsub_icc) (fun s hs ↦ hg₀ s (hsub_icc hs))
    (hh.mono hsub_icc) (fun s hs ↦ hh₀ s (hsub_icc hs))
    (fun s hs ↦ hy_deriv s (hsub_ioo hs))
    (fun s hs ↦ hineq s (hsub_ioo hs))
    (hga t ht) (hha t ht) (hya t ht)

/-- **Automatic nonnegativity of the uniform integral bounds.**
Under the continuity, nonnegativity, and uniform window integral hypotheses of
`ODE.uniform_gronwall_of_hasDerivAt` (`0 < r`), the upper bounds `a₁, a₂, a₃` automatically
satisfy `0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃`. -/
theorem uniform_gronwall_constants_nonneg
    {t₀ r a₁ a₂ a₃ : ℝ} {y g h : ℝ → ℝ}
    (hr : 0 < r)
    (hy₀ : ∀ s ∈ Ici t₀, 0 ≤ y s)
    (hg₀ : ∀ s ∈ Ici t₀, 0 ≤ g s)
    (hh₀ : ∀ s ∈ Ici t₀, 0 ≤ h s)
    (hga : ∀ t ∈ Ici t₀, ∫ s in t..(t + r), g s ≤ a₁)
    (hha : ∀ t ∈ Ici t₀, ∫ s in t..(t + r), h s ≤ a₂)
    (hya : ∀ t ∈ Ici t₀, ∫ s in t..(t + r), y s ≤ a₃) :
    0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ := by
  have ht₀ : t₀ ∈ Ici t₀ := self_mem_Ici
  have htr : t₀ ≤ t₀ + r := by linarith
  have hsub : Icc t₀ (t₀ + r) ⊆ Ici t₀ := fun _ hs ↦ hs.1
  refine ⟨?_, ?_, ?_⟩
  · exact (integral_nonneg_of_continuousOn (fun s hs ↦ hg₀ s (hsub hs)) le_rfl htr le_rfl).trans
      (hga t₀ ht₀)
  · exact (integral_nonneg_of_continuousOn (fun s hs ↦ hh₀ s (hsub hs)) le_rfl htr le_rfl).trans
      (hha t₀ ht₀)
  · exact (integral_nonneg_of_continuousOn (fun s hs ↦ hy₀ s (hsub hs)) le_rfl htr le_rfl).trans
      (hya t₀ ht₀)

/-- **Constant-coefficient specialization of Temam's Uniform Grönwall Lemma.**
When `g ≡ G₀ ≥ 0` and `h ≡ H₀ ≥ 0` are constant on `[t₀, ∞)`, any continuous nonnegative
function `y` with `y' s ≤ G₀ * y s + H₀` on `(t₀, ∞)` and `∫ s in t..(t + r), y s ≤ a₃` for
all `t ≥ t₀` satisfies `y (t + r) ≤ (a₃ / r + H₀ * r) * Real.exp (G₀ * r)` for all `t ≥ t₀`. -/
theorem uniform_gronwall_of_hasDerivAt_const
    {t₀ r G₀ H₀ a₃ : ℝ} {y y' : ℝ → ℝ}
    (hr : 0 < r) (hG₀ : 0 ≤ G₀) (hH₀ : 0 ≤ H₀)
    (hy : ContinuousOn y (Ici t₀))
    (hy₀ : ∀ s ∈ Ici t₀, 0 ≤ y s)
    (hy_deriv : ∀ s ∈ Ioi t₀, HasDerivAt y (y' s) s)
    (hineq : ∀ s ∈ Ioi t₀, y' s ≤ G₀ * y s + H₀)
    (hya : ∀ t ∈ Ici t₀, ∫ s in t..(t + r), y s ≤ a₃) :
    ∀ t ∈ Ici t₀, y (t + r) ≤ (a₃ / r + H₀ * r) * Real.exp (G₀ * r) := by
  refine uniform_gronwall_of_hasDerivAt hr hy hy₀
    continuousOn_const (fun _ _ ↦ hG₀)
    continuousOn_const (fun _ _ ↦ hH₀)
    hy_deriv hineq
    (fun t _ ↦ ?_) (fun t _ ↦ ?_) hya
  · rw [intervalIntegral.integral_const, smul_eq_mul]
    nlinarith
  · rw [intervalIntegral.integral_const, smul_eq_mul]
    nlinarith

end UniformGronwall

/-! ### Exact saturation and sharpness witnesses -/

section SharpnessWitnesses

/-- **Exact constant-trajectory saturation of Temam's Uniform Grönwall Lemma.**
For any `t₀ : ℝ`, `0 < r`, and `0 ≤ c`, the constant trajectory `y(s) = c` with `y'(s) = 0`,
`g(s) = 0`, `h(s) = 0`, and window bounds `a₁ = 0`, `a₂ = 0`, `a₃ = c * r` satisfies every
hypothesis of `ODE.uniform_gronwall_of_hasDerivAt` and saturates the bound with exact equality
`y (t + r) = (a₃ / r + a₂) * Real.exp a₁` for every `t ∈ Ici t₀`. -/
theorem uniformGronwall_const_saturation {t₀ r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    let y : ℝ → ℝ := fun _ ↦ c
    let y' : ℝ → ℝ := fun _ ↦ 0
    let g : ℝ → ℝ := fun _ ↦ 0
    let h : ℝ → ℝ := fun _ ↦ 0
    let a₁ : ℝ := 0
    let a₂ : ℝ := 0
    let a₃ : ℝ := c * r
    ContinuousOn y (Ici t₀) ∧ (∀ s ∈ Ici t₀, 0 ≤ y s) ∧
      ContinuousOn g (Ici t₀) ∧ (∀ s ∈ Ici t₀, 0 ≤ g s) ∧
      ContinuousOn h (Ici t₀) ∧ (∀ s ∈ Ici t₀, 0 ≤ h s) ∧
      (∀ s ∈ Ioi t₀, HasDerivAt y (y' s) s) ∧
      (∀ s ∈ Ioi t₀, y' s ≤ g s * y s + h s) ∧
      (∀ t ∈ Ici t₀, ∫ s in t..(t + r), g s ≤ a₁) ∧
      (∀ t ∈ Ici t₀, ∫ s in t..(t + r), h s ≤ a₂) ∧
      (∀ t ∈ Ici t₀, ∫ s in t..(t + r), y s ≤ a₃) ∧
      (∀ t ∈ Ici t₀, y (t + r) = (a₃ / r + a₂) * Real.exp a₁) := by
  intro y y' g h a₁ a₂ a₃
  refine ⟨continuousOn_const, fun _ _ ↦ hc,
    continuousOn_const, fun _ _ ↦ le_rfl,
    continuousOn_const, fun _ _ ↦ le_rfl,
    fun s _ ↦ hasDerivAt_const s c,
    fun _ _ ↦ by simp [y', g, h],
    fun _ _ ↦ by simp [g, a₁],
    fun _ _ ↦ by simp [h, a₂],
    fun t _ ↦ ?_,
    fun t _ ↦ ?_⟩
  · rw [intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [y, a₃]
    nlinarith
  · dsimp only [y, a₁, a₂, a₃]
    rw [Real.exp_zero, mul_one, add_zero, mul_div_cancel_right₀ c hr.ne']

/-- **Exact saturation of the exponential-damping endpoint decay bound.**
For `0 ≤ r`, `0 ≤ α`, and `c : ℝ`, the exponential solution `y(s) = c * Real.exp (-α * (s - t))`
with `h(s) = 0` saturates `ODE.le_exp_neg_mul_integral_add_of_hasDerivAt` with exact equality
`y (t + r) = Real.exp (-α * r) * y t + ∫ τ in t..(t + r), h τ`. -/
theorem exp_damping_decay_saturation {t r α c : ℝ} :
    let y : ℝ → ℝ := fun s ↦ c * Real.exp (-α * (s - t))
    let y' : ℝ → ℝ := fun s ↦ -α * c * Real.exp (-α * (s - t))
    let h : ℝ → ℝ := fun _ ↦ 0
    ContinuousOn y (Icc t (t + r)) ∧
      ContinuousOn h (Icc t (t + r)) ∧
      (∀ τ ∈ Icc t (t + r), 0 ≤ h τ) ∧
      (∀ u ∈ Ioo t (t + r), HasDerivAt y (y' u) u) ∧
      (∀ u ∈ Ioo t (t + r), y' u + α * y u ≤ h u) ∧
      y (t + r) = Real.exp (-α * r) * y t + ∫ τ in t..(t + r), h τ := by
  intro y y' h
  have hy_cont : Continuous y :=
    continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
  refine ⟨hy_cont.continuousOn, continuousOn_const, fun _ _ ↦ le_rfl,
    fun u _ ↦ ?_, fun u _ ↦ ?_, ?_⟩
  · have hd : HasDerivAt (fun s : ℝ ↦ -α * (s - t)) (-α) u := by
      simpa using ((hasDerivAt_id u).sub_const t).const_mul (-α)
    convert hd.exp.const_mul c using 1
    dsimp only [y']
    ring
  · dsimp only [y, y', h]
    linarith [show -α * c * Real.exp (-α * (u - t)) + α * (c * Real.exp (-α * (u - t))) = 0 by ring]
  · simp [y, h]
    ring

/-- **Sharpness counterexample omitting the local integral bound on `y`.**
On `[0, ∞)` with window `r = 1`, the growing exponential `y(s) = Real.exp s` with `g(s) = 1`
and `h(s) = 0` satisfies all continuity, nonnegativity, differential (`y' s ≤ g s * y s + h s`),
and uniform coefficient integral bounds (`∫ s in t..(t + 1), g s ≤ 1`,
`∫ s in t..(t + 1), h s ≤ 0`), yet `y (t + 1)` admits no uniform upper bound on `[0, ∞)`. -/
theorem exists_counterexample_uniformGronwall_without_integral_bound :
    ∃ (y y' g h : ℝ → ℝ) (a₁ a₂ : ℝ),
      ContinuousOn y (Ici (0 : ℝ)) ∧ (∀ s ∈ Ici (0 : ℝ), 0 ≤ y s) ∧
      ContinuousOn g (Ici (0 : ℝ)) ∧ (∀ s ∈ Ici (0 : ℝ), 0 ≤ g s) ∧
      ContinuousOn h (Ici (0 : ℝ)) ∧ (∀ s ∈ Ici (0 : ℝ), 0 ≤ h s) ∧
      (∀ s ∈ Ioi (0 : ℝ), HasDerivAt y (y' s) s) ∧
      (∀ s ∈ Ioi (0 : ℝ), y' s ≤ g s * y s + h s) ∧
      (∀ t ∈ Ici (0 : ℝ), ∫ s in t..(t + 1), g s ≤ a₁) ∧
      (∀ t ∈ Ici (0 : ℝ), ∫ s in t..(t + 1), h s ≤ a₂) ∧
      ∀ C : ℝ, ∃ t ∈ Ici (0 : ℝ), C < y (t + 1) := by
  refine ⟨Real.exp, Real.exp, fun _ ↦ 1, fun _ ↦ 0, 1, 0,
    Real.continuous_exp.continuousOn, fun s _ ↦ (Real.exp_pos s).le,
    continuousOn_const, fun _ _ ↦ zero_le_one,
    continuousOn_const, fun _ _ ↦ le_rfl,
    fun s _ ↦ Real.hasDerivAt_exp s,
    fun s _ ↦ by simp,
    fun t _ ↦ by simp,
    fun t _ ↦ by simp,
    fun C ↦ ?_⟩
  refine ⟨max 0 (max C 0), le_max_left _ _, ?_⟩
  have h1 : C ≤ max 0 (max C 0) := (le_max_left C 0).trans (le_max_right 0 _)
  have h2 : max 0 (max C 0) < max 0 (max C 0) + 1 := lt_add_one _
  have h3 : max 0 (max C 0) + 1 ≤ Real.exp (max 0 (max C 0) + 1) := by
    linarith [Real.add_one_le_exp (max 0 (max C 0) + 1)]
  linarith

end SharpnessWitnesses

end ODE
