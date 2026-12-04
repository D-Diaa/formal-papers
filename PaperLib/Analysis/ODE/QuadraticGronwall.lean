/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonlinear Quadratic Grönwall Integral Inequality and Blow-Up Sharpness

This module establishes the nonlinear quadratic Grönwall (Riccati-type) integral comparison
inequality on compact intervals `[a, b]` and `[0, T]`, together with its exact Riccati saturation
witness and blow-up sharpness counterexample:

1. **Quadratic Grönwall integral inequality**: if `X, α, β : ℝ → ℝ` are continuous and nonnegative
   on `[a, b]` with `α ≤ A` on `[a, b]` (`0 ≤ A`), `X t ≤ α t + ∫ u in a..t, β u * X u ^ 2` for
   all `t ∈ [a, b]`, and `A * ∫ u in a..t, β u < 1`, then
   `X t ≤ A / (1 - A * ∫ u in a..t, β u)`. The case `A = 0` is handled unconditionally by a
   regularization limit `A_ε = ε → 0⁺`, yielding `X t = 0`.
2. **Supremum-envelope specialization on `[0, T]`**: setting `A_T = sSup (α '' Icc 0 T)` gives
   `X t ≤ A_T / (1 - A_T * ∫ u in (0 : ℝ)..t, β u)` whenever `A_T * ∫ u in (0 : ℝ)..t, β u < 1`.
3. **Exact saturation and blow-up sharpness**: on `[0, T]` with `0 < T < 1`, `X t = (1 - t)⁻¹`
   saturates the inequality with equality (`α ≡ 1`, `β ≡ 1`). Conversely, dropping the smallness
   condition `A_T * ∫ u in (0 : ℝ)..t, β u < 1` renders the bound false even for `X ≡ 0` on
   `[0, 2]` (where the right-hand side evaluates to `-1 < 0`).

## Main declarations

* `ODE.le_div_one_sub_mul_integral_of_le_add_integral_sq`: quadratic Grönwall inequality on
  `Icc a b` with upper envelope `A ≥ 0`.
* `ODE.le_div_one_sub_sSup_mul_integral_of_le_add_integral_sq`: supremum-envelope specialization on
  `Icc 0 T`.
* `ODE.quadraticGronwall_saturation`: exact saturation by `t ↦ (1 - t)⁻¹` on `[0, T]` (`0 < T < 1`).
* `ODE.exists_counterexample_quadraticGronwall_without_smallness`: sharpness counterexample
  refuting the inequality when `A_T * ∫ u in (0 : ℝ)..t, β u < 1` is omitted.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace ODE

section QuadraticGronwall

private lemma integral_nonneg_of_nonneg {g : ℝ → ℝ} {a b s t : ℝ}
    (hg₀ : ∀ u ∈ Icc a b, 0 ≤ g u)
    (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    0 ≤ ∫ u in s..t, g u :=
  intervalIntegral.integral_nonneg hst fun u hu ↦ hg₀ u ⟨hs.trans hu.1, hu.2.trans ht⟩

private lemma quadraticGronwall_pos {X α β : ℝ → ℝ} {a b A t : ℝ}
    (hX : ContinuousOn X (Icc a b)) (hX₀ : ∀ u ∈ Icc a b, 0 ≤ X u)
    (hβ : ContinuousOn β (Icc a b)) (hβ₀ : ∀ u ∈ Icc a b, 0 ≤ β u)
    (hαA : ∀ u ∈ Icc a b, α u ≤ A)
    (hineq : ∀ u ∈ Icc a b, X u ≤ α u + ∫ s in a..u, β s * (X s) ^ 2)
    (hA : 0 < A) (ht : t ∈ Icc a b)
    (hsmall : A * ∫ u in a..t, β u < 1) :
    X t ≤ A / (1 - A * ∫ u in a..t, β u) := by
  have hg_cont : ContinuousOn (fun u ↦ β u * (X u) ^ 2) (Icc a b) := hβ.mul (hX.pow 2)
  have hg₀ : ∀ u ∈ Icc a b, 0 ≤ β u * (X u) ^ 2 :=
    fun u hu ↦ mul_nonneg (hβ₀ u hu) (sq_nonneg _)
  let Y : ℝ → ℝ := fun s ↦ A + ∫ u in a..s, β u * (X u) ^ 2
  have hY_ge_A : ∀ s ∈ Icc a t, A ≤ Y s := fun s hs ↦ by
    have hnn := integral_nonneg_of_nonneg hg₀ le_rfl hs.1 (hs.2.trans ht.2)
    dsimp only [Y]; linarith
  have hY_pos : ∀ s ∈ Icc a t, 0 < Y s := fun s hs ↦ hA.trans_le (hY_ge_A s hs)
  have hX_le_Y : ∀ s ∈ Icc a t, X s ≤ Y s := fun s hs ↦ by
    have hsab : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
    dsimp only [Y]
    linarith [hineq s hsab, hαA s hsab]
  let Φ : ℝ → ℝ := fun s ↦ -(Y s)⁻¹ - ∫ u in a..s, β u
  have hg_int_at : IntegrableOn (fun u ↦ β u * (X u) ^ 2) (uIcc a t) volume := by
    rw [uIcc_of_le ht.1]
    exact (hg_cont.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc
  have hβ_int_at : IntegrableOn β (uIcc a t) volume := by
    rw [uIcc_of_le ht.1]
    exact (hβ.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc
  have hY_cont : ContinuousOn Y (Icc a t) :=
    continuousOn_const.add
      (uIcc_of_le ht.1 ▸ intervalIntegral.continuousOn_primitive_interval hg_int_at)
  have hB_cont : ContinuousOn (fun s ↦ ∫ u in a..s, β u) (Icc a t) :=
    uIcc_of_le ht.1 ▸ intervalIntegral.continuousOn_primitive_interval hβ_int_at
  have hΦ_cont : ContinuousOn Φ (Icc a t) :=
    (hY_cont.inv₀ fun s hs ↦ (hY_pos s hs).ne').neg.sub hB_cont
  have hΦ_deriv : ∀ s ∈ Ioo a t, HasDerivAt Φ (β s * (X s) ^ 2 / (Y s) ^ 2 - β s) s := by
    intro s hs
    have hmem : Icc a t ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
    have hY_d : HasDerivAt Y (β s * (X s) ^ 2) s := by
      have hint : IntervalIntegrable (fun u ↦ β u * (X u) ^ 2) volume a s :=
        (hg_cont.mono (Icc_subset_Icc_right (hs.2.le.trans ht.2))).intervalIntegrable_of_Icc hs.1.le
      have hsm : StronglyMeasurableAtFilter (fun u ↦ β u * (X u) ^ 2) (𝓝 s) volume :=
        (hg_cont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))
          |>.stronglyMeasurableAtFilter isOpen_Ioo s hs
      have hcs : ContinuousAt (fun u ↦ β u * (X u) ^ 2) s :=
        (hg_cont.mono (Icc_subset_Icc_right ht.2)).continuousAt hmem
      simpa [Y] using (intervalIntegral.integral_hasDerivAt_right hint hsm hcs).const_add A
    have hB_d : HasDerivAt (fun r ↦ ∫ u in a..r, β u) (β s) s := by
      have hint : IntervalIntegrable β volume a s :=
        (hβ.mono (Icc_subset_Icc_right (hs.2.le.trans ht.2))).intervalIntegrable_of_Icc hs.1.le
      have hsm : StronglyMeasurableAtFilter β (𝓝 s) volume :=
        (hβ.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).stronglyMeasurableAtFilter
          isOpen_Ioo s hs
      have hcs : ContinuousAt β s := (hβ.mono (Icc_subset_Icc_right ht.2)).continuousAt hmem
      exact intervalIntegral.integral_hasDerivAt_right hint hsm hcs
    have hinv_d : HasDerivAt (fun r ↦ -(Y r)⁻¹) (β s * (X s) ^ 2 / (Y s) ^ 2) s := by
      have h1 := (hY_d.inv (hY_pos s ⟨hs.1.le, hs.2.le⟩).ne').neg
      convert h1 using 1
      ring
    exact hinv_d.sub hB_d
  have hΦ_anti : AntitoneOn Φ (Icc a t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a t) hΦ_cont
      (fun s hs ↦
        (hΦ_deriv s (by simpa [interior_Icc] using hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ ?_)
    have hs' : s ∈ Ioo a t := by simpa [interior_Icc] using hs
    rw [(hΦ_deriv s hs').deriv]
    have hsI : s ∈ Icc a t := ⟨hs'.1.le, hs'.2.le⟩
    have hsab : s ∈ Icc a b := ⟨hs'.1.le, hs'.2.le.trans ht.2⟩
    have hsq : (X s) ^ 2 ≤ (Y s) ^ 2 :=
      sq_le_sq' (by linarith [hX₀ s hsab, hY_pos s hsI]) (hX_le_Y s hsI)
    have hdiv : β s * (X s) ^ 2 / (Y s) ^ 2 ≤ β s := by
      rw [div_le_iff₀ (sq_pos_of_pos (hY_pos s hsI))]
      exact mul_le_mul_of_nonneg_left hsq (hβ₀ s hsab)
    linarith
  have hΦ_le : Φ t ≤ Φ a := hΦ_anti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
  have hΦa : Φ a = -A⁻¹ := by simp [Φ, Y]
  rw [hΦa] at hΦ_le
  have hinv_ge : A⁻¹ - ∫ u in a..t, β u ≤ (Y t)⁻¹ := by
    dsimp only [Φ] at hΦ_le; linarith
  have hden_pos : 0 < 1 - A * ∫ u in a..t, β u := sub_pos.mpr hsmall
  have hpos_lhs : 0 < A⁻¹ - ∫ u in a..t, β u := by
    have : A⁻¹ - ∫ u in a..t, β u = (1 - A * ∫ u in a..t, β u) / A := by
      field_simp [hA.ne']
    rw [this]
    exact div_pos hden_pos hA
  have hYt_le : Y t ≤ A / (1 - A * ∫ u in a..t, β u) := by
    have h1 : Y t ≤ (A⁻¹ - ∫ u in a..t, β u)⁻¹ := by
      rw [← inv_inv (Y t)]
      exact inv_anti₀ hpos_lhs hinv_ge
    have h2 : (A⁻¹ - ∫ u in a..t, β u)⁻¹ = A / (1 - A * ∫ u in a..t, β u) := by
      field_simp [hA.ne', hden_pos.ne']
    rwa [h2] at h1
  exact (hX_le_Y t ⟨ht.1, le_rfl⟩).trans hYt_le

/-- **Quadratic Grönwall integral inequality.**
Let `X, α, β : ℝ → ℝ` be continuous and nonnegative on `[a, b]` with `α ≤ A` on `[a, b]`
(`0 ≤ A`). If `X u ≤ α u + ∫ s in a..u, β s * (X s) ^ 2` for all `u ∈ [a, b]`, and at
`t ∈ [a, b]` the blow-up avoidance condition `A * ∫ u in a..t, β u < 1` holds, then
`X t ≤ A / (1 - A * ∫ u in a..t, β u)`. -/
theorem le_div_one_sub_mul_integral_of_le_add_integral_sq {X α β : ℝ → ℝ} {a b A t : ℝ}
    (hX : ContinuousOn X (Icc a b)) (hX₀ : ∀ u ∈ Icc a b, 0 ≤ X u)
    (hβ : ContinuousOn β (Icc a b)) (hβ₀ : ∀ u ∈ Icc a b, 0 ≤ β u)
    (hA₀ : 0 ≤ A) (hαA : ∀ u ∈ Icc a b, α u ≤ A)
    (hineq : ∀ u ∈ Icc a b, X u ≤ α u + ∫ s in a..u, β s * (X s) ^ 2)
    (ht : t ∈ Icc a b) (hsmall : A * ∫ u in a..t, β u < 1) :
    X t ≤ A / (1 - A * ∫ u in a..t, β u) := by
  rcases hA₀.eq_or_lt with rfl | hA_pos
  · simp only [zero_mul, sub_zero, zero_div]
    by_contra hlt
    push Not at hlt
    set B : ℝ := ∫ u in a..t, β u
    have hB₀ : 0 ≤ B := integral_nonneg_of_nonneg hβ₀ le_rfl ht.1 ht.2
    let ε : ℝ := min (X t / 2) (1 / (2 * (B + 1)))
    have hε_pos : 0 < ε := by
      have h1 : 0 < X t / 2 := half_pos hlt
      have h2 : 0 < 1 / (2 * (B + 1)) := by positivity
      exact lt_min h1 h2
    have hεB : ε * B < 1 / 2 := by
      calc ε * B ≤ (1 / (2 * (B + 1))) * B :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hB₀
        _ = B / (2 * (B + 1)) := by ring
        _ < 1 / 2 := by
            rw [div_lt_div_iff₀ (by positivity) two_pos]
            linarith
    have hbound := quadraticGronwall_pos hX hX₀ hβ hβ₀
      (fun u hu ↦ (hαA u hu).trans hε_pos.le) hineq hε_pos ht (by linarith)
    have hdiv_lt : ε / (1 - ε * B) < X t := by
      rw [div_lt_iff₀ (by linarith)]
      have hε_le : ε ≤ X t / 2 := min_le_left _ _
      nlinarith
    exact not_lt_of_ge hbound hdiv_lt
  · exact quadraticGronwall_pos hX hX₀ hβ hβ₀ hαA hineq hA_pos ht hsmall

/-- **Supremum-envelope quadratic Grönwall inequality on `[0, T]`.**
For `0 ≤ T` and continuous nonnegative functions `X, α, β : ℝ → ℝ` on `[0, T]` satisfying
`X u ≤ α u + ∫ s in (0 : ℝ)..u, β s * (X s) ^ 2`, let `A_T = sSup (α '' Icc 0 T)`. Whenever
`t ∈ [0, T]` and `A_T * ∫ u in (0 : ℝ)..t, β u < 1`, one has
`X t ≤ A_T / (1 - A_T * ∫ u in (0 : ℝ)..t, β u)`. -/
theorem le_div_one_sub_sSup_mul_integral_of_le_add_integral_sq {X α β : ℝ → ℝ} {T t : ℝ}
    (hT : 0 ≤ T)
    (hX : ContinuousOn X (Icc 0 T)) (hX₀ : ∀ u ∈ Icc 0 T, 0 ≤ X u)
    (hα : ContinuousOn α (Icc 0 T)) (hα₀ : ∀ u ∈ Icc 0 T, 0 ≤ α u)
    (hβ : ContinuousOn β (Icc 0 T)) (hβ₀ : ∀ u ∈ Icc 0 T, 0 ≤ β u)
    (hineq : ∀ u ∈ Icc 0 T, X u ≤ α u + ∫ s in (0 : ℝ)..u, β s * (X s) ^ 2)
    (ht : t ∈ Icc 0 T)
    (hsmall : sSup (α '' Icc 0 T) * ∫ u in (0 : ℝ)..t, β u < 1) :
    X t ≤ sSup (α '' Icc 0 T) / (1 - sSup (α '' Icc 0 T) * ∫ u in (0 : ℝ)..t, β u) := by
  have hbdd : BddAbove (α '' Icc 0 T) := (isCompact_Icc.image_of_continuousOn hα).bddAbove
  have hA₀ : 0 ≤ sSup (α '' Icc 0 T) :=
    (hα₀ 0 ⟨le_rfl, hT⟩).trans (le_csSup hbdd ⟨0, ⟨le_rfl, hT⟩, rfl⟩)
  have hαA : ∀ u ∈ Icc 0 T, α u ≤ sSup (α '' Icc 0 T) :=
    fun u hu ↦ le_csSup hbdd ⟨u, hu, rfl⟩
  exact le_div_one_sub_mul_integral_of_le_add_integral_sq hX hX₀ hβ hβ₀ hA₀ hαA hineq ht hsmall

/-- **Exact Riccati saturation witness for quadratic Grönwall.**
For `0 < T < 1`, the function `X t = (1 - t)⁻¹` with `α ≡ 1` and `β ≡ 1` satisfies the integral
equation `X t = 1 + ∫ u in (0 : ℝ)..t, (X u) ^ 2` and saturates the quadratic Grönwall bound
with equality for every `t ∈ [0, T]`. -/
theorem quadraticGronwall_saturation {T : ℝ} (hT₀ : 0 < T) (hT₁ : T < 1) :
    let X : ℝ → ℝ := fun u ↦ (1 - u)⁻¹
    let α : ℝ → ℝ := fun _ ↦ 1
    let β : ℝ → ℝ := fun _ ↦ 1
    ContinuousOn X (Icc 0 T) ∧ (∀ u ∈ Icc 0 T, 0 ≤ X u) ∧
      (∀ t ∈ Icc 0 T,
        sSup (α '' Icc 0 T) * ∫ u in (0 : ℝ)..t, β u < 1 ∧
        X t = α t + ∫ u in (0 : ℝ)..t, β u * (X u) ^ 2 ∧
        X t = sSup (α '' Icc 0 T) / (1 - sSup (α '' Icc 0 T) * ∫ u in (0 : ℝ)..t, β u)) := by
  intro X α β
  have hne : ∀ u ∈ Icc 0 T, 1 - u ≠ 0 := fun u hu ↦ by linarith [hu.2]
  have hX_cont : ContinuousOn X (Icc 0 T) :=
    (continuousOn_const.sub continuousOn_id).inv₀ hne
  have hX₀ : ∀ u ∈ Icc 0 T, 0 ≤ X u := fun u hu ↦ inv_nonneg.mpr (by linarith [hu.2])
  have hsup : sSup (α '' Icc 0 T) = 1 := by
    have himg : α '' Icc 0 T = {1} := by
      ext y; simp only [mem_image, mem_singleton_iff, α]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, ⟨le_rfl, hT₀.le⟩, h.symm⟩⟩
    rw [himg, csSup_singleton]
  refine ⟨hX_cont, hX₀, fun t ht ↦ ?_⟩
  have hB : ∫ u in (0 : ℝ)..t, β u = t := by simp [β]
  have hftc : ∫ u in (0 : ℝ)..t, β u * (X u) ^ 2 = X t - 1 := by
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) t, HasDerivAt X (β u * (X u) ^ 2) u := by
      intro u hu
      rw [uIcc_of_le ht.1] at hu
      have hu1 : 1 - u ≠ 0 := hne u ⟨hu.1, hu.2.trans ht.2⟩
      have hd : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      convert hd.inv hu1 using 1
      dsimp only [X, β]
      field_simp [hu1]
    have hint : IntervalIntegrable (fun u ↦ β u * (X u) ^ 2) volume 0 t :=
      ((continuousOn_const.mul (hX_cont.pow 2)).mono
        (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simpa [X] using h
  refine ⟨?_, ?_, ?_⟩
  · rw [hsup, hB, one_mul]; linarith [ht.2]
  · dsimp only [α]; linarith [hftc]
  · rw [hsup, hB]; dsimp only [X]; ring

/-- **Blow-up sharpness counterexample for quadratic Grönwall.**
Without the smallness condition `A_T * ∫ u in (0 : ℝ)..t, β u < 1`, the inequality
`X t ≤ A_T / (1 - A_T * ∫ u in (0 : ℝ)..t, β u)` fails even for the identically zero function
`X ≡ 0` with `α ≡ 1`, `β ≡ 1` on `[0, 2]` (where `A_T = 1` and the right-hand side at `t = 2` is
`1 / (1 - 2) = -1 < 0`). -/
theorem exists_counterexample_quadraticGronwall_without_smallness :
    ∃ (T : ℝ) (X α β : ℝ → ℝ),
      0 < T ∧
      ContinuousOn X (Icc 0 T) ∧ (∀ u ∈ Icc 0 T, 0 ≤ X u) ∧
      ContinuousOn α (Icc 0 T) ∧ (∀ u ∈ Icc 0 T, 0 ≤ α u) ∧
      ContinuousOn β (Icc 0 T) ∧ (∀ u ∈ Icc 0 T, 0 ≤ β u) ∧
      (∀ u ∈ Icc 0 T, X u ≤ α u + ∫ s in (0 : ℝ)..u, β s * (X s) ^ 2) ∧
      ∃ t ∈ Icc 0 T,
        ¬ (X t ≤ sSup (α '' Icc 0 T) / (1 - sSup (α '' Icc 0 T) * ∫ u in (0 : ℝ)..t, β u)) := by
  refine ⟨2, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1, by norm_num,
    continuousOn_const, fun _ _ ↦ le_rfl,
    continuousOn_const, fun _ _ ↦ zero_le_one,
    continuousOn_const, fun _ _ ↦ zero_le_one,
    fun _ _ ↦ by norm_num,
    2, ⟨by norm_num, le_rfl⟩, ?_⟩
  have himg : ((fun _ : ℝ ↦ (1 : ℝ)) '' Icc (0 : ℝ) 2) = {1} := by
    ext y; simp only [mem_image, mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, ⟨le_rfl, by norm_num⟩, h.symm⟩⟩
  rw [himg, csSup_singleton]
  norm_num

end QuadraticGronwall

end ODE
