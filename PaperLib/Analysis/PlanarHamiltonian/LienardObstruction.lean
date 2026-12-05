/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PlanarHamiltonian.SabatiniIsochronous
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Third-Order Resonant Fourier Obstruction to Isochronicity of Liénard Centers

Proof under standard Lean axioms of the third-order necessary condition for a `C³` planar Liénard
system
$$x'(t) = y(t), \qquad y'(t) = -g(x(t)) - f(x(t))\,y(t)$$
with `f(0) = g(0) = 0`, `g'(0) = ω ^ 2` (`ω > 0`), and `g''(0) = 0` to possess an isochronous
center at `(0, 0)` of period `T = 2 * π / ω`: namely, the third-order Taylor coefficient of
Sabatini's integral invariant must vanish, i.e., `2 * (f'(0)) ^ 2 = 3 * g'''(0)`.

## Main declarations

* **Third-order resonant Fourier obstruction**:
  `ODE.not_isLienardIsochronousCenter_of_thirdOrder_obstruction`,
  `ODE.not_isLienardIsochronousCenter_zero_deriv_f_of_thirdDeriv_g_ne_zero`.
* **Sharpness witness**: `ODE.sabatiniInvariant_duffing_ne_zero_witness`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace ODE

/-! ### Section 1: Gronwall energy bounds and `C³` Taylor remainders -/

private lemma energy_bound_of_deriv_le {E : ℝ → ℝ} {C B T : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hE_cont : ContinuousOn E (Icc 0 T))
    (hE_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt E (deriv E t) t)
    (hE_ineq : ∀ t ∈ Ioo 0 T, deriv E t ≤ C * E t + B)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    E t ≤ (E 0 + B * T) * Real.exp (C * t) := by
  let φ : ℝ → ℝ := fun s ↦ (E s + B * (T - s)) * Real.exp (-C * s)
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    (hE_cont.add (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hφ_deriv : ∀ s ∈ Ioo 0 T,
      HasDerivAt φ ((deriv E s - B - C * (E s + B * (T - s))) * Real.exp (-C * s)) s :=
    fun s hs ↦ by
      have h1 : HasDerivAt (fun τ ↦ E τ + B * (T - τ)) (deriv E s - B) s :=
        ((hE_deriv s hs).add
          (((hasDerivAt_const s T).sub (hasDerivAt_id s)).const_mul B)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun τ ↦ Real.exp (-C * τ)) (Real.exp (-C * s) * (-C)) s :=
        (Real.hasDerivAt_exp (-C * s)).comp s
          (by simpa using (hasDerivAt_id s).const_mul (-C) : HasDerivAt (fun τ ↦ -C * τ) (-C) s)
      refine (h1.mul h2).congr_deriv ?_
      ring
  have hφ_anti : AntitoneOn φ (Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hφ_cont
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact (hφ_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        rw [(hφ_deriv s hs).deriv]
        have h1 := hE_ineq s hs
        have h2 : 0 ≤ C * B * (T - s) := mul_nonneg (mul_nonneg hC hB) (sub_nonneg.mpr hs.2.le)
        have hstep1 : deriv E s - B - C * (E s + B * (T - s)) ≤ 0 := by
          have : C * (E s + B * (T - s)) = C * E s + C * B * (T - s) := by ring
          linarith
        exact mul_nonpos_of_nonpos_of_nonneg hstep1 (Real.exp_pos _).le)
  have hle := hφ_anti (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  dsimp only [φ] at hle
  simp only [sub_zero, mul_zero, Real.exp_zero, mul_one] at hle
  have hBTs : 0 ≤ B * (T - t) := mul_nonneg hB (sub_nonneg.mpr ht.2)
  have hexp_pos : 0 < Real.exp (C * t) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hle hexp_pos.le
  have hcancel :
      (E t + B * (T - t)) * Real.exp (-C * t) * Real.exp (C * t) = E t + B * (T - t) := by
    rw [mul_assoc, ← Real.exp_add, show -C * t + C * t = 0 by ring, Real.exp_zero, mul_one]
  linarith

private lemma osc_energy_bound_of_forced_ode {e₁ e₂ F : ℝ → ℝ} {ω B T : ℝ}
    (_hB : 0 ≤ B) (hT : 0 ≤ T)
    (he₁ : ∀ t : ℝ, HasDerivAt e₁ (e₂ t) t)
    (he₂ : ∀ t : ℝ, HasDerivAt e₂ (-ω ^ 2 * e₁ t + F t) t)
    (hF : ∀ t ∈ Icc 0 T, |F t| ≤ B)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (ω ^ 2 * e₁ t ^ 2 + e₂ t ^ 2) / 2 ≤
      ((ω ^ 2 * e₁ 0 ^ 2 + e₂ 0 ^ 2) / 2 + (B ^ 2 / 2) * T) * Real.exp T := by
  let Q : ℝ → ℝ := fun s ↦ (ω ^ 2 * e₁ s ^ 2 + e₂ s ^ 2) / 2
  have hQ_cont : ContinuousOn Q (Icc 0 T) :=
    ((continuous_const.mul ((continuous_iff_continuousAt.mpr fun s ↦
      (he₁ s).continuousAt).pow 2)).add
      ((continuous_iff_continuousAt.mpr fun s ↦ (he₂ s).continuousAt).pow 2)).div_const 2
      |>.continuousOn
  have hQ_d : ∀ s : ℝ, HasDerivAt Q (e₂ s * F s) s := fun s ↦
    ((((he₁ s).fun_pow 2).const_mul (ω ^ 2)).add ((he₂ s).fun_pow 2)).div_const 2 |>.congr_deriv
      (by ring)
  have hQ_ineq : ∀ s ∈ Ioo 0 T, deriv Q s ≤ 1 * Q s + B ^ 2 / 2 := fun s hs ↦ by
    rw [(hQ_d s).deriv]
    have h1 : e₂ s * F s ≤ |e₂ s| * |F s| := (le_abs_self _).trans (by rw [abs_mul])
    have h2 : |e₂ s| * |F s| ≤ |e₂ s| * B :=
      mul_le_mul_of_nonneg_left (hF s (Ioo_subset_Icc_self hs)) (abs_nonneg _)
    have h3 : |e₂ s| * B ≤ e₂ s ^ 2 / 2 + B ^ 2 / 2 := by
      have : 0 ≤ (|e₂ s| - B) ^ 2 := sq_nonneg _
      rw [sub_sq, sq_abs] at this
      linarith
    dsimp only [Q]
    nlinarith [sq_nonneg ω, sq_nonneg (e₁ s)]
  have hb := energy_bound_of_deriv_le zero_le_one (by positivity) hQ_cont
    (fun s _ ↦ (hQ_d s).congr_deriv (hQ_d s).deriv.symm) hQ_ineq ht
  have hexp_le : Real.exp (1 * t) ≤ Real.exp T := Real.exp_le_exp.mpr (by linarith [ht.2])
  have hnonneg : 0 ≤ (Q 0 + (B ^ 2 / 2) * T) := by
    dsimp only [Q]; nlinarith [sq_nonneg ω, sq_nonneg (e₁ 0), sq_nonneg (e₂ 0), sq_nonneg B]
  exact hb.trans (mul_le_mul_of_nonneg_left hexp_le hnonneg)

private lemma quad_taylor_bound_of_contDiff3 {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (hf0 : f 0 = 0) :
    ∃ K > 0, ∀ z ∈ Icc (-1 : ℝ) 1, |f z - deriv f 0 * z| ≤ K * z ^ 2 := by
  have hf_diff : Differentiable ℝ f := hf.differentiable (by decide)
  have hf1 : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hf1_diff : Differentiable ℝ (deriv f) := hf1.differentiable (by decide)
  have hf2 : ContDiff ℝ 1 (deriv (deriv f)) := (contDiff_succ_iff_deriv.mp hf1).2.2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf2.continuous.continuousOn
  let K : ℝ := max M 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hM' : ∀ s ∈ Icc (-1 : ℝ) 1, |deriv (deriv f) s| ≤ K := fun s hs ↦
    (Real.norm_eq_abs _ ▸ hM s hs).trans (le_max_left M 1)
  have h1 : ∀ s ∈ Icc (-1 : ℝ) 1, |deriv f s - deriv f 0| ≤ K * |s| := by
    intro s hs
    rcases lt_trichotomy s 0 with hslt | rfl | hsgt
    · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (deriv f) hslt
        hf1.continuous.continuousOn hf1_diff.differentiableOn
      have hξ_mem : ξ ∈ Icc (-1 : ℝ) 1 := ⟨hs.1.trans hξ.1.le, hξ.2.le.trans (by norm_num)⟩
      have heq : deriv f s - deriv f 0 = deriv (deriv f) ξ * s := by
        have := (div_eq_iff (sub_ne_zero.mpr hslt.ne')).mp hslope.symm
        linarith
      rw [heq, abs_mul]
      exact mul_le_mul_of_nonneg_right (hM' ξ hξ_mem) (abs_nonneg s)
    · simp
    · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (deriv f) hsgt
        hf1.continuous.continuousOn hf1_diff.differentiableOn
      have hξ_mem : ξ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hξ.1], by linarith [hξ.2, hs.2]⟩
      have heq : deriv f s - deriv f 0 = deriv (deriv f) ξ * s := by
        have := (div_eq_iff (sub_ne_zero.mpr hsgt.ne')).mp hslope.symm
        linarith
      rw [heq, abs_mul]
      exact mul_le_mul_of_nonneg_right (hM' ξ hξ_mem) (abs_nonneg s)
  refine ⟨K, hK, fun z hz ↦ ?_⟩
  let r : ℝ → ℝ := fun s ↦ f s - deriv f 0 * s
  have hr_deriv : ∀ s : ℝ, HasDerivAt r (deriv f s - deriv f 0) s := fun s ↦
    ((hf_diff s).hasDerivAt.sub ((hasDerivAt_id s).const_mul (deriv f 0))).congr_deriv (by ring)
  rcases lt_trichotomy z 0 with hzlt | rfl | hzgt
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope r (fun s ↦ deriv f s - deriv f 0) hzlt
      (hf.continuous.sub (continuous_const.mul continuous_id)).continuousOn (fun s _ ↦ hr_deriv s)
    have hξ_mem : ξ ∈ Icc (-1 : ℝ) 1 := ⟨hz.1.trans hξ.1.le, hξ.2.le.trans (by norm_num)⟩
    have heq : r z = (deriv f ξ - deriv f 0) * z := by
      have := (div_eq_iff (sub_ne_zero.mpr hzlt.ne')).mp hslope.symm
      dsimp only [r] at this ⊢
      linarith [hf0]
    have hξ_abs : |ξ| ≤ |z| := by rw [abs_of_neg hξ.2, abs_of_neg hzlt]; linarith [hξ.1]
    calc |r z| = |deriv f ξ - deriv f 0| * |z| := by rw [heq, abs_mul]
      _ ≤ (K * |ξ|) * |z| := mul_le_mul_of_nonneg_right (h1 ξ hξ_mem) (abs_nonneg z)
      _ ≤ (K * |z|) * |z| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_abs hK.le) (abs_nonneg z)
      _ = K * z ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  · simp [hf0]
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope r (fun s ↦ deriv f s - deriv f 0) hzgt
      (hf.continuous.sub (continuous_const.mul continuous_id)).continuousOn (fun s _ ↦ hr_deriv s)
    have hξ_mem : ξ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hξ.1], by linarith [hξ.2, hz.2]⟩
    have heq : r z = (deriv f ξ - deriv f 0) * z := by
      have := (div_eq_iff (sub_ne_zero.mpr hzgt.ne')).mp hslope.symm
      dsimp only [r] at this ⊢
      linarith [hf0]
    have hξ_abs : |ξ| ≤ |z| := by rw [abs_of_pos hξ.1, abs_of_pos hzgt]; linarith [hξ.2]
    calc |r z| = |deriv f ξ - deriv f 0| * |z| := by rw [heq, abs_mul]
      _ ≤ (K * |ξ|) * |z| := mul_le_mul_of_nonneg_right (h1 ξ hξ_mem) (abs_nonneg z)
      _ ≤ (K * |z|) * |z| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_abs hK.le) (abs_nonneg z)
      _ = K * z ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

private lemma cubic_taylor_bound_of_contDiff3 {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g)
    (hg0 : g 0 = 0) (hg''0 : deriv (deriv g) 0 = 0) :
    ∃ K > 0, ∀ z ∈ Icc (-1 : ℝ) 1, |g z - deriv g 0 * z| ≤ K * |z| ^ 3 := by
  have hg_diff : Differentiable ℝ g := hg.differentiable (by decide)
  have hg1 : ContDiff ℝ 2 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
  have hg1_diff : Differentiable ℝ (deriv g) := hg1.differentiable (by decide)
  have hg2 : ContDiff ℝ 1 (deriv (deriv g)) := (contDiff_succ_iff_deriv.mp hg1).2.2
  have hg2_diff : Differentiable ℝ (deriv (deriv g)) := hg2.differentiable one_ne_zero
  have hg3 : ContDiff ℝ 0 (deriv (deriv (deriv g))) := (contDiff_succ_iff_deriv.mp hg2).2.2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg3.continuous.continuousOn
  let K : ℝ := max M 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hM' : ∀ s ∈ Icc (-1 : ℝ) 1, |deriv (deriv (deriv g)) s| ≤ K := fun s hs ↦
    (Real.norm_eq_abs _ ▸ hM s hs).trans (le_max_left M 1)
  have h2 : ∀ s ∈ Icc (-1 : ℝ) 1, |deriv (deriv g) s| ≤ K * |s| := by
    intro s hs
    rcases lt_trichotomy s 0 with hslt | rfl | hsgt
    · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (deriv (deriv g)) hslt
        hg2.continuous.continuousOn hg2_diff.differentiableOn
      have hξ_mem : ξ ∈ Icc (-1 : ℝ) 1 := ⟨hs.1.trans hξ.1.le, hξ.2.le.trans (by norm_num)⟩
      have heq : deriv (deriv g) s = deriv (deriv (deriv g)) ξ * s := by
        have := (div_eq_iff (sub_ne_zero.mpr hslt.ne')).mp hslope.symm
        linarith [hg''0]
      rw [heq, abs_mul]
      exact mul_le_mul_of_nonneg_right (hM' ξ hξ_mem) (abs_nonneg s)
    · simp [hg''0]
    · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (deriv (deriv g)) hsgt
        hg2.continuous.continuousOn hg2_diff.differentiableOn
      have hξ_mem : ξ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hξ.1], by linarith [hξ.2, hs.2]⟩
      have heq : deriv (deriv g) s = deriv (deriv (deriv g)) ξ * s := by
        have := (div_eq_iff (sub_ne_zero.mpr hsgt.ne')).mp hslope.symm
        linarith [hg''0]
      rw [heq, abs_mul]
      exact mul_le_mul_of_nonneg_right (hM' ξ hξ_mem) (abs_nonneg s)
  have h1 : ∀ s ∈ Icc (-1 : ℝ) 1, |deriv g s - deriv g 0| ≤ K * s ^ 2 := by
    intro s hs
    rcases lt_trichotomy s 0 with hslt | rfl | hsgt
    · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (deriv g) hslt
        hg1.continuous.continuousOn hg1_diff.differentiableOn
      have hξ_mem : ξ ∈ Icc (-1 : ℝ) 1 := ⟨hs.1.trans hξ.1.le, hξ.2.le.trans (by norm_num)⟩
      have heq : deriv g s - deriv g 0 = deriv (deriv g) ξ * s := by
        have := (div_eq_iff (sub_ne_zero.mpr hslt.ne')).mp hslope.symm
        linarith
      have hξ_abs : |ξ| ≤ |s| := by rw [abs_of_neg hξ.2, abs_of_neg hslt]; linarith [hξ.1]
      calc |deriv g s - deriv g 0| = |deriv (deriv g) ξ| * |s| := by rw [heq, abs_mul]
        _ ≤ (K * |ξ|) * |s| := mul_le_mul_of_nonneg_right (h2 ξ hξ_mem) (abs_nonneg s)
        _ ≤ (K * |s|) * |s| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_abs hK.le) (abs_nonneg s)
        _ = K * s ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
    · simp
    · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (deriv g) hsgt
        hg1.continuous.continuousOn hg1_diff.differentiableOn
      have hξ_mem : ξ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hξ.1], by linarith [hξ.2, hs.2]⟩
      have heq : deriv g s - deriv g 0 = deriv (deriv g) ξ * s := by
        have := (div_eq_iff (sub_ne_zero.mpr hsgt.ne')).mp hslope.symm
        linarith
      have hξ_abs : |ξ| ≤ |s| := by rw [abs_of_pos hξ.1, abs_of_pos hsgt]; linarith [hξ.2]
      calc |deriv g s - deriv g 0| = |deriv (deriv g) ξ| * |s| := by rw [heq, abs_mul]
        _ ≤ (K * |ξ|) * |s| := mul_le_mul_of_nonneg_right (h2 ξ hξ_mem) (abs_nonneg s)
        _ ≤ (K * |s|) * |s| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_abs hK.le) (abs_nonneg s)
        _ = K * s ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  refine ⟨K, hK, fun z hz ↦ ?_⟩
  let r : ℝ → ℝ := fun s ↦ g s - deriv g 0 * s
  have hr_deriv : ∀ s : ℝ, HasDerivAt r (deriv g s - deriv g 0) s := fun s ↦
    ((hg_diff s).hasDerivAt.sub ((hasDerivAt_id s).const_mul (deriv g 0))).congr_deriv (by ring)
  rcases lt_trichotomy z 0 with hzlt | rfl | hzgt
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope r (fun s ↦ deriv g s - deriv g 0) hzlt
      (hg.continuous.sub (continuous_const.mul continuous_id)).continuousOn (fun s _ ↦ hr_deriv s)
    have hξ_mem : ξ ∈ Icc (-1 : ℝ) 1 := ⟨hz.1.trans hξ.1.le, hξ.2.le.trans (by norm_num)⟩
    have heq : r z = (deriv g ξ - deriv g 0) * z := by
      have := (div_eq_iff (sub_ne_zero.mpr hzlt.ne')).mp hslope.symm
      dsimp only [r] at this ⊢
      linarith [hg0]
    have hξ_sq : ξ ^ 2 ≤ |z| ^ 2 := by
      have hξ_abs : |ξ| ≤ |z| := by rw [abs_of_neg hξ.2, abs_of_neg hzlt]; linarith [hξ.1]
      rw [← sq_abs ξ]; exact pow_le_pow_left₀ (abs_nonneg _) hξ_abs 2
    calc |r z| = |deriv g ξ - deriv g 0| * |z| := by rw [heq, abs_mul]
      _ ≤ (K * ξ ^ 2) * |z| := mul_le_mul_of_nonneg_right (h1 ξ hξ_mem) (abs_nonneg z)
      _ ≤ (K * |z| ^ 2) * |z| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_sq hK.le) (abs_nonneg z)
      _ = K * |z| ^ 3 := by ring
  · simp [hg0]
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope r (fun s ↦ deriv g s - deriv g 0) hzgt
      (hg.continuous.sub (continuous_const.mul continuous_id)).continuousOn (fun s _ ↦ hr_deriv s)
    have hξ_mem : ξ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hξ.1], by linarith [hξ.2, hz.2]⟩
    have heq : r z = (deriv g ξ - deriv g 0) * z := by
      have := (div_eq_iff (sub_ne_zero.mpr hzgt.ne')).mp hslope.symm
      dsimp only [r] at this ⊢
      linarith [hg0]
    have hξ_sq : ξ ^ 2 ≤ |z| ^ 2 := by
      have hξ_abs : |ξ| ≤ |z| := by rw [abs_of_pos hξ.1, abs_of_pos hzgt]; linarith [hξ.2]
      rw [← sq_abs ξ]; exact pow_le_pow_left₀ (abs_nonneg _) hξ_abs 2
    calc |r z| = |deriv g ξ - deriv g 0| * |z| := by rw [heq, abs_mul]
      _ ≤ (K * ξ ^ 2) * |z| := mul_le_mul_of_nonneg_right (h1 ξ hξ_mem) (abs_nonneg z)
      _ ≤ (K * |z| ^ 2) * |z| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_sq hK.le) (abs_nonneg z)
      _ = K * |z| ^ 3 := by ring

private lemma cubic_remainder_littleo_of_contDiff3 {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g)
    (hg0 : g 0 = 0) (hg''0 : deriv (deriv g) 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z : ℝ, |z| ≤ δ →
      |g z - deriv g 0 * z - (deriv (deriv (deriv g)) 0 / 6) * z ^ 3| ≤ ε * |z| ^ 3 := by
  have hg_diff : Differentiable ℝ g := hg.differentiable (by decide)
  have hg1 : ContDiff ℝ 2 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
  have hg1_diff : Differentiable ℝ (deriv g) := hg1.differentiable (by decide)
  have hg2 : ContDiff ℝ 1 (deriv (deriv g)) := (contDiff_succ_iff_deriv.mp hg1).2.2
  have hg2_diff : Differentiable ℝ (deriv (deriv g)) := hg2.differentiable one_ne_zero
  let g3 := deriv (deriv (deriv g)) 0
  have hd2 : HasDerivAt (deriv (deriv g)) g3 0 := (hg2_diff 0).hasDerivAt
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hd2)
    ε hε
  refine ⟨δ / 2, half_pos hδ, fun z hz ↦ ?_⟩
  have h2_bd : ∀ s : ℝ, |s| ≤ δ / 2 → |deriv (deriv g) s - g3 * s| ≤ ε * |s| := fun s hs ↦ by
    by_cases hs0 : s = 0
    · subst hs0; simp [hg''0]
    · have hmem : s ∈ ({0} : Set ℝ)ᶜ := hs0
      have hdist : dist s 0 < δ := by rw [Real.dist_eq, sub_zero]; linarith
      have h1 := hball hmem hdist
      rw [slope_def_field, Real.dist_eq, sub_zero, hg''0, sub_zero, div_eq_inv_mul] at h1
      have hmul := mul_le_mul_of_nonneg_left h1.le (abs_nonneg s)
      rw [← abs_mul, mul_sub, ← mul_assoc, mul_inv_cancel₀ hs0, one_mul, mul_comm s g3] at hmul
      linarith
  have h1_bd : ∀ s : ℝ, |s| ≤ δ / 2 → |deriv g s - deriv g 0 - (g3 / 2) * s ^ 2| ≤ ε * s ^ 2 := by
    intro s hs
    let q₁ : ℝ → ℝ := fun u ↦ deriv g u - deriv g 0 - (g3 / 2) * u ^ 2
    have hq₁_d : ∀ u : ℝ, HasDerivAt q₁ (deriv (deriv g) u - g3 * u) u := fun u ↦
      (((hg1_diff u).hasDerivAt.sub_const _).sub
        (((hasDerivAt_pow 2 u).const_mul (g3 / 2)))).congr_deriv (by ring)
    rcases lt_trichotomy s 0 with hslt | rfl | hsgt
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope q₁ (fun u ↦ deriv (deriv g) u - g3 * u)
        hslt ((hg1.continuous.sub continuous_const).sub
          (continuous_const.mul (continuous_pow 2))).continuousOn (fun u _ ↦ hq₁_d u)
      have heq : q₁ s = (deriv (deriv g) ξ - g3 * ξ) * s := by
        have := (div_eq_iff (sub_ne_zero.mpr hslt.ne')).mp hslope.symm
        dsimp only [q₁] at this ⊢; linarith
      have hξ_abs : |ξ| ≤ |s| := by rw [abs_of_neg hξ.2, abs_of_neg hslt]; linarith [hξ.1]
      calc |q₁ s| = |deriv (deriv g) ξ - g3 * ξ| * |s| := by rw [heq, abs_mul]
        _ ≤ (ε * |ξ|) * |s| := mul_le_mul_of_nonneg_right (h2_bd ξ (hξ_abs.trans hs)) (abs_nonneg s)
        _ ≤ (ε * |s|) * |s| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_abs hε.le) (abs_nonneg s)
        _ = ε * s ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
    · simp
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope q₁ (fun u ↦ deriv (deriv g) u - g3 * u)
        hsgt ((hg1.continuous.sub continuous_const).sub
          (continuous_const.mul (continuous_pow 2))).continuousOn (fun u _ ↦ hq₁_d u)
      have heq : q₁ s = (deriv (deriv g) ξ - g3 * ξ) * s := by
        have := (div_eq_iff (sub_ne_zero.mpr hsgt.ne')).mp hslope.symm
        dsimp only [q₁] at this ⊢; linarith
      have hξ_abs : |ξ| ≤ |s| := by rw [abs_of_pos hξ.1, abs_of_pos hsgt]; linarith [hξ.2]
      calc |q₁ s| = |deriv (deriv g) ξ - g3 * ξ| * |s| := by rw [heq, abs_mul]
        _ ≤ (ε * |ξ|) * |s| := mul_le_mul_of_nonneg_right (h2_bd ξ (hξ_abs.trans hs)) (abs_nonneg s)
        _ ≤ (ε * |s|) * |s| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_abs hε.le) (abs_nonneg s)
        _ = ε * s ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  let q₀ : ℝ → ℝ := fun u ↦ g u - deriv g 0 * u - (g3 / 6) * u ^ 3
  have hq₀_d : ∀ u : ℝ, HasDerivAt q₀ (deriv g u - deriv g 0 - (g3 / 2) * u ^ 2) u := fun u ↦
    (((hg_diff u).hasDerivAt.sub ((hasDerivAt_id u).const_mul (deriv g 0))).sub
      (((hasDerivAt_pow 3 u).const_mul (g3 / 6)))).congr_deriv (by ring)
  rcases lt_trichotomy z 0 with hzlt | rfl | hzgt
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope q₀
      (fun u ↦ deriv g u - deriv g 0 - (g3 / 2) * u ^ 2) hzlt
      ((hg.continuous.sub (continuous_const.mul continuous_id)).sub
        (continuous_const.mul (continuous_pow 3))).continuousOn (fun u _ ↦ hq₀_d u)
    have heq : q₀ z = (deriv g ξ - deriv g 0 - (g3 / 2) * ξ ^ 2) * z := by
      have := (div_eq_iff (sub_ne_zero.mpr hzlt.ne')).mp hslope.symm
      dsimp only [q₀] at this ⊢; linarith [hg0]
    have hξ_abs : |ξ| ≤ |z| := by rw [abs_of_neg hξ.2, abs_of_neg hzlt]; linarith [hξ.1]
    have hξ_sq : ξ ^ 2 ≤ |z| ^ 2 := by rw [← sq_abs ξ]; gcongr
    calc |q₀ z| = |deriv g ξ - deriv g 0 - (g3 / 2) * ξ ^ 2| * |z| := by rw [heq, abs_mul]
      _ ≤ (ε * ξ ^ 2) * |z| := mul_le_mul_of_nonneg_right (h1_bd ξ (hξ_abs.trans hz)) (abs_nonneg z)
      _ ≤ (ε * |z| ^ 2) * |z| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_sq hε.le) (abs_nonneg z)
      _ = ε * |z| ^ 3 := by ring
  · simp [hg0]
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope q₀
      (fun u ↦ deriv g u - deriv g 0 - (g3 / 2) * u ^ 2) hzgt
      ((hg.continuous.sub (continuous_const.mul continuous_id)).sub
        (continuous_const.mul (continuous_pow 3))).continuousOn (fun u _ ↦ hq₀_d u)
    have heq : q₀ z = (deriv g ξ - deriv g 0 - (g3 / 2) * ξ ^ 2) * z := by
      have := (div_eq_iff (sub_ne_zero.mpr hzgt.ne')).mp hslope.symm
      dsimp only [q₀] at this ⊢; linarith [hg0]
    have hξ_abs : |ξ| ≤ |z| := by rw [abs_of_pos hξ.1, abs_of_pos hzgt]; linarith [hξ.2]
    have hξ_sq : ξ ^ 2 ≤ |z| ^ 2 := by rw [← sq_abs ξ]; gcongr
    calc |q₀ z| = |deriv g ξ - deriv g 0 - (g3 / 2) * ξ ^ 2| * |z| := by rw [heq, abs_mul]
      _ ≤ (ε * ξ ^ 2) * |z| := mul_le_mul_of_nonneg_right (h1_bd ξ (hξ_abs.trans hz)) (abs_nonneg z)
      _ ≤ (ε * |z| ^ 2) * |z| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_sq hε.le) (abs_nonneg z)
      _ = ε * |z| ^ 3 := by ring

/-! ### Section 2: Period-window trigonometric integrals -/

private lemma integral_cos_sq_sin_period_zero {ω : ℝ} (hω : 0 < ω) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / ω), Real.cos (ω * t) ^ 2 * Real.sin (ω * t) = 0 := by
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ -Real.cos (ω * t) ^ 3 / (3 * ω))
    (f' := fun t : ℝ ↦ Real.cos (ω * t) ^ 2 * Real.sin (ω * t)) (a := 0) (b := 2 * Real.pi / ω)
    (fun t _ ↦ by
      have hlin : HasDerivAt (fun s ↦ ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
      have hcos : HasDerivAt (fun s ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
        (Real.hasDerivAt_cos (ω * t)).comp t hlin
      refine (((hcos.fun_pow 3).neg).div_const (3 * ω)).congr_deriv ?_
      field_simp [hω.ne']
      ring)
    ((by fun_prop : Continuous fun t : ℝ ↦
      Real.cos (ω * t) ^ 2 * Real.sin (ω * t)).intervalIntegrable 0 (2 * Real.pi / ω))
  have harg : ω * (2 * Real.pi / ω) = 2 * Real.pi := mul_div_cancel₀ _ hω.ne'
  rw [hsub, harg, Real.cos_two_pi, mul_zero, Real.cos_zero]
  ring

private lemma integral_cos_fourth_period {ω : ℝ} (hω : 0 < ω) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / ω), Real.cos (ω * t) ^ 4 = 3 * Real.pi / (4 * ω) := by
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ (3 * ω * t / 8 + Real.sin (2 * ω * t) / 4 + Real.sin (4 * ω * t) / 32) / ω)
    (f' := fun t : ℝ ↦ Real.cos (ω * t) ^ 4) (a := 0) (b := 2 * Real.pi / ω)
    (fun t _ ↦ by
      have h1 : HasDerivAt (fun s ↦ 3 * ω * s / 8) (3 * ω / 8) t := by
        simpa using ((hasDerivAt_id t).const_mul (3 * ω)).div_const 8
      have h2 : HasDerivAt (fun s ↦ Real.sin (2 * ω * s) / 4)
          (Real.cos (2 * ω * t) * (2 * ω) / 4) t :=
        ((Real.hasDerivAt_sin (2 * ω * t)).comp t
          (by simpa using (hasDerivAt_id t).const_mul (2 * ω))).div_const 4
      have h3 : HasDerivAt (fun s ↦ Real.sin (4 * ω * s) / 32)
          (Real.cos (4 * ω * t) * (4 * ω) / 32) t :=
        ((Real.hasDerivAt_sin (4 * ω * t)).comp t
          (by simpa using (hasDerivAt_id t).const_mul (4 * ω))).div_const 32
      refine (((h1.add h2).add h3).div_const ω).congr_deriv ?_
      have hc2 : Real.cos (2 * ω * t) = 2 * Real.cos (ω * t) ^ 2 - 1 := by
        rw [show 2 * ω * t = 2 * (ω * t) by ring, Real.cos_two_mul]
      have hc4 : Real.cos (4 * ω * t) = 2 * (2 * Real.cos (ω * t) ^ 2 - 1) ^ 2 - 1 := by
        rw [show 4 * ω * t = 2 * (2 * ω * t) by ring, Real.cos_two_mul, hc2]
      rw [hc4, hc2]
      field_simp [hω.ne']
      ring)
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.cos (ω * t) ^ 4).intervalIntegrable
      0 (2 * Real.pi / ω))
  have harg1 : ω * (2 * Real.pi / ω) = 2 * Real.pi := mul_div_cancel₀ _ hω.ne'
  have harg2 : 2 * ω * (2 * Real.pi / ω) = 4 * Real.pi := by
    calc 2 * ω * (2 * Real.pi / ω) = 2 * (ω * (2 * Real.pi / ω)) := by ring
      _ = 2 * (2 * Real.pi) := by rw [harg1]
      _ = 4 * Real.pi := by ring
  have harg4 : 4 * ω * (2 * Real.pi / ω) = 8 * Real.pi := by
    calc 4 * ω * (2 * Real.pi / ω) = 4 * (ω * (2 * Real.pi / ω)) := by ring
      _ = 4 * (2 * Real.pi) := by rw [harg1]
      _ = 8 * Real.pi := by ring
  have hs4 : Real.sin (4 * Real.pi) = 0 := by
    rw [show (4 : ℝ) * Real.pi = 2 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_two_pi]
  have hs6 : Real.sin (6 * Real.pi) = 0 := by
    rw [show (6 : ℝ) * Real.pi = 4 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, hs4]
  have hs8 : Real.sin (8 * Real.pi) = 0 := by
    rw [show (8 : ℝ) * Real.pi = 6 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, hs6]
  simp [hsub, harg2, harg4, hs4, hs8]
  field_simp [hω.ne']
  ring

private lemma integral_cos_sin_corrector_period {ω : ℝ} (hω : 0 < ω) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / ω),
      Real.cos (ω * t) * Real.sin (ω * t) * (2 * Real.sin (ω * t) - Real.sin (2 * ω * t)) =
      -Real.pi / (2 * ω) := by
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦
      (2 * Real.sin (ω * t) ^ 3 / 3 - ω * t / 4 + Real.sin (4 * ω * t) / 16) / ω)
    (f' := fun t : ℝ ↦
      Real.cos (ω * t) * Real.sin (ω * t) * (2 * Real.sin (ω * t) - Real.sin (2 * ω * t)))
    (a := 0) (b := 2 * Real.pi / ω)
    (fun t _ ↦ by
      have hlin1 : HasDerivAt (fun s ↦ ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
      have hsin1 : HasDerivAt (fun s ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
        (Real.hasDerivAt_sin (ω * t)).comp t hlin1
      have h1 : HasDerivAt (fun s ↦ 2 * Real.sin (ω * s) ^ 3 / 3)
          (2 * (3 * Real.sin (ω * t) ^ 2 * (Real.cos (ω * t) * ω)) / 3) t :=
        (((hsin1.fun_pow 3).const_mul 2).div_const 3).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s ↦ ω * s / 4) (ω / 4) t := by
        simpa using ((hasDerivAt_id t).const_mul ω).div_const 4
      have h3 : HasDerivAt (fun s ↦ Real.sin (4 * ω * s) / 16)
          (Real.cos (4 * ω * t) * (4 * ω) / 16) t :=
        ((Real.hasDerivAt_sin (4 * ω * t)).comp t
          (by simpa using (hasDerivAt_id t).const_mul (4 * ω))).div_const 16
      refine (((h1.sub h2).add h3).div_const ω).congr_deriv ?_
      have hs2 : Real.sin (2 * ω * t) = 2 * Real.sin (ω * t) * Real.cos (ω * t) := by
        rw [show 2 * ω * t = 2 * (ω * t) by ring, Real.sin_two_mul]
      have hc4 : Real.cos (4 * ω * t) = 1 - 2 * Real.sin (2 * ω * t) ^ 2 := by
        rw [show 4 * ω * t = 2 * (2 * ω * t) by ring, Real.cos_two_mul']
        linear_combination Real.cos_sq_add_sin_sq (2 * ω * t)
      rw [hc4, hs2]
      field_simp [hω.ne']
      ring)
    ((by fun_prop : Continuous fun t : ℝ ↦
      Real.cos (ω * t) * Real.sin (ω * t) * (2 * Real.sin (ω * t) - Real.sin (2 * ω * t))
      ).intervalIntegrable 0 (2 * Real.pi / ω))
  have harg1 : ω * (2 * Real.pi / ω) = 2 * Real.pi := mul_div_cancel₀ _ hω.ne'
  have harg4 : 4 * ω * (2 * Real.pi / ω) = 8 * Real.pi := by
    calc 4 * ω * (2 * Real.pi / ω) = 4 * (ω * (2 * Real.pi / ω)) := by ring
      _ = 4 * (2 * Real.pi) := by rw [harg1]
      _ = 8 * Real.pi := by ring
  have hs4 : Real.sin (4 * Real.pi) = 0 := by
    rw [show (4 : ℝ) * Real.pi = 2 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_two_pi]
  have hs6 : Real.sin (6 * Real.pi) = 0 := by
    rw [show (6 : ℝ) * Real.pi = 4 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, hs4]
  have hs8 : Real.sin (8 * Real.pi) = 0 := by
    rw [show (8 : ℝ) * Real.pi = 6 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, hs6]
  simp [hsub, harg1, harg4, hs8]
  field_simp [hω.ne']
  ring

/-! ### Section 3: Asymptotic expansion of small-amplitude periodic Liénard orbits -/

private lemma lienard_rescaled_energy_deriv_bound {f g u v : ℝ → ℝ} {ω a Lf Cg CE M₁ s : ℝ}
    (hω : 0 < ω) (ha_pos : 0 < a) (hLf : 0 < Lf) (hCg : 0 < Cg) (hM₁_pos : 0 < M₁)
    (hCE : CE = 2 * (Lf + Cg / ω)) (haM₁ : a * M₁ ≤ 1)
    (hf_lip : ∀ z ∈ Icc (-1 : ℝ) 1, |f z| ≤ Lf * |z|)
    (hg_tay : ∀ z ∈ Icc (-1 : ℝ) 1, |g z - ω ^ 2 * z| ≤ Cg * |z| ^ 3)
    (hu_d : ∀ t : ℝ, HasDerivAt u (v t) t)
    (hv_d : ∀ t : ℝ, HasDerivAt v (-g (a * u t) / a - f (a * u t) * v t) t)
    (hE_le : ω ^ 2 * u s ^ 2 + v s ^ 2 ≤ (ω * M₁) ^ 2) :
    HasDerivAt (fun x ↦ (ω ^ 2 * u x ^ 2 + v x ^ 2) / 2)
      (deriv (fun x ↦ (ω ^ 2 * u x ^ 2 + v x ^ 2) / 2) s) s ∧
    deriv (fun x ↦ (ω ^ 2 * u x ^ 2 + v x ^ 2) / 2) s ≤
      CE * ((ω ^ 2 * u s ^ 2 + v s ^ 2) / 2) + 0 := by
  have hE_d : HasDerivAt (fun x ↦ (ω ^ 2 * u x ^ 2 + v x ^ 2) / 2)
      (v s * (ω ^ 2 * u s - g (a * u s) / a - f (a * u s) * v s)) s :=
    ((((hu_d s).fun_pow 2).const_mul (ω ^ 2)).add ((hv_d s).fun_pow 2)).div_const 2 |>.congr_deriv
      (by ring)
  refine ⟨hE_d.congr_deriv hE_d.deriv.symm, ?_⟩
  rw [hE_d.deriv]
  have hu_le : |u s| ≤ M₁ := by
    have hsq : (ω * |u s|) ^ 2 ≤ (ω * M₁) ^ 2 := by
      rw [mul_pow, sq_abs]; nlinarith [sq_nonneg (v s)]
    have : ω * |u s| ≤ ω * M₁ := by
      nlinarith [mul_nonneg hω.le (abs_nonneg (u s)), mul_nonneg hω.le hM₁_pos.le]
    exact (mul_le_mul_iff_of_pos_left hω).mp this
  have hau_mem : a * u s ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, ← abs_le, abs_mul, abs_of_pos ha_pos]
    have : a * |u s| ≤ a * M₁ := mul_le_mul_of_nonneg_left hu_le ha_pos.le
    linarith
  have ha1 : a * |u s| ≤ 1 := by
    have := abs_le.mpr hau_mem; rw [abs_mul, abs_of_pos ha_pos] at this; exact this
  have hg_bd : |ω ^ 2 * u s - g (a * u s) / a| ≤ Cg * |u s| := by
    have h1 := hg_tay (a * u s) hau_mem
    have hdiv : ω ^ 2 * u s - g (a * u s) / a = -(g (a * u s) - ω ^ 2 * (a * u s)) / a := by
      field_simp [ha_pos.ne']; ring
    rw [hdiv, abs_div, abs_neg, abs_of_pos ha_pos, div_le_iff₀ ha_pos]
    rw [abs_mul, abs_of_pos ha_pos] at h1
    have ha1_sq : (a * |u s|) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg ha_pos.le (abs_nonneg (u s))]
    calc |g (a * u s) - ω ^ 2 * (a * u s)| ≤ Cg * (a * |u s|) ^ 3 := h1
      _ = Cg * |u s| * a * (a * |u s|) ^ 2 := by ring
      _ ≤ Cg * |u s| * a * 1 := by gcongr
      _ = Cg * |u s| * a := by ring
  have hf_bd : |f (a * u s)| ≤ Lf := by
    have h1 := hf_lip (a * u s) hau_mem; rw [abs_mul, abs_of_pos ha_pos] at h1
    nlinarith [abs_nonneg (u s)]
  have hterm1 : |v s * (ω ^ 2 * u s - g (a * u s) / a)| ≤ Cg * (ω * u s ^ 2 + v s ^ 2 / ω) := by
    rw [abs_mul]
    calc |v s| * |ω ^ 2 * u s - g (a * u s) / a|
        ≤ |v s| * (Cg * |u s|) := mul_le_mul_of_nonneg_left hg_bd (abs_nonneg _)
      _ = Cg * (|u s| * |v s|) := by ring
      _ ≤ Cg * ((ω * u s ^ 2 + v s ^ 2 / ω) / 2) := by
          have hsq : 0 ≤ (Real.sqrt ω * |u s| - |v s| / Real.sqrt ω) ^ 2 := sq_nonneg _
          have hsqω : Real.sqrt ω ^ 2 = ω := Real.sq_sqrt hω.le
          have h_amgm : |u s| * |v s| ≤ (ω * u s ^ 2 + v s ^ 2 / ω) / 2 := by
            have h_exp : 0 ≤ ω * u s ^ 2 - 2 * |u s| * |v s| + v s ^ 2 / ω := by
              calc ω * u s ^ 2 - 2 * |u s| * |v s| + v s ^ 2 / ω
                  = (Real.sqrt ω * |u s| - |v s| / Real.sqrt ω) ^ 2 := by
                    rw [sub_sq, mul_pow, div_pow, hsqω, sq_abs, sq_abs]
                    field_simp [(Real.sqrt_pos.mpr hω).ne']
                _ ≥ 0 := hsq
            linarith
          gcongr
      _ ≤ Cg * (ω * u s ^ 2 + v s ^ 2 / ω) := by
          have : 0 ≤ ω * u s ^ 2 + v s ^ 2 / ω := by positivity
          nlinarith
  have hterm2 : |v s * (f (a * u s) * v s)| ≤ Lf * v s ^ 2 := by
    rw [abs_mul, abs_mul]
    calc |v s| * (|f (a * u s)| * |v s|) = |f (a * u s)| * |v s| ^ 2 := by ring
      _ ≤ Lf * |v s| ^ 2 := mul_le_mul_of_nonneg_right hf_bd (sq_nonneg _)
      _ = Lf * v s ^ 2 := by rw [sq_abs]
  have hlin_comb : v s * (ω ^ 2 * u s - g (a * u s) / a - f (a * u s) * v s) ≤
      |v s * (ω ^ 2 * u s - g (a * u s) / a)| + |v s * (f (a * u s) * v s)| := by
    have hsplit : v s * (ω ^ 2 * u s - g (a * u s) / a - f (a * u s) * v s) =
        v s * (ω ^ 2 * u s - g (a * u s) / a) - v s * (f (a * u s) * v s) := by ring
    rw [hsplit]; linarith [le_abs_self (v s * (ω ^ 2 * u s - g (a * u s) / a)),
      neg_le_abs (v s * (f (a * u s) * v s))]
  have h_alg : Cg * (ω * u s ^ 2 + v s ^ 2 / ω) + Lf * v s ^ 2 ≤
      CE * ((ω ^ 2 * u s ^ 2 + v s ^ 2) / 2) := by
    rw [hCE]
    have hdiff : (2 * (Lf + Cg / ω)) * ((ω ^ 2 * u s ^ 2 + v s ^ 2) / 2) -
        (Cg * (ω * u s ^ 2 + v s ^ 2 / ω) + Lf * v s ^ 2) = Lf * ω ^ 2 * u s ^ 2 := by
      field_simp [hω.ne']; ring
    have hpos_terms : 0 ≤ Lf * ω ^ 2 * u s ^ 2 := by positivity
    linarith
  linarith

private lemma lienard_rescaled_apriori_bound {f g u v : ℝ → ℝ} {ω a Lf Cg CE M₀ T : ℝ}
    (hω : 0 < ω) (ha_pos : 0 < a) (hLf : 0 < Lf) (hCg : 0 < Cg) (hT : 0 < T)
    (hCE : CE = 2 * (Lf + Cg / ω)) (hM₀ : M₀ = Real.exp (CE * T / 2))
    (ha_bound : a * (M₀ + 1) ≤ 1)
    (hf_lip : ∀ z ∈ Icc (-1 : ℝ) 1, |f z| ≤ Lf * |z|)
    (hg_tay : ∀ z ∈ Icc (-1 : ℝ) 1, |g z - ω ^ 2 * z| ≤ Cg * |z| ^ 3)
    (hu_d : ∀ t : ℝ, HasDerivAt u (v t) t)
    (hv_d : ∀ t : ℝ, HasDerivAt v (-g (a * u t) / a - f (a * u t) * v t) t)
    (hu0 : u 0 = 1) (hv0 : v 0 = 0) :
    ∀ t ∈ Icc 0 T, |u t| ≤ M₀ ∧ |v t| ≤ ω * M₀ := by
  have hCE_pos : 0 < CE := by rw [hCE]; positivity
  have hM₀_gt : 1 < M₀ := by rw [hM₀]; exact Real.one_lt_exp_iff.mpr (by positivity)
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans hM₀_gt
  let M₁ : ℝ := M₀ + 1
  have hM₁_gt : M₀ < M₁ := lt_add_one M₀
  have hM₁_pos : 0 < M₁ := by positivity
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun s ↦ (hu_d s).continuousAt
  have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun s ↦ (hv_d s).continuousAt
  have hE_cont : Continuous fun t : ℝ ↦ ω ^ 2 * u t ^ 2 + v t ^ 2 :=
    (continuous_const.mul (hu_cont.pow 2)).add (hv_cont.pow 2)
  have hub_all : ∀ t ∈ Icc 0 T, ω ^ 2 * u t ^ 2 + v t ^ 2 ≤ (ω * M₁) ^ 2 := by
    by_contra hnot
    push Not at hnot
    let S_bad : Set ℝ := { t ∈ Icc 0 T | (ω * M₁) ^ 2 ≤ ω ^ 2 * u t ^ 2 + v t ^ 2 }
    have hS_ne : S_bad.Nonempty := by obtain ⟨t, ht, hgt⟩ := hnot; exact ⟨t, ht, hgt.le⟩
    let t_star : ℝ := sInf S_bad
    have hE_closed : IsClosed S_bad := isClosed_Icc.inter (isClosed_le continuous_const hE_cont)
    have ht_star_mem : t_star ∈ S_bad :=
      hE_closed.csInf_mem hS_ne ⟨0, fun t (ht : t ∈ S_bad) ↦ ht.1.1⟩
    have ht_star_pos : 0 < t_star := by
      refine lt_of_le_of_ne ht_star_mem.1.1 fun h0 ↦ ?_
      have hge := ht_star_mem.2
      rw [← h0, hu0, hv0] at hge
      dsimp only [M₁] at hge
      have hlt : ω ^ 2 < (ω * (M₀ + 1)) ^ 2 := by
        calc ω ^ 2 = ω ^ 2 * 1 ^ 2 := by ring
          _ < ω ^ 2 * (M₀ + 1) ^ 2 := by gcongr; linarith
          _ = (ω * (M₀ + 1)) ^ 2 := by ring
      linarith
    have hprev : ∀ s ∈ Icc 0 t_star, ω ^ 2 * u s ^ 2 + v s ^ 2 ≤ (ω * M₁) ^ 2 := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hslt
      · have hlt_open : ∀ τ ∈ Ioo 0 t_star, ω ^ 2 * u τ ^ 2 + v τ ^ 2 ≤ (ω * M₁) ^ 2 := by
          intro τ hτ
          by_contra hgt
          push Not at hgt
          have hle := csInf_le ⟨0, fun t (ht : t ∈ S_bad) ↦ ht.1.1⟩
            (⟨⟨hτ.1.le, hτ.2.le.trans ht_star_mem.1.2⟩, hgt.le⟩ : τ ∈ S_bad)
          linarith [hτ.2]
        have hcl : t_star ∈ closure (Ioo 0 t_star) := by
          rw [closure_Ioo ht_star_pos.ne]
          exact right_mem_Icc.mpr ht_star_pos.le
        exact isClosed_le hE_cont continuous_const |>.closure_subset_iff.mpr hlt_open hcl
      · by_contra hgt
        push Not at hgt
        have hle := csInf_le ⟨0, fun t (ht : t ∈ S_bad) ↦ ht.1.1⟩
          (⟨⟨hs.1, hs.2.trans ht_star_mem.1.2⟩, hgt.le⟩ : s ∈ S_bad)
        linarith
    have hstep : ∀ s ∈ Icc 0 t_star,
        HasDerivAt (fun x ↦ (ω ^ 2 * u x ^ 2 + v x ^ 2) / 2)
          (deriv (fun x ↦ (ω ^ 2 * u x ^ 2 + v x ^ 2) / 2) s) s ∧
        deriv (fun x ↦ (ω ^ 2 * u x ^ 2 + v x ^ 2) / 2) s ≤
          CE * ((ω ^ 2 * u s ^ 2 + v s ^ 2) / 2) + 0 := fun s hs ↦
      lienard_rescaled_energy_deriv_bound hω ha_pos hLf hCg hM₁_pos hCE ha_bound hf_lip hg_tay
        hu_d hv_d (hprev s hs)
    have hb := energy_bound_of_deriv_le hCE_pos.le le_rfl (hE_cont.div_const 2).continuousOn
      (fun s hs ↦ (hstep s (Ioo_subset_Icc_self hs)).1)
      (fun s hs ↦ (hstep s (Ioo_subset_Icc_self hs)).2)
      (right_mem_Icc.mpr ht_star_pos.le)
    rw [hu0, hv0] at hb
    have hexp_le : Real.exp (CE * t_star) ≤ Real.exp (CE * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_star_mem.1.2 hCE_pos.le)
    have hM_sq : M₀ ^ 2 = Real.exp (CE * T) := by rw [hM₀, ← Real.exp_nat_mul]; congr 1; ring
    have hfin : ω ^ 2 * u t_star ^ 2 + v t_star ^ 2 ≤ (ω * M₀) ^ 2 := by
      have h0 : 0 ≤ (ω ^ 2 * 1 ^ 2 + 0 ^ 2) / 2 + 0 * t_star := by positivity
      have h1 := hb.trans (mul_le_mul_of_nonneg_left hexp_le h0); nlinarith [hM_sq]
    have hlt_M₁ : (ω * M₀) ^ 2 < (ω * M₁) ^ 2 := by nlinarith [sq_pos_of_pos hω]
    linarith [ht_star_mem.2]
  have hstep_all : ∀ s ∈ Icc 0 T,
      HasDerivAt (fun x ↦ (ω ^ 2 * u x ^ 2 + v x ^ 2) / 2)
        (deriv (fun x ↦ (ω ^ 2 * u x ^ 2 + v x ^ 2) / 2) s) s ∧
      deriv (fun x ↦ (ω ^ 2 * u x ^ 2 + v x ^ 2) / 2) s ≤
        CE * ((ω ^ 2 * u s ^ 2 + v s ^ 2) / 2) + 0 := fun s hs ↦
    lienard_rescaled_energy_deriv_bound hω ha_pos hLf hCg hM₁_pos hCE ha_bound hf_lip hg_tay
      hu_d hv_d (hub_all s hs)
  have hM_sq_all : M₀ ^ 2 = Real.exp (CE * T) := by
    rw [hM₀, ← Real.exp_nat_mul]; congr 1; ring
  intro t ht
  have hb_t := energy_bound_of_deriv_le hCE_pos.le le_rfl (hE_cont.div_const 2).continuousOn
    (fun s hs ↦ (hstep_all s (Ioo_subset_Icc_self hs)).1)
    (fun s hs ↦ (hstep_all s (Ioo_subset_Icc_self hs)).2) ht
  rw [hu0, hv0] at hb_t
  have hexp_t : Real.exp (CE * t) ≤ Real.exp (CE * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hCE_pos.le)
  have hfin_t : ω ^ 2 * u t ^ 2 + v t ^ 2 ≤ (ω * M₀) ^ 2 := by
    have h0 : 0 ≤ (ω ^ 2 * 1 ^ 2 + 0 ^ 2) / 2 + 0 * T := by nlinarith [sq_nonneg ω]
    have h1 := hb_t.trans (mul_le_mul_of_nonneg_left hexp_t h0); nlinarith [hM_sq_all]
  refine ⟨?_, ?_⟩
  · have hsq : ω ^ 2 * |u t| ^ 2 ≤ (ω * M₀) ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg (v t)]
    have hle : ω * |u t| ≤ ω * M₀ := by
      rw [mul_pow] at hsq
      nlinarith [mul_nonneg hω.le (abs_nonneg (u t)), mul_nonneg hω.le hM₀_pos.le]
    exact (mul_le_mul_iff_of_pos_left hω).mp hle
  · have hsq : |v t| ^ 2 ≤ (ω * M₀) ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg ω, sq_nonneg (u t)]
    nlinarith [abs_nonneg (v t), mul_nonneg hω.le hM₀_pos.le]

private lemma lienard_rescaled_firstOrder_bound {f g u v : ℝ → ℝ} {ω a Lf Cg M₀ K₁ R₁ T : ℝ}
    (hω : 0 < ω) (ha_pos : 0 < a) (hLf : 0 < Lf) (hCg : 0 < Cg) (hT : 0 < T) (hM₀ : 1 ≤ M₀)
    (haM : a * M₀ ≤ 1)
    (hK₁ : K₁ = (Lf * ω + Cg * M₀) * M₀ ^ 2)
    (hR₁ : R₁ = Real.sqrt (2 * (K₁ ^ 2 / 2 * T) * Real.exp T) / ω)
    (hf_lip : ∀ z ∈ Icc (-1 : ℝ) 1, |f z| ≤ Lf * |z|)
    (hg_tay : ∀ z ∈ Icc (-1 : ℝ) 1, |g z - ω ^ 2 * z| ≤ Cg * |z| ^ 3)
    (hu_d : ∀ t : ℝ, HasDerivAt u (v t) t)
    (hv_d : ∀ t : ℝ, HasDerivAt v (-g (a * u t) / a - f (a * u t) * v t) t)
    (hu0 : u 0 = 1) (hv0 : v 0 = 0)
    (hu_b : ∀ t ∈ Icc 0 T, |u t| ≤ M₀) (hv_b : ∀ t ∈ Icc 0 T, |v t| ≤ ω * M₀) :
    ∀ t ∈ Icc 0 T,
      |u t - Real.cos (ω * t)| ≤ R₁ * a ∧ |v t + ω * Real.sin (ω * t)| ≤ ω * R₁ * a := by
  have hK₁_nn : 0 ≤ K₁ := by rw [hK₁]; positivity
  let d₁ : ℝ → ℝ := fun t ↦ u t - Real.cos (ω * t)
  let d₂ : ℝ → ℝ := fun t ↦ v t + ω * Real.sin (ω * t)
  let F₁ : ℝ → ℝ := fun t ↦ ω ^ 2 * u t - g (a * u t) / a - f (a * u t) * v t
  have hd₁_d : ∀ t : ℝ, HasDerivAt d₁ (d₂ t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s ↦ ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
    have hcos : HasDerivAt (fun s ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
      (Real.hasDerivAt_cos (ω * t)).comp t hlin
    refine ((hu_d t).sub hcos).congr_deriv ?_; dsimp only [d₂]; ring
  have hd₂_d : ∀ t : ℝ, HasDerivAt d₂ (-ω ^ 2 * d₁ t + F₁ t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s ↦ ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
    have hsin : HasDerivAt (fun s ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
      (Real.hasDerivAt_sin (ω * t)).comp t hlin
    refine ((hv_d t).add (hsin.const_mul ω)).congr_deriv ?_; dsimp only [d₁, F₁]; ring
  have hF₁_bd : ∀ t ∈ Icc 0 T, |F₁ t| ≤ K₁ * a := fun t ht ↦ by
    have hu_t := hu_b t ht; have hv_t := hv_b t ht
    have hau_mem : a * u t ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, ← abs_le, abs_mul, abs_of_pos ha_pos]
      have : a * |u t| ≤ a * M₀ := mul_le_mul_of_nonneg_left hu_t ha_pos.le
      linarith
    have ha_le1 : a ≤ 1 := by nlinarith
    have hg_b : |ω ^ 2 * u t - g (a * u t) / a| ≤ Cg * M₀ ^ 3 * a := by
      have h1 := hg_tay (a * u t) hau_mem; rw [abs_mul, abs_of_pos ha_pos] at h1
      have hdiv : ω ^ 2 * u t - g (a * u t) / a = -(g (a * u t) - ω ^ 2 * (a * u t)) / a := by
        field_simp [ha_pos.ne']; ring
      rw [hdiv, abs_div, abs_neg, abs_of_pos ha_pos, div_le_iff₀ ha_pos]
      have ha2 : a ^ 2 ≤ 1 := by nlinarith
      calc |g (a * u t) - ω ^ 2 * (a * u t)| ≤ Cg * (a * |u t|) ^ 3 := h1
        _ = Cg * |u t| ^ 3 * a * a * a := by ring
        _ ≤ Cg * M₀ ^ 3 * 1 * a * a := by gcongr
        _ = Cg * M₀ ^ 3 * a * a := by ring
    have hf_b : |f (a * u t) * v t| ≤ Lf * ω * M₀ ^ 2 * a := by
      have h1 := hf_lip (a * u t) hau_mem; rw [abs_mul, abs_of_pos ha_pos] at h1; rw [abs_mul]
      calc |f (a * u t)| * |v t| ≤ (Lf * (a * |u t|)) * (ω * M₀) :=
            mul_le_mul h1 hv_t (abs_nonneg _) (by positivity)
        _ ≤ (Lf * (a * M₀)) * (ω * M₀) := by gcongr
        _ = Lf * ω * M₀ ^ 2 * a := by ring
    have htri : |F₁ t| ≤ |ω ^ 2 * u t - g (a * u t) / a| + |f (a * u t) * v t| := by
      dsimp only [F₁]; exact abs_sub _ _
    rw [hK₁]
    linarith [show (Lf * ω + Cg * M₀) * M₀ ^ 2 * a =
      Cg * M₀ ^ 3 * a + Lf * ω * M₀ ^ 2 * a by ring]
  intro t ht
  have hb := osc_energy_bound_of_forced_ode (by positivity) hT.le hd₁_d hd₂_d hF₁_bd ht
  have hd10 : d₁ 0 = 0 := by simp [d₁, hu0]
  have hd20 : d₂ 0 = 0 := by simp [d₂, hv0]
  rw [hd10, hd20] at hb
  have hd_energy : (ω ^ 2 * d₁ t ^ 2 + d₂ t ^ 2) / 2 ≤ ((K₁ * a) ^ 2 / 2 * T) * Real.exp T := by
    simpa using hb
  refine ⟨?_, ?_⟩
  · have hsq : (ω * |d₁ t|) ^ 2 ≤ (Real.sqrt (2 * (K₁ ^ 2 / 2 * T) * Real.exp T) * a) ^ 2 := by
      rw [mul_pow, sq_abs, mul_pow, Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg (d₂ t)]
    have hle : ω * |d₁ t| ≤ Real.sqrt (2 * (K₁ ^ 2 / 2 * T) * Real.exp T) * a := by
      nlinarith [mul_nonneg hω.le (abs_nonneg (d₁ t)),
        mul_nonneg (Real.sqrt_nonneg (2 * (K₁ ^ 2 / 2 * T) * Real.exp T)) ha_pos.le]
    dsimp only [d₁] at hle
    rw [hR₁, div_mul_eq_mul_div, le_div_iff₀ hω, mul_comm]; exact hle
  · have hsq : |d₂ t| ^ 2 ≤ (Real.sqrt (2 * (K₁ ^ 2 / 2 * T) * Real.exp T) * a) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg ω, sq_nonneg (d₁ t)]
    have hle : |d₂ t| ≤ Real.sqrt (2 * (K₁ ^ 2 / 2 * T) * Real.exp T) * a := by
      nlinarith [abs_nonneg (d₂ t),
        mul_nonneg (Real.sqrt_nonneg (2 * (K₁ ^ 2 / 2 * T) * Real.exp T)) ha_pos.le]
    dsimp only [d₂] at hle
    rw [hR₁, show ω * (Real.sqrt (2 * (K₁ ^ 2 / 2 * T) * Real.exp T) / ω) * a =
      Real.sqrt (2 * (K₁ ^ 2 / 2 * T) * Real.exp T) * a by field_simp [hω.ne']]
    exact hle

private lemma lienard_rescaled_secondOrder_bound {f g u v : ℝ → ℝ}
    {ω a α₁ Cf Cg M₀ R₁ K₂ R₂ T : ℝ}
    (hω : 0 < ω) (ha_pos : 0 < a) (hCf : 0 < Cf) (hCg : 0 < Cg) (hT : 0 < T) (hM₀ : 1 ≤ M₀)
    (haM : a * M₀ ≤ 1)
    (hK₂ : K₂ = |α₁| * (ω * M₀ * R₁ + R₁ * ω) + (Cf * ω + Cg * M₀) * M₀ ^ 2 * (1 + M₀))
    (hR₂ : R₂ = Real.sqrt (2 * (K₂ ^ 2 / 2 * T) * Real.exp T) / ω)
    (hf_tay : ∀ z ∈ Icc (-1 : ℝ) 1, |f z - α₁ * z| ≤ Cf * z ^ 2)
    (hg_tay : ∀ z ∈ Icc (-1 : ℝ) 1, |g z - ω ^ 2 * z| ≤ Cg * |z| ^ 3)
    (hu_d : ∀ t : ℝ, HasDerivAt u (v t) t)
    (hv_d : ∀ t : ℝ, HasDerivAt v (-g (a * u t) / a - f (a * u t) * v t) t)
    (hu0 : u 0 = 1) (hv0 : v 0 = 0)
    (hu_b : ∀ t ∈ Icc 0 T, |u t| ≤ M₀) (hv_b : ∀ t ∈ Icc 0 T, |v t| ≤ ω * M₀)
    (hd₁_b : ∀ t ∈ Icc 0 T, |u t - Real.cos (ω * t)| ≤ R₁ * a)
    (hd₂_b : ∀ t ∈ Icc 0 T, |v t + ω * Real.sin (ω * t)| ≤ ω * R₁ * a) :
    ∀ t ∈ Icc 0 T,
      |(u t - Real.cos (ω * t)) / a -
          (α₁ / (6 * ω)) * (2 * Real.sin (ω * t) - Real.sin (2 * ω * t))| ≤ R₂ * a ∧
        |(v t + ω * Real.sin (ω * t)) / a -
          (α₁ / 3) * (Real.cos (ω * t) - Real.cos (2 * ω * t))| ≤ ω * R₂ * a := by
  have hR₁_nn : 0 ≤ R₁ := by
    have h0 := hd₁_b 0 (left_mem_Icc.mpr hT.le); nlinarith [abs_nonneg (u 0 - Real.cos (ω * 0))]
  have hK₂_nn : 0 ≤ K₂ := by rw [hK₂]; positivity
  let d₁ : ℝ → ℝ := fun t ↦ u t - Real.cos (ω * t)
  let d₂ : ℝ → ℝ := fun t ↦ v t + ω * Real.sin (ω * t)
  let F₁ : ℝ → ℝ := fun t ↦ ω ^ 2 * u t - g (a * u t) / a - f (a * u t) * v t
  let w₀ : ℝ → ℝ := fun t ↦ (α₁ / (6 * ω)) * (2 * Real.sin (ω * t) - Real.sin (2 * ω * t))
  let w₀' : ℝ → ℝ := fun t ↦ (α₁ / 3) * (Real.cos (ω * t) - Real.cos (2 * ω * t))
  let e₁ : ℝ → ℝ := fun t ↦ d₁ t / a - w₀ t
  let e₂ : ℝ → ℝ := fun t ↦ d₂ t / a - w₀' t
  let F₂ : ℝ → ℝ := fun t ↦ F₁ t / a - α₁ * ω * Real.cos (ω * t) * Real.sin (ω * t)
  have hd₁_d : ∀ t : ℝ, HasDerivAt d₁ (d₂ t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s ↦ ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
    have hcos : HasDerivAt (fun s ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
      (Real.hasDerivAt_cos (ω * t)).comp t hlin
    refine ((hu_d t).sub hcos).congr_deriv ?_; dsimp only [d₂]; ring
  have hd₂_d : ∀ t : ℝ, HasDerivAt d₂ (-ω ^ 2 * d₁ t + F₁ t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s ↦ ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
    have hsin : HasDerivAt (fun s ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
      (Real.hasDerivAt_sin (ω * t)).comp t hlin
    refine ((hv_d t).add (hsin.const_mul ω)).congr_deriv ?_; dsimp only [d₁, F₁]; ring
  have hw₀_d : ∀ t : ℝ, HasDerivAt w₀ (w₀' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ 2 * Real.sin (ω * s)) (2 * (Real.cos (ω * t) * ω)) t :=
      ((Real.hasDerivAt_sin (ω * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul ω)).const_mul 2
    have h2 : HasDerivAt (fun s ↦ Real.sin (2 * ω * s)) (Real.cos (2 * ω * t) * (2 * ω)) t :=
      (Real.hasDerivAt_sin (2 * ω * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul (2 * ω))
    refine ((h1.sub h2).const_mul (α₁ / (6 * ω))).congr_deriv ?_
    dsimp only [w₀']; field_simp [hω.ne']; ring
  have hw₀'_d : ∀ t : ℝ,
      HasDerivAt w₀' (-ω ^ 2 * w₀ t + α₁ * ω * Real.cos (ω * t) * Real.sin (ω * t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
      (Real.hasDerivAt_cos (ω * t)).comp t (by simpa using (hasDerivAt_id t).const_mul ω)
    have h2 : HasDerivAt (fun s ↦ Real.cos (2 * ω * s)) (-Real.sin (2 * ω * t) * (2 * ω)) t :=
      (Real.hasDerivAt_cos (2 * ω * t)).comp t (by simpa using (hasDerivAt_id t).const_mul (2 * ω))
    refine ((h1.sub h2).const_mul (α₁ / 3)).congr_deriv ?_
    have hs2 : Real.sin (2 * ω * t) = 2 * Real.sin (ω * t) * Real.cos (ω * t) := by
      rw [show 2 * ω * t = 2 * (ω * t) by ring, Real.sin_two_mul]
    dsimp only [w₀]; rw [hs2]; field_simp [hω.ne']; ring
  have he₁_d : ∀ t : ℝ, HasDerivAt e₁ (e₂ t) t := fun t ↦
    ((hd₁_d t).div_const a).sub (hw₀_d t)
  have he₂_d : ∀ t : ℝ, HasDerivAt e₂ (-ω ^ 2 * e₁ t + F₂ t) t := fun t ↦
    (((hd₂_d t).div_const a).sub (hw₀'_d t)).congr_deriv (by
      dsimp only [e₁, F₂]; field_simp [ha_pos.ne']; ring)
  have hF₂_bd : ∀ t ∈ Icc 0 T, |F₂ t| ≤ K₂ * a := fun t ht ↦ by
    have hu_t := hu_b t ht; have hv_t := hv_b t ht
    have hd1_t := hd₁_b t ht; have hd2_t := hd₂_b t ht
    have hau_mem : a * u t ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, ← abs_le, abs_mul, abs_of_pos ha_pos]
      have : a * |u t| ≤ a * M₀ := mul_le_mul_of_nonneg_left hu_t ha_pos.le
      linarith
    have hg_b : |(ω ^ 2 * u t - g (a * u t) / a) / a| ≤ Cg * M₀ ^ 3 * a := by
      have h1 := hg_tay (a * u t) hau_mem; rw [abs_mul, abs_of_pos ha_pos] at h1
      have hdiv : (ω ^ 2 * u t - g (a * u t) / a) / a =
          -(g (a * u t) - ω ^ 2 * (a * u t)) / a ^ 2 := by field_simp [ha_pos.ne']; ring
      rw [hdiv, abs_div, abs_neg, abs_pow, abs_of_pos ha_pos, div_le_iff₀ (sq_pos_of_pos ha_pos)]
      calc |g (a * u t) - ω ^ 2 * (a * u t)| ≤ Cg * (a * |u t|) ^ 3 := h1
        _ = Cg * |u t| ^ 3 * a * a ^ 2 := by ring
        _ ≤ Cg * M₀ ^ 3 * a * a ^ 2 := by gcongr
    have hf_rem : |(f (a * u t) - α₁ * (a * u t)) * v t / a| ≤ Cf * ω * M₀ ^ 3 * a := by
      have h1 := hf_tay (a * u t) hau_mem
      rw [abs_div, abs_mul, abs_of_pos ha_pos, div_le_iff₀ ha_pos]
      calc |f (a * u t) - α₁ * (a * u t)| * |v t|
          ≤ (Cf * (a * u t) ^ 2) * (ω * M₀) := mul_le_mul h1 hv_t (abs_nonneg _) (by positivity)
        _ = Cf * ω * M₀ * u t ^ 2 * a * a := by ring
        _ ≤ Cf * ω * M₀ * M₀ ^ 2 * a * a := by
            have husq : u t ^ 2 ≤ M₀ ^ 2 := by
              rw [← sq_abs (u t)]; exact pow_le_pow_left₀ (abs_nonneg _) hu_t 2
            gcongr
        _ = Cf * ω * M₀ ^ 3 * a * a := by ring
    have hquad_diff : |α₁ * u t * v t + α₁ * ω * Real.cos (ω * t) * Real.sin (ω * t)| ≤
        |α₁| * (ω * M₀ * R₁ + R₁ * ω) * a := by
      have hid : α₁ * u t * v t + α₁ * ω * Real.cos (ω * t) * Real.sin (ω * t) =
          α₁ * (d₁ t * v t + Real.cos (ω * t) * d₂ t) := by dsimp only [d₁, d₂]; ring
      rw [hid, abs_mul]
      have hinner : |d₁ t * v t + Real.cos (ω * t) * d₂ t| ≤ (ω * M₀ * R₁ + R₁ * ω) * a := by
        calc |d₁ t * v t + Real.cos (ω * t) * d₂ t|
            ≤ |d₁ t| * |v t| + |Real.cos (ω * t)| * |d₂ t| :=
              (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
          _ ≤ (R₁ * a) * (ω * M₀) + 1 * (ω * R₁ * a) := by
              gcongr
              exact Real.abs_cos_le_one _
          _ = (ω * M₀ * R₁ + R₁ * ω) * a := by ring
      calc |α₁| * |d₁ t * v t + Real.cos (ω * t) * d₂ t|
          ≤ |α₁| * ((ω * M₀ * R₁ + R₁ * ω) * a) := mul_le_mul_of_nonneg_left hinner (abs_nonneg _)
        _ = |α₁| * (ω * M₀ * R₁ + R₁ * ω) * a := by ring
    have hsplit : F₂ t =
        (ω ^ 2 * u t - g (a * u t) / a) / a -
        (f (a * u t) - α₁ * (a * u t)) * v t / a -
        (α₁ * u t * v t + α₁ * ω * Real.cos (ω * t) * Real.sin (ω * t)) := by
      dsimp only [F₂, F₁]; field_simp [ha_pos.ne']; ring
    have htri : |F₂ t| ≤
        |(ω ^ 2 * u t - g (a * u t) / a) / a| +
        |(f (a * u t) - α₁ * (a * u t)) * v t / a| +
        |α₁ * u t * v t + α₁ * ω * Real.cos (ω * t) * Real.sin (ω * t)| := by
      rw [hsplit]
      have h1 := abs_sub ((ω ^ 2 * u t - g (a * u t) / a) / a -
          (f (a * u t) - α₁ * (a * u t)) * v t / a)
        (α₁ * u t * v t + α₁ * ω * Real.cos (ω * t) * Real.sin (ω * t))
      have h2 := abs_sub ((ω ^ 2 * u t - g (a * u t) / a) / a)
        ((f (a * u t) - α₁ * (a * u t)) * v t / a)
      linarith
    have hM3 : M₀ ^ 3 ≤ M₀ ^ 2 * (1 + M₀) := by nlinarith [sq_nonneg M₀]
    rw [hK₂]
    calc |F₂ t| ≤ Cg * M₀ ^ 3 * a + Cf * ω * M₀ ^ 3 * a +
          |α₁| * (ω * M₀ * R₁ + R₁ * ω) * a := by linarith
      _ = |α₁| * (ω * M₀ * R₁ + R₁ * ω) * a + (Cf * ω + Cg) * M₀ ^ 3 * a := by ring
      _ ≤ |α₁| * (ω * M₀ * R₁ + R₁ * ω) * a + (Cf * ω + Cg * M₀) * M₀ ^ 3 * a := by
          gcongr; nlinarith
      _ ≤ |α₁| * (ω * M₀ * R₁ + R₁ * ω) * a +
          (Cf * ω + Cg * M₀) * (M₀ ^ 2 * (1 + M₀)) * a := by gcongr
      _ = (|α₁| * (ω * M₀ * R₁ + R₁ * ω) +
          (Cf * ω + Cg * M₀) * M₀ ^ 2 * (1 + M₀)) * a := by ring
  intro t ht
  have hb := osc_energy_bound_of_forced_ode (by positivity) hT.le he₁_d he₂_d hF₂_bd ht
  have he10 : e₁ 0 = 0 := by simp [e₁, w₀, d₁, hu0]
  have he20 : e₂ 0 = 0 := by simp [e₂, w₀', d₂, hv0]
  rw [he10, he20] at hb
  have he_energy : (ω ^ 2 * e₁ t ^ 2 + e₂ t ^ 2) / 2 ≤ ((K₂ * a) ^ 2 / 2 * T) * Real.exp T := by
    simpa using hb
  refine ⟨?_, ?_⟩
  · have hsq : (ω * |e₁ t|) ^ 2 ≤ (Real.sqrt (2 * (K₂ ^ 2 / 2 * T) * Real.exp T) * a) ^ 2 := by
      rw [mul_pow, sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
      have hnn : 0 ≤ e₂ t ^ 2 := sq_nonneg _; linarith
    have hle : ω * |e₁ t| ≤ Real.sqrt (2 * (K₂ ^ 2 / 2 * T) * Real.exp T) * a := by
      by_contra hlt; push Not at hlt
      have hlt2 : (Real.sqrt (2 * (K₂ ^ 2 / 2 * T) * Real.exp T) * a) ^ 2 < (ω * |e₁ t|) ^ 2 :=
        pow_lt_pow_left₀ hlt (by positivity) two_ne_zero
      linarith
    dsimp only [e₁, d₁, w₀] at hle
    rw [hR₂, show Real.sqrt (2 * (K₂ ^ 2 / 2 * T) * Real.exp T) / ω * a =
      (Real.sqrt (2 * (K₂ ^ 2 / 2 * T) * Real.exp T) * a) / ω by ring, le_div_iff₀ hω, mul_comm]
    exact hle
  · have hsq : |e₂ t| ^ 2 ≤ (Real.sqrt (2 * (K₂ ^ 2 / 2 * T) * Real.exp T) * a) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
      have hnn : 0 ≤ ω ^ 2 * e₁ t ^ 2 := by positivity
      linarith
    have hle : |e₂ t| ≤ Real.sqrt (2 * (K₂ ^ 2 / 2 * T) * Real.exp T) * a := by
      by_contra hlt; push Not at hlt
      have hlt2 : (Real.sqrt (2 * (K₂ ^ 2 / 2 * T) * Real.exp T) * a) ^ 2 < |e₂ t| ^ 2 :=
        pow_lt_pow_left₀ hlt (by positivity) two_ne_zero
      linarith
    dsimp only [e₂, d₂, w₀'] at hle
    rw [hR₂, show ω * (Real.sqrt (2 * (K₂ ^ 2 / 2 * T) * Real.exp T) / ω) * a =
      Real.sqrt (2 * (K₂ ^ 2 / 2 * T) * Real.exp T) * a by field_simp [hω.ne']]
    exact hle

private lemma lienard_rescaled_fourier_residual {f g u v : ℝ → ℝ}
    {ω a α₁ α₂ g3 Cf₃ M₀ R₁ R₂ ε δ_ε Δ C_rem T : ℝ}
    (hω : 0 < ω) (ha_pos : 0 < a) (hCf₃ : 0 < Cf₃) (hε : 0 < ε) (hM₀ : 1 ≤ M₀)
    (hT : T = 2 * Real.pi / ω)
    (haM1 : a * M₀ ≤ 1) (haMδ : a * M₀ ≤ δ_ε)
    (hΔ : Δ = |2 * α₁ ^ 2 - 3 * g3| * Real.pi / (24 * ω))
    (hC_rem : C_rem = Cf₃ * ω * M₀ ^ 4 +
      |α₂| * ω * R₁ * (2 * M₀ ^ 2 + 1) +
      |α₁| * (2 * ω * M₀ * R₂ + |α₁| * R₁ / 2 + ω * R₂) +
      |g3 / 6| * (3 * M₀ ^ 2 * R₁))
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf₃_tay : ∀ z ∈ Icc (-1 : ℝ) 1, |f z - α₁ * z - α₂ * z ^ 2| ≤ Cf₃ * |z| ^ 3)
    (hg_rem : ∀ z : ℝ, |z| ≤ δ_ε → |g z - ω ^ 2 * z - (g3 / 6) * z ^ 3| ≤ ε * |z| ^ 3)
    (hu_d : ∀ t : ℝ, HasDerivAt u (v t) t)
    (hv_d : ∀ t : ℝ, HasDerivAt v (-g (a * u t) / a - f (a * u t) * v t) t)
    (hv0 : v 0 = 0) (hv_per : v T = v 0)
    (hu_b : ∀ t ∈ Icc 0 T, |u t| ≤ M₀) (hv_b : ∀ t ∈ Icc 0 T, |v t| ≤ ω * M₀)
    (hd₁_b : ∀ t ∈ Icc 0 T, |u t - Real.cos (ω * t)| ≤ R₁ * a)
    (hd₂_b : ∀ t ∈ Icc 0 T, |v t + ω * Real.sin (ω * t)| ≤ ω * R₁ * a)
    (he₁_b : ∀ t ∈ Icc 0 T,
      |(u t - Real.cos (ω * t)) / a -
          (α₁ / (6 * ω)) * (2 * Real.sin (ω * t) - Real.sin (2 * ω * t))| ≤ R₂ * a)
    (he₂_b : ∀ t ∈ Icc 0 T,
      |(v t + ω * Real.sin (ω * t)) / a -
          (α₁ / 3) * (Real.cos (ω * t) - Real.cos (2 * ω * t))| ≤ ω * R₂ * a) :
    Δ ≤ (ε * M₀ ^ 3 + C_rem * a) * T := by
  have hT_pos : 0 < T := by rw [hT]; positivity
  have hωT : ω * T = 2 * Real.pi := by rw [hT]; exact mul_div_cancel₀ _ hω.ne'
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun s ↦ (hu_d s).continuousAt
  have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun s ↦ (hv_d s).continuousAt
  have hR₁_nn : 0 ≤ R₁ := by
    have h0 := hd₁_b 0 (left_mem_Icc.mpr hT_pos.le)
    nlinarith [abs_nonneg (u 0 - Real.cos (ω * 0))]
  have hR₂_nn : 0 ≤ R₂ := by
    have h0 := he₁_b 0 (left_mem_Icc.mpr hT_pos.le)
    nlinarith [abs_nonneg ((u 0 - Real.cos (ω * 0)) / a -
      (α₁ / (6 * ω)) * (2 * Real.sin (ω * 0) - Real.sin (2 * ω * 0)))]
  have hC_nn : 0 ≤ C_rem := by rw [hC_rem]; positivity
  let β₃ : ℝ := g3 / 6
  let d₁ : ℝ → ℝ := fun t ↦ u t - Real.cos (ω * t)
  let d₂ : ℝ → ℝ := fun t ↦ v t + ω * Real.sin (ω * t)
  let w₀ : ℝ → ℝ := fun t ↦ (α₁ / (6 * ω)) * (2 * Real.sin (ω * t) - Real.sin (2 * ω * t))
  let w₀' : ℝ → ℝ := fun t ↦ (α₁ / 3) * (Real.cos (ω * t) - Real.cos (2 * ω * t))
  let e₁ : ℝ → ℝ := fun t ↦ d₁ t / a - w₀ t
  let e₂ : ℝ → ℝ := fun t ↦ d₂ t / a - w₀' t
  have hw₀_d : ∀ t : ℝ, HasDerivAt w₀ (w₀' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ 2 * Real.sin (ω * s)) (2 * (Real.cos (ω * t) * ω)) t :=
      ((Real.hasDerivAt_sin (ω * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul ω)).const_mul 2
    have h2 : HasDerivAt (fun s ↦ Real.sin (2 * ω * s)) (Real.cos (2 * ω * t) * (2 * ω)) t :=
      (Real.hasDerivAt_sin (2 * ω * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul (2 * ω))
    refine ((h1.sub h2).const_mul (α₁ / (6 * ω))).congr_deriv ?_
    dsimp only [w₀']; field_simp [hω.ne']; ring
  have hw₀_T : w₀ T = 0 := by
    dsimp only [w₀]
    have h2 : 2 * ω * T = 4 * Real.pi := by linarith
    have hs4 : Real.sin (4 * Real.pi) = 0 := by
      rw [show (4 : ℝ) * Real.pi = 2 * Real.pi + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_two_pi]
    rw [hωT, h2, Real.sin_two_pi, hs4]
    ring
  have hw₀_bd : ∀ t : ℝ, |w₀ t| ≤ |α₁| / (2 * ω) := fun t ↦ by
    dsimp only [w₀]
    have htrig : |2 * Real.sin (ω * t) - Real.sin (2 * ω * t)| ≤ 3 := by
      calc |2 * Real.sin (ω * t) - Real.sin (2 * ω * t)|
          ≤ 2 * |Real.sin (ω * t)| + |Real.sin (2 * ω * t)| := by
            have := abs_sub (2 * Real.sin (ω * t)) (Real.sin (2 * ω * t))
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
            exact this
        _ ≤ 2 * 1 + 1 := by gcongr <;> exact Real.abs_sin_le_one _
        _ = 3 := by norm_num
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 6 * ω)]
    calc |α₁| / (6 * ω) * |2 * Real.sin (ω * t) - Real.sin (2 * ω * t)|
        ≤ |α₁| / (6 * ω) * 3 := mul_le_mul_of_nonneg_left htrig (by positivity)
      _ = |α₁| / (2 * ω) := by ring
  let exact_int : ℝ → ℝ := fun t ↦
    ((ω ^ 2 * u t - g (a * u t) / a - f (a * u t) * v t) / a ^ 2) * Real.cos (ω * t)
  have hexact_cont : Continuous exact_int := by fun_prop
  have hexact_int_zero : ∫ t in (0 : ℝ)..T, exact_int t = 0 := by
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ (v t * Real.cos (ω * t) + ω * u t * Real.sin (ω * t)) / a ^ 2)
      (f' := exact_int) (a := 0) (b := T)
      (fun t _ ↦ by
        have hlin : HasDerivAt (fun s ↦ ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
        have hcos : HasDerivAt (fun s ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
          (Real.hasDerivAt_cos (ω * t)).comp t hlin
        have hsin : HasDerivAt (fun s ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
          (Real.hasDerivAt_sin (ω * t)).comp t hlin
        have ht1 : HasDerivAt (fun s ↦ v s * Real.cos (ω * s))
            ((-g (a * u t) / a - f (a * u t) * v t) * Real.cos (ω * t) +
              v t * (-Real.sin (ω * t) * ω)) t :=
          (hv_d t).mul hcos
        have ht2 : HasDerivAt (fun s ↦ ω * u s * Real.sin (ω * s))
            (ω * v t * Real.sin (ω * t) + ω * u t * (Real.cos (ω * t) * ω)) t :=
          ((hu_d t).const_mul ω).mul hsin
        refine ((ht1.add ht2).div_const (a ^ 2)).congr_deriv ?_
        dsimp only [exact_int]
        ring)
      (hexact_cont.intervalIntegrable 0 T)
    rw [hsub, hωT, hv_per, hv0, mul_zero, Real.sin_two_pi, Real.sin_zero]
    ring
  let main_int : ℝ → ℝ := fun t ↦
    (-β₃ * Real.cos (ω * t) ^ 3 -
      α₁ * (w₀ t * (-ω * Real.sin (ω * t)) + Real.cos (ω * t) * w₀' t) -
      α₂ * Real.cos (ω * t) ^ 2 * (-ω * Real.sin (ω * t))) * Real.cos (ω * t)
  have hmain_int_val :
      ∫ t in (0 : ℝ)..T, main_int t = (2 * α₁ ^ 2 - 3 * g3) * Real.pi / (24 * ω) := by
    have hc4_int :
        ∫ t in (0 : ℝ)..T, (-β₃) * Real.cos (ω * t) ^ 4 = -3 * g3 * Real.pi / (24 * ω) := by
      rw [intervalIntegral.integral_const_mul, hT, integral_cos_fourth_period hω]
      dsimp only [β₃]
      ring
    have hcont_t1 : Continuous fun t : ℝ ↦ w₀ t * (-ω * Real.sin (ω * t)) * Real.cos (ω * t) := by
      fun_prop
    have hcont_t2 : Continuous fun t : ℝ ↦ Real.cos (ω * t) ^ 2 * w₀' t := by fun_prop
    have hcont_t3 : Continuous fun t : ℝ ↦
        2 * ω * (Real.cos (ω * t) * Real.sin (ω * t) * w₀ t) := by fun_prop
    have hcont_ibp : Continuous fun t : ℝ ↦
        Real.cos (ω * t) ^ 2 * w₀' t - 2 * ω * (Real.cos (ω * t) * Real.sin (ω * t) * w₀ t) :=
      hcont_t2.sub hcont_t3
    have hw₀_ibp :
        ∫ t in (0 : ℝ)..T, Real.cos (ω * t) ^ 2 * w₀' t =
          2 * ω * ∫ t in (0 : ℝ)..T, Real.cos (ω * t) * Real.sin (ω * t) * w₀ t := by
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ Real.cos (ω * t) ^ 2 * w₀ t)
        (f' := fun t : ℝ ↦
          Real.cos (ω * t) ^ 2 * w₀' t - 2 * ω * (Real.cos (ω * t) * Real.sin (ω * t) * w₀ t))
        (a := 0) (b := T)
        (fun t _ ↦ by
          have hlin : HasDerivAt (fun s ↦ ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
          have hcos : HasDerivAt (fun s ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
            (Real.hasDerivAt_cos (ω * t)).comp t hlin
          refine ((hcos.fun_pow 2).mul (hw₀_d t)).congr_deriv ?_
          ring)
        (hcont_ibp.intervalIntegrable 0 T)
      rw [hw₀_T] at hsub
      have h0 : w₀ 0 = 0 := by simp [w₀]
      rw [h0, mul_zero, mul_zero, sub_self] at hsub
      rw [intervalIntegral.integral_sub (hcont_t2.intervalIntegrable 0 T)
        (hcont_t3.intervalIntegrable 0 T), intervalIntegral.integral_const_mul] at hsub
      linarith
    have hw₀_corr :
        ∫ t in (0 : ℝ)..T, Real.cos (ω * t) * Real.sin (ω * t) * w₀ t =
          -α₁ * Real.pi / (12 * ω ^ 2) := by
      have heq :
          (fun t : ℝ ↦ Real.cos (ω * t) * Real.sin (ω * t) * w₀ t) =
            fun t : ℝ ↦ (α₁ / (6 * ω)) *
              (Real.cos (ω * t) * Real.sin (ω * t) *
                (2 * Real.sin (ω * t) - Real.sin (2 * ω * t))) := by
        ext t; dsimp only [w₀]; ring
      rw [heq, intervalIntegral.integral_const_mul, hT, integral_cos_sin_corrector_period hω]
      field_simp [hω.ne']
      ring
    have hα₁_int :
        ∫ t in (0 : ℝ)..T, (-α₁) *
            (w₀ t * (-ω * Real.sin (ω * t)) * Real.cos (ω * t) +
              Real.cos (ω * t) ^ 2 * w₀' t) =
          2 * α₁ ^ 2 * Real.pi / (24 * ω) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hcont_t1.intervalIntegrable 0 T)
          (hcont_t2.intervalIntegrable 0 T)]
      have h1 :
          (fun t : ℝ ↦ w₀ t * (-ω * Real.sin (ω * t)) * Real.cos (ω * t)) =
            fun t : ℝ ↦ (-ω) * (Real.cos (ω * t) * Real.sin (ω * t) * w₀ t) := by
        ext t; ring
      rw [h1, intervalIntegral.integral_const_mul, hw₀_ibp, hw₀_corr]
      field_simp [hω.ne']
      ring
    have hcont_a2 : Continuous fun t : ℝ ↦ Real.cos (ω * t) ^ 3 * Real.sin (ω * t) := by fun_prop
    have hα₂_int :
        ∫ t in (0 : ℝ)..T, (α₂ * ω) * (Real.cos (ω * t) ^ 3 * Real.sin (ω * t)) = 0 := by
      rw [intervalIntegral.integral_const_mul]
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ -Real.cos (ω * t) ^ 4 / (4 * ω))
        (f' := fun t : ℝ ↦ Real.cos (ω * t) ^ 3 * Real.sin (ω * t)) (a := 0) (b := T)
        (fun t _ ↦ by
          have hlin : HasDerivAt (fun s ↦ ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
          have hcos : HasDerivAt (fun s ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
            (Real.hasDerivAt_cos (ω * t)).comp t hlin
          refine (((hcos.fun_pow 4).neg).div_const (4 * ω)).congr_deriv ?_
          field_simp [hω.ne']
          ring)
        (hcont_a2.intervalIntegrable 0 T)
      rw [hsub, hωT, mul_zero, Real.cos_two_pi, Real.cos_zero]
      ring
    let p1 : ℝ → ℝ := fun t ↦ (-β₃) * Real.cos (ω * t) ^ 4
    let p2 : ℝ → ℝ := fun t ↦ (-α₁) *
      (w₀ t * (-ω * Real.sin (ω * t)) * Real.cos (ω * t) + Real.cos (ω * t) ^ 2 * w₀' t)
    let p3 : ℝ → ℝ := fun t ↦ (α₂ * ω) * (Real.cos (ω * t) ^ 3 * Real.sin (ω * t))
    have hcont_p1 : Continuous p1 := by dsimp [p1]; fun_prop
    have hcont_p2 : Continuous p2 := continuous_const.mul (hcont_t1.add hcont_t2)
    have hcont_p3 : Continuous p3 := continuous_const.mul hcont_a2
    have hdecomp : ∀ t : ℝ, main_int t = (p1 t + p2 t) + p3 t := fun t ↦ by
      simp [main_int, p1, p2, p3]; ring
    simp_rw [hdecomp]
    rw [intervalIntegral.integral_add (f := fun t ↦ p1 t + p2 t) (g := p3)
        ((hcont_p1.add hcont_p2).intervalIntegrable 0 T) (hcont_p3.intervalIntegrable 0 T),
      intervalIntegral.integral_add (f := p1) (g := p2)
        (hcont_p1.intervalIntegrable 0 T) (hcont_p2.intervalIntegrable 0 T)]
    dsimp only [p1, p2, p3]; rw [hc4_int, hα₁_int, hα₂_int]; ring
  let lifted_int : ℝ → ℝ := fun t ↦
    main_int t + (α₁ * ω / a) * (Real.cos (ω * t) ^ 2 * Real.sin (ω * t))
  have hmain_cont : Continuous main_int := by fun_prop
  have hrem_trig_cont : Continuous fun t : ℝ ↦
      (α₁ * ω / a) * (Real.cos (ω * t) ^ 2 * Real.sin (ω * t)) := by fun_prop
  have hlifted_cont : Continuous lifted_int := hmain_cont.add hrem_trig_cont
  have hlifted_int_val :
      ∫ t in (0 : ℝ)..T, lifted_int t = (2 * α₁ ^ 2 - 3 * g3) * Real.pi / (24 * ω) := by
    dsimp only [lifted_int]
    rw [intervalIntegral.integral_add (hmain_cont.intervalIntegrable 0 T)
      (hrem_trig_cont.intervalIntegrable 0 T),
      intervalIntegral.integral_const_mul, hmain_int_val, hT, integral_cos_sq_sin_period_zero hω]
    ring
  have hpointwise : ∀ t ∈ Icc 0 T, |lifted_int t - exact_int t| ≤ ε * M₀ ^ 3 + C_rem * a := by
    intro t ht
    have hu_t := hu_b t ht
    have hv_t := hv_b t ht
    have hd1_t : |d₁ t| ≤ R₁ * a := hd₁_b t ht
    have hd2_t : |d₂ t| ≤ ω * R₁ * a := hd₂_b t ht
    have he1_t : |e₁ t| ≤ R₂ * a := he₁_b t ht
    have he2_t : |e₂ t| ≤ ω * R₂ * a := he₂_b t ht
    have hc_b : |Real.cos (ω * t)| ≤ 1 := Real.abs_cos_le_one _
    have hc_M₀ : |Real.cos (ω * t)| ≤ M₀ := hc_b.trans hM₀
    have hau_mem : a * u t ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, ← abs_le, abs_mul, abs_of_pos ha_pos]
      have : a * |u t| ≤ a * M₀ := mul_le_mul_of_nonneg_left hu_t ha_pos.le
      linarith
    let t_g : ℝ := (g (a * u t) - ω ^ 2 * (a * u t) - β₃ * (a * u t) ^ 3) / a ^ 3
    let t_β : ℝ := β₃ * (u t ^ 3 - Real.cos (ω * t) ^ 3)
    let t_f3 : ℝ := (f (a * u t) - α₁ * (a * u t) - α₂ * (a * u t) ^ 2) * v t / a ^ 2
    let t_α2 : ℝ := α₂ * (u t ^ 2 * v t - Real.cos (ω * t) ^ 2 * (-ω * Real.sin (ω * t)))
    let t_α1 : ℝ := α₁ * (e₁ t * v t + w₀ t * d₂ t + Real.cos (ω * t) * e₂ t)
    have hdiff_eq : lifted_int t - exact_int t =
        (t_g + t_β + t_f3 + t_α2 + t_α1) * Real.cos (ω * t) := by
      dsimp only [lifted_int, main_int, exact_int, t_g, t_β, t_f3, t_α2, t_α1,
        e₁, e₂, d₁, d₂]
      field_simp [ha_pos.ne']
      ring
    have htg_bd : |t_g| ≤ ε * M₀ ^ 3 := by
      dsimp only [t_g, β₃]
      have hau_le_δε : |a * u t| ≤ δ_ε := by
        rw [abs_mul, abs_of_pos ha_pos]
        have : a * |u t| ≤ a * M₀ := mul_le_mul_of_nonneg_left hu_t ha_pos.le
        linarith
      have h1 := hg_rem (a * u t) hau_le_δε
      rw [abs_mul, abs_of_pos ha_pos] at h1
      rw [abs_div, abs_pow, abs_of_pos ha_pos, div_le_iff₀ (pow_pos ha_pos 3)]
      calc |g (a * u t) - ω ^ 2 * (a * u t) - g3 / 6 * (a * u t) ^ 3|
          ≤ ε * (a * |u t|) ^ 3 := h1
        _ = ε * |u t| ^ 3 * a ^ 3 := by ring
        _ ≤ ε * M₀ ^ 3 * a ^ 3 := by gcongr
    have htβ_bd : |t_β| ≤ |β₃| * (3 * M₀ ^ 2 * R₁) * a := by
      dsimp only [t_β]
      have hcub : u t ^ 3 - Real.cos (ω * t) ^ 3 =
          d₁ t * (u t ^ 2 + u t * Real.cos (ω * t) + Real.cos (ω * t) ^ 2) := by
        dsimp only [d₁]; ring
      have hfac : |u t ^ 2 + u t * Real.cos (ω * t) + Real.cos (ω * t) ^ 2| ≤ 3 * M₀ ^ 2 := by
        have h1 := abs_add_le (u t ^ 2 + u t * Real.cos (ω * t)) (Real.cos (ω * t) ^ 2)
        have h2 := abs_add_le (u t ^ 2) (u t * Real.cos (ω * t))
        rw [abs_pow] at h1
        rw [abs_pow, abs_mul] at h2
        calc |u t ^ 2 + u t * Real.cos (ω * t) + Real.cos (ω * t) ^ 2|
            ≤ |u t| ^ 2 + |u t| * |Real.cos (ω * t)| + |Real.cos (ω * t)| ^ 2 := by linarith
          _ ≤ M₀ ^ 2 + M₀ * M₀ + M₀ ^ 2 := by gcongr
          _ = 3 * M₀ ^ 2 := by ring
      rw [hcub, abs_mul, abs_mul]
      calc |β₃| * (|d₁ t| * |u t ^ 2 + u t * Real.cos (ω * t) + Real.cos (ω * t) ^ 2|)
          ≤ |β₃| * ((R₁ * a) * (3 * M₀ ^ 2)) := by gcongr
        _ = |β₃| * (3 * M₀ ^ 2 * R₁) * a := by ring
    have htf3_bd : |t_f3| ≤ Cf₃ * ω * M₀ ^ 4 * a := by
      dsimp only [t_f3]
      have h1 := hf₃_tay (a * u t) hau_mem
      rw [abs_mul, abs_of_pos ha_pos] at h1
      rw [abs_div, abs_mul, abs_pow, abs_of_pos ha_pos, div_le_iff₀ (sq_pos_of_pos ha_pos)]
      calc |f (a * u t) - α₁ * (a * u t) - α₂ * (a * u t) ^ 2| * |v t|
          ≤ (Cf₃ * (a * |u t|) ^ 3) * (ω * M₀) := mul_le_mul h1 hv_t (abs_nonneg _) (by positivity)
        _ = Cf₃ * ω * M₀ * |u t| ^ 3 * a * a ^ 2 := by ring
        _ ≤ Cf₃ * ω * M₀ * M₀ ^ 3 * a * a ^ 2 := by gcongr
        _ = Cf₃ * ω * M₀ ^ 4 * a * a ^ 2 := by ring
    have htα2_bd : |t_α2| ≤ |α₂| * ω * R₁ * (2 * M₀ ^ 2 + 1) * a := by
      dsimp only [t_α2]
      have hid2 : u t ^ 2 * v t - Real.cos (ω * t) ^ 2 * (-ω * Real.sin (ω * t)) =
          d₁ t * (u t + Real.cos (ω * t)) * v t + Real.cos (ω * t) ^ 2 * d₂ t := by
        dsimp only [d₁, d₂]; ring
      have hsum_b : |u t + Real.cos (ω * t)| ≤ 2 * M₀ := by
        calc |u t + Real.cos (ω * t)| ≤ |u t| + |Real.cos (ω * t)| := abs_add_le _ _
          _ ≤ M₀ + M₀ := add_le_add hu_t hc_M₀
          _ = 2 * M₀ := by ring
      rw [hid2, abs_mul]
      have hinner :
          |d₁ t * (u t + Real.cos (ω * t)) * v t + Real.cos (ω * t) ^ 2 * d₂ t| ≤
            ω * R₁ * (2 * M₀ ^ 2 + 1) * a := by
        calc |d₁ t * (u t + Real.cos (ω * t)) * v t + Real.cos (ω * t) ^ 2 * d₂ t|
            ≤ |d₁ t| * |u t + Real.cos (ω * t)| * |v t| +
              |Real.cos (ω * t)| ^ 2 * |d₂ t| := by
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul, abs_mul, abs_pow]
          _ ≤ (R₁ * a) * (2 * M₀) * (ω * M₀) + 1 ^ 2 * (ω * R₁ * a) := by gcongr
          _ = ω * R₁ * (2 * M₀ ^ 2 + 1) * a := by ring
      calc |α₂| * |d₁ t * (u t + Real.cos (ω * t)) * v t + Real.cos (ω * t) ^ 2 * d₂ t|
          ≤ |α₂| * (ω * R₁ * (2 * M₀ ^ 2 + 1) * a) :=
            mul_le_mul_of_nonneg_left hinner (abs_nonneg _)
        _ = |α₂| * ω * R₁ * (2 * M₀ ^ 2 + 1) * a := by ring
    have htα1_bd : |t_α1| ≤ |α₁| * (2 * ω * M₀ * R₂ + |α₁| * R₁ / 2 + ω * R₂) * a := by
      dsimp only [t_α1]
      rw [abs_mul]
      have hinner :
          |e₁ t * v t + w₀ t * d₂ t + Real.cos (ω * t) * e₂ t| ≤
            (2 * ω * M₀ * R₂ + |α₁| * R₁ / 2 + ω * R₂) * a := by
        have h1 := abs_add_le (e₁ t * v t + w₀ t * d₂ t) (Real.cos (ω * t) * e₂ t)
        have h2 := abs_add_le (e₁ t * v t) (w₀ t * d₂ t)
        rw [abs_mul] at h1
        rw [abs_mul] at h2
        calc |e₁ t * v t + w₀ t * d₂ t + Real.cos (ω * t) * e₂ t|
            ≤ |e₁ t| * |v t| + |w₀ t| * |d₂ t| + |Real.cos (ω * t)| * |e₂ t| := by
              rw [abs_mul] at h2; linarith
          _ ≤ (R₂ * a) * (ω * M₀) + (|α₁| / (2 * ω)) * (ω * R₁ * a) + 1 * (ω * R₂ * a) := by
              gcongr; exact hw₀_bd t
          _ = (ω * M₀ * R₂ + |α₁| * R₁ / 2 + ω * R₂) * a := by field_simp [hω.ne']
          _ ≤ (2 * ω * M₀ * R₂ + |α₁| * R₁ / 2 + ω * R₂) * a := by
              have : 0 ≤ ω * M₀ * R₂ * a := by positivity
              linarith
      calc |α₁| * |e₁ t * v t + w₀ t * d₂ t + Real.cos (ω * t) * e₂ t|
          ≤ |α₁| * ((2 * ω * M₀ * R₂ + |α₁| * R₁ / 2 + ω * R₂) * a) :=
            mul_le_mul_of_nonneg_left hinner (abs_nonneg _)
        _ = |α₁| * (2 * ω * M₀ * R₂ + |α₁| * R₁ / 2 + ω * R₂) * a := by ring
    rw [hdiff_eq, abs_mul]
    have hsum_bd : |t_g + t_β + t_f3 + t_α2 + t_α1| ≤ ε * M₀ ^ 3 + C_rem * a := by
      have h1 := abs_add_le (t_g + t_β + t_f3 + t_α2) t_α1
      have h2 := abs_add_le (t_g + t_β + t_f3) t_α2
      have h3 := abs_add_le (t_g + t_β) t_f3
      have h4 := abs_add_le t_g t_β
      rw [hC_rem]; dsimp only [β₃] at htβ_bd; linarith
    calc |t_g + t_β + t_f3 + t_α2 + t_α1| * |Real.cos (ω * t)|
        ≤ (ε * M₀ ^ 3 + C_rem * a) * 1 := mul_le_mul hsum_bd hc_b (abs_nonneg _) (by positivity)
      _ = ε * M₀ ^ 3 + C_rem * a := mul_one _
  have hint_diff :
      ∫ t in (0 : ℝ)..T, (lifted_int t - exact_int t) =
        (2 * α₁ ^ 2 - 3 * g3) * Real.pi / (24 * ω) := by
    rw [intervalIntegral.integral_sub (hlifted_cont.intervalIntegrable 0 T)
      (hexact_cont.intervalIntegrable 0 T), hlifted_int_val, hexact_int_zero, sub_zero]
  have habs_int :
      Δ ≤ ∫ t in (0 : ℝ)..T, |lifted_int t - exact_int t| := by
    have hΔ_eq : Δ = |∫ t in (0 : ℝ)..T, (lifted_int t - exact_int t)| := by
      rw [hint_diff, hΔ, abs_div, abs_mul, abs_of_pos Real.pi_pos,
        abs_of_pos (by positivity : 0 < 24 * ω)]
    rw [hΔ_eq]
    exact intervalIntegral.abs_integral_le_integral_abs hT_pos.le
  have hint_le :
      ∫ t in (0 : ℝ)..T, |lifted_int t - exact_int t| ≤ (ε * M₀ ^ 3 + C_rem * a) * T := by
    have hconst : ∫ _t in (0 : ℝ)..T, (ε * M₀ ^ 3 + C_rem * a) = (ε * M₀ ^ 3 + C_rem * a) * T := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hT_pos.le
      ((hlifted_cont.sub hexact_cont).abs.intervalIntegrable 0 T)
      intervalIntegrable_const hpointwise
  exact habs_int.trans hint_le

/-! ### Section 4: Third-order resonant Fourier obstruction theorems -/

/-- **Third-order resonant Fourier obstruction to isochronicity**: for any `C³` Liénard system
`x' = y`, `y' = -g(x) - f(x) y` with `f(0) = g(0) = 0`, `g'(0) = ω ^ 2` (`ω > 0`), and
`g''(0) = 0`, if `2 * (f'(0)) ^ 2 ≠ 3 * g'''(0)` (equivalently, the third-order Taylor coefficient
of Sabatini's invariant is nonzero), then `(0, 0)` cannot be an isochronous center of period
`2 * π / ω`. -/
theorem not_isLienardIsochronousCenter_of_thirdOrder_obstruction {f g : ℝ → ℝ} {ω : ℝ}
    (hω : 0 < ω) (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hg'0 : deriv g 0 = ω ^ 2) (hg''0 : deriv (deriv g) 0 = 0)
    (hne : 2 * (deriv f 0) ^ 2 ≠ 3 * deriv (deriv (deriv g)) 0) :
    ¬ IsLienardIsochronousCenter f g (2 * Real.pi / ω) := by
  intro hiso
  obtain ⟨_, U, hU, h0, hfor⟩ := hiso
  obtain ⟨r_U, hr_U, hball⟩ := Metric.isOpen_iff.mp hU (0, 0) h0
  let T : ℝ := 2 * Real.pi / ω
  have hT : 0 < T := by dsimp only [T]; positivity
  let α₁ : ℝ := deriv f 0
  let α₂ : ℝ := deriv (deriv f) 0 / 2
  let g3 : ℝ := deriv (deriv (deriv g)) 0
  obtain ⟨Cf, hCf, hf_tay⟩ := quad_taylor_bound_of_contDiff3 hf hf0
  let f_tilde : ℝ → ℝ := fun z ↦ f z - α₂ * z ^ 2
  have hf_tilde : ContDiff ℝ 3 f_tilde := hf.sub (contDiff_const.mul (contDiff_id.pow 2))
  have hf_tilde0 : f_tilde 0 = 0 := by simp [f_tilde, hf0]
  have hf_tilde'0 : deriv f_tilde 0 = α₁ := by
    have hd : HasDerivAt f_tilde (α₁ - α₂ * (2 * 0 ^ 1)) 0 :=
      ((hf.differentiable (by decide) 0).hasDerivAt.sub ((hasDerivAt_pow 2 0).const_mul α₂))
    simpa [α₁] using hd.deriv
  have hf_tilde''0 : deriv (deriv f_tilde) 0 = 0 := by
    have h1 : deriv f_tilde = fun z ↦ deriv f z - 2 * α₂ * z := by
      ext z
      exact (((hf.differentiable (by decide) z).hasDerivAt.sub
        ((hasDerivAt_pow 2 z).const_mul α₂))).congr_deriv (by ring) |>.deriv
    have hf1 : ContDiff ℝ 2 (deriv f) := hf.deriv' (n := 2)
    have hd2 : HasDerivAt (fun z ↦ deriv f z - 2 * α₂ * z) (deriv (deriv f) 0 - 2 * α₂) 0 :=
      ((hf1.differentiable (by decide) 0).hasDerivAt.sub
        ((hasDerivAt_id 0).const_mul (2 * α₂))).congr_deriv (by ring)
    rw [h1, hd2.deriv]; dsimp only [α₂]; ring
  obtain ⟨Cf₃, hCf₃, hf₃_tay_raw⟩ := cubic_taylor_bound_of_contDiff3 hf_tilde hf_tilde0 hf_tilde''0
  have hf₃_tay : ∀ z ∈ Icc (-1 : ℝ) 1, |f z - α₁ * z - α₂ * z ^ 2| ≤ Cf₃ * |z| ^ 3 := by
    intro z hz
    have h1 := hf₃_tay_raw z hz
    dsimp only [f_tilde] at h1; rw [hf_tilde'0] at h1
    simpa [sub_sub, add_comm] using h1
  obtain ⟨Cg, hCg, hg_tay_raw⟩ := cubic_taylor_bound_of_contDiff3 hg hg0 hg''0
  have hg_tay : ∀ z ∈ Icc (-1 : ℝ) 1, |g z - ω ^ 2 * z| ≤ Cg * |z| ^ 3 := by
    intro z hz; simpa [hg'0] using hg_tay_raw z hz
  let Lf : ℝ := |α₁| + Cf
  have hLf : 0 < Lf := by dsimp only [Lf]; positivity
  have hf_lip : ∀ z ∈ Icc (-1 : ℝ) 1, |f z| ≤ Lf * |z| := fun z hz ↦ by
    have h1 := hf_tay z hz
    have hz_abs : |z| ≤ 1 := abs_le.mpr hz
    have hz_sq : z ^ 2 ≤ |z| := by rw [← sq_abs z]; nlinarith [abs_nonneg z, hz_abs]
    calc |f z| = |(f z - α₁ * z) + α₁ * z| := by ring_nf
      _ ≤ |f z - α₁ * z| + |α₁ * z| := abs_add_le _ _
      _ ≤ Cf * z ^ 2 + |α₁| * |z| := by rw [abs_mul]; linarith
      _ ≤ Cf * |z| + |α₁| * |z| := by gcongr
      _ = Lf * |z| := by dsimp only [Lf]; ring
  let CE : ℝ := 2 * (Lf + Cg / ω)
  have hCE : 0 < CE := by dsimp only [CE]; positivity
  let M₀ : ℝ := Real.exp (CE * T / 2)
  have hM₀_ge : 1 ≤ M₀ := Real.one_le_exp (by positivity)
  let K₁ : ℝ := (Lf * ω + Cg * M₀) * M₀ ^ 2
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  let R₁ : ℝ := Real.sqrt (2 * (K₁ ^ 2 / 2 * T) * Real.exp T) / ω
  have hR₁ : 0 ≤ R₁ := by positivity
  let K₂ : ℝ := |α₁| * (ω * M₀ * R₁ + R₁ * ω) + (Cf * ω + Cg * M₀) * M₀ ^ 2 * (1 + M₀)
  have hK₂ : 0 ≤ K₂ := by dsimp only [K₂]; positivity
  let R₂ : ℝ := Real.sqrt (2 * (K₂ ^ 2 / 2 * T) * Real.exp T) / ω
  have hR₂ : 0 ≤ R₂ := by positivity
  let Δ : ℝ := |2 * α₁ ^ 2 - 3 * g3| * Real.pi / (24 * ω)
  have hΔ : 0 < Δ := by
    dsimp only [Δ]; have := abs_pos.mpr (sub_ne_zero.mpr hne); positivity
  let ε : ℝ := Δ / (2 * T * (M₀ ^ 3 + 1))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨δ_ε, hδ_ε, hg_rem_raw⟩ := cubic_remainder_littleo_of_contDiff3 hg hg0 hg''0 hε
  have hg_rem : ∀ z : ℝ, |z| ≤ δ_ε → |g z - ω ^ 2 * z - (g3 / 6) * z ^ 3| ≤ ε * |z| ^ 3 := by
    intro z hz; simpa [hg'0, g3] using hg_rem_raw z hz
  let C_rem : ℝ := Cf₃ * ω * M₀ ^ 4 +
    |α₂| * ω * R₁ * (2 * M₀ ^ 2 + 1) +
    |α₁| * (2 * ω * M₀ * R₂ + |α₁| * R₁ / 2 + ω * R₂) +
    |g3 / 6| * (3 * M₀ ^ 2 * R₁)
  let a_bound : ℝ := min (min (r_U / 2) (1 / (2 * (M₀ + 1))))
    (min (δ_ε / (2 * M₀)) (Δ / (4 * T * (C_rem + 1))))
  have ha_bound : 0 < a_bound := by
    dsimp only [a_bound]; refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_) <;> positivity
  let a : ℝ := a_bound / 2
  have ha_eq : a = a_bound / 2 := rfl
  have ha_pos : 0 < a := half_pos ha_bound
  have ha_lt_rU : a < r_U := by
    have : a_bound ≤ r_U / 2 := (min_le_left _ _).trans (min_le_left _ _); rw [ha_eq]; linarith
  have ha_M₁_le : a * (M₀ + 1) ≤ 1 := by
    have : a_bound ≤ 1 / (2 * (M₀ + 1)) := (min_le_left _ _).trans (min_le_right _ _)
    have h1 : a_bound * (M₀ + 1) ≤ 1 / 2 := by
      calc a_bound * (M₀ + 1) ≤ (1 / (2 * (M₀ + 1))) * (M₀ + 1) :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = 1 / 2 := by field_simp [(by positivity : M₀ + 1 ≠ 0)]
    rw [ha_eq]; linarith
  have ha_M₀_le_one : a * M₀ ≤ 1 := by nlinarith
  have ha_M₀_le_δε : a * M₀ ≤ δ_ε := by
    have : a_bound ≤ δ_ε / (2 * M₀) := (min_le_right _ _).trans (min_le_left _ _)
    have h1 : a_bound * M₀ ≤ δ_ε / 2 := by
      calc a_bound * M₀ ≤ (δ_ε / (2 * M₀)) * M₀ := mul_le_mul_of_nonneg_right this (by positivity)
        _ = δ_ε / 2 := by field_simp [(by positivity : M₀ ≠ 0)]
    rw [ha_eq]; linarith
  have ha_rem_lt : a * T * (C_rem + 1) < Δ / 2 := by
    have : a_bound ≤ Δ / (4 * T * (C_rem + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have h1 : a_bound * T * (C_rem + 1) ≤ Δ / 4 := by
      calc a_bound * T * (C_rem + 1)
          ≤ (Δ / (4 * T * (C_rem + 1))) * T * (C_rem + 1) := by gcongr
        _ = Δ / 4 := by field_simp [hT.ne', (by positivity : C_rem + 1 ≠ 0)]
    rw [ha_eq]; linarith
  have hp_mem : (a, 0) ∈ U := hball (by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [sub_zero, abs_zero]
    rw [max_eq_left (abs_nonneg _), abs_of_pos ha_pos]
    exact ha_lt_rU)
  obtain ⟨x, y, hsol, hx0, hy0, hpx, hpy, _⟩ := hfor (a, 0) hp_mem
  let u : ℝ → ℝ := fun t ↦ x t / a
  let v : ℝ → ℝ := fun t ↦ y t / a
  have hu0 : u 0 = 1 := by dsimp only [u]; rw [hx0, div_self ha_pos.ne']
  have hv0 : v 0 = 0 := by dsimp only [v]; rw [hy0, zero_div]
  have hv_per : v T = v 0 := by dsimp only [v, T]; have h0 := hpy 0; rw [zero_add] at h0; rw [h0]
  have hu_d : ∀ t : ℝ, HasDerivAt u (v t) t := fun t ↦ ((hsol t).1.div_const a)
  have hv_d : ∀ t : ℝ, HasDerivAt v (-g (a * u t) / a - f (a * u t) * v t) t := fun t ↦ by
    have hau : a * u t = x t := mul_div_cancel₀ _ ha_pos.ne'
    refine ((hsol t).2.div_const a).congr_deriv ?_; rw [hau]; ring
  have hapriori := lienard_rescaled_apriori_bound hω ha_pos hLf hCg hT rfl rfl ha_M₁_le
    hf_lip hg_tay hu_d hv_d hu0 hv0
  have hu_b : ∀ t ∈ Icc 0 T, |u t| ≤ M₀ := fun t ht ↦ (hapriori t ht).1
  have hv_b : ∀ t ∈ Icc 0 T, |v t| ≤ ω * M₀ := fun t ht ↦ (hapriori t ht).2
  have hfirst := lienard_rescaled_firstOrder_bound hω ha_pos hLf hCg hT hM₀_ge ha_M₀_le_one
    rfl rfl hf_lip hg_tay hu_d hv_d hu0 hv0 hu_b hv_b
  have hd₁_b : ∀ t ∈ Icc 0 T, |u t - Real.cos (ω * t)| ≤ R₁ * a := fun t ht ↦ (hfirst t ht).1
  have hd₂_b : ∀ t ∈ Icc 0 T, |v t + ω * Real.sin (ω * t)| ≤ ω * R₁ * a :=
    fun t ht ↦ (hfirst t ht).2
  have hsecond := lienard_rescaled_secondOrder_bound hω ha_pos hCf hCg hT hM₀_ge ha_M₀_le_one
    rfl rfl hf_tay hg_tay hu_d hv_d hu0 hv0 hu_b hv_b hd₁_b hd₂_b
  have hres : Δ ≤ (ε * M₀ ^ 3 + C_rem * a) * T :=
    lienard_rescaled_fourier_residual hω ha_pos hCf₃ hε hM₀_ge rfl
      ha_M₀_le_one ha_M₀_le_δε rfl rfl hf.continuous hg.continuous hf₃_tay hg_rem hu_d hv_d
      hv0 hv_per hu_b hv_b hd₁_b hd₂_b (fun t ht ↦ (hsecond t ht).1) (fun t ht ↦ (hsecond t ht).2)
  have hε_part : ε * M₀ ^ 3 * T < Δ / 2 := by
    dsimp only [ε]
    have hpos1 : 0 < M₀ ^ 3 + 1 := by positivity
    have hlt1 : M₀ ^ 3 / (M₀ ^ 3 + 1) < 1 := (div_lt_one hpos1).mpr (by linarith)
    have hcalc : Δ / (2 * T * (M₀ ^ 3 + 1)) * M₀ ^ 3 * T =
        (Δ / 2) * (M₀ ^ 3 / (M₀ ^ 3 + 1)) := by field_simp [hT.ne', hpos1.ne']
    rw [hcalc]; exact mul_lt_of_lt_one_right (half_pos hΔ) hlt1
  have ha_part : C_rem * a * T < Δ / 2 := by
    have hle : C_rem * a * T ≤ a * T * (C_rem + 1) := by
      have : C_rem ≤ C_rem + 1 := le_add_of_nonneg_right zero_le_one
      calc C_rem * a * T = a * T * C_rem := by ring
        _ ≤ a * T * (C_rem + 1) := mul_le_mul_of_nonneg_left this (by positivity)
    exact lt_of_le_of_lt hle ha_rem_lt
  linarith [show (ε * M₀ ^ 3 + C_rem * a) * T = ε * M₀ ^ 3 * T + C_rem * a * T by ring]

/-- Specialization of `not_isLienardIsochronousCenter_of_thirdOrder_obstruction` to the case
`f'(0) = 0`: if `f(0) = f'(0) = g(0) = g''(0) = 0`, `g'(0) = ω ^ 2` (`ω > 0`), and
`g'''(0) ≠ 0`, then `(0, 0)` cannot be an isochronous center of period `2 * π / ω`. -/
theorem not_isLienardIsochronousCenter_zero_deriv_f_of_thirdDeriv_g_ne_zero {f g : ℝ → ℝ} {ω : ℝ}
    (hω : 0 < ω) (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g)
    (hf0 : f 0 = 0) (hf'0 : deriv f 0 = 0)
    (hg0 : g 0 = 0) (hg'0 : deriv g 0 = ω ^ 2) (hg''0 : deriv (deriv g) 0 = 0)
    (hg'''0 : deriv (deriv (deriv g)) 0 ≠ 0) :
    ¬ IsLienardIsochronousCenter f g (2 * Real.pi / ω) := by
  refine not_isLienardIsochronousCenter_of_thirdOrder_obstruction hω hf hg hf0 hg0 hg'0 hg''0 ?_
  rw [hf'0]; simp [hg'''0]

/-! ### Section 5: Hypothesis-sharpness witness -/

/-- Sharpness witness for the cubic non-vanishing condition: for the conservative Duffing
oscillator `f(z) = 0`, `g(z) = z + z ^ 3`, Sabatini's invariant equals `-z ^ 6 < 0` for `z ≠ 0`
and `(0, 0)` is not an isochronous center of period `2 * π`. -/
theorem sabatiniInvariant_duffing_ne_zero_witness :
    (∀ z : ℝ, sabatiniInvariant (fun _ ↦ 0) (fun u ↦ u + u ^ 3) z = -z ^ 6) ∧
      ¬ IsLienardIsochronousCenter (fun _ ↦ 0) (fun u ↦ u + u ^ 3) (2 * Real.pi) := by
  refine ⟨fun z ↦ ?_, ?_⟩
  · rw [sabatiniInvariant_of_f_zero, show deriv (fun u : ℝ ↦ u + u ^ 3) 0 = 1 by simp]; ring
  · have hg_cd : ContDiff ℝ 3 (fun u : ℝ ↦ u + u ^ 3) := contDiff_id.add (contDiff_id.pow 3)
    have h1 : deriv (fun u : ℝ ↦ u + u ^ 3) = fun u ↦ 1 + 3 * u ^ 2 := by
      ext u; exact ((hasDerivAt_id u).fun_add (hasDerivAt_pow 3 u)).congr_deriv (by ring) |>.deriv
    have h2 : deriv (fun u : ℝ ↦ (1 : ℝ) + 3 * u ^ 2) = fun u ↦ 6 * u := by
      ext u; exact (((hasDerivAt_pow 2 u).const_mul 3).const_add 1).congr_deriv (by ring) |>.deriv
    have hd2 : deriv (deriv (fun u : ℝ ↦ u + u ^ 3)) 0 = 0 := by rw [h1, h2]; simp
    have hd3 : deriv (deriv (deriv (fun u : ℝ ↦ u + u ^ 3))) 0 = 6 := by rw [h1, h2]; simp
    simpa using not_isLienardIsochronousCenter_zero_deriv_f_of_thirdDeriv_g_ne_zero zero_lt_one
      contDiff_const hg_cd rfl (by simp) (by norm_num) (by simp) hd2 (by rw [hd3]; norm_num)
end ODE
