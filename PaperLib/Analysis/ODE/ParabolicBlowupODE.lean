/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Superlinear ODE Blow-Up Bounds and Separation-of-Variables Solutions

Upper bounds on existence intervals for positive solutions of superlinear scalar ordinary
differential inequalities (pure power and Bernoulli type) together with constructive
separation-of-variables finite-time blow-up solutions for superlinear ODEs with sublinear
or lower-order absorption:

1. **Superlinear power ODI blow-up bound**: `ODE.power_odi_rpow_le_of_ge` and
   `ODE.no_solution_power_odi_of_ge` for `c * y(t) ^ m ≤ y'(t)` (`m > 1`).
2. **Bernoulli superlinear ODI blow-up bound**: `ODE.bernoulli_odi_le_of_ge` and
   `ODE.no_solution_bernoulli_odi_of_ge` for `A * y(t) ^ l - B * y(t) ≤ y'(t)`
   (`l > 1`, `B > 0`).
3. **Constructive separation-of-variables blow-up solution**:
   `ODE.exists_superlinear_ode_with_absorption_blowup`, solving
   `f'(t) = c₁ * f(t) ^ r - c₂ * f(t) ^ m` (`0 < c₁`, `0 < c₂`, `max m 1 < r`) from
   supercritical initial data `(c₂ / c₁) ^ (1 / (r - m)) < f₀` by integrating
   `(c₁ * s ^ r - c₂ * s ^ m)⁻¹` and inverting on `[0, t₀)`.
4. **Sharpness witnesses**: `ODE.exists_power_odi_blowup_sharpness`,
   `ODE.exists_bernoulli_odi_blowup_sharpness`, and
   `ODE.exists_superlinear_ode_with_absorption_eq_sharpness`.

## Main declarations

* `ODE.power_odi_rpow_le_of_ge`
* `ODE.no_solution_power_odi_of_ge`
* `ODE.bernoulli_odi_le_of_ge`
* `ODE.no_solution_bernoulli_odi_of_ge`
* `ODE.exists_superlinear_ode_with_absorption_blowup`
* `ODE.exists_power_odi_blowup_sharpness`
* `ODE.exists_bernoulli_odi_blowup_sharpness`
* `ODE.exists_superlinear_ode_with_absorption_eq_sharpness`
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace ODE

/-! ### Shared exponent-inversion helper -/

private lemma rpow_one_sub_le_of_le {K y p : ℝ} (hK : 0 < K) (hp : 1 < p)
    (hy : K ^ (-(1 / (p - 1))) ≤ y) :
    y ^ (1 - p) ≤ K := by
  have hKp_pos : 0 < K ^ (-(1 / (p - 1))) := rpow_pos_of_pos hK _
  have hp1_ne : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have hle : y ^ (1 - p) ≤ (K ^ (-(1 / (p - 1)))) ^ (1 - p) :=
    rpow_le_rpow_of_nonpos hKp_pos hy (by linarith)
  have hexp : (-(1 / (p - 1))) * (1 - p) = 1 := by
    field_simp [hp1_ne]
    ring
  rwa [← rpow_mul hK.le, hexp, rpow_one] at hle

/-! ### 1. Superlinear Power ODI Blow-Up Bound -/

section PowerODI

/-- **Superlinear power ODI blow-up bound.**
If `y : ℝ → ℝ` is continuous and strictly positive on `[0, T]` (`0 ≤ T`), differentiable on
`(0, T)`, and satisfies `c * y t ^ m ≤ deriv y t` on `(0, T)` with `1 < m`, then
`y T ^ (1 - m) ≤ y 0 ^ (1 - m) - (m - 1) * c * T`. -/
theorem power_odi_rpow_le_of_ge {y : ℝ → ℝ} {T m c : ℝ}
    (hT : 0 ≤ T) (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_diff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ y t)
    (hy_pos : ∀ t ∈ Icc 0 T, 0 < y t)
    (hm : 1 < m)
    (hodi : ∀ t ∈ Ioo 0 T, c * y t ^ m ≤ deriv y t) :
    y T ^ (1 - m) ≤ y 0 ^ (1 - m) - (m - 1) * c * T := by
  let φ : ℝ → ℝ := fun t ↦ y t ^ (1 - m) + (m - 1) * c * t
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    (hy_cont.rpow_const fun t ht ↦ Or.inl (hy_pos t ht).ne').add
      (continuousOn_const.mul continuousOn_id)
  have hφ_anti : AntitoneOn φ (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hφ_cont
      (f' := fun t ↦ (1 - m) * y t ^ (-m) * deriv y t + (m - 1) * c) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      have ht_cc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
      have hy_d : HasDerivAt y (deriv y t) t := (hy_diff t ht).hasDerivAt
      have hpow_d : HasDerivAt (fun s ↦ y s ^ (1 - m))
          ((1 - m) * y t ^ (-m) * deriv y t) t := by
        refine (hy_d.rpow_const (Or.inl (hy_pos t ht_cc).ne')).congr_deriv ?_
        rw [show (1 - m) - 1 = -m by ring]
        ring
      have hlin_d : HasDerivAt (fun s : ℝ ↦ (m - 1) * c * s) ((m - 1) * c) t := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul ((m - 1) * c)
      exact (hpow_d.add hlin_d).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht_cc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
      have hyt_pos : 0 < y t := hy_pos t ht_cc
      have hym_pos : 0 < y t ^ m := rpow_pos_of_pos hyt_pos m
      have hc_le : c ≤ y t ^ (-m) * deriv y t := by
        rw [rpow_neg hyt_pos.le, inv_mul_eq_div, le_div_iff₀ hym_pos]
        exact hodi t ht
      have hfactor : (1 - m) * y t ^ (-m) * deriv y t + (m - 1) * c =
          (m - 1) * (c - y t ^ (-m) * deriv y t) := by ring
      rw [hfactor]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hm.le) (sub_nonpos.mpr hc_le)
  have hle := hφ_anti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  simp only [φ, mul_zero, add_zero] at hle
  linarith

/-- **Finite-time blow-up criterion for the superlinear power ODI.**
Under the hypotheses of `ODE.power_odi_rpow_le_of_ge`, if `0 < c`, `0 < T₀`, and
`((m - 1) * c * T₀) ^ (-(1 / (m - 1))) ≤ y 0`, then `T < T₀`. -/
theorem no_solution_power_odi_of_ge {y : ℝ → ℝ} {T m c T₀ : ℝ}
    (hT : 0 ≤ T) (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_diff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ y t)
    (hy_pos : ∀ t ∈ Icc 0 T, 0 < y t)
    (hm : 1 < m) (hc : 0 < c)
    (hodi : ∀ t ∈ Ioo 0 T, c * y t ^ m ≤ deriv y t)
    (hT₀ : 0 < T₀) (hy₀ : ((m - 1) * c * T₀) ^ (-(1 / (m - 1))) ≤ y 0) :
    T < T₀ := by
  have hbound := power_odi_rpow_le_of_ge hT hy_cont hy_diff hy_pos hm hodi
  have hyT_pos : 0 < y T ^ (1 - m) := rpow_pos_of_pos (hy_pos T (right_mem_Icc.mpr hT)) _
  have hK_pos : 0 < (m - 1) * c * T₀ := mul_pos (mul_pos (sub_pos.mpr hm) hc) hT₀
  have hy0_le : y 0 ^ (1 - m) ≤ (m - 1) * c * T₀ := rpow_one_sub_le_of_le hK_pos hm hy₀
  have hmul_lt : (m - 1) * c * T < (m - 1) * c * T₀ := by linarith
  exact lt_of_mul_lt_mul_left hmul_lt (mul_pos (sub_pos.mpr hm) hc).le

end PowerODI

/-! ### 2. Bernoulli Superlinear ODI Blow-Up Bound -/

section BernoulliODI

/-- **Bernoulli superlinear ODI blow-up bound.**
If `y : ℝ → ℝ` is continuous and strictly positive on `[0, T]` (`0 ≤ T`), differentiable on
`(0, T)`, and satisfies `A * y t ^ l - B * y t ≤ deriv y t` on `(0, T)` with `1 < l` and
`0 < B`, then
`Real.exp (-(l - 1) * B * T) * y T ^ (1 - l) ≤`
`y 0 ^ (1 - l) - (A / B) * (1 - Real.exp (-(l - 1) * B * T))`. -/
theorem bernoulli_odi_le_of_ge {y : ℝ → ℝ} {T l A B : ℝ}
    (hT : 0 ≤ T) (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_diff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ y t)
    (hy_pos : ∀ t ∈ Icc 0 T, 0 < y t)
    (hl : 1 < l) (hB : 0 < B)
    (hodi : ∀ t ∈ Ioo 0 T, A * y t ^ l - B * y t ≤ deriv y t) :
    Real.exp (-(l - 1) * B * T) * y T ^ (1 - l) ≤
      y 0 ^ (1 - l) - (A / B) * (1 - Real.exp (-(l - 1) * B * T)) := by
  let p : ℝ := (l - 1) * B
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-p * t) * y t ^ (1 - l) - (A / B) * Real.exp (-p * t)
  have hexp_cont : Continuous (fun t : ℝ ↦ Real.exp (-p * t)) :=
    continuous_exp.comp (continuous_const.mul continuous_id)
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    (hexp_cont.continuousOn.mul
      (hy_cont.rpow_const fun t ht ↦ Or.inl (hy_pos t ht).ne')).sub
      (continuousOn_const.mul hexp_cont.continuousOn)
  have hφ_anti : AntitoneOn φ (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hφ_cont
      (f' := fun t ↦ (l - 1) * Real.exp (-p * t) * y t ^ (-l) *
        (A * y t ^ l - B * y t - deriv y t)) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      have ht_cc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
      have hyt_pos : 0 < y t := hy_pos t ht_cc
      have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-p * s)) (-p * Real.exp (-p * t)) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ -p * s) (-p) t := by
          simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-p)
        simpa only [mul_comm] using hlin.exp
      have hy_d : HasDerivAt y (deriv y t) t := (hy_diff t ht).hasDerivAt
      have hpow_d : HasDerivAt (fun s ↦ y s ^ (1 - l))
          ((1 - l) * y t ^ (-l) * deriv y t) t := by
        refine (hy_d.rpow_const (Or.inl hyt_pos.ne')).congr_deriv ?_
        rw [show (1 - l) - 1 = -l by ring]
        ring
      have hcomb := (hexp_d.mul hpow_d).sub (hexp_d.const_mul (A / B))
      refine hcomb.hasDerivWithinAt.congr_deriv ?_
      have hpow_l : y t ^ (-l) * y t ^ l = 1 := by
        rw [← rpow_add hyt_pos, neg_add_cancel, rpow_zero]
      have hpow_one : y t ^ (-l) * y t = y t ^ (1 - l) := by
        nth_rw 2 [← rpow_one (y t)]
        rw [← rpow_add hyt_pos, neg_add_eq_sub]
      calc
        -p * Real.exp (-p * t) * y t ^ (1 - l) +
            Real.exp (-p * t) * ((1 - l) * y t ^ (-l) * deriv y t) -
            A / B * (-p * Real.exp (-p * t))
          = (l - 1) * Real.exp (-p * t) *
              (A - B * y t ^ (1 - l) - y t ^ (-l) * deriv y t) := by
            dsimp only [p]
            field_simp [hB.ne']
            ring
        _ = (l - 1) * Real.exp (-p * t) *
              (A * (y t ^ (-l) * y t ^ l) - B * (y t ^ (-l) * y t) - y t ^ (-l) * deriv y t) := by
            rw [hpow_l, hpow_one, mul_one]
        _ = (l - 1) * Real.exp (-p * t) * y t ^ (-l) *
              (A * y t ^ l - B * y t - deriv y t) := by ring
    · intro t ht
      rw [interior_Icc] at ht
      have hyt_pos : 0 < y t := hy_pos t (Ioo_subset_Icc_self ht)
      have hpref : 0 ≤ (l - 1) * Real.exp (-p * t) * y t ^ (-l) :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hl.le) (exp_pos _).le)
          (rpow_nonneg hyt_pos.le _)
      exact mul_nonpos_of_nonneg_of_nonpos hpref (sub_nonpos.mpr (hodi t ht))
  have hle := hφ_anti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  have hpT : -(l - 1) * B * T = -p * T := by dsimp only [p]; ring
  simp only [φ, mul_zero, exp_zero, one_mul, mul_one] at hle
  rw [hpT]
  linarith

/-- **Finite-time blow-up criterion for the Bernoulli superlinear ODI.**
Under the hypotheses of `ODE.bernoulli_odi_le_of_ge`, if `0 < A`, `0 < T₀`, and
`((A / B) * (1 - Real.exp (-(l - 1) * B * T₀))) ^ (-(1 / (l - 1))) ≤ y 0`, then `T < T₀`. -/
theorem no_solution_bernoulli_odi_of_ge {y : ℝ → ℝ} {T l A B T₀ : ℝ}
    (hT : 0 ≤ T) (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_diff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ y t)
    (hy_pos : ∀ t ∈ Icc 0 T, 0 < y t)
    (hl : 1 < l) (hA : 0 < A) (hB : 0 < B)
    (hodi : ∀ t ∈ Ioo 0 T, A * y t ^ l - B * y t ≤ deriv y t)
    (hT₀ : 0 < T₀)
    (hy₀ : ((A / B) * (1 - Real.exp (-(l - 1) * B * T₀))) ^ (-(1 / (l - 1))) ≤ y 0) :
    T < T₀ := by
  have hbound := bernoulli_odi_le_of_ge hT hy_cont hy_diff hy_pos hl hB hodi
  have hlhs_pos : 0 < Real.exp (-(l - 1) * B * T) * y T ^ (1 - l) :=
    mul_pos (exp_pos _) (rpow_pos_of_pos (hy_pos T (right_mem_Icc.mpr hT)) _)
  have hl1_pos : 0 < l - 1 := sub_pos.mpr hl
  have hAB_pos : 0 < A / B := div_pos hA hB
  have hexp_lt : Real.exp (-(l - 1) * B * T₀) < 1 := by
    rw [exp_lt_one_iff]
    nlinarith [mul_pos hl1_pos hB, hT₀]
  have hK_pos : 0 < (A / B) * (1 - Real.exp (-(l - 1) * B * T₀)) :=
    mul_pos hAB_pos (sub_pos.mpr hexp_lt)
  have hy0_le : y 0 ^ (1 - l) ≤ (A / B) * (1 - Real.exp (-(l - 1) * B * T₀)) :=
    rpow_one_sub_le_of_le hK_pos hl hy₀
  have hAB_lt : (A / B) * (1 - Real.exp (-(l - 1) * B * T)) <
      (A / B) * (1 - Real.exp (-(l - 1) * B * T₀)) := by linarith
  have hexp_cmp : Real.exp (-(l - 1) * B * T₀) < Real.exp (-(l - 1) * B * T) := by
    have h1 := lt_of_mul_lt_mul_left hAB_lt hAB_pos.le
    linarith
  rw [exp_lt_exp] at hexp_cmp
  have hmul_lt : (l - 1) * B * T < (l - 1) * B * T₀ := by linarith
  exact lt_of_mul_lt_mul_left hmul_lt (mul_pos hl1_pos hB).le

end BernoulliODI

/-! ### 3. Constructive Separation-of-Variables ODE Blow-Up Solution -/

section SeparationBlowup

/-- **Constructive separation-of-variables finite-time blow-up solution** for the superlinear ODE
with absorption `f'(t) = c₁ * f(t) ^ r - c₂ * f(t) ^ m` (`0 < c₁`, `0 < c₂`,
`max m 1 < r`) starting strictly above the equilibrium `(c₂ / c₁) ^ (1 / (r - m)) < f₀`. -/
theorem exists_superlinear_ode_with_absorption_blowup
    {c₁ c₂ r m f₀ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hr : max m 1 < r)
    (hf₀ : (c₂ / c₁) ^ (1 / (r - m)) < f₀) :
    ∃ (t₀ : ℝ) (f : ℝ → ℝ),
      0 < t₀ ∧
      f 0 = f₀ ∧
      (∀ t ∈ Ico 0 t₀, f₀ ≤ f t) ∧
      MonotoneOn f (Ico 0 t₀) ∧
      ContinuousOn f (Ico 0 t₀) ∧
      (∀ t ∈ Ico 0 t₀, HasDerivWithinAt f (c₁ * f t ^ r - c₂ * f t ^ m) (Ici 0) t) ∧
      (∀ t ∈ Ioo 0 t₀, HasDerivAt f (c₁ * f t ^ r - c₂ * f t ^ m) t) ∧
      ContinuousOn (fun t ↦ deriv f t) (Ioo 0 t₀) ∧
      Tendsto f (𝓝[<] t₀) atTop := by
  classical
  have hm_lt_r : m < r := (le_max_left m 1).trans_lt hr
  have h1_lt_r : 1 < r := (le_max_right m 1).trans_lt hr
  have hrm_pos : 0 < r - m := sub_pos.mpr hm_lt_r
  let q : ℝ := (c₂ / c₁) ^ (1 / (r - m))
  have hq_pos : 0 < q := rpow_pos_of_pos (div_pos hc₂ hc₁) _
  have hf₀_pos : 0 < f₀ := hq_pos.trans hf₀
  let g : ℝ → ℝ := fun s ↦ c₁ * s ^ r - c₂ * s ^ m
  let invG : ℝ → ℝ := fun s ↦ (g s)⁻¹
  have hg_pos : ∀ s ∈ Ioi q, 0 < g s := by
    intro s hs
    have hs_pos : 0 < s := hq_pos.trans hs
    have hq_pow : q ^ (r - m) = c₂ / c₁ := by
      dsimp only [q]
      rw [← rpow_mul (div_pos hc₂ hc₁).le, one_div_mul_cancel hrm_pos.ne', rpow_one]
    have hpow_lt : c₂ / c₁ < s ^ (r - m) := by
      rw [← hq_pow]
      exact rpow_lt_rpow hq_pos.le hs hrm_pos
    have hfact : g s = c₁ * s ^ m * (s ^ (r - m) - c₂ / c₁) := by
      dsimp only [g]
      have hsr : s ^ m * s ^ (r - m) = s ^ r := by
        rw [← rpow_add hs_pos]
        congr 1
        ring
      calc
        c₁ * s ^ r - c₂ * s ^ m = c₁ * (s ^ m * s ^ (r - m)) - c₂ * s ^ m := by rw [hsr]
        _ = c₁ * s ^ m * (s ^ (r - m) - c₂ / c₁) := by field_simp [hc₁.ne']
    rw [hfact]
    exact mul_pos (mul_pos hc₁ (rpow_pos_of_pos hs_pos m)) (sub_pos.mpr hpow_lt)
  have hinvG_pos : ∀ s ∈ Ioi q, 0 < invG s := fun s hs ↦ inv_pos.mpr (hg_pos s hs)
  have hg_cont : ContinuousOn g (Ioi q) := by
    refine (continuousOn_const.mul ?_).sub (continuousOn_const.mul ?_)
    · exact continuousOn_id.rpow_const fun s hs ↦ Or.inl (hq_pos.trans hs).ne'
    · exact continuousOn_id.rpow_const fun s hs ↦ Or.inl (hq_pos.trans hs).ne'
  have hinvG_cont : ContinuousOn invG (Ioi q) :=
    hg_cont.inv₀ fun s hs ↦ (hg_pos s hs).ne'
  -- Asymptotic lower bound `c_* * s ^ r ≤ g s` for `s ≥ f₀` yielding integrability on `Ioi f₀`.
  let cStar : ℝ := c₁ - c₂ * f₀ ^ (m - r)
  have hcStar_pos : 0 < cStar := by
    have hprod : cStar * f₀ ^ r = g f₀ := by
      dsimp only [cStar, g]
      have hmr : f₀ ^ (m - r) * f₀ ^ r = f₀ ^ m := by
        rw [← rpow_add hf₀_pos]
        congr 1
        ring
      calc
        (c₁ - c₂ * f₀ ^ (m - r)) * f₀ ^ r = c₁ * f₀ ^ r - c₂ * (f₀ ^ (m - r) * f₀ ^ r) := by
          ring
        _ = c₁ * f₀ ^ r - c₂ * f₀ ^ m := by rw [hmr]
    have hg0 : 0 < g f₀ := hg_pos f₀ hf₀
    rw [← hprod] at hg0
    exact pos_of_mul_pos_left hg0 (rpow_pos_of_pos hf₀_pos r).le
  have hdom_ge : ∀ s : ℝ, f₀ ≤ s → cStar * s ^ r ≤ g s := by
    intro s hs
    have hs_pos : 0 < s := hf₀_pos.trans_le hs
    have hpow_le : s ^ (m - r) ≤ f₀ ^ (m - r) :=
      rpow_le_rpow_of_nonpos hf₀_pos hs (by linarith)
    have hc_le : cStar ≤ c₁ - c₂ * s ^ (m - r) := by
      dsimp only [cStar]
      nlinarith [hc₂]
    have hmul := mul_le_mul_of_nonneg_right hc_le (rpow_pos_of_pos hs_pos r).le
    have hsr : s ^ (m - r) * s ^ r = s ^ m := by
      rw [← rpow_add hs_pos]
      congr 1
      ring
    calc
      cStar * s ^ r ≤ (c₁ - c₂ * s ^ (m - r)) * s ^ r := hmul
      _ = c₁ * s ^ r - c₂ * (s ^ (m - r) * s ^ r) := by ring
      _ = g s := by rw [hsr]
  have hint_Ioi : IntegrableOn invG (Ioi f₀) := by
    have hpow_int : IntegrableOn (fun s ↦ cStar⁻¹ * s ^ (-r)) (Ioi f₀) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -r < -1) hf₀_pos).const_mul cStar⁻¹
    have hmeas : AEStronglyMeasurable invG (volume.restrict (Ioi f₀)) :=
      (hinvG_cont.mono (Ioi_subset_Ioi hf₀.le)).aestronglyMeasurable measurableSet_Ioi
    refine hpow_int.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs_f₀ : f₀ ≤ s := (mem_Ioi.mp hs).le
    have hs_pos : 0 < s := hf₀_pos.trans (mem_Ioi.mp hs)
    have hs_q : s ∈ Ioi q := hf₀.trans (mem_Ioi.mp hs)
    have hinv_pos : 0 < invG s := hinvG_pos s hs_q
    have hnorm : ‖invG s‖ = invG s := by rw [Real.norm_eq_abs, abs_of_pos hinv_pos]
    rw [hnorm]
    have hle : invG s ≤ (cStar * s ^ r)⁻¹ :=
      inv_anti₀ (mul_pos hcStar_pos (rpow_pos_of_pos hs_pos r)) (hdom_ge s hs_f₀)
    simpa only [mul_inv, ← rpow_neg hs_pos.le] using hle
  -- Define separation time map `T` and blow-up time `t₀`.
  let T : ℝ → ℝ := fun y ↦ ∫ s in f₀..y, invG s
  let t₀ : ℝ := ∫ s in Ioi f₀, invG s
  have hT_int : ∀ y ∈ Ioi q, IntervalIntegrable invG volume f₀ y := fun y hy ↦ by
    refine (hinvG_cont.mono ?_).intervalIntegrable
    intro s hs
    exact (lt_min hf₀ hy).trans_le hs.1
  have hT_deriv : ∀ y ∈ Ioi q, HasDerivAt T (invG y) y := fun y hy ↦ by
    refine intervalIntegral.integral_hasDerivAt_right (hT_int y hy) ?_
      (hinvG_cont.continuousAt (isOpen_Ioi.mem_nhds hy))
    exact hinvG_cont.stronglyMeasurableAtFilter isOpen_Ioi y hy
  have hT_cont : ContinuousOn T (Ioi q) := fun y hy ↦
    (hT_deriv y hy).continuousAt.continuousWithinAt
  have hT_strictMono : StrictMonoOn T (Ioi q) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi q) hT_cont fun y hy ↦ ?_
    rw [interior_Ioi] at hy
    rw [(hT_deriv y hy).deriv]
    exact hinvG_pos y hy
  have hT_f₀ : T f₀ = 0 := intervalIntegral.integral_same
  have hT_tend : Tendsto T atTop (𝓝 t₀) :=
    intervalIntegral_tendsto_integral_Ioi f₀ hint_Ioi tendsto_id
  have ht₀_pos : 0 < t₀ := by
    have hsplit : Ioi f₀ = Ioc f₀ (f₀ + 1) ∪ Ioi (f₀ + 1) :=
      (Ioc_union_Ioi_eq_Ioi (by linarith : f₀ ≤ f₀ + 1)).symm
    have hint_loc : IntegrableOn invG (Ioc f₀ (f₀ + 1)) :=
      hint_Ioi.mono_set Ioc_subset_Ioi_self
    have hint_tail : IntegrableOn invG (Ioi (f₀ + 1)) :=
      hint_Ioi.mono_set (Ioi_subset_Ioi (by linarith))
    have hleft_pos : 0 < ∫ s in f₀..(f₀ + 1), invG s := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        (hT_int (f₀ + 1) (lt_trans hf₀ (by linarith))) ?_ (by linarith)
      intro s hs
      exact hinvG_pos s (hf₀.trans hs.1)
    have hright_nonneg : 0 ≤ ∫ s in Ioi (f₀ + 1), invG s := by
      refine setIntegral_nonneg measurableSet_Ioi fun s hs ↦ ?_
      exact (hinvG_pos s (hf₀.trans (lt_trans (by linarith) hs))).le
    have hadd : t₀ = (∫ s in Ioc f₀ (f₀ + 1), invG s) + ∫ s in Ioi (f₀ + 1), invG s := by
      dsimp only [t₀]
      rw [hsplit]
      exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_loc hint_tail
    rw [intervalIntegral.integral_of_le (by linarith : f₀ ≤ f₀ + 1)] at hleft_pos
    linarith
  have hT_lt_t₀ : ∀ y ∈ Ioi q, T y < t₀ := by
    intro y hy
    let y₁ : ℝ := max y f₀ + 1
    have hy₁_gt : y < y₁ := (le_max_left y f₀).trans_lt (lt_add_one _)
    have hy₁_q : y₁ ∈ Ioi q := hy.trans hy₁_gt
    have hTy_lt : T y < T y₁ := hT_strictMono hy hy₁_q hy₁_gt
    have hTy₁_le : T y₁ ≤ t₀ := by
      refine ge_of_tendsto hT_tend ?_
      filter_upwards [eventually_ge_atTop y₁] with z hz
      exact hT_strictMono.monotoneOn hy₁_q (hy₁_q.trans_le hz) hz
    exact hTy_lt.trans_le hTy₁_le
  -- Shift left endpoint slightly below `f₀` so `0` lies in the interior of the inverted domain.
  let a' : ℝ := (q + f₀) / 2
  have ha'_gt : q < a' := by dsimp only [a']; linarith
  have ha'_lt : a' < f₀ := by dsimp only [a']; linarith
  let tNeg : ℝ := T a'
  have htNeg_neg : tNeg < 0 := by
    dsimp only [tNeg]
    rw [← hT_f₀]
    exact hT_strictMono ha'_gt hf₀ ha'_lt
  have h_exists : ∀ t ∈ Ioo tNeg t₀, ∃ y ∈ Ioi a', T y = t := by
    intro t ht
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hT_tend.eventually (Ioi_mem_nhds ht.2))
    let M' : ℝ := max M (a' + 1)
    have ha'M' : a' < M' := (lt_add_one a').trans_le (le_max_right M (a' + 1))
    have hTM' : t < T M' := hM M' (le_max_left M (a' + 1))
    have hsub : Icc a' M' ⊆ Ioi q := fun s hs ↦ ha'_gt.trans_le hs.1
    obtain ⟨y, hy_mem, hy_eq⟩ :=
      intermediate_value_Ioo ha'M'.le (hT_cont.mono hsub) ⟨ht.1, hTM'⟩
    exact ⟨y, hy_mem.1, hy_eq⟩
  let f : ℝ → ℝ := fun t ↦ if ht : t ∈ Ioo tNeg t₀ then (h_exists t ht).choose else f₀
  have hf_mem : ∀ t ∈ Ioo tNeg t₀, f t ∈ Ioi a' := fun t ht ↦ by
    dsimp only [f]
    split_ifs
    exact (h_exists t ht).choose_spec.1
  have hf_right_inv : ∀ t ∈ Ioo tNeg t₀, T (f t) = t := fun t ht ↦ by
    dsimp only [f]
    split_ifs
    exact (h_exists t ht).choose_spec.2
  have hf_left_inv : ∀ y ∈ Ioi a', f (T y) = y := fun y hy ↦ by
    have hy_q : y ∈ Ioi q := ha'_gt.trans hy
    have hTy_mem : T y ∈ Ioo tNeg t₀ :=
      ⟨hT_strictMono ha'_gt hy_q hy, hT_lt_t₀ y hy_q⟩
    have hTf : T (f (T y)) = T y := hf_right_inv (T y) hTy_mem
    exact hT_strictMono.injOn (ha'_gt.trans (hf_mem (T y) hTy_mem)) hy_q hTf
  have hf_strictMono : StrictMonoOn f (Ioo tNeg t₀) := by
    intro t₁ ht₁ t₂ ht₂ hlt
    have h1 : f t₁ ∈ Ioi q := ha'_gt.trans (hf_mem t₁ ht₁)
    have h2 : f t₂ ∈ Ioi q := ha'_gt.trans (hf_mem t₂ ht₂)
    rw [← hT_strictMono.lt_iff_lt h1 h2, hf_right_inv t₁ ht₁, hf_right_inv t₂ ht₂]
    exact hlt
  have hIco_sub : Ico 0 t₀ ⊆ Ioo tNeg t₀ := fun t ht ↦ ⟨htNeg_neg.trans_le ht.1, ht.2⟩
  have hf_zero : f 0 = f₀ := by
    have h0_mem : (0 : ℝ) ∈ Ioo tNeg t₀ := ⟨htNeg_neg, ht₀_pos⟩
    exact hT_strictMono.injOn (ha'_gt.trans (hf_mem 0 h0_mem)) hf₀
      ((hf_right_inv 0 h0_mem).trans hT_f₀.symm)
  have hf_cont_Ioo : ∀ t ∈ Ioo tNeg t₀, ContinuousAt f t := fun t ht ↦ by
    have hsub_img : Ioi a' ⊆ f '' Ioo tNeg t₀ := fun y hy ↦
      ⟨T y, ⟨hT_strictMono ha'_gt (ha'_gt.trans hy) hy, hT_lt_t₀ y (ha'_gt.trans hy)⟩,
        hf_left_inv y hy⟩
    exact hf_strictMono.continuousAt_of_image_mem_nhds (Ioo_mem_nhds ht.1 ht.2)
      (mem_of_superset (isOpen_Ioi.mem_nhds (hf_mem t ht)) hsub_img)
  have hf_deriv_Ioo : ∀ t ∈ Ioo tNeg t₀,
      HasDerivAt f (c₁ * f t ^ r - c₂ * f t ^ m) t := fun t ht ↦ by
    have hft_q : f t ∈ Ioi q := ha'_gt.trans (hf_mem t ht)
    have hfg : ∀ᶠ s in 𝓝 t, T (f s) = s :=
      eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) hf_right_inv
    have hinv_d := HasDerivAt.of_local_left_inverse (hf_cont_Ioo t ht) (hT_deriv (f t) hft_q)
      (hinvG_pos (f t) hft_q).ne' hfg
    simpa only [invG, g, inv_inv] using hinv_d
  have hf_ge : ∀ t ∈ Ico 0 t₀, f₀ ≤ f t := fun t ht ↦ by
    rw [← hf_zero]
    exact hf_strictMono.monotoneOn ⟨htNeg_neg, ht₀_pos⟩ (hIco_sub ht) ht.1
  have hf_deriv_oo : ∀ t ∈ Ioo 0 t₀, HasDerivAt f (c₁ * f t ^ r - c₂ * f t ^ m) t :=
    fun t ht ↦ hf_deriv_Ioo t (hIco_sub (Ioo_subset_Ico_self ht))
  have hf_cont_Ico : ContinuousOn f (Ico 0 t₀) :=
    fun t ht ↦ (hf_cont_Ioo t (hIco_sub ht)).continuousWithinAt
  have hderiv_cont : ContinuousOn (fun t ↦ deriv f t) (Ioo 0 t₀) := by
    have hf_oo : ContinuousOn f (Ioo 0 t₀) := hf_cont_Ico.mono Ioo_subset_Ico_self
    have hf_pos_oo : ∀ t ∈ Ioo 0 t₀, 0 < f t :=
      fun t ht ↦ hf₀_pos.trans_le (hf_ge t (Ioo_subset_Ico_self ht))
    have hrhs_cont : ContinuousOn (fun t ↦ c₁ * f t ^ r - c₂ * f t ^ m) (Ioo 0 t₀) :=
      (continuousOn_const.mul (hf_oo.rpow_const fun t ht ↦ Or.inl (hf_pos_oo t ht).ne')).sub
        (continuousOn_const.mul (hf_oo.rpow_const fun t ht ↦ Or.inl (hf_pos_oo t ht).ne'))
    exact hrhs_cont.congr fun t ht ↦ (hf_deriv_oo t ht).deriv
  have hf_tend : Tendsto f (𝓝[<] t₀) atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    let y₀ : ℝ := max M (f₀ + 1)
    have hy₀_a' : y₀ ∈ Ioi a' := ha'_lt.trans ((lt_add_one f₀).trans_le (le_max_right M (f₀ + 1)))
    have hy₀_q : y₀ ∈ Ioi q := ha'_gt.trans hy₀_a'
    have hTy₀_lt : T y₀ < t₀ := hT_lt_t₀ y₀ hy₀_q
    have hTy₀_gt : tNeg < T y₀ := hT_strictMono ha'_gt hy₀_q hy₀_a'
    filter_upwards [Ico_mem_nhdsLT hTy₀_lt] with t ht
    have ht_mem : t ∈ Ioo tNeg t₀ := ⟨hTy₀_gt.trans_le ht.1, ht.2⟩
    have hft_q : f t ∈ Ioi q := ha'_gt.trans (hf_mem t ht_mem)
    have hT_le : T y₀ ≤ T (f t) := by
      rw [hf_right_inv t ht_mem]
      exact ht.1
    have hy₀_le_ft : y₀ ≤ f t := (hT_strictMono.le_iff_le hy₀_q hft_q).mp hT_le
    exact (le_max_left M (f₀ + 1)).trans hy₀_le_ft
  exact ⟨t₀, f, ht₀_pos, hf_zero, hf_ge, hf_strictMono.monotoneOn.mono hIco_sub,
    hf_cont_Ico, fun t ht ↦ (hf_deriv_Ioo t (hIco_sub ht)).hasDerivWithinAt,
    hf_deriv_oo, hderiv_cont, hf_tend⟩

end SeparationBlowup

/-! ### 4. Witnesses and Sharpness Checks -/

section Witnesses

/-- **Power ODI blow-up sharpness witness**: for `m = 2`, `c = 1`, and threshold `T₀ = 1`,
`y(t) = (1 - t)⁻¹` satisfies `y'(t) = y(t) ^ 2` with `y 0 = 1 = ((2 - 1) * 1 * 1) ^ (-1)`,
saturates `ODE.power_odi_rpow_le_of_ge` with equality on `[0, T]` for every `0 ≤ T < 1`, and
blows up as `t → 1⁻`, proving `T < 1` in `ODE.no_solution_power_odi_of_ge` is sharp. -/
theorem exists_power_odi_blowup_sharpness :
    ∃ y : ℝ → ℝ,
      y 0 = 1 ∧
      ContinuousOn y (Ico 0 1) ∧
      (∀ T ∈ Ico (0 : ℝ) 1,
        y T ^ (1 - (2 : ℝ)) = y 0 ^ (1 - (2 : ℝ)) - ((2 : ℝ) - 1) * 1 * T) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt y (1 * y t ^ (2 : ℝ)) t) ∧
      Tendsto y (𝓝[<] (1 : ℝ)) atTop := by
  let y : ℝ → ℝ := fun t ↦ (1 - t)⁻¹
  refine ⟨y, by simp [y], ?_, ?_, ?_, ?_⟩
  · refine (continuousOn_const.sub continuousOn_id).inv₀ fun t ht ↦ ?_
    change 1 - t ≠ 0
    linarith [ht.2]
  · intro T _
    simp only [y, sub_zero, inv_one, one_rpow]
    rw [show (1 - (2 : ℝ)) = (-1 : ℝ) by norm_num, rpow_neg_one, inv_inv]
    ring
  · intro t ht
    have hpos : 0 < 1 - t := sub_pos.mpr ht.2
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      ((hasDerivAt_id' t).const_sub (1 : ℝ)).congr_deriv (by ring)
    refine (hlin.inv hpos.ne').congr_deriv ?_
    simp only [y, rpow_two]
    field_simp [hpos.ne']
  · have hlin_tend : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : Continuous (fun t : ℝ ↦ 1 - t) := by fun_prop
        simpa only [sub_self] using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_pos.mpr (mem_Iio.mp ht)
    exact tendsto_inv_nhdsGT_zero.comp hlin_tend

/-- **Bernoulli ODI blow-up sharpness witness**: for `l = 2`, `A = 1`, `B = 1`, and
`T₀ = Real.log 2`, `y(t) = (1 - Real.exp t / 2)⁻¹` satisfies `y'(t) = y(t) ^ 2 - y(t)` with
`y 0 = 2 = (1 - Real.exp (-Real.log 2))⁻¹`, saturates `ODE.bernoulli_odi_le_of_ge` with equality
on `[0, T]` for every `0 ≤ T < Real.log 2`, and blows up as `t → (Real.log 2)⁻`. -/
theorem exists_bernoulli_odi_blowup_sharpness :
    ∃ y : ℝ → ℝ,
      y 0 = 2 ∧
      y 0 = ((1 / 1) * (1 - Real.exp (-((2 : ℝ) - 1) * 1 * Real.log 2))) ^
        (-(1 / ((2 : ℝ) - 1))) ∧
      ContinuousOn y (Ico 0 (Real.log 2)) ∧
      (∀ T ∈ Ico (0 : ℝ) (Real.log 2),
        Real.exp (-((2 : ℝ) - 1) * 1 * T) * y T ^ (1 - (2 : ℝ)) =
          y 0 ^ (1 - (2 : ℝ)) - (1 / 1) * (1 - Real.exp (-((2 : ℝ) - 1) * 1 * T))) ∧
      (∀ t ∈ Ioo (0 : ℝ) (Real.log 2), HasDerivAt y (1 * y t ^ (2 : ℝ) - 1 * y t) t) ∧
      Tendsto y (𝓝[<] Real.log 2) atTop := by
  let y : ℝ → ℝ := fun t ↦ (1 - Real.exp t / 2)⁻¹
  have hy0 : y 0 = 2 := by
    dsimp only [y]
    norm_num [exp_zero]
  have hden_pos : ∀ t < Real.log 2, 0 < 1 - Real.exp t / 2 := fun t ht ↦ by
    have hexp : Real.exp t < 2 := by
      rw [← exp_log (by norm_num : (0 : ℝ) < 2)]
      exact exp_lt_exp.mpr ht
    linarith
  refine ⟨y, hy0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hy0]
    norm_num [exp_neg, exp_log (by norm_num : (0 : ℝ) < 2)]
  · refine (continuousOn_const.sub ((continuous_exp.continuousOn).div_const 2)).inv₀
      fun t ht ↦ (hden_pos t ht.2).ne'
  · intro T _
    rw [hy0]
    have h_m1 : (1 - (2 : ℝ)) = (-1 : ℝ) := by norm_num
    have h_l1 : -((2 : ℝ) - 1) * 1 * T = -T := by ring
    rw [h_m1, h_l1, rpow_neg_one, rpow_neg_one]
    dsimp only [y]
    rw [inv_inv, exp_neg]
    field_simp [(exp_pos T).ne']
    ring
  · intro t ht
    have hden := hden_pos t ht.2
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp s / 2) (-Real.exp t / 2) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp s / 2) (0 - Real.exp t / 2) t :=
        (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_exp t).div_const 2)
      refine h1.congr_deriv ?_
      ring
    refine (hlin.inv hden.ne').congr_deriv ?_
    dsimp only [y]
    rw [rpow_two]
    field_simp [hden.ne']
    ring
  · have hlin_tend : Tendsto (fun t : ℝ ↦ 1 - Real.exp t / 2) (𝓝[<] Real.log 2) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : Continuous (fun t : ℝ ↦ 1 - Real.exp t / 2) := by fun_prop
        have hval : 1 - Real.exp (Real.log 2) / 2 = 0 := by
          rw [exp_log (by norm_num : (0 : ℝ) < 2)]
          norm_num
        simpa only [hval] using (hcont.tendsto (Real.log 2)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact hden_pos t (mem_Iio.mp ht)
    exact tendsto_inv_nhdsGT_zero.comp hlin_tend

/-- **Equilibrium sharpness witness for `ODE.exists_superlinear_ode_with_absorption_blowup`**:
when the initial datum equals the threshold `f₀ = (c₂ / c₁) ^ (1 / (r - m))` rather than
strictly exceeding it, the constant equilibrium `f t = f₀` is a global bounded solution on all of
`ℝ`, showing the strict threshold `< f₀` is necessary for finite-time blow-up. -/
theorem exists_superlinear_ode_with_absorption_eq_sharpness
    {c₁ c₂ r m : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hr : max m 1 < r) :
    let f₀ : ℝ := (c₂ / c₁) ^ (1 / (r - m))
    ∃ f : ℝ → ℝ,
      f 0 = f₀ ∧
      (∀ t : ℝ, HasDerivAt f (c₁ * f t ^ r - c₂ * f t ^ m) t) ∧
      (∀ t : ℝ, f t = f₀) := by
  intro f₀
  have hm_lt_r : m < r := (le_max_left m 1).trans_lt hr
  have hrm_pos : 0 < r - m := sub_pos.mpr hm_lt_r
  have hf₀_pos : 0 < f₀ := rpow_pos_of_pos (div_pos hc₂ hc₁) _
  have hrhs_zero : c₁ * f₀ ^ r - c₂ * f₀ ^ m = 0 := by
    have hpow : f₀ ^ (r - m) = c₂ / c₁ := by
      dsimp only [f₀]
      rw [← rpow_mul (div_pos hc₂ hc₁).le, one_div_mul_cancel hrm_pos.ne', rpow_one]
    have hsr : f₀ ^ m * f₀ ^ (r - m) = f₀ ^ r := by
      rw [← rpow_add hf₀_pos]
      congr 1
      ring
    calc
      c₁ * f₀ ^ r - c₂ * f₀ ^ m = c₁ * (f₀ ^ m * f₀ ^ (r - m)) - c₂ * f₀ ^ m := by rw [hsr]
      _ = c₁ * (f₀ ^ m * (c₂ / c₁)) - c₂ * f₀ ^ m := by rw [hpow]
      _ = 0 := by
        field_simp [hc₁.ne']
        ring
  refine ⟨fun _ ↦ f₀, rfl, fun t ↦ ?_, fun _ ↦ rfl⟩
  rw [hrhs_zero]
  exact hasDerivAt_const t f₀

end Witnesses

end ODE

end
