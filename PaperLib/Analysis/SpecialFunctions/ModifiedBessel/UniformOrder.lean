/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Turan
public import Mathlib.Analysis.SpecialFunctions.Arsinh

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Uniform-Order Saddle-Point Bounds and Ratio Decay for Modified Bessel Functions

This module develops large-argument ratio limits, the Debye uniform-order exponent, a uniform
Schläfli saddle-point lower bound, exponential ratio decay `besselK 0 x / besselK ν x`, and
cross-argument sublinear power dominance on `ℤ` for the modified Bessel function of the second
kind `Real.besselK` using standard Lean axioms.

## Main definitions

* `Real.besselKDebyeExp`: the Debye uniform-order exponent `y ↦ 1 - √(1 + y ^ 2) + y * arsinh y`.

## Main results

* `Real.tendsto_besselK_ratio_atTop`: `besselK (ν + 1) x / besselK ν x → 1` as `x → ∞`.
* `Real.tendsto_besselKLogDeriv_div_atTop`: `besselKLogDeriv ν x / x → 1` as `x → ∞`.
* `Real.hasDerivAt_besselKDebyeExp`, `Real.besselKDebyeExp_monoOn`, `Real.besselKDebyeExp_nonneg`,
  `Real.arsinh_half_mul_sq_le_besselKDebyeExp`, `Real.mul_log_le_besselKDebyeExp`:
  analytic and quantitative properties of `Real.besselKDebyeExp`.
* `Real.besselK_saddle_lower_bound`: uniform Schläfli saddle-point lower bound for `besselK ν x`
  valid for all `ν : ℝ` and `1 ≤ x`.
* `Real.besselK_zero_div_besselK_le`: uniform exponential decay bound for
  `besselK 0 x / besselK ν x` valid for all `ν : ℝ` and `1 ≤ x`.
* `Real.besselK_natCast_succ_le`, `Real.le_besselK_natCast_succ`: two-sided factorial growth bounds
  for `besselK ((n + 1 : ℕ) : ℝ) x`.
* `Real.besselK_rpow_le_mul_besselK_shift`: for `δ ∈ Ioo 0 1` and `0 < a, 0 < b`, there exists
  `C > 0` with `besselK (j : ℝ) a ^ δ ≤ C * besselK (j : ℝ) b` for all `j : ℤ`, together with the
  sharpness witness `Real.not_exists_besselK_le_mul_besselK_shift` at `δ = 1`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Real

/-! ### Large-argument contiguous ratio limit -/

/-- The contiguous ratio `besselK (ν + 1) x / besselK ν x` converges to `1` as `x → ∞` for every
order `ν : ℝ`. -/
theorem tendsto_besselK_ratio_atTop (ν : ℝ) :
    Tendsto (fun x ↦ besselK (ν + 1) x / besselK ν x) atTop (𝓝 1) := by
  have hlo_lim : Tendsto (fun x : ℝ ↦ 1 + ν / x) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := ν)).div_atTop tendsto_id)
  have hhi_lim : Tendsto (fun x : ℝ ↦ (1 - (ν + 1) / x)⁻¹) atTop (𝓝 1) := by
    have hsub : Tendsto (fun x : ℝ ↦ 1 - (ν + 1) / x) atTop (𝓝 (1 - 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := ν + 1)).div_atTop tendsto_id)
    simpa using hsub.inv₀ (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hld := sqrt_sq_add_sq_lt_besselKLogDeriv ν hx
    have hxle : x ≤ √(x ^ 2 + ν ^ 2) := le_sqrt_of_sq_le (by linarith [sq_nonneg ν])
    have heq := besselKLogDeriv_eq_add_one ν hx
    have hlt : x + ν < x * besselK (ν + 1) x / besselK ν x := by linarith
    have hdiv : (x + ν) / x ≤ besselK (ν + 1) x / besselK ν x := by
      rw [div_le_iff₀ hx]
      linarith [show besselK (ν + 1) x / besselK ν x * x =
        x * besselK (ν + 1) x / besselK ν x by ring]
    simpa [add_div, div_self hx.ne'] using hdiv
  · filter_upwards [eventually_gt_atTop (max 0 (ν + 1))] with x hx
    have hx0 : 0 < x := (le_max_left 0 (ν + 1)).trans_lt hx
    have hxν : ν + 1 < x := (le_max_right 0 (ν + 1)).trans_lt hx
    have hld := sqrt_sq_add_sq_lt_besselKLogDeriv (ν + 1) hx0
    have hxle : x ≤ √(x ^ 2 + (ν + 1) ^ 2) :=
      le_sqrt_of_sq_le (by linarith [sq_nonneg (ν + 1)])
    have heq : besselKLogDeriv (ν + 1) x = x * besselK ν x / besselK (ν + 1) x + (ν + 1) := by
      simpa [add_sub_cancel_right] using besselKLogDeriv_eq_sub_one (ν + 1) hx0
    have hlt : x - (ν + 1) < x * besselK ν x / besselK (ν + 1) x := by linarith
    have hpos : 0 < 1 - (ν + 1) / x := by
      rw [sub_pos, div_lt_one hx0]; exact hxν
    have hinv_le : 1 - (ν + 1) / x ≤ besselK ν x / besselK (ν + 1) x := by
      have hdiv : (x - (ν + 1)) / x ≤ besselK ν x / besselK (ν + 1) x := by
        rw [div_le_iff₀ hx0]
        linarith [show besselK ν x / besselK (ν + 1) x * x =
          x * besselK ν x / besselK (ν + 1) x by ring]
      simpa [sub_div, div_self hx0.ne'] using hdiv
    have hinv := inv_anti₀ hpos hinv_le
    rwa [inv_div] at hinv

/-- The normalized logarithmic derivative `besselKLogDeriv ν x / x` converges to `1` as `x → ∞`
for every order `ν : ℝ`. -/
theorem tendsto_besselKLogDeriv_div_atTop (ν : ℝ) :
    Tendsto (fun x ↦ besselKLogDeriv ν x / x) atTop (𝓝 1) := by
  have hlim : Tendsto (fun x : ℝ ↦ besselK (ν + 1) x / besselK ν x - ν / x) atTop (𝓝 (1 - 0)) :=
    (tendsto_besselK_ratio_atTop ν).sub (tendsto_const_nhds.div_atTop tendsto_id)
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [besselKLogDeriv_eq_add_one ν hx, sub_div, mul_div_assoc, mul_div_cancel_left₀ _ hx.ne']

/-! ### Debye uniform-order exponent -/

/-- The Debye uniform-order exponent `Φ(y) = 1 - √(1 + y ^ 2) + y * arsinh y` governing the
large-order exponential growth of `besselK ν x` via `y = |ν| / x`. -/
@[pp_nodot]
noncomputable def besselKDebyeExp (y : ℝ) : ℝ := 1 - √(1 + y ^ 2) + y * arsinh y

/-- Unfolds `Real.besselKDebyeExp` to `1 - √(1 + y ^ 2) + y * arsinh y`. -/
theorem besselKDebyeExp_def (y : ℝ) :
    besselKDebyeExp y = 1 - √(1 + y ^ 2) + y * arsinh y := rfl

@[simp, grind =]
theorem besselKDebyeExp_zero : besselKDebyeExp 0 = 0 := by
  simp [besselKDebyeExp_def]

@[simp, grind =]
theorem besselKDebyeExp_neg (y : ℝ) : besselKDebyeExp (-y) = besselKDebyeExp y := by
  simp [besselKDebyeExp_def, arsinh_neg]

@[simp, grind =]
theorem besselKDebyeExp_abs (y : ℝ) : besselKDebyeExp |y| = besselKDebyeExp y := by
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy]
  · rw [abs_of_neg hy, besselKDebyeExp_neg]

/-- The derivative of `Real.besselKDebyeExp` at `y` is `Real.arsinh y`. -/
theorem hasDerivAt_besselKDebyeExp (y : ℝ) :
    HasDerivAt besselKDebyeExp (arsinh y) y := by
  have hpos : (0 : ℝ) < 1 + y ^ 2 := by positivity
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - √(1 + t ^ 2))
      (-(2 * y / (2 * √(1 + y ^ 2)))) y := by
    have hsq : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add (1 : ℝ)
    exact ((hasDerivAt_const y (1 : ℝ)).sub (hsq.sqrt hpos.ne')).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ t * arsinh t) (1 * arsinh y + y * (√(1 + y ^ 2))⁻¹) y :=
    (hasDerivAt_id y).mul (hasDerivAt_arsinh y)
  refine (h1.add h2).congr_deriv ?_
  have hs : √(1 + y ^ 2) ≠ 0 := (sqrt_pos.mpr hpos).ne'
  field_simp [hs]
  ring

/-- `Real.besselKDebyeExp` is monotone on `[0, ∞)`. -/
theorem besselKDebyeExp_monoOn : MonotoneOn besselKDebyeExp (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun y _ ↦ (hasDerivAt_besselKDebyeExp y).continuousAt.continuousWithinAt)
    (fun y _ ↦ (hasDerivAt_besselKDebyeExp y).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ ?_)
  rw [(hasDerivAt_besselKDebyeExp y).deriv]
  exact arsinh_nonneg_iff.mpr (interior_subset hy)

/-- `Real.besselKDebyeExp` is nonnegative everywhere on `ℝ`. -/
theorem besselKDebyeExp_nonneg (y : ℝ) : 0 ≤ besselKDebyeExp y := by
  rw [← besselKDebyeExp_abs, ← besselKDebyeExp_zero]
  exact besselKDebyeExp_monoOn (le_refl 0) (abs_nonneg y) (abs_nonneg y)

private lemma two_mul_arsinh_half_mul_le_arsinh {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    2 * arsinh (1 / 2) * t ≤ arsinh t := by
  rcases ht0.eq_or_lt with rfl | ht0'
  · simp
  rcases ht.eq_or_lt with rfl | ht'
  · linarith
  obtain ⟨c₁, ⟨hc₁0, hc₁t⟩, hmv₁⟩ := exists_deriv_eq_slope arsinh ht0'
    continuous_arsinh.continuousOn
    (fun x _ ↦ (hasDerivAt_arsinh x).differentiableAt.differentiableWithinAt)
  obtain ⟨c₂, ⟨htc₂, hc₂h⟩, hmv₂⟩ := exists_deriv_eq_slope arsinh ht'
    continuous_arsinh.continuousOn
    (fun x _ ↦ (hasDerivAt_arsinh x).differentiableAt.differentiableWithinAt)
  rw [(hasDerivAt_arsinh c₁).deriv, arsinh_zero, sub_zero, sub_zero] at hmv₁
  rw [(hasDerivAt_arsinh c₂).deriv] at hmv₂
  have hle_inv : (√(1 + c₂ ^ 2))⁻¹ ≤ (√(1 + c₁ ^ 2))⁻¹ := by
    refine inv_anti₀ (sqrt_pos.mpr (by positivity)) (sqrt_le_sqrt ?_)
    have hc12 : c₁ ≤ c₂ := (hc₁t.trans htc₂).le
    nlinarith [hc₁0]
  rw [hmv₁, hmv₂] at hle_inv
  have h1 : 0 < 1 / 2 - t := by linarith
  have hcross : (arsinh (1 / 2) - arsinh t) * t ≤ arsinh t * (1 / 2 - t) := by
    rwa [div_le_div_iff₀ h1 ht0'] at hle_inv
  linarith

/-- Quadratic lower bound on `[0, 1/2]`: `arsinh (1 / 2) * y ^ 2 ≤ besselKDebyeExp y`. -/
theorem arsinh_half_mul_sq_le_besselKDebyeExp {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) :
    arsinh (1 / 2) * y ^ 2 ≤ besselKDebyeExp y := by
  let g : ℝ → ℝ := fun t ↦ besselKDebyeExp t - arsinh (1 / 2) * t ^ 2
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (arsinh t - 2 * arsinh (1 / 2) * t) t := fun t ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ arsinh (1 / 2) * s ^ 2) (2 * arsinh (1 / 2) * t) t := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (hasDerivAt_pow 2 t).const_mul (arsinh (1 / 2))
    exact (hasDerivAt_besselKDebyeExp t).sub hsq
  have hmono : MonotoneOn g (Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    rw [(hg_deriv t).deriv]
    have htI : t ∈ Icc (0 : ℝ) (1 / 2) := interior_subset ht
    linarith [two_mul_arsinh_half_mul_le_arsinh htI.1 htI.2]
  have hg0 : g 0 ≤ g y := hmono ⟨le_rfl, by norm_num⟩ ⟨hy0, hy⟩ hy0
  simpa [g] using hg0

/-- Logarithmic lower bound for positive arguments: `y * log (2 * y / exp 1) ≤ besselKDebyeExp y`
for all `0 < y`. -/
theorem mul_log_le_besselKDebyeExp {y : ℝ} (hy : 0 < y) :
    y * log (2 * y / exp 1) ≤ besselKDebyeExp y := by
  have hsqrt : √(1 + y ^ 2) ≤ 1 + y :=
    (sqrt_le_left (by linarith)).mpr (by nlinarith)
  have harsinh : log (2 * y) ≤ arsinh y := by
    rw [← log_exp (arsinh y), exp_arsinh]
    refine log_le_log (by positivity) ?_
    have hy_le : y ≤ √(1 + y ^ 2) := le_sqrt_of_sq_le (by linarith)
    linarith
  have hlog : log (2 * y / exp 1) = log (2 * y) - 1 := by
    rw [log_div (by positivity) (exp_pos 1).ne', log_exp]
  rw [besselKDebyeExp_def, hlog]
  nlinarith [mul_le_mul_of_nonneg_left harsinh hy.le]

/-! ### Uniform Schläfli saddle-point lower bound and ratio decay -/

/-- **Uniform Schläfli saddle-point lower bound**: for every order `ν : ℝ` and every `1 ≤ x`,
`exp (-1 / 2) / (2 * √(x * cosh (arsinh (|ν| / x) + 1))) *`
`exp (-x + x * besselKDebyeExp (|ν| / x)) ≤ besselK ν x`. -/
theorem besselK_saddle_lower_bound (ν : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    exp (-1 / 2) / (2 * √(x * cosh (arsinh (|ν| / x) + 1))) *
      exp (-x + x * besselKDebyeExp (|ν| / x)) ≤ besselK ν x := by
  have hx0 : 0 < x := by linarith
  rw [← besselK_abs_left ν x]
  set μ : ℝ := |ν|
  set t₀ : ℝ := arsinh (μ / x)
  set M : ℝ := x * cosh (t₀ + 1)
  set δ : ℝ := 1 / √M
  have hμ0 : 0 ≤ μ := abs_nonneg ν
  have ht₀0 : 0 ≤ t₀ := arsinh_nonneg_iff.mpr (by positivity)
  have hcosh1 : 1 ≤ cosh (t₀ + 1) := one_le_cosh (t₀ + 1)
  have hM1 : 1 ≤ M := by nlinarith
  have hMpos : 0 < M := by linarith
  have hδpos : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [div_le_one (sqrt_pos.mpr hMpos)]
    exact one_le_sqrt.mpr hM1
  let ψ : ℝ → ℝ := fun t ↦ -x * cosh t + μ * t
  let φ : ℝ → ℝ := fun t ↦ ψ t + (1 / 2) * M * (t - t₀) ^ 2
  let φ' : ℝ → ℝ := fun t ↦ -x * sinh t + μ + M * (t - t₀)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    have hψ : HasDerivAt ψ (-x * sinh t + μ) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -x * cosh s) (-x * sinh t) t :=
        (hasDerivAt_cosh t).const_mul (-x)
      have h2 : HasDerivAt (fun s : ℝ ↦ μ * s) μ t := by
        simpa using (hasDerivAt_id t).const_mul μ
      exact h1.add h2
    have hq : HasDerivAt (fun s : ℝ ↦ (1 / 2) * M * (s - t₀) ^ 2) (M * (t - t₀)) t := by
      have hsub : HasDerivAt (fun s : ℝ ↦ s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        ((hsub.pow 2).const_mul ((1 / 2) * M)).congr_deriv (by ring)
    exact hψ.add hq
  have hφ'_deriv : ∀ t : ℝ, HasDerivAt φ' (-x * cosh t + M) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -x * sinh s + μ) (-x * cosh t) t :=
      ((hasDerivAt_sinh t).const_mul (-x)).add_const μ
    have h2 : HasDerivAt (fun s : ℝ ↦ M * (s - t₀)) M t := by
      simpa using ((hasDerivAt_id t).sub_const t₀).const_mul M
    exact h1.add h2
  have hφ'_mono : MonotoneOn φ' (Icc t₀ (t₀ + δ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ (t₀ + δ))
      (fun t _ ↦ (hφ'_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hφ'_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    rw [(hφ'_deriv t).deriv]
    have htI : t ∈ Icc t₀ (t₀ + δ) := interior_subset ht
    have hle_cosh : cosh t ≤ cosh (t₀ + 1) := by
      have h1 : |t| ≤ |t₀ + 1| := by
        rw [abs_of_nonneg (ht₀0.trans htI.1), abs_of_nonneg (by linarith)]
        linarith [htI.2]
      exact cosh_le_cosh.mpr h1
    nlinarith [hMpos]
  have hφ'_zero : φ' t₀ = 0 := by
    simp only [φ', t₀, sinh_arsinh, sub_self, mul_zero, add_zero]
    field_simp [hx0.ne']
    ring
  have hφ_mono : MonotoneOn φ (Icc t₀ (t₀ + δ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ (t₀ + δ))
      (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hφ_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    rw [(hφ_deriv t).deriv, ← hφ'_zero]
    have htI : t ∈ Icc t₀ (t₀ + δ) := interior_subset ht
    exact hφ'_mono ⟨le_rfl, by linarith⟩ htI htI.1
  have hψ_t₀ : ψ t₀ = -x + x * besselKDebyeExp (μ / x) := by
    simp only [ψ, t₀, cosh_arsinh, besselKDebyeExp_def]
    field_simp [hx0.ne']
    ring
  have hψ_lower : ∀ t ∈ Icc t₀ (t₀ + δ), ψ t₀ - 1 / 2 ≤ ψ t := fun t ht ↦ by
    have hφ_le : φ t₀ ≤ φ t := hφ_mono ⟨le_rfl, by linarith⟩ ht ht.1
    have hφ0 : φ t₀ = ψ t₀ := by simp [φ]
    have hsq : (t - t₀) ^ 2 ≤ δ ^ 2 := by
      have h1 : 0 ≤ t - t₀ := by linarith [ht.1]
      have h2 : t - t₀ ≤ δ := by linarith [ht.2]
      nlinarith
    have hMδ : M * δ ^ 2 = 1 := by
      dsimp [δ]
      rw [one_div, inv_pow, sq_sqrt hMpos.le, mul_inv_cancel₀ hMpos.ne']
    have hquad : (1 / 2) * M * (t - t₀) ^ 2 ≤ 1 / 2 := by
      calc (1 / 2) * M * (t - t₀) ^ 2
          ≤ (1 / 2) * M * δ ^ 2 := by nlinarith [hMpos, hsq]
        _ = 1 / 2 := by rw [mul_assoc, hMδ, mul_one]
    dsimp [φ] at hφ_le hφ0
    linarith
  have hint_full : Integrable (fun t : ℝ ↦ exp (ψ t)) :=
    integrable_exp_neg_mul_cosh_add_mul μ hx0
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ exp (ψ t₀ - 1 / 2)) (Icc t₀ (t₀ + δ)) :=
    integrableOn_const (by simp [Real.volume_Icc])
  have hlower_int : δ * exp (ψ t₀ - 1 / 2) ≤ ∫ t in Icc t₀ (t₀ + δ), exp (ψ t) := by
    calc δ * exp (ψ t₀ - 1 / 2)
        = ∫ _ in Icc t₀ (t₀ + δ), exp (ψ t₀ - 1 / 2) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
            show t₀ + δ - t₀ = δ by ring, ENNReal.toReal_ofReal hδpos.le]
      _ ≤ ∫ t in Icc t₀ (t₀ + δ), exp (ψ t) :=
          setIntegral_mono_on hconst_int hint_full.integrableOn measurableSet_Icc
            fun t ht ↦ exp_le_exp.mpr (hψ_lower t ht)
  have hset_le : ∫ t in Icc t₀ (t₀ + δ), exp (ψ t) ≤ ∫ t : ℝ, exp (ψ t) :=
    setIntegral_le_integral hint_full (ae_of_all _ fun t ↦ (exp_pos _).le)
  have htwo : δ * exp (ψ t₀ - 1 / 2) ≤ 2 * besselK μ x := by
    rw [← integral_exp_neg_mul_cosh_add_mul μ hx0]
    exact hlower_int.trans hset_le
  have hlhs : exp (-1 / 2) / (2 * √M) * exp (ψ t₀) = δ * exp (ψ t₀ - 1 / 2) / 2 := by
    dsimp [δ]
    rw [show ψ t₀ - 1 / 2 = -1 / 2 + ψ t₀ by ring, exp_add (-1 / 2) (ψ t₀)]
    ring
  rw [← hψ_t₀, hlhs]
  linarith

/-- **Uniform exponential ratio decay**: for every order `ν : ℝ` and every `1 ≤ x`,
`besselK 0 x / besselK ν x ≤ √(2 * π * exp 1 * cosh (arsinh (|ν| / x) + 1)) *`
`exp (-x * besselKDebyeExp (|ν| / x))`. -/
theorem besselK_zero_div_besselK_le (ν : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    besselK 0 x / besselK ν x ≤
      √(2 * π * exp 1 * cosh (arsinh (|ν| / x) + 1)) *
        exp (-x * besselKDebyeExp (|ν| / x)) := by
  have hx0 : 0 < x := by linarith
  have hnum := besselK_zero_le_sqrt_pi_div_two_mul_exp_neg hx0
  have hden := besselK_saddle_lower_bound ν hx
  set C : ℝ := cosh (arsinh (|ν| / x) + 1)
  set E : ℝ := besselKDebyeExp (|ν| / x)
  have hCpos : 0 < C := cosh_pos _
  have hlo_pos : 0 < exp (-1 / 2) / (2 * √(x * C)) * exp (-x + x * E) := by positivity
  have hdiv : besselK 0 x / besselK ν x ≤
      (√(π / (2 * x)) * exp (-x)) / (exp (-1 / 2) / (2 * √(x * C)) * exp (-x + x * E)) :=
    div_le_div₀ (by positivity) hnum hlo_pos hden
  refine hdiv.trans_eq ?_
  have hpref : √(π / (2 * x)) / (exp (-1 / 2) / (2 * √(x * C))) = √(2 * π * exp 1 * C) := by
    have hs1 : 0 < √(π / (2 * x)) := sqrt_pos.mpr (by positivity)
    have hs2 : 0 < √(x * C) := sqrt_pos.mpr (by positivity)
    have h_eq : √(π / (2 * x)) / (exp (-1 / 2) / (2 * √(x * C))) =
        2 * √(π / (2 * x)) * √(x * C) * exp (1 / 2) := by
      rw [div_div_eq_mul_div, ← div_mul_eq_mul_div, show (-1 / 2 : ℝ) = -(1 / 2) by ring,
        exp_neg, div_inv_eq_mul]
      ring
    rw [h_eq]
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity),
      sq_sqrt (by positivity), ← exp_nat_mul, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num]
    field_simp [hx0.ne']
  have hexp : exp (-x) / exp (-x + x * E) = exp (-x * E) := by
    rw [← exp_sub]
    congr 1
    ring
  rw [mul_div_mul_comm, hpref, hexp]

/-! ### Factorial order bounds and cross-argument sublinear power dominance -/

/-- Factorial lower bound at positive integer orders: for `0 < x` and `n : ℕ`,
`besselK 1 x * (2 / x) ^ n * n! ≤ besselK ((n + 1 : ℕ) : ℝ) x`. -/
theorem le_besselK_natCast_succ (n : ℕ) {x : ℝ} (hx : 0 < x) :
    besselK 1 x * (2 / x) ^ n * (n.factorial : ℝ) ≤ besselK ((n + 1 : ℕ) : ℝ) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec := besselK_add_one_sub_besselK_sub_one ((n + 1 : ℕ) : ℝ) hx
    have hkm : 0 < besselK (((n + 1 : ℕ) : ℝ) - 1) x := besselK_pos _ hx
    have hstep : 2 * ((n + 1 : ℕ) : ℝ) / x * besselK ((n + 1 : ℕ) : ℝ) x ≤
        besselK (((n + 1 : ℕ) : ℝ) + 1) x := by linarith
    have hcast : (((n + 1 : ℕ) : ℝ) + 1) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast] at hstep
    calc besselK 1 x * (2 / x) ^ (n + 1) * ((n + 1).factorial : ℝ)
        = (2 * ((n + 1 : ℕ) : ℝ) / x) * (besselK 1 x * (2 / x) ^ n * (n.factorial : ℝ)) := by
          rw [Nat.factorial_succ, pow_succ]; push_cast; ring
      _ ≤ (2 * ((n + 1 : ℕ) : ℝ) / x) * besselK ((n + 1 : ℕ) : ℝ) x :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ besselK ((n + 2 : ℕ) : ℝ) x := hstep

/-- Factorial upper bound at positive integer orders: for `0 < x` and `n : ℕ`,
`besselK ((n + 1 : ℕ) : ℝ) x ≤ besselK 1 x * (2 / x + 1) ^ n * n!`. -/
theorem besselK_natCast_succ_le (n : ℕ) {x : ℝ} (hx : 0 < x) :
    besselK ((n + 1 : ℕ) : ℝ) x ≤ besselK 1 x * (2 / x + 1) ^ n * (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec := besselK_add_one_sub_besselK_sub_one ((n + 1 : ℕ) : ℝ) hx
    have habs : |((n + 1 : ℕ) : ℝ) - 1| ≤ |((n + 1 : ℕ) : ℝ)| := by
      have h1 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) - 1 := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [abs_of_nonneg h1, abs_of_nonneg (by positivity)]
      linarith
    have hmono : besselK (((n + 1 : ℕ) : ℝ) - 1) x ≤ besselK ((n + 1 : ℕ) : ℝ) x :=
      besselK_le_besselK_of_abs_le habs hx
    have hstep : besselK (((n + 1 : ℕ) : ℝ) + 1) x ≤
        (2 / x + 1) * ((n + 1 : ℕ) : ℝ) * besselK ((n + 1 : ℕ) : ℝ) x := by
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hpos : 0 < besselK ((n + 1 : ℕ) : ℝ) x := besselK_pos _ hx
      have hlin : besselK (((n + 1 : ℕ) : ℝ) + 1) x ≤
          (2 * ((n + 1 : ℕ) : ℝ) / x + 1) * besselK ((n + 1 : ℕ) : ℝ) x := by linarith
      have hdiff : (2 / x + 1) * ((n + 1 : ℕ) : ℝ) - (2 * ((n + 1 : ℕ) : ℝ) / x + 1) =
          ((n + 1 : ℕ) : ℝ) - 1 := by ring
      have hcoef : 2 * ((n + 1 : ℕ) : ℝ) / x + 1 ≤ (2 / x + 1) * ((n + 1 : ℕ) : ℝ) := by
        linarith
      exact hlin.trans (mul_le_mul_of_nonneg_right hcoef hpos.le)
    have hcast : (((n + 1 : ℕ) : ℝ) + 1) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast] at hstep
    calc besselK ((n + 2 : ℕ) : ℝ) x
        ≤ (2 / x + 1) * ((n + 1 : ℕ) : ℝ) * besselK ((n + 1 : ℕ) : ℝ) x := hstep
      _ ≤ (2 / x + 1) * ((n + 1 : ℕ) : ℝ) *
            (besselK 1 x * (2 / x + 1) ^ n * (n.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = besselK 1 x * (2 / x + 1) ^ (n + 1) * ((n + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ, pow_succ]; push_cast; ring

/-- **Cross-argument sublinear power dominance on `ℤ`**: for every `δ ∈ (0, 1)` and any
`0 < a`, `0 < b`, there exists `C > 0` such that `besselK (j : ℝ) a ^ δ ≤ C * besselK (j : ℝ) b`
for all `j : ℤ`. -/
theorem besselK_rpow_le_mul_besselK_shift {δ a b : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (ha : 0 < a) (hb : 0 < b) :
    ∃ C > 0, ∀ j : ℤ, besselK (j : ℝ) a ^ δ ≤ C * besselK (j : ℝ) b := by
  have hα : 0 < 1 - δ := sub_pos.mpr hδ.2
  set R : ℝ := (2 / a + 1) ^ δ / (2 / b)
  set ρ : ℝ := R ^ (1 / (1 - δ))
  have hRpos : 0 < R := by positivity
  have hlim : Tendsto (fun k : ℕ ↦ ρ ^ k / (k.factorial : ℝ)) atTop (𝓝 0) :=
    FloorSemiring.tendsto_pow_div_factorial_atTop ρ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually_lt_const zero_lt_one)
  let r : ℕ → ℝ := fun n ↦ besselK (n : ℝ) a ^ δ / besselK (n : ℝ) b
  let C₀ : ℝ := besselK 1 a ^ δ / besselK 1 b
  have hC₀_pos : 0 < C₀ := div_pos (rpow_pos_of_pos (besselK_pos 1 ha) δ) (besselK_pos 1 hb)
  let C : ℝ := max C₀ ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ r)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun j ↦ ?_⟩
  have habs_a : besselK (j : ℝ) a = besselK (j.natAbs : ℝ) a := by
    rw [← besselK_abs_left (j : ℝ) a, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have habs_b : besselK (j : ℝ) b = besselK (j.natAbs : ℝ) b := by
    rw [← besselK_abs_left (j : ℝ) b, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [habs_a, habs_b, ← div_le_iff₀ (besselK_pos _ hb)]
  set n : ℕ := j.natAbs
  by_cases hn : n ≤ N
  · exact (Finset.le_sup' r (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_right _ _)
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    rw [hk]
    have hkN : N ≤ k := by omega
    have hfac_small : ρ ^ k / (k.factorial : ℝ) ≤ 1 := (hN k hkN).le
    have hratio_le : R ^ k / (k.factorial : ℝ) ^ (1 - δ) ≤ 1 := by
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
      have heq : R ^ k / (k.factorial : ℝ) ^ (1 - δ) =
          (ρ ^ k / (k.factorial : ℝ)) ^ (1 - δ) := by
        rw [div_rpow (by positivity) hfac_pos.le]
        congr 1
        dsimp [ρ]
        rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul hRpos.le, ← rpow_mul hRpos.le]
        congr 1
        field_simp [hα.ne']
      rw [heq]
      exact (rpow_le_rpow (by positivity) hfac_small hα.le).trans (by rw [one_rpow])
    have hub : besselK ((k + 1 : ℕ) : ℝ) a ^ δ ≤
        besselK 1 a ^ δ * ((2 / a + 1) ^ δ) ^ k * (k.factorial : ℝ) ^ δ := by
      have h1 := rpow_le_rpow (besselK_pos _ ha).le (besselK_natCast_succ_le k ha) hδ.1.le
      refine h1.trans_eq ?_
      rw [mul_rpow (mul_nonneg (besselK_pos 1 ha).le (by positivity)) (by positivity),
        mul_rpow (besselK_pos 1 ha).le (by positivity),
        ← rpow_natCast, ← rpow_mul (by positivity), mul_comm (k : ℝ) δ,
        rpow_mul (by positivity), rpow_natCast]
    have hlb := le_besselK_natCast_succ k hb
    have hlb_pos : 0 < besselK 1 b * (2 / b) ^ k * (k.factorial : ℝ) :=
      mul_pos (mul_pos (besselK_pos 1 hb) (by positivity)) (by positivity)
    have hdiv_le : besselK ((k + 1 : ℕ) : ℝ) a ^ δ / besselK ((k + 1 : ℕ) : ℝ) b ≤
        C₀ * (R ^ k / (k.factorial : ℝ) ^ (1 - δ)) := by
      have hub_nonneg : 0 ≤ besselK 1 a ^ δ * ((2 / a + 1) ^ δ) ^ k * (k.factorial : ℝ) ^ δ :=
        mul_nonneg (mul_nonneg (rpow_nonneg (besselK_pos 1 ha).le δ) (by positivity))
          (by positivity)
      refine (div_le_div₀ hub_nonneg hub hlb_pos hlb).trans_eq ?_
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
      have hpow_fac : (k.factorial : ℝ) ^ δ / (k.factorial : ℝ) =
          1 / (k.factorial : ℝ) ^ (1 - δ) := by
        rw [one_div, ← rpow_neg hfac_pos.le, ← rpow_sub_one hfac_pos.ne']
        congr 1; ring
      dsimp [C₀, R]
      have hsplit : besselK 1 a ^ δ * ((2 / a + 1) ^ δ) ^ k * (k.factorial : ℝ) ^ δ /
          (besselK 1 b * (2 / b) ^ k * (k.factorial : ℝ)) =
          (besselK 1 a ^ δ / besselK 1 b) * (((2 / a + 1) ^ δ) ^ k / (2 / b) ^ k) *
            ((k.factorial : ℝ) ^ δ / (k.factorial : ℝ)) := by ring
      rw [hsplit, hpow_fac, ← div_pow]
      ring
    exact (hdiv_le.trans (by nlinarith [hC₀_pos, hratio_le])).trans (le_max_left _ _)

/-! ### Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness: `besselKDebyeExp (1 / 2)` is strictly positive and satisfies the quadratic
lower bound. -/
theorem besselKDebyeExp_half_pos : 0 < besselKDebyeExp (1 / 2) := by
  have h1 : 0 < arsinh (1 / 2) * (1 / 2 : ℝ) ^ 2 := by
    have : 0 < arsinh (1 / 2) := arsinh_pos_iff.mpr (by norm_num)
    positivity
  exact h1.trans_le (arsinh_half_mul_sq_le_besselKDebyeExp (by norm_num) le_rfl)

/-- Concrete positive witness for `Real.besselK_saddle_lower_bound` at `ν = 1, x = 1`. -/
theorem besselK_saddle_lower_bound_one_one :
    0 < exp (-1 / 2) / (2 * √(1 * cosh (arsinh (|(1 : ℝ)| / 1) + 1))) *
        exp (-1 + 1 * besselKDebyeExp (|(1 : ℝ)| / 1)) ∧
      exp (-1 / 2) / (2 * √(1 * cosh (arsinh (|(1 : ℝ)| / 1) + 1))) *
        exp (-1 + 1 * besselKDebyeExp (|(1 : ℝ)| / 1)) ≤ besselK 1 1 :=
  ⟨by positivity, besselK_saddle_lower_bound 1 le_rfl⟩

/-- Sharpness of `δ < 1` in `Real.besselK_rpow_le_mul_besselK_shift`: at `δ = 1`, `a = 1`,
`b = 3`, no constant `C : ℝ` satisfies `besselK (j : ℝ) 1 ≤ C * besselK (j : ℝ) 3` for all
`j : ℤ`. -/
theorem not_exists_besselK_le_mul_besselK_shift :
    ¬ ∃ C : ℝ, ∀ j : ℤ, besselK (j : ℝ) 1 ≤ C * besselK (j : ℝ) 3 := by
  rintro ⟨C, hC⟩
  have hgrow : Tendsto (fun k : ℕ ↦ (6 / 5 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨k, hk⟩ := (tendsto_atTop.mp hgrow
    (max 1 (C * besselK 1 3 / besselK 1 1) + 1)).exists
  have hspec := hC ((k + 1 : ℕ) : ℤ)
  simp only [Int.cast_natCast] at hspec
  have hlb := le_besselK_natCast_succ k (by norm_num : (0 : ℝ) < 1)
  have hub := besselK_natCast_succ_le k (by norm_num : (0 : ℝ) < 3)
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hk1 : 0 < besselK 1 1 := besselK_pos 1 (by norm_num)
  have hk3 : 0 < besselK 1 3 := besselK_pos 1 (by norm_num)
  have hC0 : 0 ≤ C := by
    by_contra hlt
    push Not at hlt
    have h0 := hC 0
    have hpos1 : 0 < besselK ((0 : ℤ) : ℝ) 1 := besselK_pos _ (by norm_num)
    have hpos3 : 0 < besselK ((0 : ℤ) : ℝ) 3 := besselK_pos _ (by norm_num)
    nlinarith
  have hchain : besselK 1 1 * 2 ^ k * (k.factorial : ℝ) ≤
      C * (besselK 1 3 * (5 / 3 : ℝ) ^ k * (k.factorial : ℝ)) := by
    have hlb' : besselK 1 1 * 2 ^ k * (k.factorial : ℝ) ≤ besselK ((k + 1 : ℕ) : ℝ) 1 := by
      simpa [div_one] using hlb
    have hub' : besselK ((k + 1 : ℕ) : ℝ) 3 ≤
        besselK 1 3 * (5 / 3 : ℝ) ^ k * (k.factorial : ℝ) := by
      simpa [show (2 : ℝ) / 3 + 1 = 5 / 3 by norm_num] using hub
    exact hlb'.trans (hspec.trans (mul_le_mul_of_nonneg_left hub' hC0))
  have hdiv : (6 / 5 : ℝ) ^ k ≤ C * besselK 1 3 / besselK 1 1 := by
    have h1 : besselK 1 1 * 2 ^ k ≤ C * besselK 1 3 * (5 / 3 : ℝ) ^ k := by
      nlinarith [hchain, hfac]
    have h53 : (0 : ℝ) < (5 / 3 : ℝ) ^ k := by positivity
    rw [show (6 / 5 : ℝ) = 2 / (5 / 3) by norm_num, div_pow, div_le_div_iff₀ h53 hk1]
    linarith
  linarith [le_max_right (1 : ℝ) (C * besselK 1 3 / besselK 1 1)]

end Real
