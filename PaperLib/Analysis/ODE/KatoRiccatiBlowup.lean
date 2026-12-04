/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Takamura's Improved Kato ODE Blow-Up Lifespan Estimates

This module establishes finite-time blow-up lifespan upper bounds for twice continuously
differentiable solutions $F \in C^2([0, T))$ to second-order superlinear differential inequalities
$$F''(t) \ge B (t + R)^{-q} |F(t)|^p \qquad (t \in [0, T))$$
subject to the polynomial lower bound $F(t) \ge A t^a$ for $t \in [T_0, T)$, under parameters
$p > 1$, $a > 0$, $q > 0$, $B > 0$, $A > 0$, $R > 0$, $T_0 > 0$, and $T > 0$ satisfying the
supercriticality condition
$$M := \frac{p - 1}{2} a - \frac{q}{2} + 1 > 0.$$
All proofs proceed under standard Lean axioms.

## Main declarations

* `MeasureTheory.takamura_blowup_lifespan_of_deriv_pos`: lifespan upper bound for initial data
  $F(0) \ge 0$ and $F'(0) > 0$ on $[0, T)$ with $T \in \mathbb{R}$.
* `MeasureTheory.takamura_blowup_lifespan_ennreal_of_deriv_pos`: extended-real lifespan upper
  bound on $\{t \ge 0 : \mathrm{ofReal}(t) < T\}$ for $F(0) \ge 0$ and $F'(0) > 0$.
* `MeasureTheory.takamura_blowup_lifespan_of_deriv_zero`: lifespan upper bound for initial data
  $F(0) > 0$, $F'(0) = 0$, and $F(t_0) \ge 2 F(0)$ for some $t_0 \in (0, T)$.
* `MeasureTheory.takamura_blowup_lifespan_ennreal_of_deriv_zero`: extended-real lifespan upper
  bound on $\{t \ge 0 : \mathrm{ofReal}(t) < T\}$ for $F(0) > 0$, $F'(0) = 0$, and
  $F(t_0) \ge 2 F(0)$.
-/

public section

open Filter Set
open scoped Topology ENNReal

namespace MeasureTheory

section KatoRiccatiBlowup

private lemma derivWithin_Ico_eq_deriv {F : ℝ → ℝ} {T t : ℝ} (ht : t ∈ Ioo 0 T) :
    derivWithin F (Ico 0 T) t = deriv F t :=
  derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Ico_self)

private lemma continuousOn_derivWithin_Ico {F : ℝ → ℝ} {T : ℝ}
    (hf : ContDiffOn ℝ 2 F (Ico 0 T)) :
    ContinuousOn (derivWithin F (Ico 0 T)) (Ico 0 T) :=
  (hf.derivWithin (uniqueDiffOn_Ico 0 T) (m := 1) le_rfl).continuousOn

private lemma monotoneOn_derivWithin_Icc {F : ℝ → ℝ} {T τ : ℝ} (hτT : τ < T)
    (hf : ContDiffOn ℝ 2 F (Ico 0 T)) (hf'' : ∀ t ∈ Ico 0 T, 0 ≤ deriv (deriv F) t) :
    MonotoneOn (derivWithin F (Ico 0 T)) (Icc 0 τ) := by
  have hg_cont : ContinuousOn (derivWithin F (Ico 0 T)) (Icc 0 τ) :=
    (continuousOn_derivWithin_Ico hf).mono fun x hx ↦ ⟨hx.1, hx.2.trans_lt hτT⟩
  have hf_ioo : ContDiffOn ℝ 2 F (Ioo 0 T) := hf.mono Ioo_subset_Ico_self
  have hf'_cd : ContDiffOn ℝ 1 (deriv F) (Ioo 0 T) :=
    hf_ioo.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hf'_diff : DifferentiableOn ℝ (deriv F) (Ioo 0 T) := hf'_cd.differentiableOn one_ne_zero
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 τ) hg_cont ?_ ?_
  · rw [interior_Icc]
    intro x hx
    have hnhds : Ioo 0 τ ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
    have hEq : derivWithin F (Ico 0 T) =ᶠ[𝓝 x] deriv F :=
      Filter.eventuallyEq_of_mem hnhds fun y hy ↦ derivWithin_Ico_eq_deriv ⟨hy.1, hy.2.trans hτT⟩
    exact (hf'_diff.differentiableAt (isOpen_Ioo.mem_nhds ⟨hx.1, hx.2.trans hτT⟩))
      |>.congr_of_eventuallyEq hEq |>.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    have hnhds : Ioo 0 τ ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
    have hEq : derivWithin F (Ico 0 T) =ᶠ[𝓝 x] deriv F :=
      Filter.eventuallyEq_of_mem hnhds fun y hy ↦ derivWithin_Ico_eq_deriv ⟨hy.1, hy.2.trans hτT⟩
    rw [hEq.deriv_eq]
    exact hf'' x ⟨hx.1.le, hx.2.trans hτT⟩

private lemma integral_derivWithin_Ico_eq_sub {F : ℝ → ℝ} {T τ u v : ℝ} (hτT : τ < T)
    (hf : ContDiffOn ℝ 2 F (Ico 0 T)) (hu0 : 0 ≤ u) (huv : u ≤ v) (hvτ : v ≤ τ) :
    ∫ s in u..v, derivWithin F (Ico 0 T) s = F v - F u := by
  have hf_ioo : ContDiffOn ℝ 2 F (Ioo 0 T) := hf.mono Ioo_subset_Ico_self
  have hf_diff : DifferentiableOn ℝ F (Ioo 0 T) := hf_ioo.differentiableOn (by norm_num)
  have hsub : Icc u v ⊆ Ico 0 T := by
    intro x hx
    exact ⟨hu0.trans hx.1, (hx.2.trans hvτ).trans_lt hτT⟩
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv (hf.continuousOn.mono hsub) ?_ ?_
  · intro x hx
    have hxT : x ∈ Ioo 0 T := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [derivWithin_Ico_eq_deriv hxT]
    exact (hf_diff.differentiableAt (isOpen_Ioo.mem_nhds hxT)).hasDerivAt
  · exact ((continuousOn_derivWithin_Ico hf).mono hsub).intervalIntegrable_of_Icc huv

private lemma second_deriv_nonneg {B R q p : ℝ} {F : ℝ → ℝ} {T : ℝ}
    (hB : 0 < B) (hR : 0 < R)
    (hf'' : ∀ t ∈ Ico 0 T, B * (t + R) ^ (-q) * |F t| ^ p ≤ deriv (deriv F) t) :
    ∀ t ∈ Ico 0 T, 0 ≤ deriv (deriv F) t := by
  intro t ht
  have h1 : 0 ≤ (t + R) ^ (-q) := Real.rpow_nonneg (by linarith [ht.1]) _
  have h2 : 0 ≤ |F t| ^ p := Real.rpow_nonneg (abs_nonneg _) _
  exact (mul_nonneg (mul_nonneg hB.le h1) h2).trans (hf'' t ht)

private lemma linear_envelope_of_deriv_pos {A a R T₀ T₁ τ T : ℝ} {F : ℝ → ℝ}
    (hA : 0 < A) (hT₀ : 0 < T₀) (hT₁ : max T₀ (max (F 0 / deriv F 0) R) ≤ T₁)
    (hτ : T₁ < τ) (hτT : τ < T)
    (hf : ContDiffOn ℝ 2 F (Ico 0 T))
    (hlower : ∀ t ∈ Ico T₀ T, A * t ^ a ≤ F t)
    (hf'' : ∀ t ∈ Ico 0 T, 0 ≤ deriv (deriv F) t)
    (hF'0 : 0 < deriv F 0) :
    (∀ t ∈ Icc T₁ τ, 0 < F t) ∧
    (∀ t ∈ Icc T₁ τ, 0 < deriv F t) ∧
    (∀ t ∈ Icc T₁ τ, F t ≤ 2 * τ * deriv F t) := by
  have hT₀T₁ : T₀ ≤ T₁ := (le_max_left _ _).trans hT₁
  have hratio : F 0 / deriv F 0 ≤ T₁ := ((le_max_left _ _).trans (le_max_right _ _)).trans hT₁
  have hT₁_pos : 0 < T₁ := hT₀.trans_le hT₀T₁
  have hT_pos : 0 < T := hT₁_pos.trans (hτ.trans hτT)
  have hmon : MonotoneOn (derivWithin F (Ico 0 T)) (Icc 0 τ) :=
    monotoneOn_derivWithin_Icc hτT hf hf''
  have hdiff0 : DifferentiableAt ℝ F 0 := by
    by_contra h
    exact lt_irrefl (0 : ℝ) (by rwa [deriv_zero_of_not_differentiableAt h] at hF'0)
  have hg0 : derivWithin F (Ico 0 T) 0 = deriv F 0 :=
    hdiff0.hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ico 0 T 0 (left_mem_Ico.mpr hT_pos))
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have ht_pos : 0 < t := hT₁_pos.trans_le ht.1
    exact (mul_pos hA (Real.rpow_pos_of_pos ht_pos a)).trans_le
      (hlower t ⟨hT₀T₁.trans ht.1, ht.2.trans_lt hτT⟩)
  · intro t ht
    have ht_pos : 0 < t := hT₁_pos.trans_le ht.1
    rw [← derivWithin_Ico_eq_deriv ⟨ht_pos, ht.2.trans_lt hτT⟩]
    have h0_mem : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, (hT₁_pos.trans hτ).le⟩
    exact hF'0.trans_le (hg0 ▸ hmon h0_mem ⟨ht_pos.le, ht.2⟩ ht_pos.le)
  · intro t ht
    have ht_pos : 0 < t := hT₁_pos.trans_le ht.1
    have ht_mem : t ∈ Icc 0 τ := ⟨ht_pos.le, ht.2⟩
    have hgt : derivWithin F (Ico 0 T) t = deriv F t :=
      derivWithin_Ico_eq_deriv ⟨ht_pos, ht.2.trans_lt hτT⟩
    have hF't_ge : deriv F 0 ≤ deriv F t := by
      have h0_mem : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, (hT₁_pos.trans hτ).le⟩
      exact hgt ▸ hg0 ▸ hmon h0_mem ht_mem ht_pos.le
    have hF't_pos : 0 < deriv F t := hF'0.trans_le hF't_ge
    have hsub : Icc 0 t ⊆ Ico 0 T := fun x hx ↦ ⟨hx.1, (hx.2.trans ht.2).trans_lt hτT⟩
    have hint_le : ∫ s in (0 : ℝ)..t, derivWithin F (Ico 0 T) s ≤
        ∫ _s in (0 : ℝ)..t, deriv F t := by
      refine intervalIntegral.integral_mono_on ht_pos.le
        ((continuousOn_derivWithin_Ico hf).mono hsub |>.intervalIntegrable_of_Icc ht_pos.le)
        intervalIntegrable_const ?_
      intro s hs
      rw [← hgt]
      exact hmon ⟨hs.1, hs.2.trans ht.2⟩ ht_mem hs.2
    rw [integral_derivWithin_Ico_eq_sub hτT hf le_rfl ht_pos.le ht.2,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_le
    have hF0_le : F 0 ≤ t * deriv F t := by
      calc F 0 = (F 0 / deriv F 0) * deriv F 0 := (div_mul_cancel₀ _ hF'0.ne').symm
        _ ≤ T₁ * deriv F 0 := mul_le_mul_of_nonneg_right hratio hF'0.le
        _ ≤ t * deriv F 0 := mul_le_mul_of_nonneg_right ht.1 hF'0.le
        _ ≤ t * deriv F t := mul_le_mul_of_nonneg_left hF't_ge ht_pos.le
    calc F t ≤ F 0 + t * deriv F t := by linarith
      _ ≤ t * deriv F t + t * deriv F t := add_le_add hF0_le le_rfl
      _ = 2 * t * deriv F t := by ring
      _ ≤ 2 * τ * deriv F t := by nlinarith [ht.2, hF't_pos]

private lemma linear_envelope_of_deriv_zero {A a R T₀ t₀ T₁ τ T : ℝ} {F : ℝ → ℝ}
    (hA : 0 < A) (hT₀ : 0 < T₀) (ht₀ : t₀ ∈ Ioo 0 T) (hT₁ : max T₀ (max t₀ R) ≤ T₁)
    (hτ : T₁ < τ) (hτT : τ < T)
    (hf : ContDiffOn ℝ 2 F (Ico 0 T))
    (hlower : ∀ t ∈ Ico T₀ T, A * t ^ a ≤ F t)
    (hf'' : ∀ t ∈ Ico 0 T, 0 ≤ deriv (deriv F) t)
    (hF0 : 0 < F 0) (hFt₀ : 2 * F 0 ≤ F t₀) :
    (∀ t ∈ Icc T₁ τ, 0 < F t) ∧
    (∀ t ∈ Icc T₁ τ, 0 < deriv F t) ∧
    (∀ t ∈ Icc T₁ τ, F t ≤ 2 * τ * deriv F t) := by
  have hT₀T₁ : T₀ ≤ T₁ := (le_max_left _ _).trans hT₁
  have ht₀T₁ : t₀ ≤ T₁ := ((le_max_left _ _).trans (le_max_right _ _)).trans hT₁
  have hT₁_pos : 0 < T₁ := hT₀.trans_le hT₀T₁
  have hmon : MonotoneOn (derivWithin F (Ico 0 T)) (Icc 0 τ) :=
    monotoneOn_derivWithin_Icc hτT hf hf''
  have ht₀τ : t₀ ≤ τ := ht₀T₁.trans hτ.le
  have hsub0 : Icc 0 t₀ ⊆ Ico 0 T := fun x hx ↦ ⟨hx.1, (hx.2.trans ht₀τ).trans_lt hτT⟩
  have hint_t₀ : ∫ s in (0 : ℝ)..t₀, derivWithin F (Ico 0 T) s ≤
      ∫ _s in (0 : ℝ)..t₀, derivWithin F (Ico 0 T) t₀ := by
    refine intervalIntegral.integral_mono_on ht₀.1.le
      ((continuousOn_derivWithin_Ico hf).mono hsub0 |>.intervalIntegrable_of_Icc ht₀.1.le)
      intervalIntegrable_const ?_
    intro s hs
    exact hmon ⟨hs.1, hs.2.trans ht₀τ⟩ ⟨ht₀.1.le, ht₀τ⟩ hs.2
  rw [integral_derivWithin_Ico_eq_sub hτT hf le_rfl ht₀.1.le ht₀τ,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_t₀
  have hgt₀_pos : 0 < derivWithin F (Ico 0 T) t₀ := by
    by_contra hle
    push Not at hle
    have hmul : t₀ * derivWithin F (Ico 0 T) t₀ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht₀.1.le hle
    linarith
  have hF't_pos : ∀ t ∈ Icc T₁ τ, 0 < deriv F t := by
    intro t ht
    have ht_pos : 0 < t := hT₁_pos.trans_le ht.1
    rw [← derivWithin_Ico_eq_deriv ⟨ht_pos, ht.2.trans_lt hτT⟩]
    exact hgt₀_pos.trans_le (hmon ⟨ht₀.1.le, ht₀τ⟩ ⟨ht_pos.le, ht.2⟩ (ht₀T₁.trans ht.1))
  refine ⟨?_, hF't_pos, ?_⟩
  · intro t ht
    have ht_pos : 0 < t := hT₁_pos.trans_le ht.1
    exact (mul_pos hA (Real.rpow_pos_of_pos ht_pos a)).trans_le
      (hlower t ⟨hT₀T₁.trans ht.1, ht.2.trans_lt hτT⟩)
  · intro t ht
    have ht_pos : 0 < t := hT₁_pos.trans_le ht.1
    have ht₀t : t₀ ≤ t := ht₀T₁.trans ht.1
    have hgt : derivWithin F (Ico 0 T) t = deriv F t :=
      derivWithin_Ico_eq_deriv ⟨ht_pos, ht.2.trans_lt hτT⟩
    have hint_t₀t : 0 ≤ ∫ s in t₀..t, derivWithin F (Ico 0 T) s := by
      refine intervalIntegral.integral_nonneg ht₀t ?_
      intro s hs
      exact (hgt₀_pos.trans_le
        (hmon ⟨ht₀.1.le, ht₀τ⟩ ⟨ht₀.1.le.trans hs.1, hs.2.trans ht.2⟩ hs.1)).le
    rw [integral_derivWithin_Ico_eq_sub hτT hf ht₀.1.le ht₀t ht.2] at hint_t₀t
    have hFt_ge : 2 * F 0 ≤ F t := by linarith
    have hsubt : Icc 0 t ⊆ Ico 0 T := fun x hx ↦ ⟨hx.1, (hx.2.trans ht.2).trans_lt hτT⟩
    have hint_0t : ∫ s in (0 : ℝ)..t, derivWithin F (Ico 0 T) s ≤
        ∫ _s in (0 : ℝ)..t, deriv F t := by
      refine intervalIntegral.integral_mono_on ht_pos.le
        ((continuousOn_derivWithin_Ico hf).mono hsubt |>.intervalIntegrable_of_Icc ht_pos.le)
        intervalIntegrable_const ?_
      intro s hs
      rw [← hgt]
      exact hmon ⟨hs.1, hs.2.trans ht.2⟩ ⟨ht_pos.le, ht.2⟩ hs.2
    rw [integral_derivWithin_Ico_eq_sub hτT hf le_rfl ht_pos.le ht.2,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_0t
    have hF't : 0 < deriv F t := hF't_pos t ht
    calc F t ≤ 2 * (F t - F 0) := by linarith
      _ ≤ 2 * (t * deriv F t) := by linarith
      _ = 2 * t * deriv F t := by ring
      _ ≤ 2 * τ * deriv F t := by nlinarith [ht.2]

private noncomputable def takamuraThresholdConst (p a q B : ℝ) : ℝ :=
  let M : ℝ := (p - 1) / 2 * a - q / 2 + 1
  let γ : ℝ := (2 : ℝ) ^ (M / 4)
  let c₂ : ℝ := B * (2 : ℝ) ^ (-q) * ((γ - 1) / 2) ^ 2 / 2
  let θ : ℝ := 1 + (γ - 1) / (8 * γ)
  let c₃ : ℝ := Real.sqrt (2 * B * (2 : ℝ) ^ (-q) / (p + 1) * (1 - (θ⁻¹) ^ (p + 1)))
  let c₄ : ℝ := c₂ * γ ^ (-q)
  let c₅ : ℝ := c₃ * γ ^ (-q / 2) * ((γ - 1) / 4)
  let K₀ : ℝ := (2 / (p - 1)) * c₄ ^ (-(p - 1) / 2) / c₅
  (K₀ ^ p⁻¹ + 1) ^ M⁻¹

private lemma takamuraThresholdConst_pos {p a q B : ℝ}
    (hp : 1 < p) (hB : 0 < B) (hM : 0 < (p - 1) / 2 * a - q / 2 + 1) :
    0 < takamuraThresholdConst p a q B := by
  dsimp only [takamuraThresholdConst]
  set M : ℝ := (p - 1) / 2 * a - q / 2 + 1
  have hγ : 1 < (2 : ℝ) ^ (M / 4) := Real.one_lt_rpow one_lt_two (by linarith)
  set γ : ℝ := (2 : ℝ) ^ (M / 4)
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hc₂ : 0 < B * (2 : ℝ) ^ (-q) * ((γ - 1) / 2) ^ 2 / 2 := by positivity
  have hθ : 1 < 1 + (γ - 1) / (8 * γ) := by
    have : 0 < (γ - 1) / (8 * γ) := div_pos (by linarith) (by positivity)
    linarith
  set θ : ℝ := 1 + (γ - 1) / (8 * γ)
  have hθ_inv_lt : (θ⁻¹) ^ (p + 1) < 1 :=
    Real.rpow_lt_one (inv_nonneg.mpr (zero_lt_one.trans hθ).le) (inv_lt_one_of_one_lt₀ hθ)
      (by linarith)
  have hc₃ : 0 < Real.sqrt (2 * B * (2 : ℝ) ^ (-q) / (p + 1) * (1 - (θ⁻¹) ^ (p + 1))) := by
    refine Real.sqrt_pos.mpr ?_
    have : 0 < 1 - (θ⁻¹) ^ (p + 1) := sub_pos.mpr hθ_inv_lt
    positivity
  have hc₄ : 0 < B * (2 : ℝ) ^ (-q) * ((γ - 1) / 2) ^ 2 / 2 * γ ^ (-q) := by positivity
  have hc₅ : 0 < Real.sqrt (2 * B * (2 : ℝ) ^ (-q) / (p + 1) * (1 - (θ⁻¹) ^ (p + 1))) *
      γ ^ (-q / 2) * ((γ - 1) / 4) := by
    have : 0 < (γ - 1) / 4 := div_pos (by linarith) (by norm_num)
    positivity
  have hK₀ : 0 < (2 / (p - 1)) *
      (B * (2 : ℝ) ^ (-q) * ((γ - 1) / 2) ^ 2 / 2 * γ ^ (-q)) ^ (-(p - 1) / 2) /
      (Real.sqrt (2 * B * (2 : ℝ) ^ (-q) / (p + 1) * (1 - (θ⁻¹) ^ (p + 1))) *
        γ ^ (-q / 2) * ((γ - 1) / 4)) := by
    have : 0 < p - 1 := sub_pos.mpr hp
    positivity
  exact Real.rpow_pos_of_pos (by positivity) _

private lemma takamura_second_deriv_lower {p q B R T₀ T₁ τ T : ℝ} {F : ℝ → ℝ}
    (hp : 1 < p) (hq : 0 < q) (hB : 0 < B) (hR : 0 < R) (hT₀ : 0 < T₀)
    (hT₀T₁ : T₀ ≤ T₁) (hRT₁ : R ≤ T₁) (hT₁τ : T₁ < τ) (hτT : τ < T)
    (hf'' : ∀ t ∈ Ico 0 T, B * (t + R) ^ (-q) * |F t| ^ p ≤ deriv (deriv F) t)
    (hF_pos : ∀ t ∈ Icc T₁ τ, 0 < F t) :
    ∀ s ∈ Icc T₁ τ, B * (2 * τ) ^ (-q) * (F s) ^ p ≤ deriv (deriv F) s := by
  have hT₁_pos : 0 < T₁ := hT₀.trans_le hT₀T₁
  have _ := zero_lt_one.trans hp
  intro s hs
  have hs_ico : s ∈ Ico 0 T := ⟨(hT₁_pos.trans_le hs.1).le, hs.2.trans_lt hτT⟩
  have hFs_pos : 0 < F s := hF_pos s hs
  have hq_le : (2 * τ) ^ (-q) ≤ (s + R) ^ (-q) :=
    Real.rpow_le_rpow_of_nonpos (by linarith [hT₁_pos.trans_le hs.1])
      (by linarith [hs.1, hs.2, hT₁τ]) (by linarith)
  calc B * (2 * τ) ^ (-q) * (F s) ^ p
      ≤ B * (s + R) ^ (-q) * (F s) ^ p := by gcongr
    _ = B * (s + R) ^ (-q) * |F s| ^ p := by rw [abs_of_pos hFs_pos]
    _ ≤ deriv (deriv F) s := hf'' s hs_ico

private lemma takamura_midpoint_lower {p a q B A T₀ T₁ τ T : ℝ} {F : ℝ → ℝ}
    (hp : 1 < p) (ha : 0 < a) (hB : 0 < B) (hA : 0 < A) (hT₀ : 0 < T₀)
    (hT₀T₁ : T₀ ≤ T₁) (hT₁τ : T₁ < τ) (hτT : τ < T)
    (hf : ContDiffOn ℝ 2 F (Ico 0 T))
    (hlower : ∀ t ∈ Ico T₀ T, A * t ^ a ≤ F t)
    (hf''_bd : ∀ s ∈ Icc T₁ τ, B * (2 * τ) ^ (-q) * (F s) ^ p ≤ deriv (deriv F) s)
    (hF_pos : ∀ t ∈ Icc T₁ τ, 0 < F t)
    (hF'_pos : ∀ t ∈ Icc T₁ τ, 0 < deriv F t) :
    let γ : ℝ := τ / T₁
    let c₂ : ℝ := B * (2 : ℝ) ^ (-q) * ((γ - 1) / 2) ^ 2 / 2
    c₂ * τ ^ (-q) * (A * T₁ ^ a) ^ p * T₁ ^ 2 ≤ F ((T₁ + τ) / 2) := by
  have hT₁_pos : 0 < T₁ := hT₀.trans_le hT₀T₁
  have hτ_pos : 0 < τ := hT₁_pos.trans hT₁τ
  have hf_ioo : ContDiffOn ℝ 2 F (Ioo 0 T) := hf.mono Ioo_subset_Ico_self
  have hf'_cd : ContDiffOn ℝ 1 (deriv F) (Ioo 0 T) :=
    hf_ioo.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hf''_cd : ContDiffOn ℝ 0 (deriv (deriv F)) (Ioo 0 T) :=
    hf'_cd.deriv_of_isOpen isOpen_Ioo le_rfl
  have hf_hasDeriv : ∀ x ∈ Icc T₁ τ, HasDerivAt F (deriv F x) x := fun x hx ↦
    ((hf_ioo.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioo.mem_nhds ⟨hT₁_pos.trans_le hx.1, hx.2.trans_lt hτT⟩)).hasDerivAt
  have hf'_hasDeriv : ∀ x ∈ Icc T₁ τ, HasDerivAt (deriv F) (deriv (deriv F) x) x := fun x hx ↦
    ((hf'_cd.differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioo.mem_nhds ⟨hT₁_pos.trans_le hx.1, hx.2.trans_lt hτT⟩)).hasDerivAt
  have hf'_cont : ContinuousOn (deriv F) (Icc T₁ τ) :=
    hf'_cd.continuousOn.mono fun x hx ↦ ⟨hT₁_pos.trans_le hx.1, hx.2.trans_lt hτT⟩
  have hf''_cont : ContinuousOn (deriv (deriv F)) (Icc T₁ τ) :=
    hf''_cd.continuousOn.mono fun x hx ↦ ⟨hT₁_pos.trans_le hx.1, hx.2.trans_lt hτT⟩
  set t₀' : ℝ := (T₁ + τ) / 2
  have hT₁_t₀' : T₁ < t₀' := by dsimp [t₀']; linarith
  have ht₀'_τ : t₀' < τ := by dsimp [t₀']; linarith
  set L : ℝ := B * (2 * τ) ^ (-q) * (A * T₁ ^ a) ^ p
  have _ := zero_lt_one.trans hp
  have hf''_t₀' : ∀ s ∈ Icc T₁ t₀', L ≤ deriv (deriv F) s := by
    intro s hs
    have hs_mem : s ∈ Icc T₁ τ := ⟨hs.1, hs.2.trans ht₀'_τ.le⟩
    have hFs : A * T₁ ^ a ≤ F s :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT₁_pos.le hs.1 ha.le) hA.le).trans
        (hlower s ⟨hT₀T₁.trans hs.1, hs_mem.2.trans_lt hτT⟩)
    calc L = B * (2 * τ) ^ (-q) * (A * T₁ ^ a) ^ p := rfl
      _ ≤ B * (2 * τ) ^ (-q) * (F s) ^ p := by gcongr
      _ ≤ deriv (deriv F) s := hf''_bd s hs_mem
  have hF'_t₀' : ∀ s ∈ Icc T₁ t₀', L * (s - T₁) ≤ deriv F s := by
    intro s hs
    have hs_mem : s ∈ Icc T₁ τ := ⟨hs.1, hs.2.trans ht₀'_τ.le⟩
    have hint : ∫ _u in T₁..s, L ≤ ∫ u in T₁..s, deriv (deriv F) u := by
      refine intervalIntegral.integral_mono_on hs.1 intervalIntegrable_const
        ((hf''_cont.mono (Icc_subset_Icc_right hs_mem.2)).intervalIntegrable_of_Icc hs.1) ?_
      intro u hu
      exact hf''_t₀' u ⟨hu.1, hu.2.trans hs.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
        (hf'_cont.mono (Icc_subset_Icc_right hs_mem.2))
        (fun u hu ↦ hf'_hasDeriv u ⟨hu.1.le, hu.2.le.trans hs_mem.2⟩)
        ((hf''_cont.mono (Icc_subset_Icc_right hs_mem.2)).intervalIntegrable_of_Icc hs.1)] at hint
    have hF'T₁ : 0 < deriv F T₁ := hF'_pos T₁ ⟨le_rfl, hT₁τ.le⟩
    nlinarith
  have hFt₀'_ge : L * (t₀' - T₁) ^ 2 / 2 ≤ F t₀' := by
    have ht₀'_mem : t₀' ∈ Icc T₁ τ := ⟨hT₁_t₀'.le, ht₀'_τ.le⟩
    have hint : ∫ s in T₁..t₀', L * (s - T₁) ≤ ∫ s in T₁..t₀', deriv F s := by
      refine intervalIntegral.integral_mono_on hT₁_t₀'.le
        ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).intervalIntegrable_of_Icc
          hT₁_t₀'.le)
        ((hf'_cont.mono (Icc_subset_Icc_right ht₀'_mem.2)).intervalIntegrable_of_Icc hT₁_t₀'.le)
        (fun s hs ↦ hF'_t₀' s hs)
    have hprim : ∫ s in T₁..t₀', L * (s - T₁) = L * (t₀' - T₁) ^ 2 / 2 := by
      have hd : ∀ s ∈ Ioo T₁ t₀', HasDerivAt (fun x ↦ L * (x - T₁) ^ 2 / 2) (L * (s - T₁)) s := by
        intro s _
        have h1 : HasDerivAt (fun x ↦ x - T₁) 1 s := (hasDerivAt_id s).sub_const T₁
        have h2 : HasDerivAt (fun x ↦ (x - T₁) ^ 2) (2 * (s - T₁) ^ (2 - 1) * 1) s := h1.pow 2
        convert (h2.const_mul L).div_const 2 using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT₁_t₀'.le (by fun_prop) hd
        ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).intervalIntegrable_of_Icc
          hT₁_t₀'.le)]
      ring
    rw [hprim, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT₁_t₀'.le
      (hf.continuousOn.mono fun x hx ↦ ⟨(hT₁_pos.trans_le hx.1).le,
        (hx.2.trans ht₀'_mem.2).trans_lt hτT⟩)
      (fun s hs ↦ hf_hasDeriv s ⟨hs.1.le, hs.2.le.trans ht₀'_mem.2⟩)
      ((hf'_cont.mono (Icc_subset_Icc_right ht₀'_mem.2)).intervalIntegrable_of_Icc hT₁_t₀'.le)]
      at hint
    have hFT₁ : 0 < F T₁ := hF_pos T₁ ⟨le_rfl, hT₁τ.le⟩
    linarith
  dsimp only
  have hsub : t₀' - T₁ = ((τ / T₁ - 1) / 2) * T₁ := by
    dsimp [t₀']
    field_simp [hT₁_pos.ne']
    ring
  have hpow : (2 * τ) ^ (-q) = (2 : ℝ) ^ (-q) * τ ^ (-q) :=
    Real.mul_rpow zero_le_two hτ_pos.le
  calc (B * (2 : ℝ) ^ (-q) * ((τ / T₁ - 1) / 2) ^ 2 / 2) * τ ^ (-q) * (A * T₁ ^ a) ^ p * T₁ ^ 2
      = L * (t₀' - T₁) ^ 2 / 2 := by
        dsimp [L]
        rw [hsub, hpow]
        ring
    _ ≤ F t₀' := hFt₀'_ge

private lemma takamura_amplification_and_ode_step {p q B R T₀ T₁ τ T : ℝ} {F : ℝ → ℝ}
    (hp : 1 < p) (hq : 0 < q) (hB : 0 < B) (hR : 0 < R) (hT₀ : 0 < T₀)
    (hT₀T₁ : T₀ ≤ T₁) (hRT₁ : R ≤ T₁) (hT₁τ : T₁ < τ) (hτT : τ < T)
    (hf : ContDiffOn ℝ 2 F (Ico 0 T))
    (hf'' : ∀ t ∈ Ico 0 T, B * (t + R) ^ (-q) * |F t| ^ p ≤ deriv (deriv F) t)
    (hF_pos : ∀ t ∈ Icc T₁ τ, 0 < F t)
    (hF'_pos : ∀ t ∈ Icc T₁ τ, 0 < deriv F t)
    (hF_env : ∀ t ∈ Icc T₁ τ, F t ≤ 2 * τ * deriv F t) :
    let γ : ℝ := τ / T₁
    let θ : ℝ := 1 + (γ - 1) / (8 * γ)
    let c₃ : ℝ := Real.sqrt (2 * B * (2 : ℝ) ^ (-q) / (p + 1) * (1 - (θ⁻¹) ^ (p + 1)))
    F ((T₁ + τ) / 2) ≤ F ((3 * τ + T₁) / 4) ∧
    (τ - (3 * τ + T₁) / 4) * (c₃ * τ ^ (-q / 2)) ≤
      (2 / (p - 1)) * (F ((3 * τ + T₁) / 4)) ^ (-(p - 1) / 2) := by
  have hT₁_pos : 0 < T₁ := hT₀.trans_le hT₀T₁
  have hτ_pos : 0 < τ := hT₁_pos.trans hT₁τ
  have hf''_bd := takamura_second_deriv_lower hp hq hB hR hT₀ hT₀T₁ hRT₁ hT₁τ hτT hf'' hF_pos
  have hf_ioo : ContDiffOn ℝ 2 F (Ioo 0 T) := hf.mono Ioo_subset_Ico_self
  have hf'_cd : ContDiffOn ℝ 1 (deriv F) (Ioo 0 T) :=
    hf_ioo.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hf''_cd : ContDiffOn ℝ 0 (deriv (deriv F)) (Ioo 0 T) :=
    hf'_cd.deriv_of_isOpen isOpen_Ioo le_rfl
  have hf_hasDeriv : ∀ x ∈ Icc T₁ τ, HasDerivAt F (deriv F x) x := fun x hx ↦
    ((hf_ioo.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioo.mem_nhds ⟨hT₁_pos.trans_le hx.1, hx.2.trans_lt hτT⟩)).hasDerivAt
  have hf'_hasDeriv : ∀ x ∈ Icc T₁ τ, HasDerivAt (deriv F) (deriv (deriv F) x) x := fun x hx ↦
    ((hf'_cd.differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioo.mem_nhds ⟨hT₁_pos.trans_le hx.1, hx.2.trans_lt hτT⟩)).hasDerivAt
  have hf'_cont : ContinuousOn (deriv F) (Icc T₁ τ) :=
    hf'_cd.continuousOn.mono fun x hx ↦ ⟨hT₁_pos.trans_le hx.1, hx.2.trans_lt hτT⟩
  have hf''_cont : ContinuousOn (deriv (deriv F)) (Icc T₁ τ) :=
    hf''_cd.continuousOn.mono fun x hx ↦ ⟨hT₁_pos.trans_le hx.1, hx.2.trans_lt hτT⟩
  have hmon_F' : MonotoneOn (deriv F) (Icc T₁ τ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc T₁ τ) hf'_cont ?_ ?_
    · rw [interior_Icc]
      exact (hf'_cd.differentiableOn one_ne_zero).mono
        fun x hx ↦ ⟨hT₁_pos.trans hx.1, hx.2.trans hτT⟩
    · rw [interior_Icc]
      intro x hx
      exact second_deriv_nonneg hB hR hf'' x ⟨(hT₁_pos.trans hx.1).le, hx.2.trans hτT⟩
  set t₀' : ℝ := (T₁ + τ) / 2
  set t₁' : ℝ := (3 * τ + T₁) / 4
  have hT₁_t₀' : T₁ < t₀' := by dsimp [t₀']; linarith
  have ht₀'_t₁' : t₀' < t₁' := by dsimp [t₀', t₁']; linarith
  have ht₁'_τ : t₁' < τ := by dsimp [t₁']; linarith
  set γ : ℝ := τ / T₁
  have hγ : 1 < γ := (one_lt_div hT₁_pos).mpr hT₁τ
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  set θ : ℝ := 1 + (γ - 1) / (8 * γ)
  have hθ_gt : 1 < θ := by
    have : 0 < (γ - 1) / (8 * γ) := div_pos (by linarith) (by positivity)
    dsimp [θ]; linarith
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ_gt
  have hFt₀'_pos : 0 < F t₀' := hF_pos t₀' ⟨hT₁_t₀'.le, (ht₀'_t₁'.trans ht₁'_τ).le⟩
  have hFt₁'_ge : θ * F t₀' ≤ F t₁' := by
    have ht₀'_mem : t₀' ∈ Icc T₁ τ := ⟨hT₁_t₀'.le, (ht₀'_t₁'.trans ht₁'_τ).le⟩
    have ht₁'_mem : t₁' ∈ Icc T₁ τ := ⟨(hT₁_t₀'.trans ht₀'_t₁').le, ht₁'_τ.le⟩
    have hint : ∫ _s in t₀'..t₁', deriv F t₀' ≤ ∫ s in t₀'..t₁', deriv F s := by
      refine intervalIntegral.integral_mono_on ht₀'_t₁'.le intervalIntegrable_const
        ((hf'_cont.mono (Icc_subset_Icc ht₀'_mem.1 ht₁'_mem.2)).intervalIntegrable_of_Icc
          ht₀'_t₁'.le) ?_
      intro s hs
      exact hmon_F' ht₀'_mem ⟨ht₀'_mem.1.trans hs.1, hs.2.trans ht₁'_mem.2⟩ hs.1
    rw [intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₀'_t₁'.le
        (hf.continuousOn.mono fun x hx ↦ ⟨(hT₁_pos.trans_le (ht₀'_mem.1.trans hx.1)).le,
          (hx.2.trans ht₁'_mem.2).trans_lt hτT⟩)
        (fun s hs ↦ hf_hasDeriv s ⟨ht₀'_mem.1.trans hs.1.le, hs.2.le.trans ht₁'_mem.2⟩)
        ((hf'_cont.mono (Icc_subset_Icc ht₀'_mem.1 ht₁'_mem.2)).intervalIntegrable_of_Icc
          ht₀'_t₁'.le)] at hint
    have hF't₀' : F t₀' / (2 * τ) ≤ deriv F t₀' :=
      (div_le_iff₀' (by positivity)).mpr (hF_env t₀' ht₀'_mem)
    have hstep : t₁' - t₀' = (γ - 1) * T₁ / 4 := by
      dsimp [t₁', t₀', γ]
      field_simp [hT₁_pos.ne']
      ring
    have hratio_eq : ((γ - 1) * T₁ / 4) * (F t₀' / (2 * τ)) =
        ((γ - 1) / (8 * γ)) * F t₀' := by
      dsimp [γ]
      field_simp [hT₁_pos.ne', hτ_pos.ne']
      norm_num
    have hmul_le : ((γ - 1) * T₁ / 4) * (F t₀' / (2 * τ)) ≤ (t₁' - t₀') * deriv F t₀' := by
      rw [hstep]
      exact mul_le_mul_of_nonneg_left hF't₀' (by positivity)
    dsimp [θ]
    linarith
  have hFt₀'_le_Ft₁' : F t₀' ≤ F t₁' := by nlinarith
  set c₃ : ℝ := Real.sqrt (2 * B * (2 : ℝ) ^ (-q) / (p + 1) * (1 - (θ⁻¹) ^ (p + 1)))
  have hθ_inv_lt : (θ⁻¹) ^ (p + 1) < 1 :=
    Real.rpow_lt_one (inv_nonneg.mpr hθ_pos.le) (inv_lt_one_of_one_lt₀ hθ_gt) (by linarith)
  have hc₃_sq : c₃ ^ 2 = 2 * B * (2 : ℝ) ^ (-q) / (p + 1) * (1 - (θ⁻¹) ^ (p + 1)) := by
    refine Real.sq_sqrt ?_
    have : 0 < 1 - (θ⁻¹) ^ (p + 1) := sub_pos.mpr hθ_inv_lt
    positivity
  have hc₃_pos : 0 < c₃ := by
    refine Real.sqrt_pos.mpr ?_
    have : 0 < 1 - (θ⁻¹) ^ (p + 1) := sub_pos.mpr hθ_inv_lt
    positivity
  have hF_ge_t₁' : ∀ t ∈ Icc t₁' τ, F t₁' ≤ F t := by
    intro t ht
    have ht₁'_mem : t₁' ∈ Icc T₁ τ := ⟨(hT₁_t₀'.trans ht₀'_t₁').le, ht₁'_τ.le⟩
    have hint : 0 ≤ ∫ s in t₁'..t, deriv F s := by
      refine intervalIntegral.integral_nonneg ht.1 ?_
      intro s hs
      exact (hF'_pos s ⟨ht₁'_mem.1.trans hs.1, hs.2.trans ht.2⟩).le
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hf.continuousOn.mono fun x hx ↦ ⟨(hT₁_pos.trans_le (ht₁'_mem.1.trans hx.1)).le,
        (hx.2.trans ht.2).trans_lt hτT⟩)
      (fun s hs ↦ hf_hasDeriv s ⟨ht₁'_mem.1.trans hs.1.le, hs.2.le.trans ht.2⟩)
      ((hf'_cont.mono (Icc_subset_Icc ht₁'_mem.1 ht.2)).intervalIntegrable_of_Icc ht.1)] at hint
    linarith
  have hF'_rpow : ∀ t ∈ Icc t₁' τ, c₃ * τ ^ (-q / 2) * (F t) ^ ((p + 1) / 2) ≤ deriv F t := by
    intro t ht
    have ht_mem : t ∈ Icc T₁ τ := ⟨(hT₁_t₀'.trans (ht₀'_t₁'.trans_le ht.1)).le, ht.2⟩
    have ht₀'t : t₀' ≤ t := ht₀'_t₁'.le.trans ht.1
    have hFt_pos : 0 < F t := hF_pos t ht_mem
    have hF't_pos : 0 < deriv F t := hF'_pos t ht_mem
    have hsub_t₀'t : Icc t₀' t ⊆ Ico 0 T := fun s hs ↦
      ⟨(hT₁_pos.trans_le (hT₁_t₀'.le.trans hs.1)).le, (hs.2.trans ht.2).trans_lt hτT⟩
    have hcont_pow : ContinuousOn (fun s ↦ (F s) ^ p) (Icc t₀' t) :=
      ContinuousOn.rpow_const (hf.continuousOn.mono hsub_t₀'t) fun s hs ↦
        Or.inl (hF_pos s ⟨hT₁_t₀'.le.trans hs.1, hs.2.trans ht.2⟩).ne'
    have hint : ∫ s in t₀'..t, B * (2 * τ) ^ (-q) * ((F s) ^ p * deriv F s) ≤
        ∫ s in t₀'..t, deriv F s * deriv (deriv F) s := by
      refine intervalIntegral.integral_mono_on ht₀'t
        ((continuousOn_const.mul (hcont_pow.mul
          (hf'_cont.mono (Icc_subset_Icc hT₁_t₀'.le ht.2)))).intervalIntegrable_of_Icc ht₀'t)
        (((hf'_cont.mono (Icc_subset_Icc hT₁_t₀'.le ht.2)).mul
          (hf''_cont.mono (Icc_subset_Icc hT₁_t₀'.le ht.2))).intervalIntegrable_of_Icc ht₀'t) ?_
      intro s hs
      have hs_mem : s ∈ Icc T₁ τ := ⟨hT₁_t₀'.le.trans hs.1, hs.2.trans ht.2⟩
      have hF's_pos : 0 < deriv F s := hF'_pos s hs_mem
      calc B * (2 * τ) ^ (-q) * ((F s) ^ p * deriv F s)
          = (B * (2 * τ) ^ (-q) * (F s) ^ p) * deriv F s := by ring
        _ ≤ deriv (deriv F) s * deriv F s :=
            mul_le_mul_of_nonneg_right (hf''_bd s hs_mem) hF's_pos.le
        _ = deriv F s * deriv (deriv F) s := mul_comm _ _
    have hlhs_ftc : ∫ s in t₀'..t, B * (2 * τ) ^ (-q) * ((F s) ^ p * deriv F s) =
        B * (2 * τ) ^ (-q) / (p + 1) * ((F t) ^ (p + 1) - (F t₀') ^ (p + 1)) := by
      have hd : ∀ s ∈ Ioo t₀' t,
          HasDerivAt (fun x ↦ B * (2 * τ) ^ (-q) * (F x) ^ (p + 1) / (p + 1))
            (B * (2 * τ) ^ (-q) * ((F s) ^ p * deriv F s)) s := by
        intro s hs
        have hs_mem : s ∈ Icc T₁ τ := ⟨hT₁_t₀'.le.trans hs.1.le, hs.2.le.trans ht.2⟩
        have h1 : HasDerivAt (fun x ↦ (F x) ^ (p + 1))
            (deriv F s * (p + 1) * (F s) ^ (p + 1 - 1)) s :=
          (hf_hasDeriv s hs_mem).rpow_const (Or.inl (hF_pos s hs_mem).ne')
        have hp1 : p + 1 ≠ 0 := by linarith
        have hsub : p + 1 - 1 = p := by ring
        rw [hsub] at h1
        convert (h1.const_mul (B * (2 * τ) ^ (-q))).div_const (p + 1) using 1
        field_simp [hp1]
      have hcont_rpow : ContinuousOn (fun x ↦ B * (2 * τ) ^ (-q) * (F x) ^ (p + 1) / (p + 1))
          (Icc t₀' t) :=
        (continuousOn_const.mul (ContinuousOn.rpow_const (hf.continuousOn.mono hsub_t₀'t)
          fun s hs ↦ Or.inl (hF_pos s ⟨hT₁_t₀'.le.trans hs.1, hs.2.trans ht.2⟩).ne')).div_const _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₀'t hcont_rpow hd
        ((continuousOn_const.mul (hcont_pow.mul
          (hf'_cont.mono (Icc_subset_Icc hT₁_t₀'.le ht.2)))).intervalIntegrable_of_Icc ht₀'t)]
      ring
    have hrhs_ftc : ∫ s in t₀'..t, deriv F s * deriv (deriv F) s =
        (deriv F t) ^ 2 / 2 - (deriv F t₀') ^ 2 / 2 := by
      have hd : ∀ s ∈ Ioo t₀' t,
          HasDerivAt (fun x ↦ (deriv F x) ^ 2 / 2) (deriv F s * deriv (deriv F) s) s := by
        intro s hs
        have hs_mem : s ∈ Icc T₁ τ := ⟨hT₁_t₀'.le.trans hs.1.le, hs.2.le.trans ht.2⟩
        have h1 : HasDerivAt (fun x ↦ (deriv F x) ^ 2)
            (2 * (deriv F s) ^ (2 - 1) * deriv (deriv F) s) s :=
          (hf'_hasDeriv s hs_mem).pow 2
        convert h1.div_const 2 using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₀'t
        (((hf'_cont.mono (Icc_subset_Icc hT₁_t₀'.le ht.2)).pow 2).div_const 2) hd
        (((hf'_cont.mono (Icc_subset_Icc hT₁_t₀'.le ht.2)).mul
          (hf''_cont.mono (Icc_subset_Icc hT₁_t₀'.le ht.2))).intervalIntegrable_of_Icc ht₀'t)]
      simp only [Pi.pow_apply]
    rw [hlhs_ftc, hrhs_ftc] at hint
    have hFt₀'_le_Ft : F t₀' ≤ θ⁻¹ * F t := by
      rw [inv_mul_eq_div, le_div_iff₀' hθ_pos]
      exact hFt₁'_ge.trans (hF_ge_t₁' t ht)
    have hpow_le : (F t₀') ^ (p + 1) ≤ (θ⁻¹) ^ (p + 1) * (F t) ^ (p + 1) := by
      calc (F t₀') ^ (p + 1) ≤ (θ⁻¹ * F t) ^ (p + 1) :=
            Real.rpow_le_rpow hFt₀'_pos.le hFt₀'_le_Ft (by linarith)
        _ = (θ⁻¹) ^ (p + 1) * (F t) ^ (p + 1) :=
            Real.mul_rpow (inv_nonneg.mpr hθ_pos.le) hFt_pos.le
    have hdiff_pow : (1 - (θ⁻¹) ^ (p + 1)) * (F t) ^ (p + 1) ≤
        (F t) ^ (p + 1) - (F t₀') ^ (p + 1) := by linarith
    have hq_split : (2 * τ) ^ (-q) = (2 : ℝ) ^ (-q) * τ ^ (-q) :=
      Real.mul_rpow zero_le_two hτ_pos.le
    have hpref : 0 ≤ 2 * B * (2 : ℝ) ^ (-q) / (p + 1) * τ ^ (-q) := by positivity
    have hsq_le : (c₃ * τ ^ (-q / 2) * (F t) ^ ((p + 1) / 2)) ^ 2 ≤ (deriv F t) ^ 2 := by
      have hτ_sq : (τ ^ (-q / 2)) ^ 2 = τ ^ (-q) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hτ_pos.le]
        congr 1; norm_num
      have hF_sq : ((F t) ^ ((p + 1) / 2)) ^ 2 = (F t) ^ (p + 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hFt_pos.le]
        congr 1; norm_num
      calc (c₃ * τ ^ (-q / 2) * (F t) ^ ((p + 1) / 2)) ^ 2
          = c₃ ^ 2 * (τ ^ (-q / 2)) ^ 2 * ((F t) ^ ((p + 1) / 2)) ^ 2 := by ring
        _ = 2 * B * (2 : ℝ) ^ (-q) / (p + 1) * τ ^ (-q) *
              ((1 - (θ⁻¹) ^ (p + 1)) * (F t) ^ (p + 1)) := by
            rw [hc₃_sq, hτ_sq, hF_sq]; ring
        _ ≤ 2 * B * (2 : ℝ) ^ (-q) / (p + 1) * τ ^ (-q) *
              ((F t) ^ (p + 1) - (F t₀') ^ (p + 1)) :=
            mul_le_mul_of_nonneg_left hdiff_pow hpref
        _ = 2 * (B * (2 * τ) ^ (-q) / (p + 1) * ((F t) ^ (p + 1) - (F t₀') ^ (p + 1))) := by
            rw [hq_split]; ring
        _ ≤ (deriv F t) ^ 2 := by nlinarith [sq_nonneg (deriv F t₀')]
    have hnonneg : 0 ≤ c₃ * τ ^ (-q / 2) * (F t) ^ ((p + 1) / 2) := by positivity
    nlinarith
  have hsub_t₁'τ : Icc t₁' τ ⊆ Ico 0 T := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hcont_pow : ContinuousOn (fun t ↦ (F t) ^ (-(p + 1) / 2)) (Icc t₁' τ) :=
    ContinuousOn.rpow_const (hf.continuousOn.mono hsub_t₁'τ) fun s hs ↦
      Or.inl (hF_pos s ⟨(hT₁_t₀'.trans (ht₀'_t₁'.trans_le hs.1)).le, hs.2⟩).ne'
  have hsep : ∫ _t in t₁'..τ, c₃ * τ ^ (-q / 2) ≤
      ∫ t in t₁'..τ, (F t) ^ (-(p + 1) / 2) * deriv F t := by
    refine intervalIntegral.integral_mono_on ht₁'_τ.le intervalIntegrable_const
      ((hcont_pow.mul (hf'_cont.mono
        (Icc_subset_Icc_left (hT₁_t₀'.trans ht₀'_t₁').le))).intervalIntegrable_of_Icc ht₁'_τ.le) ?_
    intro t ht
    have ht_mem : t ∈ Icc T₁ τ := ⟨(hT₁_t₀'.trans (ht₀'_t₁'.trans_le ht.1)).le, ht.2⟩
    have hFt_pos : 0 < F t := hF_pos t ht_mem
    have hpow_neg : 0 < (F t) ^ (-(p + 1) / 2) := Real.rpow_pos_of_pos hFt_pos _
    have h1 : (F t) ^ (-(p + 1) / 2) * (F t) ^ ((p + 1) / 2) = 1 := by
      rw [← Real.rpow_add hFt_pos]
      have : -(p + 1) / 2 + (p + 1) / 2 = 0 := by ring
      rw [this, Real.rpow_zero]
    calc c₃ * τ ^ (-q / 2)
        = ((F t) ^ (-(p + 1) / 2) * (F t) ^ ((p + 1) / 2)) * (c₃ * τ ^ (-q / 2)) := by
            rw [h1, one_mul]
      _ = (F t) ^ (-(p + 1) / 2) * (c₃ * τ ^ (-q / 2) * (F t) ^ ((p + 1) / 2)) := by ring
      _ ≤ (F t) ^ (-(p + 1) / 2) * deriv F t :=
          mul_le_mul_of_nonneg_left (hF'_rpow t ht) hpow_neg.le
  have hsep_ftc : ∫ t in t₁'..τ, (F t) ^ (-(p + 1) / 2) * deriv F t =
      (2 / (p - 1)) * (F t₁') ^ (-(p - 1) / 2) - (2 / (p - 1)) * (F τ) ^ (-(p - 1) / 2) := by
    have hd : ∀ t ∈ Ioo t₁' τ,
        HasDerivAt (fun x ↦ -(2 / (p - 1)) * (F x) ^ (-(p - 1) / 2))
          ((F t) ^ (-(p + 1) / 2) * deriv F t) t := by
      intro t ht
      have ht_mem : t ∈ Icc T₁ τ := ⟨(hT₁_t₀'.trans (ht₀'_t₁'.trans_le ht.1.le)).le, ht.2.le⟩
      have h1 : HasDerivAt (fun x ↦ (F x) ^ (-(p - 1) / 2))
          (deriv F t * (-(p - 1) / 2) * (F t) ^ (-(p - 1) / 2 - 1)) t :=
        (hf_hasDeriv t ht_mem).rpow_const (Or.inl (hF_pos t ht_mem).ne')
      have hp_sub : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
      have hexp : -(p - 1) / 2 - 1 = -(p + 1) / 2 := by ring
      rw [hexp] at h1
      convert h1.const_mul (-(2 / (p - 1))) using 1
      field_simp [hp_sub]
    have hcont_prim : ContinuousOn (fun x ↦ -(2 / (p - 1)) * (F x) ^ (-(p - 1) / 2))
        (Icc t₁' τ) :=
      continuousOn_const.mul (ContinuousOn.rpow_const (hf.continuousOn.mono hsub_t₁'τ) fun s hs ↦
        Or.inl (hF_pos s ⟨(hT₁_t₀'.trans (ht₀'_t₁'.trans_le hs.1)).le, hs.2⟩).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁'_τ.le hcont_prim hd
      ((hcont_pow.mul (hf'_cont.mono
        (Icc_subset_Icc_left (hT₁_t₀'.trans ht₀'_t₁').le))).intervalIntegrable_of_Icc ht₁'_τ.le)]
    ring
  rw [intervalIntegral.integral_const, smul_eq_mul, hsep_ftc] at hsep
  have hFτ_term_pos : 0 < (2 / (p - 1)) * (F τ) ^ (-(p - 1) / 2) := by
    have : 0 < p - 1 := sub_pos.mpr hp
    have : 0 < F τ := hF_pos τ ⟨hT₁τ.le, le_rfl⟩
    positivity
  refine ⟨hFt₀'_le_Ft₁', ?_⟩
  linarith

private lemma takamura_contradiction_of_envelope {p a q B A R T₀ T₁ T : ℝ} {F : ℝ → ℝ}
    (hp : 1 < p) (ha : 0 < a) (hq : 0 < q) (hB : 0 < B)
    (hM : 0 < (p - 1) / 2 * a - q / 2 + 1)
    (hA : 0 < A) (hR : 0 < R) (hT₀ : 0 < T₀)
    (hT₀T₁ : T₀ ≤ T₁) (hRT₁ : R ≤ T₁)
    (hT₁_ge : takamuraThresholdConst p a q B *
      A ^ (-(p - 1) / (2 * ((p - 1) / 2 * a - q / 2 + 1))) ≤ T₁)
    (hτT : (2 : ℝ) ^ (((p - 1) / 2 * a - q / 2 + 1) / 4) * T₁ < T)
    (hf : ContDiffOn ℝ 2 F (Ico 0 T))
    (hlower : ∀ t ∈ Ico T₀ T, A * t ^ a ≤ F t)
    (hf'' : ∀ t ∈ Ico 0 T, B * (t + R) ^ (-q) * |F t| ^ p ≤ deriv (deriv F) t)
    (hF_pos : ∀ t ∈ Icc T₁ ((2 : ℝ) ^ (((p - 1) / 2 * a - q / 2 + 1) / 4) * T₁), 0 < F t)
    (hF'_pos : ∀ t ∈ Icc T₁ ((2 : ℝ) ^ (((p - 1) / 2 * a - q / 2 + 1) / 4) * T₁), 0 < deriv F t)
    (hF_env : ∀ t ∈ Icc T₁ ((2 : ℝ) ^ (((p - 1) / 2 * a - q / 2 + 1) / 4) * T₁),
      F t ≤ 2 * ((2 : ℝ) ^ (((p - 1) / 2 * a - q / 2 + 1) / 4) * T₁) * deriv F t) :
    False := by
  set M : ℝ := (p - 1) / 2 * a - q / 2 + 1
  set γ : ℝ := (2 : ℝ) ^ (M / 4)
  set τ : ℝ := γ * T₁
  have hT₁_pos : 0 < T₁ := hT₀.trans_le hT₀T₁
  have hγ : 1 < γ := Real.one_lt_rpow one_lt_two (by linarith)
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hT₁τ : T₁ < τ := lt_mul_of_one_lt_left hT₁_pos hγ
  have hτ_pos : 0 < τ := hT₁_pos.trans hT₁τ
  have hγ_eq : τ / T₁ = γ := mul_div_cancel_right₀ γ hT₁_pos.ne'
  have hf''_bd := takamura_second_deriv_lower hp hq hB hR hT₀ hT₀T₁ hRT₁ hT₁τ hτT hf'' hF_pos
  have hmid :=
    takamura_midpoint_lower hp ha hB hA hT₀ hT₀T₁ hT₁τ hτT hf hlower hf''_bd hF_pos hF'_pos
  obtain ⟨hFt₀'_le_Ft₁', hmain⟩ :=
    takamura_amplification_and_ode_step hp hq hB hR hT₀ hT₀T₁ hRT₁ hT₁τ hτT hf hf''
      hF_pos hF'_pos hF_env
  dsimp only at hmid hmain
  rw [hγ_eq] at hmid hmain
  set t₀' : ℝ := (T₁ + τ) / 2
  set t₁' : ℝ := (3 * τ + T₁) / 4
  set c₂ : ℝ := B * (2 : ℝ) ^ (-q) * ((γ - 1) / 2) ^ 2 / 2
  set θ : ℝ := 1 + (γ - 1) / (8 * γ)
  set c₃ : ℝ := Real.sqrt (2 * B * (2 : ℝ) ^ (-q) / (p + 1) * (1 - (θ⁻¹) ^ (p + 1)))
  set c₄ : ℝ := c₂ * γ ^ (-q)
  set c₅ : ℝ := c₃ * γ ^ (-q / 2) * ((γ - 1) / 4)
  have hc₂_pos : 0 < c₂ := by positivity
  have hθ_gt : 1 < θ := by
    have : 0 < (γ - 1) / (8 * γ) := div_pos (by linarith) (by positivity)
    dsimp [θ]; linarith
  have hθ_inv_lt : (θ⁻¹) ^ (p + 1) < 1 :=
    Real.rpow_lt_one (inv_nonneg.mpr (zero_lt_one.trans hθ_gt).le)
      (inv_lt_one_of_one_lt₀ hθ_gt) (by linarith)
  have hc₃_pos : 0 < c₃ := by
    refine Real.sqrt_pos.mpr ?_
    have : 0 < 1 - (θ⁻¹) ^ (p + 1) := sub_pos.mpr hθ_inv_lt
    positivity
  have hc₄_pos : 0 < c₄ := by positivity
  have hc₅_pos : 0 < c₅ := by
    have : 0 < (γ - 1) / 4 := div_pos (by linarith) (by norm_num)
    positivity
  have hFt₁'_lower : c₄ * A ^ p * T₁ ^ (-q + a * p + 2) ≤ F t₁' := by
    have hτ_q : τ ^ (-q) = γ ^ (-q) * T₁ ^ (-q) := Real.mul_rpow hγ_pos.le hT₁_pos.le
    have hAp : (A * T₁ ^ a) ^ p = A ^ p * T₁ ^ (a * p) := by
      rw [Real.mul_rpow hA.le (Real.rpow_nonneg hT₁_pos.le a), ← Real.rpow_mul hT₁_pos.le]
    have hT₁_comb : T₁ ^ (-q) * T₁ ^ (a * p) * T₁ ^ 2 = T₁ ^ (-q + a * p + 2) := by
      rw [← Real.rpow_natCast T₁ 2, ← Real.rpow_add hT₁_pos, ← Real.rpow_add hT₁_pos]
      congr 1
    calc c₄ * A ^ p * T₁ ^ (-q + a * p + 2)
        = c₂ * (γ ^ (-q) * T₁ ^ (-q)) * (A ^ p * T₁ ^ (a * p)) * T₁ ^ 2 := by
          dsimp [c₄]; rw [← hT₁_comb]; ring
      _ = c₂ * τ ^ (-q) * (A * T₁ ^ a) ^ p * T₁ ^ 2 := by rw [← hτ_q, ← hAp]
      _ ≤ F t₀' := hmid
      _ ≤ F t₁' := hFt₀'_le_Ft₁'
  have hFt₁'_neg_pow : (F t₁') ^ (-(p - 1) / 2) ≤
      c₄ ^ (-(p - 1) / 2) * A ^ (-(p * ((p - 1) / 2))) *
        T₁ ^ ((-q + a * p + 2) * (-(p - 1) / 2)) := by
    have hneg_exp : -(p - 1) / 2 ≤ 0 := by linarith
    have hbase_pos : 0 < c₄ * A ^ p * T₁ ^ (-q + a * p + 2) := by positivity
    have hp_eq : p * (-(p - 1) / 2) = -(p * ((p - 1) / 2)) := by ring
    calc (F t₁') ^ (-(p - 1) / 2)
        ≤ (c₄ * A ^ p * T₁ ^ (-q + a * p + 2)) ^ (-(p - 1) / 2) :=
          Real.rpow_le_rpow_of_nonpos hbase_pos hFt₁'_lower hneg_exp
      _ = (c₄ * A ^ p) ^ (-(p - 1) / 2) * (T₁ ^ (-q + a * p + 2)) ^ (-(p - 1) / 2) :=
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hT₁_pos.le _)
      _ = c₄ ^ (-(p - 1) / 2) * (A ^ p) ^ (-(p - 1) / 2) *
            (T₁ ^ (-q + a * p + 2)) ^ (-(p - 1) / 2) := by
          rw [Real.mul_rpow hc₄_pos.le (Real.rpow_nonneg hA.le p)]
      _ = c₄ ^ (-(p - 1) / 2) * A ^ (-(p * ((p - 1) / 2))) *
            T₁ ^ ((-q + a * p + 2) * (-(p - 1) / 2)) := by
          rw [← Real.rpow_mul hA.le, ← Real.rpow_mul hT₁_pos.le, hp_eq]
  have hlhs_pow : c₅ * T₁ ^ (-q / 2 + 1) ≤ (τ - t₁') * (c₃ * τ ^ (-q / 2)) := by
    have hτ_q2 : τ ^ (-q / 2) = γ ^ (-q / 2) * T₁ ^ (-q / 2) :=
      Real.mul_rpow hγ_pos.le hT₁_pos.le
    have hsub : τ - t₁' = ((γ - 1) / 4) * T₁ := by dsimp [t₁', τ]; ring
    have hT₁_comb : T₁ ^ (-q / 2) * T₁ = T₁ ^ (-q / 2 + 1) := by
      calc T₁ ^ (-q / 2) * T₁ = T₁ ^ (-q / 2) * T₁ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = T₁ ^ (-q / 2 + 1) := by rw [← Real.rpow_add hT₁_pos]
    dsimp [c₅]
    rw [hsub, hτ_q2, ← hT₁_comb]
    linarith [show ((γ - 1) / 4 * T₁) * (c₃ * (γ ^ (-q / 2) * T₁ ^ (-q / 2))) =
      c₃ * γ ^ (-q / 2) * ((γ - 1) / 4) * (T₁ ^ (-q / 2) * T₁) by ring]
  set K₀ : ℝ := (2 / (p - 1)) * c₄ ^ (-(p - 1) / 2) / c₅
  have hprod_le : A ^ (p * ((p - 1) / 2)) * T₁ ^ (p * M) ≤ K₀ := by
    have h2p : 0 < 2 / (p - 1) := div_pos zero_lt_two (sub_pos.mpr hp)
    have h1 : c₅ * T₁ ^ (-q / 2 + 1) ≤
        (2 / (p - 1)) * c₄ ^ (-(p - 1) / 2) * A ^ (-(p * ((p - 1) / 2))) *
          T₁ ^ ((-q + a * p + 2) * (-(p - 1) / 2)) := by
      calc c₅ * T₁ ^ (-q / 2 + 1)
          ≤ (τ - t₁') * (c₃ * τ ^ (-q / 2)) := hlhs_pow
        _ ≤ (2 / (p - 1)) * (F t₁') ^ (-(p - 1) / 2) := hmain
        _ ≤ (2 / (p - 1)) * (c₄ ^ (-(p - 1) / 2) * A ^ (-(p * ((p - 1) / 2))) *
              T₁ ^ ((-q + a * p + 2) * (-(p - 1) / 2))) :=
            mul_le_mul_of_nonneg_left hFt₁'_neg_pow h2p.le
        _ = (2 / (p - 1)) * c₄ ^ (-(p - 1) / 2) * A ^ (-(p * ((p - 1) / 2))) *
              T₁ ^ ((-q + a * p + 2) * (-(p - 1) / 2)) := by ring
    have hexp_M : (-q / 2 + 1) - (-q + a * p + 2) * (-(p - 1) / 2) = p * M := by
      dsimp [M]; ring
    have hT₁_shift : T₁ ^ (p * M) =
        T₁ ^ (-q / 2 + 1) * T₁ ^ (-((-q + a * p + 2) * (-(p - 1) / 2))) := by
      rw [← Real.rpow_add hT₁_pos, ← hexp_M]; ring_nf
    have hA_cancel : A ^ (p * ((p - 1) / 2)) * A ^ (-(p * ((p - 1) / 2))) = 1 := by
      rw [← Real.rpow_add hA]; simp
    have hT₁_cancel : T₁ ^ ((-q + a * p + 2) * (-(p - 1) / 2)) *
        T₁ ^ (-((-q + a * p + 2) * (-(p - 1) / 2))) = 1 := by
      rw [← Real.rpow_add hT₁_pos]; simp
    have hmul_pos : 0 < c₅⁻¹ * A ^ (p * ((p - 1) / 2)) *
        T₁ ^ (-((-q + a * p + 2) * (-(p - 1) / 2))) := by positivity
    have h2 := mul_le_mul_of_nonneg_right h1 hmul_pos.le
    have hlhs_eq : c₅ * T₁ ^ (-q / 2 + 1) *
        (c₅⁻¹ * A ^ (p * ((p - 1) / 2)) * T₁ ^ (-((-q + a * p + 2) * (-(p - 1) / 2)))) =
        A ^ (p * ((p - 1) / 2)) * T₁ ^ (p * M) := by
      rw [hT₁_shift]
      calc c₅ * T₁ ^ (-q / 2 + 1) *
            (c₅⁻¹ * A ^ (p * ((p - 1) / 2)) * T₁ ^ (-((-q + a * p + 2) * (-(p - 1) / 2))))
          = (c₅ * c₅⁻¹) * (A ^ (p * ((p - 1) / 2)) *
              (T₁ ^ (-q / 2 + 1) * T₁ ^ (-((-q + a * p + 2) * (-(p - 1) / 2))))) := by ring
        _ = A ^ (p * ((p - 1) / 2)) *
              (T₁ ^ (-q / 2 + 1) * T₁ ^ (-((-q + a * p + 2) * (-(p - 1) / 2)))) := by
            rw [mul_inv_cancel₀ hc₅_pos.ne', one_mul]
    have hrhs_eq : (2 / (p - 1)) * c₄ ^ (-(p - 1) / 2) * A ^ (-(p * ((p - 1) / 2))) *
        T₁ ^ ((-q + a * p + 2) * (-(p - 1) / 2)) *
        (c₅⁻¹ * A ^ (p * ((p - 1) / 2)) * T₁ ^ (-((-q + a * p + 2) * (-(p - 1) / 2)))) = K₀ := by
      calc (2 / (p - 1)) * c₄ ^ (-(p - 1) / 2) * A ^ (-(p * ((p - 1) / 2))) *
            T₁ ^ ((-q + a * p + 2) * (-(p - 1) / 2)) *
            (c₅⁻¹ * A ^ (p * ((p - 1) / 2)) * T₁ ^ (-((-q + a * p + 2) * (-(p - 1) / 2))))
          = ((2 / (p - 1)) * c₄ ^ (-(p - 1) / 2) * c₅⁻¹) *
              (A ^ (p * ((p - 1) / 2)) * A ^ (-(p * ((p - 1) / 2)))) *
              (T₁ ^ ((-q + a * p + 2) * (-(p - 1) / 2)) *
                T₁ ^ (-((-q + a * p + 2) * (-(p - 1) / 2)))) := by ring
        _ = K₀ := by
            rw [hA_cancel, hT₁_cancel, mul_one, mul_one]
            dsimp [K₀]; simp only [div_eq_mul_inv]
    linarith
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hroot : A ^ ((p - 1) / 2) * T₁ ^ M ≤ K₀ ^ p⁻¹ := by
    have h1 := Real.rpow_le_rpow (by positivity) hprod_le (inv_nonneg.mpr hp_pos.le)
    have hexp1 : p * ((p - 1) / 2) * p⁻¹ = (p - 1) / 2 := by field_simp [hp_pos.ne']
    have hexp2 : p * M * p⁻¹ = M := by field_simp [hp_pos.ne']
    rw [Real.mul_rpow (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hT₁_pos.le _),
      ← Real.rpow_mul hA.le, ← Real.rpow_mul hT₁_pos.le, hexp1, hexp2] at h1
    exact h1
  have hT₁_M : K₀ ^ p⁻¹ + 1 ≤ A ^ ((p - 1) / 2) * T₁ ^ M := by
    have hC₀_nonneg : 0 ≤ (K₀ ^ p⁻¹ + 1) ^ M⁻¹ * A ^ (-(p - 1) / (2 * M)) :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hA.le _)
    have h1 := Real.rpow_le_rpow hC₀_nonneg hT₁_ge hM.le
    change ((K₀ ^ p⁻¹ + 1) ^ M⁻¹ * A ^ (-(p - 1) / (2 * M))) ^ M ≤ T₁ ^ M at h1
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hA.le _),
      ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hM.ne', Real.rpow_one,
      ← Real.rpow_mul hA.le] at h1
    have hexp_A : -(p - 1) / (2 * M) * M = -((p - 1) / 2) := by
      field_simp [hM.ne']
    rw [hexp_A] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hA.le ((p - 1) / 2))
    have hA_one : A ^ ((p - 1) / 2) * A ^ (-((p - 1) / 2)) = 1 := by
      rw [← Real.rpow_add hA]; simp
    calc K₀ ^ p⁻¹ + 1 = (K₀ ^ p⁻¹ + 1) * 1 := (mul_one _).symm
      _ = (K₀ ^ p⁻¹ + 1) * (A ^ ((p - 1) / 2) * A ^ (-((p - 1) / 2))) := by rw [hA_one]
      _ = A ^ ((p - 1) / 2) * ((K₀ ^ p⁻¹ + 1) * A ^ (-((p - 1) / 2))) := by ring
      _ ≤ A ^ ((p - 1) / 2) * T₁ ^ M := h2
  linarith

/-- **Takamura's improved Kato ODE blow-up lifespan estimate (`F'(0) > 0`)**.
For $p > 1$, $a > 0$, $q > 0$, $B > 0$ with $M = \frac{p-1}{2} a - \frac{q}{2} + 1 > 0$, there
exists $C_0 > 0$ depending only on $(p, a, q, B)$ such that any $C^2([0, T))$ function satisfying
$F(t) \ge A t^a$ on $[T_0, T)$, $F''(t) \ge B (t + R)^{-q} |F(t)|^p$ on $[0, T)$, $F(0) \ge 0$,
and $F'(0) > 0$ has lifespan bounded by
$$T < 2^{M / 2} \max\bigl(T_0, \max(F(0)/F'(0), R)\bigr)$$
whenever $\max(T_0, \max(F(0)/F'(0), R)) \ge C_0 A^{-(p-1)/(2M)}$. -/
theorem takamura_blowup_lifespan_of_deriv_pos
    {p a q B : ℝ} (hp : 1 < p) (ha : 0 < a) (hq : 0 < q) (hB : 0 < B)
    (hM : 0 < (p - 1) / 2 * a - q / 2 + 1) :
    ∃ C₀ > 0, ∀ {A R T₀ T : ℝ} {F : ℝ → ℝ},
      0 < A → 0 < R → 0 < T₀ → 0 < T →
      ContDiffOn ℝ 2 F (Ico 0 T) →
      (∀ t ∈ Ico T₀ T, A * t ^ a ≤ F t) →
      (∀ t ∈ Ico 0 T, B * (t + R) ^ (-q) * |F t| ^ p ≤ deriv (deriv F) t) →
      0 ≤ F 0 →
      0 < deriv F 0 →
      C₀ * A ^ (-(p - 1) / (2 * ((p - 1) / 2 * a - q / 2 + 1))) ≤
        max T₀ (max (F 0 / deriv F 0) R) →
      T < (2 : ℝ) ^ (((p - 1) / 2 * a - q / 2 + 1) / 2) * max T₀ (max (F 0 / deriv F 0) R) := by
  refine ⟨takamuraThresholdConst p a q B, takamuraThresholdConst_pos hp hB hM, ?_⟩
  intro A R T₀ T F hA hR hT₀ _hT hf hlower hf'' _hF0 hF'0 hlarge
  by_contra hnot
  push Not at hnot
  set M : ℝ := (p - 1) / 2 * a - q / 2 + 1
  set T₁ : ℝ := max T₀ (max (F 0 / deriv F 0) R)
  have hT₀T₁ : T₀ ≤ T₁ := le_max_left _ _
  have hRT₁ : R ≤ T₁ := (le_max_right _ _).trans (le_max_right _ _)
  have hT₁_pos : 0 < T₁ := hT₀.trans_le hT₀T₁
  have hγ_gt : 1 < (2 : ℝ) ^ (M / 4) := Real.one_lt_rpow one_lt_two (by linarith)
  have hγ_lt : (2 : ℝ) ^ (M / 4) < (2 : ℝ) ^ (M / 2) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  have hT₁τ : T₁ < (2 : ℝ) ^ (M / 4) * T₁ := lt_mul_of_one_lt_left hT₁_pos hγ_gt
  have hτT : (2 : ℝ) ^ (M / 4) * T₁ < T :=
    (mul_lt_mul_of_pos_right hγ_lt hT₁_pos).trans_le hnot
  have hf''_nn : ∀ t ∈ Ico 0 T, 0 ≤ deriv (deriv F) t := second_deriv_nonneg hB hR hf''
  obtain ⟨hF_pos, hF'_pos, hF_env⟩ :=
    linear_envelope_of_deriv_pos hA hT₀ le_rfl hT₁τ hτT hf hlower hf''_nn hF'0
  exact takamura_contradiction_of_envelope hp ha hq hB hM hA hR hT₀ hT₀T₁ hRT₁ hlarge hτT
    hf hlower hf'' hF_pos hF'_pos hF_env

/-- **Takamura's improved Kato ODE extended-real lifespan bound (`F'(0) > 0`)**.
For $T \in \mathbb{R}_{\ge 0}\cup\{\infty\}$ and $F$ satisfying the hypotheses of
`MeasureTheory.takamura_blowup_lifespan_of_deriv_pos` on $\{t \ge 0 : \mathrm{ofReal}(t) < T\}$,
$T < \mathrm{ofReal}\bigl(2^{M / 2} \max(T_0, \max(F(0)/F'(0), R))\bigr)$, and in particular
$T \neq \infty$. -/
theorem takamura_blowup_lifespan_ennreal_of_deriv_pos
    {p a q B : ℝ} (hp : 1 < p) (ha : 0 < a) (hq : 0 < q) (hB : 0 < B)
    (hM : 0 < (p - 1) / 2 * a - q / 2 + 1) :
    ∃ C₀ > 0, ∀ {A R T₀ : ℝ} {T : ℝ≥0∞} {F : ℝ → ℝ},
      0 < A → 0 < R → 0 < T₀ → 0 < T →
      ContDiffOn ℝ 2 F {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T} →
      (∀ t ∈ {t : ℝ | T₀ ≤ t ∧ ENNReal.ofReal t < T}, A * t ^ a ≤ F t) →
      (∀ t ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T},
        B * (t + R) ^ (-q) * |F t| ^ p ≤ deriv (deriv F) t) →
      0 ≤ F 0 →
      0 < deriv F 0 →
      C₀ * A ^ (-(p - 1) / (2 * ((p - 1) / 2 * a - q / 2 + 1))) ≤
        max T₀ (max (F 0 / deriv F 0) R) →
      T < ENNReal.ofReal ((2 : ℝ) ^ (((p - 1) / 2 * a - q / 2 + 1) / 2) *
        max T₀ (max (F 0 / deriv F 0) R)) := by
  obtain ⟨C₀, hC₀, hreal⟩ := takamura_blowup_lifespan_of_deriv_pos hp ha hq hB hM
  refine ⟨C₀, hC₀, ?_⟩
  intro A R T₀ T F hA hR hT₀ _hT hf hlower hf'' hF0 hF'0 hlarge
  by_contra hnot
  push Not at hnot
  set U : ℝ := (2 : ℝ) ^ (((p - 1) / 2 * a - q / 2 + 1) / 2) *
    max T₀ (max (F 0 / deriv F 0) R)
  have hT₁_pos : 0 < max T₀ (max (F 0 / deriv F 0) R) := hT₀.trans_le (le_max_left _ _)
  have hU_pos : 0 < U := mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hT₁_pos
  have hsub0 : Ico 0 U ⊆ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T} := fun t ht ↦
    ⟨ht.1, (ENNReal.ofReal_lt_ofReal_iff hU_pos).mpr ht.2 |>.trans_le hnot⟩
  have hsubT₀ : Ico T₀ U ⊆ {t : ℝ | T₀ ≤ t ∧ ENNReal.ofReal t < T} := fun t ht ↦
    ⟨ht.1, (ENNReal.ofReal_lt_ofReal_iff hU_pos).mpr ht.2 |>.trans_le hnot⟩
  exact lt_irrefl U (hreal hA hR hT₀ hU_pos (hf.mono hsub0)
    (fun t ht ↦ hlower t (hsubT₀ ht)) (fun t ht ↦ hf'' t (hsub0 ht)) hF0 hF'0 hlarge)

/-- **Takamura's improved Kato ODE blow-up lifespan estimate (`F'(0) = 0`)**.
For $p > 1$, $a > 0$, $q > 0$, $B > 0$ with $M = \frac{p-1}{2} a - \frac{q}{2} + 1 > 0$, there
exists $C_0 > 0$ depending only on $(p, a, q, B)$ such that any $C^2([0, T))$ function satisfying
$F(t) \ge A t^a$ on $[T_0, T)$, $F''(t) \ge B (t + R)^{-q} |F(t)|^p$ on $[0, T)$, $F(0) > 0$,
$F'(0) = 0$, and $F(t_0) \ge 2 F(0)$ for some $t_0 \in (0, T)$ has lifespan bounded by
$$T < 2^{M / 2} \max\bigl(T_0, \max(t_0, R)\bigr)$$
whenever $\max(T_0, \max(t_0, R)) \ge C_0 A^{-(p-1)/(2M)}$. -/
theorem takamura_blowup_lifespan_of_deriv_zero
    {p a q B : ℝ} (hp : 1 < p) (ha : 0 < a) (hq : 0 < q) (hB : 0 < B)
    (hM : 0 < (p - 1) / 2 * a - q / 2 + 1) :
    ∃ C₀ > 0, ∀ {A R T₀ T t₀ : ℝ} {F : ℝ → ℝ},
      0 < A → 0 < R → 0 < T₀ → 0 < T →
      t₀ ∈ Ioo 0 T →
      ContDiffOn ℝ 2 F (Ico 0 T) →
      (∀ t ∈ Ico T₀ T, A * t ^ a ≤ F t) →
      (∀ t ∈ Ico 0 T, B * (t + R) ^ (-q) * |F t| ^ p ≤ deriv (deriv F) t) →
      0 < F 0 →
      deriv F 0 = 0 →
      2 * F 0 ≤ F t₀ →
      C₀ * A ^ (-(p - 1) / (2 * ((p - 1) / 2 * a - q / 2 + 1))) ≤
        max T₀ (max t₀ R) →
      T < (2 : ℝ) ^ (((p - 1) / 2 * a - q / 2 + 1) / 2) * max T₀ (max t₀ R) := by
  refine ⟨takamuraThresholdConst p a q B, takamuraThresholdConst_pos hp hB hM, ?_⟩
  intro A R T₀ T t₀ F hA hR hT₀ _hT ht₀ hf hlower hf'' hF0 _hF'0 hFt₀ hlarge
  by_contra hnot
  push Not at hnot
  set M : ℝ := (p - 1) / 2 * a - q / 2 + 1
  set T₁ : ℝ := max T₀ (max t₀ R)
  have hT₀T₁ : T₀ ≤ T₁ := le_max_left _ _
  have hRT₁ : R ≤ T₁ := (le_max_right _ _).trans (le_max_right _ _)
  have hT₁_pos : 0 < T₁ := hT₀.trans_le hT₀T₁
  have hγ_gt : 1 < (2 : ℝ) ^ (M / 4) := Real.one_lt_rpow one_lt_two (by linarith)
  have hγ_lt : (2 : ℝ) ^ (M / 4) < (2 : ℝ) ^ (M / 2) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  have hT₁τ : T₁ < (2 : ℝ) ^ (M / 4) * T₁ := lt_mul_of_one_lt_left hT₁_pos hγ_gt
  have hτT : (2 : ℝ) ^ (M / 4) * T₁ < T :=
    (mul_lt_mul_of_pos_right hγ_lt hT₁_pos).trans_le hnot
  have hf''_nn : ∀ t ∈ Ico 0 T, 0 ≤ deriv (deriv F) t := second_deriv_nonneg hB hR hf''
  obtain ⟨hF_pos, hF'_pos, hF_env⟩ :=
    linear_envelope_of_deriv_zero hA hT₀ ht₀ le_rfl hT₁τ hτT hf hlower hf''_nn hF0 hFt₀
  exact takamura_contradiction_of_envelope hp ha hq hB hM hA hR hT₀ hT₀T₁ hRT₁ hlarge hτT
    hf hlower hf'' hF_pos hF'_pos hF_env

/-- **Takamura's improved Kato ODE extended-real lifespan bound (`F'(0) = 0`)**.
For $T \in \mathbb{R}_{\ge 0}\cup\{\infty\}$ and $F$ satisfying the hypotheses of
`MeasureTheory.takamura_blowup_lifespan_of_deriv_zero` on $\{t \ge 0 : \mathrm{ofReal}(t) < T\}$
with $t_0 > 0$, $\mathrm{ofReal}(t_0) < T$, and $F(t_0) \ge 2 F(0)$,
$T < \mathrm{ofReal}\bigl(2^{M / 2} \max(T_0, \max(t_0, R))\bigr)$, and in particular
$T \neq \infty$. -/
theorem takamura_blowup_lifespan_ennreal_of_deriv_zero
    {p a q B : ℝ} (hp : 1 < p) (ha : 0 < a) (hq : 0 < q) (hB : 0 < B)
    (hM : 0 < (p - 1) / 2 * a - q / 2 + 1) :
    ∃ C₀ > 0, ∀ {A R T₀ t₀ : ℝ} {T : ℝ≥0∞} {F : ℝ → ℝ},
      0 < A → 0 < R → 0 < T₀ → 0 < T →
      0 < t₀ →
      ENNReal.ofReal t₀ < T →
      ContDiffOn ℝ 2 F {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T} →
      (∀ t ∈ {t : ℝ | T₀ ≤ t ∧ ENNReal.ofReal t < T}, A * t ^ a ≤ F t) →
      (∀ t ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T},
        B * (t + R) ^ (-q) * |F t| ^ p ≤ deriv (deriv F) t) →
      0 < F 0 →
      deriv F 0 = 0 →
      2 * F 0 ≤ F t₀ →
      C₀ * A ^ (-(p - 1) / (2 * ((p - 1) / 2 * a - q / 2 + 1))) ≤
        max T₀ (max t₀ R) →
      T < ENNReal.ofReal ((2 : ℝ) ^ (((p - 1) / 2 * a - q / 2 + 1) / 2) *
        max T₀ (max t₀ R)) := by
  obtain ⟨C₀, hC₀, hreal⟩ := takamura_blowup_lifespan_of_deriv_zero hp ha hq hB hM
  refine ⟨C₀, hC₀, ?_⟩
  intro A R T₀ t₀ T F hA hR hT₀ _hT ht₀_pos ht₀_lt hf hlower hf'' hF0 hF'0 hFt₀ hlarge
  by_contra hnot
  push Not at hnot
  set U : ℝ := (2 : ℝ) ^ (((p - 1) / 2 * a - q / 2 + 1) / 2) * max T₀ (max t₀ R)
  have hT₁_pos : 0 < max T₀ (max t₀ R) := hT₀.trans_le (le_max_left _ _)
  have hU_pos : 0 < U := mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hT₁_pos
  have hγ_gt : 1 < (2 : ℝ) ^ (((p - 1) / 2 * a - q / 2 + 1) / 2) :=
    Real.one_lt_rpow one_lt_two (by linarith)
  have ht₀_lt_U : t₀ < U :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (lt_mul_of_one_lt_left hT₁_pos hγ_gt)
  have hsub0 : Ico 0 U ⊆ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T} := fun t ht ↦
    ⟨ht.1, (ENNReal.ofReal_lt_ofReal_iff hU_pos).mpr ht.2 |>.trans_le hnot⟩
  have hsubT₀ : Ico T₀ U ⊆ {t : ℝ | T₀ ≤ t ∧ ENNReal.ofReal t < T} := fun t ht ↦
    ⟨ht.1, (ENNReal.ofReal_lt_ofReal_iff hU_pos).mpr ht.2 |>.trans_le hnot⟩
  exact lt_irrefl U (hreal hA hR hT₀ hU_pos ⟨ht₀_pos, ht₀_lt_U⟩ (hf.mono hsub0)
    (fun t ht ↦ hlower t (hsubT₀ ht)) (fun t ht ↦ hf'' t (hsub0 ht)) hF0 hF'0 hFt₀ hlarge)

end KatoRiccatiBlowup

end MeasureTheory
