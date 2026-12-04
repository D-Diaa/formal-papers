/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.Carleman

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Quantitative Evolution Logarithmic Convexity under Linear Residuals

This module establishes the quantitative evolution logarithmic convexity hierarchy on a normed real
inner product space `E` for curves `f : ℝ → E` satisfying symmetric–skew-symmetric differential
inequalities `‖f'(s) - S(s) f(s) - A(s) f(s)‖ ≤ M ‖f(s)‖` with commutator lower bound
`-M₀ ‖f(s)‖ ^ 2 ≤ ⟪(S'(s) + ⁅S(s), A(s)⁆) f(s), f(s)⟫_ℝ`. By applying the scalar mean value theorem
directly to the quadratically shifted logarithmic energy `s ↦ Real.log (carlemanEnergy f s) +
γ * (s - t) ^ 2` centered at an evaluation time `t`, the estimates require neither strict positivity
of `carlemanEnergy f` nor continuity or measurability of `f'`, `carlemanResidual`, or auxiliary
scalar majorants `G : ℝ → ℝ`.

All results are proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.Analysis.PDE.carlemanEnergy_le_exp_mul_rpow_Icc_sharp`: sharp three-point logarithmic
  convexity chord bound on any interval `[t₀, t₁]` (`t₀ < t₁`) for arbitrary `M₀, M : ℝ`.
* `PaperLib.Analysis.PDE.carlemanEnergy_le_exp_mul_rpow_Icc`: uniform-exponent evolution
  interpolation on `[t₀, t₁]` (`t₀ < t₁`) when `0 ≤ M₀`.
* `PaperLib.Analysis.PDE.carlemanEnergy_le_exp_mul_rpow_unit_sharp` and
  `PaperLib.Analysis.PDE.carlemanEnergy_le_exp_mul_rpow_unit_ekpv`: unit-interval `[0, 1]`
  logarithmic convexity under two-part pointwise residual bounds
  `‖carlemanResidual S A f f' s‖ ≤ M₁ * ‖f s‖ + G s` and `G s ≤ M₂ * ‖f s‖`, in both sharp
  (`M₀ / 4 + M₁ + M₂ + (M₁ + M₂) ^ 2 / 8`) and separated quadratic
  (`M₀ + M₁ + M₂ + M₁ ^ 2 + M₂ ^ 2`) forms.
* `PaperLib.Analysis.PDE.carlemanEnergy_le_exp_mul_rpow_unit_autonomous`,
  `PaperLib.Analysis.PDE.carlemanEnergy_le_exp_mul_rpow_unit_autonomous_ekpv`, and
  `PaperLib.Analysis.PDE.carlemanEnergy_le_exp_mul_rpow_unit_of_comm_nonneg`: specializations to
  autonomous operators `S A : E →ₗ[ℝ] E` (`S' = 0`, `G = 0`) and nonnegative commutators
  (`M₀ = 0`).
* `PaperLib.Analysis.PDE.carlemanEnergy_le_exp_mul_rpow_Icc_clm_sharp`,
  `PaperLib.Analysis.PDE.carlemanEnergy_le_exp_mul_rpow_unit_clm`,
  `PaperLib.Analysis.PDE.carlemanEnergy_le_exp_mul_rpow_unit_clm_ekpv`, and
  `PaperLib.Analysis.PDE.carlemanEnergy_le_exp_mul_rpow_unit_clm_of_comm_nonneg`: bounded-operator
  wrappers for `S A : E →L[ℝ] E` discharging the derivative of `s ↦ S (f s)` automatically via
  the Fréchet chain rule.
* `PaperLib.Analysis.PDE.carlemanEnergy_eq_rpow_of_exp_smul` and
  `PaperLib.Analysis.PDE.exists_counterexample_neg_commutator_unit`: exact exponential equality
  formula (`M₀ = M = 0`) and necessity counterexample refuting the uniform-exponent bound when
  `M₀ < 0` (supplemented by unnamed `example`s realizing equality at `M₀ = M = 0` and an active
  non-commuting planar spiral on `EuclideanSpace ℝ (Fin 2)`).

## References

* [W. Rudin, *Functional analysis*][rudin1991] (1991), New York, NY: McGraw-Hill, Ch. 12 & Ch. 13,
  ISBN 0-07-054236-8, Zbl 0867.46001.
* [B. Simon, *Convexity: An Analytic Viewpoint*][simon2011] (2011), Cambridge Tracts in Mathematics,
  Ch. 1 & Ch. 2, doi:10.1017/cbo9780511910135.
* [M. E. Taylor, *Partial differential equations I. Basic theory*][taylorPDE1] (2011), Applied
  Mathematical Sciences 115, Ch. 1 & Ch. 6, doi:10.1007/978-1-4419-7055-8, ISBN 978-1-4419-7054-1,
  MR2744150.

## Tags

Carleman estimate, logarithmic convexity, Rayleigh frequency, unique continuation,
evolution inequality
-/

public section

namespace PaperLib.Analysis.PDE

open Set TauCeti.PDE
open scoped InnerProductSpace

section GeneralInterval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma zero_rpow_one_sub_mul_zero_rpow (θ : ℝ) :
    (0 : ℝ) ^ (1 - θ) * (0 : ℝ) ^ θ = 0 := by
  by_cases hθ : θ = 0
  · subst hθ; simp
  · rw [Real.zero_rpow hθ, mul_zero]

private lemma hasDerivAt_log_carlemanEnergy_bounds
    {S A : ℝ → E →ₗ[ℝ] E} {f f' : ℝ → E} {s M : ℝ}
    (hf : HasDerivAt f (f' s) s) (hA : (A s).IsSkewSymmetric)
    (hH : 0 < carlemanEnergy f s) (hR : ‖carlemanResidual S A f f' s‖ ≤ M * ‖f s‖) :
    DifferentiableAt ℝ (fun u ↦ Real.log (carlemanEnergy f u)) s ∧
      2 * carlemanFrequency S f s - 2 * M ≤
        deriv (fun u ↦ Real.log (carlemanEnergy f u)) s ∧
      deriv (fun u ↦ Real.log (carlemanEnergy f u)) s ≤
        2 * carlemanFrequency S f s + 2 * M := by
  have hdlog := (hasDerivAt_carlemanEnergy S hf hA).log hH.ne'
  have habs : |⟪carlemanResidual S A f f' s, f s⟫_ℝ| ≤ M * carlemanEnergy f s := by
    calc |⟪carlemanResidual S A f f' s, f s⟫_ℝ|
        ≤ ‖carlemanResidual S A f f' s‖ * ‖f s‖ := abs_real_inner_le_norm _ _
      _ ≤ (M * ‖f s‖) * ‖f s‖ := mul_le_mul_of_nonneg_right hR (norm_nonneg _)
      _ = M * carlemanEnergy f s := by
        rw [show (M * ‖f s‖) * ‖f s‖ = M * ‖f s‖ ^ 2 by ring, ← carlemanEnergy_eq_norm_sq]
  refine ⟨hdlog.differentiableAt, ?_, ?_⟩ <;> rw [hdlog.deriv, add_div, mul_div_assoc,
    ← carlemanFrequency_apply]
  · have hlow : -2 * M ≤ 2 * ⟪carlemanResidual S A f f' s, f s⟫_ℝ / carlemanEnergy f s :=
      (le_div_iff₀ hH).mpr (by linarith [(abs_le.mp habs).1])
    linarith
  · have hhigh : 2 * ⟪carlemanResidual S A f f' s, f s⟫_ℝ / carlemanEnergy f s ≤ 2 * M :=
      (div_le_iff₀ hH).mpr (by linarith [(abs_le.mp habs).2])
    linarith

private lemma carlemanFrequency_shifted_mono_on_Ioo
    {S S' A : ℝ → E →ₗ[ℝ] E} {f f' : ℝ → E} {t₀ t₁ M₀ M s₁ s₂ : ℝ}
    (hf_deriv : ∀ s ∈ Ioo t₀ t₁, HasDerivAt f (f' s) s)
    (hSf_deriv : ∀ s ∈ Ioo t₀ t₁, HasDerivAt (fun τ ↦ S τ (f τ)) (S' s (f s) + S s (f' s)) s)
    (hS : ∀ s ∈ Ioo t₀ t₁, (S s).IsSymmetric)
    (hA : ∀ s ∈ Ioo t₀ t₁, (A s).IsSkewSymmetric)
    (hpos : ∀ s ∈ Ioo t₀ t₁, 0 < carlemanEnergy f s)
    (hcomm : ∀ s ∈ Ioo t₀ t₁, -M₀ * ‖f s‖ ^ 2 ≤ ⟪(S' s + ⁅S s, A s⁆) (f s), f s⟫_ℝ)
    (hR : ∀ s ∈ Ioo t₀ t₁, ‖carlemanResidual S A f f' s‖ ≤ M * ‖f s‖)
    (hs₁ : s₁ ∈ Ioo t₀ t₁) (hs₂ : s₂ ∈ Ioo t₀ t₁) (hs₁₂ : s₁ ≤ s₂) :
    carlemanFrequency S f s₁ + max (M₀ + 1 / 2 * M ^ 2) 0 * s₁ ≤
      carlemanFrequency S f s₂ + max (M₀ + 1 / 2 * M ^ 2) 0 * s₂ := by
  have hsub : Icc s₁ s₂ ⊆ Ioo t₀ t₁ := fun τ hτ ↦
    ⟨lt_of_lt_of_le hs₁.1 hτ.1, lt_of_le_of_lt hτ.2 hs₂.2⟩
  have hN : ∀ τ ∈ Ioo t₀ t₁, DifferentiableAt ℝ (carlemanFrequency S f) τ ∧
      -(M₀ + 1 / 2 * M ^ 2) ≤ deriv (carlemanFrequency S f) τ := fun τ hτ ↦
    ⟨(hasDerivAt_carlemanFrequency (hf_deriv τ hτ) (hSf_deriv τ hτ) (hS τ hτ) (hA τ hτ)
        (hpos τ hτ)).differentiableAt,
      neg_add_half_sq_le_deriv_carlemanFrequency (hf_deriv τ hτ) (hSf_deriv τ hτ) (hS τ hτ)
        (hA τ hτ) (hpos τ hτ) (hcomm τ hτ) (hR τ hτ)⟩
  have hmv := (convex_Icc s₁ s₂).mul_sub_le_image_sub_of_le_deriv
    (fun τ hτ ↦ (hN τ (hsub hτ)).1.continuousAt.continuousWithinAt)
    (fun τ hτ ↦ (hN τ (hsub (interior_subset hτ))).1.differentiableWithinAt)
    (fun τ hτ ↦ (hN τ (hsub (interior_subset hτ))).2)
    s₁ (left_mem_Icc.mpr hs₁₂) s₂ (right_mem_Icc.mpr hs₁₂) hs₁₂
  have hγ : (M₀ + 1 / 2 * M ^ 2) * (s₂ - s₁) ≤ max (M₀ + 1 / 2 * M ^ 2) 0 * (s₂ - s₁) :=
    mul_le_mul_of_nonneg_right (le_max_left _ 0) (sub_nonneg.mpr hs₁₂)
  linarith

/-- **Sharp general-interval evolution logarithmic convexity.** Suppose `t₀ < t₁`, `f : ℝ → E` is
continuous on `[t₀, t₁]`, and at every `s ∈ (t₀, t₁)` one has `HasDerivAt f (f' s) s`,
`HasDerivAt (fun τ ↦ S τ (f τ)) (S' s (f s) + S s (f' s)) s`, `(S s).IsSymmetric`,
`(A s).IsSkewSymmetric`, `-M₀ * ‖f s‖ ^ 2 ≤ ⟪(S' s + ⁅S s, A s⁆) (f s), f s⟫_ℝ`, and
`‖carlemanResidual S A f f' s‖ ≤ M * ‖f s‖`. Then for every `t ∈ [t₀, t₁]`, setting
`θ = (t - t₀) / (t₁ - t₀)`, the Carleman energy satisfies the sharp three-point chord inequality
with prefactor `Real.exp (θ * (1 - θ) * (4 * M * (t₁ - t₀) +
max (M₀ + 1 / 2 * M ^ 2) 0 * (t₁ - t₀) ^ 2))`. -/
theorem carlemanEnergy_le_exp_mul_rpow_Icc_sharp
    {S S' A : ℝ → E →ₗ[ℝ] E} {f f' : ℝ → E} {t₀ t₁ M₀ M t : ℝ}
    (ht₀₁ : t₀ < t₁)
    (hf_cont : ContinuousOn f (Icc t₀ t₁))
    (hf_deriv : ∀ s ∈ Ioo t₀ t₁, HasDerivAt f (f' s) s)
    (hSf_deriv : ∀ s ∈ Ioo t₀ t₁, HasDerivAt (fun τ ↦ S τ (f τ)) (S' s (f s) + S s (f' s)) s)
    (hS : ∀ s ∈ Ioo t₀ t₁, (S s).IsSymmetric)
    (hA : ∀ s ∈ Ioo t₀ t₁, (A s).IsSkewSymmetric)
    (hcomm : ∀ s ∈ Ioo t₀ t₁, -M₀ * ‖f s‖ ^ 2 ≤ ⟪(S' s + ⁅S s, A s⁆) (f s), f s⟫_ℝ)
    (hR : ∀ s ∈ Ioo t₀ t₁, ‖carlemanResidual S A f f' s‖ ≤ M * ‖f s‖)
    (ht : t ∈ Icc t₀ t₁) :
    carlemanEnergy f t ≤
      Real.exp (((t - t₀) / (t₁ - t₀)) * (1 - (t - t₀) / (t₁ - t₀)) *
          (4 * M * (t₁ - t₀) + max (M₀ + 1 / 2 * M ^ 2) 0 * (t₁ - t₀) ^ 2)) *
        (carlemanEnergy f t₀) ^ (1 - (t - t₀) / (t₁ - t₀)) *
        (carlemanEnergy f t₁) ^ ((t - t₀) / (t₁ - t₀)) := by
  -- Step 1: Handle the vanishing case via unique continuation and endpoint cases `t = t₀, t₁`.
  have ht0 : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.mpr ht₀₁.le
  have ht1 : t₁ ∈ Icc t₀ t₁ := right_mem_Icc.mpr ht₀₁.le
  have hlen : 0 < t₁ - t₀ := sub_pos.mpr ht₀₁
  by_cases hzero : ∃ tStar ∈ Icc t₀ t₁, f tStar = 0
  · have hall := eq_zero_on_Icc_of_carlemanResidual_le hf_cont hf_deriv hSf_deriv hS hA hcomm hR
      hzero
    rw [carlemanEnergy_eq_zero_iff.mpr (hall t ht), carlemanEnergy_eq_zero_iff.mpr (hall t₀ ht0),
      carlemanEnergy_eq_zero_iff.mpr (hall t₁ ht1), mul_assoc, zero_rpow_one_sub_mul_zero_rpow,
      mul_zero]
  · push Not at hzero
    have hpos : ∀ s ∈ Icc t₀ t₁, 0 < carlemanEnergy f s := fun s hs ↦
      carlemanEnergy_pos_iff.mpr (hzero s hs)
    rcases eq_or_lt_of_le ht.1 with rfl | ht₀_lt
    · rw [sub_self, zero_div, sub_zero, zero_mul, zero_mul, Real.exp_zero, one_mul,
        Real.rpow_one, Real.rpow_zero, mul_one]
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt_t₁
    · rw [div_self hlen.ne', sub_self, mul_zero, zero_mul, Real.exp_zero, one_mul,
        Real.rpow_zero, one_mul, Real.rpow_one]
    -- Step 2: Introduce the shifted logarithmic energy `g` and bound `deriv g` on `(t₀, t₁)`.
    have ht_Ioo : t ∈ Ioo t₀ t₁ := ⟨ht₀_lt, ht_lt_t₁⟩
    let γ : ℝ := max (M₀ + 1 / 2 * M ^ 2) 0
    let g : ℝ → ℝ := fun s ↦ Real.log (carlemanEnergy f s) + γ * (s - t) ^ 2
    have hH_cont : ContinuousOn (carlemanEnergy f) (Icc t₀ t₁) := by
      rw [carlemanEnergy_def]; exact hf_cont.inner hf_cont
    have hg_cont : ContinuousOn g (Icc t₀ t₁) :=
      (hH_cont.log fun s hs ↦ (hpos s hs).ne').add
        (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2))
    have hg_deriv : ∀ s ∈ Ioo t₀ t₁, DifferentiableAt ℝ g s ∧
        2 * carlemanFrequency S f s - 2 * M + 2 * γ * (s - t) ≤ deriv g s ∧
        deriv g s ≤ 2 * carlemanFrequency S f s + 2 * M + 2 * γ * (s - t) := fun s hs ↦ by
      obtain ⟨hd_log, hlog_lo, hlog_hi⟩ := hasDerivAt_log_carlemanEnergy_bounds
        (hf_deriv s hs) (hA s hs) (hpos s (Ioo_subset_Icc_self hs)) (hR s hs)
      have hsq : HasDerivAt (fun u ↦ γ * (u - t) ^ 2) (γ * (2 * (s - t) ^ 1 * 1)) s :=
        (((hasDerivAt_id s).sub_const t).pow 2).const_mul γ
      have hgd : HasDerivAt g (deriv (fun u ↦ Real.log (carlemanEnergy f u)) s +
          γ * (2 * (s - t) ^ 1 * 1)) s := hd_log.hasDerivAt.add hsq
      refine ⟨hgd.differentiableAt, ?_, ?_⟩ <;> rw [hgd.deriv] <;> linarith
    -- Step 3: Compare `g` on `[t₀, t]` and `[t, t₁]` via shifted frequency monotonicity and MVT.
    have hg_L : ∀ s ∈ interior (Icc t₀ t),
        deriv g s ≤ 2 * carlemanFrequency S f t + 2 * M := fun s hs ↦ by
      rw [interior_Icc] at hs
      have hs_Ioo : s ∈ Ioo t₀ t₁ := ⟨hs.1, hs.2.trans ht_lt_t₁⟩
      have hmono := carlemanFrequency_shifted_mono_on_Ioo hf_deriv hSf_deriv hS hA
        (fun τ hτ ↦ hpos τ (Ioo_subset_Icc_self hτ)) hcomm hR hs_Ioo ht_Ioo hs.2.le
      have hhi := (hg_deriv s hs_Ioo).2.2
      dsimp only [γ] at hhi
      linarith
    have hg_R : ∀ s ∈ interior (Icc t t₁),
        2 * carlemanFrequency S f t - 2 * M ≤ deriv g s := fun s hs ↦ by
      rw [interior_Icc] at hs
      have hs_Ioo : s ∈ Ioo t₀ t₁ := ⟨ht₀_lt.trans hs.1, hs.2⟩
      have hmono := carlemanFrequency_shifted_mono_on_Ioo hf_deriv hSf_deriv hS hA
        (fun τ hτ ↦ hpos τ (Ioo_subset_Icc_self hτ)) hcomm hR ht_Ioo hs_Ioo hs.1.le
      have hlo := (hg_deriv s hs_Ioo).2.1
      dsimp only [γ] at hlo
      linarith
    have hmv_L := (convex_Icc t₀ t).image_sub_le_mul_sub_of_deriv_le
      (hg_cont.mono (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact (hg_deriv s ⟨hs.1, hs.2.trans ht_lt_t₁⟩).1.differentiableWithinAt)
      hg_L t₀ (left_mem_Icc.mpr ht₀_lt.le) t (right_mem_Icc.mpr ht₀_lt.le) ht₀_lt.le
    have hmv_R := (convex_Icc t t₁).mul_sub_le_image_sub_of_le_deriv
      (hg_cont.mono (Icc_subset_Icc_left ht.1))
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact (hg_deriv s ⟨ht₀_lt.trans hs.1, hs.2⟩).1.differentiableWithinAt)
      hg_R t (left_mem_Icc.mpr ht_lt_t₁.le) t₁ (right_mem_Icc.mpr ht_lt_t₁.le) ht_lt_t₁.le
    dsimp only [g] at hmv_L hmv_R
    rw [sub_self, zero_pow two_ne_zero, mul_zero, add_zero] at hmv_L hmv_R
    -- Step 4: Cancel the frequency terms by taking the `(1 - θ, θ)` convex combination.
    have hL : Real.log (carlemanEnergy f t) ≤
        Real.log (carlemanEnergy f t₀) + γ * (t₀ - t) ^ 2 +
          (2 * carlemanFrequency S f t + 2 * M) * (t - t₀) := by linarith
    have hR_bound : Real.log (carlemanEnergy f t) ≤
        Real.log (carlemanEnergy f t₁) + γ * (t₁ - t) ^ 2 -
          (2 * carlemanFrequency S f t - 2 * M) * (t₁ - t) := by linarith
    set θ : ℝ := (t - t₀) / (t₁ - t₀)
    have hθ_nonneg : 0 ≤ θ := div_nonneg (sub_pos.mpr ht₀_lt).le hlen.le
    have h1θ_nonneg : 0 ≤ 1 - θ :=
      sub_nonneg.mpr ((div_le_one hlen).mpr (sub_le_sub_right ht_lt_t₁.le t₀))
    have hsum := add_le_add (mul_le_mul_of_nonneg_left hL h1θ_nonneg)
      (mul_le_mul_of_nonneg_left hR_bound hθ_nonneg)
    have hlog_bound : Real.log (carlemanEnergy f t) ≤
        θ * (1 - θ) * (4 * M * (t₁ - t₀) + γ * (t₁ - t₀) ^ 2) +
          Real.log (carlemanEnergy f t₀) * (1 - θ) + Real.log (carlemanEnergy f t₁) * θ := by
      have hlhs : (1 - θ) * Real.log (carlemanEnergy f t) + θ * Real.log (carlemanEnergy f t) =
          Real.log (carlemanEnergy f t) := by ring
      have hrhs :
          (1 - θ) * (Real.log (carlemanEnergy f t₀) + γ * (t₀ - t) ^ 2 +
              (2 * carlemanFrequency S f t + 2 * M) * (t - t₀)) +
            θ * (Real.log (carlemanEnergy f t₁) + γ * (t₁ - t) ^ 2 -
              (2 * carlemanFrequency S f t - 2 * M) * (t₁ - t)) =
          θ * (1 - θ) * (4 * M * (t₁ - t₀) + γ * (t₁ - t₀) ^ 2) +
            Real.log (carlemanEnergy f t₀) * (1 - θ) + Real.log (carlemanEnergy f t₁) * θ := by
        have hne : t₁ - t₀ ≠ 0 := hlen.ne'
        dsimp only [θ]
        field_simp [hne]
        ring
      rwa [hlhs, hrhs] at hsum
    have hexp := Real.exp_monotone hlog_bound
    rwa [Real.exp_log (hpos t ht), Real.exp_add, Real.exp_add,
      ← Real.rpow_def_of_pos (hpos t₀ ht0), ← Real.rpow_def_of_pos (hpos t₁ ht1)] at hexp

/-- **Uniform-exponent general-interval evolution interpolation.** Under the hypotheses of
`carlemanEnergy_le_exp_mul_rpow_Icc_sharp` together with `0 ≤ M₀`, bounding `θ * (1 - θ) ≤ 1 / 4`
yields a `t`-independent exponential prefactor on `[t₀, t₁]`. -/
theorem carlemanEnergy_le_exp_mul_rpow_Icc
    {S S' A : ℝ → E →ₗ[ℝ] E} {f f' : ℝ → E} {t₀ t₁ M₀ M t : ℝ}
    (ht₀₁ : t₀ < t₁) (hM₀ : 0 ≤ M₀)
    (hf_cont : ContinuousOn f (Icc t₀ t₁))
    (hf_deriv : ∀ s ∈ Ioo t₀ t₁, HasDerivAt f (f' s) s)
    (hSf_deriv : ∀ s ∈ Ioo t₀ t₁, HasDerivAt (fun τ ↦ S τ (f τ)) (S' s (f s) + S s (f' s)) s)
    (hS : ∀ s ∈ Ioo t₀ t₁, (S s).IsSymmetric)
    (hA : ∀ s ∈ Ioo t₀ t₁, (A s).IsSkewSymmetric)
    (hcomm : ∀ s ∈ Ioo t₀ t₁, -M₀ * ‖f s‖ ^ 2 ≤ ⟪(S' s + ⁅S s, A s⁆) (f s), f s⟫_ℝ)
    (hR : ∀ s ∈ Ioo t₀ t₁, ‖carlemanResidual S A f f' s‖ ≤ M * ‖f s‖)
    (ht : t ∈ Icc t₀ t₁) :
    carlemanEnergy f t ≤
      Real.exp (M * (t₁ - t₀) + (M₀ + 1 / 2 * M ^ 2) * (t₁ - t₀) ^ 2 / 4) *
        (carlemanEnergy f t₀) ^ (1 - (t - t₀) / (t₁ - t₀)) *
        (carlemanEnergy f t₁) ^ ((t - t₀) / (t₁ - t₀)) := by
  by_cases hzero : ∃ tStar ∈ Icc t₀ t₁, f tStar = 0
  · have hall := eq_zero_on_Icc_of_carlemanResidual_le hf_cont hf_deriv hSf_deriv hS hA hcomm hR
      hzero
    rw [carlemanEnergy_eq_zero_iff.mpr (hall t ht),
      carlemanEnergy_eq_zero_iff.mpr (hall t₀ (left_mem_Icc.mpr ht₀₁.le)),
      carlemanEnergy_eq_zero_iff.mpr (hall t₁ (right_mem_Icc.mpr ht₀₁.le)),
      mul_assoc, zero_rpow_one_sub_mul_zero_rpow, mul_zero]
  · push Not at hzero
    have hm_mem : (t₀ + t₁) / 2 ∈ Ioo t₀ t₁ := ⟨by linarith, by linarith⟩
    have hfm_pos : 0 < ‖f ((t₀ + t₁) / 2)‖ :=
      norm_pos_iff.mpr (hzero _ (Ioo_subset_Icc_self hm_mem))
    have hM_nonneg : 0 ≤ M := nonneg_of_mul_nonneg_left
      ((norm_nonneg _).trans (hR _ hm_mem)) hfm_pos
    have hsharp := carlemanEnergy_le_exp_mul_rpow_Icc_sharp ht₀₁ hf_cont hf_deriv hSf_deriv
      hS hA hcomm hR ht
    refine hsharp.trans ?_
    set θ : ℝ := (t - t₀) / (t₁ - t₀)
    have hθ_prod : θ * (1 - θ) ≤ 1 / 4 := by nlinarith [sq_nonneg (θ - 1 / 2)]
    have hγ_eq : max (M₀ + 1 / 2 * M ^ 2) 0 = M₀ + 1 / 2 * M ^ 2 :=
      max_eq_left (by positivity)
    have hexp_le : Real.exp (θ * (1 - θ) *
        (4 * M * (t₁ - t₀) + max (M₀ + 1 / 2 * M ^ 2) 0 * (t₁ - t₀) ^ 2)) ≤
        Real.exp (M * (t₁ - t₀) + (M₀ + 1 / 2 * M ^ 2) * (t₁ - t₀) ^ 2 / 4) := by
      rw [hγ_eq]
      apply Real.exp_monotone
      have hfactor_nonneg :
          0 ≤ 4 * M * (t₁ - t₀) + (M₀ + 1 / 2 * M ^ 2) * (t₁ - t₀) ^ 2 := by
        have hlen : 0 ≤ t₁ - t₀ := (sub_pos.mpr ht₀₁).le
        positivity
      nlinarith [mul_le_mul_of_nonneg_right hθ_prod hfactor_nonneg]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hexp_le (Real.rpow_nonneg (carlemanEnergy_nonneg f t₀) _))
      (Real.rpow_nonneg (carlemanEnergy_nonneg f t₁) _)

end GeneralInterval

section UnitIntervalAndAutonomous

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Sharp unit-interval evolution logarithmic convexity under two-part residuals.** On `[0, 1]`
with `0 ≤ M₀` and an arbitrary function `G : ℝ → ℝ` satisfying
`‖carlemanResidual S A f f' s‖ ≤ M₁ * ‖f s‖ + G s` and `G s ≤ M₂ * ‖f s‖` on `(0, 1)`, one has
`carlemanEnergy f t ≤ Real.exp (M₀ / 4 + M₁ + M₂ + (M₁ + M₂) ^ 2 / 8) *
(carlemanEnergy f 0) ^ (1 - t) * (carlemanEnergy f 1) ^ t` for all `t ∈ [0, 1]`. -/
theorem carlemanEnergy_le_exp_mul_rpow_unit_sharp
    {S S' A : ℝ → E →ₗ[ℝ] E} {f f' : ℝ → E} {G : ℝ → ℝ} {M₀ M₁ M₂ t : ℝ}
    (hM₀ : 0 ≤ M₀)
    (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_deriv : ∀ s ∈ Ioo 0 1, HasDerivAt f (f' s) s)
    (hSf_deriv : ∀ s ∈ Ioo 0 1, HasDerivAt (fun τ ↦ S τ (f τ)) (S' s (f s) + S s (f' s)) s)
    (hS : ∀ s ∈ Ioo 0 1, (S s).IsSymmetric)
    (hA : ∀ s ∈ Ioo 0 1, (A s).IsSkewSymmetric)
    (hcomm : ∀ s ∈ Ioo 0 1, -M₀ * ‖f s‖ ^ 2 ≤ ⟪(S' s + ⁅S s, A s⁆) (f s), f s⟫_ℝ)
    (hR : ∀ s ∈ Ioo 0 1, ‖carlemanResidual S A f f' s‖ ≤ M₁ * ‖f s‖ + G s)
    (hG : ∀ s ∈ Ioo 0 1, G s ≤ M₂ * ‖f s‖)
    (ht : t ∈ Icc 0 1) :
    carlemanEnergy f t ≤
      Real.exp (M₀ / 4 + M₁ + M₂ + (M₁ + M₂) ^ 2 / 8) *
        (carlemanEnergy f 0) ^ (1 - t) * (carlemanEnergy f 1) ^ t := by
  have h1 := carlemanEnergy_le_exp_mul_rpow_Icc (M := M₁ + M₂) zero_lt_one hM₀ hf_cont
    hf_deriv hSf_deriv hS hA hcomm
    (fun s hs ↦ by linarith [hR s hs, hG s hs]) ht
  rwa [sub_zero, sub_zero, div_one,
    show (M₁ + M₂) * 1 + (M₀ + 1 / 2 * (M₁ + M₂) ^ 2) * 1 ^ 2 / 4 =
      M₀ / 4 + M₁ + M₂ + (M₁ + M₂) ^ 2 / 8 by ring] at h1

/-- **Unit-interval evolution logarithmic convexity with separated quadratic constant.** Under the
hypotheses of `carlemanEnergy_le_exp_mul_rpow_unit_sharp`, for every `t ∈ [0, 1]`,
`carlemanEnergy f t ≤ Real.exp (M₀ + M₁ + M₂ + M₁ ^ 2 + M₂ ^ 2) *
(carlemanEnergy f 0) ^ (1 - t) * (carlemanEnergy f 1) ^ t`. -/
theorem carlemanEnergy_le_exp_mul_rpow_unit_ekpv
    {S S' A : ℝ → E →ₗ[ℝ] E} {f f' : ℝ → E} {G : ℝ → ℝ} {M₀ M₁ M₂ t : ℝ}
    (hM₀ : 0 ≤ M₀)
    (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_deriv : ∀ s ∈ Ioo 0 1, HasDerivAt f (f' s) s)
    (hSf_deriv : ∀ s ∈ Ioo 0 1, HasDerivAt (fun τ ↦ S τ (f τ)) (S' s (f s) + S s (f' s)) s)
    (hS : ∀ s ∈ Ioo 0 1, (S s).IsSymmetric)
    (hA : ∀ s ∈ Ioo 0 1, (A s).IsSkewSymmetric)
    (hcomm : ∀ s ∈ Ioo 0 1, -M₀ * ‖f s‖ ^ 2 ≤ ⟪(S' s + ⁅S s, A s⁆) (f s), f s⟫_ℝ)
    (hR : ∀ s ∈ Ioo 0 1, ‖carlemanResidual S A f f' s‖ ≤ M₁ * ‖f s‖ + G s)
    (hG : ∀ s ∈ Ioo 0 1, G s ≤ M₂ * ‖f s‖)
    (ht : t ∈ Icc 0 1) :
    carlemanEnergy f t ≤
      Real.exp (M₀ + M₁ + M₂ + M₁ ^ 2 + M₂ ^ 2) *
        (carlemanEnergy f 0) ^ (1 - t) * (carlemanEnergy f 1) ^ t := by
  refine (carlemanEnergy_le_exp_mul_rpow_unit_sharp hM₀ hf_cont hf_deriv hSf_deriv hS hA hcomm
    hR hG ht).trans ?_
  have hexp_le : Real.exp (M₀ / 4 + M₁ + M₂ + (M₁ + M₂) ^ 2 / 8) ≤
      Real.exp (M₀ + M₁ + M₂ + M₁ ^ 2 + M₂ ^ 2) :=
    Real.exp_monotone (by nlinarith [sq_nonneg M₁, sq_nonneg M₂, sq_nonneg (M₁ - M₂)])
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hexp_le (Real.rpow_nonneg (carlemanEnergy_nonneg f 0) _))
    (Real.rpow_nonneg (carlemanEnergy_nonneg f 1) _)

/-- **Autonomous unit-interval logarithmic convexity (sharp constant).** For time-independent
linear endomorphisms `S A : E →ₗ[ℝ] E` with `S` symmetric, `A` skew-symmetric, and `0 ≤ M₀`,
if `-M₀ * ‖f s‖ ^ 2 ≤ ⟪⁅S, A⁆ (f s), f s⟫_ℝ` and `‖f' s - S (f s) - A (f s)‖ ≤ M₁ * ‖f s‖` on
`(0, 1)`, then `carlemanEnergy f t ≤ Real.exp (M₀ / 4 + M₁ + M₁ ^ 2 / 8) *
(carlemanEnergy f 0) ^ (1 - t) * (carlemanEnergy f 1) ^ t` on `[0, 1]`. -/
theorem carlemanEnergy_le_exp_mul_rpow_unit_autonomous
    {S A : E →ₗ[ℝ] E} {f f' : ℝ → E} {M₀ M₁ t : ℝ}
    (hM₀ : 0 ≤ M₀)
    (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_deriv : ∀ s ∈ Ioo 0 1, HasDerivAt f (f' s) s)
    (hSf_deriv : ∀ s ∈ Ioo 0 1, HasDerivAt (fun τ ↦ S (f τ)) (S (f' s)) s)
    (hS : S.IsSymmetric) (hA : A.IsSkewSymmetric)
    (hcomm : ∀ s ∈ Ioo 0 1, -M₀ * ‖f s‖ ^ 2 ≤ ⟪⁅S, A⁆ (f s), f s⟫_ℝ)
    (hR : ∀ s ∈ Ioo 0 1, ‖f' s - S (f s) - A (f s)‖ ≤ M₁ * ‖f s‖)
    (ht : t ∈ Icc 0 1) :
    carlemanEnergy f t ≤
      Real.exp (M₀ / 4 + M₁ + M₁ ^ 2 / 8) *
        (carlemanEnergy f 0) ^ (1 - t) * (carlemanEnergy f 1) ^ t := by
  have h1 := carlemanEnergy_le_exp_mul_rpow_unit_sharp
    (S := fun _ ↦ S) (S' := 0) (A := fun _ ↦ A) (G := 0) (M₁ := M₁) (M₂ := 0)
    hM₀ hf_cont hf_deriv (fun s hs ↦ by simpa using hSf_deriv s hs)
    (fun _ _ ↦ hS) (fun _ _ ↦ hA) (fun s hs ↦ by simpa using hcomm s hs)
    (fun s hs ↦ by simpa using hR s hs) (fun _ _ ↦ by simp) ht
  simpa using h1

/-- **Autonomous unit-interval logarithmic convexity (separated constant).** Under the hypotheses of
`carlemanEnergy_le_exp_mul_rpow_unit_autonomous`, one has `carlemanEnergy f t ≤
Real.exp (M₀ + M₁ + M₁ ^ 2) * (carlemanEnergy f 0) ^ (1 - t) * (carlemanEnergy f 1) ^ t`. -/
theorem carlemanEnergy_le_exp_mul_rpow_unit_autonomous_ekpv
    {S A : E →ₗ[ℝ] E} {f f' : ℝ → E} {M₀ M₁ t : ℝ}
    (hM₀ : 0 ≤ M₀)
    (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_deriv : ∀ s ∈ Ioo 0 1, HasDerivAt f (f' s) s)
    (hSf_deriv : ∀ s ∈ Ioo 0 1, HasDerivAt (fun τ ↦ S (f τ)) (S (f' s)) s)
    (hS : S.IsSymmetric) (hA : A.IsSkewSymmetric)
    (hcomm : ∀ s ∈ Ioo 0 1, -M₀ * ‖f s‖ ^ 2 ≤ ⟪⁅S, A⁆ (f s), f s⟫_ℝ)
    (hR : ∀ s ∈ Ioo 0 1, ‖f' s - S (f s) - A (f s)‖ ≤ M₁ * ‖f s‖)
    (ht : t ∈ Icc 0 1) :
    carlemanEnergy f t ≤
      Real.exp (M₀ + M₁ + M₁ ^ 2) *
        (carlemanEnergy f 0) ^ (1 - t) * (carlemanEnergy f 1) ^ t := by
  have h1 := carlemanEnergy_le_exp_mul_rpow_unit_ekpv
    (S := fun _ ↦ S) (S' := 0) (A := fun _ ↦ A) (G := 0) (M₁ := M₁) (M₂ := 0)
    hM₀ hf_cont hf_deriv (fun s hs ↦ by simpa using hSf_deriv s hs)
    (fun _ _ ↦ hS) (fun _ _ ↦ hA) (fun s hs ↦ by simpa using hcomm s hs)
    (fun s hs ↦ by simpa using hR s hs) (fun _ _ ↦ by simp) ht
  simpa using h1

/-- **Nonnegative-commutator autonomous logarithmic convexity.** When `0 ≤ ⟪⁅S, A⁆ (f s), f s⟫_ℝ`
and `‖f' s - S (f s) - A (f s)‖ ≤ M₁ * ‖f s‖` on `(0, 1)`, one has
`carlemanEnergy f t ≤ Real.exp (M₁ + M₁ ^ 2 / 8) *
(carlemanEnergy f 0) ^ (1 - t) * (carlemanEnergy f 1) ^ t` for all `t ∈ [0, 1]`. -/
theorem carlemanEnergy_le_exp_mul_rpow_unit_of_comm_nonneg
    {S A : E →ₗ[ℝ] E} {f f' : ℝ → E} {M₁ t : ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_deriv : ∀ s ∈ Ioo 0 1, HasDerivAt f (f' s) s)
    (hSf_deriv : ∀ s ∈ Ioo 0 1, HasDerivAt (fun τ ↦ S (f τ)) (S (f' s)) s)
    (hS : S.IsSymmetric) (hA : A.IsSkewSymmetric)
    (hcomm : ∀ s ∈ Ioo 0 1, 0 ≤ ⟪⁅S, A⁆ (f s), f s⟫_ℝ)
    (hR : ∀ s ∈ Ioo 0 1, ‖f' s - S (f s) - A (f s)‖ ≤ M₁ * ‖f s‖)
    (ht : t ∈ Icc 0 1) :
    carlemanEnergy f t ≤
      Real.exp (M₁ + M₁ ^ 2 / 8) *
        (carlemanEnergy f 0) ^ (1 - t) * (carlemanEnergy f 1) ^ t := by
  simpa using carlemanEnergy_le_exp_mul_rpow_unit_autonomous (M₀ := 0) le_rfl hf_cont hf_deriv
    hSf_deriv hS hA (fun s hs ↦ by simpa using hcomm s hs) hR ht

private lemma clm_lie_toLinearMap_apply (S A : E →L[ℝ] E) (x : E) :
    (⁅S.toLinearMap, A.toLinearMap⁆ : E →ₗ[ℝ] E) x = (⁅S, A⁆ : E →L[ℝ] E) x := by
  simp [Ring.lie_def]

private lemma hasDerivAt_clm_comp (S : E →L[ℝ] E) {f f' : ℝ → E} {t₀ t₁ : ℝ}
    (hf_deriv : ∀ s ∈ Ioo t₀ t₁, HasDerivAt f (f' s) s) :
    ∀ s ∈ Ioo t₀ t₁, HasDerivAt (fun τ ↦ S (f τ)) (S (f' s)) s :=
  fun s hs ↦ by simpa [Function.comp_def] using S.hasFDerivAt.comp_hasDerivAt s (hf_deriv s hs)

private lemma hasDerivAt_clm_comp_zero (S : E →L[ℝ] E) {f f' : ℝ → E} {t₀ t₁ : ℝ}
    (hf_deriv : ∀ s ∈ Ioo t₀ t₁, HasDerivAt f (f' s) s) :
    ∀ s ∈ Ioo t₀ t₁,
      HasDerivAt (fun τ ↦ S.toLinearMap (f τ)) ((0 : ℝ → E →ₗ[ℝ] E) s (f s) + S.toLinearMap (f' s))
        s :=
  fun s hs ↦ by simpa using hasDerivAt_clm_comp S hf_deriv s hs

/-- **General-interval sharp logarithmic convexity for bounded autonomous operators.** For
`S A : E →L[ℝ] E` with `S` symmetric and `A` skew-symmetric, differentiability of `τ ↦ S (f τ)` is
discharged automatically from boundedness of `S` and the chain rule. -/
theorem carlemanEnergy_le_exp_mul_rpow_Icc_clm_sharp
    {S A : E →L[ℝ] E} {f f' : ℝ → E} {t₀ t₁ M₀ M t : ℝ}
    (ht₀₁ : t₀ < t₁)
    (hf_cont : ContinuousOn f (Icc t₀ t₁))
    (hf_deriv : ∀ s ∈ Ioo t₀ t₁, HasDerivAt f (f' s) s)
    (hS : S.toLinearMap.IsSymmetric) (hA : A.toLinearMap.IsSkewSymmetric)
    (hcomm : ∀ s ∈ Ioo t₀ t₁, -M₀ * ‖f s‖ ^ 2 ≤ ⟪⁅S, A⁆ (f s), f s⟫_ℝ)
    (hR : ∀ s ∈ Ioo t₀ t₁, ‖f' s - S (f s) - A (f s)‖ ≤ M * ‖f s‖)
    (ht : t ∈ Icc t₀ t₁) :
    carlemanEnergy f t ≤
      Real.exp (((t - t₀) / (t₁ - t₀)) * (1 - (t - t₀) / (t₁ - t₀)) *
          (4 * M * (t₁ - t₀) + max (M₀ + 1 / 2 * M ^ 2) 0 * (t₁ - t₀) ^ 2)) *
        (carlemanEnergy f t₀) ^ (1 - (t - t₀) / (t₁ - t₀)) *
        (carlemanEnergy f t₁) ^ ((t - t₀) / (t₁ - t₀)) :=
  carlemanEnergy_le_exp_mul_rpow_Icc_sharp
    (S := fun _ ↦ S.toLinearMap) (S' := 0) (A := fun _ ↦ A.toLinearMap)
    ht₀₁ hf_cont hf_deriv (hasDerivAt_clm_comp_zero S hf_deriv)
    (fun _ _ ↦ hS) (fun _ _ ↦ hA)
    (fun s hs ↦ by simpa [clm_lie_toLinearMap_apply] using hcomm s hs)
    (fun s hs ↦ by simpa using hR s hs) ht

/-- **Unit-interval logarithmic convexity for bounded autonomous operators (`E →L[ℝ] E`).**
Discharges `HasDerivAt (fun τ ↦ S (f τ)) (S (f' s)) s` automatically via
`S.hasFDerivAt.comp_hasDerivAt`. -/
theorem carlemanEnergy_le_exp_mul_rpow_unit_clm
    {S A : E →L[ℝ] E} {f f' : ℝ → E} {M₀ M₁ t : ℝ}
    (hM₀ : 0 ≤ M₀)
    (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_deriv : ∀ s ∈ Ioo 0 1, HasDerivAt f (f' s) s)
    (hS : S.toLinearMap.IsSymmetric) (hA : A.toLinearMap.IsSkewSymmetric)
    (hcomm : ∀ s ∈ Ioo 0 1, -M₀ * ‖f s‖ ^ 2 ≤ ⟪⁅S, A⁆ (f s), f s⟫_ℝ)
    (hR : ∀ s ∈ Ioo 0 1, ‖f' s - S (f s) - A (f s)‖ ≤ M₁ * ‖f s‖)
    (ht : t ∈ Icc 0 1) :
    carlemanEnergy f t ≤
      Real.exp (M₀ / 4 + M₁ + M₁ ^ 2 / 8) *
        (carlemanEnergy f 0) ^ (1 - t) * (carlemanEnergy f 1) ^ t :=
  carlemanEnergy_le_exp_mul_rpow_unit_autonomous hM₀ hf_cont hf_deriv
    (hasDerivAt_clm_comp S hf_deriv)
    hS hA (fun s hs ↦ by simpa [clm_lie_toLinearMap_apply] using hcomm s hs) hR ht

/-- **Unit-interval two-part residual logarithmic convexity for bounded autonomous operators.** -/
theorem carlemanEnergy_le_exp_mul_rpow_unit_clm_ekpv
    {S A : E →L[ℝ] E} {f f' : ℝ → E} {G : ℝ → ℝ} {M₀ M₁ M₂ t : ℝ}
    (hM₀ : 0 ≤ M₀)
    (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_deriv : ∀ s ∈ Ioo 0 1, HasDerivAt f (f' s) s)
    (hS : S.toLinearMap.IsSymmetric) (hA : A.toLinearMap.IsSkewSymmetric)
    (hcomm : ∀ s ∈ Ioo 0 1, -M₀ * ‖f s‖ ^ 2 ≤ ⟪⁅S, A⁆ (f s), f s⟫_ℝ)
    (hR : ∀ s ∈ Ioo 0 1, ‖f' s - S (f s) - A (f s)‖ ≤ M₁ * ‖f s‖ + G s)
    (hG : ∀ s ∈ Ioo 0 1, G s ≤ M₂ * ‖f s‖)
    (ht : t ∈ Icc 0 1) :
    carlemanEnergy f t ≤
      Real.exp (M₀ + M₁ + M₂ + M₁ ^ 2 + M₂ ^ 2) *
        (carlemanEnergy f 0) ^ (1 - t) * (carlemanEnergy f 1) ^ t :=
  carlemanEnergy_le_exp_mul_rpow_unit_ekpv
    (S := fun _ ↦ S.toLinearMap) (S' := 0) (A := fun _ ↦ A.toLinearMap)
    hM₀ hf_cont hf_deriv (hasDerivAt_clm_comp_zero S hf_deriv)
    (fun _ _ ↦ hS) (fun _ _ ↦ hA)
    (fun s hs ↦ by simpa [clm_lie_toLinearMap_apply] using hcomm s hs)
    (fun s hs ↦ by simpa using hR s hs) hG ht

/-- **Nonnegative-commutator logarithmic convexity for bounded autonomous operators.** -/
theorem carlemanEnergy_le_exp_mul_rpow_unit_clm_of_comm_nonneg
    {S A : E →L[ℝ] E} {f f' : ℝ → E} {M₁ t : ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_deriv : ∀ s ∈ Ioo 0 1, HasDerivAt f (f' s) s)
    (hS : S.toLinearMap.IsSymmetric) (hA : A.toLinearMap.IsSkewSymmetric)
    (hcomm : ∀ s ∈ Ioo 0 1, 0 ≤ ⟪⁅S, A⁆ (f s), f s⟫_ℝ)
    (hR : ∀ s ∈ Ioo 0 1, ‖f' s - S (f s) - A (f s)‖ ≤ M₁ * ‖f s‖)
    (ht : t ∈ Icc 0 1) :
    carlemanEnergy f t ≤
      Real.exp (M₁ + M₁ ^ 2 / 8) *
        (carlemanEnergy f 0) ^ (1 - t) * (carlemanEnergy f 1) ^ t :=
  carlemanEnergy_le_exp_mul_rpow_unit_of_comm_nonneg hf_cont hf_deriv
    (hasDerivAt_clm_comp S hf_deriv)
    hS hA (fun s hs ↦ by simpa [clm_lie_toLinearMap_apply] using hcomm s hs) hR ht

end UnitIntervalAndAutonomous

section SharpnessAndExamples

/-- **Exact exponential equality for `f t = Real.exp (c * t) • v`.** Along any exponential ray on
a normed real inner product space `E`, `carlemanEnergy (fun s ↦ Real.exp (c * s) • v) t` equals
`(carlemanEnergy ... t₀) ^ (1 - θ) * (carlemanEnergy ... t₁) ^ θ` with exact equality (`exp 0 = 1`)
for every `t₀ < t₁` and `t ∈ [t₀, t₁]`. -/
theorem carlemanEnergy_eq_rpow_of_exp_smul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ℝ) (v : E) {t₀ t₁ t : ℝ} (ht₀₁ : t₀ < t₁) (ht : t ∈ Icc t₀ t₁) :
    carlemanEnergy (fun s ↦ Real.exp (c * s) • v) t =
      (carlemanEnergy (fun s ↦ Real.exp (c * s) • v) t₀) ^ (1 - (t - t₀) / (t₁ - t₀)) *
        (carlemanEnergy (fun s ↦ Real.exp (c * s) • v) t₁) ^ ((t - t₀) / (t₁ - t₀)) := by
  have hE : ∀ s : ℝ, carlemanEnergy (fun u ↦ Real.exp (c * u) • v) s =
      Real.exp (2 * c * s) * ‖v‖ ^ 2 := fun s ↦ by
    rw [carlemanEnergy_eq_norm_sq, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow,
      ← Real.exp_nat_mul, Nat.cast_ofNat, mul_assoc]
  rw [hE t, hE t₀, hE t₁]
  by_cases hv : v = 0
  · subst hv
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact (zero_rpow_one_sub_mul_zero_rpow _).symm
  · have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    set θ : ℝ := (t - t₀) / (t₁ - t₀)
    have hθ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr ht₀₁).le
    have h1θ : 0 ≤ 1 - θ :=
      sub_nonneg.mpr ((div_le_one (sub_pos.mpr ht₀₁)).mpr (by linarith [ht.2]))
    have hconv : (1 - θ) * t₀ + θ * t₁ = t := by
      have hmul : θ * (t₁ - t₀) = t - t₀ := div_mul_cancel₀ _ (sub_pos.mpr ht₀₁).ne'
      linear_combination hmul
    rw [Real.mul_rpow (Real.exp_pos _).le hv_sq.le, Real.mul_rpow (Real.exp_pos _).le hv_sq.le,
      ← Real.exp_mul, ← Real.exp_mul]
    calc Real.exp (2 * c * t) * ‖v‖ ^ 2
        = Real.exp (2 * c * t₀ * (1 - θ) + 2 * c * t₁ * θ) *
            (‖v‖ ^ 2) ^ ((1 - θ) + θ) := by
          rw [show 2 * c * t₀ * (1 - θ) + 2 * c * t₁ * θ = 2 * c * ((1 - θ) * t₀ + θ * t₁) by ring,
            hconv, sub_add_cancel, Real.rpow_one]
      _ = (Real.exp (2 * c * t₀ * (1 - θ)) * (‖v‖ ^ 2) ^ (1 - θ)) *
            (Real.exp (2 * c * t₁ * θ) * (‖v‖ ^ 2) ^ θ) := by
          rw [Real.exp_add, Real.rpow_add hv_sq]; ring

-- Sharpness example at `M₀ = 0, M = 0`: `S = id`, `S' = 0`, `A = 0`, and `f t = Real.exp t • v`
-- (`v ≠ 0`) satisfy all hypotheses of `carlemanEnergy_le_exp_mul_rpow_Icc_sharp` on `[0, 1]` with
-- strictly positive energy and exact equality (`Real.exp 0 = 1`).
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ (S S' A : ℝ → E →ₗ[ℝ] E) (f f' : ℝ → E),
      ContinuousOn f (Icc 0 1) ∧
      (∀ s ∈ Ioo 0 1, HasDerivAt f (f' s) s) ∧
      (∀ s ∈ Ioo 0 1, HasDerivAt (fun τ ↦ S τ (f τ)) (S' s (f s) + S s (f' s)) s) ∧
      (∀ s ∈ Ioo 0 1, (S s).IsSymmetric) ∧
      (∀ s ∈ Ioo 0 1, (A s).IsSkewSymmetric) ∧
      (∀ s ∈ Ioo 0 1, -(0 : ℝ) * ‖f s‖ ^ 2 ≤ ⟪(S' s + ⁅S s, A s⁆) (f s), f s⟫_ℝ) ∧
      (∀ s ∈ Ioo 0 1, ‖carlemanResidual S A f f' s‖ ≤ 0 * ‖f s‖) ∧
      (∀ t ∈ Icc 0 1, 0 < carlemanEnergy f t) ∧
      (∀ t ∈ Icc 0 1, carlemanEnergy f t =
        (carlemanEnergy f 0) ^ (1 - t) * (carlemanEnergy f 1) ^ t) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let f : ℝ → E := fun s ↦ Real.exp s • v
  refine ⟨fun _ ↦ LinearMap.id, 0, 0, f, f, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Real.continuous_exp.smul continuous_const).continuousOn
  · exact fun s _ ↦ (Real.hasDerivAt_exp s).smul_const v
  · intro s _
    simpa using (Real.hasDerivAt_exp s).smul_const v
  · exact fun _ _ x y ↦ rfl
  · exact fun _ _ ↦ LinearMap.IsSkewSymmetric.zero
  · intro s _
    simp [Ring.lie_def]
  · intro s _
    simp [f]
  · intro t _
    exact carlemanEnergy_pos_iff.mpr (smul_ne_zero (Real.exp_ne_zero t) hv)
  · intro t ht
    have heq := carlemanEnergy_eq_rpow_of_exp_smul 1 v zero_lt_one ht
    simpa [f] using heq

/-- **Necessity of `0 ≤ M₀` in uniform-exponent bounds.** On `EuclideanSpace ℝ (Fin 2)`,
`f s = Real.exp (s ^ 2) • !₂[1, 0]`, `S s = (2 * s) • LinearMap.id`, `S' s = 2 • LinearMap.id`, and
`A = 0` satisfy all evolution hypotheses on `[0, 1]` with `M₀ = -2 < 0` and `M = 0`, yet violate the
unclamped uniform-exponent conclusion at `t = 1`. -/
theorem exists_counterexample_neg_commutator_unit :
    ∃ (S S' A : ℝ → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (f f' : ℝ → EuclideanSpace ℝ (Fin 2)) (M₀ : ℝ),
      M₀ < 0 ∧
      ContinuousOn f (Icc 0 1) ∧
      (∀ s ∈ Ioo 0 1, HasDerivAt f (f' s) s) ∧
      (∀ s ∈ Ioo 0 1, HasDerivAt (fun τ ↦ S τ (f τ)) (S' s (f s) + S s (f' s)) s) ∧
      (∀ s ∈ Ioo 0 1, (S s).IsSymmetric) ∧
      (∀ s ∈ Ioo 0 1, (A s).IsSkewSymmetric) ∧
      (∀ s ∈ Ioo 0 1, -M₀ * ‖f s‖ ^ 2 ≤ ⟪(S' s + ⁅S s, A s⁆) (f s), f s⟫_ℝ) ∧
      (∀ s ∈ Ioo 0 1, ‖carlemanResidual S A f f' s‖ ≤ 0 * ‖f s‖) ∧
      ¬ (carlemanEnergy f 1 ≤
          Real.exp (M₀ / 4) * (carlemanEnergy f 0) ^ (1 - (1 : ℝ)) *
            (carlemanEnergy f 1) ^ (1 : ℝ)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let S : ℝ → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ (2 * s) • LinearMap.id
  let S' : ℝ → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ (2 : ℝ) • LinearMap.id
  let A : ℝ → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := 0
  let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ Real.exp (s ^ 2) • e₀
  let f' : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ (2 * s * Real.exp (s ^ 2)) • e₀
  have hscalar_deriv : ∀ s : ℝ,
      HasDerivAt (fun τ : ℝ ↦ Real.exp (τ ^ 2)) (2 * s * Real.exp (s ^ 2)) s := fun s ↦ by
    have hd := (Real.hasDerivAt_exp (s ^ 2)).comp s (hasDerivAt_pow 2 s)
    exact hd.congr_deriv (by ring)
  refine ⟨S, S', A, f, f', -2, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((Real.continuous_exp.comp (continuous_pow 2)).smul continuous_const).continuousOn
  · exact fun s _ ↦ (hscalar_deriv s).smul_const e₀
  · intro s _
    have hprod : HasDerivAt (fun τ ↦ (2 * τ) * Real.exp (τ ^ 2))
        (2 * Real.exp (s ^ 2) + (2 * s) * (2 * s * Real.exp (s ^ 2))) s :=
      (((hasDerivAt_id' s).const_mul 2).mul (hscalar_deriv s)).congr_deriv (by ring)
    have hd : HasDerivAt (fun τ ↦ S τ (f τ)) (S' s (f s) + S s (f' s)) s := by
      have hfun : (fun τ ↦ S τ (f τ)) = fun τ ↦ ((2 * τ) * Real.exp (τ ^ 2)) • e₀ := by
        ext τ i; simp [S, f, mul_comm, mul_assoc, mul_left_comm]
      rw [hfun]
      exact (hprod.smul_const e₀).congr_deriv (by
        ext i; simp [S, S', f, f']; ring)
    exact hd
  · intro s _ x y
    simp [S, real_inner_smul_left, real_inner_smul_right]
  · exact fun _ _ ↦ LinearMap.IsSkewSymmetric.zero
  · intro s _
    have hinner : ⟪(S' s + ⁅S s, A s⁆) (f s), f s⟫_ℝ = 2 * ‖f s‖ ^ 2 := by
      simp [S', A, Ring.lie_def, real_inner_smul_left]
    linarith
  · intro s _
    have hres : carlemanResidual S A f f' s = 0 := by
      rw [carlemanResidual_apply]
      ext i; simp [S, A, f, f']; ring
    rw [hres, norm_zero, zero_mul]
  · have hH1 : 0 < carlemanEnergy f 1 := by
      have he₀ : e₀ ≠ 0 := by
        intro h0
        have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
        simp [e₀] at h
      exact carlemanEnergy_pos_iff.mpr (smul_ne_zero (Real.exp_ne_zero _) he₀)
    rw [sub_self, Real.rpow_zero, mul_one, Real.rpow_one]
    intro hle
    have hexp_lt : Real.exp ((-2 : ℝ) / 4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    nlinarith [mul_lt_mul_of_pos_right hexp_lt hH1]

-- Active non-commuting planar spiral example on `[0, 1]`: `(planarReflectOp, planarQuarterTurnOp)`
-- and `planarSpiralCurve` on `EuclideanSpace ℝ (Fin 2)` satisfy all hypotheses of
-- `carlemanEnergy_le_exp_mul_rpow_Icc_sharp` and `carlemanEnergy_le_exp_mul_rpow_unit_sharp` with
-- `M₀ = 2`, `M = 2`, non-commuting operators, non-vanishing interior residual at `t = 1 / 2`, and
-- strictly positive energy `carlemanEnergy f t = Real.exp (2 * t) > 0`.
example :
    ∃ (S S' A : ℝ → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (f f' : ℝ → EuclideanSpace ℝ (Fin 2)),
      ContinuousOn f (Icc 0 1) ∧
      (∀ s ∈ Ioo 0 1, HasDerivAt f (f' s) s) ∧
      (∀ s ∈ Ioo 0 1, HasDerivAt (fun τ ↦ S τ (f τ)) (S' s (f s) + S s (f' s)) s) ∧
      (∀ s ∈ Ioo 0 1, (S s).IsSymmetric) ∧
      (∀ s ∈ Ioo 0 1, (A s).IsSkewSymmetric) ∧
      ⁅S 0, A 0⁆ ≠ 0 ∧
      carlemanResidual S A f f' (1 / 2) ≠ 0 ∧
      (∀ s ∈ Ioo 0 1, -(2 : ℝ) * ‖f s‖ ^ 2 ≤ ⟪(S' s + ⁅S s, A s⁆) (f s), f s⟫_ℝ) ∧
      (∀ s ∈ Ioo 0 1, ‖carlemanResidual S A f f' s‖ ≤ 2 * ‖f s‖) ∧
      (∀ t ∈ Icc 0 1, 0 < carlemanEnergy f t) ∧
      (∀ t ∈ Icc 0 1, carlemanEnergy f t ≤
        Real.exp (3 : ℝ) * (carlemanEnergy f 0) ^ (1 - t) * (carlemanEnergy f 1) ^ t) := by
  let S : ℝ → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := fun _ ↦ planarReflectOp
  let S' : ℝ → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := 0
  let A : ℝ → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ planarQuarterTurnOp
  let f : ℝ → EuclideanSpace ℝ (Fin 2) := planarSpiralCurve
  let f' : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ planarSpiralCurve s + planarQuarterTurnOp (planarSpiralCurve s)
  have hf_cont : ContinuousOn f (Icc 0 1) :=
    (continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_planarSpiralCurve s).continuousAt).continuousOn
  have hSf_deriv : ∀ s ∈ Ioo 0 1, HasDerivAt (fun τ ↦ S τ (f τ)) (S' s (f s) + S s (f' s)) s := by
    intro s _
    simpa [S, S', f, f', Function.comp_def, map_add] using
      planarReflectOp.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_planarSpiralCurve s)
  have hcomm : ∀ s ∈ Ioo 0 1, -(2 : ℝ) * ‖f s‖ ^ 2 ≤ ⟪(S' s + ⁅S s, A s⁆) (f s), f s⟫_ℝ := by
    intro s _
    have hnorm_sq : ‖f s‖ ^ 2 = (f s 0) ^ 2 + (f s 1) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have hinner : ⟪(S' s + ⁅S s, A s⁆) (f s), f s⟫_ℝ = -4 * (f s 0) * (f s 1) := by
      dsimp only [S, S', A]
      rw [Pi.zero_apply, zero_add, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_eq_comp,
        Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.comp_apply, PiLp.inner_apply,
        Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, planarReflectOp_apply_zero,
        planarReflectOp_apply_one, planarQuarterTurnOp_apply_zero,
        planarQuarterTurnOp_apply_one]; ring
    nlinarith [hnorm_sq, hinner, sq_nonneg (f s 0 - f s 1)]
  have hR : ∀ s ∈ Ioo 0 1, ‖carlemanResidual S A f f' s‖ ≤ 2 * ‖f s‖ := by
    intro s _
    have hnorm_ref : ‖planarReflectOp (f s)‖ = ‖f s‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have hres_eq : carlemanResidual S A f f' s = f s - planarReflectOp (f s) := by
      rw [carlemanResidual_apply]; dsimp only [S, A, f']; abel
    calc ‖carlemanResidual S A f f' s‖
        = ‖f s - planarReflectOp (f s)‖ := by rw [hres_eq]
      _ ≤ ‖f s‖ + ‖planarReflectOp (f s)‖ := norm_sub_le _ _
      _ = 2 * ‖f s‖ := by rw [hnorm_ref]; ring
  refine ⟨S, S', A, f, f', hf_cont, fun s _ ↦ hasDerivAt_planarSpiralCurve s, hSf_deriv,
    fun _ _ ↦ isSymmetric_planarReflectOp, fun _ _ ↦ isSkewSymmetric_planarQuarterTurnOp,
    lie_planarReflectOp_planarQuarterTurnOp_ne_zero, ?_, hcomm, hR, ?_, ?_⟩
  · intro h0
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    simp only [carlemanResidual_apply, S, A, f, f', PiLp.sub_apply, PiLp.add_apply,
      planarSpiralCurve_apply_zero, planarSpiralCurve_apply_one, planarQuarterTurnOp_apply_one,
      planarReflectOp_apply_one, PiLp.zero_apply] at h1
    have hsin : 0 < Real.sin (1 / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
    nlinarith [Real.exp_pos (1 / 2 : ℝ), hsin]
  · intro t _
    rw [carlemanEnergy_planarSpiralCurve]
    exact Real.exp_pos (2 * t)
  · intro t ht
    have hunit := carlemanEnergy_le_exp_mul_rpow_unit_sharp (G := 0) (M₀ := 2) (M₁ := 2) (M₂ := 0)
      (by norm_num) hf_cont (fun s _ ↦ hasDerivAt_planarSpiralCurve s) hSf_deriv
      (fun _ _ ↦ isSymmetric_planarReflectOp) (fun _ _ ↦ isSkewSymmetric_planarQuarterTurnOp)
      hcomm (fun s hs ↦ by simpa using hR s hs) (fun _ _ ↦ by simp) ht
    rwa [show (2 : ℝ) / 4 + 2 + 0 + (2 + 0) ^ 2 / 8 = 3 by norm_num] at hunit

end SharpnessAndExamples

end PaperLib.Analysis.PDE

end
