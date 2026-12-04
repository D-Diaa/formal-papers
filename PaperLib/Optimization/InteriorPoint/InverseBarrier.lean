/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Inverse Barrier Smoothness and First-Order Descent Recurrences

This module develops real-Hilbert-space optimization infrastructure for inverse barrier potentials
`x ↦ -(g x)⁻¹` and first-order descent recurrences: smooth quadratic descent, convex smooth Bregman
co-coercivity, interior local Lipschitz gradient bounds, Engel / harmonic squared-norm inequalities,
sublevel Bregman co-coercivity for single and finite-sum inverse barriers, telescoping / Nesterov
`O(1/k)` / geometric contraction recurrences, Davis's `o(1/k)` running-minimum rate, and a
convexity sharpness counterexample.

## Main declarations

* `TauCeti.le_add_inner_add_div_two_mul_norm_sq`,
  `TauCeti.norm_grad_sub_sq_div_two_mul_le_bregman`,
  `TauCeti.inner_add_norm_grad_sub_sq_div_two_mul_le_sub`,
  `TauCeti.norm_le_of_hasGradientAt_of_dist_le_on`,
  `TauCeti.norm_le_of_hasGradientAt_of_lipschitzOnWith`: smoothness, Bregman co-coercivity, and
  local Lipschitz gradient bounds via `HasGradientAt`.
* `TauCeti.norm_add_sq_div_add_le`, `TauCeti.norm_sum_sq_div_sum_le`: Engel / harmonic squared-norm
  inequalities on seminormed additive groups.
* `TauCeti.invBarrier`, `TauCeti.invBarrierGrad`, `TauCeti.hasGradientAt_invBarrier`,
  `TauCeti.convexOn_invBarrier`, `TauCeti.invBarrier_sub_sub_inner_nonneg`,
  `TauCeti.invBarrier_bregman_ge_of_sublevel_sharp`, `TauCeti.invBarrier_bregman_ge_of_sublevel`:
  single-constraint inverse barrier calculus and sublevel Bregman co-coercivity.
* `TauCeti.sumInvBarrier`, `TauCeti.sumInvBarrierGrad`, `TauCeti.hasGradientAt_sumInvBarrier`,
  `TauCeti.convexOn_sumInvBarrier`, `TauCeti.sumInvBarrier_nonneg_of_neg`,
  `TauCeti.invBarrier_le_sumInvBarrier_of_neg`,
  `TauCeti.sumInvBarrier_bregman_ge_of_sublevel_sharp`,
  `TauCeti.sumInvBarrier_bregman_ge_of_sublevel`: finite-sum inverse barrier calculus and
  sublevel Bregman co-coercivity.
* `TauCeti.summable_of_succ_sub_le_neg_mul`, `TauCeti.tsum_le_div_of_succ_sub_le_neg_mul`,
  `TauCeti.tendsto_zero_of_succ_sub_le_neg_mul`,
  `TauCeti.le_div_one_add_mul_of_succ_le_sub_mul_sq`, `TauCeti.le_inv_mul_of_succ_le_sub_mul_sq`,
  `TauCeti.le_one_sub_pow_mul_of_succ_le`, `TauCeti.one_sub_pow_mul_le_of_div_mul_log_le`,
  `TauCeti.runningMin`, `TauCeti.tendsto_mul_runningMin_atTop_zero_of_summable`,
  `TauCeti.isLittleO_runningMin_one_div_of_summable`,
  `TauCeti.isLittleO_runningMin_one_div_of_succ_sub_le_neg_mul`: first-order descent recurrences
  and Davis's `o(1/k)` running-minimum rate.
* `TauCeti.not_convexOn_invBarrier_id`: convexity sharpness counterexample when the constraint
  changes sign.
-/

public section

noncomputable section

open Asymptotics Filter Set Topology
open scoped InnerProductSpace NNReal

namespace TauCeti

/-! ### Smooth descent, Bregman co-coercivity, and local Lipschitz gradient bounds -/

section SmoothAndLocalLip

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma toDual_eq_innerSL (v : H) : InnerProductSpace.toDual ℝ H v = innerSL ℝ v := by
  ext w; simp [InnerProductSpace.toDual_apply_apply]

private lemma hasFDerivAt_innerSL_of_hasGradientAt {f : H → ℝ} {v x : H}
    (hf : HasGradientAt f v x) : HasFDerivAt f (innerSL ℝ v) x := by
  simpa only [toDual_eq_innerSL] using hf.hasFDerivAt

private lemma hasGradientAt_of_hasFDerivAt_innerSL {f : H → ℝ} {v x : H}
    (hf : HasFDerivAt f (innerSL ℝ v) x) : HasGradientAt f v x := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]; exact hf

private lemma tendsto_slope_of_hasGradientAt {g : H → ℝ} {v x : H}
    (hg : HasGradientAt g v x) (d : H) :
    Tendsto (fun t : ℝ ↦ (g (x + t • d) - g x) / t) (𝓝[>] (0 : ℝ)) (𝓝 ⟪v, d⟫_ℝ) := by
  have hγ : HasDerivAt (fun t : ℝ ↦ x + t • d) d (0 : ℝ) := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ g (x + t • d)) ⟪v, d⟫_ℝ (0 : ℝ) := by
    have hd := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (by simpa only [zero_smul, add_zero] using hasFDerivAt_innerSL_of_hasGradientAt hg) hγ
    simpa only [Function.comp_def, innerSL_apply_apply] using hd
  have hne := (hasDerivAt_iff_tendsto_slope_zero.1 hcomp).mono_left
    (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) from fun _ ht ↦ ne_of_gt ht))
  refine hne.congr fun t ↦ ?_
  simp [smul_eq_mul, div_eq_inv_mul]

/-- **Smooth quadratic descent lemma** for `HasGradientAt`: if `f : H → ℝ` has gradient `g z` at
every `z : H` and `‖g u - g v‖ ≤ L * ‖u - v‖` for all `u, v : H`, then
`f y ≤ f x + ⟪g x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2`. -/
theorem le_add_inner_add_div_two_mul_norm_sq {f : H → ℝ} {g : H → H} {L : ℝ}
    (hf : ∀ z, HasGradientAt f (g z) z)
    (hL : ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖) (x y : H) :
    f y ≤ f x + ⟪g x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 := by
  simpa only [innerSL_apply_apply] using
    le_add_fderiv_add_div_two convex_univ
      (fun z _ ↦ (hasFDerivAt_innerSL_of_hasGradientAt (hf z)).hasFDerivWithinAt)
      (fun u _ v _ ↦ by rw [← map_sub, innerSL_apply_norm]; exact hL u v)
      (mem_univ y) (mem_univ x)

/-- **Convex smooth Bregman co-coercivity**: if `0 < L`, `f` is convex on `Set.univ`, `f` has
gradient `g z` at every `z : H`, and `g` is `L`-Lipschitz, then
`‖g y - g x‖ ^ 2 / (2 * L) ≤ f y - f x - ⟪g x, y - x⟫_ℝ`. -/
theorem norm_grad_sub_sq_div_two_mul_le_bregman {f : H → ℝ} {g : H → H} {L : ℝ}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f) (hf : ∀ z, HasGradientAt f (g z) z)
    (hg : ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖) (x y : H) :
    ‖g y - g x‖ ^ 2 / (2 * L) ≤ f y - f x - ⟪g x, y - x⟫_ℝ := by
  have hfd : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z :=
    fun z ↦ hasFDerivAt_innerSL_of_hasGradientAt (hf z)
  let φ : H → ℝ := fun z ↦ f z - f x - ⟪g x, z - x⟫_ℝ
  have hφ_nonneg : ∀ z : H, 0 ≤ φ z := fun z ↦ by
    have hEq := (hfd x).bregmanDivergence_eq z
    simp only [innerSL_apply_apply] at hEq
    simpa only [φ, hEq] using
      (convexOn_univ_iff_bregmanDivergence_nonneg (fun w ↦ (hfd w).differentiableAt)).1
        hf_conv z x
  have hφ_grad : ∀ z : H, HasGradientAt φ (g z - g x) z := fun z ↦ by
    refine hasGradientAt_of_hasFDerivAt_innerSL ?_
    have hlin : HasFDerivAt (fun w : H ↦ (innerSL ℝ (g x)) (w - x)) (innerSL ℝ (g x)) z := by
      rw [show (fun w : H ↦ (innerSL ℝ (g x)) (w - x)) =
          fun w : H ↦ (innerSL ℝ (g x)) w + -(innerSL ℝ (g x)) x by
        ext w; rw [map_sub, sub_eq_add_neg]]
      exact (innerSL ℝ (g x)).hasFDerivAt.add_const _
    simpa only [show ((fun w : H ↦ f w + -f x) - fun w : H ↦ (innerSL ℝ (g x)) (w - x)) = φ by
      ext w; simp [φ, sub_eq_add_neg],
      show innerSL ℝ (g z) - innerSL ℝ (g x) = innerSL ℝ (g z - g x) by ext w; simp] using
      ((hfd z).add_const (-f x)).sub hlin
  set z : H := y - (1 / L) • (g y - g x)
  have hdesc := le_add_inner_add_div_two_mul_norm_sq hφ_grad
    (fun u v ↦ by simpa only [sub_sub_sub_cancel_right] using hg u v) y z
  have hz_diff : z - y = -((1 / L) • (g y - g x)) := by simp [z]
  have hinner : ⟪g y - g x, z - y⟫_ℝ = -(1 / L) * ‖g y - g x‖ ^ 2 := by
    rw [hz_diff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hznorm : ‖z - y‖ ^ 2 = (1 / L) ^ 2 * ‖g y - g x‖ ^ 2 := by
    rw [hz_diff, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  rw [hinner, hznorm] at hdesc
  have halg : -(1 / L) * ‖g y - g x‖ ^ 2 + L / 2 * ((1 / L) ^ 2 * ‖g y - g x‖ ^ 2) =
      -(‖g y - g x‖ ^ 2 / (2 * L)) := by field_simp [hL.ne']; ring
  have hz0 : 0 ≤ φ z := hφ_nonneg z; dsimp only [φ] at hdesc; linarith

/-- Rearranged convex smooth Bregman co-coercivity:
`⟪g x, y - x⟫_ℝ + ‖g y - g x‖ ^ 2 / (2 * L) ≤ f y - f x`. -/
theorem inner_add_norm_grad_sub_sq_div_two_mul_le_sub {f : H → ℝ} {g : H → H} {L : ℝ}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f) (hf : ∀ z, HasGradientAt f (g z) z)
    (hg : ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖) (x y : H) :
    ⟪g x, y - x⟫_ℝ + ‖g y - g x‖ ^ 2 / (2 * L) ≤ f y - f x := by
  linarith [norm_grad_sub_sq_div_two_mul_le_bregman hL hf_conv hf hg x y]

/-- **Local Lipschitz gradient bound** (real-constant form): if `x ∈ interior s`, `g` has gradient
`v` at `x`, `0 ≤ β₁`, and `|g u - g w| ≤ β₁ * ‖u - w‖` for all `u, w ∈ s`, then `‖v‖ ≤ β₁`. -/
theorem norm_le_of_hasGradientAt_of_dist_le_on {s : Set H} {x v : H} {g : H → ℝ} {β₁ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hx : x ∈ interior s) (hg : HasGradientAt g v x)
    (hlip : ∀ u ∈ s, ∀ w ∈ s, |g u - g w| ≤ β₁ * ‖u - w‖) :
    ‖v‖ ≤ β₁ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simpa only [norm_zero] using hβ₁
  · have hslope : Tendsto (fun t : ℝ ↦ (g (x + t • v) - g x) / t) (𝓝[>] (0 : ℝ))
        (𝓝 (‖v‖ ^ 2)) := by
      simpa only [real_inner_self_eq_norm_sq] using tendsto_slope_of_hasGradientAt hg v
    have hmem_s : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x + t • v ∈ s := by
      have hcont : ContinuousAt (fun t : ℝ ↦ x + t • v) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have hs_nhds : ∀ᶠ y in 𝓝 x, y ∈ s := mem_interior_iff_mem_nhds.1 hx
      exact hcont.eventually (by simpa only [zero_smul, add_zero] using hs_nhds)
    have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (g (x + t • v) - g x) / t ≤ β₁ * ‖v‖ := by
      filter_upwards [nhdsWithin_le_nhds hmem_s, self_mem_nhdsWithin] with t ht ht_pos
      have ht0 : (0 : ℝ) < t := ht_pos
      have hdiff := (le_abs_self _).trans (hlip (x + t • v) ht x (interior_subset hx))
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le] at hdiff
      rw [div_le_iff₀ ht0]; linarith
    have hsq : ‖v‖ ^ 2 ≤ β₁ * ‖v‖ := le_of_tendsto hslope hle_ev
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
    nlinarith

/-- **Local Lipschitz gradient bound** (`LipschitzOnWith` form): if `x ∈ interior s`, `g` has
gradient `v` at `x`, and `LipschitzOnWith K g s`, then `‖v‖ ≤ (K : ℝ)`. -/
theorem norm_le_of_hasGradientAt_of_lipschitzOnWith {s : Set H} {x v : H} {g : H → ℝ} {K : ℝ≥0}
    (hx : x ∈ interior s) (hg : HasGradientAt g v x) (hK : LipschitzOnWith K g s) :
    ‖v‖ ≤ (K : ℝ) :=
  norm_le_of_hasGradientAt_of_dist_le_on K.coe_nonneg hx hg fun u hu w hw ↦ by
    rw [← Real.norm_eq_abs]
    simpa only [dist_eq_norm] using hK.dist_le_mul u hu w hw

end SmoothAndLocalLip

/-! ### Engel / harmonic squared-norm inequalities -/

section HarmonicNorm

variable {E : Type*} [SeminormedAddCommGroup E]

/-- **Engel / harmonic squared-norm inequality**: for `a, b : E` and positive weights `0 < b₁`,
`0 < b₂`, `‖a + b‖ ^ 2 / (b₁ + b₂) ≤ ‖a‖ ^ 2 / b₁ + ‖b‖ ^ 2 / b₂`. -/
theorem norm_add_sq_div_add_le (a b : E) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    ‖a + b‖ ^ 2 / (b₁ + b₂) ≤ ‖a‖ ^ 2 / b₁ + ‖b‖ ^ 2 / b₂ := by
  have htri : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  refine (div_le_div_of_nonneg_right htri (by positivity)).trans ?_
  rw [div_add_div _ _ hb₁.ne' hb₂.ne', div_le_div_iff₀ (add_pos hb₁ hb₂) (mul_pos hb₁ hb₂)]
  nlinarith [sq_nonneg (b₂ * ‖a‖ - b₁ * ‖b‖)]

/-- **Finite-sum Engel / harmonic squared-norm inequality**: for any `t : Finset ι`, `v : ι → E`,
and positive weights `∀ j ∈ t, 0 < w j`,
`‖∑ j ∈ t, v j‖ ^ 2 / (∑ j ∈ t, w j) ≤ ∑ j ∈ t, ‖v j‖ ^ 2 / w j`. -/
theorem norm_sum_sq_div_sum_le {ι : Type*} (t : Finset ι) (v : ι → E) {w : ι → ℝ}
    (hw : ∀ j ∈ t, 0 < w j) :
    ‖∑ j ∈ t, v j‖ ^ 2 / (∑ j ∈ t, w j) ≤ ∑ j ∈ t, ‖v j‖ ^ 2 / w j := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simp
    · have hwi : 0 < w i := hw i (Finset.mem_insert_self i s)
      have hws : ∀ j ∈ s, 0 < w j := fun j hj ↦ hw j (Finset.mem_insert_of_mem hj)
      exact (norm_add_sq_div_add_le (v i) (∑ j ∈ s, v j) hwi (Finset.sum_pos hws hs_ne)).trans
        (add_le_add le_rfl (ih hws))

end HarmonicNorm

/-! ### Inverse barrier potentials and finite-sum barriers -/

section InverseBarrierDefs

variable {α : Type*}

/-- Inverse barrier potential `x ↦ -(g x)⁻¹` associated with a constraint `g : α → ℝ`. -/
@[expose] def invBarrier (g : α → ℝ) (x : α) : ℝ := -(g x)⁻¹

/-- Definitional unfolding of `TauCeti.invBarrier`. -/
theorem invBarrier_def (g : α → ℝ) (x : α) : invBarrier g x = -(g x)⁻¹ := rfl

/-- Division form of `invBarrier g x`. -/
theorem invBarrier_eq_neg_one_div (g : α → ℝ) (x : α) : invBarrier g x = -(1 / g x) := by
  rw [invBarrier_def, one_div]

/-- `invBarrier g x` is strictly positive if and only if `g x < 0`. -/
theorem invBarrier_pos_iff {g : α → ℝ} {x : α} : 0 < invBarrier g x ↔ g x < 0 := by
  rw [invBarrier_def, neg_pos, inv_lt_zero]

/-- Strict positivity of `invBarrier g x` whenever `g x < 0`. -/
theorem invBarrier_pos_of_neg {g : α → ℝ} {x : α} (hgx : g x < 0) : 0 < invBarrier g x :=
  invBarrier_pos_iff.2 hgx

/-- Nonnegativity of `invBarrier g x` whenever `g x < 0`. -/
theorem invBarrier_nonneg_of_neg {g : α → ℝ} {x : α} (hgx : g x < 0) : 0 ≤ invBarrier g x :=
  (invBarrier_pos_of_neg hgx).le

/-- `invBarrier` vanishes on the zero constraint function. -/
theorem invBarrier_zero_fun (x : α) : invBarrier (0 : α → ℝ) x = 0 := by
  simp [invBarrier_def]

/-- `invBarrier g x` vanishes whenever `g x = 0`. -/
theorem invBarrier_of_eq_zero {g : α → ℝ} {x : α} (hgx : g x = 0) : invBarrier g x = 0 := by
  simp [invBarrier_def, hgx]

/-- Formal inverse-barrier gradient `(g x ^ 2)⁻¹ • gradG x` associated with `g` and `gradG`. -/
@[expose] def invBarrierGrad {H : Type*} [SMul ℝ H] (g : H → ℝ) (gradG : H → H) (x : H) : H :=
  (g x ^ 2)⁻¹ • gradG x

/-- Definitional unfolding of `TauCeti.invBarrierGrad`. -/
theorem invBarrierGrad_def {H : Type*} [SMul ℝ H] (g : H → ℝ) (gradG : H → H) (x : H) :
    invBarrierGrad g gradG x = (g x ^ 2)⁻¹ • gradG x := rfl

/-- `invBarrierGrad` vanishes when the gradient field is identically zero. -/
@[simp, grind =] theorem invBarrierGrad_zero_grad {H : Type*} [Zero H] [SMulZeroClass ℝ H]
    (g : H → ℝ) (x : H) : invBarrierGrad g (0 : H → H) x = 0 := by
  simp [invBarrierGrad_def]

/-- `invBarrierGrad g gradG x` vanishes whenever `g x = 0`. -/
theorem invBarrierGrad_of_eq_zero {H : Type*} [Zero H] [SMulWithZero ℝ H] {g : H → ℝ}
    {gradG : H → H} {x : H} (hgx : g x = 0) : invBarrierGrad g gradG x = 0 := by
  simp [invBarrierGrad_def, hgx]

/-- `invBarrierGrad g gradG x` vanishes whenever `gradG x = 0`. -/
theorem invBarrierGrad_of_grad_eq_zero {H : Type*} [Zero H] [SMulZeroClass ℝ H] {g : H → ℝ}
    {gradG : H → H} {x : H} (hgrad : gradG x = 0) : invBarrierGrad g gradG x = 0 := by
  simp [invBarrierGrad_def, hgrad]

/-- Finite-sum inverse barrier `∑ j ∈ t, invBarrier (g j) x`. -/
@[expose] def sumInvBarrier {ι : Type*} (t : Finset ι) (g : ι → α → ℝ) (x : α) : ℝ :=
  ∑ j ∈ t, invBarrier (g j) x

/-- Definitional unfolding of `TauCeti.sumInvBarrier`. -/
theorem sumInvBarrier_def {ι : Type*} (t : Finset ι) (g : ι → α → ℝ) (x : α) :
    sumInvBarrier t g x = ∑ j ∈ t, invBarrier (g j) x := rfl

@[simp, grind =] theorem sumInvBarrier_empty {ι : Type*} (g : ι → α → ℝ) (x : α) :
    sumInvBarrier (∅ : Finset ι) g x = 0 := by simp [sumInvBarrier_def]

@[simp, grind =] theorem sumInvBarrier_singleton {ι : Type*} (i : ι) (g : ι → α → ℝ) (x : α) :
    sumInvBarrier {i} g x = invBarrier (g i) x := by simp [sumInvBarrier_def]

/-- Insertion formula for `TauCeti.sumInvBarrier`. -/
theorem sumInvBarrier_insert {ι : Type*} [DecidableEq ι] {i : ι} {t : Finset ι} (hi : i ∉ t)
    (g : ι → α → ℝ) (x : α) :
    sumInvBarrier (insert i t) g x = invBarrier (g i) x + sumInvBarrier t g x := by
  simp [sumInvBarrier_def, Finset.sum_insert hi]

/-- Nonnegativity of `sumInvBarrier t g x` when all constraints are strictly negative at `x`. -/
theorem sumInvBarrier_nonneg_of_neg {ι : Type*} {t : Finset ι} {g : ι → α → ℝ} {x : α}
    (hgx : ∀ j ∈ t, g j x < 0) : 0 ≤ sumInvBarrier t g x :=
  Finset.sum_nonneg fun j hj ↦ invBarrier_nonneg_of_neg (hgx j hj)

/-- Each strictly negative constraint's inverse barrier is bounded above by the finite sum. -/
theorem invBarrier_le_sumInvBarrier_of_neg {ι : Type*} {t : Finset ι} {g : ι → α → ℝ} {x : α}
    {j : ι} (hj : j ∈ t) (hgx : ∀ i ∈ t, g i x < 0) :
    invBarrier (g j) x ≤ sumInvBarrier t g x :=
  Finset.single_le_sum (fun i hi ↦ invBarrier_nonneg_of_neg (hgx i hi)) hj

/-- Formal gradient `∑ j ∈ t, invBarrierGrad (g j) (gradG j) x` of the finite-sum inverse
barrier. -/
@[expose] def sumInvBarrierGrad {ι H : Type*} [AddCommMonoid H] [SMul ℝ H] (t : Finset ι)
    (g : ι → H → ℝ) (gradG : ι → H → H) (x : H) : H :=
  ∑ j ∈ t, invBarrierGrad (g j) (gradG j) x

/-- Definitional unfolding of `TauCeti.sumInvBarrierGrad`. -/
theorem sumInvBarrierGrad_def {ι H : Type*} [AddCommMonoid H] [SMul ℝ H] (t : Finset ι)
    (g : ι → H → ℝ) (gradG : ι → H → H) (x : H) :
    sumInvBarrierGrad t g gradG x = ∑ j ∈ t, invBarrierGrad (g j) (gradG j) x := rfl

@[simp, grind =] theorem sumInvBarrierGrad_empty {ι H : Type*} [AddCommMonoid H] [SMul ℝ H]
    (g : ι → H → ℝ) (gradG : ι → H → H) (x : H) :
    sumInvBarrierGrad (∅ : Finset ι) g gradG x = 0 := by simp [sumInvBarrierGrad_def]

@[simp, grind =] theorem sumInvBarrierGrad_singleton {ι H : Type*} [AddCommMonoid H] [SMul ℝ H]
    (i : ι) (g : ι → H → ℝ) (gradG : ι → H → H) (x : H) :
    sumInvBarrierGrad {i} g gradG x = invBarrierGrad (g i) (gradG i) x := by
  simp [sumInvBarrierGrad_def]

/-- Insertion formula for `TauCeti.sumInvBarrierGrad`. -/
theorem sumInvBarrierGrad_insert {ι H : Type*} [DecidableEq ι] [AddCommMonoid H] [SMul ℝ H]
    {i : ι} {t : Finset ι} (hi : i ∉ t) (g : ι → H → ℝ) (gradG : ι → H → H) (x : H) :
    sumInvBarrierGrad (insert i t) g gradG x =
      invBarrierGrad (g i) (gradG i) x + sumInvBarrierGrad t g gradG x := by
  simp [sumInvBarrierGrad_def, Finset.sum_insert hi]

end InverseBarrierDefs

/-! ### Convexity, gradients, and sublevel Bregman co-coercivity of inverse barriers -/

section InverseBarrierCalculus

/-- **Convexity of `invBarrier g`** on any set `s` where `g` is convex and strictly negative. -/
theorem convexOn_invBarrier {E : Type*} [AddCommMonoid E] [Module ℝ E] {s : Set E} {g : E → ℝ}
    (hg : ConvexOn ℝ s g) (hneg : ∀ x ∈ s, g x < 0) : ConvexOn ℝ s (invBarrier g) := by
  refine ⟨hg.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set u := -g x; set v := -g y; set w := -g (a • x + b • y)
  have hu : 0 < u := neg_pos.2 (hneg x hx); have hv : 0 < v := neg_pos.2 (hneg y hy)
  have hcomb_pos : 0 < a * u + b * v := by
    by_cases ha0 : a = 0
    · simp [ha0, show b = 1 by linarith, hv]
    · have : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0); nlinarith
  have hconv : a * u + b * v ≤ w := by
    have hle := hg.2 hx hy ha hb hab; simp only [smul_eq_mul] at hle; dsimp only [u, v, w]; linarith
  have hinv_conv : (a * u + b * v)⁻¹ ≤ a * u⁻¹ + b * v⁻¹ := by
    have hnum : u * v ≤ (a * u + b * v) * (a * v + b * u) := by
      have hid : (a * u + b * v) * (a * v + b * u) - u * v =
          ((a + b) ^ 2 - 1) * u * v + a * b * (u - v) ^ 2 := by ring
      rw [hab] at hid; nlinarith [sq_nonneg (u - v), mul_nonneg ha hb]
    have hmul : (a * u + b * v)⁻¹ * (u * v * (a * u + b * v)) ≤
        (a * u⁻¹ + b * v⁻¹) * (u * v * (a * u + b * v)) := by
      rw [show (a * u + b * v)⁻¹ * (u * v * (a * u + b * v)) = u * v by field_simp [hcomb_pos.ne'],
        show (a * u⁻¹ + b * v⁻¹) * (u * v * (a * u + b * v)) =
          (a * u + b * v) * (a * v + b * u) by field_simp [hu.ne', hv.ne']]
      exact hnum
    exact le_of_mul_le_mul_right hmul (mul_pos (mul_pos hu hv) hcomb_pos)
  simpa only [invBarrier_def, smul_eq_mul, neg_inv, show -g x = u from rfl, show -g y = v from rfl,
    show -g (a • x + b • y) = w from rfl] using (inv_anti₀ hcomb_pos hconv).trans hinv_conv

/-- **Convexity of `sumInvBarrier t g`** on a convex set `s` where every `g j` (`j ∈ t`) is convex
and strictly negative. -/
theorem convexOn_sumInvBarrier {ι E : Type*} [AddCommMonoid E] [Module ℝ E] {s : Set E}
    (hs : Convex ℝ s) (t : Finset ι) {g : ι → E → ℝ}
    (hg : ∀ j ∈ t, ConvexOn ℝ s (g j)) (hneg : ∀ j ∈ t, ∀ x ∈ s, g j x < 0) :
    ConvexOn ℝ s (sumInvBarrier t g) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [show sumInvBarrier (∅ : Finset ι) g = fun _ ↦ (0 : ℝ) by ext x; simp]
    exact convexOn_const 0 hs
  | insert i s' hi ih =>
    rw [show sumInvBarrier (insert i s') g = fun x ↦ invBarrier (g i) x + sumInvBarrier s' g x by
      ext x; simp [sumInvBarrier_def, Finset.sum_insert hi]]
    exact (convexOn_invBarrier (hg i (Finset.mem_insert_self i s'))
        (hneg i (Finset.mem_insert_self i s'))).add
      (ih (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hneg j (Finset.mem_insert_of_mem hj)))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Gradient of `invBarrier g`**: if `HasGradientAt g v x` and `g x ≠ 0`, then
`HasGradientAt (invBarrier g) ((g x ^ 2)⁻¹ • v) x`. -/
theorem hasGradientAt_invBarrier {g : H → ℝ} {v x : H}
    (hg : HasGradientAt g v x) (hgx : g x ≠ 0) :
    HasGradientAt (invBarrier g) ((g x ^ 2)⁻¹ • v) x := by
  have houter : HasDerivAt (fun r : ℝ ↦ -r⁻¹) (g x ^ 2)⁻¹ (g x) := by
    simpa only [neg_neg] using (hasDerivAt_inv hgx).fun_neg
  have hcomp := houter.comp_hasFDerivAt x (hasFDerivAt_innerSL_of_hasGradientAt hg)
  rw [show (g x ^ 2)⁻¹ • innerSL ℝ v = innerSL ℝ ((g x ^ 2)⁻¹ • v) by ext w; simp] at hcomp
  exact hasGradientAt_of_hasFDerivAt_innerSL hcomp

/-- **Gradient of `sumInvBarrier t g`**: if each `g j` (`j ∈ t`) has gradient `gradG j x` and is
nonzero at `x`, then `HasGradientAt (sumInvBarrier t g) (sumInvBarrierGrad t g gradG x) x`. -/
theorem hasGradientAt_sumInvBarrier {ι : Type*} (t : Finset ι) {g : ι → H → ℝ}
    {gradG : ι → H → H} {x : H} (hg : ∀ j ∈ t, HasGradientAt (g j) (gradG j x) x)
    (hgx : ∀ j ∈ t, g j x ≠ 0) :
    HasGradientAt (sumInvBarrier t g) (sumInvBarrierGrad t g gradG x) x := by
  have hsum : HasFDerivAt (fun z ↦ ∑ j ∈ t, invBarrier (g j) z)
      (∑ j ∈ t, innerSL ℝ (invBarrierGrad (g j) (gradG j) x)) x :=
    HasFDerivAt.fun_sum fun j hj ↦
      hasFDerivAt_innerSL_of_hasGradientAt (hasGradientAt_invBarrier (hg j hj) (hgx j hj))
  rw [show ∑ j ∈ t, innerSL ℝ (invBarrierGrad (g j) (gradG j) x) =
      innerSL ℝ (sumInvBarrierGrad t g gradG x) by ext w; simp [sumInvBarrierGrad_def]] at hsum
  exact hasGradientAt_of_hasFDerivAt_innerSL hsum

/-- **First-order Bregman nonnegativity of `invBarrier g`**: for `ConvexOn ℝ s g`,
`HasGradientAt g v x`, `x ∈ s`, `y ∈ s`, `g x < 0`, and `g y < 0`,
`0 ≤ invBarrier g y - invBarrier g x - ⟪(g x ^ 2)⁻¹ • v, y - x⟫_ℝ`. -/
theorem invBarrier_sub_sub_inner_nonneg {s : Set H} {g : H → ℝ} {v x y : H}
    (hg_conv : ConvexOn ℝ s g) (hg : HasGradientAt g v x) (hx : x ∈ s) (hy : y ∈ s)
    (hgx : g x < 0) (hgy : g y < 0) :
    0 ≤ invBarrier g y - invBarrier g x - ⟪(g x ^ 2)⁻¹ • v, y - x⟫_ℝ := by
  have htan : ⟪v, y - x⟫_ℝ ≤ g y - g x := by
    refine le_of_tendsto (tendsto_slope_of_hasGradientAt hg (y - x)) ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin] with
      t ht1 ht0
    have h0 : (0 : ℝ) < t := ht0; have h1 : t < 1 := ht1
    have hconv := hg_conv.2 hx hy (by linarith : 0 ≤ 1 - t) h0.le (by ring)
    rw [show (1 - t) • x + t • y = x + t • (y - x) by module, smul_eq_mul, smul_eq_mul] at hconv
    rw [div_le_iff₀ h0]; linarith
  rw [invBarrier_def, invBarrier_def, real_inner_smul_left]
  have hmul := mul_le_mul_of_nonneg_left htan (inv_nonneg.2 (sq_nonneg (g x)))
  have hid : -(g y)⁻¹ - -(g x)⁻¹ - (g x ^ 2)⁻¹ * (g y - g x) =
      (g x - g y) ^ 2 / (g x ^ 2 * (-g y)) := by field_simp [hgx.ne, hgy.ne]; ring
  have hpos : 0 ≤ (g x - g y) ^ 2 / (g x ^ 2 * (-g y)) :=
    div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (neg_pos.2 hgy).le)
  linarith

/-- **Sharp sublevel Bregman co-coercivity of `invBarrier g`**: under global convexity and
`β`-smoothness of `g` (`0 < β`), strict negativity `g x < 0`, `g y < 0`, sublevel bounds
`invBarrier g x ≤ M`, `invBarrier g y ≤ M`, and local gradient bound `‖gradG y‖ ≤ β₁`,
`‖invBarrierGrad g gradG y - invBarrierGrad g gradG x‖ ^ 2 / (4 * β₁ ^ 2 * M ^ 3 + 2 * β * M ^ 2)
  ≤ invBarrier g y - invBarrier g x - ⟪invBarrierGrad g gradG x, y - x⟫_ℝ`. -/
theorem invBarrier_bregman_ge_of_sublevel_sharp {β β₁ M : ℝ} {g : H → ℝ} {gradG : H → H}
    (hβ : 0 < β) (hg_conv : ConvexOn ℝ univ g) (hgrad : ∀ z, HasGradientAt g (gradG z) z)
    (hlip : ∀ u v, ‖gradG u - gradG v‖ ≤ β * ‖u - v‖)
    {x y : H} (hgx : g x < 0) (hgy : g y < 0)
    (hxM : invBarrier g x ≤ M) (hyM : invBarrier g y ≤ M) (hgrady : ‖gradG y‖ ≤ β₁) :
    ‖invBarrierGrad g gradG y - invBarrierGrad g gradG x‖ ^ 2 /
        (4 * β₁ ^ 2 * M ^ 3 + 2 * β * M ^ 2) ≤
      invBarrier g y - invBarrier g x - ⟪invBarrierGrad g gradG x, y - x⟫_ℝ := by
  set a := -g x; set b := -g y
  have ha : 0 < a := neg_pos.2 hgx; have hb : 0 < b := neg_pos.2 hgy
  have ha_inv : a⁻¹ ≤ M := by simpa [invBarrier_def, a] using hxM
  have hb_inv : b⁻¹ ≤ M := by simpa [invBarrier_def, b] using hyM
  have hM : 0 < M := (inv_pos.2 ha).trans_le ha_inv
  have hβ₁ : 0 ≤ β₁ := (norm_nonneg _).trans hgrady
  set Dg := g y - g x - ⟪gradG x, y - x⟫_ℝ
  have hDg : ‖gradG y - gradG x‖ ^ 2 / (2 * β) ≤ Dg :=
    norm_grad_sub_sq_div_two_mul_le_bregman hβ hg_conv hgrad hlip x y
  set A := (a - b) ^ 2 / (a ^ 2 * b); set B := ‖gradG y - gradG x‖ ^ 2 / (2 * β * a ^ 2)
  have hA_nonneg : 0 ≤ A := div_nonneg (sq_nonneg _) (mul_pos (sq_pos_of_pos ha) hb).le
  have hB_le : B ≤ Dg / a ^ 2 := by
    rw [show B = (‖gradG y - gradG x‖ ^ 2 / (2 * β)) / a ^ 2 by dsimp only [B]; rw [div_div]]
    exact div_le_div_of_nonneg_right hDg (sq_nonneg a)
  have hDphi_eq : invBarrier g y - invBarrier g x - ⟪invBarrierGrad g gradG x, y - x⟫_ℝ =
      A + Dg / a ^ 2 := by
    rw [invBarrier_def, invBarrier_def, invBarrierGrad_def, real_inner_smul_left]
    have hgx_eq : g x = -a := by simp [a]
    have hgy_eq : g y = -b := by simp [b]
    rw [show ⟪gradG x, y - x⟫_ℝ = a - b - Dg by dsimp only [Dg]; rw [hgx_eq, hgy_eq]; ring,
      hgx_eq, hgy_eq]
    dsimp only [A]; field_simp [ha.ne', hb.ne']; ring
  have hAB_le : A + B ≤ invBarrier g y - invBarrier g x - ⟪invBarrierGrad g gradG x, y - x⟫_ℝ := by
    rw [hDphi_eq]; linarith
  set u : H := ((b ^ 2)⁻¹ - (a ^ 2)⁻¹) • gradG y
  set w : H := (a ^ 2)⁻¹ • (gradG y - gradG x)
  have hsplit : invBarrierGrad g gradG y - invBarrierGrad g gradG x = u + w := by
    rw [invBarrierGrad_def, invBarrierGrad_def, show g x ^ 2 = a ^ 2 by simp [a],
      show g y ^ 2 = b ^ 2 by simp [b]]
    dsimp only [u, w]; rw [sub_smul, smul_sub]; abel
  have hu_sq : ‖u‖ ^ 2 ≤ 4 * β₁ ^ 2 * M ^ 3 * A := by
    have hnorm_u : ‖u‖ ^ 2 = ((b ^ 2)⁻¹ - (a ^ 2)⁻¹) ^ 2 * ‖gradG y‖ ^ 2 := by
      dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hfac : ((b ^ 2)⁻¹ - (a ^ 2)⁻¹) ^ 2 = ((a⁻¹ + b⁻¹) ^ 2 * b⁻¹) * A := by
      dsimp only [A]; field_simp [ha.ne', hb.ne']; ring
    have hcub : (a⁻¹ + b⁻¹) ^ 2 * b⁻¹ ≤ 4 * M ^ 3 := by
      have := mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith : a⁻¹ + b⁻¹ ≤ 2 * M) 2)
        hb_inv (inv_pos.2 hb).le (by positivity)
      linarith
    rw [hnorm_u, hfac]
    have := mul_le_mul (mul_le_mul_of_nonneg_right hcub hA_nonneg)
      (pow_le_pow_left₀ (norm_nonneg _) hgrady 2) (sq_nonneg _) (by positivity)
    linarith
  have hw_sq : ‖w‖ ^ 2 ≤ 2 * β * M ^ 2 * B := by
    have hnorm_w : ‖w‖ ^ 2 = (2 * β * a⁻¹ ^ 2) * B := by
      dsimp only [w, B]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg a)), mul_pow]
      field_simp [ha.ne', hβ.ne']
    rw [hnorm_w]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_pos.2 ha).le ha_inv 2) (by positivity))
      (div_nonneg (sq_nonneg _) (by positivity))
  rw [hsplit]
  rcases eq_or_lt_of_le hβ₁ with rfl | hβ₁_pos
  · have hgy0 : gradG y = 0 := norm_eq_zero.1 (le_antisymm hgrady (norm_nonneg _))
    rw [show u = 0 by simp [u, hgy0], zero_add,
      show 4 * (0 : ℝ) ^ 2 * M ^ 3 + 2 * β * M ^ 2 = 2 * β * M ^ 2 by ring,
      div_le_iff₀ (by positivity : 0 < 2 * β * M ^ 2)]
    have hmul := mul_le_mul_of_nonneg_left (show B ≤ invBarrier g y - invBarrier g x -
      ⟪invBarrierGrad g gradG x, y - x⟫_ℝ by linarith) (by positivity : 0 ≤ 2 * β * M ^ 2)
    linarith
  · have hc1 : 0 < 4 * β₁ ^ 2 * M ^ 3 := by positivity
    have hc2 : 0 < 2 * β * M ^ 2 := by positivity
    refine (norm_add_sq_div_add_le u w hc1 hc2).trans ?_
    have h1 : ‖u‖ ^ 2 / (4 * β₁ ^ 2 * M ^ 3) ≤ A := (div_le_iff₀ hc1).2 (by linarith)
    have h2 : ‖w‖ ^ 2 / (2 * β * M ^ 2) ≤ B := (div_le_iff₀ hc2).2 (by linarith)
    linarith

/-- **Sublevel Bregman co-coercivity of `invBarrier g`** with denominator
`8 * β₁ ^ 2 * M ^ 3 + 4 * β * M ^ 2`. -/
theorem invBarrier_bregman_ge_of_sublevel {β β₁ M : ℝ} {g : H → ℝ} {gradG : H → H}
    (hβ : 0 < β) (hg_conv : ConvexOn ℝ univ g) (hgrad : ∀ z, HasGradientAt g (gradG z) z)
    (hlip : ∀ u v, ‖gradG u - gradG v‖ ≤ β * ‖u - v‖)
    {x y : H} (hgx : g x < 0) (hgy : g y < 0)
    (hxM : invBarrier g x ≤ M) (hyM : invBarrier g y ≤ M) (hgrady : ‖gradG y‖ ≤ β₁) :
    ‖invBarrierGrad g gradG y - invBarrierGrad g gradG x‖ ^ 2 /
        (8 * β₁ ^ 2 * M ^ 3 + 4 * β * M ^ 2) ≤
      invBarrier g y - invBarrier g x - ⟪invBarrierGrad g gradG x, y - x⟫_ℝ := by
  have hM : 0 < M := (invBarrier_pos_of_neg hgx).trans_le hxM
  have hc_pos : 0 < 4 * β₁ ^ 2 * M ^ 3 + 2 * β * M ^ 2 := by positivity
  exact (div_le_div_of_nonneg_left (sq_nonneg _) hc_pos (by linarith)).trans
    (invBarrier_bregman_ge_of_sublevel_sharp hβ hg_conv hgrad hlip hgx hgy hxM hyM hgrady)

/-- **Sharp sublevel Bregman co-coercivity of `sumInvBarrier t g`** over any finite constraint
set `t`. -/
theorem sumInvBarrier_bregman_ge_of_sublevel_sharp {ι : Type*} (t : Finset ι) {β β₁ M : ℝ}
    {g : ι → H → ℝ} {gradG : ι → H → H} (hβ : 0 < β)
    (hg_conv : ∀ j ∈ t, ConvexOn ℝ univ (g j))
    (hgrad : ∀ j ∈ t, ∀ z, HasGradientAt (g j) (gradG j z) z)
    (hlip : ∀ j ∈ t, ∀ u v, ‖gradG j u - gradG j v‖ ≤ β * ‖u - v‖)
    {x y : H} (hgx : ∀ j ∈ t, g j x < 0) (hgy : ∀ j ∈ t, g j y < 0)
    (hxM : ∀ j ∈ t, invBarrier (g j) x ≤ M) (hyM : ∀ j ∈ t, invBarrier (g j) y ≤ M)
    (hgrady : ∀ j ∈ t, ‖gradG j y‖ ≤ β₁) :
    ‖sumInvBarrierGrad t g gradG y - sumInvBarrierGrad t g gradG x‖ ^ 2 /
        ((4 * β₁ ^ 2 * M ^ 3 + 2 * β * M ^ 2) * (t.card : ℝ)) ≤
      sumInvBarrier t g y - sumInvBarrier t g x - ⟪sumInvBarrierGrad t g gradG x, y - x⟫_ℝ := by
  rcases t.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
  · simp
  · have hM : 0 < M := (invBarrier_pos_of_neg (hgx j₀ hj₀)).trans_le (hxM j₀ hj₀)
    set C := 4 * β₁ ^ 2 * M ^ 3 + 2 * β * M ^ 2
    have hdiff : sumInvBarrierGrad t g gradG y - sumInvBarrierGrad t g gradG x =
        ∑ j ∈ t, (invBarrierGrad (g j) (gradG j) y - invBarrierGrad (g j) (gradG j) x) := by
      simp only [sumInvBarrierGrad_def, Finset.sum_sub_distrib]
    have hden : ∑ _j ∈ t, C = C * (t.card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have heng := norm_sum_sq_div_sum_le t
      (fun j ↦ invBarrierGrad (g j) (gradG j) y - invBarrierGrad (g j) (gradG j) x)
      (w := fun _ ↦ C) (fun _ _ ↦ by positivity)
    rw [← hdiff, hden] at heng
    refine heng.trans ((Finset.sum_le_sum fun j hj ↦
      invBarrier_bregman_ge_of_sublevel_sharp hβ (hg_conv j hj) (hgrad j hj) (hlip j hj)
        (hgx j hj) (hgy j hj) (hxM j hj) (hyM j hj) (hgrady j hj)).trans_eq ?_)
    simp only [sumInvBarrier_def, sumInvBarrierGrad_def, Finset.sum_sub_distrib, sum_inner]

/-- **Sublevel Bregman co-coercivity of `sumInvBarrier t g`** over any finite constraint set `t`. -/
theorem sumInvBarrier_bregman_ge_of_sublevel {ι : Type*} (t : Finset ι) {β β₁ M : ℝ}
    {g : ι → H → ℝ} {gradG : ι → H → H} (hβ : 0 < β)
    (hg_conv : ∀ j ∈ t, ConvexOn ℝ univ (g j))
    (hgrad : ∀ j ∈ t, ∀ z, HasGradientAt (g j) (gradG j z) z)
    (hlip : ∀ j ∈ t, ∀ u v, ‖gradG j u - gradG j v‖ ≤ β * ‖u - v‖)
    {x y : H} (hgx : ∀ j ∈ t, g j x < 0) (hgy : ∀ j ∈ t, g j y < 0)
    (hxM : ∀ j ∈ t, invBarrier (g j) x ≤ M) (hyM : ∀ j ∈ t, invBarrier (g j) y ≤ M)
    (hgrady : ∀ j ∈ t, ‖gradG j y‖ ≤ β₁) :
    ‖sumInvBarrierGrad t g gradG y - sumInvBarrierGrad t g gradG x‖ ^ 2 /
        ((8 * β₁ ^ 2 * M ^ 3 + 4 * β * M ^ 2) * (t.card : ℝ)) ≤
      sumInvBarrier t g y - sumInvBarrier t g x - ⟪sumInvBarrierGrad t g gradG x, y - x⟫_ℝ := by
  rcases t.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
  · simp
  · have hM : 0 < M := (invBarrier_pos_of_neg (hgx j₀ hj₀)).trans_le (hxM j₀ hj₀)
    have hcard : (0 : ℝ) < (t.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 ⟨j₀, hj₀⟩)
    have hc_pos : 0 < (4 * β₁ ^ 2 * M ^ 3 + 2 * β * M ^ 2) * (t.card : ℝ) := by positivity
    have hc_le : (4 * β₁ ^ 2 * M ^ 3 + 2 * β * M ^ 2) * (t.card : ℝ) ≤
        (8 * β₁ ^ 2 * M ^ 3 + 4 * β * M ^ 2) * (t.card : ℝ) := by
      have h0 : 0 < 4 * β₁ ^ 2 * M ^ 3 + 2 * β * M ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_right (by linarith) hcard.le
    exact (div_le_div_of_nonneg_left (sq_nonneg _) hc_pos hc_le).trans
      (sumInvBarrier_bregman_ge_of_sublevel_sharp t hβ hg_conv hgrad hlip
        hgx hgy hxM hyM hgrady)

end InverseBarrierCalculus

/-! ### First-order descent recurrences and Davis running-minimum `o(1/k)` rate -/

section DescentRecurrences

private lemma sum_range_le_div_of_succ_sub_le_neg_mul {f a : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hf : ∀ k, 0 ≤ f k) (hstep : ∀ k, f (k + 1) - f k ≤ -c * a k) (n : ℕ) :
    ∑ k ∈ Finset.range n, a k ≤ f 0 / c := by
  have htel : c * ∑ k ∈ Finset.range n, a k ≤ f 0 - f n := by
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add]; linarith [hstep k]
  rw [le_div_iff₀ hc]; linarith [hf n]

/-- **Telescoping summability**: if `0 < c`, `0 ≤ f k`, `0 ≤ a k`, and
`f (k + 1) - f k ≤ -c * a k` for all `k`, then `Summable a`. -/
theorem summable_of_succ_sub_le_neg_mul {f a : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hf : ∀ k, 0 ≤ f k) (ha : ∀ k, 0 ≤ a k)
    (hstep : ∀ k, f (k + 1) - f k ≤ -c * a k) : Summable a :=
  summable_of_sum_range_le ha (sum_range_le_div_of_succ_sub_le_neg_mul hc hf hstep)

/-- **Telescoping series bound**: under the hypotheses of `summable_of_succ_sub_le_neg_mul`,
`∑' k, a k ≤ f 0 / c`. -/
theorem tsum_le_div_of_succ_sub_le_neg_mul {f a : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hf : ∀ k, 0 ≤ f k) (ha : ∀ k, 0 ≤ a k)
    (hstep : ∀ k, f (k + 1) - f k ≤ -c * a k) :
    ∑' k, a k ≤ f 0 / c :=
  (summable_of_succ_sub_le_neg_mul hc hf ha hstep).tsum_le_of_sum_range_le
    (sum_range_le_div_of_succ_sub_le_neg_mul hc hf hstep)

/-- **Telescoping decay to zero**: under the hypotheses of `summable_of_succ_sub_le_neg_mul`,
`a k → 0` as `k → ∞`. -/
theorem tendsto_zero_of_succ_sub_le_neg_mul {f a : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hf : ∀ k, 0 ≤ f k) (ha : ∀ k, 0 ≤ a k)
    (hstep : ∀ k, f (k + 1) - f k ≤ -c * a k) :
    Tendsto a atTop (𝓝 0) :=
  (summable_of_succ_sub_le_neg_mul hc hf ha hstep).tendsto_atTop_zero

/-- **Nesterov `O(1/k)` quadratic recurrence**: if `0 ≤ c`, `0 ≤ h k`, and
`h (k + 1) ≤ h k - c * h k ^ 2` for all `k`, then `h k ≤ h 0 / (1 + c * h 0 * k)`. -/
theorem le_div_one_add_mul_of_succ_le_sub_mul_sq {h : ℕ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hnn : ∀ k, 0 ≤ h k) (hstep : ∀ k, h (k + 1) ≤ h k - c * h k ^ 2) (k : ℕ) :
    h k ≤ h 0 / (1 + c * h 0 * (k : ℝ)) := by
  have h0 := hnn 0
  have hmul : ∀ n, h n * (1 + c * h 0 * (n : ℝ)) ≤ h 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      have hm := hnn m; have hm1 := hnn (m + 1); have hs := hstep m
      set D := 1 + c * h 0 * (m : ℝ)
      have hD : 0 < D := by positivity
      have hcast : 1 + c * h 0 * ((m + 1 : ℕ) : ℝ) = D + c * h 0 := by push_cast; ring
      rw [hcast]
      rcases eq_or_lt_of_le hm with hzero | hpos
      · have : h (m + 1) = 0 := le_antisymm (by rw [← hzero] at hs; linarith) hm1
        rw [this, zero_mul]; exact h0
      · have h1cx : 0 ≤ 1 - c * h m := by nlinarith
        have hstep_mul : h (m + 1) * (D + c * h 0) ≤ (h m - c * h m ^ 2) * (D + c * h 0) :=
          mul_le_mul_of_nonneg_right hs (by positivity)
        have hid : h 0 - (h m - c * h m ^ 2) * (D + c * h 0) =
            (h 0 - h m * D) * (1 - c * h m) + c ^ 2 * h 0 * h m ^ 2 := by ring
        nlinarith [mul_nonneg (sub_nonneg.2 ih) h1cx,
          mul_nonneg (mul_nonneg (sq_nonneg c) h0) (sq_nonneg (h m))]
  exact (le_div_iff₀ (by positivity : 0 < 1 + c * h 0 * (k : ℝ))).2 (hmul k)

/-- **Initial-value-free Nesterov `O(1/k)` bound**: if `0 < c`, `0 ≤ h k`,
`h (k + 1) ≤ h k - c * h k ^ 2` for all `k`, and `1 ≤ k`, then `h k ≤ 1 / (c * k)`. -/
theorem le_inv_mul_of_succ_le_sub_mul_sq {h : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hnn : ∀ k, 0 ≤ h k) (hstep : ∀ k, h (k + 1) ≤ h k - c * h k ^ 2)
    {k : ℕ} (hk : 1 ≤ k) :
    h k ≤ 1 / (c * (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have hbound := le_div_one_add_mul_of_succ_le_sub_mul_sq hc.le hnn hstep k
  rcases eq_or_lt_of_le (hnn 0) with h0 | h0_pos
  · rw [← h0, zero_div] at hbound; exact hbound.trans (by positivity)
  · refine hbound.trans ((div_le_div_of_nonneg_left h0_pos.le (by positivity)
      (by linarith : c * h 0 * (k : ℝ) ≤ 1 + c * h 0 * (k : ℝ))).trans_eq ?_)
    field_simp [h0_pos.ne', hc.ne', hk_pos.ne']

/-- **Geometric contraction recurrence**: if `q ≤ 1` and `h (k + 1) ≤ (1 - q) * h k` for all `k`,
then `h k ≤ (1 - q) ^ k * h 0`. -/
theorem le_one_sub_pow_mul_of_succ_le {h : ℕ → ℝ} {q : ℝ} (hq : q ≤ 1)
    (hstep : ∀ k, h (k + 1) ≤ (1 - q) * h k) (k : ℕ) :
    h k ≤ (1 - q) ^ k * h 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact (hstep k).trans (mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hq))

/-- **Logarithmic iteration threshold for geometric contraction**: for `0 < q ≤ 1`, `0 ≤ Δ`,
`0 < ε`, and `(1 / q) * Real.log (Δ / ε) ≤ k`, one has `(1 - q) ^ k * Δ ≤ ε`. -/
theorem one_sub_pow_mul_le_of_div_mul_log_le {q Δ ε : ℝ} {k : ℕ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hΔ : 0 ≤ Δ) (hε : 0 < ε)
    (hk : (1 / q) * Real.log (Δ / ε) ≤ (k : ℝ)) :
    (1 - q) ^ k * Δ ≤ ε := by
  rcases eq_or_lt_of_le hΔ with rfl | hΔ_pos
  · simpa only [mul_zero] using hε.le
  · have hpow : (1 - q) ^ k ≤ Real.exp (-(q * (k : ℝ))) := by
      have h1q_exp : 1 - q ≤ Real.exp (-q) := by
        simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-q)
      calc
        (1 - q) ^ k ≤ (Real.exp (-q)) ^ k := pow_le_pow_left₀ (sub_nonneg.2 hq1) h1q_exp k
        _ = Real.exp ((k : ℝ) * (-q)) := (Real.exp_nat_mul (-q) k).symm
        _ = Real.exp (-(q * (k : ℝ))) := by ring_nf
    have hlog : Real.log (Δ / ε) ≤ q * (k : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hk hq0.le
      have hsimp : q * ((1 / q) * Real.log (Δ / ε)) = Real.log (Δ / ε) := by field_simp [hq0.ne']
      linarith
    have hexp_le : Real.exp (-(q * (k : ℝ))) ≤ ε / Δ := by
      have hneg : -(q * (k : ℝ)) ≤ Real.log (ε / Δ) := by
        rw [Real.log_div hΔ_pos.ne' hε.ne'] at hlog
        rw [Real.log_div hε.ne' hΔ_pos.ne']; linarith
      exact (Real.exp_le_exp.2 hneg).trans_eq (Real.exp_log (div_pos hε hΔ_pos))
    exact (mul_le_mul_of_nonneg_right (hpow.trans hexp_le) hΔ_pos.le).trans_eq
      (div_mul_cancel₀ ε hΔ_pos.ne')

/-- Running minimum `min_{0 ≤ j ≤ k} a j` of a real sequence `a : ℕ → ℝ`. -/
@[expose] def runningMin (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one a

/-- Definitional unfolding of `TauCeti.runningMin`. -/
theorem runningMin_def (a : ℕ → ℝ) (k : ℕ) :
    runningMin a k = (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one a := rfl

@[simp, grind =] theorem runningMin_zero (a : ℕ → ℝ) : runningMin a 0 = a 0 := by
  simp [runningMin_def]

/-- The running minimum of a constant sequence equals that constant. -/
@[simp] theorem runningMin_const (c : ℝ) (k : ℕ) : runningMin (fun _ ↦ c) k = c := by
  simp [runningMin_def]

/-- Recurrence relation `runningMin a (k + 1) = min (runningMin a k) (a (k + 1))`. -/
theorem runningMin_succ (a : ℕ → ℝ) (k : ℕ) :
    runningMin a (k + 1) = min (runningMin a k) (a (k + 1)) := by
  rw [runningMin_def, runningMin_def]
  exact (Finset.inf'_congr _ Finset.range_add_one fun _ _ ↦ rfl).trans
    (by rw [Finset.inf'_insert Finset.nonempty_range_add_one, min_comm])

/-- `runningMin a k ≤ a j` for every `j ≤ k`. -/
theorem runningMin_le (a : ℕ → ℝ) {j k : ℕ} (hjk : j ≤ k) : runningMin a k ≤ a j :=
  Finset.inf'_le a (Finset.mem_range.2 (Nat.lt_succ_of_le hjk))

/-- `runningMin a k` is bounded above by the current term `a k`. -/
theorem runningMin_le_self (a : ℕ → ℝ) (k : ℕ) : runningMin a k ≤ a k :=
  runningMin_le a le_rfl

/-- Lower-bound characterization of `TauCeti.runningMin`. -/
theorem le_runningMin_iff {a : ℕ → ℝ} {k : ℕ} {c : ℝ} :
    c ≤ runningMin a k ↔ ∀ j ≤ k, c ≤ a j := by
  rw [runningMin_def, Finset.le_inf'_iff]
  exact ⟨fun h j hj ↦ h j (Finset.mem_range.2 (Nat.lt_succ_of_le hj)),
    fun h j hj ↦ h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))⟩

/-- Attainment of `runningMin a k` at some index `j ≤ k`. -/
theorem exists_le_runningMin_eq (a : ℕ → ℝ) (k : ℕ) : ∃ j ≤ k, runningMin a k = a j := by
  obtain ⟨j, hj_mem, hj_eq⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one a
  exact ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hj_mem), hj_eq⟩

/-- Nonnegativity of `runningMin a k` when `a` is everywhere nonnegative. -/
theorem runningMin_nonneg {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (k : ℕ) : 0 ≤ runningMin a k :=
  Finset.le_inf' Finset.nonempty_range_add_one a fun j _ ↦ ha j

/-- Monotonicity: `runningMin a` is antitone. -/
theorem runningMin_antitone (a : ℕ → ℝ) : Antitone (runningMin a) := fun _ _ h ↦
  Finset.inf'_mono a (Finset.range_mono (Nat.succ_le_succ h)) Finset.nonempty_range_add_one

/-- **Davis running-minimum lemma**: for any summable nonnegative sequence `a : ℕ → ℝ`,
`k * runningMin a k → 0` as `k → ∞`. -/
theorem tendsto_mul_runningMin_atTop_zero_of_summable {a : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hsum : Summable a) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * runningMin a k) atTop (𝓝 0) := by
  let S : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range n, a j
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ :=
    Metric.cauchySeq_iff.1 hsum.hasSum.tendsto_sum_nat.cauchySeq (ε / 2) (half_pos hε)
  refine ⟨2 * N, fun k hk ↦ ?_⟩
  set m := k / 2
  have hcard_le : (k : ℝ) ≤ 2 * ((k + 1 - m : ℕ) : ℝ) := by
    exact_mod_cast (by omega : k ≤ 2 * (k + 1 - m))
  have hsum_low : ((k + 1 - m : ℕ) : ℝ) * runningMin a k ≤ S (k + 1) - S m := by
    rw [← Finset.sum_Ico_eq_sub a (by omega : m ≤ k + 1),
      show ((k + 1 - m : ℕ) : ℝ) * runningMin a k = ∑ _j ∈ Finset.Ico m (k + 1), runningMin a k by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]]
    exact Finset.sum_le_sum fun j hj ↦ runningMin_le a (Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hj).2)
  have hdist : |S (k + 1) - S m| < ε / 2 := by
    simpa only [Real.dist_eq] using hN (k + 1) (by omega) m (by omega)
  have hnn : 0 ≤ runningMin a k := runningMin_nonneg ha k
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) * runningMin a k)]
  have h1 := mul_le_mul_of_nonneg_right hcard_le hnn
  linarith [le_abs_self (S (k + 1) - S m)]

/-- **Davis `o(1/k)` running-minimum rate** for any summable nonnegative sequence `a : ℕ → ℝ`. -/
theorem isLittleO_runningMin_one_div_of_summable {a : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hsum : Summable a) :
    (fun k : ℕ ↦ runningMin a k) =o[atTop] (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · simpa only [one_div, div_inv_eq_mul, mul_comm] using
      tendsto_mul_runningMin_atTop_zero_of_summable ha hsum
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk hdiv
    exfalso
    exact (one_div_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega)) : (0 : ℝ) < k)).ne' hdiv

/-- **Davis `o(1/k)` running-minimum rate** under a telescoping descent inequality
`f (k + 1) - f k ≤ -c * a k`. -/
theorem isLittleO_runningMin_one_div_of_succ_sub_le_neg_mul {f a : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hf : ∀ k, 0 ≤ f k) (ha : ∀ k, 0 ≤ a k)
    (hstep : ∀ k, f (k + 1) - f k ≤ -c * a k) :
    (fun k : ℕ ↦ runningMin a k) =o[atTop] (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) :=
  isLittleO_runningMin_one_div_of_summable ha (summable_of_succ_sub_le_neg_mul hc hf ha hstep)

end DescentRecurrences

/-! ### Convexity counterexample -/

section Counterexample

/-- **Sharpness counterexample**: `invBarrier` fails convexity when `g` changes sign
(`g = id` on `ℝ`). -/
theorem not_convexOn_invBarrier_id : ¬ ConvexOn ℝ univ (invBarrier (id : ℝ → ℝ)) := by
  intro hconv
  have h := hconv.2 (mem_univ (-1 : ℝ)) (mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  simp only [invBarrier_def, id_eq, smul_eq_mul] at h; norm_num at h

end Counterexample

end TauCeti
