/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Convex.FenchelRockafellar
public import PaperLib.Optimization.FirstOrder.VariableMetricProx

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Banach Strong Convexity Calculus and Subgradient Lower Bounds

Calculus of extended-real strong convexity (`TauCeti.IsStrongConvexEReal`) on general real normed
spaces: real-domain and epigraph convexity, preservation under continuous linear perturbations,
quadratic subgradient lower bounds along general bilinear pairings, subdifferential separation under
positive strong convexity, and strong monotonicity of the evaluation subdifferential.

## Main declarations

* `Convex.convexOn_toReal_of_isStrongConvexEReal`
* `Convex.convex_epigraph_of_isStrongConvexEReal`
* `Convex.isStrongConvexEReal_add_continuousLinearMap`
* `Convex.isStrongConvexEReal_sub_continuousLinearMap`
* `Convex.toReal_add_pairing_add_half_mul_norm_sq_le_of_mem_subdifferential`
* `Convex.eq_of_mem_subdifferential_of_isStrongConvexEReal_pairing`
* `Convex.norm_sub_le_of_mem_subdifferential_strongDualPairing`
-/

public section

noncomputable section

open Filter Metric Set Topology

namespace Convex

open TauCeti

/-! ### Extended-real strong convexity calculus and subgradient bounds on normed spaces -/

section NormedStrongConvexity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- When `0 ≤ μ`, an `IsStrongConvexEReal μ f` functional has convex real representative
`x ↦ (f x).toReal` on its effective domain `{x | f x ≠ ⊤}`. -/
theorem convexOn_toReal_of_isStrongConvexEReal {μ : ℝ} {f : X → EReal}
    (hf : IsStrongConvexEReal μ f) (hμ : 0 ≤ μ) :
    ConvexOn ℝ {x : X | f x ≠ ⊤} (fun x ↦ (f x).toReal) :=
  strongConvexOn_zero.1 ((isStrongConvexEReal_iff.1 hf).2.mono hμ)

/-- When `0 ≤ μ`, an `IsStrongConvexEReal μ f` functional has convex real epigraph. -/
theorem convex_epigraph_of_isStrongConvexEReal {μ : ℝ} {f : X → EReal}
    (hf : IsStrongConvexEReal μ f) (hμ : 0 ≤ μ) :
    _root_.Convex ℝ {p : X × ℝ | f p.1 ≤ p.2} := by
  have hbot : ∀ x, f x ≠ ⊥ := (isStrongConvexEReal_iff.1 hf).1
  have hconv := convexOn_toReal_of_isStrongConvexEReal hf hμ
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [mem_ofPred_eq] at hx₁ hx₂ ⊢
  have hx₁_top : f x₁ ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top r₁) hx₁
  have hx₂_top : f x₂ ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top r₂) hx₂
  have hx₁_real : (f x₁).toReal ≤ r₁ := by
    simpa only [EReal.toReal_coe] using EReal.toReal_le_toReal hx₁ (hbot x₁) (EReal.coe_ne_top r₁)
  have hx₂_real : (f x₂).toReal ≤ r₂ := by
    simpa only [EReal.toReal_coe] using EReal.toReal_le_toReal hx₂ (hbot x₂) (EReal.coe_ne_top r₂)
  have hdom := hconv.1 hx₁_top hx₂_top ha hb hab
  have hcomb := hconv.2 hx₁_top hx₂_top ha hb hab
  simp only [smul_eq_mul] at hcomb
  change f (a • x₁ + b • x₂) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
  rw [← EReal.coe_toReal hdom (hbot _), EReal.coe_le_coe_iff]
  nlinarith

/-- Adding a continuous linear functional `ℓ : X →L[ℝ] ℝ` preserves `IsStrongConvexEReal μ`. -/
theorem isStrongConvexEReal_add_continuousLinearMap {μ : ℝ} {f : X → EReal}
    (hf : IsStrongConvexEReal μ f) (ℓ : X →L[ℝ] ℝ) :
    IsStrongConvexEReal μ (fun x ↦ f x + (ℓ x : EReal)) := by
  rw [isStrongConvexEReal_iff] at hf ⊢
  have hbot : ∀ x, f x + (ℓ x : EReal) ≠ ⊥ := fun x ↦
    (EReal.add_ne_bot_iff).2 ⟨hf.1 x, EReal.coe_ne_bot _⟩
  have hdom : {x : X | f x + (ℓ x : EReal) ≠ ⊤} = {x : X | f x ≠ ⊤} := by
    ext x
    simp only [mem_ofPred_eq, ne_eq, EReal.add_eq_top_iff, EReal.coe_ne_top, EReal.coe_ne_bot,
      hf.1 x]
    tauto
  refine ⟨hbot, hdom ▸ ⟨hf.2.1, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  have hz_dom : f (a • x + b • y) ≠ ⊤ := hf.2.1 hx hy ha hb hab
  have htoReal (z : X) (hz : f z ≠ ⊤) :
      (f z + (ℓ z : EReal)).toReal = (f z).toReal + ℓ z := by
    conv_lhs => rw [← EReal.coe_toReal hz (hf.1 z), ← EReal.coe_add, EReal.toReal_coe]
  dsimp only
  rw [htoReal _ hz_dom, htoReal x hx, htoReal y hy, map_add, map_smul, map_smul]
  have hsc := hf.2.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hsc ⊢
  linarith

/-- Subtracting a continuous linear functional `ℓ : X →L[ℝ] ℝ` preserves
`IsStrongConvexEReal μ`. -/
theorem isStrongConvexEReal_sub_continuousLinearMap {μ : ℝ} {f : X → EReal}
    (hf : IsStrongConvexEReal μ f) (ℓ : X →L[ℝ] ℝ) :
    IsStrongConvexEReal μ (fun x ↦ f x - (ℓ x : EReal)) := by
  simpa only [sub_eq_add_neg, neg_apply, EReal.coe_neg] using
    isStrongConvexEReal_add_continuousLinearMap hf (-ℓ)

/-- **Subgradient quadratic lower bound on general real normed spaces** for any bilinear pairing
`B : X →ₗ[ℝ] F →ₗ[ℝ] ℝ` and any `μ : ℝ`: if `IsStrongConvexEReal μ f`,
`ξ ∈ subdifferential B f x`, and `f y ≠ ⊤`, then
`(f x).toReal + B (y - x) ξ + (μ / 2) * ‖y - x‖ ^ 2 ≤ (f y).toReal`. -/
theorem toReal_add_pairing_add_half_mul_norm_sq_le_of_mem_subdifferential
    {F : Type*} [AddCommMonoid F] [Module ℝ F] {B : X →ₗ[ℝ] F →ₗ[ℝ] ℝ}
    {μ : ℝ} {f : X → EReal} (hf : IsStrongConvexEReal μ f) {x y : X} {ξ : F}
    (hξ : ξ ∈ subdifferential B f x) (hy : f y ≠ ⊤) :
    (f x).toReal + B (y - x) ξ + (μ / 2) * ‖y - x‖ ^ 2 ≤ (f y).toReal := by
  have hx : f x ≠ ⊤ := ne_top_of_mem_subdifferential B hξ
  have hf_sc := (isStrongConvexEReal_iff.1 hf).2
  have hdiv : ∀ t ∈ Ioo (0 : ℝ) 1,
      B (y - x) ξ + (1 - t) * (μ / 2 * ‖y - x‖ ^ 2) ≤ (f y).toReal - (f x).toReal := by
    intro t ht
    have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2.le
    set z := (1 - t) • x + t • y
    have hz_dom : f z ≠ ⊤ := hf_sc.1 hx hy h1t ht.1.le (sub_add_cancel 1 t)
    have hsub := toReal_add_le_toReal_of_mem_subdifferential B hξ hz_dom
    have hzx : z - x = t • (y - x) := by simp only [z]; module
    rw [hzx, map_smul, LinearMap.smul_apply, smul_eq_mul] at hsub
    have hsc := hf_sc.2 hx hy h1t ht.1.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul, norm_sub_rev x y] at hsc
    have hmul : t * (B (y - x) ξ + (1 - t) * (μ / 2 * ‖y - x‖ ^ 2)) ≤
        t * ((f y).toReal - (f x).toReal) := by linarith
    exact le_of_mul_le_mul_left hmul ht.1
  have hlim : Tendsto (fun t : ℝ ↦ B (y - x) ξ + (1 - t) * (μ / 2 * ‖y - x‖ ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (B (y - x) ξ + (1 - 0) * (μ / 2 * ‖y - x‖ ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  have hbound := le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hdiv)
  linarith

/-- **Subdifferential separation under positive strong convexity** on a real normed space for any
bilinear pairing `B : X →ₗ[ℝ] F →ₗ[ℝ] ℝ`. -/
theorem eq_of_mem_subdifferential_of_isStrongConvexEReal_pairing
    {F : Type*} [AddCommMonoid F] [Module ℝ F] {B : X →ₗ[ℝ] F →ₗ[ℝ] ℝ}
    {μ : ℝ} {f : X → EReal} (hf : IsStrongConvexEReal μ f) (hμ : 0 < μ)
    {x₁ x₂ : X} {ξ : F} (h₁ : ξ ∈ subdifferential B f x₁) (h₂ : ξ ∈ subdifferential B f x₂) :
    x₁ = x₂ := by
  have h12 := toReal_add_pairing_add_half_mul_norm_sq_le_of_mem_subdifferential hf h₁
    (ne_top_of_mem_subdifferential B h₂)
  have h21 := toReal_add_pairing_add_half_mul_norm_sq_le_of_mem_subdifferential hf h₂
    (ne_top_of_mem_subdifferential B h₁)
  have hneg : B (x₁ - x₂) ξ = -B (x₂ - x₁) ξ := by
    rw [← neg_sub x₂ x₁, map_neg, LinearMap.neg_apply]
  rw [norm_sub_rev x₂ x₁] at h12
  rw [hneg] at h21
  have hsq : ‖x₁ - x₂‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))))

/-- **Strong monotonicity bound for subdifferentials** under the evaluation pairing
`strongDualPairing`: `μ * ‖x₁ - x₂‖ ≤ ‖ξ₁ - ξ₂‖` for any `μ : ℝ`. -/
theorem norm_sub_le_of_mem_subdifferential_strongDualPairing {μ : ℝ} {f : X → EReal}
    (hf : IsStrongConvexEReal μ f) {x₁ x₂ : X} {ξ₁ ξ₂ : StrongDual ℝ X}
    (h₁ : ξ₁ ∈ subdifferential strongDualPairing f x₁)
    (h₂ : ξ₂ ∈ subdifferential strongDualPairing f x₂) :
    μ * ‖x₁ - x₂‖ ≤ ‖ξ₁ - ξ₂‖ := by
  have h12 := toReal_add_pairing_add_half_mul_norm_sq_le_of_mem_subdifferential hf h₁
    (ne_top_of_mem_subdifferential strongDualPairing h₂)
  have h21 := toReal_add_pairing_add_half_mul_norm_sq_le_of_mem_subdifferential hf h₂
    (ne_top_of_mem_subdifferential strongDualPairing h₁)
  rw [strongDualPairing_apply, map_sub] at h12 h21
  rw [norm_sub_rev x₂ x₁] at h12
  have hpair : μ * ‖x₁ - x₂‖ ^ 2 ≤ (ξ₁ - ξ₂) (x₁ - x₂) := by
    rw [sub_apply, map_sub, map_sub]
    linarith
  have hnorm : (ξ₁ - ξ₂) (x₁ - x₂) ≤ ‖ξ₁ - ξ₂‖ * ‖x₁ - x₂‖ :=
    (le_abs_self _).trans ((ξ₁ - ξ₂).le_opNorm (x₁ - x₂))
  rcases eq_or_lt_of_le (norm_nonneg (x₁ - x₂)) with h0 | hpos
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · have hmul : μ * ‖x₁ - x₂‖ * ‖x₁ - x₂‖ ≤ ‖ξ₁ - ξ₂‖ * ‖x₁ - x₂‖ := by
      calc μ * ‖x₁ - x₂‖ * ‖x₁ - x₂‖ = μ * ‖x₁ - x₂‖ ^ 2 := by ring
        _ ≤ ‖ξ₁ - ξ₂‖ * ‖x₁ - x₂‖ := hpair.trans hnorm
    exact le_of_mul_le_mul_right hmul hpos

end NormedStrongConvexity

end Convex

end
