/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.BanachStrongConvexity
public import PaperLib.Optimization.FirstOrder.BregmanMirror.SubgradBregman

/-!
# Pairing-Indexed Bregman Divergences on Real Dual Pairs

Extended-real and real-valued Bregman divergences (`PaperLib.Optimization.pairingBregmanEReal`,
`PaperLib.Optimization.pairingBregman`) on bilinearly paired real vector spaces `(E, F, B)`,
including nonnegativity on exact subdifferentials, Fenchel conjugate identities, quadratic lower
bounds for strongly convex functionals on normed spaces, and exact identification with
`PaperLib.Optimization.subgradBregmanEReal` / `PaperLib.Optimization.subgradBregman` along the
inner product pairing.

## Main declarations

* `PaperLib.Optimization.pairingBregmanEReal`, `PaperLib.Optimization.pairingBregmanEReal_def`,
  `PaperLib.Optimization.pairingBregmanEReal_self_of_ne_top_ne_bot`,
  `PaperLib.Optimization.pairingBregmanEReal_nonneg_of_mem_subdifferential`
* `PaperLib.Optimization.pairingBregman`, `PaperLib.Optimization.pairingBregman_def`,
  `PaperLib.Optimization.pairingBregman_self`,
  `PaperLib.Optimization.pairingBregmanEReal_eq_coe_pairingBregman`,
  `PaperLib.Optimization.pairingBregman_nonneg_of_mem_subdifferential`,
  `PaperLib.Optimization.pairingBregman_eq_sub_add_fenchelConjugate_of_mem_subdifferential`
* `PaperLib.Optimization.half_mul_norm_sub_sq_le_pairingBregman_of_mem_subdifferential`
* `PaperLib.Optimization.pairingBregmanEReal_innerₗ`,
  `PaperLib.Optimization.pairingBregman_innerₗ`
-/

public section

noncomputable section

open Convex
open scoped RealInnerProductSpace

namespace PaperLib.Optimization

open TauCeti

/-! ### Pairing-indexed Bregman divergence on real dual pairs -/

section PairingBregman

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- Extended-real Bregman divergence `f xBar - f x - (B (xBar - x) ξ : EReal)` induced by `f` at
`x` along subgradient `ξ` with respect to the bilinear pairing `B`. -/
def pairingBregmanEReal (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) (ξ : F) (xBar x : E) : EReal :=
  f xBar - f x - (B (xBar - x) ξ : EReal)

/-- Defining formula for `PaperLib.Optimization.pairingBregmanEReal`. -/
theorem pairingBregmanEReal_def (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) (ξ : F) (xBar x : E) :
    pairingBregmanEReal B f ξ xBar x = f xBar - f x - (B (xBar - x) ξ : EReal) := (rfl)

/-- At a point where `f x` is finite, `pairingBregmanEReal B f ξ x x = 0`. -/
@[simp, grind =]
theorem pairingBregmanEReal_self_of_ne_top_ne_bot (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal}
    (ξ : F) {x : E} (htop : f x ≠ ⊤) (hbot : f x ≠ ⊥) :
    pairingBregmanEReal B f ξ x x = 0 := by
  rw [pairingBregmanEReal_def, sub_self, map_zero, LinearMap.zero_apply, EReal.coe_zero, sub_zero,
    ← EReal.coe_toReal htop hbot, ← EReal.coe_sub, sub_self, EReal.coe_zero]

/-- Whenever `ξ ∈ subdifferential B f x`, the extended-real Bregman divergence
`pairingBregmanEReal B f ξ xBar x` is nonnegative. -/
theorem pairingBregmanEReal_nonneg_of_mem_subdifferential {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {f : E → EReal}
    {ξ : F} {x : E} (hξ : ξ ∈ subdifferential B f x) (xBar : E) :
    0 ≤ pairingBregmanEReal B f ξ xBar x := by
  rw [pairingBregmanEReal_def]
  have hx_top : f x ≠ ⊤ := ne_top_of_mem_subdifferential B hξ
  have hx_bot : f x ≠ ⊥ := ne_bot_of_mem_subdifferential B hξ
  rcases eq_or_ne (f xBar) ⊤ with hxBar_top | hxBar_top
  · have hneg_bot : -f x ≠ ⊥ := by simp [hx_top]
    have htop_sub : (⊤ : EReal) - f x = ⊤ := by
      rw [sub_eq_add_neg, EReal.top_add_of_ne_bot hneg_bot]
    rw [hxBar_top, htop_sub, EReal.top_sub_coe]
    exact le_top
  · have hxBar_bot : f xBar ≠ ⊥ := apply_ne_bot_of_mem_subdifferential B hξ xBar
    have hsub := toReal_add_le_toReal_of_mem_subdifferential B hξ hxBar_top
    rw [← EReal.coe_toReal hxBar_top hxBar_bot, ← EReal.coe_toReal hx_top hx_bot,
      ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    linarith

/-- Real-valued Bregman divergence `(f xBar).toReal - (f x).toReal - B (xBar - x) ξ` induced by
`f` at `x` along `ξ` with respect to `B`. -/
def pairingBregman (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) (ξ : F) (xBar x : E) : ℝ :=
  (f xBar).toReal - (f x).toReal - B (xBar - x) ξ

/-- Defining formula for `PaperLib.Optimization.pairingBregman`. -/
theorem pairingBregman_def (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) (ξ : F) (xBar x : E) :
    pairingBregman B f ξ xBar x = (f xBar).toReal - (f x).toReal - B (xBar - x) ξ := (rfl)

/-- Self-vanishing of the real-valued Bregman divergence: `pairingBregman B f ξ x x = 0`. -/
@[simp, grind =]
theorem pairingBregman_self (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) (ξ : F) (x : E) :
    pairingBregman B f ξ x x = 0 := by
  simp [pairingBregman_def]

/-- Whenever both `f xBar` and `f x` are finite, `pairingBregmanEReal` coincides with the coercion
of `pairingBregman`. -/
theorem pairingBregmanEReal_eq_coe_pairingBregman (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal} (ξ : F)
    {xBar x : E} (hxBar_top : f xBar ≠ ⊤) (hxBar_bot : f xBar ≠ ⊥)
    (hx_top : f x ≠ ⊤) (hx_bot : f x ≠ ⊥) :
    pairingBregmanEReal B f ξ xBar x = (pairingBregman B f ξ xBar x : EReal) := by
  rw [pairingBregmanEReal_def, pairingBregman_def]
  conv_lhs =>
    rw [← EReal.coe_toReal hxBar_top hxBar_bot, ← EReal.coe_toReal hx_top hx_bot,
      ← EReal.coe_sub, ← EReal.coe_sub]

/-- Nonnegativity of `pairingBregman B f ξ xBar x` when `ξ ∈ subdifferential B f x` and
`f xBar ≠ ⊤`. -/
theorem pairingBregman_nonneg_of_mem_subdifferential {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {f : E → EReal}
    {ξ : F} {x : E} (hξ : ξ ∈ subdifferential B f x) {xBar : E} (hxBar : f xBar ≠ ⊤) :
    0 ≤ pairingBregman B f ξ xBar x := by
  rw [pairingBregman_def]
  linarith [toReal_add_le_toReal_of_mem_subdifferential B hξ hxBar]

/-- Conjugate-pairing identity for the Bregman divergence: when `ξ ∈ subdifferential B f x`,
`pairingBregman B f ξ xBar x = (f xBar).toReal + (f⋆ ξ).toReal - B xBar ξ`. -/
theorem pairingBregman_eq_sub_add_fenchelConjugate_of_mem_subdifferential
    {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {f : E → EReal} {ξ : F} {x xBar : E}
    (hξ : ξ ∈ subdifferential B f x) :
    pairingBregman B f ξ xBar x =
      (f xBar).toReal + (fenchelConjugate B f ξ).toReal - B xBar ξ := by
  have hfy := toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential B hξ
  rw [pairingBregman_def, map_sub, LinearMap.sub_apply]
  linarith

end PairingBregman

/-! ### Quadratic lower bound and inner-product bridge to `subgradBregman` -/

section Bridges

/-- **Quadratic Bregman lower bound** for extended-real strongly convex functionals on a real normed
space: `(μ / 2) * ‖x - xBar‖ ^ 2 ≤ pairingBregman B f ξ xBar x`. -/
theorem half_mul_norm_sub_sq_le_pairingBregman_of_mem_subdifferential
    {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [AddCommMonoid F] [Module ℝ F]
    {B : X →ₗ[ℝ] F →ₗ[ℝ] ℝ} {μ : ℝ} {f : X → EReal} (hf : IsStrongConvexEReal μ f)
    {x xBar : X} {ξ : F} (hξ : ξ ∈ subdifferential B f x) (hxBar : f xBar ≠ ⊤) :
    (μ / 2) * ‖x - xBar‖ ^ 2 ≤ pairingBregman B f ξ xBar x := by
  have hle := toReal_add_pairing_add_half_mul_norm_sq_le_of_mem_subdifferential hf hξ hxBar
  rw [pairingBregman_def, norm_sub_rev x xBar]
  linarith

/-- On a real inner product space, `pairingBregmanEReal (innerₗ H)` agrees with
`PaperLib.Optimization.subgradBregmanEReal`. -/
theorem pairingBregmanEReal_innerₗ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (ξ xBar x : H) :
    pairingBregmanEReal (innerₗ H) f ξ xBar x = subgradBregmanEReal f ξ xBar x := by
  rw [pairingBregmanEReal_def, subgradBregmanEReal_def, innerₗ_apply_apply, real_inner_comm]

/-- On a real inner product space, `pairingBregman (innerₗ H)` agrees with
`PaperLib.Optimization.subgradBregman`. -/
theorem pairingBregman_innerₗ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (ξ xBar x : H) :
    pairingBregman (innerₗ H) f ξ xBar x = subgradBregman f ξ xBar x := by
  rw [pairingBregman_def, subgradBregman_def, innerₗ_apply_apply, real_inner_comm]

end Bridges

end PaperLib.Optimization

end
