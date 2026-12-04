/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Nonconvex.WeaklyConvex

import PaperLib.Optimization.Minimax.ParametricEnvelope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.Strong

/-!
# Quasar-Convexity, Tilted Convexity, and Smooth Constrained Moreau Envelopes

First-order theory of `γ`-quasar convex and `(γ, γp)`-tilted convex functions on real inner
product spaces, together with regularity and global smoothness for the constrained Moreau envelope
`M_{λ f + ι_C}` of a domain-restricted `L`-smooth function in a real Hilbert space.

## Main declarations

* `Optimization.IsQuasarConvexOn`, `Optimization.isQuasarConvexOn_def`,
  `Optimization.isQuasarConvexOn_iff`, `Optimization.IsQuasarConvexOn.inner_sub_nonpos`,
  `Optimization.IsQuasarConvexOn.mono`, `Optimization.IsQuasarConvexOn.subset`,
  `Optimization.IsQuasarConvexOn.isMinOn_of_grad_eq_zero`,
  `Optimization.IsQuasarConvexOn.add_same_center`, `Optimization.isQuasarConvexOn_of_convexOn`:
  `γ`-quasar convexity (`γ ∈ (0, 1]`) on `C` around a minimizer `xStar ∈ C`.
* `Optimization.IsTiltedConvexOn`, `Optimization.isTiltedConvexOn_def`,
  `Optimization.isTiltedConvexOn_iff`, `Optimization.IsTiltedConvexOn.isQuasarConvexOn`:
  `(γ, γp)`-tilted convexity and reduction to `γ`-quasar convexity.
* `Optimization.constrainedProxObj`, `Optimization.constrainedMoreauEnv`,
  `Optimization.constrainedProx`:
  the constrained proximal subproblem `y ↦ f y + (1 / (2 * λ)) * ‖y - x‖ ^ 2`, constrained Moreau
  envelope, and constrained proximal operator.
* `Optimization.strongConvexOn_constrainedProxObj`,
  `Optimization.isLipschitzGradOn_constrainedProxObj`,
  `Optimization.existsUnique_isMinOn_constrainedProxObj`,
  `Optimization.inner_add_constrainedProx_grad_nonneg`,
  `Optimization.mul_norm_constrainedProx_sub_sq_le`,
  `Optimization.hasFDerivAt_constrainedMoreauEnv`,
  `Optimization.hasLipschitzGrad_constrainedMoreauEnv`,
  `Optimization.hasLipschitzGrad_two_mul_constrainedMoreauEnv`:
  strong convexity and smoothness of proximal subproblems, global differentiability, and
  `(1 / λ)`-smoothness (`2 * L`-smoothness at `λ = 1 / (2 * L)`) of the constrained Moreau envelope.
* `Optimization.isQuasarConvexOn_half_norm_sq`,
  `Optimization.not_isQuasarConvexOn_half_norm_sq_of_one_lt`,
  `Optimization.exists_not_quasar_ineq_half_norm_sq_of_two_lt`,
  `Optimization.quasarNonconvexWitness`, `Optimization.isQuasarConvexOn_quasarNonconvexWitness`,
  `Optimization.not_convexOn_quasarNonconvexWitness`: positive, negative, and nonconvex witnesses.
-/

@[expose] public section

noncomputable section

open Filter Set Topology TauCeti
open PaperLib.Optimization (IsLipschitzGradOn)
open scoped RealInnerProductSpace

namespace Optimization

/-! ### Quasar-convex and tilted-convex functions -/

section QuasarAndTilted

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {γ γ' γp : ℝ} {xStar : E} {f f₁ f₂ : E → ℝ} {g g₁ g₂ : E → E} {C C' : Set E}

/-- `γ`-quasar convexity of `f : E → ℝ` with gradient field `g : E → E` on `C : Set E` around
a minimizer `xStar ∈ C`: `γ ∈ (0, 1]`, `xStar ∈ C`, `IsMinOn f C xStar`,
`HasFDerivAt f (innerSL ℝ (g x)) x` on `C`, and `f x + (1 / γ) * ⟪g x, xStar - x⟫ ≤ f xStar` for
every `x ∈ C`. -/
def IsQuasarConvexOn (γ : ℝ) (xStar : E) (f : E → ℝ) (g : E → E) (C : Set E) : Prop :=
  γ ∈ Ioc (0 : ℝ) 1 ∧ xStar ∈ C ∧ IsMinOn f C xStar ∧
    (∀ x ∈ C, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
    ∀ x ∈ C, f x + (1 / γ) * ⟪g x, xStar - x⟫ ≤ f xStar

/-- Definitional unfolding of `Optimization.IsQuasarConvexOn`. -/
theorem isQuasarConvexOn_def (γ : ℝ) (xStar : E) (f : E → ℝ) (g : E → E) (C : Set E) :
    IsQuasarConvexOn γ xStar f g C =
      (γ ∈ Ioc (0 : ℝ) 1 ∧ xStar ∈ C ∧ IsMinOn f C xStar ∧
        (∀ x ∈ C, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x ∈ C, f x + (1 / γ) * ⟪g x, xStar - x⟫ ≤ f xStar) := rfl

/-- Characterization of `Optimization.IsQuasarConvexOn`. -/
@[simp, grind =]
theorem isQuasarConvexOn_iff :
    IsQuasarConvexOn γ xStar f g C ↔
      γ ∈ Ioc (0 : ℝ) 1 ∧ xStar ∈ C ∧ IsMinOn f C xStar ∧
        (∀ x ∈ C, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x ∈ C, f x + (1 / γ) * ⟪g x, xStar - x⟫ ≤ f xStar := Iff.rfl

namespace IsQuasarConvexOn

/-- The quasar-convexity parameter `γ` is strictly positive. -/
theorem gamma_pos (h : IsQuasarConvexOn γ xStar f g C) : 0 < γ := h.1.1

/-- The quasar-convexity parameter `γ` satisfies `γ ≤ 1`. -/
theorem gamma_le_one (h : IsQuasarConvexOn γ xStar f g C) : γ ≤ 1 := h.1.2

/-- The center `xStar` belongs to the domain `C`. -/
theorem mem (h : IsQuasarConvexOn γ xStar f g C) : xStar ∈ C := h.2.1

/-- The center `xStar` minimizes `f` on `C`. -/
theorem isMinOn (h : IsQuasarConvexOn γ xStar f g C) : IsMinOn f C xStar := h.2.2.1

/-- At every `x ∈ C`, `f` has Fréchet derivative `innerSL ℝ (g x)`. -/
theorem hasFDerivAt (h : IsQuasarConvexOn γ xStar f g C) {x : E} (hx : x ∈ C) :
    HasFDerivAt f (innerSL ℝ (g x)) x := h.2.2.2.1 x hx

/-- Fundamental quasar-convexity inequality `f x + (1 / γ) * ⟪g x, xStar - x⟫ ≤ f xStar`. -/
theorem ineq (h : IsQuasarConvexOn γ xStar f g C) {x : E} (hx : x ∈ C) :
    f x + (1 / γ) * ⟪g x, xStar - x⟫ ≤ f xStar := h.2.2.2.2 x hx

/-- At every `x ∈ C`, the directional inner product toward the center satisfies
`⟪g x, xStar - x⟫ ≤ 0`. -/
theorem inner_sub_nonpos (h : IsQuasarConvexOn γ xStar f g C) {x : E} (hx : x ∈ C) :
    ⟪g x, xStar - x⟫ ≤ 0 := by
  have hmin : f xStar ≤ f x := isMinOn_iff.1 h.isMinOn x hx
  have hq := h.ineq hx
  have hmul : (1 / γ) * ⟪g x, xStar - x⟫ ≤ 0 := by linarith
  exact nonpos_of_mul_nonpos_right hmul (div_pos one_pos h.gamma_pos)

/-- Monotonicity in the quasar parameter: `γ`-quasar convexity implies `γ'`-quasar convexity for
every `0 < γ' ≤ γ`. -/
theorem mono (h : IsQuasarConvexOn γ xStar f g C) (hγ' : 0 < γ') (hle : γ' ≤ γ) :
    IsQuasarConvexOn γ' xStar f g C := by
  refine ⟨⟨hγ', hle.trans h.gamma_le_one⟩, h.mem, h.isMinOn, h.2.2.2.1, fun x hx ↦ ?_⟩
  have hdiv : 1 / γ ≤ 1 / γ' := one_div_le_one_div_of_le hγ' hle
  have hnonpos := h.inner_sub_nonpos hx
  nlinarith [h.ineq hx]

/-- Restriction of `IsQuasarConvexOn` to a subset `C' ⊆ C` containing `xStar`. -/
theorem subset (h : IsQuasarConvexOn γ xStar f g C) (hsub : C' ⊆ C) (hxStar : xStar ∈ C') :
    IsQuasarConvexOn γ xStar f g C' :=
  ⟨h.1, hxStar, isMinOn_iff.2 fun y hy ↦ isMinOn_iff.1 h.isMinOn y (hsub hy),
    fun _ hx ↦ h.hasFDerivAt (hsub hx), fun _ hx ↦ h.ineq (hsub hx)⟩

/-- First-order global optimality: if `x ∈ C` has zero gradient `g x = 0`, then `x` minimizes
`f` on `C`. -/
theorem isMinOn_of_grad_eq_zero (h : IsQuasarConvexOn γ xStar f g C) {x : E} (hx : x ∈ C)
    (hgx : g x = 0) : IsMinOn f C x := by
  have hq := h.ineq hx
  rw [hgx, inner_zero_left, mul_zero, add_zero] at hq
  exact isMinOn_iff.2 fun y hy ↦ (isMinOn_iff.1 h.isMinOn y hy).trans' hq

/-- Additive closure with a shared center: adding two `γ`-quasar convex functions on `C` sharing
the same center `xStar` preserves `γ`-quasar convexity around `xStar`. -/
theorem add_same_center (h₁ : IsQuasarConvexOn γ xStar f₁ g₁ C)
    (h₂ : IsQuasarConvexOn γ xStar f₂ g₂ C) :
    IsQuasarConvexOn γ xStar (f₁ + f₂) (g₁ + g₂) C := by
  refine ⟨h₁.1, h₁.mem, isMinOn_iff.2 fun y hy ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [Pi.add_apply]
    exact add_le_add (isMinOn_iff.1 h₁.isMinOn y hy) (isMinOn_iff.1 h₂.isMinOn y hy)
  · simpa only [Pi.add_apply, map_add] using (h₁.hasFDerivAt hx).add (h₂.hasFDerivAt hx)
  · simp only [Pi.add_apply, inner_add_left]
    linarith [h₁.ineq hx, h₂.ineq hx]

end IsQuasarConvexOn

/-- Every differentiable convex function on `C` with minimizer `xStar ∈ C` is `1`-quasar convex
(star convex) on `C` with center `xStar`. -/
theorem isQuasarConvexOn_of_convexOn (hf : ConvexOn ℝ C f) {xStar : E} (hxStar : xStar ∈ C)
    (hmin : IsMinOn f C xStar) (hg : ∀ x ∈ C, HasFDerivAt f (innerSL ℝ (g x)) x) :
    IsQuasarConvexOn 1 xStar f g C := by
  refine ⟨⟨zero_lt_one, le_rfl⟩, hxStar, hmin, hg, fun x hx ↦ ?_⟩
  have hle := (strongConvexOn_zero.2 hf).add_add_le_of_hasFDerivWithinAt hx hxStar
    (hg x hx).hasFDerivWithinAt
  simpa using hle

/-- `(γ, γp)`-tilted convexity of `f : E → ℝ` with gradient field `g : E → E` on `C : Set E`. -/
def IsTiltedConvexOn (γ γp : ℝ) (f : E → ℝ) (g : E → E) (C : Set E) : Prop :=
  γ ∈ Ioc (0 : ℝ) 1 ∧ γp ∈ Ioc (0 : ℝ) 1 ∧ (∀ x ∈ C, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
    ∀ x ∈ C, ∀ y ∈ C,
      (⟪g x, y - x⟫ ≤ 0 → f x + (1 / γ) * ⟪g x, y - x⟫ ≤ f y) ∧
      (0 ≤ ⟪g x, y - x⟫ → f x + γp * ⟪g x, y - x⟫ ≤ f y)

/-- Definitional unfolding of `Optimization.IsTiltedConvexOn`. -/
theorem isTiltedConvexOn_def (γ γp : ℝ) (f : E → ℝ) (g : E → E) (C : Set E) :
    IsTiltedConvexOn γ γp f g C =
      (γ ∈ Ioc (0 : ℝ) 1 ∧ γp ∈ Ioc (0 : ℝ) 1 ∧ (∀ x ∈ C, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x ∈ C, ∀ y ∈ C,
          (⟪g x, y - x⟫ ≤ 0 → f x + (1 / γ) * ⟪g x, y - x⟫ ≤ f y) ∧
          (0 ≤ ⟪g x, y - x⟫ → f x + γp * ⟪g x, y - x⟫ ≤ f y)) := rfl

/-- Characterization of `Optimization.IsTiltedConvexOn`. -/
@[simp, grind =]
theorem isTiltedConvexOn_iff :
    IsTiltedConvexOn γ γp f g C ↔
      γ ∈ Ioc (0 : ℝ) 1 ∧ γp ∈ Ioc (0 : ℝ) 1 ∧ (∀ x ∈ C, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x ∈ C, ∀ y ∈ C,
          (⟪g x, y - x⟫ ≤ 0 → f x + (1 / γ) * ⟪g x, y - x⟫ ≤ f y) ∧
          (0 ≤ ⟪g x, y - x⟫ → f x + γp * ⟪g x, y - x⟫ ≤ f y) := Iff.rfl

/-- Every `(γ, γp)`-tilted convex function on `C` with minimizer `xStar ∈ C` is `γ`-quasar convex
on `C` with center `xStar`. -/
theorem IsTiltedConvexOn.isQuasarConvexOn (h : IsTiltedConvexOn γ γp f g C) {xStar : E}
    (hxStar : xStar ∈ C) (hmin : IsMinOn f C xStar) :
    IsQuasarConvexOn γ xStar f g C := by
  refine ⟨h.1, hxStar, hmin, h.2.2.1, fun x hx ↦ ?_⟩
  rcases le_total ⟪g x, xStar - x⟫ 0 with hin | hin
  · exact (h.2.2.2 x hx xStar hxStar).1 hin
  · have h2 := (h.2.2.2 x hx xStar hxStar).2 hin
    have hf : f xStar ≤ f x := isMinOn_iff.1 hmin x hx
    have hmul : γp * ⟪g x, xStar - x⟫ ≤ 0 := by linarith
    have h0 : ⟪g x, xStar - x⟫ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hmul h.2.1.1) hin
    rw [h0, mul_zero, add_zero]
    rw [h0, mul_zero, add_zero] at h2
    exact h2

end QuasarAndTilted

/-! ### Smooth constrained Moreau envelope and proximal operator -/

section ConstrainedMoreauDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- Constrained proximal objective `y ↦ f y + (1 / (2 * lam)) * ‖y - x‖ ^ 2`. -/
def constrainedProxObj (f : E → ℝ) (lam : ℝ) (x y : E) : ℝ :=
  f y + (1 / (2 * lam)) * ‖y - x‖ ^ 2

/-- Definitional unfolding of `Optimization.constrainedProxObj`. -/
theorem constrainedProxObj_def (f : E → ℝ) (lam : ℝ) (x y : E) :
    constrainedProxObj f lam x y = f y + (1 / (2 * lam)) * ‖y - x‖ ^ 2 := rfl

/-- Evaluating `constrainedProxObj` at the anchor `x` yields `f x`. -/
@[simp, grind =]
theorem constrainedProxObj_self (f : E → ℝ) (lam : ℝ) (x : E) :
    constrainedProxObj f lam x x = f x := by
  simp [constrainedProxObj_def]

/-- Constrained Moreau envelope `M_{lam f + ι_C}(x) = sInf ((constrainedProxObj f lam x) '' C)`.
-/
def constrainedMoreauEnv (C : Set E) (lam : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  sInf (constrainedProxObj f lam x '' C)

/-- Definitional unfolding of `Optimization.constrainedMoreauEnv`. -/
theorem constrainedMoreauEnv_def (C : Set E) (lam : ℝ) (f : E → ℝ) (x : E) :
    constrainedMoreauEnv C lam f x = sInf (constrainedProxObj f lam x '' C) := rfl

/-- Constrained proximal operator selecting a minimizer of `constrainedProxObj f lam x` on `C`
(defaulting to `x` if none exists). -/
def constrainedProx (C : Set E) (lam : ℝ) (f : E → ℝ) (x : E) : E :=
  @dite E (∃ p ∈ C, IsMinOn (constrainedProxObj f lam x) C p) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ x)

/-- Definitional unfolding of `Optimization.constrainedProx`. -/
theorem constrainedProx_def (C : Set E) (lam : ℝ) (f : E → ℝ) (x : E) :
    constrainedProx C lam f x =
      @dite E (∃ p ∈ C, IsMinOn (constrainedProxObj f lam x) C p) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ x) := rfl

/-- Whenever `constrainedProxObj f lam x` admits a minimizer on `C`, `constrainedProx C lam f x`
belongs to `C`, minimizes `constrainedProxObj f lam x` on `C`, and computes
`constrainedMoreauEnv C lam f x`. -/
theorem constrainedProx_spec {C : Set E} {lam : ℝ} {f : E → ℝ} {x : E}
    (hex : ∃ p ∈ C, IsMinOn (constrainedProxObj f lam x) C p) :
    constrainedProx C lam f x ∈ C ∧
      IsMinOn (constrainedProxObj f lam x) C (constrainedProx C lam f x) ∧
      constrainedMoreauEnv C lam f x =
        constrainedProxObj f lam x (constrainedProx C lam f x) := by
  rw [constrainedProx_def, dite_eq_left hex]
  obtain ⟨hpC, hpmin⟩ := hex.choose_spec
  refine ⟨hpC, hpmin, ?_⟩
  rw [constrainedMoreauEnv_def]
  exact IsLeast.csInf_eq ⟨mem_image_of_mem _ hpC, by
    rintro _ ⟨y, hy, rfl⟩; exact isMinOn_iff.1 hpmin y hy⟩

end ConstrainedMoreauDefs

section ConstrainedMoreauCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {C : Set H} {f : H → ℝ} {g : H → H} {L lam : ℝ}

private lemma hasFDerivAt_half_div_norm_sub_sq {x y : H} (hlam : lam ≠ 0) :
    HasFDerivAt (fun z : H ↦ (1 / (2 * lam)) * ‖z - x‖ ^ 2)
      (innerSL ℝ ((1 / lam) • (y - x))) y := by
  have hsub : HasFDerivAt (fun z : H ↦ z - x) (ContinuousLinearMap.id ℝ H) y :=
    (hasFDerivAt_id y).sub_const x
  have hsq := (hasStrictFDerivAt_norm_sq (y - x)).hasFDerivAt.comp y hsub
  have hcm := hsq.const_mul (1 / (2 * lam))
  refine hcm.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, nsmul_eq_mul, innerSL_apply_apply, real_inner_smul_left]
  norm_cast
  field_simp

/-- **Strong convexity of the constrained proximal subproblem:** if `f` is `L`-smooth on convex `C`
and `0 < lam`, then `constrainedProxObj f lam x` is `(1 / lam - L)`-strongly convex on `C`. -/
theorem strongConvexOn_constrainedProxObj (hsm : IsLipschitzGradOn L f g C) (hC : Convex ℝ C)
    (hlam : 0 < lam) (x : H) :
    StrongConvexOn C (1 / lam - L) (constrainedProxObj f lam x) := by
  have hsc := (hsm.isWeaklyConvexOn hC).strongConvexOn_add_mul_norm_sub_sq (μ := 1 / (2 * lam)) x
  rwa [show 2 * (1 / (2 * lam)) - L = 1 / lam - L by field_simp] at hsc

/-- **Smoothness of the constrained proximal subproblem:** if `f` is `L`-smooth on `C` and
`0 < lam`, then `constrainedProxObj f lam x` is `(L + 1 / lam)`-smooth on `C` with gradient
`y ↦ g y + (1 / lam) • (y - x)`. -/
theorem isLipschitzGradOn_constrainedProxObj (hsm : IsLipschitzGradOn L f g C) (hlam : 0 < lam)
    (x : H) :
    IsLipschitzGradOn (L + 1 / lam) (constrainedProxObj f lam x)
      (fun y ↦ g y + (1 / lam) • (y - x)) C := by
  have hquad : IsLipschitzGradOn (1 / lam) (fun y : H ↦ (1 / (2 * lam)) * ‖y - x‖ ^ 2)
      (fun y : H ↦ (1 / lam) • (y - x)) C := by
    refine PaperLib.Optimization.isLipschitzGradOn_iff.2
      ⟨div_nonneg zero_le_one hlam.le, fun y _ ↦ hasFDerivAt_half_div_norm_sub_sq hlam.ne',
      fun y _ z _ ↦ ?_⟩
    rw [← smul_sub, show (y - x) - (z - x) = y - z by abel, norm_smul,
      Real.norm_of_nonneg (div_nonneg zero_le_one hlam.le)]
  exact hsm.add hquad

/-- Existence and uniqueness of the constrained proximal point on nonempty closed convex `C` in a
Hilbert space when `0 < lam` and `lam * L < 1`. -/
theorem existsUnique_isMinOn_constrainedProxObj [CompleteSpace H] (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hsm : IsLipschitzGradOn L f g C)
    (hlam : 0 < lam) (hlamL : lam * L < 1) (x : H) :
    ∃! p : H, p ∈ C ∧ IsMinOn (constrainedProxObj f lam x) C p := by
  have hm : 0 < 1 / lam - L := sub_pos.2 ((lt_div_iff₀ hlam).2 (by linarith))
  have hsc := strongConvexOn_constrainedProxObj hsm hC_conv hlam x
  have hcont : ContinuousOn (constrainedProxObj f lam x) C :=
    (isLipschitzGradOn_constrainedProxObj hsm hlam x).continuousOn
  exact PaperLib.Optimization.existsUnique_isMinOn_of_strongConvexOn_closed hC_closed hC_ne hm hsc
    hcont.lowerSemicontinuousOn

/-- Membership of `constrainedProx C lam f x` in `C` under Hilbert proximal hypotheses. -/
theorem constrainedProx_mem [CompleteSpace H] (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hsm : IsLipschitzGradOn L f g C) (hlam : 0 < lam)
    (hlamL : lam * L < 1) (x : H) :
    constrainedProx C lam f x ∈ C := by
  obtain ⟨p, hp, _⟩ := existsUnique_isMinOn_constrainedProxObj hC_ne hC_closed hC_conv hsm
    hlam hlamL x
  exact (constrainedProx_spec ⟨p, hp⟩).1

/-- Constrained minimality of `constrainedProx C lam f x` under Hilbert proximal hypotheses. -/
theorem isMinOn_constrainedProx [CompleteSpace H] (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hsm : IsLipschitzGradOn L f g C) (hlam : 0 < lam)
    (hlamL : lam * L < 1) (x : H) :
    IsMinOn (constrainedProxObj f lam x) C (constrainedProx C lam f x) := by
  obtain ⟨p, hp, _⟩ := existsUnique_isMinOn_constrainedProxObj hC_ne hC_closed hC_conv hsm
    hlam hlamL x
  exact (constrainedProx_spec ⟨p, hp⟩).2.1

/-- Evaluation formula `constrainedMoreauEnv C lam f x = constrainedProxObj f lam x (prox x)`. -/
theorem constrainedMoreauEnv_eq_constrainedProxObj [CompleteSpace H] (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hsm : IsLipschitzGradOn L f g C)
    (hlam : 0 < lam) (hlamL : lam * L < 1) (x : H) :
    constrainedMoreauEnv C lam f x =
      constrainedProxObj f lam x (constrainedProx C lam f x) := by
  obtain ⟨p, hp, _⟩ := existsUnique_isMinOn_constrainedProxObj hC_ne hC_closed hC_conv hsm
    hlam hlamL x
  exact (constrainedProx_spec ⟨p, hp⟩).2.2

/-- Upper bound `constrainedMoreauEnv C lam f x ≤ constrainedProxObj f lam x y` for `y ∈ C`. -/
theorem constrainedMoreauEnv_le [CompleteSpace H] (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hsm : IsLipschitzGradOn L f g C) (hlam : 0 < lam)
    (hlamL : lam * L < 1) (x : H) {y : H} (hy : y ∈ C) :
    constrainedMoreauEnv C lam f x ≤ constrainedProxObj f lam x y := by
  rw [constrainedMoreauEnv_eq_constrainedProxObj hC_ne hC_closed hC_conv hsm hlam hlamL x]
  exact isMinOn_iff.1 (isMinOn_constrainedProx hC_ne hC_closed hC_conv hsm hlam hlamL x) y hy

/-- Uniqueness characterization of `constrainedProx C lam f x`. -/
theorem eq_constrainedProx_of_isMinOn [CompleteSpace H] (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hsm : IsLipschitzGradOn L f g C) (hlam : 0 < lam)
    (hlamL : lam * L < 1) {x p : H} (hp : p ∈ C)
    (hpmin : IsMinOn (constrainedProxObj f lam x) C p) :
    p = constrainedProx C lam f x := by
  obtain ⟨_, ⟨_, hqmin⟩, huniq⟩ := existsUnique_isMinOn_constrainedProxObj ⟨p, hp⟩ hC_closed
    hC_conv hsm hlam hlamL x
  exact (huniq p ⟨hp, hpmin⟩).trans (huniq (constrainedProx C lam f x)
    ⟨constrainedProx_mem ⟨p, hp⟩ hC_closed hC_conv hsm hlam hlamL x,
      isMinOn_constrainedProx ⟨p, hp⟩ hC_closed hC_conv hsm hlam hlamL x⟩).symm

/-- First-order variational optimality at `p = constrainedProx C lam f x`:
`0 ≤ ⟪g p + (1 / lam) • (p - x), y - p⟫` for every `y ∈ C`. -/
theorem inner_add_constrainedProx_grad_nonneg [CompleteSpace H] (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hsm : IsLipschitzGradOn L f g C)
    (hlam : 0 < lam) (hlamL : lam * L < 1) (x : H) {y : H} (hy : y ∈ C) :
    let p := constrainedProx C lam f x
    0 ≤ ⟪g p + (1 / lam) • (p - x), y - p⟫ := by
  intro p
  have hpC : p ∈ C := constrainedProx_mem hC_ne hC_closed hC_conv hsm hlam hlamL x
  have hpmin := isMinOn_constrainedProx hC_ne hC_closed hC_conv hsm hlam hlamL x
  have hFsm := isLipschitzGradOn_constrainedProxObj hsm hlam x
  let gradP : H := g p + (1 / lam) • (p - x)
  by_contra! hneg
  have hLF_nn : 0 ≤ (L + 1 / lam) / 2 * ‖y - p‖ ^ 2 := by
    have := hFsm.nonneg; positivity
  obtain ⟨t, ht0, ht1⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      ⟪gradP, y - p⟫ + ((L + 1 / lam) / 2 * ‖y - p‖ ^ 2) * t < 0 := by
    let denom := 1 + (L + 1 / lam) / 2 * ‖y - p‖ ^ 2
    refine ⟨min (1 / 2) ((-⟪gradP, y - p⟫) / (2 * denom)),
      lt_min (by norm_num) (div_pos (neg_pos.2 hneg) (by positivity)),
      (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    have htle : min (1 / 2) ((-⟪gradP, y - p⟫) / (2 * denom)) ≤
        (-⟪gradP, y - p⟫) / (2 * denom) := min_le_right _ _
    have hmul : (L + 1 / lam) / 2 * ‖y - p‖ ^ 2 *
        min (1 / 2) ((-⟪gradP, y - p⟫) / (2 * denom)) ≤ -⟪gradP, y - p⟫ / 2 := by
      have h1 : (L + 1 / lam) / 2 * ‖y - p‖ ^ 2 ≤ denom := by dsimp [denom]; linarith
      calc (L + 1 / lam) / 2 * ‖y - p‖ ^ 2 * min (1 / 2) ((-⟪gradP, y - p⟫) / (2 * denom))
          ≤ denom * ((-⟪gradP, y - p⟫) / (2 * denom)) :=
            mul_le_mul h1 htle (le_min (by norm_num) (div_nonneg (neg_nonneg.2 hneg.le)
              (by positivity))) (by positivity)
        _ = -⟪gradP, y - p⟫ / 2 := by field_simp [show denom ≠ 0 by positivity]
    linarith
  have hpt : p + t • (y - p) ∈ C := by
    convert hC_conv hpC hy (sub_nonneg.2 ht1.1.le) ht0.le (sub_add_cancel 1 t) using 1
    module
  have hle := isMinOn_iff.1 hpmin _ hpt
  have hup := hFsm.apply_le_add_inner_add_div_norm_sq hC_conv hpC hpt
  rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le,
    mul_pow] at hup
  have hbad : t * (⟪gradP, y - p⟫ + ((L + 1 / lam) / 2 * ‖y - p‖ ^ 2) * t) < 0 :=
    mul_neg_of_pos_of_neg ht0 ht1.2
  dsimp only [gradP] at hbad
  linarith

/-- Strong-convexity comparison between constrained proximal points:
`(1 / lam - L) * ‖prox x - prox y‖ ^ 2 ≤ (1 / lam) * ⟪x - y, prox x - prox y⟫`. -/
theorem mul_norm_constrainedProx_sub_sq_le [CompleteSpace H] (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hsm : IsLipschitzGradOn L f g C)
    (hlam : 0 < lam) (hlamL : lam * L < 1) (x y : H) :
    (1 / lam - L) * ‖constrainedProx C lam f x - constrainedProx C lam f y‖ ^ 2 ≤
      (1 / lam) * ⟪x - y, constrainedProx C lam f x - constrainedProx C lam f y⟫ := by
  set px := constrainedProx C lam f x
  set py := constrainedProx C lam f y
  have hpxC := constrainedProx_mem hC_ne hC_closed hC_conv hsm hlam hlamL x
  have hpyC := constrainedProx_mem hC_ne hC_closed hC_conv hsm hlam hlamL y
  have hx := PaperLib.Optimization.half_mul_norm_sub_sq_le_of_isMinOn
    (strongConvexOn_constrainedProxObj hsm hC_conv hlam x) hpxC
    (isMinOn_constrainedProx hC_ne hC_closed hC_conv hsm hlam hlamL x) hpyC
  have hy := PaperLib.Optimization.half_mul_norm_sub_sq_le_of_isMinOn
    (strongConvexOn_constrainedProxObj hsm hC_conv hlam y) hpyC
    (isMinOn_constrainedProx hC_ne hC_closed hC_conv hsm hlam hlamL y) hpxC
  simp only [constrainedProxObj_def] at hx hy
  rw [norm_sub_rev py px] at hx
  have hquad : (1 / (2 * lam)) * (‖py - x‖ ^ 2 - ‖py - y‖ ^ 2 + ‖px - y‖ ^ 2 - ‖px - x‖ ^ 2) =
      (1 / lam) * ⟪x - y, px - py⟫ := by
    rw [show py - x = (py - y) - (x - y) by abel, show px - y = (px - x) + (x - y) by abel,
      norm_sub_sq_real (py - y) (x - y), norm_add_sq_real (px - x) (x - y)]
    have hid : ⟪px - x, x - y⟫ - ⟪py - y, x - y⟫ + ‖x - y‖ ^ 2 = ⟪x - y, px - py⟫ := by
      rw [← real_inner_self_eq_norm_sq (x - y), ← inner_sub_left, ← inner_add_left,
        show px - x - (py - y) + (x - y) = px - py by abel, real_inner_comm]
    have hmul : ‖py - y‖ ^ 2 - 2 * ⟪py - y, x - y⟫ + ‖x - y‖ ^ 2 - ‖py - y‖ ^ 2 +
        (‖px - x‖ ^ 2 + 2 * ⟪px - x, x - y⟫ + ‖x - y‖ ^ 2) - ‖px - x‖ ^ 2 =
        2 * (⟪px - x, x - y⟫ - ⟪py - y, x - y⟫ + ‖x - y‖ ^ 2) := by ring
    rw [hmul, hid]
    field_simp [hlam.ne']
  linarith

/-- Lipschitz continuity of the constrained proximal operator with constant
`1 / (1 - lam * L)`. -/
theorem norm_constrainedProx_sub_le [CompleteSpace H] (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hsm : IsLipschitzGradOn L f g C)
    (hlam : 0 < lam) (hlamL : lam * L < 1) (x y : H) :
    ‖constrainedProx C lam f x - constrainedProx C lam f y‖ ≤
      (1 / (1 - lam * L)) * ‖x - y‖ := by
  set px := constrainedProx C lam f x
  set py := constrainedProx C lam f y
  have hm : 0 < 1 / lam - L := sub_pos.2 ((lt_div_iff₀ hlam).2 (by linarith))
  have hcmp := mul_norm_constrainedProx_sub_sq_le hC_ne hC_closed hC_conv hsm hlam hlamL x y
  have hcs := mul_le_mul_of_nonneg_left (real_inner_le_norm (x - y) (px - py))
    (div_nonneg zero_le_one hlam.le)
  have hle : (1 / lam - L) * ‖px - py‖ ^ 2 ≤ (1 / lam) * ‖x - y‖ * ‖px - py‖ := by linarith
  by_cases h0 : ‖px - py‖ = 0
  · rw [h0]; exact mul_nonneg (div_nonneg zero_le_one (by linarith)) (norm_nonneg _)
  · have hpos : 0 < ‖px - py‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hdiv : (1 / lam - L) * ‖px - py‖ ≤ (1 / lam) * ‖x - y‖ :=
      le_of_mul_le_mul_right (by calc (1 / lam - L) * ‖px - py‖ * ‖px - py‖
          = (1 / lam - L) * ‖px - py‖ ^ 2 := by ring
        _ ≤ (1 / lam) * ‖x - y‖ * ‖px - py‖ := hle) hpos
    rw [show 1 / (1 - lam * L) = (1 / lam) / (1 / lam - L) by field_simp [hlam.ne'],
      div_mul_eq_mul_div, le_div_iff₀ hm]
    linarith

/-- Envelope Fréchet differentiability of the constrained Moreau envelope:
`HasFDerivAt (constrainedMoreauEnv C lam f) (innerSL ℝ ((1 / lam) • (x - prox x))) x`. -/
theorem hasFDerivAt_constrainedMoreauEnv [CompleteSpace H] (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hsm : IsLipschitzGradOn L f g C)
    (hlam : 0 < lam) (hlamL : lam * L < 1) (x : H) :
    HasFDerivAt (constrainedMoreauEnv C lam f)
      (innerSL ℝ ((1 / lam) • (x - constrainedProx C lam f x))) x := by
  set K : ℝ := 1 / (2 * lam) + 1 / (lam * (1 - lam * L))
  have hK : ∀ z : H, |constrainedMoreauEnv C lam f z - constrainedMoreauEnv C lam f x -
      ⟪(1 / lam) • (x - constrainedProx C lam f x), z - x⟫| ≤ K * ‖z - x‖ ^ 2 := by
    intro z
    set px := constrainedProx C lam f x
    set pz := constrainedProx C lam f z
    have hpxC := constrainedProx_mem hC_ne hC_closed hC_conv hsm hlam hlamL x
    have hpzC := constrainedProx_mem hC_ne hC_closed hC_conv hsm hlam hlamL z
    have hMz := constrainedMoreauEnv_eq_constrainedProxObj hC_ne hC_closed hC_conv hsm hlam hlamL z
    have hMx := constrainedMoreauEnv_eq_constrainedProxObj hC_ne hC_closed hC_conv hsm hlam hlamL x
    have hub : constrainedMoreauEnv C lam f z - constrainedMoreauEnv C lam f x ≤
        (1 / lam) * ⟪x - px, z - x⟫ + (1 / (2 * lam)) * ‖z - x‖ ^ 2 := by
      have h1 := constrainedMoreauEnv_le hC_ne hC_closed hC_conv hsm hlam hlamL z hpxC
      rw [hMx]
      simp only [constrainedProxObj_def] at h1 ⊢
      have hsq : ‖px - z‖ ^ 2 - ‖px - x‖ ^ 2 = 2 * ⟪x - px, z - x⟫ + ‖z - x‖ ^ 2 := by
        rw [show px - z = (px - x) - (z - x) by abel, norm_sub_sq_real,
          show ⟪px - x, z - x⟫ = -⟪x - px, z - x⟫ by
            rw [show px - x = -(x - px) by abel, inner_neg_left]]
        ring
      have hsub : (1 / (2 * lam)) * (‖px - z‖ ^ 2 - ‖px - x‖ ^ 2) =
          (1 / lam) * ⟪x - px, z - x⟫ + (1 / (2 * lam)) * ‖z - x‖ ^ 2 := by
        rw [hsq]; field_simp [hlam.ne']
      linarith
    have hlb : constrainedMoreauEnv C lam f x - constrainedMoreauEnv C lam f z ≤
        (1 / lam) * ⟪z - pz, x - z⟫ + (1 / (2 * lam)) * ‖x - z‖ ^ 2 := by
      have h1 := constrainedMoreauEnv_le hC_ne hC_closed hC_conv hsm hlam hlamL x hpzC
      rw [hMz]
      simp only [constrainedProxObj_def] at h1 ⊢
      have hsq : ‖pz - x‖ ^ 2 - ‖pz - z‖ ^ 2 = 2 * ⟪z - pz, x - z⟫ + ‖x - z‖ ^ 2 := by
        rw [show pz - x = (pz - z) - (x - z) by abel, norm_sub_sq_real,
          show ⟪pz - z, x - z⟫ = -⟪z - pz, x - z⟫ by
            rw [show pz - z = -(z - pz) by abel, inner_neg_left]]
        ring
      have hsub : (1 / (2 * lam)) * (‖pz - x‖ ^ 2 - ‖pz - z‖ ^ 2) =
          (1 / lam) * ⟪z - pz, x - z⟫ + (1 / (2 * lam)) * ‖x - z‖ ^ 2 := by
        rw [hsq]; field_simp [hlam.ne']
      linarith
    have hlip := norm_constrainedProx_sub_le hC_ne hC_closed hC_conv hsm hlam hlamL z x
    have hcs : |⟪pz - px, z - x⟫| ≤ (1 / (1 - lam * L)) * ‖z - x‖ ^ 2 := by
      refine (abs_real_inner_le_norm (pz - px) (z - x)).trans ?_
      nlinarith [mul_le_mul_of_nonneg_right hlip (norm_nonneg (z - x))]
    have hdiff : ⟪z - pz, x - z⟫ = ⟪x - px, x - z⟫ + ⟪pz - px, z - x⟫ - ‖z - x‖ ^ 2 := by
      have hzpx : z - pz = (x - px) - (pz - px) + (z - x) := by abel
      rw [hzpx, inner_add_left, inner_sub_left,
        show ⟪pz - px, x - z⟫ = -⟪pz - px, z - x⟫ by
          rw [show x - z = -(z - x) by abel, inner_neg_right],
        show ⟪z - x, x - z⟫ = -‖z - x‖ ^ 2 by
          rw [show x - z = -(z - x) by abel, inner_neg_right, real_inner_self_eq_norm_sq]]
      ring
    rw [hdiff, norm_sub_rev x z] at hlb
    have h1 : ⟪x - px, x - z⟫ = -⟪x - px, z - x⟫ := by
      rw [show x - z = -(z - x) by abel, inner_neg_right]
    rw [h1] at hlb
    rw [real_inner_smul_left]
    refine abs_le.2 ⟨?_, ?_⟩
    · have h0 := (abs_le.1 hcs).2
      have h2 : (1 / lam) * ⟪pz - px, z - x⟫ ≤ (1 / (lam * (1 - lam * L))) * ‖z - x‖ ^ 2 := by
        calc (1 / lam) * ⟪pz - px, z - x⟫ ≤ (1 / lam) * ((1 / (1 - lam * L)) * ‖z - x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left h0 (div_nonneg zero_le_one hlam.le)
          _ = (1 / (lam * (1 - lam * L))) * ‖z - x‖ ^ 2 := by
              rw [← mul_assoc, one_div_mul_one_div]
      have hnn : 0 ≤ (1 / lam) * ‖z - x‖ ^ 2 := by positivity
      dsimp only [K]; linarith
    · have hnn : 0 ≤ (1 / (lam * (1 - lam * L))) * ‖z - x‖ ^ 2 := by
        have : 0 < 1 - lam * L := by linarith
        positivity
      dsimp only [K]; linarith
  rw [hasFDerivAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
  have hKpos : 0 < K := by
    have : 0 < 1 - lam * L := by linarith
    dsimp only [K]; positivity
  filter_upwards [Metric.ball_mem_nhds x (div_pos hc hKpos)] with z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  rw [Real.norm_eq_abs, innerSL_apply_apply]
  have hkz : K * ‖z - x‖ ≤ c := by
    rw [mul_comm]
    exact (le_div_iff₀ hKpos).1 hz.le
  exact (hK z).trans (by nlinarith [norm_nonneg (z - x)])

/-- **Global `(1 / lam)`-smoothness of the constrained Moreau envelope** whenever `0 < lam` and
`2 * lam * L ≤ 1`. -/
theorem hasLipschitzGrad_constrainedMoreauEnv [CompleteSpace H] (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hsm : IsLipschitzGradOn L f g C)
    (hlam : 0 < lam) (hlamL : 2 * lam * L ≤ 1) :
    HasLipschitzGrad (1 / lam) (constrainedMoreauEnv C lam f)
      (fun x ↦ (1 / lam) • (x - constrainedProx C lam f x)) := by
  have hlamL_lt : lam * L < 1 := by linarith [mul_nonneg hlam.le hsm.nonneg]
  refine ⟨div_nonneg zero_le_one hlam.le,
    fun x ↦ hasFDerivAt_constrainedMoreauEnv hC_ne hC_closed hC_conv hsm hlam hlamL_lt x,
    fun x y ↦ ?_⟩
  set px := constrainedProx C lam f x
  set py := constrainedProx C lam f y
  have hcmp := mul_norm_constrainedProx_sub_sq_le hC_ne hC_closed hC_conv hsm hlam hlamL_lt x y
  have h2m : 1 ≤ 2 * lam * (1 / lam - L) := by
    have hmul : 2 * lam * (1 / lam - L) = 2 - 2 * lam * L := by field_simp [hlam.ne']
    linarith
  have h2inner : ‖px - py‖ ^ 2 ≤ 2 * ⟪x - y, px - py⟫ := by
    have hmul : 2 * lam * ((1 / lam - L) * ‖px - py‖ ^ 2) ≤
        2 * lam * ((1 / lam) * ⟪x - y, px - py⟫) :=
      mul_le_mul_of_nonneg_left hcmp (by positivity)
    have h1 : 2 * lam * ((1 / lam) * ⟪x - y, px - py⟫) = 2 * ⟪x - y, px - py⟫ := by
      field_simp [hlam.ne']
    nlinarith [sq_nonneg ‖px - py‖]
  have hsq : ‖(x - px) - (y - py)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [show (x - px) - (y - py) = (x - y) - (px - py) by abel, norm_sub_sq_real]
    linarith
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one hlam.le)]
  exact mul_le_mul_of_nonneg_left (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq)
    (div_nonneg zero_le_one hlam.le)

/-- **Global `2 * L`-smoothness of the constrained Moreau envelope** at `lam = 1 / (2 * L)` for
`0 < L`. -/
theorem hasLipschitzGrad_two_mul_constrainedMoreauEnv [CompleteSpace H] (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hsm : IsLipschitzGradOn L f g C)
    (hL : 0 < L) :
    HasLipschitzGrad (2 * L) (constrainedMoreauEnv C (1 / (2 * L)) f)
      (fun x ↦ (2 * L) • (x - constrainedProx C (1 / (2 * L)) f x)) := by
  have hres := hasLipschitzGrad_constrainedMoreauEnv hC_ne hC_closed hC_conv hsm
    (lam := 1 / (2 * L)) (div_pos one_pos (by positivity))
    (by have : 2 * (1 / (2 * L)) * L = 1 := by field_simp [hL.ne']
        linarith)
  have heq : (1 : ℝ) / (1 / (2 * L)) = 2 * L := by field_simp [hL.ne']
  simpa only [heq] using hres

end ConstrainedMoreauCalculus

/-! ### Non-vacuity, sharpness, and nonconvex witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Half the squared norm `x ↦ ‖x‖ ^ 2 / 2` is `1`-quasar convex (star convex) on `Set.univ` around
`0`. -/
theorem isQuasarConvexOn_half_norm_sq :
    IsQuasarConvexOn 1 (0 : E) (fun x : E ↦ ‖x‖ ^ 2 / 2) id univ := by
  refine ⟨⟨zero_lt_one, le_rfl⟩, mem_univ 0, isMinOn_iff.2 fun x _ ↦ ?_,
    fun x _ ↦ hasLipschitzGrad_half_norm_sq.hasFDerivAt x, fun x _ ↦ ?_⟩
  · simpa using div_nonneg (sq_nonneg ‖x‖) zero_le_two
  · simp only [id_eq, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, div_one, one_mul, zero_sub, inner_neg_right, real_inner_self_eq_norm_sq]
    linarith [sq_nonneg ‖x‖]

/-- Sharpness witness: on any inner product space, `x ↦ ‖x‖ ^ 2 / 2` fails `γ`-quasar
convexity for every `γ > 1`. -/
theorem not_isQuasarConvexOn_half_norm_sq_of_one_lt {γ : ℝ} (hγ : 1 < γ) :
    ¬ IsQuasarConvexOn γ (0 : E) (fun x : E ↦ ‖x‖ ^ 2 / 2) id univ :=
  fun h ↦ absurd h.gamma_le_one (not_le.2 hγ)

/-- Inequality sharpness witness: on any nontrivial inner product space, even the quasar-convexity
inequality itself for `x ↦ ‖x‖ ^ 2 / 2` fails at nonzero vectors whenever `γ > 2`. -/
theorem exists_not_quasar_ineq_half_norm_sq_of_two_lt [Nontrivial E] {γ : ℝ} (hγ : 2 < γ) :
    ∃ x : E, ¬ (‖x‖ ^ 2 / 2 + (1 / γ) * ⟪id x, 0 - x⟫ ≤ ‖(0 : E)‖ ^ 2 / 2) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨v, fun hle ↦ ?_⟩
  simp only [id_eq, zero_sub, inner_neg_right, real_inner_self_eq_norm_sq, norm_zero,
    zero_pow two_ne_zero, zero_div, mul_neg] at hle
  have hvp : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
  have h1 : 1 / γ < 1 / 2 := one_div_lt_one_div_of_lt two_pos hγ
  nlinarith

/-- Nonconvex `(1 / 2)`-quasar convex scalar potential `t ↦ (t ^ 2 + 1) ^ (1 / 4 : ℝ)` on `ℝ`. -/
def quasarNonconvexWitness (t : ℝ) : ℝ := (t ^ 2 + 1) ^ (1 / 4 : ℝ)

/-- Defining formula for `Optimization.quasarNonconvexWitness`. -/
theorem quasarNonconvexWitness_def (t : ℝ) :
    quasarNonconvexWitness t = (t ^ 2 + 1) ^ (1 / 4 : ℝ) := rfl

/-- Value of `quasarNonconvexWitness` at `0` is `1`. -/
@[simp, grind =]
theorem quasarNonconvexWitness_zero : quasarNonconvexWitness 0 = 1 := by
  simp [quasarNonconvexWitness_def]

/-- Exact derivative of `quasarNonconvexWitness`: `(1 / 2) * t * (t ^ 2 + 1) ^ (-3 / 4 : ℝ)`. -/
theorem hasDerivAt_quasarNonconvexWitness (t : ℝ) :
    HasDerivAt quasarNonconvexWitness ((1 / 2 : ℝ) * t * (t ^ 2 + 1) ^ (-3 / 4 : ℝ)) t := by
  have hbase : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const 1
  have hrhs := hbase.rpow_const (p := (1 / 4 : ℝ)) (Or.inl (by positivity : t ^ 2 + 1 ≠ 0))
  refine hrhs.congr_deriv ?_
  rw [show (1 / 4 : ℝ) - 1 = (-3 / 4 : ℝ) by norm_num]
  ring

/-- `quasarNonconvexWitness` is `(1 / 2)`-quasar convex globally on `ℝ` around `0`. -/
theorem isQuasarConvexOn_quasarNonconvexWitness :
    IsQuasarConvexOn (1 / 2) 0 quasarNonconvexWitness
      (fun t ↦ (1 / 2 : ℝ) * t * (t ^ 2 + 1) ^ (-3 / 4 : ℝ)) univ := by
  refine ⟨⟨by norm_num, by norm_num⟩, mem_univ 0, isMinOn_iff.2 fun t _ ↦ ?_,
    fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · rw [quasarNonconvexWitness_def, quasarNonconvexWitness_def]
    simpa using Real.one_le_rpow (by linarith [sq_nonneg t] : 1 ≤ t ^ 2 + 1) (by norm_num)
  · convert (hasDerivAt_quasarNonconvexWitness t).hasFDerivAt using 1
    ext
    simp [smul_eq_mul]
  · simp only [zero_sub, RCLike.inner_apply, conj_trivial,
      one_div, inv_inv, quasarNonconvexWitness_def, zero_pow two_ne_zero, zero_add, Real.one_rpow]
    set u : ℝ := (t ^ 2 + 1) ^ (1 / 4 : ℝ)
    have hu : 1 ≤ u :=
      Real.one_le_rpow (by linarith [sq_nonneg t] : 1 ≤ t ^ 2 + 1) (by norm_num)
    have hpos : 0 < t ^ 2 + 1 := by positivity
    have hu4 : u ^ 4 = t ^ 2 + 1 := by
      dsimp only [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
      norm_num
    have hpow3 : (t ^ 2 + 1) ^ (-3 / 4 : ℝ) = u⁻¹ ^ 3 := by
      have hu_pos : 0 < u := by linarith
      calc (t ^ 2 + 1) ^ (-3 / 4 : ℝ)
          = (u ^ (4 : ℝ)) ^ (-3 / 4 : ℝ) := by
              rw [show u ^ (4 : ℝ) = u ^ (4 : ℕ) from Real.rpow_natCast u 4, hu4]
        _ = u ^ ((4 : ℝ) * (-3 / 4 : ℝ)) := by rw [← Real.rpow_mul hu_pos.le]
        _ = u ^ (-(3 : ℕ) : ℝ) := by norm_num
        _ = u⁻¹ ^ 3 := by rw [Real.rpow_neg hu_pos.le, Real.rpow_natCast, inv_pow]
    have hu_eq : (t ^ 2 + 1) ^ (4⁻¹ : ℝ) = u := by dsimp only [u]; norm_num
    rw [hpow3, hu_eq]
    have hmul : 2 * (-t * (2⁻¹ * t * u⁻¹ ^ 3)) = -(t ^ 2 * u⁻¹ ^ 3) := by ring
    rw [hmul]
    have hu_pos : 0 < u := by linarith
    have ht2 : t ^ 2 = u ^ 4 - 1 := by linarith
    rw [ht2, show (u ^ 4 - 1) * u⁻¹ ^ 3 = u - u⁻¹ ^ 3 by field_simp [hu_pos.ne']]
    have hinv : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu
    have hinv3 : u⁻¹ ^ 3 ≤ 1 := pow_le_one₀ (inv_nonneg.2 hu_pos.le) hinv
    linarith

/-- Nonconvexity separation witness: `quasarNonconvexWitness` is not convex on `ℝ`. -/
theorem not_convexOn_quasarNonconvexWitness : ¬ ConvexOn ℝ univ quasarNonconvexWitness := by
  intro hconv
  have hmid := hconv.2 (mem_univ (0 : ℝ)) (mem_univ (10 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add, show (1 / 2 : ℝ) * 10 = 5 by norm_num,
    quasarNonconvexWitness_def, zero_pow two_ne_zero, zero_add, Real.one_rpow] at hmid
  have h10 : (10 ^ 2 + 1 : ℝ) ^ (1 / 4 : ℝ) < (16 / 5 : ℝ) := by
    rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
    exact (Real.rpow_inv_lt_iff_of_pos (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)
  have h5 : (11 / 5 : ℝ) < (5 ^ 2 + 1 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
    exact (Real.lt_rpow_inv_iff_of_pos (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)
  linarith

end Witnesses

end Optimization

end
