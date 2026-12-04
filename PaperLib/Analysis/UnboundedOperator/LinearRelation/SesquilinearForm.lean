/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.LinearRelation.Defs

import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Sesquilinear Forms and Kato's Closability Theorem

This module develops lower-semibounded symmetric and Hermitian sesquilinear forms on subspaces
of `RCLike` inner product and Hilbert spaces, the shifted pre-Hilbert form inner product
`⟨x, y⟩_{t, μ} = t[y, x] - μ ⟨x, y⟩`, completeness for closed forms, and Kato's closability
theorem constructing the minimal closed extension `t.closure` via Hilbert-space completion.

## Main definitions

* `PaperLib.LinearRelation.SesquilinearForm`,
  `PaperLib.LinearRelation.SesquilinearForm.IsHermitian`,
  `PaperLib.LinearRelation.SesquilinearForm.IsSymmetric`,
  `PaperLib.LinearRelation.SesquilinearForm.IsLowerBounded`,
  `PaperLib.LinearRelation.SesquilinearForm.ConvergesTo`,
  `PaperLib.LinearRelation.SesquilinearForm.IsClosed`,
  `PaperLib.LinearRelation.SesquilinearForm.IsClosable`: sesquilinear forms on subspaces and
  closedness predicates.
* `PaperLib.LinearRelation.SesquilinearForm.ShiftDom`,
  `PaperLib.LinearRelation.SesquilinearForm.shiftInner`,
  `PaperLib.LinearRelation.SesquilinearForm.shiftIncl`: shifted form pre-Hilbert space and its
  continuous inclusion into `E`.
* `PaperLib.LinearRelation.SesquilinearForm.closureOfSymmetric`,
  `PaperLib.LinearRelation.SesquilinearForm.closure`: minimal closed extension of a closable
  semibounded sesquilinear form.

## Main results

* `PaperLib.LinearRelation.SesquilinearForm.IsSymmetric.isHermitian`,
  `PaperLib.LinearRelation.SesquilinearForm.IsHermitian.isSymmetric`,
  `PaperLib.LinearRelation.SesquilinearForm.completeSpace_shiftDom`: polarization and completeness
  of the shifted form space for closed forms.
* `PaperLib.LinearRelation.SesquilinearForm.mem_closure_domain_iff`,
  `PaperLib.LinearRelation.SesquilinearForm.closure_apply`,
  `PaperLib.LinearRelation.SesquilinearForm.le_closure`,
  `PaperLib.LinearRelation.SesquilinearForm.isLowerBounded_closure`,
  `PaperLib.LinearRelation.SesquilinearForm.isClosed_closure`,
  `PaperLib.LinearRelation.SesquilinearForm.closure_irrel`: Kato's closability theorem,
  properties of the form closure, and independence of the lower bound.

## References

* E. A. Coddington and H. S. V. de Snoo, *Positive selfadjoint extensions of positive symmetric
  subspaces*, Math. Z. 159 (1978), 203–214.
* A. Dijksma and H. S. V. de Snoo, *Self-adjoint extensions of symmetric subspaces*, Pacific J.
  Math. 54 (1974), 71–100.
* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1995).
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer (2012).
-/

public section

noncomputable section

open Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace PaperLib.LinearRelation

/-! ### Sesquilinear forms on subspaces -/

/-- A sesquilinear form on a linear subspace `domain ≤ E`, linear in the first argument and
conjugate-linear in the second argument. -/
structure SesquilinearForm (𝕜 E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] where
  /-- The linear subspace of `E` on which the sesquilinear form is defined. -/
  domain : Submodule 𝕜 E
  /-- The underlying sesquilinear map, linear in the first argument and conjugate-linear in the
  second. -/
  toFun : domain →ₗ[𝕜] domain →ₗ⋆[𝕜] 𝕜

namespace SesquilinearForm

section BasicAPI

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

instance : CoeFun (SesquilinearForm 𝕜 E) (fun t ↦ t.domain → t.domain → 𝕜) where
  coe t x y := t.toFun x y

/-- Extensionality for `SesquilinearForm`. -/
@[ext (iff := false)]
theorem ext {t s : SesquilinearForm 𝕜 E} (hdom : t.domain = s.domain)
    (hfun : ∀ (x y : E) (hx : x ∈ t.domain) (hy : y ∈ t.domain),
      t.toFun ⟨x, hx⟩ ⟨y, hy⟩ = s.toFun ⟨x, hdom ▸ hx⟩ ⟨y, hdom ▸ hy⟩) : t = s := by
  cases t; cases s; dsimp only at hdom hfun; subst hdom
  congr 1; ext x y; exact hfun x.1 y.1 x.2 y.2

@[grind =] theorem coe_apply (t : SesquilinearForm 𝕜 E) (x y : t.domain) :
    (t : t.domain → t.domain → 𝕜) x y = t.toFun x y := rfl

/-- Additivity in the first argument of a sesquilinear form. -/
theorem apply_add_left (t : SesquilinearForm 𝕜 E) (x₁ x₂ y : t.domain) :
    t (x₁ + x₂) y = t x₁ y + t x₂ y := DFunLike.congr_fun (t.toFun.map_add x₁ x₂) y

/-- Linearity in the first argument of a sesquilinear form. -/
theorem apply_smul_left (t : SesquilinearForm 𝕜 E) (c : 𝕜) (x y : t.domain) :
    t (c • x) y = c * t x y := DFunLike.congr_fun (t.toFun.map_smul c x) y

/-- Additivity in the second argument of a sesquilinear form. -/
@[simp] theorem apply_add_right (t : SesquilinearForm 𝕜 E) (x y₁ y₂ : t.domain) :
    t x (y₁ + y₂) = t x y₁ + t x y₂ := (t.toFun x).map_add y₁ y₂

/-- Conjugate-linearity in the second argument of a sesquilinear form. -/
theorem apply_smul_right (t : SesquilinearForm 𝕜 E) (c : 𝕜) (x y : t.domain) :
    t x (c • y) = starRingEnd 𝕜 c * t x y := map_smulₛₗ (t.toFun x) c y

/-- Left zero vanishing for a sesquilinear form. -/
theorem apply_zero_left (t : SesquilinearForm 𝕜 E) (y : t.domain) : t 0 y = 0 := by
  change t.toFun 0 y = 0; rw [map_zero, LinearMap.zero_apply]

/-- Right zero vanishing for a sesquilinear form. -/
@[simp] theorem apply_zero_right (t : SesquilinearForm 𝕜 E) (x : t.domain) : t x 0 = 0 :=
  (t.toFun x).map_zero

/-- Left negation compatibility for a sesquilinear form. -/
theorem apply_neg_left (t : SesquilinearForm 𝕜 E) (x y : t.domain) : t (-x) y = -t x y := by
  change t.toFun (-x) y = -t.toFun x y; rw [map_neg, LinearMap.neg_apply]

/-- Right negation compatibility for a sesquilinear form. -/
@[simp] theorem apply_neg_right (t : SesquilinearForm 𝕜 E) (x y : t.domain) : t x (-y) = -t x y :=
  (t.toFun x).map_neg y

/-- Left subtraction compatibility for a sesquilinear form. -/
theorem apply_sub_left (t : SesquilinearForm 𝕜 E) (x₁ x₂ y : t.domain) :
    t (x₁ - x₂) y = t x₁ y - t x₂ y := by
  change t.toFun (x₁ - x₂) y = t.toFun x₁ y - t.toFun x₂ y; rw [map_sub, LinearMap.sub_apply]

/-- Right subtraction compatibility for a sesquilinear form. -/
@[simp] theorem apply_sub_right (t : SesquilinearForm 𝕜 E) (x y₁ y₂ : t.domain) :
    t x (y₁ - y₂) = t x y₁ - t x y₂ := (t.toFun x).map_sub y₁ y₂

instance : LE (SesquilinearForm 𝕜 E) where
  le t s := ∃ h : t.domain ≤ s.domain, ∀ x y : t.domain, t.toFun x y = s.toFun ⟨x, h x.2⟩ ⟨y, h y.2⟩

theorem le_def (t s : SesquilinearForm 𝕜 E) :
    t ≤ s ↔ ∃ h : t.domain ≤ s.domain,
      ∀ x y : t.domain, t.toFun x y = s.toFun ⟨x, h x.2⟩ ⟨y, h y.2⟩ := Iff.rfl

instance : PartialOrder (SesquilinearForm 𝕜 E) where
  lt t s := t ≤ s ∧ ¬ s ≤ t; lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl _ := ⟨le_rfl, fun _ _ ↦ rfl⟩
  le_trans := @fun _ _ _ ⟨h₁, eq₁⟩ ⟨h₂, eq₂⟩ ↦
    ⟨h₁.trans h₂, fun x y ↦ (eq₁ x y).trans (eq₂ ⟨x, h₁ x.2⟩ ⟨y, h₁ y.2⟩)⟩
  le_antisymm := @fun _ _ ⟨h₁, eq₁⟩ ⟨h₂, _⟩ ↦
    ext (le_antisymm h₁ h₂) fun x y hx hy ↦ eq₁ ⟨x, hx⟩ ⟨y, hy⟩

/-- A sesquilinear form `t` is *Hermitian* if `RCLike.im (t x x) = 0` on `t.domain`. -/
def IsHermitian (t : SesquilinearForm 𝕜 E) : Prop :=
  ∀ x : t.domain, RCLike.im (t.toFun x x) = 0

theorem isHermitian_def (t : SesquilinearForm 𝕜 E) :
    t.IsHermitian ↔ ∀ x : t.domain, RCLike.im (t.toFun x x) = 0 := Iff.rfl

/-- A sesquilinear form `t` is *symmetric* if `starRingEnd 𝕜 (t x y) = t y x` on `t.domain`. -/
def IsSymmetric (t : SesquilinearForm 𝕜 E) : Prop :=
  ∀ x y : t.domain, starRingEnd 𝕜 (t.toFun x y) = t.toFun y x

theorem isSymmetric_def (t : SesquilinearForm 𝕜 E) :
    t.IsSymmetric ↔ ∀ x y : t.domain, starRingEnd 𝕜 (t.toFun x y) = t.toFun y x := Iff.rfl

theorem IsSymmetric.isHermitian {t : SesquilinearForm 𝕜 E} (ht : t.IsSymmetric) :
    t.IsHermitian := fun x ↦ RCLike.conj_eq_iff_im.mp (ht x x)

/-- Over `ℂ`, every Hermitian sesquilinear form satisfies conjugate symmetry by polarization. -/
theorem IsHermitian.isSymmetric {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {t : SesquilinearForm ℂ H} (ht : t.IsHermitian) : t.IsSymmetric := by
  intro x y
  have hx0 := ht x; have hy0 := ht y; have h1 := ht (x + y); have h2 := ht (x + Complex.I • y)
  have hexp1 : t (x + y) (x + y) = t x x + t x y + t y x + t y y := by
    simp only [apply_add_left, apply_add_right]; ring
  have hexp2 : t (x + Complex.I • y) (x + Complex.I • y) =
      t x x - Complex.I * t x y + Complex.I * t y x + t y y := by
    simp only [apply_add_left, apply_add_right, apply_smul_left, apply_smul_right, Complex.conj_I]
    ring_nf; simp
  rw [← coe_apply, hexp1] at h1
  simp only [Complex.add_im, RCLike.im_to_complex] at h1 hx0 hy0
  rw [hx0, hy0, zero_add, add_zero] at h1
  rw [← coe_apply, hexp2] at h2
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, add_zero, RCLike.im_to_complex, hx0, hy0] at h2
  exact Complex.ext (by simp only [Complex.conj_re]; linarith)
    (by simp only [Complex.conj_im]; linarith)

/-- A sesquilinear form `t` is *bounded below* by `γ : ℝ` if it is Hermitian and
`γ * ‖x‖ ^ 2 ≤ RCLike.re (t x x)` for all `x ∈ t.domain`. -/
def IsLowerBounded (t : SesquilinearForm 𝕜 E) (γ : ℝ) : Prop :=
  t.IsHermitian ∧ ∀ x : t.domain, γ * ‖(x : E)‖ ^ 2 ≤ RCLike.re (t.toFun x x)

theorem isLowerBounded_def (t : SesquilinearForm 𝕜 E) (γ : ℝ) :
    t.IsLowerBounded γ ↔
      t.IsHermitian ∧ ∀ x : t.domain, γ * ‖(x : E)‖ ^ 2 ≤ RCLike.re (t.toFun x x) := Iff.rfl

theorem IsLowerBounded.isHermitian {t : SesquilinearForm 𝕜 E} {γ : ℝ}
    (h : t.IsLowerBounded γ) : t.IsHermitian := h.1

theorem IsLowerBounded.le_re {t : SesquilinearForm 𝕜 E} {γ : ℝ}
    (h : t.IsLowerBounded γ) (x : t.domain) :
    γ * ‖(x : E)‖ ^ 2 ≤ RCLike.re (t.toFun x x) := h.2 x

/-- A sequence `u : ℕ → t.domain` *`t`-converges* to `x : E` (`u n →_t x`). -/
def ConvergesTo (t : SesquilinearForm 𝕜 E) (u : ℕ → t.domain) (x : E) : Prop :=
  Filter.Tendsto (fun n ↦ (u n : E)) Filter.atTop (nhds x) ∧
    Filter.Tendsto (fun p : ℕ × ℕ ↦ RCLike.re (t.toFun (u p.1 - u p.2) (u p.1 - u p.2)))
      Filter.atTop (nhds 0)

theorem convergesTo_def (t : SesquilinearForm 𝕜 E) (u : ℕ → t.domain) (x : E) :
    t.ConvergesTo u x ↔
      Filter.Tendsto (fun n ↦ (u n : E)) Filter.atTop (nhds x) ∧
        Filter.Tendsto (fun p : ℕ × ℕ ↦ RCLike.re (t.toFun (u p.1 - u p.2) (u p.1 - u p.2)))
          Filter.atTop (nhds 0) := Iff.rfl

/-- A sesquilinear form `t` is *closed* if whenever `u n →_t x`, we have `x ∈ t.domain` and
`RCLike.re (t (u n - ⟨x, hx⟩) (u n - ⟨x, hx⟩)) → 0`. -/
def IsClosed (t : SesquilinearForm 𝕜 E) : Prop :=
  ∀ u x, t.ConvergesTo u x → ∃ hx : x ∈ t.domain,
    Filter.Tendsto (fun n ↦ RCLike.re (t.toFun (u n - ⟨x, hx⟩) (u n - ⟨x, hx⟩)))
      Filter.atTop (nhds 0)

theorem isClosed_def (t : SesquilinearForm 𝕜 E) :
    t.IsClosed ↔ ∀ u x, t.ConvergesTo u x → ∃ hx : x ∈ t.domain,
      Filter.Tendsto (fun n ↦ RCLike.re (t.toFun (u n - ⟨x, hx⟩) (u n - ⟨x, hx⟩)))
        Filter.atTop (nhds 0) := Iff.rfl

/-- A sesquilinear form `t` is *closable* if whenever `u n →_t 0`, we have
`RCLike.re (t (u n) (u n)) → 0`. -/
def IsClosable (t : SesquilinearForm 𝕜 E) : Prop :=
  ∀ u : ℕ → t.domain, t.ConvergesTo u 0 →
    Filter.Tendsto (fun n ↦ RCLike.re (t.toFun (u n) (u n))) Filter.atTop (nhds 0)

theorem isClosable_def (t : SesquilinearForm 𝕜 E) :
    t.IsClosable ↔ ∀ u : ℕ → t.domain, t.ConvergesTo u 0 →
      Filter.Tendsto (fun n ↦ RCLike.re (t.toFun (u n) (u n))) Filter.atTop (nhds 0) := Iff.rfl

theorem IsClosed.isClosable {t : SesquilinearForm 𝕜 E} (ht : t.IsClosed) : t.IsClosable := by
  intro u hu; obtain ⟨h0, hlim⟩ := ht u 0 hu
  have hzero : (⟨0, h0⟩ : t.domain) = 0 := Subtype.ext rfl
  simpa only [hzero, sub_zero] using hlim

end BasicAPI

/-! ### Shifted form inner-product space and Kato's closability theorem -/

section KatoClosability

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Wrapper type equipping `t.domain` with the shifted inner product `t y x - μ ⟪x, y⟫`. -/
structure ShiftDom (t : SesquilinearForm 𝕜 E) {γ : ℝ}
    (hsym : t.IsSymmetric) (hlow : t.IsLowerBounded γ) (μ : ℝ) (hμ : μ < γ) where
  /-- Underlying element of `t.domain`. -/
  val : t.domain

theorem ShiftDom.ext {t : SesquilinearForm 𝕜 E} {γ : ℝ}
    {hsym : t.IsSymmetric} {hlow : t.IsLowerBounded γ} {μ : ℝ} {hμ : μ < γ}
    {x y : ShiftDom t hsym hlow μ hμ} (h : x.val = y.val) : x = y := by cases x; cases y; congr

/-- Additive commutative group instance on `ShiftDom`. -/
@[expose, instance_reducible]
def shiftAddCommGroup (t : SesquilinearForm 𝕜 E) {γ : ℝ}
    (hsym : t.IsSymmetric) (hlow : t.IsLowerBounded γ) (μ : ℝ) (hμ : μ < γ) :
    AddCommGroup (ShiftDom t hsym hlow μ hμ) where
  add x y := ⟨x.val + y.val⟩; zero := ⟨0⟩; neg x := ⟨-x.val⟩; sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩; zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := ShiftDom.ext (add_assoc _ _ _); zero_add _ := ShiftDom.ext (zero_add _)
  add_zero _ := ShiftDom.ext (add_zero _); add_comm _ _ := ShiftDom.ext (add_comm _ _)
  neg_add_cancel _ := ShiftDom.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ShiftDom.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ShiftDom.ext (zero_nsmul _); nsmul_succ _ _ := ShiftDom.ext (succ_nsmul _ _)
  zsmul_zero' _ := ShiftDom.ext (zero_zsmul _)
  zsmul_succ' _ _ := ShiftDom.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ShiftDom.ext (SubNegMonoid.zsmul_neg' _ _)

/-- `𝕜`-module instance on `ShiftDom`. -/
@[expose, instance_reducible]
def shiftModule (t : SesquilinearForm 𝕜 E) {γ : ℝ}
    (hsym : t.IsSymmetric) (hlow : t.IsLowerBounded γ) (μ : ℝ) (hμ : μ < γ) :
    @Module 𝕜 (ShiftDom t hsym hlow μ hμ) _ (shiftAddCommGroup t hsym hlow μ hμ).toAddCommMonoid :=
  let _ := shiftAddCommGroup t hsym hlow μ hμ
  { smul := fun c x ↦ ⟨c • x.val⟩
    one_smul := fun _ ↦ ShiftDom.ext (one_smul _ _)
    mul_smul := fun _ _ _ ↦ ShiftDom.ext (mul_smul _ _ _)
    smul_zero := fun _ ↦ ShiftDom.ext (smul_zero _)
    smul_add := fun _ _ _ ↦ ShiftDom.ext (smul_add _ _ _)
    add_smul := fun _ _ _ ↦ ShiftDom.ext (add_smul _ _ _)
    zero_smul := fun _ ↦ ShiftDom.ext (zero_smul _ _) }

/-- Shifted sesquilinear inner product `t y x - μ ⟪x, y⟫` on `ShiftDom`. -/
@[expose] def shiftInner {t : SesquilinearForm 𝕜 E} {γ : ℝ}
    {hsym : t.IsSymmetric} {hlow : t.IsLowerBounded γ} {μ : ℝ} {hμ : μ < γ}
    (x y : ShiftDom t hsym hlow μ hμ) : 𝕜 :=
  t.toFun y.val x.val - (μ : 𝕜) * ⟪(x.val : E), (y.val : E)⟫_𝕜

theorem shiftInner_def {t : SesquilinearForm 𝕜 E} {γ : ℝ}
    {hsym : t.IsSymmetric} {hlow : t.IsLowerBounded γ} {μ : ℝ} {hμ : μ < γ}
    (x y : ShiftDom t hsym hlow μ hμ) :
    shiftInner x y = t.toFun y.val x.val - (μ : 𝕜) * ⟪(x.val : E), (y.val : E)⟫_𝕜 := rfl

theorem mul_norm_sq_le_re_shiftInner {t : SesquilinearForm 𝕜 E} {γ : ℝ}
    {hsym : t.IsSymmetric} {hlow : t.IsLowerBounded γ} {μ : ℝ} {hμ : μ < γ}
    (x : ShiftDom t hsym hlow μ hμ) :
    (γ - μ) * ‖(x.val : E)‖ ^ 2 ≤ RCLike.re (shiftInner x x) := by
  rw [shiftInner, map_sub, RCLike.re_ofReal_mul, ← InnerProductSpace.norm_sq_eq_re_inner]
  linarith [hlow.le_re x.val]

/-- Inner product space core on `ShiftDom` induced by `shiftInner`. -/
@[expose, instance_reducible]
def shiftCore (t : SesquilinearForm 𝕜 E) {γ : ℝ}
    (hsym : t.IsSymmetric) (hlow : t.IsLowerBounded γ) (μ : ℝ) (hμ : μ < γ) :
    @InnerProductSpace.Core 𝕜 (ShiftDom t hsym hlow μ hμ) _
      (shiftAddCommGroup t hsym hlow μ hμ) (shiftModule t hsym hlow μ hμ) :=
  let _ := shiftAddCommGroup t hsym hlow μ hμ
  let _ := shiftModule t hsym hlow μ hμ
  { inner := shiftInner
    conj_inner_symm := fun x y ↦ by
      rw [shiftInner, shiftInner, map_sub, map_mul, RCLike.conj_ofReal,
        inner_conj_symm, hsym x.val y.val]
    re_inner_nonneg := fun x ↦
      (mul_nonneg (sub_pos.mpr hμ).le (sq_nonneg _)).trans (mul_norm_sq_le_re_shiftInner x)
    add_left := fun x y z ↦ by
      change t.toFun z.val (x.val + y.val) -
          (μ : 𝕜) * ⟪(x.val : E) + (y.val : E), (z.val : E)⟫_𝕜 =
        (t.toFun z.val x.val - (μ : 𝕜) * ⟪(x.val : E), (z.val : E)⟫_𝕜) +
        (t.toFun z.val y.val - (μ : 𝕜) * ⟪(y.val : E), (z.val : E)⟫_𝕜)
      rw [← coe_apply, ← coe_apply, ← coe_apply, apply_add_right, inner_add_left]; ring
    smul_left := fun x y r ↦ by
      change t.toFun y.val (r • x.val) - (μ : 𝕜) * ⟪r • (x.val : E), (y.val : E)⟫_𝕜 =
        starRingEnd 𝕜 r * (t.toFun y.val x.val - (μ : 𝕜) * ⟪(x.val : E), (y.val : E)⟫_𝕜)
      rw [← coe_apply, ← coe_apply, apply_smul_right, inner_smul_left]; ring
    definite := fun x hx ↦ by
      have hre : RCLike.re (shiftInner x x) = 0 := by rw [hx, map_zero]
      have hsq : (γ - μ) * ‖(x.val : E)‖ ^ 2 ≤ 0 := hre ▸ mul_norm_sq_le_re_shiftInner x
      have hle0 : ‖(x.val : E)‖ ^ 2 ≤ 0 :=
        le_of_mul_le_mul_left (by simpa only [mul_zero] using hsq) (sub_pos.mpr hμ)
      exact ShiftDom.ext (Subtype.ext (norm_eq_zero.mp
        (le_antisymm (by nlinarith [norm_nonneg (x.val : E)]) (norm_nonneg _)))) }

@[instance_reducible]
instance instNormedAddCommGroupShiftDom {t : SesquilinearForm 𝕜 E} {γ : ℝ}
    {hsym : t.IsSymmetric} {hlow : t.IsLowerBounded γ} {μ : ℝ} {hμ : μ < γ} :
    NormedAddCommGroup (ShiftDom t hsym hlow μ hμ) :=
  let _ := shiftAddCommGroup t hsym hlow μ hμ
  let _ := shiftModule t hsym hlow μ hμ
  let n := (shiftCore t hsym hlow μ hμ).toNormedAddCommGroup
  { n with
    toAddCommGroup := shiftAddCommGroup t hsym hlow μ hμ
    dist_eq := fun x y ↦ n.dist_eq x y }

@[instance_reducible]
instance instInnerProductSpaceShiftDom {t : SesquilinearForm 𝕜 E} {γ : ℝ}
    {hsym : t.IsSymmetric} {hlow : t.IsLowerBounded γ} {μ : ℝ} {hμ : μ < γ} :
    InnerProductSpace 𝕜 (ShiftDom t hsym hlow μ hμ) :=
  let _ := shiftAddCommGroup t hsym hlow μ hμ
  let _ := shiftModule t hsym hlow μ hμ
  let _ := shiftCore t hsym hlow μ hμ
  { toInner := (shiftCore t hsym hlow μ hμ).toInner
    smul := fun c x ↦ ⟨c • x.val⟩
    one_smul := fun _ ↦ ShiftDom.ext (one_smul _ _)
    mul_smul := fun _ _ _ ↦ ShiftDom.ext (mul_smul _ _ _)
    smul_zero := fun _ ↦ ShiftDom.ext (smul_zero _)
    smul_add := fun _ _ _ ↦ ShiftDom.ext (smul_add _ _ _)
    add_smul := fun _ _ _ ↦ ShiftDom.ext (add_smul _ _ _)
    zero_smul := fun _ ↦ ShiftDom.ext (zero_smul _ _)
    norm_smul_le := (InnerProductSpace.Core.toNormedSpace (𝕜 := 𝕜)).norm_smul_le
    norm_sq_eq_re_inner x := Real.sq_sqrt ((mul_nonneg (sub_pos.mpr hμ).le (sq_nonneg _)).trans
      (mul_norm_sq_le_re_shiftInner x))
    conj_inner_symm := (shiftCore t hsym hlow μ hμ).conj_inner_symm
    add_left := (shiftCore t hsym hlow μ hμ).add_left
    smul_left := (shiftCore t hsym hlow μ hμ).smul_left }

theorem re_shiftInner_self_eq {t : SesquilinearForm 𝕜 E} {γ : ℝ}
    {hsym : t.IsSymmetric} {hlow : t.IsLowerBounded γ} {μ : ℝ} {hμ : μ < γ}
    (x : ShiftDom t hsym hlow μ hμ) :
    ‖x‖ ^ 2 = RCLike.re (t.toFun x.val x.val) - μ * ‖(x.val : E)‖ ^ 2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜) x]; change RCLike.re (shiftInner x x) = _
  rw [shiftInner, map_sub, RCLike.re_ofReal_mul, ← InnerProductSpace.norm_sq_eq_re_inner]

theorem shiftInner_zero_eq {t : SesquilinearForm 𝕜 E} {γ : ℝ}
    {hsym : t.IsSymmetric} {hlow : t.IsLowerBounded γ} {hγ : 0 < γ}
    (x y : ShiftDom t hsym hlow 0 hγ) :
    ⟪x, y⟫_𝕜 = t.toFun y.val x.val := by
  change t.toFun y.val x.val - ((0 : ℝ) : 𝕜) * ⟪(x.val : E), (y.val : E)⟫_𝕜 = _
  simp only [RCLike.ofReal_zero, zero_mul, sub_zero]

/-- Continuous inclusion from `ShiftDom t hsym hlow μ hμ` into `E`. -/
@[expose] def shiftIncl {t : SesquilinearForm 𝕜 E} {γ : ℝ}
    (hsym : t.IsSymmetric) (hlow : t.IsLowerBounded γ) (μ : ℝ) (hμ : μ < γ) :
    ShiftDom t hsym hlow μ hμ →L[𝕜] E :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ (x.val : E), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (Real.sqrt (γ - μ))⁻¹ (fun x ↦ by
      have hpos : 0 < γ - μ := sub_pos.mpr hμ
      change ‖(x.val : E)‖ ≤ (Real.sqrt (γ - μ))⁻¹ * ‖x‖
      rw [inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr hpos)]
      refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
      rw [mul_pow, Real.sq_sqrt hpos.le, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜) x, mul_comm]
      exact mul_norm_sq_le_re_shiftInner x)

theorem tendsto_prod_norm_sq_sub {α : Type*} [NormedAddCommGroup α]
    {f : ℕ → α} {x : α} (hf : Tendsto f atTop (nhds x)) :
    Tendsto (fun p : ℕ × ℕ ↦ ‖f p.1 - f p.2‖ ^ 2) atTop (nhds 0) := by
  rw [← Filter.prod_atTop_atTop_eq (α := ℕ) (β := ℕ)]
  have hsub : Tendsto (fun p : ℕ × ℕ ↦ f p.1 - f p.2) (atTop ×ˢ atTop) (nhds (x - x)) :=
    (hf.comp tendsto_fst).sub (hf.comp tendsto_snd)
  rw [sub_self] at hsub; simpa only [norm_zero, zero_pow two_ne_zero] using (hsub.norm).pow 2

private theorem tendsto_of_tendsto_sq {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (hf : Tendsto (fun i ↦ f i ^ 2) l (nhds 0)) (hnonneg : ∀ i, 0 ≤ f i) :
    Tendsto f l (nhds 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp hf
  rw [Real.sqrt_zero] at h; exact h.congr fun i ↦ Real.sqrt_sq (hnonneg i)

theorem cauchySeq_shiftDom_of_convergesTo {t : SesquilinearForm 𝕜 E} {γ : ℝ}
    (hsym : t.IsSymmetric) (hlow : t.IsLowerBounded γ) (μ : ℝ) (hμ : μ < γ)
    {u : ℕ → t.domain} {x : E} (hu : t.ConvergesTo u x) :
    CauchySeq (fun n ↦ (⟨u n⟩ : ShiftDom t hsym hlow μ hμ)) := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have hsub := hu.2.sub ((tendsto_prod_norm_sq_sub hu.1).const_mul μ)
  rw [mul_zero, sub_zero] at hsub
  refine tendsto_of_tendsto_sq (hsub.congr fun p ↦ ?_) (fun _ ↦ dist_nonneg)
  rw [dist_eq_norm, re_shiftInner_self_eq (⟨u p.1⟩ - ⟨u p.2⟩)]; rfl

theorem convergesTo_of_tendsto_shiftDom {t : SesquilinearForm 𝕜 E} {γ : ℝ}
    (hsym : t.IsSymmetric) (hlow : t.IsLowerBounded γ) (μ : ℝ) (hμ : μ < γ)
    {u : ℕ → t.domain} {x : t.domain}
    (hu : Tendsto (fun n ↦ (⟨u n⟩ : ShiftDom t hsym hlow μ hμ)) atTop (nhds ⟨x⟩)) :
    t.ConvergesTo u (x : E) := by
  have huE : Tendsto (fun n ↦ (u n : E)) atTop (nhds (x : E)) :=
    (shiftIncl hsym hlow μ hμ).continuous.continuousAt.tendsto.comp hu
  refine ⟨huE, ?_⟩
  have hd : Tendsto (fun p : ℕ × ℕ ↦
      dist (⟨u p.1⟩ : ShiftDom t hsym hlow μ hμ) ⟨u p.2⟩ ^ 2) atTop (nhds 0) := by
    simpa only [zero_pow two_ne_zero] using
      (cauchySeq_iff_tendsto_dist_atTop_0.mp hu.cauchySeq).pow 2
  have hadd := hd.add ((tendsto_prod_norm_sq_sub huE).const_mul μ); rw [mul_zero, add_zero] at hadd
  refine hadd.congr fun p ↦ ?_
  rw [dist_eq_norm, re_shiftInner_self_eq (⟨u p.1⟩ - ⟨u p.2⟩)]
  have hval : ((⟨u p.1⟩ - ⟨u p.2⟩ : ShiftDom t hsym hlow μ hμ).val) = u p.1 - u p.2 := rfl
  rw [hval, Submodule.coe_sub]; ring

theorem tendsto_shiftDom_of_convergesTo {t : SesquilinearForm 𝕜 E} {γ : ℝ}
    (hcl : t.IsClosed) (hsym : t.IsSymmetric) (hlow : t.IsLowerBounded γ) (μ : ℝ) (hμ : μ < γ)
    {u : ℕ → t.domain} {x : t.domain} (hu : t.ConvergesTo u (x : E)) :
    Tendsto (fun n ↦ (⟨u n⟩ : ShiftDom t hsym hlow μ hμ)) atTop (nhds ⟨x⟩) := by
  obtain ⟨hx', hlim⟩ := hcl u (x : E) hu
  have hx_eq : (⟨(x : E), hx'⟩ : t.domain) = x := Subtype.ext rfl
  rw [hx_eq] at hlim; rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun n ↦ ‖(u n : E) - (x : E)‖ ^ 2) atTop (nhds 0) := by
    simpa only [sub_self, norm_zero, zero_pow two_ne_zero] using
      ((hu.1.sub_const (x : E)).norm).pow 2
  have hsub := hlim.sub (h1.const_mul μ); rw [mul_zero, sub_zero] at hsub
  refine tendsto_of_tendsto_sq (hsub.congr fun n ↦ ?_) (fun _ ↦ norm_nonneg _)
  exact (re_shiftInner_self_eq ((⟨u n⟩ : ShiftDom t hsym hlow μ hμ) - ⟨x⟩)).symm

/-- Sum of two `t`-convergent sequences `t`-converges to the sum of their limits. -/
theorem convergesTo_add {t : SesquilinearForm 𝕜 E} {γ : ℝ}
    (hsym : t.IsSymmetric) (hlow : t.IsLowerBounded γ)
    {u v : ℕ → t.domain} {x y : E} (hu : t.ConvergesTo u x) (hv : t.ConvergesTo v y) :
    t.ConvergesTo (fun n ↦ u n + v n) (x + y) := by
  refine ⟨hu.1.add hv.1, ?_⟩
  have hcauchy := (cauchySeq_shiftDom_of_convergesTo hsym hlow (γ - 1) (sub_one_lt γ) hu).add
    (cauchySeq_shiftDom_of_convergesTo hsym hlow (γ - 1) (sub_one_lt γ) hv)
  have hdist0 := (cauchySeq_iff_tendsto_dist_atTop_0.mp hcauchy).pow 2
  rw [zero_pow two_ne_zero] at hdist0
  have hdist : Tendsto (fun p : ℕ × ℕ ↦
      dist (⟨u p.1 + v p.1⟩ : ShiftDom t hsym hlow (γ - 1) (sub_one_lt γ))
        ⟨u p.2 + v p.2⟩ ^ 2) atTop (nhds 0) := hdist0
  have hadd := hdist.add ((tendsto_prod_norm_sq_sub (hu.1.add hv.1)).const_mul (γ - 1))
  rw [mul_zero, add_zero] at hadd
  refine hadd.congr fun p ↦ ?_
  rw [dist_eq_norm, re_shiftInner_self_eq (⟨u p.1 + v p.1⟩ - ⟨u p.2 + v p.2⟩)]
  have hval : (⟨u p.1 + v p.1⟩ - ⟨u p.2 + v p.2⟩ :
      ShiftDom t hsym hlow (γ - 1) (sub_one_lt γ)).val = (u p.1 + v p.1) - (u p.2 + v p.2) := rfl
  rw [hval]; simp only [Submodule.coe_sub, Submodule.coe_add]; ring

/-- Scalar multiple of a `t`-convergent sequence `t`-converges to the scaled limit. -/
theorem convergesTo_smul {t : SesquilinearForm 𝕜 E}
    (c : 𝕜) {u : ℕ → t.domain} {x : E} (hu : t.ConvergesTo u x) :
    t.ConvergesTo (fun n ↦ c • u n) (c • x) := by
  refine ⟨hu.1.const_smul c, ?_⟩
  have h1 : Tendsto (fun p : ℕ × ℕ ↦
      ‖c‖ ^ 2 * RCLike.re (t.toFun (u p.1 - u p.2) (u p.1 - u p.2))) atTop (nhds 0) := by
    simpa only [mul_zero] using hu.2.const_mul (‖c‖ ^ 2)
  refine h1.congr fun p ↦ ?_
  have hsub : c • u p.1 - c • u p.2 = c • (u p.1 - u p.2) := (smul_sub c (u p.1) (u p.2)).symm
  rw [hsub, ← coe_apply, ← coe_apply, apply_smul_left, apply_smul_right, ← mul_assoc,
    RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.re_ofReal_mul]

/-- Every constant sequence in `t.domain` `t`-converges to itself. -/
theorem convergesTo_const (t : SesquilinearForm 𝕜 E) (x : t.domain) :
    t.ConvergesTo (fun _ ↦ x) (x : E) :=
  ⟨tendsto_const_nhds, by simp only [sub_self, map_zero, tendsto_const_nhds]⟩

section

variable [CompleteSpace E]

/-- Completeness of `ShiftDom` when `E` is complete and `t` is closed. -/
theorem completeSpace_shiftDom {t : SesquilinearForm 𝕜 E} {γ : ℝ}
    (hcl : t.IsClosed) (hsym : t.IsSymmetric) (hlow : t.IsLowerBounded γ) (μ : ℝ) (hμ : μ < γ) :
    CompleteSpace (ShiftDom t hsym hlow μ hμ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨x, hxH⟩ := cauchySeq_tendsto_of_complete
    ((shiftIncl hsym hlow μ hμ).uniformContinuous.comp_cauchySeq hu)
  have hxH' : Tendsto (fun n ↦ ((u n).val : E)) atTop (nhds x) := hxH
  have hd : Tendsto (fun p : ℕ × ℕ ↦ dist (u p.1) (u p.2) ^ 2) atTop (nhds 0) := by
    simpa only [zero_pow two_ne_zero] using (cauchySeq_iff_tendsto_dist_atTop_0.mp hu).pow 2
  have hadd := hd.add ((tendsto_prod_norm_sq_sub hxH').const_mul μ); rw [mul_zero, add_zero] at hadd
  have huQ : Tendsto (fun p : ℕ × ℕ ↦
      RCLike.re (t.toFun ((u p.1).val - (u p.2).val) ((u p.1).val - (u p.2).val)))
      atTop (nhds 0) :=
    hadd.congr fun p ↦ by
      rw [dist_eq_norm, re_shiftInner_self_eq (u p.1 - u p.2)]
      have hval : (u p.1 - u p.2).val = (u p.1).val - (u p.2).val := rfl
      rw [hval, Submodule.coe_sub]; ring
  obtain ⟨hx_mem, _⟩ := hcl (fun n ↦ (u n).val) x ⟨hxH', huQ⟩
  exact ⟨⟨⟨x, hx_mem⟩⟩, tendsto_shiftDom_of_convergesTo hcl hsym hlow μ hμ ⟨hxH', huQ⟩⟩

end

section CompletionClosure

variable [CompleteSpace E]

private abbrev FormCompl (t : SesquilinearForm 𝕜 E) {γ : ℝ}
    (hsym : t.IsSymmetric) (hlow : t.IsLowerBounded γ) :=
  UniformSpace.Completion (ShiftDom t hsym hlow (γ - 1) (sub_one_lt γ))

private noncomputable abbrev formComplIncl (t : SesquilinearForm 𝕜 E) {γ : ℝ}
    (hsym : t.IsSymmetric) (hlow : t.IsLowerBounded γ) : FormCompl t hsym hlow →L[𝕜] E :=
  (shiftIncl hsym hlow (γ - 1) (sub_one_lt γ)).fromCompletion

private theorem convergesTo_of_tendsto_completion {t : SesquilinearForm 𝕜 E} {γ : ℝ}
    (hsym : t.IsSymmetric) (hlow : t.IsLowerBounded γ)
    {w : ℕ → ShiftDom t hsym hlow (γ - 1) (sub_one_lt γ)} {e : FormCompl t hsym hlow}
    (hw : Tendsto (fun n ↦ (w n : FormCompl t hsym hlow)) atTop (nhds e)) :
    t.ConvergesTo (fun n ↦ (w n).val) (formComplIncl t hsym hlow e) := by
  have huE : Tendsto (fun n ↦ ((w n).val : E)) atTop (nhds (formComplIncl t hsym hlow e)) :=
    ((formComplIncl t hsym hlow).continuous.continuousAt.tendsto.comp hw).congr fun n ↦
      ContinuousLinearMap.fromCompletion_apply_coe (shiftIncl hsym hlow (γ - 1) (sub_one_lt γ))
        (w n)
  refine ⟨huE, ?_⟩
  have hsum := (tendsto_prod_norm_sq_sub hw).add ((tendsto_prod_norm_sq_sub huE).const_mul (γ - 1))
  rw [mul_zero, add_zero] at hsum
  refine hsum.congr fun p ↦ ?_
  have hcoe : (w p.1 : FormCompl t hsym hlow) - (w p.2 : FormCompl t hsym hlow) =
      ((w p.1 - w p.2 : ShiftDom t hsym hlow (γ - 1) (sub_one_lt γ)) : FormCompl t hsym hlow) :=
    (UniformSpace.Completion.coe_sub (w p.1) (w p.2)).symm
  rw [hcoe, UniformSpace.Completion.norm_coe, re_shiftInner_self_eq (w p.1 - w p.2)]
  have hval : (w p.1 - w p.2).val = (w p.1).val - (w p.2).val := rfl
  rw [hval, Submodule.coe_sub]; ring

private theorem exists_completion_limit_of_convergesTo {t : SesquilinearForm 𝕜 E} {γ : ℝ}
    (hsym : t.IsSymmetric) (hlow : t.IsLowerBounded γ)
    {u : ℕ → t.domain} {x : E} (hu : t.ConvergesTo u x) :
    ∃ e : FormCompl t hsym hlow,
      Tendsto (fun n ↦ ((⟨u n⟩ : ShiftDom t hsym hlow (γ - 1) (sub_one_lt γ)) :
        FormCompl t hsym hlow)) atTop (nhds e) ∧
      formComplIncl t hsym hlow e = x := by
  obtain ⟨e, he⟩ := cauchySeq_tendsto_of_complete
    (UniformSpace.Completion.coe_isometry.uniformContinuous.comp_cauchySeq
      (cauchySeq_shiftDom_of_convergesTo hsym hlow (γ - 1) (sub_one_lt γ) hu))
  have hcoe : Tendsto (fun n ↦ ((⟨u n⟩ : ShiftDom t hsym hlow (γ - 1) (sub_one_lt γ)) :
      FormCompl t hsym hlow)) atTop (nhds e) := he
  exact ⟨e, hcoe, tendsto_nhds_unique
    ((formComplIncl t hsym hlow).continuous.continuousAt.tendsto.comp hcoe)
    (hu.1.congr fun n ↦ (ContinuousLinearMap.fromCompletion_apply_coe
      (shiftIncl hsym hlow (γ - 1) (sub_one_lt γ)) ⟨u n⟩).symm)⟩

private theorem injective_formEmbed {t : SesquilinearForm 𝕜 E} {γ : ℝ}
    (hsym : t.IsSymmetric) (hlow : t.IsLowerBounded γ) (hcl : t.IsClosable) :
    Function.Injective (formComplIncl t hsym hlow) := by
  rw [injective_iff_map_eq_zero]; intro e he0
  obtain ⟨seq, hseq_mem, hseq_tend⟩ :=
    mem_closure_iff_seq_limit.mp (UniformSpace.Completion.denseRange_coe e)
  choose w hw using hseq_mem
  have hw_tend : Tendsto (fun n ↦ (w n : FormCompl t hsym hlow)) atTop (nhds e) :=
    hseq_tend.congr fun n ↦ (hw n).symm
  have hconv := convergesTo_of_tendsto_completion hsym hlow hw_tend
  rw [he0] at hconv
  have hnormE : Tendsto (fun n ↦ ‖(w n : FormCompl t hsym hlow)‖ ^ 2) atTop (nhds (‖e‖ ^ 2)) :=
    (hw_tend.norm).pow 2
  have hnormH : Tendsto (fun n ↦ ‖((w n).val : E)‖ ^ 2) atTop (nhds 0) := by
    simpa only [norm_zero, zero_pow two_ne_zero] using (hconv.1.norm).pow 2
  have hnorm0 : Tendsto (fun n ↦ ‖(w n : FormCompl t hsym hlow)‖ ^ 2) atTop (nhds 0) := by
    have hsub := (hcl (fun n ↦ (w n).val) hconv).sub (hnormH.const_mul (γ - 1))
    rw [mul_zero, sub_zero] at hsub
    refine hsub.congr fun n ↦ ?_
    rw [UniformSpace.Completion.norm_coe, re_shiftInner_self_eq (w n)]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique hnormE hnorm0))

private theorem tendsto_apply_of_convergesTo {t : SesquilinearForm 𝕜 E} {γ : ℝ}
    (hsym : t.IsSymmetric) (hlow : t.IsLowerBounded γ)
    {u v : ℕ → t.domain} {x y : E} (hu : t.ConvergesTo u x) (hv : t.ConvergesTo v y) :
    ∃ L : 𝕜, Tendsto (fun n ↦ t.toFun (u n) (v n)) atTop (nhds L) ∧
      ∀ eu ev : FormCompl t hsym hlow,
        Tendsto (fun n ↦ ((⟨u n⟩ : ShiftDom t hsym hlow (γ - 1) (sub_one_lt γ)) :
          FormCompl t hsym hlow)) atTop (nhds eu) →
        Tendsto (fun n ↦ ((⟨v n⟩ : ShiftDom t hsym hlow (γ - 1) (sub_one_lt γ)) :
          FormCompl t hsym hlow)) atTop (nhds ev) →
        L = ⟪ev, eu⟫_𝕜 + ((γ - 1 : ℝ) : 𝕜) * ⟪y, x⟫_𝕜 := by
  obtain ⟨eu₀, heu₀, _⟩ := exists_completion_limit_of_convergesTo hsym hlow hu
  obtain ⟨ev₀, hev₀, _⟩ := exists_completion_limit_of_convergesTo hsym hlow hv
  refine ⟨⟪ev₀, eu₀⟫_𝕜 + ((γ - 1 : ℝ) : 𝕜) * ⟪y, x⟫_𝕜, ?_, fun eu ev heu hev ↦ ?_⟩
  · refine ((hev₀.inner heu₀).add ((hv.1.inner hu.1).const_mul ((γ - 1 : ℝ) : 𝕜))).congr fun n ↦ ?_
    rw [UniformSpace.Completion.inner_coe]
    change shiftInner ⟨v n⟩ ⟨u n⟩ + ((γ - 1 : ℝ) : 𝕜) * ⟪(v n : E), (u n : E)⟫_𝕜 =
      t.toFun (u n) (v n)
    rw [shiftInner]; ring
  · rw [tendsto_nhds_unique heu₀ heu, tendsto_nhds_unique hev₀ hev]

theorem limUnder_apply_eq_of_convergesTo {t : SesquilinearForm 𝕜 E} {γ : ℝ}
    (hsym : t.IsSymmetric) (hlow : t.IsLowerBounded γ) (hcl : t.IsClosable)
    {u₁ u₂ v₁ v₂ : ℕ → t.domain} {x y : E}
    (hu₁ : t.ConvergesTo u₁ x) (hu₂ : t.ConvergesTo u₂ x)
    (hv₁ : t.ConvergesTo v₁ y) (hv₂ : t.ConvergesTo v₂ y) :
    Tendsto (fun n ↦ t.toFun (u₁ n) (v₁ n)) atTop
      (nhds (limUnder atTop (fun n ↦ t.toFun (u₂ n) (v₂ n)))) := by
  obtain ⟨eu₁, heu₁, hφu₁⟩ := exists_completion_limit_of_convergesTo hsym hlow hu₁
  obtain ⟨eu₂, heu₂, hφu₂⟩ := exists_completion_limit_of_convergesTo hsym hlow hu₂
  obtain ⟨ev₁, hev₁, hφv₁⟩ := exists_completion_limit_of_convergesTo hsym hlow hv₁
  obtain ⟨ev₂, hev₂, hφv₂⟩ := exists_completion_limit_of_convergesTo hsym hlow hv₂
  have hinj := injective_formEmbed hsym hlow hcl
  obtain ⟨L₁, hL₁, hform₁⟩ := tendsto_apply_of_convergesTo hsym hlow hu₁ hv₁
  obtain ⟨L₂, hL₂, hform₂⟩ := tendsto_apply_of_convergesTo hsym hlow hu₂ hv₂
  have hL_eq : L₁ = L₂ := by
    rw [hform₁ eu₁ ev₁ heu₁ hev₁, hform₂ eu₂ ev₂ heu₂ hev₂,
      hinj (hφu₁.trans hφu₂.symm), hinj (hφv₁.trans hφv₂.symm)]
  rw [hL₂.limUnder_eq, ← hL_eq]; exact hL₁

/-- Limit invariance for chosen approximating sequences in `closureOfSymmetric`. -/
private theorem limUnder_choose_eq {t : SesquilinearForm 𝕜 E} {γ : ℝ}
    (hsym : t.IsSymmetric) (hlow : t.IsLowerBounded γ) (hcl : t.IsClosable)
    {u v : ℕ → t.domain} {x y : E} (hu : t.ConvergesTo u x) (hv : t.ConvergesTo v y)
    (hx : ∃ w, t.ConvergesTo w x) (hy : ∃ w, t.ConvergesTo w y) :
    limUnder atTop (fun n ↦ t.toFun (Classical.choose hx n) (Classical.choose hy n)) =
      limUnder atTop (fun n ↦ t.toFun (u n) (v n)) :=
  (limUnder_apply_eq_of_convergesTo hsym hlow hcl hu (Classical.choose_spec hx)
    hv (Classical.choose_spec hy)).limUnder_eq.symm

/-- Right additivity of the limit defining `closureOfSymmetric`. -/
private theorem closureOfSymmetric_map_add_right {t : SesquilinearForm 𝕜 E} {γ : ℝ}
    (hsym : t.IsSymmetric) (hlow : t.IsLowerBounded γ) (hcl : t.IsClosable)
    {x y₁ y₂ : E} (hx : ∃ u, t.ConvergesTo u x)
    (hy₁ : ∃ u, t.ConvergesTo u y₁) (hy₂ : ∃ u, t.ConvergesTo u y₂) :
    limUnder atTop (fun n ↦ t.toFun (Classical.choose hx n)
      (Classical.choose (⟨fun n ↦ Classical.choose hy₁ n + Classical.choose hy₂ n,
        convergesTo_add hsym hlow (Classical.choose_spec hy₁) (Classical.choose_spec hy₂)⟩ :
          ∃ u, t.ConvergesTo u (y₁ + y₂)) n)) =
      limUnder atTop (fun n ↦ t.toFun (Classical.choose hx n) (Classical.choose hy₁ n)) +
      limUnder atTop (fun n ↦ t.toFun (Classical.choose hx n) (Classical.choose hy₂ n)) := by
  rw [limUnder_choose_eq hsym hlow hcl (Classical.choose_spec hx)
    (convergesTo_add hsym hlow (Classical.choose_spec hy₁) (Classical.choose_spec hy₂))]
  have h1 := limUnder_apply_eq_of_convergesTo hsym hlow hcl
    (Classical.choose_spec hx) (Classical.choose_spec hx)
    (Classical.choose_spec hy₁) (Classical.choose_spec hy₁)
  have h2 := limUnder_apply_eq_of_convergesTo hsym hlow hcl
    (Classical.choose_spec hx) (Classical.choose_spec hx)
    (Classical.choose_spec hy₂) (Classical.choose_spec hy₂)
  have h12 := Filter.Tendsto.add h1 h2
  exact tendsto_nhds_unique
    (limUnder_apply_eq_of_convergesTo hsym hlow hcl
      (Classical.choose_spec hx) (Classical.choose_spec hx)
      (convergesTo_add hsym hlow (Classical.choose_spec hy₁) (Classical.choose_spec hy₂))
      (convergesTo_add hsym hlow (Classical.choose_spec hy₁) (Classical.choose_spec hy₂)))
    (h12.congr fun n ↦
      ((t.toFun (Classical.choose hx n)).map_add
        (Classical.choose hy₁ n) (Classical.choose hy₂ n)).symm)

/-- Right conjugate-homogeneity of the limit defining `closureOfSymmetric`. -/
private theorem closureOfSymmetric_map_smul_right {t : SesquilinearForm 𝕜 E} {γ : ℝ}
    (hsym : t.IsSymmetric) (hlow : t.IsLowerBounded γ) (hcl : t.IsClosable)
    (c : 𝕜) {x y : E} (hx : ∃ u, t.ConvergesTo u x) (hy : ∃ u, t.ConvergesTo u y) :
    limUnder atTop (fun n ↦ t.toFun (Classical.choose hx n)
      (Classical.choose (⟨fun n ↦ c • Classical.choose hy n,
        convergesTo_smul c (Classical.choose_spec hy)⟩ : ∃ u, t.ConvergesTo u (c • y)) n)) =
      (starRingEnd 𝕜) c •
        limUnder atTop (fun n ↦ t.toFun (Classical.choose hx n) (Classical.choose hy n)) := by
  rw [limUnder_choose_eq hsym hlow hcl (Classical.choose_spec hx)
    (convergesTo_smul c (Classical.choose_spec hy))]
  have h1 := limUnder_apply_eq_of_convergesTo hsym hlow hcl
    (Classical.choose_spec hx) (Classical.choose_spec hx)
    (Classical.choose_spec hy) (Classical.choose_spec hy)
  have h1c := Filter.Tendsto.const_mul (starRingEnd 𝕜 c) h1
  exact tendsto_nhds_unique
    (limUnder_apply_eq_of_convergesTo hsym hlow hcl
      (Classical.choose_spec hx) (Classical.choose_spec hx)
      (convergesTo_smul c (Classical.choose_spec hy))
      (convergesTo_smul c (Classical.choose_spec hy)))
    (h1c.congr fun n ↦
      (map_smulₛₗ (t.toFun (Classical.choose hx n)) c (Classical.choose hy n)).symm)

/-- Left additivity of the limit defining `closureOfSymmetric`. -/
private theorem closureOfSymmetric_map_add_left {t : SesquilinearForm 𝕜 E} {γ : ℝ}
    (hsym : t.IsSymmetric) (hlow : t.IsLowerBounded γ) (hcl : t.IsClosable)
    {x₁ x₂ y : E} (hx₁ : ∃ u, t.ConvergesTo u x₁)
    (hx₂ : ∃ u, t.ConvergesTo u x₂) (hy : ∃ u, t.ConvergesTo u y) :
    limUnder atTop (fun n ↦ t.toFun
      (Classical.choose (⟨fun n ↦ Classical.choose hx₁ n + Classical.choose hx₂ n,
        convergesTo_add hsym hlow (Classical.choose_spec hx₁) (Classical.choose_spec hx₂)⟩ :
          ∃ u, t.ConvergesTo u (x₁ + x₂)) n)
      (Classical.choose hy n)) =
      limUnder atTop (fun n ↦ t.toFun (Classical.choose hx₁ n) (Classical.choose hy n)) +
      limUnder atTop (fun n ↦ t.toFun (Classical.choose hx₂ n) (Classical.choose hy n)) := by
  rw [limUnder_choose_eq hsym hlow hcl
    (convergesTo_add hsym hlow (Classical.choose_spec hx₁) (Classical.choose_spec hx₂))
    (Classical.choose_spec hy)]
  have h1 := limUnder_apply_eq_of_convergesTo hsym hlow hcl
    (Classical.choose_spec hx₁) (Classical.choose_spec hx₁)
    (Classical.choose_spec hy) (Classical.choose_spec hy)
  have h2 := limUnder_apply_eq_of_convergesTo hsym hlow hcl
    (Classical.choose_spec hx₂) (Classical.choose_spec hx₂)
    (Classical.choose_spec hy) (Classical.choose_spec hy)
  have h12 := Filter.Tendsto.add h1 h2
  exact tendsto_nhds_unique
    (limUnder_apply_eq_of_convergesTo hsym hlow hcl
      (convergesTo_add hsym hlow (Classical.choose_spec hx₁) (Classical.choose_spec hx₂))
      (convergesTo_add hsym hlow (Classical.choose_spec hx₁) (Classical.choose_spec hx₂))
      (Classical.choose_spec hy) (Classical.choose_spec hy))
    (h12.congr fun n ↦
      (DFunLike.congr_fun
        (t.toFun.map_add (Classical.choose hx₁ n) (Classical.choose hx₂ n))
        (Classical.choose hy n)).symm)

/-- Left linearity of the limit defining `closureOfSymmetric`. -/
private theorem closureOfSymmetric_map_smul_left {t : SesquilinearForm 𝕜 E} {γ : ℝ}
    (hsym : t.IsSymmetric) (hlow : t.IsLowerBounded γ) (hcl : t.IsClosable)
    (c : 𝕜) {x y : E} (hx : ∃ u, t.ConvergesTo u x) (hy : ∃ u, t.ConvergesTo u y) :
    limUnder atTop (fun n ↦ t.toFun
      (Classical.choose (⟨fun n ↦ c • Classical.choose hx n,
        convergesTo_smul c (Classical.choose_spec hx)⟩ : ∃ u, t.ConvergesTo u (c • x)) n)
      (Classical.choose hy n)) =
      c • limUnder atTop (fun n ↦ t.toFun (Classical.choose hx n) (Classical.choose hy n)) := by
  rw [limUnder_choose_eq hsym hlow hcl
    (convergesTo_smul c (Classical.choose_spec hx)) (Classical.choose_spec hy)]
  have h1 := limUnder_apply_eq_of_convergesTo hsym hlow hcl
    (Classical.choose_spec hx) (Classical.choose_spec hx)
    (Classical.choose_spec hy) (Classical.choose_spec hy)
  have h1c := Filter.Tendsto.const_mul c h1
  exact tendsto_nhds_unique
    (limUnder_apply_eq_of_convergesTo hsym hlow hcl
      (convergesTo_smul c (Classical.choose_spec hx))
      (convergesTo_smul c (Classical.choose_spec hx))
      (Classical.choose_spec hy) (Classical.choose_spec hy))
    (h1c.congr fun n ↦
      (DFunLike.congr_fun (t.toFun.map_smul c (Classical.choose hx n))
        (Classical.choose hy n)).symm)

/-- **Kato's closability theorem (general `RCLike` symmetric form).** -/
def closureOfSymmetric (t : SesquilinearForm 𝕜 E) {γ : ℝ}
    (hsym : t.IsSymmetric) (hlow : t.IsLowerBounded γ) (hcl : t.IsClosable) :
    SesquilinearForm 𝕜 E where
  domain :=
    { carrier := {x : E | ∃ u : ℕ → t.domain, t.ConvergesTo u x}
      zero_mem' := ⟨fun _ ↦ 0, convergesTo_const t 0⟩
      add_mem' := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ⟨fun n ↦ u n + v n, convergesTo_add hsym hlow hu hv⟩
      smul_mem' := fun c _ ⟨u, hu⟩ ↦ ⟨fun n ↦ c • u n, convergesTo_smul c hu⟩ }
  toFun :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            limUnder atTop (fun n ↦ t.toFun (Classical.choose x.2 n) (Classical.choose y.2 n))
          map_add' := fun y₁ y₂ ↦ closureOfSymmetric_map_add_right hsym hlow hcl x.2 y₁.2 y₂.2
          map_smul' := fun c y ↦ closureOfSymmetric_map_smul_right hsym hlow hcl c x.2 y.2 }
      map_add' := fun x₁ x₂ ↦ by
        ext y; simp only [LinearMap.add_apply]
        exact closureOfSymmetric_map_add_left hsym hlow hcl x₁.2 x₂.2 y.2
      map_smul' := fun c x ↦ by
        ext y; simp only [RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul]
        exact closureOfSymmetric_map_smul_left hsym hlow hcl c x.2 y.2 }

/-- Membership characterization for the domain of `closureOfSymmetric`. -/
@[grind =]
theorem mem_closureOfSymmetric_domain_iff {t : SesquilinearForm 𝕜 E} {γ : ℝ}
    {hsym : t.IsSymmetric} {hlow : t.IsLowerBounded γ} {hcl : t.IsClosable} {x : E} :
    x ∈ (t.closureOfSymmetric hsym hlow hcl).domain ↔
      ∃ u : ℕ → t.domain, t.ConvergesTo u x := by
  dsimp only [closureOfSymmetric]; rfl

theorem closureOfSymmetric_apply {t : SesquilinearForm 𝕜 E} {γ : ℝ}
    (hsym : t.IsSymmetric) (hlow : t.IsLowerBounded γ) (hcl : t.IsClosable)
    {u v : ℕ → t.domain} {x y : E} (hu : t.ConvergesTo u x) (hv : t.ConvergesTo v y) :
    Tendsto (fun n ↦ t.toFun (u n) (v n)) atTop
      (nhds ((t.closureOfSymmetric hsym hlow hcl).toFun
        ⟨x, mem_closureOfSymmetric_domain_iff.mpr ⟨u, hu⟩⟩
        ⟨y, mem_closureOfSymmetric_domain_iff.mpr ⟨v, hv⟩⟩)) := by
  have hx : ∃ w, t.ConvergesTo w x :=
    (mem_closureOfSymmetric_domain_iff (t := t) (hsym := hsym) (hlow := hlow) (hcl := hcl)).mpr
      ⟨u, hu⟩
  have hy : ∃ w, t.ConvergesTo w y :=
    (mem_closureOfSymmetric_domain_iff (t := t) (hsym := hsym) (hlow := hlow) (hcl := hcl)).mpr
      ⟨v, hv⟩
  exact limUnder_apply_eq_of_convergesTo hsym hlow hcl hu (Classical.choose_spec hx)
    hv (Classical.choose_spec hy)

theorem le_closureOfSymmetric (t : SesquilinearForm 𝕜 E) {γ : ℝ}
    (hsym : t.IsSymmetric) (hlow : t.IsLowerBounded γ) (hcl : t.IsClosable) :
    t ≤ t.closureOfSymmetric hsym hlow hcl :=
  ⟨fun x hx ↦ mem_closureOfSymmetric_domain_iff.mpr ⟨fun _ ↦ ⟨x, hx⟩, convergesTo_const t ⟨x, hx⟩⟩,
    fun x y ↦ tendsto_nhds_unique tendsto_const_nhds
      (closureOfSymmetric_apply hsym hlow hcl (convergesTo_const t x) (convergesTo_const t y))⟩

theorem isSymmetric_closureOfSymmetric {t : SesquilinearForm 𝕜 E} {γ : ℝ}
    (hsym : t.IsSymmetric) (hlow : t.IsLowerBounded γ) (hcl : t.IsClosable) :
    (t.closureOfSymmetric hsym hlow hcl).IsSymmetric := by
  intro x y
  obtain ⟨u, hu⟩ := mem_closureOfSymmetric_domain_iff.mp x.2
  obtain ⟨v, hv⟩ := mem_closureOfSymmetric_domain_iff.mp y.2
  have hx_eq : x = ⟨(x : E), mem_closureOfSymmetric_domain_iff.mpr ⟨u, hu⟩⟩ := Subtype.ext rfl
  have hy_eq : y = ⟨(y : E), mem_closureOfSymmetric_domain_iff.mpr ⟨v, hv⟩⟩ := Subtype.ext rfl
  rw [hx_eq, hy_eq]
  have h1 := ((continuous_star.tendsto _).comp
    (closureOfSymmetric_apply hsym hlow hcl hu hv)).congr fun n ↦ hsym (u n) (v n)
  exact tendsto_nhds_unique h1 (closureOfSymmetric_apply hsym hlow hcl hv hu)

theorem isLowerBounded_closureOfSymmetric {t : SesquilinearForm 𝕜 E} {γ : ℝ}
    (hsym : t.IsSymmetric) (hlow : t.IsLowerBounded γ) (hcl : t.IsClosable) :
    (t.closureOfSymmetric hsym hlow hcl).IsLowerBounded γ := by
  refine ⟨(isSymmetric_closureOfSymmetric hsym hlow hcl).isHermitian, fun x ↦ ?_⟩
  obtain ⟨u, hu⟩ := mem_closureOfSymmetric_domain_iff.mp x.2
  have hx_eq : x = ⟨(x : E), mem_closureOfSymmetric_domain_iff.mpr ⟨u, hu⟩⟩ := Subtype.ext rfl
  rw [hx_eq]
  exact le_of_tendsto_of_tendsto (((hu.1.norm).pow 2).const_mul γ)
    ((RCLike.continuous_re.tendsto _).comp (closureOfSymmetric_apply hsym hlow hcl hu hu))
    (Eventually.of_forall fun n ↦ hlow.le_re (u n))

theorem isClosed_closureOfSymmetric {t : SesquilinearForm 𝕜 E} {γ : ℝ}
    (hsym : t.IsSymmetric) (hlow : t.IsLowerBounded γ) (hcl : t.IsClosable) :
    (t.closureOfSymmetric hsym hlow hcl).IsClosed := by
  let tbar := t.closureOfSymmetric hsym hlow hcl
  have hinj := injective_formEmbed hsym hlow hcl
  have hrep : ∀ z : tbar.domain, ∃ e : FormCompl t hsym hlow,
      formComplIncl t hsym hlow e = (z : E) ∧
      ∀ w : tbar.domain, ∀ ew : FormCompl t hsym hlow, formComplIncl t hsym hlow ew = (w : E) →
        tbar.toFun z w = ⟪ew, e⟫_𝕜 + ((γ - 1 : ℝ) : 𝕜) * ⟪(w : E), (z : E)⟫_𝕜 := by
    intro z
    obtain ⟨u, hu⟩ := mem_closureOfSymmetric_domain_iff.mp z.2
    obtain ⟨eu, heu, hφu⟩ := exists_completion_limit_of_convergesTo hsym hlow hu
    refine ⟨eu, hφu, fun w ew hφw ↦ ?_⟩
    obtain ⟨v, hv⟩ := mem_closureOfSymmetric_domain_iff.mp w.2
    obtain ⟨ev, hev, hφv⟩ := exists_completion_limit_of_convergesTo hsym hlow hv
    obtain ⟨L, hL, hform⟩ := tendsto_apply_of_convergesTo hsym hlow hu hv
    have hz_eq : z = ⟨(z : E), mem_closureOfSymmetric_domain_iff.mpr ⟨u, hu⟩⟩ := Subtype.ext rfl
    have hw_eq : w = ⟨(w : E), mem_closureOfSymmetric_domain_iff.mpr ⟨v, hv⟩⟩ := Subtype.ext rfl
    have happ : tbar.toFun z w = L := by
      rw [hz_eq, hw_eq]
      exact tendsto_nhds_unique (closureOfSymmetric_apply hsym hlow hcl hu hv) hL
    rw [happ, hform eu ev heu hev, hinj (hφv.trans hφw.symm)]
  intro w x hw; choose e heφ heform using hrep
  have hdiag_bar : ∀ (z : tbar.domain) (ez : FormCompl t hsym hlow),
      formComplIncl t hsym hlow ez = (z : E) →
      RCLike.re (tbar.toFun z z) = ‖ez‖ ^ 2 + (γ - 1) * ‖(z : E)‖ ^ 2 := fun z ez hφz ↦ by
    have hez : ez = e z := hinj (hφz.trans (heφ z).symm); subst hez
    rw [heform z z (e z) hφz, map_add, RCLike.re_ofReal_mul,
      ← InnerProductSpace.norm_sq_eq_re_inner, ← InnerProductSpace.norm_sq_eq_re_inner]
  let fw : ℕ → E := fun n ↦ (w n : E)
  have hfw : Tendsto fw atTop (nhds x) := hw.1
  let eseq : ℕ → FormCompl t hsym hlow := fun n ↦ e (w n)
  have heCauchy : CauchySeq eseq := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have hsub := hw.2.sub ((tendsto_prod_norm_sq_sub hfw).const_mul (γ - 1))
    rw [mul_zero, sub_zero] at hsub
    refine tendsto_of_tendsto_sq (hsub.congr fun p ↦ ?_) (fun _ ↦ dist_nonneg)
    have hφ_sub : formComplIncl t hsym hlow (eseq p.1 - eseq p.2) =
        ((w p.1 - w p.2 : tbar.domain) : E) := by rw [map_sub, heφ (w p.1), heφ (w p.2)]; rfl
    rw [dist_eq_norm, hdiag_bar (w p.1 - w p.2) (eseq p.1 - eseq p.2) hφ_sub, Submodule.coe_sub]
    dsimp only [eseq, fw]; ring
  obtain ⟨eLim, heLim⟩ := cauchySeq_tendsto_of_complete heCauchy
  have hx_eq : formComplIncl t hsym hlow eLim = x :=
    tendsto_nhds_unique ((formComplIncl t hsym hlow).continuous.continuousAt.tendsto.comp heLim)
      (hfw.congr fun n ↦ (heφ (w n)).symm)
  have hx_mem : x ∈ tbar.domain := by
    obtain ⟨seq, hseq_mem, hseq_tend⟩ :=
      mem_closure_iff_seq_limit.mp (UniformSpace.Completion.denseRange_coe eLim)
    choose u_dom hu_dom using hseq_mem
    have hconv := convergesTo_of_tendsto_completion hsym hlow
      (hseq_tend.congr fun n ↦ (hu_dom n).symm)
    rw [hx_eq] at hconv; exact mem_closureOfSymmetric_domain_iff.mpr ⟨fun n ↦ (u_dom n).val, hconv⟩
  refine ⟨hx_mem, ?_⟩
  have h1 : Tendsto (fun n ↦ ‖eseq n - eLim‖ ^ 2) atTop (nhds 0) := by
    simpa only [sub_self, norm_zero, zero_pow two_ne_zero] using ((heLim.sub_const eLim).norm).pow 2
  have h2 : Tendsto (fun n ↦ ‖fw n - x‖ ^ 2) atTop (nhds 0) := by
    simpa only [sub_self, norm_zero, zero_pow two_ne_zero] using ((hfw.sub_const x).norm).pow 2
  have hsum := h1.add (h2.const_mul (γ - 1)); rw [mul_zero, add_zero] at hsum
  refine hsum.congr fun n ↦ ?_
  have hφ_sub : formComplIncl t hsym hlow (eseq n - eLim) =
      ((w n - ⟨x, hx_mem⟩ : tbar.domain) : E) := by rw [map_sub, heφ (w n), hx_eq]; rfl
  exact (hdiag_bar (w n - ⟨x, hx_mem⟩) (eseq n - eLim) hφ_sub).symm

end CompletionClosure

/-- **Kato's closability theorem.** Given a complex Hilbert space `H` and a closable
lower-bounded Hermitian sesquilinear form `t` with lower bound `γ`, `t.closure hlow hcl` is the
minimal closed extension of `t`. -/
def closure {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (t : SesquilinearForm ℂ H) {γ : ℝ} (hlow : t.IsLowerBounded γ) (hcl : t.IsClosable) :
    SesquilinearForm ℂ H :=
  t.closureOfSymmetric hlow.1.isSymmetric hlow hcl

@[grind =]
theorem mem_closure_domain_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (t : SesquilinearForm ℂ H) {γ : ℝ}
    (hlow : t.IsLowerBounded γ) (hcl : t.IsClosable) (x : H) :
    x ∈ (t.closure hlow hcl).domain ↔ ∃ u : ℕ → t.domain, t.ConvergesTo u x :=
  mem_closureOfSymmetric_domain_iff

theorem closure_domain_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (t : SesquilinearForm ℂ H) {γ₁ γ₂ : ℝ}
    (hlow₁ : t.IsLowerBounded γ₁) (hlow₂ : t.IsLowerBounded γ₂) (hcl : t.IsClosable) :
    (t.closure hlow₁ hcl).domain = (t.closure hlow₂ hcl).domain := by
  ext x; simp only [mem_closure_domain_iff]

theorem closure_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {t : SesquilinearForm ℂ H} {γ : ℝ}
    (hlow : t.IsLowerBounded γ) (hcl : t.IsClosable)
    {u v : ℕ → t.domain} {x y : H} (hu : t.ConvergesTo u x) (hv : t.ConvergesTo v y) :
    Tendsto (fun n ↦ t.toFun (u n) (v n)) atTop
      (nhds ((t.closure hlow hcl).toFun
        ⟨x, (mem_closure_domain_iff t hlow hcl x).mpr ⟨u, hu⟩⟩
        ⟨y, (mem_closure_domain_iff t hlow hcl y).mpr ⟨v, hv⟩⟩)) :=
  closureOfSymmetric_apply hlow.1.isSymmetric hlow hcl hu hv

theorem closure_apply_eq_lim {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {t : SesquilinearForm ℂ H} {γ : ℝ}
    (hlow : t.IsLowerBounded γ) (hcl : t.IsClosable)
    {u v : ℕ → t.domain} {x y : H} (hu : t.ConvergesTo u x) (hv : t.ConvergesTo v y) :
    (t.closure hlow hcl).toFun
        ⟨x, (mem_closure_domain_iff t hlow hcl x).mpr ⟨u, hu⟩⟩
        ⟨y, (mem_closure_domain_iff t hlow hcl y).mpr ⟨v, hv⟩⟩ =
      limUnder atTop (fun n ↦ t.toFun (u n) (v n)) :=
  (closure_apply hlow hcl hu hv).limUnder_eq.symm

theorem le_closure {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (t : SesquilinearForm ℂ H) {γ : ℝ}
    (hlow : t.IsLowerBounded γ) (hcl : t.IsClosable) :
    t ≤ t.closure hlow hcl :=
  le_closureOfSymmetric t hlow.1.isSymmetric hlow hcl

theorem isLowerBounded_closure {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (t : SesquilinearForm ℂ H) {γ : ℝ}
    (hlow : t.IsLowerBounded γ) (hcl : t.IsClosable) :
    (t.closure hlow hcl).IsLowerBounded γ :=
  isLowerBounded_closureOfSymmetric hlow.1.isSymmetric hlow hcl

theorem isClosed_closure {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (t : SesquilinearForm ℂ H) {γ : ℝ}
    (hlow : t.IsLowerBounded γ) (hcl : t.IsClosable) :
    (t.closure hlow hcl).IsClosed :=
  isClosed_closureOfSymmetric hlow.1.isSymmetric hlow hcl

theorem closure_irrel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (t : SesquilinearForm ℂ H) {γ₁ γ₂ : ℝ}
    (hlow₁ : t.IsLowerBounded γ₁) (hlow₂ : t.IsLowerBounded γ₂) (hcl : t.IsClosable) :
    t.closure hlow₁ hcl = t.closure hlow₂ hcl := by
  refine ext (closure_domain_eq t hlow₁ hlow₂ hcl) ?_
  intro x y hx hy
  obtain ⟨u, hu⟩ := (mem_closure_domain_iff t hlow₁ hcl x).mp hx
  obtain ⟨v, hv⟩ := (mem_closure_domain_iff t hlow₁ hcl y).mp hy
  exact tendsto_nhds_unique (closure_apply hlow₁ hcl hu hv) (closure_apply hlow₂ hcl hu hv)

end KatoClosability

end SesquilinearForm

end PaperLib.LinearRelation

end
