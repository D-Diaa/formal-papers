module

public import PaperLib.Analysis.Complex.SplitComplex.Basic

import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Split-Wirtinger Calculus, Wave Factorizations, Power Laws, and Hyperbolic Polar Chain Rule

This module develops first- and second-order differential calculus on the real split-complex plane
`SplitComplex ℝ := QuadraticAlgebra ℝ 1 0`. Replacing $i^2 = -1$ by $\omega^2 = +1$ turns the
elliptic Cauchy--Riemann and Laplace operators of complex analysis into hyperbolic operators
governed by the one-dimensional wave equation.

## Main declarations

- `PaperLib.SplitComplex.derivRe`, `PaperLib.SplitComplex.derivIm`,
  `PaperLib.SplitComplex.derivMinus`, `PaperLib.SplitComplex.derivPlus`: Cartesian ($\partial_x$,
  $\partial_y$) and null ($\partial_-$, $\partial_+$) directional derivatives of Banach-space-valued
  maps `SplitComplex ℝ → E`, with one-variable `HasDerivAt`/`deriv` line bridges, Fréchet
  decompositions, and `ContDiffOn` regularity.
- `PaperLib.SplitComplex.wirtingerDeriv`, `PaperLib.SplitComplex.wirtingerDerivBar`,
  `PaperLib.SplitComplex.wirtingerDerivReal`: split-Wirtinger operators
  $\partial_z = \tfrac{1}{2}(\partial_x + \omega \partial_y)$ and
  $\partial_{\overline{z}} = \tfrac{1}{2}(\partial_x - \omega \partial_y)$, scalar lift, and
  Fréchet decomposition $df_z(\xi) = (\partial_z f(z))\xi + (\partial_{\overline{z}} f(z))\xi^*$.
- `PaperLib.SplitComplex.IsSplitHolomorphicOn`, `PaperLib.SplitComplex.IsRealSplitHarmonicOn`,
  `PaperLib.SplitComplex.IsSplitHarmonicOn`, `PaperLib.SplitComplex.IsSplitHarmonicConjugateOn`:
  split-holomorphicity (with split-Cauchy--Riemann, $\mathbb{C}'$-linear Fréchet, and Peirce null
  characterizations), real and $\mathbb{C}'$-valued split-harmonicity, wave-operator
  factorizations $4\partial_{\overline{z}}\partial_z = \partial_x^2 - \partial_y^2 =
  4\partial_z\partial_{\overline{z}} = 4\partial_-\partial_+$, and split-harmonic conjugates.
- `PaperLib.SplitComplex.inv`, `PaperLib.SplitComplex.zpow`,
  `PaperLib.SplitComplex.isUnit_real_iff`, `PaperLib.SplitComplex.isUnit_real_iff_null_ne_zero`:
  total algebra inversion $z \mapsto (z.\mathrm{re}^2 - z.\mathrm{im}^2)^{-1} z^*$ and integer
  powers $z^n$ ($n \in \mathbb{Z}$), unit criteria and smoothness on the open unit group
  `{z | IsUnit z}`, Peirce/null-coordinate and polar formulas, and natural/integer
  split-Wirtinger power laws for $z^n$ and $(z^*)^n$.
- `PaperLib.SplitComplex.wirtingerDeriv_smul_expImag`,
  `PaperLib.SplitComplex.wirtingerDerivBar_smul_expImag`,
  `PaperLib.SplitComplex.wirtingerDeriv_expImag`,
  `PaperLib.SplitComplex.wirtingerDerivBar_expImag`: hyperbolic polar chain rules at
  $\rho \exp(\omega\theta)$ ($\rho > 0$) and $\exp(\omega\theta)$.
- `PaperLib.SplitComplex.isSplitHolomorphicOn_sq`, `PaperLib.SplitComplex.isSplitHarmonicOn_sq`,
  `PaperLib.SplitComplex.isSplitHarmonicOn_star`,
  `PaperLib.SplitComplex.not_isSplitHolomorphicOn_star`: positive and negative concrete benchmark
  witnesses.
-/

public section

namespace PaperLib.SplitComplex

open _root_.SplitComplex
open Filter Set Topology
open scoped ContDiff QuadraticAlgebra

/-! ### 1. Cartesian and null directional derivatives on Banach-space-valued maps -/

section DirectionalOperators

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma eq_re_smul_one_add_im_smul_omega (ξ : SplitComplex ℝ) :
    ξ = ξ.re • (1 : SplitComplex ℝ) + ξ.im • QuadraticAlgebra.omega := by ext <;> simp

/-- Real-axis directional derivative $\partial_x f(z) := df_z(1)$ for `f : SplitComplex ℝ → E`. -/
@[expose] noncomputable def derivRe (f : SplitComplex ℝ → E) (z : SplitComplex ℝ) : E :=
  fderiv ℝ f z 1

/-- Split-imaginary directional derivative $\partial_y f(z) := df_z(\omega)$ for
`f : SplitComplex ℝ → E`. -/
@[expose] noncomputable def derivIm (f : SplitComplex ℝ → E) (z : SplitComplex ℝ) : E :=
  fderiv ℝ f z QuadraticAlgebra.omega

/-- Negative null directional derivative $\partial_- f(z) := \tfrac{1}{2}(\partial_x f(z) -
\partial_y f(z))$ for `f : SplitComplex ℝ → E`. -/
@[expose] noncomputable def derivMinus (f : SplitComplex ℝ → E) (z : SplitComplex ℝ) : E :=
  (2 : ℝ)⁻¹ • (derivRe f z - derivIm f z)

/-- Positive null directional derivative $\partial_+ f(z) := \tfrac{1}{2}(\partial_x f(z) +
\partial_y f(z))$ for `f : SplitComplex ℝ → E`. -/
@[expose] noncomputable def derivPlus (f : SplitComplex ℝ → E) (z : SplitComplex ℝ) : E :=
  (2 : ℝ)⁻¹ • (derivRe f z + derivIm f z)

/-- Definitional presentation of `PaperLib.SplitComplex.derivRe`. -/
lemma derivRe_def (f : SplitComplex ℝ → E) (z : SplitComplex ℝ) : derivRe f z = fderiv ℝ f z 1 :=
  rfl

lemma derivRe_apply (f : SplitComplex ℝ → E) (z : SplitComplex ℝ) :
    derivRe f z = fderiv ℝ f z 1 := rfl

/-- Definitional presentation of `PaperLib.SplitComplex.derivIm`. -/
lemma derivIm_def (f : SplitComplex ℝ → E) (z : SplitComplex ℝ) :
    derivIm f z = fderiv ℝ f z QuadraticAlgebra.omega := rfl

lemma derivIm_apply (f : SplitComplex ℝ → E) (z : SplitComplex ℝ) :
    derivIm f z = fderiv ℝ f z QuadraticAlgebra.omega := rfl

/-- Definitional presentation of `PaperLib.SplitComplex.derivMinus`. -/
lemma derivMinus_def (f : SplitComplex ℝ → E) (z : SplitComplex ℝ) :
    derivMinus f z = (2 : ℝ)⁻¹ • (derivRe f z - derivIm f z) := rfl

lemma derivMinus_apply (f : SplitComplex ℝ → E) (z : SplitComplex ℝ) :
    derivMinus f z = (2 : ℝ)⁻¹ • (derivRe f z - derivIm f z) := rfl

/-- Definitional presentation of `PaperLib.SplitComplex.derivPlus`. -/
lemma derivPlus_def (f : SplitComplex ℝ → E) (z : SplitComplex ℝ) :
    derivPlus f z = (2 : ℝ)⁻¹ • (derivRe f z + derivIm f z) := rfl

lemma derivPlus_apply (f : SplitComplex ℝ → E) (z : SplitComplex ℝ) :
    derivPlus f z = (2 : ℝ)⁻¹ • (derivRe f z + derivIm f z) := rfl

@[simp, grind =]
lemma derivPlus_add_derivMinus (f : SplitComplex ℝ → E) (z : SplitComplex ℝ) :
    derivPlus f z + derivMinus f z = derivRe f z := by
  rw [derivPlus_def, derivMinus_def]; module

@[simp, grind =]
lemma derivPlus_sub_derivMinus (f : SplitComplex ℝ → E) (z : SplitComplex ℝ) :
    derivPlus f z - derivMinus f z = derivIm f z := by
  rw [derivPlus_def, derivMinus_def]; module

/-- `derivMinus f z` coincides with the directional Fréchet derivative `fderiv ℝ f z eMinus`. -/
theorem derivMinus_eq_fderiv_eMinus (f : SplitComplex ℝ → E) (z : SplitComplex ℝ) :
    derivMinus f z = fderiv ℝ f z eMinus := by
  rw [eMinus_eq_smul, map_smul, map_sub, invOf_eq_inv]; rfl

/-- `derivPlus f z` coincides with the directional Fréchet derivative `fderiv ℝ f z ePlus`. -/
theorem derivPlus_eq_fderiv_ePlus (f : SplitComplex ℝ → E) (z : SplitComplex ℝ) :
    derivPlus f z = fderiv ℝ f z ePlus := by
  rw [ePlus_eq_smul, map_smul, map_add, invOf_eq_inv]; rfl

/-- Cartesian Fréchet decomposition $df_z(\xi) = \xi.\mathrm{re}\,\partial_x f(z) +
\xi.\mathrm{im}\,\partial_y f(z)$. -/
theorem fderiv_apply_eq_re_smul_derivRe_add_im_smul_derivIm (f : SplitComplex ℝ → E)
    (z ξ : SplitComplex ℝ) :
    fderiv ℝ f z ξ = ξ.re • derivRe f z + ξ.im • derivIm f z := by
  conv_lhs => rw [eq_re_smul_one_add_im_smul_omega ξ]
  rw [map_add, map_smul, map_smul, derivRe_def, derivIm_def]

@[simp] lemma derivRe_const (c : E) (z : SplitComplex ℝ) : derivRe (fun _ ↦ c) z = 0 := by
  simp [derivRe_def]

@[simp] lemma derivIm_const (c : E) (z : SplitComplex ℝ) : derivIm (fun _ ↦ c) z = 0 := by
  simp [derivIm_def]

@[simp]
lemma derivMinus_const (c : E) (z : SplitComplex ℝ) : derivMinus (fun _ ↦ c) z = 0 := by
  simp [derivMinus_def]

@[simp]
lemma derivPlus_const (c : E) (z : SplitComplex ℝ) : derivPlus (fun _ ↦ c) z = 0 := by
  simp [derivPlus_def]

@[simp, grind =]
lemma derivRe_zero (z : SplitComplex ℝ) : derivRe (0 : SplitComplex ℝ → E) z = 0 :=
  derivRe_const 0 z

@[simp, grind =]
lemma derivIm_zero (z : SplitComplex ℝ) : derivIm (0 : SplitComplex ℝ → E) z = 0 :=
  derivIm_const 0 z

@[simp, grind =]
lemma derivMinus_zero (z : SplitComplex ℝ) : derivMinus (0 : SplitComplex ℝ → E) z = 0 :=
  derivMinus_const 0 z

@[simp, grind =]
lemma derivPlus_zero (z : SplitComplex ℝ) : derivPlus (0 : SplitComplex ℝ → E) z = 0 :=
  derivPlus_const 0 z

/-- `derivRe` depends only on the germ of `f` at `z`. -/
lemma derivRe_eq_of_eventuallyEq {f₁ f₂ : SplitComplex ℝ → E} {z : SplitComplex ℝ}
    (h : f₁ =ᶠ[𝓝 z] f₂) : derivRe f₁ z = derivRe f₂ z := by
  rw [derivRe_def, derivRe_def, h.fderiv_eq]

/-- `derivIm` depends only on the germ of `f` at `z`. -/
lemma derivIm_eq_of_eventuallyEq {f₁ f₂ : SplitComplex ℝ → E} {z : SplitComplex ℝ}
    (h : f₁ =ᶠ[𝓝 z] f₂) : derivIm f₁ z = derivIm f₂ z := by
  rw [derivIm_def, derivIm_def, h.fderiv_eq]

/-- `derivMinus` depends only on the germ of `f` at `z`. -/
lemma derivMinus_eq_of_eventuallyEq {f₁ f₂ : SplitComplex ℝ → E} {z : SplitComplex ℝ}
    (h : f₁ =ᶠ[𝓝 z] f₂) : derivMinus f₁ z = derivMinus f₂ z := by
  rw [derivMinus_def, derivMinus_def, derivRe_eq_of_eventuallyEq h, derivIm_eq_of_eventuallyEq h]

/-- `derivPlus` depends only on the germ of `f` at `z`. -/
lemma derivPlus_eq_of_eventuallyEq {f₁ f₂ : SplitComplex ℝ → E} {z : SplitComplex ℝ}
    (h : f₁ =ᶠ[𝓝 z] f₂) : derivPlus f₁ z = derivPlus f₂ z := by
  rw [derivPlus_def, derivPlus_def, derivRe_eq_of_eventuallyEq h, derivIm_eq_of_eventuallyEq h]

/-- `derivRe` commutes with negation. -/
lemma derivRe_neg (f : SplitComplex ℝ → E) (z : SplitComplex ℝ) :
    derivRe (fun w ↦ -f w) z = -derivRe f z := by change fderiv ℝ (-f) z 1 = _; rw [fderiv_neg]; rfl

/-- `derivIm` commutes with negation. -/
lemma derivIm_neg (f : SplitComplex ℝ → E) (z : SplitComplex ℝ) :
    derivIm (fun w ↦ -f w) z = -derivIm f z := by
  change fderiv ℝ (-f) z QuadraticAlgebra.omega = _; rw [fderiv_neg]; rfl

/-- `derivMinus` commutes with negation. -/
lemma derivMinus_neg (f : SplitComplex ℝ → E) (z : SplitComplex ℝ) :
    derivMinus (fun w ↦ -f w) z = -derivMinus f z := by
  rw [derivMinus_def, derivRe_neg, derivIm_neg, derivMinus_def]; module

/-- `derivPlus` commutes with negation. -/
lemma derivPlus_neg (f : SplitComplex ℝ → E) (z : SplitComplex ℝ) :
    derivPlus (fun w ↦ -f w) z = -derivPlus f z := by
  rw [derivPlus_def, derivRe_neg, derivIm_neg, derivPlus_def]; module

/-- `derivRe` commutes with real scalar multiplication. -/
lemma derivRe_const_smul (c : ℝ) (f : SplitComplex ℝ → E) (z : SplitComplex ℝ) :
    derivRe (fun w ↦ c • f w) z = c • derivRe f z := by
  change fderiv ℝ (c • f) z 1 = _; rw [fderiv_const_smul_field]; rfl

/-- `derivIm` commutes with real scalar multiplication. -/
lemma derivIm_const_smul (c : ℝ) (f : SplitComplex ℝ → E) (z : SplitComplex ℝ) :
    derivIm (fun w ↦ c • f w) z = c • derivIm f z := by
  change fderiv ℝ (c • f) z QuadraticAlgebra.omega = _; rw [fderiv_const_smul_field]; rfl

/-- `derivMinus` commutes with real scalar multiplication. -/
lemma derivMinus_const_smul (c : ℝ) (f : SplitComplex ℝ → E) (z : SplitComplex ℝ) :
    derivMinus (fun w ↦ c • f w) z = c • derivMinus f z := by
  rw [derivMinus_def, derivRe_const_smul, derivIm_const_smul, derivMinus_def]; module

/-- `derivPlus` commutes with real scalar multiplication. -/
lemma derivPlus_const_smul (c : ℝ) (f : SplitComplex ℝ → E) (z : SplitComplex ℝ) :
    derivPlus (fun w ↦ c • f w) z = c • derivPlus f z := by
  rw [derivPlus_def, derivRe_const_smul, derivIm_const_smul, derivPlus_def]; module

/-- `derivRe` is additive on real-differentiable maps. -/
lemma derivRe_add {f g : SplitComplex ℝ → E} {z : SplitComplex ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    derivRe (fun w ↦ f w + g w) z = derivRe f z + derivRe g z := by
  simp [derivRe_def, fderiv_fun_add hf hg]

/-- `derivIm` is additive on real-differentiable maps. -/
lemma derivIm_add {f g : SplitComplex ℝ → E} {z : SplitComplex ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    derivIm (fun w ↦ f w + g w) z = derivIm f z + derivIm g z := by
  simp [derivIm_def, fderiv_fun_add hf hg]

/-- `derivMinus` is additive on real-differentiable maps. -/
lemma derivMinus_add {f g : SplitComplex ℝ → E} {z : SplitComplex ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    derivMinus (fun w ↦ f w + g w) z = derivMinus f z + derivMinus g z := by
  rw [derivMinus_def, derivRe_add hf hg, derivIm_add hf hg, derivMinus_def, derivMinus_def]; module

/-- `derivPlus` is additive on real-differentiable maps. -/
lemma derivPlus_add {f g : SplitComplex ℝ → E} {z : SplitComplex ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    derivPlus (fun w ↦ f w + g w) z = derivPlus f z + derivPlus g z := by
  rw [derivPlus_def, derivRe_add hf hg, derivIm_add hf hg, derivPlus_def, derivPlus_def]; module

/-- `derivRe` preserves subtraction of real-differentiable maps. -/
lemma derivRe_sub {f g : SplitComplex ℝ → E} {z : SplitComplex ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    derivRe (fun w ↦ f w - g w) z = derivRe f z - derivRe g z := by
  simp [derivRe_def, fderiv_fun_sub hf hg]

/-- `derivIm` preserves subtraction of real-differentiable maps. -/
lemma derivIm_sub {f g : SplitComplex ℝ → E} {z : SplitComplex ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    derivIm (fun w ↦ f w - g w) z = derivIm f z - derivIm g z := by
  simp [derivIm_def, fderiv_fun_sub hf hg]

/-- `derivMinus` preserves subtraction of real-differentiable maps. -/
lemma derivMinus_sub {f g : SplitComplex ℝ → E} {z : SplitComplex ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    derivMinus (fun w ↦ f w - g w) z = derivMinus f z - derivMinus g z := by
  rw [derivMinus_def, derivRe_sub hf hg, derivIm_sub hf hg, derivMinus_def, derivMinus_def]; module

/-- `derivPlus` preserves subtraction of real-differentiable maps. -/
lemma derivPlus_sub {f g : SplitComplex ℝ → E} {z : SplitComplex ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    derivPlus (fun w ↦ f w - g w) z = derivPlus f z - derivPlus g z := by
  rw [derivPlus_def, derivRe_sub hf hg, derivIm_sub hf hg, derivPlus_def, derivPlus_def]; module

/-- Continuous `ℝ`-linear maps commute with `derivRe` at differentiable points. -/
lemma clm_comp_derivRe (L : E →L[ℝ] F) {f : SplitComplex ℝ → E}
    {z : SplitComplex ℝ} (hf : DifferentiableAt ℝ f z) :
    derivRe (fun w ↦ L (f w)) z = L (derivRe f z) := by
  change fderiv ℝ (L ∘ f) z 1 = L (fderiv ℝ f z 1)
  rw [(L.hasFDerivAt.comp z hf.hasFDerivAt).fderiv]; rfl

/-- Continuous `ℝ`-linear maps commute with `derivIm` at differentiable points. -/
lemma clm_comp_derivIm (L : E →L[ℝ] F) {f : SplitComplex ℝ → E}
    {z : SplitComplex ℝ} (hf : DifferentiableAt ℝ f z) :
    derivIm (fun w ↦ L (f w)) z = L (derivIm f z) := by
  change fderiv ℝ (L ∘ f) z QuadraticAlgebra.omega = L (fderiv ℝ f z QuadraticAlgebra.omega)
  rw [(L.hasFDerivAt.comp z hf.hasFDerivAt).fderiv]; rfl

/-- Continuous `ℝ`-linear maps commute with `derivMinus` at differentiable points. -/
lemma clm_comp_derivMinus (L : E →L[ℝ] F) {f : SplitComplex ℝ → E}
    {z : SplitComplex ℝ} (hf : DifferentiableAt ℝ f z) :
    derivMinus (fun w ↦ L (f w)) z = L (derivMinus f z) := by
  rw [derivMinus_def, clm_comp_derivRe L hf, clm_comp_derivIm L hf, derivMinus_def,
    map_smul, map_sub]

/-- Continuous `ℝ`-linear maps commute with `derivPlus` at differentiable points. -/
lemma clm_comp_derivPlus (L : E →L[ℝ] F) {f : SplitComplex ℝ → E}
    {z : SplitComplex ℝ} (hf : DifferentiableAt ℝ f z) :
    derivPlus (fun w ↦ L (f w)) z = L (derivPlus f z) := by
  rw [derivPlus_def, clm_comp_derivRe L hf, clm_comp_derivIm L hf, derivPlus_def,
    map_smul, map_add]

private lemma hasDerivAt_line_smul {f : SplitComplex ℝ → E} {z v : SplitComplex ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f (z + t • v)) :
    HasDerivAt (fun s : ℝ ↦ f (z + s • v)) (fderiv ℝ f (z + t • v) v) t :=
  hf.hasFDerivAt.comp_hasDerivAt t (by simpa using ((hasDerivAt_id t).smul_const v).const_add z)

/-- Derivative of `f` along the horizontal line `s ↦ z + algebraMap ℝ (SplitComplex ℝ) s` at `t`.
-/
theorem hasDerivAt_line_re {f : SplitComplex ℝ → E} {z : SplitComplex ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f (z + algebraMap ℝ (SplitComplex ℝ) t)) :
    HasDerivAt (fun s : ℝ ↦ f (z + algebraMap ℝ (SplitComplex ℝ) s))
      (derivRe f (z + algebraMap ℝ (SplitComplex ℝ) t)) t := by
  have heq : (fun s : ℝ ↦ f (z + algebraMap ℝ (SplitComplex ℝ) s)) =
      fun s : ℝ ↦ f (z + s • (1 : SplitComplex ℝ)) := by
    funext s; rw [Algebra.algebraMap_eq_smul_one]
  rw [heq, derivRe_def]; rw [Algebra.algebraMap_eq_smul_one] at hf ⊢
  exact hasDerivAt_line_smul hf

/-- Derivative of `f` along `s ↦ z + algebraMap ℝ (SplitComplex ℝ) s` at `0`. -/
theorem hasDerivAt_line_re_zero {f : SplitComplex ℝ → E} {z : SplitComplex ℝ}
    (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun s : ℝ ↦ f (z + algebraMap ℝ (SplitComplex ℝ) s)) (derivRe f z) 0 := by
  simpa using hasDerivAt_line_re (t := 0) (by simpa using hf)

/-- One-variable `deriv` formula for `derivRe` along `s ↦ z + algebraMap ℝ (SplitComplex ℝ) s`. -/
theorem deriv_line_re_zero {f : SplitComplex ℝ → E} {z : SplitComplex ℝ}
    (hf : DifferentiableAt ℝ f z) :
    deriv (fun s : ℝ ↦ f (z + algebraMap ℝ (SplitComplex ℝ) s)) 0 = derivRe f z :=
  (hasDerivAt_line_re_zero hf).deriv

/-- Derivative of `f` along the vertical line `s ↦ z + s • ω` at `t`. -/
theorem hasDerivAt_line_im {f : SplitComplex ℝ → E} {z : SplitComplex ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f (z + t • QuadraticAlgebra.omega)) :
    HasDerivAt (fun s : ℝ ↦ f (z + s • QuadraticAlgebra.omega))
      (derivIm f (z + t • QuadraticAlgebra.omega)) t :=
  hasDerivAt_line_smul hf

/-- Derivative of `f` along the vertical line `s ↦ z + s • ω` at `0`. -/
theorem hasDerivAt_line_im_zero {f : SplitComplex ℝ → E} {z : SplitComplex ℝ}
    (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun s : ℝ ↦ f (z + s • QuadraticAlgebra.omega)) (derivIm f z) 0 := by
  simpa using hasDerivAt_line_im (t := 0) (by simpa using hf)

/-- One-variable `deriv` formula for `derivIm` along `s ↦ z + s • ω` at `0`. -/
theorem deriv_line_im_zero {f : SplitComplex ℝ → E} {z : SplitComplex ℝ}
    (hf : DifferentiableAt ℝ f z) :
    deriv (fun s : ℝ ↦ f (z + s • QuadraticAlgebra.omega)) 0 = derivIm f z :=
  (hasDerivAt_line_im_zero hf).deriv

/-- Derivative of `f` along the negative null line `s ↦ z + s • eMinus` at `t`. -/
theorem hasDerivAt_line_eMinus {f : SplitComplex ℝ → E} {z : SplitComplex ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f (z + t • eMinus)) :
    HasDerivAt (fun s : ℝ ↦ f (z + s • eMinus)) (derivMinus f (z + t • eMinus)) t := by
  rw [derivMinus_eq_fderiv_eMinus]; exact hasDerivAt_line_smul hf

/-- Derivative of `f` along the negative null line `s ↦ z + s • eMinus` at `0`. -/
theorem hasDerivAt_line_eMinus_zero {f : SplitComplex ℝ → E} {z : SplitComplex ℝ}
    (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun s : ℝ ↦ f (z + s • eMinus)) (derivMinus f z) 0 := by
  simpa using hasDerivAt_line_eMinus (t := 0) (by simpa using hf)

/-- One-variable `deriv` formula for `derivMinus` along `s ↦ z + s • eMinus` at `0`. -/
theorem deriv_line_eMinus_zero {f : SplitComplex ℝ → E} {z : SplitComplex ℝ}
    (hf : DifferentiableAt ℝ f z) :
    deriv (fun s : ℝ ↦ f (z + s • eMinus)) 0 = derivMinus f z :=
  (hasDerivAt_line_eMinus_zero hf).deriv

/-- Derivative of `f` along the positive null line `s ↦ z + s • ePlus` at `t`. -/
theorem hasDerivAt_line_ePlus {f : SplitComplex ℝ → E} {z : SplitComplex ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f (z + t • ePlus)) :
    HasDerivAt (fun s : ℝ ↦ f (z + s • ePlus)) (derivPlus f (z + t • ePlus)) t := by
  rw [derivPlus_eq_fderiv_ePlus]; exact hasDerivAt_line_smul hf

/-- Derivative of `f` along the positive null line `s ↦ z + s • ePlus` at `0`. -/
theorem hasDerivAt_line_ePlus_zero {f : SplitComplex ℝ → E} {z : SplitComplex ℝ}
    (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun s : ℝ ↦ f (z + s • ePlus)) (derivPlus f z) 0 := by
  simpa using hasDerivAt_line_ePlus (t := 0) (by simpa using hf)

/-- One-variable `deriv` formula for `derivPlus` along `s ↦ z + s • ePlus` at `0`. -/
theorem deriv_line_ePlus_zero {f : SplitComplex ℝ → E} {z : SplitComplex ℝ}
    (hf : DifferentiableAt ℝ f z) :
    deriv (fun s : ℝ ↦ f (z + s • ePlus)) 0 = derivPlus f z :=
  (hasDerivAt_line_ePlus_zero hf).deriv

private lemma contDiffOn_fderiv_apply {n : WithTop ℕ∞} {f : SplitComplex ℝ → E}
    {Ω : Set (SplitComplex ℝ)} (hf : ContDiffOn ℝ (n + 1) f Ω) (hΩ : IsOpen Ω)
    (v : SplitComplex ℝ) :
    ContDiffOn ℝ n (fun z ↦ fderiv ℝ f z v) Ω :=
  fun z hz ↦
    (((hf.contDiffAt (x := z) (hΩ.mem_nhds hz)).fderiv_right le_rfl).clm_apply
      contDiffAt_const).contDiffWithinAt

/-- If `f` is $C^{n+1}$ on an open set `Ω`, then `derivRe f` is $C^n$ on `Ω`. -/
theorem contDiffOn_derivRe {n : WithTop ℕ∞} {f : SplitComplex ℝ → E}
    {Ω : Set (SplitComplex ℝ)} (hf : ContDiffOn ℝ (n + 1) f Ω) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ n (derivRe f) Ω :=
  contDiffOn_fderiv_apply hf hΩ 1

/-- If `f` is $C^{n+1}$ on an open set `Ω`, then `derivIm f` is $C^n$ on `Ω`. -/
theorem contDiffOn_derivIm {n : WithTop ℕ∞} {f : SplitComplex ℝ → E}
    {Ω : Set (SplitComplex ℝ)} (hf : ContDiffOn ℝ (n + 1) f Ω) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ n (derivIm f) Ω :=
  contDiffOn_fderiv_apply hf hΩ QuadraticAlgebra.omega

/-- If `f` is $C^{n+1}$ on an open set `Ω`, then `derivMinus f` is $C^n$ on `Ω`. -/
theorem contDiffOn_derivMinus {n : WithTop ℕ∞} {f : SplitComplex ℝ → E}
    {Ω : Set (SplitComplex ℝ)} (hf : ContDiffOn ℝ (n + 1) f Ω) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ n (derivMinus f) Ω :=
  ((contDiffOn_derivRe hf hΩ).sub (contDiffOn_derivIm hf hΩ)).const_smul (2 : ℝ)⁻¹

/-- If `f` is $C^{n+1}$ on an open set `Ω`, then `derivPlus f` is $C^n$ on `Ω`. -/
theorem contDiffOn_derivPlus {n : WithTop ℕ∞} {f : SplitComplex ℝ → E}
    {Ω : Set (SplitComplex ℝ)} (hf : ContDiffOn ℝ (n + 1) f Ω) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ n (derivPlus f) Ω :=
  ((contDiffOn_derivRe hf hΩ).add (contDiffOn_derivIm hf hΩ)).const_smul (2 : ℝ)⁻¹

end DirectionalOperators

/-! ### 2. Split-Wirtinger operators and Fréchet decomposition -/

/-- Split-Wirtinger operator $\partial_z f(z) := \tfrac{1}{2}(\partial_x f(z) +
\omega\,\partial_y f(z))$ on `SplitComplex ℝ → SplitComplex ℝ`. -/
@[expose] noncomputable def wirtingerDeriv (f : SplitComplex ℝ → SplitComplex ℝ)
    (z : SplitComplex ℝ) : SplitComplex ℝ :=
  (2 : ℝ)⁻¹ • (derivRe f z + QuadraticAlgebra.omega * derivIm f z)

/-- Conjugate split-Wirtinger operator $\partial_{\overline{z}} f(z) :=
\tfrac{1}{2}(\partial_x f(z) - \omega\,\partial_y f(z))$ on `SplitComplex ℝ → SplitComplex ℝ`. -/
@[expose] noncomputable def wirtingerDerivBar (f : SplitComplex ℝ → SplitComplex ℝ)
    (z : SplitComplex ℝ) : SplitComplex ℝ :=
  (2 : ℝ)⁻¹ • (derivRe f z - QuadraticAlgebra.omega * derivIm f z)

/-- Split-Wirtinger derivative of a real-valued scalar function `u : SplitComplex ℝ → ℝ`, lifted
via `algebraMap ℝ (SplitComplex ℝ)`. -/
@[expose] noncomputable def wirtingerDerivReal (u : SplitComplex ℝ → ℝ)
    (z : SplitComplex ℝ) : SplitComplex ℝ :=
  wirtingerDeriv (fun w ↦ algebraMap ℝ (SplitComplex ℝ) (u w)) z

/-- Definitional presentation of `PaperLib.SplitComplex.wirtingerDeriv`. -/
lemma wirtingerDeriv_def (f : SplitComplex ℝ → SplitComplex ℝ) (z : SplitComplex ℝ) :
    wirtingerDeriv f z = (2 : ℝ)⁻¹ • (derivRe f z + QuadraticAlgebra.omega * derivIm f z) := rfl

lemma wirtingerDeriv_apply (f : SplitComplex ℝ → SplitComplex ℝ) (z : SplitComplex ℝ) :
    wirtingerDeriv f z = (2 : ℝ)⁻¹ • (derivRe f z + QuadraticAlgebra.omega * derivIm f z) := rfl

/-- Definitional presentation of `PaperLib.SplitComplex.wirtingerDerivBar`. -/
lemma wirtingerDerivBar_def (f : SplitComplex ℝ → SplitComplex ℝ) (z : SplitComplex ℝ) :
    wirtingerDerivBar f z =
      (2 : ℝ)⁻¹ • (derivRe f z - QuadraticAlgebra.omega * derivIm f z) := rfl

lemma wirtingerDerivBar_apply (f : SplitComplex ℝ → SplitComplex ℝ) (z : SplitComplex ℝ) :
    wirtingerDerivBar f z =
      (2 : ℝ)⁻¹ • (derivRe f z - QuadraticAlgebra.omega * derivIm f z) := rfl

/-- Definitional presentation of `PaperLib.SplitComplex.wirtingerDerivReal`. -/
lemma wirtingerDerivReal_def (u : SplitComplex ℝ → ℝ) (z : SplitComplex ℝ) :
    wirtingerDerivReal u z =
      wirtingerDeriv (fun w ↦ algebraMap ℝ (SplitComplex ℝ) (u w)) z := rfl

lemma wirtingerDerivReal_apply (u : SplitComplex ℝ → ℝ) (z : SplitComplex ℝ) :
    wirtingerDerivReal u z =
      wirtingerDeriv (fun w ↦ algebraMap ℝ (SplitComplex ℝ) (u w)) z := rfl

/-- `wirtingerDeriv` depends only on the germ of `f` at `z`. -/
lemma wirtingerDeriv_eq_of_eventuallyEq
    {f₁ f₂ : SplitComplex ℝ → SplitComplex ℝ} {z : SplitComplex ℝ}
    (h : f₁ =ᶠ[𝓝 z] f₂) : wirtingerDeriv f₁ z = wirtingerDeriv f₂ z := by
  rw [wirtingerDeriv_def, wirtingerDeriv_def, derivRe_eq_of_eventuallyEq h,
    derivIm_eq_of_eventuallyEq h]

/-- `wirtingerDerivBar` depends only on the germ of `f` at `z`. -/
lemma wirtingerDerivBar_eq_of_eventuallyEq
    {f₁ f₂ : SplitComplex ℝ → SplitComplex ℝ} {z : SplitComplex ℝ}
    (h : f₁ =ᶠ[𝓝 z] f₂) : wirtingerDerivBar f₁ z = wirtingerDerivBar f₂ z := by
  rw [wirtingerDerivBar_def, wirtingerDerivBar_def, derivRe_eq_of_eventuallyEq h,
    derivIm_eq_of_eventuallyEq h]

@[simp, grind =] lemma derivRe_re (z : SplitComplex ℝ) : derivRe (fun w ↦ w.re) z = 1 := by
  change fderiv ℝ reCLM z 1 = 1; simp

@[simp, grind =] lemma derivIm_re (z : SplitComplex ℝ) : derivIm (fun w ↦ w.re) z = 0 := by
  change fderiv ℝ reCLM z QuadraticAlgebra.omega = 0; simp

@[simp, grind =] lemma derivRe_im (z : SplitComplex ℝ) : derivRe (fun w ↦ w.im) z = 0 := by
  change fderiv ℝ imCLM z 1 = 0; simp

@[simp, grind =] lemma derivIm_im (z : SplitComplex ℝ) : derivIm (fun w ↦ w.im) z = 1 := by
  change fderiv ℝ imCLM z QuadraticAlgebra.omega = 1; simp

@[simp, grind =]
lemma derivRe_id (z : SplitComplex ℝ) : derivRe (fun w : SplitComplex ℝ ↦ w) z = 1 := by
  simp [derivRe_def]

@[simp, grind =]
lemma derivIm_id (z : SplitComplex ℝ) :
    derivIm (fun w : SplitComplex ℝ ↦ w) z = QuadraticAlgebra.omega := by simp [derivIm_def]

@[simp]
lemma wirtingerDeriv_const (c z : SplitComplex ℝ) : wirtingerDeriv (fun _ ↦ c) z = 0 := by
  simp [wirtingerDeriv_def]

@[simp]
lemma wirtingerDerivBar_const (c z : SplitComplex ℝ) : wirtingerDerivBar (fun _ ↦ c) z = 0 := by
  simp [wirtingerDerivBar_def]

@[simp, grind =]
lemma wirtingerDeriv_zero (z : SplitComplex ℝ) :
    wirtingerDeriv (0 : SplitComplex ℝ → SplitComplex ℝ) z = 0 := wirtingerDeriv_const 0 z

@[simp, grind =]
lemma wirtingerDerivBar_zero (z : SplitComplex ℝ) :
    wirtingerDerivBar (0 : SplitComplex ℝ → SplitComplex ℝ) z = 0 := wirtingerDerivBar_const 0 z

/-- The split-Wirtinger derivative of the identity is `1`: $\partial_z z = 1$. -/
@[simp, grind =]
theorem wirtingerDeriv_id (z : SplitComplex ℝ) : wirtingerDeriv (fun w ↦ w) z = 1 := by
  rw [wirtingerDeriv_def, derivRe_id, derivIm_id, omega_mul_omega]; ext <;> norm_num

/-- The conjugate split-Wirtinger derivative of the identity is `0`:
$\partial_{\overline{z}} z = 0$. -/
@[simp, grind =]
theorem wirtingerDerivBar_id (z : SplitComplex ℝ) : wirtingerDerivBar (fun w ↦ w) z = 0 := by
  rw [wirtingerDerivBar_def, derivRe_id, derivIm_id, omega_mul_omega, sub_self, smul_zero]

private lemma fderiv_ofReal_comp (u : SplitComplex ℝ → ℝ) (z : SplitComplex ℝ) :
    fderiv ℝ (fun w ↦ algebraMap ℝ (SplitComplex ℝ) (u w)) z = ofRealCLM.comp (fderiv ℝ u z) := by
  by_cases hu : DifferentiableAt ℝ u z
  · exact (ofRealCLM.hasFDerivAt.comp z hu.hasFDerivAt).fderiv
  · have hnu : ¬ DifferentiableAt ℝ (fun w ↦ algebraMap ℝ (SplitComplex ℝ) (u w)) z := fun hg ↦ by
      have hcomp : (reCLM ∘ fun w ↦ algebraMap ℝ (SplitComplex ℝ) (u w)) = u := rfl
      exact hu (hcomp ▸ reCLM.differentiableAt.comp z hg)
    rw [fderiv_zero_of_not_differentiableAt hu, fderiv_zero_of_not_differentiableAt hnu,
      ContinuousLinearMap.comp_zero]

/-- Explicit coordinate formula for `wirtingerDerivReal`:
$\partial_z u(z) = \langle \partial_x u(z) / 2, \partial_y u(z) / 2 \rangle$. -/
@[grind =]
theorem wirtingerDerivReal_eq (u : SplitComplex ℝ → ℝ) (z : SplitComplex ℝ) :
    wirtingerDerivReal u z = ⟨derivRe u z / 2, derivIm u z / 2⟩ := by
  rw [wirtingerDerivReal_def, wirtingerDeriv_def, derivRe_def, derivIm_def, fderiv_ofReal_comp]
  ext <;> simp [derivRe_def, derivIm_def, div_eq_inv_mul]

/-- Recovery of `derivRe` as the sum $\partial_z f + \partial_{\overline{z}} f$. -/
theorem derivRe_eq_wirtingerDeriv_add_wirtingerDerivBar
    (f : SplitComplex ℝ → SplitComplex ℝ) (z : SplitComplex ℝ) :
    derivRe f z = wirtingerDeriv f z + wirtingerDerivBar f z := by
  rw [wirtingerDeriv_def, wirtingerDerivBar_def]; module

@[simp, grind =]
lemma wirtingerDeriv_add_wirtingerDerivBar
    (f : SplitComplex ℝ → SplitComplex ℝ) (z : SplitComplex ℝ) :
    wirtingerDeriv f z + wirtingerDerivBar f z = derivRe f z :=
  (derivRe_eq_wirtingerDeriv_add_wirtingerDerivBar f z).symm

/-- Recovery of `derivIm` as $\omega(\partial_z f - \partial_{\overline{z}} f)$. -/
theorem derivIm_eq_omega_mul_sub (f : SplitComplex ℝ → SplitComplex ℝ) (z : SplitComplex ℝ) :
    derivIm f z = QuadraticAlgebra.omega * (wirtingerDeriv f z - wirtingerDerivBar f z) := by
  rw [wirtingerDeriv_def, wirtingerDerivBar_def]; ext <;> simp <;> ring

/-- Split-Wirtinger Fréchet decomposition
$df_z(\xi) = (\partial_z f(z))\,\xi + (\partial_{\overline{z}} f(z))\,\xi^*$. -/
theorem fderiv_apply_eq_wirtingerDeriv_mul_add_wirtingerDerivBar_mul_star
    (f : SplitComplex ℝ → SplitComplex ℝ) (z ξ : SplitComplex ℝ) :
    fderiv ℝ f z ξ = wirtingerDeriv f z * ξ + wirtingerDerivBar f z * star ξ := by
  rw [fderiv_apply_eq_re_smul_derivRe_add_im_smul_derivIm, wirtingerDeriv_def,
    wirtingerDerivBar_def]
  ext <;> simp <;> ring

private lemma re_im_wirtingerDerivBar {f : SplitComplex ℝ → SplitComplex ℝ} {z : SplitComplex ℝ}
    (hf : DifferentiableAt ℝ f z) :
    (wirtingerDerivBar f z).re =
        (derivRe (fun w ↦ (f w).re) z - derivIm (fun w ↦ (f w).im) z) / 2 ∧
      (wirtingerDerivBar f z).im =
        (derivRe (fun w ↦ (f w).im) z - derivIm (fun w ↦ (f w).re) z) / 2 := by
  have hrx : (derivRe f z).re = derivRe (fun w ↦ (f w).re) z := (clm_comp_derivRe reCLM hf).symm
  have hix : (derivRe f z).im = derivRe (fun w ↦ (f w).im) z := (clm_comp_derivRe imCLM hf).symm
  have hry : (derivIm f z).re = derivIm (fun w ↦ (f w).re) z := (clm_comp_derivIm reCLM hf).symm
  have hiy : (derivIm f z).im = derivIm (fun w ↦ (f w).im) z := (clm_comp_derivIm imCLM hf).symm
  rw [wirtingerDerivBar_def]
  exact ⟨by simp [hrx, hiy, div_eq_inv_mul], by simp [hix, hry, div_eq_inv_mul]⟩

/-- If `f` is $C^{n+1}$ on an open set `Ω`, then `wirtingerDeriv f` is $C^n$ on `Ω`. -/
theorem contDiffOn_wirtingerDeriv {n : WithTop ℕ∞}
    {f : SplitComplex ℝ → SplitComplex ℝ} {Ω : Set (SplitComplex ℝ)}
    (hf : ContDiffOn ℝ (n + 1) f Ω) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ n (wirtingerDeriv f) Ω :=
  ((contDiffOn_derivRe hf hΩ).add
    ((contDiff_mul.of_le le_top).comp_contDiffOn
      (contDiffOn_const.prodMk (contDiffOn_derivIm hf hΩ)))).const_smul (2 : ℝ)⁻¹

/-- If `f` is $C^{n+1}$ on an open set `Ω`, then `wirtingerDerivBar f` is $C^n$ on `Ω`. -/
theorem contDiffOn_wirtingerDerivBar {n : WithTop ℕ∞}
    {f : SplitComplex ℝ → SplitComplex ℝ} {Ω : Set (SplitComplex ℝ)}
    (hf : ContDiffOn ℝ (n + 1) f Ω) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ n (wirtingerDerivBar f) Ω :=
  ((contDiffOn_derivRe hf hΩ).sub
    ((contDiff_mul.of_le le_top).comp_contDiffOn
      (contDiffOn_const.prodMk (contDiffOn_derivIm hf hΩ)))).const_smul (2 : ℝ)⁻¹

/-! ### 3. Split-holomorphicity, split-harmonicity, wave factorizations, and conjugates -/

/-- A map `f : SplitComplex ℝ → SplitComplex ℝ` is split-holomorphic on `Ω` if it is $C^1$ on `Ω`
and satisfies $\partial_{\overline{z}} f(z) = 0$ at every $z \in \Omega$. -/
@[expose] def IsSplitHolomorphicOn (f : SplitComplex ℝ → SplitComplex ℝ)
    (Ω : Set (SplitComplex ℝ)) : Prop :=
  ContDiffOn ℝ 1 f Ω ∧ ∀ z ∈ Ω, wirtingerDerivBar f z = 0

/-- Definitional presentation of `PaperLib.SplitComplex.IsSplitHolomorphicOn`. -/
lemma isSplitHolomorphicOn_def (f : SplitComplex ℝ → SplitComplex ℝ) (Ω : Set (SplitComplex ℝ)) :
    IsSplitHolomorphicOn f Ω = (ContDiffOn ℝ 1 f Ω ∧ ∀ z ∈ Ω, wirtingerDerivBar f z = 0) := rfl

@[grind =]
lemma isSplitHolomorphicOn_iff (f : SplitComplex ℝ → SplitComplex ℝ) (Ω : Set (SplitComplex ℝ)) :
    IsSplitHolomorphicOn f Ω ↔ ContDiffOn ℝ 1 f Ω ∧ ∀ z ∈ Ω, wirtingerDerivBar f z = 0 := Iff.rfl

/-- Split-Cauchy--Riemann characterization of `IsSplitHolomorphicOn` on an open set `Ω`:
`f = u + ω v` is split-holomorphic on `Ω` iff `f` is $C^1$ on `Ω` and satisfies
$u_x = v_y$ and $u_y = v_x$ on `Ω`. -/
theorem isSplitHolomorphicOn_iff_cauchyRiemann {f : SplitComplex ℝ → SplitComplex ℝ}
    {Ω : Set (SplitComplex ℝ)} (hΩ : IsOpen Ω) :
    IsSplitHolomorphicOn f Ω ↔
      ContDiffOn ℝ 1 f Ω ∧
        ∀ z ∈ Ω,
          derivRe (fun w ↦ (f w).re) z = derivIm (fun w ↦ (f w).im) z ∧
            derivIm (fun w ↦ (f w).re) z = derivRe (fun w ↦ (f w).im) z := by
  refine and_congr_right fun hf ↦ forall₂_congr fun z hz ↦ ?_
  obtain ⟨hre, him⟩ :=
    re_im_wirtingerDerivBar ((hf.contDiffAt (hΩ.mem_nhds hz)).differentiableAt one_ne_zero)
  refine ⟨fun h0 ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · rw [h0] at hre him; simp only [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero] at hre him
    exact ⟨by linarith, by linarith⟩
  · ext <;> [rw [hre, h1]; rw [him, h2]] <;> simp

/-- Characterization of `IsSplitHolomorphicOn` via `SplitComplex ℝ`-linearity of the real Fréchet
differential: $df_z(\xi) = (\partial_z f(z))\,\xi$ for all $z \in \Omega$ and $\xi$. -/
theorem isSplitHolomorphicOn_iff_fderiv_mul {f : SplitComplex ℝ → SplitComplex ℝ}
    {Ω : Set (SplitComplex ℝ)} :
    IsSplitHolomorphicOn f Ω ↔
      ContDiffOn ℝ 1 f Ω ∧
        ∀ z ∈ Ω, ∀ ξ : SplitComplex ℝ, fderiv ℝ f z ξ = wirtingerDeriv f z * ξ := by
  refine and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ⟨fun h0 ξ ↦ ?_, fun hlin ↦ ?_⟩
  · rw [fderiv_apply_eq_wirtingerDeriv_mul_add_wirtingerDerivBar_mul_star, h0, zero_mul, add_zero]
  · have h1 := hlin 1
    rw [fderiv_apply_eq_wirtingerDeriv_mul_add_wirtingerDerivBar_mul_star, star_one, mul_one,
      mul_one] at h1
    exact add_left_cancel (h1.trans (add_zero (wirtingerDeriv f z)).symm)

/-- A real-valued function `u : SplitComplex ℝ → ℝ` is split-harmonic on `Ω` if it is $C^2$ on `Ω`
and solves the one-dimensional wave equation $u_{xx} - u_{yy} = 0$ on `Ω`. -/
@[expose] def IsRealSplitHarmonicOn (u : SplitComplex ℝ → ℝ) (Ω : Set (SplitComplex ℝ)) : Prop :=
  ContDiffOn ℝ 2 u Ω ∧ ∀ z ∈ Ω, derivRe (derivRe u) z - derivIm (derivIm u) z = 0

/-- Definitional presentation of `PaperLib.SplitComplex.IsRealSplitHarmonicOn`. -/
lemma isRealSplitHarmonicOn_def (u : SplitComplex ℝ → ℝ) (Ω : Set (SplitComplex ℝ)) :
    IsRealSplitHarmonicOn u Ω =
      (ContDiffOn ℝ 2 u Ω ∧ ∀ z ∈ Ω, derivRe (derivRe u) z - derivIm (derivIm u) z = 0) := rfl

@[grind =]
lemma isRealSplitHarmonicOn_iff (u : SplitComplex ℝ → ℝ) (Ω : Set (SplitComplex ℝ)) :
    IsRealSplitHarmonicOn u Ω ↔
      ContDiffOn ℝ 2 u Ω ∧ ∀ z ∈ Ω, derivRe (derivRe u) z - derivIm (derivIm u) z = 0 := Iff.rfl

/-- A map `F : SplitComplex ℝ → SplitComplex ℝ` is split-harmonic on `Ω` if it is $C^2$ on `Ω`
and solves $F_{xx} - F_{yy} = 0$ on `Ω`. -/
@[expose] def IsSplitHarmonicOn (F : SplitComplex ℝ → SplitComplex ℝ)
    (Ω : Set (SplitComplex ℝ)) : Prop :=
  ContDiffOn ℝ 2 F Ω ∧ ∀ z ∈ Ω, derivRe (derivRe F) z - derivIm (derivIm F) z = 0

/-- Definitional presentation of `PaperLib.SplitComplex.IsSplitHarmonicOn`. -/
lemma isSplitHarmonicOn_def (F : SplitComplex ℝ → SplitComplex ℝ) (Ω : Set (SplitComplex ℝ)) :
    IsSplitHarmonicOn F Ω =
      (ContDiffOn ℝ 2 F Ω ∧ ∀ z ∈ Ω, derivRe (derivRe F) z - derivIm (derivIm F) z = 0) := rfl

@[grind =]
lemma isSplitHarmonicOn_iff (F : SplitComplex ℝ → SplitComplex ℝ) (Ω : Set (SplitComplex ℝ)) :
    IsSplitHarmonicOn F Ω ↔
      ContDiffOn ℝ 2 F Ω ∧ ∀ z ∈ Ω, derivRe (derivRe F) z - derivIm (derivIm F) z = 0 := Iff.rfl

private lemma contDiffOn_iff_re_and_im {n : WithTop ℕ∞} {F : SplitComplex ℝ → SplitComplex ℝ}
    {Ω : Set (SplitComplex ℝ)} :
    ContDiffOn ℝ n F Ω ↔
      ContDiffOn ℝ n (fun w ↦ (F w).re) Ω ∧ ContDiffOn ℝ n (fun w ↦ (F w).im) Ω := by
  refine ⟨fun hF ↦ ⟨reCLM.contDiff.comp_contDiffOn hF, imCLM.contDiff.comp_contDiffOn hF⟩, ?_⟩
  rintro ⟨hre, him⟩
  have heq : F = fun w ↦ ofRealCLM (F w).re + (F w).im • QuadraticAlgebra.omega := by
    funext w; ext <;> simp
  rw [heq]; exact (ofRealCLM.contDiff.comp_contDiffOn hre).add (him.smul contDiffOn_const)

private lemma differentiableAt_derivRe_and_derivIm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : SplitComplex ℝ → E} {Ω : Set (SplitComplex ℝ)} {z : SplitComplex ℝ}
    (hF : ContDiffOn ℝ 2 F Ω) (hΩ : IsOpen Ω) (hz : z ∈ Ω) :
    DifferentiableAt ℝ (derivRe F) z ∧ DifferentiableAt ℝ (derivIm F) z := by
  have hF' : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) F Ω := by norm_num; exact hF
  exact ⟨((contDiffOn_derivRe hF' hΩ).contDiffAt (hΩ.mem_nhds hz)).differentiableAt one_ne_zero,
    ((contDiffOn_derivIm hF' hΩ).contDiffAt (hΩ.mem_nhds hz)).differentiableAt one_ne_zero⟩

private lemma comp_snd_derivRe {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] G) {F : SplitComplex ℝ → E}
    {Ω : Set (SplitComplex ℝ)} {z : SplitComplex ℝ}
    (hF : ContDiffOn ℝ 2 F Ω) (hΩ : IsOpen Ω) (hz : z ∈ Ω) :
    L (derivRe (derivRe F) z) = derivRe (derivRe (fun w ↦ L (F w))) z ∧
      L (derivIm (derivIm F) z) = derivIm (derivIm (fun w ↦ L (F w))) z := by
  obtain ⟨hd_re, hd_im⟩ := differentiableAt_derivRe_and_derivIm hF hΩ hz
  have hev_re : (fun w ↦ L (derivRe F w)) =ᶠ[𝓝 z] derivRe (fun w ↦ L (F w)) := by
    filter_upwards [hΩ.mem_nhds hz] with w hw
    exact (clm_comp_derivRe L
      ((hF.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by norm_num))).symm
  have hev_im : (fun w ↦ L (derivIm F w)) =ᶠ[𝓝 z] derivIm (fun w ↦ L (F w)) := by
    filter_upwards [hΩ.mem_nhds hz] with w hw
    exact (clm_comp_derivIm L
      ((hF.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by norm_num))).symm
  exact ⟨(clm_comp_derivRe L hd_re).symm.trans (derivRe_eq_of_eventuallyEq hev_re),
    (clm_comp_derivIm L hd_im).symm.trans (derivIm_eq_of_eventuallyEq hev_im)⟩

/-- On an open set `Ω`, `F : SplitComplex ℝ → SplitComplex ℝ` is split-harmonic iff both its real
and split-imaginary coordinate functions are real split-harmonic on `Ω`. -/
theorem isSplitHarmonicOn_iff_re_and_im {F : SplitComplex ℝ → SplitComplex ℝ}
    {Ω : Set (SplitComplex ℝ)} (hΩ : IsOpen Ω) :
    IsSplitHarmonicOn F Ω ↔
      IsRealSplitHarmonicOn (fun w ↦ (F w).re) Ω ∧
        IsRealSplitHarmonicOn (fun w ↦ (F w).im) Ω := by
  rw [isSplitHarmonicOn_iff, isRealSplitHarmonicOn_iff, isRealSplitHarmonicOn_iff,
    contDiffOn_iff_re_and_im]
  constructor
  · rintro ⟨⟨hre, him⟩, hwave⟩
    have hF : ContDiffOn ℝ 2 F Ω := contDiffOn_iff_re_and_im.mpr ⟨hre, him⟩
    refine ⟨⟨hre, fun z hz ↦ ?_⟩, ⟨him, fun z hz ↦ ?_⟩⟩
    · obtain ⟨h1, h2⟩ := comp_snd_derivRe reCLM hF hΩ hz
      simpa [map_sub, h1, h2] using congrArg reCLM (hwave z hz)
    · obtain ⟨h1, h2⟩ := comp_snd_derivRe imCLM hF hΩ hz
      simpa [map_sub, h1, h2] using congrArg imCLM (hwave z hz)
  · rintro ⟨⟨hre, hre_w⟩, ⟨him, him_w⟩⟩
    have hF : ContDiffOn ℝ 2 F Ω := contDiffOn_iff_re_and_im.mpr ⟨hre, him⟩
    refine ⟨⟨hre, him⟩, fun z hz ↦ ?_⟩
    obtain ⟨hr1, hr2⟩ := comp_snd_derivRe reCLM hF hΩ hz
    obtain ⟨hi1, hi2⟩ := comp_snd_derivRe imCLM hF hΩ hz
    ext
    · change reCLM (derivRe (derivRe F) z - derivIm (derivIm F) z) = 0
      rw [map_sub, hr1, hr2]; exact hre_w z hz
    · change imCLM (derivRe (derivRe F) z - derivIm (derivIm F) z) = 0
      rw [map_sub, hi1, hi2]; exact him_w z hz

/-- Symmetry of mixed partial derivatives $\partial_x \partial_y F = \partial_y \partial_x F$ for
$C^2$ Banach-space-valued maps on an open domain `Ω`. -/
theorem derivRe_derivIm_eq_derivIm_derivRe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SplitComplex ℝ → E} {Ω : Set (SplitComplex ℝ)} {z : SplitComplex ℝ}
    (hF : ContDiffOn ℝ 2 F Ω) (hΩ : IsOpen Ω) (hz : z ∈ Ω) :
    derivRe (derivIm F) z = derivIm (derivRe F) z := by
  have hg : ContDiffAt ℝ 2 F z := hF.contDiffAt (hΩ.mem_nhds hz)
  have hD : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h1 := (hD.hasFDerivAt.clm_apply (hasFDerivAt_const QuadraticAlgebra.omega z)).fderiv
  have h2 := (hD.hasFDerivAt.clm_apply (hasFDerivAt_const (1 : SplitComplex ℝ) z)).fderiv
  change fderiv ℝ (derivIm F) z = _ at h1; change fderiv ℝ (derivRe F) z = _ at h2
  rw [derivRe_def, h1, derivIm_def, h2]
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact hg.isSymmSndFDerivAt (by simp) 1 QuadraticAlgebra.omega

/-- Null wave-operator factorization $4\,\partial_-\partial_+ F = F_{xx} - F_{yy}$ for $C^2$
Banach-space-valued maps on an open domain `Ω`. -/
theorem four_smul_derivMinus_derivPlus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SplitComplex ℝ → E} {Ω : Set (SplitComplex ℝ)} {z : SplitComplex ℝ}
    (hF : ContDiffOn ℝ 2 F Ω) (hΩ : IsOpen Ω) (hz : z ∈ Ω) :
    4 • derivMinus (derivPlus F) z = derivRe (derivRe F) z - derivIm (derivIm F) z := by
  obtain ⟨hd_re, hd_im⟩ := differentiableAt_derivRe_and_derivIm hF hΩ hz
  change 4 • derivMinus (fun w ↦ (2 : ℝ)⁻¹ • (derivRe F w + derivIm F w)) z = _
  rw [derivMinus_def, derivRe_const_smul, derivIm_const_smul, derivRe_add hd_re hd_im,
    derivIm_add hd_re hd_im, derivRe_derivIm_eq_derivIm_derivRe hF hΩ hz,
    ← Nat.cast_smul_eq_nsmul ℝ]
  module

/-- Dual null wave-operator factorization $4\,\partial_+\partial_- F = F_{xx} - F_{yy}$ for $C^2$
Banach-space-valued maps on an open domain `Ω`. -/
theorem four_smul_derivPlus_derivMinus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SplitComplex ℝ → E} {Ω : Set (SplitComplex ℝ)} {z : SplitComplex ℝ}
    (hF : ContDiffOn ℝ 2 F Ω) (hΩ : IsOpen Ω) (hz : z ∈ Ω) :
    4 • derivPlus (derivMinus F) z = derivRe (derivRe F) z - derivIm (derivIm F) z := by
  obtain ⟨hd_re, hd_im⟩ := differentiableAt_derivRe_and_derivIm hF hΩ hz
  change 4 • derivPlus (fun w ↦ (2 : ℝ)⁻¹ • (derivRe F w - derivIm F w)) z = _
  rw [derivPlus_def, derivRe_const_smul, derivIm_const_smul, derivRe_sub hd_re hd_im,
    derivIm_sub hd_re hd_im, derivRe_derivIm_eq_derivIm_derivRe hF hΩ hz,
    ← Nat.cast_smul_eq_nsmul ℝ]
  module

private lemma omega_mul_derivIm_props {F : SplitComplex ℝ → SplitComplex ℝ}
    {Ω : Set (SplitComplex ℝ)} {z : SplitComplex ℝ}
    (hF : ContDiffOn ℝ 2 F Ω) (hΩ : IsOpen Ω) (hz : z ∈ Ω) :
    DifferentiableAt ℝ (derivRe F) z ∧
      DifferentiableAt ℝ (fun w ↦ QuadraticAlgebra.omega * derivIm F w) z ∧
      derivRe (fun w ↦ QuadraticAlgebra.omega * derivIm F w) z =
        QuadraticAlgebra.omega * derivIm (derivRe F) z ∧
      derivIm (fun w ↦ QuadraticAlgebra.omega * derivIm F w) z =
        QuadraticAlgebra.omega * derivIm (derivIm F) z := by
  obtain ⟨hd_re, hd_im⟩ := differentiableAt_derivRe_and_derivIm hF hΩ hz
  let Lω : SplitComplex ℝ →L[ℝ] SplitComplex ℝ := mulBilinear QuadraticAlgebra.omega
  have hre_ω : derivRe (fun w ↦ QuadraticAlgebra.omega * derivIm F w) z =
      QuadraticAlgebra.omega * derivRe (derivIm F) z := clm_comp_derivRe Lω hd_im
  refine ⟨hd_re, Lω.differentiableAt.comp z hd_im, ?_, clm_comp_derivIm Lω hd_im⟩
  rw [hre_ω, derivRe_derivIm_eq_derivIm_derivRe hF hΩ hz]

/-- Wave factorization $4\,\partial_{\overline{z}}\partial_z F = F_{xx} - F_{yy}$ for $C^2$ maps
`F : SplitComplex ℝ → SplitComplex ℝ` on an open domain `Ω`. -/
theorem four_smul_wirtingerDerivBar_wirtingerDeriv {F : SplitComplex ℝ → SplitComplex ℝ}
    {Ω : Set (SplitComplex ℝ)} {z : SplitComplex ℝ}
    (hF : ContDiffOn ℝ 2 F Ω) (hΩ : IsOpen Ω) (hz : z ∈ Ω) :
    4 • wirtingerDerivBar (wirtingerDeriv F) z =
      derivRe (derivRe F) z - derivIm (derivIm F) z := by
  obtain ⟨hd_re, hd_ωim, hre_ω, him_ω⟩ := omega_mul_derivIm_props hF hΩ hz
  change 4 • wirtingerDerivBar
    (fun w ↦ (2 : ℝ)⁻¹ • (derivRe F w + QuadraticAlgebra.omega * derivIm F w)) z = _
  rw [wirtingerDerivBar_def, derivRe_const_smul, derivIm_const_smul, derivRe_add hd_re hd_ωim,
    derivIm_add hd_re hd_ωim, hre_ω, him_ω, ← Nat.cast_smul_eq_nsmul ℝ]
  ext <;> simp <;> ring

/-- Commuted wave factorization $4\,\partial_z\partial_{\overline{z}} F = F_{xx} - F_{yy}$ for
$C^2$ maps `F : SplitComplex ℝ → SplitComplex ℝ` on an open domain `Ω`. -/
theorem four_smul_wirtingerDeriv_wirtingerDerivBar {F : SplitComplex ℝ → SplitComplex ℝ}
    {Ω : Set (SplitComplex ℝ)} {z : SplitComplex ℝ}
    (hF : ContDiffOn ℝ 2 F Ω) (hΩ : IsOpen Ω) (hz : z ∈ Ω) :
    4 • wirtingerDeriv (wirtingerDerivBar F) z =
      derivRe (derivRe F) z - derivIm (derivIm F) z := by
  obtain ⟨hd_re, hd_ωim, hre_ω, him_ω⟩ := omega_mul_derivIm_props hF hΩ hz
  change 4 • wirtingerDeriv
    (fun w ↦ (2 : ℝ)⁻¹ • (derivRe F w - QuadraticAlgebra.omega * derivIm F w)) z = _
  rw [wirtingerDeriv_def, derivRe_const_smul, derivIm_const_smul, derivRe_sub hd_re hd_ωim,
    derivIm_sub hd_re hd_ωim, hre_ω, him_ω, ← Nat.cast_smul_eq_nsmul ℝ]
  ext <;> simp <;> ring

/-- On an open set `Ω`, a map `F` is split-harmonic iff it is $C^2$ on `Ω` and
$\partial_{\overline{z}}\partial_z F = 0$ on `Ω`. -/
theorem isSplitHarmonicOn_iff_wirtingerDerivBar_wirtingerDeriv
    {F : SplitComplex ℝ → SplitComplex ℝ} {Ω : Set (SplitComplex ℝ)} (hΩ : IsOpen Ω) :
    IsSplitHarmonicOn F Ω ↔
      ContDiffOn ℝ 2 F Ω ∧ ∀ z ∈ Ω, wirtingerDerivBar (wirtingerDeriv F) z = 0 := by
  refine and_congr_right fun hF ↦ forall₂_congr fun z hz ↦ ?_
  rw [← four_smul_wirtingerDerivBar_wirtingerDeriv hF hΩ hz, ← Nat.cast_smul_eq_nsmul ℝ]
  exact smul_eq_zero_iff_right (by norm_num)

/-- Every $C^2$ split-holomorphic map on an open set `Ω` is split-harmonic on `Ω`. -/
theorem IsSplitHolomorphicOn.isSplitHarmonicOn {f : SplitComplex ℝ → SplitComplex ℝ}
    {Ω : Set (SplitComplex ℝ)} (hf : IsSplitHolomorphicOn f Ω)
    (hC2 : ContDiffOn ℝ 2 f Ω) (hΩ : IsOpen Ω) :
    IsSplitHarmonicOn f Ω := by
  refine ⟨hC2, fun z hz ↦ ?_⟩
  rw [← four_smul_wirtingerDeriv_wirtingerDerivBar hC2 hΩ hz]
  have hev : wirtingerDerivBar f =ᶠ[𝓝 z] 0 :=
    eventually_of_mem (hΩ.mem_nhds hz) fun w hw ↦ hf.2 w hw
  rw [wirtingerDeriv_eq_of_eventuallyEq hev, wirtingerDeriv_zero, smul_zero]

/-- A real-valued function `v` is a split-harmonic conjugate of `u` on `Ω` if `v` is $C^2$ on `Ω`
and satisfies the split-Cauchy--Riemann system $u_x = v_y$, $u_y = v_x$ on `Ω`. -/
@[expose] def IsSplitHarmonicConjugateOn (u v : SplitComplex ℝ → ℝ)
    (Ω : Set (SplitComplex ℝ)) : Prop :=
  ContDiffOn ℝ 2 v Ω ∧ ∀ z ∈ Ω, derivRe u z = derivIm v z ∧ derivIm u z = derivRe v z

/-- Definitional presentation of `PaperLib.SplitComplex.IsSplitHarmonicConjugateOn`. -/
lemma isSplitHarmonicConjugateOn_def (u v : SplitComplex ℝ → ℝ) (Ω : Set (SplitComplex ℝ)) :
    IsSplitHarmonicConjugateOn u v Ω =
      (ContDiffOn ℝ 2 v Ω ∧ ∀ z ∈ Ω, derivRe u z = derivIm v z ∧ derivIm u z = derivRe v z) := rfl

@[grind =]
lemma isSplitHarmonicConjugateOn_iff (u v : SplitComplex ℝ → ℝ) (Ω : Set (SplitComplex ℝ)) :
    IsSplitHarmonicConjugateOn u v Ω ↔
      ContDiffOn ℝ 2 v Ω ∧ ∀ z ∈ Ω, derivRe u z = derivIm v z ∧ derivIm u z = derivRe v z :=
  Iff.rfl

/-- When `Ω` is open and `u` is $C^2$ on `Ω`, `v` is a split-harmonic conjugate of `u` on `Ω` iff
`v` is $C^2$ on `Ω` and `z ↦ ⟨u z, v z⟩` is split-holomorphic on `Ω`. -/
theorem isSplitHarmonicConjugateOn_iff_isSplitHolomorphicOn
    {u v : SplitComplex ℝ → ℝ} {Ω : Set (SplitComplex ℝ)}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) :
    IsSplitHarmonicConjugateOn u v Ω ↔
      ContDiffOn ℝ 2 v Ω ∧ IsSplitHolomorphicOn (fun z ↦ ⟨u z, v z⟩) Ω := by
  rw [isSplitHarmonicConjugateOn_iff, isSplitHolomorphicOn_iff_cauchyRiemann hΩ]
  refine and_congr_right fun hv ↦ ⟨fun hcr ↦ ⟨?_, hcr⟩, fun h ↦ h.2⟩
  exact contDiffOn_iff_re_and_im.mpr ⟨hu.of_le one_le_two, hv.of_le one_le_two⟩

/-! ### 4. Peirce null decomposition -/

/-- Peirce decomposition of `wirtingerDeriv` in the null idempotent basis $\{e_-, e_+\}$:
$\partial_z f = (\partial_- f_-) e_- + (\partial_+ f_+) e_+$ for `f` differentiable at `z`. -/
theorem wirtingerDeriv_eq_smul_eMinus_add_smul_ePlus
    {f : SplitComplex ℝ → SplitComplex ℝ} {z : SplitComplex ℝ} (hf : DifferentiableAt ℝ f z) :
    wirtingerDeriv f z =
      derivMinus (fun w ↦ (toNullCoordsCLE (f w)).1) z • eMinus +
        derivPlus (fun w ↦ (toNullCoordsCLE (f w)).2) z • ePlus := by
  let L₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp toNullCoordsCLE.toContinuousLinearMap
  let L₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp toNullCoordsCLE.toContinuousLinearMap
  have hm : derivMinus (fun w ↦ (toNullCoordsCLE (f w)).1) z = L₁ (derivMinus f z) :=
    clm_comp_derivMinus L₁ hf
  have hp : derivPlus (fun w ↦ (toNullCoordsCLE (f w)).2) z = L₂ (derivPlus f z) :=
    clm_comp_derivPlus L₂ hf
  apply toNullCoordsAlgEquiv.injective
  rw [toNullCoordsAlgEquiv_smul_eMinus_add_smul_ePlus, hm, hp]
  ext <;> simp [L₁, L₂, wirtingerDeriv_def, derivMinus_def, derivPlus_def] <;> ring

/-- Peirce decomposition of `wirtingerDerivBar` in the null idempotent basis $\{e_-, e_+\}$:
$\partial_{\overline{z}} f = (\partial_+ f_-) e_- + (\partial_- f_+) e_+$ for `f` differentiable
at `z`. -/
theorem wirtingerDerivBar_eq_smul_eMinus_add_smul_ePlus
    {f : SplitComplex ℝ → SplitComplex ℝ} {z : SplitComplex ℝ} (hf : DifferentiableAt ℝ f z) :
    wirtingerDerivBar f z =
      derivPlus (fun w ↦ (toNullCoordsCLE (f w)).1) z • eMinus +
        derivMinus (fun w ↦ (toNullCoordsCLE (f w)).2) z • ePlus := by
  let L₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp toNullCoordsCLE.toContinuousLinearMap
  let L₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp toNullCoordsCLE.toContinuousLinearMap
  have hp : derivPlus (fun w ↦ (toNullCoordsCLE (f w)).1) z = L₁ (derivPlus f z) :=
    clm_comp_derivPlus L₁ hf
  have hm : derivMinus (fun w ↦ (toNullCoordsCLE (f w)).2) z = L₂ (derivMinus f z) :=
    clm_comp_derivMinus L₂ hf
  apply toNullCoordsAlgEquiv.injective
  rw [toNullCoordsAlgEquiv_smul_eMinus_add_smul_ePlus, hp, hm]
  ext <;> simp [L₁, L₂, wirtingerDerivBar_def, derivMinus_def, derivPlus_def] <;> ring

/-- Null-coordinate characterization of `IsSplitHolomorphicOn` on an open set `Ω`:
`f` is split-holomorphic on `Ω` iff `f` is $C^1$ on `Ω` and $\partial_+ f_- = 0$,
$\partial_- f_+ = 0$ on `Ω`. -/
theorem isSplitHolomorphicOn_iff_null {f : SplitComplex ℝ → SplitComplex ℝ}
    {Ω : Set (SplitComplex ℝ)} (hΩ : IsOpen Ω) :
    IsSplitHolomorphicOn f Ω ↔
      ContDiffOn ℝ 1 f Ω ∧
        ∀ z ∈ Ω,
          derivPlus (fun w ↦ (toNullCoordsCLE (f w)).1) z = 0 ∧
            derivMinus (fun w ↦ (toNullCoordsCLE (f w)).2) z = 0 := by
  refine and_congr_right fun hf ↦ forall₂_congr fun z hz ↦ ?_
  rw [wirtingerDerivBar_eq_smul_eMinus_add_smul_ePlus
    ((hf.contDiffAt (hΩ.mem_nhds hz)).differentiableAt one_ne_zero),
    smul_eMinus_add_smul_ePlus_eq_iff]
  simp

/-! ### 5. `SplitComplex ℝ`-linearity, Leibniz product rules, and conjugation rules -/

/-- `wirtingerDeriv` is additive on real-differentiable maps. -/
theorem wirtingerDeriv_add {f g : SplitComplex ℝ → SplitComplex ℝ} {z : SplitComplex ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDeriv (fun w ↦ f w + g w) z = wirtingerDeriv f z + wirtingerDeriv g z := by
  rw [wirtingerDeriv_def, derivRe_add hf hg, derivIm_add hf hg, wirtingerDeriv_def,
    wirtingerDeriv_def, mul_add]
  module

/-- `wirtingerDeriv` preserves subtraction of real-differentiable maps. -/
theorem wirtingerDeriv_sub {f g : SplitComplex ℝ → SplitComplex ℝ} {z : SplitComplex ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDeriv (fun w ↦ f w - g w) z = wirtingerDeriv f z - wirtingerDeriv g z := by
  rw [wirtingerDeriv_def, derivRe_sub hf hg, derivIm_sub hf hg, wirtingerDeriv_def,
    wirtingerDeriv_def, mul_sub]
  module

/-- `wirtingerDeriv` is `SplitComplex ℝ`-linear on real-differentiable maps. -/
theorem wirtingerDeriv_const_mul (c : SplitComplex ℝ) {f : SplitComplex ℝ → SplitComplex ℝ}
    {z : SplitComplex ℝ} (hf : DifferentiableAt ℝ f z) :
    wirtingerDeriv (fun w ↦ c * f w) z = c * wirtingerDeriv f z := by
  have hre : derivRe (fun w ↦ c * f w) z = c * derivRe f z :=
    clm_comp_derivRe (mulBilinear c) hf
  have him : derivIm (fun w ↦ c * f w) z = c * derivIm f z :=
    clm_comp_derivIm (mulBilinear c) hf
  rw [wirtingerDeriv_def, hre, him, wirtingerDeriv_def]; ext <;> simp <;> ring

/-- `wirtingerDerivBar` is additive on real-differentiable maps. -/
theorem wirtingerDerivBar_add {f g : SplitComplex ℝ → SplitComplex ℝ} {z : SplitComplex ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDerivBar (fun w ↦ f w + g w) z = wirtingerDerivBar f z + wirtingerDerivBar g z := by
  rw [wirtingerDerivBar_def, derivRe_add hf hg, derivIm_add hf hg, wirtingerDerivBar_def,
    wirtingerDerivBar_def, mul_add]
  module

/-- `wirtingerDerivBar` preserves subtraction of real-differentiable maps. -/
theorem wirtingerDerivBar_sub {f g : SplitComplex ℝ → SplitComplex ℝ} {z : SplitComplex ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDerivBar (fun w ↦ f w - g w) z = wirtingerDerivBar f z - wirtingerDerivBar g z := by
  rw [wirtingerDerivBar_def, derivRe_sub hf hg, derivIm_sub hf hg, wirtingerDerivBar_def,
    wirtingerDerivBar_def, mul_sub]
  module

/-- `wirtingerDerivBar` is `SplitComplex ℝ`-linear on real-differentiable maps. -/
theorem wirtingerDerivBar_const_mul (c : SplitComplex ℝ) {f : SplitComplex ℝ → SplitComplex ℝ}
    {z : SplitComplex ℝ} (hf : DifferentiableAt ℝ f z) :
    wirtingerDerivBar (fun w ↦ c * f w) z = c * wirtingerDerivBar f z := by
  have hre : derivRe (fun w ↦ c * f w) z = c * derivRe f z :=
    clm_comp_derivRe (mulBilinear c) hf
  have him : derivIm (fun w ↦ c * f w) z = c * derivIm f z :=
    clm_comp_derivIm (mulBilinear c) hf
  rw [wirtingerDerivBar_def, hre, him, wirtingerDerivBar_def]; ext <;> simp <;> ring

private lemma fderiv_mul_apply {f g : SplitComplex ℝ → SplitComplex ℝ} {z : SplitComplex ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (v : SplitComplex ℝ) :
    fderiv ℝ (fun w ↦ f w * g w) z v = fderiv ℝ f z v * g z + f z * fderiv ℝ g z v := by
  have hprod := (isBoundedBilinearMap_mul.hasFDerivAt (f z, g z)).comp z
    (hf.hasFDerivAt.prodMk hg.hasFDerivAt)
  change fderiv ℝ ((fun p : SplitComplex ℝ × SplitComplex ℝ ↦ p.1 * p.2) ∘ fun w ↦ (f w, g w))
    z v = _
  rw [hprod.fderiv]; simp [IsBoundedBilinearMap.deriv, add_comm]

/-- Leibniz product rule for `wirtingerDeriv`:
$\partial_z(fg) = (\partial_z f) g + f (\partial_z g)$. -/
theorem wirtingerDeriv_mul {f g : SplitComplex ℝ → SplitComplex ℝ} {z : SplitComplex ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDeriv (fun w ↦ f w * g w) z =
      wirtingerDeriv f z * g z + f z * wirtingerDeriv g z := by
  rw [wirtingerDeriv_def, derivRe_def, derivIm_def, fderiv_mul_apply hf hg, fderiv_mul_apply hf hg,
    wirtingerDeriv_def, wirtingerDeriv_def, derivRe_def, derivIm_def, derivRe_def, derivIm_def]
  ext <;> simp <;> ring

/-- Leibniz product rule for `wirtingerDerivBar`:
$\partial_{\overline{z}}(fg) = (\partial_{\overline{z}} f) g + f (\partial_{\overline{z}} g)$. -/
theorem wirtingerDerivBar_mul {f g : SplitComplex ℝ → SplitComplex ℝ} {z : SplitComplex ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDerivBar (fun w ↦ f w * g w) z =
      wirtingerDerivBar f z * g z + f z * wirtingerDerivBar g z := by
  rw [wirtingerDerivBar_def, derivRe_def, derivIm_def, fderiv_mul_apply hf hg,
    fderiv_mul_apply hf hg, wirtingerDerivBar_def, wirtingerDerivBar_def, derivRe_def, derivIm_def,
    derivRe_def, derivIm_def]
  ext <;> simp <;> ring

/-- Conjugation rule $\partial_z(f^*) = (\partial_{\overline{z}} f)^*$. -/
theorem wirtingerDeriv_star_comp (f : SplitComplex ℝ → SplitComplex ℝ) (z : SplitComplex ℝ) :
    wirtingerDeriv (fun w ↦ star (f w)) z = star (wirtingerDerivBar f z) := by
  have hre : derivRe (fun w ↦ star (f w)) z = star (derivRe f z) := by
    change fderiv ℝ (conjLIE.toContinuousLinearEquiv ∘ f) z 1 = _
    rw [conjLIE.toContinuousLinearEquiv.comp_fderiv]; rfl
  have him : derivIm (fun w ↦ star (f w)) z = star (derivIm f z) := by
    change fderiv ℝ (conjLIE.toContinuousLinearEquiv ∘ f) z QuadraticAlgebra.omega = _
    rw [conjLIE.toContinuousLinearEquiv.comp_fderiv]; rfl
  rw [wirtingerDeriv_def, hre, him, wirtingerDerivBar_def]; ext <;> simp <;> ring

/-- Conjugation rule $(\partial_{\overline{z}} f)^* = \partial_z(f^*)$. -/
theorem star_wirtingerDerivBar (f : SplitComplex ℝ → SplitComplex ℝ) (z : SplitComplex ℝ) :
    star (wirtingerDerivBar f z) = wirtingerDeriv (fun w ↦ star (f w)) z :=
  (wirtingerDeriv_star_comp f z).symm

/-- Conjugation rule $\partial_{\overline{z}}(f^*) = (\partial_z f)^*$. -/
theorem wirtingerDerivBar_star_comp (f : SplitComplex ℝ → SplitComplex ℝ) (z : SplitComplex ℝ) :
    wirtingerDerivBar (fun w ↦ star (f w)) z = star (wirtingerDeriv f z) := by
  simpa [star_involutive.comp_self] using
    (congrArg star (wirtingerDeriv_star_comp (fun w ↦ star (f w)) z)).symm

/-- Conjugation rule $(\partial_z f)^* = \partial_{\overline{z}}(f^*)$. -/
theorem star_wirtingerDeriv (f : SplitComplex ℝ → SplitComplex ℝ) (z : SplitComplex ℝ) :
    star (wirtingerDeriv f z) = wirtingerDerivBar (fun w ↦ star (f w)) z :=
  (wirtingerDerivBar_star_comp f z).symm

/-- The split-Wirtinger derivative of conjugation vanishes: $\partial_z(z^*) = 0$. -/
@[simp, grind =]
theorem wirtingerDeriv_star (z : SplitComplex ℝ) :
    wirtingerDeriv (star : SplitComplex ℝ → SplitComplex ℝ) z = 0 := by
  simpa using wirtingerDeriv_star_comp (fun w ↦ w) z

/-- The conjugate split-Wirtinger derivative of conjugation is `1`:
$\partial_{\overline{z}}(z^*) = 1$. -/
@[simp, grind =]
theorem wirtingerDerivBar_star (z : SplitComplex ℝ) :
    wirtingerDerivBar (star : SplitComplex ℝ → SplitComplex ℝ) z = 1 := by
  simpa using wirtingerDerivBar_star_comp (fun w ↦ w) z

/-! ### 6. Total algebra inversion, integer powers, and power rules -/

/-- Totalized split-complex inversion $z \mapsto (z.\mathrm{re}^2 - z.\mathrm{im}^2)^{-1} z^*$,
which equals the multiplicative inverse on `{z | IsUnit z}` and `0` on the null cone
$z.\mathrm{re}^2 = z.\mathrm{im}^2$. -/
@[expose] noncomputable def inv (z : SplitComplex ℝ) : SplitComplex ℝ :=
  (z.re ^ 2 - z.im ^ 2)⁻¹ • star z

/-- Definitional presentation of `PaperLib.SplitComplex.inv`. -/
lemma inv_def (z : SplitComplex ℝ) : inv z = (z.re ^ 2 - z.im ^ 2)⁻¹ • star z := rfl

@[simp, grind =]
lemma re_inv (z : SplitComplex ℝ) : (inv z).re = (z.re ^ 2 - z.im ^ 2)⁻¹ * z.re := by
  simp [inv_def]

@[simp, grind =]
lemma im_inv (z : SplitComplex ℝ) : (inv z).im = -((z.re ^ 2 - z.im ^ 2)⁻¹ * z.im) := by
  simp [inv_def]

@[simp, grind =] lemma inv_zero : inv 0 = 0 := by simp [inv_def]

@[simp, grind =] lemma inv_one : inv 1 = 1 := by ext <;> simp

@[simp, grind =] lemma inv_omega : inv QuadraticAlgebra.omega = QuadraticAlgebra.omega := by
  ext <;> simp

@[simp, grind =]
lemma star_inv (z : SplitComplex ℝ) : star (inv z) = inv (star z) := by ext <;> simp

lemma isUnit_real_iff (z : SplitComplex ℝ) : IsUnit z ↔ z.re ^ 2 - z.im ^ 2 ≠ 0 := by
  rw [isUnit_iff_re_sq_sub_im_sq_isUnit, isUnit_iff_ne_zero]

/-- Null-coordinate unit criterion over `ℝ`: `IsUnit z ↔ z.re - z.im ≠ 0 ∧ z.re + z.im ≠ 0`. -/
lemma isUnit_real_iff_null_ne_zero (z : SplitComplex ℝ) :
    IsUnit z ↔ z.re - z.im ≠ 0 ∧ z.re + z.im ≠ 0 := by
  rw [isUnit_iff_sub_and_add_isUnit, isUnit_iff_ne_zero, isUnit_iff_ne_zero]

/-- Right multiplicative inverse law `z * inv z = 1` for units `z : SplitComplex ℝ`. -/
theorem mul_inv_cancel {z : SplitComplex ℝ} (hz : IsUnit z) : z * inv z = 1 := by
  have hne : z.re ^ 2 - z.im ^ 2 ≠ 0 := (isUnit_real_iff z).mp hz
  ext
  · simp only [QuadraticAlgebra.re_mul, re_inv, im_inv, one_mul, QuadraticAlgebra.re_one]
    rw [show z.re * ((z.re ^ 2 - z.im ^ 2)⁻¹ * z.re) + z.im * -((z.re ^ 2 - z.im ^ 2)⁻¹ * z.im) =
      (z.re ^ 2 - z.im ^ 2)⁻¹ * (z.re ^ 2 - z.im ^ 2) by ring, inv_mul_cancel₀ hne]
  · simp only [QuadraticAlgebra.im_mul, re_inv, im_inv, zero_mul, add_zero, QuadraticAlgebra.im_one]
    ring

/-- Left multiplicative inverse law `inv z * z = 1` for units `z : SplitComplex ℝ`. -/
theorem inv_mul_cancel {z : SplitComplex ℝ} (hz : IsUnit z) : inv z * z = 1 := by
  rw [mul_comm, mul_inv_cancel hz]

/-- In null coordinates, `inv z` acts componentwise as `((z.re - z.im)⁻¹, (z.re + z.im)⁻¹)`
whenever `IsUnit z`. -/
theorem toNullCoordsCLE_inv {z : SplitComplex ℝ} (hz : IsUnit z) :
    toNullCoordsCLE (inv z) = ((z.re - z.im)⁻¹, (z.re + z.im)⁻¹) := by
  obtain ⟨hu, hv⟩ := (isUnit_real_iff_null_ne_zero z).mp hz
  have hmul : toNullCoordsAlgEquiv z * toNullCoordsAlgEquiv (inv z) = 1 := by
    rw [← map_mul, mul_inv_cancel hz, map_one]
  ext
  · exact mul_left_cancel₀ hu ((congrArg Prod.fst hmul).trans (mul_inv_cancel₀ hu).symm)
  · exact mul_left_cancel₀ hv ((congrArg Prod.snd hmul).trans (mul_inv_cancel₀ hv).symm)

/-- Totalized integer power on `SplitComplex ℝ`: $z^n$ for $n \ge 0$ and $(\mathrm{inv}\,z)^{-n}$
for $n < 0$. -/
@[expose] noncomputable def zpow (z : SplitComplex ℝ) : ℤ → SplitComplex ℝ
  | Int.ofNat n => z ^ n
  | Int.negSucc k => inv z ^ (k + 1)

/-- Definitional presentation of `PaperLib.SplitComplex.zpow`. -/
lemma zpow_def (z : SplitComplex ℝ) (n : ℤ) :
    zpow z n = match n with | Int.ofNat k => z ^ k | Int.negSucc k => inv z ^ (k + 1) := rfl

@[simp, grind =] lemma zpow_ofNat (z : SplitComplex ℝ) (n : ℕ) : zpow z (Int.ofNat n) = z ^ n := rfl

@[simp, grind =] lemma zpow_natCast (z : SplitComplex ℝ) (n : ℕ) : zpow z (n : ℤ) = z ^ n := rfl

@[simp, grind =]
lemma zpow_negSucc (z : SplitComplex ℝ) (k : ℕ) : zpow z (Int.negSucc k) = inv z ^ (k + 1) := rfl

@[simp, grind =] lemma zpow_zero (z : SplitComplex ℝ) : zpow z 0 = 1 := rfl

@[simp, grind =] lemma zpow_one (z : SplitComplex ℝ) : zpow z 1 = z := pow_one z

@[simp, grind =] lemma zpow_neg_one (z : SplitComplex ℝ) : zpow z (-1) = inv z := pow_one (inv z)

/-- Conjugation commutes with `zpow` for all `z : SplitComplex ℝ` and `n : ℤ`. -/
@[simp, grind =]
theorem star_zpow (z : SplitComplex ℝ) (n : ℤ) : star (zpow z n) = zpow (star z) n := by
  cases n with
  | ofNat k => exact star_pow z k
  | negSucc k => rw [zpow_negSucc, zpow_negSucc, star_pow, star_inv]

/-- In null coordinates, `zpow z n` acts componentwise as `((z.re - z.im) ^ n, (z.re + z.im) ^ n)`
for every unit `z : SplitComplex ℝ` and `n : ℤ`. -/
theorem toNullCoordsCLE_zpow {z : SplitComplex ℝ} (hz : IsUnit z) (n : ℤ) :
    toNullCoordsCLE (zpow z n) = ((z.re - z.im) ^ n, (z.re + z.im) ^ n) := by
  cases n with
  | ofNat k =>
    change toNullCoordsAlgEquiv (z ^ k) = ((z.re - z.im) ^ (k : ℤ), (z.re + z.im) ^ (k : ℤ))
    rw [map_pow, _root_.zpow_natCast, _root_.zpow_natCast]; rfl
  | negSucc k =>
    have hinv : toNullCoordsAlgEquiv (inv z) = ((z.re - z.im)⁻¹, (z.re + z.im)⁻¹) :=
      toNullCoordsCLE_inv hz
    change toNullCoordsAlgEquiv (inv z ^ (k + 1)) = _
    rw [map_pow, hinv]; ext <;> simp [_root_.zpow_negSucc, inv_pow]

/-- Peirce decomposition of `zpow z n` along `eMinus` and `ePlus` when `IsUnit z`. -/
theorem zpow_eq_smul_eMinus_add_smul_ePlus {z : SplitComplex ℝ} (hz : IsUnit z) (n : ℤ) :
    zpow z n = ((z.re - z.im) ^ n) • eMinus + ((z.re + z.im) ^ n) • ePlus := by
  apply toNullCoordsAlgEquiv.injective
  rw [toNullCoordsAlgEquiv_smul_eMinus_add_smul_ePlus]; exact toNullCoordsCLE_zpow hz n

private lemma star_real_smul (r : ℝ) (z : SplitComplex ℝ) : star (r • z) = r • star z := by
  ext <;> simp

private lemma inv_expImag (θ : ℝ) : inv (expImag θ) = expImag (-θ) := by
  have hu : IsUnit (expImag θ) := (expImagUnit θ).isUnit
  have h : expImag (-θ) * (expImag θ * inv (expImag θ)) = expImag (-θ) * 1 := by
    rw [mul_inv_cancel hu]
  rwa [← mul_assoc, ← expImag_add, neg_add_cancel, expImag_zero, one_mul, mul_one] at h

/-- Integer-power de Moivre formula for `expImag`: `zpow (expImag θ) n = expImag (n * θ)`. -/
@[simp, grind =]
theorem zpow_expImag (θ : ℝ) (n : ℤ) : zpow (expImag θ) n = expImag (n * θ) := by
  cases n with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, expImag_pow, Int.cast_natCast]
  | negSucc k =>
    rw [zpow_negSucc, inv_expImag, expImag_pow]
    congr 1; push_cast; ring

private lemma inv_real_smul {ρ : ℝ} (hρ : ρ ≠ 0) (z : SplitComplex ℝ) :
    inv (ρ • z) = ρ⁻¹ • inv z := by
  ext <;> simp [inv_def] <;> field_simp [hρ]

/-- Polar integer-power formula: for `ρ ≠ 0`, `zpow (ρ • expImag θ) n = (ρ ^ n) • expImag (n * θ)`.
-/
theorem zpow_smul_expImag {ρ : ℝ} (hρ : ρ ≠ 0) (θ : ℝ) (n : ℤ) :
    zpow (ρ • expImag θ) n = (ρ ^ n) • expImag (n * θ) := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, smul_pow, expImag_pow, _root_.zpow_natCast,
      Int.cast_natCast]
  | negSucc k =>
    rw [zpow_negSucc, inv_real_smul hρ, smul_pow, inv_expImag, expImag_pow, _root_.zpow_negSucc,
      inv_pow]
    congr 2; push_cast; ring

/-- The set `{z : SplitComplex ℝ | IsUnit z}` of invertible split-complex numbers is open. -/
theorem isOpen_setOf_isUnit : IsOpen {z : SplitComplex ℝ | IsUnit z} := by
  have heq : {z : SplitComplex ℝ | IsUnit z} = {z : SplitComplex ℝ | z.re ^ 2 - z.im ^ 2 ≠ 0} :=
    Set.ext isUnit_real_iff
  rw [heq]
  exact isOpen_ne_fun ((continuous_re.pow 2).sub (continuous_im.pow 2)) continuous_const

/-- Natural-number powers `z ↦ z ^ n` are smooth ($C^\infty$) on `SplitComplex ℝ`. -/
theorem contDiff_pow (n : ℕ) : ContDiff ℝ ⊤ (fun z : SplitComplex ℝ ↦ z ^ n) := by
  induction n with
  | zero => simpa [pow_zero] using contDiff_const
  | succ k ih =>
    have heq : (fun z : SplitComplex ℝ ↦ z ^ (k + 1)) =
        (fun p : SplitComplex ℝ × SplitComplex ℝ ↦ p.1 * p.2) ∘ fun z ↦ (z ^ k, z) := by
      funext z; exact pow_succ z k
    rw [heq]; exact contDiff_mul.comp (ih.prodMk contDiff_id)

/-- `inv` is smooth ($C^\infty$) on the open unit group `{z : SplitComplex ℝ | IsUnit z}`. -/
theorem contDiffOn_inv : ContDiffOn ℝ ⊤ inv {z : SplitComplex ℝ | IsUnit z} :=
  ((((contDiff_re.pow 2).sub (contDiff_im.pow 2)).contDiffOn).inv
    fun z hz ↦ (isUnit_real_iff z).mp hz).smul contDiff_star.contDiffOn

/-- Integer powers `z ↦ zpow z n` ($n \in \mathbb{Z}$) are smooth ($C^\infty$) on
`{z : SplitComplex ℝ | IsUnit z}`. -/
theorem contDiffOn_zpow (n : ℤ) :
    ContDiffOn ℝ ⊤ (fun z ↦ zpow z n) {z : SplitComplex ℝ | IsUnit z} := by
  cases n with
  | ofNat k => exact (contDiff_pow k).contDiffOn
  | negSucc k => exact (contDiff_pow (k + 1)).comp_contDiffOn contDiffOn_inv

/-- Natural power rule for `wirtingerDeriv`: $\partial_z(z^n) = n z^{n-1}$ on `SplitComplex ℝ`. -/
theorem wirtingerDeriv_pow (n : ℕ) (z : SplitComplex ℝ) :
    wirtingerDeriv (fun w ↦ w ^ n) z = (n : ℝ) • z ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases k with _ | m
    · simp
    · have hf := (contDiff_pow (m + 1)).contDiffAt.differentiableAt (by simp) (x := z)
      rw [show (fun w : SplitComplex ℝ ↦ w ^ (m + 2)) = fun w ↦ w ^ (m + 1) * w by
        funext w; rw [pow_succ], wirtingerDeriv_mul hf differentiableAt_fun_id, ih,
        wirtingerDeriv_id]
      simp only [Nat.add_sub_cancel, mul_one, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      rw [add_mul, smul_mul_assoc, ← pow_succ]

/-- Natural power rule for `wirtingerDerivBar`: $\partial_{\overline{z}}(z^n) = 0$ on
`SplitComplex ℝ`. -/
theorem wirtingerDerivBar_pow (n : ℕ) (z : SplitComplex ℝ) :
    wirtingerDerivBar (fun w ↦ w ^ n) z = 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hf := (contDiff_pow k).contDiffAt.differentiableAt (by simp) (x := z)
    rw [show (fun w : SplitComplex ℝ ↦ w ^ (k + 1)) = fun w ↦ w ^ k * w by funext w; rw [pow_succ],
      wirtingerDerivBar_mul hf differentiableAt_fun_id, ih, wirtingerDerivBar_id, zero_mul,
      mul_zero, add_zero]

/-- Conjugate natural power rule for `wirtingerDeriv`: $\partial_z((z^*)^n) = 0$. -/
theorem wirtingerDeriv_star_pow (n : ℕ) (z : SplitComplex ℝ) :
    wirtingerDeriv (fun w ↦ star w ^ n) z = 0 := by
  rw [show (fun w : SplitComplex ℝ ↦ star w ^ n) = fun w ↦ star (w ^ n) by
    funext w; exact (star_pow w n).symm, wirtingerDeriv_star_comp, wirtingerDerivBar_pow, star_zero]

/-- Conjugate natural power rule for `wirtingerDerivBar`:
$\partial_{\overline{z}}((z^*)^n) = n (z^*)^{n-1}$. -/
theorem wirtingerDerivBar_star_pow (n : ℕ) (z : SplitComplex ℝ) :
    wirtingerDerivBar (fun w ↦ star w ^ n) z = (n : ℝ) • star z ^ (n - 1) := by
  rw [show (fun w : SplitComplex ℝ ↦ star w ^ n) = fun w ↦ star (w ^ n) by
    funext w; exact (star_pow w n).symm, wirtingerDerivBar_star_comp, wirtingerDeriv_pow,
    star_real_smul, star_pow]

private lemma zpow_peirce_deriv_aux {z : SplitComplex ℝ} (hz : IsUnit z) (n : ℤ) :
    DifferentiableAt ℝ (fun w ↦ zpow w n) z ∧
      derivMinus (fun w ↦ (toNullCoordsCLE (zpow w n)).1) z = (n : ℝ) * (z.re - z.im) ^ (n - 1) ∧
      derivPlus (fun w ↦ (toNullCoordsCLE (zpow w n)).1) z = 0 ∧
      derivPlus (fun w ↦ (toNullCoordsCLE (zpow w n)).2) z = (n : ℝ) * (z.re + z.im) ^ (n - 1) ∧
      derivMinus (fun w ↦ (toNullCoordsCLE (zpow w n)).2) z = 0 := by
  obtain ⟨hu, hv⟩ := (isUnit_real_iff_null_ne_zero z).mp hz
  let L₁ : SplitComplex ℝ →L[ℝ] ℝ := reCLM - imCLM
  let L₂ : SplitComplex ℝ →L[ℝ] ℝ := reCLM + imCLM
  have h1 : fderiv ℝ ((fun x : ℝ ↦ x ^ n) ∘ L₁) z = ((n : ℝ) * (z.re - z.im) ^ (n - 1)) • L₁ :=
    ((hasDerivAt_zpow n (z.re - z.im) (Or.inl hu)).comp_hasFDerivAt z L₁.hasFDerivAt).fderiv
  have h2 : fderiv ℝ ((fun x : ℝ ↦ x ^ n) ∘ L₂) z = ((n : ℝ) * (z.re + z.im) ^ (n - 1)) • L₂ :=
    ((hasDerivAt_zpow n (z.re + z.im) (Or.inl hv)).comp_hasFDerivAt z L₂.hasFDerivAt).fderiv
  have hev₁ : (fun w ↦ (toNullCoordsCLE (zpow w n)).1) =ᶠ[𝓝 z] ((fun x : ℝ ↦ x ^ n) ∘ L₁) := by
    filter_upwards [isOpen_setOf_isUnit.mem_nhds hz] with w hw
    exact congrArg Prod.fst (toNullCoordsCLE_zpow hw n)
  have hev₂ : (fun w ↦ (toNullCoordsCLE (zpow w n)).2) =ᶠ[𝓝 z] ((fun x : ℝ ↦ x ^ n) ∘ L₂) := by
    filter_upwards [isOpen_setOf_isUnit.mem_nhds hz] with w hw
    exact congrArg Prod.snd (toNullCoordsCLE_zpow hw n)
  refine ⟨((contDiffOn_zpow n).contDiffAt (isOpen_setOf_isUnit.mem_nhds hz)).differentiableAt
    (by simp), ?_, ?_, ?_, ?_⟩
  · rw [derivMinus_eq_of_eventuallyEq hev₁, derivMinus_eq_fderiv_eMinus, h1]; simp [L₁]; ring
  · rw [derivPlus_eq_of_eventuallyEq hev₁, derivPlus_eq_fderiv_ePlus, h1]; simp [L₁]
  · rw [derivPlus_eq_of_eventuallyEq hev₂, derivPlus_eq_fderiv_ePlus, h2]; simp [L₂]; ring
  · rw [derivMinus_eq_of_eventuallyEq hev₂, derivMinus_eq_fderiv_eMinus, h2]; simp [L₂]

/-- Integer power rule for `wirtingerDeriv` on `{z | IsUnit z}`:
$\partial_z(z^n) = n z^{n-1}$ for all $n \in \mathbb{Z}$. -/
theorem wirtingerDeriv_zpow {z : SplitComplex ℝ} (hz : IsUnit z) (n : ℤ) :
    wirtingerDeriv (fun w ↦ zpow w n) z = (n : ℝ) • zpow z (n - 1) := by
  obtain ⟨hdf, hm₁, _, hp₂, _⟩ := zpow_peirce_deriv_aux hz n
  rw [wirtingerDeriv_eq_smul_eMinus_add_smul_ePlus hdf, hm₁, hp₂,
    zpow_eq_smul_eMinus_add_smul_ePlus hz (n - 1), smul_add, smul_smul, smul_smul]

/-- Integer power rule for `wirtingerDerivBar` on `{z | IsUnit z}`:
$\partial_{\overline{z}}(z^n) = 0$ for all $n \in \mathbb{Z}$. -/
theorem wirtingerDerivBar_zpow {z : SplitComplex ℝ} (hz : IsUnit z) (n : ℤ) :
    wirtingerDerivBar (fun w ↦ zpow w n) z = 0 := by
  obtain ⟨hdf, _, hp₁, _, hm₂⟩ := zpow_peirce_deriv_aux hz n
  rw [wirtingerDerivBar_eq_smul_eMinus_add_smul_ePlus hdf, hp₁, hm₂, zero_smul, zero_smul, add_zero]

/-- Conjugate integer power rule for `wirtingerDerivBar` on `{z | IsUnit z}`:
$\partial_{\overline{z}}((z^*)^n) = n (z^*)^{n-1}$. -/
theorem wirtingerDerivBar_star_zpow {z : SplitComplex ℝ} (hz : IsUnit z) (n : ℤ) :
    wirtingerDerivBar (fun w ↦ zpow (star w) n) z = (n : ℝ) • zpow (star z) (n - 1) := by
  rw [show (fun w : SplitComplex ℝ ↦ zpow (star w) n) = fun w ↦ star (zpow w n) by
    funext w; exact (star_zpow w n).symm, wirtingerDerivBar_star_comp, wirtingerDeriv_zpow hz,
    star_real_smul, star_zpow]

/-- Conjugate integer power rule for `wirtingerDeriv` on `{z | IsUnit z}`:
$\partial_z((z^*)^n) = 0$. -/
theorem wirtingerDeriv_star_zpow {z : SplitComplex ℝ} (hz : IsUnit z) (n : ℤ) :
    wirtingerDeriv (fun w ↦ zpow (star w) n) z = 0 := by
  rw [show (fun w : SplitComplex ℝ ↦ zpow (star w) n) = fun w ↦ star (zpow w n) by
    funext w; exact (star_zpow w n).symm, wirtingerDeriv_star_comp, wirtingerDerivBar_zpow hz,
    star_zero]

/-! ### 7. Hyperbolic polar chain rules -/

private lemma deriv_radial_and_scaled_angular {ρ : ℝ} (hρ : 0 < ρ) {θ : ℝ}
    {h : SplitComplex ℝ → SplitComplex ℝ} (hh : DifferentiableAt ℝ h (ρ • expImag θ)) :
    deriv (fun r ↦ h (r • expImag θ)) ρ =
        wirtingerDeriv h (ρ • expImag θ) * expImag θ +
          wirtingerDerivBar h (ρ • expImag θ) * expImag (-θ) ∧
      ρ⁻¹ • (QuadraticAlgebra.omega * deriv (fun t ↦ h (ρ • expImag t)) θ) =
        wirtingerDeriv h (ρ • expImag θ) * expImag θ -
          wirtingerDerivBar h (ρ • expImag θ) * expImag (-θ) := by
  have hrad : HasDerivAt (fun r : ℝ ↦ r • expImag θ) (expImag θ) ρ := by
    simpa using (hasDerivAt_id ρ).smul_const (expImag θ)
  have hdr := (hh.hasFDerivAt.comp_hasDerivAt ρ hrad).deriv
  have hda := (hh.hasFDerivAt.comp_hasDerivAt θ ((hasDerivAt_expImag θ).const_smul ρ)).deriv
  change deriv (fun r ↦ h (r • expImag θ)) ρ = _ at hdr
  change deriv (fun t ↦ h (ρ • expImag t)) θ = _ at hda
  refine ⟨?_, ?_⟩
  · rw [hdr, fderiv_apply_eq_wirtingerDeriv_mul_add_wirtingerDerivBar_mul_star, ← expImag_neg]
  · have hstar : star (ρ • (QuadraticAlgebra.omega * expImag θ)) =
        -(ρ • (QuadraticAlgebra.omega * expImag (-θ))) := by
      rw [star_real_smul, star_mul, mul_comm (star (expImag θ)), ← expImag_neg]
      ext <;> simp
    have hda' : deriv (fun t ↦ h (ρ • expImag t)) θ =
        ρ • (QuadraticAlgebra.omega *
          (wirtingerDeriv h (ρ • expImag θ) * expImag θ -
            wirtingerDerivBar h (ρ • expImag θ) * expImag (-θ))) := by
      rw [hda, fderiv_apply_eq_wirtingerDeriv_mul_add_wirtingerDerivBar_mul_star, hstar]
      ext <;> simp <;> ring
    rw [hda', mul_smul_comm, inv_smul_smul₀ hρ.ne', ← mul_assoc, omega_mul_omega, one_mul]

/-- Hyperbolic polar chain rule for `wirtingerDeriv`: at $z = \rho \exp(\omega\theta)$ ($\rho > 0$),
$\partial_z h(\rho e^{\omega\theta}) =
\tfrac{1}{2}(h_\rho + \rho^{-1}\omega h_\theta) e^{-\omega\theta}$. -/
theorem wirtingerDeriv_smul_expImag {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ)
    {h : SplitComplex ℝ → SplitComplex ℝ} (hh : DifferentiableAt ℝ h (ρ • expImag θ)) :
    wirtingerDeriv h (ρ • expImag θ) =
      (2 : ℝ)⁻¹ • (deriv (fun r ↦ h (r • expImag θ)) ρ +
        ρ⁻¹ • (QuadraticAlgebra.omega * deriv (fun t ↦ h (ρ • expImag t)) θ)) * expImag (-θ) := by
  obtain ⟨hdr, hω⟩ := deriv_radial_and_scaled_angular hρ hh
  have hsum : (2 : ℝ)⁻¹ • (deriv (fun r ↦ h (r • expImag θ)) ρ +
      ρ⁻¹ • (QuadraticAlgebra.omega * deriv (fun t ↦ h (ρ • expImag t)) θ)) =
      wirtingerDeriv h (ρ • expImag θ) * expImag θ := by rw [hdr, hω]; module
  rw [hsum, mul_assoc, ← expImag_add, add_neg_cancel, expImag_zero, mul_one]

/-- Hyperbolic polar chain rule for `wirtingerDerivBar`: at $z = \rho \exp(\omega\theta)$
($\rho > 0$), $\partial_{\overline{z}} h(\rho e^{\omega\theta}) =
\tfrac{1}{2}(h_\rho - \rho^{-1}\omega h_\theta) e^{\omega\theta}$. -/
theorem wirtingerDerivBar_smul_expImag {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ)
    {h : SplitComplex ℝ → SplitComplex ℝ} (hh : DifferentiableAt ℝ h (ρ • expImag θ)) :
    wirtingerDerivBar h (ρ • expImag θ) =
      (2 : ℝ)⁻¹ • (deriv (fun r ↦ h (r • expImag θ)) ρ -
        ρ⁻¹ • (QuadraticAlgebra.omega * deriv (fun t ↦ h (ρ • expImag t)) θ)) * expImag θ := by
  obtain ⟨hdr, hω⟩ := deriv_radial_and_scaled_angular hρ hh
  have hdiff : (2 : ℝ)⁻¹ • (deriv (fun r ↦ h (r • expImag θ)) ρ -
      ρ⁻¹ • (QuadraticAlgebra.omega * deriv (fun t ↦ h (ρ • expImag t)) θ)) =
      wirtingerDerivBar h (ρ • expImag θ) * expImag (-θ) := by rw [hdr, hω]; module
  rw [hdiff, mul_assoc, ← expImag_add, neg_add_cancel, expImag_zero, mul_one]

/-- Unit-hyperbola ($\rho = 1$) specialization of `wirtingerDeriv_smul_expImag` at `expImag θ`. -/
theorem wirtingerDeriv_expImag (θ : ℝ) {h : SplitComplex ℝ → SplitComplex ℝ}
    (hh : DifferentiableAt ℝ h (expImag θ)) :
    wirtingerDeriv h (expImag θ) =
      (2 : ℝ)⁻¹ • (deriv (fun r : ℝ ↦ h (r • expImag θ)) 1 +
        QuadraticAlgebra.omega * deriv (fun t : ℝ ↦ h (expImag t)) θ) * expImag (-θ) := by
  simpa using wirtingerDeriv_smul_expImag zero_lt_one θ (by simpa using hh)

/-- Unit-hyperbola ($\rho = 1$) specialization of `wirtingerDerivBar_smul_expImag` at `expImag θ`.
-/
theorem wirtingerDerivBar_expImag (θ : ℝ) {h : SplitComplex ℝ → SplitComplex ℝ}
    (hh : DifferentiableAt ℝ h (expImag θ)) :
    wirtingerDerivBar h (expImag θ) =
      (2 : ℝ)⁻¹ • (deriv (fun r : ℝ ↦ h (r • expImag θ)) 1 -
        QuadraticAlgebra.omega * deriv (fun t : ℝ ↦ h (expImag t)) θ) * expImag θ := by
  simpa using wirtingerDerivBar_smul_expImag zero_lt_one θ (by simpa using hh)

/-! ### 8. Concrete positive and negative benchmark checks -/

/-- Concrete positive check: `z ↦ z ^ 2` is split-holomorphic on all of `SplitComplex ℝ`. -/
theorem isSplitHolomorphicOn_sq :
    IsSplitHolomorphicOn (fun z : SplitComplex ℝ ↦ z ^ 2) Set.univ :=
  ⟨(contDiff_pow 2).contDiffOn.of_le le_top, fun z _ ↦ wirtingerDerivBar_pow 2 z⟩

/-- Concrete positive check: `z ↦ z ^ 2` is split-harmonic on all of `SplitComplex ℝ`. -/
theorem isSplitHarmonicOn_sq :
    IsSplitHarmonicOn (fun z : SplitComplex ℝ ↦ z ^ 2) Set.univ :=
  isSplitHolomorphicOn_sq.isSplitHarmonicOn ((contDiff_pow 2).contDiffOn.of_le le_top) isOpen_univ

/-- Concrete benchmark check: `star` (`z ↦ z^*`) is split-harmonic on all of `SplitComplex ℝ`
even though it is not split-holomorphic. -/
theorem isSplitHarmonicOn_star :
    IsSplitHarmonicOn (star : SplitComplex ℝ → SplitComplex ℝ) Set.univ := by
  rw [isSplitHarmonicOn_iff_wirtingerDerivBar_wirtingerDeriv isOpen_univ]
  refine ⟨contDiff_star.contDiffOn.of_le le_top, fun z _ ↦ ?_⟩
  rw [show wirtingerDeriv (star : SplitComplex ℝ → SplitComplex ℝ) = 0 from
    funext wirtingerDeriv_star, wirtingerDerivBar_zero]

/-- Concrete negative benchmark check: `star` (`z ↦ z^*`) is not split-holomorphic on
`SplitComplex ℝ` (since $\partial_{\overline{z}}(z^*) = 1 \neq 0$). -/
theorem not_isSplitHolomorphicOn_star :
    ¬ IsSplitHolomorphicOn (star : SplitComplex ℝ → SplitComplex ℝ) Set.univ := fun h ↦
  one_ne_zero ((wirtingerDerivBar_star 0).symm.trans (h.2 0 (Set.mem_univ 0)))

end PaperLib.SplitComplex
