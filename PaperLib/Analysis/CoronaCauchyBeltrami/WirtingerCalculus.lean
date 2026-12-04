module

public import TauCeti.Analysis.Complex.Beltrami.Linear

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Analysis.Normed.Group.Basic

/-!
# Planar Wirtinger Calculus, Complex Jacobians, and Normalized Affine Beltrami Maps

This module develops the one-dimensional complex Wirtinger calculus on `ℂ → ℂ` bridged directly to
`TauCeti.wirtingerDeriv` and `TauCeti.conjWirtingerDeriv`, the complex Jacobian, pointwise Beltrami
coefficients, maximal dilatation and Beltrami eccentricity conversions, and `(0, 1)`-normalized
affine Beltrami maps and homeomorphisms bridged to `TauCeti.Beltrami.linearMap` and
`TauCeti.Beltrami.linearEquiv`.

## Main declarations

- `Complex.planarWirtingerDeriv`, `Complex.planarWirtingerDerivBar`, `Complex.complexJacobian`,
  `Complex.beltramiCoeff`: scalar planar Wirtinger derivatives `∂_z f(z)` and `∂_{\bar z} f(z)`
  evaluated at `1 : ℂ`, the complex Jacobian `J_f(z)`, and the pointwise Beltrami coefficient
  `μ_f(z)`, together with holomorphic evaluations, real-differentiable chain rules, and Borel
  measurability.
- `Complex.IsBeltramiCoeff`, `Complex.maximalDilatation`, `Complex.beltramiEccentricity`,
  `Complex.affineBeltramiMap`, `Complex.affineBeltramiHomeomorph`: admissible Beltrami eccentricity
  bounds `0 ≤ k < 1`, the Möbius conversion between `k` and `K`, and the `(0, 1)`-normalized affine
  Beltrami homeomorphism `f_c(z) = (z + c \bar z) / (1 + c)` for `‖c‖ < 1`.
-/

@[expose] public section

namespace Complex

open Set Metric Filter MeasureTheory
open scoped ComplexConjugate Topology

section PlanarWirtingerCalculus

/-- The scalar holomorphic planar Wirtinger derivative `∂_z f(z)` of `f : ℂ → ℂ` at `z ∈ ℂ`,
defined as `TauCeti.wirtingerDeriv f z 1 = (Df(z)(1) - i Df(z)(i)) / 2`. -/
noncomputable def planarWirtingerDeriv (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  TauCeti.wirtingerDeriv f z 1

/-- Pointwise evaluation of `Complex.planarWirtingerDeriv`. -/
@[grind =]
lemma planarWirtingerDeriv_apply (f : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDeriv f z = TauCeti.wirtingerDeriv f z 1 := rfl

/-- Function-level unfolding of `Complex.planarWirtingerDeriv`. -/
lemma planarWirtingerDeriv_def (f : ℂ → ℂ) :
    planarWirtingerDeriv f = fun z ↦ TauCeti.wirtingerDeriv f z 1 := rfl

/-- Explicit real-derivative formula `∂_z f(z) = 2⁻¹ * (Df(z)(1) - i * Df(z)(i))`. -/
theorem planarWirtingerDeriv_eq_fderiv (f : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDeriv f z = (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 - I * fderiv ℝ f z I) := by
  rw [planarWirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply]
  simp [smul_eq_mul]

/-- The scalar antiholomorphic planar Wirtinger derivative `∂_{\bar z} f(z)` of `f : ℂ → ℂ` at
`z ∈ ℂ`, defined as `TauCeti.conjWirtingerDeriv f z 1 = (Df(z)(1) + i Df(z)(i)) / 2`. -/
noncomputable def planarWirtingerDerivBar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  TauCeti.conjWirtingerDeriv f z 1

/-- Pointwise evaluation of `Complex.planarWirtingerDerivBar`. -/
@[grind =]
lemma planarWirtingerDerivBar_apply (f : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDerivBar f z = TauCeti.conjWirtingerDeriv f z 1 := rfl

/-- Function-level unfolding of `Complex.planarWirtingerDerivBar`. -/
lemma planarWirtingerDerivBar_def (f : ℂ → ℂ) :
    planarWirtingerDerivBar f = fun z ↦ TauCeti.conjWirtingerDeriv f z 1 := rfl

/-- Explicit real-derivative formula `∂_{\bar z} f(z) = 2⁻¹ * (Df(z)(1) + i * Df(z)(i))`. -/
theorem planarWirtingerDerivBar_eq_fderiv (f : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDerivBar f z = (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 + I * fderiv ℝ f z I) := by
  rw [planarWirtingerDerivBar_apply, TauCeti.conjWirtingerDeriv_apply]
  simp [smul_eq_mul]

/-- The complex Jacobian `J_f(z) = ‖∂_z f(z)‖^2 - ‖∂_{\bar z} f(z)‖^2` of `f : ℂ → ℂ` at `z`. -/
noncomputable def complexJacobian (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  ‖planarWirtingerDeriv f z‖ ^ 2 - ‖planarWirtingerDerivBar f z‖ ^ 2

/-- Pointwise evaluation of `Complex.complexJacobian`. -/
@[grind =]
lemma complexJacobian_apply (f : ℂ → ℂ) (z : ℂ) :
    complexJacobian f z = ‖planarWirtingerDeriv f z‖ ^ 2 - ‖planarWirtingerDerivBar f z‖ ^ 2 :=
  rfl

/-- Function-level unfolding of `Complex.complexJacobian`. -/
lemma complexJacobian_def (f : ℂ → ℂ) :
    complexJacobian f =
      fun z ↦ ‖planarWirtingerDeriv f z‖ ^ 2 - ‖planarWirtingerDerivBar f z‖ ^ 2 := rfl

/-- The pointwise Beltrami coefficient `μ_f(z) = ∂_{\bar z} f(z) / ∂_z f(z)` of `f : ℂ → ℂ` at
`z ∈ ℂ`, evaluating to `0` when `∂_z f(z) = 0`. -/
noncomputable def beltramiCoeff (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  planarWirtingerDerivBar f z / planarWirtingerDeriv f z

/-- Pointwise evaluation of `Complex.beltramiCoeff`. -/
@[simp, grind =]
lemma beltramiCoeff_apply (f : ℂ → ℂ) (z : ℂ) :
    beltramiCoeff f z = planarWirtingerDerivBar f z / planarWirtingerDeriv f z := rfl

/-- Function-level unfolding of `Complex.beltramiCoeff`. -/
lemma beltramiCoeff_def (f : ℂ → ℂ) :
    beltramiCoeff f = fun z ↦ planarWirtingerDerivBar f z / planarWirtingerDeriv f z := rfl

/-- Decomposition of the real Fréchet differential
`Df(z)(v) = ∂_z f(z) * v + ∂_{\bar z} f(z) * conj v`. -/
theorem fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar (f : ℂ → ℂ) (z v : ℂ) :
    fderiv ℝ f z v = planarWirtingerDeriv f z * v + planarWirtingerDerivBar f z * conj v := by
  rw [TauCeti.fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv (f := f) z v,
    ← planarWirtingerDeriv_apply, ← planarWirtingerDerivBar_apply]
  simp only [smul_eq_mul]
  ring

/-- Germ invariance of `planarWirtingerDeriv`. -/
theorem _root_.Filter.EventuallyEq.planarWirtingerDeriv {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h : f₁ =ᶠ[𝓝 z] f₂) : planarWirtingerDeriv f₁ z = planarWirtingerDeriv f₂ z := by
  rw [planarWirtingerDeriv_apply, planarWirtingerDeriv_apply, h.wirtingerDeriv_eq]

/-- Germ invariance of `planarWirtingerDerivBar`. -/
theorem _root_.Filter.EventuallyEq.planarWirtingerDerivBar {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h : f₁ =ᶠ[𝓝 z] f₂) : planarWirtingerDerivBar f₁ z = planarWirtingerDerivBar f₂ z := by
  rw [planarWirtingerDerivBar_apply, planarWirtingerDerivBar_apply, h.conjWirtingerDeriv_eq]

/-- Cauchy–Riemann characterization: an `ℝ`-differentiable map `f : ℂ → ℂ` is `ℂ`-differentiable
at `z` if and only if `planarWirtingerDerivBar f z = 0`. -/
theorem differentiableAt_iff_planarWirtingerDerivBar_eq_zero {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℂ f z ↔ planarWirtingerDerivBar f z = 0 :=
  TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hf

/-- At a complex-differentiable point, `planarWirtingerDeriv f z` coincides with `deriv f z`. -/
theorem planarWirtingerDeriv_of_differentiableAt {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) : planarWirtingerDeriv f z = deriv f z := by
  rw [planarWirtingerDeriv_apply, hf.wirtingerDeriv_eq_fderiv, fderiv_apply_one_eq_deriv]

/-- At a complex-differentiable point, `planarWirtingerDerivBar f z = 0`. -/
theorem planarWirtingerDerivBar_of_differentiableAt {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) : planarWirtingerDerivBar f z = 0 := by
  rw [planarWirtingerDerivBar_apply, hf.conjWirtingerDeriv_eq_zero, zero_apply]

/-- If `HasDerivAt f f' z`, then `planarWirtingerDeriv f z = f'`. -/
theorem planarWirtingerDeriv_of_hasDerivAt {f : ℂ → ℂ} {f' z : ℂ} (hf : HasDerivAt f f' z) :
    planarWirtingerDeriv f z = f' := by
  rw [planarWirtingerDeriv_of_differentiableAt hf.differentiableAt, hf.deriv]

/-- If `HasDerivAt f f' z`, then `planarWirtingerDerivBar f z = 0`. -/
theorem planarWirtingerDerivBar_of_hasDerivAt {f : ℂ → ℂ} {f' z : ℂ} (hf : HasDerivAt f f' z) :
    planarWirtingerDerivBar f z = 0 :=
  planarWirtingerDerivBar_of_differentiableAt hf.differentiableAt

/-- At a complex-differentiable point, `complexJacobian f z = ‖deriv f z‖ ^ 2`. -/
theorem complexJacobian_of_differentiableAt {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) : complexJacobian f z = ‖deriv f z‖ ^ 2 := by
  rw [complexJacobian_apply, planarWirtingerDeriv_of_differentiableAt hf,
    planarWirtingerDerivBar_of_differentiableAt hf, norm_zero]
  ring

/-- Holomorphic Wirtinger derivative of the identity `fun w ↦ w`. -/
@[simp, grind =]
lemma planarWirtingerDeriv_id (z : ℂ) : planarWirtingerDeriv (fun w : ℂ ↦ w) z = 1 :=
  planarWirtingerDeriv_of_hasDerivAt (hasDerivAt_id z)

/-- Holomorphic Wirtinger derivative of `id`. -/
@[simp, grind =]
lemma planarWirtingerDeriv_id' (z : ℂ) : planarWirtingerDeriv id z = 1 :=
  planarWirtingerDeriv_id z

/-- Antiholomorphic Wirtinger derivative of the identity `fun w ↦ w`. -/
@[simp, grind =]
lemma planarWirtingerDerivBar_id (z : ℂ) : planarWirtingerDerivBar (fun w : ℂ ↦ w) z = 0 :=
  planarWirtingerDerivBar_of_hasDerivAt (hasDerivAt_id z)

/-- Antiholomorphic Wirtinger derivative of `id`. -/
@[simp, grind =]
lemma planarWirtingerDerivBar_id' (z : ℂ) : planarWirtingerDerivBar id z = 0 :=
  planarWirtingerDerivBar_id z

/-- Complex Jacobian of the identity `fun w ↦ w`. -/
@[simp]
lemma complexJacobian_id (z : ℂ) : complexJacobian (fun w : ℂ ↦ w) z = 1 := by
  simp [complexJacobian_apply]

/-- Holomorphic Wirtinger derivative of a constant function. -/
@[simp]
lemma planarWirtingerDeriv_const (c z : ℂ) : planarWirtingerDeriv (fun _ : ℂ ↦ c) z = 0 :=
  planarWirtingerDeriv_of_hasDerivAt (hasDerivAt_const z c)

/-- Antiholomorphic Wirtinger derivative of a constant function. -/
@[simp]
lemma planarWirtingerDerivBar_const (c z : ℂ) :
    planarWirtingerDerivBar (fun _ : ℂ ↦ c) z = 0 :=
  planarWirtingerDerivBar_of_hasDerivAt (hasDerivAt_const z c)

/-- Holomorphic Wirtinger derivative of the zero function. -/
@[simp, grind =]
lemma planarWirtingerDeriv_zero (z : ℂ) : planarWirtingerDeriv 0 z = 0 :=
  planarWirtingerDeriv_const 0 z

/-- Antiholomorphic Wirtinger derivative of the zero function. -/
@[simp, grind =]
lemma planarWirtingerDerivBar_zero (z : ℂ) : planarWirtingerDerivBar 0 z = 0 :=
  planarWirtingerDerivBar_const 0 z

/-- On complex conjugation `z ↦ \bar z`, `∂_z conj(z) = 0`. -/
@[simp, grind =]
theorem planarWirtingerDeriv_conj (z : ℂ) : planarWirtingerDeriv conj z = 0 := by
  have hf : fderiv ℝ (conj : ℂ → ℂ) z = conjCLE.toContinuousLinearMap :=
    conjCLE.toContinuousLinearMap.fderiv
  rw [planarWirtingerDeriv_eq_fderiv, hf]
  simp

/-- On complex conjugation `z ↦ \bar z`, `∂_{\bar z} conj(z) = 1`. -/
@[simp, grind =]
theorem planarWirtingerDerivBar_conj (z : ℂ) : planarWirtingerDerivBar conj z = 1 := by
  have hf : fderiv ℝ (conj : ℂ → ℂ) z = conjCLE.toContinuousLinearMap :=
    conjCLE.toContinuousLinearMap.fderiv
  rw [planarWirtingerDerivBar_eq_fderiv, hf]
  simp only [ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_one, conj_I, mul_neg, I_mul_I,
    neg_neg]
  norm_num

/-- On complex conjugation `z ↦ \bar z`, `J_{conj}(z) = -1`. -/
@[simp]
theorem complexJacobian_conj (z : ℂ) : complexJacobian conj z = -1 := by
  rw [complexJacobian_apply, planarWirtingerDeriv_conj, planarWirtingerDerivBar_conj]
  norm_num

/-- On `w ↦ w ^ n`, `∂_z (w ^ n)(z) = n * z ^ (n - 1)`. -/
@[simp]
theorem planarWirtingerDeriv_pow (n : ℕ) (z : ℂ) :
    planarWirtingerDeriv (fun w : ℂ ↦ w ^ n) z = n * z ^ (n - 1) :=
  planarWirtingerDeriv_of_hasDerivAt (hasDerivAt_pow n z)

/-- On `w ↦ w ^ n`, `∂_{\bar z} (w ^ n)(z) = 0`. -/
@[simp]
theorem planarWirtingerDerivBar_pow (n : ℕ) (z : ℂ) :
    planarWirtingerDerivBar (fun w : ℂ ↦ w ^ n) z = 0 :=
  planarWirtingerDerivBar_of_hasDerivAt (hasDerivAt_pow n z)

/-- Additivity of `planarWirtingerDeriv` for `ℝ`-differentiable planar maps. -/
theorem planarWirtingerDeriv_add {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) :
    planarWirtingerDeriv (fun w ↦ f₁ w + f₂ w) z =
      planarWirtingerDeriv f₁ z + planarWirtingerDeriv f₂ z := by
  change TauCeti.wirtingerDeriv (f₁ + f₂) z 1 = _
  rw [TauCeti.wirtingerDeriv_add h₁ h₂, add_apply]
  rfl

/-- Additivity of `planarWirtingerDerivBar` for `ℝ`-differentiable planar maps. -/
theorem planarWirtingerDerivBar_add {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) :
    planarWirtingerDerivBar (fun w ↦ f₁ w + f₂ w) z =
      planarWirtingerDerivBar f₁ z + planarWirtingerDerivBar f₂ z := by
  change TauCeti.conjWirtingerDeriv (f₁ + f₂) z 1 = _
  rw [TauCeti.conjWirtingerDeriv_add h₁ h₂, add_apply]
  rfl

/-- Translation by a constant leaves `planarWirtingerDeriv` unchanged everywhere. -/
theorem planarWirtingerDeriv_sub_const (f : ℂ → ℂ) (c z : ℂ) :
    planarWirtingerDeriv (fun w ↦ f w - c) z = planarWirtingerDeriv f z := by
  rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv, fderiv_sub_const]

/-- Translation by a constant leaves `planarWirtingerDerivBar` unchanged everywhere. -/
theorem planarWirtingerDerivBar_sub_const (f : ℂ → ℂ) (c z : ℂ) :
    planarWirtingerDerivBar (fun w ↦ f w - c) z = planarWirtingerDerivBar f z := by
  rw [planarWirtingerDerivBar_eq_fderiv, planarWirtingerDerivBar_eq_fderiv, fderiv_sub_const]

/-- Real-differentiable Wirtinger chain rule for `∂_z`:
`∂_z (g ∘ F)(z) = ∂_w g(F z) * ∂_z F(z) + ∂_{\bar w} g(F z) * conj(∂_{\bar z} F(z))`. -/
theorem planarWirtingerDeriv_comp {g F : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℝ g (F z)) (hF : DifferentiableAt ℝ F z) :
    planarWirtingerDeriv (g ∘ F) z =
      planarWirtingerDeriv g (F z) * planarWirtingerDeriv F z +
        planarWirtingerDerivBar g (F z) * conj (planarWirtingerDerivBar F z) := by
  rw [planarWirtingerDeriv_eq_fderiv, fderiv_comp z hg hF]
  simp only [ContinuousLinearMap.comp_apply,
    fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar, map_one, mul_one, map_add,
    map_mul, conj_I, map_neg, mul_neg]
  ring_nf
  simp only [I_sq]
  ring

/-- Real-differentiable Wirtinger chain rule for `∂_{\bar z}`:
`∂_{\bar z} (g ∘ F)(z) = ∂_w g(F z) * ∂_{\bar z} F(z) + ∂_{\bar w} g(F z) * conj(∂_z F(z))`. -/
theorem planarWirtingerDerivBar_comp {g F : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℝ g (F z)) (hF : DifferentiableAt ℝ F z) :
    planarWirtingerDerivBar (g ∘ F) z =
      planarWirtingerDeriv g (F z) * planarWirtingerDerivBar F z +
        planarWirtingerDerivBar g (F z) * conj (planarWirtingerDeriv F z) := by
  rw [planarWirtingerDerivBar_eq_fderiv, fderiv_comp z hg hF]
  simp only [ContinuousLinearMap.comp_apply,
    fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar, map_one, mul_one, map_add,
    map_mul, conj_I, map_neg, mul_neg]
  ring_nf
  simp only [I_sq]
  ring

/-- Holomorphic-left Wirtinger chain rule for `∂_z`:
`∂_z (g ∘ F)(z) = deriv g (F z) * ∂_z F(z)`. -/
theorem planarWirtingerDeriv_comp_of_differentiableAt_left {g F : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℂ g (F z)) (hF : DifferentiableAt ℝ F z) :
    planarWirtingerDeriv (g ∘ F) z = deriv g (F z) * planarWirtingerDeriv F z := by
  rw [planarWirtingerDeriv_comp (hg.restrictScalars ℝ) hF,
    planarWirtingerDeriv_of_differentiableAt hg,
    planarWirtingerDerivBar_of_differentiableAt hg, zero_mul, add_zero]

/-- Holomorphic-left Wirtinger chain rule for `∂_{\bar z}`:
`∂_{\bar z} (g ∘ F)(z) = deriv g (F z) * ∂_{\bar z} F(z)`. -/
theorem planarWirtingerDerivBar_comp_of_differentiableAt_left {g F : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℂ g (F z)) (hF : DifferentiableAt ℝ F z) :
    planarWirtingerDerivBar (g ∘ F) z = deriv g (F z) * planarWirtingerDerivBar F z := by
  rw [planarWirtingerDerivBar_comp (hg.restrictScalars ℝ) hF,
    planarWirtingerDeriv_of_differentiableAt hg,
    planarWirtingerDerivBar_of_differentiableAt hg, zero_mul, add_zero]

/-- Borel measurability of `planarWirtingerDeriv f` for any map `f : ℂ → ℂ`. -/
theorem measurable_planarWirtingerDeriv (f : ℂ → ℂ) : Measurable (planarWirtingerDeriv f) := by
  have h : planarWirtingerDeriv f =
      fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 - I * fderiv ℝ f z I) :=
    funext (planarWirtingerDeriv_eq_fderiv f)
  rw [h]
  exact measurable_const.mul ((measurable_fderiv_apply_const ℝ f 1).sub
    (measurable_const.mul (measurable_fderiv_apply_const ℝ f I)))

/-- Borel measurability of `planarWirtingerDerivBar f` for any map `f : ℂ → ℂ`. -/
theorem measurable_planarWirtingerDerivBar (f : ℂ → ℂ) :
    Measurable (planarWirtingerDerivBar f) := by
  have h : planarWirtingerDerivBar f =
      fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 + I * fderiv ℝ f z I) :=
    funext (planarWirtingerDerivBar_eq_fderiv f)
  rw [h]
  exact measurable_const.mul ((measurable_fderiv_apply_const ℝ f 1).add
    (measurable_const.mul (measurable_fderiv_apply_const ℝ f I)))

/-- Borel measurability of `complexJacobian f` for any map `f : ℂ → ℂ`. -/
theorem measurable_complexJacobian (f : ℂ → ℂ) : Measurable (complexJacobian f) :=
  ((measurable_planarWirtingerDeriv f).norm.pow_const 2).sub
    ((measurable_planarWirtingerDerivBar f).norm.pow_const 2)

end PlanarWirtingerCalculus

section AffineBeltrami

/-- A real parameter `k : ℝ` is an *admissible Beltrami eccentricity bound* if `0 ≤ k < 1`. -/
def IsBeltramiCoeff (k : ℝ) : Prop :=
  0 ≤ k ∧ k < 1

/-- Characterization of `Complex.IsBeltramiCoeff` as `0 ≤ k ∧ k < 1`. -/
@[simp, grind =]
lemma isBeltramiCoeff_iff {k : ℝ} : IsBeltramiCoeff k ↔ 0 ≤ k ∧ k < 1 := Iff.rfl

/-- Nonnegativity of an admissible Beltrami eccentricity bound. -/
lemma IsBeltramiCoeff.nonneg {k : ℝ} (hk : IsBeltramiCoeff k) : 0 ≤ k := hk.1

/-- Strict upper bound `k < 1` for an admissible Beltrami eccentricity bound. -/
lemma IsBeltramiCoeff.lt_one {k : ℝ} (hk : IsBeltramiCoeff k) : k < 1 := hk.2

/-- Zero is an admissible Beltrami eccentricity bound (`0 ≤ 0 < 1`). -/
theorem isBeltramiCoeff_zero : IsBeltramiCoeff 0 := ⟨le_rfl, zero_lt_one⟩

/-- Threshold `1` is not an admissible Beltrami eccentricity bound. -/
theorem not_isBeltramiCoeff_one : ¬ IsBeltramiCoeff 1 := fun h ↦ lt_irrefl 1 h.2

/-- The maximal dilatation `K(k) = (1 + k) / (1 - k)` associated with a Beltrami bound `k`. -/
noncomputable def maximalDilatation (k : ℝ) : ℝ :=
  (1 + k) / (1 - k)

/-- Definitional unfolding of `Complex.maximalDilatation`. -/
lemma maximalDilatation_def (k : ℝ) : maximalDilatation k = (1 + k) / (1 - k) := rfl

/-- At `k = 0`, the maximal dilatation equals `1`. -/
@[simp, grind =]
lemma maximalDilatation_zero : maximalDilatation 0 = 1 := by
  simp [maximalDilatation]

/-- For `0 ≤ k < 1`, the maximal dilatation satisfies `1 ≤ K(k)`. -/
theorem one_le_maximalDilatation {k : ℝ} (hk : IsBeltramiCoeff k) :
    1 ≤ maximalDilatation k := by
  rw [maximalDilatation_def, one_le_div (sub_pos.mpr hk.2)]
  linarith [hk.1]

/-- The Beltrami eccentricity `k(K) = (K - 1) / (K + 1)` inverse to `maximalDilatation`. -/
noncomputable def beltramiEccentricity (K : ℝ) : ℝ :=
  (K - 1) / (K + 1)

/-- Definitional unfolding of `Complex.beltramiEccentricity`. -/
lemma beltramiEccentricity_def (K : ℝ) : beltramiEccentricity K = (K - 1) / (K + 1) := rfl

/-- At `K = 1`, the Beltrami eccentricity equals `0`. -/
@[simp, grind =]
lemma beltramiEccentricity_one : beltramiEccentricity 1 = 0 := by
  simp [beltramiEccentricity]

/-- For `K ≥ 1`, `beltramiEccentricity K` is an admissible Beltrami bound `0 ≤ k(K) < 1`. -/
theorem isBeltramiCoeff_beltramiEccentricity {K : ℝ} (hK : 1 ≤ K) :
    IsBeltramiCoeff (beltramiEccentricity K) := by
  have hpos : 0 < K + 1 := by linarith
  refine ⟨div_nonneg (by linarith) hpos.le, ?_⟩
  rw [beltramiEccentricity_def, div_lt_one hpos]
  linarith

/-- Left-inverse identity `beltramiEccentricity (maximalDilatation k) = k` for `k < 1`. -/
theorem beltramiEccentricity_maximalDilatation {k : ℝ} (hk : k < 1) :
    beltramiEccentricity (maximalDilatation k) = k := by
  have h1 : 1 - k ≠ 0 := sub_ne_zero.mpr hk.ne'
  rw [beltramiEccentricity_def, maximalDilatation_def]
  have h2 : (1 + k) / (1 - k) + 1 = 2 / (1 - k) := by field_simp [h1]; ring
  have h3 : (1 + k) / (1 - k) - 1 = 2 * k / (1 - k) := by field_simp [h1]; ring
  rw [h2, h3]
  field_simp [h1]

/-- Right-inverse identity `maximalDilatation (beltramiEccentricity K) = K` for `K > -1`. -/
theorem maximalDilatation_beltramiEccentricity {K : ℝ} (hK : -1 < K) :
    maximalDilatation (beltramiEccentricity K) = K := by
  have h1 : K + 1 ≠ 0 := by linarith
  rw [maximalDilatation_def, beltramiEccentricity_def]
  have h2 : 1 + (K - 1) / (K + 1) = 2 * K / (K + 1) := by field_simp [h1]; ring
  have h3 : 1 - (K - 1) / (K + 1) = 2 / (K + 1) := by field_simp [h1]; ring
  rw [h2, h3]
  field_simp [h1]

/-- Monotonicity of `beltramiEccentricity` on `(-1, ∞)`. -/
theorem beltramiEccentricity_mono {K₁ K₂ : ℝ} (hK₁ : -1 < K₁) (hle : K₁ ≤ K₂) :
    beltramiEccentricity K₁ ≤ beltramiEccentricity K₂ := by
  have hp₁ : 0 < K₁ + 1 := by linarith
  have hp₂ : 0 < K₂ + 1 := by linarith
  rw [beltramiEccentricity_def, beltramiEccentricity_def, div_le_div_iff₀ hp₁ hp₂]
  linarith

/-- The `(0, 1)`-normalized affine Beltrami map `f_c(z) = (z + c * conj z) / (1 + c)`. -/
noncomputable def affineBeltramiMap (c z : ℂ) : ℂ :=
  (z + c * conj z) / (1 + c)

/-- Pointwise evaluation of `Complex.affineBeltramiMap`. -/
@[grind =]
lemma affineBeltramiMap_apply (c z : ℂ) :
    affineBeltramiMap c z = (z + c * conj z) / (1 + c) := rfl

/-- Function-level unfolding of `Complex.affineBeltramiMap`. -/
lemma affineBeltramiMap_def (c : ℂ) :
    affineBeltramiMap c = fun z ↦ (z + c * conj z) / (1 + c) := rfl

/-- Bridge expressing `affineBeltramiMap c` in terms of `TauCeti.Beltrami.linearMap c`. -/
theorem affineBeltramiMap_eq_linearMap_div (c z : ℂ) :
    affineBeltramiMap c z = TauCeti.Beltrami.linearMap c z / (1 + c) := by
  rw [affineBeltramiMap_apply, TauCeti.Beltrami.linearMap_apply]

/-- At dilatation `c = 0`, `affineBeltramiMap 0` is the identity on `ℂ`. -/
@[simp]
lemma affineBeltramiMap_zero_left (z : ℂ) : affineBeltramiMap 0 z = z := by
  simp [affineBeltramiMap_apply]

/-- Every `affineBeltramiMap c` maps `0` to `0`. -/
@[simp]
lemma affineBeltramiMap_zero (c : ℂ) : affineBeltramiMap c 0 = 0 := by
  simp [affineBeltramiMap_apply]

/-- When `‖c‖ < 1`, `affineBeltramiMap c 1 = 1`. -/
@[simp]
theorem affineBeltramiMap_one {c : ℂ} (hc : ‖c‖ < 1) : affineBeltramiMap c 1 = 1 := by
  rw [affineBeltramiMap_apply, map_one, mul_one,
    div_self (TauCeti.add_ne_zero_of_norm_lt (z := (1 : ℂ)) ((norm_one (α := ℂ)).symm ▸ hc))]

private noncomputable def affineBeltramiCLM (c : ℂ) : ℂ →L[ℝ] ℂ :=
  (1 + c)⁻¹ • TauCeti.Beltrami.linearMap c

private lemma affineBeltramiCLM_apply (c z : ℂ) :
    affineBeltramiCLM c z = affineBeltramiMap c z := by
  rw [affineBeltramiCLM, smul_apply, TauCeti.Beltrami.linearMap_apply, smul_eq_mul,
    inv_mul_eq_div, affineBeltramiMap_apply]

/-- Smooth (`C^1`) real regularity of `affineBeltramiMap c` everywhere on `ℂ`. -/
theorem contDiff_affineBeltramiMap (c : ℂ) : ContDiff ℝ 1 (affineBeltramiMap c) := by
  have h : affineBeltramiMap c = ⇑(affineBeltramiCLM c) := funext fun z ↦
    (affineBeltramiCLM_apply c z).symm
  rw [h]
  exact (affineBeltramiCLM c).contDiff

/-- Real differentiability of `affineBeltramiMap c` everywhere on `ℂ`. -/
theorem differentiable_affineBeltramiMap (c : ℂ) : Differentiable ℝ (affineBeltramiMap c) :=
  (contDiff_affineBeltramiMap c).differentiable one_ne_zero

/-- Holomorphic Wirtinger derivative of `affineBeltramiMap c`: `∂_z f_c(z) = (1 + c)⁻¹`. -/
@[simp]
theorem planarWirtingerDeriv_affineBeltramiMap (c z : ℂ) :
    planarWirtingerDeriv (affineBeltramiMap c) z = (1 + c)⁻¹ := by
  have h : affineBeltramiMap c = ⇑(affineBeltramiCLM c) := funext fun w ↦
    (affineBeltramiCLM_apply c w).symm
  rw [planarWirtingerDeriv_eq_fderiv, h, (affineBeltramiCLM c).fderiv]
  simp only [affineBeltramiCLM_apply, affineBeltramiMap_apply, map_one, mul_one, conj_I, mul_neg]
  ring_nf
  simp only [I_sq]
  ring

/-- Antiholomorphic Wirtinger derivative of `affineBeltramiMap c`:
`∂_{\bar z} f_c(z) = c / (1 + c)`. -/
@[simp]
theorem planarWirtingerDerivBar_affineBeltramiMap (c z : ℂ) :
    planarWirtingerDerivBar (affineBeltramiMap c) z = c / (1 + c) := by
  have h : affineBeltramiMap c = ⇑(affineBeltramiCLM c) := funext fun w ↦
    (affineBeltramiCLM_apply c w).symm
  rw [planarWirtingerDerivBar_eq_fderiv, h, (affineBeltramiCLM c).fderiv]
  simp only [affineBeltramiCLM_apply, affineBeltramiMap_apply, map_one, mul_one, conj_I, mul_neg]
  ring_nf
  simp only [I_sq]
  ring

/-- Pointwise Beltrami equation `∂_{\bar z} f_c(z) = c * ∂_z f_c(z)` for every `c, z ∈ ℂ`. -/
theorem planarWirtingerDerivBar_affineBeltramiMap_eq_mul (c z : ℂ) :
    planarWirtingerDerivBar (affineBeltramiMap c) z =
      c * planarWirtingerDeriv (affineBeltramiMap c) z := by
  rw [planarWirtingerDerivBar_affineBeltramiMap, planarWirtingerDeriv_affineBeltramiMap,
    div_eq_mul_inv]

/-- Complex Jacobian formula `J_{f_c}(z) = (1 - ‖c‖^2) / ‖1 + c‖^2`. -/
theorem complexJacobian_affineBeltramiMap (c z : ℂ) :
    complexJacobian (affineBeltramiMap c) z = (1 - ‖c‖ ^ 2) / ‖1 + c‖ ^ 2 := by
  rw [complexJacobian_apply, planarWirtingerDeriv_affineBeltramiMap,
    planarWirtingerDerivBar_affineBeltramiMap, norm_inv, norm_div, inv_pow]
  ring

/-- Strict positivity of the complex Jacobian `J_{f_c}(z) > 0` when `‖c‖ < 1`. -/
theorem complexJacobian_affineBeltramiMap_pos {c : ℂ} (hc : ‖c‖ < 1) (z : ℂ) :
    0 < complexJacobian (affineBeltramiMap c) z := by
  rw [complexJacobian_affineBeltramiMap]
  have h1c : 0 < ‖1 + c‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr
      (TauCeti.add_ne_zero_of_norm_lt (z := (1 : ℂ)) ((norm_one (α := ℂ)).symm ▸ hc)))
  exact div_pos (by nlinarith [norm_nonneg c]) h1c

/-- Exact imaginary part formula `Im(f_c(i)) = (1 - ‖c‖^2) / ‖1 + c‖^2`. -/
theorem affineBeltramiMap_apply_I_im (c : ℂ) :
    (affineBeltramiMap c I).im = (1 - ‖c‖ ^ 2) / ‖1 + c‖ ^ 2 := by
  rw [affineBeltramiMap_apply, div_im, ← normSq_eq_norm_sq c, ← normSq_eq_norm_sq (1 + c)]
  have hrew : (I + c * conj I).im * (1 + c).re / normSq (1 + c) -
      (I + c * conj I).re * (1 + c).im / normSq (1 + c) =
      ((I + c * conj I) * conj (1 + c)).im / normSq (1 + c) := by
    simp only [mul_im, conj_re, conj_im]
    ring
  rw [hrew]
  congr 1
  rw [normSq_apply]
  simp only [conj_I, map_add, map_one, add_re, add_im, mul_re, mul_im, I_re, I_im, neg_re, neg_im,
    one_re, one_im, conj_re, conj_im]
  ring

/-- Upper-half-plane retention: for `‖c‖ < 1`, `0 < Im(f_c(i))`. -/
theorem affineBeltramiMap_apply_I_im_pos {c : ℂ} (hc : ‖c‖ < 1) :
    0 < (affineBeltramiMap c I).im := by
  rw [affineBeltramiMap_apply_I_im]
  have h1c : 0 < ‖1 + c‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr
      (TauCeti.add_ne_zero_of_norm_lt (z := (1 : ℂ)) ((norm_one (α := ℂ)).symm ▸ hc)))
  exact div_pos (by nlinarith [norm_nonneg c]) h1c

/-- The `(0, 1)`-normalized affine Beltrami homeomorphism `f_c : ℂ ≃ₜ ℂ` for `‖c‖ < 1`, bridged
to `TauCeti.Beltrami.linearEquiv`. -/
noncomputable def affineBeltramiHomeomorph (c : ℂ) (hc : ‖c‖ < 1) : ℂ ≃ₜ ℂ :=
  have hns : normSq c ≠ 1 := by
    rw [normSq_eq_norm_sq]
    intro h
    nlinarith [norm_nonneg c]
  have h1c : 1 + c ≠ 0 := fun h ↦ by
    simp [eq_neg_of_add_eq_zero_right h] at hc
  (TauCeti.Beltrami.linearEquiv c hns).toHomeomorph.trans (Homeomorph.mulRight₀ (1 + c)⁻¹
    (inv_ne_zero h1c))

/-- Pointwise evaluation of `Complex.affineBeltramiHomeomorph` as `Complex.affineBeltramiMap`. -/
@[simp, grind =]
lemma affineBeltramiHomeomorph_apply (c : ℂ) (hc : ‖c‖ < 1) (z : ℂ) :
    affineBeltramiHomeomorph c hc z = affineBeltramiMap c z := by
  simp [affineBeltramiHomeomorph, affineBeltramiMap_apply, div_eq_mul_inv]

/-- Explicit inverse formula for `affineBeltramiHomeomorph`:
`f_c⁻¹(w) = (1 - ‖c‖^2)⁻¹ • ((1 + c) * w - c * conj ((1 + c) * w))`. -/
@[simp, grind =]
theorem affineBeltramiHomeomorph_symm_apply (c : ℂ) (hc : ‖c‖ < 1) (w : ℂ) :
    (affineBeltramiHomeomorph c hc).symm w =
      (1 - ‖c‖ ^ 2)⁻¹ • ((1 + c) * w - c * conj ((1 + c) * w)) := by
  apply (affineBeltramiHomeomorph c hc).injective
  rw [Homeomorph.apply_symm_apply, affineBeltramiHomeomorph_apply]
  have h1c : 1 + c ≠ 0 :=
    TauCeti.add_ne_zero_of_norm_lt (z := (1 : ℂ)) ((norm_one (α := ℂ)).symm ▸ hc)
  have h1n : (1 : ℝ) - ‖c‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg c]
  have h1nc : ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1n
  have hcc : c * conj c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by rw [mul_conj, normSq_eq_norm_sq]
  symm
  rw [affineBeltramiMap_apply, Complex.real_smul, ofReal_inv]
  simp only [map_mul, map_sub, map_inv₀, conj_ofReal, conj_conj]
  have hnum : (((1 - ‖c‖ ^ 2 : ℝ) : ℂ)⁻¹ * ((1 + c) * w - c * (conj (1 + c) * conj w)) +
      c * (((1 - ‖c‖ ^ 2 : ℝ) : ℂ)⁻¹ * (conj (1 + c) * conj w - conj c * ((1 + c) * w)))) =
      ((1 - ‖c‖ ^ 2 : ℝ) : ℂ)⁻¹ * ((1 - c * conj c) * (1 + c) * w) := by ring
  rw [hnum, hcc]
  have hsub : (1 : ℂ) - ((‖c‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [ofReal_sub, ofReal_one]
  rw [hsub]
  field_simp [h1c, h1nc]

end AffineBeltrami

end Complex
