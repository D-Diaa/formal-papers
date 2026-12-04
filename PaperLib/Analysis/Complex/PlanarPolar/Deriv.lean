module

public import PaperLib.Analysis.CoronaCauchyBeltrami.WirtingerCalculus

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Planar Polar Derivatives, Wirtinger Identities, and Branch-Cut-Free Polar Gradients

This module develops the unit-speed polar directional calculus on `ℂ → ℂ` and bridges it to the
planar Wirtinger operators `Complex.planarWirtingerDeriv` and `Complex.planarWirtingerDerivBar`,
the complex Jacobian `Complex.complexJacobian`, branch-cut-free modulus and angular phase
derivatives, and target polar gradients for distortion and local-inverse duality.

## Main definitions

- `PaperLib.Complex.polarNormalDeriv`, `PaperLib.Complex.polarTangentialDeriv`: unit-speed radial
  and angular directional derivatives.
- `PaperLib.Complex.radialNormDeriv`, `PaperLib.Complex.tangentialNormDeriv`,
  `PaperLib.Complex.angularPhaseDeriv`: branch-cut-free modulus and angular phase derivatives.
- `PaperLib.Complex.normGradNormSq`, `PaperLib.Complex.targetAngularGradSq`: squared modulus
  gradient and target-weighted squared angular gradient.

## Main results

- **Unit-speed polar derivatives**: directional derivative bridges
  `PaperLib.Complex.hasDerivAt_comp_ofReal_mul_exp` and
  `PaperLib.Complex.hasDerivAt_comp_mul_exp_ofReal`, Borel measurability
  `PaperLib.Complex.measurable_polarNormalDeriv` and
  `PaperLib.Complex.measurable_polarTangentialDeriv`, radial profile formulas
  `PaperLib.Complex.hasFDerivAt_ofReal_norm_mul_div_norm`,
  `PaperLib.Complex.polarNormalDeriv_ofReal_norm_mul_div_norm`,
  `PaperLib.Complex.polarTangentialDeriv_ofReal_norm_mul_div_norm`, and
  `PaperLib.Complex.complexJacobian_ofReal_norm_mul_div_norm`, and rotation equivariance.
- **Wirtinger–polar identities & Jacobian bounds**:
  `PaperLib.Complex.planarWirtingerDeriv_eq_polar`,
  `PaperLib.Complex.planarWirtingerDerivBar_eq_polar`,
  `PaperLib.Complex.norm_sq_polarNormalDeriv_add_norm_sq_polarTangentialDeriv`,
  `PaperLib.Complex.complexJacobian_eq_im_conj_polarNormalDeriv_mul_polarTangentialDeriv`,
  `PaperLib.Complex.abs_complexJacobian_le_mul`, and equality characterizations
  `PaperLib.Complex.re_conj_mul_eq_zero_of_im_eq_norm_mul`,
  `PaperLib.Complex.conj_mul_eq_I_mul_norm_of_im_eq_norm_mul`,
  `PaperLib.Complex.im_conj_mul_eq_norm_mul_iff`, and
  `PaperLib.Complex.eq_I_mul_div_mul_of_im_conj_mul_eq`.
- **Branch-cut-free norm & angular phase derivatives**:
  `PaperLib.Complex.abs_radialNormDeriv_le_norm_polarNormalDeriv`,
  `PaperLib.Complex.radialNormDeriv_eq_norm_polarNormalDeriv_iff`,
  `PaperLib.Complex.norm_sq_polarTangentialDeriv_eq_of_ne_zero`,
  `PaperLib.Complex.hasDerivAt_norm_comp_ofReal_mul_exp`,
  `PaperLib.Complex.hasDerivAt_norm_comp_mul_exp_ofReal`,
  `PaperLib.Complex.hasDerivAt_unitDir_comp_ofReal_mul_exp`, and
  `PaperLib.Complex.hasDerivAt_unitDir_comp_mul_exp_ofReal`.
- **Polar gradients & local-inverse duality**:
  `PaperLib.Complex.normGradNormSq_add_targetAngularGradSq`, local polar representation bridges
  `PaperLib.Complex.normGradNormSq_of_eventuallyEq_polar` and
  `PaperLib.Complex.targetAngularGradSq_of_eventuallyEq_polar`, and local-inverse duality theorems
  `PaperLib.Complex.norm_sq_polarNormalDeriv_inv_eq`,
  `PaperLib.Complex.norm_sq_polarTangentialDeriv_inv_eq`, and
  `PaperLib.Complex.weighted_polar_energy_inv_eq`.

## References

- O. Lehto and K. I. Virtanen, *Quasiconformal Mappings in the Plane*, Springer, 1973,
  DOI `10.1007/978-3-642-65513-5`.
- L. V. Ahlfors, *Lectures on Quasiconformal Mappings*, AMS, 2006, DOI `10.1090/ulect/038`.
- T. Iwaniec, P. Koskela, and J. Onninen, *Mappings of finite distortion: Monotonicity and
  continuity*, *Invent. Math.* 144 (2001), 507–531, DOI `10.1007/s002220100130`.
- J. Kauhanen, P. Koskela, and J. Malý, *Mappings of finite distortion: condition N*,
  *Michigan Math. J.* 49 (2001), 169–181, DOI `10.1307/mmj/1008719040`.
- D. Faraco, P. Koskela, and X. Zhong, *Mappings of finite distortion: the degree of regularity*,
  *Adv. Math.* 190 (2005), 300–318, DOI `10.1016/j.aim.2003.12.009`.
-/

public section

open Complex Set Metric Filter MeasureTheory
open scoped ComplexConjugate Topology

namespace PaperLib.Complex

/-! ### 1. Unit-speed polar normal and tangential derivatives -/

section PolarNormalAndTangentialDeriv

/-- The unit-speed radial (normal) derivative `f_N(z) = Df(z)(z / ‖z‖)` of `f : ℂ → ℂ` at `z ∈ ℂ`,
evaluating to `0` at `z = 0` or when `f` is not `ℝ`-differentiable at `z`. -/
@[expose] noncomputable def polarNormalDeriv (f : ℂ → ℂ) (z : ℂ) : ℂ := fderiv ℝ f z (z / ‖z‖)

/-- Pointwise evaluation of `PaperLib.Complex.polarNormalDeriv`. -/
@[grind =] lemma polarNormalDeriv_apply (f : ℂ → ℂ) (z : ℂ) :
    polarNormalDeriv f z = fderiv ℝ f z (z / ‖z‖) := rfl

/-- Function-level unfolding of `PaperLib.Complex.polarNormalDeriv`. -/
lemma polarNormalDeriv_def (f : ℂ → ℂ) : polarNormalDeriv f = fun z ↦ fderiv ℝ f z (z / ‖z‖) := rfl

/-- The unit-speed angular (tangential) derivative `f_T(z) = Df(z)(i * (z / ‖z‖))` of `f : ℂ → ℂ`
at `z ∈ ℂ`, evaluating to `0` at `z = 0` or when `f` is not `ℝ`-differentiable at `z`. -/
@[expose] noncomputable def polarTangentialDeriv (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  fderiv ℝ f z (I * (z / ‖z‖))

/-- Pointwise evaluation of `PaperLib.Complex.polarTangentialDeriv`. -/
@[grind =] lemma polarTangentialDeriv_apply (f : ℂ → ℂ) (z : ℂ) :
    polarTangentialDeriv f z = fderiv ℝ f z (I * (z / ‖z‖)) := rfl

/-- Function-level unfolding of `PaperLib.Complex.polarTangentialDeriv`. -/
lemma polarTangentialDeriv_def (f : ℂ → ℂ) :
    polarTangentialDeriv f = fun z ↦ fderiv ℝ f z (I * (z / ‖z‖)) := rfl

private lemma norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply]; ring

private lemma unitDir_norm {z : ℂ} (hz : z ≠ 0) : ‖z / (‖z‖ : ℂ)‖ = 1 := by
  rw [norm_div, norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.mpr hz)]

private lemma conj_unitDir_norm {z : ℂ} (hz : z ≠ 0) : ‖conj z / (‖z‖ : ℂ)‖ = 1 := by
  rw [← conj_ofReal, ← map_div₀, norm_conj, unitDir_norm hz]

private lemma unitDir_mul_conj {z : ℂ} (hz : z ≠ 0) :
    (z / (‖z‖ : ℂ)) * conj (z / (‖z‖ : ℂ)) = 1 := by
  rw [mul_conj, normSq_eq_norm_sq, unitDir_norm hz, one_pow, ofReal_one]

private lemma conj_mul_unitDir {z : ℂ} (hz : z ≠ 0) :
    conj (z / (‖z‖ : ℂ)) * (z / (‖z‖ : ℂ)) = 1 := by rw [mul_comm, unitDir_mul_conj hz]

private lemma conj_div_norm_mul_I_unitDir {z : ℂ} (hz : z ≠ 0) :
    (conj z / (‖z‖ : ℂ)) * (I * (z / (‖z‖ : ℂ))) = I := by
  calc (conj z / (‖z‖ : ℂ)) * (I * (z / (‖z‖ : ℂ)))
      = I * (conj (z / (‖z‖ : ℂ)) * (z / (‖z‖ : ℂ))) := by rw [map_div₀, conj_ofReal]; ring
    _ = I := by rw [conj_mul_unitDir hz, mul_one]

private lemma ofReal_mul_exp_div_norm {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    ((t : ℂ) * exp ((θ : ℂ) * I)) / ‖(t : ℂ) * exp ((θ : ℂ) * I)‖ = exp ((θ : ℂ) * I) := by
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos ht, norm_exp_ofReal_mul_I, mul_one,
    mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr ht.ne')]

private noncomputable def mulLeftCLE (c : ℂ) (hc : c ≠ 0) : ℂ ≃L[ℝ] ℂ where
  toFun w := c * w
  invFun w := c⁻¹ * w
  map_add' := mul_add c
  map_smul' r w := by simp [Complex.real_smul, mul_left_comm]
  left_inv := inv_mul_cancel_left₀ hc
  right_inv := mul_inv_cancel_left₀ hc
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

@[simp] private lemma mulLeftCLE_apply (c : ℂ) (hc : c ≠ 0) (w : ℂ) :
    mulLeftCLE c hc w = c * w := rfl

/-- Germ invariance of `polarNormalDeriv`. -/
theorem Filter.EventuallyEq.polarNormalDeriv {f₁ f₂ : ℂ → ℂ} {z : ℂ} (h : f₁ =ᶠ[𝓝 z] f₂) :
    polarNormalDeriv f₁ z = polarNormalDeriv f₂ z := by
  rw [polarNormalDeriv_apply, polarNormalDeriv_apply, h.fderiv_eq]

/-- Germ invariance of `polarTangentialDeriv`. -/
theorem Filter.EventuallyEq.polarTangentialDeriv {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h : f₁ =ᶠ[𝓝 z] f₂) : polarTangentialDeriv f₁ z = polarTangentialDeriv f₂ z := by
  rw [polarTangentialDeriv_apply, polarTangentialDeriv_apply, h.fderiv_eq]

/-- Evaluation of `polarNormalDeriv` from a `HasFDerivAt` witness. -/
theorem HasFDerivAt.polarNormalDeriv {f : ℂ → ℂ} {f' : ℂ →L[ℝ] ℂ} {z : ℂ}
    (hf : HasFDerivAt f f' z) : polarNormalDeriv f z = f' (z / ‖z‖) := by
  rw [polarNormalDeriv_apply, hf.fderiv]

/-- Evaluation of `polarTangentialDeriv` from a `HasFDerivAt` witness. -/
theorem HasFDerivAt.polarTangentialDeriv {f : ℂ → ℂ} {f' : ℂ →L[ℝ] ℂ} {z : ℂ}
    (hf : HasFDerivAt f f' z) : polarTangentialDeriv f z = f' (I * (z / ‖z‖)) := by
  rw [polarTangentialDeriv_apply, hf.fderiv]

/-- Normal derivative of the zero map. -/
@[simp, grind =] lemma polarNormalDeriv_zero (z : ℂ) : polarNormalDeriv 0 z = 0 := by
  simp [polarNormalDeriv_apply]

/-- Tangential derivative of the zero map. -/
@[simp, grind =] lemma polarTangentialDeriv_zero (z : ℂ) : polarTangentialDeriv 0 z = 0 := by
  simp [polarTangentialDeriv_apply]

/-- Vanishing of `polarNormalDeriv` at the origin `z = 0`. -/
@[simp, grind =] lemma polarNormalDeriv_apply_zero (f : ℂ → ℂ) : polarNormalDeriv f 0 = 0 := by
  simp [polarNormalDeriv_apply]

/-- Vanishing of `polarTangentialDeriv` at the origin `z = 0`. -/
@[simp, grind =] lemma polarTangentialDeriv_apply_zero (f : ℂ → ℂ) :
    polarTangentialDeriv f 0 = 0 := by simp [polarTangentialDeriv_apply]

/-- Normal derivative of a constant map. -/
@[simp] lemma polarNormalDeriv_const (c z : ℂ) : polarNormalDeriv (fun _ : ℂ ↦ c) z = 0 := by
  simp [polarNormalDeriv_apply]

/-- Tangential derivative of a constant map. -/
@[simp] lemma polarTangentialDeriv_const (c z : ℂ) :
    polarTangentialDeriv (fun _ : ℂ ↦ c) z = 0 := by simp [polarTangentialDeriv_apply]

/-- Normal derivative of the identity `fun w ↦ w`. -/
@[simp] lemma polarNormalDeriv_id (z : ℂ) : polarNormalDeriv (fun w : ℂ ↦ w) z = z / ‖z‖ := by
  simp [polarNormalDeriv_apply]

/-- Normal derivative of `id`. -/
@[simp, grind =] lemma polarNormalDeriv_id' (z : ℂ) : polarNormalDeriv id z = z / ‖z‖ :=
  polarNormalDeriv_id z

/-- Tangential derivative of the identity `fun w ↦ w`. -/
@[simp] lemma polarTangentialDeriv_id (z : ℂ) :
    polarTangentialDeriv (fun w : ℂ ↦ w) z = I * (z / ‖z‖) := by simp [polarTangentialDeriv_apply]

/-- Tangential derivative of `id`. -/
@[simp, grind =] lemma polarTangentialDeriv_id' (z : ℂ) :
    polarTangentialDeriv id z = I * (z / ‖z‖) := polarTangentialDeriv_id z

/-- At a complex-differentiable point, `polarNormalDeriv f z = deriv f z * (z / ‖z‖)`. -/
theorem polarNormalDeriv_of_differentiableAt {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    polarNormalDeriv f z = deriv f z * (z / ‖z‖) := by
  rw [polarNormalDeriv_apply, fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar,
    planarWirtingerDeriv_of_differentiableAt hf,
    planarWirtingerDerivBar_of_differentiableAt hf, zero_mul, add_zero]

/-- At a complex-differentiable point, `polarTangentialDeriv f z = I * deriv f z * (z / ‖z‖)`. -/
theorem polarTangentialDeriv_of_differentiableAt {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    polarTangentialDeriv f z = I * deriv f z * (z / ‖z‖) := by
  rw [polarTangentialDeriv_apply, fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar,
    planarWirtingerDeriv_of_differentiableAt hf,
    planarWirtingerDerivBar_of_differentiableAt hf, zero_mul, add_zero]; ring

/-- In polar coordinates `z = t * exp (θ * I)` (`0 < t`), `polarNormalDeriv` evaluates `fderiv` in
the unit radial direction `exp (θ * I)`. -/
@[simp, grind =] theorem polarNormalDeriv_ofReal_mul_exp {t : ℝ} (ht : 0 < t) (f : ℂ → ℂ) (θ : ℝ) :
    polarNormalDeriv f ((t : ℂ) * exp ((θ : ℂ) * I)) =
      fderiv ℝ f ((t : ℂ) * exp ((θ : ℂ) * I)) (exp ((θ : ℂ) * I)) := by
  rw [polarNormalDeriv_apply, ofReal_mul_exp_div_norm ht θ]

/-- In polar coordinates `z = t * exp (θ * I)` (`0 < t`), `polarTangentialDeriv` evaluates `fderiv`
in the unit tangential direction `I * exp (θ * I)`. -/
@[simp, grind =] theorem polarTangentialDeriv_ofReal_mul_exp {t : ℝ} (ht : 0 < t) (f : ℂ → ℂ)
    (θ : ℝ) :
    polarTangentialDeriv f ((t : ℂ) * exp ((θ : ℂ) * I)) =
      fderiv ℝ f ((t : ℂ) * exp ((θ : ℂ) * I)) (I * exp ((θ : ℂ) * I)) := by
  rw [polarTangentialDeriv_apply, ofReal_mul_exp_div_norm ht θ]

/-- Radial directional derivative along `s ↦ f (s * exp (θ * I))` at `t > 0`. -/
theorem hasDerivAt_comp_ofReal_mul_exp {f : ℂ → ℂ} {t θ : ℝ} (ht : 0 < t)
    (hf : DifferentiableAt ℝ f ((t : ℂ) * exp ((θ : ℂ) * I))) :
    HasDerivAt (fun s : ℝ ↦ f ((s : ℂ) * exp ((θ : ℂ) * I)))
      (polarNormalDeriv f ((t : ℂ) * exp ((θ : ℂ) * I))) t := by
  have hγ : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * exp ((θ : ℂ) * I)) (exp ((θ : ℂ) * I)) t := by
    simpa [Complex.real_smul, one_mul] using (hasDerivAt_id t).smul_const (exp ((θ : ℂ) * I))
  rw [polarNormalDeriv_ofReal_mul_exp ht f θ]
  exact hf.hasFDerivAt.comp_hasDerivAt t hγ

/-- Scalar `deriv` formula along a radial ray `s ↦ f (s * exp (θ * I))` at `t > 0`. -/
theorem deriv_comp_ofReal_mul_exp {f : ℂ → ℂ} {t θ : ℝ} (ht : 0 < t)
    (hf : DifferentiableAt ℝ f ((t : ℂ) * exp ((θ : ℂ) * I))) :
    deriv (fun s : ℝ ↦ f ((s : ℂ) * exp ((θ : ℂ) * I))) t =
      polarNormalDeriv f ((t : ℂ) * exp ((θ : ℂ) * I)) :=
  (hasDerivAt_comp_ofReal_mul_exp ht hf).deriv

/-- Angular directional derivative along `φ ↦ f (t * exp (φ * I))` at `θ` for `t > 0`. -/
theorem hasDerivAt_comp_mul_exp_ofReal {f : ℂ → ℂ} {t θ : ℝ} (ht : 0 < t)
    (hf : DifferentiableAt ℝ f ((t : ℂ) * exp ((θ : ℂ) * I))) :
    HasDerivAt (fun φ : ℝ ↦ f ((t : ℂ) * exp ((φ : ℂ) * I)))
      ((t : ℂ) * polarTangentialDeriv f ((t : ℂ) * exp ((θ : ℂ) * I))) θ := by
  have hlin : HasDerivAt (fun φ : ℝ ↦ (φ : ℂ) * I) I θ := by
    simpa [Complex.real_smul, one_mul] using (hasDerivAt_id θ).smul_const I
  have hγ : HasDerivAt (fun φ : ℝ ↦ (t : ℂ) * exp ((φ : ℂ) * I))
      (t • (I * exp ((θ : ℂ) * I))) θ := by
    simpa [Complex.real_smul, mul_assoc, mul_left_comm, mul_comm] using hlin.cexp.const_mul (t : ℂ)
  rw [polarTangentialDeriv_ofReal_mul_exp ht f θ, ← Complex.real_smul, ← map_smul]
  exact hf.hasFDerivAt.comp_hasDerivAt θ hγ

/-- Scalar `deriv` formula along a circle `φ ↦ f (t * exp (φ * I))` at `θ` for `t > 0`. -/
theorem deriv_comp_mul_exp_ofReal {f : ℂ → ℂ} {t θ : ℝ} (ht : 0 < t)
    (hf : DifferentiableAt ℝ f ((t : ℂ) * exp ((θ : ℂ) * I))) :
    deriv (fun φ : ℝ ↦ f ((t : ℂ) * exp ((φ : ℂ) * I))) θ =
      (t : ℂ) * polarTangentialDeriv f ((t : ℂ) * exp ((θ : ℂ) * I)) :=
  (hasDerivAt_comp_mul_exp_ofReal ht hf).deriv

/-- Unconditional Wirtinger expansion of `polarNormalDeriv f z`. -/
theorem polarNormalDeriv_eq_wirtinger (f : ℂ → ℂ) (z : ℂ) :
    polarNormalDeriv f z =
      planarWirtingerDeriv f z * (z / ‖z‖) + planarWirtingerDerivBar f z * conj (z / ‖z‖) :=
  fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar f z (z / ‖z‖)

/-- Unconditional Wirtinger expansion of `polarTangentialDeriv f z`. -/
theorem polarTangentialDeriv_eq_wirtinger (f : ℂ → ℂ) (z : ℂ) :
    polarTangentialDeriv f z =
      I * (planarWirtingerDeriv f z * (z / ‖z‖) -
        planarWirtingerDerivBar f z * conj (z / ‖z‖)) := by
  rw [polarTangentialDeriv_apply,
    fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar, map_mul, conj_I]; ring

/-- Borel measurability of `polarNormalDeriv f` for any map `f : ℂ → ℂ`. -/
theorem measurable_polarNormalDeriv (f : ℂ → ℂ) : Measurable (polarNormalDeriv f) := by
  have hu : Measurable fun z : ℂ ↦ z / (‖z‖ : ℂ) :=
    measurable_id.div (Complex.measurable_ofReal.comp measurable_norm)
  rw [show polarNormalDeriv f = fun z ↦
      planarWirtingerDeriv f z * (z / ‖z‖) + planarWirtingerDerivBar f z * conj (z / ‖z‖) from
    funext (polarNormalDeriv_eq_wirtinger f)]
  exact ((measurable_planarWirtingerDeriv f).mul hu).add
    ((measurable_planarWirtingerDerivBar f).mul (continuous_star.measurable.comp hu))

/-- Borel measurability of `polarTangentialDeriv f` for any map `f : ℂ → ℂ`. -/
theorem measurable_polarTangentialDeriv (f : ℂ → ℂ) : Measurable (polarTangentialDeriv f) := by
  have hu : Measurable fun z : ℂ ↦ z / (‖z‖ : ℂ) :=
    measurable_id.div (Complex.measurable_ofReal.comp measurable_norm)
  rw [show polarTangentialDeriv f = fun z ↦
      I * (planarWirtingerDeriv f z * (z / ‖z‖) - planarWirtingerDerivBar f z * conj (z / ‖z‖)) from
    funext (polarTangentialDeriv_eq_wirtinger f)]
  exact measurable_const.mul (((measurable_planarWirtingerDeriv f).mul hu).sub
    ((measurable_planarWirtingerDerivBar f).mul (continuous_star.measurable.comp hu)))

/-- Post-multiplication equivariance of `polarNormalDeriv` under `w ↦ c * f w`. -/
@[simp] theorem polarNormalDeriv_const_mul (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    polarNormalDeriv (fun w ↦ c * f w) z = c * polarNormalDeriv f z := by
  by_cases hc : c = 0
  · simp [hc]
  · have hf : fderiv ℝ (fun w ↦ mulLeftCLE c hc (f w)) z =
        (mulLeftCLE c hc : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f z) := (mulLeftCLE c hc).comp_fderiv
    simpa [polarNormalDeriv_apply] using DFunLike.congr_fun hf (z / ‖z‖)

/-- Post-multiplication equivariance of `polarTangentialDeriv` under `w ↦ c * f w`. -/
@[simp] theorem polarTangentialDeriv_const_mul (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    polarTangentialDeriv (fun w ↦ c * f w) z = c * polarTangentialDeriv f z := by
  by_cases hc : c = 0
  · simp [hc]
  · have hf : fderiv ℝ (fun w ↦ mulLeftCLE c hc (f w)) z =
        (mulLeftCLE c hc : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f z) := (mulLeftCLE c hc).comp_fderiv
    simpa [polarTangentialDeriv_apply] using DFunLike.congr_fun hf (I * (z / ‖z‖))

private lemma wirtinger_comp_mul_left (u : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDeriv (fun w ↦ f (u * w)) z = u * planarWirtingerDeriv f (u * z) ∧
      planarWirtingerDerivBar (fun w ↦ f (u * w)) z =
        conj u * planarWirtingerDerivBar f (u * z) := by
  by_cases hu0 : u = 0
  · subst hu0
    simp [planarWirtingerDeriv_const, planarWirtingerDerivBar_const]
  · have hf : fderiv ℝ (fun w ↦ f (u * w)) z =
        (fderiv ℝ f (u * z)).comp (mulLeftCLE u hu0 : ℂ →L[ℝ] ℂ) :=
      (mulLeftCLE u hu0).comp_right_fderiv
    have h1 : fderiv ℝ (fun w ↦ f (u * w)) z 1 = fderiv ℝ f (u * z) u := by
      simpa [mul_one] using DFunLike.congr_fun hf 1
    have hI : fderiv ℝ (fun w ↦ f (u * w)) z I = fderiv ℝ f (u * z) (u * I) :=
      DFunLike.congr_fun hf I
    rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDerivBar_eq_fderiv, h1, hI,
      fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar f (u * z) u,
      fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar f (u * z) (u * I),
      map_mul, conj_I]
    constructor <;>
      (ring_nf; simp only [I_sq]; ring)

/-- Pre-rotation equivariance of `polarNormalDeriv` under `w ↦ f (u * w)` for `‖u‖ = 1`. -/
theorem polarNormalDeriv_comp_mul_left {u : ℂ} (hu : ‖u‖ = 1) (f : ℂ → ℂ) (z : ℂ) :
    polarNormalDeriv (fun w ↦ f (u * w)) z = polarNormalDeriv f (u * z) := by
  obtain ⟨hd, hdb⟩ := wirtinger_comp_mul_left u f z
  rw [polarNormalDeriv_eq_wirtinger, polarNormalDeriv_eq_wirtinger, hd, hdb, norm_mul, hu, one_mul,
    map_div₀, map_div₀, map_mul, conj_ofReal]; ring

/-- Pre-rotation equivariance of `polarTangentialDeriv` under `w ↦ f (u * w)` for `‖u‖ = 1`. -/
theorem polarTangentialDeriv_comp_mul_left {u : ℂ} (hu : ‖u‖ = 1) (f : ℂ → ℂ) (z : ℂ) :
    polarTangentialDeriv (fun w ↦ f (u * w)) z = polarTangentialDeriv f (u * z) := by
  obtain ⟨hd, hdb⟩ := wirtinger_comp_mul_left u f z
  rw [polarTangentialDeriv_eq_wirtinger, polarTangentialDeriv_eq_wirtinger, hd, hdb, norm_mul, hu,
    one_mul, map_div₀, map_div₀, map_mul, conj_ofReal]; ring

private lemma normFDeriv_apply (z v : ℂ) :
    (‖z‖⁻¹ • (z.re • reCLM + z.im • imCLM)) v = ((conj z / ‖z‖) * v).re := by
  rw [div_mul_eq_mul_div, div_ofReal_re]
  simp only [smul_apply, add_apply, reCLM_apply, imCLM_apply, smul_eq_mul, mul_re, conj_re,
    conj_im]; ring

private lemma hasFDerivAt_complex_norm {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ ↦ ‖w‖) (‖z‖⁻¹ • (z.re • reCLM + z.im • imCLM)) z := by
  have hpos : 0 < z.re ^ 2 + z.im ^ 2 := by
    rw [← norm_sq_eq_re_sq_add_im_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hsq : HasFDerivAt (fun w : ℂ ↦ w.re ^ 2 + w.im ^ 2)
      ((2 * z.re) • reCLM + (2 * z.im) • imCLM) z := by
    have hre : HasFDerivAt (fun w : ℂ ↦ w.re ^ 2) ((2 * z.re) • reCLM) z := by
      simpa [pow_one] using (reCLM.hasFDerivAt (x := z)).pow 2
    have him : HasFDerivAt (fun w : ℂ ↦ w.im ^ 2) ((2 * z.im) • imCLM) z := by
      simpa [pow_one] using (imCLM.hasFDerivAt (x := z)).pow 2
    exact hre.add him
  have hsqrt := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt z hsq
  have heq_fn : (Real.sqrt ∘ fun w : ℂ ↦ w.re ^ 2 + w.im ^ 2) = fun w : ℂ ↦ ‖w‖ := by
    ext w; simp [← norm_sq_eq_re_sq_add_im_sq, Real.sqrt_sq (norm_nonneg w)]
  have heq_clm :
      (1 / (2 * Real.sqrt (z.re ^ 2 + z.im ^ 2))) • ((2 * z.re) • reCLM + (2 * z.im) • imCLM) =
        ‖z‖⁻¹ • (z.re • reCLM + z.im • imCLM) := by
    have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    rw [← norm_sq_eq_re_sq_add_im_sq, Real.sqrt_sq (norm_nonneg z)]
    ext v; simp only [smul_apply, add_apply, reCLM_apply, imCLM_apply, smul_eq_mul]; field_simp
  rwa [heq_fn, heq_clm] at hsqrt

/-- Explicit real Fréchet derivative of a radial profile `w ↦ (H ‖w‖ : ℂ) * (w / ‖w‖)` at `z ≠ 0`
when `HasDerivAt H H' ‖z‖`. -/
theorem hasFDerivAt_ofReal_norm_mul_div_norm {H : ℝ → ℝ} {H' : ℝ} {z : ℂ} (hz : z ≠ 0)
    (hH : HasDerivAt H H' ‖z‖) :
    HasFDerivAt (fun w : ℂ ↦ (H ‖w‖ : ℂ) * (w / ‖w‖))
      ((H ‖z‖ / ‖z‖) • ContinuousLinearMap.id ℝ ℂ +
        (((H' - H ‖z‖ / ‖z‖) / ‖z‖) • (‖z‖⁻¹ • (z.re • reCLM + z.im • imCLM))).smulRight z) z := by
  have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hquot : HasDerivAt (fun r : ℝ ↦ H r / r) ((H' - H ‖z‖ / ‖z‖) / ‖z‖) ‖z‖ := by
    have hd : HasDerivAt (fun r : ℝ ↦ H r / r) ((H' * ‖z‖ - H ‖z‖ * 1) / ‖z‖ ^ 2) ‖z‖ :=
      hH.div (hasDerivAt_id ‖z‖) hnz
    convert hd using 1; field_simp [hnz]
  have hrad := hquot.comp_hasFDerivAt z (hasFDerivAt_complex_norm hz)
  have hsmul : HasFDerivAt (fun w : ℂ ↦ (H ‖w‖ / ‖w‖) • w)
      ((H ‖z‖ / ‖z‖) • ContinuousLinearMap.id ℝ ℂ +
        (((H' - H ‖z‖ / ‖z‖) / ‖z‖) • (‖z‖⁻¹ • (z.re • reCLM + z.im • imCLM))).smulRight z) z :=
    hrad.smul (hasFDerivAt_id z)
  have hfn : (fun w : ℂ ↦ (H ‖w‖ / ‖w‖) • w) = fun w : ℂ ↦ (H ‖w‖ : ℂ) * (w / ‖w‖) := by
    ext w; simp [Complex.real_smul, ofReal_div, div_mul_eq_mul_div, mul_div_assoc]
  rwa [hfn] at hsmul

/-- Normal derivative of a radial profile `w ↦ (H ‖w‖ : ℂ) * (w / ‖w‖)` at `z ≠ 0`. -/
theorem polarNormalDeriv_ofReal_norm_mul_div_norm {H : ℝ → ℝ} {H' : ℝ} {z : ℂ} (hz : z ≠ 0)
    (hH : HasDerivAt H H' ‖z‖) :
    polarNormalDeriv (fun w : ℂ ↦ (H ‖w‖ : ℂ) * (w / ‖w‖)) z = (H' : ℂ) * (z / ‖z‖) := by
  have hnz : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  rw [HasFDerivAt.polarNormalDeriv (hasFDerivAt_ofReal_norm_mul_div_norm hz hH), add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_apply, ContinuousLinearMap.id_apply,
    normFDeriv_apply, smul_eq_mul, Complex.real_smul, Complex.real_smul]
  have hre : ((conj z / ‖z‖) * (z / ‖z‖)).re = 1 := by
    rw [show conj z / (‖z‖ : ℂ) = conj (z / ‖z‖) by rw [map_div₀, conj_ofReal],
      conj_mul_unitDir hz, one_re]
  rw [hre]; push_cast; field_simp [hnz]; ring

/-- Tangential derivative of a radial profile `w ↦ (H ‖w‖ : ℂ) * (w / ‖w‖)` at `z ≠ 0`. -/
theorem polarTangentialDeriv_ofReal_norm_mul_div_norm {H : ℝ → ℝ} {H' : ℝ} {z : ℂ} (hz : z ≠ 0)
    (hH : HasDerivAt H H' ‖z‖) :
    polarTangentialDeriv (fun w : ℂ ↦ (H ‖w‖ : ℂ) * (w / ‖w‖)) z =
      I * ((H ‖z‖ / ‖z‖ : ℝ) : ℂ) * (z / ‖z‖) := by
  rw [HasFDerivAt.polarTangentialDeriv (hasFDerivAt_ofReal_norm_mul_div_norm hz hH), add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_apply, ContinuousLinearMap.id_apply,
    normFDeriv_apply, smul_eq_mul, Complex.real_smul, Complex.real_smul]
  rw [conj_div_norm_mul_I_unitDir hz, I_re, mul_zero, ofReal_zero, zero_mul, add_zero]; ring

end PolarNormalAndTangentialDeriv

/-! ### 2. Wirtinger–polar identities and Jacobian bounds -/

section WirtingerPolarIdentities

/-- Polar decomposition of `planarWirtingerDeriv` at `z ≠ 0`:
`∂_z f(z) = 2⁻¹ * conj(z / ‖z‖) * (f_N(z) - i * f_T(z))`. -/
theorem planarWirtingerDeriv_eq_polar (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    planarWirtingerDeriv f z =
      (2 : ℂ)⁻¹ * conj (z / ‖z‖) * (polarNormalDeriv f z - I * polarTangentialDeriv f z) := by
  rw [polarNormalDeriv_eq_wirtinger, polarTangentialDeriv_eq_wirtinger]
  have hdiff :
      planarWirtingerDeriv f z * (z / ‖z‖) + planarWirtingerDerivBar f z * conj (z / ‖z‖) -
        I * (I * (planarWirtingerDeriv f z * (z / ‖z‖) -
          planarWirtingerDerivBar f z * conj (z / ‖z‖))) =
        2 * planarWirtingerDeriv f z * (z / ‖z‖) := by
    ring_nf; simp only [I_sq]; ring
  rw [hdiff]
  calc planarWirtingerDeriv f z
      = planarWirtingerDeriv f z * (conj (z / ‖z‖) * (z / ‖z‖)) := by
          rw [conj_mul_unitDir hz, mul_one]
    _ = (2 : ℂ)⁻¹ * conj (z / ‖z‖) * (2 * planarWirtingerDeriv f z * (z / ‖z‖)) := by ring

/-- Polar decomposition of `planarWirtingerDerivBar` at `z ≠ 0`:
`∂_{\bar z} f(z) = 2⁻¹ * (z / ‖z‖) * (f_N(z) + i * f_T(z))`. -/
theorem planarWirtingerDerivBar_eq_polar (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    planarWirtingerDerivBar f z =
      (2 : ℂ)⁻¹ * (z / ‖z‖) * (polarNormalDeriv f z + I * polarTangentialDeriv f z) := by
  rw [polarNormalDeriv_eq_wirtinger, polarTangentialDeriv_eq_wirtinger]
  have hsum :
      planarWirtingerDeriv f z * (z / ‖z‖) + planarWirtingerDerivBar f z * conj (z / ‖z‖) +
        I * (I * (planarWirtingerDeriv f z * (z / ‖z‖) -
          planarWirtingerDerivBar f z * conj (z / ‖z‖))) =
        2 * planarWirtingerDerivBar f z * conj (z / ‖z‖) := by
    ring_nf; simp only [I_sq]; ring
  rw [hsum]
  calc planarWirtingerDerivBar f z
      = planarWirtingerDerivBar f z * ((z / ‖z‖) * conj (z / ‖z‖)) := by
          rw [unitDir_mul_conj hz, mul_one]
    _ = (2 : ℂ)⁻¹ * (z / ‖z‖) * (2 * planarWirtingerDerivBar f z * conj (z / ‖z‖)) := by ring

/-- Unconditional Hilbert–Schmidt identity relating Wirtinger and Cartesian real derivatives. -/
theorem two_mul_norm_sq_planarWirtingerDeriv_add_eq_fderiv (f : ℂ → ℂ) (z : ℂ) :
    2 * (‖planarWirtingerDeriv f z‖ ^ 2 + ‖planarWirtingerDerivBar f z‖ ^ 2) =
      ‖fderiv ℝ f z 1‖ ^ 2 + ‖fderiv ℝ f z I‖ ^ 2 := by
  rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDerivBar_eq_fderiv,
    norm_sq_eq_re_sq_add_im_sq, norm_sq_eq_re_sq_add_im_sq, norm_sq_eq_re_sq_add_im_sq,
    norm_sq_eq_re_sq_add_im_sq]
  simp only [mul_re, mul_im, sub_re, sub_im, add_re, add_im, I_re, I_im, inv_re, inv_im,
    re_ofNat, im_ofNat, normSq_ofNat]; ring

/-- Polar Hilbert–Schmidt identity at `z ≠ 0`:
`‖f_N(z)‖^2 + ‖f_T(z)‖^2 = 2 * (‖∂_z f(z)‖^2 + ‖∂_{\bar z} f(z)‖^2)`. -/
theorem norm_sq_polarNormalDeriv_add_norm_sq_polarTangentialDeriv (f : ℂ → ℂ) {z : ℂ}
    (hz : z ≠ 0) :
    ‖polarNormalDeriv f z‖ ^ 2 + ‖polarTangentialDeriv f z‖ ^ 2 =
      2 * (‖planarWirtingerDeriv f z‖ ^ 2 + ‖planarWirtingerDerivBar f z‖ ^ 2) := by
  rw [polarNormalDeriv_eq_wirtinger, polarTangentialDeriv_eq_wirtinger]
  set p := planarWirtingerDeriv f z * (z / ‖z‖)
  set q := planarWirtingerDerivBar f z * conj (z / ‖z‖)
  have hp : ‖p‖ = ‖planarWirtingerDeriv f z‖ := by rw [norm_mul, unitDir_norm hz, mul_one]
  have hq : ‖q‖ = ‖planarWirtingerDerivBar f z‖ := by
    rw [norm_mul, norm_conj, unitDir_norm hz, mul_one]
  rw [norm_mul, norm_I, one_mul, ← hp, ← hq, norm_sq_eq_re_sq_add_im_sq (p + q),
    norm_sq_eq_re_sq_add_im_sq (p - q), norm_sq_eq_re_sq_add_im_sq p,
    norm_sq_eq_re_sq_add_im_sq q]
  simp only [add_re, add_im, sub_re, sub_im]; ring

/-- Polar-to-Cartesian Hilbert–Schmidt norm identity at `z ≠ 0`. -/
theorem norm_sq_polarNormalDeriv_add_norm_sq_polarTangentialDeriv_eq_fderiv (f : ℂ → ℂ) {z : ℂ}
    (hz : z ≠ 0) :
    ‖polarNormalDeriv f z‖ ^ 2 + ‖polarTangentialDeriv f z‖ ^ 2 =
      ‖fderiv ℝ f z 1‖ ^ 2 + ‖fderiv ℝ f z I‖ ^ 2 := by
  rw [norm_sq_polarNormalDeriv_add_norm_sq_polarTangentialDeriv f hz,
    two_mul_norm_sq_planarWirtingerDeriv_add_eq_fderiv]

/-- Polar Jacobian formula at `z ≠ 0`: `J_f(z) = Im(conj(f_N(z)) * f_T(z))`. -/
theorem complexJacobian_eq_im_conj_polarNormalDeriv_mul_polarTangentialDeriv (f : ℂ → ℂ) {z : ℂ}
    (hz : z ≠ 0) :
    complexJacobian f z = (conj (polarNormalDeriv f z) * polarTangentialDeriv f z).im := by
  rw [complexJacobian_apply, polarNormalDeriv_eq_wirtinger, polarTangentialDeriv_eq_wirtinger]
  set p := planarWirtingerDeriv f z * (z / ‖z‖)
  set q := planarWirtingerDerivBar f z * conj (z / ‖z‖)
  have hp : ‖p‖ = ‖planarWirtingerDeriv f z‖ := by rw [norm_mul, unitDir_norm hz, mul_one]
  have hq : ‖q‖ = ‖planarWirtingerDerivBar f z‖ := by
    rw [norm_mul, norm_conj, unitDir_norm hz, mul_one]
  rw [← hp, ← hq, norm_sq_eq_re_sq_add_im_sq p, norm_sq_eq_re_sq_add_im_sq q]
  simp only [map_add, mul_im, mul_re, add_re, add_im, sub_re, sub_im, conj_re, conj_im,
    I_re, I_im]; ring

/-- Complex Jacobian of a radial profile `w ↦ (H ‖w‖ : ℂ) * (w / ‖w‖)` at `z ≠ 0`. -/
theorem complexJacobian_ofReal_norm_mul_div_norm {H : ℝ → ℝ} {H' : ℝ} {z : ℂ} (hz : z ≠ 0)
    (hH : HasDerivAt H H' ‖z‖) :
    complexJacobian (fun w : ℂ ↦ (H ‖w‖ : ℂ) * (w / ‖w‖)) z = H' * (H ‖z‖ / ‖z‖) := by
  rw [complexJacobian_eq_im_conj_polarNormalDeriv_mul_polarTangentialDeriv _ hz,
    polarNormalDeriv_ofReal_norm_mul_div_norm hz hH,
    polarTangentialDeriv_ofReal_norm_mul_div_norm hz hH]
  have hmul :
      conj ((H' : ℂ) * (z / ‖z‖)) * (I * ((H ‖z‖ / ‖z‖ : ℝ) : ℂ) * (z / ‖z‖)) =
        I * ((H' * (H ‖z‖ / ‖z‖) : ℝ) : ℂ) := by
    rw [map_mul, conj_ofReal, ofReal_mul]
    calc ((H' : ℂ) * conj (z / ‖z‖)) * (I * ((H ‖z‖ / ‖z‖ : ℝ) : ℂ) * (z / ‖z‖))
        = I * ((H' : ℂ) * ((H ‖z‖ / ‖z‖ : ℝ) : ℂ)) * (conj (z / ‖z‖) * (z / ‖z‖)) := by ring
      _ = I * ((H' : ℂ) * ((H ‖z‖ / ‖z‖ : ℝ) : ℂ)) := by rw [conj_mul_unitDir hz, mul_one]
  rw [hmul, mul_im, I_re, I_im, ofReal_re, ofReal_im]; ring

/-- Post-multiplication scaling of `complexJacobian` under `w ↦ c * f w`. -/
theorem complexJacobian_const_mul (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    complexJacobian (fun w ↦ c * f w) z = ‖c‖ ^ 2 * complexJacobian f z := by
  by_cases hc : c = 0
  · subst hc; simp [complexJacobian_apply, show (fun _ : ℂ ↦ (0 : ℂ)) = (0 : ℂ → ℂ) from rfl]
  · have hf : fderiv ℝ (fun w ↦ mulLeftCLE c hc (f w)) z =
        (mulLeftCLE c hc : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f z) := (mulLeftCLE c hc).comp_fderiv
    have h1 : fderiv ℝ (fun w ↦ c * f w) z 1 = c * fderiv ℝ f z 1 := DFunLike.congr_fun hf 1
    have hI : fderiv ℝ (fun w ↦ c * f w) z I = c * fderiv ℝ f z I := DFunLike.congr_fun hf I
    have hdz : planarWirtingerDeriv (fun w ↦ c * f w) z = c * planarWirtingerDeriv f z := by
      rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv, h1, hI]; ring
    have hdzb : planarWirtingerDerivBar (fun w ↦ c * f w) z = c * planarWirtingerDerivBar f z := by
      rw [planarWirtingerDerivBar_eq_fderiv, planarWirtingerDerivBar_eq_fderiv, h1, hI]; ring
    rw [complexJacobian_apply, complexJacobian_apply, hdz, hdzb, norm_mul, norm_mul]; ring

/-- Pre-rotation invariance of `complexJacobian` under `w ↦ f (u * w)` for `‖u‖ = 1`. -/
theorem complexJacobian_comp_mul_left {u : ℂ} (hu : ‖u‖ = 1) (f : ℂ → ℂ) (z : ℂ) :
    complexJacobian (fun w ↦ f (u * w)) z = complexJacobian f (u * z) := by
  obtain ⟨hd, hdb⟩ := wirtinger_comp_mul_left u f z
  rw [complexJacobian_apply, complexJacobian_apply, hd, hdb, norm_mul, norm_mul, norm_conj, hu,
    one_mul, one_mul]

/-- Hadamard inequality in polar coordinates at `z ≠ 0`: `|J_f(z)| ≤ ‖f_N(z)‖ * ‖f_T(z)‖`. -/
theorem abs_complexJacobian_le_mul (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    |complexJacobian f z| ≤ ‖polarNormalDeriv f z‖ * ‖polarTangentialDeriv f z‖ := by
  rw [complexJacobian_eq_im_conj_polarNormalDeriv_mul_polarTangentialDeriv f hz]
  exact (abs_im_le_norm _).trans_eq (by rw [norm_mul, norm_conj])

/-- One-sided polar Jacobian bound `J_f(z) ≤ ‖f_N(z)‖ * ‖f_T(z)‖` at `z ≠ 0`. -/
theorem complexJacobian_le_mul (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    complexJacobian f z ≤ ‖polarNormalDeriv f z‖ * ‖polarTangentialDeriv f z‖ :=
  (le_abs_self _).trans (abs_complexJacobian_le_mul f hz)

/-- If `Im(conj u * v) = ‖u‖ * ‖v‖`, then `Re(conj u * v) = 0`. -/
theorem re_conj_mul_eq_zero_of_im_eq_norm_mul {u v : ℂ} (h : (conj u * v).im = ‖u‖ * ‖v‖) :
    (conj u * v).re = 0 := by
  have hsq : (conj u * v).re ^ 2 + (conj u * v).im ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    rw [← norm_sq_eq_re_sq_add_im_sq, norm_mul, norm_conj]
  rw [h] at hsq; nlinarith [sq_nonneg (conj u * v).re]

/-- If `Im(conj u * v) = ‖u‖ * ‖v‖`, then `conj u * v = I * (‖u‖ * ‖v‖ : ℂ)`. -/
theorem conj_mul_eq_I_mul_norm_of_im_eq_norm_mul {u v : ℂ}
    (h : (conj u * v).im = ‖u‖ * ‖v‖) :
    conj u * v = I * (‖u‖ * ‖v‖ : ℂ) := by
  have hre := re_conj_mul_eq_zero_of_im_eq_norm_mul h
  exact Complex.ext (by simp [hre]) (by simp [h])

/-- Characterization `Im(conj u * v) = ‖u‖ * ‖v‖ ↔ conj u * v = I * (‖u‖ * ‖v‖ : ℂ)`. -/
theorem im_conj_mul_eq_norm_mul_iff {u v : ℂ} :
    (conj u * v).im = ‖u‖ * ‖v‖ ↔ conj u * v = I * (‖u‖ * ‖v‖ : ℂ) :=
  ⟨conj_mul_eq_I_mul_norm_of_im_eq_norm_mul, fun h ↦ by rw [h]; simp⟩

/-- Equality characterization: if `Im(conj u * v) = ‖u‖ * ‖v‖` and `a * ‖u‖ = b * ‖v‖` with
`b ≠ 0`, then `v = I * (a / b : ℝ) * u`. -/
theorem eq_I_mul_div_mul_of_im_conj_mul_eq {u v : ℂ} {a b : ℝ} (hb : b ≠ 0)
    (him : (conj u * v).im = ‖u‖ * ‖v‖) (hab : a * ‖u‖ = b * ‖v‖) :
    v = I * ((a / b : ℝ) : ℂ) * u := by
  by_cases hu : u = 0
  · subst hu; rw [norm_zero, mul_zero] at hab
    simp [norm_eq_zero.mp ((mul_eq_zero.mp hab.symm).resolve_left hb)]
  · have hprod := conj_mul_eq_I_mul_norm_of_im_eq_norm_mul him
    have hnv : ‖v‖ = a / b * ‖u‖ := by field_simp [hb]; linarith
    have hu_sq : ((‖u‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (sq_pos_of_pos (norm_pos_iff.mpr hu)).ne'
    apply mul_left_cancel₀ hu_sq
    calc ((‖u‖ ^ 2 : ℝ) : ℂ) * v
        = (u * conj u) * v := by rw [mul_conj, normSq_eq_norm_sq]
      _ = u * (conj u * v) := by ring
      _ = u * (I * ((‖u‖ : ℂ) * ((a / b * ‖u‖ : ℝ) : ℂ))) := by rw [hprod, hnv]
      _ = ((‖u‖ ^ 2 : ℝ) : ℂ) * (I * ((a / b : ℝ) : ℂ) * u) := by push_cast; ring

/-- Polar Cauchy–Riemann proportionality at `z ≠ 0` when `J_f(z) = ‖f_N(z)‖ * ‖f_T(z)‖` and
`a * ‖f_N(z)‖ = b * ‖f_T(z)‖` (`b ≠ 0`). -/
theorem polarTangentialDeriv_eq_of_complexJacobian_eq {f : ℂ → ℂ} {z : ℂ} {a b : ℝ}
    (hz : z ≠ 0) (hb : b ≠ 0)
    (hJ : complexJacobian f z = ‖polarNormalDeriv f z‖ * ‖polarTangentialDeriv f z‖)
    (hab : a * ‖polarNormalDeriv f z‖ = b * ‖polarTangentialDeriv f z‖) :
    polarTangentialDeriv f z = I * ((a / b : ℝ) : ℂ) * polarNormalDeriv f z := by
  rw [complexJacobian_eq_im_conj_polarNormalDeriv_mul_polarTangentialDeriv f hz] at hJ
  exact eq_I_mul_div_mul_of_im_conj_mul_eq hb hJ hab

end WirtingerPolarIdentities

/-! ### 3. Branch-cut-free modulus and angular phase derivatives -/

section BranchCutFreeNormAndPhase

/-- The radial (normal) derivative of the modulus `|f|_N(z) = Re((conj(f z) / ‖f z‖) * f_N(z))`
of `f : ℂ → ℂ` at `z ∈ ℂ`, defined globally without branch cuts and evaluating to `0` when
`f z = 0` or `z = 0`. -/
@[expose] noncomputable def radialNormDeriv (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  ((conj (f z) / ‖f z‖) * polarNormalDeriv f z).re

/-- Pointwise evaluation of `PaperLib.Complex.radialNormDeriv`. -/
@[grind =] lemma radialNormDeriv_apply (f : ℂ → ℂ) (z : ℂ) :
    radialNormDeriv f z = ((conj (f z) / ‖f z‖) * polarNormalDeriv f z).re := rfl

/-- Function-level unfolding of `PaperLib.Complex.radialNormDeriv`. -/
lemma radialNormDeriv_def (f : ℂ → ℂ) :
    radialNormDeriv f = fun z ↦ ((conj (f z) / ‖f z‖) * polarNormalDeriv f z).re := rfl

/-- The tangential derivative of the modulus `|f|_T(z) = Re((conj(f z) / ‖f z‖) * f_T(z))`
of `f : ℂ → ℂ` at `z ∈ ℂ`, defined globally without branch cuts and evaluating to `0` when
`f z = 0` or `z = 0`. -/
@[expose] noncomputable def tangentialNormDeriv (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  ((conj (f z) / ‖f z‖) * polarTangentialDeriv f z).re

/-- Pointwise evaluation of `PaperLib.Complex.tangentialNormDeriv`. -/
@[grind =] lemma tangentialNormDeriv_apply (f : ℂ → ℂ) (z : ℂ) :
    tangentialNormDeriv f z = ((conj (f z) / ‖f z‖) * polarTangentialDeriv f z).re := rfl

/-- Function-level unfolding of `PaperLib.Complex.tangentialNormDeriv`. -/
lemma tangentialNormDeriv_def (f : ℂ → ℂ) :
    tangentialNormDeriv f = fun z ↦ ((conj (f z) / ‖f z‖) * polarTangentialDeriv f z).re := rfl

/-- The unit-speed angular phase derivative `Im(f_T(z) / f(z))` of `f : ℂ → ℂ` at `z ∈ ℂ`,
measuring `‖z‖⁻¹ ∂_θ Θ` for `f = ρ e^{iΘ}` globally without branch cuts and evaluating to `0`
when `f z = 0` or `z = 0`. -/
@[expose] noncomputable def angularPhaseDeriv (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  (polarTangentialDeriv f z / f z).im

/-- Pointwise evaluation of `PaperLib.Complex.angularPhaseDeriv`. -/
@[grind =] lemma angularPhaseDeriv_apply (f : ℂ → ℂ) (z : ℂ) :
    angularPhaseDeriv f z = (polarTangentialDeriv f z / f z).im := rfl

/-- Function-level unfolding of `PaperLib.Complex.angularPhaseDeriv`. -/
lemma angularPhaseDeriv_def (f : ℂ → ℂ) :
    angularPhaseDeriv f = fun z ↦ (polarTangentialDeriv f z / f z).im := rfl

/-- Radial modulus derivative of the zero map. -/
@[simp, grind =] lemma radialNormDeriv_zero (z : ℂ) : radialNormDeriv 0 z = 0 := by
  simp [radialNormDeriv_apply]

/-- Tangential modulus derivative of the zero map. -/
@[simp, grind =] lemma tangentialNormDeriv_zero (z : ℂ) : tangentialNormDeriv 0 z = 0 := by
  simp [tangentialNormDeriv_apply]

/-- Angular phase derivative of the zero map. -/
@[simp, grind =] lemma angularPhaseDeriv_zero (z : ℂ) : angularPhaseDeriv 0 z = 0 := by
  simp [angularPhaseDeriv_apply]

/-- Vanishing of `radialNormDeriv` at the origin `z = 0`. -/
@[simp, grind =] lemma radialNormDeriv_apply_zero (f : ℂ → ℂ) : radialNormDeriv f 0 = 0 := by
  simp [radialNormDeriv_apply]

/-- Vanishing of `tangentialNormDeriv` at the origin `z = 0`. -/
@[simp, grind =] lemma tangentialNormDeriv_apply_zero (f : ℂ → ℂ) :
    tangentialNormDeriv f 0 = 0 := by simp [tangentialNormDeriv_apply]

/-- Vanishing of `angularPhaseDeriv` at the origin `z = 0`. -/
@[simp, grind =] lemma angularPhaseDeriv_apply_zero (f : ℂ → ℂ) : angularPhaseDeriv f 0 = 0 := by
  simp [angularPhaseDeriv_apply]

/-- Radial modulus derivative of a constant map. -/
@[simp] lemma radialNormDeriv_const (c z : ℂ) : radialNormDeriv (fun _ : ℂ ↦ c) z = 0 := by
  simp [radialNormDeriv_apply]

/-- Tangential modulus derivative of a constant map. -/
@[simp] lemma tangentialNormDeriv_const (c z : ℂ) :
    tangentialNormDeriv (fun _ : ℂ ↦ c) z = 0 := by simp [tangentialNormDeriv_apply]

/-- Angular phase derivative of a constant map. -/
@[simp] lemma angularPhaseDeriv_const (c z : ℂ) : angularPhaseDeriv (fun _ : ℂ ↦ c) z = 0 := by
  simp [angularPhaseDeriv_apply]

/-- At `z ≠ 0`, `radialNormDeriv id z = 1`. -/
@[simp, grind =] lemma radialNormDeriv_id' {z : ℂ} (hz : z ≠ 0) : radialNormDeriv id z = 1 := by
  rw [radialNormDeriv_apply, polarNormalDeriv_id', id_eq,
    show conj z / (‖z‖ : ℂ) = conj (z / ‖z‖) by rw [map_div₀, conj_ofReal],
    conj_mul_unitDir hz, one_re]

/-- At `z ≠ 0`, `radialNormDeriv (fun w ↦ w) z = 1`. -/
@[simp] lemma radialNormDeriv_id {z : ℂ} (hz : z ≠ 0) :
    radialNormDeriv (fun w : ℂ ↦ w) z = 1 := radialNormDeriv_id' hz

/-- Tangential modulus derivative of `id`. -/
@[simp, grind =] lemma tangentialNormDeriv_id' (z : ℂ) : tangentialNormDeriv id z = 0 := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [tangentialNormDeriv_apply, polarTangentialDeriv_id', id_eq,
      conj_div_norm_mul_I_unitDir hz, I_re]

/-- Tangential modulus derivative of `fun w ↦ w`. -/
@[simp] lemma tangentialNormDeriv_id (z : ℂ) : tangentialNormDeriv (fun w : ℂ ↦ w) z = 0 :=
  tangentialNormDeriv_id' z

/-- Angular phase derivative of `id`. -/
@[simp, grind =] lemma angularPhaseDeriv_id' (z : ℂ) : angularPhaseDeriv id z = ‖z‖⁻¹ := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [angularPhaseDeriv_apply, polarTangentialDeriv_id', id_eq]
    have hdiv : I * (z / (‖z‖ : ℂ)) / z = I * ((‖z‖⁻¹ : ℝ) : ℂ) := by rw [ofReal_inv]; field_simp
    rw [hdiv, mul_im, I_re, I_im, ofReal_re, ofReal_im]; ring

/-- Angular phase derivative of `fun w ↦ w`. -/
@[simp] lemma angularPhaseDeriv_id (z : ℂ) : angularPhaseDeriv (fun w : ℂ ↦ w) z = ‖z‖⁻¹ :=
  angularPhaseDeriv_id' z

/-- Borel measurability of `radialNormDeriv f` for measurable `f : ℂ → ℂ`. -/
theorem measurable_radialNormDeriv {f : ℂ → ℂ} (hf : Measurable f) :
    Measurable (radialNormDeriv f) := by
  rw [radialNormDeriv_def]
  exact Complex.measurable_re.comp <| (((continuous_star.measurable.comp hf).div
    (Complex.measurable_ofReal.comp hf.norm)).mul (measurable_polarNormalDeriv f))

/-- Borel measurability of `tangentialNormDeriv f` for measurable `f : ℂ → ℂ`. -/
theorem measurable_tangentialNormDeriv {f : ℂ → ℂ} (hf : Measurable f) :
    Measurable (tangentialNormDeriv f) := by
  rw [tangentialNormDeriv_def]
  exact Complex.measurable_re.comp <| (((continuous_star.measurable.comp hf).div
    (Complex.measurable_ofReal.comp hf.norm)).mul (measurable_polarTangentialDeriv f))

/-- Borel measurability of `angularPhaseDeriv f` for measurable `f : ℂ → ℂ`. -/
theorem measurable_angularPhaseDeriv {f : ℂ → ℂ} (hf : Measurable f) :
    Measurable (angularPhaseDeriv f) := by
  rw [angularPhaseDeriv_def]
  exact Complex.measurable_im.comp ((measurable_polarTangentialDeriv f).div hf)

/-- Unconditional radial Kato–diamagnetic bound `||f|_N(z)| ≤ ‖f_N(z)‖`. -/
theorem abs_radialNormDeriv_le_norm_polarNormalDeriv (f : ℂ → ℂ) (z : ℂ) :
    |radialNormDeriv f z| ≤ ‖polarNormalDeriv f z‖ := by
  by_cases hfz : f z = 0
  · simp [radialNormDeriv_apply, hfz]
  · rw [radialNormDeriv_apply]
    exact (abs_re_le_norm _).trans_eq (by rw [norm_mul, conj_unitDir_norm hfz, one_mul])

/-- One-sided radial norm derivative bound `|f|_N(z) ≤ ‖f_N(z)‖`. -/
theorem radialNormDeriv_le_norm_polarNormalDeriv (f : ℂ → ℂ) (z : ℂ) :
    radialNormDeriv f z ≤ ‖polarNormalDeriv f z‖ :=
  (le_abs_self _).trans (abs_radialNormDeriv_le_norm_polarNormalDeriv f z)

/-- Unconditional tangential Kato–diamagnetic bound `||f|_T(z)| ≤ ‖f_T(z)‖`. -/
theorem abs_tangentialNormDeriv_le_norm_polarTangentialDeriv (f : ℂ → ℂ) (z : ℂ) :
    |tangentialNormDeriv f z| ≤ ‖polarTangentialDeriv f z‖ := by
  by_cases hfz : f z = 0
  · simp [tangentialNormDeriv_apply, hfz]
  · rw [tangentialNormDeriv_apply]
    exact (abs_re_le_norm _).trans_eq (by rw [norm_mul, conj_unitDir_norm hfz, one_mul])

private lemma im_conj_div_norm_mul_eq {w v : ℂ} (hw : w ≠ 0) :
    ((conj w / ‖w‖) * v).im = ‖w‖ * (v / w).im := by
  have hnw : (‖w‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
  have halg : (conj w / (‖w‖ : ℂ)) * v = (‖w‖ : ℂ) * (v / w) := by
    have hwc : w * conj w = (‖w‖ : ℂ) ^ 2 := by rw [mul_conj, normSq_eq_norm_sq, ofReal_pow]
    apply mul_right_cancel₀ hw
    calc ((conj w / (‖w‖ : ℂ)) * v) * w
        = (v / (‖w‖ : ℂ)) * (w * conj w) := by ring
      _ = (v / (‖w‖ : ℂ)) * (‖w‖ : ℂ) ^ 2 := by rw [hwc]
      _ = (‖w‖ : ℂ) * v := by field_simp [hnw]
      _ = ((‖w‖ : ℂ) * (v / w)) * w := by field_simp [hw]
  rw [halg, im_ofReal_mul]

/-- Orthogonal decomposition of `‖polarNormalDeriv f z‖^2` when `f z ≠ 0`. -/
theorem norm_sq_polarNormalDeriv_eq_of_ne_zero {f : ℂ → ℂ} {z : ℂ} (hfz : f z ≠ 0) :
    ‖polarNormalDeriv f z‖ ^ 2 =
      radialNormDeriv f z ^ 2 + ‖f z‖ ^ 2 * (polarNormalDeriv f z / f z).im ^ 2 := by
  have hnorm : ‖(conj (f z) / ‖f z‖) * polarNormalDeriv f z‖ = ‖polarNormalDeriv f z‖ := by
    rw [norm_mul, conj_unitDir_norm hfz, one_mul]
  rw [← hnorm, norm_sq_eq_re_sq_add_im_sq, ← radialNormDeriv_apply,
    im_conj_div_norm_mul_eq hfz]; ring

/-- Equality characterization `||f|_N(z)| = ‖f_N(z)‖ ↔ f_N(z) = |f|_N(z) * (f(z) / ‖f(z)‖)`
when `f z ≠ 0`. -/
theorem abs_radialNormDeriv_eq_norm_polarNormalDeriv_iff {f : ℂ → ℂ} {z : ℂ} (hfz : f z ≠ 0) :
    |radialNormDeriv f z| = ‖polarNormalDeriv f z‖ ↔
      polarNormalDeriv f z = (radialNormDeriv f z : ℂ) * (f z / ‖f z‖) := by
  set w := (conj (f z) / ‖f z‖) * polarNormalDeriv f z
  have hw_norm : ‖w‖ = ‖polarNormalDeriv f z‖ := by rw [norm_mul, conj_unitDir_norm hfz, one_mul]
  constructor
  · intro heq
    have him0 : w.im = 0 := by
      have hsq : w.re ^ 2 + w.im ^ 2 = ‖polarNormalDeriv f z‖ ^ 2 := by
        rw [← norm_sq_eq_re_sq_add_im_sq, hw_norm]
      have hre2 : w.re ^ 2 = ‖polarNormalDeriv f z‖ ^ 2 := by
        rw [← sq_abs w.re, ← radialNormDeriv_apply, heq]
      nlinarith [sq_nonneg w.im]
    have hw_eq : w = (radialNormDeriv f z : ℂ) :=
      Complex.ext (by simp [radialNormDeriv_apply, w]) (by simp [him0])
    calc polarNormalDeriv f z
        = ((f z / ‖f z‖) * conj (f z / ‖f z‖)) * polarNormalDeriv f z := by
            rw [unitDir_mul_conj hfz, one_mul]
      _ = (f z / ‖f z‖) * w := by rw [map_div₀, conj_ofReal]; ring
      _ = (radialNormDeriv f z : ℂ) * (f z / ‖f z‖) := by rw [hw_eq, mul_comm]
  · intro hfn
    rw [hfn, norm_mul, unitDir_norm hfz, mul_one, norm_real, Real.norm_eq_abs]

/-- Equality characterization `|f|_N(z) = ‖f_N(z)‖ ↔ f_N(z) = ‖f_N(z)‖ * (f(z) / ‖f(z)‖)`
when `f z ≠ 0`. -/
theorem radialNormDeriv_eq_norm_polarNormalDeriv_iff {f : ℂ → ℂ} {z : ℂ} (hfz : f z ≠ 0) :
    radialNormDeriv f z = ‖polarNormalDeriv f z‖ ↔
      polarNormalDeriv f z = (‖polarNormalDeriv f z‖ : ℂ) * (f z / ‖f z‖) := by
  constructor
  · intro heq
    have habs : |radialNormDeriv f z| = ‖polarNormalDeriv f z‖ := by rw [heq, abs_norm]
    have hfn := (abs_radialNormDeriv_eq_norm_polarNormalDeriv_iff hfz).mp habs
    rwa [heq] at hfn
  · intro hfn
    rw [radialNormDeriv_apply]; nth_rw 1 [hfn]
    have hmul : (conj (f z) / (‖f z‖ : ℂ)) * ((‖polarNormalDeriv f z‖ : ℂ) * (f z / ‖f z‖)) =
        (‖polarNormalDeriv f z‖ : ℂ) := by
      calc (conj (f z) / (‖f z‖ : ℂ)) * ((‖polarNormalDeriv f z‖ : ℂ) * (f z / ‖f z‖))
          = (‖polarNormalDeriv f z‖ : ℂ) * (conj (f z / ‖f z‖) * (f z / ‖f z‖)) := by
              rw [map_div₀, conj_ofReal]; ring
        _ = (‖polarNormalDeriv f z‖ : ℂ) := by rw [conj_mul_unitDir hfz, mul_one]
    rw [hmul, ofReal_re]

/-- Orthogonal decomposition of `‖polarTangentialDeriv f z‖^2` when `f z ≠ 0`:
`‖f_T(z)‖^2 = |f|_T(z)^2 + ‖f(z)‖^2 * angularPhaseDeriv f z ^ 2`. -/
theorem norm_sq_polarTangentialDeriv_eq_of_ne_zero {f : ℂ → ℂ} {z : ℂ} (hfz : f z ≠ 0) :
    ‖polarTangentialDeriv f z‖ ^ 2 =
      tangentialNormDeriv f z ^ 2 + ‖f z‖ ^ 2 * angularPhaseDeriv f z ^ 2 := by
  have hnorm :
      ‖(conj (f z) / ‖f z‖) * polarTangentialDeriv f z‖ = ‖polarTangentialDeriv f z‖ := by
    rw [norm_mul, conj_unitDir_norm hfz, one_mul]
  rw [← hnorm, norm_sq_eq_re_sq_add_im_sq, ← tangentialNormDeriv_apply,
    im_conj_div_norm_mul_eq hfz, ← angularPhaseDeriv_apply]; ring

/-- Unconditional angular phase bound `‖f z‖ * |angularPhaseDeriv f z| ≤ ‖f_T(z)‖`. -/
theorem norm_mul_abs_angularPhaseDeriv_le (f : ℂ → ℂ) (z : ℂ) :
    ‖f z‖ * |angularPhaseDeriv f z| ≤ ‖polarTangentialDeriv f z‖ := by
  by_cases hfz : f z = 0
  · simp [hfz]
  · refine (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (abs_nonneg _)) (norm_nonneg _)).mp ?_
    rw [mul_pow, sq_abs, norm_sq_polarTangentialDeriv_eq_of_ne_zero hfz]
    linarith [sq_nonneg (tangentialNormDeriv f z)]

/-- Equality characterization `‖f z‖ * angularPhaseDeriv f z = ‖f_T(z)‖` when `f z ≠ 0`. -/
theorem norm_mul_angularPhaseDeriv_eq_iff {f : ℂ → ℂ} {z : ℂ} (hfz : f z ≠ 0) :
    ‖f z‖ * angularPhaseDeriv f z = ‖polarTangentialDeriv f z‖ ↔
      tangentialNormDeriv f z = 0 ∧ 0 ≤ angularPhaseDeriv f z := by
  have hn : 0 < ‖f z‖ := norm_pos_iff.mpr hfz
  constructor
  · intro heq
    have hnn : 0 ≤ angularPhaseDeriv f z :=
      nonneg_of_mul_nonneg_right ((norm_nonneg _).trans_eq heq.symm) hn
    have hsq := norm_sq_polarTangentialDeriv_eq_of_ne_zero hfz
    have hprod_sq : ‖f z‖ ^ 2 * angularPhaseDeriv f z ^ 2 = ‖polarTangentialDeriv f z‖ ^ 2 := by
      rw [← mul_pow, heq]
    exact ⟨by nlinarith [sq_nonneg (tangentialNormDeriv f z)], hnn⟩
  · rintro ⟨ht0, hnn⟩
    have hsq := norm_sq_polarTangentialDeriv_eq_of_ne_zero hfz
    rw [ht0, zero_pow two_ne_zero, zero_add, ← mul_pow] at hsq
    exact (sq_eq_sq₀ (mul_nonneg hn.le hnn) (norm_nonneg _)).mp hsq.symm

/-- Radial directional derivative of the modulus `s ↦ ‖f(s * exp(θ * I))‖` at `t > 0` when
`f(t * exp(θ * I)) ≠ 0`. -/
theorem hasDerivAt_norm_comp_ofReal_mul_exp {f : ℂ → ℂ} {t θ : ℝ} (ht : 0 < t)
    (hf : DifferentiableAt ℝ f ((t : ℂ) * exp ((θ : ℂ) * I)))
    (hfz : f ((t : ℂ) * exp ((θ : ℂ) * I)) ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ ‖f ((s : ℂ) * exp ((θ : ℂ) * I))‖)
      (radialNormDeriv f ((t : ℂ) * exp ((θ : ℂ) * I))) t := by
  have hd := (hasFDerivAt_complex_norm hfz).comp_hasDerivAt t
    (hasDerivAt_comp_ofReal_mul_exp ht hf)
  rwa [normFDeriv_apply, ← radialNormDeriv_apply] at hd

/-- Angular directional derivative of the modulus `φ ↦ ‖f(t * exp(φ * I))‖` at `θ` for `t > 0`
when `f(t * exp(θ * I)) ≠ 0`. -/
theorem hasDerivAt_norm_comp_mul_exp_ofReal {f : ℂ → ℂ} {t θ : ℝ} (ht : 0 < t)
    (hf : DifferentiableAt ℝ f ((t : ℂ) * exp ((θ : ℂ) * I)))
    (hfz : f ((t : ℂ) * exp ((θ : ℂ) * I)) ≠ 0) :
    HasDerivAt (fun φ : ℝ ↦ ‖f ((t : ℂ) * exp ((φ : ℂ) * I))‖)
      (t * tangentialNormDeriv f ((t : ℂ) * exp ((θ : ℂ) * I))) θ := by
  have hd := (hasFDerivAt_complex_norm hfz).comp_hasDerivAt θ
    (hasDerivAt_comp_mul_exp_ofReal ht hf)
  rwa [normFDeriv_apply, mul_left_comm, re_ofReal_mul, ← tangentialNormDeriv_apply] at hd

private lemma hasFDerivAt_unitDir {w₀ : ℂ} (hw₀ : w₀ ≠ 0) :
    HasFDerivAt (fun w : ℂ ↦ w / ‖w‖)
      (‖w₀‖⁻¹ • ContinuousLinearMap.id ℝ ℂ +
        ((-(‖w₀‖ ^ 2)⁻¹) • (‖w₀‖⁻¹ • (w₀.re • reCLM + w₀.im • imCLM))).smulRight w₀) w₀ := by
  have hnw : ‖w₀‖ ≠ 0 := norm_ne_zero_iff.mpr hw₀
  have hninv := (hasDerivAt_inv hnw).comp_hasFDerivAt w₀ (hasFDerivAt_complex_norm hw₀)
  have hsmul : HasFDerivAt (fun w : ℂ ↦ ‖w‖⁻¹ • w)
      (‖w₀‖⁻¹ • ContinuousLinearMap.id ℝ ℂ +
        ((-(‖w₀‖ ^ 2)⁻¹) • (‖w₀‖⁻¹ • (w₀.re • reCLM + w₀.im • imCLM))).smulRight w₀) w₀ :=
    hninv.smul (hasFDerivAt_id w₀)
  have hfn : (fun w : ℂ ↦ ‖w‖⁻¹ • w) = fun w : ℂ ↦ w / ‖w‖ := by
    ext w; simp [Complex.real_smul, inv_mul_eq_div]
  rwa [hfn] at hsmul

private lemma unitDir_fderiv_apply {w₀ : ℂ} (hw₀ : w₀ ≠ 0) (v : ℂ) :
    (‖w₀‖⁻¹ • ContinuousLinearMap.id ℝ ℂ +
      ((-(‖w₀‖ ^ 2)⁻¹) • (‖w₀‖⁻¹ • (w₀.re • reCLM + w₀.im • imCLM))).smulRight w₀) v =
      I * ((v / w₀).im : ℂ) * (w₀ / ‖w₀‖) := by
  have hr : ‖w₀‖ ≠ 0 := norm_ne_zero_iff.mpr hw₀
  have hns : normSq w₀ = ‖w₀‖ ^ 2 := normSq_eq_norm_sq w₀
  have hr2 : w₀.re ^ 2 + w₀.im ^ 2 = ‖w₀‖ ^ 2 := (norm_sq_eq_re_sq_add_im_sq w₀).symm
  rw [mul_assoc]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, reCLM_apply, imCLM_apply, smul_eq_mul, Complex.real_smul,
    div_im, hns]
  apply Complex.ext
  · simp only [add_re, mul_re, mul_im, div_ofReal_re, div_ofReal_im, ofReal_re, ofReal_im, I_re,
      I_im, zero_mul, one_mul, zero_sub]
    field_simp [hr]; rw [← hr2]; ring
  · simp only [add_im, mul_re, mul_im, div_ofReal_re, div_ofReal_im, ofReal_re, ofReal_im, I_re,
      I_im, zero_mul, one_mul, zero_add]
    field_simp [hr]; rw [← hr2]; ring

/-- Radial directional derivative of the unit phase `s ↦ f(s * exp(θ * I)) / ‖f(s * exp(θ * I))‖`
at `t > 0` when `f(t * exp(θ * I)) ≠ 0`. -/
theorem hasDerivAt_unitDir_comp_ofReal_mul_exp {f : ℂ → ℂ} {t θ : ℝ} (ht : 0 < t)
    (hf : DifferentiableAt ℝ f ((t : ℂ) * exp ((θ : ℂ) * I)))
    (hfz : f ((t : ℂ) * exp ((θ : ℂ) * I)) ≠ 0) :
    HasDerivAt
      (fun s : ℝ ↦ f ((s : ℂ) * exp ((θ : ℂ) * I)) / ‖f ((s : ℂ) * exp ((θ : ℂ) * I))‖)
      (I * ((polarNormalDeriv f ((t : ℂ) * exp ((θ : ℂ) * I)) /
          f ((t : ℂ) * exp ((θ : ℂ) * I))).im : ℂ) *
        (f ((t : ℂ) * exp ((θ : ℂ) * I)) / ‖f ((t : ℂ) * exp ((θ : ℂ) * I))‖)) t := by
  have hd := (hasFDerivAt_unitDir hfz).comp_hasDerivAt t (hasDerivAt_comp_ofReal_mul_exp ht hf)
  rwa [unitDir_fderiv_apply hfz] at hd

/-- Angular directional derivative of the unit phase `φ ↦ f(t * exp(φ * I)) / ‖f(t * exp(φ * I))‖`
at `θ` for `t > 0` when `f(t * exp(θ * I)) ≠ 0`. -/
theorem hasDerivAt_unitDir_comp_mul_exp_ofReal {f : ℂ → ℂ} {t θ : ℝ} (ht : 0 < t)
    (hf : DifferentiableAt ℝ f ((t : ℂ) * exp ((θ : ℂ) * I)))
    (hfz : f ((t : ℂ) * exp ((θ : ℂ) * I)) ≠ 0) :
    HasDerivAt
      (fun φ : ℝ ↦ f ((t : ℂ) * exp ((φ : ℂ) * I)) / ‖f ((t : ℂ) * exp ((φ : ℂ) * I))‖)
      (I * ((t * angularPhaseDeriv f ((t : ℂ) * exp ((θ : ℂ) * I)) : ℝ) : ℂ) *
        (f ((t : ℂ) * exp ((θ : ℂ) * I)) / ‖f ((t : ℂ) * exp ((θ : ℂ) * I))‖)) θ := by
  have hd := (hasFDerivAt_unitDir hfz).comp_hasDerivAt θ (hasDerivAt_comp_mul_exp_ofReal ht hf)
  rw [unitDir_fderiv_apply hfz, mul_div_assoc, im_ofReal_mul, ← angularPhaseDeriv_apply] at hd
  exact hd

/-- Co-rotating unit phase derivative along a circle, vanishing when
`t * angularPhaseDeriv f z = 1`. -/
theorem hasDerivAt_unitDir_mul_exp_neg {f : ℂ → ℂ} {t θ : ℝ} (ht : 0 < t)
    (hf : DifferentiableAt ℝ f ((t : ℂ) * exp ((θ : ℂ) * I)))
    (hfz : f ((t : ℂ) * exp ((θ : ℂ) * I)) ≠ 0) :
    HasDerivAt
      (fun φ : ℝ ↦
        (f ((t : ℂ) * exp ((φ : ℂ) * I)) / ‖f ((t : ℂ) * exp ((φ : ℂ) * I))‖) *
          exp (-(φ : ℂ) * I))
      (I * ((t * angularPhaseDeriv f ((t : ℂ) * exp ((θ : ℂ) * I)) - 1 : ℝ) : ℂ) *
        (f ((t : ℂ) * exp ((θ : ℂ) * I)) / ‖f ((t : ℂ) * exp ((θ : ℂ) * I))‖) *
          exp (-(θ : ℂ) * I)) θ := by
  have hu := hasDerivAt_unitDir_comp_mul_exp_ofReal ht hf hfz
  have hlin : HasDerivAt (fun φ : ℝ ↦ -(φ : ℂ) * I) (-I) θ := by
    simpa [Complex.real_smul, neg_mul, one_mul] using (hasDerivAt_id θ).neg.smul_const I
  convert hu.mul hlin.cexp using 1; push_cast; ring

end BranchCutFreeNormAndPhase

/-! ### 4. Branch-cut-free polar gradients and local-inverse duality -/

section PolarGradientsAndDuality

/-- The squared Euclidean gradient norm `|∇|f||(z)^2` of the modulus of `f : ℂ → ℂ` at `z ∈ ℂ`,
defined globally without branch cuts as
`Re((conj(f z) / ‖f z‖) * Df(z)(1))^2 + Re((conj(f z) / ‖f z‖) * Df(z)(i))^2`. -/
@[expose] noncomputable def normGradNormSq (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  ((conj (f z) / ‖f z‖) * fderiv ℝ f z 1).re ^ 2 +
    ((conj (f z) / ‖f z‖) * fderiv ℝ f z I).re ^ 2

/-- Pointwise evaluation of `PaperLib.Complex.normGradNormSq`. -/
@[grind =] lemma normGradNormSq_apply (f : ℂ → ℂ) (z : ℂ) :
    normGradNormSq f z =
      ((conj (f z) / ‖f z‖) * fderiv ℝ f z 1).re ^ 2 +
        ((conj (f z) / ‖f z‖) * fderiv ℝ f z I).re ^ 2 := rfl

/-- Function-level unfolding of `PaperLib.Complex.normGradNormSq`. -/
lemma normGradNormSq_def (f : ℂ → ℂ) :
    normGradNormSq f = fun z ↦
      ((conj (f z) / ‖f z‖) * fderiv ℝ f z 1).re ^ 2 +
        ((conj (f z) / ‖f z‖) * fderiv ℝ f z I).re ^ 2 := rfl

/-- The target-weighted squared angular phase gradient `‖f z‖^2 |∇Θ|(z)^2` of `f : ℂ → ℂ` at
`z ∈ ℂ`, defined globally without branch cuts as
`Im((conj(f z) / ‖f z‖) * Df(z)(1))^2 + Im((conj(f z) / ‖f z‖) * Df(z)(i))^2`. -/
@[expose] noncomputable def targetAngularGradSq (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  ((conj (f z) / ‖f z‖) * fderiv ℝ f z 1).im ^ 2 +
    ((conj (f z) / ‖f z‖) * fderiv ℝ f z I).im ^ 2

/-- Pointwise evaluation of `PaperLib.Complex.targetAngularGradSq`. -/
@[grind =] lemma targetAngularGradSq_apply (f : ℂ → ℂ) (z : ℂ) :
    targetAngularGradSq f z =
      ((conj (f z) / ‖f z‖) * fderiv ℝ f z 1).im ^ 2 +
        ((conj (f z) / ‖f z‖) * fderiv ℝ f z I).im ^ 2 := rfl

/-- Function-level unfolding of `PaperLib.Complex.targetAngularGradSq`. -/
lemma targetAngularGradSq_def (f : ℂ → ℂ) :
    targetAngularGradSq f = fun z ↦
      ((conj (f z) / ‖f z‖) * fderiv ℝ f z 1).im ^ 2 +
        ((conj (f z) / ‖f z‖) * fderiv ℝ f z I).im ^ 2 := rfl

/-- Squared modulus gradient of the zero map. -/
@[simp, grind =] lemma normGradNormSq_zero (z : ℂ) : normGradNormSq 0 z = 0 := by
  simp [normGradNormSq_apply]

/-- Target angular phase gradient of the zero map. -/
@[simp, grind =] lemma targetAngularGradSq_zero (z : ℂ) : targetAngularGradSq 0 z = 0 := by
  simp [targetAngularGradSq_apply]

/-- Squared modulus gradient of a constant map. -/
@[simp] lemma normGradNormSq_const (c z : ℂ) : normGradNormSq (fun _ : ℂ ↦ c) z = 0 := by
  simp [normGradNormSq_apply]

/-- Target angular phase gradient of a constant map. -/
@[simp] lemma targetAngularGradSq_const (c z : ℂ) :
    targetAngularGradSq (fun _ : ℂ ↦ c) z = 0 := by simp [targetAngularGradSq_apply]

/-- Nonnegativity of `normGradNormSq f z`. -/
theorem normGradNormSq_nonneg (f : ℂ → ℂ) (z : ℂ) : 0 ≤ normGradNormSq f z :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Nonnegativity of `targetAngularGradSq f z`. -/
theorem targetAngularGradSq_nonneg (f : ℂ → ℂ) (z : ℂ) : 0 ≤ targetAngularGradSq f z :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Borel measurability of `normGradNormSq f` for measurable `f : ℂ → ℂ`. -/
theorem measurable_normGradNormSq {f : ℂ → ℂ} (hf : Measurable f) :
    Measurable (normGradNormSq f) := by
  have hu : Measurable fun z : ℂ ↦ conj (f z) / (‖f z‖ : ℂ) :=
    (continuous_star.measurable.comp hf).div (Complex.measurable_ofReal.comp hf.norm)
  rw [normGradNormSq_def]
  exact ((Complex.measurable_re.comp (hu.mul (measurable_fderiv_apply_const ℝ f 1))).pow_const
    2).add ((Complex.measurable_re.comp (hu.mul (measurable_fderiv_apply_const ℝ f I))).pow_const 2)

/-- Borel measurability of `targetAngularGradSq f` for measurable `f : ℂ → ℂ`. -/
theorem measurable_targetAngularGradSq {f : ℂ → ℂ} (hf : Measurable f) :
    Measurable (targetAngularGradSq f) := by
  have hu : Measurable fun z : ℂ ↦ conj (f z) / (‖f z‖ : ℂ) :=
    (continuous_star.measurable.comp hf).div (Complex.measurable_ofReal.comp hf.norm)
  rw [targetAngularGradSq_def]
  exact ((Complex.measurable_im.comp (hu.mul (measurable_fderiv_apply_const ℝ f 1))).pow_const
    2).add ((Complex.measurable_im.comp (hu.mul (measurable_fderiv_apply_const ℝ f I))).pow_const 2)

/-- Orthogonal polar-gradient decomposition of the Hilbert–Schmidt norm when `f z ≠ 0`:
`normGradNormSq f z + targetAngularGradSq f z = ‖Df(z)(1)‖^2 + ‖Df(z)(i)‖^2`. -/
theorem normGradNormSq_add_targetAngularGradSq {f : ℂ → ℂ} {z : ℂ} (hfz : f z ≠ 0) :
    normGradNormSq f z + targetAngularGradSq f z =
      ‖fderiv ℝ f z 1‖ ^ 2 + ‖fderiv ℝ f z I‖ ^ 2 := by
  have h1 : ‖(conj (f z) / ‖f z‖) * fderiv ℝ f z 1‖ = ‖fderiv ℝ f z 1‖ := by
    rw [norm_mul, conj_unitDir_norm hfz, one_mul]
  have hI : ‖(conj (f z) / ‖f z‖) * fderiv ℝ f z I‖ = ‖fderiv ℝ f z I‖ := by
    rw [norm_mul, conj_unitDir_norm hfz, one_mul]
  rw [← h1, ← hI, norm_sq_eq_re_sq_add_im_sq, norm_sq_eq_re_sq_add_im_sq,
    normGradNormSq_apply, targetAngularGradSq_apply]; ring

/-- Polar-frame expansion
`normGradNormSq f z = radialNormDeriv f z ^ 2 + tangentialNormDeriv f z ^ 2` at `z ≠ 0`. -/
theorem normGradNormSq_eq_polar (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    normGradNormSq f z = radialNormDeriv f z ^ 2 + tangentialNormDeriv f z ^ 2 := by
  set c := conj (f z) / (‖f z‖ : ℂ)
  set u := z / (‖z‖ : ℂ)
  have hu2 : u.re ^ 2 + u.im ^ 2 = 1 := by
    rw [← norm_sq_eq_re_sq_add_im_sq, unitDir_norm hz, one_pow]
  have hL : ∀ v : ℂ, fderiv ℝ f z v = v.re • fderiv ℝ f z 1 + v.im • fderiv ℝ f z I := fun v ↦ by
    conv_lhs => rw [← re_add_im v]
    have hv : (v.re : ℂ) + (v.im : ℂ) * I = v.re • (1 : ℂ) + v.im • I := by
      simp [Complex.real_smul]
    rw [hv, map_add, map_smul, map_smul]
  have hre : ∀ v : ℂ, (c * fderiv ℝ f z v).re =
      v.re * (c * fderiv ℝ f z 1).re + v.im * (c * fderiv ℝ f z I).re := fun v ↦ by
    rw [hL v, Complex.real_smul, Complex.real_smul,
      show c * ((v.re : ℂ) * fderiv ℝ f z 1 + (v.im : ℂ) * fderiv ℝ f z I) =
        (v.re : ℂ) * (c * fderiv ℝ f z 1) + (v.im : ℂ) * (c * fderiv ℝ f z I) by ring,
      add_re, re_ofReal_mul, re_ofReal_mul]
  rw [normGradNormSq_apply, radialNormDeriv_apply, tangentialNormDeriv_apply,
    polarNormalDeriv_apply, polarTangentialDeriv_apply, hre u, hre (I * u)]
  have hIu_re : (I * u).re = -u.im := by simp
  have hIu_im : (I * u).im = u.re := by simp
  rw [hIu_re, hIu_im]
  change (c * fderiv ℝ f z 1).re ^ 2 + (c * fderiv ℝ f z I).re ^ 2 = _
  rw [← one_mul ((c * fderiv ℝ f z 1).re ^ 2 + (c * fderiv ℝ f z I).re ^ 2), ← hu2]; ring

private lemma conj_div_norm_mul_fderiv_of_eventuallyEq_polar {f : ℂ → ℂ} {ρ Θ : ℂ → ℝ} {z : ℂ}
    (hfg : f =ᶠ[𝓝 z] fun w ↦ (ρ w : ℂ) * exp ((Θ w : ℂ) * I))
    (hρpos : 0 < ρ z) (hρ : DifferentiableAt ℝ ρ z) (hΘ : DifferentiableAt ℝ Θ z) (v : ℂ) :
    (conj (f z) / ‖f z‖) * fderiv ℝ f z v =
      (fderiv ℝ ρ z v : ℂ) + I * ((ρ z * fderiv ℝ Θ z v : ℝ) : ℂ) := by
  have hfz_eq : f z = (ρ z : ℂ) * exp ((Θ z : ℂ) * I) := hfg.eq_of_nhds
  have hunit : conj (f z) / (‖f z‖ : ℂ) = exp (-(Θ z : ℂ) * I) := by
    rw [hfz_eq, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hρpos, norm_exp_ofReal_mul_I,
      mul_one, map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg, ← neg_mul,
      mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr hρpos.ne')]
  have hf_diff : DifferentiableAt ℝ f z := by
    have hρC : DifferentiableAt ℝ (fun w : ℂ ↦ (ρ w : ℂ)) z := by
      simpa [Complex.real_smul] using hρ.smul_const (1 : ℂ)
    have hΘI : DifferentiableAt ℝ (fun w : ℂ ↦ (Θ w : ℂ) * I) z := by
      simpa [Complex.real_smul] using hΘ.smul_const I
    exact (hρC.mul hΘI.cexp).congr_of_eventuallyEq hfg
  set γ : ℝ → ℂ := fun s ↦ z + s • v
  have hγ : HasDerivAt γ v 0 := by
    simpa [γ, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hγ0 : γ 0 = z := by simp [γ]
  have hdf : HasDerivAt (f ∘ γ) (fderiv ℝ f z v) 0 := by
    have h1 := (hγ0.symm ▸ hf_diff.hasFDerivAt).comp_hasDerivAt 0 hγ; rwa [hγ0] at h1
  have hρs : HasDerivAt (fun s : ℝ ↦ (ρ (γ s) : ℂ)) (fderiv ℝ ρ z v : ℂ) 0 := by
    have hd : HasDerivAt (ρ ∘ γ) (fderiv ℝ ρ z v) 0 := by
      have h1 := (hγ0.symm ▸ hρ.hasFDerivAt).comp_hasDerivAt 0 hγ; rwa [hγ0] at h1
    simpa [Function.comp_def, Complex.real_smul] using hd.smul_const (1 : ℂ)
  have hΘs : HasDerivAt (fun s : ℝ ↦ (Θ (γ s) : ℂ) * I) ((fderiv ℝ Θ z v : ℂ) * I) 0 := by
    have hd : HasDerivAt (Θ ∘ γ) (fderiv ℝ Θ z v) 0 := by
      have h1 := (hγ0.symm ▸ hΘ.hasFDerivAt).comp_hasDerivAt 0 hγ; rwa [hγ0] at h1
    simpa [Function.comp_def, Complex.real_smul] using hd.smul_const I
  have hexps : HasDerivAt (fun s : ℝ ↦ exp ((Θ (γ s) : ℂ) * I))
      (exp ((Θ z : ℂ) * I) * ((fderiv ℝ Θ z v : ℂ) * I)) 0 := by
    have he := hΘs.cexp; rwa [hγ0] at he
  have hfg_γ : (f ∘ γ) =ᶠ[𝓝 0] fun s : ℝ ↦ (ρ (γ s) : ℂ) * exp ((Θ (γ s) : ℂ) * I) :=
    hγ.continuousAt.eventually (by rwa [hγ0] : ∀ᶠ w in 𝓝 (γ 0), f w = (ρ w : ℂ) * exp (Θ w * I))
  have hfv : fderiv ℝ f z v =
      (fderiv ℝ ρ z v : ℂ) * exp ((Θ z : ℂ) * I) +
        (ρ z : ℂ) * (exp ((Θ z : ℂ) * I) * ((fderiv ℝ Θ z v : ℂ) * I)) := by
    have hprod : HasDerivAt (fun s : ℝ ↦ (ρ (γ s) : ℂ) * exp ((Θ (γ s) : ℂ) * I))
        ((fderiv ℝ ρ z v : ℂ) * exp ((Θ z : ℂ) * I) +
          (ρ z : ℂ) * (exp ((Θ z : ℂ) * I) * ((fderiv ℝ Θ z v : ℂ) * I))) 0 := by
      have hm := hρs.mul hexps; rwa [hγ0] at hm
    exact hdf.unique (hprod.congr_of_eventuallyEq hfg_γ)
  rw [hunit, hfv, ofReal_mul]
  calc exp (-(Θ z : ℂ) * I) *
        ((fderiv ℝ ρ z v : ℂ) * exp ((Θ z : ℂ) * I) +
          (ρ z : ℂ) * (exp ((Θ z : ℂ) * I) * ((fderiv ℝ Θ z v : ℂ) * I)))
      = (exp (-(Θ z : ℂ) * I) * exp ((Θ z : ℂ) * I)) *
          ((fderiv ℝ ρ z v : ℂ) + I * ((ρ z : ℂ) * (fderiv ℝ Θ z v : ℂ))) := by ring
    _ = (fderiv ℝ ρ z v : ℂ) + I * ((ρ z : ℂ) * (fderiv ℝ Θ z v : ℂ)) := by
        rw [← exp_add, neg_mul, neg_add_cancel, exp_zero, one_mul]

/-- Local polar representation bridge for `normGradNormSq`: if `f = ρ e^{iΘ}` near `z` with
`0 < ρ z`, then `normGradNormSq f z = (∂_x ρ(z))^2 + (∂_y ρ(z))^2`. -/
theorem normGradNormSq_of_eventuallyEq_polar {f : ℂ → ℂ} {ρ Θ : ℂ → ℝ} {z : ℂ}
    (hfg : f =ᶠ[𝓝 z] fun w ↦ (ρ w : ℂ) * exp ((Θ w : ℂ) * I))
    (hρpos : 0 < ρ z) (hρ : DifferentiableAt ℝ ρ z) (hΘ : DifferentiableAt ℝ Θ z) :
    normGradNormSq f z = (fderiv ℝ ρ z 1) ^ 2 + (fderiv ℝ ρ z I) ^ 2 := by
  rw [normGradNormSq_apply, conj_div_norm_mul_fderiv_of_eventuallyEq_polar hfg hρpos hρ hΘ 1,
    conj_div_norm_mul_fderiv_of_eventuallyEq_polar hfg hρpos hρ hΘ I]; simp

/-- Local polar representation bridge for `targetAngularGradSq`: if `f = ρ e^{iΘ}` near `z` with
`0 < ρ z`, then `targetAngularGradSq f z = ρ(z)^2 * ((∂_x Θ(z))^2 + (∂_y Θ(z))^2)`. -/
theorem targetAngularGradSq_of_eventuallyEq_polar {f : ℂ → ℂ} {ρ Θ : ℂ → ℝ} {z : ℂ}
    (hfg : f =ᶠ[𝓝 z] fun w ↦ (ρ w : ℂ) * exp ((Θ w : ℂ) * I))
    (hρpos : 0 < ρ z) (hρ : DifferentiableAt ℝ ρ z) (hΘ : DifferentiableAt ℝ Θ z) :
    targetAngularGradSq f z = ρ z ^ 2 * ((fderiv ℝ Θ z 1) ^ 2 + (fderiv ℝ Θ z I) ^ 2) := by
  rw [targetAngularGradSq_apply, conj_div_norm_mul_fderiv_of_eventuallyEq_polar hfg hρpos hρ hΘ 1,
    conj_div_norm_mul_fderiv_of_eventuallyEq_polar hfg hρpos hρ hΘ I]
  simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, one_mul, zero_mul]; ring

/-- Local polar representation bridge for `radialNormDeriv`: if `f = ρ e^{iΘ}` near `z` with
`0 < ρ z`, then `radialNormDeriv f z = Df_ρ(z)(z / ‖z‖)`. -/
theorem radialNormDeriv_of_eventuallyEq_polar {f : ℂ → ℂ} {ρ Θ : ℂ → ℝ} {z : ℂ}
    (hfg : f =ᶠ[𝓝 z] fun w ↦ (ρ w : ℂ) * exp ((Θ w : ℂ) * I))
    (hρpos : 0 < ρ z) (hρ : DifferentiableAt ℝ ρ z) (hΘ : DifferentiableAt ℝ Θ z) :
    radialNormDeriv f z = fderiv ℝ ρ z (z / ‖z‖) := by
  rw [radialNormDeriv_apply, polarNormalDeriv_apply,
    conj_div_norm_mul_fderiv_of_eventuallyEq_polar hfg hρpos hρ hΘ (z / ‖z‖)]; simp

/-- Local polar representation bridge for `tangentialNormDeriv`: if `f = ρ e^{iΘ}` near `z` with
`0 < ρ z`, then `tangentialNormDeriv f z = Df_ρ(z)(i * (z / ‖z‖))`. -/
theorem tangentialNormDeriv_of_eventuallyEq_polar {f : ℂ → ℂ} {ρ Θ : ℂ → ℝ} {z : ℂ}
    (hfg : f =ᶠ[𝓝 z] fun w ↦ (ρ w : ℂ) * exp ((Θ w : ℂ) * I))
    (hρpos : 0 < ρ z) (hρ : DifferentiableAt ℝ ρ z) (hΘ : DifferentiableAt ℝ Θ z) :
    tangentialNormDeriv f z = fderiv ℝ ρ z (I * (z / ‖z‖)) := by
  rw [tangentialNormDeriv_apply, polarTangentialDeriv_apply,
    conj_div_norm_mul_fderiv_of_eventuallyEq_polar hfg hρpos hρ hΘ (I * (z / ‖z‖))]; simp

/-- Local polar representation bridge for `angularPhaseDeriv`: if `f = ρ e^{iΘ}` near `z` with
`0 < ρ z`, then `angularPhaseDeriv f z = Df_Θ(z)(i * (z / ‖z‖))`. -/
theorem angularPhaseDeriv_of_eventuallyEq_polar {f : ℂ → ℂ} {ρ Θ : ℂ → ℝ} {z : ℂ}
    (hfg : f =ᶠ[𝓝 z] fun w ↦ (ρ w : ℂ) * exp ((Θ w : ℂ) * I))
    (hρpos : 0 < ρ z) (hρ : DifferentiableAt ℝ ρ z) (hΘ : DifferentiableAt ℝ Θ z) :
    angularPhaseDeriv f z = fderiv ℝ Θ z (I * (z / ‖z‖)) := by
  have hfz : f z ≠ 0 := by
    rw [hfg.eq_of_nhds]; exact mul_ne_zero (ofReal_ne_zero.mpr hρpos.ne') (exp_ne_zero _)
  have hnorm : ‖f z‖ = ρ z := by
    rw [hfg.eq_of_nhds, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hρpos,
      norm_exp_ofReal_mul_I, mul_one]
  have him := im_conj_div_norm_mul_eq hfz (v := polarTangentialDeriv f z)
  rw [polarTangentialDeriv_apply,
    conj_div_norm_mul_fderiv_of_eventuallyEq_polar hfg hρpos hρ hΘ (I * (z / ‖z‖)),
    hnorm] at him
  simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, one_mul, zero_mul, zero_add] at him
  rw [angularPhaseDeriv_apply, polarTangentialDeriv_apply]
  exact mul_left_cancel₀ hρpos.ne' him.symm

private lemma local_inverse_polar_decomp {f g : ℂ → ℂ} {z : ℂ}
    (hinv : g ∘ f =ᶠ[𝓝 z] id) (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g (f z)) :
    let e := f z / (‖f z‖ : ℂ)
    let P := conj e * planarWirtingerDeriv f z
    let Q := conj e * planarWirtingerDerivBar f z
    complexJacobian f z ≠ 0 ∧
      polarNormalDeriv g (f z) = (conj P - Q) / (complexJacobian f z : ℂ) ∧
      polarTangentialDeriv g (f z) = I * (conj P + Q) / (complexJacobian f z : ℂ) ∧
      (conj (f z) / ‖f z‖) * fderiv ℝ f z 1 = P + Q ∧
      (conj (f z) / ‖f z‖) * fderiv ℝ f z I = I * (P - Q) := by
  dsimp only
  set a := planarWirtingerDeriv f z; set b := planarWirtingerDerivBar f z
  set A := planarWirtingerDeriv g (f z); set B := planarWirtingerDerivBar g (f z)
  have h1 : A * a + B * conj b = 1 := by
    have hc := planarWirtingerDeriv_comp hg hf
    rw [hinv.planarWirtingerDeriv, planarWirtingerDeriv_id'] at hc; exact hc.symm
  have h2 : A * b + B * conj a = 0 := by
    have hc := planarWirtingerDerivBar_comp hg hf
    rw [hinv.planarWirtingerDerivBar, planarWirtingerDerivBar_id'] at hc; exact hc.symm
  have hJc : (complexJacobian f z : ℂ) = a * conj a - b * conj b := by
    rw [complexJacobian_apply, ofReal_sub, mul_conj, mul_conj, normSq_eq_norm_sq,
      normSq_eq_norm_sq]
  have hA : A * (complexJacobian f z : ℂ) = conj a := by
    rw [hJc]
    calc A * (a * conj a - b * conj b)
        = (A * a + B * conj b) * conj a - (A * b + B * conj a) * conj b := by ring
      _ = conj a := by rw [h1, h2]; ring
  have hB : B * (complexJacobian f z : ℂ) = -b := by
    rw [hJc]
    calc B * (a * conj a - b * conj b)
        = (A * b + B * conj a) * a - (A * a + B * conj b) * b := by ring
      _ = -b := by rw [h1, h2]; ring
  have hJ0 : complexJacobian f z ≠ 0 := by
    intro h0; rw [h0, ofReal_zero, mul_zero] at hA hB
    have ha0 : a = 0 := by simpa using congrArg conj hA.symm
    rw [ha0, neg_eq_zero.mp hB.symm] at h1; simp at h1
  have hJc0 : (complexJacobian f z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hJ0
  set e := f z / (‖f z‖ : ℂ); set P := conj e * a; set Q := conj e * b
  have hce : conj (f z) / (‖f z‖ : ℂ) = conj e := by rw [map_div₀, conj_ofReal]
  have hconjP : conj P = conj a * e := by simp [P, mul_comm]
  refine ⟨hJ0, ?_, ?_, ?_, ?_⟩
  · rw [polarNormalDeriv_eq_wirtinger]
    change A * e + B * conj e = _
    rw [eq_div_of_mul_eq hJc0 hA, eq_div_of_mul_eq hJc0 hB, hconjP]; ring
  · rw [polarTangentialDeriv_eq_wirtinger]
    change I * (A * e - B * conj e) = _
    rw [eq_div_of_mul_eq hJc0 hA, eq_div_of_mul_eq hJc0 hB, hconjP]; ring
  · rw [hce, fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar, map_one, mul_one,
      mul_one]; ring
  · rw [hce, fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar, conj_I]; ring

/-- Local-inverse duality for the normal derivative: if `g ∘ f =ᶠ[𝓝 z] id` with `f` differentiable
at `z` and `g` differentiable at `f z`, then
`‖g_N(f z)‖^2 = targetAngularGradSq f z / J_f(z)^2`. -/
theorem norm_sq_polarNormalDeriv_inv_eq {f g : ℂ → ℂ} {z : ℂ}
    (hinv : g ∘ f =ᶠ[𝓝 z] id) (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g (f z)) :
    ‖polarNormalDeriv g (f z)‖ ^ 2 = targetAngularGradSq f z / complexJacobian f z ^ 2 := by
  obtain ⟨_, hgn, _, hf1, hfI⟩ := local_inverse_polar_decomp hinv hf hg
  rw [hgn, norm_div, norm_real, Real.norm_eq_abs, div_pow, sq_abs, targetAngularGradSq_apply,
    hf1, hfI, norm_sq_eq_re_sq_add_im_sq]; congr 1
  simp only [sub_re, sub_im, add_im, mul_im, conj_re, conj_im, I_re, I_im, one_mul, zero_mul,
    zero_add]; ring

/-- Local-inverse duality for the tangential derivative: if `g ∘ f =ᶠ[𝓝 z] id` with `f`
differentiable at `z` and `g` differentiable at `f z`, then
`‖g_T(f z)‖^2 = normGradNormSq f z / J_f(z)^2`. -/
theorem norm_sq_polarTangentialDeriv_inv_eq {f g : ℂ → ℂ} {z : ℂ}
    (hinv : g ∘ f =ᶠ[𝓝 z] id) (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g (f z)) :
    ‖polarTangentialDeriv g (f z)‖ ^ 2 = normGradNormSq f z / complexJacobian f z ^ 2 := by
  obtain ⟨_, _, hgt, hf1, hfI⟩ := local_inverse_polar_decomp hinv hf hg
  rw [hgt, norm_div, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, div_pow, sq_abs,
    normGradNormSq_apply, hf1, hfI, norm_sq_eq_re_sq_add_im_sq]; congr 1
  simp only [add_re, add_im, sub_im, mul_re, conj_re, conj_im, I_re, I_im, zero_mul, one_mul,
    zero_sub]; ring

/-- Pointwise combined-energy to combined-distortion duality under local inversion: for any weights
`a, b : ℝ`, `(a^2 ‖g_N(f z)‖^2 + b^2 ‖g_T(f z)‖^2) * |J_f(z)| =
(a^2 targetAngularGradSq f z + b^2 normGradNormSq f z) / |J_f(z)|`. -/
theorem weighted_polar_energy_inv_eq {f g : ℂ → ℂ} {z : ℂ} (a b : ℝ)
    (hinv : g ∘ f =ᶠ[𝓝 z] id) (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g (f z)) :
    (a ^ 2 * ‖polarNormalDeriv g (f z)‖ ^ 2 +
        b ^ 2 * ‖polarTangentialDeriv g (f z)‖ ^ 2) * |complexJacobian f z| =
      (a ^ 2 * targetAngularGradSq f z + b ^ 2 * normGradNormSq f z) /
        |complexJacobian f z| := by
  have hJ0 : |complexJacobian f z| ≠ 0 :=
    abs_ne_zero.mpr (local_inverse_polar_decomp hinv hf hg).1
  rw [norm_sq_polarNormalDeriv_inv_eq hinv hf hg,
    norm_sq_polarTangentialDeriv_inv_eq hinv hf hg, ← sq_abs (complexJacobian f z)]
  field_simp [hJ0]

end PolarGradientsAndDuality

/-! ### 5. Concrete positive and negative non-vacuity checks -/

section Witnesses

/-- Positive holomorphic witness: on `w ↦ w ^ 2`, `polarNormalDeriv` equals `2 * z * (z / ‖z‖)`. -/
theorem polarNormalDeriv_sq (z : ℂ) :
    polarNormalDeriv (fun w : ℂ ↦ w ^ 2) z = 2 * z * (z / ‖z‖) := by
  have hd : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by simpa [pow_one] using hasDerivAt_pow 2 z
  rw [polarNormalDeriv_of_differentiableAt hd.differentiableAt, hd.deriv]

/-- Positive holomorphic witness: on `w ↦ w ^ 2`, `polarTangentialDeriv` equals
`2 * I * z * (z / ‖z‖)`. -/
theorem polarTangentialDeriv_sq (z : ℂ) :
    polarTangentialDeriv (fun w : ℂ ↦ w ^ 2) z = 2 * I * z * (z / ‖z‖) := by
  have hd : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by simpa [pow_one] using hasDerivAt_pow 2 z
  rw [polarTangentialDeriv_of_differentiableAt hd.differentiableAt, hd.deriv]; ring

/-- Positive holomorphic witness: on `w ↦ w ^ 2` at `z ≠ 0`, `angularPhaseDeriv` equals
`2 / ‖z‖` (double winding speed). -/
theorem angularPhaseDeriv_sq {z : ℂ} (hz : z ≠ 0) :
    angularPhaseDeriv (fun w : ℂ ↦ w ^ 2) z = 2 / ‖z‖ := by
  rw [angularPhaseDeriv_apply, polarTangentialDeriv_sq]
  have hdiv : 2 * I * z * (z / (‖z‖ : ℂ)) / z ^ 2 = I * ((2 / ‖z‖ : ℝ) : ℂ) := by
    push_cast; field_simp [hz]
  rw [hdiv, mul_im, I_re, I_im, ofReal_re, ofReal_im]; ring

/-- Positive holomorphic witness: on `w ↦ w ^ 2` at `z ≠ 0`, `radialNormDeriv` equals `2 * ‖z‖`. -/
theorem radialNormDeriv_sq {z : ℂ} (hz : z ≠ 0) :
    radialNormDeriv (fun w : ℂ ↦ w ^ 2) z = 2 * ‖z‖ := by
  rw [radialNormDeriv_apply, polarNormalDeriv_sq]
  have hmul : (conj (z ^ 2) / ‖z ^ 2‖) * (2 * z * (z / ‖z‖)) = ((2 * ‖z‖ : ℝ) : ℂ) := by
    have hnz : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hzc : z * conj z = (‖z‖ : ℂ) ^ 2 := by rw [mul_conj, normSq_eq_norm_sq, ofReal_pow]
    rw [norm_pow, ofReal_pow, map_pow, ofReal_mul, ofReal_ofNat]
    calc (conj z ^ 2 / (‖z‖ : ℂ) ^ 2) * (2 * z * (z / (‖z‖ : ℂ)))
        = 2 * ((z * conj z) ^ 2 / (‖z‖ : ℂ) ^ 3) := by ring
      _ = 2 * (((‖z‖ : ℂ) ^ 2) ^ 2 / (‖z‖ : ℂ) ^ 3) := by rw [hzc]
      _ = 2 * (‖z‖ : ℂ) := by field_simp [hnz]
  rw [hmul, ofReal_re]

/-- Polar normal derivative of complex conjugation: `conj_N(z) = conj(z / ‖z‖)`. -/
@[simp, grind =] theorem polarNormalDeriv_conj (z : ℂ) :
    polarNormalDeriv conj z = conj (z / ‖z‖) := by
  rw [polarNormalDeriv_eq_wirtinger, planarWirtingerDeriv_conj, planarWirtingerDerivBar_conj,
    zero_mul, one_mul, zero_add]

/-- Polar tangential derivative of complex conjugation: `conj_T(z) = -I * conj(z / ‖z‖)`. -/
@[simp, grind =] theorem polarTangentialDeriv_conj (z : ℂ) :
    polarTangentialDeriv conj z = -I * conj (z / ‖z‖) := by
  rw [polarTangentialDeriv_eq_wirtinger, planarWirtingerDeriv_conj, planarWirtingerDerivBar_conj]
  ring

/-- Negative orientation witness: on `conj` at `z = 1`, `angularPhaseDeriv conj 1 = -1` and
`complexJacobian conj 1 = -1` strictly differs from `‖conj_N(1)‖ * ‖conj_T(1)‖ = 1`. -/
theorem complexJacobian_conj_one_ne_mul :
    angularPhaseDeriv conj 1 = -1 ∧
      complexJacobian conj 1 ≠ ‖polarNormalDeriv conj 1‖ * ‖polarTangentialDeriv conj 1‖ := by
  refine ⟨by simp [angularPhaseDeriv_apply, polarTangentialDeriv_conj], ?_⟩
  rw [complexJacobian_conj, polarNormalDeriv_conj, polarTangentialDeriv_conj]; norm_num

/-- Strict Hadamard inequality witness: on `affineBeltramiMap (1 / 2)` at `z = 1 + I`,
`0 < complexJacobian (affineBeltramiMap (1 / 2)) (1 + I)` yet
`complexJacobian (affineBeltramiMap (1 / 2)) (1 + I) < ‖f_N(1 + I)‖ * ‖f_T(1 + I)‖`. -/
theorem complexJacobian_lt_mul_affineBeltramiMap_one_add_I :
    0 < complexJacobian (affineBeltramiMap (1 / 2 : ℂ)) (1 + I) ∧
      complexJacobian (affineBeltramiMap (1 / 2 : ℂ)) (1 + I) <
        ‖polarNormalDeriv (affineBeltramiMap (1 / 2 : ℂ)) (1 + I)‖ *
          ‖polarTangentialDeriv (affineBeltramiMap (1 / 2 : ℂ)) (1 + I)‖ := by
  have hz : (1 : ℂ) + I ≠ 0 := fun h ↦ by simpa using congrArg re h
  have hc : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  refine ⟨complexJacobian_affineBeltramiMap_pos hc (1 + I), ?_⟩
  have hJ : complexJacobian (affineBeltramiMap (1 / 2 : ℂ)) (1 + I) = 1 / 3 := by
    rw [complexJacobian_affineBeltramiMap]; norm_num
  have hnorm2 : ‖(1 : ℂ) + I‖ ^ 2 = 2 := by rw [norm_sq_eq_re_sq_add_im_sq]; norm_num
  have hn2 : ‖polarNormalDeriv (affineBeltramiMap (1 / 2 : ℂ)) (1 + I)‖ ^ 2 = 5 / 9 := by
    rw [polarNormalDeriv_eq_wirtinger, planarWirtingerDeriv_affineBeltramiMap,
      planarWirtingerDerivBar_affineBeltramiMap, norm_sq_eq_re_sq_add_im_sq]
    have hns : normSq ((‖(1 : ℂ) + I‖ : ℂ)) = 2 := by rw [normSq_ofReal, ← sq, hnorm2]
    simp only [div_eq_mul_inv, map_mul, map_inv₀, conj_ofReal, add_re, add_im, mul_re, mul_im,
      inv_re, inv_im, conj_re, conj_im, one_re, one_im, I_re, I_im, ofReal_re, ofReal_im, hns]
    norm_num; linarith [hnorm2]
  have ht2 : ‖polarTangentialDeriv (affineBeltramiMap (1 / 2 : ℂ)) (1 + I)‖ ^ 2 = 5 / 9 := by
    have hsum := norm_sq_polarNormalDeriv_add_norm_sq_polarTangentialDeriv
      (affineBeltramiMap (1 / 2 : ℂ)) hz
    rw [planarWirtingerDeriv_affineBeltramiMap, planarWirtingerDerivBar_affineBeltramiMap,
      hn2] at hsum
    norm_num at hsum; linarith
  rw [hJ]
  refine (sq_lt_sq₀ (by norm_num) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, hn2, ht2]; norm_num

end Witnesses

end PaperLib.Complex
