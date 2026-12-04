/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Cartesian

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Unit-Direction Calculus, Tangential Spherical Gradient, and Tesseral Gradients

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module develops
the differential calculus of the radial unit-direction map
`PaperLib.SphericalHarmonic.unitVec x := ‖x‖⁻¹ • x` on $\mathbb{R}^3 \setminus \{0\}$, the
extrinsic tangential spherical gradient
`PaperLib.SphericalHarmonic.sphereGrad f u := ∇ f u - ⟪∇ f u, u⟫_ℝ • u`, the $0$-homogeneous
chain rule for compositions $f(x / \|x\|)$, and shifted/scaled gradients of real Cartesian tesseral
harmonics `(‖x - x₀‖ / r) ^ ℓ * tesseralHarmonic3D ℓ m (unitVec (x - x₀))` with respect to both
the evaluation point `x` and the center `x₀`.

## Main definitions

* `PaperLib.SphericalHarmonic.unitVec`: radial unit-direction projection $x \mapsto \|x\|^{-1} x$
  on $\mathbb{R}^3$ (totalized to $0$ at the origin).
* `PaperLib.SphericalHarmonic.sphereGrad`: extrinsic tangential spherical gradient
  $\nabla_{\mathbb{S}^2} f(u) := \nabla f(u) - \langle \nabla f(u), u \rangle u$.

## Main results

* `PaperLib.SphericalHarmonic.hasFDerivAt_unitVec`,
  `PaperLib.SphericalHarmonic.fderiv_unitVec_apply_coord`,
  `PaperLib.SphericalHarmonic.not_differentiableAt_unitVec_zero`: Fréchet derivative, explicit
  Jacobian entries, and discontinuity/non-differentiability at the origin.
* `PaperLib.SphericalHarmonic.inner_sphereGrad_self`,
  `PaperLib.SphericalHarmonic.hasGradientAt_comp_unitVec`,
  `PaperLib.SphericalHarmonic.inner_gradient_comp_unitVec_self`,
  `PaperLib.SphericalHarmonic.inner_gradient_comp_unitVec_fderiv_unitVec`: tangentiality and
  $0$-homogeneous chain-rule identities.
* `PaperLib.SphericalHarmonic.hasGradientAt_tesseralHarmonic3D_comp_unitVec_sub`,
  `PaperLib.SphericalHarmonic.hasGradientAt_tesseralHarmonic3D_comp_unitVec_sub_right`,
  `PaperLib.SphericalHarmonic.hasGradientAt_rpow_mul_tesseralHarmonic3D_sub_zero`,
  `PaperLib.SphericalHarmonic.hasGradientAt_rpow_mul_tesseralHarmonic3D_sub`,
  `PaperLib.SphericalHarmonic.hasGradientAt_rpow_mul_tesseralHarmonic3D_sub_right`: exact
  gradients of shifted and scaled tesseral harmonics in both `x` and `x₀`.

## References

* K. Atkinson and W. Han, *Spherical Harmonics and Approximations on the Unit Sphere: An
  Introduction*, Springer, 2012. DOI: `10.1007/978-3-642-25983-8`.
* R. G. Barrera, G. A. Estevez, and J. Giraldo, "Vector spherical harmonics and their application
  to magnetostatics," *Eur. J. Phys.* 6(4):287–294, 1985. DOI: `10.1088/0143-0807/6/4/014`.
* M. J. Caola, "Solid harmonics and their addition theorems," *J. Phys. A: Math. Gen.*
  11(2):L23–L25, 1978. DOI: `10.1088/0305-4470/11/2/001`.
* F. Dai and Y. Xu, *Approximation Theory and Harmonic Analysis on Spheres and Balls*, Springer,
  2013. DOI: `10.1007/978-1-4614-6660-4`.
* H. Groemer, *Geometric Applications of Fourier Series and Spherical Harmonics*, Cambridge
  University Press, 1996. DOI: `10.1017/cbo9780511530005`.
* C. Müller, *Spherical Harmonics*, Lecture Notes in Mathematics 17, Springer, 1966.
  DOI: `10.1007/bfb0094775`.
* R. J. A. Tough and A. J. Stone, "Properties of the regular and irregular solid harmonics,"
  *J. Phys. A: Math. Gen.* 10(8):1261–1269, 1977. DOI: `10.1088/0305-4470/10/8/004`.

## Tags

spherical harmonics, tesseral harmonics, tangential spherical gradient, unit-direction map,
Fréchet derivative
-/

public section

noncomputable section

open InnerProductSpace SphericalHarmonic
open scoped Gradient Real RealInnerProductSpace Topology

namespace PaperLib.SphericalHarmonic

local notation "E3" => EuclideanSpace ℝ (Fin 3)

-- ## Radial unit-direction map and its Fréchet derivative

/-- Radial unit-direction map $x \mapsto \|x\|^{-1} x$ on $\mathbb{R}^3$ (totalized to $0$ at the
origin). -/
@[expose]
def unitVec (x : E3) : E3 := ‖x‖⁻¹ • x

private lemma unitVec_def (x : E3) : unitVec x = ‖x‖⁻¹ • x := rfl

private lemma unitVec_apply (x : E3) (i : Fin 3) : unitVec x i = ‖x‖⁻¹ * x i := rfl

/-- At the origin, `PaperLib.SphericalHarmonic.unitVec` evaluates to `0`. -/
@[simp, grind =]
theorem unitVec_zero : unitVec (0 : E3) = 0 := by
  simp [unitVec_def]

/-- Nonvanishing of `PaperLib.SphericalHarmonic.unitVec` away from the origin. -/
theorem unitVec_ne_zero {x : E3} (hx : x ≠ 0) : unitVec x ≠ 0 := by
  rw [unitVec_def]
  exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hx)) hx

/-- Unit norm of `PaperLib.SphericalHarmonic.unitVec x` for `x ≠ 0`. -/
@[simp, grind =]
theorem norm_unitVec {x : E3} (hx : x ≠ 0) : ‖unitVec x‖ = 1 := by
  rw [unitVec_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Positive scaling invariance ($0$-homogeneity) of `PaperLib.SphericalHarmonic.unitVec`. -/
theorem unitVec_smul_pos {c : ℝ} (hc : 0 < c) (x : E3) : unitVec (c • x) = unitVec x := by
  rw [unitVec_def, unitVec_def, norm_smul, Real.norm_of_nonneg hc.le, smul_smul, mul_inv]
  by_cases hx : x = 0
  · subst hx; simp
  · rw [show c⁻¹ * ‖x‖⁻¹ * c = ‖x‖⁻¹ by field_simp [hc.ne']]

/-- Non-differentiability of `PaperLib.SphericalHarmonic.unitVec` at the origin (sharpness witness
for `x ≠ 0` in `hasFDerivAt_unitVec`). -/
theorem not_differentiableAt_unitVec_zero : ¬ DifferentiableAt ℝ unitVec (0 : E3) := by
  intro hdiff
  have hcont : ContinuousAt unitVec (0 : E3) := hdiff.continuousAt
  let e₀ : E3 := EuclideanSpace.single 0 (1 : ℝ)
  have htend : Filter.Tendsto (fun t : ℝ ↦ unitVec (t • e₀)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : E3)) := by
    have hray : Filter.Tendsto (fun t : ℝ ↦ t • e₀) (𝓝[>] (0 : ℝ)) (𝓝 (0 : E3)) := by
      have hc : Continuous (fun t : ℝ ↦ t • e₀) := continuous_id.smul continuous_const
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hcomp : Filter.Tendsto (unitVec ∘ fun t : ℝ ↦ t • e₀) (𝓝[>] (0 : ℝ)) (𝓝 (0 : E3)) := by
      simpa [unitVec_zero] using hcont.tendsto.comp hray
    exact hcomp
  have hev : (fun t : ℝ ↦ ‖unitVec (t • e₀)‖) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have he₀ : e₀ ≠ 0 := by
      intro h; have h0 := congrArg (fun v : E3 ↦ v 0) h; simp [e₀] at h0
    exact norm_unitVec (smul_ne_zero ht.ne' he₀)
  have hnorm_tend : Filter.Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using htend.norm.congr' hev
  exact one_ne_zero (tendsto_const_nhds_iff.mp hnorm_tend)

/-- Fréchet derivative of `PaperLib.SphericalHarmonic.unitVec` away from the origin:
$D(\hat{x})(v) = \|x\|^{-1}\bigl(v - \langle \hat{x}, v\rangle \hat{x}\bigr)$. -/
theorem hasFDerivAt_unitVec {x : E3} (hx : x ≠ 0) :
    HasFDerivAt unitVec
      (‖x‖⁻¹ • (ContinuousLinearMap.id ℝ E3 -
        (toDual ℝ E3 (unitVec x)).smulRight (unitVec x))) x := by
  -- Step 1: Differentiate the scalar inverse norm `y ↦ ‖y‖⁻¹` via `TauCeti`.
  have hinv : HasFDerivAt (fun y : E3 ↦ ‖y‖⁻¹) (-(‖x‖ ^ (-3 : ℝ)) • innerSL ℝ x) x := by
    have h := TauCeti.hasFDerivAt_norm_rpow_of_ne (-1 : ℝ) hx
    have heq : (fun y : E3 ↦ ‖y‖ ^ (-1 : ℝ)) = fun y : E3 ↦ ‖y‖⁻¹ := by
      ext y; exact Real.rpow_neg_one ‖y‖
    rw [heq] at h
    refine h.congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    norm_num
  -- Step 2: Apply the product rule to `y ↦ ‖y‖⁻¹ • y` and match the projection formula.
  have hsmul : HasFDerivAt (fun y : E3 ↦ ‖y‖⁻¹ • y)
      (‖x‖⁻¹ • ContinuousLinearMap.id ℝ E3 +
        (-(‖x‖ ^ (-3 : ℝ)) • innerSL ℝ x).smulRight x) x :=
    hinv.smul (hasFDerivAt_id x)
  have hunit_eq : (fun y : E3 ↦ ‖y‖⁻¹ • y) = unitVec := funext fun y ↦ (unitVec_def y).symm
  rw [hunit_eq] at hsmul
  refine hsmul.congr_fderiv ?_
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hp3 : ‖x‖⁻¹ * (‖x‖⁻¹ * ‖x‖⁻¹) = ‖x‖ ^ (-3 : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hxnorm, ← Real.rpow_add hxnorm]
    norm_num
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, toDual_apply_apply, unitVec_def,
    real_inner_smul_left, smul_eq_mul, smul_sub, smul_smul]
  rw [show ‖x‖⁻¹ * (‖x‖⁻¹ * ⟪x, v⟫_ℝ * ‖x‖⁻¹) = ‖x‖ ^ (-3 : ℝ) * ⟪x, v⟫_ℝ by
    linear_combination ⟪x, v⟫_ℝ * hp3]
  module

/-- Fréchet derivative operator `fderiv ℝ unitVec x` away from the origin. -/
theorem fderiv_unitVec {x : E3} (hx : x ≠ 0) :
    fderiv ℝ unitVec x =
      ‖x‖⁻¹ • (ContinuousLinearMap.id ℝ E3 -
        (toDual ℝ E3 (unitVec x)).smulRight (unitVec x)) :=
  (hasFDerivAt_unitVec hx).fderiv

/-- Pointwise action of `fderiv ℝ unitVec x` away from the origin. -/
theorem fderiv_unitVec_apply {x : E3} (hx : x ≠ 0) (v : E3) :
    fderiv ℝ unitVec x v = ‖x‖⁻¹ • (v - ⟪unitVec x, v⟫_ℝ • unitVec x) := by
  rw [fderiv_unitVec hx]
  simp only [smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, toDual_apply_apply]

/-- Matrix entry formula for the Jacobian of `unitVec`:
`(fderiv ℝ unitVec x (EuclideanSpace.single j 1)) i =`
`((if i = j then ‖x‖ ^ 2 else 0) - x i * x j) / ‖x‖ ^ 3`.
(For `x = 0`, both sides equal `0` by the totalized conventions `fderiv = 0` and `/ 0 = 0`.) -/
theorem fderiv_unitVec_apply_coord (x : E3) (i j : Fin 3) :
    (fderiv ℝ unitVec x (EuclideanSpace.single j (1 : ℝ))) i =
      ((if i = j then ‖x‖ ^ 2 else 0) - x i * x j) / ‖x‖ ^ 3 := by
  by_cases hx : x = 0
  · subst hx
    rw [fderiv_zero_of_not_differentiableAt not_differentiableAt_unitVec_zero]
    simp
  · have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    rw [fderiv_unitVec_apply hx, PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul, PiLp.single_apply, unitVec_apply, unitVec_def, real_inner_smul_left,
      EuclideanSpace.inner_single_right, conj_trivial, one_mul]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; field_simp [hxn]
    · simp only [hij, ↓reduceIte]; field_simp [hxn]; ring

-- ## Tangential spherical gradient and 0-homogeneous chain rules

/-- Extrinsic tangential spherical gradient $\nabla_{\mathbb{S}^2} f(u) :=
\nabla f(u) - \langle \nabla f(u), u \rangle u$. -/
@[expose]
def sphereGrad (f : E3 → ℝ) (u : E3) : E3 :=
  ∇ f u - ⟪∇ f u, u⟫_ℝ • u

private lemma sphereGrad_def (f : E3 → ℝ) (u : E3) :
    sphereGrad f u = ∇ f u - ⟪∇ f u, u⟫_ℝ • u := rfl

/-- The tangential spherical gradient of a constant function vanishes identically. -/
@[simp]
theorem sphereGrad_const (c : ℝ) (u : E3) : sphereGrad (fun _ ↦ c) u = 0 := by
  simp [sphereGrad_def]

/-- Tangentiality of `PaperLib.SphericalHarmonic.sphereGrad`: on the unit sphere `‖u‖ = 1`,
$\langle \nabla_{\mathbb{S}^2} f(u), u \rangle = 0$. -/
theorem inner_sphereGrad_self (f : E3 → ℝ) {u : E3} (hu : ‖u‖ = 1) :
    ⟪sphereGrad f u, u⟫_ℝ = 0 := by
  rw [sphereGrad_def, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu,
    one_pow, mul_one, sub_self]

/-- Chain rule for composing with `unitVec`: for `x ≠ 0` and `f` differentiable at `unitVec x`,
$\nabla(f \circ \text{unitVec})(x) = \|x\|^{-1} \nabla_{\mathbb{S}^2} f(\text{unitVec}\,x)$. -/
theorem hasGradientAt_comp_unitVec {f : E3 → ℝ} {x : E3} (hx : x ≠ 0)
    (hf : DifferentiableAt ℝ f (unitVec x)) :
    HasGradientAt (fun y ↦ f (unitVec y)) (‖x‖⁻¹ • sphereGrad f (unitVec x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp := hf.hasGradientAt.hasFDerivAt.comp x (hasFDerivAt_unitVec hx)
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, smul_apply, sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, toDual_apply_apply,
    sphereGrad_def, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Gradient equality form of `hasGradientAt_comp_unitVec`. -/
theorem gradient_comp_unitVec {f : E3 → ℝ} {x : E3} (hx : x ≠ 0)
    (hf : DifferentiableAt ℝ f (unitVec x)) :
    ∇ (fun y ↦ f (unitVec y)) x = ‖x‖⁻¹ • sphereGrad f (unitVec x) :=
  (hasGradientAt_comp_unitVec hx hf).gradient

/-- Radial orthogonality of the angular gradient:
$\langle \nabla(y \mapsto f(\text{unitVec}\,y))(x), x \rangle = 0$ unconditionally for all `f` and
`x` (in particular for `x ≠ 0` by $0$-homogeneity; at `x = 0` trivially). -/
theorem inner_gradient_comp_unitVec_self (f : E3 → ℝ) (x : E3) :
    ⟪∇ (fun y ↦ f (unitVec y)) x, x⟫_ℝ = 0 := by
  by_cases hx : x = 0
  · subst hx; simp
  · by_cases hdiff : DifferentiableAt ℝ (fun y ↦ f (unitVec y)) x
    · -- Step 1: Differentiate the ray `t ↦ f (unitVec (t • x))` at `t = 1`.
      have h1 : HasFDerivAt (fun t : ℝ ↦ f (unitVec (t • x)))
          ((1 : ℝ →L[ℝ] ℝ).smulRight ⟪∇ (fun y ↦ f (unitVec y)) x, x⟫_ℝ) 1 := by
        let rayCLM : ℝ →L[ℝ] E3 := (1 : ℝ →L[ℝ] ℝ).smulRight x
        have hfd : HasFDerivAt (fun y ↦ f (unitVec y))
            (toDual ℝ E3 (∇ (fun y ↦ f (unitVec y)) x)) (rayCLM 1) := by
          simpa [rayCLM] using hdiff.hasGradientAt.hasFDerivAt
        have hcomp : HasFDerivAt ((fun y ↦ f (unitVec y)) ∘ ⇑rayCLM) _ 1 :=
          hfd.comp (1 : ℝ) rayCLM.hasFDerivAt
        refine hcomp.congr_fderiv ?_
        apply ContinuousLinearMap.ext_ring
        simp [rayCLM]
      -- Step 2: By `0`-homogeneity, the ray is locally constant near `t = 1`.
      have hev : (fun t : ℝ ↦ f (unitVec (t • x))) =ᶠ[𝓝 (1 : ℝ)]
          fun _ ↦ f (unitVec x) := by
        filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
        rw [unitVec_smul_pos ht]
      have hu := (h1.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_const (f (unitVec x)) 1)
      simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hu
    · rw [gradient_eq_zero_of_not_differentiableAt hdiff, inner_zero_left]

/-- $0$-homogeneous chain-rule identity:
$\langle \nabla(y \mapsto f(\text{unitVec}\,y))(x), D(\text{unitVec})(x)(v) \rangle =
\|x\|^{-1} \langle \nabla(y \mapsto f(\text{unitVec}\,y))(x), v \rangle$
(holding also at `x = 0` by totalization of `fderiv` and `‖0‖⁻¹ = 0`). -/
theorem inner_gradient_comp_unitVec_fderiv_unitVec (f : E3 → ℝ) (x v : E3) :
    ⟪∇ (fun y ↦ f (unitVec y)) x, fderiv ℝ unitVec x v⟫_ℝ =
      ‖x‖⁻¹ * ⟪∇ (fun y ↦ f (unitVec y)) x, v⟫_ℝ := by
  by_cases hx : x = 0
  · subst hx
    rw [fderiv_zero_of_not_differentiableAt not_differentiableAt_unitVec_zero]
    simp
  · rw [fderiv_unitVec_apply hx, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      unitVec_def, real_inner_smul_right, inner_gradient_comp_unitVec_self f x, mul_zero,
      mul_zero, sub_zero]

-- ## Shifted and radially scaled tesseral harmonic gradients

private lemma hasGradientAt_mul {f g : E3 → ℝ} {f' g' x : E3}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y * g y) (f x • g' + g x • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hf.hasFDerivAt.mul hg.hasFDerivAt).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, toDual_apply_apply, smul_eq_mul, inner_add_left,
    real_inner_smul_left]

private lemma div_pow_mul_inv_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {n r : ℝ} (hr : r ≠ 0) (hn : n ≠ 0) :
    (n / r) ^ ℓ * n⁻¹ = (n / r) ^ (ℓ - 1) / r := by
  rw [← Nat.sub_add_cancel hℓ, pow_succ, Nat.add_sub_cancel]
  field_simp [hr, hn]

private lemma hasGradientAt_rpow_mul_tesseralHarmonic3D (ℓ : ℕ) (m : ℤ) {r : ℝ} (hr : 0 < r)
    {z : E3} (hz : z ≠ 0) :
    HasGradientAt (fun y ↦ (‖y‖ / r) ^ ℓ * tesseralHarmonic3D ℓ m (unitVec y))
      (((‖z‖ / r) ^ ℓ * ‖z‖⁻¹) •
        (sphereGrad (tesseralHarmonic3D ℓ m) (unitVec z) +
          ((ℓ : ℝ) * tesseralHarmonic3D ℓ m (unitVec z)) • unitVec z)) z := by
  -- Step 1: Differentiate the scaled radial factor `y ↦ (‖y‖ / r) ^ ℓ`.
  have hnorm : HasGradientAt (fun y : E3 ↦ ‖y‖) (unitVec z) z := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (TauCeti.hasFDerivAt_norm_of_ne hz).congr_fderiv ?_
    ext v
    simp [unitVec_def]
  have hdiv : HasGradientAt (fun y : E3 ↦ ‖y‖ / r) (r⁻¹ • unitVec z) z := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsm : HasFDerivAt (fun y : E3 ↦ r⁻¹ * ‖y‖) (r⁻¹ • toDual ℝ E3 (unitVec z)) z :=
      hnorm.hasFDerivAt.const_mul r⁻¹
    have heq : (fun y : E3 ↦ r⁻¹ * ‖y‖) = fun y : E3 ↦ ‖y‖ / r := by ext y; ring
    rw [heq] at hsm
    refine hsm.congr_fderiv ?_
    ext v
    simp [smul_apply, toDual_apply_apply]
  have hpow : HasGradientAt (fun y : E3 ↦ (‖y‖ / r) ^ ℓ)
      (((ℓ : ℝ) * (‖z‖ / r) ^ (ℓ - 1) * r⁻¹) • unitVec z) z := by
    have hp := (hasDerivAt_pow ℓ (‖z‖ / r)).comp_hasGradientAt (g := fun y ↦ ‖y‖ / r) hdiv
    simpa only [Function.comp_def, smul_smul, mul_assoc] using hp
  -- Step 2: Differentiate the angular factor `y ↦ tesseralHarmonic3D ℓ m (unitVec y)`.
  have hth : HasGradientAt (fun y : E3 ↦ tesseralHarmonic3D ℓ m (unitVec y))
      (‖z‖⁻¹ • sphereGrad (tesseralHarmonic3D ℓ m) (unitVec z)) z :=
    hasGradientAt_comp_unitVec hz ((contDiff_tesseralHarmonic3D ℓ m).differentiable (by simp) _)
  -- Step 3: Combine via the product rule for `ℓ = 0` and `ℓ ≥ 1`.
  have hmul := hasGradientAt_mul hpow hth
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  rcases ℓ with _ | ℓ
  · have hc : tesseralHarmonic3D 0 m = fun _ ↦ tesseralHarmonic3D 0 m 0 :=
      funext (tesseralHarmonic3D_zero_left_eq_const m)
    have hsg : sphereGrad (tesseralHarmonic3D 0 m) (unitVec z) = 0 := by
      rw [hc]; exact sphereGrad_const _ _
    simpa [hsg] using hmul
  · have hscal : (‖z‖ / r) ^ ℓ * r⁻¹ = (‖z‖ / r) ^ (ℓ + 1) * ‖z‖⁻¹ := by
      rw [pow_succ]; field_simp [hr.ne', hzn]
    have hgrad_eq : (‖z‖ / r) ^ (ℓ + 1) • ‖z‖⁻¹ • sphereGrad (tesseralHarmonic3D (ℓ + 1) m)
          (unitVec z) + tesseralHarmonic3D (ℓ + 1) m (unitVec z) •
          (((ℓ + 1 : ℕ) : ℝ) * (‖z‖ / r) ^ (ℓ + 1 - 1) * r⁻¹) • unitVec z =
        ((‖z‖ / r) ^ (ℓ + 1) * ‖z‖⁻¹) •
          (sphereGrad (tesseralHarmonic3D (ℓ + 1) m) (unitVec z) +
            (((ℓ + 1 : ℕ) : ℝ) * tesseralHarmonic3D (ℓ + 1) m (unitVec z)) • unitVec z) := by
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, smul_smul, smul_add]
      rw [show tesseralHarmonic3D (ℓ + 1) m (unitVec z) * (((ℓ : ℝ) + 1) * (‖z‖ / r) ^ ℓ * r⁻¹) =
          (‖z‖ / r) ^ (ℓ + 1) * ‖z‖⁻¹ * (((ℓ : ℝ) + 1) * tesseralHarmonic3D (ℓ + 1) m (unitVec z))
        by rw [mul_assoc ((ℓ : ℝ) + 1), hscal]; ring]
    rwa [hgrad_eq] at hmul

private lemma hasGradientAt_comp_sub_const {F : E3 → ℝ} {v : E3} (x₀ : E3) {x : E3}
    (hF : HasGradientAt F v (x - x₀)) :
    HasGradientAt (fun y ↦ F (y - x₀)) v x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsub : HasFDerivAt (fun y : E3 ↦ y - x₀) (ContinuousLinearMap.id ℝ E3) x :=
    (hasFDerivAt_id x).sub_const x₀
  simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hF.hasFDerivAt.comp x hsub

private lemma hasGradientAt_comp_const_sub {F : E3 → ℝ} {v : E3} (x : E3) {x₀ : E3}
    (hF : HasGradientAt F v (x - x₀)) :
    HasGradientAt (fun y₀ ↦ F (x - y₀)) (-v) x₀ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsub : HasFDerivAt (fun y₀ : E3 ↦ x - y₀) (-ContinuousLinearMap.id ℝ E3) x₀ :=
    (hasFDerivAt_id x₀).const_sub x
  have hcomp : HasFDerivAt (F ∘ fun y₀ ↦ x - y₀) _ x₀ := hF.hasFDerivAt.comp x₀ hsub
  refine hcomp.congr_fderiv ?_
  ext w
  simp

/-- Shifted unit-direction gradient of `tesseralHarmonic3D` with respect to the evaluation point
`x` (`x ≠ x₀`). -/
theorem hasGradientAt_tesseralHarmonic3D_comp_unitVec_sub (ℓ : ℕ) (m : ℤ) (x₀ : E3) {x : E3}
    (hx : x ≠ x₀) :
    HasGradientAt (fun y ↦ tesseralHarmonic3D ℓ m (unitVec (y - x₀)))
      (‖x - x₀‖⁻¹ • sphereGrad (tesseralHarmonic3D ℓ m) (unitVec (x - x₀))) x :=
  hasGradientAt_comp_sub_const x₀ <|
    hasGradientAt_comp_unitVec (sub_ne_zero.mpr hx)
      ((contDiff_tesseralHarmonic3D ℓ m).differentiable (by simp) _)

/-- Shifted unit-direction gradient of `tesseralHarmonic3D` with respect to the center `x₀`
(`x ≠ x₀`). -/
theorem hasGradientAt_tesseralHarmonic3D_comp_unitVec_sub_right (ℓ : ℕ) (m : ℤ) (x : E3)
    {x₀ : E3} (hx : x ≠ x₀) :
    HasGradientAt (fun y₀ ↦ tesseralHarmonic3D ℓ m (unitVec (x - y₀)))
      (-(‖x - x₀‖⁻¹ • sphereGrad (tesseralHarmonic3D ℓ m) (unitVec (x - x₀)))) x₀ :=
  hasGradientAt_comp_const_sub x <|
    hasGradientAt_comp_unitVec (sub_ne_zero.mpr hx)
      ((contDiff_tesseralHarmonic3D ℓ m).differentiable (by simp) _)

/-- Monopole (`ℓ = 0`) shifted/scaled tesseral harmonic gradient with respect to `x`, holding
unconditionally everywhere on $\mathbb{R}^3$ (including `x = x₀`). -/
theorem hasGradientAt_rpow_mul_tesseralHarmonic3D_sub_zero (m : ℤ) (x₀ : E3) (r : ℝ) (x : E3) :
    HasGradientAt (fun y ↦ (‖y - x₀‖ / r) ^ 0 * tesseralHarmonic3D 0 m (unitVec (y - x₀))) 0 x := by
  have hc : (fun y : E3 ↦ (‖y - x₀‖ / r) ^ 0 * tesseralHarmonic3D 0 m (unitVec (y - x₀))) =
      fun _ ↦ tesseralHarmonic3D 0 m 0 := by
    ext y; simp [tesseralHarmonic3D_zero_left_eq_const m]
  rw [hc]
  exact hasGradientAt_const x _

/-- Monopole (`ℓ = 0`) shifted/scaled tesseral harmonic gradient with respect to `x₀`, holding
unconditionally everywhere on $\mathbb{R}^3$ (including `x = x₀`). -/
theorem hasGradientAt_rpow_mul_tesseralHarmonic3D_sub_zero_right (m : ℤ) (x : E3) (r : ℝ)
    (x₀ : E3) :
    HasGradientAt (fun y₀ ↦ (‖x - y₀‖ / r) ^ 0 * tesseralHarmonic3D 0 m (unitVec (x - y₀)))
      0 x₀ := by
  have hc : (fun y₀ : E3 ↦ (‖x - y₀‖ / r) ^ 0 * tesseralHarmonic3D 0 m (unitVec (x - y₀))) =
      fun _ ↦ tesseralHarmonic3D 0 m 0 := by
    ext y₀; simp [tesseralHarmonic3D_zero_left_eq_const m]
  rw [hc]
  exact hasGradientAt_const x₀ _

/-- Gradient of the shifted and scaled solid tesseral harmonic
`y ↦ (‖y - x₀‖ / r) ^ ℓ * tesseralHarmonic3D ℓ m (unitVec (y - x₀))` with respect to `x` for
`r > 0` and `x ≠ x₀` (valid for both `ℓ = 0` and `ℓ ≥ 1`). -/
theorem hasGradientAt_rpow_mul_tesseralHarmonic3D_sub (ℓ : ℕ) (m : ℤ) (x₀ : E3) {r : ℝ}
    (hr : 0 < r) {x : E3} (hx : x ≠ x₀) :
    HasGradientAt (fun y ↦ (‖y - x₀‖ / r) ^ ℓ * tesseralHarmonic3D ℓ m (unitVec (y - x₀)))
      (((‖x - x₀‖ / r) ^ ℓ * ‖x - x₀‖⁻¹) •
        (sphereGrad (tesseralHarmonic3D ℓ m) (unitVec (x - x₀)) +
          ((ℓ : ℝ) * tesseralHarmonic3D ℓ m (unitVec (x - x₀))) • unitVec (x - x₀))) x :=
  hasGradientAt_comp_sub_const x₀ <|
    hasGradientAt_rpow_mul_tesseralHarmonic3D ℓ m hr (sub_ne_zero.mpr hx)

/-- Positive-degree (`1 ≤ ℓ`) form of `hasGradientAt_rpow_mul_tesseralHarmonic3D_sub` with
explicit prefactor `(‖x - x₀‖ / r) ^ (ℓ - 1) / r`. -/
theorem hasGradientAt_rpow_mul_tesseralHarmonic3D_sub_of_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (m : ℤ)
    (x₀ : E3) {r : ℝ} (hr : 0 < r) {x : E3} (hx : x ≠ x₀) :
    HasGradientAt (fun y ↦ (‖y - x₀‖ / r) ^ ℓ * tesseralHarmonic3D ℓ m (unitVec (y - x₀)))
      (((‖x - x₀‖ / r) ^ (ℓ - 1) / r) •
        (sphereGrad (tesseralHarmonic3D ℓ m) (unitVec (x - x₀)) +
          ((ℓ : ℝ) * tesseralHarmonic3D ℓ m (unitVec (x - x₀))) • unitVec (x - x₀))) x := by
  have h := hasGradientAt_rpow_mul_tesseralHarmonic3D_sub ℓ m x₀ hr hx
  have hscal := div_pow_mul_inv_eq hℓ hr.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))
  rwa [← hscal]

/-- Gradient of the shifted and scaled solid tesseral harmonic
`y₀ ↦ (‖x - y₀‖ / r) ^ ℓ * tesseralHarmonic3D ℓ m (unitVec (x - y₀))` with respect to the center
`x₀` for `r > 0` and `x ≠ x₀` (valid for both `ℓ = 0` and `ℓ ≥ 1`). -/
theorem hasGradientAt_rpow_mul_tesseralHarmonic3D_sub_right (ℓ : ℕ) (m : ℤ) (x : E3) {r : ℝ}
    (hr : 0 < r) {x₀ : E3} (hx : x ≠ x₀) :
    HasGradientAt (fun y₀ ↦ (‖x - y₀‖ / r) ^ ℓ * tesseralHarmonic3D ℓ m (unitVec (x - y₀)))
      (-(((‖x - x₀‖ / r) ^ ℓ * ‖x - x₀‖⁻¹) •
        (sphereGrad (tesseralHarmonic3D ℓ m) (unitVec (x - x₀)) +
          ((ℓ : ℝ) * tesseralHarmonic3D ℓ m (unitVec (x - x₀))) • unitVec (x - x₀)))) x₀ :=
  hasGradientAt_comp_const_sub x <|
    hasGradientAt_rpow_mul_tesseralHarmonic3D ℓ m hr (sub_ne_zero.mpr hx)

/-- Positive-degree (`1 ≤ ℓ`) form of `hasGradientAt_rpow_mul_tesseralHarmonic3D_sub_right` with
explicit prefactor `-(‖x - x₀‖ / r) ^ (ℓ - 1) / r`. -/
theorem hasGradientAt_rpow_mul_tesseralHarmonic3D_sub_right_of_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (m : ℤ)
    (x : E3) {r : ℝ} (hr : 0 < r) {x₀ : E3} (hx : x ≠ x₀) :
    HasGradientAt (fun y₀ ↦ (‖x - y₀‖ / r) ^ ℓ * tesseralHarmonic3D ℓ m (unitVec (x - y₀)))
      (-(((‖x - x₀‖ / r) ^ (ℓ - 1) / r) •
        (sphereGrad (tesseralHarmonic3D ℓ m) (unitVec (x - x₀)) +
          ((ℓ : ℝ) * tesseralHarmonic3D ℓ m (unitVec (x - x₀))) • unitVec (x - x₀)))) x₀ := by
  have h := hasGradientAt_rpow_mul_tesseralHarmonic3D_sub_right ℓ m x hr hx
  have hscal := div_pow_mul_inv_eq hℓ hr.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))
  rwa [← hscal]

-- ## Witnesses

private lemma hasGradientAt_tesseralHarmonic3D_one_zero (u : E3) :
    HasGradientAt (tesseralHarmonic3D 1 0)
      (Real.sqrt (3 / (4 * π)) • EuclideanSpace.single 2 (1 : ℝ)) u := by
  rw [show tesseralHarmonic3D 1 0 = fun y : E3 ↦ Real.sqrt (3 / (4 * π)) * y 2 from
    funext tesseralHarmonic3D_one_zero]
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((EuclideanSpace.proj (𝕜 := ℝ) 2).hasFDerivAt.const_mul
    (Real.sqrt (3 / (4 * π)))).congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, toDual_apply_apply, real_inner_smul_left,
    EuclideanSpace.inner_single_left, conj_trivial, one_mul]
  rfl

/-- Nonvanishing witness for `sphereGrad` on `tesseralHarmonic3D 1 0` at the equatorial east pole
`e₀ = EuclideanSpace.single 0 1`. -/
theorem sphereGrad_tesseralHarmonic3D_one_zero_eastPole :
    sphereGrad (tesseralHarmonic3D 1 0) (EuclideanSpace.single 0 (1 : ℝ)) =
      Real.sqrt (3 / (4 * π)) • EuclideanSpace.single 2 (1 : ℝ) := by
  have hgrad := hasGradientAt_tesseralHarmonic3D_one_zero (EuclideanSpace.single 0 (1 : ℝ))
  rw [sphereGrad_def, hgrad.gradient, real_inner_smul_left, EuclideanSpace.inner_single_left]
  simp

/-- Sharpness witness for `‖u‖ = 1` in `inner_sphereGrad_self`: at `u = 2 • e₂`,
`⟪sphereGrad (tesseralHarmonic3D 1 0) u, u⟫_ℝ ≠ 0`. -/
theorem inner_sphereGrad_tesseralHarmonic3D_one_zero_two_smul_ne_zero :
    ⟪sphereGrad (tesseralHarmonic3D 1 0) ((2 : ℝ) • EuclideanSpace.single 2 (1 : ℝ)),
      (2 : ℝ) • EuclideanSpace.single 2 (1 : ℝ)⟫_ℝ ≠ 0 := by
  let u : E3 := (2 : ℝ) • EuclideanSpace.single 2 (1 : ℝ)
  have hgrad := hasGradientAt_tesseralHarmonic3D_one_zero u
  rw [sphereGrad_def, hgrad.gradient]
  have hinner : ⟪Real.sqrt (3 / (4 * π)) • EuclideanSpace.single 2 (1 : ℝ), u⟫_ℝ =
      2 * Real.sqrt (3 / (4 * π)) := by
    simp only [u, real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left,
      conj_trivial, one_mul, PiLp.single_apply, ↓reduceIte]
    ring
  have hu2 : ⟪u, u⟫_ℝ = 4 := by
    simp only [u, real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left,
      conj_trivial, one_mul, PiLp.single_apply, ↓reduceIte]
    norm_num
  rw [inner_sub_left, hinner, real_inner_smul_left, hu2]
  have hpos : 0 < Real.sqrt (3 / (4 * π)) := by have := Real.pi_pos; positivity
  linarith

end PaperLib.SphericalHarmonic

end
