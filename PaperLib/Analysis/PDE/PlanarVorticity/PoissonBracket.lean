/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.ConformalSymGrad.PlanarNewtonian
public import PaperLib.Analysis.PDE.PlanarVorticity.StreamTransport
public import PaperLib.Geometry.Euclidean.PlanarCurve
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Group.RadialFunction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Planar Poisson Bracket, Rotational Symmetries, Moments, and Log-Potential

Under standard Lean axioms, this module develops the planar Poisson bracket
`{f, g} = ∂₀ f ∂₁ g - ∂₁ f ∂₀ g` on `EuclideanSpace ℝ (Fin 2)` together with rotational bridge
lemmas for `EuclideanGeometry.planarRot`, `N`-fold rotational symmetry (`IsNFoldSymm`),
horizontal-axis reflection parity (`IsEvenSecondCoord` and `IsOddSecondCoord`), spatial moments
(`planarMass`, `planarMoment`), angular impulse (`planarAngularImpulse`), the logarithmic
Newtonian potential (`planarLogPotential` bridged to `TauCeti.planarNewtonianKernel`), and the
rotating-frame 2D vorticity transport predicate (`IsRotatingPlanarVorticity`).

## Main definitions

* `PaperLib.PlanarVorticity.planarPoisson`: planar Poisson bracket
  `{f, g}(x) = ∂₀ f(x) ∂₁ g(x) - ∂₁ f(x) ∂₀ g(x)`.
* `PaperLib.PlanarVorticity.IsNFoldSymm`: `N`-fold rotational invariance under
  `EuclideanGeometry.planarRot (2 * π / N)`.
* `PaperLib.PlanarVorticity.IsEvenSecondCoord`, `PaperLib.PlanarVorticity.IsOddSecondCoord`:
  even and odd parity under `TauCeti.PDE.reflectAxis1ₗᵢ`.
* `PaperLib.PlanarVorticity.planarMass`, `PaperLib.PlanarVorticity.planarMoment`,
  `PaperLib.PlanarVorticity.planarAngularImpulse`: total mass, complex `k`-th moments, and
  angular impulse on `ℝ²`.
* `PaperLib.PlanarVorticity.planarLogPotential`: planar logarithmic Newtonian potential.
* `PaperLib.PlanarVorticity.IsRotatingPlanarVorticity`: rotating-frame 2D vorticity transport
  predicate.

## Main results

* `PaperLib.PlanarVorticity.planarPoisson_skew`,
  `PaperLib.PlanarVorticity.planarPoisson_eq_inner_perpGrad2D`,
  `PaperLib.PlanarVorticity.planarPoisson_eq_neg_inner_curlStreamVel`,
  `PaperLib.PlanarVorticity.planarPoisson_mul_left`,
  `PaperLib.PlanarVorticity.planarPoisson_comp_linearIsometryEquiv`,
  `PaperLib.PlanarVorticity.planarPoisson_comp_affineIsometryEquiv`,
  `PaperLib.PlanarVorticity.planarPoisson_comp_rot`,
  `PaperLib.PlanarVorticity.planarPoisson_comp_scaling`: algebraic and geometric calculus of the
  planar Poisson bracket.
* `PaperLib.PlanarVorticity.IsNFoldSymm.laplacian`,
  `PaperLib.PlanarVorticity.IsNFoldSymm.planarPoisson`,
  `PaperLib.PlanarVorticity.planarMoment_of_isNFoldSymm`,
  `PaperLib.PlanarVorticity.planarMoment_im_eq_zero_of_isEvenSecondCoord`,
  `PaperLib.PlanarVorticity.integral_eq_zero_of_isOddSecondCoord`,
  `PaperLib.PlanarVorticity.planarAngularImpulse_comp_linearIsometryEquiv`: symmetry preservation
  and moment vanishing identities.
* `PaperLib.PlanarVorticity.planarLogPotential_eq_integral_planarNewtonianKernel`: bridge to the
  planar Newtonian kernel.
* `PaperLib.PlanarVorticity.isRotatingPlanarVorticity_inviscid_radial`,
  `PaperLib.PlanarVorticity.exists_nontrivial_isRotatingPlanarVorticity`,
  `PaperLib.PlanarVorticity.not_isRotatingPlanarVorticity_coord_zero`: radial stationary solutions
  and non-radial sharpness obstruction for the rotating-frame vorticity equation.

## References

* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University
  Press, 2001, `doi:10.1017/cbo9780511613203`.
* C. Marchioro and M. Pulvirenti, *Mathematical Theory of Incompressible Nonviscous Fluids*,
  Springer, 1994, `doi:10.1007/978-1-4612-4284-0`.
* V. I. Yudovich, *Non-stationary flow of an ideal incompressible liquid*, USSR Comput. Math.
  Math. Phys. **3** (1963), no. 6, 1407–1456, `doi:10.1016/0041-5553(63)90247-7`.
* L. C. Evans and S. Müller, *Hardy spaces and the two-dimensional Euler equations with
  nonnegative vorticity*, J. Amer. Math. Soc. **7** (1994), no. 1, 199–219,
  `doi:10.1090/s0894-0347-1994-1220787-3`.
* S. A. Denisov, *Double exponential growth of the vorticity gradient for the two-dimensional
  Euler equation*, Proc. Amer. Math. Soc. **143** (2015), no. 3, 1199–1210,
  `doi:10.1090/s0002-9939-2014-12286-6`.
-/

public section

noncomputable section

namespace PaperLib.PlanarVorticity

open Complex EuclideanGeometry Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set
  TauCeti TauCeti.PDE
open scoped ContDiff Gradient InnerProductSpace RealInnerProductSpace Topology

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/-! ### Private planar calculus and integration helpers -/

private lemma vec2_ext {u v : Vec2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> [exact h0; exact h1]

private lemma vec2_eq_sum_single (v : Vec2) :
    v = v 0 • EuclideanSpace.single (0 : Fin 2) 1 +
      v 1 • EuclideanSpace.single (1 : Fin 2) 1 := vec2_ext (by simp) (by simp)

private lemma hasGradientAt_coord_proj (i : Fin 2) (x : Vec2) :
    HasGradientAt (fun y : Vec2 ↦ y i) (EuclideanSpace.single i (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.congr_fderiv ?_
  ext v
  simp only [toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
    conj_trivial, PiLp.proj_apply]
  fin_cases i <;> simp

private lemma gradient_coord_proj (i : Fin 2) (x : Vec2) :
    gradient (fun y : Vec2 ↦ y i) x = EuclideanSpace.single i (1 : ℝ) :=
  (hasGradientAt_coord_proj i x).gradient

private lemma gradient_fun_mul {f g : Vec2 → ℝ} {x : Vec2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ f y * g y) x = f x • gradient g x + g x • gradient f x := by
  apply (toDual ℝ Vec2).injective
  simp only [toDual_gradient, map_add, map_smul, fderiv_fun_mul hf hg]

private lemma gradient_comp_add_right (f : Vec2 → ℝ) (a x : Vec2) :
    gradient (fun y ↦ f (y + a)) x = gradient f (x + a) := by
  apply (toDual ℝ Vec2).injective
  rw [toDual_gradient, toDual_gradient, fderiv_comp_add_right]

private lemma gradient_comp_smul (c : ℝ) (f : Vec2 → ℝ) (x : Vec2) :
    gradient (fun y ↦ f (c • y)) x = c • gradient f (c • x) := by
  apply (toDual ℝ Vec2).injective
  rw [toDual_gradient, map_smul, toDual_gradient, fderiv_comp_smul c]

private lemma isometryDet2D_eval_eq (Q : Vec2 ≃ₗᵢ[ℝ] Vec2) (u v : Vec2) :
    Q u 0 * Q v 1 - Q u 1 * Q v 0 = isometryDet2D Q * (u 0 * v 1 - u 1 * v 0) := by
  conv_lhs => rw [vec2_eq_sum_single u, vec2_eq_sum_single v]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [isometryDet2D_def]
  ring

private lemma isometryDet2D_symm_eval_eq (Q : Vec2 ≃ₗᵢ[ℝ] Vec2) (u v : Vec2) :
    Q.symm u 0 * Q.symm v 1 - Q.symm u 1 * Q.symm v 0 =
      isometryDet2D Q * (u 0 * v 1 - u 1 * v 0) := by
  rw [isometryDet2D_eval_eq Q.symm u v, isometryDet2D_symm]

private lemma integral_comp_linearIsometryEquiv_self {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (Q : Vec2 ≃ₗᵢ[ℝ] Vec2) (f : Vec2 → H) :
    ∫ x : Vec2, f (Q x) = ∫ x : Vec2, f x :=
  Q.measurePreserving.integral_comp Q.toMeasurableEquiv.measurableEmbedding f

private lemma unit_cos_sin_norm (θ : ℝ) :
    ‖WithLp.toLp 2 ![Real.cos θ, Real.sin θ]‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 ![Real.cos θ, Real.sin θ]‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [Real.cos_sq_add_sin_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-! ### Section 1: Planar Poisson bracket and its algebraic/geometric calculus -/

section PlanarPoissonBracket

/-- Planar Poisson bracket
`{f, g}(x) = ∂₀ f(x) ∂₁ g(x) - ∂₁ f(x) ∂₀ g(x) = ⟨∇⊥ f(x), ∇ g(x)⟩`
of two scalar functions `f, g : EuclideanSpace ℝ (Fin 2) → ℝ` at `x`. -/
def planarPoisson (f g : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  gradient f x 0 * gradient g x 1 - gradient f x 1 * gradient g x 0

/-- Definitional formula for `planarPoisson`. -/
theorem planarPoisson_def (f g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarPoisson f g x =
      gradient f x 0 * gradient g x 1 - gradient f x 1 * gradient g x 0 := by
  rw [planarPoisson]

/-- Evaluation formula for `planarPoisson`. -/
@[simp, grind =]
theorem planarPoisson_apply (f g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarPoisson f g x =
      gradient f x 0 * gradient g x 1 - gradient f x 1 * gradient g x 0 := by
  rw [planarPoisson]

/-- Self-bracket vanishing: `{f, f}(x) = 0`. -/
@[grind =]
theorem planarPoisson_self (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarPoisson f f x = 0 := by
  rw [planarPoisson_def]; ring

/-- Skew-symmetry of the planar Poisson bracket: `{f, g}(x) = -{g, f}(x)`. -/
theorem planarPoisson_skew (f g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarPoisson f g x = -planarPoisson g f x := by
  rw [planarPoisson_def, planarPoisson_def]; ring

/-- Inner-product representation with the perpendicular gradient:
`{f, g}(x) = ⟨perpGrad2D f x, gradient g x⟩`. -/
theorem planarPoisson_eq_inner_perpGrad2D (f g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarPoisson f g x = ⟪perpGrad2D f x, gradient g x⟫_ℝ := by
  rw [planarPoisson_def, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, perpGrad2D_apply_zero, perpGrad2D_apply_one]
  ring

/-- Inner-product representation with the streamfunction velocity:
`{f, g}(x) = -⟨curlStreamVel f x, gradient g x⟩`. -/
theorem planarPoisson_eq_neg_inner_curlStreamVel (f g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarPoisson f g x = -⟪curlStreamVel f x, gradient g x⟫_ℝ := by
  rw [curlStreamVel_eq_neg_perpGrad2D, inner_neg_left, neg_neg,
    planarPoisson_eq_inner_perpGrad2D]

/-- Left additivity of `planarPoisson` at points of differentiability. -/
theorem planarPoisson_add_left {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) :
    planarPoisson (f₁ + f₂) g x = planarPoisson f₁ g x + planarPoisson f₂ g x := by
  simp only [planarPoisson_def, TauCeti.gradient_add hf₁ hf₂, PiLp.add_apply]
  ring

/-- Right additivity of `planarPoisson` at points of differentiability. -/
theorem planarPoisson_add_right (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    {g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hg₁ : DifferentiableAt ℝ g₁ x) (hg₂ : DifferentiableAt ℝ g₂ x) :
    planarPoisson f (g₁ + g₂) x = planarPoisson f g₁ x + planarPoisson f g₂ x := by
  simp only [planarPoisson_def, TauCeti.gradient_add hg₁ hg₂, PiLp.add_apply]
  ring

/-- Annihilation of constants in the left argument. -/
theorem planarPoisson_const_left (c : ℝ) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarPoisson (fun _ ↦ c) g x = 0 := by
  simp

/-- Annihilation of constants in the right argument. -/
theorem planarPoisson_const_right (f : EuclideanSpace ℝ (Fin 2) → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarPoisson f (fun _ ↦ c) x = 0 := by
  simp

/-- Left homogeneity of `planarPoisson` under scalar multiplication. -/
theorem planarPoisson_smul_left (c : ℝ) (f g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarPoisson (c • f) g x = c * planarPoisson f g x := by
  simp only [planarPoisson_def, TauCeti.gradient_const_smul, conj_trivial, PiLp.smul_apply,
    smul_eq_mul]
  ring

/-- Right homogeneity of `planarPoisson` under scalar multiplication. -/
theorem planarPoisson_smul_right (c : ℝ) (f g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarPoisson f (c • g) x = c * planarPoisson f g x := by
  simp only [planarPoisson_def, TauCeti.gradient_const_smul, conj_trivial, PiLp.smul_apply,
    smul_eq_mul]
  ring

/-- Left Leibniz product rule for `planarPoisson`. -/
theorem planarPoisson_mul_left {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) :
    planarPoisson (fun y ↦ f₁ y * f₂ y) g x =
      f₁ x * planarPoisson f₂ g x + f₂ x * planarPoisson f₁ g x := by
  simp only [planarPoisson_def, gradient_fun_mul hf₁ hf₂, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

/-- Right Leibniz product rule for `planarPoisson`. -/
theorem planarPoisson_mul_right (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    {g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hg₁ : DifferentiableAt ℝ g₁ x) (hg₂ : DifferentiableAt ℝ g₂ x) :
    planarPoisson f (fun y ↦ g₁ y * g₂ y) x =
      g₁ x * planarPoisson f g₂ x + g₂ x * planarPoisson f g₁ x := by
  simp only [planarPoisson_def, gradient_fun_mul hg₁ hg₂, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

/-- Coordinate bracket `{f, x₁}(x) = ∂₀ f(x)`. -/
theorem planarPoisson_coord_zero (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarPoisson f (fun y ↦ y 1) x = gradient f x 0 := by
  simp [gradient_coord_proj 1 x]

/-- Coordinate bracket `{f, x₀}(x) = -∂₁ f(x)`. -/
theorem planarPoisson_coord_one (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarPoisson f (fun y ↦ y 0) x = -gradient f x 1 := by
  simp [gradient_coord_proj 0 x]

/-- Squared-norm Poisson bracket identity:
`{|·|², f}(x) = 2 * (-x₁ ∂₀ f(x) + x₀ ∂₁ f(x))`. -/
theorem planarPoisson_norm_sq_eq (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarPoisson (fun y ↦ ‖y‖ ^ 2) f x =
      2 * (-x 1 * gradient f x 0 + x 0 * gradient f x 1) := by
  have hgrad : gradient (fun y : Vec2 ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
    simpa using TauCeti.gradient_mul_norm_sq_add (E := Vec2) 2 0 x
  simp only [planarPoisson_def, hgrad, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Transformation of `planarPoisson` under a planar linear isometry equivalence `Q`:
`{f ∘ Q, g ∘ Q}(x) = det(Q) * {f, g}(Q x)`. -/
theorem planarPoisson_comp_linearIsometryEquiv
    (Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (f g : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarPoisson (f ∘ Q) (g ∘ Q) x = isometryDet2D Q * planarPoisson f g (Q x) := by
  rw [planarPoisson_def, planarPoisson_def,
    TauCeti.gradient_comp_linearIsometryEquiv_right Q f x,
    TauCeti.gradient_comp_linearIsometryEquiv_right Q g x]
  exact isometryDet2D_symm_eval_eq Q (gradient f (Q x)) (gradient g (Q x))

/-- Transformation of `planarPoisson` under a planar affine isometry equivalence `e`:
`{f ∘ e, g ∘ e}(x) = det(e.linearIsometryEquiv) * {f, g}(e x)`. -/
theorem planarPoisson_comp_affineIsometryEquiv
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (f g : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarPoisson (f ∘ e) (g ∘ e) x =
      isometryDet2D e.linearIsometryEquiv * planarPoisson f g (e x) := by
  have hf : f ∘ e = (fun y ↦ f (y + e 0)) ∘ e.linearIsometryEquiv := funext fun y ↦ by
    have hy : e y = e.linearIsometryEquiv y + e 0 := by simpa using e.map_vadd (0 : Vec2) y
    simp [Function.comp_apply, hy]
  have hg : g ∘ e = (fun y ↦ g (y + e 0)) ∘ e.linearIsometryEquiv := funext fun y ↦ by
    have hy : e y = e.linearIsometryEquiv y + e 0 := by simpa using e.map_vadd (0 : Vec2) y
    simp [Function.comp_apply, hy]
  have hex : e.linearIsometryEquiv x + e 0 = e x := by
    simpa using (e.map_vadd (0 : Vec2) x).symm
  rw [hf, hg, planarPoisson_comp_linearIsometryEquiv]
  simp only [planarPoisson_def, gradient_comp_add_right, hex]

/-- Scaling law for `planarPoisson` under origin-centered dilation `x ↦ c • x`:
`{f(c • ·), g(c • ·)}(x) = c ^ 2 * {f, g}(c • x)`. -/
theorem planarPoisson_comp_scaling (c : ℝ) (f g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarPoisson (fun y ↦ f (c • y)) (fun y ↦ g (c • y)) x =
      c ^ 2 * planarPoisson f g (c • x) := by
  simp only [planarPoisson_def, gradient_comp_smul, PiLp.smul_apply, smul_eq_mul]
  ring

end PlanarPoissonBracket

/-! ### Section 2: Planar rotations, N-fold rotational symmetry, and axis reflection parity -/

section PlanarRotAndSymmetry

/-- Iterated application of `EuclideanGeometry.planarRot θ` equals rotation by `n * θ`. -/
theorem planarRot_iterate (n : ℕ) (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanGeometry.planarRot θ)^[n] x = EuclideanGeometry.planarRot (n * θ) x := by
  induction n generalizing x with
  | zero => simp [EuclideanGeometry.planarRot_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, ← EuclideanGeometry.planarRot_add, Nat.cast_succ]
    ring_nf

/-- Every planar rotation `EuclideanGeometry.planarRot θ` has orientation determinant `1`. -/
@[simp, grind =]
theorem isometryDet2D_planarRot (θ : ℝ) :
    isometryDet2D (EuclideanGeometry.planarRot θ) = 1 := by
  rw [isometryDet2D_def, EuclideanGeometry.planarRot_apply_zero,
    EuclideanGeometry.planarRot_apply_one, EuclideanGeometry.planarRot_apply_zero,
    EuclideanGeometry.planarRot_apply_one]
  simp
  linear_combination Real.cos_sq_add_sin_sq θ

/-- Complex identification of `EuclideanGeometry.planarRot θ x`:
`e2C (planarRot θ x) = Complex.exp (θ * Complex.I) * e2C x`. -/
theorem e2C_planarRot (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.PDE.e2C (EuclideanGeometry.planarRot θ x) =
      Complex.exp (θ * Complex.I) * TauCeti.PDE.e2C x := by
  apply Complex.ext
  · simp only [e2C_re, EuclideanGeometry.planarRot_apply_zero, Complex.mul_re,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, e2C_im]
  · simp only [e2C_im, EuclideanGeometry.planarRot_apply_one, Complex.mul_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, e2C_re]
    ring

/-- Every planar rotation `EuclideanGeometry.planarRot θ` preserves Lebesgue `volume` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem measurePreserving_planarRot (θ : ℝ) :
    MeasurePreserving (EuclideanGeometry.planarRot θ) volume volume :=
  (EuclideanGeometry.planarRot θ).measurePreserving

/-- Rotational invariance of the planar Poisson bracket under `EuclideanGeometry.planarRot θ`. -/
theorem planarPoisson_comp_rot (θ : ℝ) (f g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarPoisson (f ∘ EuclideanGeometry.planarRot θ) (g ∘ EuclideanGeometry.planarRot θ) x =
      planarPoisson f g (EuclideanGeometry.planarRot θ x) := by
  rw [planarPoisson_comp_linearIsometryEquiv, isometryDet2D_planarRot, one_mul]

/-- `N`-fold rotational symmetry of a planar map `f : EuclideanSpace ℝ (Fin 2) → α`:
invariance under rotation by `2 * π / N`. -/
def IsNFoldSymm (N : ℕ) {α : Type*} (f : EuclideanSpace ℝ (Fin 2) → α) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin 2), f (EuclideanGeometry.planarRot (2 * Real.pi / N) x) = f x

/-- Definitional formula for `IsNFoldSymm`. -/
theorem IsNFoldSymm_def (N : ℕ) {α : Type*} (f : EuclideanSpace ℝ (Fin 2) → α) :
    IsNFoldSymm N f ↔
      ∀ x : EuclideanSpace ℝ (Fin 2), f (EuclideanGeometry.planarRot (2 * Real.pi / N) x) = f x :=
  Iff.rfl

/-- Characterization of `IsNFoldSymm`. -/
@[grind =]
theorem IsNFoldSymm_iff (N : ℕ) {α : Type*} (f : EuclideanSpace ℝ (Fin 2) → α) :
    IsNFoldSymm N f ↔
      ∀ x : EuclideanSpace ℝ (Fin 2), f (EuclideanGeometry.planarRot (2 * Real.pi / N) x) = f x :=
  Iff.rfl

/-- An `N`-fold symmetric function is invariant under rotation by `k * (2 * π / N)` for every
natural number `k`. -/
theorem IsNFoldSymm.iter {N : ℕ} {α : Type*} {f : EuclideanSpace ℝ (Fin 2) → α}
    (hf : IsNFoldSymm N f) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    f (planarRot (k * (2 * Real.pi / N)) x) = f x := by
  rw [← planarRot_iterate]
  induction k generalizing x with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih, hf]

/-- Every radial function on `EuclideanSpace ℝ (Fin 2)` is `N`-fold symmetric for every `N`. -/
theorem IsNFoldSymm.of_isRadial {α : Type*} {f : EuclideanSpace ℝ (Fin 2) → α}
    (hf : Function.IsRadial f) (N : ℕ) : IsNFoldSymm N f := fun x ↦
  hf ((planarRot (2 * Real.pi / N)).norm_map x)

/-- Pointwise addition preserves `IsNFoldSymm`. -/
theorem IsNFoldSymm.add {N : ℕ} {α : Type*} [Add α]
    {f g : EuclideanSpace ℝ (Fin 2) → α} (hf : IsNFoldSymm N f) (hg : IsNFoldSymm N g) :
    IsNFoldSymm N (f + g) := fun x ↦ by
  simp only [Pi.add_apply, hf x, hg x]

/-- Pointwise scalar multiplication preserves `IsNFoldSymm`. -/
theorem IsNFoldSymm.smul {N : ℕ} {R α : Type*} [SMul R α] (c : R)
    {f : EuclideanSpace ℝ (Fin 2) → α} (hf : IsNFoldSymm N f) :
    IsNFoldSymm N (c • f) := fun x ↦ by
  simp only [Pi.smul_apply, hf x]

/-- Pointwise multiplication preserves `IsNFoldSymm`. -/
theorem IsNFoldSymm.mul {N : ℕ} {α : Type*} [Mul α]
    {f g : EuclideanSpace ℝ (Fin 2) → α} (hf : IsNFoldSymm N f) (hg : IsNFoldSymm N g) :
    IsNFoldSymm N (f * g) := fun x ↦ by
  simp only [Pi.mul_apply, hf x, hg x]

/-- Equivariance of the gradient of an `N`-fold symmetric scalar function:
`∇ f (R_{2π/N} x) = R_{2π/N} (∇ f x)`. -/
theorem gradient_comp_rot_of_isNFoldSymm {N : ℕ} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : IsNFoldSymm N f) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient f (planarRot (2 * Real.pi / N) x) = planarRot (2 * Real.pi / N) (gradient f x) := by
  have hcomp : f ∘ planarRot (2 * Real.pi / N) = f := funext hf
  have hgrad := TauCeti.gradient_comp_linearIsometryEquiv_right (planarRot (2 * Real.pi / N)) f x
  rw [hcomp] at hgrad
  exact ((planarRot (2 * Real.pi / N)).symm_apply_eq.mp hgrad.symm)

/-- The Laplacian of an `N`-fold symmetric scalar function is `N`-fold symmetric. -/
theorem IsNFoldSymm.laplacian {N : ℕ} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : IsNFoldSymm N f) : IsNFoldSymm N (Laplacian.laplacian f) := fun x ↦ by
  have hcomp : f ∘ planarRot (2 * Real.pi / N) = f := funext hf
  have hlap := congrFun
    (TauCeti.laplacian_comp_linearIsometryEquiv_right (planarRot (2 * Real.pi / N)) f) x
  simpa [Function.comp_apply, hcomp] using hlap.symm

/-- The planar Poisson bracket `{f, g}` of two `N`-fold symmetric functions is `N`-fold
symmetric. -/
theorem IsNFoldSymm.planarPoisson {N : ℕ} {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : IsNFoldSymm N f) (hg : IsNFoldSymm N g) :
    IsNFoldSymm N (planarPoisson f g) := fun x ↦ by
  have hf_comp : f ∘ planarRot (2 * Real.pi / N) = f := funext hf
  have hg_comp : g ∘ planarRot (2 * Real.pi / N) = g := funext hg
  have hpb := planarPoisson_comp_rot (2 * Real.pi / N) f g x
  rw [hf_comp, hg_comp] at hpb
  exact hpb.symm

/-- Even parity with respect to reflection across the horizontal axis
`(x₀, x₁) ↦ (x₀, -x₁)` (`TauCeti.PDE.reflectAxis1ₗᵢ`). -/
def IsEvenSecondCoord {α : Type*} (f : EuclideanSpace ℝ (Fin 2) → α) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin 2), f (TauCeti.PDE.reflectAxis1ₗᵢ x) = f x

/-- Definitional formula for `IsEvenSecondCoord`. -/
theorem IsEvenSecondCoord_def {α : Type*} (f : EuclideanSpace ℝ (Fin 2) → α) :
    IsEvenSecondCoord f ↔
      ∀ x : EuclideanSpace ℝ (Fin 2), f (TauCeti.PDE.reflectAxis1ₗᵢ x) = f x :=
  Iff.rfl

/-- Characterization of `IsEvenSecondCoord`. -/
@[grind =]
theorem IsEvenSecondCoord_iff {α : Type*} (f : EuclideanSpace ℝ (Fin 2) → α) :
    IsEvenSecondCoord f ↔
      ∀ x : EuclideanSpace ℝ (Fin 2), f (TauCeti.PDE.reflectAxis1ₗᵢ x) = f x :=
  Iff.rfl

/-- Odd parity with respect to reflection across the horizontal axis
`(x₀, x₁) ↦ (x₀, -x₁)` (`TauCeti.PDE.reflectAxis1ₗᵢ`). -/
def IsOddSecondCoord (f : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin 2), f (TauCeti.PDE.reflectAxis1ₗᵢ x) = -f x

/-- Definitional formula for `IsOddSecondCoord`. -/
theorem IsOddSecondCoord_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsOddSecondCoord f ↔
      ∀ x : EuclideanSpace ℝ (Fin 2), f (TauCeti.PDE.reflectAxis1ₗᵢ x) = -f x :=
  Iff.rfl

/-- Characterization of `IsOddSecondCoord`. -/
@[grind =]
theorem IsOddSecondCoord_iff (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsOddSecondCoord f ↔
      ∀ x : EuclideanSpace ℝ (Fin 2), f (TauCeti.PDE.reflectAxis1ₗᵢ x) = -f x :=
  Iff.rfl

/-- Every radial function on `EuclideanSpace ℝ (Fin 2)` is even in the second coordinate. -/
theorem IsEvenSecondCoord.of_isRadial {α : Type*} {f : EuclideanSpace ℝ (Fin 2) → α}
    (hf : Function.IsRadial f) : IsEvenSecondCoord f := fun x ↦
  hf (TauCeti.PDE.reflectAxis1ₗᵢ.norm_map x)

/-- The planar Poisson bracket of two functions that are even in `x₁` is odd in `x₁`. -/
theorem planarPoisson_isOddSecondCoord_of_isEvenSecondCoord
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : IsEvenSecondCoord f) (hg : IsEvenSecondCoord g) :
    IsOddSecondCoord (planarPoisson f g) := fun x ↦ by
  have hf_comp : f ∘ TauCeti.PDE.reflectAxis1ₗᵢ = f := funext hf
  have hg_comp : g ∘ TauCeti.PDE.reflectAxis1ₗᵢ = g := funext hg
  have hpb := planarPoisson_comp_linearIsometryEquiv TauCeti.PDE.reflectAxis1ₗᵢ f g x
  rw [hf_comp, hg_comp, TauCeti.PDE.isometryDet2D_reflectAxis1ₗᵢ, neg_one_mul] at hpb
  linarith

/-- The planar Poisson bracket of an odd function and an even function in `x₁` is even in `x₁`. -/
theorem planarPoisson_isEvenSecondCoord_of_isOdd_isEven
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : IsOddSecondCoord f) (hg : IsEvenSecondCoord g) :
    IsEvenSecondCoord (planarPoisson f g) := fun x ↦ by
  have hf_comp : f ∘ TauCeti.PDE.reflectAxis1ₗᵢ = -f := funext hf
  have hg_comp : g ∘ TauCeti.PDE.reflectAxis1ₗᵢ = g := funext hg
  have hpb := planarPoisson_comp_linearIsometryEquiv TauCeti.PDE.reflectAxis1ₗᵢ f g x
  rw [hf_comp, hg_comp, TauCeti.PDE.isometryDet2D_reflectAxis1ₗᵢ, neg_one_mul] at hpb
  have hneg : planarPoisson (-f) g x = -planarPoisson f g x := by
    simp only [planarPoisson_def, TauCeti.gradient_neg, PiLp.neg_apply]
    ring
  rw [hneg] at hpb
  linarith

/-- The planar Poisson bracket of an even function and an odd function in `x₁` is even in `x₁`. -/
theorem planarPoisson_isEvenSecondCoord_of_isEven_isOdd
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : IsEvenSecondCoord f) (hg : IsOddSecondCoord g) :
    IsEvenSecondCoord (planarPoisson f g) := fun x ↦ by
  rw [planarPoisson_skew, planarPoisson_skew f g x,
    planarPoisson_isEvenSecondCoord_of_isOdd_isEven hg hf x]

/-- The planar Poisson bracket of two functions that are odd in `x₁` is odd in `x₁`. -/
theorem planarPoisson_isOddSecondCoord_of_isOddSecondCoord
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : IsOddSecondCoord f) (hg : IsOddSecondCoord g) :
    IsOddSecondCoord (planarPoisson f g) := fun x ↦ by
  have hf_comp : f ∘ TauCeti.PDE.reflectAxis1ₗᵢ = -f := funext hf
  have hg_comp : g ∘ TauCeti.PDE.reflectAxis1ₗᵢ = -g := funext hg
  have hpb := planarPoisson_comp_linearIsometryEquiv TauCeti.PDE.reflectAxis1ₗᵢ f g x
  rw [hf_comp, hg_comp, TauCeti.PDE.isometryDet2D_reflectAxis1ₗᵢ, neg_one_mul] at hpb
  have hneg : planarPoisson (-f) (-g) x = planarPoisson f g x := by
    simp only [planarPoisson_def, TauCeti.gradient_neg, PiLp.neg_apply]
    ring
  rw [hneg] at hpb
  linarith

/-- The Lebesgue integral of any function odd with respect to `TauCeti.PDE.reflectAxis1ₗᵢ`
vanishes (`∫ x, f x = 0`). Note that this holds unconditionally in `MeasureTheory.integral` (for
non-integrable functions, both sides vanish by Bochner integral convention). -/
theorem integral_eq_zero_of_isOddSecondCoord
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : IsOddSecondCoord f) :
    ∫ x : EuclideanSpace ℝ (Fin 2), f x = 0 := by
  have hchange : ∫ x : EuclideanSpace ℝ (Fin 2), f (TauCeti.PDE.reflectAxis1ₗᵢ x) =
      ∫ x : EuclideanSpace ℝ (Fin 2), f x :=
    integral_comp_linearIsometryEquiv_self TauCeti.PDE.reflectAxis1ₗᵢ f
  have hneg : ∫ x : EuclideanSpace ℝ (Fin 2), f (TauCeti.PDE.reflectAxis1ₗᵢ x) =
      -∫ x : EuclideanSpace ℝ (Fin 2), f x := by
    have hfun : (fun x : Vec2 ↦ f (TauCeti.PDE.reflectAxis1ₗᵢ x)) = fun x : Vec2 ↦ -f x :=
      funext hf
    rw [hfun, integral_neg]
  linarith

end PlanarRotAndSymmetry

/-! ### Section 3: Planar moments, angular impulse, and logarithmic potential -/

section PlanarMomentsAndPotential

/-- Total planar mass `M(f) = ∫ x, f(x)` of a scalar field `f : EuclideanSpace ℝ (Fin 2) → ℝ`. -/
def planarMass (f : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin 2), f x

/-- Definitional formula for `planarMass`. -/
theorem planarMass_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    planarMass f = ∫ x : EuclideanSpace ℝ (Fin 2), f x := by
  rw [planarMass]

/-- Complex `k`-th planar moment `m^k(f) = ∫ x, (e2C x) ^ k * f(x)` of a scalar field
`f : EuclideanSpace ℝ (Fin 2) → ℝ`. -/
def planarMoment (k : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) : ℂ :=
  ∫ x : EuclideanSpace ℝ (Fin 2), (TauCeti.PDE.e2C x) ^ k * (f x : ℂ)

/-- Definitional formula for `planarMoment`. -/
theorem planarMoment_def (k : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    planarMoment k f =
      ∫ x : EuclideanSpace ℝ (Fin 2), (TauCeti.PDE.e2C x) ^ k * (f x : ℂ) := by
  rw [planarMoment]

/-- The `0`-th planar moment equals the complexified total mass `(planarMass f : ℂ)`. -/
@[simp, grind =]
theorem planarMoment_zero_eq_planarMass (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    planarMoment 0 f = (planarMass f : ℂ) := by
  rw [planarMoment_def, planarMass_def]
  simp [integral_complex_ofReal]

/-- Real part of the `1`-st planar moment: `Re(m¹(f)) = ∫ x, x₀ * f(x)`. -/
theorem planarMoment_one_re (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      TauCeti.PDE.e2C x * (f x : ℂ)) volume) :
    (planarMoment 1 f).re = ∫ x : EuclideanSpace ℝ (Fin 2), x 0 * f x := by
  rw [planarMoment_def]
  simp_rw [pow_one]
  change RCLike.re (∫ x : Vec2, TauCeti.PDE.e2C x * (f x : ℂ)) = _
  rw [← integral_re hf]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change (TauCeti.PDE.e2C x * (f x : ℂ)).re = x 0 * f x
  simp

/-- Imaginary part of the `1`-st planar moment: `Im(m¹(f)) = ∫ x, x₁ * f(x)`. -/
theorem planarMoment_one_im (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      TauCeti.PDE.e2C x * (f x : ℂ)) volume) :
    (planarMoment 1 f).im = ∫ x : EuclideanSpace ℝ (Fin 2), x 1 * f x := by
  rw [planarMoment_def]
  simp_rw [pow_one]
  change RCLike.im (∫ x : Vec2, TauCeti.PDE.e2C x * (f x : ℂ)) = _
  rw [← integral_im hf]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change (TauCeti.PDE.e2C x * (f x : ℂ)).im = x 1 * f x
  simp

/-- **Moment vanishing under `N`-fold rotational symmetry**: if `f` is `N`-fold symmetric
(`IsNFoldSymm N f`) with `0 < N`, then `planarMoment k f = 0` for every positive integer `k` not
divisible by `N` (`0 < k`, `¬ N ∣ k`). -/
theorem planarMoment_of_isNFoldSymm {N k : ℕ} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hN : 0 < N) (hk : 0 < k) (hndvd : ¬ N ∣ k) (hf : IsNFoldSymm N f) :
    planarMoment k f = 0 := by
  set θ : ℝ := 2 * Real.pi / N
  set ζ : ℂ := Complex.exp (θ * Complex.I)
  have hrot_eq : planarMoment k f = ζ ^ k * planarMoment k f := by
    calc planarMoment k f
        = ∫ x : Vec2, (TauCeti.PDE.e2C (planarRot θ x)) ^ k *
            (f (planarRot θ x) : ℂ) := by
          symm
          exact integral_comp_linearIsometryEquiv_self (planarRot θ)
            (fun y : Vec2 ↦ (TauCeti.PDE.e2C y) ^ k * (f y : ℂ))
      _ = ∫ x : Vec2, ζ ^ k * ((TauCeti.PDE.e2C x) ^ k * (f x : ℂ)) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [e2C_planarRot, hf x, mul_pow, mul_assoc]
      _ = ζ ^ k * planarMoment k f := by
          rw [integral_const_mul, planarMoment_def]
  have hζ_ne : ζ ^ k ≠ 1 := by
    intro h1
    have hexp : Complex.exp (((k : ℂ) * θ) * Complex.I) = 1 := by
      simpa [ζ, ← Complex.exp_nat_mul, mul_assoc] using h1
    rw [Complex.exp_eq_one_iff] at hexp
    obtain ⟨n, hn⟩ := hexp
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have him := congrArg Complex.im hn
    have hre_k : ((k : ℂ) * θ).im = 0 := by simp
    have hre_n : ((n : ℂ) * (2 * Real.pi)).im = 0 := by simp
    have him' : ((k : ℂ) * θ).re = ((n : ℂ) * (2 * Real.pi)).re := by
      simpa [Complex.mul_im, hre_k, hre_n] using him
    have hkn_real : (k : ℝ) * (2 * Real.pi / N) = (n : ℝ) * (2 * Real.pi) := by
      simpa [θ] using him'
    have hkn : (k : ℝ) = n * N := by
      field_simp [hN_ne] at hkn_real ⊢
      linarith
    have hn_nonneg : (0 : ℤ) ≤ n := by
      by_contra hn_neg
      push Not at hn_neg
      have hn_le : n ≤ -1 := Int.le_sub_one_of_lt hn_neg
      have hn_real : (n : ℝ) ≤ -1 := by exact_mod_cast hn_le
      have hk_nonpos : (k : ℝ) ≤ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      linarith
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hn_nonneg
    subst hm
    have hk_eq : k = N * m := by
      have hreal : (k : ℝ) = ((N * m : ℕ) : ℝ) := by
        push_cast at hkn ⊢
        linarith
      exact Nat.cast_injective hreal
    exact hndvd ⟨m, hk_eq⟩
  have hzero : (1 - ζ ^ k) * planarMoment k f = 0 := by
    linear_combination hrot_eq
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hζ_ne.symm)

/-- **Vanishing of the imaginary part of moments under axis reflection symmetry**:
if `f` is even in the second coordinate (`IsEvenSecondCoord f`), then
`(planarMoment k f).im = 0`. -/
theorem planarMoment_im_eq_zero_of_isEvenSecondCoord {k : ℕ}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : IsEvenSecondCoord f) :
    (planarMoment k f).im = 0 := by
  have hconj : starRingEnd ℂ (planarMoment k f) = planarMoment k f := by
    calc starRingEnd ℂ (planarMoment k f)
        = ∫ x : Vec2, starRingEnd ℂ ((TauCeti.PDE.e2C x) ^ k * (f x : ℂ)) := by
          rw [planarMoment_def, ← integral_conj]
      _ = ∫ x : Vec2, (TauCeti.PDE.e2C (TauCeti.PDE.reflectAxis1ₗᵢ x)) ^ k *
            (f (TauCeti.PDE.reflectAxis1ₗᵢ x) : ℂ) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only
          have he2c : TauCeti.PDE.e2C (TauCeti.PDE.reflectAxis1ₗᵢ x) =
              starRingEnd ℂ (TauCeti.PDE.e2C x) := by
            apply Complex.ext <;> simp
          rw [he2c, hf x, map_mul, map_pow, Complex.conj_ofReal]
      _ = planarMoment k f := by
          exact integral_comp_linearIsometryEquiv_self TauCeti.PDE.reflectAxis1ₗᵢ
            (fun y : Vec2 ↦ (TauCeti.PDE.e2C y) ^ k * (f y : ℂ))
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

/-- Planar angular impulse `L(f) = ∫ x, ‖x‖ ^ 2 * f(x)` of a scalar field
`f : EuclideanSpace ℝ (Fin 2) → ℝ`. -/
def planarAngularImpulse (f : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 * f x

/-- Definitional formula for `planarAngularImpulse`. -/
theorem planarAngularImpulse_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    planarAngularImpulse f = ∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 * f x := by
  rw [planarAngularImpulse]

/-- Rotational invariance of the angular impulse: `L(f ∘ Q) = L(f)` for every linear isometry
equivalence `Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
theorem planarAngularImpulse_comp_linearIsometryEquiv
    (Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    planarAngularImpulse (f ∘ Q) = planarAngularImpulse f := by
  rw [planarAngularImpulse_def, planarAngularImpulse_def]
  have h :
      (fun x : Vec2 ↦ ‖x‖ ^ 2 * (f ∘ Q) x) =
        fun x : Vec2 ↦ ‖Q x‖ ^ 2 * f (Q x) := funext fun x ↦ by
    simp [Function.comp_apply, Q.norm_map]
  rw [h]
  exact integral_comp_linearIsometryEquiv_self Q (fun y : Vec2 ↦ ‖y‖ ^ 2 * f y)

/-- Planar logarithmic Newtonian potential
`Ψ[f](x) = (2 * π)⁻¹ * ∫ y, Real.log ‖x - y‖ * f(y)` on `EuclideanSpace ℝ (Fin 2)`. -/
def planarLogPotential (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ y : EuclideanSpace ℝ (Fin 2), Real.log ‖x - y‖ * f y

/-- Definitional formula for `planarLogPotential`. -/
theorem planarLogPotential_def (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarLogPotential f x =
      (2 * Real.pi)⁻¹ * ∫ y : EuclideanSpace ℝ (Fin 2), Real.log ‖x - y‖ * f y := by
  rw [planarLogPotential]

/-- Evaluation formula for `planarLogPotential`. -/
@[simp, grind =]
theorem planarLogPotential_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarLogPotential f x =
      (2 * Real.pi)⁻¹ * ∫ y : EuclideanSpace ℝ (Fin 2), Real.log ‖x - y‖ * f y := by
  rw [planarLogPotential]

/-- **Bridge to `TauCeti.planarNewtonianKernel`**: for every scalar field `f` and `x ∈ ℝ²`,
`planarLogPotential f x = ∫ y, -TauCeti.planarNewtonianKernel (TauCeti.PDE.e2C (x - y)) * f y`.
Since `planarNewtonianKernel z = -(2 * π)⁻¹ * log ‖z‖` is the fundamental solution for `-Δ`,
`-planarLogPotential f` satisfies `-Δ (-planarLogPotential f) = f` (so
`Δ (planarLogPotential f) = f`). -/
theorem planarLogPotential_eq_integral_planarNewtonianKernel
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarLogPotential f x =
      ∫ y : EuclideanSpace ℝ (Fin 2),
        -TauCeti.planarNewtonianKernel (TauCeti.PDE.e2C (x - y)) * f y := by
  rw [planarLogPotential_def, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [TauCeti.planarNewtonianKernel_def, TauCeti.PDE.e2C.norm_map]
  ring

end PlanarMomentsAndPotential

/-! ### Section 4: Rotating-frame planar vorticity equation and witnesses -/

section RotatingPlanarVorticity

/-- Classical rotating-frame 2D vorticity transport predicate on a time set `I ⊆ ℝ` with kinematic
viscosity `ν : ℝ` and angular velocity `α' : ℝ → ℝ`:
for all `(t, x) ∈ I × ℝ²`, `vort (·) x` is differentiable at `t`, `vort t` is `C²` at `x`,
`ψ t` is differentiable at `x`, and
`∂_t ω(t, x) + {ψ(t, ·) - (α'(t) / 2) * |·|², ω(t, ·)}(x) = ν * Δ ω(t, ·)(x)`. -/
def IsRotatingPlanarVorticity (ν : ℝ) (α' : ℝ → ℝ) (I : Set ℝ)
    (vort ψ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin 2),
    DifferentiableAt ℝ (fun s ↦ vort s x) t ∧
    ContDiffAt ℝ 2 (vort t) x ∧
    DifferentiableAt ℝ (ψ t) x ∧
    deriv (fun s ↦ vort s x) t +
      planarPoisson (fun y ↦ ψ t y - (α' t / 2) * ‖y‖ ^ 2) (vort t) x =
      ν * Laplacian.laplacian (vort t) x

/-- Definitional formula for `IsRotatingPlanarVorticity`. -/
theorem IsRotatingPlanarVorticity_def (ν : ℝ) (α' : ℝ → ℝ) (I : Set ℝ)
    (vort ψ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsRotatingPlanarVorticity ν α' I vort ψ ↔
      ∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin 2),
        DifferentiableAt ℝ (fun s ↦ vort s x) t ∧
        ContDiffAt ℝ 2 (vort t) x ∧
        DifferentiableAt ℝ (ψ t) x ∧
        deriv (fun s ↦ vort s x) t +
          planarPoisson (fun y ↦ ψ t y - (α' t / 2) * ‖y‖ ^ 2) (vort t) x =
          ν * Laplacian.laplacian (vort t) x :=
  Iff.rfl

/-- Characterization of `IsRotatingPlanarVorticity`. -/
@[grind =]
theorem IsRotatingPlanarVorticity_iff (ν : ℝ) (α' : ℝ → ℝ) (I : Set ℝ)
    (vort ψ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsRotatingPlanarVorticity ν α' I vort ψ ↔
      ∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin 2),
        DifferentiableAt ℝ (fun s ↦ vort s x) t ∧
        ContDiffAt ℝ 2 (vort t) x ∧
        DifferentiableAt ℝ (ψ t) x ∧
        deriv (fun s ↦ vort s x) t +
          planarPoisson (fun y ↦ ψ t y - (α' t / 2) * ‖y‖ ^ 2) (vort t) x =
          ν * Laplacian.laplacian (vort t) x :=
  Iff.rfl

/-- **Positive witness (radial Gaussian / smooth profile in the inviscid rotating frame)**:
any smooth radial vorticity `ω(t, x) = φ(‖x‖²)` with `φ ∈ C²(ℝ)` is an exact stationary solution
of the inviscid rotating-frame vorticity equation (`ν = 0`) for *any* angular velocity `α'(t)` and
*any* radial streamfunction `ψ(t, x) = χ(t, ‖x‖²)`, because `{|·|², |·|²} = 0` and gradients of
radial functions are collinear with `x`. -/
theorem isRotatingPlanarVorticity_inviscid_radial
    (α' : ℝ → ℝ) (I : Set ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {χ : ℝ → ℝ → ℝ} (hχ : ∀ t ∈ I, ContDiff ℝ 2 (χ t)) :
    IsRotatingPlanarVorticity 0 α' I
      (fun _ x ↦ φ (‖x‖ ^ 2)) (fun t x ↦ χ t (‖x‖ ^ 2)) := by
  intro t ht x
  refine ⟨differentiableAt_const _,
    (hφ.comp (contDiff_id.norm_sq ℝ)).contDiffAt,
    ((hχ t ht).comp (contDiff_id.norm_sq ℝ)).differentiable (by norm_num) x, ?_⟩
  have hdt : deriv (fun _ : ℝ ↦ φ (‖x‖ ^ 2)) t = 0 := deriv_const t _
  have hsq : HasGradientAt (fun y : Vec2 ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
    simpa using TauCeti.hasGradientAt_mul_norm_sq_add (E := Vec2) 2 0 x
  have hgrad_vort : gradient (fun y : Vec2 ↦ φ (‖y‖ ^ 2)) x =
      (2 * deriv φ (‖x‖ ^ 2)) • x := by
    have hg : HasGradientAt (fun y : Vec2 ↦ φ (‖y‖ ^ 2))
        (deriv φ (‖x‖ ^ 2) • ((2 : ℝ) • x)) x :=
      HasDerivAt.comp_hasGradientAt (g := fun y : Vec2 ↦ ‖y‖ ^ 2) (x := x)
        (hφ.differentiable (by norm_num) (‖x‖ ^ 2)).hasDerivAt hsq
    rw [hg.gradient, smul_smul, mul_comm]
  have hgrad_eff : gradient (fun y : Vec2 ↦ χ t (‖y‖ ^ 2) - (α' t / 2) * ‖y‖ ^ 2) x =
      (2 * deriv (χ t) (‖x‖ ^ 2) - α' t) • x := by
    have h1 : HasGradientAt (fun y : Vec2 ↦ χ t (‖y‖ ^ 2))
        (deriv (χ t) (‖x‖ ^ 2) • ((2 : ℝ) • x)) x :=
      HasDerivAt.comp_hasGradientAt (g := fun y : Vec2 ↦ ‖y‖ ^ 2) (x := x)
        ((hχ t ht).differentiable (by norm_num) (‖x‖ ^ 2)).hasDerivAt hsq
    have h2 : HasGradientAt (fun y : Vec2 ↦ (α' t / 2) * ‖y‖ ^ 2) (α' t • x) x := by
      simpa using TauCeti.hasGradientAt_mul_norm_sq_add (E := Vec2) (α' t) 0 x
    have hsub := TauCeti.gradient_sub h1.differentiableAt h2.differentiableAt
    rw [h1.gradient, h2.gradient] at hsub
    change gradient ((fun y : Vec2 ↦ χ t (‖y‖ ^ 2)) - fun y : Vec2 ↦ (α' t / 2) * ‖y‖ ^ 2) x = _
    rw [hsub]
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hpb : planarPoisson (fun y ↦ χ t (‖y‖ ^ 2) - (α' t / 2) * ‖y‖ ^ 2)
      (fun y ↦ φ (‖y‖ ^ 2)) x = 0 := by
    simp only [planarPoisson_def, hgrad_eff, hgrad_vort, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hdt, hpb, add_zero, zero_mul]

/-- **Concrete nontrivial positive witness**: the Gaussian vortex `ω(t, x) = exp(-‖x‖²)` with
streamfunction `ψ(t, x) = ‖x‖²` is a nonzero, `N`-fold symmetric (`∀ N`), reflection-even
(`IsEvenSecondCoord`) global solution of `IsRotatingPlanarVorticity 0 α' univ` for any angular
velocity `α'`. -/
theorem exists_nontrivial_isRotatingPlanarVorticity (α' : ℝ → ℝ) :
    ∃ vort ψ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ,
      IsRotatingPlanarVorticity 0 α' univ vort ψ ∧
      vort 0 0 ≠ 0 ∧
      (∀ N t, IsNFoldSymm N (vort t)) ∧
      (∀ t, IsEvenSecondCoord (vort t)) := by
  refine ⟨fun _ x ↦ Real.exp (-‖x‖ ^ 2), fun _ x ↦ ‖x‖ ^ 2, ?_, ?_, ?_, ?_⟩
  · have hφ : ContDiff ℝ 2 (fun r : ℝ ↦ Real.exp (-r)) :=
      Real.contDiff_exp.comp contDiff_neg
    have hχ : ∀ _t ∈ (univ : Set ℝ), ContDiff ℝ 2 (fun r : ℝ ↦ r) := fun _ _ ↦ contDiff_id
    simpa [neg_sq] using isRotatingPlanarVorticity_inviscid_radial α' univ hφ hχ
  · simp
  · intro N _
    exact IsNFoldSymm.of_isRadial
      (Function.isRadial_iff_comp_linearIsometryEquiv _ |>.mpr fun g ↦ by
        ext x; simp [Function.comp_apply, g.norm_map]) N
  · intro _
    exact IsEvenSecondCoord.of_isRadial
      (Function.isRadial_iff_comp_linearIsometryEquiv _ |>.mpr fun g ↦ by
        ext x; simp [Function.comp_apply, g.norm_map])

/-- **Negative witness (nonzero angular velocity breaking non-radial stationary vorticity)**:
the linear vorticity `ω(t, x) = x₀` with zero streamfunction `ψ = 0` fails
`IsRotatingPlanarVorticity ν α' {t}` whenever `α'(t) ≠ 0`, since
`{-(α'(t)/2)|·|², x₀}(x) = α'(t) x₁` is nonzero at `x = e₁` while `∂_t ω = 0` and `Δ ω = 0`. -/
theorem not_isRotatingPlanarVorticity_coord_zero
    (ν : ℝ) {α' : ℝ → ℝ} {t : ℝ} (hα : α' t ≠ 0) :
    ¬ IsRotatingPlanarVorticity ν α' {t} (fun _ x ↦ x 0) (fun _ _ ↦ 0) := by
  intro h
  have heq := (h t (Set.mem_singleton t) (EuclideanSpace.single 1 (1 : ℝ))).2.2.2
  have hdt : deriv (fun _ : ℝ ↦ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0) t = 0 :=
    deriv_const t _
  have hlap : Laplacian.laplacian (fun y : Vec2 ↦ y 0) (EuclideanSpace.single 1 (1 : ℝ)) = 0 := by
    rw [TauCeti.laplacian_eq_traceL]
    have h1 : fderiv ℝ (fun y : Vec2 ↦ y 0) =
        fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : Vec2 →L[ℝ] ℝ) := funext fun y ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.fderiv
    have h2 : fderiv ℝ (fderiv ℝ (fun y : Vec2 ↦ y 0))
        (EuclideanSpace.single 1 (1 : ℝ)) = 0 := by
      rw [h1]
      exact fderiv_const_apply _
    rw [h2, map_zero]
  have hpb : planarPoisson (fun y : Vec2 ↦ (0 : ℝ) - (α' t / 2) * ‖y‖ ^ 2)
      (fun y : Vec2 ↦ y 0) (EuclideanSpace.single 1 (1 : ℝ)) = α' t := by
    have hfun : (fun y : Vec2 ↦ (0 : ℝ) - (α' t / 2) * ‖y‖ ^ 2) =
        (-(α' t / 2)) • (fun y : Vec2 ↦ ‖y‖ ^ 2) := funext fun y ↦ by
      simp [Pi.smul_apply, smul_eq_mul]
    rw [hfun, planarPoisson_smul_left, planarPoisson_norm_sq_eq, gradient_coord_proj 0]
    simp
  rw [hdt, hpb, hlap, zero_add, mul_zero] at heq
  exact hα heq

end RotatingPlanarVorticity

end PaperLib.PlanarVorticity

end
