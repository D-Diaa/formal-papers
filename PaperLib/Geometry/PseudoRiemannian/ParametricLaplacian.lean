module

public import PaperLib.Geometry.PseudoRiemannian.ParametricHypersurface

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Coordinate Laplace--Beltrami Operator for Parametric Maps

General-dimension coordinate Laplace--Beltrami operator for a metric matrix field
`g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ` and for the induced metric `firstFundForm ε Ψ`
of a parametric map `Ψ : (Fin n → ℝ) → Fin m → ℝ` in pseudo-Euclidean space
$E_\varepsilon^m = (\mathbb{R}^m, \langle \cdot, \cdot \rangle_\varepsilon)$, built directly on
`PaperLib.Geometry.PseudoRiemannian.ParametricHypersurface`.

We develop the inverse first fundamental form (`PaperLib.PseudoEuclidean.invFirstFundForm`), the
adjugate-weighted coordinate flux (`PaperLib.PseudoEuclidean.adjFlux`), the coordinate
Laplace--Beltrami operators (`PaperLib.PseudoEuclidean.matrixLaplaceBeltrami` and
`PaperLib.PseudoEuclidean.coordLaplaceBeltrami`), the adjugate-flux quotient formula valid for
both positive and negative metric determinants, and the $3$-dimensional bordered-diagonal
specialization.

## Main definitions

- `PaperLib.PseudoEuclidean.invFirstFundForm`: inverse first fundamental form matrix
  `(firstFundForm ε Ψ x)⁻¹`.
- `PaperLib.PseudoEuclidean.adjFlux`: adjugate-weighted coordinate flux
  `∑ j, (g x).adjugate i j * coordPartialScalar j f x`.
- `PaperLib.PseudoEuclidean.matrixLaplaceBeltrami`: coordinate Laplace--Beltrami operator of a
  metric matrix field `g`.
- `PaperLib.PseudoEuclidean.coordLaplaceBeltrami`: coordinate Laplace--Beltrami operator of a
  parametric map `Ψ` in `(ℝ^m, ⟨·, ·⟩_ε)`.

## Main results

- `PaperLib.PseudoEuclidean.invFirstFundForm_def`,
  `PaperLib.PseudoEuclidean.invFirstFundForm_apply`,
  `PaperLib.PseudoEuclidean.isSymm_invFirstFundForm`,
  `PaperLib.PseudoEuclidean.firstFundForm_mul_invFirstFundForm`,
  `PaperLib.PseudoEuclidean.invFirstFundForm_mul_firstFundForm`
- `PaperLib.PseudoEuclidean.adjFlux_def`, `PaperLib.PseudoEuclidean.adjFlux_apply`,
  `PaperLib.PseudoEuclidean.adjFlux_const`, `PaperLib.PseudoEuclidean.adjFlux_zero`,
  `PaperLib.PseudoEuclidean.adjFlux_neg`, `PaperLib.PseudoEuclidean.adjFlux_smul`,
  `PaperLib.PseudoEuclidean.adjFlux_add`, `PaperLib.PseudoEuclidean.adjFlux_sub`,
  `PaperLib.PseudoEuclidean.adjFlux_congr_of_nhds`
- `PaperLib.PseudoEuclidean.matrixLaplaceBeltrami_def`,
  `PaperLib.PseudoEuclidean.matrixLaplaceBeltrami_apply`,
  `PaperLib.PseudoEuclidean.matrixLaplaceBeltrami_const`,
  `PaperLib.PseudoEuclidean.matrixLaplaceBeltrami_zero`,
  `PaperLib.PseudoEuclidean.matrixLaplaceBeltrami_neg`,
  `PaperLib.PseudoEuclidean.matrixLaplaceBeltrami_smul`,
  `PaperLib.PseudoEuclidean.matrixLaplaceBeltrami_add`,
  `PaperLib.PseudoEuclidean.matrixLaplaceBeltrami_congr_of_nhds`,
  `PaperLib.PseudoEuclidean.matrixLaplaceBeltrami_congr_metric_of_nhds`
- `PaperLib.PseudoEuclidean.coordLaplaceBeltrami_def`,
  `PaperLib.PseudoEuclidean.coordLaplaceBeltrami_apply`,
  `PaperLib.PseudoEuclidean.coordLaplaceBeltrami_const`,
  `PaperLib.PseudoEuclidean.coordLaplaceBeltrami_zero`,
  `PaperLib.PseudoEuclidean.coordLaplaceBeltrami_neg`,
  `PaperLib.PseudoEuclidean.coordLaplaceBeltrami_smul`,
  `PaperLib.PseudoEuclidean.coordLaplaceBeltrami_add`,
  `PaperLib.PseudoEuclidean.coordLaplaceBeltrami_congr_of_nhds`,
  `PaperLib.PseudoEuclidean.coordLaplaceBeltrami_congr_map_of_nhds`
- `PaperLib.PseudoEuclidean.matrixLaplaceBeltrami_eq_adjugate_of_hasDerivAt`,
  `PaperLib.PseudoEuclidean.matrixLaplaceBeltrami_eq_adjugate`,
  `PaperLib.PseudoEuclidean.coordLaplaceBeltrami_eq_adjugate_of_hasDerivAt`,
  `PaperLib.PseudoEuclidean.coordLaplaceBeltrami_eq_adjugate`
- `PaperLib.PseudoEuclidean.adjFlux_fin3_borderedDiag`,
  `PaperLib.PseudoEuclidean.adjFlux_firstFundForm_fin3_borderedDiag`

## References

- J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer New York, 2012.
  DOI: `10.1007/978-1-4419-9982-5`.
- K. L. Duggal and A. Bejancu, *Lightlike Submanifolds of Semi-Riemannian Manifolds and
  Applications*, Springer, 1996. DOI: `10.1007/978-94-017-2089-2`.
- T. Takahashi, *Minimal immersions of Riemannian manifolds*, J. Math. Soc. Japan **18** (1966),
  no. 4, 380--385. DOI: `10.2969/jmsj/01840380`.
- S.-Y. Cheng and S.-T. Yau, *Maximal space-like hypersurfaces in the Lorentz-Minkowski spaces*,
  Ann. of Math. (2) **104** (1976), no. 3, 407--419. DOI: `10.2307/1970963`.
-/

public section

open PseudoEuclidean

namespace PaperLib.PseudoEuclidean

private lemma tendsto_update_nhds {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    Filter.Tendsto (fun t : ℝ ↦ Function.update x i t) (nhds (x i)) (nhds x) := by
  have hcont : Continuous (fun t : ℝ ↦ Function.update x i t) := continuous_pi fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa using continuous_id'
    · simpa [hji] using continuous_const
  simpa [Function.update_eq_self] using hcont.tendsto (x i)

section InverseFirstFundForm
variable {n m : ℕ}

section ExplicitInvFirstForm
variable (ε : Fin m → ℝ) (Ψ : (Fin n → ℝ) → Fin m → ℝ) (x : Fin n → ℝ)

/-- Inverse first fundamental form matrix `(firstFundForm ε Ψ x)⁻¹`. -/
noncomputable def invFirstFundForm : Matrix (Fin n) (Fin n) ℝ :=
  (firstFundForm ε Ψ x)⁻¹

/-- Definitional unfolding of `PaperLib.PseudoEuclidean.invFirstFundForm`. -/
theorem invFirstFundForm_def : invFirstFundForm ε Ψ x = (firstFundForm ε Ψ x)⁻¹ := by rfl

/-- Entrywise evaluation of `PaperLib.PseudoEuclidean.invFirstFundForm`. -/
@[grind =] theorem invFirstFundForm_apply (i j : Fin n) :
    invFirstFundForm ε Ψ x i j = (firstFundForm ε Ψ x)⁻¹ i j := by rfl

/-- Symmetry of `PaperLib.PseudoEuclidean.invFirstFundForm`. -/
theorem isSymm_invFirstFundForm : (invFirstFundForm ε Ψ x).IsSymm :=
  (isSymm_firstFundForm ε Ψ x).inv
end ExplicitInvFirstForm

section InvFirstFormAPI
variable {ε : Fin m → ℝ} {Ψ : (Fin n → ℝ) → Fin m → ℝ} {x : Fin n → ℝ}

/-- Right inverse identity `firstFundForm ε Ψ x * invFirstFundForm ε Ψ x = 1` when
`(firstFundForm ε Ψ x).det ≠ 0`. -/
theorem firstFundForm_mul_invFirstFundForm (hdet : (firstFundForm ε Ψ x).det ≠ 0) :
    firstFundForm ε Ψ x * invFirstFundForm ε Ψ x = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)

/-- Left inverse identity `invFirstFundForm ε Ψ x * firstFundForm ε Ψ x = 1` when
`(firstFundForm ε Ψ x).det ≠ 0`. -/
theorem invFirstFundForm_mul_firstFundForm (hdet : (firstFundForm ε Ψ x).det ≠ 0) :
    invFirstFundForm ε Ψ x * firstFundForm ε Ψ x = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
end InvFirstFormAPI
end InverseFirstFundForm

section AdjugateFlux
variable {n : ℕ}

section ExplicitAdjFlux
variable (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)

/-- Adjugate-weighted coordinate flux `∑ j, (g x).adjugate i j * coordPartialScalar j f x`. -/
noncomputable def adjFlux (i : Fin n) : ℝ :=
  ∑ j : Fin n, (g x).adjugate i j * coordPartialScalar j f x

/-- Definitional unfolding of `PaperLib.PseudoEuclidean.adjFlux`. -/
theorem adjFlux_def (i : Fin n) :
    adjFlux g f x i = ∑ j : Fin n, (g x).adjugate i j * coordPartialScalar j f x := by rfl

/-- Evaluation formula for `PaperLib.PseudoEuclidean.adjFlux`. -/
@[grind =] theorem adjFlux_apply (i : Fin n) :
    adjFlux g f x i = ∑ j : Fin n, (g x).adjugate i j * coordPartialScalar j f x := by rfl

/-- Vanishing of `PaperLib.PseudoEuclidean.adjFlux` on a constant scalar function. -/
theorem adjFlux_const (c : ℝ) (i : Fin n) :
    adjFlux g (fun _ ↦ c) x i = 0 := by
  simp [adjFlux_apply]

/-- Vanishing of `PaperLib.PseudoEuclidean.adjFlux` on the zero function. -/
@[grind =] theorem adjFlux_zero (i : Fin n) :
    adjFlux g (0 : (Fin n → ℝ) → ℝ) x i = 0 :=
  adjFlux_const g x 0 i

/-- Negation equivariance of `PaperLib.PseudoEuclidean.adjFlux`. -/
theorem adjFlux_neg (i : Fin n) :
    adjFlux g (fun y ↦ -f y) x i = -adjFlux g f x i := by
  simp [adjFlux_apply, coordPartialScalar_neg, Finset.sum_neg_distrib]

/-- Scalar homogeneity of `PaperLib.PseudoEuclidean.adjFlux`. -/
theorem adjFlux_smul (c : ℝ) (i : Fin n) :
    adjFlux g (fun y ↦ c * f y) x i = c * adjFlux g f x i := by
  simp only [adjFlux_apply, coordPartialScalar_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring
end ExplicitAdjFlux

section AdjFluxAPI
variable {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {f₁ f₂ : (Fin n → ℝ) → ℝ}
  {x : Fin n → ℝ} {i : Fin n}

/-- Additivity of `PaperLib.PseudoEuclidean.adjFlux` for slice-differentiable scalar functions. -/
theorem adjFlux_add
    (hf₁ : ∀ j : Fin n, DifferentiableAt ℝ (fun t ↦ f₁ (Function.update x j t)) (x j))
    (hf₂ : ∀ j : Fin n, DifferentiableAt ℝ (fun t ↦ f₂ (Function.update x j t)) (x j)) :
    adjFlux g (fun y ↦ f₁ y + f₂ y) x i = adjFlux g f₁ x i + adjFlux g f₂ x i := by
  simp only [adjFlux_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coordPartialScalar_add (hf₁ j) (hf₂ j), mul_add]

/-- Subtractivity of `PaperLib.PseudoEuclidean.adjFlux` for slice-differentiable scalar
functions. -/
theorem adjFlux_sub
    (hf₁ : ∀ j : Fin n, DifferentiableAt ℝ (fun t ↦ f₁ (Function.update x j t)) (x j))
    (hf₂ : ∀ j : Fin n, DifferentiableAt ℝ (fun t ↦ f₂ (Function.update x j t)) (x j)) :
    adjFlux g (fun y ↦ f₁ y - f₂ y) x i = adjFlux g f₁ x i - adjFlux g f₂ x i := by
  simp only [adjFlux_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coordPartialScalar_sub (hf₁ j) (hf₂ j), mul_sub]

/-- Congruence of `PaperLib.PseudoEuclidean.adjFlux` under agreement on a neighborhood of `x`. -/
theorem adjFlux_congr_of_nhds (hf : f₁ =ᶠ[nhds x] f₂) :
    adjFlux g f₁ x i = adjFlux g f₂ x i := by
  simp only [adjFlux_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [coordPartialScalar_congr_of_nhds hf]
end AdjFluxAPI
end AdjugateFlux

section CoordinateLaplaceBeltrami

section MatrixLaplace
variable {n : ℕ}

section ExplicitMatrixLaplace
variable (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)

/-- Coordinate Laplace--Beltrami operator of a metric matrix field `g`:
`(√|det g(x)|)⁻¹ * ∑ i, ∂_i (y ↦ √|det g(y)| * ∑ j, (g y)⁻¹ i j * ∂_j f(y))(x)`. -/
noncomputable def matrixLaplaceBeltrami : ℝ :=
  (Real.sqrt |(g x).det|)⁻¹ *
    ∑ i : Fin n, coordPartialScalar i
      (fun y ↦ Real.sqrt |(g y).det| * ∑ j : Fin n, (g y)⁻¹ i j * coordPartialScalar j f y) x

/-- Definitional unfolding of `PaperLib.PseudoEuclidean.matrixLaplaceBeltrami`. -/
theorem matrixLaplaceBeltrami_def :
    matrixLaplaceBeltrami g f x = (Real.sqrt |(g x).det|)⁻¹ *
      ∑ i : Fin n, coordPartialScalar i
        (fun y ↦ Real.sqrt |(g y).det| * ∑ j : Fin n, (g y)⁻¹ i j * coordPartialScalar j f y) x :=
  by rfl

/-- Evaluation formula for `PaperLib.PseudoEuclidean.matrixLaplaceBeltrami`. -/
@[grind =] theorem matrixLaplaceBeltrami_apply :
    matrixLaplaceBeltrami g f x = (Real.sqrt |(g x).det|)⁻¹ *
      ∑ i : Fin n, coordPartialScalar i
        (fun y ↦ Real.sqrt |(g y).det| * ∑ j : Fin n, (g y)⁻¹ i j * coordPartialScalar j f y) x :=
  by rfl

/-- Vanishing of `PaperLib.PseudoEuclidean.matrixLaplaceBeltrami` on a constant scalar
function. -/
theorem matrixLaplaceBeltrami_const (c : ℝ) :
    matrixLaplaceBeltrami g (fun _ ↦ c) x = 0 := by
  simp [matrixLaplaceBeltrami_apply]

/-- Vanishing of `PaperLib.PseudoEuclidean.matrixLaplaceBeltrami` on the zero function. -/
@[grind =] theorem matrixLaplaceBeltrami_zero :
    matrixLaplaceBeltrami g (0 : (Fin n → ℝ) → ℝ) x = 0 :=
  matrixLaplaceBeltrami_const g x 0

/-- Negation equivariance of `PaperLib.PseudoEuclidean.matrixLaplaceBeltrami`. -/
theorem matrixLaplaceBeltrami_neg :
    matrixLaplaceBeltrami g (fun y ↦ -f y) x = -matrixLaplaceBeltrami g f x := by
  simp only [matrixLaplaceBeltrami_apply, coordPartialScalar_neg, mul_neg, Finset.sum_neg_distrib]

/-- Scalar homogeneity of `PaperLib.PseudoEuclidean.matrixLaplaceBeltrami`. -/
theorem matrixLaplaceBeltrami_smul (c : ℝ) :
    matrixLaplaceBeltrami g (fun y ↦ c * f y) x = c * matrixLaplaceBeltrami g f x := by
  simp only [matrixLaplaceBeltrami_apply, coordPartialScalar_smul]
  have hsmul : ∀ i : Fin n,
      coordPartialScalar i (fun y ↦ Real.sqrt |(g y).det| *
          ∑ j : Fin n, (g y)⁻¹ i j * (c * coordPartialScalar j f y)) x =
        c * coordPartialScalar i (fun y ↦ Real.sqrt |(g y).det| *
          ∑ j : Fin n, (g y)⁻¹ i j * coordPartialScalar j f y) x := fun i ↦ by
    have hfun : (fun y ↦ Real.sqrt |(g y).det| *
          ∑ j : Fin n, (g y)⁻¹ i j * (c * coordPartialScalar j f y)) =
        fun y ↦ c * (Real.sqrt |(g y).det| *
          ∑ j : Fin n, (g y)⁻¹ i j * coordPartialScalar j f y) := by
      ext y
      have hcon : (∑ j : Fin n, (g y)⁻¹ i j * (c * coordPartialScalar j f y)) =
          c * ∑ j : Fin n, (g y)⁻¹ i j * coordPartialScalar j f y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hcon]; ring
    rw [hfun, coordPartialScalar_smul]
  simp_rw [hsmul, ← Finset.mul_sum]
  ring
end ExplicitMatrixLaplace

section MatrixLaplaceAPI
variable {g g₁ g₂ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {f f₁ f₂ : (Fin n → ℝ) → ℝ}
  {x : Fin n → ℝ}

/-- Additivity of `PaperLib.PseudoEuclidean.matrixLaplaceBeltrami` when `f₁`, `f₂` are
slice-differentiable near `x` and their weighted coordinate fluxes are slice-differentiable
at `x`. -/
theorem matrixLaplaceBeltrami_add
    (hf₁ : ∀ᶠ y in nhds x, ∀ j : Fin n,
      DifferentiableAt ℝ (fun t ↦ f₁ (Function.update y j t)) (y j))
    (hf₂ : ∀ᶠ y in nhds x, ∀ j : Fin n,
      DifferentiableAt ℝ (fun t ↦ f₂ (Function.update y j t)) (y j))
    (hflux₁ : ∀ i : Fin n, DifferentiableAt ℝ
      (fun t ↦ Real.sqrt |(g (Function.update x i t)).det| *
        ∑ j : Fin n, (g (Function.update x i t))⁻¹ i j *
          coordPartialScalar j f₁ (Function.update x i t)) (x i))
    (hflux₂ : ∀ i : Fin n, DifferentiableAt ℝ
      (fun t ↦ Real.sqrt |(g (Function.update x i t)).det| *
        ∑ j : Fin n, (g (Function.update x i t))⁻¹ i j *
          coordPartialScalar j f₂ (Function.update x i t)) (x i)) :
    matrixLaplaceBeltrami g (fun y ↦ f₁ y + f₂ y) x =
      matrixLaplaceBeltrami g f₁ x + matrixLaplaceBeltrami g f₂ x := by
  simp only [matrixLaplaceBeltrami_apply]
  have hsum : ∀ i : Fin n,
      coordPartialScalar i (fun y ↦ Real.sqrt |(g y).det| *
          ∑ j : Fin n, (g y)⁻¹ i j * coordPartialScalar j (fun z ↦ f₁ z + f₂ z) y) x =
        coordPartialScalar i (fun y ↦ Real.sqrt |(g y).det| *
            ∑ j : Fin n, (g y)⁻¹ i j * coordPartialScalar j f₁ y) x +
          coordPartialScalar i (fun y ↦ Real.sqrt |(g y).det| *
            ∑ j : Fin n, (g y)⁻¹ i j * coordPartialScalar j f₂ y) x := fun i ↦ by
    let flux₁ : (Fin n → ℝ) → ℝ := fun y ↦
      Real.sqrt |(g y).det| * ∑ j : Fin n, (g y)⁻¹ i j * coordPartialScalar j f₁ y
    let flux₂ : (Fin n → ℝ) → ℝ := fun y ↦
      Real.sqrt |(g y).det| * ∑ j : Fin n, (g y)⁻¹ i j * coordPartialScalar j f₂ y
    have hev : (fun t ↦ Real.sqrt |(g (Function.update x i t)).det| *
          ∑ j : Fin n, (g (Function.update x i t))⁻¹ i j *
            coordPartialScalar j (fun z ↦ f₁ z + f₂ z) (Function.update x i t)) =ᶠ[nhds (x i)]
        fun t ↦ flux₁ (Function.update x i t) + flux₂ (Function.update x i t) := by
      filter_upwards [(tendsto_update_nhds x i).eventually (hf₁.and hf₂)] with t ⟨ht₁, ht₂⟩
      have hcon : (∑ j : Fin n, (g (Function.update x i t))⁻¹ i j *
            coordPartialScalar j (fun z ↦ f₁ z + f₂ z) (Function.update x i t)) =
          (∑ j : Fin n, (g (Function.update x i t))⁻¹ i j *
            coordPartialScalar j f₁ (Function.update x i t)) +
          (∑ j : Fin n, (g (Function.update x i t))⁻¹ i j *
            coordPartialScalar j f₂ (Function.update x i t)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [coordPartialScalar_add (ht₁ j) (ht₂ j), mul_add]
      dsimp only [flux₁, flux₂]
      rw [hcon, mul_add]
    rw [coordPartialScalar_def, hev.deriv_eq]
    exact ((hflux₁ i).hasDerivAt.add (hflux₂ i).hasDerivAt).deriv
  simp_rw [hsum, Finset.sum_add_distrib, mul_add]

/-- Congruence of `PaperLib.PseudoEuclidean.matrixLaplaceBeltrami` under neighborhood agreement
of scalar functions `f₁ =ᶠ[nhds x] f₂`. -/
theorem matrixLaplaceBeltrami_congr_of_nhds (hf : f₁ =ᶠ[nhds x] f₂) :
    matrixLaplaceBeltrami g f₁ x = matrixLaplaceBeltrami g f₂ x := by
  simp only [matrixLaplaceBeltrami_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine coordPartialScalar_congr_of_eventuallyEq ?_
  filter_upwards [(tendsto_update_nhds x i).eventually hf.eventually_nhds] with t ht
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [coordPartialScalar_congr_of_nhds ht]

/-- Congruence of `PaperLib.PseudoEuclidean.matrixLaplaceBeltrami` under neighborhood agreement
of metric matrix fields `g₁ =ᶠ[nhds x] g₂`. -/
theorem matrixLaplaceBeltrami_congr_metric_of_nhds (hg : g₁ =ᶠ[nhds x] g₂) :
    matrixLaplaceBeltrami g₁ f x = matrixLaplaceBeltrami g₂ f x := by
  simp only [matrixLaplaceBeltrami_apply, hg.eq_of_nhds]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine coordPartialScalar_congr_of_eventuallyEq ?_
  filter_upwards [(tendsto_update_nhds x i).eventually hg] with t ht
  simp only [ht]
end MatrixLaplaceAPI
end MatrixLaplace

section CoordLaplace
variable {n m : ℕ}

section ExplicitCoordLaplace
variable (ε : Fin m → ℝ) (Ψ : (Fin n → ℝ) → Fin m → ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)

/-- Coordinate Laplace--Beltrami operator of a parametric map `Ψ : (Fin n → ℝ) → Fin m → ℝ` in
`(ℝ^m, ⟨·, ·⟩_ε)`: `matrixLaplaceBeltrami (firstFundForm ε Ψ) f x`. -/
noncomputable def coordLaplaceBeltrami : ℝ :=
  matrixLaplaceBeltrami (firstFundForm ε Ψ) f x

/-- Definitional unfolding of `PaperLib.PseudoEuclidean.coordLaplaceBeltrami`. -/
theorem coordLaplaceBeltrami_def :
    coordLaplaceBeltrami ε Ψ f x = matrixLaplaceBeltrami (firstFundForm ε Ψ) f x := by rfl

/-- Evaluation formula for `PaperLib.PseudoEuclidean.coordLaplaceBeltrami`. -/
@[grind =] theorem coordLaplaceBeltrami_apply :
    coordLaplaceBeltrami ε Ψ f x = (Real.sqrt |(firstFundForm ε Ψ x).det|)⁻¹ *
      ∑ i : Fin n, coordPartialScalar i
        (fun y ↦ Real.sqrt |(firstFundForm ε Ψ y).det| *
          ∑ j : Fin n, (firstFundForm ε Ψ y)⁻¹ i j * coordPartialScalar j f y) x := by rfl

/-- Vanishing of `PaperLib.PseudoEuclidean.coordLaplaceBeltrami` on a constant scalar function. -/
theorem coordLaplaceBeltrami_const (c : ℝ) :
    coordLaplaceBeltrami ε Ψ (fun _ ↦ c) x = 0 :=
  matrixLaplaceBeltrami_const (firstFundForm ε Ψ) x c

/-- Vanishing of `PaperLib.PseudoEuclidean.coordLaplaceBeltrami` on the zero function. -/
@[grind =] theorem coordLaplaceBeltrami_zero :
    coordLaplaceBeltrami ε Ψ (0 : (Fin n → ℝ) → ℝ) x = 0 :=
  coordLaplaceBeltrami_const ε Ψ x 0

/-- Negation equivariance of `PaperLib.PseudoEuclidean.coordLaplaceBeltrami`. -/
theorem coordLaplaceBeltrami_neg :
    coordLaplaceBeltrami ε Ψ (fun y ↦ -f y) x = -coordLaplaceBeltrami ε Ψ f x :=
  matrixLaplaceBeltrami_neg (firstFundForm ε Ψ) f x

/-- Scalar homogeneity of `PaperLib.PseudoEuclidean.coordLaplaceBeltrami`. -/
theorem coordLaplaceBeltrami_smul (c : ℝ) :
    coordLaplaceBeltrami ε Ψ (fun y ↦ c * f y) x = c * coordLaplaceBeltrami ε Ψ f x :=
  matrixLaplaceBeltrami_smul (firstFundForm ε Ψ) f x c
end ExplicitCoordLaplace

section CoordLaplaceAPI
variable {ε : Fin m → ℝ} {Ψ Ψ₁ Ψ₂ : (Fin n → ℝ) → Fin m → ℝ} {f f₁ f₂ : (Fin n → ℝ) → ℝ}
  {x : Fin n → ℝ}

/-- Additivity of `PaperLib.PseudoEuclidean.coordLaplaceBeltrami` when `f₁`, `f₂` are
slice-differentiable near `x` and their weighted coordinate fluxes are slice-differentiable
at `x`. -/
theorem coordLaplaceBeltrami_add
    (hf₁ : ∀ᶠ y in nhds x, ∀ j : Fin n,
      DifferentiableAt ℝ (fun t ↦ f₁ (Function.update y j t)) (y j))
    (hf₂ : ∀ᶠ y in nhds x, ∀ j : Fin n,
      DifferentiableAt ℝ (fun t ↦ f₂ (Function.update y j t)) (y j))
    (hflux₁ : ∀ i : Fin n, DifferentiableAt ℝ
      (fun t ↦ Real.sqrt |(firstFundForm ε Ψ (Function.update x i t)).det| *
        ∑ j : Fin n, (firstFundForm ε Ψ (Function.update x i t))⁻¹ i j *
          coordPartialScalar j f₁ (Function.update x i t)) (x i))
    (hflux₂ : ∀ i : Fin n, DifferentiableAt ℝ
      (fun t ↦ Real.sqrt |(firstFundForm ε Ψ (Function.update x i t)).det| *
        ∑ j : Fin n, (firstFundForm ε Ψ (Function.update x i t))⁻¹ i j *
          coordPartialScalar j f₂ (Function.update x i t)) (x i)) :
    coordLaplaceBeltrami ε Ψ (fun y ↦ f₁ y + f₂ y) x =
      coordLaplaceBeltrami ε Ψ f₁ x + coordLaplaceBeltrami ε Ψ f₂ x :=
  matrixLaplaceBeltrami_add hf₁ hf₂ hflux₁ hflux₂

/-- Congruence of `PaperLib.PseudoEuclidean.coordLaplaceBeltrami` under neighborhood agreement of
scalar functions `f₁ =ᶠ[nhds x] f₂`. -/
theorem coordLaplaceBeltrami_congr_of_nhds (hf : f₁ =ᶠ[nhds x] f₂) :
    coordLaplaceBeltrami ε Ψ f₁ x = coordLaplaceBeltrami ε Ψ f₂ x :=
  matrixLaplaceBeltrami_congr_of_nhds hf

/-- Congruence of `PaperLib.PseudoEuclidean.coordLaplaceBeltrami` under neighborhood agreement of
parametric maps `Ψ₁ =ᶠ[nhds x] Ψ₂`. -/
theorem coordLaplaceBeltrami_congr_map_of_nhds (hΨ : Ψ₁ =ᶠ[nhds x] Ψ₂) :
    coordLaplaceBeltrami ε Ψ₁ f x = coordLaplaceBeltrami ε Ψ₂ f x := by
  refine matrixLaplaceBeltrami_congr_metric_of_nhds ?_
  filter_upwards [hΨ.eventually_nhds] with y hy
  ext i j
  simp only [firstFundForm_apply, coordPartial_congr_of_nhds hy]
end CoordLaplaceAPI
end CoordLaplace
end CoordinateLaplaceBeltrami

section AdjugateFluxFormula
variable {n m : ℕ}

private lemma hasDerivAt_sqrt_abs {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt |t|) (Real.sqrt |u| / (2 * u)) u := by
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · have hneg_pos : 0 < -u := by linarith
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (-t)) (1 / (2 * Real.sqrt (-u)) * (-1)) u :=
      (Real.hasDerivAt_sqrt hneg_pos.ne').comp u (hasDerivAt_id u).neg
    have hval : 1 / (2 * Real.sqrt (-u)) * (-1) = Real.sqrt |u| / (2 * u) := by
      rw [abs_of_neg hneg]
      have hs : Real.sqrt (-u) ≠ 0 := (Real.sqrt_pos.2 hneg_pos).ne'
      have hsq : Real.sqrt (-u) ^ 2 = -u := Real.sq_sqrt hneg_pos.le
      field_simp
      nlinarith
    rw [hval] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hneg] with t ht
    rw [abs_of_neg ht]
  · have h1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u := Real.hasDerivAt_sqrt hpos.ne'
    have hval : 1 / (2 * Real.sqrt u) = Real.sqrt |u| / (2 * u) := by
      rw [abs_of_pos hpos]
      have hs : Real.sqrt u ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
      have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hpos.le
      field_simp
      nlinarith
    rw [hval] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hpos] with t ht
    rw [abs_of_pos ht]

private lemma hasDerivAt_sqrt_abs_mul_inv {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt |t| * t⁻¹) (-(Real.sqrt |u| / (2 * u ^ 2))) u := by
  convert (hasDerivAt_sqrt_abs hu).mul (hasDerivAt_inv hu) using 1
  field_simp [hu]
  ring

private lemma sum_inv_mul_coordPartialScalar_eq_inv_det_mul_adjFlux
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ)
    (y : Fin n → ℝ) (i : Fin n) :
    (∑ j : Fin n, (g y)⁻¹ i j * coordPartialScalar j f y) = (g y).det⁻¹ * adjFlux g f y i := by
  rw [adjFlux_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', mul_assoc]

/-- Adjugate-flux quotient formula (`HasDerivAt` witness version) for `matrixLaplaceBeltrami`:
valid for both `(g x).det > 0` and `(g x).det < 0`. -/
theorem matrixLaplaceBeltrami_eq_adjugate_of_hasDerivAt
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    {d' u' : Fin n → ℝ}
    (hdet : (g x).det ≠ 0)
    (hd : ∀ i : Fin n, HasDerivAt (fun t ↦ (g (Function.update x i t)).det) (d' i) (x i))
    (hu : ∀ i : Fin n,
      HasDerivAt (fun t ↦ adjFlux g f (Function.update x i t) i) (u' i) (x i)) :
    matrixLaplaceBeltrami g f x =
      (∑ i : Fin n, (u' i * (g x).det - (1 / 2 : ℝ) * d' i * adjFlux g f x i)) /
        (g x).det ^ 2 := by
  have hsqrt : Real.sqrt |(g x).det| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hdet)).ne'
  have hterm : ∀ i : Fin n,
      coordPartialScalar i
          (fun y ↦ Real.sqrt |(g y).det| * ∑ j : Fin n, (g y)⁻¹ i j * coordPartialScalar j f y)
          x =
        -(Real.sqrt |(g x).det| / (2 * (g x).det ^ 2)) * d' i * adjFlux g f x i +
          Real.sqrt |(g x).det| * (g x).det⁻¹ * u' i := fun i ↦ by
    have hbase : HasDerivAt (fun t : ℝ ↦ Real.sqrt |t| * t⁻¹)
        (-(Real.sqrt |(g (Function.update x i (x i))).det| /
          (2 * (g (Function.update x i (x i))).det ^ 2)))
        (g (Function.update x i (x i))).det := by
      rw [Function.update_eq_self]
      exact hasDerivAt_sqrt_abs_mul_inv hdet
    have hcomp := hbase.comp (x i) (hd i)
    simp only [Function.update_eq_self, Function.comp_def] at hcomp
    have hprod := hcomp.fun_mul (hu i)
    have hfun : (fun y : Fin n → ℝ ↦ Real.sqrt |(g y).det| *
          ∑ j : Fin n, (g y)⁻¹ i j * coordPartialScalar j f y) =
        fun y ↦ (Real.sqrt |(g y).det| * (g y).det⁻¹) * adjFlux g f y i := by
      ext y
      rw [sum_inv_mul_coordPartialScalar_eq_inv_det_mul_adjFlux, mul_assoc]
    rw [hfun, coordPartialScalar_def]
    simpa [Function.update_eq_self] using hprod.deriv
  rw [matrixLaplaceBeltrami_apply, Finset.mul_sum, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hterm i]
  field_simp [hdet, hsqrt]
  ring

/-- Adjugate-flux quotient formula for `matrixLaplaceBeltrami` at any non-degenerate point
`(g x).det ≠ 0` (covering both `(g x).det > 0` and `(g x).det < 0`) when the slice determinants
`t ↦ (g (update x i t)).det` and adjugate fluxes `t ↦ adjFlux g f (update x i t) i` are
differentiable at `x i`. -/
theorem matrixLaplaceBeltrami_eq_adjugate
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hdet : (g x).det ≠ 0)
    (hd : ∀ i : Fin n, DifferentiableAt ℝ (fun t ↦ (g (Function.update x i t)).det) (x i))
    (hu : ∀ i : Fin n,
      DifferentiableAt ℝ (fun t ↦ adjFlux g f (Function.update x i t) i) (x i)) :
    matrixLaplaceBeltrami g f x =
      (∑ i : Fin n,
        (coordPartialScalar i (fun y ↦ adjFlux g f y i) x * (g x).det -
          (1 / 2 : ℝ) * coordPartialScalar i (fun y ↦ (g y).det) x * adjFlux g f x i)) /
        (g x).det ^ 2 :=
  matrixLaplaceBeltrami_eq_adjugate_of_hasDerivAt hdet
    (fun i ↦ (hd i).hasDerivAt) (fun i ↦ (hu i).hasDerivAt)

/-- Adjugate-flux quotient formula (`HasDerivAt` witness version) for `coordLaplaceBeltrami`. -/
theorem coordLaplaceBeltrami_eq_adjugate_of_hasDerivAt
    {ε : Fin m → ℝ} {Ψ : (Fin n → ℝ) → Fin m → ℝ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    {d' u' : Fin n → ℝ}
    (hdet : (firstFundForm ε Ψ x).det ≠ 0)
    (hd : ∀ i : Fin n,
      HasDerivAt (fun t ↦ (firstFundForm ε Ψ (Function.update x i t)).det) (d' i) (x i))
    (hu : ∀ i : Fin n,
      HasDerivAt (fun t ↦ adjFlux (firstFundForm ε Ψ) f (Function.update x i t) i)
        (u' i) (x i)) :
    coordLaplaceBeltrami ε Ψ f x =
      (∑ i : Fin n,
        (u' i * (firstFundForm ε Ψ x).det -
          (1 / 2 : ℝ) * d' i * adjFlux (firstFundForm ε Ψ) f x i)) /
        (firstFundForm ε Ψ x).det ^ 2 :=
  matrixLaplaceBeltrami_eq_adjugate_of_hasDerivAt hdet hd hu

/-- Adjugate-flux quotient formula for `coordLaplaceBeltrami` at any non-degenerate point
`(firstFundForm ε Ψ x).det ≠ 0` (covering both positive and negative determinant signs). -/
theorem coordLaplaceBeltrami_eq_adjugate
    {ε : Fin m → ℝ} {Ψ : (Fin n → ℝ) → Fin m → ℝ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hdet : (firstFundForm ε Ψ x).det ≠ 0)
    (hd : ∀ i : Fin n,
      DifferentiableAt ℝ (fun t ↦ (firstFundForm ε Ψ (Function.update x i t)).det) (x i))
    (hu : ∀ i : Fin n,
      DifferentiableAt ℝ (fun t ↦ adjFlux (firstFundForm ε Ψ) f (Function.update x i t) i)
        (x i)) :
    coordLaplaceBeltrami ε Ψ f x =
      (∑ i : Fin n,
        (coordPartialScalar i (fun y ↦ adjFlux (firstFundForm ε Ψ) f y i) x *
            (firstFundForm ε Ψ x).det -
          (1 / 2 : ℝ) * coordPartialScalar i (fun y ↦ (firstFundForm ε Ψ y).det) x *
            adjFlux (firstFundForm ε Ψ) f x i)) /
        (firstFundForm ε Ψ x).det ^ 2 :=
  matrixLaplaceBeltrami_eq_adjugate hdet hd hu
end AdjugateFluxFormula

section Fin3BorderedDiag
/-- Explicit `n = 3` bordered-diagonal evaluation of `PaperLib.PseudoEuclidean.adjFlux` for
arbitrary diagonal entries `g x 1 1` and `g x 2 2` when `g x 1 2 = 0`, `g x 2 1 = 0`,
`g x 1 0 = g x 0 1`, and `g x 2 0 = g x 0 2`. -/
theorem adjFlux_fin3_borderedDiag {g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (h12 : g x 1 2 = 0) (h21 : g x 2 1 = 0)
    (h10 : g x 1 0 = g x 0 1) (h20 : g x 2 0 = g x 0 2) :
    adjFlux g f x 0 =
      g x 1 1 * g x 2 2 * coordPartialScalar 0 f x -
        g x 0 1 * g x 2 2 * coordPartialScalar 1 f x -
        g x 0 2 * g x 1 1 * coordPartialScalar 2 f x ∧
    adjFlux g f x 1 =
      -(g x 0 1 * g x 2 2 * coordPartialScalar 0 f x) +
        (g x 0 0 * g x 2 2 - g x 0 2 ^ 2) * coordPartialScalar 1 f x +
        g x 0 1 * g x 0 2 * coordPartialScalar 2 f x ∧
    adjFlux g f x 2 =
      -(g x 0 2 * g x 1 1 * coordPartialScalar 0 f x) +
        g x 0 1 * g x 0 2 * coordPartialScalar 1 f x +
        (g x 0 0 * g x 1 1 - g x 0 1 ^ 2) * coordPartialScalar 2 f x := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [adjFlux_apply, Fin.sum_univ_three, Matrix.adjugate_fin_three]
      simp [h12, h21, h10, h20]
      ring

/-- Explicit `n = 3` bordered-diagonal evaluation of `PaperLib.PseudoEuclidean.adjFlux` for a
symmetric induced metric `firstFundForm ε Ψ x` satisfying `firstFundForm ε Ψ x 1 2 = 0`. -/
theorem adjFlux_firstFundForm_fin3_borderedDiag {m : ℕ} {ε : Fin m → ℝ}
    {Ψ : (Fin 3 → ℝ) → Fin m → ℝ} {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (h12 : firstFundForm ε Ψ x 1 2 = 0) :
    let g := firstFundForm ε Ψ x
    adjFlux (firstFundForm ε Ψ) f x 0 =
      g 1 1 * g 2 2 * coordPartialScalar 0 f x -
        g 0 1 * g 2 2 * coordPartialScalar 1 f x -
        g 0 2 * g 1 1 * coordPartialScalar 2 f x ∧
    adjFlux (firstFundForm ε Ψ) f x 1 =
      -(g 0 1 * g 2 2 * coordPartialScalar 0 f x) +
        (g 0 0 * g 2 2 - g 0 2 ^ 2) * coordPartialScalar 1 f x +
        g 0 1 * g 0 2 * coordPartialScalar 2 f x ∧
    adjFlux (firstFundForm ε Ψ) f x 2 =
      -(g 0 2 * g 1 1 * coordPartialScalar 0 f x) +
        g 0 1 * g 0 2 * coordPartialScalar 1 f x +
        (g 0 0 * g 1 1 - g 0 1 ^ 2) * coordPartialScalar 2 f x :=
  adjFlux_fin3_borderedDiag h12
    ((firstFundForm_comm ε Ψ x 2 1).trans h12)
    (firstFundForm_comm ε Ψ x 1 0)
    (firstFundForm_comm ε Ψ x 2 0)
end Fin3BorderedDiag

section ParametricLaplacianWitnesses

private lemma firstFundForm_axis_curve {ε : Fin 4 → ℝ} (hε : ε 1 = 1 ∧ ε 2 = 1 ∧ ε 3 = 1)
    {φ φ' : ℝ → ℝ} (hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t) (y : Fin 3 → ℝ) :
    firstFundForm ε (fun z : Fin 3 → ℝ ↦ ![0, φ (z 0), z 1, z 2]) y =
      Matrix.diagonal ![(φ' (y 0)) ^ 2, 1, 1] := by
  have hpart : ∀ i : Fin 3,
      coordPartial i (fun z : Fin 3 → ℝ ↦ ![0, φ (z 0), z 1, z 2]) y =
        match i with
        | 0 => ![0, φ' (y 0), 0, 0]
        | 1 => ![0, 0, 1, 0]
        | 2 => ![0, 0, 0, 1] := fun i ↦ by
    fin_cases i <;> refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_) <;>
      fin_cases a <;>
      first
      | (dsimp only; simpa using hφ (y 0))
      | simp [hasDerivAt_const, hasDerivAt_id']
  ext i j
  rw [firstFundForm_apply, hpart i, hpart j, signedInner_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [hε.1, hε.2.1, hε.2.2, sq]

private lemma coordPartialScalar_half_sq (y : Fin 3 → ℝ) (j : Fin 3) :
    coordPartialScalar j (fun z : Fin 3 → ℝ ↦ z 0 ^ 2 / 2) y = if j = 0 then y 0 else 0 := by
  fin_cases j <;> refine HasDerivAt.coordPartialScalar_eq ?_
  · have h := (hasDerivAt_pow 2 (y 0)).div_const (2 : ℝ)
    simpa [show (2 : ℝ) * y 0 / 2 = y 0 by ring] using h
  · simpa using hasDerivAt_const (y 1) (y 0 ^ 2 / 2)
  · simpa using hasDerivAt_const (y 2) (y 0 ^ 2 / 2)

private lemma matrixLaplaceBeltrami_diag_half_sq {b c : ℝ} (hb : b ≠ 0) (hc : c ≠ 0) :
    matrixLaplaceBeltrami (fun y : Fin 3 → ℝ ↦ Matrix.diagonal ![y 0 ^ 2, b, c])
      (fun y : Fin 3 → ℝ ↦ y 0 ^ 2 / 2) ![1, 0, 0] = 0 := by
  let g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun y ↦ Matrix.diagonal ![y 0 ^ 2, b, c]
  let f : (Fin 3 → ℝ) → ℝ := fun y ↦ y 0 ^ 2 / 2
  let x : Fin 3 → ℝ := ![1, 0, 0]
  have hf : ∀ y : Fin 3 → ℝ, ∀ j : Fin 3,
      coordPartialScalar j f y = if j = 0 then y 0 else 0 := coordPartialScalar_half_sq
  have hdet_eq : ∀ y : Fin 3 → ℝ, (g y).det = y 0 ^ 2 * b * c := fun y ↦ by
    simp [g, Matrix.det_diagonal, Fin.prod_univ_three, mul_assoc]
  have hadj_eq : ∀ y : Fin 3 → ℝ, ∀ i : Fin 3,
      adjFlux g f y i = if i = 0 then b * c * y 0 else 0 := fun y i ↦ by
    rw [adjFlux_apply, Fin.sum_univ_three, Matrix.adjugate_fin_three]
    fin_cases i <;> simp [g, hf, mul_comm]
  have hdetx : (g x).det ≠ 0 := by
    rw [hdet_eq]; simp [x, hb, hc]
  have hd : ∀ i : Fin 3,
      HasDerivAt (fun t ↦ (g (Function.update x i t)).det)
        (if i = 0 then 2 * b * c else 0) (x i) := fun i ↦ by
    by_cases hi : i = 0
    · subst hi
      simp only [↓reduceIte]
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * b * c) (2 * b * c) (x 0) := by
        simpa [x] using ((hasDerivAt_pow 2 (x 0)).mul_const b).mul_const c
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
      simp [hdet_eq]
    · simp only [hi, ↓reduceIte]
      refine (hasDerivAt_const (x i) (b * c)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ ?_)
      simp [hdet_eq, Function.update_of_ne (Ne.symm hi), x]
  have hu : ∀ i : Fin 3,
      HasDerivAt (fun t ↦ adjFlux g f (Function.update x i t) i)
        (if i = 0 then b * c else 0) (x i) := fun i ↦ by
    by_cases hi : i = 0
    · subst hi
      have h1 : HasDerivAt (fun t : ℝ ↦ b * c * t) (b * c) (x 0) := by
        simpa using (hasDerivAt_id' (x 0)).const_mul (b * c)
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [hadj_eq]
      simp
    · simp only [hi, ↓reduceIte]
      refine (hasDerivAt_const (x i) (0 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [hadj_eq]
      simp [hi]
  rw [matrixLaplaceBeltrami_eq_adjugate_of_hasDerivAt hdetx hd hu, Fin.sum_univ_three]
  simp only [hdet_eq, hadj_eq, x, Matrix.cons_val_zero, one_pow, one_mul, mul_one,
    ↓reduceIte, Fin.isValue, one_ne_zero, Fin.reduceEq]
  ring

/-- Positive and non-harmonic witness on the flat hyperplane `Ψ y = ![0, y 0, y 1, y 2]`:
`y ↦ y 0` is harmonic while `y ↦ y 0 ^ 2` has coordinate Laplace--Beltrami value `2 ≠ 0`
everywhere on `ℝ^3`, for both Euclidean `fun _ ↦ 1` and Minkowski `![-1, 1, 1, 1]` signs. -/
private theorem coordLaplaceBeltrami_hyperplane_witness (x : Fin 3 → ℝ) :
    let Ψ : (Fin 3 → ℝ) → Fin 4 → ℝ := fun y ↦ ![0, y 0, y 1, y 2]
    (coordLaplaceBeltrami (fun _ : Fin 4 ↦ (1 : ℝ)) Ψ (fun y ↦ y 0) x = 0 ∧
      coordLaplaceBeltrami (fun _ : Fin 4 ↦ (1 : ℝ)) Ψ (fun y ↦ y 0 ^ 2) x = 2 ∧
      coordLaplaceBeltrami (fun _ : Fin 4 ↦ (1 : ℝ)) Ψ (fun y ↦ y 0 ^ 2) x ≠ 0) ∧
    (coordLaplaceBeltrami ![(-1 : ℝ), 1, 1, 1] Ψ (fun y ↦ y 0) x = 0 ∧
      coordLaplaceBeltrami ![(-1 : ℝ), 1, 1, 1] Ψ (fun y ↦ y 0 ^ 2) x = 2 ∧
      coordLaplaceBeltrami ![(-1 : ℝ), 1, 1, 1] Ψ (fun y ↦ y 0 ^ 2) x ≠ 0) := by
  dsimp only
  have haux : ∀ ε : Fin 4 → ℝ, (ε 1 = 1 ∧ ε 2 = 1 ∧ ε 3 = 1) →
      let Ψ : (Fin 3 → ℝ) → Fin 4 → ℝ := fun y ↦ ![0, y 0, y 1, y 2]
      coordLaplaceBeltrami ε Ψ (fun y ↦ y 0) x = 0 ∧
        coordLaplaceBeltrami ε Ψ (fun y ↦ y 0 ^ 2) x = 2 ∧
        coordLaplaceBeltrami ε Ψ (fun y ↦ y 0 ^ 2) x ≠ 0 := fun ε hε ↦ by
    dsimp only
    let Ψ : (Fin 3 → ℝ) → Fin 4 → ℝ := fun y ↦ ![0, y 0, y 1, y 2]
    have hg : ∀ y : Fin 3 → ℝ, firstFundForm ε Ψ y = 1 := fun y ↦ by
      have h1 := firstFundForm_axis_curve hε (φ := id) (φ' := fun _ ↦ 1)
        (fun t ↦ hasDerivAt_id t) y
      simpa [Ψ] using h1.trans (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    have hf1 : ∀ y : Fin 3 → ℝ, ∀ j : Fin 3,
        coordPartialScalar j (fun z : Fin 3 → ℝ ↦ z 0) y = if j = 0 then 1 else 0 := fun y j ↦ by
      fin_cases j <;> simp
    have hf2 : ∀ y : Fin 3 → ℝ, ∀ j : Fin 3,
        coordPartialScalar j (fun z : Fin 3 → ℝ ↦ z 0 ^ 2) y =
          if j = 0 then 2 * y 0 else 0 := fun y j ↦ by
      fin_cases j <;> refine HasDerivAt.coordPartialScalar_eq ?_
      · simpa using hasDerivAt_pow 2 (y 0)
      · simpa using hasDerivAt_const (y 1) (y 0 ^ 2)
      · simpa using hasDerivAt_const (y 2) (y 0 ^ 2)
    have hdetx : (firstFundForm ε Ψ x).det ≠ 0 := by rw [hg x, Matrix.det_one]; norm_num
    have hd : ∀ i : Fin 3,
        HasDerivAt (fun t ↦ (firstFundForm ε Ψ (Function.update x i t)).det) 0 (x i) :=
      fun i ↦ by
        refine (hasDerivAt_const (x i) (1 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp only
        rw [hg, Matrix.det_one]
    have hu1 : ∀ i : Fin 3,
        HasDerivAt (fun t ↦ adjFlux (firstFundForm ε Ψ) (fun y ↦ y 0) (Function.update x i t) i)
          0 (x i) := fun i ↦ by
      refine (hasDerivAt_const (x i) (if i = 0 then (1 : ℝ) else 0)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [adjFlux_apply, hg, Matrix.adjugate_one, Fin.sum_univ_three]
      by_cases hi : i = 0
      · subst hi; simp [hf1]
      · simp [hi, hf1, Matrix.one_apply]
    have hu2 : ∀ i : Fin 3,
        HasDerivAt
          (fun t ↦ adjFlux (firstFundForm ε Ψ) (fun y ↦ y 0 ^ 2) (Function.update x i t) i)
          (if i = 0 then 2 else 0) (x i) := fun i ↦ by
      fin_cases i
      · have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 (x 0) := by
          simpa using (hasDerivAt_id' (x 0)).const_mul (2 : ℝ)
        refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
        simp [adjFlux_apply, hg, hf2]
      · refine (hasDerivAt_const (x 1) (0 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ ?_)
        simp [adjFlux_apply, hg, hf2]
      · refine (hasDerivAt_const (x 2) (0 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ ?_)
        simp [adjFlux_apply, hg, hf2]
    have hval1 : coordLaplaceBeltrami ε Ψ (fun y ↦ y 0) x = 0 := by
      rw [coordLaplaceBeltrami_eq_adjugate_of_hasDerivAt hdetx hd hu1, hg x, Matrix.det_one]
      simp
    have hval2 : coordLaplaceBeltrami ε Ψ (fun y ↦ y 0 ^ 2) x = 2 := by
      rw [coordLaplaceBeltrami_eq_adjugate_of_hasDerivAt hdetx hd hu2, hg x, Matrix.det_one,
        Fin.sum_univ_three]
      simp
    exact ⟨hval1, hval2, by rw [hval2]; norm_num⟩
  exact ⟨haux (fun _ ↦ 1) ⟨rfl, rfl, rfl⟩, haux ![-1, 1, 1, 1] ⟨rfl, rfl, rfl⟩⟩

/-- Harmonic coordinate witness for the `1 / 2` determinant-derivative factor: for
`Ψ y = ![0, y 0 ^ 2 / 2, y 1, y 2]` (where `firstFundForm = diag(y₀², 1, 1)`), the coordinate
function `y ↦ y 0 ^ 2 / 2` satisfies `coordLaplaceBeltrami ε Ψ (fun y ↦ y 0 ^ 2 / 2) ![1, 0, 0] = 0`
for both Euclidean `fun _ ↦ 1` and Minkowski `![-1, 1, 1, 1]` ambient signs. -/
private theorem coordLaplaceBeltrami_arclength_witness :
    let Ψ : (Fin 3 → ℝ) → Fin 4 → ℝ := fun y ↦ ![0, y 0 ^ 2 / 2, y 1, y 2]
    coordLaplaceBeltrami (fun _ : Fin 4 ↦ (1 : ℝ)) Ψ (fun y ↦ y 0 ^ 2 / 2) ![1, 0, 0] = 0 ∧
      coordLaplaceBeltrami ![(-1 : ℝ), 1, 1, 1] Ψ (fun y ↦ y 0 ^ 2 / 2) ![1, 0, 0] = 0 := by
  have haux : ∀ ε : Fin 4 → ℝ, (ε 1 = 1 ∧ ε 2 = 1 ∧ ε 3 = 1) →
      coordLaplaceBeltrami ε (fun y : Fin 3 → ℝ ↦ ![0, y 0 ^ 2 / 2, y 1, y 2])
        (fun y : Fin 3 → ℝ ↦ y 0 ^ 2 / 2) ![1, 0, 0] = 0 := fun ε hε ↦ by
    rw [coordLaplaceBeltrami_def]
    have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := fun t ↦ by
      simpa [show (2 : ℝ) * t / 2 = t by ring] using (hasDerivAt_pow 2 t).div_const (2 : ℝ)
    have hg : firstFundForm ε (fun y : Fin 3 → ℝ ↦ ![0, y 0 ^ 2 / 2, y 1, y 2]) =
        fun y : Fin 3 → ℝ ↦ Matrix.diagonal ![y 0 ^ 2, 1, 1] := funext fun y ↦
      firstFundForm_axis_curve hε (φ := fun s ↦ s ^ 2 / 2) (φ' := fun s ↦ s) hderiv y
    rw [hg]
    exact matrixLaplaceBeltrami_diag_half_sq one_ne_zero one_ne_zero
  exact ⟨haux (fun _ ↦ 1) ⟨rfl, rfl, rfl⟩, haux ![-1, 1, 1, 1] ⟨rfl, rfl, rfl⟩⟩

/-- Indefinite-signature harmonic witness: for `g y = Matrix.diagonal ![y 0 ^ 2, -1, -1]`
(signature `(+, -, -)`), `matrixLaplaceBeltrami g (fun y ↦ y 0 ^ 2 / 2) ![1, 0, 0] = 0`. -/
private theorem matrixLaplaceBeltrami_indefinite_witness :
    let g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun y ↦ Matrix.diagonal ![y 0 ^ 2, -1, -1]
    matrixLaplaceBeltrami g (fun y ↦ y 0 ^ 2 / 2) ![1, 0, 0] = 0 :=
  matrixLaplaceBeltrami_diag_half_sq (by norm_num) (by norm_num)

/-- Negative-determinant indefinite-signature harmonic witness: for
`g y = Matrix.diagonal ![y 0 ^ 2, -1, 1]` (signature `(+, -, +)`), `(g ![1, 0, 0]).det < 0` and
`matrixLaplaceBeltrami g (fun y ↦ y 0 ^ 2 / 2) ![1, 0, 0] = 0`. -/
private theorem matrixLaplaceBeltrami_negDet_witness :
    let g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun y ↦ Matrix.diagonal ![y 0 ^ 2, -1, 1]
    (g ![1, 0, 0]).det < 0 ∧ matrixLaplaceBeltrami g (fun y ↦ y 0 ^ 2 / 2) ![1, 0, 0] = 0 :=
  ⟨by simp [Matrix.det_diagonal, Fin.prod_univ_three],
    matrixLaplaceBeltrami_diag_half_sq (by norm_num) one_ne_zero⟩
end ParametricLaplacianWitnesses

end PaperLib.PseudoEuclidean
