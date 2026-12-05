module

public import PaperLib.Analysis.OrthogonalPolynomials.HermiteZeros
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Multivariate Gaussian Cubature, Fourier--Hermite Exactness, and Gauss--Hermite Rules

Multivariate unit Gaussian cubature rules on $\mathbb{R}^m$, affine transport for
$\mathcal{N}(\mu, \Lambda \Lambda^\top)$, second-order Fourier--Hermite exactness,
one-dimensional Gauss--Hermite quadrature, and $p^m$-point tensor-product Gauss--Hermite rules.

## Main declarations

* Rules and exactness (`\label{def:gc-basic-rule}`): `Quadrature.GaussianRule`, `GaussianRule.eval`,
  `GaussianRule.affineEval`, `GaussianRule.IsPositive`, `GaussianRule.IsExactOfDegree`,
  `GaussianRule.IsExactOfCoordDegree`, `GaussianRule.isExactOfDegree_iff_monomial`,
  `GaussianRule.isExactOfCoordDegree_iff_prod_pow`.
* Affine transport and Fourier--Hermite estimators (`\label{prop:gc-basic-fh-exactness}`):
  `GaussianRule.IsExactOfDegree.eval_affine`,
  `GaussianRule.IsExactOfDegree.affineEval_eq_integral_multivariateGaussian`,
  `Quadrature.fhCoeffA`, `Quadrature.fhCoeffB`, `Quadrature.fhCoeffC`,
  `Quadrature.exactFHCoeffA`, `Quadrature.exactFHCoeffB`, `Quadrature.exactFHCoeffC`,
  `Quadrature.fhCoeffA_eq_exact_of_poly`, `Quadrature.fhCoeffB_eq_exact_of_poly`,
  `Quadrature.fhCoeffC_eq_exact_of_poly`, `Quadrature.fhCoeff_eq_exact_of_poly`.
* Univariate and tensor-product Gauss--Hermite (`\label{lem:gc-basic-gh-1d}`,
  `\label{thm:gc-basic-gauss-hermite}`):
  `Quadrature.gaussHermite1DRule`, `gaussHermite1DRule_isPositive`, `gaussHermite1DRule_exact_poly`,
  `gaussHermite1DRule_sum_weights`, `gaussHermite1DRule_isExactOfCoordDegree`,
  `gaussHermite1DRule_isExactOfDegree`, `gaussHermite1DRule_three_nodes`,
  `gaussHermite1DRule_three_weights`, `Quadrature.gaussHermiteRule`,
  `gaussHermiteRule_isPositive`, `gaussHermiteRule_eval_prod`, `gaussHermiteRule_sum_weights`,
  `gaussHermiteRule_exact_coordDegree`, `gaussHermiteRule_isExactOfCoordDegree`,
  `gaussHermiteRule_isExactOfDegree`, `gaussHermiteRule_exact_totalDegree`,
  `fhCoeff_gaussHermiteRule_eq_exact`, `gaussHermite1DRule_two_ne_integral_pow_four`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped Matrix Polynomial

namespace Quadrature

local notation "γ[" m "]" => (Measure.pi fun _ : Fin m ↦ gaussianReal (0 : ℝ) 1)

/-! ### Private Gaussian Integrability and Affine Substitution Helpers -/

private lemma integrable_prod_pow_pi_gaussianReal {m : ℕ} (e : Fin m → ℕ) :
    Integrable (fun x : Fin m → ℝ ↦ ∏ j : Fin m, x j ^ e j) γ[m] :=
  Integrable.fintype_prod (f := fun (j : Fin m) (t : ℝ) ↦ t ^ e j)
    (μ := fun _ : Fin m ↦ gaussianReal 0 1) fun j ↦
      TauCeti.integrable_pow_gaussianReal 0 1 (e j)

private def affineMvPolySubst {m : ℕ} (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) :
    Fin m → MvPolynomial (Fin m) ℝ :=
  fun i ↦ MvPolynomial.C (μ i) + ∑ j : Fin m, MvPolynomial.C (Λ i j) * MvPolynomial.X j

private lemma eval_affineMvPolySubst {m : ℕ} (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ)
    (P : MvPolynomial (Fin m) ℝ) (ξ : Fin m → ℝ) :
    MvPolynomial.eval ξ (MvPolynomial.aeval (affineMvPolySubst μ Λ) P) =
      MvPolynomial.eval (μ + Λ *ᵥ ξ) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, affineMvPolySubst, Matrix.mulVec, dotProduct]

private lemma totalDegree_aeval_affineMvPolySubst_le {m : ℕ} (μ : Fin m → ℝ)
    (Λ : Matrix (Fin m) (Fin m) ℝ) (P : MvPolynomial (Fin m) ℝ) :
    (MvPolynomial.aeval (affineMvPolySubst μ Λ) P).totalDegree ≤ P.totalDegree := by
  have hφ : ∀ i : Fin m, (affineMvPolySubst μ Λ i).totalDegree ≤ 1 := fun i ↦
    (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
      (MvPolynomial.totalDegree_finsetSum_le fun j _ ↦
        (MvPolynomial.totalDegree_mul _ _).trans (by simp)))
  conv_lhs => rw [P.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun α hα ↦ ?_
  rw [MvPolynomial.aeval_monomial]
  change (MvPolynomial.C (P.coeff α) * α.prod fun i k ↦ affineMvPolySubst μ Λ i ^ k).totalDegree ≤
    P.totalDegree
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ α.support, (affineMvPolySubst μ Λ i ^ α i).totalDegree
      ≤ ∑ i ∈ α.support, α i * (affineMvPolySubst μ Λ i).totalDegree := by
        gcongr with i _; exact MvPolynomial.totalDegree_pow _ _
    _ ≤ ∑ i ∈ α.support, α i * 1 := by gcongr with i _; exact hφ i
    _ = α.sum (fun _ k ↦ k) := by simp [Finsupp.sum]
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hα

/-! ### 1. Multivariate Gaussian Cubature Rules and Affine Transport -/

/-- A multivariate unit Gaussian cubature rule on `ℝ^m` with `M` nodes `nodes : Fin M → Fin m → ℝ`
and scalar weights `weights : Fin M → ℝ`. -/
@[ext]
structure GaussianRule (m M : ℕ) where
  /-- The cubature nodes in `ℝ^m`. -/
  nodes : Fin M → (Fin m → ℝ)
  /-- The cubature weights associated with `nodes`. -/
  weights : Fin M → ℝ

namespace GaussianRule

section EvalAndPredicates

variable {m M : ℕ}

/-- Evaluation of a cubature rule `R` on `g : (Fin m → ℝ) → ℝ`:
`∑ i, R.weights i * g (R.nodes i)`. -/
def eval (R : GaussianRule m M) (g : (Fin m → ℝ) → ℝ) : ℝ :=
  ∑ i : Fin M, R.weights i * g (R.nodes i)

theorem eval_def (R : GaussianRule m M) :
    R.eval = fun g ↦ ∑ i : Fin M, R.weights i * g (R.nodes i) := by
  unfold eval; rfl

@[simp, grind =] theorem eval_apply (R : GaussianRule m M) (g : (Fin m → ℝ) → ℝ) :
    R.eval g = ∑ i : Fin M, R.weights i * g (R.nodes i) := by
  unfold eval; rfl

theorem eval_zero (R : GaussianRule m M) : R.eval (fun _ ↦ 0) = 0 := by simp [eval_apply]

theorem eval_add (R : GaussianRule m M) (f g : (Fin m → ℝ) → ℝ) :
    R.eval (fun x ↦ f x + g x) = R.eval f + R.eval g := by
  simp [eval_apply, mul_add, Finset.sum_add_distrib]

theorem eval_sub (R : GaussianRule m M) (f g : (Fin m → ℝ) → ℝ) :
    R.eval (fun x ↦ f x - g x) = R.eval f - R.eval g := by
  simp [eval_apply, mul_sub, Finset.sum_sub_distrib]

theorem eval_neg (R : GaussianRule m M) (f : (Fin m → ℝ) → ℝ) :
    R.eval (fun x ↦ -f x) = -R.eval f := by simp [eval_apply, Finset.sum_neg_distrib]

theorem eval_const_mul (R : GaussianRule m M) (c : ℝ) (f : (Fin m → ℝ) → ℝ) :
    R.eval (fun x ↦ c * f x) = c * R.eval f := by
  simp only [eval_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem eval_const (R : GaussianRule m M) (c : ℝ) :
    R.eval (fun _ ↦ c) = (∑ i : Fin M, R.weights i) * c := by simp [eval_apply, Finset.sum_mul]

theorem eval_congr (R : GaussianRule m M) {f g : (Fin m → ℝ) → ℝ}
    (h : ∀ i : Fin M, f (R.nodes i) = g (R.nodes i)) : R.eval f = R.eval g :=
  Finset.sum_congr rfl fun i _ ↦ by rw [h i]

/-- Evaluation of `R` under the affine Gaussian transport `y = μ + Λ *ᵥ ξ` for `N(μ, Λ Λᵀ)`. -/
def affineEval (R : GaussianRule m M) (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ)
    (g : (Fin m → ℝ) → ℝ) : ℝ := ∑ i : Fin M, R.weights i * g (μ + Λ *ᵥ R.nodes i)

theorem affineEval_def (R : GaussianRule m M) (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) :
    R.affineEval μ Λ = fun g ↦ ∑ i : Fin M, R.weights i * g (μ + Λ *ᵥ R.nodes i) := by
  unfold affineEval; rfl

@[simp, grind =] theorem affineEval_apply (R : GaussianRule m M) (μ : Fin m → ℝ)
    (Λ : Matrix (Fin m) (Fin m) ℝ) (g : (Fin m → ℝ) → ℝ) :
    R.affineEval μ Λ g = ∑ i : Fin M, R.weights i * g (μ + Λ *ᵥ R.nodes i) := by
  unfold affineEval; rfl

theorem affineEval_eq_eval (R : GaussianRule m M) (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ)
    (g : (Fin m → ℝ) → ℝ) : R.affineEval μ Λ g = R.eval (fun ξ ↦ g (μ + Λ *ᵥ ξ)) := by
  rw [affineEval_apply, eval_apply]

theorem affineEval_zero_one (R : GaussianRule m M) (g : (Fin m → ℝ) → ℝ) :
    R.affineEval 0 1 g = R.eval g := by simp [affineEval_apply, eval_apply]

theorem affineEval_zero (R : GaussianRule m M) (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) :
    R.affineEval μ Λ (fun _ ↦ 0) = 0 := by simp [affineEval_apply]

theorem affineEval_add (R : GaussianRule m M) (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ)
    (f g : (Fin m → ℝ) → ℝ) :
    R.affineEval μ Λ (fun y ↦ f y + g y) = R.affineEval μ Λ f + R.affineEval μ Λ g :=
  eval_add R (fun ξ ↦ f (μ + Λ *ᵥ ξ)) (fun ξ ↦ g (μ + Λ *ᵥ ξ))

theorem affineEval_sub (R : GaussianRule m M) (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ)
    (f g : (Fin m → ℝ) → ℝ) :
    R.affineEval μ Λ (fun y ↦ f y - g y) = R.affineEval μ Λ f - R.affineEval μ Λ g :=
  eval_sub R (fun ξ ↦ f (μ + Λ *ᵥ ξ)) (fun ξ ↦ g (μ + Λ *ᵥ ξ))

theorem affineEval_const_mul (R : GaussianRule m M) (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ)
    (c : ℝ) (f : (Fin m → ℝ) → ℝ) :
    R.affineEval μ Λ (fun y ↦ c * f y) = c * R.affineEval μ Λ f :=
  eval_const_mul R c (fun ξ ↦ f (μ + Λ *ᵥ ξ))

theorem affineEval_const (R : GaussianRule m M) (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ)
    (c : ℝ) : R.affineEval μ Λ (fun _ ↦ c) = (∑ i : Fin M, R.weights i) * c := eval_const R c

theorem affineEval_congr (R : GaussianRule m M) (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ)
    {f g : (Fin m → ℝ) → ℝ} (h : ∀ i : Fin M, f (μ + Λ *ᵥ R.nodes i) = g (μ + Λ *ᵥ R.nodes i)) :
    R.affineEval μ Λ f = R.affineEval μ Λ g := Finset.sum_congr rfl fun i _ ↦ by rw [h i]

/-- A Gaussian cubature rule is positive if all of its weights are strictly positive. -/
def IsPositive (R : GaussianRule m M) : Prop := ∀ i : Fin M, 0 < R.weights i

theorem isPositive_def (R : GaussianRule m M) : R.IsPositive = (∀ i : Fin M, 0 < R.weights i) := by
  unfold IsPositive; rfl

@[simp, grind =] theorem isPositive_iff (R : GaussianRule m M) :
    R.IsPositive ↔ ∀ i : Fin M, 0 < R.weights i := by rw [isPositive_def]

theorem IsPositive.weight_pos {R : GaussianRule m M} (hR : R.IsPositive) (i : Fin M) :
    0 < R.weights i := hR i

theorem IsPositive.weight_nonneg {R : GaussianRule m M} (hR : R.IsPositive) (i : Fin M) :
    0 ≤ R.weights i := (hR i).le

theorem IsPositive.eval_nonneg {R : GaussianRule m M} (hR : R.IsPositive) {g : (Fin m → ℝ) → ℝ}
    (hg : ∀ i : Fin M, 0 ≤ g (R.nodes i)) : 0 ≤ R.eval g :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hR.weight_nonneg i) (hg i)

/-- A Gaussian cubature rule `R` is exact of total degree `d` if it integrates every
`P : MvPolynomial (Fin m) ℝ` with `P.totalDegree ≤ d` exactly against `γ[m]`. -/
def IsExactOfDegree (R : GaussianRule m M) (d : ℕ) : Prop :=
  ∀ P : MvPolynomial (Fin m) ℝ, P.totalDegree ≤ d →
    R.eval (fun x ↦ MvPolynomial.eval x P) = ∫ x : Fin m → ℝ, MvPolynomial.eval x P ∂γ[m]

theorem isExactOfDegree_def (R : GaussianRule m M) (d : ℕ) :
    R.IsExactOfDegree d = (∀ P : MvPolynomial (Fin m) ℝ, P.totalDegree ≤ d →
      R.eval (fun x ↦ MvPolynomial.eval x P) = ∫ x : Fin m → ℝ, MvPolynomial.eval x P ∂γ[m]) := by
  unfold IsExactOfDegree; rfl

@[simp, grind =] theorem isExactOfDegree_iff (R : GaussianRule m M) (d : ℕ) :
    R.IsExactOfDegree d ↔ ∀ P : MvPolynomial (Fin m) ℝ, P.totalDegree ≤ d →
      R.eval (fun x ↦ MvPolynomial.eval x P) = ∫ x : Fin m → ℝ, MvPolynomial.eval x P ∂γ[m] := by
  rw [isExactOfDegree_def]

/-- A Gaussian cubature rule `R` is exact of coordinate degree `d` if it integrates every
`P : MvPolynomial (Fin m) ℝ` with `∀ j, P.degreeOf j ≤ d` exactly against `γ[m]`. -/
def IsExactOfCoordDegree (R : GaussianRule m M) (d : ℕ) : Prop :=
  ∀ P : MvPolynomial (Fin m) ℝ, (∀ j : Fin m, P.degreeOf j ≤ d) →
    R.eval (fun x ↦ MvPolynomial.eval x P) = ∫ x : Fin m → ℝ, MvPolynomial.eval x P ∂γ[m]

theorem isExactOfCoordDegree_def (R : GaussianRule m M) (d : ℕ) :
    R.IsExactOfCoordDegree d = (∀ P : MvPolynomial (Fin m) ℝ, (∀ j : Fin m, P.degreeOf j ≤ d) →
      R.eval (fun x ↦ MvPolynomial.eval x P) = ∫ x : Fin m → ℝ, MvPolynomial.eval x P ∂γ[m]) := by
  unfold IsExactOfCoordDegree; rfl

@[simp, grind =] theorem isExactOfCoordDegree_iff (R : GaussianRule m M) (d : ℕ) :
    R.IsExactOfCoordDegree d ↔ ∀ P : MvPolynomial (Fin m) ℝ, (∀ j : Fin m, P.degreeOf j ≤ d) →
      R.eval (fun x ↦ MvPolynomial.eval x P) = ∫ x : Fin m → ℝ, MvPolynomial.eval x P ∂γ[m] := by
  rw [isExactOfCoordDegree_def]

theorem IsExactOfDegree.mono {R : GaussianRule m M} {d₁ d₂ : ℕ} (hR : R.IsExactOfDegree d₂)
    (hd : d₁ ≤ d₂) : R.IsExactOfDegree d₁ := fun P hP ↦ hR P (hP.trans hd)

theorem IsExactOfCoordDegree.mono {R : GaussianRule m M} {d₁ d₂ : ℕ}
    (hR : R.IsExactOfCoordDegree d₂) (hd : d₁ ≤ d₂) : R.IsExactOfCoordDegree d₁ :=
  fun P hP ↦ hR P fun j ↦ (hP j).trans hd

/-- Coordinate-degree exactness of degree `d` implies total-degree exactness of degree `d`. -/
theorem IsExactOfCoordDegree.isExactOfDegree {R : GaussianRule m M} {d : ℕ}
    (hR : R.IsExactOfCoordDegree d) : R.IsExactOfDegree d :=
  fun P hP ↦ hR P fun j ↦ (MvPolynomial.degreeOf_le_totalDegree P j).trans hP

/-- Every cubature rule exact of any total degree `d` has weights summing to `1`. -/
theorem IsExactOfDegree.sum_weights {R : GaussianRule m M} {d : ℕ} (hR : R.IsExactOfDegree d) :
    ∑ i : Fin M, R.weights i = 1 := by
  simpa [eval_apply, integral_const] using hR 1 (by simp)

/-- Every cubature rule exact of any total degree `d` has at least one node (`0 < M`). -/
theorem IsExactOfDegree.pos_card {R : GaussianRule m M} {d : ℕ} (hR : R.IsExactOfDegree d) :
    0 < M := by
  by_contra hM; have hM0 : M = 0 := by omega
  subst hM0; have hsum := hR.sum_weights; simp at hsum

private theorem exact_linear_combination {R : GaussianRule m M} (P : MvPolynomial (Fin m) ℝ)
    (hmono : ∀ α ∈ P.support, R.eval (fun x ↦ ∏ j : Fin m, x j ^ α j) =
      ∫ x : Fin m → ℝ, ∏ j : Fin m, x j ^ α j ∂γ[m]) :
    R.eval (fun x ↦ MvPolynomial.eval x P) = ∫ x : Fin m → ℝ, MvPolynomial.eval x P ∂γ[m] := by
  have hfun : (fun x : Fin m → ℝ ↦ MvPolynomial.eval x P) =
      fun x ↦ ∑ α ∈ P.support, P.coeff α * ∏ j : Fin m, x j ^ α j := by
    ext x; conv_lhs => rw [P.as_sum]
    simp only [map_sum, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rw [hfun]
  have hL : R.eval (fun x ↦ ∑ α ∈ P.support, P.coeff α * ∏ j : Fin m, x j ^ α j) =
      ∑ α ∈ P.support, P.coeff α * R.eval (fun x ↦ ∏ j : Fin m, x j ^ α j) := by
    simp only [eval_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hR : ∫ x : Fin m → ℝ, ∑ α ∈ P.support, P.coeff α * ∏ j : Fin m, x j ^ α j ∂γ[m] =
      ∑ α ∈ P.support, P.coeff α * ∫ x : Fin m → ℝ, ∏ j : Fin m, x j ^ α j ∂γ[m] := by
    rw [integral_finsetSum P.support fun α _ ↦
      (integrable_prod_pow_pi_gaussianReal (fun j ↦ α j)).const_mul (P.coeff α)]
    exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
  rw [hL, hR]; exact Finset.sum_congr rfl fun α hα ↦ by rw [hmono α hα]

/-- **Monomial characterization of total-degree exactness**: `R` is exact of total degree `d` if
and only if it integrates every monomial `∏ j, x j ^ e j` of total degree `∑ j, e j ≤ d` exactly. -/
theorem isExactOfDegree_iff_monomial (R : GaussianRule m M) (d : ℕ) :
    R.IsExactOfDegree d ↔ ∀ e : Fin m → ℕ, (∑ j : Fin m, e j) ≤ d →
      R.eval (fun x ↦ ∏ j : Fin m, x j ^ e j) = ∫ x : Fin m → ℝ, ∏ j : Fin m, x j ^ e j ∂γ[m] :=
  ⟨fun hR e he ↦ by
    let P : MvPolynomial (Fin m) ℝ := MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) 1
    have hPdeg : P.totalDegree ≤ d :=
      (MvPolynomial.totalDegree_monomial_le _ _).trans (by simpa [Finsupp.sum_fintype] using he)
    have hPeval : (fun x : Fin m → ℝ ↦ MvPolynomial.eval x P) = fun x ↦ ∏ j : Fin m, x j ^ e j := by
      ext x; simp [P, MvPolynomial.eval_monomial, Finsupp.prod_fintype]
    simpa only [hPeval] using hR P hPdeg,
   fun he P hP ↦ exact_linear_combination P fun α hα ↦ he (fun j ↦ α j) (by
    have hle := MvPolynomial.le_totalDegree hα
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hle; exact hle.trans hP)⟩

/-- **Monomial characterization of coordinate-degree exactness**: `R` is exact of coordinate degree
`d` if and only if it integrates every monomial `∏ j, x j ^ e j` with `∀ j, e j ≤ d` exactly. -/
theorem isExactOfCoordDegree_iff_prod_pow (R : GaussianRule m M) (d : ℕ) :
    R.IsExactOfCoordDegree d ↔ ∀ e : Fin m → ℕ, (∀ j : Fin m, e j ≤ d) →
      R.eval (fun x ↦ ∏ j : Fin m, x j ^ e j) = ∫ x : Fin m → ℝ, ∏ j : Fin m, x j ^ e j ∂γ[m] :=
  ⟨fun hR e he ↦ by
    let P : MvPolynomial (Fin m) ℝ := MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) 1
    have hPdeg : ∀ j : Fin m, P.degreeOf j ≤ d := fun j ↦ by
      rw [MvPolynomial.degreeOf_monomial_eq _ j one_ne_zero]; exact he j
    have hPeval : (fun x : Fin m → ℝ ↦ MvPolynomial.eval x P) = fun x ↦ ∏ j : Fin m, x j ^ e j := by
      ext x; simp [P, MvPolynomial.eval_monomial, Finsupp.prod_fintype]
    simpa only [hPeval] using hR P hPdeg,
   fun he P hP ↦ exact_linear_combination P fun α hα ↦ he (fun j ↦ α j) fun j ↦
    (MvPolynomial.monomial_le_degreeOf j hα).trans (hP j)⟩

/-- **Affine transport exactness**: if `R` is exact of total degree `d` and `P` has total degree
at most `d`, then `R.affineEval μ Λ` integrates `P` exactly against `ξ ↦ μ + Λ *ᵥ ξ`. -/
theorem IsExactOfDegree.eval_affine {R : GaussianRule m M} {d : ℕ} (hR : R.IsExactOfDegree d)
    (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) {P : MvPolynomial (Fin m) ℝ}
    (hP : P.totalDegree ≤ d) :
    R.affineEval μ Λ (fun y ↦ MvPolynomial.eval y P) =
      ∫ ξ : Fin m → ℝ, MvPolynomial.eval (μ + Λ *ᵥ ξ) P ∂γ[m] := by
  let Q : MvPolynomial (Fin m) ℝ := MvPolynomial.aeval (affineMvPolySubst μ Λ) P
  have hQdeg : Q.totalDegree ≤ d := (totalDegree_aeval_affineMvPolySubst_le μ Λ P).trans hP
  have hQfun : (fun ξ : Fin m → ℝ ↦ MvPolynomial.eval ξ Q) =
      fun ξ ↦ MvPolynomial.eval (μ + Λ *ᵥ ξ) P :=
    funext (eval_affineMvPolySubst μ Λ P)
  rw [affineEval_eq_eval, ← hQfun]; exact hR Q hQdeg

/-- **Multivariate Gaussian pushforward form of affine transport exactness**: for `R` exact of
total degree `d` and `P` of total degree at most `d`, `R.affineEval μ Λ` equals the expectation of
`P` under `multivariateGaussian (WithLp.toLp 2 μ) (Λ * Λᵀ)`. -/
theorem IsExactOfDegree.affineEval_eq_integral_multivariateGaussian {R : GaussianRule m M} {d : ℕ}
    (hR : R.IsExactOfDegree d) (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ)
    {P : MvPolynomial (Fin m) ℝ} (hP : P.totalDegree ≤ d) :
    R.affineEval μ Λ (fun y ↦ MvPolynomial.eval y P) =
      ∫ y : EuclideanSpace ℝ (Fin m), MvPolynomial.eval y.ofLp P
        ∂(multivariateGaussian (WithLp.toLp 2 μ) (Λ * Λᵀ)) := by
  rw [hR.eval_affine μ Λ hP]
  have hmap : γ[m].map (fun ξ : Fin m → ℝ ↦ WithLp.toLp 2 (μ + Λ *ᵥ ξ)) =
      multivariateGaussian (WithLp.toLp 2 μ) (Λ * Λᵀ) := by
    have hcomp : (fun ξ : Fin m → ℝ ↦ WithLp.toLp 2 (μ + Λ *ᵥ ξ)) =
        (fun x : EuclideanSpace ℝ (Fin m) ↦ Λ.toEuclideanLin x + WithLp.toLp 2 μ) ∘
          (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) := by
      ext ξ i; simp [Matrix.mulVec, dotProduct, add_comm]
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), map_pi_eq_stdGaussian,
      ← multivariateGaussian_zero_one,
      TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one Λ
        (WithLp.toLp 2 μ)]
    simp
  have hpoly : ∀ S : MvPolynomial (Fin m) ℝ,
      Continuous (fun x : Fin m → ℝ ↦ MvPolynomial.eval x S) := fun S ↦ by
    induction S using MvPolynomial.induction_on with
    | C a => simpa using continuous_const
    | add p q hp hq => simp only [map_add]; fun_prop
    | mul_X p j hp => simp only [map_mul, MvPolynomial.eval_X]; fun_prop
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin m) ↦ MvPolynomial.eval y.ofLp P) :=
    (hpoly P).comp (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ))
  rw [← hmap, integral_map (by fun_prop) hcont.aestronglyMeasurable]

end EvalAndPredicates

end GaussianRule

/-! ### 2. Second-Order Fourier--Hermite Estimators and Exactness Criterion -/

section FourierHermite

variable {m M : ℕ}

/-- Cubature estimator for the zeroth-order Fourier--Hermite coefficient
`a_G = ∑ i, R.weights i * g (μ + Λ *ᵥ R.nodes i)`. -/
def fhCoeffA (R : GaussianRule m M) (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ)
    (g : (Fin m → ℝ) → ℝ) : ℝ :=
  ∑ i : Fin M, R.weights i * g (μ + Λ *ᵥ R.nodes i)

theorem fhCoeffA_def (R : GaussianRule m M) (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) :
    fhCoeffA R μ Λ = fun g ↦ ∑ i : Fin M, R.weights i * g (μ + Λ *ᵥ R.nodes i) := by
  unfold fhCoeffA; rfl

@[simp, grind =] theorem fhCoeffA_apply (R : GaussianRule m M) (μ : Fin m → ℝ)
    (Λ : Matrix (Fin m) (Fin m) ℝ) (g : (Fin m → ℝ) → ℝ) :
    fhCoeffA R μ Λ g = ∑ i : Fin M, R.weights i * g (μ + Λ *ᵥ R.nodes i) := by
  unfold fhCoeffA; rfl

theorem fhCoeffA_eq_affineEval (R : GaussianRule m M) (μ : Fin m → ℝ)
    (Λ : Matrix (Fin m) (Fin m) ℝ) (g : (Fin m → ℝ) → ℝ) :
    fhCoeffA R μ Λ g = R.affineEval μ Λ g := by
  rw [fhCoeffA_apply, GaussianRule.affineEval_apply]

/-- Cubature estimator for the first-order Fourier--Hermite vector coefficient
`b_G = ∑ i, R.weights i * g (μ + Λ *ᵥ R.nodes i) • R.nodes i`. -/
def fhCoeffB (R : GaussianRule m M) (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ)
    (g : (Fin m → ℝ) → ℝ) : Fin m → ℝ :=
  fun j ↦ ∑ i : Fin M, R.weights i * g (μ + Λ *ᵥ R.nodes i) * R.nodes i j

theorem fhCoeffB_def (R : GaussianRule m M) (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ)
    (g : (Fin m → ℝ) → ℝ) :
    fhCoeffB R μ Λ g = fun j ↦ ∑ i : Fin M, R.weights i * g (μ + Λ *ᵥ R.nodes i) * R.nodes i j :=
  by unfold fhCoeffB; rfl

@[simp, grind =] theorem fhCoeffB_apply (R : GaussianRule m M) (μ : Fin m → ℝ)
    (Λ : Matrix (Fin m) (Fin m) ℝ) (g : (Fin m → ℝ) → ℝ) (j : Fin m) :
    fhCoeffB R μ Λ g j = ∑ i : Fin M, R.weights i * g (μ + Λ *ᵥ R.nodes i) * R.nodes i j := by
  unfold fhCoeffB; rfl

theorem fhCoeffB_eq_sum (R : GaussianRule m M) (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ)
    (g : (Fin m → ℝ) → ℝ) :
    fhCoeffB R μ Λ g = ∑ i : Fin M, (R.weights i * g (μ + Λ *ᵥ R.nodes i)) • R.nodes i := by
  ext j; simp [Finset.sum_apply, smul_eq_mul]

/-- Cubature estimator for the second-order Fourier--Hermite matrix coefficient
`C_G = ∑ i, R.weights i * g (μ + Λ *ᵥ R.nodes i) • (ξ_i ξ_iᵀ - I)`. -/
def fhCoeffC (R : GaussianRule m M) (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ)
    (g : (Fin m → ℝ) → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j k ↦ ∑ i : Fin M, R.weights i * g (μ + Λ *ᵥ R.nodes i) *
    (R.nodes i j * R.nodes i k - (1 : Matrix (Fin m) (Fin m) ℝ) j k)

theorem fhCoeffC_def (R : GaussianRule m M) (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ)
    (g : (Fin m → ℝ) → ℝ) :
    fhCoeffC R μ Λ g = Matrix.of fun j k ↦ ∑ i : Fin M, R.weights i * g (μ + Λ *ᵥ R.nodes i) *
      (R.nodes i j * R.nodes i k - (1 : Matrix (Fin m) (Fin m) ℝ) j k) := by
  unfold fhCoeffC; rfl

@[simp, grind =] theorem fhCoeffC_apply (R : GaussianRule m M) (μ : Fin m → ℝ)
    (Λ : Matrix (Fin m) (Fin m) ℝ) (g : (Fin m → ℝ) → ℝ) (j k : Fin m) :
    fhCoeffC R μ Λ g j k = ∑ i : Fin M, R.weights i * g (μ + Λ *ᵥ R.nodes i) *
      (R.nodes i j * R.nodes i k - (1 : Matrix (Fin m) (Fin m) ℝ) j k) := by
  unfold fhCoeffC; rfl

theorem fhCoeffC_eq_sum (R : GaussianRule m M) (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ)
    (g : (Fin m → ℝ) → ℝ) :
    fhCoeffC R μ Λ g = ∑ i : Fin M, (R.weights i * g (μ + Λ *ᵥ R.nodes i)) •
      (Matrix.vecMulVec (R.nodes i) (R.nodes i) - 1) := by
  ext j k; simp [Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul]

theorem fhCoeffC_isSymm (R : GaussianRule m M) (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ)
    (g : (Fin m → ℝ) → ℝ) : (fhCoeffC R μ Λ g).IsSymm := by
  ext j k; simp only [Matrix.transpose_apply, fhCoeffC_apply]
  have h1 : (1 : Matrix (Fin m) (Fin m) ℝ) k j = (1 : Matrix (Fin m) (Fin m) ℝ) j k := by
    simp only [Matrix.one_apply, eq_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm (R.nodes i k) (R.nodes i j), h1]

/-- Exact zeroth-order Fourier--Hermite coefficient `E[g (μ + Λ *ᵥ ξ)]` under `ξ ∼ N(0, I_m)`. -/
def exactFHCoeffA (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) (g : (Fin m → ℝ) → ℝ) : ℝ :=
  ∫ ξ : Fin m → ℝ, g (μ + Λ *ᵥ ξ) ∂γ[m]

theorem exactFHCoeffA_def (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) :
    exactFHCoeffA μ Λ = fun g ↦ ∫ ξ : Fin m → ℝ, g (μ + Λ *ᵥ ξ) ∂γ[m] := by
  unfold exactFHCoeffA; rfl

@[simp, grind =] theorem exactFHCoeffA_apply (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ)
    (g : (Fin m → ℝ) → ℝ) : exactFHCoeffA μ Λ g = ∫ ξ : Fin m → ℝ, g (μ + Λ *ᵥ ξ) ∂γ[m] := by
  unfold exactFHCoeffA; rfl

/-- Exact first-order Fourier--Hermite coefficient `E[g (μ + Λ *ᵥ ξ) ξ]` under `ξ ∼ N(0, I_m)`. -/
def exactFHCoeffB (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) (g : (Fin m → ℝ) → ℝ) :
    Fin m → ℝ :=
  fun j ↦ ∫ ξ : Fin m → ℝ, g (μ + Λ *ᵥ ξ) * ξ j ∂γ[m]

theorem exactFHCoeffB_def (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) (g : (Fin m → ℝ) → ℝ) :
    exactFHCoeffB μ Λ g = fun j ↦ ∫ ξ : Fin m → ℝ, g (μ + Λ *ᵥ ξ) * ξ j ∂γ[m] := by
  unfold exactFHCoeffB; rfl

@[simp, grind =] theorem exactFHCoeffB_apply (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ)
    (g : (Fin m → ℝ) → ℝ) (j : Fin m) :
    exactFHCoeffB μ Λ g j = ∫ ξ : Fin m → ℝ, g (μ + Λ *ᵥ ξ) * ξ j ∂γ[m] := by
  unfold exactFHCoeffB; rfl

/-- Exact second-order Fourier--Hermite coefficient `E[g (μ + Λ *ᵥ ξ) (ξ ξᵀ - I)]` under
`ξ ∼ N(0, I_m)`. -/
def exactFHCoeffC (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) (g : (Fin m → ℝ) → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j k ↦
    ∫ ξ : Fin m → ℝ, g (μ + Λ *ᵥ ξ) * (ξ j * ξ k - (1 : Matrix (Fin m) (Fin m) ℝ) j k) ∂γ[m]

theorem exactFHCoeffC_def (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) (g : (Fin m → ℝ) → ℝ) :
    exactFHCoeffC μ Λ g = Matrix.of fun j k ↦ ∫ ξ : Fin m → ℝ,
      g (μ + Λ *ᵥ ξ) * (ξ j * ξ k - (1 : Matrix (Fin m) (Fin m) ℝ) j k) ∂γ[m] := by
  unfold exactFHCoeffC; rfl

@[simp, grind =] theorem exactFHCoeffC_apply (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ)
    (g : (Fin m → ℝ) → ℝ) (j k : Fin m) : exactFHCoeffC μ Λ g j k = ∫ ξ : Fin m → ℝ,
      g (μ + Λ *ᵥ ξ) * (ξ j * ξ k - (1 : Matrix (Fin m) (Fin m) ℝ) j k) ∂γ[m] := by
  unfold exactFHCoeffC; rfl

/-- Exactness of `fhCoeffA` when `R` is exact of degree `d` and `P.totalDegree ≤ d`. -/
theorem fhCoeffA_eq_exact_of_poly {R : GaussianRule m M} {d : ℕ} (hR : R.IsExactOfDegree d)
    (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) {P : MvPolynomial (Fin m) ℝ}
    (hP : P.totalDegree ≤ d) :
    fhCoeffA R μ Λ (fun y ↦ MvPolynomial.eval y P) =
      exactFHCoeffA μ Λ (fun y ↦ MvPolynomial.eval y P) :=
  hR.eval_affine μ Λ hP

/-- Exactness of `fhCoeffB` when `R` is exact of degree `d + 1` and `P.totalDegree ≤ d`. -/
theorem fhCoeffB_eq_exact_of_poly {R : GaussianRule m M} {d : ℕ} (hR : R.IsExactOfDegree (d + 1))
    (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) {P : MvPolynomial (Fin m) ℝ}
    (hP : P.totalDegree ≤ d) :
    fhCoeffB R μ Λ (fun y ↦ MvPolynomial.eval y P) =
      exactFHCoeffB μ Λ (fun y ↦ MvPolynomial.eval y P) := by
  ext j
  let Q : MvPolynomial (Fin m) ℝ := MvPolynomial.aeval (affineMvPolySubst μ Λ) P * MvPolynomial.X j
  have hQdeg : Q.totalDegree ≤ d + 1 := (MvPolynomial.totalDegree_mul _ _).trans
    (Nat.add_le_add ((totalDegree_aeval_affineMvPolySubst_le μ Λ P).trans hP) (by simp))
  have hQfun : (fun ξ : Fin m → ℝ ↦ MvPolynomial.eval ξ Q) =
      fun ξ ↦ MvPolynomial.eval (μ + Λ *ᵥ ξ) P * ξ j :=
    funext fun ξ ↦ by rw [map_mul, eval_affineMvPolySubst, MvPolynomial.eval_X]
  rw [fhCoeffB_apply, exactFHCoeffB_apply]; simp_rw [mul_assoc]
  change R.eval (fun ξ ↦ MvPolynomial.eval (μ + Λ *ᵥ ξ) P * ξ j) = _
  rw [← hQfun]; exact hR Q hQdeg

/-- Exactness of `fhCoeffC` when `R` is exact of degree `d + 2` and `P.totalDegree ≤ d`. -/
theorem fhCoeffC_eq_exact_of_poly {R : GaussianRule m M} {d : ℕ} (hR : R.IsExactOfDegree (d + 2))
    (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) {P : MvPolynomial (Fin m) ℝ}
    (hP : P.totalDegree ≤ d) :
    fhCoeffC R μ Λ (fun y ↦ MvPolynomial.eval y P) =
      exactFHCoeffC μ Λ (fun y ↦ MvPolynomial.eval y P) := by
  ext j k
  let H : MvPolynomial (Fin m) ℝ :=
    MvPolynomial.X j * MvPolynomial.X k - MvPolynomial.C ((1 : Matrix (Fin m) (Fin m) ℝ) j k)
  let Q : MvPolynomial (Fin m) ℝ := MvPolynomial.aeval (affineMvPolySubst μ Λ) P * H
  have hHdeg : H.totalDegree ≤ 2 := (MvPolynomial.totalDegree_sub _ _).trans
    (max_le ((MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X]))
      (by simp))
  have hQdeg : Q.totalDegree ≤ d + 2 := (MvPolynomial.totalDegree_mul _ _).trans
    (Nat.add_le_add ((totalDegree_aeval_affineMvPolySubst_le μ Λ P).trans hP) hHdeg)
  have hQfun : (fun ξ : Fin m → ℝ ↦ MvPolynomial.eval ξ Q) =
      fun ξ ↦ MvPolynomial.eval (μ + Λ *ᵥ ξ) P * (ξ j * ξ k - (1 : Matrix (Fin m) (Fin m) ℝ) j k) :=
    funext fun ξ ↦ by
      rw [map_mul, eval_affineMvPolySubst, map_sub, map_mul, MvPolynomial.eval_X,
        MvPolynomial.eval_X, MvPolynomial.eval_C]
  rw [fhCoeffC_apply, exactFHCoeffC_apply]; simp_rw [mul_assoc]
  change R.eval (fun ξ ↦ MvPolynomial.eval (μ + Λ *ᵥ ξ) P *
    (ξ j * ξ k - (1 : Matrix (Fin m) (Fin m) ℝ) j k)) = _
  rw [← hQfun]; exact hR Q hQdeg

/-- **Combined second-order Fourier--Hermite exactness criterion**: whenever `R` is exact of total
degree `d + 2` and `P : MvPolynomial (Fin m) ℝ` has total degree at most `d`, the cubature
estimators `(fhCoeffA, fhCoeffB, fhCoeffC)` all coincide with `(exactFHCoeffA, exactFHCoeffB,
exactFHCoeffC)`. -/
theorem fhCoeff_eq_exact_of_poly {R : GaussianRule m M} {d : ℕ} (hR : R.IsExactOfDegree (d + 2))
    (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) {P : MvPolynomial (Fin m) ℝ}
    (hP : P.totalDegree ≤ d) :
    fhCoeffA R μ Λ (fun y ↦ MvPolynomial.eval y P) =
        exactFHCoeffA μ Λ (fun y ↦ MvPolynomial.eval y P) ∧
      fhCoeffB R μ Λ (fun y ↦ MvPolynomial.eval y P) =
        exactFHCoeffB μ Λ (fun y ↦ MvPolynomial.eval y P) ∧
      fhCoeffC R μ Λ (fun y ↦ MvPolynomial.eval y P) =
        exactFHCoeffC μ Λ (fun y ↦ MvPolynomial.eval y P) :=
  ⟨fhCoeffA_eq_exact_of_poly (hR.mono (by omega)) μ Λ hP,
   fhCoeffB_eq_exact_of_poly (hR.mono (by omega)) μ Λ hP,
   fhCoeffC_eq_exact_of_poly hR μ Λ hP⟩

end FourierHermite

/-! ### 3. One-Dimensional Gauss--Hermite Quadrature -/

section GaussHermite1D

private lemma hermiteIntegralLinearMap_physicistsHermiteR_mul_eq_zero (p : ℕ) :
    ∀ Q : ℝ[X], Q.degree < p →
      Polynomial.hermiteIntegralLinearMap (Polynomial.physicistsHermiteR p * Q) = 0 := by
  suffices hmain : ∀ n : ℕ, ∀ Q : ℝ[X], Q.natDegree ≤ n → Q.degree < p →
      Polynomial.hermiteIntegralLinearMap (Polynomial.physicistsHermiteR p * Q) = 0 from
    fun Q hQ ↦ hmain Q.natDegree Q le_rfl hQ
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q hQnat hQdeg
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · set k := Q.natDegree
      have hk_lt_p : k < p := by
        rw [Polynomial.degree_eq_natDegree hQ0] at hQdeg; exact WithBot.coe_lt_coe.mp hQdeg
      let c : ℝ := Q.leadingCoeff / (Polynomial.physicistsHermiteR k).leadingCoeff
      set R := Q - Polynomial.C c * Polynomial.physicistsHermiteR k
      have hlc_ne : (Polynomial.physicistsHermiteR k).leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.physicistsHermiteR_ne_zero k)
      have hR_int :
          Polynomial.hermiteIntegralLinearMap (Polynomial.physicistsHermiteR p * R) = 0 := by
        by_cases hR0 : R = 0
        · simp [hR0]
        · have hRnat_le : R.natDegree ≤ k := (Polynomial.natDegree_sub_le _ _).trans (max_le le_rfl
            ((Polynomial.natDegree_C_mul_le _ _).trans
              (Polynomial.natDegree_physicistsHermiteR k).le))
          have hR_coeff : R.coeff k = 0 := by
            simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
            rw [show Q.coeff k = Q.leadingCoeff from rfl,
              show (Polynomial.physicistsHermiteR k).coeff k =
                (Polynomial.physicistsHermiteR k).leadingCoeff by
                  rw [Polynomial.leadingCoeff, Polynomial.natDegree_physicistsHermiteR k]]
            dsimp only [c]; rw [div_mul_cancel₀ _ hlc_ne, sub_self]
          have hRnat_lt : R.natDegree < k := lt_of_le_of_ne hRnat_le fun heq ↦
            Polynomial.leadingCoeff_ne_zero.mpr hR0 (by rw [Polynomial.leadingCoeff, heq, hR_coeff])
          have hRdeg : R.degree < p := by
            rw [Polynomial.degree_eq_natDegree hR0]
            exact WithBot.coe_lt_coe.mpr (hRnat_lt.trans hk_lt_p)
          exact ih R.natDegree (hRnat_lt.trans_le hQnat) R le_rfl hRdeg
      have hsplit : Polynomial.physicistsHermiteR p * Q = Polynomial.physicistsHermiteR p * R +
          c • (Polynomial.physicistsHermiteR p * Polynomial.physicistsHermiteR k) := by
        simp only [R, Polynomial.smul_eq_C_mul]; ring
      have horth : Polynomial.hermiteIntegralLinearMap
          (Polynomial.physicistsHermiteR p * Polynomial.physicistsHermiteR k) = 0 := by
        rw [Polynomial.hermiteIntegralLinearMap_apply]
        simpa [Polynomial.eval_mul, hk_lt_p.ne'] using
          Polynomial.integral_physicistsHermiteR_mul_exp_neg_sq p k
      rw [hsplit, map_add, map_smul, hR_int, horth, smul_zero, add_zero]

private lemma physicistsHermiteR_eq_leadingCoeff_mul_nodal (p : ℕ) :
    Polynomial.physicistsHermiteR p =
      Polynomial.C (Polynomial.physicistsHermiteR p).leadingCoeff *
        Lagrange.nodal Finset.univ (Polynomial.hermiteZero p) := by
  have hinj := (Polynomial.strictMono_hermiteZero p).injective
  have himg : Finset.univ.image (Polynomial.hermiteZero p) =
      (Polynomial.physicistsHermiteR p).roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
      exact Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots_physicistsHermiteR_iff_exists_hermiteZero p).mpr ⟨j, rfl⟩)
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
        Polynomial.card_roots_toFinset_physicistsHermiteR]
  have hsplit := (Polynomial.splits_physicistsHermiteR p).eq_prod_roots
  nth_rw 1 [hsplit]
  rw [← Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots_physicistsHermiteR p)]
  change Polynomial.C _ * (Polynomial.physicistsHermiteR p).roots.toFinset.prod
    (fun a ↦ Polynomial.X - Polynomial.C a) = _
  rw [← himg, Finset.prod_image fun _ _ _ _ hij ↦ hinj hij, Lagrange.nodal]

private lemma hermiteIntegralLinearMap_sq_pos (q : ℝ[X]) (hq : q ≠ 0) :
    0 < Polynomial.hermiteIntegralLinearMap (q ^ 2) := by
  rw [Polynomial.hermiteIntegralLinearMap_apply]
  have hint := Polynomial.integrable_eval_mul_exp_neg_sq (q ^ 2)
  rw [integral_pos_iff_support_of_nonneg (fun x ↦ by rw [Polynomial.eval_pow]; positivity) hint]
  have hx0 : ∃ x₀ : ℝ, q.eval x₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hq (Polynomial.funext fun x ↦ by simpa using hall x)
  obtain ⟨x₀, hx0⟩ := hx0
  have hU_open : IsOpen {x : ℝ | 0 < (q ^ 2).eval x * Real.exp (-x ^ 2)} :=
    isOpen_lt continuous_const
      ((q ^ 2).continuous.mul (Real.continuous_exp.comp (continuous_pow 2).neg))
  exact (hU_open.measure_pos volume ⟨x₀, by dsimp; rw [Polynomial.eval_pow]; positivity⟩).trans_le
    (measure_mono fun x hx ↦ Function.mem_support.mpr (ne_of_gt hx))

/-- The `p`-point one-dimensional Gauss--Hermite quadrature rule on `ℝ` for `N(0, 1)`, using
probabilists' Hermite zeros `Polynomial.probabilistsHermiteZero p` and normalized Christoffel
weights. -/
def gaussHermite1DRule (p : ℕ) : GaussianRule 1 p where
  nodes j := fun _ ↦ Polynomial.probabilistsHermiteZero p j
  weights j := Polynomial.christoffelNumber Polynomial.hermiteIntegralLinearMap
    (Polynomial.hermiteZero p) j / Real.sqrt Real.pi

theorem gaussHermite1DRule_def (p : ℕ) : gaussHermite1DRule p =
    ⟨fun j _ ↦ Polynomial.probabilistsHermiteZero p j, fun j ↦ Polynomial.christoffelNumber
      Polynomial.hermiteIntegralLinearMap (Polynomial.hermiteZero p) j / Real.sqrt Real.pi⟩ := by
  unfold gaussHermite1DRule; rfl

@[simp, grind =] theorem gaussHermite1DRule_nodes (p : ℕ) (j : Fin p) (k : Fin 1) :
    (gaussHermite1DRule p).nodes j k = Polynomial.probabilistsHermiteZero p j := by
  rw [gaussHermite1DRule_def]

@[simp, grind =] theorem gaussHermite1DRule_weights (p : ℕ) (j : Fin p) :
    (gaussHermite1DRule p).weights j = Polynomial.christoffelNumber
      Polynomial.hermiteIntegralLinearMap (Polynomial.hermiteZero p) j / Real.sqrt Real.pi := by
  rw [gaussHermite1DRule_def]

/-- All weights of the `p`-point Gauss--Hermite rule are strictly positive. -/
theorem gaussHermite1DRule_isPositive (p : ℕ) : (gaussHermite1DRule p).IsPositive := fun j ↦ by
  rw [gaussHermite1DRule_weights]
  exact div_pos (Polynomial.christoffelNumber_pos
    (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.physicistsHermiteR_ne_zero p))
    (Polynomial.strictMono_hermiteZero p).injective (physicistsHermiteR_eq_leadingCoeff_mul_nodal p)
    (hermiteIntegralLinearMap_physicistsHermiteR_mul_eq_zero p)
    hermiteIntegralLinearMap_sq_pos j) (Real.sqrt_pos.mpr Real.pi_pos)

/-- **One-dimensional Gauss--Hermite exactness**: for `q.natDegree < 2 * p`,
`(gaussHermite1DRule p).eval` integrates `q` exactly against `gaussianReal 0 1`. -/
theorem gaussHermite1DRule_exact_poly (p : ℕ) (q : ℝ[X]) (hq : q.natDegree < 2 * p) :
    (gaussHermite1DRule p).eval (fun x ↦ q.eval (x 0)) =
      ∫ x : ℝ, q.eval x ∂(gaussianReal 0 1) := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  let r : ℝ[X] := q.comp (Polynomial.C (Real.sqrt 2) * Polynomial.X)
  have hr_nat : r.natDegree ≤ q.natDegree := Polynomial.natDegree_comp_le.trans
    ((Nat.mul_le_mul_left q.natDegree
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)).trans_eq
      (mul_one _))
  have hr_deg : r.degree < (2 * p : ℕ) :=
    Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (hr_nat.trans_lt hq))
  have hquad := Polynomial.quadrature_exact_of_degree_lt_two_mul
    (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.physicistsHermiteR_ne_zero p))
    (Polynomial.strictMono_hermiteZero p).injective (physicistsHermiteR_eq_leadingCoeff_mul_nodal p)
    (hermiteIntegralLinearMap_physicistsHermiteR_mul_eq_zero p) hr_deg
  have hr_eval : ∀ t : ℝ, r.eval t = q.eval (Real.sqrt 2 * t) :=
    fun t ↦ by simp [r, Polynomial.eval_comp]
  have hint : ∫ x : ℝ, q.eval x ∂(gaussianReal 0 1) =
      (Real.sqrt Real.pi)⁻¹ * Polynomial.hermiteIntegralLinearMap r := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hfn : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • q.eval x) =
        fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (q.eval x * Real.exp (-(x ^ 2 / 2))) := by
      ext x; rw [smul_eq_mul, gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero, neg_div]; ring
    rw [hfn, integral_const_mul, Polynomial.hermiteIntegralLinearMap_apply]
    have hcomp := Measure.integral_comp_mul_left
      (fun x : ℝ ↦ q.eval x * Real.exp (-(x ^ 2 / 2))) (Real.sqrt 2)
    have hfn2 : (fun t : ℝ ↦ q.eval (Real.sqrt 2 * t) *
          Real.exp (-((Real.sqrt 2 * t) ^ 2 / 2))) = fun t ↦ r.eval t * Real.exp (-t ^ 2) := by
      ext t; rw [hr_eval t, mul_pow, Real.sq_sqrt zero_le_two, show 2 * t ^ 2 / 2 = t ^ 2 by ring]
    rw [hfn2, smul_eq_mul, abs_of_pos (inv_pos.mpr hs2)] at hcomp
    have hI : ∫ x : ℝ, q.eval x * Real.exp (-(x ^ 2 / 2)) =
        Real.sqrt 2 * ∫ t : ℝ, r.eval t * Real.exp (-t ^ 2) := by
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hs2.ne', one_mul]
    rw [hI, Real.sqrt_mul zero_le_two, mul_inv]
    have hinv : (Real.sqrt 2)⁻¹ * (Real.sqrt Real.pi)⁻¹ * Real.sqrt 2 = (Real.sqrt Real.pi)⁻¹ := by
      field_simp [hs2.ne']
    rw [← mul_assoc, hinv, mul_comm]
  rw [hint, hquad, Finset.mul_sum, GaussianRule.eval_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [gaussHermite1DRule_weights, gaussHermite1DRule_nodes, hr_eval,
    Polynomial.probabilistsHermiteZero_eq_sqrt_two_mul_hermiteZero, div_eq_mul_inv]; ring

theorem gaussHermite1DRule_sum_weights (p : ℕ) (hp : 1 ≤ p) :
    ∑ j : Fin p, (gaussHermite1DRule p).weights j = 1 := by
  simpa [GaussianRule.eval_apply, integral_const] using
    gaussHermite1DRule_exact_poly p 1 (by simp; omega)

theorem gaussHermite1DRule_isExactOfCoordDegree (p : ℕ) (hp : 1 ≤ p) :
    (gaussHermite1DRule p).IsExactOfCoordDegree (2 * p - 1) := by
  rw [GaussianRule.isExactOfCoordDegree_iff_prod_pow]
  intro e he
  have h1 := gaussHermite1DRule_exact_poly p (Polynomial.X ^ e 0)
    (by simpa using Nat.lt_of_le_of_lt (he 0) (by omega))
  have hL : (gaussHermite1DRule p).eval (fun x ↦ ∏ j : Fin 1, x j ^ e j) =
      (gaussHermite1DRule p).eval (fun x ↦ (Polynomial.X ^ e 0).eval (x 0)) := by simp
  have hR : ∫ x : Fin 1 → ℝ, ∏ j : Fin 1, x j ^ e j ∂γ[1] =
      ∫ x : ℝ, (Polynomial.X ^ e 0).eval x ∂(gaussianReal 0 1) := by
    rw [integral_fintype_prod_eq_prod (f := fun (j : Fin 1) (t : ℝ) ↦ t ^ e j), Fin.prod_univ_one]
    simp
  rw [hL, hR, h1]

theorem gaussHermite1DRule_isExactOfDegree (p : ℕ) (hp : 1 ≤ p) :
    (gaussHermite1DRule p).IsExactOfDegree (2 * p - 1) :=
  (gaussHermite1DRule_isExactOfCoordDegree p hp).isExactOfDegree

/-- Explicit `p = 3` Gauss--Hermite nodes: `{-√3, 0, √3}`. -/
theorem gaussHermite1DRule_three_nodes :
    (gaussHermite1DRule 3).nodes 0 0 = -Real.sqrt 3 ∧
      (gaussHermite1DRule 3).nodes 1 0 = 0 ∧
      (gaussHermite1DRule 3).nodes 2 0 = Real.sqrt 3 := by
  simp only [gaussHermite1DRule_nodes]; exact Polynomial.probabilistsHermiteZero_three

/-- Explicit `p = 3` Gauss--Hermite weights: `{1/6, 2/3, 1/6}`. -/
theorem gaussHermite1DRule_three_weights :
    (gaussHermite1DRule 3).weights 0 = 1 / 6 ∧
      (gaussHermite1DRule 3).weights 1 = 2 / 3 ∧
      (gaussHermite1DRule 3).weights 2 = 1 / 6 := by
  obtain ⟨hn0, hn1, hn2⟩ := gaussHermite1DRule_three_nodes
  have h0 := gaussHermite1DRule_exact_poly 3 1 (by norm_num)
  have h1 := gaussHermite1DRule_exact_poly 3 Polynomial.X (by norm_num)
  have h2 := gaussHermite1DRule_exact_poly 3 (Polynomial.X ^ 2) (by norm_num)
  rw [show ∫ x : ℝ, (1 : ℝ[X]).eval x ∂(gaussianReal 0 1) = 1 from by simp] at h0
  rw [show ∫ x : ℝ, Polynomial.X.eval x ∂(gaussianReal 0 1) = 0 from by simp] at h1
  rw [show ∫ x : ℝ, (Polynomial.X ^ 2).eval x ∂(gaussianReal 0 1) = 1 from by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1] at h2
  rw [GaussianRule.eval_apply, Fin.sum_univ_three] at h0 h1 h2
  simp only [Polynomial.eval_one, mul_one, Polynomial.eval_X, Polynomial.eval_pow] at h0 h1 h2
  rw [hn0, hn1, hn2] at h1 h2
  simp only [neg_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), zero_pow two_ne_zero,
    mul_zero, add_zero] at h1 h2
  have h02 : (gaussHermite1DRule 3).weights 0 = (gaussHermite1DRule 3).weights 2 :=
    (sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
      ((gaussHermite1DRule 3).weights 2 - (gaussHermite1DRule 3).weights 0) * Real.sqrt 3 =
        0)).resolve_right (Real.sqrt_pos.mpr (by norm_num)).ne')).symm
  exact ⟨by linarith, by linarith, by linarith⟩
end GaussHermite1D

/-! ### 4. Tensor-Product Multivariate Gauss--Hermite Quadrature -/

section GaussHermiteTensor

/-- The `p^m`-point tensor-product Gauss--Hermite quadrature rule on `ℝ^m`, indexed over
`Fin (p ^ m)` via `finFunctionFinEquiv : (Fin m → Fin p) ≃ Fin (p ^ m)`. -/
def gaussHermiteRule (m p : ℕ) : GaussianRule m (p ^ m) where
  nodes i := fun j ↦ Polynomial.probabilistsHermiteZero p (finFunctionFinEquiv.symm i j)
  weights i := ∏ j : Fin m, (gaussHermite1DRule p).weights (finFunctionFinEquiv.symm i j)

theorem gaussHermiteRule_def (m p : ℕ) :
    gaussHermiteRule m p =
      ⟨fun i j ↦ Polynomial.probabilistsHermiteZero p (finFunctionFinEquiv.symm i j),
       fun i ↦ ∏ j : Fin m, (gaussHermite1DRule p).weights (finFunctionFinEquiv.symm i j)⟩ := by
  unfold gaussHermiteRule; rfl

@[simp, grind =] theorem gaussHermiteRule_nodes (m p : ℕ) (i : Fin (p ^ m)) (j : Fin m) :
    (gaussHermiteRule m p).nodes i j =
      Polynomial.probabilistsHermiteZero p (finFunctionFinEquiv.symm i j) := by
  rw [gaussHermiteRule_def]

@[simp, grind =] theorem gaussHermiteRule_weights (m p : ℕ) (i : Fin (p ^ m)) :
    (gaussHermiteRule m p).weights i =
      ∏ j : Fin m, (gaussHermite1DRule p).weights (finFunctionFinEquiv.symm i j) := by
  rw [gaussHermiteRule_def]

/-- All weights of the tensor-product Gauss--Hermite rule are strictly positive. -/
theorem gaussHermiteRule_isPositive (m p : ℕ) : (gaussHermiteRule m p).IsPositive := fun i ↦ by
  rw [gaussHermiteRule_weights]
  exact Finset.prod_pos fun j _ ↦ gaussHermite1DRule_isPositive p (finFunctionFinEquiv.symm i j)

/-- Factorization of `(gaussHermiteRule m p).eval` on separable products `∏ j, f j (x j)`. -/
theorem gaussHermiteRule_eval_prod (m p : ℕ) (f : Fin m → ℝ → ℝ) :
    (gaussHermiteRule m p).eval (fun x ↦ ∏ j : Fin m, f j (x j)) =
      ∏ j : Fin m, ∑ k : Fin p,
        (gaussHermite1DRule p).weights k * f j (Polynomial.probabilistsHermiteZero p k) := by
  rw [GaussianRule.eval_apply]
  have heq : ∑ i : Fin (p ^ m), (gaussHermiteRule m p).weights i *
        ∏ j : Fin m, f j ((gaussHermiteRule m p).nodes i j) =
      ∑ α : Fin m → Fin p, ∏ j : Fin m,
        (gaussHermite1DRule p).weights (α j) *
          f j (Polynomial.probabilistsHermiteZero p (α j)) := by
    refine Fintype.sum_equiv finFunctionFinEquiv.symm _ _ fun i ↦ ?_
    simp only [gaussHermiteRule_weights, gaussHermiteRule_nodes, ← Finset.prod_mul_distrib]
  rw [heq, Fintype.prod_sum]

/-- The weights of the `p^m`-point tensor-product Gauss--Hermite rule sum to `1` for `1 ≤ p`. -/
theorem gaussHermiteRule_sum_weights (m p : ℕ) (hp : 1 ≤ p) :
    ∑ i : Fin (p ^ m), (gaussHermiteRule m p).weights i = 1 := by
  have h := gaussHermiteRule_eval_prod m p (fun _ _ ↦ 1)
  simp only [GaussianRule.eval_apply, Finset.prod_const_one, mul_one] at h
  rw [h]; exact Finset.prod_eq_one fun _ _ ↦ gaussHermite1DRule_sum_weights p hp

theorem gaussHermiteRule_isExactOfCoordDegree (m p : ℕ) (hp : 1 ≤ p) :
    (gaussHermiteRule m p).IsExactOfCoordDegree (2 * p - 1) := by
  rw [GaussianRule.isExactOfCoordDegree_iff_prod_pow]
  intro e he
  rw [gaussHermiteRule_eval_prod m p (fun j t ↦ t ^ e j),
    integral_fintype_prod_eq_prod (f := fun (j : Fin m) (t : ℝ) ↦ t ^ e j)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hej : e j < 2 * p := Nat.lt_of_le_of_lt (he j) (by omega)
  simpa [GaussianRule.eval_apply] using
    gaussHermite1DRule_exact_poly p (Polynomial.X ^ e j) (by simpa using hej)

/-- **Coordinate-degree exactness of tensor-product Gauss--Hermite quadrature**: for `1 ≤ p`,
`gaussHermiteRule m p` integrates every `P : MvPolynomial (Fin m) ℝ` with
`∀ j, P.degreeOf j < 2 * p` exactly against `γ[m]`. -/
theorem gaussHermiteRule_exact_coordDegree (m p : ℕ) (hp : 1 ≤ p)
    {P : MvPolynomial (Fin m) ℝ} (hP : ∀ j : Fin m, P.degreeOf j < 2 * p) :
    (gaussHermiteRule m p).eval (fun x ↦ MvPolynomial.eval x P) =
      ∫ x : Fin m → ℝ, MvPolynomial.eval x P ∂γ[m] :=
  gaussHermiteRule_isExactOfCoordDegree m p hp P fun j ↦ Nat.le_sub_one_of_lt (hP j)

theorem gaussHermiteRule_isExactOfDegree (m p : ℕ) (hp : 1 ≤ p) :
    (gaussHermiteRule m p).IsExactOfDegree (2 * p - 1) :=
  (gaussHermiteRule_isExactOfCoordDegree m p hp).isExactOfDegree

/-- **Total-degree exactness of tensor-product Gauss--Hermite quadrature**: for `1 ≤ p`,
`gaussHermiteRule m p` integrates every `P` with `P.totalDegree < 2 * p` exactly against `γ[m]`. -/
theorem gaussHermiteRule_exact_totalDegree (m p : ℕ) (hp : 1 ≤ p)
    {P : MvPolynomial (Fin m) ℝ} (hP : P.totalDegree < 2 * p) :
    (gaussHermiteRule m p).eval (fun x ↦ MvPolynomial.eval x P) =
      ∫ x : Fin m → ℝ, MvPolynomial.eval x P ∂γ[m] :=
  gaussHermiteRule_exact_coordDegree m p hp fun j ↦
    (MvPolynomial.degreeOf_le_totalDegree P j).trans_lt hP

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

/-- Positive instantiation: the `p^m`-point tensor-product Gauss--Hermite rule computes exact
second-order Fourier--Hermite coefficients `(a_G, b_G, C_G)` for every polynomial `P` with
`P.totalDegree + 3 ≤ 2 * p` (e.g. `p = 3` and `P.totalDegree ≤ 3`) under `μ + Λ *ᵥ ξ`. -/
theorem fhCoeff_gaussHermiteRule_eq_exact {m : ℕ} (p : ℕ) (hp : 1 ≤ p)
    (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) {P : MvPolynomial (Fin m) ℝ}
    (hP : P.totalDegree + 3 ≤ 2 * p) :
    fhCoeffA (gaussHermiteRule m p) μ Λ (fun y ↦ MvPolynomial.eval y P) =
        exactFHCoeffA μ Λ (fun y ↦ MvPolynomial.eval y P) ∧
      fhCoeffB (gaussHermiteRule m p) μ Λ (fun y ↦ MvPolynomial.eval y P) =
        exactFHCoeffB μ Λ (fun y ↦ MvPolynomial.eval y P) ∧
      fhCoeffC (gaussHermiteRule m p) μ Λ (fun y ↦ MvPolynomial.eval y P) =
        exactFHCoeffC μ Λ (fun y ↦ MvPolynomial.eval y P) :=
  fhCoeff_eq_exact_of_poly ((gaussHermiteRule_isExactOfDegree m p hp).mono (by omega)) μ Λ le_rfl

/-- Sharpness witness for `gaussHermite1DRule`: the `2`-point rule (exact up to degree `3`)
strictly underestimates the fourth standard Gaussian moment (`1 ≠ 3`). -/
theorem gaussHermite1DRule_two_ne_integral_pow_four :
    (gaussHermite1DRule 2).eval (fun x ↦ x 0 ^ 4) = 1 ∧
      ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
  obtain ⟨hn0, hn1⟩ := Polynomial.probabilistsHermiteZero_two
  have h0 := gaussHermite1DRule_exact_poly 2 1 (by norm_num)
  have h1 := gaussHermite1DRule_exact_poly 2 Polynomial.X (by norm_num)
  rw [show ∫ x : ℝ, (1 : ℝ[X]).eval x ∂(gaussianReal 0 1) = 1 from by simp] at h0
  rw [show ∫ x : ℝ, Polynomial.X.eval x ∂(gaussianReal 0 1) = 0 from by simp] at h1
  rw [GaussianRule.eval_apply, Fin.sum_univ_two] at h0 h1
  simp only [Polynomial.eval_one, mul_one, Polynomial.eval_X, gaussHermite1DRule_nodes,
    hn0, hn1] at h0 h1
  have hw0 : (gaussHermite1DRule 2).weights 0 = 1 / 2 := by linarith
  have hw1 : (gaussHermite1DRule 2).weights 1 = 1 / 2 := by linarith
  have intX4 : ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
    have h := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
    simp only [sub_zero, NNReal.coe_one, one_pow, mul_one] at h; exact h
  refine ⟨?_, intX4⟩
  rw [GaussianRule.eval_apply, Fin.sum_univ_two]
  simp only [gaussHermite1DRule_nodes, hn0, hn1, hw0, hw1]; norm_num

end GaussHermiteTensor
end Quadrature
