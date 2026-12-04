module

public import PaperLib.Algebra.Polynomial.BivariateShift
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Bivariate Polynomial Swap, Partial Derivatives, and Implicit Differentiation

This module builds on `Polynomial.Bivariate.swap`, `Polynomial.evalEval`,
`Polynomial.Bivariate.bivarX`, `Polynomial.Bivariate.embedY`,
`Polynomial.Bivariate.evalBivarXRingHom`, and `Polynomial.Bivariate.diagPoly` to develop symmetric
bivariate polynomials (`Polynomial.Bivariate.IsSymmetricBivar`), the bundled formal inner partial
derivation (`Polynomial.Bivariate.derivX`) complementing `Polynomial.derivative` together with
their Schwarz commutation (`Polynomial.Bivariate.derivative_derivX`), first- and second-order
analytic chain rules along differentiable curves, and first- and second-order implicit
differentiation along plane curves `Ψ(x(t), y(t)) = 0` passing through diagonal points `(x₀, x₀)`.

## Main declarations

* `Polynomial.Bivariate.IsSymmetricBivar`, `Polynomial.Bivariate.isSymmetricBivar_iff`: symmetry
  predicate on `R[X][Y]` with respect to `Polynomial.Bivariate.swap`.
* `Polynomial.Bivariate.derivX`, `Polynomial.Bivariate.derivative_derivX`: bundled formal
  `R`-derivation `∂_X` on `R[X][Y]` and Schwarz commutation
  `Polynomial.derivative (derivX Ψ) = derivX (Polynomial.derivative Ψ)`.
* `Polynomial.Bivariate.hasDerivAt_evalEval_comp`,
  `Polynomial.Bivariate.hasDerivAt_evalEval_comp_second_order`: first- and second-order analytic
  chain rules along differentiable curves.
* `Polynomial.Bivariate.implicitDeriv1`, `Polynomial.Bivariate.implicitDeriv2`,
  `Polynomial.Bivariate.deriv_eq_implicitDeriv1_mul_of_eventually_evalEval_eq_zero`,
  `Polynomial.Bivariate.second_deriv_eq_implicitDeriv2_mul_sq_add_of_eventually_evalEval_eq_zero`:
  first- and second-order implicit differentiation along curves `Ψ(x(t), y(t)) = 0` at `(x₀, x₀)`.
-/

@[expose] public section

open scoped Polynomial.Bivariate

namespace Polynomial.Bivariate

section BivariateSymmetry

variable {R : Type*} [CommSemiring R]

/-- Evaluating `swap Ψ` at `(x, y) : R × R` equals evaluating `Ψ` at `(y, x)`. -/
@[simp, grind =]
theorem evalEval_swap (x y : R) (Ψ : R[X][Y]) :
    (swap Ψ).evalEval x y = Ψ.evalEval y x := by
  rw [← congr_fun (coe_aevalAeval_eq_evalEval x y) (swap Ψ),
    ← congr_fun (coe_aevalAeval_eq_evalEval y x) Ψ, aevalAeval_swap]

/-- A bivariate polynomial `Ψ : R[X][Y]` is *symmetric* if `swap Ψ = Ψ` under
`Polynomial.Bivariate.swap`. -/
def IsSymmetricBivar (Ψ : R[X][Y]) : Prop :=
  swap Ψ = Ψ

/-- Unapplied unfolding equation for `Polynomial.Bivariate.IsSymmetricBivar`. -/
theorem isSymmetricBivar_def :
    IsSymmetricBivar (R := R) = fun Ψ ↦ swap Ψ = Ψ :=
  rfl

/-- Unfolding characterization of `Polynomial.Bivariate.IsSymmetricBivar`. -/
@[simp, grind =]
theorem isSymmetricBivar_iff {Ψ : R[X][Y]} :
    IsSymmetricBivar Ψ ↔ swap Ψ = Ψ :=
  Iff.rfl

/-- Dot-notation projection extracting `swap Ψ = Ψ` from `hΨ : IsSymmetricBivar Ψ`. -/
theorem IsSymmetricBivar.swap_eq {Ψ : R[X][Y]} (hΨ : IsSymmetricBivar Ψ) :
    swap Ψ = Ψ :=
  hΨ

/-- If `Ψ` is symmetric, then `Ψ.evalEval x y = Ψ.evalEval y x` for all `x y : R`. -/
theorem IsSymmetricBivar.evalEval_comm {Ψ : R[X][Y]} (hΨ : IsSymmetricBivar Ψ) (x y : R) :
    Ψ.evalEval x y = Ψ.evalEval y x := by
  rw [← evalEval_swap, hΨ.swap_eq]

/-- For symmetric `Ψ : R[X][Y]`, swapping variables preserves the outer natural degree. -/
theorem IsSymmetricBivar.natDegree_swap_eq {Ψ : R[X][Y]} (hΨ : IsSymmetricBivar Ψ) :
    (swap Ψ).natDegree = Ψ.natDegree := by
  rw [hΨ.swap_eq]

/-- Symmetric bivariate polynomials are closed under addition. -/
theorem IsSymmetricBivar.add {Ψ₁ Ψ₂ : R[X][Y]} (h₁ : IsSymmetricBivar Ψ₁)
    (h₂ : IsSymmetricBivar Ψ₂) : IsSymmetricBivar (Ψ₁ + Ψ₂) := by
  rw [isSymmetricBivar_iff, map_add, h₁.swap_eq, h₂.swap_eq]

/-- Symmetric bivariate polynomials are closed under multiplication. -/
theorem IsSymmetricBivar.mul {Ψ₁ Ψ₂ : R[X][Y]} (h₁ : IsSymmetricBivar Ψ₁)
    (h₂ : IsSymmetricBivar Ψ₂) : IsSymmetricBivar (Ψ₁ * Ψ₂) := by
  rw [isSymmetricBivar_iff, map_mul, h₁.swap_eq, h₂.swap_eq]

/-- Every scalar constant `CC r : R[X][Y]` is symmetric. -/
theorem isSymmetricBivar_CC (r : R) : IsSymmetricBivar (CC r : R[X][Y]) := by
  rw [isSymmetricBivar_iff, swap_C_C]

/-- The bivariate polynomial `bivarX + Y : R[X][Y]` is symmetric over any commutative semiring `R`.
-/
theorem isSymmetricBivar_bivarX_add_X :
    IsSymmetricBivar ((bivarX : R[X][Y]) + Y) := by
  rw [isSymmetricBivar_iff, map_add, swap_bivarX, swap_Y, bivarX_def, add_comm]

/-- Over a nontrivial commutative semiring `R`, `bivarX + Y : R[X][Y]` is nonzero. -/
theorem bivarX_add_X_ne_zero [Nontrivial R] :
    ((bivarX : R[X][Y]) + Y) ≠ 0 := by
  intro h
  have heval := congr_arg (Polynomial.evalEval (1 : R) 0) h
  rw [evalEval_add, evalEval_bivarX, evalEval_X, add_zero, evalEval_zero] at heval
  exact one_ne_zero heval

/-- Non-vacuity witness: over any nontrivial commutative semiring `R`, there exists a nonzero
symmetric bivariate polynomial in `R[X][Y]`. -/
theorem exists_isSymmetricBivar [Nontrivial R] :
    ∃ Ψ : R[X][Y], Ψ ≠ 0 ∧ IsSymmetricBivar Ψ :=
  ⟨bivarX + Y, bivarX_add_X_ne_zero, isSymmetricBivar_bivarX_add_X⟩

/-- Over a nontrivial commutative semiring `R`, `Polynomial.Bivariate.bivarX` is not symmetric. -/
theorem not_isSymmetricBivar_bivarX [Nontrivial R] :
    ¬ IsSymmetricBivar (bivarX : R[X][Y]) := by
  intro h
  have heval := congr_arg (Polynomial.evalEval (0 : R) 1) h.swap_eq
  rw [swap_bivarX, evalEval_X, evalEval_bivarX] at heval
  exact one_ne_zero heval

/-- Negative non-tautology witness: over any nontrivial commutative semiring `R`, there exists a
bivariate polynomial in `R[X][Y]` that is not symmetric. -/
theorem exists_not_isSymmetricBivar [Nontrivial R] :
    ∃ Ψ : R[X][Y], ¬ IsSymmetricBivar Ψ :=
  ⟨bivarX, not_isSymmetricBivar_bivarX⟩

end BivariateSymmetry

section BivariatePartialDerivatives

variable {R : Type*} [CommSemiring R]

/-- Bundled `R`-derivation `∂_X = swap ∘ ∂_Y ∘ swap` on `R[X][Y]` differentiating formally with
respect to the inner indeterminate `X`. -/
noncomputable def derivX : Derivation R R[X][Y] R[X][Y] where
  toLinearMap :=
    swap.toLinearMap.comp <|
      ((Polynomial.derivative (R := R[X])).restrictScalars R).comp swap.toLinearMap
  map_one_eq_zero' := by simp
  leibniz' Ψ₁ Ψ₂ := by
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, LinearMap.restrictScalars_apply,
      map_mul, derivative_mul, map_add, swap_swap_apply, smul_eq_mul]
    rw [mul_comm Ψ₂, add_comm (Ψ₁ * _)]

/-- Explicit formula for `Polynomial.Bivariate.derivX` in terms of `Polynomial.Bivariate.swap` and
`Polynomial.derivative`. -/
theorem derivX_apply (Ψ : R[X][Y]) :
    derivX Ψ = swap (Polynomial.derivative (swap Ψ)) :=
  rfl

/-- Unapplied linear-map unfolding of `Polynomial.Bivariate.derivX`. -/
theorem derivX_def :
    (derivX : Derivation R R[X][Y] R[X][Y]).toLinearMap =
      swap.toLinearMap.comp
        (((Polynomial.derivative (R := R[X])).restrictScalars R).comp swap.toLinearMap) :=
  rfl

/-- Evaluating `derivX Ψ` at `(x, y) : R × R` equals evaluating `Polynomial.derivative (swap Ψ)`
at `(y, x)`. -/
theorem evalEval_derivX_eq_derivative_swap (Ψ : R[X][Y]) (x y : R) :
    (derivX Ψ).evalEval x y = (Polynomial.derivative (swap Ψ)).evalEval y x := by
  rw [derivX_apply, evalEval_swap]

/-- For symmetric `Ψ`, `(derivX Ψ).evalEval x x = (Polynomial.derivative Ψ).evalEval x x` on the
diagonal. -/
theorem IsSymmetricBivar.evalEval_derivX_diag_eq_derivative_diag
    {Ψ : R[X][Y]} (hΨ : IsSymmetricBivar Ψ) (x : R) :
    (derivX Ψ).evalEval x x = (Polynomial.derivative Ψ).evalEval x x := by
  rw [evalEval_derivX_eq_derivative_swap, hΨ.swap_eq]

/-- For symmetric `Ψ`, `(derivX (derivX Ψ)).evalEval x x` agrees with
`(Polynomial.derivative (Polynomial.derivative Ψ)).evalEval x x` on the diagonal. -/
theorem IsSymmetricBivar.evalEval_derivX_derivX_diag_eq_derivative_derivative_diag
    {Ψ : R[X][Y]} (hΨ : IsSymmetricBivar Ψ) (x : R) :
    (derivX (derivX Ψ)).evalEval x x =
      (Polynomial.derivative (Polynomial.derivative Ψ)).evalEval x x := by
  rw [derivX_apply, derivX_apply, swap_swap_apply, evalEval_swap, hΨ.swap_eq]

/-- Leibniz product rule for `Polynomial.Bivariate.derivX` on bivariate polynomials. -/
theorem derivX_mul (Ψ₁ Ψ₂ : R[X][Y]) :
    derivX (Ψ₁ * Ψ₂) = derivX Ψ₁ * Ψ₂ + Ψ₁ * derivX Ψ₂ := by
  simp only [derivX_apply, map_mul, derivative_mul, map_add, swap_swap_apply]

/-- Inner partial derivative of a `Y`-constant polynomial `C p : R[X][Y]` is `C (derivative p)`. -/
@[simp, grind =]
theorem derivX_C (p : R[X]) : derivX (C p) = C (Polynomial.derivative p) := by
  rw [derivX_apply, swap_C, Polynomial.derivative_map, swap_map_C]

/-- Inner partial derivative of `bivarX : R[X][Y]` equals `1`. -/
@[simp, grind =]
theorem derivX_bivarX : derivX (bivarX : R[X][Y]) = 1 := by
  rw [bivarX_def, derivX_C, derivative_X, map_one]

/-- Inner partial derivative of the outer indeterminate `Y : R[X][Y]` vanishes. -/
@[simp, grind =]
theorem derivX_X : derivX (Y : R[X][Y]) = 0 := by
  rw [derivX_apply, swap_Y, derivative_C, map_zero]

/-- Inner partial derivative of any `Y`-embedded polynomial `embedY g : R[X][Y]` vanishes. -/
@[simp, grind =]
theorem derivX_embedY (g : R[X]) : derivX (embedY g) = 0 := by
  rw [derivX_apply, swap_embedY, derivative_C, map_zero]

/-- Partial derivatives `Polynomial.derivative` and `Polynomial.Bivariate.derivX` commute on
bivariate monomials `C p * Y ^ n`. -/
theorem derivative_derivX_C_mul_X_pow (p : R[X]) (n : ℕ) :
    Polynomial.derivative (derivX (C p * (Y : R[X][Y]) ^ n)) =
      derivX (Polynomial.derivative (C p * (Y : R[X][Y]) ^ n)) := by
  induction n with
  | zero =>
    rw [pow_zero, mul_one, derivX_C, derivative_C, derivative_C, map_zero]
  | succ k ih =>
    have hpow : C p * (Y : R[X][Y]) ^ (k + 1) = (C p * Y ^ k) * Y := by
      rw [pow_succ, mul_assoc]
    rw [hpow, derivX_mul (C p * Y ^ k) Y, derivX_X, mul_zero, add_zero,
      derivative_mul, derivative_X, mul_one, derivative_mul, derivative_X, mul_one,
      map_add, derivX_mul (Polynomial.derivative (C p * Y ^ k)) Y, derivX_X,
      mul_zero, add_zero, ih]

/-- Schwarz commutation: formal partial derivatives `Polynomial.derivative` (`∂_Y`) and
`Polynomial.Bivariate.derivX` (`∂_X`) commute on `R[X][Y]` over any commutative semiring `R`. -/
theorem derivative_derivX (Ψ : R[X][Y]) :
    Polynomial.derivative (derivX Ψ) = derivX (Polynomial.derivative Ψ) := by
  induction Ψ using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | monomial n p =>
    rw [← C_mul_X_pow_eq_monomial]
    exact derivative_derivX_C_mul_X_pow p n

/-- Compatibility of `Polynomial.Bivariate.derivX` with `MvPolynomial.pderiv 0` along
`Polynomial.Bivariate.equivMvPolynomial`. -/
theorem pderiv_zero_equivMvPolynomial_eq_derivX (Ψ : R[X][Y]) :
    (equivMvPolynomial R Ψ).pderiv 0 = equivMvPolynomial R (derivX Ψ) := by
  induction Ψ using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | monomial n p =>
    rw [← C_mul_X_pow_eq_monomial]
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [add_mul, map_add, hp₁, hp₂]
    | monomial m r =>
      simp_rw [← C_mul_X_pow_eq_monomial]
      simp

end BivariatePartialDerivatives

section BivariateDiagonalAlgebraicity

variable {R : Type*} [CommRing R]

/-- Algebraicity of diagonal roots: if the diagonal specialization `diagPoly Ψ : R[X]` is nonzero
and annihilates `v : A` in a commutative `R`-algebra `A`, then `v` is algebraic over `R`. -/
theorem isAlgebraic_of_diagPoly_aeval_eq_zero {A : Type*} [CommRing A] [Algebra R A]
    {Ψ : R[X][Y]} (hdiag : diagPoly Ψ ≠ 0) {v : A}
    (hroot : (diagPoly Ψ).aeval v = 0) : IsAlgebraic R v :=
  ⟨diagPoly Ψ, hdiag, hroot⟩

end BivariateDiagonalAlgebraicity

section BivariateAnalyticImplicitDifferentiation

/-- Analytic bridge: `y ↦ Ψ.evalEval x y` has derivative `(Polynomial.derivative Ψ).evalEval x y₀`
at `y₀`. -/
theorem hasDerivAt_evalEval_right {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (Ψ : 𝕜[X][Y]) (x y₀ : 𝕜) :
    HasDerivAt (fun y ↦ Ψ.evalEval x y) ((Polynomial.derivative Ψ).evalEval x y₀) y₀ := by
  simp_rw [← eval_evalBivarXRingHom]
  rw [evalBivarXRingHom_derivative]
  exact (evalBivarXRingHom x Ψ).hasDerivAt y₀

/-- Analytic bridge: `x ↦ Ψ.evalEval x y` has derivative `(derivX Ψ).evalEval x₀ y` at `x₀`. -/
theorem hasDerivAt_evalEval_left {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (Ψ : 𝕜[X][Y]) (x₀ y : 𝕜) :
    HasDerivAt (fun x ↦ Ψ.evalEval x y) ((derivX Ψ).evalEval x₀ y) x₀ := by
  have h := hasDerivAt_evalEval_right (swap Ψ) y x₀
  simp_rw [evalEval_swap] at h
  rwa [← evalEval_derivX_eq_derivative_swap] at h

/-- Chain rule for a bivariate monomial `C p * Y ^ n` composed with differentiable curves. -/
theorem hasDerivAt_evalEval_C_mul_X_pow {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (p : 𝕜[X]) (n : ℕ) {x y : 𝕜 → 𝕜} {x' y' t₀ : 𝕜}
    (hx : HasDerivAt x x' t₀) (hy : HasDerivAt y y' t₀) :
    HasDerivAt (fun t ↦ (C p * (Y : 𝕜[X][Y]) ^ n).evalEval (x t) (y t))
      ((derivX (C p * (Y : 𝕜[X][Y]) ^ n)).evalEval (x t₀) (y t₀) * x' +
        (Polynomial.derivative (C p * (Y : 𝕜[X][Y]) ^ n)).evalEval (x t₀) (y t₀) * y') t₀ := by
  induction n with
  | zero =>
    simp only [pow_zero, mul_one, evalEval_C, derivX_C, derivative_C, evalEval_zero, zero_mul,
      add_zero]
    exact (p.hasDerivAt (x t₀)).comp t₀ hx
  | succ k ih =>
    have hpow : C p * (Y : 𝕜[X][Y]) ^ (k + 1) = (C p * Y ^ k) * Y := by
      rw [pow_succ, mul_assoc]
    have hfun : (fun t ↦ (C p * (Y : 𝕜[X][Y]) ^ (k + 1)).evalEval (x t) (y t)) =
        fun t ↦ (C p * (Y : 𝕜[X][Y]) ^ k).evalEval (x t) (y t) * y t := by
      ext t
      rw [hpow, evalEval_mul, evalEval_X]
    rw [hfun]
    convert ih.mul hy using 1
    rw [hpow, derivX_mul, derivative_mul, derivX_X, derivative_X]
    simp only [evalEval_add, evalEval_mul, evalEval_X, evalEval_zero, evalEval_one]
    ring

/-- First-order bivariate chain rule for polynomial evaluation along differentiable curves
`x, y : 𝕜 → 𝕜`. -/
theorem hasDerivAt_evalEval_comp {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (Ψ : 𝕜[X][Y]) {x y : 𝕜 → 𝕜} {x' y' t₀ : 𝕜}
    (hx : HasDerivAt x x' t₀) (hy : HasDerivAt y y' t₀) :
    HasDerivAt (fun t ↦ Ψ.evalEval (x t) (y t))
      ((derivX Ψ).evalEval (x t₀) (y t₀) * x' +
        (Polynomial.derivative Ψ).evalEval (x t₀) (y t₀) * y') t₀ := by
  induction Ψ using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [map_add, evalEval_add]
    convert hP.add hQ using 1
    ring
  | monomial n p =>
    rw [← C_mul_X_pow_eq_monomial]
    exact hasDerivAt_evalEval_C_mul_X_pow p n hx hy

/-- Second-order bivariate chain rule for polynomial evaluation along curves `x, y : 𝕜 → 𝕜`. -/
theorem hasDerivAt_evalEval_comp_second_order {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (Ψ : 𝕜[X][Y]) {x y dx dy : 𝕜 → 𝕜} {x' y' x'' y'' t₀ : 𝕜}
    (hx : HasDerivAt x x' t₀) (hy : HasDerivAt y y' t₀)
    (hdx : HasDerivAt dx x'' t₀) (hdy : HasDerivAt dy y'' t₀)
    (hx' : dx t₀ = x') (hy' : dy t₀ = y') :
    HasDerivAt (fun t ↦ (derivX Ψ).evalEval (x t) (y t) * dx t +
        (Polynomial.derivative Ψ).evalEval (x t) (y t) * dy t)
      ((derivX (derivX Ψ)).evalEval (x t₀) (y t₀) * x' ^ 2 +
        2 * (Polynomial.derivative (derivX Ψ)).evalEval (x t₀) (y t₀) * x' * y' +
        (Polynomial.derivative (Polynomial.derivative Ψ)).evalEval (x t₀) (y t₀) * y' ^ 2 +
        (derivX Ψ).evalEval (x t₀) (y t₀) * x'' +
        (Polynomial.derivative Ψ).evalEval (x t₀) (y t₀) * y'') t₀ := by
  have h1 := (hasDerivAt_evalEval_comp (derivX Ψ) hx hy).mul hdx
  have h2 := (hasDerivAt_evalEval_comp (Polynomial.derivative Ψ) hx hy).mul hdy
  convert h1.add h2 using 1
  rw [← derivative_derivX, hx', hy']
  ring

/-- The implicit first derivative
`y^(1)(x₀) = -(derivX Ψ).evalEval x₀ x₀ / (Polynomial.derivative Ψ).evalEval x₀ x₀`
of an algebraic curve `Ψ(x, y) = 0` at a diagonal point `(x₀, x₀)` over a field `K`. Outside
nonsingular points where `(Polynomial.derivative Ψ).evalEval x₀ x₀ ≠ 0`, division by `0` is
totalized in `K`. -/
noncomputable def implicitDeriv1 {K : Type*} [Field K] (Ψ : K[X][Y]) (x₀ : K) : K :=
  -(derivX Ψ).evalEval x₀ x₀ / (Polynomial.derivative Ψ).evalEval x₀ x₀

/-- Evaluates `Polynomial.Bivariate.implicitDeriv1` as
`-(derivX Ψ).evalEval x₀ x₀ / (Polynomial.derivative Ψ).evalEval x₀ x₀`. -/
@[simp, grind =]
theorem implicitDeriv1_apply {K : Type*} [Field K] (Ψ : K[X][Y]) (x₀ : K) :
    implicitDeriv1 Ψ x₀ =
      -(derivX Ψ).evalEval x₀ x₀ / (Polynomial.derivative Ψ).evalEval x₀ x₀ :=
  rfl

/-- Unapplied unfolding equality for `Polynomial.Bivariate.implicitDeriv1`. -/
theorem implicitDeriv1_def {K : Type*} [Field K] :
    implicitDeriv1 (K := K) = fun Ψ x₀ ↦
      -(derivX Ψ).evalEval x₀ x₀ / (Polynomial.derivative Ψ).evalEval x₀ x₀ :=
  rfl

/-- The implicit second derivative `y^(2)(x₀)` of an algebraic curve `Ψ(x, y) = 0` at a diagonal
point `(x₀, x₀)` over a field `K`, expressed using `∂_{XY} Ψ = Polynomial.derivative (derivX Ψ)`.
Outside nonsingular points where `(Polynomial.derivative Ψ).evalEval x₀ x₀ ≠ 0`, division by `0` is
totalized in `K`. -/
noncomputable def implicitDeriv2 {K : Type*} [Field K] (Ψ : K[X][Y]) (x₀ : K) : K :=
  -((derivX (derivX Ψ)).evalEval x₀ x₀ +
      2 * implicitDeriv1 Ψ x₀ * (Polynomial.derivative (derivX Ψ)).evalEval x₀ x₀ +
      implicitDeriv1 Ψ x₀ ^ 2 *
        (Polynomial.derivative (Polynomial.derivative Ψ)).evalEval x₀ x₀) /
    (Polynomial.derivative Ψ).evalEval x₀ x₀

/-- Fully expanded evaluation formula for `Polynomial.Bivariate.implicitDeriv2` at `(Ψ, x₀)`. -/
@[simp, grind =]
theorem implicitDeriv2_apply {K : Type*} [Field K] (Ψ : K[X][Y]) (x₀ : K) :
    implicitDeriv2 Ψ x₀ =
      -((derivX (derivX Ψ)).evalEval x₀ x₀ +
          2 * (-(derivX Ψ).evalEval x₀ x₀ / (Polynomial.derivative Ψ).evalEval x₀ x₀) *
            (Polynomial.derivative (derivX Ψ)).evalEval x₀ x₀ +
          (-(derivX Ψ).evalEval x₀ x₀ / (Polynomial.derivative Ψ).evalEval x₀ x₀) ^ 2 *
            (Polynomial.derivative (Polynomial.derivative Ψ)).evalEval x₀ x₀) /
        (Polynomial.derivative Ψ).evalEval x₀ x₀ :=
  rfl

/-- Unfolding equality for `Polynomial.Bivariate.implicitDeriv2` in terms of
`Polynomial.Bivariate.implicitDeriv1`. -/
theorem implicitDeriv2_def {K : Type*} [Field K] (Ψ : K[X][Y]) (x₀ : K) :
    implicitDeriv2 Ψ x₀ =
      -((derivX (derivX Ψ)).evalEval x₀ x₀ +
          2 * implicitDeriv1 Ψ x₀ * (Polynomial.derivative (derivX Ψ)).evalEval x₀ x₀ +
          implicitDeriv1 Ψ x₀ ^ 2 *
            (Polynomial.derivative (Polynomial.derivative Ψ)).evalEval x₀ x₀) /
        (Polynomial.derivative Ψ).evalEval x₀ x₀ :=
  rfl

/-- For symmetric `Ψ` with `(Polynomial.derivative Ψ).evalEval x₀ x₀ ≠ 0`,
`implicitDeriv1 Ψ x₀ = -1`. -/
theorem IsSymmetricBivar.implicitDeriv1_eq_neg_one {K : Type*} [Field K]
    {Ψ : K[X][Y]} (hΨ : IsSymmetricBivar Ψ) {x₀ : K}
    (hY : (Polynomial.derivative Ψ).evalEval x₀ x₀ ≠ 0) : implicitDeriv1 Ψ x₀ = -1 := by
  rw [implicitDeriv1_apply, hΨ.evalEval_derivX_diag_eq_derivative_diag, neg_div, div_self hY]

/-- For symmetric `Ψ` with `(Polynomial.derivative Ψ).evalEval x₀ x₀ ≠ 0`,
`implicitDeriv2 Ψ x₀ = 2 * (∂_{XY} Ψ(x₀, x₀) - ∂_{YY} Ψ(x₀, x₀)) / ∂_Y Ψ(x₀, x₀)`. -/
theorem IsSymmetricBivar.implicitDeriv2_eq {K : Type*} [Field K]
    {Ψ : K[X][Y]} (hΨ : IsSymmetricBivar Ψ) {x₀ : K}
    (hY : (Polynomial.derivative Ψ).evalEval x₀ x₀ ≠ 0) :
    implicitDeriv2 Ψ x₀ =
      2 * ((Polynomial.derivative (derivX Ψ)).evalEval x₀ x₀ -
          (Polynomial.derivative (Polynomial.derivative Ψ)).evalEval x₀ x₀) /
        (Polynomial.derivative Ψ).evalEval x₀ x₀ := by
  rw [implicitDeriv2_def, hΨ.implicitDeriv1_eq_neg_one hY,
    hΨ.evalEval_derivX_derivX_diag_eq_derivative_derivative_diag]
  congr 1
  ring

/-- First-order implicit derivative deduction from
`(derivX Ψ).evalEval x₀ x₀ * x' + (Polynomial.derivative Ψ).evalEval x₀ x₀ * y' = 0`. -/
theorem eq_implicitDeriv1_mul_of_linear_rel {K : Type*} [Field K]
    {Ψ : K[X][Y]} {x₀ x' y' : K}
    (hY : (Polynomial.derivative Ψ).evalEval x₀ x₀ ≠ 0)
    (hrel : (derivX Ψ).evalEval x₀ x₀ * x' +
      (Polynomial.derivative Ψ).evalEval x₀ x₀ * y' = 0) :
    y' = implicitDeriv1 Ψ x₀ * x' := by
  rw [implicitDeriv1_apply, div_mul_eq_mul_div, eq_div_iff hY]
  linear_combination hrel

/-- First-order implicit differentiation along a curve `Ψ(x(t), y(t)) = 0` near `t₀` with
`x t₀ = x₀` and `y t₀ = x₀`. -/
theorem deriv_eq_implicitDeriv1_mul_of_eventually_evalEval_eq_zero
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {Ψ : 𝕜[X][Y]} {x y : 𝕜 → 𝕜} {x₀ x' y' t₀ : 𝕜}
    (hΨ : ∀ᶠ t in nhds t₀, Ψ.evalEval (x t) (y t) = 0)
    (hx₀ : x t₀ = x₀) (hy₀ : y t₀ = x₀)
    (hx : HasDerivAt x x' t₀) (hy : HasDerivAt y y' t₀)
    (hY : (Polynomial.derivative Ψ).evalEval x₀ x₀ ≠ 0) :
    y' = implicitDeriv1 Ψ x₀ * x' := by
  have hcomp := hasDerivAt_evalEval_comp Ψ hx hy
  have hzero : HasDerivAt (fun t ↦ Ψ.evalEval (x t) (y t)) 0 t₀ :=
    (Filter.EventuallyEq.hasDerivAt_iff hΨ).mpr (hasDerivAt_const t₀ (0 : 𝕜))
  have hrel := hcomp.unique hzero
  rw [hx₀, hy₀] at hrel
  exact eq_implicitDeriv1_mul_of_linear_rel hY hrel

/-- Second-order implicit derivative deduction from the second-order chain-rule relation. -/
theorem eq_implicitDeriv2_mul_sq_add_of_second_order_rel {K : Type*} [Field K]
    {Ψ : K[X][Y]} {x₀ x' y' x'' y'' : K}
    (hY : (Polynomial.derivative Ψ).evalEval x₀ x₀ ≠ 0)
    (hy' : y' = implicitDeriv1 Ψ x₀ * x')
    (hrel2 :
      (derivX (derivX Ψ)).evalEval x₀ x₀ * x' ^ 2 +
        2 * (Polynomial.derivative (derivX Ψ)).evalEval x₀ x₀ * x' * y' +
        (Polynomial.derivative (Polynomial.derivative Ψ)).evalEval x₀ x₀ * y' ^ 2 +
        (derivX Ψ).evalEval x₀ x₀ * x'' +
        (Polynomial.derivative Ψ).evalEval x₀ x₀ * y'' = 0) :
    y'' = implicitDeriv2 Ψ x₀ * x' ^ 2 + implicitDeriv1 Ψ x₀ * x'' := by
  have h1 : (Polynomial.derivative Ψ).evalEval x₀ x₀ * y'' =
      (Polynomial.derivative Ψ).evalEval x₀ x₀ *
        (implicitDeriv2 Ψ x₀ * x' ^ 2 + implicitDeriv1 Ψ x₀ * x'') := by
    rw [implicitDeriv2_def, div_mul_eq_mul_div, mul_add, mul_div_cancel₀ _ hY]
    have h2 : (Polynomial.derivative Ψ).evalEval x₀ x₀ * (implicitDeriv1 Ψ x₀ * x'') =
        -(derivX Ψ).evalEval x₀ x₀ * x'' := by
      rw [implicitDeriv1_apply, div_mul_eq_mul_div, mul_div_cancel₀ _ hY]
    rw [h2]
    rw [hy'] at hrel2
    linear_combination hrel2
  exact mul_left_cancel₀ hY h1

/-- Second-order implicit differentiation along a curve `Ψ(x(t), y(t)) = 0` near `t₀` with
`x t₀ = x₀` and `y t₀ = x₀`. -/
theorem second_deriv_eq_implicitDeriv2_mul_sq_add_of_eventually_evalEval_eq_zero
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {Ψ : 𝕜[X][Y]} {x y dx dy : 𝕜 → 𝕜} {x₀ x'' y'' t₀ : 𝕜}
    (hΨ : ∀ᶠ t in nhds t₀, Ψ.evalEval (x t) (y t) = 0)
    (hx₀ : x t₀ = x₀) (hy₀ : y t₀ = x₀)
    (hx : ∀ᶠ t in nhds t₀, HasDerivAt x (dx t) t)
    (hy : ∀ᶠ t in nhds t₀, HasDerivAt y (dy t) t)
    (hdx : HasDerivAt dx x'' t₀) (hdy : HasDerivAt dy y'' t₀)
    (hY : (Polynomial.derivative Ψ).evalEval x₀ x₀ ≠ 0) :
    y'' = implicitDeriv2 Ψ x₀ * (dx t₀) ^ 2 + implicitDeriv1 Ψ x₀ * x'' := by
  have hx₀' : HasDerivAt x (dx t₀) t₀ := hx.self_of_nhds
  have hy₀' : HasDerivAt y (dy t₀) t₀ := hy.self_of_nhds
  have hy' : dy t₀ = implicitDeriv1 Ψ x₀ * dx t₀ :=
    deriv_eq_implicitDeriv1_mul_of_eventually_evalEval_eq_zero hΨ hx₀ hy₀ hx₀' hy₀' hY
  have h1 : ∀ᶠ t in nhds t₀, (derivX Ψ).evalEval (x t) (y t) * dx t +
      (Polynomial.derivative Ψ).evalEval (x t) (y t) * dy t = 0 := by
    filter_upwards [hx, hy, hΨ.eventually_nhds] with t hxt hyt hΨt
    exact (hasDerivAt_evalEval_comp Ψ hxt hyt).unique
      ((Filter.EventuallyEq.hasDerivAt_iff hΨt).mpr (hasDerivAt_const t (0 : 𝕜)))
  have hcomp2 := hasDerivAt_evalEval_comp_second_order Ψ hx₀' hy₀' hdx hdy rfl rfl
  have hzero2 : HasDerivAt (fun t ↦ (derivX Ψ).evalEval (x t) (y t) * dx t +
      (Polynomial.derivative Ψ).evalEval (x t) (y t) * dy t) 0 t₀ :=
    (Filter.EventuallyEq.hasDerivAt_iff h1).mpr (hasDerivAt_const t₀ (0 : 𝕜))
  have hrel2 := hcomp2.unique hzero2
  rw [hx₀, hy₀] at hrel2
  exact eq_implicitDeriv2_mul_sq_add_of_second_order_rel hY hy' hrel2

end BivariateAnalyticImplicitDifferentiation


end Polynomial.Bivariate
