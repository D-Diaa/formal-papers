/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Flat.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE
import PaperLib.RingTheory.MvPolynomial.BivariateQuotient

/-!
# Versal Cusp Deformations, Double-Cover Presentations, Weierstrass Fibers, and Tjurina Strata

This module develops the commutative-algebraic elimination theory, flat double-cover presentation,
short-Weierstrass coordinate bridge, Tjurina / Jacobian algebra stratification, central cusp
normalization, universal two-parameter total space, and field smoothness characterization of the
planar $A_2$ versal cusp unfolding $F_{s, t}(x, y) = y^2 - x^3 - s x - t$ over a commutative ring
$R$, proved unconditionally under standard Lean axioms:

1. **Versal cusp polynomial, Jacobian singular locus, and discriminant**: formal partial derivatives
   $\partial_{X_0}\mathcal{F}_{s, t} = -3 X_0^2 - s$ and $\partial_{X_1}\mathcal{F}_{s, t} =
   2 X_1$, elimination to $4 s^3 + 27 t^2 = 0$ when $2 \in R^\times$, exact characterization at the
   central cusp $(s, t) = (0, 0)$ and nodal stratum $s \in R^\times$, root multiplicity $3$ of
   $\Delta(0)(X) = 4 X^3$ at $X = 0$, and field solvability when $\mathrm{char}(K) \neq 2, 3$.
2. **Nominal wrapper fiber algebra and flat double-cover presentation**: the nominal wrapper
   $R$-algebra `CuspFiberAlg s t`, its quotient isomorphism `cuspFiberAlgEquivQuot`, the scoped
   $R[X]$-algebra structure via $X \mapsto \bar{X}_0$, the monic quadratic presentation
   $A_{s, t} \simeq_{R[X]} \mathrm{AdjoinRoot}(Y^2 - (X^3 + s X + t))$ built via
   `PaperLib.RingTheory.MvPolynomial.bivarAlgEquivAdjoinRoot`, rank-$2$ power basis, and freeness,
   finiteness, and flatness over $R[X]$ and $R$.
3. **Weierstrass curve bridge and domain property**: identification with Mathlib's
   `WeierstrassCurve R` model $W_{s, t} = (0, 0, 0, s, t)$, short-normal-form discriminant
   $\Delta(W_{s, t}) = -16(4 s^3 + 27 t^2)$, ellipticity criterion, affine nonsingularity bridge,
   isomorphism `A_{s, t} ≃ₐ[R] (cuspWeierstrass s t).toAffine.CoordinateRing`, and `IsDomain` for
   every fiber over an integral domain $R$.
4. **Tjurina stratification, central normalization, universal total space, and smoothness TFAE**:
   Jacobian-to-Tjurina algebra equivalence $R[X_0, X_1] / J_{s, t} \simeq_R R[X] / \langle
   3 X^2 + s,\, 2 s X + 3 t \rangle$ for $2, 3 \in R^\times$, the central $A_2$ cusp quotient
   $\mathrm{AdjoinRoot}(X^2)$ of rank $2$, the injective non-surjective normalization
   `CuspFiberAlg 0 0 →ₐ[R] R[X]` sending $(\bar{X}_0, \bar{X}_1) \mapsto (X^2, X^3)$, the nodal
   $A_1$ quotient $R$ of rank $1$, the unit-ideal criterion on the smooth locus, the universal
   total-space isomorphism over $R[S_0, S_1]$, and the four-way field smoothness TFAE.

## Main definitions

* `PaperLib.AlgebraicGeometry.Deformation.cuspVersalEval`,
  `PaperLib.AlgebraicGeometry.Deformation.cuspVersalMvPoly`,
  `PaperLib.AlgebraicGeometry.Deformation.IsCuspSingularPoint`,
  `PaperLib.AlgebraicGeometry.Deformation.cuspDiscriminantPoly`: versal cusp evaluation, formal
  polynomial, Jacobian singular-point predicate, and discriminant polynomial.
* `PaperLib.AlgebraicGeometry.Deformation.CuspFiberAlg`,
  `PaperLib.AlgebraicGeometry.Deformation.cuspFiberMk`,
  `PaperLib.AlgebraicGeometry.Deformation.cuspFiberAlgEquivQuot`,
  `PaperLib.AlgebraicGeometry.Deformation.cuspBranchAlgHom`,
  `PaperLib.AlgebraicGeometry.Deformation.cuspQuadPoly`,
  `PaperLib.AlgebraicGeometry.Deformation.cuspFiberAdjoinRootAlgEquiv`,
  `PaperLib.AlgebraicGeometry.Deformation.cuspFiberBasis`: opaque fiber algebra, quotient map and
  equivalence, $R[X]$-branch map with scoped module instances, quadratic polynomial, and rank-$2$
  $R[X]$-basis.
* `PaperLib.AlgebraicGeometry.Deformation.cuspWeierstrass`,
  `PaperLib.AlgebraicGeometry.Deformation.cuspFiberAlgEquivWeierstrass`: short Weierstrass curve
  model and affine coordinate ring isomorphism.
* `PaperLib.AlgebraicGeometry.Deformation.cuspJacobianIdeal`,
  `PaperLib.AlgebraicGeometry.Deformation.cuspTjurinaIdeal`,
  `PaperLib.AlgebraicGeometry.Deformation.cuspJacobianQuotEquivTjurina`,
  `PaperLib.AlgebraicGeometry.Deformation.cuspJacobianQuotZeroEquivAdjoinRoot`,
  `PaperLib.AlgebraicGeometry.Deformation.cuspCentralNormalizationHom`,
  `PaperLib.AlgebraicGeometry.Deformation.cuspJacobianQuotNodalEquiv`,
  `PaperLib.AlgebraicGeometry.Deformation.cuspUniversalAlgEquiv`: Jacobian and Tjurina ideals,
  stratum isomorphisms, central normalization, and universal total-space isomorphism.

## Main results

* `PaperLib.AlgebraicGeometry.Deformation.cuspDiscriminant_eq_zero_of_isCuspSingularPoint`,
  `PaperLib.AlgebraicGeometry.Deformation.isCuspSingularPoint_zero_iff`,
  `PaperLib.AlgebraicGeometry.Deformation.isCuspSingularPoint_iff_of_isUnit`,
  `PaperLib.AlgebraicGeometry.Deformation.exists_isCuspSingularPoint_iff`,
  `PaperLib.AlgebraicGeometry.Deformation.rootMultiplicity_cuspDiscriminantPoly_zero`: Jacobian
  elimination, stratum characterizations, field solvability, and discriminant multiplicity $3$.
* `PaperLib.AlgebraicGeometry.Deformation.moduleFree_polynomial_cuspFiberAlg`,
  `PaperLib.AlgebraicGeometry.Deformation.moduleFinite_polynomial_cuspFiberAlg`,
  `PaperLib.AlgebraicGeometry.Deformation.moduleFlat_polynomial_cuspFiberAlg`,
  `PaperLib.AlgebraicGeometry.Deformation.moduleFlat_cuspFiberAlg`,
  `PaperLib.AlgebraicGeometry.Deformation.finrank_polynomial_cuspFiberAlg`: freeness, finiteness,
  flatness over $R[X]$ and $R$, and rank $2$ over $R[X]$.
* `PaperLib.AlgebraicGeometry.Deformation.isElliptic_cuspWeierstrass_iff`,
  `PaperLib.AlgebraicGeometry.Deformation.cuspWeierstrass_nonsingular_iff`,
  `PaperLib.AlgebraicGeometry.Deformation.isDomain_cuspFiberAlg`: Weierstrass ellipticity,
  affine nonsingularity, and integral-domain property of every fiber over an integral domain.
* `PaperLib.AlgebraicGeometry.Deformation.finrank_cuspJacobianQuot_zero`,
  `PaperLib.AlgebraicGeometry.Deformation.cuspCentralNormalizationHom_injective`,
  `PaperLib.AlgebraicGeometry.Deformation.X_notMem_range_cuspCentralNormalizationHom`,
  `PaperLib.AlgebraicGeometry.Deformation.finrank_cuspJacobianQuot_nodal`,
  `PaperLib.AlgebraicGeometry.Deformation.cuspJacobianIdeal_eq_top_iff_isUnit`,
  `PaperLib.AlgebraicGeometry.Deformation.subsingleton_cuspJacobianQuot_iff_isUnit`,
  `PaperLib.AlgebraicGeometry.Deformation.cuspVersal_smooth_tfae`: $A_2$/$A_1$/smooth
  stratification, normalization properties, and four-way field smoothness TFAE.

## References

* [R. Hartshorne, *Algebraic Geometry*][har77] (1977), Graduate Texts in Mathematics 52, Ch. I,
  Sec. 5 & Ch. III, Sec. 9, doi:10.1007/978-1-4757-3849-0, ISBN 0-387-90244-9, MR463157.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press,
  Ch. 3, Sec. 7, doi:10.1017/cbo9781139171762, ISBN 978-1-139-17176-2.
* [D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*][Eisenbud1995] (1995),
  Graduate Texts in Mathematics 150, Ch. 6 & Ch. 16, doi:10.1007/978-1-4612-5350-1, ISBN
  978-0-387-94268-1.
* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009] (2009), 2nd ed., Graduate
  Texts in Mathematics 106, Ch. III, §§1–2, doi:10.1007/978-0-387-09494-6, ISBN 978-0-387-09493-9.

## Tags

algebraic geometry, deformation theory, versal unfolding, cusp singularity, Weierstrass curve,
Tjurina algebra, flatness, discriminant
-/

public section

namespace PaperLib.AlgebraicGeometry.Deformation

open Polynomial PaperLib.RingTheory.MvPolynomial

/-! ### 1. Versal cusp unfolding, Jacobian singular locus, and discriminant -/

section VersalCuspPolynomial

variable {R : Type*} [CommRing R]

/-- Evaluation $F_{s, t}(x, y) = y^2 - x^3 - s x - t$ of the versal $A_2$ cusp unfolding over $R$.
-/
@[expose] def cuspVersalEval (x y s t : R) : R := y ^ 2 - x ^ 3 - s * x - t

/-- Formal bivariate polynomial
$\mathcal{F}_{s, t}(X_0, X_1) = X_1^2 - X_0^3 - s X_0 - t \in R[X_0, X_1]$ over $R$. -/
@[expose] noncomputable def cuspVersalMvPoly (s t : R) : MvPolynomial (Fin 2) R :=
  MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 -
    MvPolynomial.C s * MvPolynomial.X 0 - MvPolynomial.C t

/-- Evaluating `cuspVersalMvPoly s t` in an $R$-algebra `A` at `f : Fin 2 → A`. -/
@[simp, grind =]
theorem aeval_cuspVersalMvPoly {A : Type*} [CommRing A] [Algebra R A]
    (f : Fin 2 → A) (s t : R) :
    MvPolynomial.aeval f (cuspVersalMvPoly s t) =
      f 1 ^ 2 - f 0 ^ 3 - algebraMap R A s * f 0 - algebraMap R A t := by
  simp [cuspVersalMvPoly]

/-- Evaluating `cuspVersalMvPoly s t` at `v : Fin 2 → R` yields `cuspVersalEval (v 0) (v 1) s t`. -/
@[simp, grind =]
theorem eval_cuspVersalMvPoly (v : Fin 2 → R) (s t : R) :
    MvPolynomial.eval v (cuspVersalMvPoly s t) = cuspVersalEval (v 0) (v 1) s t := by
  simp [cuspVersalMvPoly, cuspVersalEval]

/-- Formal partial derivative $\partial_{X_0}\mathcal{F}_{s, t} = -3 X_0^2 - s$ in $R[X_0, X_1]$.
-/
@[simp, grind =]
theorem pderiv_cuspVersalMvPoly_zero (s t : R) :
    MvPolynomial.pderiv 0 (cuspVersalMvPoly s t) =
      -3 * MvPolynomial.X 0 ^ 2 - MvPolynomial.C s := by
  rw [cuspVersalMvPoly]
  simp only [Fin.isValue, map_sub, Derivation.leibniz_pow, Nat.add_one_sub_one, pow_one,
    MvPolynomial.pderiv_X, ne_eq, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne, smul_eq_mul,
    mul_zero, Pi.single_eq_same, mul_one, nsmul_eq_mul, Nat.cast_ofNat, zero_sub,
    Derivation.leibniz, MvPolynomial.derivation_C, add_zero, sub_zero, neg_mul]

/-- Formal partial derivative $\partial_{X_1}\mathcal{F}_{s, t} = 2 X_1$ in $R[X_0, X_1]$. -/
@[simp, grind =]
theorem pderiv_cuspVersalMvPoly_one (s t : R) :
    MvPolynomial.pderiv 1 (cuspVersalMvPoly s t) = 2 * MvPolynomial.X 1 := by
  rw [cuspVersalMvPoly]
  simp only [Fin.isValue, map_sub, Derivation.leibniz_pow, Nat.add_one_sub_one, pow_one,
    MvPolynomial.pderiv_X, Pi.single_eq_same, smul_eq_mul, mul_one, nsmul_eq_mul, Nat.cast_ofNat,
    ne_eq, zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne, mul_zero, sub_zero,
    Derivation.leibniz, MvPolynomial.derivation_C, add_zero]

/-- Evaluation of $\partial_{X_0}\mathcal{F}_{s, t}$ at $(x, y) \in R^2$ yields $-3 x^2 - s$. -/
theorem eval_pderiv_cuspVersalMvPoly_zero (x y s t : R) :
    MvPolynomial.eval ![x, y] (MvPolynomial.pderiv 0 (cuspVersalMvPoly s t)) =
      -3 * x ^ 2 - s := by
  simp

/-- Evaluation of $\partial_{X_1}\mathcal{F}_{s, t}$ at $(x, y) \in R^2$ yields $2 y$. -/
theorem eval_pderiv_cuspVersalMvPoly_one (x y s t : R) :
    MvPolynomial.eval ![x, y] (MvPolynomial.pderiv 1 (cuspVersalMvPoly s t)) = 2 * y := by
  simp

/-- Fiberwise Jacobian singular-point predicate on $(x, y) \in R^2$ for
$F_{s, t}(x, y) = 0$. -/
@[expose] def IsCuspSingularPoint (x y s t : R) : Prop :=
  cuspVersalEval x y s t = 0 ∧ -3 * x ^ 2 - s = 0 ∧ 2 * y = 0

/-- Characterization of `IsCuspSingularPoint` as vanishing of $\mathcal{F}_{s, t}$ and both
formal partial derivatives $\partial_{X_i}\mathcal{F}_{s, t}$ ($i \in \mathrm{Fin}\,2$) at $(x, y)$.
-/
theorem isCuspSingularPoint_iff_mvPoly_jacobian (x y s t : R) :
    IsCuspSingularPoint x y s t ↔ MvPolynomial.eval ![x, y] (cuspVersalMvPoly s t) = 0 ∧
      ∀ i : Fin 2,
        MvPolynomial.eval ![x, y] (MvPolynomial.pderiv i (cuspVersalMvPoly s t)) = 0 := by
  rw [Fin.forall_fin_two, eval_cuspVersalMvPoly, eval_pderiv_cuspVersalMvPoly_zero,
    eval_pderiv_cuspVersalMvPoly_one, IsCuspSingularPoint]
  rfl

/-- When $2 \in R^\times$, `IsCuspSingularPoint x y s t` reduces to $y = 0$, $x^3 + s x + t = 0$,
and $3 x^2 + s = 0$. -/
theorem isCuspSingularPoint_iff_of_isUnit_two (h2 : IsUnit (2 : R)) (x y s t : R) :
    IsCuspSingularPoint x y s t ↔ y = 0 ∧ x ^ 3 + s * x + t = 0 ∧ 3 * x ^ 2 + s = 0 := by
  rw [IsCuspSingularPoint, cuspVersalEval]
  constructor
  · rintro ⟨hf, hdx, hdy⟩
    have hy : y = 0 := h2.mul_right_eq_zero.mp hdy
    subst hy
    refine ⟨rfl, ?_, ?_⟩
    · linear_combination -hf
    · linear_combination -hdx
  · rintro ⟨rfl, hf, hdx⟩
    exact ⟨by linear_combination -hf, by linear_combination -hdx, by simp⟩

/-- When $2 \in R^\times$, any Jacobian singular point of $F_{s, t} = 0$ forces the cusp
discriminant $4 s^3 + 27 t^2 = 0$. -/
theorem cuspDiscriminant_eq_zero_of_isCuspSingularPoint (h2 : IsUnit (2 : R)) {x y s t : R}
    (h : IsCuspSingularPoint x y s t) :
    4 * s ^ 3 + 27 * t ^ 2 = 0 := by
  obtain ⟨_, hf, hdx⟩ := (isCuspSingularPoint_iff_of_isUnit_two h2 x y s t).mp h
  have hlin : 2 * s * x + 3 * t = 0 := by linear_combination 3 * hf - x * hdx
  linear_combination 4 * s ^ 2 * hdx - 3 * (2 * s * x - 3 * t) * hlin

/-- Over a reduced commutative ring $R$ with $2, 3 \in R^\times$, $(x, y)$ is a singular point of
the central cusp $F_{0, 0} = 0$ if and only if $(x, y) = (0, 0)$. -/
theorem isCuspSingularPoint_zero_iff [IsReduced R] (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (x y : R) :
    IsCuspSingularPoint x y 0 0 ↔ x = 0 ∧ y = 0 := by
  rw [isCuspSingularPoint_iff_of_isUnit_two h2]
  constructor
  · rintro ⟨rfl, _, h3x⟩
    rw [add_zero] at h3x
    exact ⟨isNilpotent_iff_eq_zero.mp ⟨2, h3.mul_right_eq_zero.mp h3x⟩, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, by simp, by simp⟩

/-- When $2, 3, s \in R^\times$, $(x, y)$ is a Jacobian singular point of $F_{s, t} = 0$ if and
only if $y = 0$, $2 s x + 3 t = 0$, and $4 s^3 + 27 t^2 = 0$. -/
theorem isCuspSingularPoint_iff_of_isUnit (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    {x y s t : R} (hs : IsUnit s) :
    IsCuspSingularPoint x y s t ↔ y = 0 ∧ 2 * s * x + 3 * t = 0 ∧ 4 * s ^ 3 + 27 * t ^ 2 = 0 := by
  rw [isCuspSingularPoint_iff_of_isUnit_two h2]
  constructor
  · rintro ⟨rfl, hf, hdx⟩
    have hlin : 2 * s * x + 3 * t = 0 := by linear_combination 3 * hf - x * hdx
    exact ⟨rfl, hlin, by linear_combination 4 * s ^ 2 * hdx - 3 * (2 * s * x - 3 * t) * hlin⟩
  · rintro ⟨rfl, hlin, hΔ⟩
    have h4s2 : IsUnit (4 * s ^ 2) := by
      simpa only [show (4 : R) = 2 ^ 2 by norm_num, ← mul_pow] using (h2.mul hs).pow 2
    have hdx : 3 * x ^ 2 + s = 0 := h4s2.mul_right_eq_zero.mp
      (by linear_combination hΔ + 3 * (2 * s * x - 3 * t) * hlin)
    exact ⟨rfl, h3.mul_right_eq_zero.mp (by linear_combination x * hdx + hlin), hdx⟩

/-- Cusp discriminant polynomial $\Delta(t)(X) = 4 X^3 + 27 t^2 \in R[X]$. -/
@[expose] noncomputable def cuspDiscriminantPoly (t : R) : R[X] :=
  4 * X ^ 3 + C (27 * t ^ 2)

/-- Evaluating `cuspDiscriminantPoly t` in an $R$-algebra `A` at `a : A`. -/
@[simp, grind =]
theorem aeval_cuspDiscriminantPoly {A : Type*} [CommRing A] [Algebra R A] (t : R) (a : A) :
    Polynomial.aeval a (cuspDiscriminantPoly t) = 4 * a ^ 3 + 27 * algebraMap R A t ^ 2 := by
  simp [cuspDiscriminantPoly, map_ofNat]

/-- Evaluating `cuspDiscriminantPoly t` at `s : R` yields $4 s^3 + 27 t^2$. -/
@[simp, grind =]
theorem eval_cuspDiscriminantPoly (t s : R) :
    (cuspDiscriminantPoly t).eval s = 4 * s ^ 3 + 27 * t ^ 2 := by
  simp [cuspDiscriminantPoly]

/-- A scalar $s \in R$ is a root of $\Delta(t)(X) = 4 X^3 + 27 t^2$ if and only if
$4 s^3 + 27 t^2 = 0$. -/
theorem isRoot_cuspDiscriminantPoly_iff (t s : R) :
    (cuspDiscriminantPoly t).IsRoot s ↔ 4 * s ^ 3 + 27 * t ^ 2 = 0 := by
  rw [Polynomial.IsRoot.def, eval_cuspDiscriminantPoly]

/-- Over any nontrivial commutative ring $R$ with $2 \in R^\times$, $\Delta(0)(X) = 4 X^3 \in R[X]$
has root multiplicity $3$ at $X = 0$. -/
@[simp, grind =]
theorem rootMultiplicity_cuspDiscriminantPoly_zero [Nontrivial R] (h2 : IsUnit (2 : R)) :
    (cuspDiscriminantPoly (0 : R)).rootMultiplicity 0 = 3 := by
  have h4 : IsUnit (4 : R) := by
    rw [show (4 : R) = 2 * 2 by norm_num]
    exact h2.mul h2
  have hC4 : IsUnit (C (4 : R)) := h4.map C
  have hpoly : cuspDiscriminantPoly (0 : R) = C 4 * X ^ 3 := by
    simp [cuspDiscriminantPoly, C_ofNat]
  have hx3ne : (X ^ 3 : R[X]) ≠ 0 := fun h0 ↦ by
    have hcoeff := congrArg (fun p : R[X] ↦ p.coeff 3) h0
    simp at hcoeff
  have hne : (C (4 : R) * X ^ 3 : R[X]) ≠ 0 := fun h0 ↦ hx3ne (hC4.mul_right_eq_zero.mp h0)
  have hrm3 : (X ^ 3 : R[X]).rootMultiplicity 0 = 3 := by
    simpa [sub_zero] using rootMultiplicity_X_sub_C_pow (0 : R) 3
  rw [hpoly]
  apply Nat.le_antisymm
  · rw [← Nat.not_lt]
    intro hlt
    have hdvd : (X - C (0 : R)) ^ 4 ∣ C (4 : R) * X ^ 3 :=
      (le_rootMultiplicity_iff hne).mp hlt
    rw [hC4.dvd_mul_left] at hdvd
    have hle : 4 ≤ (X ^ 3 : R[X]).rootMultiplicity 0 := (le_rootMultiplicity_iff hx3ne).mpr hdvd
    omega
  · rw [le_rootMultiplicity_iff hne, hC4.dvd_mul_left]
    simp

end VersalCuspPolynomial

section VersalCuspField

variable {K : Type*} [Field K]

/-- Over a field $K$ with $2 \neq 0$ and $3 \neq 0$, $F_{s, t} = 0$ admits a $K$-rational
Jacobian singular point if and only if $4 s^3 + 27 t^2 = 0$. -/
theorem exists_isCuspSingularPoint_iff (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (s t : K) :
    (∃ x y : K, IsCuspSingularPoint x y s t) ↔ 4 * s ^ 3 + 27 * t ^ 2 = 0 := by
  refine ⟨fun ⟨_, _, h⟩ ↦ cuspDiscriminant_eq_zero_of_isCuspSingularPoint h2.isUnit h, fun hΔ ↦ ?_⟩
  by_cases hs : s = 0
  · subst hs
    have h27 : (27 : K) ≠ 0 := by rw [show (27 : K) = 3 ^ 3 by norm_num]; exact pow_ne_zero 3 h3
    have ht : t = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by simpa using hΔ)).resolve_left h27)
    subst ht
    exact ⟨0, 0, (isCuspSingularPoint_zero_iff h2.isUnit h3.isUnit 0 0).mpr ⟨rfl, rfl⟩⟩
  · refine ⟨-(3 * t) / (2 * s), 0, ?_⟩
    rw [isCuspSingularPoint_iff_of_isUnit h2.isUnit h3.isUnit (Ne.isUnit hs)]
    refine ⟨rfl, ?_, hΔ⟩
    have h2s : 2 * s ≠ 0 := mul_ne_zero h2 hs
    field_simp [h2s]
    ring

/-- Over a field $K$ with $2 \neq 0$ and $3 \neq 0$, $s$ is a root of $\Delta(t)$ if and only if
$F_{s, t} = 0$ admits a $K$-rational Jacobian singular point. -/
theorem isRoot_cuspDiscriminantPoly_iff_exists_isCuspSingularPoint
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (t s : K) :
    (cuspDiscriminantPoly t).IsRoot s ↔ ∃ x y : K, IsCuspSingularPoint x y s t :=
  (isRoot_cuspDiscriminantPoly_iff t s).trans (exists_isCuspSingularPoint_iff h2 h3 s t).symm

end VersalCuspField

/-! ### 2. Opaque fiber algebra, double-cover presentation, and flatness -/

section DoubleCoverPresentation

variable {R : Type*} [CommRing R]

/-- Nominal wrapper carrier for the affine fiber coordinate $R$-algebra
$A_{s, t} = R[X_0, X_1] / \langle \mathcal{F}_{s, t} \rangle$ over $(s, t) \in R^2$. -/
structure CuspFiberAlg (s t : R) where
  /-- Underlying quotient class in `MvPolynomial (Fin 2) R ⧸ Ideal.span {cuspVersalMvPoly s t}`. -/
  toQuot : MvPolynomial (Fin 2) R ⧸ Ideal.span {cuspVersalMvPoly s t}

noncomputable instance instCommRingCuspFiberAlg (s t : R) : CommRing (CuspFiberAlg s t) :=
  Equiv.commRing
    { toFun := CuspFiberAlg.toQuot
      invFun := CuspFiberAlg.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

noncomputable instance instAlgebraCuspFiberAlg {R₀ : Type*} [CommRing R₀] [Algebra R₀ R]
    (s t : R) : Algebra R₀ (CuspFiberAlg s t) where
  smul r x := ⟨r • x.toQuot⟩
  algebraMap :=
    { toFun := fun r ↦ ⟨algebraMap R₀ _ r⟩
      map_one' := congrArg CuspFiberAlg.mk (map_one _)
      map_mul' := fun a b ↦ congrArg CuspFiberAlg.mk (map_mul _ a b)
      map_zero' := congrArg CuspFiberAlg.mk (map_zero _)
      map_add' := fun a b ↦ congrArg CuspFiberAlg.mk (map_add _ a b) }
  commutes' _ _ := congrArg CuspFiberAlg.mk (Algebra.commutes _ _)
  smul_def' r x := congrArg CuspFiberAlg.mk (Algebra.smul_def r x.toQuot)

instance instIsScalarTowerCuspFiberAlg {R₀ : Type*} [CommRing R₀] [Algebra R₀ R]
    (s t : R) : IsScalarTower R₀ R (CuspFiberAlg s t) where
  smul_assoc a b x := congrArg CuspFiberAlg.mk (smul_assoc a b x.toQuot)

/-- Canonical quotient $R$-algebra homomorphism $R[X_0, X_1] \to_R A_{s, t}$. -/
noncomputable def cuspFiberMk (s t : R) : MvPolynomial (Fin 2) R →ₐ[R] CuspFiberAlg s t where
  toFun f := ⟨Ideal.Quotient.mk (Ideal.span {cuspVersalMvPoly s t}) f⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_zero' := rfl
  commutes' _ := rfl

/-- The defining polynomial $\mathcal{F}_{s, t}$ vanishes under `cuspFiberMk s t`. -/
@[simp, grind =]
theorem cuspFiberMk_cuspVersalMvPoly (s t : R) :
    cuspFiberMk s t (cuspVersalMvPoly s t) = 0 :=
  congrArg CuspFiberAlg.mk (Ideal.Quotient.mk_singleton_self _)

/-- Surjectivity of `cuspFiberMk s t`. -/
theorem cuspFiberMk_surjective (s t : R) : Function.Surjective (cuspFiberMk s t) := fun x ↦
  let ⟨f, hf⟩ := Ideal.Quotient.mk_surjective x.toQuot; ⟨f, congrArg CuspFiberAlg.mk hf⟩

/-- Kernel characterization of `cuspFiberMk s t`. -/
theorem cuspFiberMk_eq_zero_iff (s t : R) (f : MvPolynomial (Fin 2) R) :
    cuspFiberMk s t f = 0 ↔ f ∈ Ideal.span {cuspVersalMvPoly s t} := by
  change (⟨Ideal.Quotient.mk _ f⟩ : CuspFiberAlg s t) = ⟨0⟩ ↔ _
  simp [Ideal.Quotient.eq_zero_iff_mem]

/-- Canonical $R$-algebra isomorphism exposing `CuspFiberAlg s t` as the quotient
`MvPolynomial (Fin 2) R ⧸ Ideal.span {cuspVersalMvPoly s t}`. -/
noncomputable def cuspFiberAlgEquivQuot (s t : R) :
    CuspFiberAlg s t ≃ₐ[R] (MvPolynomial (Fin 2) R ⧸ Ideal.span {cuspVersalMvPoly s t}) where
  toFun := CuspFiberAlg.toQuot
  invFun := CuspFiberAlg.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp, grind =]
theorem cuspFiberAlgEquivQuot_mk (s t : R) (f : MvPolynomial (Fin 2) R) :
    cuspFiberAlgEquivQuot s t (cuspFiberMk s t f) =
      Ideal.Quotient.mk (Ideal.span {cuspVersalMvPoly s t}) f := by rfl

@[simp, grind =]
theorem cuspFiberAlgEquivQuot_symm_mk (s t : R) (f : MvPolynomial (Fin 2) R) :
    (cuspFiberAlgEquivQuot s t).symm
        (Ideal.Quotient.mk (Ideal.span {cuspVersalMvPoly s t}) f) =
      cuspFiberMk s t f := by rfl

/-- Canonical branch $R$-algebra map $R[X] \to_R A_{s, t}$ sending $X \mapsto \bar{X}_0$. -/
noncomputable def cuspBranchAlgHom (s t : R) : R[X] →ₐ[R] CuspFiberAlg s t :=
  Polynomial.aeval (cuspFiberMk s t (MvPolynomial.X 0))

/-- Evaluating `cuspBranchAlgHom s t` on `X` gives `cuspFiberMk s t (MvPolynomial.X 0)`. -/
@[simp, grind =]
theorem cuspBranchAlgHom_X (s t : R) :
    cuspBranchAlgHom s t X = cuspFiberMk s t (MvPolynomial.X 0) := by
  simp [cuspBranchAlgHom]

/-- Evaluating `cuspBranchAlgHom s t` on `C r` gives `algebraMap R (CuspFiberAlg s t) r`. -/
@[simp, grind =]
theorem cuspBranchAlgHom_C (s t r : R) :
    cuspBranchAlgHom s t (C r) = algebraMap R (CuspFiberAlg s t) r := by
  simp [cuspBranchAlgHom]

/-- Unfolding formula `cuspBranchAlgHom s t p = Polynomial.aeval (cuspFiberMk s t (X 0)) p`. -/
theorem cuspBranchAlgHom_eq (s t : R) (p : R[X]) :
    cuspBranchAlgHom s t p = Polynomial.aeval (cuspFiberMk s t (MvPolynomial.X 0)) p := by
  rfl

/-- Scoped $R[X]$-algebra structure on `CuspFiberAlg s t` sending $X \mapsto \bar{X}_0$. -/
@[instance_reducible]
noncomputable scoped instance instAlgebraPolynomialCuspFiberAlg (s t : R) :
    Algebra R[X] (CuspFiberAlg s t) :=
  (cuspBranchAlgHom s t).toRingHom.toAlgebra

/-- Scoped scalar-tower compatibility between $R$, $R[X]$, and `CuspFiberAlg s t`. -/
scoped instance instIsScalarTowerPolynomialCuspFiberAlg (s t : R) :
    IsScalarTower R R[X] (CuspFiberAlg s t) :=
  IsScalarTower.of_algebraMap_eq fun r ↦ ((cuspBranchAlgHom s t).commutes r).symm

/-- Monic quadratic polynomial $P_{s, t}(Y) = Y^2 - (X^3 + s X + t) \in (R[X])[Y]$ presenting
`CuspFiberAlg s t` over $R[X]$. -/
@[expose] noncomputable def cuspQuadPoly (s t : R) : R[X][X] :=
  X ^ 2 - C (X ^ 3 + C s * X + C t)

private lemma bivarPolyEquiv_cuspVersalMvPoly (s t : R) :
    bivarPolyEquiv R (cuspVersalMvPoly s t) = cuspQuadPoly s t := by
  simp [cuspVersalMvPoly, cuspQuadPoly, map_sub, map_pow, map_mul]
  ring

private noncomputable def adjoinRootEquivOfEq {S : Type*} [CommRing S] {p q : S[X]} (h : p = q) :
    AdjoinRoot p ≃ₐ[S] AdjoinRoot q := by
  subst h; exact AlgEquiv.refl

private theorem adjoinRootEquivOfEq_of {S : Type*} [CommRing S] {p q : S[X]} (h : p = q)
    (a : S) : adjoinRootEquivOfEq h (AdjoinRoot.of p a) = AdjoinRoot.of q a := by
  subst h; rfl

private theorem adjoinRootEquivOfEq_root {S : Type*} [CommRing S] {p q : S[X]} (h : p = q) :
    adjoinRootEquivOfEq h (AdjoinRoot.root p) = AdjoinRoot.root q := by
  subst h; rfl

/-- For all $s, t \in R$, $P_{s, t}(Y) \in (R[X])[Y]$ is monic. -/
theorem monic_cuspQuadPoly (s t : R) : (cuspQuadPoly s t).Monic := by
  nontriviality R[X]
  rw [cuspQuadPoly]
  exact (monic_X_pow 2).sub_of_left
    (lt_of_le_of_lt degree_C_le (by rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr (by norm_num)))

/-- Canonical $R[X]$-algebra isomorphism
$A_{s, t} \simeq_{R[X]} (R[X])[Y] / \langle Y^2 - (X^3 + s X + t) \rangle$ identifying
`CuspFiberAlg s t` with `AdjoinRoot (cuspQuadPoly s t)`. -/
noncomputable def cuspFiberAdjoinRootAlgEquiv (s t : R) :
    CuspFiberAlg s t ≃ₐ[R[X]] AdjoinRoot (cuspQuadPoly s t) :=
  (bivarAlgEquivAdjoinRoot (cuspVersalMvPoly s t) (cuspFiberAlgEquivQuot s t) (by
    change cuspBranchAlgHom s t X =
      (cuspFiberAlgEquivQuot s t).symm (Ideal.Quotient.mk _ (MvPolynomial.X 0))
    rw [cuspBranchAlgHom_X, cuspFiberAlgEquivQuot_symm_mk])).trans
      (adjoinRootEquivOfEq (bivarPolyEquiv_cuspVersalMvPoly s t))

/-- `cuspFiberAdjoinRootAlgEquiv s t` sends `cuspFiberMk s t (X 0)` to `AdjoinRoot.of _ X`. -/
@[simp, grind =]
theorem cuspFiberAdjoinRootAlgEquiv_mk_X_zero (s t : R) :
    cuspFiberAdjoinRootAlgEquiv s t (cuspFiberMk s t (MvPolynomial.X 0)) =
      AdjoinRoot.of (cuspQuadPoly s t) X := by
  rw [cuspFiberAdjoinRootAlgEquiv, AlgEquiv.trans_apply, ← cuspFiberAlgEquivQuot_symm_mk,
    bivarAlgEquivAdjoinRoot_symm_mk_X_zero, adjoinRootEquivOfEq_of]

/-- `cuspFiberAdjoinRootAlgEquiv s t` sends `cuspFiberMk s t (X 1)` to `AdjoinRoot.root`. -/
@[simp, grind =]
theorem cuspFiberAdjoinRootAlgEquiv_mk_X_one (s t : R) :
    cuspFiberAdjoinRootAlgEquiv s t (cuspFiberMk s t (MvPolynomial.X 1)) =
      AdjoinRoot.root (cuspQuadPoly s t) := by
  rw [cuspFiberAdjoinRootAlgEquiv, AlgEquiv.trans_apply, ← cuspFiberAlgEquivQuot_symm_mk,
    bivarAlgEquivAdjoinRoot_symm_mk_X_one, adjoinRootEquivOfEq_root]

/-- The inverse of `cuspFiberAdjoinRootAlgEquiv s t` sends `AdjoinRoot.root` to
`cuspFiberMk s t (X 1)`. -/
@[simp, grind =]
theorem cuspFiberAdjoinRootAlgEquiv_symm_root (s t : R) :
    (cuspFiberAdjoinRootAlgEquiv s t).symm (AdjoinRoot.root (cuspQuadPoly s t)) =
      cuspFiberMk s t (MvPolynomial.X 1) := by
  apply (cuspFiberAdjoinRootAlgEquiv s t).injective
  rw [AlgEquiv.apply_symm_apply, cuspFiberAdjoinRootAlgEquiv_mk_X_one]

/-- The inverse of `cuspFiberAdjoinRootAlgEquiv s t` sends `AdjoinRoot.of _ p` to
`cuspBranchAlgHom s t p`. -/
@[simp, grind =]
theorem cuspFiberAdjoinRootAlgEquiv_symm_of (s t : R) (p : R[X]) :
    (cuspFiberAdjoinRootAlgEquiv s t).symm (AdjoinRoot.of (cuspQuadPoly s t) p) =
      cuspBranchAlgHom s t p :=
  (cuspFiberAdjoinRootAlgEquiv s t).symm.commutes p

/-- For every commutative ring $R$ and $s, t \in R$, `CuspFiberAlg s t` is a free $R[X]$-module.
-/
theorem moduleFree_polynomial_cuspFiberAlg (s t : R) : Module.Free R[X] (CuspFiberAlg s t) :=
  module_free_of_algEquiv_adjoinRoot (monic_cuspQuadPoly s t) (cuspFiberAdjoinRootAlgEquiv s t)

/-- For every commutative ring $R$ and $s, t \in R$, `CuspFiberAlg s t` is a finitely generated
$R[X]$-module. -/
theorem moduleFinite_polynomial_cuspFiberAlg (s t : R) :
    Module.Finite R[X] (CuspFiberAlg s t) :=
  module_finite_of_algEquiv_adjoinRoot (monic_cuspQuadPoly s t) (cuspFiberAdjoinRootAlgEquiv s t)

/-- Being free over $R[X]$, `CuspFiberAlg s t` is flat over $R[X]$. -/
theorem moduleFlat_polynomial_cuspFiberAlg (s t : R) : Module.Flat R[X] (CuspFiberAlg s t) :=
  module_flat_of_algEquiv_adjoinRoot (monic_cuspQuadPoly s t) (cuspFiberAdjoinRootAlgEquiv s t)

/-- By monic bivariate quotient transport, `CuspFiberAlg s t` is flat over $R$. -/
theorem moduleFlat_cuspFiberAlg (s t : R) : Module.Flat R (CuspFiberAlg s t) := by
  have _ : Module.Flat R (MvPolynomial (Fin 2) R ⧸ Ideal.span {cuspVersalMvPoly s t}) :=
    bivarQuot_flat_of_monic
      (by rw [bivarPolyEquiv_cuspVersalMvPoly]; exact monic_cuspQuadPoly s t)
  exact Module.Flat.of_linearEquiv (cuspFiberAlgEquivQuot s t).toLinearEquiv

/-- Scoped `Module.Free R[X] (CuspFiberAlg s t)` instance. -/
scoped instance instModuleFreePolynomialCuspFiberAlg (s t : R) :
    Module.Free R[X] (CuspFiberAlg s t) :=
  moduleFree_polynomial_cuspFiberAlg s t

/-- Scoped `Module.Finite R[X] (CuspFiberAlg s t)` instance. -/
scoped instance instModuleFinitePolynomialCuspFiberAlg (s t : R) :
    Module.Finite R[X] (CuspFiberAlg s t) :=
  moduleFinite_polynomial_cuspFiberAlg s t

/-- Scoped `Module.Flat R[X] (CuspFiberAlg s t)` instance. -/
scoped instance instModuleFlatPolynomialCuspFiberAlg (s t : R) :
    Module.Flat R[X] (CuspFiberAlg s t) :=
  moduleFlat_polynomial_cuspFiberAlg s t

/-- Scoped `Module.Flat R (CuspFiberAlg s t)` instance. -/
scoped instance instModuleFlatCuspFiberAlg (s t : R) :
    Module.Flat R (CuspFiberAlg s t) :=
  moduleFlat_cuspFiberAlg s t

end DoubleCoverPresentation

section DoubleCoverNontrivial

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- Over any nontrivial commutative ring $R$, $P_{s, t}(Y) \in (R[X])[Y]$ has degree $2$. -/
@[simp, grind =]
theorem natDegree_cuspQuadPoly (s t : R) : (cuspQuadPoly s t).natDegree = 2 := by
  rw [cuspQuadPoly]
  have hlt : (C (X ^ 3 + C s * X + C t) : R[X][X]).degree < (X ^ 2 : R[X][X]).degree :=
    lt_of_le_of_lt degree_C_le (by rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr (by norm_num))
  exact natDegree_eq_of_degree_eq_some
    ((degree_sub_eq_left_of_degree_lt hlt).trans (degree_X_pow 2))

/-- Canonical rank-$2$ $R[X]$-basis $\{1, \bar{X}_1\}$ of `CuspFiberAlg s t` over a nontrivial
commutative ring $R$. -/
noncomputable def cuspFiberBasis (s t : R) : Module.Basis (Fin 2) R[X] (CuspFiberAlg s t) :=
  (powerBasisOfAlgEquivAdjoinRoot (monic_cuspQuadPoly s t)
    (cuspFiberAdjoinRootAlgEquiv s t)).basis.reindex
    (finCongr ((powerBasisOfAlgEquivAdjoinRoot_dim (monic_cuspQuadPoly s t)
      (cuspFiberAdjoinRootAlgEquiv s t)).trans (natDegree_cuspQuadPoly s t)))

/-- The `i`-th basis vector of `cuspFiberBasis s t` is `cuspFiberMk s t (X 1) ^ (i : ℕ)`. -/
@[simp, grind =]
theorem cuspFiberBasis_apply (s t : R) (i : Fin 2) :
    cuspFiberBasis s t i = cuspFiberMk s t (MvPolynomial.X 1) ^ (i : ℕ) := by
  simp only [cuspFiberBasis, Module.Basis.reindex_apply, PowerBasis.coe_basis,
    powerBasisOfAlgEquivAdjoinRoot_gen, cuspFiberAdjoinRootAlgEquiv_symm_root]
  rfl

/-- Over any nontrivial commutative ring $R$, `CuspFiberAlg s t` has free $R[X]$-rank $2$. -/
theorem finrank_polynomial_cuspFiberAlg (s t : R) :
    Module.finrank R[X] (CuspFiberAlg s t) = 2 := by
  rw [finrank_of_algEquiv_adjoinRoot (monic_cuspQuadPoly s t) (cuspFiberAdjoinRootAlgEquiv s t),
    natDegree_cuspQuadPoly]

end DoubleCoverNontrivial

/-! ### 3. Bridge to Mathlib `WeierstrassCurve` and domain structure -/

section WeierstrassBridge

variable {R : Type*} [CommRing R]

/-- Short Weierstrass curve $W_{s, t} = (0, 0, 0, s, t)$ modeling $y^2 = x^3 + s x + t$ over $R$.
-/
@[expose] def cuspWeierstrass (s t : R) : WeierstrassCurve R := ⟨0, 0, 0, s, t⟩

/-- `cuspWeierstrass s t` is in short Weierstrass normal form. -/
theorem isShortNF_cuspWeierstrass (s t : R) : (cuspWeierstrass s t).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The discriminant of `cuspWeierstrass s t` is $-16(4 s^3 + 27 t^2)$. -/
theorem delta_cuspWeierstrass (s t : R) :
    (cuspWeierstrass s t).Δ = -16 * (4 * s ^ 3 + 27 * t ^ 2) := by
  have := isShortNF_cuspWeierstrass s t
  exact WeierstrassCurve.Δ_of_isShortNF (cuspWeierstrass s t)

/-- `cuspWeierstrass s t` is elliptic over $R$ if and only if $2$ and $4 s^3 + 27 t^2$ are units
in $R$. -/
theorem isElliptic_cuspWeierstrass_iff (s t : R) :
    (cuspWeierstrass s t).IsElliptic ↔ IsUnit (2 : R) ∧ IsUnit (4 * s ^ 3 + 27 * t ^ 2) := by
  constructor
  · rintro ⟨hΔ⟩
    rw [delta_cuspWeierstrass] at hΔ
    have h16 : IsUnit (-16 : R) := isUnit_of_mul_isUnit_left hΔ
    have h2 : IsUnit (2 : R) := by
      rw [show (-16 : R) = 2 * (-8) by norm_num] at h16
      exact isUnit_of_mul_isUnit_left h16
    exact ⟨h2, isUnit_of_mul_isUnit_right hΔ⟩
  · rintro ⟨h2, hΔ⟩
    refine ⟨?_⟩
    rw [delta_cuspWeierstrass, show (-16 : R) = -(2 ^ 4) by norm_num]
    exact (h2.pow 4).neg.mul hΔ

/-- The affine Weierstrass equation for `cuspWeierstrass s t` matches `cuspVersalEval x y s t = 0`.
-/
theorem cuspWeierstrass_equation_iff (s t x y : R) :
    (cuspWeierstrass s t).toAffine.Equation x y ↔ cuspVersalEval x y s t = 0 := by
  rw [WeierstrassCurve.Affine.equation_iff', cuspVersalEval]
  simp only [cuspWeierstrass, WeierstrassCurve.toAffine, zero_mul]
  constructor <;> intro h <;> linear_combination h

/-- Affine nonsingularity on `cuspWeierstrass s t` holds if and only if `cuspVersalEval x y s t = 0`
and `¬ IsCuspSingularPoint x y s t`. -/
theorem cuspWeierstrass_nonsingular_iff (s t x y : R) :
    (cuspWeierstrass s t).toAffine.Nonsingular x y ↔
      cuspVersalEval x y s t = 0 ∧ ¬ IsCuspSingularPoint x y s t := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', cuspWeierstrass_equation_iff, IsCuspSingularPoint]
  simp only [cuspWeierstrass, WeierstrassCurve.toAffine, zero_mul, mul_zero, add_zero,
    zero_sub, neg_ne_zero]
  constructor
  · rintro ⟨heq, hne⟩
    refine ⟨heq, fun ⟨_, hdx, hdy⟩ ↦ ?_⟩
    rcases hne with hne | hne
    · exact hne (by linear_combination -hdx)
    · exact hne hdy
  · rintro ⟨heq, hns⟩
    refine ⟨heq, ?_⟩
    by_contra hcon
    rw [not_or, not_ne_iff, not_ne_iff] at hcon
    exact hns ⟨heq, by linear_combination -hcon.1, hcon.2⟩

private lemma cuspWeierstrass_polynomial (s t : R) :
    (cuspWeierstrass s t).toAffine.polynomial = cuspQuadPoly s t := by
  rw [WeierstrassCurve.Affine.polynomial_eq]
  simp [cuspWeierstrass, cuspQuadPoly, Cubic.toPoly]
  ring

/-- Canonical $R$-algebra isomorphism identifying `CuspFiberAlg s t` with Mathlib's affine
Weierstrass coordinate ring `(cuspWeierstrass s t).toAffine.CoordinateRing`. -/
noncomputable def cuspFiberAlgEquivWeierstrass (s t : R) :
    CuspFiberAlg s t ≃ₐ[R] (cuspWeierstrass s t).toAffine.CoordinateRing :=
  ((cuspFiberAdjoinRootAlgEquiv s t).trans
    (adjoinRootEquivOfEq (cuspWeierstrass_polynomial s t).symm)).restrictScalars R

/-- `cuspFiberAlgEquivWeierstrass s t` maps `cuspFiberMk s t (X 0)` to `AdjoinRoot.of _ X`. -/
@[simp, grind =]
theorem cuspFiberAlgEquivWeierstrass_mk_X_zero (s t : R) :
    cuspFiberAlgEquivWeierstrass s t (cuspFiberMk s t (MvPolynomial.X 0)) =
      AdjoinRoot.of (cuspWeierstrass s t).toAffine.polynomial X := by
  change (adjoinRootEquivOfEq (cuspWeierstrass_polynomial s t).symm)
      (cuspFiberAdjoinRootAlgEquiv s t (cuspFiberMk s t (MvPolynomial.X 0))) = _
  rw [cuspFiberAdjoinRootAlgEquiv_mk_X_zero, adjoinRootEquivOfEq_of]

/-- `cuspFiberAlgEquivWeierstrass s t` maps `cuspFiberMk s t (X 1)` to `AdjoinRoot.root`. -/
@[simp, grind =]
theorem cuspFiberAlgEquivWeierstrass_mk_X_one (s t : R) :
    cuspFiberAlgEquivWeierstrass s t (cuspFiberMk s t (MvPolynomial.X 1)) =
      AdjoinRoot.root (cuspWeierstrass s t).toAffine.polynomial := by
  change (adjoinRootEquivOfEq (cuspWeierstrass_polynomial s t).symm)
      (cuspFiberAdjoinRootAlgEquiv s t (cuspFiberMk s t (MvPolynomial.X 1))) = _
  rw [cuspFiberAdjoinRootAlgEquiv_mk_X_one, adjoinRootEquivOfEq_root]

/-- Every fiber `CuspFiberAlg s t` over an integral domain $R$ is an integral domain. -/
theorem isDomain_cuspFiberAlg [IsDomain R] (s t : R) : IsDomain (CuspFiberAlg s t) := by
  let e := (cuspFiberAlgEquivWeierstrass s t).toRingEquiv
  have : Nontrivial (CuspFiberAlg s t) := e.toEquiv.nontrivial
  have : NoZeroDivisors (CuspFiberAlg s t) := e.injective.noZeroDivisors e (map_zero e) (map_mul e)
  exact NoZeroDivisors.to_isDomain _

end WeierstrassBridge

/-! ### 4. Tjurina stratification, central normalization, total space, and smoothness TFAE -/

section TjurinaStratification

variable {R : Type*} [CommRing R]

/-- Jacobian ideal
$J_{s, t} = \langle \mathcal{F}_{s, t}, \partial_{X_0}\mathcal{F}_{s, t},
\partial_{X_1}\mathcal{F}_{s, t} \rangle \subseteq R[X_0, X_1]$ of the versal cusp fiber. -/
@[expose] noncomputable def cuspJacobianIdeal (s t : R) : Ideal (MvPolynomial (Fin 2) R) :=
  Ideal.span {cuspVersalMvPoly s t, MvPolynomial.pderiv 0 (cuspVersalMvPoly s t),
    MvPolynomial.pderiv 1 (cuspVersalMvPoly s t)}

/-- Univariate Tjurina ideal $I_{s, t} = \langle 3 X^2 + s,\, 2 s X + 3 t \rangle \subseteq R[X]$.
-/
@[expose] noncomputable def cuspTjurinaIdeal (s t : R) : Ideal R[X] :=
  Ideal.span {3 * X ^ 2 + C s, C (2 * s) * X + C (3 * t)}

private lemma unit_natCast_mul_eq_one {A : Type*} [Ring A] (f : R →+* A) {n : ℕ}
    (hn : IsUnit (n : R)) : f ↑hn.unit⁻¹ * (n : A) = 1 := by
  have h : (↑hn.unit⁻¹ : R) * (n : R) = 1 := by
    simpa only [hn.unit_spec] using Units.inv_mul hn.unit
  rw [← map_natCast f n, ← map_mul, h, map_one]

private lemma cuspJacobianIdeal_le_ker_tjurina (h3 : IsUnit (3 : R)) (s t : R) :
    cuspJacobianIdeal s t ≤ RingHom.ker
      ((Ideal.Quotient.mkₐ R (cuspTjurinaIdeal s t)).comp
        (MvPolynomial.aeval ![X, (0 : R[X])])).toRingHom := by
  rw [cuspJacobianIdeal, Ideal.span_le]
  rintro g (rfl | rfl | rfl)
  · change Ideal.Quotient.mk (cuspTjurinaIdeal s t)
      (MvPolynomial.aeval ![X, (0 : R[X])] (cuspVersalMvPoly s t)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have h3inv : C (↑h3.unit⁻¹ : R) * (3 : R[X]) = 1 :=
      unit_natCast_mul_eq_one C (by norm_cast)
    have hev : MvPolynomial.aeval ![X, (0 : R[X])] (cuspVersalMvPoly s t) =
        -C (↑h3.unit⁻¹ : R) * (X * (3 * X ^ 2 + C s) + (C (2 * s) * X + C (3 * t))) := by
      simp only [aeval_cuspVersalMvPoly, Matrix.cons_val_zero, Matrix.cons_val_one,
        ← C_eq_algebraMap, map_mul, map_ofNat]
      linear_combination (X ^ 3 + C s * X + C t) * h3inv
    rw [hev]
    exact Ideal.mul_mem_left _ _ (Submodule.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  · change Ideal.Quotient.mk (cuspTjurinaIdeal s t)
      (MvPolynomial.aeval ![X, (0 : R[X])] (MvPolynomial.pderiv 0 (cuspVersalMvPoly s t))) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, pderiv_cuspVersalMvPoly_zero]
    have hev : MvPolynomial.aeval ![X, (0 : R[X])] (-3 * MvPolynomial.X 0 ^ 2 - MvPolynomial.C s) =
        -(3 * X ^ 2 + C s) := by
      simp [C_eq_algebraMap]
      ring
    rw [hev]
    exact Submodule.neg_mem _ (Ideal.subset_span (Set.mem_insert _ _))
  · change Ideal.Quotient.mk (cuspTjurinaIdeal s t)
      (MvPolynomial.aeval ![X, (0 : R[X])] (MvPolynomial.pderiv 1 (cuspVersalMvPoly s t))) = 0
    simp

private lemma cuspTjurinaIdeal_le_ker_jacobian (h2 : IsUnit (2 : R)) (s t : R) :
    cuspTjurinaIdeal s t ≤ RingHom.ker
      ((Ideal.Quotient.mkₐ R (cuspJacobianIdeal s t)).comp
        (Polynomial.aeval (MvPolynomial.X 0))).toRingHom := by
  rw [cuspTjurinaIdeal, Ideal.span_le]
  rintro p (rfl | rfl)
  · change Ideal.Quotient.mk (cuspJacobianIdeal s t)
      (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (3 * X ^ 2 + C s)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hev : Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (3 * X ^ 2 + C s) =
        -MvPolynomial.pderiv 0 (cuspVersalMvPoly s t) := by
      rw [pderiv_cuspVersalMvPoly_zero]
      simp only [map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X, Polynomial.aeval_C,
        MvPolynomial.algebraMap_eq]
      ring
    rw [hev, cuspJacobianIdeal]
    exact Submodule.neg_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  · change Ideal.Quotient.mk (cuspJacobianIdeal s t)
      (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (C (2 * s) * X + C (3 * t))) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have h2inv : MvPolynomial.C (↑h2.unit⁻¹ : R) * (2 : MvPolynomial (Fin 2) R) = 1 :=
      unit_natCast_mul_eq_one MvPolynomial.C (by norm_cast)
    have hev : Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (C (2 * s) * X + C (3 * t)) =
        -3 * cuspVersalMvPoly s t +
          MvPolynomial.X 0 * MvPolynomial.pderiv 0 (cuspVersalMvPoly s t) +
          (3 * MvPolynomial.C (↑h2.unit⁻¹ : R) * MvPolynomial.X 1) *
            MvPolynomial.pderiv 1 (cuspVersalMvPoly s t) := by
      rw [pderiv_cuspVersalMvPoly_zero, pderiv_cuspVersalMvPoly_one, cuspVersalMvPoly]
      simp only [map_add, map_mul, map_ofNat, Polynomial.aeval_C, Polynomial.aeval_X,
        MvPolynomial.algebraMap_eq]
      linear_combination -3 * MvPolynomial.X 1 ^ 2 * h2inv
    rw [hev, cuspJacobianIdeal]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
    · exact Ideal.mul_mem_left _ _
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · exact Ideal.mul_mem_left _ _
        (Ideal.subset_span (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

private noncomputable def cuspJacobianToTjurina (h3 : IsUnit (3 : R)) (s t : R) :
    (MvPolynomial (Fin 2) R ⧸ cuspJacobianIdeal s t) →ₐ[R] (R[X] ⧸ cuspTjurinaIdeal s t) :=
  Ideal.Quotient.liftₐ (cuspJacobianIdeal s t)
    ((Ideal.Quotient.mkₐ R (cuspTjurinaIdeal s t)).comp (MvPolynomial.aeval ![X, (0 : R[X])]))
    (fun _ hf ↦ cuspJacobianIdeal_le_ker_tjurina h3 s t hf)

private noncomputable def cuspTjurinaToJacobian (h2 : IsUnit (2 : R)) (s t : R) :
    (R[X] ⧸ cuspTjurinaIdeal s t) →ₐ[R] (MvPolynomial (Fin 2) R ⧸ cuspJacobianIdeal s t) :=
  Ideal.Quotient.liftₐ (cuspTjurinaIdeal s t)
    ((Ideal.Quotient.mkₐ R (cuspJacobianIdeal s t)).comp (Polynomial.aeval (MvPolynomial.X 0)))
    (fun _ hf ↦ cuspTjurinaIdeal_le_ker_jacobian h2 s t hf)

private lemma cuspJacobianToTjurina_mk (h3 : IsUnit (3 : R)) (s t : R)
    (g : MvPolynomial (Fin 2) R) :
    cuspJacobianToTjurina h3 s t (Ideal.Quotient.mk (cuspJacobianIdeal s t) g) =
      Ideal.Quotient.mk (cuspTjurinaIdeal s t) (MvPolynomial.aeval ![X, (0 : R[X])] g) :=
  rfl

private lemma cuspTjurinaToJacobian_mk (h2 : IsUnit (2 : R)) (s t : R) (p : R[X]) :
    cuspTjurinaToJacobian h2 s t (Ideal.Quotient.mk (cuspTjurinaIdeal s t) p) =
      Ideal.Quotient.mk (cuspJacobianIdeal s t) (Polynomial.aeval (MvPolynomial.X 0) p) :=
  rfl

/-- When $2, 3 \in R^\times$, the Jacobian quotient $R[X_0, X_1] / J_{s, t}$ is canonically
isomorphic as an $R$-algebra to the univariate Tjurina quotient
$R[X] / \langle 3 X^2 + s,\, 2 s X + 3 t \rangle$. -/
noncomputable def cuspJacobianQuotEquivTjurina (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (s t : R) :
    (MvPolynomial (Fin 2) R ⧸ cuspJacobianIdeal s t) ≃ₐ[R] (R[X] ⧸ cuspTjurinaIdeal s t) :=
  AlgEquiv.ofAlgHom (cuspJacobianToTjurina h3 s t) (cuspTjurinaToJacobian h2 s t)
    (by
      apply Ideal.Quotient.algHom_ext R
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.id_apply,
        cuspTjurinaToJacobian_mk, Polynomial.aeval_X, cuspJacobianToTjurina_mk,
        MvPolynomial.aeval_X, Matrix.cons_val_zero])
    (by
      apply Ideal.Quotient.algHom_ext R
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [Fin.zero_eta, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.id_apply,
          cuspJacobianToTjurina_mk, MvPolynomial.aeval_X, Matrix.cons_val_zero,
          cuspTjurinaToJacobian_mk, Polynomial.aeval_X]
      · have hX1 :
            (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) ∈ cuspJacobianIdeal s t := by
          have h2inv : MvPolynomial.C (↑h2.unit⁻¹ : R) * (2 : MvPolynomial (Fin 2) R) = 1 :=
            unit_natCast_mul_eq_one MvPolynomial.C (by norm_cast)
          have hid : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) =
              MvPolynomial.C (↑h2.unit⁻¹ : R) * MvPolynomial.pderiv 1 (cuspVersalMvPoly s t) := by
            rw [pderiv_cuspVersalMvPoly_one]
            linear_combination -MvPolynomial.X 1 * h2inv
          rw [hid, cuspJacobianIdeal]
          exact Ideal.mul_mem_left _ _
            (Ideal.subset_span (Set.mem_insert_of_mem _
              (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
        have hq0 : Ideal.Quotient.mk (cuspJacobianIdeal s t) (MvPolynomial.X 1) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr hX1
        simp only [Fin.mk_one, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.id_apply]
        rw [cuspJacobianToTjurina_mk]
        simp [hq0])

@[simp, grind =]
theorem cuspJacobianQuotEquivTjurina_mk_X_zero (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (s t : R) :
    cuspJacobianQuotEquivTjurina h2 h3 s t
        (Ideal.Quotient.mk (cuspJacobianIdeal s t) (MvPolynomial.X 0)) =
      Ideal.Quotient.mk (cuspTjurinaIdeal s t) X := by
  change cuspJacobianToTjurina h3 s t
      (Ideal.Quotient.mk (cuspJacobianIdeal s t) (MvPolynomial.X 0)) = _
  rw [cuspJacobianToTjurina_mk]
  simp

@[simp, grind =]
theorem cuspJacobianQuotEquivTjurina_mk_X_one (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (s t : R) :
    cuspJacobianQuotEquivTjurina h2 h3 s t
        (Ideal.Quotient.mk (cuspJacobianIdeal s t) (MvPolynomial.X 1)) = 0 := by
  change cuspJacobianToTjurina h3 s t
      (Ideal.Quotient.mk (cuspJacobianIdeal s t) (MvPolynomial.X 1)) = 0
  rw [cuspJacobianToTjurina_mk]
  simp

@[simp, grind =]
theorem cuspJacobianQuotEquivTjurina_symm_mk (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (s t : R) (p : R[X]) :
    (cuspJacobianQuotEquivTjurina h2 h3 s t).symm (Ideal.Quotient.mk (cuspTjurinaIdeal s t) p) =
      Ideal.Quotient.mk (cuspJacobianIdeal s t) (Polynomial.aeval (MvPolynomial.X 0) p) :=
  cuspTjurinaToJacobian_mk h2 s t p

private noncomputable def polyQuotEquivAdjoinRoot (p : R[X]) :
    (R[X] ⧸ Ideal.span {p}) ≃ₐ[R] AdjoinRoot p :=
  let fwd : (R[X] ⧸ Ideal.span {p}) →ₐ[R] AdjoinRoot p :=
    Ideal.Quotient.liftₐ (Ideal.span {p}) (Polynomial.aeval (AdjoinRoot.root p)) fun q hq ↦ by
      rw [Ideal.mem_span_singleton] at hq
      obtain ⟨r, rfl⟩ := hq
      change Polynomial.aeval (AdjoinRoot.root p) (p * r) = 0
      rw [map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  have hp0 : Polynomial.eval₂ (algebraMap R (R[X] ⧸ Ideal.span {p}))
      (Ideal.Quotient.mk (Ideal.span {p}) X) p = 0 := by
    have hev : Polynomial.eval₂ (algebraMap R (R[X] ⧸ Ideal.span {p}))
        (Ideal.Quotient.mk (Ideal.span {p}) X) p = Ideal.Quotient.mk (Ideal.span {p}) p := by
      rw [← Polynomial.aeval_def, ← Ideal.Quotient.mkₐ_eq_mk R,
        Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ R (Ideal.span {p})) X p]
      simp
    rw [hev, Ideal.Quotient.mk_singleton_self]
  let bwdRing : AdjoinRoot p →+* (R[X] ⧸ Ideal.span {p}) :=
    AdjoinRoot.lift (algebraMap R _) (Ideal.Quotient.mk (Ideal.span {p}) X) hp0
  let bwd : AdjoinRoot p →ₐ[R] (R[X] ⧸ Ideal.span {p}) :=
    { bwdRing with commutes' := fun r ↦ AdjoinRoot.lift_of _ }
  AlgEquiv.ofAlgHom fwd bwd
    (by
      apply AlgHom.ext
      intro z
      obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
      change fwd (bwd (AdjoinRoot.mk p q)) = AdjoinRoot.mk p q
      have hbwd_mk : bwd (AdjoinRoot.mk p q) = Ideal.Quotient.mk (Ideal.span {p}) q := by
        change AdjoinRoot.lift (algebraMap R _) (Ideal.Quotient.mk (Ideal.span {p}) X) hp0
          (AdjoinRoot.mk p q) = _
        rw [AdjoinRoot.lift_mk hp0, ← Polynomial.aeval_def, ← Ideal.Quotient.mkₐ_eq_mk R,
          Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ R (Ideal.span {p})) X q]
        simp
      rw [hbwd_mk]
      change Polynomial.aeval (AdjoinRoot.root p) q = AdjoinRoot.mk p q
      exact AdjoinRoot.aeval_eq q)
    (by
      apply Ideal.Quotient.algHom_ext R
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.id_apply]
      have hfwd_X : fwd (Ideal.Quotient.mk (Ideal.span {p}) X) = AdjoinRoot.root p := by
        change Polynomial.aeval (AdjoinRoot.root p) X = _
        simp
      have hbwd_root : bwd (AdjoinRoot.root p) = Ideal.Quotient.mk (Ideal.span {p}) X :=
        AdjoinRoot.lift_root hp0
      rw [hfwd_X, hbwd_root])

private lemma cuspTjurinaIdeal_zero_eq (h3 : IsUnit (3 : R)) :
    cuspTjurinaIdeal (0 : R) 0 = Ideal.span {X ^ 2} := by
  apply le_antisymm
  · rw [cuspTjurinaIdeal, Ideal.span_le]
    rintro p (rfl | rfl)
    · simp only [map_zero, add_zero]
      exact Ideal.mul_mem_left _ 3 (Ideal.subset_span (Set.mem_singleton _))
    · simp
  · rw [Ideal.span_le]
    rintro p rfl
    have h3inv : C (↑h3.unit⁻¹ : R) * (3 : R[X]) = 1 :=
      unit_natCast_mul_eq_one C (by norm_cast)
    have hX2 : (X ^ 2 : R[X]) = C (↑h3.unit⁻¹ : R) * (3 * X ^ 2 + C 0) := by
      simp only [map_zero, add_zero]
      linear_combination -X ^ 2 * h3inv
    rw [hX2, cuspTjurinaIdeal]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))

/-- Over any commutative ring $R$ with $2, 3 \in R^\times$, the central Jacobian algebra
$R[X_0, X_1] / J_{0, 0}$ is $R$-algebra isomorphic to $\mathrm{AdjoinRoot}(X^2)$. -/
noncomputable def cuspJacobianQuotZeroEquivAdjoinRoot (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) :
    (MvPolynomial (Fin 2) R ⧸ cuspJacobianIdeal 0 0) ≃ₐ[R] AdjoinRoot (X ^ 2 : R[X]) :=
  (cuspJacobianQuotEquivTjurina h2 h3 0 0).trans
    ((Ideal.quotientEquivAlgOfEq R (cuspTjurinaIdeal_zero_eq h3)).trans
      (polyQuotEquivAdjoinRoot (X ^ 2 : R[X])))

@[simp, grind =]
theorem cuspJacobianQuotZeroEquivAdjoinRoot_mk_X_zero (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) :
    cuspJacobianQuotZeroEquivAdjoinRoot h2 h3
        (Ideal.Quotient.mk (cuspJacobianIdeal 0 0) (MvPolynomial.X 0)) =
      AdjoinRoot.root (X ^ 2 : R[X]) := by
  rw [cuspJacobianQuotZeroEquivAdjoinRoot, AlgEquiv.trans_apply,
    cuspJacobianQuotEquivTjurina_mk_X_zero, AlgEquiv.trans_apply]
  change polyQuotEquivAdjoinRoot (X ^ 2 : R[X])
      (Ideal.Quotient.mk (Ideal.span {X ^ 2}) X) = _
  change Polynomial.aeval (AdjoinRoot.root (X ^ 2 : R[X])) X = _
  simp

@[simp, grind =]
theorem cuspJacobianQuotZeroEquivAdjoinRoot_mk_X_one (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) :
    cuspJacobianQuotZeroEquivAdjoinRoot h2 h3
        (Ideal.Quotient.mk (cuspJacobianIdeal 0 0) (MvPolynomial.X 1)) = 0 := by
  rw [cuspJacobianQuotZeroEquivAdjoinRoot, AlgEquiv.trans_apply,
    cuspJacobianQuotEquivTjurina_mk_X_one, map_zero]

@[simp, grind =]
theorem cuspJacobianQuotZeroEquivAdjoinRoot_symm_root (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) :
    (cuspJacobianQuotZeroEquivAdjoinRoot h2 h3).symm (AdjoinRoot.root (X ^ 2 : R[X])) =
      Ideal.Quotient.mk (cuspJacobianIdeal 0 0) (MvPolynomial.X 0) := by
  apply (cuspJacobianQuotZeroEquivAdjoinRoot h2 h3).injective
  rw [AlgEquiv.apply_symm_apply, cuspJacobianQuotZeroEquivAdjoinRoot_mk_X_zero]

/-- Over any nontrivial commutative ring $R$ with $2, 3 \in R^\times$, the central $A_2$ Jacobian
algebra $R[X_0, X_1] / J_{0, 0}$ has $R$-rank $2$. -/
theorem finrank_cuspJacobianQuot_zero [Nontrivial R] (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) :
    Module.finrank R (MvPolynomial (Fin 2) R ⧸ cuspJacobianIdeal 0 0) = 2 := by
  rw [finrank_of_algEquiv_adjoinRoot (monic_X_pow 2) (cuspJacobianQuotZeroEquivAdjoinRoot h2 h3),
    natDegree_X_pow]

private noncomputable def cuspCentralNormalizationMvHom :
    MvPolynomial (Fin 2) R →ₐ[R] R[X] :=
  MvPolynomial.aeval ![X ^ 2, X ^ 3]

private lemma cuspCentralNormalizationMvHom_mem_span {f : MvPolynomial (Fin 2) R}
    (hf : f ∈ Ideal.span ({cuspVersalMvPoly (0 : R) 0} : Set (MvPolynomial (Fin 2) R))) :
    cuspCentralNormalizationMvHom f = 0 := by
  rw [Ideal.mem_span_singleton] at hf
  obtain ⟨g, rfl⟩ := hf
  have hF : cuspCentralNormalizationMvHom (cuspVersalMvPoly (0 : R) 0) = 0 := by
    simp [cuspCentralNormalizationMvHom, cuspVersalMvPoly]
    ring
  rw [map_mul, hF, zero_mul]

private noncomputable def cuspCentralNormalizationLift :
    (MvPolynomial (Fin 2) R ⧸ Ideal.span {cuspVersalMvPoly (0 : R) 0}) →ₐ[R] R[X] :=
  Ideal.Quotient.liftₐ (Ideal.span {cuspVersalMvPoly (0 : R) 0})
    (cuspCentralNormalizationMvHom (R := R))
    (fun _ hf ↦ cuspCentralNormalizationMvHom_mem_span hf)

/-- Central cusp normalization $R$-algebra homomorphism
`CuspFiberAlg 0 0 →ₐ[R] R[X]` sending `[X 0] ↦ X ^ 2` and `[X 1] ↦ X ^ 3`. -/
noncomputable def cuspCentralNormalizationHom : CuspFiberAlg (0 : R) 0 →ₐ[R] R[X] :=
  cuspCentralNormalizationLift.comp (cuspFiberAlgEquivQuot 0 0).toAlgHom

@[simp, grind =]
theorem cuspCentralNormalizationHom_mk_X_zero :
    cuspCentralNormalizationHom (cuspFiberMk (0 : R) 0 (MvPolynomial.X 0)) = X ^ 2 := by
  change cuspCentralNormalizationLift
      (cuspFiberAlgEquivQuot 0 0 (cuspFiberMk 0 0 (MvPolynomial.X 0))) = X ^ 2
  rw [cuspFiberAlgEquivQuot_mk]
  change cuspCentralNormalizationMvHom (R := R) (MvPolynomial.X 0) = X ^ 2
  simp [cuspCentralNormalizationMvHom]

@[simp, grind =]
theorem cuspCentralNormalizationHom_mk_X_one :
    cuspCentralNormalizationHom (cuspFiberMk (0 : R) 0 (MvPolynomial.X 1)) = X ^ 3 := by
  change cuspCentralNormalizationLift
      (cuspFiberAlgEquivQuot 0 0 (cuspFiberMk 0 0 (MvPolynomial.X 1))) = X ^ 3
  rw [cuspFiberAlgEquivQuot_mk]
  change cuspCentralNormalizationMvHom (R := R) (MvPolynomial.X 1) = X ^ 3
  simp [cuspCentralNormalizationMvHom]

private lemma cuspCentralNormalizationHom_branch (p : R[X]) :
    cuspCentralNormalizationHom (cuspBranchAlgHom 0 0 p) = p.comp (X ^ 2) := by
  have heq : cuspCentralNormalizationHom.comp (cuspBranchAlgHom (0 : R) 0) =
      Polynomial.aeval (X ^ 2 : R[X]) := by
    apply Polynomial.algHom_ext
    simp
  have happ := AlgHom.congr_fun heq p
  simpa [Polynomial.aeval_def, Polynomial.comp] using happ

private lemma coeff_comp_X_sq (p : R[X]) (m : ℕ) :
    (p.comp (X ^ 2)).coeff m = if m % 2 = 0 then p.coeff (m / 2) else 0 := by
  induction p using Polynomial.induction_on' generalizing m with
  | add f g hf hg =>
    simp only [Polynomial.add_comp, coeff_add, hf, hg]
    split_ifs <;> simp
  | monomial n r =>
    simp only [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp, ← pow_mul,
      coeff_C_mul_X_pow]
    by_cases hm : m % 2 = 0
    · simp only [hm, ↓reduceIte]
      by_cases hmn : m = 2 * n
      · simp [hmn]
      · simp [hmn, show m / 2 ≠ n by omega]
    · simp [hm, show m ≠ 2 * n by omega]

private lemma coeff_comp_X_sq_add_mul_X_cube_even (p q : R[X]) (k : ℕ) :
    (p.comp (X ^ 2) + q.comp (X ^ 2) * X ^ 3).coeff (2 * k) = p.coeff k := by
  rw [coeff_add, coeff_comp_X_sq, mul_comm (q.comp (X ^ 2)) (X ^ 3), coeff_X_pow_mul']
  simp only [show (2 * k) % 2 = 0 by omega, ↓reduceIte,
    Nat.mul_div_right _ (by norm_num : 0 < 2)]
  by_cases hk : 3 ≤ 2 * k
  · simp [hk, coeff_comp_X_sq, show (2 * k - 3) % 2 ≠ 0 by omega]
  · simp [hk]

private lemma coeff_comp_X_sq_add_mul_X_cube_odd (p q : R[X]) (k : ℕ) :
    (p.comp (X ^ 2) + q.comp (X ^ 2) * X ^ 3).coeff (2 * k + 3) = q.coeff k := by
  rw [coeff_add, coeff_comp_X_sq, mul_comm (q.comp (X ^ 2)) (X ^ 3), coeff_X_pow_mul']
  have hmod : (2 * k + 3) % 2 ≠ 0 := by omega
  have hle : 3 ≤ 2 * k + 3 := by omega
  have hmod2 : (2 * k + 3 - 3) % 2 = 0 := by omega
  simp only [hmod, ↓reduceIte, zero_add, hle, coeff_comp_X_sq, hmod2]
  rw [show (2 * k + 3 - 3) / 2 = k by omega]

private lemma coeff_comp_X_sq_add_mul_X_cube_one (p q : R[X]) :
    (p.comp (X ^ 2) + q.comp (X ^ 2) * X ^ 3).coeff 1 = 0 := by
  rw [coeff_add, coeff_comp_X_sq, mul_comm (q.comp (X ^ 2)) (X ^ 3), coeff_X_pow_mul']
  simp

private lemma cuspCentralNormalization_decomp [Nontrivial R] (z : CuspFiberAlg (0 : R) 0) :
    ∃ p q : R[X],
      z = cuspBranchAlgHom 0 0 p + cuspBranchAlgHom 0 0 q * cuspFiberMk 0 0 (MvPolynomial.X 1) := by
  refine ⟨(cuspFiberBasis (0 : R) 0).repr z 0, (cuspFiberBasis (0 : R) 0).repr z 1, ?_⟩
  have hsum := ((cuspFiberBasis (0 : R) 0).sum_repr z).symm
  rw [Fin.sum_univ_two] at hsum
  simp only [cuspFiberBasis_apply, Fin.val_zero, pow_zero, Fin.val_one, pow_one,
    Algebra.smul_def, mul_one] at hsum
  exact hsum

/-- Over any commutative ring $R$, `cuspCentralNormalizationHom` is injective. -/
theorem cuspCentralNormalizationHom_injective :
    Function.Injective (cuspCentralNormalizationHom (R := R)) := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · have : Subsingleton (CuspFiberAlg (0 : R) 0) :=
      (cuspFiberAlgEquivQuot (0 : R) 0).toEquiv.subsingleton_congr.mpr inferInstance
    exact Function.injective_of_subsingleton _
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨p, q, rfl⟩ := cuspCentralNormalization_decomp z
    have hnorm : p.comp (X ^ 2) + q.comp (X ^ 2) * X ^ 3 = 0 := by
      simpa [cuspCentralNormalizationHom_branch] using hz
    have hp : p = 0 := by
      ext k
      have hk := congrArg (fun f : R[X] ↦ f.coeff (2 * k)) hnorm
      rw [coeff_comp_X_sq_add_mul_X_cube_even, coeff_zero] at hk
      exact hk
    have hq : q = 0 := by
      ext k
      have hk := congrArg (fun f : R[X] ↦ f.coeff (2 * k + 3)) hnorm
      rw [coeff_comp_X_sq_add_mul_X_cube_odd, coeff_zero] at hk
      exact hk
    simp [hp, hq]

/-- Over any nontrivial commutative ring $R$, $X$ does not lie in the range of
`cuspCentralNormalizationHom`, so the central normalization map is not surjective. -/
theorem X_notMem_range_cuspCentralNormalizationHom [Nontrivial R] :
    (X : R[X]) ∉ AlgHom.range (cuspCentralNormalizationHom (R := R)) := by
  rintro ⟨z, hz⟩
  obtain ⟨p, q, rfl⟩ := cuspCentralNormalization_decomp z
  have hnorm : p.comp (X ^ 2) + q.comp (X ^ 2) * X ^ 3 = X := by
    simpa [cuspCentralNormalizationHom_branch] using hz
  have h1 := congrArg (fun f : R[X] ↦ f.coeff 1) hnorm
  rw [coeff_comp_X_sq_add_mul_X_cube_one, coeff_X_one] at h1
  exact zero_ne_one h1

private lemma cuspTjurinaIdeal_nodal_eq (h2 : IsUnit (2 : R)) {s t : R}
    (hs : IsUnit s) (hΔ : 4 * s ^ 3 + 27 * t ^ 2 = 0) :
    cuspTjurinaIdeal s t = Ideal.span {X - C (-(3 * t) * Ring.inverse (2 * s))} := by
  let x₀ : R := -(3 * t) * Ring.inverse (2 * s)
  have h2s : IsUnit (2 * s) := h2.mul hs
  have hlin : 2 * s * x₀ + 3 * t = 0 := by
    have hc : 2 * s * Ring.inverse (2 * s) = 1 := Ring.mul_inverse_cancel _ h2s
    dsimp only [x₀]
    linear_combination -(3 * t) * hc
  have hdx : 3 * x₀ ^ 2 + s = 0 := by
    have h4s2 : IsUnit (4 * s ^ 2) := by
      simpa only [show (4 : R) = 2 ^ 2 by norm_num, ← mul_pow] using h2s.pow 2
    exact h4s2.mul_right_eq_zero.mp (by linear_combination hΔ + 3 * (2 * s * x₀ - 3 * t) * hlin)
  apply le_antisymm
  · rw [cuspTjurinaIdeal, Ideal.span_le]
    rintro p (rfl | rfl)
    · have hid : 3 * X ^ 2 + C s = 3 * (X + C x₀) * (X - C x₀) := by
        calc 3 * X ^ 2 + C s
            = 3 * X ^ 2 + C s - C (3 * x₀ ^ 2 + s) := by rw [hdx, map_zero, sub_zero]
          _ = 3 * (X + C x₀) * (X - C x₀) := by
            simp only [map_add, map_mul, map_pow, map_ofNat]; ring
      rw [hid]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    · have hid : C (2 * s) * X + C (3 * t) = C (2 * s) * (X - C x₀) := by
        calc C (2 * s) * X + C (3 * t)
            = C (2 * s) * X + C (3 * t) - C (2 * s * x₀ + 3 * t) := by rw [hlin, map_zero, sub_zero]
          _ = C (2 * s) * (X - C x₀) := by simp only [map_add, map_mul, map_ofNat]; ring
      rw [hid]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  · rw [Ideal.span_le]; rintro p rfl
    have hid : X - C x₀ = C (Ring.inverse (2 * s)) * (C (2 * s) * X + C (3 * t)) := by
      have hCinv : C (Ring.inverse (2 * s)) * C (2 * s) = 1 := by
        rw [← map_mul, Ring.inverse_mul_cancel _ h2s, map_one]
      have hCx₀ : C x₀ = -C (Ring.inverse (2 * s)) * C (3 * t) := by
        dsimp only [x₀]; simp only [map_mul, map_neg]; ring
      rw [hCx₀]; linear_combination -X * hCinv
    rw [hid, cuspTjurinaIdeal]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- Along the nodal $A_1$ stratum ($4 s^3 + 27 t^2 = 0$ with $s \in R^\times$) and $2, 3 \in
R^\times$, evaluation at $x_0 = -(3 t)(2 s)^{-1}$ and $y_0 = 0$ gives an $R$-algebra isomorphism
$R[X_0, X_1] / J_{s, t} \simeq_R R$. -/
noncomputable def cuspJacobianQuotNodalEquiv (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    {s t : R} (hs : IsUnit s) (hΔ : 4 * s ^ 3 + 27 * t ^ 2 = 0) :
    (MvPolynomial (Fin 2) R ⧸ cuspJacobianIdeal s t) ≃ₐ[R] R :=
  (cuspJacobianQuotEquivTjurina h2 h3 s t).trans
    ((Ideal.quotientEquivAlgOfEq R (cuspTjurinaIdeal_nodal_eq h2 hs hΔ)).trans
      (Polynomial.quotientSpanXSubCAlgEquiv (-(3 * t) * Ring.inverse (2 * s))))

@[simp, grind =]
theorem cuspJacobianQuotNodalEquiv_mk_X_zero (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    {s t : R} (hs : IsUnit s) (hΔ : 4 * s ^ 3 + 27 * t ^ 2 = 0) :
    cuspJacobianQuotNodalEquiv h2 h3 hs hΔ
        (Ideal.Quotient.mk (cuspJacobianIdeal s t) (MvPolynomial.X 0)) =
      -(3 * t) * Ring.inverse (2 * s) := by
  rw [cuspJacobianQuotNodalEquiv, AlgEquiv.trans_apply,
    cuspJacobianQuotEquivTjurina_mk_X_zero, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk]
  simp

@[simp, grind =]
theorem cuspJacobianQuotNodalEquiv_mk_X_one (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    {s t : R} (hs : IsUnit s) (hΔ : 4 * s ^ 3 + 27 * t ^ 2 = 0) :
    cuspJacobianQuotNodalEquiv h2 h3 hs hΔ
        (Ideal.Quotient.mk (cuspJacobianIdeal s t) (MvPolynomial.X 1)) = 0 := by
  rw [cuspJacobianQuotNodalEquiv, AlgEquiv.trans_apply,
    cuspJacobianQuotEquivTjurina_mk_X_one, map_zero]

/-- Over any nontrivial commutative ring $R$ with $2, 3 \in R^\times$, the nodal $A_1$ Jacobian
algebra ($4 s^3 + 27 t^2 = 0$, $s \in R^\times$) has $R$-rank $1$. -/
theorem finrank_cuspJacobianQuot_nodal [Nontrivial R] (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    {s t : R} (hs : IsUnit s) (hΔ : 4 * s ^ 3 + 27 * t ^ 2 = 0) :
    Module.finrank R (MvPolynomial (Fin 2) R ⧸ cuspJacobianIdeal s t) = 1 := by
  rw [(cuspJacobianQuotNodalEquiv h2 h3 hs hΔ).toLinearEquiv.finrank_eq, Module.finrank_self]

/-- Over any commutative ring $R$ with $2 \in R^\times$, if $4 s^3 + 27 t^2$ is a unit then
`cuspJacobianIdeal s t = ⊤`. -/
theorem cuspJacobianIdeal_eq_top_of_isUnit (h2 : IsUnit (2 : R)) {s t : R}
    (hΔ : IsUnit (4 * s ^ 3 + 27 * t ^ 2)) :
    cuspJacobianIdeal s t = ⊤ := by
  have h2inv : MvPolynomial.C (↑h2.unit⁻¹ : R) * (2 : MvPolynomial (Fin 2) R) = 1 :=
    unit_natCast_mul_eq_one MvPolynomial.C (by norm_cast)
  have hX1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) ∈ cuspJacobianIdeal s t := by
    have hid : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) =
        MvPolynomial.C (↑h2.unit⁻¹ : R) * MvPolynomial.pderiv 1 (cuspVersalMvPoly s t) := by
      rw [pderiv_cuspVersalMvPoly_one]
      linear_combination -MvPolynomial.X 1 * h2inv
    rw [hid, cuspJacobianIdeal]
    exact Ideal.mul_mem_left _ _
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have hcub : MvPolynomial.X (0 : Fin 2) ^ 3 + MvPolynomial.C s * MvPolynomial.X 0 +
      MvPolynomial.C t ∈ cuspJacobianIdeal s t := by
    have hid : MvPolynomial.X (0 : Fin 2) ^ 3 + MvPolynomial.C s * MvPolynomial.X 0 +
        MvPolynomial.C t = MvPolynomial.X 1 * MvPolynomial.X 1 - cuspVersalMvPoly s t := by
      rw [cuspVersalMvPoly]
      ring
    rw [hid]
    exact Submodule.sub_mem _ (Ideal.mul_mem_left _ _ hX1)
      (by rw [cuspJacobianIdeal]; exact Ideal.subset_span (Set.mem_insert _ _))
  have hquad : (3 : MvPolynomial (Fin 2) R) * MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.C s ∈
      cuspJacobianIdeal s t := by
    have hid : (3 : MvPolynomial (Fin 2) R) * MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.C s =
        -MvPolynomial.pderiv 0 (cuspVersalMvPoly s t) := by
      rw [pderiv_cuspVersalMvPoly_zero]
      ring
    rw [hid, cuspJacobianIdeal]
    exact Submodule.neg_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hlin : (2 : MvPolynomial (Fin 2) R) * MvPolynomial.C s * MvPolynomial.X (0 : Fin 2) +
      3 * MvPolynomial.C t ∈ cuspJacobianIdeal s t := by
    have hid : (2 : MvPolynomial (Fin 2) R) * MvPolynomial.C s * MvPolynomial.X (0 : Fin 2) +
        3 * MvPolynomial.C t =
        3 * (MvPolynomial.X (0 : Fin 2) ^ 3 + MvPolynomial.C s * MvPolynomial.X 0 +
          MvPolynomial.C t) -
          MvPolynomial.X 0 * (3 * MvPolynomial.X 0 ^ 2 + MvPolynomial.C s) := by ring
    rw [hid]
    exact Submodule.sub_mem _ (Ideal.mul_mem_left _ _ hcub) (Ideal.mul_mem_left _ _ hquad)
  have hdisc : MvPolynomial.C (4 * s ^ 3 + 27 * t ^ 2 : R) ∈ cuspJacobianIdeal s t := by
    have hid : MvPolynomial.C (4 * s ^ 3 + 27 * t ^ 2 : R) =
        4 * MvPolynomial.C s ^ 2 * (3 * MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.C s) -
          3 * (2 * MvPolynomial.C s * MvPolynomial.X 0 - 3 * MvPolynomial.C t) *
            (2 * MvPolynomial.C s * MvPolynomial.X 0 + 3 * MvPolynomial.C t) := by
      simp only [map_add, map_mul, map_pow, map_ofNat]
      ring
    rw [hid]
    exact Submodule.sub_mem _ (Ideal.mul_mem_left _ _ hquad) (Ideal.mul_mem_left _ _ hlin)
  have hinv : (↑hΔ.unit⁻¹ : R) * (4 * s ^ 3 + 27 * t ^ 2) = 1 := by
    simpa only [hΔ.unit_spec] using Units.inv_mul hΔ.unit
  rw [Ideal.eq_top_iff_one, ← map_one (MvPolynomial.C (σ := Fin 2) (R := R)), ← hinv, map_mul]
  exact Ideal.mul_mem_left _ _ hdisc

/-- Over any commutative ring $R$ with $2, 3 \in R^\times$, `cuspJacobianIdeal s t = ⊤` if and
only if $4 s^3 + 27 t^2$ is a unit in $R$. -/
theorem cuspJacobianIdeal_eq_top_iff_isUnit (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (s t : R) :
    cuspJacobianIdeal s t = ⊤ ↔ IsUnit (4 * s ^ 3 + 27 * t ^ 2) := by
  refine ⟨fun htop ↦ ?_, cuspJacobianIdeal_eq_top_of_isUnit h2⟩
  by_contra hnu
  have hsp : Ideal.span ({4 * s ^ 3 + 27 * t ^ 2} : Set R) ≠ ⊤ := by
    rwa [ne_eq, Ideal.span_singleton_eq_top]
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hsp
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  let π : R →+* R ⧸ m := Ideal.Quotient.mk m
  have hπΔ : 4 * (π s) ^ 3 + 27 * (π t) ^ 2 = 0 := by
    have h0 : π (4 * s ^ 3 + 27 * t ^ 2) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span rfl))
    simpa [π, map_add, map_mul, map_pow, map_ofNat] using h0
  obtain ⟨x, y, hsing⟩ :=
    (exists_isCuspSingularPoint_iff (h2.map π).ne_zero (h3.map π).ne_zero (π s) (π t)).mpr hπΔ
  have hker : cuspJacobianIdeal s t ≤ RingHom.ker (MvPolynomial.eval₂Hom π ![x, y]) := by
    rw [cuspJacobianIdeal, Ideal.span_le]
    rintro g (rfl | rfl | rfl)
    · change MvPolynomial.eval₂Hom π ![x, y] (cuspVersalMvPoly s t) = 0
      simpa [cuspVersalMvPoly, cuspVersalEval] using hsing.1
    · change MvPolynomial.eval₂Hom π ![x, y] (MvPolynomial.pderiv 0 (cuspVersalMvPoly s t)) = 0
      rw [pderiv_cuspVersalMvPoly_zero]; simpa using hsing.2.1
    · change MvPolynomial.eval₂Hom π ![x, y] (MvPolynomial.pderiv 1 (cuspVersalMvPoly s t)) = 0
      rw [pderiv_cuspVersalMvPoly_one]; simpa using hsing.2.2
  have h1zero := hker (x := 1) (by rw [htop]; exact Submodule.mem_top)
  rw [RingHom.mem_ker, map_one] at h1zero; exact one_ne_zero h1zero

/-- Over any commutative ring $R$ with $2, 3 \in R^\times$, $R[X_0, X_1] / J_{s, t}$ is a
subsingleton if and only if $4 s^3 + 27 t^2$ is a unit in $R$. -/
theorem subsingleton_cuspJacobianQuot_iff_isUnit (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (s t : R) :
    Subsingleton (MvPolynomial (Fin 2) R ⧸ cuspJacobianIdeal s t) ↔
      IsUnit (4 * s ^ 3 + 27 * t ^ 2) :=
  Ideal.Quotient.subsingleton_iff.trans (cuspJacobianIdeal_eq_top_iff_isUnit h2 h3 s t)

private noncomputable def cuspUniversalFwdHom :
    MvPolynomial (Fin 2) (MvPolynomial (Fin 2) R) →+* MvPolynomial (Fin 3) R :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.eval₂Hom MvPolynomial.C
      ![MvPolynomial.X 0, MvPolynomial.X 2 ^ 2 - MvPolynomial.X 1 ^ 3 -
        MvPolynomial.X 0 * MvPolynomial.X 1])
    ![MvPolynomial.X 1, MvPolynomial.X 2]

private lemma cuspUniversalFwdHom_mem_span
    {f : MvPolynomial (Fin 2) (MvPolynomial (Fin 2) R)}
    (hf : f ∈ Ideal.span
      {cuspVersalMvPoly (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) (MvPolynomial.X 1)}) :
    cuspUniversalFwdHom (R := R) f = 0 := by
  rw [Ideal.mem_span_singleton] at hf; obtain ⟨g, rfl⟩ := hf
  have h0 : cuspUniversalFwdHom (R := R)
      (cuspVersalMvPoly (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) (MvPolynomial.X 1)) = 0 := by
    rw [cuspVersalMvPoly]
    simp only [cuspUniversalFwdHom, map_sub, map_pow, map_mul, MvPolynomial.eval₂Hom_X',
      MvPolynomial.eval₂Hom_C, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self]
  rw [map_mul, h0, zero_mul]

private noncomputable def cuspUniversalQuotEquiv :
    (MvPolynomial (Fin 2) (MvPolynomial (Fin 2) R) ⧸
      Ideal.span
        {cuspVersalMvPoly (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) (MvPolynomial.X 1)}) ≃ₐ[R]
      MvPolynomial (Fin 3) R :=
  let IUniv : Ideal (MvPolynomial (Fin 2) (MvPolynomial (Fin 2) R)) :=
    Ideal.span {cuspVersalMvPoly (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) (MvPolynomial.X 1)}
  let qUniv := Ideal.Quotient.mk IUniv
  let fwdRing := Ideal.Quotient.lift IUniv (cuspUniversalFwdHom (R := R))
    (fun _ hf ↦ cuspUniversalFwdHom_mem_span hf)
  let bwdRing : MvPolynomial (Fin 3) R →+*
      (MvPolynomial (Fin 2) (MvPolynomial (Fin 2) R) ⧸ IUniv) :=
    MvPolynomial.eval₂Hom (qUniv.comp (MvPolynomial.C.comp MvPolynomial.C))
      ![qUniv (MvPolynomial.C (MvPolynomial.X 0)), qUniv (MvPolynomial.X 0),
        qUniv (MvPolynomial.X 1)]
  have hleft : bwdRing.comp fwdRing = RingHom.id _ :=
    Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext
      (fun p ↦ by
        change ((bwdRing.comp fwdRing).comp qUniv).comp MvPolynomial.C p =
          qUniv.comp MvPolynomial.C p
        refine DFunLike.congr_fun (MvPolynomial.ringHom_ext
          (fun r ↦ by simp [fwdRing, cuspUniversalFwdHom, bwdRing, qUniv]) fun i ↦ ?_) p
        fin_cases i
        · simp [fwdRing, cuspUniversalFwdHom, bwdRing, qUniv]
        · simp only [Fin.mk_one, Fin.isValue, RingHom.comp_apply, qUniv, fwdRing,
            Ideal.Quotient.lift_mk, cuspUniversalFwdHom, MvPolynomial.eval₂Hom_C,
            MvPolynomial.eval₂Hom_X', Matrix.cons_val_two, Matrix.cons_val_one,
            Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons, map_sub, map_pow, map_mul,
            bwdRing]
          rw [← map_pow, ← map_pow, ← map_mul, ← map_sub, ← map_sub]; symm; rw [Ideal.Quotient.eq]
          have hid : MvPolynomial.C (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) -
              (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 -
                MvPolynomial.C (MvPolynomial.X 0) * MvPolynomial.X 0) =
              -cuspVersalMvPoly (MvPolynomial.X 0 : MvPolynomial (Fin 2) R)
                (MvPolynomial.X 1) := by rw [cuspVersalMvPoly]; ring
          rw [hid]; exact Submodule.neg_mem _ (Ideal.subset_span rfl))
      fun j ↦ by fin_cases j <;> simp [fwdRing, cuspUniversalFwdHom, bwdRing, qUniv])
  have hright : fwdRing.comp bwdRing = RingHom.id _ :=
    MvPolynomial.ringHom_ext (fun r ↦ by simp [fwdRing, cuspUniversalFwdHom, bwdRing, qUniv])
      fun i ↦ by fin_cases i <;> simp [fwdRing, cuspUniversalFwdHom, bwdRing, qUniv]
  AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom fwdRing bwdRing hright hleft) fun r ↦ by
    change fwdRing (qUniv (MvPolynomial.C (MvPolynomial.C r))) = MvPolynomial.C r
    simp [fwdRing, cuspUniversalFwdHom, qUniv]

/-- Universal total-space $R$-algebra isomorphism
`CuspFiberAlg (X 0) (X 1) ≃ₐ[R] MvPolynomial (Fin 3) R` over $B_R = R[S_0, S_1]$, eliminating
$S_1 = X_1^2 - X_0^3 - S_0 X_0$. -/
noncomputable def cuspUniversalAlgEquiv :
    CuspFiberAlg (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) (MvPolynomial.X 1) ≃ₐ[R]
      MvPolynomial (Fin 3) R :=
  ((cuspFiberAlgEquivQuot (MvPolynomial.X 0 : MvPolynomial (Fin 2) R)
    (MvPolynomial.X 1)).restrictScalars R).trans cuspUniversalQuotEquiv

/-- `cuspUniversalAlgEquiv` sends the base variable `S_0` to `X 0`. -/
@[grind =]
theorem cuspUniversalAlgEquiv_mk_C_X_zero :
    cuspUniversalAlgEquiv (R := R)
        (cuspFiberMk (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.C (MvPolynomial.X 0))) =
      MvPolynomial.X 0 := by
  rw [cuspUniversalAlgEquiv, AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply,
    cuspFiberAlgEquivQuot_mk]
  change cuspUniversalFwdHom (R := R) (MvPolynomial.C (MvPolynomial.X 0)) = MvPolynomial.X 0
  simp [cuspUniversalFwdHom]

/-- `cuspUniversalAlgEquiv` eliminates `S_1` to `X 2 ^ 2 - X 1 ^ 3 - X 0 * X 1`. -/
@[grind =]
theorem cuspUniversalAlgEquiv_mk_C_X_one :
    cuspUniversalAlgEquiv (R := R)
        (cuspFiberMk (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.C (MvPolynomial.X 1))) =
      MvPolynomial.X 2 ^ 2 - MvPolynomial.X 1 ^ 3 - MvPolynomial.X 0 * MvPolynomial.X 1 := by
  rw [cuspUniversalAlgEquiv, AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply,
    cuspFiberAlgEquivQuot_mk]
  change cuspUniversalFwdHom (R := R) (MvPolynomial.C (MvPolynomial.X 1)) = _
  simp [cuspUniversalFwdHom]

/-- `cuspUniversalAlgEquiv` sends the fiber variable `X i` to `X i.succ`. -/
@[simp, grind =]
theorem cuspUniversalAlgEquiv_mk_X (i : Fin 2) :
    cuspUniversalAlgEquiv (R := R)
        (cuspFiberMk (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X i)) =
      MvPolynomial.X i.succ := by
  rw [cuspUniversalAlgEquiv, AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply,
    cuspFiberAlgEquivQuot_mk]
  change cuspUniversalFwdHom (R := R) (MvPolynomial.X i) = MvPolynomial.X i.succ
  fin_cases i <;> simp [cuspUniversalFwdHom]

/-- The inverse of `cuspUniversalAlgEquiv` sends `X 0` to the base variable `S_0`. -/
@[simp, grind =]
theorem cuspUniversalAlgEquiv_symm_X_zero :
    (cuspUniversalAlgEquiv (R := R)).symm (MvPolynomial.X 0) =
      cuspFiberMk (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.C (MvPolynomial.X 0)) := by
  apply (cuspUniversalAlgEquiv (R := R)).injective
  rw [AlgEquiv.apply_symm_apply, cuspUniversalAlgEquiv_mk_C_X_zero]

/-- The inverse of `cuspUniversalAlgEquiv` sends `X i.succ` to the fiber variable `X i`. -/
@[simp, grind =]
theorem cuspUniversalAlgEquiv_symm_X_succ (i : Fin 2) :
    (cuspUniversalAlgEquiv (R := R)).symm (MvPolynomial.X i.succ) =
      cuspFiberMk (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X i) := by
  apply (cuspUniversalAlgEquiv (R := R)).injective
  rw [AlgEquiv.apply_symm_apply, cuspUniversalAlgEquiv_mk_X]

end TjurinaStratification

section FieldSmoothnessTFAE

variable {K : Type*} [Field K]

/-- Four-way smoothness equivalence for versal cusp fibers over a field $K$ with $2 \neq 0$ and
$3 \neq 0$: `(cuspWeierstrass s t).IsElliptic`, `Subsingleton (K[X_0, X_1] / J_{s, t})`, absence
of $K$-rational Jacobian singular points, and $4 s^3 + 27 t^2 \neq 0$ are equivalent. -/
theorem cuspVersal_smooth_tfae (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (s t : K) :
    List.TFAE [(cuspWeierstrass s t).IsElliptic,
      Subsingleton (MvPolynomial (Fin 2) K ⧸ cuspJacobianIdeal s t),
      ∀ x y : K, ¬ IsCuspSingularPoint x y s t,
      4 * s ^ 3 + 27 * t ^ 2 ≠ 0] := by
  tfae_have 1 ↔ 4 := by
    rw [isElliptic_cuspWeierstrass_iff]
    exact ⟨fun ⟨_, hΔ⟩ ↦ hΔ.ne_zero, fun hne ↦ ⟨h2.isUnit, hne.isUnit⟩⟩
  tfae_have 2 ↔ 4 :=
    (subsingleton_cuspJacobianQuot_iff_isUnit h2.isUnit h3.isUnit s t).trans isUnit_iff_ne_zero
  tfae_have 3 ↔ 4 := by
    simpa only [not_exists] using (exists_isCuspSingularPoint_iff h2 h3 s t).not
  tfae_finish

end FieldSmoothnessTFAE

section StratumExamples

example : (cuspWeierstrass (1 : ℚ) 0).IsElliptic ∧
    Subsingleton (MvPolynomial (Fin 2) ℚ ⧸ cuspJacobianIdeal (1 : ℚ) 0) :=
  ⟨(isElliptic_cuspWeierstrass_iff (1 : ℚ) 0).mpr ⟨by norm_num, by norm_num⟩,
    (subsingleton_cuspJacobianQuot_iff_isUnit (by norm_num) (by norm_num) (1 : ℚ) 0).mpr
      (by norm_num)⟩

example : IsCuspSingularPoint (1 : ℚ) 0 (-3) 2 ∧
    Module.finrank ℚ (MvPolynomial (Fin 2) ℚ ⧸ cuspJacobianIdeal (-3 : ℚ) 2) = 1 :=
  ⟨(isCuspSingularPoint_iff_of_isUnit (by norm_num) (by norm_num)
      (by norm_num : IsUnit (-3 : ℚ))).mpr ⟨rfl, by norm_num, by norm_num⟩,
    finrank_cuspJacobianQuot_nodal (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

example : IsCuspSingularPoint (0 : ℚ) 0 0 0 ∧
    Module.finrank ℚ (MvPolynomial (Fin 2) ℚ ⧸ cuspJacobianIdeal (0 : ℚ) 0) = 2 :=
  ⟨(isCuspSingularPoint_zero_iff (by norm_num) (by norm_num) (0 : ℚ) 0).mpr ⟨rfl, rfl⟩,
    finrank_cuspJacobianQuot_zero (by norm_num) (by norm_num)⟩

end StratumExamples

end PaperLib.AlgebraicGeometry.Deformation
