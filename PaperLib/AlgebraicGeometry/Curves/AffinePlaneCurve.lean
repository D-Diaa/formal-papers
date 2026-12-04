/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AbsoluteIrreducibility
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.Basic
public import PaperLib.FieldTheory.FunctionField.Gonality

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneIntersection
import Mathlib.FieldTheory.Minpoly.Field
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.FieldTheory.FunctionField.PlaneCurve.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Inv

/-!
# Affine Plane Curves, Homogenization, Places at Infinity, and Hyperbolicity

This module develops reusable algebraic and function-field foundations for affine algebraic
hypersurfaces and plane curves over arbitrary fields, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Affine zero sets, vector translations, and Bézout bounds**: evaluation zero loci
   `PaperLib.MvPolynomial.affineZeroSet` over any extension `L / R`, the coordinate-shift
   automorphism `PaperLib.MvPolynomial.translatePoly` (`X i ↦ X i - C (v i)`) preserving total
   degree, irreducibility, and absolute irreducibility while translating the zero locus by `+v`,
   and finiteness plus the `d₁ * d₂` Bézout intersection bound for non-dividing / non-associated
   irreducible bivariate polynomials.
2. **Explicit chart homogenization**: canonical degree-`N` and top-degree homogenizations
   `PaperLib.MvPolynomial.finHomogenize` and `PaperLib.MvPolynomial.topHomogenize` into `ℙⁿ`,
   recovering the original polynomial under `TauCeti.dehomogenize`, isolating the leading
   homogeneous form along the hyperplane at infinity under `TauCeti.restrictCoordZero`, avoiding
   divisibility by `X_last` for nonzero inputs, and preserving/reflecting
   `MvPolynomial.IsAbsolutelyIrreducible`.
3. **Geometric function field, genus, gonality, places at infinity, hyperbolicity, and
   `{0, ∞}`-morphisms**: canonical construction of `Ω(C)` (`Ω := AlgebraicClosure K`) for any
   absolutely irreducible `f ∈ K[X₀, X₁]`, finiteness and nonemptiness of its places at infinity
   `placesAtInfinity`, the Siegel hyperbolicity characterization `2g - 2 + d_∞ > 0` iff not
   exceptional (`g = 0 ∧ d_∞ ≤ 2`), gonality and `d_∞ ≤ 2d` obstructions to degree-`≤ d`
   non-constant `{0, ∞}`-valued morphisms, and explicit parabola results.

## Main definitions

* `PaperLib.MvPolynomial.affineZeroSet`: evaluation zero locus `{x : σ → L | aeval x f = 0}`.
* `PaperLib.MvPolynomial.translatePoly`: coordinate-shift `R`-algebra automorphism `Xᵢ ↦ Xᵢ - vᵢ`.
* `PaperLib.MvPolynomial.finHomogenize`, `PaperLib.MvPolynomial.topHomogenize`: degree-`N` and
  top-degree chart homogenizations into `n + 1` variables.
* `PaperLib.MvPolynomial.IsAbsolutelyIrreducible.coordRing`,
  `PaperLib.MvPolynomial.IsAbsolutelyIrreducible.functionField`,
  `PaperLib.MvPolynomial.IsAbsolutelyIrreducible.coord`,
  `PaperLib.MvPolynomial.IsAbsolutelyIrreducible.evalCoordHom`: geometric coordinate ring,
  function field `Ω(C)`, and affine coordinate functions `x₀, x₁`.
* `PaperLib.MvPolynomial.IsAbsolutelyIrreducible.geometricGenus`,
  `PaperLib.MvPolynomial.IsAbsolutelyIrreducible.geometricGonality`,
  `PaperLib.MvPolynomial.IsAbsolutelyIrreducible.placesAtInfinity`,
  `PaperLib.MvPolynomial.IsAbsolutelyIrreducible.numPlacesAtInfinity`: geometric genus, geometric
  gonality, places at infinity `C_∞`, and `d_∞ = |C_∞|`.
* `PaperLib.MvPolynomial.IsAbsolutelyIrreducible.IsHyperbolic`,
  `PaperLib.MvPolynomial.IsExceptionalPlaneCurve`,
  `PaperLib.MvPolynomial.IsAbsolutelyIrreducible.HasZeroInftyMapOfDegreeAtMost`: Siegel
  hyperbolicity, exceptional genus-zero curves with `≤ 2` places at infinity, and bounded-degree
  `{0, ∞}`-morphisms.

## Main results

* `PaperLib.MvPolynomial.affineZeroSet_translatePoly`,
  `PaperLib.MvPolynomial.totalDegree_translatePoly`,
  `PaperLib.MvPolynomial.irreducible_translatePoly_iff`,
  `PaperLib.MvPolynomial.isAbsolutelyIrreducible_translatePoly_iff`: translation covariance and
  invariance of degree, irreducibility, and absolute irreducibility.
* `PaperLib.MvPolynomial.finite_inter_affineZeroSet_of_irreducible_of_not_dvd`,
  `PaperLib.MvPolynomial.natCard_inter_affineZeroSet_le_of_irreducible_of_not_dvd`,
  `PaperLib.MvPolynomial.finite_inter_affineZeroSet_of_irreducible`,
  `PaperLib.MvPolynomial.natCard_inter_affineZeroSet_le_of_irreducible`: affine Bézout finiteness
  and `deg f * deg g` intersection bounds.
* `PaperLib.MvPolynomial.isHomogeneous_finHomogenize`,
  `PaperLib.MvPolynomial.dehomogenize_finHomogenize`,
  `PaperLib.MvPolynomial.isHomogeneous_topHomogenize`,
  `PaperLib.MvPolynomial.dehomogenize_topHomogenize`,
  `PaperLib.MvPolynomial.restrictCoordZero_topHomogenize`,
  `PaperLib.MvPolynomial.not_X_last_dvd_topHomogenize`,
  `PaperLib.MvPolynomial.isAbsolutelyIrreducible_topHomogenize_iff`: homogeneity, chart
  recovery, leading-form restriction, non-divisibility, and absolute irreducibility of
  homogenizations.
* `PaperLib.MvPolynomial.IsAbsolutelyIrreducible.isFunctionField`,
  `PaperLib.MvPolynomial.IsAbsolutelyIrreducible.finite_placesAtInfinity`,
  `PaperLib.MvPolynomial.IsAbsolutelyIrreducible.nonempty_placesAtInfinity`,
  `PaperLib.MvPolynomial.IsAbsolutelyIrreducible.one_le_numPlacesAtInfinity`: function-field
  structure and finiteness/nonemptiness of `C_∞`.
* `PaperLib.MvPolynomial.IsAbsolutelyIrreducible.isHyperbolic_iff_not_isExceptionalPlaneCurve`,
  `PaperLib.MvPolynomial.IsAbsolutelyIrreducible.geometricGonality_le_of_hasZeroInftyMap`,
  `PaperLib.MvPolynomial.IsAbsolutelyIrreducible.numPlacesAtInfinity_le_two_mul_of_hasZeroInftyMap`,
  `PaperLib.MvPolynomial.isAbsolutelyIrreducible_parabola`,
  `PaperLib.MvPolynomial.geometricGonality_and_genus_parabola`: Siegel hyperbolicity dichotomy,
  gonality and `d_∞ ≤ 2d` obstructions, and parabola genus/gonality evaluation.

## References

* [R. Hartshorne, *Algebraic Geometry*][har77] (1977), Graduate Texts in Mathematics 52, Ch. I & Ch.
  IV, ISBN 0-387-90244-9, MR463157.
* W. Fulton, *Algebraic Curves: An Introduction to Algebraic Geometry* (1989), Addison-Wesley, Ch.
  1–2 & Ch. 5, ISBN 0-201-51010-3.
* [M. Hindry and J. H. Silverman, *Diophantine Geometry: An Introduction*][hindrysilverman00]
  (2000), Graduate Texts in Mathematics 201, Part D (Siegel's Theorem), ISBN 0-387-98981-1.

## Tags

affine plane curve, homogenization, Bézout bound, algebraic function field, place at infinity,
hyperbolic curve, gonality
-/

public section

open _root_.MvPolynomial
open scoped IntermediateField

namespace PaperLib.MvPolynomial

/-! ### 1. Affine zero sets, translation automorphisms, and Bézout bounds -/

section AffineZeroAndTranslation

/-- The **affine zero set** $V_{\mathbb{A}}(f)(L) = \{x \in L^\sigma \mid f(x) = 0\}$ of a
multivariate polynomial $f \in R[X_\sigma]$ with coordinates in an $R$-algebra $L$. -/
@[expose]
def affineZeroSet (L : Type*) [CommSemiring L] {R σ : Type*} [CommSemiring R] [Algebra R L]
    (f : MvPolynomial σ R) : Set (σ → L) :=
  {x | aeval x f = 0}

/-- Membership characterization for `PaperLib.MvPolynomial.affineZeroSet`. -/
@[simp, grind =]
theorem mem_affineZeroSet_iff {L R σ : Type*} [CommSemiring L] [CommSemiring R] [Algebra R L]
    {f : MvPolynomial σ R} {x : σ → L} :
    x ∈ affineZeroSet L f ↔ aeval x f = 0 :=
  Iff.rfl

/-- The affine zero set of the zero polynomial is the whole affine space. -/
@[simp]
theorem affineZeroSet_zero (L : Type*) [CommSemiring L] {R σ : Type*} [CommSemiring R]
    [Algebra R L] :
    affineZeroSet L (0 : MvPolynomial σ R) = Set.univ := by
  ext x
  simp

/-- The affine zero set of `1` over a nontrivial algebra is empty. -/
@[simp]
theorem affineZeroSet_one (L : Type*) [CommSemiring L] [Nontrivial L] {R σ : Type*}
    [CommSemiring R] [Algebra R L] :
    affineZeroSet L (1 : MvPolynomial σ R) = ∅ := by
  ext x
  simp

/-- A constant polynomial whose image in `L` is nonzero has empty affine zero set. -/
theorem affineZeroSet_C_ne_zero (L : Type*) [CommSemiring L] {R σ : Type*} [CommSemiring R]
    [Algebra R L] {c : R} (hc : algebraMap R L c ≠ 0) :
    affineZeroSet L (C c : MvPolynomial σ R) = ∅ := by
  ext x
  simp [hc]

/-- Over a domain/ring without zero divisors, `affineZeroSet` sends products to unions. -/
theorem affineZeroSet_mul (L : Type*) [CommSemiring L] [NoZeroDivisors L] {R σ : Type*}
    [CommSemiring R] [Algebra R L] (f g : MvPolynomial σ R) :
    affineZeroSet L (f * g) = affineZeroSet L f ∪ affineZeroSet L g := by
  ext x
  simp [map_mul, mul_eq_zero]

/-- Scaling by a constant with nonzero image in `L` preserves the affine zero set. -/
theorem affineZeroSet_C_mul (L : Type*) [CommSemiring L] [NoZeroDivisors L] {R σ : Type*}
    [CommSemiring R] [Algebra R L] {c : R} (hc : algebraMap R L c ≠ 0) (f : MvPolynomial σ R) :
    affineZeroSet L (C c * f) = affineZeroSet L f := by
  ext x
  simp [map_mul, mul_eq_zero, hc]

/-- Negating a polynomial preserves its affine zero set. -/
@[simp]
theorem affineZeroSet_neg (L : Type*) [CommRing L] {R σ : Type*} [CommRing R] [Algebra R L]
    (f : MvPolynomial σ R) :
    affineZeroSet L (-f) = affineZeroSet L f := by
  ext x
  simp

/-- Raising a polynomial to a positive power preserves its affine zero set. -/
theorem affineZeroSet_pow (L : Type*) [CommSemiring L] [NoZeroDivisors L] {R σ : Type*}
    [CommSemiring R] [Algebra R L] (f : MvPolynomial σ R) {n : ℕ} (hn : n ≠ 0) :
    affineZeroSet L (f ^ n) = affineZeroSet L f := by
  ext x
  simp [pow_eq_zero_iff hn]

/-- Base change along a compatible coefficient ring homomorphism preserves `affineZeroSet`. -/
theorem affineZeroSet_map (L : Type*) [CommSemiring L] {R S σ : Type*} [CommSemiring R]
    [CommSemiring S] [Algebra R L] [Algebra S L] (φ : R →+* S)
    (hφ : (algebraMap S L).comp φ = algebraMap R L) (f : MvPolynomial σ R) :
    affineZeroSet L (f.map φ) = affineZeroSet L f := by
  ext x
  simp [aeval_def, eval₂_map, hφ]

/-- Scalar extension along `algebraMap R S` preserves `affineZeroSet` in any `S`-algebra `L`. -/
@[simp]
theorem affineZeroSet_map_algebraMap (L : Type*) [CommSemiring L] {R S σ : Type*}
    [CommSemiring R] [CommSemiring S] [Algebra R S] [Algebra R L] [Algebra S L]
    [IsScalarTower R S L] (f : MvPolynomial σ R) :
    affineZeroSet L (f.map (algebraMap R S)) = affineZeroSet L f :=
  affineZeroSet_map L (algebraMap R S) (IsScalarTower.algebraMap_eq R S L).symm f

/-- The **coordinate-shift $R$-algebra automorphism** $f(X) \mapsto f(X - v)$ on $R[X_\sigma]$ for
$v : \sigma \to R$, sending each generator $X_i$ to $X_i - C(v_i)$. -/
@[expose]
noncomputable def translatePoly {R σ : Type*} [CommRing R] (v : σ → R) :
    MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  AlgEquiv.ofAlgHom (taylor (-v)) (taylor v)
    (algHom_ext fun i ↦ by simp)
    (algHom_ext fun i ↦ by simp)

/-- Unfolding `translatePoly` as `MvPolynomial.taylor (-v)`. -/
theorem translatePoly_apply {R σ : Type*} [CommRing R] (v : σ → R) (f : MvPolynomial σ R) :
    translatePoly v f = taylor (-v) f :=
  rfl

/-- Action of `translatePoly v` on the variable generator `X i`. -/
@[simp, grind =]
theorem translatePoly_X {R σ : Type*} [CommRing R] (v : σ → R) (i : σ) :
    translatePoly v (X i) = X i - C (v i) := by
  simp [translatePoly_apply, sub_eq_add_neg]

/-- Translating by the zero vector is the identity automorphism. -/
@[simp]
theorem translatePoly_zero {R σ : Type*} [CommRing R] :
    translatePoly (0 : σ → R) = AlgEquiv.refl := by
  ext f
  simp [translatePoly_apply]

/-- Translating by `u + v` equals translating by `u` then by `v`. -/
theorem translatePoly_add {R σ : Type*} [CommRing R] (u v : σ → R) (f : MvPolynomial σ R) :
    translatePoly (u + v) f = translatePoly v (translatePoly u f) := by
  simp [translatePoly_apply, taylor_taylor, neg_add_rev, add_comm]

/-- The inverse of `translatePoly v` is `translatePoly (-v)`. -/
@[simp]
theorem translatePoly_symm {R σ : Type*} [CommRing R] (v : σ → R) :
    (translatePoly v).symm = translatePoly (-v) :=
  AlgEquiv.ext fun f ↦ by
    change taylor v f = taylor (- -v) f
    rw [neg_neg]

/-- Action of `(translatePoly v).symm` on the variable generator `X i`. -/
theorem translatePoly_symm_X {R σ : Type*} [CommRing R] (v : σ → R) (i : σ) :
    (translatePoly v).symm (X i) = X i + C (v i) := by
  simp

/-- Evaluating `translatePoly v f` at `x` equals evaluating `f` at `x - v`. -/
@[simp]
theorem aeval_translatePoly {R L σ : Type*} [CommRing R] [CommRing L] [Algebra R L]
    (v : σ → R) (f : MvPolynomial σ R) (x : σ → L) :
    aeval x (translatePoly v f) = aeval (fun i ↦ x i - algebraMap R L (v i)) f := by
  have hcomp : (aeval x).comp (translatePoly v).toAlgHom =
      aeval (fun i ↦ x i - algebraMap R L (v i)) := by
    ext i
    simp
  exact AlgHom.congr_fun hcomp f

/-- Shifting $f \in R[X_\sigma]$ by `translatePoly v` translates its affine zero set in $L^\sigma$
by $+\,v$. -/
theorem affineZeroSet_translatePoly (L : Type*) [CommRing L] {R σ : Type*} [CommRing R]
    [Algebra R L] (v : σ → R) (f : MvPolynomial σ R) :
    affineZeroSet L (translatePoly v f) =
      (fun x i ↦ x i + algebraMap R L (v i)) '' affineZeroSet L f := by
  ext y
  simp only [mem_affineZeroSet_iff, aeval_translatePoly, Set.mem_image]
  constructor
  · intro hy
    refine ⟨fun i ↦ y i - algebraMap R L (v i), hy, ?_⟩
    ext i
    exact sub_add_cancel _ _
  · rintro ⟨x, hx, rfl⟩
    simpa only [add_sub_cancel_right] using hx

/-- `PaperLib.MvPolynomial.translatePoly` preserves `totalDegree`. -/
@[simp]
theorem totalDegree_translatePoly {R σ : Type*} [CommRing R] (v : σ → R) (f : MvPolynomial σ R) :
    (translatePoly v f).totalDegree = f.totalDegree := by
  rw [translatePoly_apply]
  refine le_antisymm (totalDegree_taylor_le (-v) f) ?_
  have hrev := totalDegree_taylor_le v (taylor (-v) f)
  simpa only [taylor_taylor, add_neg_cancel, taylor_zero, AlgHom.id_apply] using hrev

/-- `PaperLib.MvPolynomial.translatePoly` preserves and reflects `Irreducible`. -/
@[simp]
theorem irreducible_translatePoly_iff {R σ : Type*} [CommRing R] (v : σ → R)
    {f : MvPolynomial σ R} :
    Irreducible (translatePoly v f) ↔ Irreducible f :=
  MulEquiv.irreducible_iff (translatePoly v).toMulEquiv

/-- `PaperLib.MvPolynomial.translatePoly` preserves and reflects
`MvPolynomial.IsAbsolutelyIrreducible`. -/
theorem isAbsolutelyIrreducible_translatePoly_iff {K σ : Type*} [Field K] (v : σ → K)
    {f : MvPolynomial σ K} :
    (translatePoly v f).IsAbsolutelyIrreducible ↔ f.IsAbsolutelyIrreducible :=
  isAbsolutelyIrreducible_taylor_iff (-v)

/-- **Affine Bézout finiteness for an irreducible plane curve**: over any field extension $L / K$,
if $f \in K[X_0, X_1]$ is irreducible and $f \nmid g$, then $V_{\mathbb{A}}(f)(L) \cap
V_{\mathbb{A}}(g)(L)$ is finite. -/
theorem finite_inter_affineZeroSet_of_irreducible_of_not_dvd {K : Type*} [Field K] (L : Type*)
    [Field L] [Algebra K L] {f g : MvPolynomial (Fin 2) K} (hf : Irreducible f)
    (hndvd : ¬ f ∣ g) :
    (affineZeroSet L f ∩ affineZeroSet L g).Finite :=
  IsRelPrime.finite_commonAffineZeros L (hf.isRelPrime_iff_not_dvd.mpr hndvd)

/-- **Affine Bézout $d_1 d_2$ bound for an irreducible plane curve**: over any field extension
$L / K$, if $f \in K[X_0, X_1]$ is irreducible and $f \nmid g$, then
$|V_{\mathbb{A}}(f)(L) \cap V_{\mathbb{A}}(g)(L)| \le \deg f \cdot \deg g$. -/
theorem natCard_inter_affineZeroSet_le_of_irreducible_of_not_dvd {K : Type*} [Field K] (L : Type*)
    [Field L] [Algebra K L] {f g : MvPolynomial (Fin 2) K} (hf : Irreducible f)
    (hndvd : ¬ f ∣ g) :
    Nat.card ↑(affineZeroSet L f ∩ affineZeroSet L g) ≤ f.totalDegree * g.totalDegree :=
  IsRelPrime.natCard_commonAffineZeros_le L (hf.isRelPrime_iff_not_dvd.mpr hndvd)

/-- **Affine Bézout finiteness for non-associated irreducibles**: two non-associated irreducible
polynomials $f, g \in K[X_0, X_1]$ have finitely many common affine zeros in $L^2$. -/
theorem finite_inter_affineZeroSet_of_irreducible {K : Type*} [Field K] (L : Type*) [Field L]
    [Algebra K L] {f g : MvPolynomial (Fin 2) K} (hf : Irreducible f) (hg : Irreducible g)
    (hna : ¬ Associated f g) :
    (affineZeroSet L f ∩ affineZeroSet L g).Finite :=
  finite_inter_affineZeroSet_of_irreducible_of_not_dvd L hf
    fun hdvd ↦ hna (hf.associated_of_dvd hg hdvd)

/-- **Affine Bézout $d_1 d_2$ bound for non-associated irreducibles**: two non-associated
irreducible polynomials $f, g \in K[X_0, X_1]$ have at most $\deg f \cdot \deg g$ common affine
zeros in $L^2$. -/
theorem natCard_inter_affineZeroSet_le_of_irreducible {K : Type*} [Field K] (L : Type*) [Field L]
    [Algebra K L] {f g : MvPolynomial (Fin 2) K} (hf : Irreducible f) (hg : Irreducible g)
    (hna : ¬ Associated f g) :
    Nat.card ↑(affineZeroSet L f ∩ affineZeroSet L g) ≤ f.totalDegree * g.totalDegree :=
  natCard_inter_affineZeroSet_le_of_irreducible_of_not_dvd L hf
    fun hdvd ↦ hna (hf.associated_of_dvd hg hdvd)

end AffineZeroAndTranslation

/-! ### 2. Explicit chart homogenization and absolute irreducibility -/

section Homogenization

/-- Explicit degree-$N$ homogenization of $p \in R[X_0, \dots, X_{n-1}]$ with respect to the
$i$-th homogeneous coordinate $X_i$. -/
@[expose]
noncomputable def finHomogenize {n : ℕ} {R : Type*} [CommSemiring R]
    (i : Fin (n + 1)) (N : ℕ) (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin (n + 1)) R :=
  ∑ j ∈ Finset.range (N + 1),
    rename i.succAbove (homogeneousComponent j p) * X i ^ (N - j)

/-- Sum expansion of `PaperLib.MvPolynomial.finHomogenize`. -/
theorem finHomogenize_def {n : ℕ} {R : Type*} [CommSemiring R]
    (i : Fin (n + 1)) (N : ℕ) (p : MvPolynomial (Fin n) R) :
    finHomogenize i N p =
      ∑ j ∈ Finset.range (N + 1),
        rename i.succAbove (homogeneousComponent j p) * X i ^ (N - j) :=
  rfl

/-- Degree-$N$ homogenization of the zero polynomial is zero. -/
@[simp]
theorem finHomogenize_zero {n : ℕ} {R : Type*} [CommSemiring R] (i : Fin (n + 1)) (N : ℕ) :
    finHomogenize i N (0 : MvPolynomial (Fin n) R) = 0 := by
  simp [finHomogenize_def]

/-- Changing coefficients commutes with `PaperLib.MvPolynomial.finHomogenize`. -/
theorem map_finHomogenize {n : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (i : Fin (n + 1)) (N : ℕ) (p : MvPolynomial (Fin n) R) :
    (finHomogenize i N p).map φ = finHomogenize i N (p.map φ) := by
  simp only [finHomogenize_def, map_sum, map_mul, map_pow, map_X, map_rename,
    map_homogeneousComponent]

/-- `PaperLib.MvPolynomial.finHomogenize i N p` is homogeneous of degree $N$. -/
theorem isHomogeneous_finHomogenize {n : ℕ} {R : Type*} [CommSemiring R]
    (i : Fin (n + 1)) (N : ℕ) (p : MvPolynomial (Fin n) R) :
    (finHomogenize i N p).IsHomogeneous N := by
  refine IsHomogeneous.sum _ _ _ fun j hj ↦ ?_
  have hterm :=
    ((homogeneousComponent_isHomogeneous j p).rename_isHomogeneous (f := i.succAbove)).mul
      (isHomogeneous_X_pow i (N - j))
  rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))] at hterm

/-- Dehomogenizing `finHomogenize i N p` at $X_i = 1$ recovers $p$ whenever $\deg p \le N$. -/
@[simp]
theorem dehomogenize_finHomogenize {n : ℕ} {R : Type*} [CommSemiring R]
    (i : Fin (n + 1)) {N : ℕ} {p : MvPolynomial (Fin n) R} (hp : p.totalDegree ≤ N) :
    TauCeti.dehomogenize i (finHomogenize i N p) = p := by
  simp only [finHomogenize_def, map_sum, map_mul, map_pow, TauCeti.dehomogenize_X,
    Fin.insertNth_apply_same, one_pow, mul_one, TauCeti.dehomogenize_rename_succAbove]
  exact sum_homogeneousComponent_of_totalDegree_le hp

/-- Top-degree homogenization of $p \in R[X_0, \dots, X_{n-1}]$ with respect to the last coordinate
$X_n \in R[X_0, \dots, X_n]$. -/
@[expose]
noncomputable def topHomogenize {n : ℕ} {R : Type*} [CommSemiring R]
    (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin (n + 1)) R :=
  finHomogenize (Fin.last n) p.totalDegree p

/-- Expressing `topHomogenize p` via `finHomogenize (Fin.last n) p.totalDegree p`. -/
theorem topHomogenize_def {n : ℕ} {R : Type*} [CommSemiring R] (p : MvPolynomial (Fin n) R) :
    topHomogenize p = finHomogenize (Fin.last n) p.totalDegree p :=
  rfl

/-- Top-degree homogenization of the zero polynomial is zero. -/
@[simp]
theorem topHomogenize_zero {n : ℕ} {R : Type*} [CommSemiring R] :
    topHomogenize (0 : MvPolynomial (Fin n) R) = 0 := by
  simp [topHomogenize_def]

/-- `PaperLib.MvPolynomial.topHomogenize p` is homogeneous of degree `p.totalDegree`. -/
theorem isHomogeneous_topHomogenize {n : ℕ} {R : Type*} [CommSemiring R]
    (p : MvPolynomial (Fin n) R) :
    (topHomogenize p).IsHomogeneous p.totalDegree :=
  isHomogeneous_finHomogenize (Fin.last n) p.totalDegree p

/-- Dehomogenizing `topHomogenize p` at $X_n = 1$ recovers $p$. -/
@[simp]
theorem dehomogenize_topHomogenize {n : ℕ} {R : Type*} [CommSemiring R]
    (p : MvPolynomial (Fin n) R) :
    TauCeti.dehomogenize (Fin.last n) (topHomogenize p) = p :=
  dehomogenize_finHomogenize (Fin.last n) le_rfl

/-- Top-degree homogenization vanishes if and only if the input polynomial is zero. -/
@[simp]
theorem topHomogenize_eq_zero_iff {n : ℕ} {R : Type*} [CommSemiring R]
    {p : MvPolynomial (Fin n) R} :
    topHomogenize p = 0 ↔ p = 0 :=
  ⟨fun h ↦ by simpa [h] using (dehomogenize_topHomogenize p).symm, fun h ↦ by simp [h]⟩

/-- Restricting `topHomogenize p` to the hyperplane at infinity $X_n = 0$ isolates the leading
homogeneous form `homogeneousComponent p.totalDegree p`. -/
@[simp]
theorem restrictCoordZero_topHomogenize {n : ℕ} {R : Type*} [CommSemiring R]
    (p : MvPolynomial (Fin n) R) :
    TauCeti.restrictCoordZero (Fin.last n) (topHomogenize p) =
      homogeneousComponent p.totalDegree p := by
  simp only [topHomogenize_def, finHomogenize_def, map_sum, map_mul, map_pow,
    TauCeti.restrictCoordZero_X, Fin.insertNth_apply_same,
    TauCeti.restrictCoordZero_rename_succAbove]
  rw [Finset.sum_eq_single p.totalDegree]
  · simp
  · intro j hj hne
    have hlt : j < p.totalDegree := by
      have := Finset.mem_range.mp hj
      omega
    rw [zero_pow (by omega), mul_zero]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim

/-- For any nonzero $p \in R[X_0, \dots, X_{n-1}]$ over a commutative ring $R$, the homogenizing
variable $X_n$ does not divide `topHomogenize p`. -/
theorem not_X_last_dvd_topHomogenize {n : ℕ} {R : Type*} [CommRing R]
    {p : MvPolynomial (Fin n) R} (hp : p ≠ 0) :
    ¬ X (Fin.last n) ∣ topHomogenize p := by
  rw [← TauCeti.restrictCoordZero_eq_zero_iff_X_dvd, restrictCoordZero_topHomogenize]
  exact homogeneousComponent_totalDegree_ne_zero p hp

/-- Over any field $K$, a nonzero polynomial $f \in K[X_0, \dots, X_{n-1}]$ is absolutely
irreducible if and only if its top-degree homogenization `topHomogenize f` is absolutely
irreducible. -/
theorem isAbsolutelyIrreducible_topHomogenize_iff {n : ℕ} {K : Type*} [Field K]
    {f : MvPolynomial (Fin n) K} (hf0 : f ≠ 0) :
    (topHomogenize f).IsAbsolutelyIrreducible ↔ f.IsAbsolutelyIrreducible := by
  have hdehom := isAbsolutelyIrreducible_dehomogenize_iff (i := Fin.last n)
    (isHomogeneous_topHomogenize f) (not_X_last_dvd_topHomogenize hf0)
  rw [dehomogenize_topHomogenize] at hdehom
  exact hdehom.symm

end Homogenization

/-! ### 3. Geometric function field, places at infinity, hyperbolicity, and `{0, ∞}`-morphisms -/

section PlaneCurveFunctionField

namespace IsAbsolutelyIrreducible

variable {K : Type*} [Field K] {f : MvPolynomial (Fin 2) K}

/-- The geometric coordinate ring $\overline{K}[X_0, X_1] / (f)$ of an absolutely irreducible plane
curve $f \in K[X_0, X_1]$. -/
noncomputable abbrev coordRing (_hf : f.IsAbsolutelyIrreducible) : Type _ :=
  MvPolynomial (Fin 2) (AlgebraicClosure K) ⧸
    Ideal.span {f.map (algebraMap K (AlgebraicClosure K))}

noncomputable instance instIsDomainCoordRing (hf : f.IsAbsolutelyIrreducible) :
    IsDomain (coordRing hf) := by
  have hfΩ : Irreducible (f.map (algebraMap K (AlgebraicClosure K))) :=
    hf.irreducible_map_algebraicClosure
  have hprime : (Ideal.span {f.map (algebraMap K (AlgebraicClosure K))}).IsPrime :=
    (Ideal.span_singleton_prime hfΩ.ne_zero).mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hfΩ)
  exact Ideal.Quotient.isDomain _

/-- The geometric function field $\overline{K}(\mathcal{C}) = \mathrm{Frac}(\overline{K}[X_0, X_1]
/ (f))$ of an absolutely irreducible plane curve $f \in K[X_0, X_1]$. -/
noncomputable abbrev functionField (hf : f.IsAbsolutelyIrreducible) : Type _ :=
  FractionRing (coordRing hf)

/-- The $i$-th affine coordinate function $x_i \in \overline{K}(\mathcal{C})$ ($i \in \{0, 1\}$). -/
@[expose]
noncomputable def coord (hf : f.IsAbsolutelyIrreducible) (i : Fin 2) : functionField hf :=
  algebraMap (coordRing hf) (functionField hf) (Ideal.Quotient.mk _ (X i))

/-- The canonical $\overline{K}$-algebra homomorphism $\overline{K}[X_0, X_1] \to
\overline{K}(\mathcal{C})$ sending $X_i \mapsto \mathrm{coord}\,i$. -/
@[expose]
noncomputable def evalCoordHom (hf : f.IsAbsolutelyIrreducible) :
    MvPolynomial (Fin 2) (AlgebraicClosure K) →ₐ[AlgebraicClosure K] functionField hf :=
  (IsScalarTower.toAlgHom (AlgebraicClosure K) (coordRing hf) (functionField hf)).comp
    (Ideal.Quotient.mkₐ (AlgebraicClosure K) _)

/-- Image of `X i` under `evalCoordHom hf` is `coord hf i`. -/
@[simp]
theorem evalCoordHom_X (hf : f.IsAbsolutelyIrreducible) (i : Fin 2) :
    evalCoordHom hf (X i) = coord hf i :=
  rfl

/-- The coordinate functions $(x_0, x_1)$ satisfy $f(x_0, x_1) = 0$ in
$\overline{K}(\mathcal{C})$. -/
theorem aeval_coord_eq_zero (hf : f.IsAbsolutelyIrreducible) :
    aeval ![coord hf 0, coord hf 1] (f.map (algebraMap K (AlgebraicClosure K))) = 0 := by
  have haeval : aeval ![coord hf 0, coord hf 1] = evalCoordHom hf := by
    ext i
    fin_cases i <;> simp
  rw [haeval]
  dsimp only [evalCoordHom, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply,
    Ideal.Quotient.mkₐ_eq_mk]
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]

private lemma adjoin_coord_eq_top (hf : f.IsAbsolutelyIrreducible) :
    (AlgebraicClosure K)⟮coord hf 0, coord hf 1⟯ = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := coordRing hf) z
  have hmem : ∀ q : coordRing hf,
      algebraMap (coordRing hf) (functionField hf) q ∈
        (AlgebraicClosure K)⟮coord hf 0, coord hf 1⟯ := by
    intro q
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
    change evalCoordHom hf P ∈ (AlgebraicClosure K)⟮coord hf 0, coord hf 1⟯
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [algHom_C]
      exact IntermediateField.algebraMap_mem _ c
    | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add]
      exact add_mem ih₁ ih₂
    | mul_X p i ih =>
      rw [map_mul, evalCoordHom_X]
      refine mul_mem ih (IntermediateField.subset_adjoin _ _ ?_)
      fin_cases i <;> simp
  exact div_mem (hmem r) (hmem s)

private lemma exists_algebraMap_eq_of_isAlgebraic_algClosed {Ω E : Type*} [Field Ω] [IsAlgClosed Ω]
    [Field E] [Algebra Ω E] {y : E} (hy : IsAlgebraic Ω y) :
    ∃ c : Ω, algebraMap Ω E c = y := by
  have hmin := Polynomial.eq_X_add_C_of_degree_eq_one
    (IsAlgClosed.degree_eq_one_of_irreducible Ω (minpoly.irreducible hy.isIntegral))
  rw [(minpoly.monic hy.isIntegral).leadingCoeff, map_one, one_mul] at hmin
  have hev := minpoly.aeval Ω y
  rw [hmin, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hev
  refine ⟨-(minpoly Ω y).coeff 0, ?_⟩
  rw [map_neg]
  linear_combination hev.symm

private lemma exists_ne_zero_X_sub_C_eq_mul (hf : f.IsAbsolutelyIrreducible) (i : Fin 2)
    (c : AlgebraicClosure K)
    (hc : algebraMap (AlgebraicClosure K) (functionField hf) c = coord hf i) :
    ∃ u : AlgebraicClosure K, u ≠ 0 ∧
      X i - C c = f.map (algebraMap K (AlgebraicClosure K)) * C u := by
  let Ω := AlgebraicClosure K
  set fΩ : MvPolynomial (Fin 2) Ω := f.map (algebraMap K Ω)
  have hfΩ : Irreducible fΩ := hf.irreducible_map_algebraicClosure
  have hq : Ideal.Quotient.mk (Ideal.span {fΩ}) (X i - C c) = 0 := by
    apply IsFractionRing.injective (coordRing hf) (functionField hf)
    have hmk_c : (algebraMap (coordRing hf) (functionField hf))
        (Ideal.Quotient.mk (Ideal.span {fΩ}) (C c)) = algebraMap Ω (functionField hf) c := by
      rw [← Ideal.Quotient.mkₐ_eq_mk Ω, algHom_C,
        IsScalarTower.algebraMap_apply Ω (coordRing hf) (functionField hf)]
    rw [map_zero, map_sub, map_sub, hmk_c, hc]
    exact sub_self (coord hf i)
  obtain ⟨q, hq_eq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
  have hlin_ne : (X i - C c : MvPolynomial (Fin 2) Ω) ≠ 0 := by
    intro h0
    have hp := congrArg (pderiv i) h0
    simp at hp
  have hlin_deg : (X i - C c : MvPolynomial (Fin 2) Ω).totalDegree = 1 := by
    refine le_antisymm ((totalDegree_sub _ _).trans (max_le (by simp) (by simp))) ?_
    have hmem : Finsupp.single i 1 ∈ (X i - C c : MvPolynomial (Fin 2) Ω).support := by
      rw [mem_support_iff, coeff_sub, coeff_X, coeff_C]
      have hs0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single i 1 :=
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      rw [ite_eq_right_iff.mpr fun h0 ↦ (hs0 h0).elim, sub_zero]
      simp
    simpa using le_totalDegree hmem
  have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq_eq ▸ hlin_ne)
  have hfΩ_deg_pos : 0 < fΩ.totalDegree := by
    by_contra! hle0
    exact hfΩ.not_isUnit ((isUnit_iff_totalDegree_eq_zero hfΩ.ne_zero).mpr (Nat.le_zero.mp hle0))
  have hsum_deg : fΩ.totalDegree + q.totalDegree = 1 := by
    rw [← totalDegree_mul_of_isDomain hfΩ.ne_zero hq0, ← hq_eq, hlin_deg]
  have hq_eq_C : q = C (q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
  refine ⟨q.coeff 0, ?_, hq_eq.trans (congrArg (fΩ * ·) hq_eq_C)⟩
  intro hcoeff0
  exact hq0 (by rw [hq_eq_C, hcoeff0, map_zero])

private lemma exists_transcendental_coord (hf : f.IsAbsolutelyIrreducible) :
    Transcendental (AlgebraicClosure K) (coord hf 0) ∨
      Transcendental (AlgebraicClosure K) (coord hf 1) := by
  -- Step 1: Assume both coordinate functions are algebraic over `Ω = AlgebraicClosure K`.
  by_contra! hboth
  rcases hboth with ⟨hnot0, hnot1⟩
  let Ω := AlgebraicClosure K
  obtain ⟨c₀, hc₀⟩ := exists_algebraMap_eq_of_isAlgebraic_algClosed (Classical.not_not.mp hnot0)
  obtain ⟨c₁, hc₁⟩ := exists_algebraMap_eq_of_isAlgebraic_algClosed (Classical.not_not.mp hnot1)
  -- Step 2: Deduce `fΩ` divides both `X 0 - C c₀` and `X 1 - C c₁`, contradicting `∂₀`.
  obtain ⟨u₀, _, heq₀⟩ := exists_ne_zero_X_sub_C_eq_mul hf 0 c₀ hc₀
  obtain ⟨u₁, hu₁, heq₁⟩ := exists_ne_zero_X_sub_C_eq_mul hf 1 c₁ hc₁
  have hrel : C u₁ * (X 0 - C c₀ : MvPolynomial (Fin 2) Ω) = C u₀ * (X 1 - C c₁) := by
    rw [heq₀, heq₁]
    ring
  have hp := congrArg (pderiv (0 : Fin 2)) hrel
  have hp0 : pderiv (0 : Fin 2) (C u₁ * (X 0 - C c₀ : MvPolynomial (Fin 2) Ω)) = C u₁ := by
    simp
  have hp1 : pderiv (0 : Fin 2) (C u₀ * (X 1 - C c₁ : MvPolynomial (Fin 2) Ω)) = 0 := by
    simp [pderiv_X]
  rw [hp0, hp1] at hp
  exact hu₁ (by simpa using hp)

/-- **Canonical function-field structure**: for every absolutely irreducible $f \in K[X_0, X_1]$,
its geometric function field $\overline{K}(\mathcal{C})$ is a one-variable algebraic function field
over $\overline{K}$ (`TauCeti.IsFunctionField`). -/
theorem isFunctionField (hf : f.IsAbsolutelyIrreducible) :
    TauCeti.IsFunctionField (AlgebraicClosure K) (functionField hf) := by
  have hfΩ0 : f.map (algebraMap K (AlgebraicClosure K)) ≠ 0 :=
    hf.irreducible_map_algebraicClosure.ne_zero
  rcases exists_transcendental_coord hf with htr0 | htr1
  · exact TauCeti.isFunctionField_of_aeval_eq_zero hfΩ0 htr0 (adjoin_coord_eq_top hf)
      (aeval_coord_eq_zero hf)
  · let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
    let gΩ := rename σ (f.map (algebraMap K (AlgebraicClosure K)))
    have hgΩ0 : gΩ ≠ 0 := fun h0 ↦ hfΩ0 ((renameEquiv _ σ).injective (by simpa [gΩ] using h0))
    have hgen' : (AlgebraicClosure K)⟮coord hf 1, coord hf 0⟯ = ⊤ := by
      rw [← adjoin_coord_eq_top hf]
      congr 1
      exact Set.pair_comm _ _
    have hev' : aeval ![coord hf 1, coord hf 0] gΩ = 0 := by
      rw [aeval_rename]
      have hcomp : (![coord hf 1, coord hf 0] ∘ σ) = ![coord hf 0, coord hf 1] := by
        ext i
        fin_cases i <;> rfl
      rw [hcomp]
      exact aeval_coord_eq_zero hf
    exact TauCeti.isFunctionField_of_aeval_eq_zero hgΩ0 htr1 hgen' hev'

/-- The **geometric genus** $g(\mathcal{C}) \in \mathbb{N}$ of the smooth projective model of
$\mathcal{C}$ over $\overline{K}$. -/
noncomputable def geometricGenus (hf : f.IsAbsolutelyIrreducible) : ℕ :=
  TauCeti.genus (AlgebraicClosure K) (functionField hf)

/-- Unfolding `geometricGenus` as `TauCeti.genus` of the geometric function field. -/
theorem geometricGenus_def (hf : f.IsAbsolutelyIrreducible) :
    geometricGenus hf = TauCeti.genus (AlgebraicClosure K) (functionField hf) := by
  rfl

/-- The **geometric gonality** $\gamma(\mathcal{C}) \in \mathbb{N}$ of $\mathcal{C}$ over
$\overline{K}$: the minimum degree of a non-constant morphism $\tilde{\mathcal{C}} \to
\mathbb{P}^1_{\overline{K}}$. -/
noncomputable def geometricGonality (hf : f.IsAbsolutelyIrreducible) : ℕ :=
  TauCeti.gonality (AlgebraicClosure K) (functionField hf)

/-- Unfolding `geometricGonality` as `TauCeti.gonality` of the geometric function field. -/
theorem geometricGonality_def (hf : f.IsAbsolutelyIrreducible) :
    geometricGonality hf = TauCeti.gonality (AlgebraicClosure K) (functionField hf) := by
  rfl

/-- Every absolutely irreducible plane curve has geometric gonality at least $1$. -/
theorem one_le_geometricGonality (hf : f.IsAbsolutelyIrreducible) :
    1 ≤ geometricGonality hf :=
  TauCeti.one_le_gonality_iff.mpr (isFunctionField hf)

/-- The **set of places at infinity** $C_\infty$ of an affine plane curve $\mathcal{C}$: the places
of $\overline{K}(\mathcal{C}) / \overline{K}$ at which at least one affine coordinate $x_0, x_1$ has
a pole. -/
@[expose]
def placesAtInfinity (hf : f.IsAbsolutelyIrreducible) :
    Set (TauCeti.Place (AlgebraicClosure K) (functionField hf)) :=
  {P | ∃ i : Fin 2, coord hf i ∉ P.integers}

/-- Pole-order characterization of membership in `placesAtInfinity`. -/
@[grind =]
theorem mem_placesAtInfinity_iff (hf : f.IsAbsolutelyIrreducible)
    {P : TauCeti.Place (AlgebraicClosure K) (functionField hf)} :
    P ∈ placesAtInfinity hf ↔ ∃ i : Fin 2, P.ord (coord hf i) < 0 := by
  simp only [placesAtInfinity, Set.mem_ofPred_eq, P.mem_integers_iff_ord_nonneg, not_le]

/-- Integral-ring characterization of membership in `placesAtInfinity`. -/
theorem mem_placesAtInfinity_iff_notMem_integers (hf : f.IsAbsolutelyIrreducible)
    {P : TauCeti.Place (AlgebraicClosure K) (functionField hf)} :
    P ∈ placesAtInfinity hf ↔ ∃ i : Fin 2, coord hf i ∉ P.integers :=
  Iff.rfl

/-- Every absolutely irreducible affine plane curve has **finitely many places at infinity**. -/
theorem finite_placesAtInfinity (hf : f.IsAbsolutelyIrreducible) :
    (placesAtInfinity hf).Finite := by
  refine ((TauCeti.Place.finite_setOf_ord_neg (isFunctionField hf) (coord hf 0)).union
    (TauCeti.Place.finite_setOf_ord_neg (isFunctionField hf) (coord hf 1))).subset
    fun P hP ↦ ?_
  obtain ⟨i, hi⟩ := (mem_placesAtInfinity_iff hf).mp hP
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr hi

/-- Every absolutely irreducible affine plane curve has **at least one place at infinity**. -/
theorem nonempty_placesAtInfinity (hf : f.IsAbsolutelyIrreducible) :
    (placesAtInfinity hf).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hmem_all (i : Fin 2) :
      ∀ P : TauCeti.Place (AlgebraicClosure K) (functionField hf), coord hf i ∈ P.integers := by
    intro P
    by_contra hnot
    have hP : P ∈ placesAtInfinity hf := ⟨i, hnot⟩
    rw [hempty] at hP
    exact hP
  rcases exists_transcendental_coord hf with htr0 | htr1
  · have halg : IsAlgebraic (AlgebraicClosure K) (coord hf 0) :=
      mem_algebraicClosure_iff.mp
        ((TauCeti.Place.mem_algebraicClosure_iff_forall_mem_integers (isFunctionField hf)).mpr
          (hmem_all 0))
    exact htr0 halg
  · have halg : IsAlgebraic (AlgebraicClosure K) (coord hf 1) :=
      mem_algebraicClosure_iff.mp
        ((TauCeti.Place.mem_algebraicClosure_iff_forall_mem_integers (isFunctionField hf)).mpr
          (hmem_all 1))
    exact htr1 halg

/-- The **number of places at infinity** $d_\infty(\mathcal{C}) = |C_\infty| \ge 1$ of an absolutely
irreducible affine plane curve. -/
noncomputable def numPlacesAtInfinity (hf : f.IsAbsolutelyIrreducible) : ℕ :=
  Nat.card (placesAtInfinity hf)

/-- Unfolding `numPlacesAtInfinity` as `Nat.card (placesAtInfinity hf)`. -/
theorem numPlacesAtInfinity_def (hf : f.IsAbsolutelyIrreducible) :
    numPlacesAtInfinity hf = Nat.card (placesAtInfinity hf) := by
  rfl

/-- Every absolutely irreducible affine plane curve satisfies $1 \le d_\infty(\mathcal{C})$. -/
theorem one_le_numPlacesAtInfinity (hf : f.IsAbsolutelyIrreducible) :
    1 ≤ numPlacesAtInfinity hf := by
  have _ : Nonempty (placesAtInfinity hf) := (nonempty_placesAtInfinity hf).to_subtype
  have _ : Finite (placesAtInfinity hf) := (finite_placesAtInfinity hf).to_subtype
  exact Nat.card_pos

/-- An absolutely irreducible affine plane curve is **hyperbolic** (in the sense of Siegel's theorem
on integral points) if $2g(\mathcal{C}) - 2 + d_\infty(\mathcal{C}) > 0$. -/
def IsHyperbolic (hf : f.IsAbsolutelyIrreducible) : Prop :=
  0 < 2 * (geometricGenus hf : ℤ) - 2 + (numPlacesAtInfinity hf : ℤ)

/-- Arithmetic characterization of hyperbolicity: `2 * g - 2 + d_∞ > 0`. -/
@[simp, grind =]
theorem isHyperbolic_iff (hf : f.IsAbsolutelyIrreducible) :
    IsHyperbolic hf ↔ 0 < 2 * (geometricGenus hf : ℤ) - 2 + (numPlacesAtInfinity hf : ℤ) := by
  rfl

end IsAbsolutelyIrreducible

/-- An affine plane curve $f \in K[X_0, X_1]$ is **exceptional** (non-hyperbolic in Siegel's sense)
if it is absolutely irreducible of geometric genus $0$ with at most $2$ places at infinity. -/
def IsExceptionalPlaneCurve {K : Type*} [Field K] (f : MvPolynomial (Fin 2) K) : Prop :=
  ∃ hf : f.IsAbsolutelyIrreducible,
    IsAbsolutelyIrreducible.geometricGenus hf = 0 ∧
      IsAbsolutelyIrreducible.numPlacesAtInfinity hf ≤ 2

/-- Characterization of `PaperLib.MvPolynomial.IsExceptionalPlaneCurve`. -/
@[grind =]
theorem isExceptionalPlaneCurve_iff {K : Type*} [Field K] (f : MvPolynomial (Fin 2) K) :
    IsExceptionalPlaneCurve f ↔
      ∃ hf : f.IsAbsolutelyIrreducible,
        IsAbsolutelyIrreducible.geometricGenus hf = 0 ∧
          IsAbsolutelyIrreducible.numPlacesAtInfinity hf ≤ 2 := by
  rfl

namespace IsAbsolutelyIrreducible

variable {K : Type*} [Field K] {f : MvPolynomial (Fin 2) K}

/-- **Siegel hyperbolicity dichotomy**: an absolutely irreducible affine plane curve is hyperbolic
if and only if it is not exceptional (i.e. either $g \ge 1$ or $d_\infty \ge 3$). -/
theorem isHyperbolic_iff_not_isExceptionalPlaneCurve (hf : f.IsAbsolutelyIrreducible) :
    IsHyperbolic hf ↔ ¬ IsExceptionalPlaneCurve f := by
  have hd_pos : 1 ≤ numPlacesAtInfinity hf := one_le_numPlacesAtInfinity hf
  rw [isHyperbolic_iff, isExceptionalPlaneCurve_iff]
  constructor
  · rintro hpos ⟨hf', hg0, hd2⟩
    have hge : hf' = hf := Subsingleton.elim _ _
    subst hge
    omega
  · intro hnot
    by_contra hle
    exact hnot ⟨hf, by omega, by omega⟩

/-- Existence of a **non-constant morphism $\tilde{\mathcal{C}} \to \mathbb{P}^1_{\overline{K}}$ of
degree at most $d$ mapping $C_\infty$ into $\{0, \infty\}$** (Levin's S-unit / Runge--Siegel map
condition): some $u \in \overline{K}(\mathcal{C})$ transcendental over $\overline{K}$ satisfies
$[\overline{K}(\mathcal{C}) : \overline{K}(u)] \le d$ and $\mathrm{ord}_P(u) \ne 0$ for every
$P \in C_\infty$. -/
def HasZeroInftyMapOfDegreeAtMost (hf : f.IsAbsolutelyIrreducible) (d : ℕ) : Prop :=
  ∃ u : functionField hf,
    Transcendental (AlgebraicClosure K) u ∧
    Module.finrank (AlgebraicClosure K)⟮u⟯ (functionField hf) ≤ d ∧
    ∀ P ∈ placesAtInfinity hf, P.ord u ≠ 0

/-- Characterization of `HasZeroInftyMapOfDegreeAtMost`. -/
@[grind =]
theorem hasZeroInftyMapOfDegreeAtMost_iff (hf : f.IsAbsolutelyIrreducible) (d : ℕ) :
    HasZeroInftyMapOfDegreeAtMost hf d ↔
      ∃ u : functionField hf,
        Transcendental (AlgebraicClosure K) u ∧
        Module.finrank (AlgebraicClosure K)⟮u⟯ (functionField hf) ≤ d ∧
        ∀ P ∈ placesAtInfinity hf, P.ord u ≠ 0 := by
  rfl

/-- Monotonicity of `HasZeroInftyMapOfDegreeAtMost` in the degree bound. -/
@[gcongr]
theorem HasZeroInftyMapOfDegreeAtMost.mono {hf : f.IsAbsolutelyIrreducible} {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) (h : HasZeroInftyMapOfDegreeAtMost hf d₁) :
    HasZeroInftyMapOfDegreeAtMost hf d₂ := by
  obtain ⟨u, htr, hdeg, hord⟩ := h
  exact ⟨u, htr, hdeg.trans hd, hord⟩

/-- **Gonality lower bound for $\{0, \infty\}$-morphisms**: if $\mathcal{C}$ admits a non-constant
$\{0, \infty\}$-valued morphism of degree at most $d$, then $\gamma(\mathcal{C}) \le d$. -/
theorem geometricGonality_le_of_hasZeroInftyMap (hf : f.IsAbsolutelyIrreducible) {d : ℕ}
    (h : HasZeroInftyMapOfDegreeAtMost hf d) :
    geometricGonality hf ≤ d := by
  obtain ⟨u, htr, hdeg, -⟩ := h
  exact (TauCeti.gonality_le_finrank (isFunctionField hf) htr).trans hdeg

/-- Contrapositive gonality obstruction: when $d < \gamma(\mathcal{C})$, no non-constant
$\{0, \infty\}$-valued morphism of degree at most $d$ exists. -/
theorem not_hasZeroInftyMap_of_lt_geometricGonality (hf : f.IsAbsolutelyIrreducible) {d : ℕ}
    (hlt : d < geometricGonality hf) :
    ¬ HasZeroInftyMapOfDegreeAtMost hf d :=
  fun h ↦ (geometricGonality_le_of_hasZeroInftyMap hf h).not_gt hlt

/-- **Places-at-infinity pigeonhole bound**: if $\mathcal{C}$ admits a non-constant
$\{0, \infty\}$-valued morphism of degree at most $d$, then $d_\infty(\mathcal{C}) \le 2d$ (since at
most $d$ places of $C_\infty$ can map to $0$ and at most $d$ can map to $\infty$). -/
theorem numPlacesAtInfinity_le_two_mul_of_hasZeroInftyMap (hf : f.IsAbsolutelyIrreducible) {d : ℕ}
    (h : HasZeroInftyMapOfDegreeAtMost hf d) :
    numPlacesAtInfinity hf ≤ 2 * d := by
  classical
  -- Step 1: Partition `C_∞` into zeros (`ord_P(u) > 0`) and poles (`ord_P(u⁻¹) > 0`).
  obtain ⟨u, htr, hdeg, hord⟩ := h
  have hfin_u : FiniteDimensional (AlgebraicClosure K)⟮u⟯ (functionField hf) :=
    (isFunctionField hf).finiteDimensional_adjoin htr
  have _ : FiniteDimensional (AlgebraicClosure K)⟮u⁻¹⟯ (functionField hf) := by
    rw [TauCeti.IntermediateField.adjoin_simple_inv]
    exact hfin_u
  let S := (finite_placesAtInfinity hf).toFinset
  let S_pos := S.filter fun P ↦ 0 < P.ord u
  let S_neg := S.filter fun P ↦ 0 < P.ord u⁻¹
  have hcover : S ⊆ S_pos ∪ S_neg := by
    intro P hP
    have hP_inf : P ∈ placesAtInfinity hf := (finite_placesAtInfinity hf).mem_toFinset.mp hP
    rcases lt_trichotomy 0 (P.ord u) with hgt | heq | hlt
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, hgt⟩)
    · exact (hord P hP_inf heq.symm).elim
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, ?_⟩)
      rw [P.ord_inv]
      omega
  -- Step 2: Bound each fiber cardinality by `[Ω(C) : Ω(u)] ≤ d`.
  have hcard_pos : S_pos.card ≤ d :=
    (TauCeti.Place.card_le_finrank_of_forall_ord_pos
      (fun P hP ↦ (Finset.mem_filter.mp hP).2)).trans hdeg
  have hcard_neg : S_neg.card ≤ d := by
    have hle := TauCeti.Place.card_le_finrank_of_forall_ord_pos
      (S := S_neg) (fun P hP ↦ (Finset.mem_filter.mp hP).2)
    rw [TauCeti.IntermediateField.adjoin_simple_inv] at hle
    exact hle.trans hdeg
  have hnat : numPlacesAtInfinity hf = S.card := by
    rw [numPlacesAtInfinity_def, Nat.card_coe_set_eq,
      Set.ncard_eq_toFinset_card _ (finite_placesAtInfinity hf)]
  calc numPlacesAtInfinity hf
      = S.card := hnat
    _ ≤ (S_pos ∪ S_neg).card := Finset.card_le_card hcover
    _ ≤ S_pos.card + S_neg.card := Finset.card_union_le _ _
    _ ≤ d + d := Nat.add_le_add hcard_pos hcard_neg
    _ = 2 * d := (two_mul d).symm

/-- Contrapositive places-at-infinity obstruction: when $2d < d_\infty(\mathcal{C})$ (in particular,
when $d = 2$ and $d_\infty \ge 5$), no non-constant $\{0, \infty\}$-valued morphism of degree at
most $d$ exists. -/
theorem not_hasZeroInftyMap_of_two_mul_lt_numPlacesAtInfinity (hf : f.IsAbsolutelyIrreducible)
    {d : ℕ} (hlt : 2 * d < numPlacesAtInfinity hf) :
    ¬ HasZeroInftyMapOfDegreeAtMost hf d :=
  fun h ↦ (numPlacesAtInfinity_le_two_mul_of_hasZeroInftyMap hf h).not_gt hlt

end IsAbsolutelyIrreducible

/-! ### 4. Standard parabola witness $X_1 - X_0^2 = 0$ -/

private noncomputable def parabolaShearEquiv (R : Type*) [CommRing R] :
    MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R :=
  AlgEquiv.ofAlgHom (aeval ![X 0, X 1 + X 0 ^ 2]) (aeval ![X 0, X 1 - X 0 ^ 2])
    (algHom_ext fun i ↦ by fin_cases i <;> simp)
    (algHom_ext fun i ↦ by fin_cases i <;> simp)

/-- Over any field $K$, the parabola $X_1 - X_0^2 \in K[X_0, X_1]$ is absolutely irreducible. -/
theorem isAbsolutelyIrreducible_parabola (K : Type*) [Field K] :
    (X 1 - X 0 ^ 2 : MvPolynomial (Fin 2) K).IsAbsolutelyIrreducible := by
  let Ω := AlgebraicClosure K
  rw [isAbsolutelyIrreducible_iff]
  have hmap : (X 1 - X 0 ^ 2 : MvPolynomial (Fin 2) K).map (algebraMap K Ω) = X 1 - X 0 ^ 2 := by
    simp
  rw [hmap, ← MulEquiv.irreducible_iff (parabolaShearEquiv Ω).toMulEquiv]
  have himg : parabolaShearEquiv Ω (X 1 - X 0 ^ 2) = X 1 := by
    simp [parabolaShearEquiv]
  change Irreducible (parabolaShearEquiv Ω (X 1 - X 0 ^ 2))
  rw [himg]
  have hX1_ne : (X 1 : MvPolynomial (Fin 2) Ω) ≠ 0 := X_ne_zero 1
  have hX1_deg : (X 1 : MvPolynomial (Fin 2) Ω).totalDegree = 1 := totalDegree_X 1
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have hdeg0 := (isUnit_iff_totalDegree_eq_zero hX1_ne).mp hu
    omega
  · have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hX1_ne)
    have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hX1_ne)
    have hsum : a.totalDegree + b.totalDegree = 1 := by
      rw [← totalDegree_mul_of_isDomain ha0 hb0, ← hab, hX1_deg]
    rcases Nat.eq_zero_or_pos a.totalDegree with ha_deg | ha_pos
    · exact Or.inl ((isUnit_iff_totalDegree_eq_zero ha0).mpr ha_deg)
    · exact Or.inr ((isUnit_iff_totalDegree_eq_zero hb0).mpr (by omega))

/-- The parabola $X_1 - X_0^2 \in K[X_0, X_1]$ has geometric gonality $1$ and geometric genus
$0$. -/
theorem geometricGonality_and_genus_parabola (K : Type*) [Field K] :
    IsAbsolutelyIrreducible.geometricGonality (isAbsolutelyIrreducible_parabola K) = 1 ∧
      IsAbsolutelyIrreducible.geometricGenus (isAbsolutelyIrreducible_parabola K) = 0 := by
  -- Step 1: Identify `x₁ = x₀²`, so `Ω(C) = Ω(x₀)` with `x₀` transcendental over `Ω`.
  let Ω := AlgebraicClosure K
  let hf := isAbsolutelyIrreducible_parabola K
  have hrel : IsAbsolutelyIrreducible.coord hf 1 = IsAbsolutelyIrreducible.coord hf 0 ^ 2 := by
    have hev := IsAbsolutelyIrreducible.aeval_coord_eq_zero hf
    simp only [map_sub, map_pow, map_X, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, sub_eq_zero] at hev
    exact hev
  have htop : Ω⟮IsAbsolutelyIrreducible.coord hf 0⟯ = ⊤ := by
    rw [eq_top_iff, ← IsAbsolutelyIrreducible.adjoin_coord_eq_top hf,
      IntermediateField.adjoin_le_iff]
    rintro z (rfl | rfl)
    · exact IntermediateField.mem_adjoin_simple_self Ω _
    · rw [hrel]
      exact pow_mem (IntermediateField.mem_adjoin_simple_self Ω _) 2
  have htr0 : Transcendental Ω (IsAbsolutelyIrreducible.coord hf 0) := by
    rcases IsAbsolutelyIrreducible.exists_transcendental_coord hf with htr0 | htr1
    · exact htr0
    · intro halg0
      exact htr1 (by rw [hrel]; exact (halg0.isIntegral.pow 2).isAlgebraic)
  -- Step 2: Conclude `[Ω(C) : Ω(x₀)] = 1`, hence gonality `1` and genus `0`.
  let eLin : Ω⟮IsAbsolutelyIrreducible.coord hf 0⟯ ≃ₗ[Ω⟮IsAbsolutelyIrreducible.coord hf 0⟯]
      IsAbsolutelyIrreducible.functionField hf :=
    { toFun := fun x ↦ (x : IsAbsolutelyIrreducible.functionField hf)
      invFun := fun y ↦ ⟨y, htop.symm ▸ trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hrank : Module.finrank Ω⟮IsAbsolutelyIrreducible.coord hf 0⟯
      (IsAbsolutelyIrreducible.functionField hf) = 1 := by
    rw [← eLin.finrank_eq, Module.finrank_self]
  have hgon : IsAbsolutelyIrreducible.geometricGonality hf = 1 :=
    le_antisymm ((TauCeti.gonality_le_finrank (IsAbsolutelyIrreducible.isFunctionField hf)
      htr0).trans_eq hrank) (IsAbsolutelyIrreducible.one_le_geometricGonality hf)
  exact ⟨hgon, ((TauCeti.gonality_eq_one_iff_genus_eq_zero_and_exists_divisor_degree_eq_one
    (IsAbsolutelyIrreducible.isFunctionField hf)).mp hgon).1⟩

end PlaneCurveFunctionField

end PaperLib.MvPolynomial
