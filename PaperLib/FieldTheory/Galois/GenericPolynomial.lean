/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.PolynomialGaloisGroup

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Trace.Basic

/-!
# Parametric and Generic Polynomials over Rational Function Fields

This module develops parametric and generic polynomials in constructive inverse Galois theory
following Jensen, Ledet, and Yui (*Generic Polynomials: Constructive Aspects of the Inverse
Galois Problem*, Cambridge University Press, 2002): regularity, specialization, and base change
for polynomials over multivariate rational function fields; parametric and generic polynomials with
invariance under group isomorphisms and base change; the characteristic-free generic polynomial
$X^3 - t X^2 + (t - 3) X + 1$ for $C_3$; and characteristic-$2$ sharpness for $X^2 - t$.

## Main declarations

- `PaperLib.MvPolynomial.IsRegularAt`, `PaperLib.MvPolynomial.regularSubring`,
  `PaperLib.MvPolynomial.evalRegularHom`, `PaperLib.MvPolynomial.evalRatAt`,
  `PaperLib.MvPolynomial.fractionRingMap`: regularity, specialization, and base change for
  multivariate rational functions.
- `PaperLib.Polynomial.IsRegularAt`, `PaperLib.Polynomial.specializeRat`,
  `PaperLib.Polynomial.baseChangeRat`: regularity, specialization, and base change for polynomials
  with rational function coefficients.
- `PaperLib.Polynomial.IsParametricPoly`, `PaperLib.Polynomial.IsGenericPoly`,
  `PaperLib.Polynomial.IsGenericPoly.isParametricPoly`,
  `PaperLib.Polynomial.IsParametricPoly.congr_group`,
  `PaperLib.Polynomial.IsGenericPoly.congr_group`, `PaperLib.Polynomial.IsGenericPoly.baseChange`:
  parametric and generic polynomials and their invariance properties.
- `PaperLib.Polynomial.cyclicCubicPoly`, `PaperLib.Polynomial.cyclicCubicGeneric`,
  `PaperLib.Polynomial.irreducible_cyclicCubicGeneric`,
  `PaperLib.Polynomial.separable_cyclicCubicGeneric`,
  `PaperLib.Polynomial.nonempty_gal_cyclicCubicGeneric`,
  `PaperLib.Polynomial.isGenericPoly_cyclicCubic`: the universal characteristic-free generic
  polynomial for `Multiplicative (ZMod 3)`.
- `PaperLib.Polynomial.isGenericPoly_X_sq_sub_t`,
  `PaperLib.Polynomial.not_isParametricPoly_X_sq_sub_t_zmod_two`: genericity of $X^2 - t$ for
  `Multiplicative (ZMod 2)` away from characteristic $2$ and failure over `ZMod 2`.
-/

public section

universe u v v' w

open scoped Polynomial

namespace PaperLib.MvPolynomial

section Regularity

variable {K F ι : Type*} [Field K] [Field F] [Algebra K F]

/-- A multivariate rational function `r : FractionRing (MvPolynomial ι K)` is *regular* at `a`
if `r = algebraMap p / algebraMap q` for some `p, q : MvPolynomial ι K` with `aeval a q ≠ 0`. -/
def IsRegularAt (a : ι → F) (r : FractionRing (MvPolynomial ι K)) : Prop :=
  ∃ p q : MvPolynomial ι K,
    r = algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) p /
        algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) q ∧
      MvPolynomial.aeval a q ≠ 0

/-- Definitional unfolding of `PaperLib.MvPolynomial.IsRegularAt`. -/
lemma isRegularAt_def (a : ι → F) (r : FractionRing (MvPolynomial ι K)) :
    IsRegularAt a r ↔
      ∃ p q : MvPolynomial ι K,
        r = algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) p /
            algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) q ∧
          MvPolynomial.aeval a q ≠ 0 := by rfl

private lemma algebraMap_ne_zero_of_aeval_ne_zero {a : ι → F} {q : MvPolynomial ι K}
    (hq : MvPolynomial.aeval a q ≠ 0) :
    algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) q ≠ 0 := fun h ↦ by
  have hq0 : q = 0 := IsFractionRing.injective (MvPolynomial ι K)
    (FractionRing (MvPolynomial ι K)) (by rwa [map_zero])
  exact hq (by rw [hq0, map_zero])

private lemma aeval_div_eq_of_div_eq {a : ι → F} {p₁ q₁ p₂ q₂ : MvPolynomial ι K}
    (hq₁ : MvPolynomial.aeval a q₁ ≠ 0) (hq₂ : MvPolynomial.aeval a q₂ ≠ 0)
    (heq : algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) p₁ /
        algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) q₁ =
      algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) p₂ /
        algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) q₂) :
    MvPolynomial.aeval a p₁ / MvPolynomial.aeval a q₁ =
      MvPolynomial.aeval a p₂ / MvPolynomial.aeval a q₂ := by
  rw [div_eq_div_iff (algebraMap_ne_zero_of_aeval_ne_zero hq₁)
    (algebraMap_ne_zero_of_aeval_ne_zero hq₂), ← map_mul, ← map_mul] at heq
  have haev := congrArg (MvPolynomial.aeval a)
    (IsFractionRing.injective (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) heq)
  rw [map_mul, map_mul] at haev; exact (div_eq_div_iff hq₁ hq₂).mpr haev

/-- Every polynomial image `algebraMap _ _ p` is regular at every point `a : ι → F`. -/
@[simp]
lemma isRegularAt_algebraMap (a : ι → F) (p : MvPolynomial ι K) :
    IsRegularAt a (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) p) :=
  ⟨p, 1, by simp, by simp⟩

lemma isRegularAt_div (a : ι → F) (p : MvPolynomial ι K) {q : MvPolynomial ι K}
    (hq : MvPolynomial.aeval a q ≠ 0) :
    IsRegularAt a (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) p /
      algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) q) := ⟨p, q, rfl, hq⟩

@[simp]
lemma isRegularAt_zero (a : ι → F) : IsRegularAt a (0 : FractionRing (MvPolynomial ι K)) := by
  simpa using isRegularAt_algebraMap a (0 : MvPolynomial ι K)

@[simp]
lemma isRegularAt_one (a : ι → F) : IsRegularAt a (1 : FractionRing (MvPolynomial ι K)) := by
  simpa using isRegularAt_algebraMap a (1 : MvPolynomial ι K)

lemma IsRegularAt.neg {a : ι → F} {r : FractionRing (MvPolynomial ι K)}
    (hr : IsRegularAt a r) : IsRegularAt a (-r) := by
  obtain ⟨p, q, rfl, hq⟩ := hr; exact ⟨-p, q, by rw [map_neg, neg_div], hq⟩

lemma IsRegularAt.add {a : ι → F} {r s : FractionRing (MvPolynomial ι K)}
    (hr : IsRegularAt a r) (hs : IsRegularAt a s) : IsRegularAt a (r + s) := by
  obtain ⟨p₁, q₁, rfl, hq₁⟩ := hr; obtain ⟨p₂, q₂, rfl, hq₂⟩ := hs
  refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, ?_, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂⟩
  rw [div_add_div _ _ (algebraMap_ne_zero_of_aeval_ne_zero hq₁)
    (algebraMap_ne_zero_of_aeval_ne_zero hq₂), map_add, map_mul, map_mul, map_mul]; ring

lemma IsRegularAt.sub {a : ι → F} {r s : FractionRing (MvPolynomial ι K)}
    (hr : IsRegularAt a r) (hs : IsRegularAt a s) : IsRegularAt a (r - s) := by
  rw [sub_eq_add_neg]; exact hr.add hs.neg

lemma IsRegularAt.mul {a : ι → F} {r s : FractionRing (MvPolynomial ι K)}
    (hr : IsRegularAt a r) (hs : IsRegularAt a s) : IsRegularAt a (r * s) := by
  obtain ⟨p₁, q₁, rfl, hq₁⟩ := hr; obtain ⟨p₂, q₂, rfl, hq₂⟩ := hs
  exact ⟨p₁ * p₂, q₁ * q₂, by rw [div_mul_div_comm, map_mul, map_mul],
    by rw [map_mul]; exact mul_ne_zero hq₁ hq₂⟩

end Regularity

section RegularSubring

/-- The subring of `FractionRing (MvPolynomial ι K)` consisting of rational functions regular at
`a : ι → F`. -/
@[expose] def regularSubring (K : Type*) [Field K] {F : Type*} [Field F] [Algebra K F]
    {ι : Type*} (a : ι → F) : Subring (FractionRing (MvPolynomial ι K)) where
  carrier := {r | IsRegularAt a r}
  mul_mem' hr hs := hr.mul hs
  one_mem' := isRegularAt_one a
  add_mem' hr hs := hr.add hs
  zero_mem' := isRegularAt_zero a
  neg_mem' hr := hr.neg

/-- Membership in `PaperLib.MvPolynomial.regularSubring K a` is equivalent to
`PaperLib.MvPolynomial.IsRegularAt`. -/
@[simp, grind =]
lemma mem_regularSubring {K F ι : Type*} [Field K] [Field F] [Algebra K F]
    (a : ι → F) (r : FractionRing (MvPolynomial ι K)) :
    r ∈ regularSubring K a ↔ IsRegularAt a r := by rfl

private lemma aeval_choose_div_eq {K F ι : Type*} [Field K] [Field F] [Algebra K F]
    {a : ι → F} {r : FractionRing (MvPolynomial ι K)} (hr : IsRegularAt a r)
    {p q : MvPolynomial ι K} (hq : MvPolynomial.aeval a q ≠ 0)
    (heq : r = algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) p /
      algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) q) :
    MvPolynomial.aeval a hr.choose / MvPolynomial.aeval a hr.choose_spec.choose =
      MvPolynomial.aeval a p / MvPolynomial.aeval a q :=
  aeval_div_eq_of_div_eq hr.choose_spec.choose_spec.2 hq
    (hr.choose_spec.choose_spec.1.symm.trans heq)

/-- The canonical ring homomorphism evaluating elements of
`PaperLib.MvPolynomial.regularSubring K a` at `a : ι → F`. -/
noncomputable def evalRegularHom (K : Type*) [Field K] {F : Type*} [Field F] [Algebra K F]
    {ι : Type*} (a : ι → F) : regularSubring K a →+* F where
  toFun r := MvPolynomial.aeval a r.2.choose / MvPolynomial.aeval a r.2.choose_spec.choose
  map_one' := by
    simpa using aeval_choose_div_eq (1 : regularSubring K a).2 (p := 1) (q := 1) (by simp) (by simp)
  map_mul' x y := by
    obtain ⟨p₁, q₁, hx, hq₁⟩ := x.2; obtain ⟨p₂, q₂, hy, hq₂⟩ := y.2
    have hxy : (x * y : regularSubring K a).1 =
        algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (p₁ * p₂) /
          algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (q₁ * q₂) := by
      change x.1 * y.1 = _; rw [hx, hy, div_mul_div_comm, map_mul, map_mul]
    rw [aeval_choose_div_eq (x * y).2 (by rw [map_mul]; exact mul_ne_zero hq₁ hq₂) hxy,
      aeval_choose_div_eq x.2 hq₁ hx, aeval_choose_div_eq y.2 hq₂ hy, map_mul, map_mul,
      div_mul_div_comm]
  map_zero' := by
    simpa using aeval_choose_div_eq (0 : regularSubring K a).2 (p := 0) (q := 1) (by simp) (by simp)
  map_add' x y := by
    obtain ⟨p₁, q₁, hx, hq₁⟩ := x.2; obtain ⟨p₂, q₂, hy, hq₂⟩ := y.2
    have hxy : (x + y : regularSubring K a).1 =
        algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (p₁ * q₂ + p₂ * q₁) /
          algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (q₁ * q₂) := by
      change x.1 + y.1 = _
      rw [hx, hy, div_add_div _ _ (algebraMap_ne_zero_of_aeval_ne_zero hq₁)
        (algebraMap_ne_zero_of_aeval_ne_zero hq₂), map_add, map_mul, map_mul, map_mul]; ring
    rw [aeval_choose_div_eq (x + y).2 (by rw [map_mul]; exact mul_ne_zero hq₁ hq₂) hxy,
      aeval_choose_div_eq x.2 hq₁ hx, aeval_choose_div_eq y.2 hq₂ hy, map_add, map_mul, map_mul,
      map_mul, div_add_div _ _ hq₁ hq₂]; ring

end RegularSubring

section EvalRat

variable {K F ι : Type*} [Field K] [Field F] [Algebra K F]

/-- Evaluation of `PaperLib.MvPolynomial.evalRegularHom` on `p / q` with `aeval a q ≠ 0`. -/
lemma evalRegularHom_mk_div (a : ι → F) {r : FractionRing (MvPolynomial ι K)}
    (hr : IsRegularAt a r) {p q : MvPolynomial ι K} (hq : MvPolynomial.aeval a q ≠ 0)
    (heq : r = algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) p /
      algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) q) :
    evalRegularHom K a ⟨r, hr⟩ = MvPolynomial.aeval a p / MvPolynomial.aeval a q :=
  aeval_choose_div_eq hr hq heq

/-- On polynomial elements, `PaperLib.MvPolynomial.evalRegularHom` coincides with
`MvPolynomial.aeval a`. -/
@[simp]
lemma evalRegularHom_algebraMap (a : ι → F) (p : MvPolynomial ι K) :
    evalRegularHom K a ⟨algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) p,
      isRegularAt_algebraMap a p⟩ = MvPolynomial.aeval a p := by
  rw [evalRegularHom_mk_div a _ (p := p) (q := 1) (by simp) (by simp)]; simp

/-- Extended evaluation of `r : FractionRing (MvPolynomial ι K)` at `a : ι → F`, equal to
`evalRegularHom K a ⟨r, hr⟩` when `r` is regular at `a` and `0` otherwise. -/
noncomputable def evalRatAt (a : ι → F) (r : FractionRing (MvPolynomial ι K)) : F := by
  classical exact if hr : IsRegularAt a r then evalRegularHom K a ⟨r, hr⟩ else 0

private lemma evalRatAt_def (a : ι → F) (r : FractionRing (MvPolynomial ι K)) :
    evalRatAt a r = @dite F (IsRegularAt a r) (Classical.propDecidable _)
      (fun hr ↦ evalRegularHom K a ⟨r, hr⟩) (fun _ ↦ 0) := by rfl

lemma evalRatAt_of_isRegularAt {a : ι → F} {r : FractionRing (MvPolynomial ι K)}
    (hr : IsRegularAt a r) : evalRatAt a r = evalRegularHom K a ⟨r, hr⟩ := by
  classical simp [evalRatAt, hr]

lemma evalRatAt_of_not_isRegularAt {a : ι → F} {r : FractionRing (MvPolynomial ι K)}
    (hr : ¬ IsRegularAt a r) : evalRatAt a r = 0 := by classical simp [evalRatAt, hr]

@[simp]
lemma evalRatAt_algebraMap (a : ι → F) (p : MvPolynomial ι K) :
    evalRatAt a (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) p) =
      MvPolynomial.aeval a p := by
  rw [evalRatAt_of_isRegularAt (isRegularAt_algebraMap a p), evalRegularHom_algebraMap]

@[simp]
lemma evalRatAt_div (a : ι → F) (p : MvPolynomial ι K) {q : MvPolynomial ι K}
    (hq : MvPolynomial.aeval a q ≠ 0) :
    evalRatAt a (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) p /
      algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) q) =
      MvPolynomial.aeval a p / MvPolynomial.aeval a q := by
  rw [evalRatAt_of_isRegularAt (isRegularAt_div a p hq)]; exact evalRegularHom_mk_div a _ hq rfl

@[simp]
lemma evalRatAt_zero (a : ι → F) : evalRatAt a (0 : FractionRing (MvPolynomial ι K)) = 0 := by
  rw [evalRatAt_of_isRegularAt (isRegularAt_zero a)]; exact map_zero (evalRegularHom K a)

@[simp]
lemma evalRatAt_one (a : ι → F) : evalRatAt a (1 : FractionRing (MvPolynomial ι K)) = 1 := by
  rw [evalRatAt_of_isRegularAt (isRegularAt_one a)]; exact map_one (evalRegularHom K a)

@[simp]
lemma evalRatAt_add {a : ι → F} {r s : FractionRing (MvPolynomial ι K)}
    (hr : IsRegularAt a r) (hs : IsRegularAt a s) :
    evalRatAt a (r + s) = evalRatAt a r + evalRatAt a s := by
  rw [evalRatAt_of_isRegularAt (hr.add hs), evalRatAt_of_isRegularAt hr,
    evalRatAt_of_isRegularAt hs, ← map_add (evalRegularHom K a) ⟨r, hr⟩ ⟨s, hs⟩]
  exact congrArg (evalRegularHom K a) (Subtype.ext rfl)

@[simp]
lemma evalRatAt_mul {a : ι → F} {r s : FractionRing (MvPolynomial ι K)}
    (hr : IsRegularAt a r) (hs : IsRegularAt a s) :
    evalRatAt a (r * s) = evalRatAt a r * evalRatAt a s := by
  rw [evalRatAt_of_isRegularAt (hr.mul hs), evalRatAt_of_isRegularAt hr,
    evalRatAt_of_isRegularAt hs, ← map_mul (evalRegularHom K a) ⟨r, hr⟩ ⟨s, hs⟩]
  exact congrArg (evalRegularHom K a) (Subtype.ext rfl)

@[simp]
lemma evalRatAt_neg {a : ι → F} {r : FractionRing (MvPolynomial ι K)}
    (hr : IsRegularAt a r) : evalRatAt a (-r) = -evalRatAt a r := by
  rw [evalRatAt_of_isRegularAt hr.neg, evalRatAt_of_isRegularAt hr,
    ← map_neg (evalRegularHom K a) ⟨r, hr⟩]
  exact congrArg (evalRegularHom K a) (Subtype.ext rfl)

@[simp]
lemma evalRatAt_sub {a : ι → F} {r s : FractionRing (MvPolynomial ι K)}
    (hr : IsRegularAt a r) (hs : IsRegularAt a s) :
    evalRatAt a (r - s) = evalRatAt a r - evalRatAt a s := by
  rw [evalRatAt_of_isRegularAt (hr.sub hs), evalRatAt_of_isRegularAt hr,
    evalRatAt_of_isRegularAt hs, ← map_sub (evalRegularHom K a) ⟨r, hr⟩ ⟨s, hs⟩]
  exact congrArg (evalRegularHom K a) (Subtype.ext rfl)

end EvalRat

section BaseChange

open _root_.MvPolynomial

/-- Canonical ring homomorphism between multivariate rational function fields induced by
`Algebra K F`. -/
noncomputable def fractionRingMap (K F : Type*) [Field K] [Field F] [Algebra K F] (ι : Type*) :
    FractionRing (MvPolynomial ι K) →+* FractionRing (MvPolynomial ι F) :=
  IsFractionRing.map (A := MvPolynomial ι K) (B := MvPolynomial ι F)
    (K := FractionRing (MvPolynomial ι K)) (L := FractionRing (MvPolynomial ι F))
    (j := MvPolynomial.map (algebraMap K F))
    (MvPolynomial.map_injective (algebraMap K F) (algebraMap K F).injective)

/-- Definitional unfolding of `PaperLib.MvPolynomial.fractionRingMap`. -/
lemma fractionRingMap_def (K F : Type*) [Field K] [Field F] [Algebra K F] (ι : Type*) :
    fractionRingMap K F ι =
      IsFractionRing.map (A := MvPolynomial ι K) (B := MvPolynomial ι F)
        (K := FractionRing (MvPolynomial ι K)) (L := FractionRing (MvPolynomial ι F))
        (j := MvPolynomial.map (algebraMap K F))
        (MvPolynomial.map_injective (algebraMap K F) (algebraMap K F).injective) := by rfl

/-- On polynomial elements, `PaperLib.MvPolynomial.fractionRingMap` coincides with
`MvPolynomial.map`. -/
@[simp, grind =]
lemma fractionRingMap_algebraMap (K F : Type*) [Field K] [Field F] [Algebra K F] (ι : Type*)
    (p : MvPolynomial ι K) :
    fractionRingMap K F ι
        (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) p) =
      algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F))
        (MvPolynomial.map (algebraMap K F) p) := by
  rw [fractionRingMap_def, IsFractionRing.map, IsLocalization.map_eq]

/-- Base change along the identity extension is the identity ring homomorphism. -/
@[simp]
lemma fractionRingMap_id (K : Type*) [Field K] (ι : Type*) :
    fractionRingMap K K ι = RingHom.id (FractionRing (MvPolynomial ι K)) := by
  ext r; obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι K) r
  simp [MvPolynomial.map_id]

/-- Base change of multivariate rational function fields is functorial in field towers. -/
lemma fractionRingMap_comp (K F E : Type*) [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E] (ι : Type*) :
    (fractionRingMap F E ι).comp (fractionRingMap K F ι) = fractionRingMap K E ι := by
  ext r; obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι K) r
  simp [MvPolynomial.map_map, IsScalarTower.algebraMap_eq K F E]

private noncomputable def mapCoeffLinear {K F ι : Type*} [Field K] [Field F] [Algebra K F]
    (φ : F →ₗ[K] K) : MvPolynomial ι F →ₗ[K] MvPolynomial ι K where
  toFun p := AddMonoidAlgebra.ofCoeff (AddMonoidAlgebra.coeff p |>.mapRange φ (map_zero φ))
  map_add' p q := by
    ext d; change φ ((AddMonoidAlgebra.coeff (p + q)) d) = _
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]; rfl
  map_smul' c p := by
    ext d; change φ ((c • p).coeff d) = c * φ (p.coeff d)
    rw [coeff_smul, map_smul, smul_eq_mul]

private lemma mapCoeffLinear_map_mul {K F ι : Type*} [Field K] [Field F] [Algebra K F]
    (φ : F →ₗ[K] K) (p : MvPolynomial ι K) (q : MvPolynomial ι F) :
    mapCoeffLinear φ (MvPolynomial.map (algebraMap K F) p * q) = p * mapCoeffLinear φ q := by
  have hmono : ∀ (m : ι →₀ ℕ) (x : F),
      mapCoeffLinear φ (MvPolynomial.monomial m x) = MvPolynomial.monomial m (φ x) := fun m x ↦ by
    ext d
    classical
    change φ ((MvPolynomial.monomial m x).coeff d) = _
    rw [coeff_monomial, coeff_monomial]; split_ifs <;> simp
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    induction q using MvPolynomial.induction_on' with
    | monomial e x =>
      rw [map_monomial, monomial_mul_monomial, hmono, hmono, monomial_mul_monomial,
        ← Algebra.smul_def, map_smul, smul_eq_mul]
    | add q₁ q₂ hq₁ hq₂ => rw [mul_add, map_add, map_add, mul_add, hq₁, hq₂]
  | add p₁ p₂ hp₁ hp₂ => rw [map_add, add_mul, map_add, add_mul, hp₁, hp₂]

/-- Regularity at `a : ι → E` in a tower `K → F → E` is invariant under base change. -/
@[simp]
lemma isRegularAt_fractionRingMap_iff {K F E ι : Type*} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    (a : ι → E) (r : FractionRing (MvPolynomial ι K)) :
    IsRegularAt a (fractionRingMap K F ι r) ↔ IsRegularAt a r := by
  refine ⟨fun ⟨P', Q', hPQ', hQ'a⟩ ↦ ?_, fun ⟨p, q, hr, hqa⟩ ↦
    ⟨MvPolynomial.map (algebraMap K F) p, MvPolynomial.map (algebraMap K F) q,
      by rw [hr, map_div₀, fractionRingMap_algebraMap, fractionRingMap_algebraMap],
      by rwa [MvPolynomial.aeval_map_algebraMap]⟩⟩
  obtain ⟨p, q, hq0, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι K) r
  have hq_ne : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq0
  have hqF_ne : algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F))
      (MvPolynomial.map (algebraMap K F) q) ≠ 0 := fun h ↦ by
    have h1 : MvPolynomial.map (algebraMap K F) q = 0 :=
      IsFractionRing.injective (MvPolynomial ι F) (FractionRing (MvPolynomial ι F))
        (by rwa [map_zero])
    exact hq_ne (MvPolynomial.map_injective (algebraMap K F) (algebraMap K F).injective
      (by rwa [map_zero]))
  rw [map_div₀, fractionRingMap_algebraMap, fractionRingMap_algebraMap,
    div_eq_div_iff hqF_ne (algebraMap_ne_zero_of_aeval_ne_zero hQ'a), ← map_mul, ← map_mul] at hPQ'
  have hrel := IsFractionRing.injective (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)) hPQ'
  classical
  let b := Module.Basis.ofVectorSpace K F
  let s : Finset (Module.Basis.ofVectorSpaceIndex K F) :=
    Q'.support.biUnion fun m ↦ (b.repr (Q'.coeff m)).support
  have hQ'_decomp : Q' = ∑ k ∈ s, MvPolynomial.C (b k) *
      MvPolynomial.map (algebraMap K F) (mapCoeffLinear (b.coord k) Q') := by
    ext m; rw [coeff_sum]; simp_rw [coeff_C_mul, coeff_map]
    have hsum : Q'.coeff m = ∑ k ∈ (b.repr (Q'.coeff m)).support,
        (b.repr (Q'.coeff m) k) • b k := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
        (b.linearCombination_repr (Q'.coeff m)).symm
    have hsub : (b.repr (Q'.coeff m)).support ⊆ s := by
      by_cases hm : m ∈ Q'.support
      · exact Finset.subset_biUnion_of_mem (fun m ↦ (b.repr (Q'.coeff m)).support) hm
      · simp [notMem_support_iff.mp hm]
    rw [hsum, ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      change _ = b k * (algebraMap K F) (b.coord k (Q'.coeff m))
      rw [Module.Basis.coord_apply, mul_comm, Algebra.smul_def]
    · intro k _ hk; change b k * (algebraMap K F) (b.coord k (Q'.coeff m)) = 0
      rw [Module.Basis.coord_apply, Finsupp.notMem_support_iff.mp hk, map_zero, mul_zero]
  have hexists : ∃ k ∈ s, MvPolynomial.aeval a (mapCoeffLinear (b.coord k) Q') ≠ 0 := by
    by_contra hall; push Not at hall; apply hQ'a; rw [hQ'_decomp, map_sum]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [map_mul, MvPolynomial.aeval_map_algebraMap, hall k hk, mul_zero]
  obtain ⟨k, -, hk_ne⟩ := hexists
  have hrel_k := congrArg (mapCoeffLinear (b.coord k)) hrel
  rw [mapCoeffLinear_map_mul, mul_comm P', mapCoeffLinear_map_mul, mul_comm q] at hrel_k
  have hqK_ne : algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) q ≠ 0 := fun h ↦
    hq_ne (IsFractionRing.injective (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))
      (by rwa [map_zero]))
  exact ⟨mapCoeffLinear (b.coord k) P', mapCoeffLinear (b.coord k) Q',
    by rw [div_eq_div_iff hqK_ne (algebraMap_ne_zero_of_aeval_ne_zero hk_ne), ← map_mul, ← map_mul,
      hrel_k], hk_ne⟩

/-- Extended evaluation `PaperLib.MvPolynomial.evalRatAt` is invariant under base change. -/
@[simp]
lemma evalRatAt_fractionRingMap {K F E ι : Type*} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    (a : ι → E) (r : FractionRing (MvPolynomial ι K)) :
    evalRatAt a (fractionRingMap K F ι r) = evalRatAt a r := by
  by_cases hr : IsRegularAt a r
  · obtain ⟨p, q, rfl, hqa⟩ := hr
    rw [map_div₀, fractionRingMap_algebraMap, fractionRingMap_algebraMap,
      evalRatAt_div a _ (by rwa [MvPolynomial.aeval_map_algebraMap]), evalRatAt_div a _ hqa,
      MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_map_algebraMap]
  · rw [evalRatAt_of_not_isRegularAt (by rwa [isRegularAt_fractionRingMap_iff]),
      evalRatAt_of_not_isRegularAt hr]

end BaseChange

end PaperLib.MvPolynomial

open Polynomial

namespace PaperLib.Polynomial

section Specialization

variable {K F ι : Type*} [Field K] [Field F] [Algebra K F]

/-- A polynomial `P` over `FractionRing (MvPolynomial ι K)` is *regular* at `a : ι → F` if every
coefficient of `P` is regular at `a`. -/
def IsRegularAt (a : ι → F) (P : (FractionRing (MvPolynomial ι K))[X]) : Prop :=
  ∀ i : ℕ, MvPolynomial.IsRegularAt a (P.coeff i)

/-- Definitional unfolding of `PaperLib.Polynomial.IsRegularAt`. -/
lemma isRegularAt_def (a : ι → F) (P : (FractionRing (MvPolynomial ι K))[X]) :
    IsRegularAt a P ↔ ∀ i : ℕ, MvPolynomial.IsRegularAt a (P.coeff i) := by rfl

/-- Coefficientwise specialization of `P : (FractionRing (MvPolynomial ι K))[X]` at `a : ι → F`. -/
noncomputable def specializeRat (a : ι → F) (P : (FractionRing (MvPolynomial ι K))[X]) : F[X] :=
  AddMonoidAlgebra.ofCoeff (AddMonoidAlgebra.coeff P |>.mapRange
    (MvPolynomial.evalRatAt a) (MvPolynomial.evalRatAt_zero a))

private lemma specializeRat_def (a : ι → F) (P : (FractionRing (MvPolynomial ι K))[X]) :
    specializeRat a P = AddMonoidAlgebra.ofCoeff (AddMonoidAlgebra.coeff P |>.mapRange
      (MvPolynomial.evalRatAt a) (MvPolynomial.evalRatAt_zero a)) := by
  rfl

/-- The `n`-th coefficient of `specializeRat a P` is
`PaperLib.MvPolynomial.evalRatAt a (P.coeff n)`. -/
@[simp]
lemma coeff_specializeRat (a : ι → F) (P : (FractionRing (MvPolynomial ι K))[X]) (n : ℕ) :
    (specializeRat a P).coeff n = MvPolynomial.evalRatAt a (P.coeff n) := by rfl

@[simp]
lemma isRegularAt_map_algebraMap (a : ι → F) (P : (MvPolynomial ι K)[X]) :
    IsRegularAt a (P.map (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)))) :=
  fun i ↦ by rw [coeff_map]; exact MvPolynomial.isRegularAt_algebraMap a (P.coeff i)

/-- Specializing an integral-parameter polynomial mapped into `FractionRing (MvPolynomial ι K)`
coincides with coefficientwise application of `MvPolynomial.aeval a`. -/
@[simp]
lemma specializeRat_map_algebraMap (a : ι → F) (P : (MvPolynomial ι K)[X]) :
    specializeRat a (P.map (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)))) =
      P.map (MvPolynomial.aeval a).toRingHom := by
  ext n; rw [coeff_specializeRat, coeff_map, coeff_map, MvPolynomial.evalRatAt_algebraMap]; rfl

@[simp]
lemma isRegularAt_zero (a : ι → F) :
    IsRegularAt a (0 : (FractionRing (MvPolynomial ι K))[X]) := fun _ ↦ by simp

@[simp]
lemma isRegularAt_one (a : ι → F) :
    IsRegularAt a (1 : (FractionRing (MvPolynomial ι K))[X]) := fun i ↦ by
  by_cases hi : i = 0 <;> simp [coeff_one, hi]

@[simp]
lemma isRegularAt_X (a : ι → F) :
    IsRegularAt a (X : (FractionRing (MvPolynomial ι K))[X]) := fun i ↦ by
  by_cases hi : i = 1
  · subst hi; simp
  · simp [coeff_X, Ne.symm hi]

@[simp]
lemma isRegularAt_C (a : ι → F) (r : FractionRing (MvPolynomial ι K)) :
    IsRegularAt a (C r) ↔ MvPolynomial.IsRegularAt a r :=
  ⟨fun h ↦ by simpa using h 0, fun hr i ↦ by by_cases hi : i = 0 <;> simp [coeff_C, hi, hr]⟩

@[simp]
lemma specializeRat_zero (a : ι → F) :
    specializeRat a (0 : (FractionRing (MvPolynomial ι K))[X]) = 0 := by ext n; simp

@[simp]
lemma specializeRat_one (a : ι → F) :
    specializeRat a (1 : (FractionRing (MvPolynomial ι K))[X]) = 1 := by
  ext n; by_cases hn : n = 0 <;> simp [coeff_one, hn]

@[simp]
lemma specializeRat_X (a : ι → F) :
    specializeRat a (X : (FractionRing (MvPolynomial ι K))[X]) = X := by
  ext n; by_cases hn : n = 1
  · subst hn; simp
  · simp [coeff_X, Ne.symm hn]

@[simp]
lemma specializeRat_C (a : ι → F) (r : FractionRing (MvPolynomial ι K)) :
    specializeRat a (C r) = C (MvPolynomial.evalRatAt a r) := by
  ext n; by_cases hn : n = 0 <;> simp [coeff_C, hn]

private noncomputable def liftRegularPoly {a : ι → F}
    {P : (FractionRing (MvPolynomial ι K))[X]} (hP : IsRegularAt a P) :
    (MvPolynomial.regularSubring K a)[X] :=
  AddMonoidAlgebra.ofCoeff
    { support := P.support, toFun := fun n ↦ ⟨P.coeff n, hP n⟩,
      mem_support_toFun := fun n ↦ by simp [Subtype.ext_iff] }

private lemma liftRegularPoly_map_subtype {a : ι → F}
    {P : (FractionRing (MvPolynomial ι K))[X]} (hP : IsRegularAt a P) :
    (liftRegularPoly hP).map (MvPolynomial.regularSubring K a).subtype = P := by
  ext n; rw [coeff_map]; rfl

private lemma liftRegularPoly_map_eval {a : ι → F}
    {P : (FractionRing (MvPolynomial ι K))[X]} (hP : IsRegularAt a P) :
    (liftRegularPoly hP).map (MvPolynomial.evalRegularHom K a) = specializeRat a P := by
  ext n; rw [coeff_map, coeff_specializeRat, MvPolynomial.evalRatAt_of_isRegularAt (hP n)]; rfl

lemma IsRegularAt.neg {a : ι → F} {P : (FractionRing (MvPolynomial ι K))[X]}
    (hP : IsRegularAt a P) : IsRegularAt a (-P) := fun i ↦ by rw [coeff_neg]; exact (hP i).neg

lemma IsRegularAt.add {a : ι → F} {P Q : (FractionRing (MvPolynomial ι K))[X]}
    (hP : IsRegularAt a P) (hQ : IsRegularAt a Q) : IsRegularAt a (P + Q) :=
  fun i ↦ by rw [coeff_add]; exact (hP i).add (hQ i)

lemma IsRegularAt.sub {a : ι → F} {P Q : (FractionRing (MvPolynomial ι K))[X]}
    (hP : IsRegularAt a P) (hQ : IsRegularAt a Q) : IsRegularAt a (P - Q) :=
  fun i ↦ by rw [coeff_sub]; exact (hP i).sub (hQ i)

lemma IsRegularAt.mul {a : ι → F} {P Q : (FractionRing (MvPolynomial ι K))[X]}
    (hP : IsRegularAt a P) (hQ : IsRegularAt a Q) : IsRegularAt a (P * Q) := fun i ↦ by
  have hmul : P * Q =
      (liftRegularPoly hP * liftRegularPoly hQ).map (MvPolynomial.regularSubring K a).subtype := by
    rw [Polynomial.map_mul, liftRegularPoly_map_subtype, liftRegularPoly_map_subtype]
  rw [hmul, coeff_map]; exact ((liftRegularPoly hP * liftRegularPoly hQ).coeff i).2

@[simp]
lemma specializeRat_neg {a : ι → F} {P : (FractionRing (MvPolynomial ι K))[X]}
    (hP : IsRegularAt a P) : specializeRat a (-P) = -specializeRat a P := by
  ext n; rw [coeff_specializeRat, coeff_neg, coeff_neg, coeff_specializeRat,
    MvPolynomial.evalRatAt_neg (hP n)]

@[simp]
lemma specializeRat_add {a : ι → F} {P Q : (FractionRing (MvPolynomial ι K))[X]}
    (hP : IsRegularAt a P) (hQ : IsRegularAt a Q) :
    specializeRat a (P + Q) = specializeRat a P + specializeRat a Q := by
  ext n; rw [coeff_specializeRat, coeff_add, coeff_add, coeff_specializeRat, coeff_specializeRat,
    MvPolynomial.evalRatAt_add (hP n) (hQ n)]

@[simp]
lemma specializeRat_sub {a : ι → F} {P Q : (FractionRing (MvPolynomial ι K))[X]}
    (hP : IsRegularAt a P) (hQ : IsRegularAt a Q) :
    specializeRat a (P - Q) = specializeRat a P - specializeRat a Q := by
  ext n; rw [coeff_specializeRat, coeff_sub, coeff_sub, coeff_specializeRat, coeff_specializeRat,
    MvPolynomial.evalRatAt_sub (hP n) (hQ n)]

@[simp]
lemma specializeRat_mul {a : ι → F} {P Q : (FractionRing (MvPolynomial ι K))[X]}
    (hP : IsRegularAt a P) (hQ : IsRegularAt a Q) :
    specializeRat a (P * Q) = specializeRat a P * specializeRat a Q := by
  have hlift : liftRegularPoly (hP.mul hQ) = liftRegularPoly hP * liftRegularPoly hQ :=
    Polynomial.map_injective (MvPolynomial.regularSubring K a).subtype Subtype.val_injective (by
      rw [Polynomial.map_mul, liftRegularPoly_map_subtype, liftRegularPoly_map_subtype,
        liftRegularPoly_map_subtype])
  rw [← liftRegularPoly_map_eval (hP.mul hQ), hlift, Polynomial.map_mul, liftRegularPoly_map_eval,
    liftRegularPoly_map_eval]

end Specialization

section BaseChange

/-- Canonical base change of a rational-function polynomial to an extension field `F / K`. -/
noncomputable def baseChangeRat {K ι : Type*} [Field K] (F : Type*) [Field F] [Algebra K F]
    (P : (FractionRing (MvPolynomial ι K))[X]) : (FractionRing (MvPolynomial ι F))[X] :=
  P.map (MvPolynomial.fractionRingMap K F ι)

/-- Definitional unfolding of `PaperLib.Polynomial.baseChangeRat`. -/
lemma baseChangeRat_def {K ι : Type*} [Field K] (F : Type*) [Field F] [Algebra K F]
    (P : (FractionRing (MvPolynomial ι K))[X]) :
    baseChangeRat F P = P.map (MvPolynomial.fractionRingMap K F ι) := by rfl

/-- Base change to the same base field is the identity. -/
@[simp]
lemma baseChangeRat_id {K ι : Type*} [Field K] (P : (FractionRing (MvPolynomial ι K))[X]) :
    baseChangeRat K P = P := by
  rw [baseChangeRat_def, MvPolynomial.fractionRingMap_id, Polynomial.map_id]

/-- Base change of rational-function polynomials is functorial in field towers. -/
lemma baseChangeRat_comp {K ι : Type*} [Field K] (F E : Type*) [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    (P : (FractionRing (MvPolynomial ι K))[X]) :
    baseChangeRat E (baseChangeRat F P) = baseChangeRat E P := by
  rw [baseChangeRat_def, baseChangeRat_def, baseChangeRat_def, Polynomial.map_map,
    MvPolynomial.fractionRingMap_comp]

/-- Regularity of a rational-function polynomial at `a : ι → E` is invariant under base change. -/
@[simp]
lemma isRegularAt_baseChangeRat_iff {K F E ι : Type*} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    (a : ι → E) (P : (FractionRing (MvPolynomial ι K))[X]) :
    IsRegularAt a (baseChangeRat F P) ↔ IsRegularAt a P := by
  simp only [IsRegularAt, baseChangeRat_def, coeff_map,
    MvPolynomial.isRegularAt_fractionRingMap_iff]

/-- Specialization commutes with canonical base change of rational-function polynomials. -/
@[simp]
lemma specializeRat_baseChangeRat {K F E ι : Type*} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    (a : ι → E) (P : (FractionRing (MvPolynomial ι K))[X]) :
    specializeRat a (baseChangeRat F P) = specializeRat a P := by
  ext n; rw [coeff_specializeRat, baseChangeRat_def, coeff_map,
    MvPolynomial.evalRatAt_fractionRingMap, coeff_specializeRat]

end BaseChange

section ParametricAndGeneric

/-- A polynomial `P` over `FractionRing (MvPolynomial ι K)` is *parametric* for `G` over `K`
(following Jensen–Ledet–Yui) if `P` is separable, has Galois group isomorphic to `G`, and every
finite Galois extension `L / K` with Galois group isomorphic to `G` is `K`-isomorphic to the
splitting field of a regular specialization `specializeRat a P`. -/
def IsParametricPoly (K : Type u) [Field K] {ι : Type w} (G : Type v) [Group G]
    (P : (FractionRing (MvPolynomial ι K))[X]) : Prop :=
  P.Separable ∧ Nonempty (P.Gal ≃* G) ∧
    ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L],
      Nonempty ((L ≃ₐ[K] L) ≃* G) →
        ∃ a : ι → K, IsRegularAt a P ∧ Nonempty (L ≃ₐ[K] (specializeRat a P).SplittingField)

/-- Definitional unfolding of `PaperLib.Polynomial.IsParametricPoly`. -/
lemma isParametricPoly_def (K : Type u) [Field K] {ι : Type w} (G : Type v) [Group G]
    (P : (FractionRing (MvPolynomial ι K))[X]) :
    IsParametricPoly K G P ↔
      P.Separable ∧ Nonempty (P.Gal ≃* G) ∧
        ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L],
          Nonempty ((L ≃ₐ[K] L) ≃* G) →
            ∃ a : ι → K, IsRegularAt a P ∧
              Nonempty (L ≃ₐ[K] (specializeRat a P).SplittingField) := by rfl

/-- A polynomial `P` over `FractionRing (MvPolynomial ι K)` is *generic* for `G` over `K` if for
every field extension `F / K`, `baseChangeRat F P` is parametric for `G` over `F`. -/
def IsGenericPoly (K : Type u) [Field K] {ι : Type w} (G : Type v) [Group G]
    (P : (FractionRing (MvPolynomial ι K))[X]) : Prop :=
  ∀ (F : Type u) [Field F] [Algebra K F], IsParametricPoly F G (baseChangeRat F P)

/-- Definitional unfolding of `PaperLib.Polynomial.IsGenericPoly`. -/
lemma isGenericPoly_def (K : Type u) [Field K] {ι : Type w} (G : Type v) [Group G]
    (P : (FractionRing (MvPolynomial ι K))[X]) :
    IsGenericPoly K G P ↔
      ∀ (F : Type u) [Field F] [Algebra K F], IsParametricPoly F G (baseChangeRat F P) := by rfl

/-- Every generic polynomial for `G` over `K` is parametric for `G` over `K`. -/
theorem IsGenericPoly.isParametricPoly {K : Type u} [Field K] {ι : Type w} {G : Type v} [Group G]
    {P : (FractionRing (MvPolynomial ι K))[X]} (h : IsGenericPoly K G P) :
    IsParametricPoly K G P := by simpa only [baseChangeRat_id] using h K

/-- Parametricity is invariant under isomorphism of the target group. -/
theorem IsParametricPoly.congr_group {K : Type u} [Field K] {ι : Type w}
    {G : Type v} [Group G] {H : Type v'} [Group H]
    {P : (FractionRing (MvPolynomial ι K))[X]} (h : IsParametricPoly K G P) (e : G ≃* H) :
    IsParametricPoly K H P := by
  exact ⟨h.1, h.2.1.map fun φ ↦ φ.trans e,
    fun L _ _ _ _ hL ↦ h.2.2 L (hL.map fun ψ ↦ ψ.trans e.symm)⟩

/-- Genericity is invariant under isomorphism of the target group. -/
theorem IsGenericPoly.congr_group {K : Type u} [Field K] {ι : Type w}
    {G : Type v} [Group G] {H : Type v'} [Group H]
    {P : (FractionRing (MvPolynomial ι K))[X]} (h : IsGenericPoly K G P) (e : G ≃* H) :
    IsGenericPoly K H P := by
  exact fun F _ _ ↦ (h F).congr_group e

/-- Genericity is preserved under base change along any field extension `F / K`. -/
theorem IsGenericPoly.baseChange {K : Type u} [Field K] {ι : Type w} {G : Type v} [Group G]
    {P : (FractionRing (MvPolynomial ι K))[X]} (h : IsGenericPoly K G P)
    (F : Type u) [Field F] [Algebra K F] :
    IsGenericPoly F G (baseChangeRat F P) := by
  intro E _ _
  let _ : Algebra K E := RingHom.toAlgebra ((algebraMap F E).comp (algebraMap K F))
  have _ : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq' rfl
  rw [baseChangeRat_comp F E P]; exact h E

end ParametricAndGeneric

section SharedHelpers

private noncomputable def fracFinOneEquiv (F : Type*) [Field F] :
    FractionRing (MvPolynomial (Fin 1) F) ≃+* FractionRing F[X] :=
  IsFractionRing.ringEquivOfRingEquiv (MvPolynomial.uniqueAlgEquiv F (Fin 1)).toRingEquiv

private lemma fracFinOneEquiv_X (F : Type*) [Field F] :
    fracFinOneEquiv F (algebraMap (MvPolynomial (Fin 1) F)
        (FractionRing (MvPolynomial (Fin 1) F)) (MvPolynomial.X 0)) =
      algebraMap F[X] (FractionRing F[X]) X := by
  rw [fracFinOneEquiv, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  congr 1; change (MvPolynomial.uniqueAlgEquiv F (Fin 1)) (MvPolynomial.X 0) = X
  simp [MvPolynomial.uniqueAlgEquiv_apply]

private lemma irreducible_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    {x : R} (h : Irreducible (e x)) : Irreducible x :=
  ⟨fun hu ↦ h.1 (hu.map e.toMonoidHom), fun a b hab ↦ by
    rcases h.isUnit_or_isUnit (by rw [hab, map_mul]) with ha | hb
    · left; exact (e.symm_apply_apply a) ▸ ha.map e.symm.toMonoidHom
    · right; exact (e.symm_apply_apply b) ▸ hb.map e.symm.toMonoidHom⟩

private lemma nonempty_gal_zmod_of_adjoinRoot {K_t : Type*} [Field K_t] {P : K_t[X]} {p : ℕ}
    [Fact p.Prime] (hP_irr : Irreducible P) (hP_sep : P.Separable) (hdeg : P.natDegree = p)
    (hsplits : (P.map (algebraMap K_t (AdjoinRoot P))).Splits) :
    Nonempty (P.Gal ≃* Multiplicative (ZMod p)) := by
  have _ : Fact (Irreducible P) := ⟨hP_irr⟩
  have _ : IsSplittingField K_t (AdjoinRoot P) P :=
    ⟨hsplits, by
      rw [eq_top_iff, ← AdjoinRoot.adjoinRoot_eq_top (f := P)]
      exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr
        (mem_rootSet.mpr ⟨hP_irr.ne_zero, by rw [aeval_def]; exact AdjoinRoot.eval₂_root P⟩))⟩
  have _ : IsGalois K_t P.SplittingField := IsGalois.of_separable_splitting_field hP_sep
  have eSplit := IsSplittingField.algEquiv (AdjoinRoot P) P
  have hcard_gal : Nat.card P.Gal = p := by
    change Nat.card (P.SplittingField ≃ₐ[K_t] P.SplittingField) = p
    rw [IsGalois.card_aut_eq_finrank K_t P.SplittingField, ← eSplit.toLinearEquiv.finrank_eq,
      (AdjoinRoot.powerBasis hP_irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hdeg]
  exact ⟨mulEquivOfPrimeCardEq hcard_gal
    (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])⟩

private lemma isSplittingField_of_prime_finrank {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] {p : ℕ} (hp : Nat.Prime p) (hfin : Module.finrank F L = p)
    {f : F[X]} (hf0 : f ≠ 0) (hsplits : (f.map (algebraMap F L)).Splits)
    {x : L} (hx_root : aeval x f = 0) (hx_not_bot : x ∉ (⊥ : IntermediateField F L)) :
    IsSplittingField F L f := by
  have hadj_top : IntermediateField.adjoin F ({x} : Set L) = ⊤ := by
    have hmul := Module.finrank_mul_finrank F (IntermediateField.adjoin F ({x} : Set L)) L
    rw [hfin] at hmul
    rcases (Nat.dvd_prime hp).mp ⟨_, hmul.symm⟩ with h1 | hp_eq
    · exfalso
      have hbot := Submodule.eq_of_le_of_finrank_eq
        (S₁ := (⊥ : IntermediateField F L).toSubmodule)
        (S₂ := (IntermediateField.adjoin F ({x} : Set L)).toSubmodule)
        (fun _ hy ↦ bot_le (a := IntermediateField.adjoin F ({x} : Set L)) hy) (by
          change Module.finrank F (⊥ : IntermediateField F L) =
            Module.finrank F (IntermediateField.adjoin F ({x} : Set L))
          rw [IntermediateField.finrank_bot, h1])
      exact hx_not_bot (by
        change x ∈ (⊥ : IntermediateField F L).toSubmodule
        rw [hbot]; exact IntermediateField.mem_adjoin_simple_self F x)
    · have htop : (IntermediateField.adjoin F ({x} : Set L)).toSubmodule = ⊤ :=
        Submodule.eq_top_of_finrank_eq (hp_eq.trans hfin.symm)
      ext y; simp only [IntermediateField.mem_top, iff_true]
      change y ∈ (IntermediateField.adjoin F ({x} : Set L)).toSubmodule; rw [htop]; trivial
  refine ⟨hsplits, ?_⟩
  have hsub : Algebra.adjoin F ({x} : Set L) = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic x), hadj_top]; rfl
  rw [eq_top_iff, ← hsub]
  exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (mem_rootSet.mpr ⟨hf0, hx_root⟩))

private lemma finrank_of_gal_equiv_zmod {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] {n : ℕ}
    (e : (L ≃ₐ[F] L) ≃* Multiplicative (ZMod n)) : Module.finrank F L = n := by
  rw [← IsGalois.card_aut_eq_finrank F L, Nat.card_congr e.toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private lemma zmod3_aut_cases {G : Type*} [Group G] (e : G ≃* Multiplicative (ZMod 3)) (τ : G) :
    let σ := e.symm (Multiplicative.ofAdd (1 : ZMod 3))
    τ = 1 ∨ τ = σ ∨ τ = σ * σ := by
  intro σ
  have hval : Multiplicative.toAdd (e τ) = 0 ∨ Multiplicative.toAdd (e τ) = 1 ∨
      Multiplicative.toAdd (e τ) = 2 := by
    generalize Multiplicative.toAdd (e τ) = z
    fin_cases z
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  rcases hval with h0 | h1 | h2
  · left; exact e.injective (Multiplicative.toAdd.injective (by rw [map_one, toAdd_one, h0]))
  · right; left; exact e.injective (Multiplicative.toAdd.injective
      (by rw [MulEquiv.apply_symm_apply, toAdd_ofAdd, h1]))
  · right; right; exact e.injective (Multiplicative.toAdd.injective
      (by rw [map_mul, MulEquiv.apply_symm_apply, toAdd_mul, toAdd_ofAdd, h2]; decide))

private lemma mem_bot_of_fixed_by_zmod3 {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] (e : (L ≃ₐ[F] L) ≃* Multiplicative (ZMod 3))
    {y : L} (hy : e.symm (Multiplicative.ofAdd (1 : ZMod 3)) y = y) :
    ∃ a : F, algebraMap F L a = y := by
  have hmem : y ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[F] L)) := fun ⟨τ, _⟩ ↦ by
    change τ y = y
    rcases zmod3_aut_cases e τ with rfl | rfl | rfl
    · rfl
    · exact hy
    · rw [AlgEquiv.mul_apply, hy, hy]
  rwa [IsGalois.fixedField_top, IntermediateField.mem_bot] at hmem

private lemma zmod2_aut_cases {G : Type*} [Group G] (e : G ≃* Multiplicative (ZMod 2)) (τ : G) :
    let σ := e.symm (Multiplicative.ofAdd (1 : ZMod 2))
    τ = 1 ∨ τ = σ := by
  intro σ
  have hval : Multiplicative.toAdd (e τ) = 0 ∨ Multiplicative.toAdd (e τ) = 1 := by
    generalize Multiplicative.toAdd (e τ) = z
    fin_cases z
    · left; rfl
    · right; rfl
  rcases hval with h0 | h1
  · left; exact e.injective (Multiplicative.toAdd.injective (by rw [map_one, toAdd_one, h0]))
  · right; exact e.injective (Multiplicative.toAdd.injective
      (by rw [MulEquiv.apply_symm_apply, toAdd_ofAdd, h1]))

end SharedHelpers

section CyclicCubic

/-- The cyclic cubic polynomial family `X ^ 3 - C t * X ^ 2 + C (t - 3) * X + 1`. -/
noncomputable def cyclicCubicPoly {R : Type*} [CommRing R] (t : R) : R[X] :=
  X ^ 3 - C t * X ^ 2 + C (t - 3) * X + 1

/-- Definitional unfolding of `PaperLib.Polynomial.cyclicCubicPoly`. -/
lemma cyclicCubicPoly_def {R : Type*} [CommRing R] (t : R) :
    cyclicCubicPoly t = X ^ 3 - C t * X ^ 2 + C (t - 3) * X + 1 := by rfl

@[simp]
lemma map_cyclicCubicPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (t : R) :
    (cyclicCubicPoly t).map f = cyclicCubicPoly (f t) := by simp [cyclicCubicPoly, map_ofNat]

private lemma degree_cyclicCubicPoly_tail_lt {R : Type*} [CommRing R] [Nontrivial R] (t : R) :
    (-C t * X ^ 2 + C (t - 3) * X + 1 : R[X]).degree < (X ^ 3 : R[X]).degree := by
  rw [degree_X_pow]
  have h2 : (-C t * X ^ 2 : R[X]).degree < (3 : ℕ) := by
    rw [← C_neg]; exact (degree_C_mul_X_pow_le 2 (-t)).trans_lt (WithBot.coe_lt_coe.mpr (by decide))
  have h1 : (C (t - 3) * X : R[X]).degree < (3 : ℕ) :=
    (degree_C_mul_X_le (t - 3)).trans_lt (WithBot.coe_lt_coe.mpr (by decide))
  exact (degree_add_le _ _).trans_lt (max_lt ((degree_add_le _ _).trans_lt (max_lt h2 h1))
    (degree_one_le.trans_lt (WithBot.coe_lt_coe.mpr (by decide))))

/-- `PaperLib.Polynomial.cyclicCubicPoly t` is monic over any commutative ring. -/
lemma monic_cyclicCubicPoly {R : Type*} [CommRing R] (t : R) : (cyclicCubicPoly t).Monic := by
  nontriviality R
  rw [show cyclicCubicPoly t = X ^ 3 + (-C t * X ^ 2 + C (t - 3) * X + 1) by
    rw [cyclicCubicPoly_def]; ring]
  exact (monic_X_pow 3).add_of_left (degree_cyclicCubicPoly_tail_lt t)

/-- `PaperLib.Polynomial.cyclicCubicPoly t` has degree `3` over any nontrivial commutative ring. -/
@[simp]
lemma natDegree_cyclicCubicPoly {R : Type*} [CommRing R] [Nontrivial R] (t : R) :
    (cyclicCubicPoly t).natDegree = 3 := by
  rw [show cyclicCubicPoly t = X ^ 3 + (-C t * X ^ 2 + C (t - 3) * X + 1) by
    rw [cyclicCubicPoly_def]; ring]
  exact natDegree_eq_of_degree_eq_some
    (by rw [degree_add_eq_left_of_degree_lt (degree_cyclicCubicPoly_tail_lt t), degree_X_pow])

/-- The universal one-parameter generic cyclic cubic polynomial
`X ^ 3 - t * X ^ 2 + (t - 3) * X + 1` over `FractionRing (MvPolynomial (Fin 1) K)`. -/
noncomputable def cyclicCubicGeneric (K : Type u) [Field K] :
    (FractionRing (MvPolynomial (Fin 1) K))[X] :=
  cyclicCubicPoly (algebraMap (MvPolynomial (Fin 1) K)
    (FractionRing (MvPolynomial (Fin 1) K)) (MvPolynomial.X 0))

/-- Definitional unfolding of `PaperLib.Polynomial.cyclicCubicGeneric`. -/
lemma cyclicCubicGeneric_def (K : Type u) [Field K] :
    cyclicCubicGeneric K = cyclicCubicPoly (algebraMap (MvPolynomial (Fin 1) K)
      (FractionRing (MvPolynomial (Fin 1) K)) (MvPolynomial.X 0)) := by rfl

@[simp]
lemma baseChangeRat_cyclicCubicGeneric (K F : Type*) [Field K] [Field F] [Algebra K F] :
    baseChangeRat F (cyclicCubicGeneric K) = cyclicCubicGeneric F := by
  rw [baseChangeRat_def, cyclicCubicGeneric_def, map_cyclicCubicPoly,
    MvPolynomial.fractionRingMap_algebraMap, MvPolynomial.map_X, cyclicCubicGeneric_def]

@[simp]
lemma isRegularAt_cyclicCubicGeneric (K : Type*) [Field K] {F : Type*} [Field F] [Algebra K F]
    (a : Fin 1 → F) : IsRegularAt a (cyclicCubicGeneric K) := by
  rw [show cyclicCubicGeneric K =
    (cyclicCubicPoly (MvPolynomial.X 0 : MvPolynomial (Fin 1) K)).map
      (algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K))) by
    rw [map_cyclicCubicPoly, cyclicCubicGeneric_def]]
  exact isRegularAt_map_algebraMap a _

@[simp]
lemma specializeRat_cyclicCubicGeneric (K : Type*) [Field K] {F : Type*} [Field F] [Algebra K F]
    (a : Fin 1 → F) : specializeRat a (cyclicCubicGeneric K) = cyclicCubicPoly (a 0) := by
  rw [show cyclicCubicGeneric K =
    (cyclicCubicPoly (MvPolynomial.X 0 : MvPolynomial (Fin 1) K)).map
      (algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K))) by
    rw [map_cyclicCubicPoly, cyclicCubicGeneric_def], specializeRat_map_algebraMap,
    map_cyclicCubicPoly]; simp

private lemma cyclicCubicPoly_no_root_in_poly {F : Type*} [Field F] (u : F[X]) :
    u ^ 3 - X * u ^ 2 + (X - 3) * u + 1 ≠ 0 := by
  intro h
  have hrearr : u ^ 3 - 3 * u + 1 = X * (u ^ 2 - u) := by linear_combination h
  by_cases hsq : u ^ 2 - u = 0
  · rcases mul_eq_zero.mp (show u * (u - 1) = 0 by linear_combination hsq) with rfl | hu1
    · simp at h
    · rw [sub_eq_zero.mp hu1] at h
      exact neg_ne_zero.mpr (one_ne_zero (α := F[X])) (by linear_combination h)
  · by_cases hdeg0 : u.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hdeg0] at hrearr hsq
      generalize u.coeff 0 = c at hrearr hsq
      have hc : c ^ 2 - c ≠ 0 := fun hc0 ↦ hsq (by rw [← C_pow, ← C_sub, hc0, C_0])
      have hcoeff := congrArg (fun p : F[X] ↦ p.coeff 1) hrearr
      have hlhs : (C c ^ 3 - 3 * C c + 1 : F[X]).coeff 1 = 0 := by
        rw [← C_pow, ← map_ofNat C 3, ← C_mul, ← C_sub, ← C_1, ← C_add, coeff_C]; simp
      have hrhs : (X * (C c ^ 2 - C c) : F[X]).coeff 1 = c ^ 2 - c := by
        rw [← C_pow, ← C_sub, mul_comm, coeff_C_mul_X]; simp
      rw [hlhs, hrhs] at hcoeff; exact hc hcoeff.symm
    · have hu0 : u ≠ 0 := fun hu ↦ by simp [hu] at hdeg0
      have hdeg_tail : (-3 * u + 1 : F[X]).natDegree < (u ^ 3).natDegree := by
        rw [natDegree_pow]; have h1 := natDegree_add_le (-3 * u : F[X]) 1
        have h2 : (-3 * u : F[X]).natDegree ≤ u.natDegree := by
          rw [neg_mul, natDegree_neg, ← map_ofNat C 3]; exact natDegree_C_mul_le _ _
        rw [natDegree_one] at h1; omega
      have hdeg_lhs : (u ^ 3 - 3 * u + 1 : F[X]).natDegree = 3 * u.natDegree := by
        rw [show (u ^ 3 - 3 * u + 1 : F[X]) = u ^ 3 + (-3 * u + 1) by ring,
          natDegree_add_eq_left_of_natDegree_lt hdeg_tail, natDegree_pow]
      have hdeg_u2 : (u ^ 2 - u : F[X]).natDegree = 2 * u.natDegree := by
        rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_pow]; omega), natDegree_pow]
      have hd_eq : u.natDegree = 1 := by
        have hdeg_eq := congrArg Polynomial.natDegree hrearr
        rw [hdeg_lhs, natDegree_mul X_ne_zero hsq, natDegree_X, hdeg_u2] at hdeg_eq; omega
      have hc0 : u.coeff 1 ≠ 0 := by rw [← hd_eq]; exact leadingCoeff_ne_zero.mpr hu0
      have hu_lin : u = C (u.coeff 1) * X + C (u.coeff 0) := by
        ext n; rcases n with _ | _ | n
        · simp
        · simp
        · simp [coeff_eq_zero_of_natDegree_lt (by omega : u.natDegree < n + 2)]
      rw [hu_lin] at h; generalize u.coeff 1 = c at h hc0; generalize u.coeff 0 = b at h
      have hexp : (C c * X + C b) ^ 3 - X * (C c * X + C b) ^ 2 + (X - 3) * (C c * X + C b) + 1 =
          C (c ^ 3 - c ^ 2) * X ^ 3 + C (3 * c ^ 2 * b - 2 * c * b + c) * X ^ 2 +
            C (3 * c * b ^ 2 - b ^ 2 + b - 3 * c) * X + C (b ^ 3 - 3 * b + 1) := by
        simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one]; ring
      rw [hexp] at h
      have hc3 : c ^ 3 - c ^ 2 = 0 := by
        have h3 := congrArg (fun p : F[X] ↦ p.coeff 3) h
        simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero,
          OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, mul_one, mul_zero, add_zero] at h3
        exact h3
      have hc1 : c = 1 := by
        rcases mul_eq_zero.mp (show c * (c * (c - 1)) = 0 by linear_combination hc3) with rfl | h'
        · exact absurd rfl hc0
        · rcases mul_eq_zero.mp h' with rfl | hsub
          · exact absurd rfl hc0
          · exact sub_eq_zero.mp hsub
      subst hc1
      have hb1 : b = -1 := eq_neg_of_add_eq_zero_left (by
        have h2 := congrArg (fun p : F[X] ↦ p.coeff 2) h
        simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero,
          OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, mul_one, mul_zero,
          zero_add, add_zero] at h2
        linear_combination h2)
      subst hb1
      have h1 : (-2 : F) = 0 := by
        have h1' := congrArg (fun p : F[X] ↦ p.coeff 1) h
        simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero,
          Nat.reduceEqDiff, Nat.one_ne_zero, ↓reduceIte, mul_one, mul_zero,
          zero_add, add_zero] at h1'
        linear_combination h1'
      have h0 : (3 : F) = 0 := by
        have h0' := congrArg (fun p : F[X] ↦ p.coeff 0) h
        simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero,
          OfNat.zero_ne_ofNat, Nat.one_ne_zero, ↓reduceIte, mul_zero, zero_add] at h0'
        linear_combination h0'
      exact one_ne_zero (show (1 : F) = 0 by linear_combination h0 + h1)

/-- For every field `F` (of arbitrary characteristic), `PaperLib.Polynomial.cyclicCubicGeneric F`
is irreducible over `FractionRing (MvPolynomial (Fin 1) F)`. -/
theorem irreducible_cyclicCubicGeneric (F : Type*) [Field F] :
    Irreducible (cyclicCubicGeneric F) := by
  let Q : (FractionRing F[X])[X] := cyclicCubicPoly (algebraMap F[X] (FractionRing F[X]) X)
  have hmap : (Polynomial.mapEquiv (fracFinOneEquiv F)) (cyclicCubicGeneric F) = Q := by
    rw [Polynomial.mapEquiv_apply, cyclicCubicGeneric_def, map_cyclicCubicPoly]
    change cyclicCubicPoly (fracFinOneEquiv F _) = Q; rw [fracFinOneEquiv_X]
  apply irreducible_of_ringEquiv (Polynomial.mapEquiv (fracFinOneEquiv F))
  rw [hmap]
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · simp [Q]
  · intro u hu
    have haeval : Polynomial.aeval u (cyclicCubicPoly (X : F[X])) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, map_cyclicCubicPoly]; exact hu
    obtain ⟨p, rfl⟩ := (isIntegrallyClosed_iff (FractionRing F[X])).mp
      UniqueFactorizationMonoid.instIsIntegrallyClosed
      ⟨cyclicCubicPoly (X : F[X]), monic_cyclicCubicPoly X, haeval⟩
    have hpoly_zero : algebraMap F[X] (FractionRing F[X])
        (p ^ 3 - X * p ^ 2 + (X - 3) * p + 1) = 0 := by
      have hu' : (cyclicCubicPoly (algebraMap F[X] (FractionRing F[X]) X)).eval
          (algebraMap F[X] (FractionRing F[X]) p) = 0 := hu
      rw [cyclicCubicPoly_def] at hu'
      simpa only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat,
        map_add, map_sub, map_mul, map_pow, map_one, map_ofNat] using hu'
    exact cyclicCubicPoly_no_root_in_poly p
      (IsFractionRing.injective F[X] (FractionRing F[X]) (by rwa [map_zero]))

private lemma cyclicCubicPoly_map_eq_prod {F L : Type*} [Field F] [Field L] [Algebra F L]
    {a : F} {x : L} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (ha : algebraMap F L a = x + (1 - x)⁻¹ + (1 - x⁻¹)) :
    (cyclicCubicPoly a).map (algebraMap F L) =
      (X - C x) * (X - C (1 - x)⁻¹) * (X - C (1 - x⁻¹)) := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have he2 : x * (1 - x)⁻¹ + x * (1 - x⁻¹) + (1 - x)⁻¹ * (1 - x⁻¹) = algebraMap F L a - 3 := by
    rw [ha]; field_simp; ring
  have he3 : x * (1 - x)⁻¹ * (1 - x⁻¹) = -1 := by field_simp; ring
  rw [map_cyclicCubicPoly, cyclicCubicPoly_def]
  have hexp : (X - C x) * (X - C (1 - x)⁻¹) * (X - C (1 - x⁻¹)) =
      X ^ 3 - C (x + (1 - x)⁻¹ + (1 - x⁻¹)) * X ^ 2 +
        C (x * (1 - x)⁻¹ + x * (1 - x⁻¹) + (1 - x)⁻¹ * (1 - x⁻¹)) * X -
          C (x * (1 - x)⁻¹ * (1 - x⁻¹)) := by simp only [map_add, map_mul]; ring
  rw [hexp, ← ha, he2, he3, map_neg, map_one, sub_neg_eq_add]

private lemma cyclicCubic_roots_pairwise_ne {L : Type*} [Field L] {x : L}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hx2 : x ^ 2 - x + 1 ≠ 0) :
    x ≠ (1 - x)⁻¹ ∧ x ≠ 1 - x⁻¹ ∧ (1 - x)⁻¹ ≠ 1 - x⁻¹ := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  refine ⟨fun h ↦ hx2 ?_, fun h ↦ hx2 ?_, fun h ↦ hx2 ?_⟩
  · have h' : x * (1 - x) = 1 := (congrArg (· * (1 - x)) h).trans (inv_mul_cancel₀ h1x)
    linear_combination -h'
  · have h' : x * x = x * (1 - x⁻¹) := congrArg (x * ·) h
    rw [mul_sub, mul_one, mul_inv_cancel₀ hx0] at h'; linear_combination h'
  · have h' : (1 - x) * (1 - x)⁻¹ = (1 - x) * (1 - x⁻¹) := congrArg ((1 - x) * ·) h
    rw [mul_inv_cancel₀ h1x] at h'
    have h'' := congrArg (x * ·) h'
    have hsimp : x * ((1 - x) * (1 - x⁻¹)) = -(x ^ 2 - 2 * x + 1) := by field_simp; ring
    rw [mul_one, hsimp] at h''; linear_combination h''

private lemma cyclicCubicGeneric_adjoinRoot_splits_sep (F : Type*) [Field F] :
    let K_t := FractionRing (MvPolynomial (Fin 1) F)
    let Q := cyclicCubicGeneric F
    Q.Separable ∧ (Q.map (algebraMap K_t (AdjoinRoot Q))).Splits := by
  intro K_t Q
  have hQ_irr : Irreducible Q := irreducible_cyclicCubicGeneric F
  have _ : Fact (Irreducible Q) := ⟨hQ_irr⟩
  have hQ_monic : Q.Monic := monic_cyclicCubicPoly _
  let x : AdjoinRoot Q := AdjoinRoot.root Q
  have hx_eval : aeval x Q = 0 := by rw [aeval_def]; exact AdjoinRoot.eval₂_root Q
  have hmin : minpoly K_t x = Q :=
    (minpoly.eq_of_irreducible_of_monic hQ_irr hx_eval hQ_monic).symm
  have hx_no_deg : ∀ p : K_t[X], p ≠ 0 → p.natDegree ≤ 2 → aeval x p ≠ 0 := fun p hp0 hpd hpx ↦ by
    have hle := natDegree_le_of_dvd (hmin ▸ minpoly.dvd K_t x hpx) hp0
    have hQdeg : Q.natDegree = 3 := natDegree_cyclicCubicPoly _; omega
  have hx0 : x ≠ 0 := fun h ↦ hx_no_deg X X_ne_zero (by simp) (by rw [aeval_X, h])
  have hx1 : x ≠ 1 := fun h ↦ hx_no_deg (X - 1) (X_sub_C_ne_zero 1)
    (by rw [← C_1, natDegree_X_sub_C]; decide) (by rw [map_sub, aeval_X, map_one, h, sub_self])
  have hx2 : x ^ 2 - x + 1 ≠ 0 := fun h ↦ by
    have hp0 : (X ^ 2 - X + 1 : K_t[X]) ≠ 0 := fun hz ↦ by
      have hc := congrArg (fun p : K_t[X] ↦ p.coeff 0) hz; simp at hc
    have hpd : (X ^ 2 - X + 1 : K_t[X]).natDegree ≤ 2 :=
      (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
        (max_le (by simp) (by simp))) (by simp))
    exact hx_no_deg _ hp0 hpd (by simp only [map_add, map_sub, map_pow, aeval_X, map_one]; exact h)
  let t : K_t := algebraMap (MvPolynomial (Fin 1) F) K_t (MvPolynomial.X 0)
  have ht_eq : algebraMap K_t (AdjoinRoot Q) t = x + (1 - x)⁻¹ + (1 - x⁻¹) := by
    have hrel : x ^ 3 - algebraMap K_t (AdjoinRoot Q) t * x ^ 2 +
        (algebraMap K_t (AdjoinRoot Q) t - 3) * x + 1 = 0 := by
      have hx_eval' : aeval x (X ^ 3 - C t * X ^ 2 + C (t - 3) * X + 1) = 0 := hx_eval
      simp only [map_add, map_sub, map_mul, map_pow, map_one, aeval_X, aeval_C,
        map_ofNat] at hx_eval'; exact hx_eval'
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
    apply eq_of_sub_eq_zero; field_simp; linear_combination hrel
  have hprod : Q.map (algebraMap K_t (AdjoinRoot Q)) =
      (X - C x) * (X - C (1 - x)⁻¹) * (X - C (1 - x⁻¹)) :=
    cyclicCubicPoly_map_eq_prod hx0 hx1 ht_eq
  have hsplits : (Q.map (algebraMap K_t (AdjoinRoot Q))).Splits := by
    rw [hprod]; exact ((Splits.X_sub_C x).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)
  have hne := cyclicCubic_roots_pairwise_ne hx0 hx1 hx2
  have hnodup : (Q.map (algebraMap K_t (AdjoinRoot Q))).roots.Nodup := by
    rw [hprod, roots_mul, roots_mul, roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]
    · simp [hne.1, hne.2.1, hne.2.2]
    · exact mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
    · exact mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _)
  exact ⟨(Polynomial.separable_map (algebraMap K_t (AdjoinRoot Q))).mp
    ((Polynomial.nodup_roots_iff_of_splits (map_ne_zero hQ_monic.ne_zero) hsplits).mp hnodup),
    hsplits⟩

/-- For every field `F`, `PaperLib.Polynomial.cyclicCubicGeneric F` is separable. -/
theorem separable_cyclicCubicGeneric (F : Type*) [Field F] : (cyclicCubicGeneric F).Separable :=
  (cyclicCubicGeneric_adjoinRoot_splits_sep F).1

/-- For every field `F`, the Galois group of `PaperLib.Polynomial.cyclicCubicGeneric F` is
isomorphic to `Multiplicative (ZMod 3)`. -/
theorem nonempty_gal_cyclicCubicGeneric (F : Type*) [Field F] :
    Nonempty ((cyclicCubicGeneric F).Gal ≃* Multiplicative (ZMod 3)) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨hsep, hsplits⟩ := cyclicCubicGeneric_adjoinRoot_splits_sep F
  exact nonempty_gal_zmod_of_adjoinRoot (irreducible_cyclicCubicGeneric F) hsep
    (natDegree_cyclicCubicPoly _) hsplits

private lemma exists_non_eigenvector_in_ker_trace {F L : Type*} [Field F] [Field L]
    [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
    (e : (L ≃ₐ[F] L) ≃* Multiplicative (ZMod 3)) :
    let σ := e.symm (Multiplicative.ofAdd (1 : ZMod 3))
    ∃ w : L, w ≠ 0 ∧ w + σ w + σ (σ w) = 0 ∧ ∀ c : F, σ w ≠ c • w := by
  intro σ
  have hfin := finrank_of_gal_equiv_zmod e
  have hσ_ne_one : σ ≠ 1 := fun h ↦ by
    have h1 := congrArg (fun g ↦ Multiplicative.toAdd (e g)) h
    rw [MulEquiv.apply_symm_apply, e.map_one, toAdd_one, toAdd_ofAdd] at h1
    exact absurd h1 (by decide)
  have hσ_sq_ne_one : σ * σ ≠ 1 := fun h ↦ by
    have h1 := congrArg (fun g ↦ Multiplicative.toAdd (e g)) h
    rw [e.map_mul, MulEquiv.apply_symm_apply, e.map_one, toAdd_mul, toAdd_one, toAdd_ofAdd] at h1
    exact absurd h1 (by decide)
  have hσ_sq_ne_σ : σ * σ ≠ σ := fun h ↦ hσ_ne_one (mul_right_cancel (b := σ) (by simpa using h))
  classical
  have huniv : (Finset.univ : Finset (L ≃ₐ[F] L)) = ({(1 : L ≃ₐ[F] L), σ, σ * σ} : Finset _) := by
    ext τ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact zmod3_aut_cases e τ
  have htrace_eq : ∀ w : L, algebraMap F L (Algebra.trace F L w) = w + σ w + σ (σ w) := fun w ↦ by
    rw [trace_eq_sum_automorphisms, huniv,
      Finset.sum_insert (by simp [hσ_ne_one.symm, hσ_sq_ne_one.symm]),
      Finset.sum_insert (by simp [hσ_sq_ne_σ.symm]), Finset.sum_singleton]
    simp [AlgEquiv.mul_apply, add_assoc]
  let K₀ := LinearMap.ker (Algebra.trace F L)
  have hker_dim : 2 ≤ Module.finrank F K₀ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (Algebra.trace F L)
    have hrange : Module.finrank F (LinearMap.range (Algebra.trace F L)) ≤ 1 :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_self F)
    change 2 ≤ Module.finrank F (LinearMap.ker (Algebra.trace F L)); omega
  let b := Module.finBasis F K₀
  let v₁ : L := (b ⟨0, by omega⟩ : L)
  let v₂ : L := (b ⟨1, by omega⟩ : L)
  have hlin : ∀ a₁ a₂ : F, a₁ • v₁ + a₂ • v₂ = 0 → a₁ = 0 ∧ a₂ = 0 := fun a₁ a₂ hcomb ↦ by
    have hK₀ : a₁ • b ⟨0, by omega⟩ + a₂ • b ⟨1, by omega⟩ = 0 := Subtype.ext hcomb
    have h0 := congrArg (fun x ↦ b.repr x ⟨0, by omega⟩) hK₀
    have h1 := congrArg (fun x ↦ b.repr x ⟨1, by omega⟩) hK₀
    simp only [map_add, map_smul, map_zero, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply, Fin.mk.injEq,
      Nat.zero_ne_one, Nat.one_ne_zero, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
      Finsupp.coe_zero, Pi.zero_apply] at h0 h1
    exact ⟨h0, h1⟩
  have htr : ∀ w ∈ K₀, w + σ w + σ (σ w) = 0 := fun w hw ↦ by
    rw [← htrace_eq w, LinearMap.mem_ker.mp hw, map_zero]
  by_cases h1 : ∀ c : F, σ v₁ ≠ c • v₁
  · exact ⟨v₁, fun h0 ↦ one_ne_zero (hlin 1 0 (by simp [h0])).1, htr _ (b ⟨0, by omega⟩).2, h1⟩
  by_cases h2 : ∀ c : F, σ v₂ ≠ c • v₂
  · exact ⟨v₂, fun h0 ↦ one_ne_zero (hlin 0 1 (by simp [h0])).2, htr _ (b ⟨1, by omega⟩).2, h2⟩
  by_cases h3 : ∀ c : F, σ (v₁ + v₂) ≠ c • (v₁ + v₂)
  · exact ⟨v₁ + v₂, fun h0 ↦ one_ne_zero (hlin 1 1 (by simp [h0])).1,
      htr _ (K₀.add_mem (b ⟨0, by omega⟩).2 (b ⟨1, by omega⟩).2), h3⟩
  push Not at h1 h2 h3
  obtain ⟨c₁, hc₁⟩ := h1; obtain ⟨c₂, hc₂⟩ := h2; obtain ⟨c₃, hc₃⟩ := h3
  have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ one_ne_zero (hlin 1 0 (by simp [h0])).1
  have hdiff : (c₁ - c₃) • v₁ + (c₂ - c₃) • v₂ = 0 := by
    have hsum : c₁ • v₁ + c₂ • v₂ = c₃ • v₁ + c₃ • v₂ := by
      rw [← hc₁, ← hc₂, ← map_add, hc₃, smul_add]
    rw [sub_smul, sub_smul]
    calc c₁ • v₁ - c₃ • v₁ + (c₂ • v₂ - c₃ • v₂)
      _ = (c₁ • v₁ + c₂ • v₂) - (c₃ • v₁ + c₃ • v₂) := by abel
      _ = 0 := sub_eq_zero.mpr hsum
  have hcs := hlin (c₁ - c₃) (c₂ - c₃) hdiff
  have hc12 : c₁ = c₂ := (sub_eq_zero.mp hcs.1).trans (sub_eq_zero.mp hcs.2).symm
  have hc₁_ne : c₁ ≠ 0 := fun hc0 ↦ by
    rw [hc0, zero_smul] at hc₁; exact hv₁_ne (σ.injective (hc₁.trans (map_zero σ).symm))
  have hc₁L_ne : algebraMap F L c₁ ≠ 0 :=
    (map_ne_zero_iff (algebraMap F L) (algebraMap F L).injective).mpr hc₁_ne
  obtain ⟨d, hd⟩ := mem_bot_of_fixed_by_zmod3 e (y := v₂ / v₁) (by
    change σ (v₂ / v₁) = v₂ / v₁
    rw [map_div₀, hc₁, hc₂, ← hc12, Algebra.smul_def, Algebra.smul_def,
      mul_div_mul_left _ _ hc₁L_ne])
  have hv₂_eq : v₂ = d • v₁ := by rw [Algebra.smul_def, hd, div_mul_cancel₀ _ hv₁_ne]
  exact absurd (neg_eq_zero.mp (hlin d (-1) (by rw [hv₂_eq, neg_one_smul, add_neg_cancel])).2)
    one_ne_zero

/-- **Universal generic polynomial for `C₃`**: for every field `K` of arbitrary characteristic
(including characteristics `2` and `3`), `X ^ 3 - t * X ^ 2 + (t - 3) * X + 1` is a generic
polynomial for `Multiplicative (ZMod 3)` over `K`. -/
theorem isGenericPoly_cyclicCubic (K : Type u) [Field K] :
    IsGenericPoly K (Multiplicative (ZMod 3)) (cyclicCubicGeneric K) := by
  intro F _ _
  rw [baseChangeRat_cyclicCubicGeneric]
  refine ⟨separable_cyclicCubicGeneric F, nonempty_gal_cyclicCubicGeneric F, ?_⟩
  intro L _ _ _ _ ⟨e⟩
  let σ : L ≃ₐ[F] L := e.symm (Multiplicative.ofAdd (1 : ZMod 3))
  have hfin := finrank_of_gal_equiv_zmod e
  have hσ_cube : ∀ y : L, σ (σ (σ y)) = y := by
    have hpow : σ * σ * σ = 1 := e.injective (Multiplicative.toAdd.injective (by
      rw [e.map_mul, e.map_mul, e.map_one, MulEquiv.apply_symm_apply, toAdd_mul, toAdd_mul,
        toAdd_one, toAdd_ofAdd]; decide))
    intro y; simpa [AlgEquiv.mul_apply] using AlgEquiv.congr_fun hpow y
  obtain ⟨w, hw0, hw_tr, hw_eig⟩ := exists_non_eigenvector_in_ker_trace e
  have hσw0 : σ w ≠ 0 := fun h ↦ hw0 (σ.injective (h.trans (map_zero σ).symm))
  let x : L := -(σ w) / w
  have hx0 : x ≠ 0 := div_ne_zero (neg_ne_zero.mpr hσw0) hw0
  have hx_not_bot : x ∉ (⊥ : IntermediateField F L) := by
    rw [IntermediateField.mem_bot]; rintro ⟨c, hc⟩; apply hw_eig (-c)
    have hc' : -(σ w) = algebraMap F L c * w := (div_eq_iff hw0).mp hc.symm
    rw [neg_smul, Algebra.smul_def]; linear_combination -hc'
  have hx1 : x ≠ 1 := fun h ↦ hx_not_bot (h ▸ (⊥ : IntermediateField F L).one_mem)
  have hσ2w : σ (σ w) = -(w + σ w) := by linear_combination hw_tr
  have hσx : σ x = 1 - x⁻¹ := by
    change σ (-(σ w) / w) = 1 - (-(σ w) / w)⁻¹
    rw [map_div₀, map_neg, hσ2w, neg_neg, inv_div]; field_simp; ring
  have hσ2x : σ (σ x) = (1 - x)⁻¹ := by
    change σ (σ (-(σ w) / w)) = (1 - -(σ w) / w)⁻¹
    rw [map_div₀, map_neg, map_div₀, map_neg, hσ_cube w, hσ2w, neg_div_neg_eq, neg_div,
      sub_neg_eq_add, one_add_div hw0, inv_div]
  obtain ⟨a, ha⟩ := mem_bot_of_fixed_by_zmod3 e (y := x + σ x + σ (σ x)) (by
    change σ (x + σ x + σ (σ x)) = _; rw [map_add, map_add, hσ_cube x]; ring)
  have hprod := cyclicCubicPoly_map_eq_prod hx0 hx1 (by rw [ha, hσ2x, hσx]; ring)
  have hsplits : ((cyclicCubicPoly a).map (algebraMap F L)).Splits := by
    rw [hprod]; exact ((Splits.X_sub_C x).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)
  have hx_root : aeval x (cyclicCubicPoly a) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hprod]; simp
  have _ := isSplittingField_of_prime_finrank (by decide : Nat.Prime 3) hfin
    (monic_cyclicCubicPoly a).ne_zero hsplits hx_root hx_not_bot
  refine ⟨fun _ ↦ a, isRegularAt_cyclicCubicGeneric F _, ?_⟩
  rw [specializeRat_cyclicCubicGeneric]
  exact ⟨IsSplittingField.algEquiv L (cyclicCubicPoly a)⟩

end CyclicCubic

section QuadraticSharpness

private lemma two_ne_zero_of_ringChar_ne_two {K : Type*} [Field K] (hchar : ringChar K ≠ 2) :
    (2 : K) ≠ 0 := by
  intro h2
  have hdvd : ringChar K ∣ 2 := (ringChar.spec K 2).mp (by simpa using h2)
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | hz
  · exact hchar ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  · rw [hz, zero_dvd_iff] at hdvd; exact absurd hdvd (by decide)

private lemma two_ne_zero_map {K F : Type*} [Field K] [Field F] [Algebra K F]
    (h2K : (2 : K) ≠ 0) : (2 : F) ≠ 0 := fun h ↦
  h2K ((algebraMap K F).injective (by rw [map_ofNat, map_zero, h]))

private lemma irreducible_X_sq_sub_t (F : Type*) [Field F] :
    Irreducible (X ^ 2 - C (algebraMap (MvPolynomial (Fin 1) F)
      (FractionRing (MvPolynomial (Fin 1) F)) (MvPolynomial.X 0))) := by
  let Q : (FractionRing F[X])[X] := X ^ 2 - C (algebraMap F[X] (FractionRing F[X]) X)
  have hmap : (Polynomial.mapEquiv (fracFinOneEquiv F))
      (X ^ 2 - C (algebraMap (MvPolynomial (Fin 1) F)
        (FractionRing (MvPolynomial (Fin 1) F)) (MvPolynomial.X 0))) = Q := by
    rw [Polynomial.mapEquiv_apply, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
    change X ^ 2 - C (fracFinOneEquiv F _) = Q; rw [fracFinOneEquiv_X]
  apply irreducible_of_ringEquiv (Polynomial.mapEquiv (fracFinOneEquiv F))
  rw [hmap]
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [show Q.natDegree = 2 from natDegree_X_pow_sub_C _]; decide
  · intro u hu
    have hQmap : Q = (X ^ 2 - C (X : F[X])).map (algebraMap F[X] (FractionRing F[X])) := by
      simp [Q]
    have haeval : Polynomial.aeval u (X ^ 2 - C (X : F[X])) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← hQmap]; exact hu
    obtain ⟨p, rfl⟩ := (isIntegrallyClosed_iff (FractionRing F[X])).mp
      UniqueFactorizationMonoid.instIsIntegrallyClosed
      ⟨_, monic_X_pow_sub_C _ (by decide), haeval⟩
    have hp_sq : p ^ 2 = X := by
      have h0 : algebraMap F[X] (FractionRing F[X]) (p ^ 2 - X) = 0 := by
        rw [Polynomial.IsRoot.def] at hu
        simpa only [Q, eval_sub, eval_pow, eval_X, eval_C, map_sub, map_pow] using hu
      exact sub_eq_zero.mp (IsFractionRing.injective F[X] (FractionRing F[X]) (by rwa [map_zero]))
    have hdeg := congrArg Polynomial.natDegree hp_sq
    rw [natDegree_pow, natDegree_X] at hdeg; omega

/-- Away from characteristic `2`, `X ^ 2 - C t` is a generic polynomial for
`Multiplicative (ZMod 2)` over `K`. -/
theorem isGenericPoly_X_sq_sub_t (K : Type u) [Field K] (hchar : ringChar K ≠ 2) :
    IsGenericPoly K (Multiplicative (ZMod 2))
      (X ^ 2 - C (algebraMap (MvPolynomial (Fin 1) K)
        (FractionRing (MvPolynomial (Fin 1) K)) (MvPolynomial.X 0))) := by
  have h2K : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  intro F _ _
  have h2F : (2 : F) ≠ 0 := two_ne_zero_map h2K
  let K_t := FractionRing (MvPolynomial (Fin 1) F)
  let t : K_t := algebraMap (MvPolynomial (Fin 1) F) K_t (MvPolynomial.X 0)
  let P : K_t[X] := X ^ 2 - C t
  have hbc : baseChangeRat F (X ^ 2 - C (algebraMap (MvPolynomial (Fin 1) K)
      (FractionRing (MvPolynomial (Fin 1) K)) (MvPolynomial.X 0))) = P := by
    rw [baseChangeRat_def, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C,
      MvPolynomial.fractionRingMap_algebraMap, MvPolynomial.map_X]
  rw [hbc]
  have hP_irr : Irreducible P := irreducible_X_sq_sub_t F
  have _ : Fact (Irreducible P) := ⟨hP_irr⟩
  have hP_sep : P.Separable := by
    rw [Polynomial.separable_iff_derivative_ne_zero hP_irr]
    have hderiv : P.derivative = C (2 : K_t) * X := by
      simp only [P, derivative_sub, derivative_pow, derivative_X, derivative_C, mul_one, sub_zero,
        Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, map_ofNat]
    rw [hderiv]; intro h0
    have hc := congrArg (fun q : K_t[X] ↦ q.coeff 1) h0
    rw [coeff_C_mul_X, coeff_zero] at hc; exact two_ne_zero_map (K := F) h2F hc
  have hP_gal : Nonempty (P.Gal ≃* Multiplicative (ZMod 2)) := by
    let y : AdjoinRoot P := AdjoinRoot.root P
    have hy_sq : y ^ 2 = algebraMap K_t (AdjoinRoot P) t := by
      have hev : aeval y P = 0 := by rw [aeval_def]; exact AdjoinRoot.eval₂_root P
      simp only [P, map_sub, map_pow, aeval_X, aeval_C] at hev; exact sub_eq_zero.mp hev
    have hsplits : (P.map (algebraMap K_t (AdjoinRoot P))).Splits := by
      have hprod : P.map (algebraMap K_t (AdjoinRoot P)) = (X - C y) * (X - C (-y)) := by
        rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, ← hy_sq]
        simp only [map_neg, map_pow]; ring
      rw [hprod]; exact (Splits.X_sub_C y).mul (Splits.X_sub_C (-y))
    exact nonempty_gal_zmod_of_adjoinRoot hP_irr hP_sep (natDegree_X_pow_sub_C t) hsplits
  refine ⟨hP_sep, hP_gal, ?_⟩
  intro L _ _ _ _ ⟨e⟩
  let σ : L ≃ₐ[F] L := e.symm (Multiplicative.ofAdd (1 : ZMod 2))
  have hfin := finrank_of_gal_equiv_zmod e
  have hσ_ne_one : σ ≠ 1 := fun h ↦ by
    have h1 := congrArg (fun g ↦ Multiplicative.toAdd (e g)) h
    rw [MulEquiv.apply_symm_apply, e.map_one, toAdd_one, toAdd_ofAdd] at h1
    exact absurd h1 (by decide)
  have hσ_sq : ∀ z : L, σ (σ z) = z := by
    have hmul : σ * σ = 1 := e.injective (Multiplicative.toAdd.injective (by
      rw [e.map_mul, e.map_one, MulEquiv.apply_symm_apply, toAdd_mul, toAdd_one,
        toAdd_ofAdd]; decide))
    intro z; simpa [AlgEquiv.mul_apply] using AlgEquiv.congr_fun hmul z
  have hex_z : ∃ z : L, σ z ≠ z := by
    by_contra hall; push Not at hall; exact hσ_ne_one (AlgEquiv.ext hall)
  obtain ⟨z, hz⟩ := hex_z
  let y : L := z - σ z
  have hy0 : y ≠ 0 := sub_ne_zero.mpr hz.symm
  have hσy : σ y = -y := by
    change σ (z - σ z) = -(z - σ z); rw [map_sub, hσ_sq z]; ring
  have hy2_mem : y ^ 2 ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[F] L)) := fun ⟨τ, _⟩ ↦ by
    change τ (y ^ 2) = y ^ 2
    rcases zmod2_aut_cases e τ with rfl | rfl
    · rfl
    · rw [map_pow, hσy, neg_sq]
  rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hy2_mem
  obtain ⟨a, ha⟩ := hy2_mem
  have hy_not_bot : y ∉ (⊥ : IntermediateField F L) := by
    rw [IntermediateField.mem_bot]; rintro ⟨c, hc⟩
    have hσ_fix : σ y = y := by rw [← hc, AlgEquiv.commutes]
    rw [hσy] at hσ_fix
    exact (mul_ne_zero (two_ne_zero_map (K := F) h2F) hy0) (by linear_combination -hσ_fix)
  have hprod : (X ^ 2 - C a).map (algebraMap F L) = (X - C y) * (X - C (-y)) := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, ha]
    simp only [map_neg, map_pow]; ring
  have hsplits : ((X ^ 2 - C a).map (algebraMap F L)).Splits := by
    rw [hprod]; exact (Splits.X_sub_C y).mul (Splits.X_sub_C (-y))
  have hy_root : aeval y (X ^ 2 - C a) = 0 := by rw [aeval_def, eval₂_eq_eval_map, hprod]; simp
  have _ := isSplittingField_of_prime_finrank Nat.prime_two hfin
    (monic_X_pow_sub_C a (by decide)).ne_zero hsplits hy_root hy_not_bot
  have hP_int : P = ((X ^ 2 - C (MvPolynomial.X 0 : MvPolynomial (Fin 1) F)).map
      (algebraMap (MvPolynomial (Fin 1) F) K_t)) := by simp [P, t]
  refine ⟨fun _ ↦ a, by rw [hP_int]; exact isRegularAt_map_algebraMap _ _, ?_⟩
  have hspec : (X ^ 2 - C (MvPolynomial.X 0 : MvPolynomial (Fin 1) F)).map
      (MvPolynomial.aeval (fun _ : Fin 1 ↦ a)).toRingHom = X ^ 2 - C a := by simp
  rw [hP_int, specializeRat_map_algebraMap, hspec]
  exact ⟨IsSplittingField.algEquiv L (X ^ 2 - C a)⟩

/-- Over `ZMod 2`, `X ^ 2 - C t` fails to be parametric for `Multiplicative (ZMod 2)` because its
formal derivative vanishes identically and hence it is inseparable. -/
theorem not_isParametricPoly_X_sq_sub_t_zmod_two :
    ¬ IsParametricPoly (ZMod 2) (Multiplicative (ZMod 2))
        (X ^ 2 - C (algebraMap (MvPolynomial (Fin 1) (ZMod 2))
          (FractionRing (MvPolynomial (Fin 1) (ZMod 2))) (MvPolynomial.X 0))) := by
  intro h
  have hsep := h.1
  have h2 : (2 : FractionRing (MvPolynomial (Fin 1) (ZMod 2))) = 0 := by
    have h2z : (2 : ZMod 2) = 0 := by decide
    have hmap := congrArg
      (algebraMap (ZMod 2) (FractionRing (MvPolynomial (Fin 1) (ZMod 2)))) h2z
    rwa [map_ofNat, map_zero] at hmap
  have hderiv : (X ^ 2 - C (algebraMap (MvPolynomial (Fin 1) (ZMod 2))
      (FractionRing (MvPolynomial (Fin 1) (ZMod 2))) (MvPolynomial.X 0))).derivative = 0 := by
    rw [derivative_sub, derivative_pow, derivative_X, derivative_C, mul_one, sub_zero,
      Nat.cast_ofNat, h2, C_0, zero_mul]
  have hunit : IsUnit (X ^ 2 - C (algebraMap (MvPolynomial (Fin 1) (ZMod 2))
      (FractionRing (MvPolynomial (Fin 1) (ZMod 2))) (MvPolynomial.X 0))) := by
    rw [Polynomial.Separable, hderiv] at hsep; exact isCoprime_zero_right.mp hsep
  have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
  have hdeg2 : (X ^ 2 - C (algebraMap (MvPolynomial (Fin 1) (ZMod 2))
      (FractionRing (MvPolynomial (Fin 1) (ZMod 2))) (MvPolynomial.X 0))).natDegree = 2 :=
    natDegree_X_pow_sub_C _
  omega

end QuadraticSharpness

end PaperLib.Polynomial
