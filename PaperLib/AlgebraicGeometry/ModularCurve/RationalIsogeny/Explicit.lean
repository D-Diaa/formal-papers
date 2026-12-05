module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Kernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.XRatFunc
public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass

import Mathlib.Tactic.FieldSimp
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InfinityPlace.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Neg

/-!
# Explicit Short-Model Isogenies, `List ℤ` Polynomial Bridge, Vélu Degree-2/3, and Twists

Constructive tools for explicit rational and polynomial isogenies on Weierstrass elliptic curves:

## Main declarations

* `WeierstrassCurve.pointAddEquivOfEq` and `WeierstrassCurve.pointAddEquivVariableChange`.
* `WeierstrassCurve.ofShortRat`, `WeierstrassCurve.ofShortPoly`, `WeierstrassCurve.ofShortPolyInt`,
  and structural `List ℤ` polynomial arithmetic (`polyAddFast`, `polySubFast`, `polyMulFast`,
  `polyPowFast`, `polyScaleFast`, `polyEvalToPolynomial`, `polyEqFast`,
  `shortPoly_rat_eq_of_polyEqFast`, `isCoprime_map_of_bezout`).
* Explicit Vélu degree-`2`/`3` isogenies: `WeierstrassCurve.veluDegTwo` and
  `WeierstrassCurve.veluDegThree`.
* Quadratic twists: `WeierstrassCurve.IsQuadraticTwistOf`,
  `WeierstrassCurve.shortTwistVariableChange`, `WeierstrassCurve.yRatFunc`, and
  `WeierstrassCurve.quadraticTwistShort`.
-/

public section

open Polynomial WeierstrassCurve
open scoped RatFunc

/-! ### Generalized variable-change point group isomorphisms -/

namespace WeierstrassCurve

section VariableChangePoint

variable {F : Type*} [Field F] [DecidableEq F]

/-- Point-group isomorphism induced by an equality of Weierstrass curves over `F`. -/
noncomputable def pointAddEquivOfEq {W W' : WeierstrassCurve F} (h : W = W') :
    W.toAffine.Point ≃+ W'.toAffine.Point :=
  AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point) h

theorem pointAddEquivOfEq_def {W W' : WeierstrassCurve F} (h : W = W') : pointAddEquivOfEq h =
    AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point) h := by
  unfold pointAddEquivOfEq; rfl

@[simp, grind =] theorem pointAddEquivOfEq_rfl (W : WeierstrassCurve F) :
    pointAddEquivOfEq (rfl : W = W) = AddEquiv.refl W.toAffine.Point := by
  unfold pointAddEquivOfEq; rfl

@[simp, grind =] theorem pointAddEquivOfEq_some {W W' : WeierstrassCurve F} (h : W = W')
    {x y : F} (hxy : W.toAffine.Nonsingular x y) :
    pointAddEquivOfEq h (.some x y hxy) = .some x y (h ▸ hxy) := by
  subst h; unfold pointAddEquivOfEq; rfl

/-- Point-group isomorphism `W.toAffine.Point ≃+ W'.toAffine.Point` induced by `C • W = W'`. -/
noncomputable def pointAddEquivVariableChange {W W' : WeierstrassCurve F}
    (C : VariableChange F) (hC : C • W = W') : W.toAffine.Point ≃+ W'.toAffine.Point :=
  (Affine.Point.addEquivVariableChange W C).symm.trans (pointAddEquivOfEq hC)

theorem pointAddEquivVariableChange_def {W W' : WeierstrassCurve F}
    (C : VariableChange F) (hC : C • W = W') : pointAddEquivVariableChange C hC =
      (Affine.Point.addEquivVariableChange W C).symm.trans (pointAddEquivOfEq hC) := by
  unfold pointAddEquivVariableChange; rfl

@[simp, grind =] theorem pointAddEquivVariableChange_one (W : WeierstrassCurve F)
    (h1 : (1 : VariableChange F) • W = W := one_smul _ W) :
    pointAddEquivVariableChange 1 h1 = AddEquiv.refl W.toAffine.Point := by
  ext P; rcases P with _ | ⟨x, y, h⟩
  · rw [← Affine.Point.zero_def, map_zero, AddEquiv.refl_apply]
  · simp [pointAddEquivVariableChange, pointAddEquivOfEq, Affine.Point.cast_some h1,
      VariableChange.inv_def, VariableChange.one_def]

@[simp, grind =] theorem pointAddEquivVariableChange_trans {W₁ W₂ W₃ : WeierstrassCurve F}
    (C₁ : VariableChange F) (h₁ : C₁ • W₁ = W₂) (C₂ : VariableChange F) (h₂ : C₂ • W₂ = W₃) :
    (pointAddEquivVariableChange C₁ h₁).trans (pointAddEquivVariableChange C₂ h₂) =
      pointAddEquivVariableChange (C₂ * C₁) (by rw [mul_smul, h₁, h₂]) := by
  subst h₁ h₂; apply AddEquiv.symm_bijective.injective; ext P
  rcases P with _ | ⟨x, y, h⟩
  · rw [← Affine.Point.zero_def, map_zero, map_zero]
  · change Affine.Point.addEquivVariableChange W₁ C₁
        (Affine.Point.addEquivVariableChange (C₁ • W₁) C₂ (.some x y h)) =
      Affine.Point.addEquivVariableChange W₁ (C₂ * C₁) (cast (congrArg
        (fun V : WeierstrassCurve F ↦ V.toAffine.Point) (mul_smul C₂ C₁ W₁).symm) (.some x y h))
    rw [Affine.Point.cast_some (mul_smul C₂ C₁ W₁).symm]
    simp only [Affine.Point.coe_addEquivVariableChange, Affine.Point.equivVariableChange_some,
      Affine.Point.some.injEq, VariableChange.mul_def, Units.val_mul]
    constructor <;> ring

private lemma pointAddEquivVariableChange_congr {W W' : WeierstrassCurve F}
    {C₁ C₂ : VariableChange F} (hC : C₁ = C₂) (h₁ : C₁ • W = W') (h₂ : C₂ • W = W') :
    pointAddEquivVariableChange C₁ h₁ = pointAddEquivVariableChange C₂ h₂ := by
  subst hC; rfl

@[simp, grind =] theorem pointAddEquivVariableChange_symm {W W' : WeierstrassCurve F}
    (C : VariableChange F) (hC : C • W = W') : (pointAddEquivVariableChange C hC).symm =
      pointAddEquivVariableChange C⁻¹ (by rw [← hC, inv_smul_smul]) := by
  ext P; rw [AddEquiv.symm_apply_eq]
  have hcomp := AddEquiv.congr_fun
    (pointAddEquivVariableChange_trans C⁻¹ (by rw [← hC, inv_smul_smul]) C hC) P
  simp only [AddEquiv.trans_apply] at hcomp
  rw [hcomp, pointAddEquivVariableChange_congr (mul_inv_cancel C) _ (one_smul _ W'),
    pointAddEquivVariableChange_one]; rfl

@[simp] theorem pointAddEquivVariableChange_some {W W' : WeierstrassCurve F}
    (C : VariableChange F) (hC : C • W = W') {x y : F} (hxy : W.toAffine.Nonsingular x y) :
    pointAddEquivVariableChange C hC (.some x y hxy) =
      .some (((C⁻¹).u : F) ^ 2 * x + (C⁻¹).r)
        (((C⁻¹).u : F) ^ 3 * y + ((C⁻¹).u : F) ^ 2 * (C⁻¹).s * x + (C⁻¹).t)
        (hC ▸ (Affine.variableChange_nonsingular (C • W) C⁻¹ x y).mpr
          ((inv_smul_smul C W).symm ▸ hxy)) := by
  subst hC; rw [pointAddEquivVariableChange_def, AddEquiv.trans_apply, pointAddEquivOfEq_rfl,
    AddEquiv.refl_apply, Affine.Point.coe_addEquivVariableChange_symm,
    Affine.Point.equivVariableChange_symm_some]

end VariableChangePoint

/-! ### Explicit rational and polynomial isogeny constructors on short Weierstrass curves -/

section ShortRat

open TauCeti TauCeti.Isogeny WeierstrassCurve.Affine

variable {F : Type*} [Field F]

private lemma aeval_genericX_ne_zero {W : WeierstrassCurve.Affine F} {p : F[X]} (hp : p ≠ 0) :
    aeval W.genericX p ≠ 0 := by
  rw [← algebraMap_eq_aeval_genericX]
  exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective F[X] W.FunctionField)).mpr hp

private lemma shortCurve_generic_equation (A B : F) : let W := (shortCurve A B).toAffine
    W.genericY ^ 2 = W.genericX ^ 3 + algebraMap F W.FunctionField A * W.genericX +
      algebraMap F W.FunctionField B := by
  intro W; have heq := W.equation_genericX_genericY
  dsimp only [W, WeierstrassCurve.Affine.baseChange] at heq
  rwa [WeierstrassCurve.baseChange_shortCurve, WeierstrassCurve.shortCurve_equation_iff] at heq

private noncomputable def shortRatPullback {A B A' B' : F} (numX denX numY denY : F[X])
    (hdenX : denX ≠ 0) (hdenY : denY ≠ 0)
    (heq : (numY ^ 2 * (X ^ 3 + C A * X + C B)) * denX ^ 3 =
      (numX ^ 3 + C A' * numX * denX ^ 2 + C B' * denX ^ 3) * denY ^ 2) :
    CoordinatePullback (shortCurve A B).toAffine (shortCurve A' B').toAffine := by
  let W₁ := (shortCurve A B).toAffine
  refine CoordinateRing.evalAlgHom (x := aeval W₁.genericX numX / aeval W₁.genericX denX)
    (y := (aeval W₁.genericX numY / aeval W₁.genericX denY) * W₁.genericY) ?_
  dsimp only [WeierstrassCurve.Affine.baseChange]
  rw [WeierstrassCurve.baseChange_shortCurve, WeierstrassCurve.shortCurve_equation_iff]
  have hpoly := congrArg (aeval W₁.genericX) heq
  simp only [map_mul, map_add, map_pow, aeval_X, aeval_C] at hpoly
  field_simp [aeval_genericX_ne_zero hdenX, aeval_genericX_ne_zero hdenY]
  linear_combination (aeval W₁.genericX numY) ^ 2 * (aeval W₁.genericX denX) ^ 3 *
    shortCurve_generic_equation A B + hpoly

/-- Construct an explicit `TauCeti.Isogeny` between two short Weierstrass curves from rational
coordinate polynomials `x₂ = numX(x₁) / denX(x₁)` and `y₂ = (numY(x₁) / denY(x₁)) * y₁`. -/
noncomputable def ofShortRat {A B A' B' : F} (numX denX numY denY : F[X])
    (hdenX : denX ≠ 0) (hdenY : denY ≠ 0) (hdeg : denX.natDegree < numX.natDegree)
    (heq : (numY ^ 2 * (X ^ 3 + C A * X + C B)) * denX ^ 3 =
      (numX ^ 3 + C A' * numX * denX ^ 2 + C B' * denX ^ 3) * denY ^ 2) :
    Isogeny (shortCurve A B).toAffine (shortCurve A' B').toAffine where
  pullback := shortRatPullback numX denX numY denY hdenX hdenY heq
  mapsInfinity := by
    let W₁ := (shortCurve A B).toAffine; let W₂ := (shortCurve A' B').toAffine
    rw [CoordinatePullback.mapsInfinity_iff_one_lt_infinityPlace]
    have hx : shortRatPullback numX denX numY denY hdenX hdenY heq
        (algebraMap F[X] W₂.CoordinateRing X) =
        algebraMap F[X] W₁.FunctionField numX / algebraMap F[X] W₁.FunctionField denX := by
      dsimp only [shortRatPullback]; rw [AdjoinRoot.algebraMap_eq, CoordinateRing.evalAlgHom_of_X,
        algebraMap_eq_aeval_genericX, algebraMap_eq_aeval_genericX]
    have hnumX : numX ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg; omega
    have hvx := one_lt_infinityPlace_X W₁
    rw [hx, map_div₀, val_algebraMap_eq_pow_natDegree (infinityPlace W₁) hvx hnumX,
      val_algebraMap_eq_pow_natDegree (infinityPlace W₁) hvx hdenX,
      lt_div_iff₀ (pow_pos (zero_lt_one.trans hvx) _), one_mul]
    exact pow_lt_pow_right₀ hvx hdeg

private lemma shortPoly_rat_eq {A B A' B' : F} {p ψ r : F[X]}
    (heq : r ^ 2 * (X ^ 3 + C A * X + C B) = p ^ 3 + C A' * p * ψ ^ 4 + C B' * ψ ^ 6) :
    (r ^ 2 * (X ^ 3 + C A * X + C B)) * (ψ ^ 2) ^ 3 =
      (p ^ 3 + C A' * p * (ψ ^ 2) ^ 2 + C B' * (ψ ^ 2) ^ 3) * (ψ ^ 3) ^ 2 := by
  calc (r ^ 2 * (X ^ 3 + C A * X + C B)) * (ψ ^ 2) ^ 3
      = (r ^ 2 * (X ^ 3 + C A * X + C B)) * ψ ^ 6 := by ring
    _ = (p ^ 3 + C A' * p * ψ ^ 4 + C B' * ψ ^ 6) * ψ ^ 6 := by rw [heq]
    _ = (p ^ 3 + C A' * p * (ψ ^ 2) ^ 2 + C B' * (ψ ^ 2) ^ 3) * (ψ ^ 3) ^ 2 := by ring

/-- Construct an explicit isogeny between short Weierstrass curves from `p ψ r : F[X]`. -/
noncomputable def ofShortPoly {A B A' B' : F} (p ψ r : F[X])
    (hψ : ψ ≠ 0) (hdeg : 2 * ψ.natDegree < p.natDegree)
    (heq : r ^ 2 * (X ^ 3 + C A * X + C B) = p ^ 3 + C A' * p * ψ ^ 4 + C B' * ψ ^ 6) :
    Isogeny (shortCurve A B).toAffine (shortCurve A' B').toAffine :=
  ofShortRat p (ψ ^ 2) r (ψ ^ 3) (pow_ne_zero 2 hψ) (pow_ne_zero 3 hψ)
    (by simpa [natDegree_pow] using hdeg) (shortPoly_rat_eq heq)

end ShortRat

/-! ### Structural `List ℤ` polynomial arithmetic and `ofShortPolyInt` -/

section FastIntPoly

open TauCeti

/-- Evaluate a coefficient list `[a₀, a₁, ...]` to `Polynomial ℤ`. -/
noncomputable def polyEvalToPolynomial (cs : List ℤ) : ℤ[X] :=
  cs.foldr (fun a acc ↦ C a + X * acc) 0

@[simp] theorem polyEvalToPolynomial_nil : polyEvalToPolynomial [] = 0 := by
  unfold polyEvalToPolynomial; rfl

@[simp] theorem polyEvalToPolynomial_cons (a : ℤ) (cs : List ℤ) :
    polyEvalToPolynomial (a :: cs) = C a + X * polyEvalToPolynomial cs := by
  unfold polyEvalToPolynomial; rfl

/-- Scale a coefficient list by an integer constant. -/
@[expose] def polyScaleFast (c : ℤ) (cs : List ℤ) : List ℤ := cs.map (c * ·)

/-- Add two coefficient lists componentwise. -/
@[expose] def polyAddFast : List ℤ → List ℤ → List ℤ
  | [], ys => ys | xs, [] => xs | x :: xs, y :: ys => (x + y) :: polyAddFast xs ys

/-- Subtract two coefficient lists componentwise. -/
@[expose] def polySubFast : List ℤ → List ℤ → List ℤ
  | xs, [] => xs | [], y :: ys => (-y) :: polySubFast [] ys
  | x :: xs, y :: ys => (x - y) :: polySubFast xs ys

/-- Multiply two coefficient lists structurally. -/
@[expose] def polyMulFast : List ℤ → List ℤ → List ℤ
  | [], _ => [] | x :: xs, ys => polyAddFast (polyScaleFast x ys) (0 :: polyMulFast xs ys)

/-- Raise a coefficient list to a natural power. -/
@[expose] def polyPowFast (cs : List ℤ) : ℕ → List ℤ
  | 0 => [1] | n + 1 => polyMulFast cs (polyPowFast cs n)

/-- Check whether every coefficient in a list is zero. -/
@[expose] def polyIsZero (cs : List ℤ) : Bool := cs.all (· == 0)

/-- Structural equality check modulo trailing zeros. -/
@[expose] def polyEqFast (xs ys : List ℤ) : Bool := polyIsZero (polySubFast xs ys)

@[simp] theorem polyEvalToPolynomial_polyScaleFast (c : ℤ) (cs : List ℤ) :
    polyEvalToPolynomial (polyScaleFast c cs) = C c * polyEvalToPolynomial cs := by
  induction cs with
  | nil => simp [polyScaleFast]
  | cons a cs ih =>
    change polyEvalToPolynomial ((c * a) :: polyScaleFast c cs) = _
    simp only [polyEvalToPolynomial_cons, ih, map_mul]; ring

@[simp] theorem polyEvalToPolynomial_polyAddFast (xs ys : List ℤ) :
    polyEvalToPolynomial (polyAddFast xs ys) =
      polyEvalToPolynomial xs + polyEvalToPolynomial ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [polyAddFast]
  | cons x xs ih =>
    cases ys with
    | nil => simp [polyAddFast]
    | cons y ys => simp only [polyAddFast, polyEvalToPolynomial_cons, ih, map_add]; ring

@[simp] theorem polyEvalToPolynomial_polySubFast (xs ys : List ℤ) :
    polyEvalToPolynomial (polySubFast xs ys) =
      polyEvalToPolynomial xs - polyEvalToPolynomial ys := by
  induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil => simp [polySubFast]
    | cons y ys ihy =>
      change polyEvalToPolynomial ((-y) :: polySubFast [] ys) =
        polyEvalToPolynomial [] - polyEvalToPolynomial (y :: ys)
      simp only [polyEvalToPolynomial_cons, polyEvalToPolynomial_nil, ihy, map_neg]; ring
  | cons x xs ih =>
    cases ys with
    | nil => simp [polySubFast]
    | cons y ys => simp only [polySubFast, polyEvalToPolynomial_cons, ih, map_sub]; ring

@[simp] theorem polyEvalToPolynomial_polyMulFast (xs ys : List ℤ) :
    polyEvalToPolynomial (polyMulFast xs ys) =
      polyEvalToPolynomial xs * polyEvalToPolynomial ys := by
  induction xs with
  | nil => simp [polyMulFast]
  | cons x xs ih =>
    simp only [polyMulFast, polyEvalToPolynomial_polyAddFast, polyEvalToPolynomial_polyScaleFast,
      polyEvalToPolynomial_cons, ih, map_zero, zero_add]; ring

@[simp] theorem polyEvalToPolynomial_polyPowFast (cs : List ℤ) (n : ℕ) :
    polyEvalToPolynomial (polyPowFast cs n) = polyEvalToPolynomial cs ^ n := by
  induction n with
  | zero => simp [polyPowFast]
  | succ n ih => simp only [polyPowFast, polyEvalToPolynomial_polyMulFast, ih, pow_succ']

theorem polyEvalToPolynomial_eq_zero_of_polyIsZero {cs : List ℤ} (h : polyIsZero cs = true) :
    polyEvalToPolynomial cs = 0 := by
  induction cs with
  | nil => simp
  | cons a cs ih =>
    simp only [polyIsZero, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, ih h.2]

theorem polyEvalToPolynomial_eq_of_polyEqFast {xs ys : List ℤ} (h : polyEqFast xs ys = true) :
    polyEvalToPolynomial xs = polyEvalToPolynomial ys := by
  have hsub := polyEvalToPolynomial_eq_zero_of_polyIsZero h
  rwa [polyEvalToPolynomial_polySubFast, sub_eq_zero] at hsub

/-- Bridge a cleared-denominator `List ℤ` identity to the `ℚ[X]` short-curve isogeny equation. -/
theorem shortPoly_rat_eq_of_polyEqFast {pL ψL rL : List ℤ} (D : ℤ) (hD : D ≠ 0)
    (a4 a6 a4' a6' : ℤ) {A B A' B' : ℚ}
    (hA : (D : ℚ) * A = a4) (hB : (D : ℚ) * B = a6)
    (hA' : (D : ℚ) * A' = a4') (hB' : (D : ℚ) * B' = a6')
    (heq : polyEqFast (polyMulFast (polyPowFast rL 2) (polyAddFast [a6, a4, 0, D] []))
      (polyAddFast (polyScaleFast D (polyPowFast pL 3))
        (polyAddFast (polyMulFast [a4'] (polyMulFast pL (polyPowFast ψL 4)))
          (polyMulFast [a6'] (polyPowFast ψL 6)))) = true) :
    (polyEvalToPolynomial rL).map (algebraMap ℤ ℚ) ^ 2 * (X ^ 3 + C A * X + C B) =
      (polyEvalToPolynomial pL).map (algebraMap ℤ ℚ) ^ 3 + C A' * (polyEvalToPolynomial pL).map
        (algebraMap ℤ ℚ) * (polyEvalToPolynomial ψL).map (algebraMap ℤ ℚ) ^ 4 +
        C B' * (polyEvalToPolynomial ψL).map (algebraMap ℤ ℚ) ^ 6 := by
  have hz := congrArg (Polynomial.map (algebraMap ℤ ℚ)) (polyEvalToPolynomial_eq_of_polyEqFast heq)
  simp only [polyEvalToPolynomial_polyMulFast, polyEvalToPolynomial_polyPowFast,
    polyEvalToPolynomial_polyAddFast, polyEvalToPolynomial_polyScaleFast,
    polyEvalToPolynomial_cons, polyEvalToPolynomial_nil, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, mul_zero, add_zero] at hz
  apply mul_left_cancel₀ (C_ne_zero.mpr (Int.cast_ne_zero.mpr hD))
  have hCD : ∀ m : ℤ, Polynomial.map (algebraMap ℤ ℚ) (C m) = C (m : ℚ) := fun m ↦ by
    rw [Polynomial.map_C, eq_intCast]
  rw [hCD a6, hCD a4, hCD D, hCD a4', hCD a6',
    show Polynomial.map (algebraMap ℤ ℚ) (C 0) = 0 by simp] at hz
  rw [← show C (D : ℚ) * C A = C (a4 : ℚ) from by rw [← C_mul, hA],
    ← show C (D : ℚ) * C B = C (a6 : ℚ) from by rw [← C_mul, hB],
    ← show C (D : ℚ) * C A' = C (a4' : ℚ) from by rw [← C_mul, hA'],
    ← show C (D : ℚ) * C B' = C (a6' : ℚ) from by rw [← C_mul, hB']] at hz
  linear_combination hz

/-- Bridge an integer Bézout equation `u * p + v * ψ = C c` (`c ≠ 0`) to `IsCoprime`. -/
theorem isCoprime_map_of_bezout {F : Type*} [Field F] [CharZero F]
    {p ψ u v : ℤ[X]} {c : ℤ} (hc : c ≠ 0) (hbez : u * p + v * ψ = C c) :
    IsCoprime (p.map (algebraMap ℤ F)) (ψ.map (algebraMap ℤ F)) := by
  have hcF : algebraMap ℤ F c ≠ 0 := by
    rw [algebraMap_int_eq, eq_intCast]; exact Int.cast_ne_zero.mpr hc
  refine ⟨C (algebraMap ℤ F c)⁻¹ * u.map (algebraMap ℤ F),
    C (algebraMap ℤ F c)⁻¹ * v.map (algebraMap ℤ F), ?_⟩
  have hm := congrArg (Polynomial.map (algebraMap ℤ F)) hbez
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at hm
  calc (C (algebraMap ℤ F c)⁻¹ * u.map (algebraMap ℤ F)) * p.map (algebraMap ℤ F) +
        (C (algebraMap ℤ F c)⁻¹ * v.map (algebraMap ℤ F)) * ψ.map (algebraMap ℤ F)
      = C (algebraMap ℤ F c)⁻¹ * (u.map (algebraMap ℤ F) * p.map (algebraMap ℤ F) +
          v.map (algebraMap ℤ F) * ψ.map (algebraMap ℤ F)) := by ring
    _ = 1 := by rw [hm, ← C_mul, inv_mul_cancel₀ hcF, C_1]

private lemma map_shortPoly_rat_to_field (F : Type*) [Field F] [Algebra ℚ F]
    {A B A' B' : ℚ} {p ψ r : ℤ[X]}
    (heq : r.map (algebraMap ℤ ℚ) ^ 2 * (X ^ 3 + C A * X + C B) =
      p.map (algebraMap ℤ ℚ) ^ 3 + C A' * p.map (algebraMap ℤ ℚ) * ψ.map (algebraMap ℤ ℚ) ^ 4 +
        C B' * ψ.map (algebraMap ℤ ℚ) ^ 6) :
    r.map (algebraMap ℤ F) ^ 2 * (X ^ 3 + C (algebraMap ℚ F A) * X + C (algebraMap ℚ F B)) =
      p.map (algebraMap ℤ F) ^ 3 + C (algebraMap ℚ F A') * p.map (algebraMap ℤ F) *
        ψ.map (algebraMap ℤ F) ^ 4 + C (algebraMap ℚ F B') * ψ.map (algebraMap ℤ F) ^ 6 := by
  have heqF := congrArg (Polynomial.map (algebraMap ℚ F)) heq
  simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ F] using heqF

/-- Construct an explicit isogeny over any `ℚ`-algebra field `F` from `p ψ r : ℤ[X]`. -/
noncomputable def ofShortPolyInt {F : Type*} [Field F] [Algebra ℚ F]
    (A B A' B' : ℚ) (p ψ r : ℤ[X]) (hψ : ψ ≠ 0) (hdeg : 2 * ψ.natDegree < p.natDegree)
    (heq : r.map (algebraMap ℤ ℚ) ^ 2 * (X ^ 3 + C A * X + C B) =
      p.map (algebraMap ℤ ℚ) ^ 3 + C A' * p.map (algebraMap ℤ ℚ) * ψ.map (algebraMap ℤ ℚ) ^ 4 +
        C B' * ψ.map (algebraMap ℤ ℚ) ^ 6) :
    Isogeny (shortCurve (algebraMap ℚ F A) (algebraMap ℚ F B)).toAffine
      (shortCurve (algebraMap ℚ F A') (algebraMap ℚ F B')).toAffine :=
  have : CharZero F := ⟨fun _ _ h ↦ Nat.cast_injective (R := ℚ)
    ((algebraMap ℚ F).injective (by simpa using h))⟩
  have hinj : Function.Injective (algebraMap ℤ F) := Int.cast_injective
  ofShortPoly (p.map (algebraMap ℤ F)) (ψ.map (algebraMap ℤ F)) (r.map (algebraMap ℤ F))
    (fun h0 ↦ hψ ((Polynomial.map_eq_zero_iff hinj).mp h0))
    (by rwa [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj])
    (map_shortPoly_rat_to_field F heq)

end FastIntPoly

/-! ### Explicit Vélu formulas of degree `2` and `3` on short curves -/

section VeluSmallDegree

open TauCeti

variable {F : Type*} [Field F]

private lemma shortCurve_isElliptic_two_ne_zero {A B : F} (hE : (shortCurve A B).IsElliptic) :
    (2 : F) ≠ 0 := fun h2 ↦ by
  have hΔ := ((shortCurve A B).isElliptic_iff).mp hE
  rw [Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆, show (16 : F) = 2 ^ 4 by norm_num, h2,
    zero_pow (by decide), neg_zero, zero_mul] at hΔ; exact hΔ.ne_zero rfl

private lemma veluDegTwo_t_ne_zero {A B x₀ : F} (hE : (shortCurve A B).IsElliptic)
    (hx₀ : x₀ ^ 3 + A * x₀ + B = 0) : 3 * x₀ ^ 2 + A ≠ 0 := fun ht ↦ by
  have hΔ := ((shortCurve A B).isElliptic_iff).mp hE
  rw [Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆, eq_neg_of_add_eq_zero_right hx₀,
    show 4 * A ^ 3 + 27 * (-(x₀ ^ 3 + A * x₀)) ^ 2 =
      (3 * x₀ ^ 2 + A) ^ 2 * (3 * x₀ ^ 2 + 4 * A) by ring,
    ht, zero_pow two_ne_zero, zero_mul, mul_zero] at hΔ; exact hΔ.ne_zero rfl

/-- The codomain short curve of a degree-`2` Vélu isogeny is elliptic. -/
theorem isElliptic_veluDegTwoCodomain {A B x₀ : F} (hE : (shortCurve A B).IsElliptic)
    (hx₀ : x₀ ^ 3 + A * x₀ + B = 0) :
    (shortCurve (A - 5 * (3 * x₀ ^ 2 + A)) (B - 7 * (x₀ * (3 * x₀ ^ 2 + A)))).IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero, Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]
  have hB : B = -(x₀ ^ 3 + A * x₀) := eq_neg_of_add_eq_zero_right hx₀
  have hΔ := ((shortCurve A B).isElliptic_iff).mp hE
  rw [isUnit_iff_ne_zero, Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆, hB,
    show -16 * (4 * A ^ 3 + 27 * (-(x₀ ^ 3 + A * x₀)) ^ 2) =
      -16 * (3 * x₀ ^ 2 + A) ^ 2 * (4 * (3 * x₀ ^ 2 + A) - 9 * x₀ ^ 2) by ring] at hΔ
  have h2 := shortCurve_isElliptic_two_ne_zero hE
  have hlin : 4 * (3 * x₀ ^ 2 + A) - 9 * x₀ ^ 2 ≠ 0 := fun h0 ↦ hΔ (by rw [h0, mul_zero])
  rw [hB, show -16 * (4 * (A - 5 * (3 * x₀ ^ 2 + A)) ^ 3 +
      27 * (-(x₀ ^ 3 + A * x₀) - 7 * (x₀ * (3 * x₀ ^ 2 + A))) ^ 2) =
      256 * (3 * x₀ ^ 2 + A) * (4 * (3 * x₀ ^ 2 + A) - 9 * x₀ ^ 2) ^ 2 by ring]
  exact mul_ne_zero
    (mul_ne_zero (by rw [show (256 : F) = 2 ^ 8 by norm_num]; exact pow_ne_zero 8 h2)
      (veluDegTwo_t_ne_zero hE hx₀))
    (pow_ne_zero 2 hlin)

private lemma natDegree_veluDegTwo_numX (x₀ t : F) : (X ^ 2 - C x₀ * X + C t).natDegree = 2 := by
  rw [show X ^ 2 - C x₀ * X + C t = X ^ 2 + (-C x₀ * X + C t) by ring,
    natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · calc (-C x₀ * X + C t).natDegree ≤ max (-C x₀ * X).natDegree (C t).natDegree :=
          natDegree_add_le _ _
      _ ≤ 1 := max_le (natDegree_mul_le.trans (by simp)) (by simp)
      _ < (X ^ 2 : F[X]).natDegree := by simp

private lemma veluDegTwo_eq {A B x₀ : F} (hx₀ : x₀ ^ 3 + A * x₀ + B = 0) :
    let t := 3 * x₀ ^ 2 + A; let numX := X ^ 2 - C x₀ * X + C t; let denX := X - C x₀
    let numY := (X - C x₀) ^ 2 - C t; let denY := (X - C x₀) ^ 2
    (numY ^ 2 * (X ^ 3 + C A * X + C B)) * denX ^ 3 =
      (numX ^ 3 + C (A - 5 * t) * numX * denX ^ 2 + C (B - 7 * (x₀ * t)) * denX ^ 3) *
        denY ^ 2 := by
  intro t numX denX numY denY; rw [eq_neg_of_add_eq_zero_right hx₀]
  dsimp only [numX, denX, numY, denY, t]; simp only [map_neg, map_sub, map_mul, map_add, map_pow,
    map_ofNat]; ring

/-- Explicit Vélu degree-`2` isogeny on `shortCurve A B` quotienting by `(x₀, 0)`. -/
noncomputable def veluDegTwo {A B x₀ : F}
    (hx₀ : x₀ ^ 3 + A * x₀ + B = 0) : Isogeny (shortCurve A B).toAffine
      (shortCurve (A - 5 * (3 * x₀ ^ 2 + A)) (B - 7 * (x₀ * (3 * x₀ ^ 2 + A)))).toAffine :=
  ofShortRat (X ^ 2 - C x₀ * X + C (3 * x₀ ^ 2 + A)) (X - C x₀)
    ((X - C x₀) ^ 2 - C (3 * x₀ ^ 2 + A)) ((X - C x₀) ^ 2)
    (X_sub_C_ne_zero x₀) (pow_ne_zero 2 (X_sub_C_ne_zero x₀))
    (by rw [natDegree_veluDegTwo_numX]; simp) (veluDegTwo_eq hx₀)

private lemma veluDegThree_uP_ne_zero {A B x₀ : F} (hE : (shortCurve A B).IsElliptic)
    (hψ₃ : 3 * x₀ ^ 4 + 6 * A * x₀ ^ 2 + 12 * B * x₀ - A ^ 2 = 0) :
    4 * (x₀ ^ 3 + A * x₀ + B) ≠ 0 := fun hu ↦ by
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num]
    exact pow_ne_zero 2 (shortCurve_isElliptic_two_ne_zero hE)
  have hx₀ : x₀ ^ 3 + A * x₀ + B = 0 := (mul_eq_zero.mp hu).resolve_left h4
  exact veluDegTwo_t_ne_zero hE hx₀ (sq_eq_zero_iff.mp (by linear_combination -hψ₃ + 12 * x₀ * hx₀))

/-- The codomain short curve of a degree-`3` Vélu isogeny is elliptic. -/
theorem isElliptic_veluDegThreeCodomain {A B x₀ : F} (hE : (shortCurve A B).IsElliptic)
    (hψ₃ : 3 * x₀ ^ 4 + 6 * A * x₀ ^ 2 + 12 * B * x₀ - A ^ 2 = 0) :
    let tP := 2 * (3 * x₀ ^ 2 + A); let uP := 4 * (x₀ ^ 3 + A * x₀ + B); let wP := uP + x₀ * tP
    (shortCurve (A - 5 * tP) (B - 7 * wP)).IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero, Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]
  have hΔ := ((shortCurve A B).isElliptic_iff).mp hE
  rw [isUnit_iff_ne_zero, Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆] at hΔ
  have h16 : (-16 : F) ≠ 0 := by
    rw [show (-16 : F) = -(2 ^ 4) by norm_num]
    exact neg_ne_zero.mpr (pow_ne_zero 4 (shortCurve_isElliptic_two_ne_zero hE))
  have hD : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := fun h0 ↦ hΔ (by rw [h0, mul_zero])
  set tP := 2 * (3 * x₀ ^ 2 + A); set uP := 4 * (x₀ ^ 3 + A * x₀ + B); set wP := uP + x₀ * tP
  have hid : (4 * (A - 5 * tP) ^ 3 + 27 * (B - 7 * wP) ^ 2) * (x₀ ^ 3 + A * x₀ + B) ^ 4 =
      (4 * A ^ 3 + 27 * B ^ 2) ^ 3 := by
    dsimp only [wP, uP, tP]
    linear_combination (11664 * A * B ^ 4 + 1296 * A ^ 4 * B ^ 2 + 64 * A ^ 7 +
      27216 * x₀ * A ^ 2 * B ^ 3 + 768 * x₀ * A ^ 5 * B + 15066 * x₀ ^ 2 * B ^ 4 +
      34488 * x₀ ^ 2 * A ^ 3 * B ^ 2 + 384 * x₀ ^ 2 * A ^ 6 + 68796 * x₀ ^ 3 * A * B ^ 3 +
      20880 * x₀ ^ 3 * A ^ 4 * B + 120933 * x₀ ^ 4 * A ^ 2 * B ^ 2 + 5412 * x₀ ^ 4 * A ^ 5 +
      42120 * x₀ ^ 5 * B ^ 3 + 92412 * x₀ ^ 5 * A ^ 3 * B + 142722 * x₀ ^ 6 * A * B ^ 2 +
      26820 * x₀ ^ 6 * A ^ 4 + 159084 * x₀ ^ 7 * A ^ 2 * B + 55161 * x₀ ^ 8 * B ^ 2 +
      59220 * x₀ ^ 8 * A ^ 3 + 120852 * x₀ ^ 9 * A * B + 66096 * x₀ ^ 10 * A ^ 2 +
      34020 * x₀ ^ 11 * B + 36720 * x₀ ^ 12 * A + 8100 * x₀ ^ 14) * hψ₃
  exact mul_ne_zero h16 fun h0 ↦ pow_ne_zero 3 hD (by rw [← hid, h0, zero_mul])

private lemma natDegree_veluDegThree_p (x₀ tP uP : F) :
    (X * (X - C x₀) ^ 2 + C tP * (X - C x₀) + C uP).natDegree = 3 := by
  rw [show X * (X - C x₀) ^ 2 + C tP * (X - C x₀) + C uP =
      X ^ 3 + (C (-2 * x₀) * X ^ 2 + C (x₀ ^ 2 + tP) * X + C (-x₀ * tP + uP)) by
    simp only [map_add, map_mul, map_neg, map_pow, map_ofNat]; ring,
    natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · calc (C (-2 * x₀) * X ^ 2 + C (x₀ ^ 2 + tP) * X + C (-x₀ * tP + uP)).natDegree
        ≤ max (C (-2 * x₀) * X ^ 2 + C (x₀ ^ 2 + tP) * X).natDegree
            (C (-x₀ * tP + uP)).natDegree := natDegree_add_le _ _
      _ ≤ 2 := max_le ((natDegree_add_le _ _).trans (max_le
          ((natDegree_C_mul_le _ _).trans (by simp)) ((natDegree_C_mul_le _ _).trans (by simp))))
          ((natDegree_C _).le.trans (by simp))
      _ < (X ^ 3 : F[X]).natDegree := by simp

private lemma veluDegThree_eq {A B x₀ : F}
    (hψ₃ : 3 * x₀ ^ 4 + 6 * A * x₀ ^ 2 + 12 * B * x₀ - A ^ 2 = 0) :
    let tP := 2 * (3 * x₀ ^ 2 + A); let uP := 4 * (x₀ ^ 3 + A * x₀ + B); let wP := uP + x₀ * tP
    let ψ : F[X] := X - C x₀; let p : F[X] := X * ψ ^ 2 + C tP * ψ + C uP
    let r : F[X] := p.derivative * ψ - 2 * p * ψ.derivative
    r ^ 2 * (X ^ 3 + C A * X + C B) =
      p ^ 3 + C (A - 5 * tP) * p * ψ ^ 4 + C (B - 7 * wP) * ψ ^ 6 := by
  intro tP uP wP ψ p r
  have hr_eq : r = ψ ^ 3 - C tP * ψ - C (2 * uP) := by
    have hdψ : ψ.derivative = 1 := by dsimp [ψ]; simp
    have hdp : p.derivative = ψ ^ 2 + X * (2 * ψ) + C tP := by
      dsimp only [p]; simp only [derivative_add, derivative_mul, derivative_X, derivative_C,
        one_mul, zero_mul, zero_add, add_zero, derivative_pow, Nat.cast_ofNat, hdψ, mul_one,
        C_ofNat]; ring
    dsimp only [r]; rw [hdp, hdψ]; dsimp only [p, ψ]; simp only [map_mul, map_ofNat]; ring
  rw [hr_eq]; dsimp only [p, ψ, wP, uP, tP]
  have hCψ₃ := congrArg C hψ₃
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_zero] at hCψ₃ ⊢
  linear_combination (-6 * (X - C x₀) ^ 5 + 4 * (3 * C x₀ ^ 2 + C A) * (X - C x₀) ^ 3 +
    12 * (C x₀ ^ 3 + C A * C x₀ + C B) * (X - C x₀) ^ 2) * hCψ₃

/-- Explicit Vélu degree-`3` isogeny on `shortCurve A B` quotienting by a `3`-torsion subgroup. -/
noncomputable def veluDegThree {A B x₀ : F}
    (hψ₃ : 3 * x₀ ^ 4 + 6 * A * x₀ ^ 2 + 12 * B * x₀ - A ^ 2 = 0) :
    let tP := 2 * (3 * x₀ ^ 2 + A); let uP := 4 * (x₀ ^ 3 + A * x₀ + B); let wP := uP + x₀ * tP
    Isogeny (shortCurve A B).toAffine (shortCurve (A - 5 * tP) (B - 7 * wP)).toAffine :=
  let tP := 2 * (3 * x₀ ^ 2 + A); let uP := 4 * (x₀ ^ 3 + A * x₀ + B)
  let ψ : F[X] := X - C x₀; let p : F[X] := X * ψ ^ 2 + C tP * ψ + C uP
  ofShortPoly p ψ (p.derivative * ψ - 2 * p * ψ.derivative) (X_sub_C_ne_zero x₀)
    (by rw [natDegree_veluDegThree_p]; dsimp [ψ]; simp) (veluDegThree_eq hψ₃)

/-- Twisting a short elliptic curve by `d : Fˣ` preserves ellipticity. -/
theorem isElliptic_shortCurve_twist (A B : F) (hE : (shortCurve A B).IsElliptic) (d : Fˣ) :
    (shortCurve ((d : F) ^ 2 * A) ((d : F) ^ 3 * B)).IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero, Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]
  have hΔ := ((shortCurve A B).isElliptic_iff).mp hE
  rw [isUnit_iff_ne_zero, Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆] at hΔ
  rw [show -16 * (4 * ((d : F) ^ 2 * A) ^ 3 + 27 * ((d : F) ^ 3 * B) ^ 2) =
    (d : F) ^ 6 * (-16 * (4 * A ^ 3 + 27 * B ^ 2)) by ring]
  exact mul_ne_zero (pow_ne_zero 6 d.ne_zero) hΔ

end VeluSmallDegree

/-! ### Degree and pullback lemmas for explicit `TauCeti.Isogeny` constructors -/

section ExplicitIsogenyProps

open TauCeti TauCeti.Isogeny WeierstrassCurve.Affine

variable {F : Type*} [Field F]

@[simp] theorem pullback_of_X_ofShortRat {A B A' B' : F} (numX denX numY denY : F[X])
    (hdenX : denX ≠ 0) (hdenY : denY ≠ 0) (hdeg : denX.natDegree < numX.natDegree)
    (heq : (numY ^ 2 * (X ^ 3 + C A * X + C B)) * denX ^ 3 =
      (numX ^ 3 + C A' * numX * denX ^ 2 + C B' * denX ^ 3) * denY ^ 2) :
    (ofShortRat numX denX numY denY hdenX hdenY hdeg heq).pullback
        (AdjoinRoot.of (shortCurve A' B').toAffine.polynomial X) =
      aeval (shortCurve A B).toAffine.genericX numX /
        aeval (shortCurve A B).toAffine.genericX denX := CoordinateRing.evalAlgHom_of_X _

@[simp] theorem pullback_root_ofShortRat {A B A' B' : F} (numX denX numY denY : F[X])
    (hdenX : denX ≠ 0) (hdenY : denY ≠ 0) (hdeg : denX.natDegree < numX.natDegree)
    (heq : (numY ^ 2 * (X ^ 3 + C A * X + C B)) * denX ^ 3 =
      (numX ^ 3 + C A' * numX * denX ^ 2 + C B' * denX ^ 3) * denY ^ 2) :
    (ofShortRat numX denX numY denY hdenX hdenY hdeg heq).pullback
        (AdjoinRoot.root (shortCurve A' B').toAffine.polynomial) =
      (aeval (shortCurve A B).toAffine.genericX numY /
        aeval (shortCurve A B).toAffine.genericX denY) * (shortCurve A B).toAffine.genericY :=
  CoordinateRing.evalAlgHom_root _

/-- The `x`-coordinate rational function of `ofShortRat` is `numX / denX`. -/
@[simp] theorem xRatFunc_ofShortRat {A B A' B' : F}
    (hE : (shortCurve A B).IsElliptic) (hE' : (shortCurve A' B').IsElliptic)
    (numX denX numY denY : F[X]) (hdenX : denX ≠ 0) (hdenY : denY ≠ 0)
    (hdeg : denX.natDegree < numX.natDegree)
    (heq : (numY ^ 2 * (X ^ 3 + C A * X + C B)) * denX ^ 3 =
      (numX ^ 3 + C A' * numX * denX ^ 2 + C B' * denX ^ 3) * denY ^ 2) :
    (ofShortRat numX denX numY denY hdenX hdenY hdeg heq).xRatFunc =
      algebraMap F[X] (RatFunc F) numX / algebraMap F[X] (RatFunc F) denX := by
  symm; rw [eq_xRatFunc_iff, map_div₀, ← IsScalarTower.algebraMap_apply F[X] (RatFunc F),
    ← IsScalarTower.algebraMap_apply F[X] (RatFunc F), algebraMap_eq_aeval_genericX,
    algebraMap_eq_aeval_genericX, genericX_def (shortCurve A' B').toAffine,
    CoordinateRing.mk_C_eq_algebraMap, fieldPullback_algebraMap, AdjoinRoot.algebraMap_eq]
  exact (pullback_of_X_ofShortRat numX denX numY denY hdenX hdenY hdeg heq).symm

/-- When `numX` and `denX` are coprime, the degree of `ofShortRat` equals `numX.natDegree`. -/
theorem degree_ofShortRat {A B A' B' : F}
    (hE : (shortCurve A B).IsElliptic) (hE' : (shortCurve A' B').IsElliptic)
    (numX denX numY denY : F[X]) (hdenX : denX ≠ 0) (hdenY : denY ≠ 0)
    (hdeg : denX.natDegree < numX.natDegree) (hcop : IsCoprime numX denX)
    (heq : (numY ^ 2 * (X ^ 3 + C A * X + C B)) * denX ^ 3 =
      (numX ^ 3 + C A' * numX * denX ^ 2 + C B' * denX ^ 3) * denY ^ 2) :
    (ofShortRat numX denX numY denY hdenX hdenY hdeg heq).degree = numX.natDegree := by
  let φ := ofShortRat numX denX numY denY hdenX hdenY hdeg heq
  rw [degree_eq_natDegree_num_xRatFunc]
  have hr := xRatFunc_ofShortRat hE hE' numX denX numY denY hdenX hdenY hdeg heq
  have hnumX : numX ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg; omega
  have heq_poly : numX * φ.xRatFunc.denom = φ.xRatFunc.num * denX := by
    apply FaithfulSMul.algebraMap_injective F[X] (RatFunc F)
    have hd : algebraMap F[X] (RatFunc F) denX ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective F[X] (RatFunc F))).mpr hdenX
    have hd' : algebraMap F[X] (RatFunc F) φ.xRatFunc.denom ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective F[X] (RatFunc F))).mpr
        (RatFunc.denom_ne_zero _)
    have hsplit : algebraMap F[X] (RatFunc F) φ.xRatFunc.num /
        algebraMap F[X] (RatFunc F) φ.xRatFunc.denom =
        algebraMap F[X] (RatFunc F) numX / algebraMap F[X] (RatFunc F) denX := by
      calc (algebraMap F[X] (RatFunc F) φ.xRatFunc.num) /
            (algebraMap F[X] (RatFunc F) φ.xRatFunc.denom)
          = (φ.xRatFunc.num : RatFunc F) / (φ.xRatFunc.denom : RatFunc F) := rfl
        _ = φ.xRatFunc := RatFunc.num_div_denom φ.xRatFunc
        _ = _ := hr
    rw [map_mul, map_mul]; field_simp [hd, hd'] at hsplit ⊢; exact hsplit.symm
  have hdvd1 := (RatFunc.isCoprime_num_denom φ.xRatFunc).dvd_of_dvd_mul_right ⟨denX, heq_poly⟩
  have hdvd2 := hcop.dvd_of_dvd_mul_right ⟨φ.xRatFunc.denom, heq_poly.symm⟩
  have hrnum0 : φ.xRatFunc.num ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at heq_poly
    exact (mul_eq_zero.mp heq_poly).elim hnumX (RatFunc.denom_ne_zero _)
  exact le_antisymm (natDegree_le_of_dvd hdvd1 hnumX) (natDegree_le_of_dvd hdvd2 hrnum0)

/-- When `p` and `ψ` are coprime, the degree of `ofShortPoly` equals `p.natDegree`. -/
theorem degree_ofShortPoly {A B A' B' : F}
    (hE : (shortCurve A B).IsElliptic) (hE' : (shortCurve A' B').IsElliptic)
    (p ψ r : F[X]) (hψ : ψ ≠ 0) (hdeg : 2 * ψ.natDegree < p.natDegree) (hcop : IsCoprime p ψ)
    (heq : r ^ 2 * (X ^ 3 + C A * X + C B) = p ^ 3 + C A' * p * ψ ^ 4 + C B' * ψ ^ 6) :
    (ofShortPoly p ψ r hψ hdeg heq).degree = p.natDegree :=
  degree_ofShortRat hE hE' p (ψ ^ 2) r (ψ ^ 3) (pow_ne_zero 2 hψ) (pow_ne_zero 3 hψ)
    (by simpa [natDegree_pow] using hdeg) hcop.pow_right (shortPoly_rat_eq heq)

/-- When `u * p + v * ψ = C c` (`c ≠ 0`), `ofShortPolyInt` has degree `p.natDegree`. -/
theorem degree_ofShortPolyInt [Algebra ℚ F] (A B A' B' : ℚ)
    (hE : (shortCurve (algebraMap ℚ F A) (algebraMap ℚ F B)).IsElliptic)
    (hE' : (shortCurve (algebraMap ℚ F A') (algebraMap ℚ F B')).IsElliptic)
    (p ψ r u v : ℤ[X]) (c : ℤ) (hc : c ≠ 0) (hψ : ψ ≠ 0) (hdeg : 2 * ψ.natDegree < p.natDegree)
    (hbez : u * p + v * ψ = C c)
    (heq : r.map (algebraMap ℤ ℚ) ^ 2 * (X ^ 3 + C A * X + C B) =
      p.map (algebraMap ℤ ℚ) ^ 3 + C A' * p.map (algebraMap ℤ ℚ) * ψ.map (algebraMap ℤ ℚ) ^ 4 +
        C B' * ψ.map (algebraMap ℤ ℚ) ^ 6) :
    (ofShortPolyInt (F := F) A B A' B' p ψ r hψ hdeg heq).degree = p.natDegree := by
  have : CharZero F := ⟨fun _ _ h ↦ Nat.cast_injective (R := ℚ)
    ((algebraMap ℚ F).injective (by simpa using h))⟩
  have hinj : Function.Injective (algebraMap ℤ F) := Int.cast_injective
  have hdegp := degree_ofShortPoly hE hE' (p.map (algebraMap ℤ F))
    (ψ.map (algebraMap ℤ F)) (r.map (algebraMap ℤ F))
    (fun h0 ↦ hψ ((Polynomial.map_eq_zero_iff hinj).mp h0))
    (by rwa [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj])
    (isCoprime_map_of_bezout (F := F) hc hbez) (map_shortPoly_rat_to_field F heq)
  rw [ofShortPolyInt, hdegp, natDegree_map_eq_of_injective hinj]

/-- The degree of `veluDegTwo` is `2`. -/
@[simp] theorem degree_veluDegTwo {A B x₀ : F} (hE : (shortCurve A B).IsElliptic)
    (hx₀ : x₀ ^ 3 + A * x₀ + B = 0) : (veluDegTwo hx₀).degree = 2 := by
  have hcod := isElliptic_veluDegTwoCodomain hE hx₀
  let t := 3 * x₀ ^ 2 + A; have ht := veluDegTwo_t_ne_zero hE hx₀
  have hcop : IsCoprime (X ^ 2 - C x₀ * X + C t) (X - C x₀) := ⟨C t⁻¹, -C t⁻¹ * X, by
    calc C t⁻¹ * (X ^ 2 - C x₀ * X + C t) + -C t⁻¹ * X * (X - C x₀) = C (t⁻¹ * t) := by
          rw [C_mul]; ring
      _ = 1 := by rw [inv_mul_cancel₀ ht, C_1]⟩
  exact (degree_ofShortRat hE hcod _ _ _ _ (X_sub_C_ne_zero x₀) (pow_ne_zero 2 (X_sub_C_ne_zero x₀))
    (by rw [natDegree_veluDegTwo_numX]; simp) hcop (veluDegTwo_eq hx₀)).trans
    (natDegree_veluDegTwo_numX x₀ t)

/-- The degree of `veluDegThree` is `3`. -/
@[simp] theorem degree_veluDegThree {A B x₀ : F} (hE : (shortCurve A B).IsElliptic)
    (hψ₃ : 3 * x₀ ^ 4 + 6 * A * x₀ ^ 2 + 12 * B * x₀ - A ^ 2 = 0) :
    (veluDegThree hψ₃).degree = 3 := by
  have hcod := isElliptic_veluDegThreeCodomain hE hψ₃
  let tP := 2 * (3 * x₀ ^ 2 + A); let uP := 4 * (x₀ ^ 3 + A * x₀ + B)
  have huP := veluDegThree_uP_ne_zero hE hψ₃
  let ψ : F[X] := X - C x₀; let p : F[X] := X * ψ ^ 2 + C tP * ψ + C uP
  have hcop : IsCoprime p ψ := ⟨C uP⁻¹, -C uP⁻¹ * (X * ψ + C tP), by
    dsimp only [p, ψ]
    calc C uP⁻¹ * (X * (X - C x₀) ^ 2 + C tP * (X - C x₀) + C uP) +
          -C uP⁻¹ * (X * (X - C x₀) + C tP) * (X - C x₀) = C uP⁻¹ * C uP := by ring
      _ = 1 := by rw [← C_mul, inv_mul_cancel₀ huP, C_1]⟩
  exact (degree_ofShortPoly hE hcod p ψ _ (X_sub_C_ne_zero x₀)
    (by rw [natDegree_veluDegThree_p]; dsimp [ψ]; simp) hcop
    (veluDegThree_eq hψ₃)).trans (natDegree_veluDegThree_p x₀ tP uP)

end ExplicitIsogenyProps

section QuadraticTwists
variable {K : Type*} [Field K]

/-- Two Weierstrass curves over `K` are quadratic twists if the second is `K`-isomorphic to
`W₁.quadraticTwistOf t n` for some `t, n : K` with unit discriminant `t ^ 2 - 4 * n`. -/
def IsQuadraticTwistOf (W₁ W₂ : WeierstrassCurve K) : Prop :=
  ∃ (t n : K), IsUnit (t ^ 2 - 4 * n) ∧ ∃ C : VariableChange K, C • W₁.quadraticTwistOf t n = W₂

@[simp, grind =] theorem isQuadraticTwistOf_iff (W₁ W₂ : WeierstrassCurve K) :
    IsQuadraticTwistOf W₁ W₂ ↔ ∃ (t n : K), IsUnit (t ^ 2 - 4 * n) ∧
      ∃ C : VariableChange K, C • W₁.quadraticTwistOf t n = W₂ := Iff.rfl

theorem IsQuadraticTwistOf.refl (W : WeierstrassCurve K) : IsQuadraticTwistOf W W :=
  ⟨1, 0, by simp, 1, by simp⟩

theorem variableChange_smul_quadraticTwistOf {A : Type*} [CommRing A]
    (E : WeierstrassCurve A) (C : VariableChange A) (t n : A) :
    (⟨C.u, (t ^ 2 - 4 * n) * C.r, t * C.s, (t ^ 2 - 4 * n) * t * C.t⟩ : VariableChange A) •
        E.quadraticTwistOf t n = (C • E).quadraticTwistOf t n := by
  ext <;> simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, a₁_quadraticTwistOf, a₂_quadraticTwistOf, a₃_quadraticTwistOf,
    a₄_quadraticTwistOf, a₆_quadraticTwistOf] <;> ring

theorem IsQuadraticTwistOf.symm {W₁ W₂ : WeierstrassCurve K} (h : IsQuadraticTwistOf W₁ W₂) :
    IsQuadraticTwistOf W₂ W₁ := by
  obtain ⟨t, n, hD, C, hC⟩ := h
  obtain ⟨D₀, hD₀⟩ := W₁.exists_smul_eq_quadraticTwistOf_quadraticTwistOf t n hD
  refine ⟨t, n, hD, (⟨C.u, (t ^ 2 - 4 * n) * C.r, t * C.s, (t ^ 2 - 4 * n) * t * C.t⟩ * D₀)⁻¹, ?_⟩
  rw [inv_smul_eq_iff, ← hC, ← variableChange_smul_quadraticTwistOf, mul_smul, ← hD₀]

theorem IsQuadraticTwistOf.trans {W₁ W₂ W₃ : WeierstrassCurve K}
    (h₁ : IsQuadraticTwistOf W₁ W₂) (h₂ : IsQuadraticTwistOf W₂ W₃) :
    IsQuadraticTwistOf W₁ W₃ := by
  obtain ⟨t₁, n₁, hD₁, C₁, hC₁⟩ := h₁; obtain ⟨t₂, n₂, hD₂, C₂, hC₂⟩ := h₂
  by_cases htwo : (2 : K) = 0
  · have h4 : (4 : K) = 0 := by rw [show (4 : K) = 2 * 2 by norm_num, htwo, zero_mul]
    have ht₁ : t₁ ≠ 0 := fun h0 ↦ hD₁.ne_zero (by simp [h0, h4])
    have ht₂ : t₂ ≠ 0 := fun h0 ↦ hD₂.ne_zero (by simp [h0, h4])
    obtain ⟨E₁, hE₁⟩ := W₁.exists_smul_quadraticTwistOf_eq t₁ n₁ (a := t₁⁻¹) 0
      (isUnit_iff_ne_zero.mpr (inv_ne_zero ht₁))
    obtain ⟨E₂, hE₂⟩ := W₂.exists_smul_quadraticTwistOf_eq t₂ n₂ (a := t₂⁻¹) 0
      (isUnit_iff_ne_zero.mpr (inv_ne_zero ht₂))
    let u₁ := n₁ / t₁ ^ 2; let u₂ := n₂ / t₂ ^ 2
    have hE₁' : E₁ • W₁.quadraticTwistOf t₁ n₁ = W₁.quadraticTwistOf 1 u₁ := by
      convert hE₁ using 2 <;> [skip; dsimp only [u₁]] <;> field_simp [ht₁] <;> ring
    have hE₂' : E₂ • W₂.quadraticTwistOf t₂ n₂ = W₂.quadraticTwistOf 1 u₂ := by
      convert hE₂ using 2 <;> [skip; dsimp only [u₂]] <;> field_simp [ht₂] <;> ring
    have hcomp : (W₁.quadraticTwistOf 1 u₁).quadraticTwistOf 1 u₂ =
        W₁.quadraticTwistOf 1 (u₁ + u₂) := by
      ext <;> simp only [a₁_quadraticTwistOf, a₂_quadraticTwistOf, a₃_quadraticTwistOf,
        a₄_quadraticTwistOf, a₆_quadraticTwistOf, h4, zero_mul, sub_zero, one_pow, one_mul,
        mul_one] <;> ring
    refine ⟨1, u₁ + u₂, by simp [h4], C₂ * E₂⁻¹ * ⟨(C₁ * E₁⁻¹).u, (1 ^ 2 - 4 * u₂) * (C₁ * E₁⁻¹).r,
      1 * (C₁ * E₁⁻¹).s, (1 ^ 2 - 4 * u₂) * 1 * (C₁ * E₁⁻¹).t⟩, ?_⟩
    rw [mul_smul (C₂ * E₂⁻¹), ← hcomp, variableChange_smul_quadraticTwistOf, mul_smul C₁ E₁⁻¹,
      inv_smul_eq_iff.mpr hE₁'.symm, hC₁, mul_smul C₂ E₂⁻¹, inv_smul_eq_iff.mpr hE₂'.symm, hC₂]
  · have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 htwo
    let d₁ := (t₁ ^ 2 - 4 * n₁) / 4; let d₂ := (t₂ ^ 2 - 4 * n₂) / 4
    obtain ⟨E₁, hE₁⟩ := W₁.exists_smul_quadraticTwistOf_eq t₁ n₁ (a := 1) (-t₁ / 2) isUnit_one
    obtain ⟨E₂, hE₂⟩ := W₂.exists_smul_quadraticTwistOf_eq t₂ n₂ (a := 1) (-t₂ / 2) isUnit_one
    have hE₁' : E₁ • W₁.quadraticTwistOf t₁ n₁ = W₁.quadraticTwistOf 0 (-d₁) := by
      convert hE₁ using 2 <;> [skip; dsimp only [d₁]] <;> field_simp [htwo, h4] <;> ring
    have hE₂' : E₂ • W₂.quadraticTwistOf t₂ n₂ = W₂.quadraticTwistOf 0 (-d₂) := by
      convert hE₂ using 2 <;> [skip; dsimp only [d₂]] <;> field_simp [htwo, h4] <;> ring
    have htw2 : (W₁.quadraticTwistOf 0 (-d₁)).quadraticTwistOf 0 (-d₂) =
        W₁.quadraticTwistOf 0 (-(4 * d₁ * d₂)) := by
      ext <;> simp only [a₁_quadraticTwistOf, a₂_quadraticTwistOf, a₃_quadraticTwistOf,
        a₄_quadraticTwistOf, a₆_quadraticTwistOf] <;> ring
    obtain ⟨E₃, hE₃⟩ := W₁.exists_smul_quadraticTwistOf_eq 0 (-(d₁ * d₂)) (a := 2) 0
      (isUnit_iff_ne_zero.mpr htwo)
    have hE₃' : E₃ • W₁.quadraticTwistOf 0 (-(d₁ * d₂)) =
        W₁.quadraticTwistOf 0 (-(4 * d₁ * d₂)) := by convert hE₃ using 2 <;> ring
    refine ⟨0, -(d₁ * d₂), ?_, C₂ * E₂⁻¹ * ⟨(C₁ * E₁⁻¹).u, (0 ^ 2 - 4 * (-d₂)) * (C₁ * E₁⁻¹).r,
      0 * (C₁ * E₁⁻¹).s, (0 ^ 2 - 4 * (-d₂)) * 0 * (C₁ * E₁⁻¹).t⟩ * E₃, ?_⟩
    · rw [show (0 : K) ^ 2 - 4 * -(d₁ * d₂) = 4 * (d₁ * d₂) by ring]
      exact isUnit_iff_ne_zero.mpr
        (mul_ne_zero h4 (mul_ne_zero (div_ne_zero hD₁.ne_zero h4) (div_ne_zero hD₂.ne_zero h4)))
    · rw [mul_smul _ E₃, hE₃', ← htw2, mul_smul (C₂ * E₂⁻¹), variableChange_smul_quadraticTwistOf,
        mul_smul C₁ E₁⁻¹, inv_smul_eq_iff.mpr hE₁'.symm, hC₁,
        mul_smul C₂ E₂⁻¹, inv_smul_eq_iff.mpr hE₂'.symm, hC₂]

/-- Scaling a short curve by `(s^2, s^3)` over `L / K` with `s^2 = d` untwists `d`. -/
def shortTwistVariableChange {L : Type*} [Field L] (s : Lˣ) : VariableChange L := ⟨s, 0, 0, 0⟩

@[simp] theorem shortTwistVariableChange_u {L : Type*} [Field L] (s : Lˣ) :
    (shortTwistVariableChange s).u = s := by unfold shortTwistVariableChange; rfl

@[simp] theorem shortTwistVariableChange_r {L : Type*} [Field L] (s : Lˣ) :
    (shortTwistVariableChange s).r = 0 := by unfold shortTwistVariableChange; rfl

@[simp] theorem shortTwistVariableChange_s {L : Type*} [Field L] (s : Lˣ) :
    (shortTwistVariableChange s).s = 0 := by unfold shortTwistVariableChange; rfl

@[simp] theorem shortTwistVariableChange_t {L : Type*} [Field L] (s : Lˣ) :
    (shortTwistVariableChange s).t = 0 := by unfold shortTwistVariableChange; rfl

theorem shortTwistVariableChange_smul {L : Type*} [Field L] [Algebra K L]
    (A B : K) {d : Kˣ} {s : Lˣ} (hs : (s : L) ^ 2 = algebraMap K L (d : K)) :
    shortTwistVariableChange s •
        (shortCurve ((d : K) ^ 2 * A) ((d : K) ^ 3 * B)).baseChange L =
      (shortCurve A B).baseChange L := by
  rw [shortTwistVariableChange, baseChange_shortCurve, baseChange_shortCurve, smul_shortCurve]
  congr 1 <;> [skip; skip] <;>
    (rw [Units.val_inv_eq_inv_val, inv_pow, map_mul, map_pow, ← hs]; field_simp [s.ne_zero])

/-- Over a field with `2 ≠ 0`, `(shortCurve A B).quadraticTwistOf 0 (-d)` is isomorphic to
`shortCurve (d^2 * A) (d^3 * B)`. -/
theorem variableChange_quadraticTwistOf_shortCurve {A B : K} (h2 : (2 : K) ≠ 0) (d : Kˣ) :
    (⟨Units.mk0 2 h2, 0, 0, 0⟩ : VariableChange K) • (shortCurve A B).quadraticTwistOf 0 (-d : K) =
      shortCurve ((d : K) ^ 2 * A) ((d : K) ^ 3 * B) := by
  ext <;> simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, a₁_quadraticTwistOf, a₂_quadraticTwistOf, a₃_quadraticTwistOf,
    a₄_quadraticTwistOf, a₆_quadraticTwistOf, shortCurve_a₁, shortCurve_a₂, shortCurve_a₃,
    shortCurve_a₄, shortCurve_a₆, Units.val_inv_eq_inv_val, Units.val_mk0] <;>
    field_simp [h2] <;> ring

/-- Characterization of quadratic twists of a short Weierstrass curve when `2 ≠ 0` and `3 ≠ 0`. -/
theorem isQuadraticTwistOf_shortCurve_of_cInvariants {A B : K} (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) (W : WeierstrassCurve K) (d : Kˣ)
    (hc4 : W.c₄ = (d : K) ^ 2 * (-48 * A)) (hc6 : W.c₆ = (d : K) ^ 3 * (-864 * B)) :
    IsQuadraticTwistOf (shortCurve A B) W := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  let _ : Invertible (3 : K) := invertibleOfNonzero h3
  have h48 : (48 : K) ≠ 0 := by
    rw [show (48 : K) = 2 ^ 4 * 3 by norm_num]; exact mul_ne_zero (pow_ne_zero 4 h2) h3
  have h864 : (864 : K) ≠ 0 := by
    rw [show (864 : K) = 2 ^ 5 * 3 ^ 3 by norm_num]
    exact mul_ne_zero (pow_ne_zero 5 h2) (pow_ne_zero 3 h3)
  have hof : ofCInvariants W.c₄ W.c₆ = shortCurve ((d : K) ^ 2 * A) ((d : K) ^ 3 * B) := by
    rw [ofCInvariants_eq_shortCurve, hc4, hc6]; congr 1 <;> field_simp [h48, h864]
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2
  refine ⟨0, -(d : K), ?_, ⟨1, W.b₂ / 12, W.a₁ / 2, W.a₃ / 2⟩ * ⟨Units.mk0 2 h2, 0, 0, 0⟩, ?_⟩
  · rw [zero_pow two_ne_zero, zero_sub, mul_neg, neg_neg]
    exact (isUnit_iff_ne_zero.mpr h4).mul d.isUnit
  · rw [mul_smul, variableChange_quadraticTwistOf_shortCurve h2 d, ← hof, smul_ofCInvariants]

end QuadraticTwists

/-! ### Quadratic twist of short-curve isogenies (`quadraticTwistShort`) -/

section TwistShort
open TauCeti TauCeti.Isogeny WeierstrassCurve.Affine
variable {F : Type*} [Field F] {A B A' B' : F}

private lemma yRatFunc_exists (hE : (shortCurve A B).IsElliptic)
    (hE' : (shortCurve A' B').IsElliptic)
    (φ : Isogeny (shortCurve A B).toAffine (shortCurve A' B').toAffine) :
    ∃ s : RatFunc F, φ.fieldPullback (shortCurve A' B').toAffine.genericY =
      algebraMap (RatFunc F) (shortCurve A B).toAffine.FunctionField s *
        (shortCurve A B).toAffine.genericY := by
  let W₁ := (shortCurve A B).toAffine; let W₂ := (shortCurve A' B').toAffine
  obtain ⟨A₀, B₀, hAB⟩ := exists_ratFunc_add_mul_mk_Y W₁ (φ.fieldPullback W₂.genericY)
  rw [← genericY_def] at hAB
  have hneg₂ : (negIsogeny W₂).fieldPullback W₂.genericY = -W₂.genericY := by
    rw [fieldPullback_negIsogeny_genericY]; simp [Affine.negY, W₂]
  have hneg₁ : (negIsogeny W₁).fieldPullback W₁.genericY = -W₁.genericY := by
    rw [fieldPullback_negIsogeny_genericY]; simp [Affine.negY, W₁]
  have hfixA : (negIsogeny W₁).fieldPullback (algebraMap (RatFunc F) W₁.FunctionField A₀) =
      algebraMap (RatFunc F) W₁.FunctionField A₀ :=
    (fieldPullback_negIsogeny_eq_self_iff W₁).mpr ((mem_ratFuncRange W₁).mpr ⟨A₀, rfl⟩)
  have hfixB : (negIsogeny W₁).fieldPullback (algebraMap (RatFunc F) W₁.FunctionField B₀) =
      algebraMap (RatFunc F) W₁.FunctionField B₀ :=
    (fieldPullback_negIsogeny_eq_self_iff W₁).mpr ((mem_ratFuncRange W₁).mpr ⟨B₀, rfl⟩)
  have hnegφ : (negIsogeny W₁).fieldPullback (φ.fieldPullback W₂.genericY) =
      -φ.fieldPullback W₂.genericY := by
    rw [← AlgHom.comp_apply, ← comp_fieldPullback, ← negIsogeny_comp, comp_fieldPullback,
      AlgHom.comp_apply, hneg₂, map_neg]
  have h2A : (2 : W₁.FunctionField) * algebraMap (RatFunc F) W₁.FunctionField A₀ = 0 := by
    have h1 := congrArg (negIsogeny W₁).fieldPullback hAB
    rw [map_add, map_mul, hfixA, hfixB, hneg₁, hnegφ, ← hAB] at h1; linear_combination h1
  have h2ne : (2 : W₁.FunctionField) ≠ 0 := by
    rw [show (2 : W₁.FunctionField) = algebraMap F W₁.FunctionField 2 from
      (map_ofNat _ 2).symm]
    have h2F : (2 : F) ≠ 0 := fun h2 ↦ by
      have hΔ := ((shortCurve A B).isElliptic_iff).mp hE
      rw [Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆, show (16 : F) = 2 ^ 4 by norm_num, h2,
        zero_pow (by decide), neg_zero, zero_mul] at hΔ; exact hΔ.ne_zero rfl
    exact (map_ne_zero_iff _ (algebraMap F W₁.FunctionField).injective).mpr h2F
  rw [(mul_eq_zero.mp h2A).resolve_left h2ne, zero_add] at hAB; exact ⟨B₀, hAB.symm⟩

/-- For an isogeny `φ` between short Weierstrass elliptic curves, `φ.yRatFunc` is `s(x)` with
`φ^* y₂ = s(x₁) y₁`. -/
noncomputable def yRatFunc (hE : (shortCurve A B).IsElliptic)
    (hE' : (shortCurve A' B').IsElliptic)
    (φ : Isogeny (shortCurve A B).toAffine (shortCurve A' B').toAffine) :
    RatFunc F := (yRatFunc_exists hE hE' φ).choose

@[simp] theorem fieldPullback_genericY_eq_yRatFunc (hE : (shortCurve A B).IsElliptic)
    (hE' : (shortCurve A' B').IsElliptic)
    (φ : Isogeny (shortCurve A B).toAffine (shortCurve A' B').toAffine) :
    φ.fieldPullback (shortCurve A' B').toAffine.genericY =
      algebraMap (RatFunc F) (shortCurve A B).toAffine.FunctionField (yRatFunc hE hE' φ) *
        (shortCurve A B).toAffine.genericY := (yRatFunc_exists hE hE' φ).choose_spec

private lemma comp_scale_ne_zero {p : F[X]} (hp : p ≠ 0) (c : F) (hc : c ≠ 0) :
    p.comp (C c * X) ≠ 0 := by
  intro h0; rcases eq_or_ne p.natDegree 0 with hd0 | hd0
  · obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp hd0
    have ha0 : a ≠ 0 := fun h ↦ hp (by rw [← ha, h, C_0])
    rw [← ha, C_comp] at h0; exact ha0 (C_eq_zero.mp h0)
  · have hd := congrArg natDegree h0
    rw [natDegree_comp, natDegree_C_mul hc, natDegree_X, mul_one, natDegree_zero] at hd
    exact hd0 hd

private lemma quadraticTwistShort_eq (hE : (shortCurve A B).IsElliptic)
    (hE' : (shortCurve A' B').IsElliptic)
    (φ : Isogeny (shortCurve A B).toAffine (shortCurve A' B').toAffine) (d : Fˣ) :
    let sc := C ((d : F)⁻¹) * X
    ((yRatFunc hE hE' φ).num.comp sc ^ 2 *
        (X ^ 3 + C ((d : F) ^ 2 * A) * X + C ((d : F) ^ 3 * B))) *
        (φ.xRatFunc.denom.comp sc) ^ 3 =
      ((C (d : F) * φ.xRatFunc.num.comp sc) ^ 3 +
          C ((d : F) ^ 2 * A') * (C (d : F) * φ.xRatFunc.num.comp sc) *
            (φ.xRatFunc.denom.comp sc) ^ 2 +
          C ((d : F) ^ 3 * B') * (φ.xRatFunc.denom.comp sc) ^ 3) *
        ((yRatFunc hE hE' φ).denom.comp sc) ^ 2 := by
  intro sc; let s := yRatFunc hE hE' φ; let r := φ.xRatFunc; let W₁ := (shortCurve A B).toAffine
  have hratEq : s ^ 2 * (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) =
      r ^ 3 + RatFunc.C A' * r + RatFunc.C B' := by
    apply FaithfulSMul.algebraMap_injective (RatFunc F) W₁.FunctionField
    have hmap := congrArg φ.fieldPullback (shortCurve_generic_equation A' B')
    simp only [map_pow, map_add, map_mul, AlgHom.commutes,
      fieldPullback_genericY_eq_yRatFunc hE hE', ← algebraMap_xRatFunc φ] at hmap
    have hC (c : F) : algebraMap (RatFunc F) W₁.FunctionField (RatFunc.C c) =
        algebraMap F W₁.FunctionField c := by
      rw [← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply F (RatFunc F)]
    simp only [map_pow, map_add, map_mul, hC, ← genericX_eq_algebraMap, ← RatFunc.algebraMap_X,
      ← IsScalarTower.algebraMap_apply F[X] (RatFunc F)]
    rw [mul_pow, shortCurve_generic_equation A B] at hmap; linear_combination hmap
  have hpolyEq : (s.num ^ 2 * (X ^ 3 + C A * X + C B)) * r.denom ^ 3 =
      (r.num ^ 3 + C A' * r.num * r.denom ^ 2 + C B' * r.denom ^ 3) * s.denom ^ 2 := by
    apply FaithfulSMul.algebraMap_injective F[X] (RatFunc F)
    have hsd : algebraMap F[X] (RatFunc F) s.denom ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective F[X] (RatFunc F))).mpr
        (RatFunc.denom_ne_zero _)
    have hrd : algebraMap F[X] (RatFunc F) r.denom ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective F[X] (RatFunc F))).mpr
        (RatFunc.denom_ne_zero _)
    have hsn : algebraMap F[X] (RatFunc F) s.num = s * algebraMap F[X] (RatFunc F) s.denom := by
      calc algebraMap F[X] (RatFunc F) s.num
          = (algebraMap F[X] (RatFunc F) s.num / algebraMap F[X] (RatFunc F) s.denom) *
              algebraMap F[X] (RatFunc F) s.denom := (div_mul_cancel₀ _ hsd).symm
        _ = s * algebraMap F[X] (RatFunc F) s.denom := by rw [RatFunc.num_div_denom s]
    have hrn : algebraMap F[X] (RatFunc F) r.num = r * algebraMap F[X] (RatFunc F) r.denom := by
      calc algebraMap F[X] (RatFunc F) r.num
          = (algebraMap F[X] (RatFunc F) r.num / algebraMap F[X] (RatFunc F) r.denom) *
              algebraMap F[X] (RatFunc F) r.denom := (div_mul_cancel₀ _ hrd).symm
        _ = r * algebraMap F[X] (RatFunc F) r.denom := by rw [RatFunc.num_div_denom r]
    simp only [map_mul, map_add, map_pow, hsn, hrn, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    linear_combination (algebraMap F[X] (RatFunc F) s.denom ^ 2 *
      algebraMap F[X] (RatFunc F) r.denom ^ 3) * hratEq
  have hcomp := congrArg (·.comp sc) hpolyEq
  simp only [mul_comp, pow_comp, add_comp, X_comp, C_comp] at hcomp
  have hc := congrArg (C (d : F) ^ 3 * ·) hcomp
  have hsc : C (d : F) * sc = X := by
    dsimp only [sc]; rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ d.ne_zero, C_1, one_mul]
  have h1 : C (d : F) ^ 3 * (sc ^ 3 + C A * sc + C B) =
      X ^ 3 + C ((d : F) ^ 2 * A) * X + C ((d : F) ^ 3 * B) := by
    rw [C_mul, C_mul, C_pow, C_pow]
    calc C (d : F) ^ 3 * (sc ^ 3 + C A * sc + C B)
        = (C (d : F) * sc) ^ 3 + C (d : F) ^ 2 * C A * (C (d : F) * sc) +
            C (d : F) ^ 3 * C B := by ring
      _ = X ^ 3 + C (d : F) ^ 2 * C A * X + C (d : F) ^ 3 * C B := by rw [hsc]
  have hc' : (s.num.comp sc ^ 2 * (C (d : F) ^ 3 * (sc ^ 3 + C A * sc + C B))) *
      r.denom.comp sc ^ 3 = ((C (d : F) * r.num.comp sc) ^ 3 +
        C ((d : F) ^ 2 * A') * (C (d : F) * r.num.comp sc) * r.denom.comp sc ^ 2 +
        C ((d : F) ^ 3 * B') * r.denom.comp sc ^ 3) * s.denom.comp sc ^ 2 := by
    simp only [C_pow, C_mul]; linear_combination hc
  rw [h1] at hc'; exact hc'

private lemma quadraticTwistShort_hdeg (hE : (shortCurve A B).IsElliptic)
    (hE' : (shortCurve A' B').IsElliptic)
    (φ : Isogeny (shortCurve A B).toAffine (shortCurve A' B').toAffine) (d : Fˣ) :
    (φ.xRatFunc.denom.comp (C ((d : F)⁻¹) * X)).natDegree <
      (C (d : F) * φ.xRatFunc.num.comp (C ((d : F)⁻¹) * X)).natDegree := by
  let _ := hE
  let _ := hE'
  have hsc : (C ((d : F)⁻¹) * X).natDegree = 1 := by
    rw [natDegree_C_mul (inv_ne_zero d.ne_zero), natDegree_X]
  rw [natDegree_C_mul d.ne_zero, natDegree_comp, natDegree_comp, hsc, mul_one, mul_one]
  exact natDegree_denom_lt_natDegree_num_xRatFunc φ

/-- Twisting an isogeny `φ` between short Weierstrass curves by `d : Fˣ`. -/
noncomputable def quadraticTwistShort (hE : (shortCurve A B).IsElliptic)
    (hE' : (shortCurve A' B').IsElliptic)
    (φ : Isogeny (shortCurve A B).toAffine (shortCurve A' B').toAffine) (d : Fˣ) :
    Isogeny (shortCurve ((d : F) ^ 2 * A) ((d : F) ^ 3 * B)).toAffine
      (shortCurve ((d : F) ^ 2 * A') ((d : F) ^ 3 * B')).toAffine :=
  let sc := C ((d : F)⁻¹) * X
  ofShortRat (C (d : F) * φ.xRatFunc.num.comp sc) (φ.xRatFunc.denom.comp sc)
    ((yRatFunc hE hE' φ).num.comp sc) ((yRatFunc hE hE' φ).denom.comp sc)
    (comp_scale_ne_zero (RatFunc.denom_ne_zero _) (d : F)⁻¹ (inv_ne_zero d.ne_zero))
    (comp_scale_ne_zero (RatFunc.denom_ne_zero _) (d : F)⁻¹ (inv_ne_zero d.ne_zero))
    (quadraticTwistShort_hdeg hE hE' φ d) (quadraticTwistShort_eq hE hE' φ d)

@[simp] theorem degree_quadraticTwistShort (hE : (shortCurve A B).IsElliptic)
    (hE' : (shortCurve A' B').IsElliptic)
    (φ : Isogeny (shortCurve A B).toAffine (shortCurve A' B').toAffine) (d : Fˣ) :
    (quadraticTwistShort hE hE' φ d).degree = φ.degree := by
  have hEt := isElliptic_shortCurve_twist A B hE d
  have hE't := isElliptic_shortCurve_twist A' B' hE' d
  let sc := C ((d : F)⁻¹) * X
  have hsc_deg : sc.natDegree = 1 := by
    dsimp only [sc]; rw [natDegree_C_mul (inv_ne_zero d.ne_zero), natDegree_X]
  obtain ⟨a, b, hab⟩ := RatFunc.isCoprime_num_denom φ.xRatFunc
  have hcop : IsCoprime (C (d : F) * φ.xRatFunc.num.comp sc) (φ.xRatFunc.denom.comp sc) := by
    refine ⟨C ((d : F)⁻¹) * a.comp sc, b.comp sc, ?_⟩
    have hcomp := congrArg (·.comp sc) hab; simp only [add_comp, mul_comp, one_comp] at hcomp
    calc (C ((d : F)⁻¹) * a.comp sc) * (C (d : F) * φ.xRatFunc.num.comp sc) +
          b.comp sc * φ.xRatFunc.denom.comp sc
        = (C ((d : F)⁻¹ * d)) * (a.comp sc * φ.xRatFunc.num.comp sc) +
            b.comp sc * φ.xRatFunc.denom.comp sc := by rw [C_mul]; ring
      _ = 1 := by rw [inv_mul_cancel₀ d.ne_zero, C_1, one_mul, hcomp]
  have hdeg := degree_ofShortRat hEt hE't
    (C (d : F) * φ.xRatFunc.num.comp sc) (φ.xRatFunc.denom.comp sc)
    ((yRatFunc hE hE' φ).num.comp sc) ((yRatFunc hE hE' φ).denom.comp sc)
    (comp_scale_ne_zero (RatFunc.denom_ne_zero _) (d : F)⁻¹ (inv_ne_zero d.ne_zero))
    (comp_scale_ne_zero (RatFunc.denom_ne_zero _) (d : F)⁻¹ (inv_ne_zero d.ne_zero))
    (quadraticTwistShort_hdeg hE hE' φ d) hcop (quadraticTwistShort_eq hE hE' φ d)
  rw [quadraticTwistShort, hdeg, natDegree_C_mul d.ne_zero, natDegree_comp, hsc_deg, mul_one,
    degree_eq_natDegree_num_xRatFunc]

@[simp] theorem pullback_of_X_quadraticTwistShort (hE : (shortCurve A B).IsElliptic)
    (hE' : (shortCurve A' B').IsElliptic)
    (φ : Isogeny (shortCurve A B).toAffine (shortCurve A' B').toAffine) (d : Fˣ) :
    (quadraticTwistShort hE hE' φ d).pullback
        (AdjoinRoot.of (shortCurve ((d : F) ^ 2 * A') ((d : F) ^ 3 * B')).toAffine.polynomial X) =
      aeval (shortCurve ((d : F) ^ 2 * A) ((d : F) ^ 3 * B)).toAffine.genericX
          (C (d : F) * φ.xRatFunc.num.comp (C ((d : F)⁻¹) * X)) /
        aeval (shortCurve ((d : F) ^ 2 * A) ((d : F) ^ 3 * B)).toAffine.genericX
          (φ.xRatFunc.denom.comp (C ((d : F)⁻¹) * X)) := by
  unfold quadraticTwistShort; exact pullback_of_X_ofShortRat _ _ _ _ _ _ _ _

@[simp] theorem pullback_root_quadraticTwistShort (hE : (shortCurve A B).IsElliptic)
    (hE' : (shortCurve A' B').IsElliptic)
    (φ : Isogeny (shortCurve A B).toAffine (shortCurve A' B').toAffine) (d : Fˣ) :
    (quadraticTwistShort hE hE' φ d).pullback
        (AdjoinRoot.root (shortCurve ((d : F) ^ 2 * A') ((d : F) ^ 3 * B')).toAffine.polynomial) =
      (aeval (shortCurve ((d : F) ^ 2 * A) ((d : F) ^ 3 * B)).toAffine.genericX
          ((yRatFunc hE hE' φ).num.comp (C ((d : F)⁻¹) * X)) /
        aeval (shortCurve ((d : F) ^ 2 * A) ((d : F) ^ 3 * B)).toAffine.genericX
          ((yRatFunc hE hE' φ).denom.comp (C ((d : F)⁻¹) * X))) *
        (shortCurve ((d : F) ^ 2 * A) ((d : F) ^ 3 * B)).toAffine.genericY := by
  unfold quadraticTwistShort; exact pullback_root_ofShortRat _ _ _ _ _ _ _ _

end TwistShort
end WeierstrassCurve
