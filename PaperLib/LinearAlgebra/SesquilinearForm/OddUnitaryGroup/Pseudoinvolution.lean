module

public import Mathlib.Algebra.Module.Opposite
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Data.Matrix.Mul
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Pseudoinvolutions and Twisted Sesquilinear Forms

This module develops pseudoinvolutions on associative unital rings and the twisted sesquilinear
forms they govern, forming the algebraic foundation for Petrov's odd unitary groups:

1. **Pseudoinvolutions (`PaperLib.Ring.Pseudoinvolution`)**: an additive involution `σ : R → R` on
   a ring `R` with a bundled two-sided inverse `σ.invOne` of `σ 1` (`σ 1 * σ.invOne = 1` and
   `σ.invOne * σ 1 = 1`) satisfying `σ (x * y) = σ y * σ.invOne * σ x`. Includes `FunLike`,
   `AddMonoidHomClass`, extensionality, `σ.oneUnit : Rˣ`, `σ σ.invOne = σ 1 * σ 1`, bijectivity,
   and `σ.addEquiv : R ≃+ R`.
2. **Canonical constructors**: `PaperLib.Ring.Pseudoinvolution.id` and
   `PaperLib.Ring.Pseudoinvolution.neg` on commutative rings,
   `PaperLib.Ring.Pseudoinvolution.ofStarRing` on arbitrary star rings,
   `PaperLib.Ring.Pseudoinvolution.unitMul` (`r ↦ (u : R) * τ r` when `τ u * u = 1`), and
   `PaperLib.Ring.Pseudoinvolution.gaussianUnitI` on `GaussianInt` (`r ↦ ⟨0, 1⟩ * star r`,
   satisfying `σ.invOne ^ 2 = -1 ≠ 1`).
3. **Twisted sesquilinear and anti-Hermitian forms (`PaperLib.Ring.Pseudoinvolution.SesqForm`)**:
   biadditive pairings on a right `R`-module `[Module Rᵐᵒᵖ V]` with
   `B (op r • u) v = σ r * σ.invOne * B u v` and `B u (op s • v) = B u v * s`,
   `B.IsAntiHermitian` (`∀ u v, B u v = -σ (B v u)`), and orthogonal direct sums `B₁.prod B₂`.
4. **Matrix correspondence over commutative rings (`PaperLib.Matrix.toPseudoinvSesqForm`)**: the
   pairing `(x, y) ↦ σ.invOne * ∑ i, ∑ j, σ (x i) * Φ i j * y j` on `ι → R`, basis recovery
   `toPseudoinvSesqForm σ Φ (Pi.single i 1) (Pi.single j 1) = Φ i j`, anti-Hermiticity iff
   `Φᵀ = -Φ.map σ` (symmetric matrices for `neg`), matrix congruence pullback, isometry
   criterion `σ.invOne • ((M.map σ)ᵀ * Φ * M) = Φ`, and concrete `Fin 2` witnesses over
   `GaussianInt` and `ℤ`.

## Main declarations

* `PaperLib.Ring.Pseudoinvolution`, `PaperLib.Ring.Pseudoinvolution.oneUnit`,
  `PaperLib.Ring.Pseudoinvolution.addEquiv`, `PaperLib.Ring.Pseudoinvolution.map_invOne`,
  `PaperLib.Ring.Pseudoinvolution.map_one_sq`: pseudoinvolutions on unital rings, the unit `σ 1`,
  additive automorphism `R ≃+ R`, and `σ σ.invOne = σ 1 * σ 1`.
* `PaperLib.Ring.Pseudoinvolution.id`, `PaperLib.Ring.Pseudoinvolution.neg`,
  `PaperLib.Ring.Pseudoinvolution.ofStarRing`, `PaperLib.Ring.Pseudoinvolution.unitMul`,
  `PaperLib.Ring.Pseudoinvolution.gaussianUnitI`: canonical constructors and the `GaussianInt`
  witness with `σ.invOne ^ 2 = -1 ≠ 1`.
* `PaperLib.Ring.Pseudoinvolution.SesqForm`,
  `PaperLib.Ring.Pseudoinvolution.SesqForm.IsAntiHermitian`,
  `PaperLib.Ring.Pseudoinvolution.SesqForm.prod`: twisted sesquilinear forms, anti-Hermiticity,
  and orthogonal direct sums.
* `PaperLib.Matrix.toPseudoinvSesqForm`, `PaperLib.Matrix.toPseudoinvSesqForm_single`,
  `PaperLib.Matrix.isAntiHermitian_toPseudoinvSesqForm_iff`,
  `PaperLib.Matrix.toPseudoinvSesqForm_mulVec`,
  `PaperLib.Matrix.toPseudoinvSesqForm_isometry_iff`: matrix-form bridge over commutative rings.
* `PaperLib.Matrix.gaussianUnitIAntiHermMatrix`, `PaperLib.Matrix.intSymmMatrix`: nontrivial
  `Fin 2` positive, isometry, and negative witnesses over `GaussianInt` and `ℤ`.

## References

* V. A. Petrov, *Odd Unitary Groups*, Journal of Mathematical Sciences (2005),
  doi:10.1007/s10958-005-0372-z.
* A. J. Hahn and O. T. O'Meara, *The Classical Groups and K-Theory*, Grundlehren der
  mathematischen Wissenschaften 291, Springer-Verlag (1989), doi:10.1007/978-3-662-13152-7.
* N. Bourbaki, *Algèbre. Chapitre IX*, Springer-Verlag (2007), ISBN 978-3-540-35338-6.
-/

public section

open scoped Matrix

namespace PaperLib

namespace Ring

/-! ### Section 1: Pseudoinvolutions on Unital Rings -/

/-- A **pseudoinvolution** on an associative unital ring `R` is an additive involution `σ : R → R`
together with a two-sided inverse `invOne` of `σ 1` satisfying
`σ (x * y) = σ y * invOne * σ x`. -/
structure Pseudoinvolution (R : Type*) [Ring R] where
  /-- The underlying map `R → R`. -/
  toFun : R → R
  /-- A pseudoinvolution preserves `0`. -/
  map_zero' : toFun 0 = 0
  /-- A pseudoinvolution preserves addition. -/
  map_add' : ∀ x y : R, toFun (x + y) = toFun x + toFun y
  /-- The two-sided multiplicative inverse of `toFun 1`. -/
  invOne : R
  /-- Right inverse property `toFun 1 * invOne = 1`. -/
  map_one_mul_invOne' : toFun 1 * invOne = 1
  /-- Left inverse property `invOne * toFun 1 = 1`. -/
  invOne_mul_map_one' : invOne * toFun 1 = 1
  /-- Twisted anti-multiplicativity `toFun (x * y) = toFun y * invOne * toFun x`. -/
  map_mul' : ∀ x y : R, toFun (x * y) = toFun y * invOne * toFun x
  /-- Involutivity `toFun (toFun x) = x`. -/
  involutive' : ∀ x : R, toFun (toFun x) = x

namespace Pseudoinvolution

section Basic

variable {R : Type*} [Ring R]

/-- `FunLike` instance coercing `Pseudoinvolution R` to `R → R`. -/
instance : FunLike (Pseudoinvolution R) R R where
  coe σ := σ.toFun
  coe_injective σ τ h := by
    have hinv : σ.invOne = τ.invOne := by
      have h1 : σ.toFun 1 = τ.toFun 1 := congrFun h 1
      calc σ.invOne = σ.invOne * (τ.toFun 1 * τ.invOne) := by rw [τ.map_one_mul_invOne', mul_one]
        _ = (σ.invOne * σ.toFun 1) * τ.invOne := by rw [← mul_assoc, h1]
        _ = τ.invOne := by rw [σ.invOne_mul_map_one', one_mul]
    cases σ; cases τ; congr

/-- Additive monoid homomorphism class instance for `Pseudoinvolution R`. -/
instance : AddMonoidHomClass (Pseudoinvolution R) R R where
  map_add σ := σ.map_add'
  map_zero σ := σ.map_zero'

/-- Two pseudoinvolutions on `R` are equal if they agree pointwise. -/
@[ext] theorem ext {σ τ : Pseudoinvolution R} (h : ∀ x : R, σ x = τ x) : σ = τ :=
  DFunLike.ext σ τ h

/-- Evaluating a constructed `Pseudoinvolution` agrees with its underlying function. -/
@[simp] theorem coe_mk (f : R → R) (h0 hadd inv h1r h1l hmul hinv) :
    ⇑(mk f h0 hadd inv h1r h1l hmul hinv : Pseudoinvolution R) = f := rfl

/-- The underlying function `σ.toFun` agrees with the coercion `⇑σ`. -/
theorem toFun_eq_coe (σ : Pseudoinvolution R) : σ.toFun = σ := rfl

/-- The element `σ 1` bundled as a unit of `R`, with inverse `σ.invOne`. -/
def oneUnit (σ : Pseudoinvolution R) : Rˣ :=
  ⟨σ 1, σ.invOne, σ.map_one_mul_invOne', σ.invOne_mul_map_one'⟩

/-- Definitional unfolding of `Pseudoinvolution.oneUnit`. -/
theorem oneUnit_def (σ : Pseudoinvolution R) :
    σ.oneUnit = ⟨σ 1, σ.invOne, σ.map_one_mul_invOne', σ.invOne_mul_map_one'⟩ := by rfl

/-- The value of `σ.oneUnit` in `R` is `σ 1`. -/
@[simp, grind =] theorem coe_oneUnit (σ : Pseudoinvolution R) : (σ.oneUnit : R) = σ 1 := by rfl

/-- The inverse of `σ.oneUnit` in `R` is `σ.invOne`. -/
@[simp, grind =]
theorem coe_oneUnit_inv (σ : Pseudoinvolution R) : ((σ.oneUnit⁻¹ : Rˣ) : R) = σ.invOne := by rfl

/-- A pseudoinvolution maps `0` to `0`. -/
protected theorem map_zero (σ : Pseudoinvolution R) : σ 0 = 0 := _root_.map_zero σ

/-- A pseudoinvolution preserves addition. -/
protected theorem map_add (σ : Pseudoinvolution R) (x y : R) : σ (x + y) = σ x + σ y :=
  _root_.map_add σ x y

/-- A pseudoinvolution preserves negation. -/
protected theorem map_neg (σ : Pseudoinvolution R) (x : R) : σ (-x) = -σ x := _root_.map_neg σ x

/-- A pseudoinvolution preserves subtraction. -/
protected theorem map_sub (σ : Pseudoinvolution R) (x y : R) : σ (x - y) = σ x - σ y :=
  _root_.map_sub σ x y

/-- Twisted anti-multiplicativity `σ (x * y) = σ y * σ.invOne * σ x`. -/
@[simp, grind =]
theorem map_mul (σ : Pseudoinvolution R) (x y : R) : σ (x * y) = σ y * σ.invOne * σ x :=
  σ.map_mul' x y

/-- Involutivity `σ (σ x) = x`. -/
@[simp, grind =]
theorem involutive (σ : Pseudoinvolution R) (x : R) : σ (σ x) = x := σ.involutive' x

/-- Right-inverse identity `σ 1 * σ.invOne = 1`. -/
@[simp, grind =]
theorem map_one_mul_invOne (σ : Pseudoinvolution R) : σ 1 * σ.invOne = 1 := σ.map_one_mul_invOne'

/-- Left-inverse identity `σ.invOne * σ 1 = 1`. -/
@[simp, grind =]
theorem invOne_mul_map_one (σ : Pseudoinvolution R) : σ.invOne * σ 1 = 1 := σ.invOne_mul_map_one'

/-- Applying `σ` to `σ.invOne` equals `σ 1 * σ 1`. -/
@[simp, grind =]
theorem map_invOne (σ : Pseudoinvolution R) : σ σ.invOne = σ 1 * σ 1 := by
  have h : σ (σ 1 * σ.invOne) = σ 1 := by rw [σ.map_one_mul_invOne]
  rw [σ.map_mul, σ.involutive, mul_one] at h
  calc σ σ.invOne = (σ σ.invOne * σ.invOne) * σ 1 := by
        rw [mul_assoc, σ.invOne_mul_map_one, mul_one]
    _ = σ 1 * σ 1 := by rw [h]

/-- Petrov's identity `σ 1 * σ 1 = σ σ.invOne`. -/
theorem map_one_sq (σ : Pseudoinvolution R) : σ 1 * σ 1 = σ σ.invOne := σ.map_invOne.symm

/-- Applying `σ` to `σ.invOne * x` yields `σ x * σ 1`. -/
theorem map_invOne_mul (σ : Pseudoinvolution R) (x : R) : σ (σ.invOne * x) = σ x * σ 1 := by
  rw [σ.map_mul, σ.map_invOne, ← mul_assoc, mul_assoc (σ x), σ.invOne_mul_map_one, mul_one]

/-- Applying `σ` to `x * σ.invOne` yields `σ 1 * σ x`. -/
theorem map_mul_invOne (σ : Pseudoinvolution R) (x : R) : σ (x * σ.invOne) = σ 1 * σ x := by
  rw [σ.map_mul, σ.map_invOne, mul_assoc (σ 1) (σ 1), σ.map_one_mul_invOne, mul_one]

/-- The image `σ 1` is a unit in `R`. -/
theorem isUnit_map_one (σ : Pseudoinvolution R) : IsUnit (σ 1) := ⟨σ.oneUnit, rfl⟩

/-- The inverse `σ.invOne` is a unit in `R`. -/
theorem isUnit_invOne (σ : Pseudoinvolution R) : IsUnit σ.invOne := ⟨σ.oneUnit⁻¹, rfl⟩

/-- Every pseudoinvolution is bijective. -/
theorem bijective (σ : Pseudoinvolution R) : Function.Bijective σ :=
  Function.Involutive.bijective σ.involutive

/-- Every pseudoinvolution is injective. -/
theorem injective (σ : Pseudoinvolution R) : Function.Injective σ :=
  Function.Involutive.injective σ.involutive

/-- Every pseudoinvolution is surjective. -/
theorem surjective (σ : Pseudoinvolution R) : Function.Surjective σ :=
  Function.Involutive.surjective σ.involutive

/-- A pseudoinvolution preserves equality in both directions. -/
theorem eq_iff (σ : Pseudoinvolution R) {x y : R} : σ x = σ y ↔ x = y := σ.injective.eq_iff

/-- Equivalence `σ x = y ↔ x = σ y` for an involutive map `σ`. -/
theorem map_eq_iff (σ : Pseudoinvolution R) {x y : R} : σ x = y ↔ x = σ y :=
  ⟨fun h ↦ by rw [← h, σ.involutive], fun h ↦ by rw [h, σ.involutive]⟩

/-- Bundle a pseudoinvolution `σ` on `R` as an additive automorphism `R ≃+ R`. -/
def addEquiv (σ : Pseudoinvolution R) : R ≃+ R where
  toFun := σ
  invFun := σ
  left_inv := σ.involutive
  right_inv := σ.involutive
  map_add' := σ.map_add

/-- Definitional unfolding of `Pseudoinvolution.addEquiv`. -/
theorem addEquiv_def (σ : Pseudoinvolution R) :
    σ.addEquiv = ⟨⟨σ, σ, σ.involutive, σ.involutive⟩, σ.map_add⟩ := by rfl

/-- Evaluating `σ.addEquiv` agrees with `σ`. -/
@[simp, grind =]
theorem addEquiv_apply (σ : Pseudoinvolution R) (x : R) : σ.addEquiv x = σ x := by rfl

/-- Evaluating `σ.addEquiv.symm` agrees with `σ`. -/
@[simp, grind =]
theorem addEquiv_symm_apply (σ : Pseudoinvolution R) (x : R) : σ.addEquiv.symm x = σ x := by rfl

/-- The additive automorphism `σ.addEquiv` is its own inverse. -/
theorem addEquiv_symm (σ : Pseudoinvolution R) : σ.addEquiv.symm = σ.addEquiv := by rfl

end Basic

section CommRing

/-- Over a commutative ring `R`, `σ (x * y) = σ.invOne * σ x * σ y`. -/
theorem map_mul_of_comm {R : Type*} [CommRing R] (σ : Pseudoinvolution R) (x y : R) :
    σ (x * y) = σ.invOne * σ x * σ y := by rw [σ.map_mul]; ring

end CommRing

/-! ### Section 2: Canonical Constructors and the Gaussian Unit Witness -/

section Constructors

/-- The identity pseudoinvolution `r ↦ r` on a commutative ring `R`, with `invOne = 1`. -/
@[expose] def id (R : Type*) [CommRing R] : Pseudoinvolution R where
  toFun r := r; map_zero' := rfl; map_add' _ _ := rfl; invOne := 1
  map_one_mul_invOne' := mul_one 1; invOne_mul_map_one' := one_mul 1
  map_mul' x y := by simp [mul_comm]
  involutive' _ := rfl

/-- Definitional unfolding of `Pseudoinvolution.id`. -/
theorem id_def (R : Type*) [CommRing R] :
    Pseudoinvolution.id R = ⟨fun r ↦ r, rfl, fun _ _ ↦ rfl, 1, mul_one 1, one_mul 1,
      fun x y ↦ by simp [mul_comm], fun _ ↦ rfl⟩ := rfl

/-- Evaluating `Pseudoinvolution.id R` returns its argument unchanged. -/
@[simp, grind =] theorem id_apply {R : Type*} [CommRing R] (r : R) : Pseudoinvolution.id R r = r :=
  rfl

/-- The inverse of `1` under `Pseudoinvolution.id R` is `1`. -/
@[simp, grind =] theorem invOne_id (R : Type*) [CommRing R] : (Pseudoinvolution.id R).invOne = 1 :=
  rfl

/-- The negation pseudoinvolution `r ↦ -r` on a commutative ring `R`, with `invOne = -1`. -/
@[expose] def neg (R : Type*) [CommRing R] : Pseudoinvolution R where
  toFun r := -r; map_zero' := neg_zero; map_add' := neg_add; invOne := -1
  map_one_mul_invOne' := by ring
  invOne_mul_map_one' := by ring
  map_mul' x y := by ring
  involutive' := neg_neg

/-- Definitional unfolding of `Pseudoinvolution.neg`. -/
theorem neg_def (R : Type*) [CommRing R] :
    Pseudoinvolution.neg R = ⟨fun r ↦ -r, neg_zero, neg_add, -1, by ring, by ring,
      fun x y ↦ by ring, neg_neg⟩ := rfl

/-- Evaluating `Pseudoinvolution.neg R` negates its argument. -/
@[simp, grind =]
theorem neg_apply {R : Type*} [CommRing R] (r : R) : Pseudoinvolution.neg R r = -r := rfl

/-- The inverse of `1` under `Pseudoinvolution.neg R` is `-1`. -/
@[simp, grind =]
theorem invOne_neg (R : Type*) [CommRing R] : (Pseudoinvolution.neg R).invOne = -1 := rfl

/-- Every associative star ring `[Ring R] [StarRing R]` yields `r ↦ star r` with `invOne = 1`. -/
@[expose] def ofStarRing (R : Type*) [Ring R] [StarRing R] : Pseudoinvolution R where
  toFun := star; map_zero' := star_zero R; map_add' := star_add; invOne := 1
  map_one_mul_invOne' := by simp
  invOne_mul_map_one' := by simp
  map_mul' x y := by simp
  involutive' := star_star

/-- Definitional unfolding of `Pseudoinvolution.ofStarRing`. -/
theorem ofStarRing_def (R : Type*) [Ring R] [StarRing R] :
    ofStarRing R =
      ⟨star, star_zero R, star_add, 1, by simp, by simp, fun x y ↦ by simp, star_star⟩ := rfl

/-- Evaluating `Pseudoinvolution.ofStarRing R` agrees with `star`. -/
@[simp, grind =]
theorem ofStarRing_apply {R : Type*} [Ring R] [StarRing R] (r : R) :
    ofStarRing R r = star r := rfl

/-- The inverse of `1` under `Pseudoinvolution.ofStarRing R` is `1`. -/
@[simp, grind =]
theorem invOne_ofStarRing (R : Type*) [Ring R] [StarRing R] : (ofStarRing R).invOne = 1 := rfl

/-- Given a commutative ring `R`, an involutive ring automorphism `τ : R ≃+* R`, and a unit
`u : Rˣ` with `τ u * u = 1`, `r ↦ (u : R) * τ r` is a pseudoinvolution with `invOne = u⁻¹`. -/
@[expose] def unitMul {R : Type*} [CommRing R] (τ : R ≃+* R) (hτ : Function.Involutive τ) (u : Rˣ)
    (hu : τ u * u = 1) : Pseudoinvolution R where
  toFun r := (u : R) * τ r
  map_zero' := by simp
  map_add' x y := by simp [mul_add]
  invOne := (↑u⁻¹ : R)
  map_one_mul_invOne' := by simp [u.mul_inv]
  invOne_mul_map_one' := by simp [u.inv_mul]
  map_mul' x y := by
    calc (u : R) * τ (x * y) = ((u : R) * (↑u⁻¹ : R)) * (u : R) * (τ x * τ y) := by
          rw [_root_.map_mul, u.mul_inv, one_mul]
      _ = ((u : R) * τ y) * (↑u⁻¹ : R) * ((u : R) * τ x) := by ring
  involutive' x := by
    calc (u : R) * τ ((u : R) * τ x) = (τ (u : R) * (u : R)) * x := by
          rw [_root_.map_mul, hτ x]; ring
      _ = x := by rw [hu, one_mul]

/-- Definitional unfolding of `Pseudoinvolution.unitMul`. -/
theorem unitMul_def {R : Type*} [CommRing R] (τ : R ≃+* R) (hτ : Function.Involutive τ) (u : Rˣ)
    (hu : τ u * u = 1) (r : R) : unitMul τ hτ u hu r = (u : R) * τ r := rfl

/-- Evaluating `Pseudoinvolution.unitMul` yields `(u : R) * τ r`. -/
@[simp, grind =]
theorem unitMul_apply {R : Type*} [CommRing R] (τ : R ≃+* R) (hτ : Function.Involutive τ) (u : Rˣ)
    (hu : τ u * u = 1) (r : R) : unitMul τ hτ u hu r = (u : R) * τ r := rfl

/-- The inverse of `1` under `Pseudoinvolution.unitMul` is `(u⁻¹ : Rˣ)`. -/
@[simp, grind =]
theorem invOne_unitMul {R : Type*} [CommRing R] (τ : R ≃+* R) (hτ : Function.Involutive τ) (u : Rˣ)
    (hu : τ u * u = 1) : (unitMul τ hτ u hu).invOne = (↑u⁻¹ : R) := rfl

/-- Nontrivial pseudoinvolution `r ↦ ⟨0, 1⟩ * star r` on `GaussianInt`, built via `unitMul` with
`u = ⟨0, 1⟩` and conjugation; its inverse-of-one `⟨0, -1⟩` satisfies `invOne ^ 2 = -1 ≠ 1`. -/
@[expose] def gaussianUnitI : Pseudoinvolution GaussianInt :=
  unitMul
    { toFun := star, invFun := star, left_inv := star_star, right_inv := star_star
      map_mul' := fun a b ↦ by rw [star_mul, mul_comm], map_add' := star_add }
    star_star
    ⟨⟨0, 1⟩, ⟨0, -1⟩, by ext <;> simp, by ext <;> simp⟩
    (by change star (⟨0, 1⟩ : GaussianInt) * ⟨0, 1⟩ = 1; ext <;> simp)

/-- Definitional unfolding of `Pseudoinvolution.gaussianUnitI`. -/
theorem gaussianUnitI_def (r : GaussianInt) : gaussianUnitI r = ⟨0, 1⟩ * star r := rfl

/-- Evaluating `Pseudoinvolution.gaussianUnitI` gives `⟨0, 1⟩ * star r`. -/
@[simp, grind =]
theorem gaussianUnitI_apply (r : GaussianInt) : gaussianUnitI r = ⟨0, 1⟩ * star r := rfl

/-- The inverse of `1` under `Pseudoinvolution.gaussianUnitI` is `⟨0, -1⟩`. -/
@[simp, grind =]
theorem invOne_gaussianUnitI : gaussianUnitI.invOne = ⟨0, -1⟩ := rfl

/-- Under `Pseudoinvolution.gaussianUnitI`, `1` maps to `⟨0, 1⟩`. -/
theorem map_one_gaussianUnitI : gaussianUnitI 1 = ⟨0, 1⟩ := by simp

/-- The square of `gaussianUnitI.invOne` equals `-1`. -/
theorem invOne_sq_gaussianUnitI : gaussianUnitI.invOne ^ 2 = -1 := by
  rw [invOne_gaussianUnitI]; ext <;> simp [sq]

/-- The square of `gaussianUnitI.invOne` is not equal to `1`. -/
theorem invOne_sq_ne_one_gaussianUnitI : gaussianUnitI.invOne ^ 2 ≠ 1 := by
  rw [invOne_sq_gaussianUnitI]
  intro h; have hre := congrArg Zsqrtd.re h; simp at hre

end Constructors

/-! ### Section 3: Twisted Sesquilinear Forms and Anti-Hermitian Forms -/

/-- A **twisted sesquilinear form** over `(R, σ)` on a right `R`-module `V` (`[Module Rᵐᵒᵖ V]`)
is a biadditive pairing `B : V → V → R` satisfying `B (op r • u) v = σ r * σ.invOne * B u v` and
`B u (op s • v) = B u v * s`. -/
structure SesqForm {R : Type*} [Ring R] (σ : Pseudoinvolution R) (V : Type*)
    [AddCommGroup V] [Module Rᵐᵒᵖ V] where
  /-- The underlying binary map `V → V → R`. -/
  toFun : V → V → R
  /-- Additivity in the left argument. -/
  map_add_left' : ∀ u₁ u₂ v : V, toFun (u₁ + u₂) v = toFun u₁ v + toFun u₂ v
  /-- Additivity in the right argument. -/
  map_add_right' : ∀ u v₁ v₂ : V, toFun u (v₁ + v₂) = toFun u v₁ + toFun u v₂
  /-- Twisted semilinearity in the left argument. -/
  map_smul_left' :
    ∀ (u v : V) (r : R), toFun (MulOpposite.op r • u) v = σ r * σ.invOne * toFun u v
  /-- Right `R`-linearity in the right argument. -/
  map_smul_right' : ∀ (u v : V) (s : R), toFun u (MulOpposite.op s • v) = toFun u v * s

namespace SesqForm

section Basic

variable {R : Type*} [Ring R] {σ : Pseudoinvolution R}
variable {V : Type*} [AddCommGroup V] [Module Rᵐᵒᵖ V]

/-- `FunLike` instance coercing a `SesqForm σ V` to `V → V → R`. -/
instance : FunLike (SesqForm σ V) V (V → R) where
  coe B := B.toFun
  coe_injective B₁ B₂ h := by cases B₁; cases B₂; congr

/-- Two twisted sesquilinear forms agree if they agree on all pairs `(u, v)`. -/
@[ext] theorem ext {B₁ B₂ : SesqForm σ V} (h : ∀ u v : V, B₁ u v = B₂ u v) : B₁ = B₂ :=
  DFunLike.ext B₁ B₂ fun u ↦ funext (h u)

/-- Evaluating a constructed `SesqForm` agrees with its underlying pairing. -/
@[simp] theorem coe_mk (f : V → V → R) (haddl haddr hsmull hsmulr) :
    ⇑(mk f haddl haddr hsmull hsmulr : SesqForm σ V) = f := rfl

/-- The underlying pairing `B.toFun` agrees with the coercion `⇑B`. -/
theorem toFun_eq_coe (B : SesqForm σ V) : B.toFun = B := rfl

/-- Additivity of `B` in its left argument. -/
@[simp, grind =]
theorem map_add_left (B : SesqForm σ V) (u₁ u₂ v : V) : B (u₁ + u₂) v = B u₁ v + B u₂ v :=
  B.map_add_left' u₁ u₂ v

/-- Additivity of `B` in its right argument. -/
@[simp, grind =]
theorem map_add_right (B : SesqForm σ V) (u v₁ v₂ : V) : B u (v₁ + v₂) = B u v₁ + B u v₂ :=
  B.map_add_right' u v₁ v₂

/-- Twisted semilinearity of `B` in its left argument. -/
@[simp, grind =]
theorem map_smul_left (B : SesqForm σ V) (u v : V) (r : R) :
    B (MulOpposite.op r • u) v = σ r * σ.invOne * B u v := B.map_smul_left' u v r

/-- Right `R`-linearity of `B` in its right argument. -/
@[simp, grind =]
theorem map_smul_right (B : SesqForm σ V) (u v : V) (s : R) :
    B u (MulOpposite.op s • v) = B u v * s := B.map_smul_right' u v s

/-- Vanishing of `B` when the left argument is `0`. -/
@[simp, grind =]
theorem map_zero_left (B : SesqForm σ V) (v : V) : B 0 v = 0 := by
  simpa using B.map_smul_left 0 v 0

/-- Vanishing of `B` when the right argument is `0`. -/
@[simp, grind =]
theorem map_zero_right (B : SesqForm σ V) (u : V) : B u 0 = 0 := by
  simpa using B.map_smul_right u 0 0

/-- Negation compatibility of `B` in its left argument. -/
@[simp, grind =]
theorem map_neg_left (B : SesqForm σ V) (u v : V) : B (-u) v = -B u v := by
  apply eq_neg_of_add_eq_zero_left; rw [← B.map_add_left, neg_add_cancel, B.map_zero_left]

/-- Negation compatibility of `B` in its right argument. -/
@[simp, grind =]
theorem map_neg_right (B : SesqForm σ V) (u v : V) : B u (-v) = -B u v := by
  apply eq_neg_of_add_eq_zero_left; rw [← B.map_add_right, neg_add_cancel, B.map_zero_right]

/-- Subtraction compatibility of `B` in its left argument. -/
@[simp, grind =]
theorem map_sub_left (B : SesqForm σ V) (u₁ u₂ v : V) : B (u₁ - u₂) v = B u₁ v - B u₂ v := by
  rw [sub_eq_add_neg, B.map_add_left, B.map_neg_left, ← sub_eq_add_neg]

/-- Subtraction compatibility of `B` in its right argument. -/
@[simp, grind =]
theorem map_sub_right (B : SesqForm σ V) (u v₁ v₂ : V) : B u (v₁ - v₂) = B u v₁ - B u v₂ := by
  rw [sub_eq_add_neg, B.map_add_right, B.map_neg_right, ← sub_eq_add_neg]

/-- Finite-sum additivity of `B` in its left argument. -/
theorem map_sum_left {ι : Type*} (B : SesqForm σ V) (s : Finset ι) (f : ι → V) (v : V) :
    B (∑ i ∈ s, f i) v = ∑ i ∈ s, B (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

/-- Finite-sum additivity of `B` in its right argument. -/
theorem map_sum_right {ι : Type*} (B : SesqForm σ V) (u : V) (s : Finset ι) (g : ι → V) :
    B u (∑ j ∈ s, g j) = ∑ j ∈ s, B u (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

/-- Zero twisted sesquilinear form on `V`. -/
instance : Zero (SesqForm σ V) where
  zero := ⟨fun _ _ ↦ 0, fun _ _ _ ↦ (add_zero 0).symm, fun _ _ _ ↦ (add_zero 0).symm,
    fun _ _ _ ↦ (mul_zero _).symm, fun _ _ _ ↦ (zero_mul _).symm⟩

/-- Pointwise addition of twisted sesquilinear forms on `V`. -/
instance : Add (SesqForm σ V) where
  add B₁ B₂ := ⟨fun u v ↦ B₁ u v + B₂ u v,
    fun u₁ u₂ v ↦ by rw [B₁.map_add_left, B₂.map_add_left]; exact add_add_add_comm _ _ _ _,
    fun u v₁ v₂ ↦ by rw [B₁.map_add_right, B₂.map_add_right]; exact add_add_add_comm _ _ _ _,
    fun u v r ↦ by rw [B₁.map_smul_left, B₂.map_smul_left, mul_add],
    fun u v s ↦ by rw [B₁.map_smul_right, B₂.map_smul_right, add_mul]⟩

/-- Pointwise negation of a twisted sesquilinear form on `V`. -/
instance : Neg (SesqForm σ V) where
  neg B := ⟨fun u v ↦ -B u v,
    fun u₁ u₂ v ↦ by rw [B.map_add_left, neg_add], fun u v₁ v₂ ↦ by rw [B.map_add_right, neg_add],
    fun u v r ↦ by rw [B.map_smul_left, mul_neg], fun u v s ↦ by rw [B.map_smul_right, neg_mul]⟩

/-- Pointwise subtraction of twisted sesquilinear forms on `V`. -/
instance : Sub (SesqForm σ V) where
  sub B₁ B₂ := ⟨fun u v ↦ B₁ u v - B₂ u v,
    fun u₁ u₂ v ↦ by rw [B₁.map_add_left, B₂.map_add_left]; exact add_sub_add_comm _ _ _ _,
    fun u v₁ v₂ ↦ by rw [B₁.map_add_right, B₂.map_add_right]; exact add_sub_add_comm _ _ _ _,
    fun u v r ↦ by rw [B₁.map_smul_left, B₂.map_smul_left, mul_sub],
    fun u v s ↦ by rw [B₁.map_smul_right, B₂.map_smul_right, sub_mul]⟩

/-- Evaluation of the zero form is `0`. -/
@[simp, grind =] theorem zero_apply (u v : V) : (0 : SesqForm σ V) u v = 0 := rfl

/-- Evaluation of `B₁ + B₂` is `B₁ u v + B₂ u v`. -/
@[simp, grind =]
theorem add_apply (B₁ B₂ : SesqForm σ V) (u v : V) : (B₁ + B₂) u v = B₁ u v + B₂ u v := rfl

/-- Evaluation of `-B` is `-B u v`. -/
@[simp, grind =] theorem neg_apply (B : SesqForm σ V) (u v : V) : (-B) u v = -B u v := rfl

/-- Evaluation of `B₁ - B₂` is `B₁ u v - B₂ u v`. -/
@[simp, grind =]
theorem sub_apply (B₁ B₂ : SesqForm σ V) (u v : V) : (B₁ - B₂) u v = B₁ u v - B₂ u v := rfl

/-- `SesqForm σ V` forms an additive commutative group under pointwise operations. -/
instance : AddCommGroup (SesqForm σ V) where
  add_assoc _ _ _ := by ext u v; exact add_assoc _ _ _
  zero_add _ := by ext u v; exact zero_add _
  add_zero _ := by ext u v; exact add_zero _
  neg_add_cancel _ := by ext u v; exact neg_add_cancel _
  add_comm _ _ := by ext u v; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext u v; exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

end Basic

section AntiHermitian

variable {R : Type*} [Ring R] {σ : Pseudoinvolution R}
variable {V : Type*} [AddCommGroup V] [Module Rᵐᵒᵖ V]

/-- A twisted sesquilinear form `B : SesqForm σ V` is **anti-Hermitian** if
`B u v = -σ (B v u)` for all `u, v : V`. -/
@[expose] def IsAntiHermitian (B : SesqForm σ V) : Prop := ∀ u v : V, B u v = -σ (B v u)

/-- Definitional unfolding of `SesqForm.IsAntiHermitian`. -/
theorem isAntiHermitian_def (B : SesqForm σ V) :
    B.IsAntiHermitian = ∀ u v : V, B u v = -σ (B v u) := rfl

/-- Pointwise characterization of `SesqForm.IsAntiHermitian`. -/
@[grind =]
theorem isAntiHermitian_iff (B : SesqForm σ V) :
    B.IsAntiHermitian ↔ ∀ u v : V, B u v = -σ (B v u) := Iff.rfl

namespace IsAntiHermitian

/-- Pointwise anti-Hermitian symmetry `B u v = -σ (B v u)`. -/
theorem eq {B : SesqForm σ V} (hB : B.IsAntiHermitian) (u v : V) : B u v = -σ (B v u) := hB u v

/-- Conjugate-swap identity `σ (B u v) = -B v u`. -/
theorem swap {B : SesqForm σ V} (hB : B.IsAntiHermitian) (u v : V) : σ (B u v) = -B v u := by
  rw [hB.eq u v, map_neg, σ.involutive]

/-- Diagonal conjugate identity `σ (B u u) = -B u u` for an anti-Hermitian form. -/
theorem diag_conj {B : SesqForm σ V} (hB : B.IsAntiHermitian) (u : V) : σ (B u u) = -B u u :=
  hB.swap u u

/-- Diagonal sum identity `B u u + σ (B u u) = 0` for an anti-Hermitian form. -/
theorem diag_add_conj {B : SesqForm σ V} (hB : B.IsAntiHermitian) (u : V) :
    B u u + σ (B u u) = 0 := by rw [hB.diag_conj, add_neg_cancel]

/-- Every anti-Hermitian form is reflexive: `B u v = 0 → B v u = 0`. -/
theorem isRefl {B : SesqForm σ V} (hB : B.IsAntiHermitian) {u v : V} (h : B u v = 0) :
    B v u = 0 := by rw [hB.eq v u, h, map_zero, neg_zero]

/-- The sum of two anti-Hermitian forms is anti-Hermitian. -/
protected theorem add {B₁ B₂ : SesqForm σ V} (h₁ : B₁.IsAntiHermitian)
    (h₂ : B₂.IsAntiHermitian) : (B₁ + B₂).IsAntiHermitian := fun u v ↦ by
  rw [add_apply, h₁.eq u v, h₂.eq u v, add_apply, map_add, neg_add]

/-- The negation of an anti-Hermitian form is anti-Hermitian. -/
protected theorem neg {B : SesqForm σ V} (hB : B.IsAntiHermitian) : (-B).IsAntiHermitian :=
  fun u v ↦ by rw [neg_apply, hB.eq u v, neg_apply, map_neg, neg_neg]

/-- The difference of two anti-Hermitian forms is anti-Hermitian. -/
protected theorem sub {B₁ B₂ : SesqForm σ V} (h₁ : B₁.IsAntiHermitian)
    (h₂ : B₂.IsAntiHermitian) : (B₁ - B₂).IsAntiHermitian := fun u v ↦ by
  rw [sub_apply, h₁.eq u v, h₂.eq u v, sub_apply, map_sub, neg_sub, sub_neg_eq_add, add_comm,
    sub_eq_add_neg]

end IsAntiHermitian

/-- The zero twisted sesquilinear form is anti-Hermitian. -/
theorem isAntiHermitian_zero : (0 : SesqForm σ V).IsAntiHermitian := fun _ _ ↦ by simp

end AntiHermitian

section Prod

variable {R : Type*} [Ring R] {σ : Pseudoinvolution R}
variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module Rᵐᵒᵖ V₁] [AddCommGroup V₂] [Module Rᵐᵒᵖ V₂]

/-- Orthogonal direct sum `B₁.prod B₂` of two twisted sesquilinear forms on `V₁ × V₂`. -/
@[expose] def prod (B₁ : SesqForm σ V₁) (B₂ : SesqForm σ V₂) : SesqForm σ (V₁ × V₂) where
  toFun u v := B₁ u.1 v.1 + B₂ u.2 v.2
  map_add_left' u₁ u₂ v := by
    simp only [Prod.fst_add, Prod.snd_add, map_add_left]; exact add_add_add_comm _ _ _ _
  map_add_right' u v₁ v₂ := by
    simp only [Prod.fst_add, Prod.snd_add, map_add_right]; exact add_add_add_comm _ _ _ _
  map_smul_left' u v r := by simp only [Prod.smul_fst, Prod.smul_snd, map_smul_left, mul_add]
  map_smul_right' u v s := by simp only [Prod.smul_fst, Prod.smul_snd, map_smul_right, add_mul]

/-- Definitional unfolding of `SesqForm.prod`. -/
theorem prod_def (B₁ : SesqForm σ V₁) (B₂ : SesqForm σ V₂) (u v : V₁ × V₂) :
    (B₁.prod B₂) u v = B₁ u.1 v.1 + B₂ u.2 v.2 := rfl

/-- Evaluation of the orthogonal direct sum `B₁.prod B₂`. -/
@[simp, grind =]
theorem prod_apply (B₁ : SesqForm σ V₁) (B₂ : SesqForm σ V₂) (u v : V₁ × V₂) :
    (B₁.prod B₂) u v = B₁ u.1 v.1 + B₂ u.2 v.2 := rfl

/-- Evaluating `B₁.prod B₂` on `V₁ × {0}`. -/
theorem prod_inl_inl (B₁ : SesqForm σ V₁) (B₂ : SesqForm σ V₂) (u₁ v₁ : V₁) :
    (B₁.prod B₂) (u₁, 0) (v₁, 0) = B₁ u₁ v₁ := by simp

/-- Evaluating `B₁.prod B₂` on `{0} × V₂`. -/
theorem prod_inr_inr (B₁ : SesqForm σ V₁) (B₂ : SesqForm σ V₂) (u₂ v₂ : V₂) :
    (B₁.prod B₂) (0, u₂) (0, v₂) = B₂ u₂ v₂ := by simp

/-- Orthogonality of `V₁ × {0}` and `{0} × V₂` under `B₁.prod B₂`. -/
theorem prod_inl_inr (B₁ : SesqForm σ V₁) (B₂ : SesqForm σ V₂) (u₁ : V₁) (v₂ : V₂) :
    (B₁.prod B₂) (u₁, 0) (0, v₂) = 0 := by simp

/-- Orthogonality of `{0} × V₂` and `V₁ × {0}` under `B₁.prod B₂`. -/
theorem prod_inr_inl (B₁ : SesqForm σ V₁) (B₂ : SesqForm σ V₂) (u₂ : V₂) (v₁ : V₁) :
    (B₁.prod B₂) (0, u₂) (v₁, 0) = 0 := by simp

/-- The orthogonal direct sum of two anti-Hermitian forms is anti-Hermitian. -/
theorem IsAntiHermitian.prod {B₁ : SesqForm σ V₁} {B₂ : SesqForm σ V₂}
    (h₁ : B₁.IsAntiHermitian) (h₂ : B₂.IsAntiHermitian) : (B₁.prod B₂).IsAntiHermitian :=
  fun u v ↦ by rw [prod_apply, h₁.eq u.1 v.1, h₂.eq u.2 v.2, prod_apply, map_add, neg_add]

/-- `B₁.prod B₂` is anti-Hermitian if and only if both `B₁` and `B₂` are anti-Hermitian. -/
theorem isAntiHermitian_prod_iff {B₁ : SesqForm σ V₁} {B₂ : SesqForm σ V₂} :
    (B₁.prod B₂).IsAntiHermitian ↔ B₁.IsAntiHermitian ∧ B₂.IsAntiHermitian where
  mp h := ⟨fun u₁ v₁ ↦ by simpa using h (u₁, 0) (v₁, 0),
    fun u₂ v₂ ↦ by simpa using h (0, u₂) (0, v₂)⟩
  mpr h := h.1.prod h.2

end Prod

end SesqForm

end Pseudoinvolution

end Ring

/-! ### Section 4: Matrix Dictionary over Commutative Rings -/

namespace Matrix

open _root_.Matrix

section CommRingBridge

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- The twisted sesquilinear form on `ι → R` induced by a square matrix `Φ : Matrix ι ι R` and a
pseudoinvolution `σ` on a commutative ring `R`, given by
`(x, y) ↦ σ.invOne * ∑ i, ∑ j, σ (x i) * Φ i j * y j`. -/
@[expose] def toPseudoinvSesqForm (σ : Ring.Pseudoinvolution R) (Φ : _root_.Matrix ι ι R) :
    σ.SesqForm (ι → R) where
  toFun x y := σ.invOne * ∑ i : ι, ∑ j : ι, σ (x i) * Φ i j * y j
  map_add_left' x₁ x₂ y := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, mul_add]
  map_add_right' x y₁ y₂ := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, mul_add]
  map_smul_left' x y r := by
    simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    calc σ.invOne * ∑ i : ι, ∑ j : ι, σ (x i * r) * Φ i j * y j
        = σ.invOne * ∑ i : ι, ∑ j : ι, (σ r * σ.invOne) * (σ (x i) * Φ i j * y j) :=
          congrArg (σ.invOne * ·) (Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ by rw [σ.map_mul]; ring)
      _ = σ r * σ.invOne * (σ.invOne * ∑ i : ι, ∑ j : ι, σ (x i) * Φ i j * y j) := by
          simp only [← Finset.mul_sum]; ring
  map_smul_right' x y s := by
    simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    simp_rw [← mul_assoc, ← Finset.sum_mul]; rw [mul_assoc]

/-- Definitional unfolding of `PaperLib.Matrix.toPseudoinvSesqForm`. -/
theorem toPseudoinvSesqForm_def (σ : Ring.Pseudoinvolution R) (Φ : _root_.Matrix ι ι R)
    (x y : ι → R) :
    toPseudoinvSesqForm σ Φ x y = σ.invOne * ∑ i : ι, ∑ j : ι, σ (x i) * Φ i j * y j := rfl

/-- Evaluation formula for `toPseudoinvSesqForm σ Φ x y`. -/
@[grind =]
theorem toPseudoinvSesqForm_apply (σ : Ring.Pseudoinvolution R) (Φ : _root_.Matrix ι ι R)
    (x y : ι → R) :
    toPseudoinvSesqForm σ Φ x y = σ.invOne * ∑ i : ι, ∑ j : ι, σ (x i) * Φ i j * y j := rfl

/-- Evaluating `toPseudoinvSesqForm σ Φ` on `Pi.single i 1` and `Pi.single j 1` gives `Φ i j`. -/
@[simp, grind =]
theorem toPseudoinvSesqForm_single [DecidableEq ι] (σ : Ring.Pseudoinvolution R)
    (Φ : _root_.Matrix ι ι R) (i j : ι) :
    toPseudoinvSesqForm σ Φ (Pi.single i 1) (Pi.single j 1) = Φ i j := by
  rw [toPseudoinvSesqForm_apply]
  have hinner : ∀ k : ι,
      (∑ l : ι, σ ((Pi.single i (1 : R) : ι → R) k) * Φ k l * (Pi.single j (1 : R) : ι → R) l) =
        σ ((Pi.single i (1 : R) : ι → R) k) * Φ k j := fun k ↦ by
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj; simp [Pi.single_eq_of_ne hlj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hrow : (∑ k : ι, ∑ l : ι, σ ((Pi.single i (1 : R) : ι → R) k) * Φ k l *
      (Pi.single j (1 : R) : ι → R) l) = σ 1 * Φ i j := by
    simp_rw [hinner]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Pi.single_eq_of_ne hki]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hrow, ← mul_assoc, σ.invOne_mul_map_one, one_mul]

/-- `PaperLib.Matrix.toPseudoinvSesqForm σ` is injective in the matrix `Φ`. -/
theorem toPseudoinvSesqForm_injective (σ : Ring.Pseudoinvolution R) :
    Function.Injective (toPseudoinvSesqForm (ι := ι) σ) := by
  classical
  intro Φ₁ Φ₂ h; ext i j
  have hij := congrFun (DFunLike.congr_fun h (Pi.single i 1)) (Pi.single j 1)
  simpa only [toPseudoinvSesqForm_single] using hij

/-- Two matrices induce the same `σ`-sesquilinear form if and only if they are equal. -/
theorem toPseudoinvSesqForm_inj (σ : Ring.Pseudoinvolution R) {Φ₁ Φ₂ : _root_.Matrix ι ι R} :
    toPseudoinvSesqForm σ Φ₁ = toPseudoinvSesqForm σ Φ₂ ↔ Φ₁ = Φ₂ :=
  (toPseudoinvSesqForm_injective σ).eq_iff

/-- A matrix `Φ : Matrix ι ι R` induces an anti-Hermitian `σ`-sesquilinear form if and only if
`Φᵀ = -Φ.map σ`. -/
theorem isAntiHermitian_toPseudoinvSesqForm_iff (σ : Ring.Pseudoinvolution R)
    (Φ : _root_.Matrix ι ι R) :
    (toPseudoinvSesqForm σ Φ).IsAntiHermitian ↔ Φᵀ = -Φ.map σ where
  mp h := by
    classical
    ext i j
    have hij := h (Pi.single j 1) (Pi.single i 1)
    rw [toPseudoinvSesqForm_single, toPseudoinvSesqForm_single] at hij
    simpa only [transpose_apply, _root_.Matrix.neg_apply, map_apply] using hij
  mpr h x y := by
    have h_entry : ∀ i j : ι, Φ i j = -σ (Φ j i) := fun i j ↦ by
      simpa only [transpose_apply, _root_.Matrix.neg_apply, map_apply] using
        congrArg (fun M : _root_.Matrix ι ι R ↦ M j i) h
    rw [toPseudoinvSesqForm_apply, toPseudoinvSesqForm_apply]
    have h_inv : σ (σ.invOne * ∑ j : ι, ∑ i : ι, σ (y j) * Φ j i * x i) =
        (∑ j : ι, ∑ i : ι, σ (σ (y j) * Φ j i * x i)) * σ 1 := by
      rw [σ.map_mul, σ.map_invOne, ← mul_assoc, mul_assoc _ σ.invOne (σ 1),
        σ.invOne_mul_map_one, mul_one]
      simp_rw [map_sum]
    rw [h_inv]
    calc σ.invOne * ∑ i : ι, ∑ j : ι, σ (x i) * Φ i j * y j
        = ∑ i : ι, ∑ j : ι, σ.invOne * (σ (x i) * (-σ (Φ j i)) * y j) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [h_entry i j]
      _ = ∑ j : ι, ∑ i : ι, -(σ (x i) * σ.invOne * (σ (Φ j i) * σ.invOne * y j) * σ 1) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          calc σ.invOne * (σ (x i) * (-σ (Φ j i)) * y j)
              = -(σ (x i) * σ.invOne * (σ (Φ j i) * y j)) * (σ.invOne * σ 1) := by
                rw [σ.invOne_mul_map_one]; ring
            _ = -(σ (x i) * σ.invOne * (σ (Φ j i) * σ.invOne * y j) * σ 1) := by ring
      _ = -((∑ j : ι, ∑ i : ι, σ (σ (y j) * Φ j i * x i)) * σ 1) := by
          simp_rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
          refine congrArg (fun t ↦ -(t * σ 1)) (Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [σ.map_mul, σ.map_mul, σ.involutive]

/-- Under `PaperLib.Ring.Pseudoinvolution.neg R`, `toPseudoinvSesqForm` is anti-Hermitian if and
only if `Φᵀ = Φ`. -/
theorem isAntiHermitian_toPseudoinvSesqForm_neg_iff (Φ : _root_.Matrix ι ι R) :
    (toPseudoinvSesqForm (Ring.Pseudoinvolution.neg R) Φ).IsAntiHermitian ↔ Φᵀ = Φ := by
  rw [isAntiHermitian_toPseudoinvSesqForm_iff]
  have hneg : -Φ.map (Ring.Pseudoinvolution.neg R) = Φ := by ext i j; simp
  rw [hneg]

/-- Congruence pullback formula for `PaperLib.Matrix.toPseudoinvSesqForm` under `M *ᵥ -`. -/
theorem toPseudoinvSesqForm_mulVec {κ : Type*} [Fintype κ] (σ : Ring.Pseudoinvolution R)
    (Φ : _root_.Matrix ι ι R) (M : _root_.Matrix ι κ R) (x y : κ → R) :
    toPseudoinvSesqForm σ Φ (M *ᵥ x) (M *ᵥ y) =
      toPseudoinvSesqForm σ (σ.invOne • ((M.map σ)ᵀ * Φ * M)) x y := by
  rw [toPseudoinvSesqForm_apply, toPseudoinvSesqForm_apply]
  have hlhs :
      σ.invOne * ∑ a : ι, ∑ b : ι, σ ((M *ᵥ x) a) * Φ a b * (M *ᵥ y) b =
        ∑ a : ι, ∑ b : ι, ∑ i : κ, ∑ j : κ,
          σ.invOne * (σ (x i) * σ.invOne * σ (M a i)) * Φ a b * (M b j * y j) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp_rw [mulVec_apply_eq_sum, map_sum, σ.map_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hmat : ∀ i j : κ,
      (σ.invOne • ((M.map σ)ᵀ * Φ * M)) i j =
        ∑ b : ι, ∑ a : ι, σ.invOne * (σ (M a i) * Φ a b * M b j) := fun i j ↦ by
    rw [_root_.Matrix.smul_apply, smul_eq_mul, _root_.Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [_root_.Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [transpose_apply, map_apply]
  have hrhs :
      σ.invOne * ∑ i : κ, ∑ j : κ, σ (x i) * (σ.invOne • ((M.map σ)ᵀ * Φ * M)) i j * y j =
        ∑ i : κ, ∑ j : κ, ∑ b : ι, ∑ a : ι,
          σ.invOne * (σ (x i) * (σ.invOne * (σ (M a i) * Φ a b * M b j)) * y j) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hmat i j]; simp only [Finset.mul_sum, Finset.sum_mul]
  rw [hlhs, hrhs]
  have hswap : ∀ a : ι,
      (∑ b : ι, ∑ i : κ, ∑ j : κ,
          σ.invOne * (σ (x i) * σ.invOne * σ (M a i)) * Φ a b * (M b j * y j)) =
        ∑ i : κ, ∑ j : κ, ∑ b : ι,
          σ.invOne * (σ (x i) * σ.invOne * σ (M a i)) * Φ a b * (M b j * y j) := fun _ ↦ by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  simp_rw [hswap]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Matrix characterization of isometries of `toPseudoinvSesqForm σ Φ`: `M *ᵥ -` preserves
`toPseudoinvSesqForm σ Φ` if and only if `σ.invOne • ((M.map σ)ᵀ * Φ * M) = Φ`. -/
theorem toPseudoinvSesqForm_isometry_iff (σ : Ring.Pseudoinvolution R)
    (Φ M : _root_.Matrix ι ι R) :
    (∀ x y : ι → R, toPseudoinvSesqForm σ Φ (M *ᵥ x) (M *ᵥ y) = toPseudoinvSesqForm σ Φ x y) ↔
      σ.invOne • ((M.map σ)ᵀ * Φ * M) = Φ where
  mp h := by
    apply toPseudoinvSesqForm_injective σ; ext x y; rw [← toPseudoinvSesqForm_mulVec, h x y]
  mpr h x y := by rw [toPseudoinvSesqForm_mulVec, h]

end CommRingBridge

/-! ### Section 5: Nontrivial Concrete Witnesses -/

section Witnesses

/-- A concrete nontrivial `2 × 2` anti-Hermitian matrix over `GaussianInt` with respect to
`PaperLib.Ring.Pseudoinvolution.gaussianUnitI`: `[[1 - i, 2 + 3i], [-3 - 2i, -1 + i]]`. -/
@[expose] def gaussianUnitIAntiHermMatrix : _root_.Matrix (Fin 2) (Fin 2) GaussianInt :=
  _root_.Matrix.of fun i j ↦ match i, j with
    | 0, 0 => ⟨1, -1⟩ | 0, 1 => ⟨2, 3⟩ | 1, 0 => ⟨-3, -2⟩ | 1, 1 => ⟨-1, 1⟩

/-- `gaussianUnitIAntiHermMatrix` induces an anti-Hermitian `gaussianUnitI`-sesquilinear form on
`Fin 2 → GaussianInt`. -/
theorem isAntiHermitian_gaussianUnitIAntiHermMatrix :
    (toPseudoinvSesqForm Ring.Pseudoinvolution.gaussianUnitI
      gaussianUnitIAntiHermMatrix).IsAntiHermitian := by
  rw [isAntiHermitian_toPseudoinvSesqForm_iff]
  refine _root_.Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    (apply Zsqrtd.ext <;>
      simp [gaussianUnitIAntiHermMatrix, Ring.Pseudoinvolution.gaussianUnitI_apply])

/-- `gaussianUnitIAntiHermMatrix` is nonzero. -/
theorem gaussianUnitIAntiHermMatrix_ne_zero : gaussianUnitIAntiHermMatrix ≠ 0 := by
  intro h; have h0 := congr(($h 0 1).re); simp [gaussianUnitIAntiHermMatrix] at h0

/-- There exists a non-scalar `2 × 2` isometry `M ≠ ±1` for `gaussianUnitIAntiHermMatrix` under
`PaperLib.Ring.Pseudoinvolution.gaussianUnitI`. -/
theorem exists_isometry_gaussianUnitIAntiHermMatrix :
    ∃ M : _root_.Matrix (Fin 2) (Fin 2) GaussianInt, M ≠ 1 ∧ M ≠ -1 ∧
      ∀ x y : Fin 2 → GaussianInt,
        toPseudoinvSesqForm Ring.Pseudoinvolution.gaussianUnitI gaussianUnitIAntiHermMatrix
            (M *ᵥ x) (M *ᵥ y) =
          toPseudoinvSesqForm Ring.Pseudoinvolution.gaussianUnitI gaussianUnitIAntiHermMatrix
            x y := by
  refine ⟨(⟨0, 1⟩ : GaussianInt) • (1 : _root_.Matrix (Fin 2) (Fin 2) GaussianInt), ?_, ?_, ?_⟩
  · intro h; have h0 := congr(($h 0 0).re); simp at h0
  · intro h; have h0 := congr(($h 0 0).re); simp at h0
  · rw [toPseudoinvSesqForm_isometry_iff]
    refine _root_.Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      (apply Zsqrtd.ext <;>
        simp [gaussianUnitIAntiHermMatrix, Ring.Pseudoinvolution.gaussianUnitI_apply,
          _root_.Matrix.mul_apply, Fin.sum_univ_two])

/-- Negative witness: there exists a `2 × 2` matrix over `GaussianInt` that is not anti-Hermitian
with respect to `PaperLib.Ring.Pseudoinvolution.gaussianUnitI`. -/
theorem exists_not_isAntiHermitian_gaussianUnitI :
    ∃ Φ : _root_.Matrix (Fin 2) (Fin 2) GaussianInt,
      ¬ (toPseudoinvSesqForm Ring.Pseudoinvolution.gaussianUnitI Φ).IsAntiHermitian := by
  refine ⟨(1 : _root_.Matrix (Fin 2) (Fin 2) GaussianInt), ?_⟩
  rw [isAntiHermitian_toPseudoinvSesqForm_iff]
  intro h; have h0 := congr(($h 0 0).re); simp [Ring.Pseudoinvolution.gaussianUnitI_apply] at h0

/-- A concrete nontrivial `2 × 2` symmetric matrix `[[2, 1], [1, 2]]` over `ℤ`. -/
@[expose] def intSymmMatrix : _root_.Matrix (Fin 2) (Fin 2) ℤ :=
  _root_.Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 2

/-- `intSymmMatrix` induces an anti-Hermitian sesquilinear form on `Fin 2 → ℤ` with respect to
`PaperLib.Ring.Pseudoinvolution.neg ℤ`. -/
theorem isAntiHermitian_intSymmMatrix :
    (toPseudoinvSesqForm (Ring.Pseudoinvolution.neg ℤ) intSymmMatrix).IsAntiHermitian := by
  rw [isAntiHermitian_toPseudoinvSesqForm_neg_iff]
  ext i j; fin_cases i <;> fin_cases j <;> simp [intSymmMatrix]

/-- `intSymmMatrix` is nonzero. -/
theorem intSymmMatrix_ne_zero : intSymmMatrix ≠ 0 := by
  intro h; have h00 := congrArg (fun M : _root_.Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) h
  simp [intSymmMatrix] at h00

/-- The coordinate swap `[[0, 1], [1, 0]]` is a non-scalar isometry (`M ≠ ±1`) of
`intSymmMatrix` with respect to `PaperLib.Ring.Pseudoinvolution.neg ℤ`. -/
theorem exists_isometry_intSymmMatrix :
    ∃ M : _root_.Matrix (Fin 2) (Fin 2) ℤ, M ≠ 1 ∧ M ≠ -1 ∧
      ∀ x y : Fin 2 → ℤ,
        toPseudoinvSesqForm (Ring.Pseudoinvolution.neg ℤ) intSymmMatrix (M *ᵥ x) (M *ᵥ y) =
          toPseudoinvSesqForm (Ring.Pseudoinvolution.neg ℤ) intSymmMatrix x y := by
  let S : _root_.Matrix (Fin 2) (Fin 2) ℤ :=
    _root_.Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0
  refine ⟨S, ?_, ?_, ?_⟩
  · intro h; have h00 := congrArg (fun M : _root_.Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) h
    simp [S] at h00
  · intro h; have h00 := congrArg (fun M : _root_.Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) h
    simp [S] at h00
  · rw [toPseudoinvSesqForm_isometry_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, intSymmMatrix, _root_.Matrix.mul_apply, Fin.sum_univ_two]

/-- Negative witness: there exists an alternating `2 × 2` matrix over `ℤ` that is not
anti-Hermitian with respect to `PaperLib.Ring.Pseudoinvolution.neg ℤ`. -/
theorem exists_not_isAntiHermitian_neg_int :
    ∃ Φ : _root_.Matrix (Fin 2) (Fin 2) ℤ,
      ¬ (toPseudoinvSesqForm (Ring.Pseudoinvolution.neg ℤ) Φ).IsAntiHermitian := by
  refine ⟨_root_.Matrix.of fun i j ↦
      match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => 0, ?_⟩
  rw [isAntiHermitian_toPseudoinvSesqForm_neg_iff]
  intro h; have h01 := congrArg (fun M : _root_.Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 1) h; simp at h01

end Witnesses

end Matrix

end PaperLib
