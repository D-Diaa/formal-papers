/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.RingTheory.Idempotents.Corner.Basic

/-!
# Idempotent Corners, Summand Homomorphisms, and Peirce Block Decompositions

Let `R` be a semiring and `M` be a left `R`-module. While an idempotent `e` in an abstract ring `A`
identifies `End_A(A e)` with the opposite of the corner ring `e A e`, endomorphisms in
`Module.End R M` act from the left on the ambient module `M` and on each summand image
`LinearMap.range e ≤ M`. Consequently, two-sided endomorphism corners `f · End_R(M) · e` correspond
covariantly and without ring-opposite reversal to summand homomorphisms
`LinearMap.range e →ₗ[R] LinearMap.range f`.

This module develops that covariant corner--summand dictionary and the resulting Peirce block and
centralizer decompositions:

1. **Range restriction, summand extension, and corner isomorphisms**: For arbitrary endomorphisms
   `e, f : Module.End R M`, `PaperLib.Module.End.endRangeRestrict e f` restricts an endomorphism
   `u` to `LinearMap.range e →ₗ[R] LinearMap.range f` via `x ↦ f (u x)`, and
   `PaperLib.Module.End.endRangeLift e f` extends any
   `φ : LinearMap.range e →ₗ[R] LinearMap.range f` to `Module.End R M` via `x ↦ φ (e x)`.
   Unconditionally `endRangeLift e f (endRangeRestrict e f u) = f * u * e`. When `e` and `f` are
   idempotent, `endRangeRestrict` and `endRangeLift` are mutually inverse on the corner submodule
   `TauCeti.cornerSubmodule R f e` (`PaperLib.Module.End.cornerSubmoduleRangeHomEquiv`), respect
   categorical composition (`PaperLib.Module.End.endRangeLift_mul_endRangeLift`), and induce unital
   ring and `R`-algebra isomorphisms `he.Corner ≃+* Module.End R (LinearMap.range e)`
   (`PaperLib.Module.End.cornerEndRangeRingEquiv`) and
   `he.Corner ≃ₐ[R] Module.End R (LinearMap.range e)`
   (`PaperLib.Module.End.cornerEndRangeAlgEquiv`).
2. **Invariance criteria, square-zero off-diagonal corners, and four-block Peirce decomposition**:
   Over a ring `R`, for an idempotent `e : Module.End R M` and arbitrary `u : Module.End R M`,
   `LinearMap.range e` is `u`-invariant iff `(1 - e) * u * e = 0`, `LinearMap.ker e` is
   `u`-invariant iff `e * u * (1 - e) = 0`, and `Commute e u` iff both off-diagonal corners vanish.
   Both off-diagonal corners square to `0`, yielding explicit shear units
   `PaperLib.Module.End.peirceLowerShearUnit` and `PaperLib.Module.End.peirceUpperShearUnit`, the
   four-block Peirce additive and linear isomorphisms
   `PaperLib.Module.End.peirceFourBlockAddEquiv` and
   `PaperLib.Module.End.peirceFourBlockLinearEquiv`, and the centralizer product ring and algebra
   isomorphisms `PaperLib.Module.End.centralizerIdempotentRingEquiv` and
   `PaperLib.Module.End.centralizerIdempotentAlgEquiv`.
3. **Finite complete orthogonal idempotent families**: Over a commutative semiring `R`, any
   `CompleteOrthogonalIdempotents e` indexed by a finite type `ι` induces the full Peirce matrix
   linear isomorphism `PaperLib.Module.End.peirceFamilyLinearEquiv`, characterizes joint
   commutativity by vanishing of all off-diagonal corners `e i * u * e j = 0` (`i ≠ j`), and
   diagonalizes the joint centralizer subalgebra via
   `PaperLib.Module.End.centralizerFamilyAlgEquiv`.
4. **Concrete integral examples**: Explicit endomorphisms on `ℤ × ℤ` over `ℤ` exhibit nontrivial
   idempotency, centralizer membership, one-sided range invariance without commutation, and failure
   of range invariance.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Module.End.endRangeRestrict`, `PaperLib.Module.End.endRangeRestrictAddMonoidHom`,
  `PaperLib.Module.End.endRangeRestrictLinearMap`: covariant `(e, f)`-range restriction
  `u ↦ LinearMap.rangeRestrict f ∘ₗ u ∘ₗ (LinearMap.range e).subtype`.
* `PaperLib.Module.End.endRangeLift`, `PaperLib.Module.End.endRangeLiftAddMonoidHom`,
  `PaperLib.Module.End.endRangeLiftLinearMap`: `(e, f)`-summand extension
  `φ ↦ (LinearMap.range f).subtype ∘ₗ φ ∘ₗ LinearMap.rangeRestrict e`.
* `PaperLib.Module.End.cornerSubmoduleRangeHomEquiv`: `R`-linear equivalence
  `TauCeti.cornerSubmodule R f e ≃ₗ[R] (LinearMap.range e →ₗ[R] LinearMap.range f)`.
* `PaperLib.Module.End.cornerEndRangeRingEquiv`, `PaperLib.Module.End.cornerEndRangeAlgEquiv`:
  ring and `R`-algebra isomorphisms between `he.Corner` and `Module.End R (LinearMap.range e)`.
* `PaperLib.Module.End.peirceLowerShearUnit`, `PaperLib.Module.End.peirceUpperShearUnit`:
  unipotent shear units `1 + (1 - e) * u * e` and `1 + e * u * (1 - e)` in `(Module.End R M)ˣ`.
* `PaperLib.Module.End.endKerRestrict`: complementary corestriction `M →ₗ[R] LinearMap.ker e`
  sending `x ↦ x - e x`.
* `PaperLib.Module.End.peirceFourBlockAddEquiv`, `PaperLib.Module.End.peirceFourBlockLinearEquiv`,
  `PaperLib.Module.End.centralizerIdempotentRingEquiv`,
  `PaperLib.Module.End.centralizerIdempotentAlgEquiv`: four-block Peirce and single-idempotent
  centralizer decompositions.
* `PaperLib.Module.End.peirceFamilyLinearEquiv`, `PaperLib.Module.End.centralizerFamilyAlgEquiv`:
  Peirce matrix decomposition and joint centralizer diagonalization for finite complete orthogonal
  idempotent families.
* `PaperLib.Module.End.intFstIdempotent`, `PaperLib.Module.End.intDiagEndo`,
  `PaperLib.Module.End.intUpperTriEndo`, `PaperLib.Module.End.intLowerTriEndo`: concrete
  endomorphisms in `Module.End ℤ (ℤ × ℤ)`.

## Main results

* `PaperLib.Module.End.endRangeLift_endRangeRestrict`, `PaperLib.Module.End.mul_endRangeLift_mul`,
  `PaperLib.Module.End.endRangeRestrict_endRangeLift`,
  `PaperLib.Module.End.endRangeLift_mul_endRangeLift`, `PaperLib.Module.End.endRangeLift_id`:
  unconditional compression, idempotent section, and functoriality.
* `PaperLib.Module.End.range_mem_invtSubmodule_iff_one_sub_mul_mul_eq_zero`,
  `PaperLib.Module.End.ker_mem_invtSubmodule_iff_mul_mul_one_sub_eq_zero`,
  `PaperLib.Module.End.commute_iff_offDiag_corner_eq_zero`: corner-vanishing criteria for
  submodule invariance and centralizer membership.
* `PaperLib.Module.End.one_sub_mul_mul_sq_eq_zero`,
  `PaperLib.Module.End.mul_mul_one_sub_sq_eq_zero`: square-zero off-diagonal Peirce corners.
* `PaperLib.Module.End.forall_commute_iff_mul_mul_eq_zero_of_ne`: characterization of joint
  commutativity with a complete orthogonal idempotent family by vanishing off-diagonal corners.

## References

* [T.-Y. Lam, *Lectures on Modules and Rings*][lam_1999] (1999), Graduate Texts in Mathematics,
  vol. 189, Springer, New York, Ch. 8, §21, `doi:10.1007/978-1-4612-0525-8`.
* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. II,
  §§1–2, ISBN 3-540-64243-9.

## Tags

idempotent, corner ring, endomorphism ring, Peirce decomposition, centralizer, invariant submodule
-/

public section

namespace PaperLib.Module.End

open _root_.Module.End (mul_eq_comp)

/-! ### 1. Range restriction, summand extension, and corner isomorphisms -/

section Semiring

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- For endomorphisms `e, f : Module.End R M`, the `(e, f)`-range restriction sends an endomorphism
`u : Module.End R M` to the `R`-linear map `LinearMap.range e →ₗ[R] LinearMap.range f` given
pointwise by `x ↦ f (u x)`. -/
def endRangeRestrict (e f u : _root_.Module.End R M) : LinearMap.range e →ₗ[R] LinearMap.range f :=
  LinearMap.rangeRestrict f ∘ₗ u ∘ₗ (LinearMap.range e).subtype

/-- Definitional expansion of `PaperLib.Module.End.endRangeRestrict` as a composite of range
corestriction, `u`, and submodule inclusion. -/
theorem endRangeRestrict_def (e f u : _root_.Module.End R M) :
    endRangeRestrict e f u = LinearMap.rangeRestrict f ∘ₗ u ∘ₗ (LinearMap.range e).subtype := (rfl)

/-- Coercion of `endRangeRestrict e f u x` to `M` evaluates to `f (u x)`. -/
@[simp, grind =]
theorem coe_endRangeRestrict_apply (e f u : _root_.Module.End R M) (x : LinearMap.range e) :
    (endRangeRestrict e f u x : M) = f (u x) := (rfl)

/-- Additive monoid homomorphism bundling `PaperLib.Module.End.endRangeRestrict e f`. -/
def endRangeRestrictAddMonoidHom (e f : _root_.Module.End R M) :
    _root_.Module.End R M →+ (LinearMap.range e →ₗ[R] LinearMap.range f) where
  toFun := endRangeRestrict e f
  map_zero' := by ext; simp
  map_add' u v := by ext; simp

/-- Evaluation of `endRangeRestrictAddMonoidHom e f` agrees with `endRangeRestrict e f`. -/
@[simp]
theorem endRangeRestrictAddMonoidHom_apply (e f u : _root_.Module.End R M) :
    endRangeRestrictAddMonoidHom e f u = endRangeRestrict e f u := (rfl)

/-- For endomorphisms `e, f : Module.End R M`, the `(e, f)`-summand extension lifts an `R`-linear
map `φ : LinearMap.range e →ₗ[R] LinearMap.range f` to the ambient endomorphism `x ↦ φ (e x)` in
`Module.End R M`. -/
def endRangeLift (e f : _root_.Module.End R M)
    (φ : LinearMap.range e →ₗ[R] LinearMap.range f) : _root_.Module.End R M :=
  (LinearMap.range f).subtype ∘ₗ φ ∘ₗ LinearMap.rangeRestrict e

/-- Definitional expansion of `PaperLib.Module.End.endRangeLift` as a composite of submodule
inclusion, `φ`, and range corestriction. -/
theorem endRangeLift_def (e f : _root_.Module.End R M)
    (φ : LinearMap.range e →ₗ[R] LinearMap.range f) :
    endRangeLift e f φ = (LinearMap.range f).subtype ∘ₗ φ ∘ₗ LinearMap.rangeRestrict e := (rfl)

/-- Pointwise evaluation of `endRangeLift e f φ` at `x : M`. -/
@[simp, grind =]
theorem endRangeLift_apply (e f : _root_.Module.End R M)
    (φ : LinearMap.range e →ₗ[R] LinearMap.range f) (x : M) :
    endRangeLift e f φ x = φ (LinearMap.rangeRestrict e x) := (rfl)

/-- Additive monoid homomorphism bundling `PaperLib.Module.End.endRangeLift e f`. -/
def endRangeLiftAddMonoidHom (e f : _root_.Module.End R M) :
    (LinearMap.range e →ₗ[R] LinearMap.range f) →+ _root_.Module.End R M where
  toFun := endRangeLift e f
  map_zero' := by ext; simp
  map_add' φ ψ := by ext; simp

/-- Evaluation of `endRangeLiftAddMonoidHom e f` agrees with `endRangeLift e f`. -/
@[simp]
theorem endRangeLiftAddMonoidHom_apply (e f : _root_.Module.End R M)
    (φ : LinearMap.range e →ₗ[R] LinearMap.range f) :
    endRangeLiftAddMonoidHom e f φ = endRangeLift e f φ := (rfl)

/-- Unconditional compression identity: restricting `u` to
`LinearMap.range e →ₗ[R] LinearMap.range f` and lifting back recovers `f * u * e`. -/
theorem endRangeLift_endRangeRestrict (e f u : _root_.Module.End R M) :
    endRangeLift e f (endRangeRestrict e f u) = f * u * e := by
  ext x
  rfl

private lemma apply_eq_self_of_mem_range {e : _root_.Module.End R M} (he : IsIdempotentElem e)
    {x : M} (hx : x ∈ LinearMap.range e) : e x = x :=
  (LinearMap.IsIdempotentElem.mem_range_iff he).mp hx

private lemma rangeRestrict_subtype_id {e : _root_.Module.End R M} (he : IsIdempotentElem e)
    (x : LinearMap.range e) : LinearMap.rangeRestrict e (x : M) = x := by
  ext
  exact apply_eq_self_of_mem_range he x.2

private lemma rangeRestrict_mul_self {e : _root_.Module.End R M} (he : IsIdempotentElem e)
    (x : M) : LinearMap.rangeRestrict e (e x) = LinearMap.rangeRestrict e x := by
  ext
  exact DFunLike.congr_fun he.eq x

/-- If `e` and `f` are idempotent endomorphisms, every lifted summand map `endRangeLift e f φ` is
fixed by left multiplication by `f` and right multiplication by `e`. -/
theorem mul_endRangeLift_mul {e f : _root_.Module.End R M} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (φ : LinearMap.range e →ₗ[R] LinearMap.range f) :
    f * endRangeLift e f φ * e = endRangeLift e f φ := by
  ext x
  simp only [mul_apply_eq_comp, endRangeLift_apply, rangeRestrict_mul_self he]
  exact apply_eq_self_of_mem_range hf (φ (LinearMap.rangeRestrict e x)).2

/-- If `e` and `f` are idempotent endomorphisms, `endRangeRestrict e f` is a left inverse to
`endRangeLift e f`. -/
@[simp] theorem endRangeRestrict_endRangeLift {e f : _root_.Module.End R M}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (φ : LinearMap.range e →ₗ[R] LinearMap.range f) :
    endRangeRestrict e f (endRangeLift e f φ) = φ := by
  ext x
  simp only [coe_endRangeRestrict_apply, endRangeLift_apply, rangeRestrict_subtype_id he]
  exact apply_eq_self_of_mem_range hf (φ x).2

/-- Categorical composition of summand extensions: whenever the middle endomorphism `e` is
idempotent, composing `endRangeLift e g ψ` with `endRangeLift d e θ` in `Module.End R M` agrees
with lifting `ψ ∘ₗ θ`. -/
theorem endRangeLift_mul_endRangeLift {d e g : _root_.Module.End R M} (he : IsIdempotentElem e)
    (ψ : LinearMap.range e →ₗ[R] LinearMap.range g)
    (θ : LinearMap.range d →ₗ[R] LinearMap.range e) :
    endRangeLift e g ψ * endRangeLift d e θ = endRangeLift d g (ψ ∘ₗ θ) := by
  ext x
  simp [mul_apply_eq_comp, rangeRestrict_subtype_id he]

/-- Lifting the identity endomorphism of `LinearMap.range e` along `(e, e)` yields `e` itself,
without any idempotency assumption. -/
@[simp] theorem endRangeLift_id (e : _root_.Module.End R M) :
    endRangeLift e e LinearMap.id = e := by
  ext x
  rfl

/-- Canonical unital semiring (and ring, when `R` is a ring) isomorphism between the idempotent
corner `he.Corner` of `e : Module.End R M` and the summand endomorphism semiring
`Module.End R (LinearMap.range e)`. -/
def cornerEndRangeRingEquiv {e : _root_.Module.End R M} (he : IsIdempotentElem e) :
    he.Corner ≃+* _root_.Module.End R (LinearMap.range e) where
  toFun v := endRangeRestrict e e v.1
  invFun φ := ⟨endRangeLift e e φ, (Subsemigroup.mem_corner_iff he).mpr
    ⟨by
      ext x
      simp only [mul_apply_eq_comp, endRangeLift_apply]
      exact apply_eq_self_of_mem_range he (φ (LinearMap.rangeRestrict e x)).2,
     by
      ext x
      simp [mul_apply_eq_comp, rangeRestrict_mul_self he]⟩⟩
  left_inv v := Subtype.ext <| by
    change endRangeLift e e (endRangeRestrict e e v.1) = v.1
    rw [endRangeLift_endRangeRestrict, he.mul_corner_val, he.corner_val_mul]
  right_inv φ := endRangeRestrict_endRangeLift he he φ
  map_mul' v w := by
    ext x
    have hwx : e (w.1 (x : M)) = w.1 (x : M) := DFunLike.congr_fun (he.mul_corner_val w) (x : M)
    simp only [IsIdempotentElem.Corner.val_mul, mul_apply_eq_comp, coe_endRangeRestrict_apply]
    rw [hwx]
  map_add' v w := by ext x; simp

/-- Forward evaluation of `cornerEndRangeRingEquiv he` restricts a corner element to
`LinearMap.range e`. -/
@[simp]
theorem cornerEndRangeRingEquiv_apply {e : _root_.Module.End R M} (he : IsIdempotentElem e)
    (v : he.Corner) :
    cornerEndRangeRingEquiv he v = endRangeRestrict e e v.1 := (rfl)

/-- Underlying endomorphism of `(cornerEndRangeRingEquiv he).symm φ` is `endRangeLift e e φ`. -/
@[simp]
theorem val_cornerEndRangeRingEquiv_symm_apply {e : _root_.Module.End R M}
    (he : IsIdempotentElem e) (φ : _root_.Module.End R (LinearMap.range e)) :
    ((cornerEndRangeRingEquiv he).symm φ).1 = endRangeLift e e φ := (rfl)

end Semiring

section CommSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- `R`-linear map bundling `PaperLib.Module.End.endRangeRestrict e f` over a commutative semiring
`R`. -/
def endRangeRestrictLinearMap (e f : _root_.Module.End R M) :
    _root_.Module.End R M →ₗ[R] (LinearMap.range e →ₗ[R] LinearMap.range f) where
  toFun := endRangeRestrict e f
  map_add' u v := by ext; simp
  map_smul' r u := by ext; simp

/-- Evaluation of `endRangeRestrictLinearMap e f` agrees with `endRangeRestrict e f`. -/
@[simp]
theorem endRangeRestrictLinearMap_apply (e f u : _root_.Module.End R M) :
    endRangeRestrictLinearMap e f u = endRangeRestrict e f u := (rfl)

/-- `R`-linear map bundling `PaperLib.Module.End.endRangeLift e f` over a commutative semiring
`R`. -/
def endRangeLiftLinearMap (e f : _root_.Module.End R M) :
    (LinearMap.range e →ₗ[R] LinearMap.range f) →ₗ[R] _root_.Module.End R M where
  toFun := endRangeLift e f
  map_add' φ ψ := by ext; simp
  map_smul' r φ := by ext; simp

/-- Evaluation of `endRangeLiftLinearMap e f` agrees with `endRangeLift e f`. -/
@[simp]
theorem endRangeLiftLinearMap_apply (e f : _root_.Module.End R M)
    (φ : LinearMap.range e →ₗ[R] LinearMap.range f) :
    endRangeLiftLinearMap e f φ = endRangeLift e f φ := (rfl)

/-- Over a commutative semiring `R`, for idempotents `e, f : Module.End R M`, range restriction and
summand extension establish an `R`-linear isomorphism between the `(f, e)`-corner submodule
`TauCeti.cornerSubmodule R f e` and `LinearMap.range e →ₗ[R] LinearMap.range f`. -/
def cornerSubmoduleRangeHomEquiv {e f : _root_.Module.End R M} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) :
    TauCeti.cornerSubmodule R f e ≃ₗ[R] (LinearMap.range e →ₗ[R] LinearMap.range f) where
  toFun v := endRangeRestrict e f v.1
  invFun φ := ⟨endRangeLift e f φ,
    (TauCeti.mem_cornerSubmodule_iff R hf he).mpr (mul_endRangeLift_mul he hf φ)⟩
  map_add' v w := by ext; simp
  map_smul' r v := by ext; simp
  left_inv v := Subtype.ext <| by
    change endRangeLift e f (endRangeRestrict e f v.1) = v.1
    rw [endRangeLift_endRangeRestrict, (TauCeti.mem_cornerSubmodule_iff R hf he).mp v.2]
  right_inv φ := endRangeRestrict_endRangeLift he hf φ

/-- Forward evaluation of `cornerSubmoduleRangeHomEquiv he hf` applies `endRangeRestrict e f`. -/
@[simp]
theorem cornerSubmoduleRangeHomEquiv_apply {e f : _root_.Module.End R M} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (v : TauCeti.cornerSubmodule R f e) :
    cornerSubmoduleRangeHomEquiv he hf v = endRangeRestrict e f v.1 := (rfl)

/-- Coercion of `(cornerSubmoduleRangeHomEquiv he hf).symm φ` to `Module.End R M` is
`endRangeLift e f φ`. -/
@[simp]
theorem coe_cornerSubmoduleRangeHomEquiv_symm_apply {e f : _root_.Module.End R M}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (φ : LinearMap.range e →ₗ[R] LinearMap.range f) :
    ((cornerSubmoduleRangeHomEquiv he hf).symm φ : _root_.Module.End R M) =
      endRangeLift e f φ := (rfl)

/-- Over a commutative semiring `R`, the diagonal corner `he.Corner` of an idempotent endomorphism
`e : Module.End R M` is canonically isomorphic as an `R`-algebra to
`Module.End R (LinearMap.range e)`. -/
def cornerEndRangeAlgEquiv {e : _root_.Module.End R M} (he : IsIdempotentElem e) :
    he.Corner ≃ₐ[R] _root_.Module.End R (LinearMap.range e) where
  __ := cornerEndRangeRingEquiv he
  commutes' r := by
    ext x
    change e ((r • e) (x : M)) = r • (x : M)
    rw [LinearMap.smul_apply, map_smul, apply_eq_self_of_mem_range he x.2,
      apply_eq_self_of_mem_range he x.2]

/-- Forward evaluation of `cornerEndRangeAlgEquiv he` restricts a corner element to
`LinearMap.range e`. -/
@[simp]
theorem cornerEndRangeAlgEquiv_apply {e : _root_.Module.End R M} (he : IsIdempotentElem e)
    (v : he.Corner) :
    cornerEndRangeAlgEquiv he v = endRangeRestrict e e v.1 := (rfl)

/-- Underlying endomorphism of `(cornerEndRangeAlgEquiv he).symm φ` is `endRangeLift e e φ`. -/
@[simp]
theorem val_cornerEndRangeAlgEquiv_symm_apply {e : _root_.Module.End R M}
    (he : IsIdempotentElem e) (φ : _root_.Module.End R (LinearMap.range e)) :
    ((cornerEndRangeAlgEquiv he).symm φ).1 = endRangeLift e e φ := (rfl)

end CommSemiring

/-! ### 2. Submodule invariance, shear units, and four-block Peirce decomposition -/

section Ring

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- For an idempotent endomorphism `e : Module.End R M` over a ring `R`, the image
`LinearMap.range e` is `u`-invariant if and only if the lower-left corner `(1 - e) * u * e`
vanishes. -/
theorem range_mem_invtSubmodule_iff_one_sub_mul_mul_eq_zero {e : _root_.Module.End R M}
    (he : IsIdempotentElem e) (u : _root_.Module.End R M) :
    LinearMap.range e ∈ u.invtSubmodule ↔ (1 - e) * u * e = 0 := by
  rw [LinearMap.IsIdempotentElem.range_mem_invtSubmodule_iff he,
    ← mul_eq_comp, ← mul_eq_comp, ← mul_assoc, sub_mul, one_mul, sub_mul, sub_eq_zero, eq_comm]

/-- For an idempotent endomorphism `e : Module.End R M` over a ring `R`, the kernel
`LinearMap.ker e` is `u`-invariant if and only if the upper-right corner `e * u * (1 - e)`
vanishes. -/
theorem ker_mem_invtSubmodule_iff_mul_mul_one_sub_eq_zero {e : _root_.Module.End R M}
    (he : IsIdempotentElem e) (u : _root_.Module.End R M) :
    LinearMap.ker e ∈ u.invtSubmodule ↔ e * u * (1 - e) = 0 := by
  rw [LinearMap.IsIdempotentElem.ker_mem_invtSubmodule_iff he,
    ← mul_eq_comp, ← mul_eq_comp, ← mul_eq_comp, ← mul_assoc, mul_sub, mul_one, sub_eq_zero,
    eq_comm]

/-- An idempotent endomorphism `e : Module.End R M` commutes with `u : Module.End R M` if and only
if both off-diagonal Peirce corners `(1 - e) * u * e` and `e * u * (1 - e)` are zero. -/
theorem commute_iff_offDiag_corner_eq_zero {e : _root_.Module.End R M}
    (he : IsIdempotentElem e) (u : _root_.Module.End R M) :
    Commute e u ↔ (1 - e) * u * e = 0 ∧ e * u * (1 - e) = 0 := by
  rw [LinearMap.IsIdempotentElem.commute_iff he,
    range_mem_invtSubmodule_iff_one_sub_mul_mul_eq_zero he,
    ker_mem_invtSubmodule_iff_mul_mul_one_sub_eq_zero he]

/-- For an idempotent `e : Module.End R M` and any `u : Module.End R M`, the lower-left Peirce
corner `(1 - e) * u * e` has square zero. -/
theorem one_sub_mul_mul_sq_eq_zero {e : _root_.Module.End R M}
    (he : IsIdempotentElem e) (u : _root_.Module.End R M) :
    ((1 - e) * u * e) ^ 2 = 0 := by
  calc
    ((1 - e) * u * e) ^ 2 = (1 - e) * u * (e * (1 - e)) * u * e := by
      simp only [sq, mul_assoc]
    _ = 0 := by rw [he.mul_one_sub_self, mul_zero, zero_mul, zero_mul]

/-- For an idempotent `e : Module.End R M` and any `u : Module.End R M`, the upper-right Peirce
corner `e * u * (1 - e)` has square zero. -/
theorem mul_mul_one_sub_sq_eq_zero {e : _root_.Module.End R M}
    (he : IsIdempotentElem e) (u : _root_.Module.End R M) :
    (e * u * (1 - e)) ^ 2 = 0 := by
  calc
    (e * u * (1 - e)) ^ 2 = e * u * ((1 - e) * e) * u * (1 - e) := by
      simp only [sq, mul_assoc]
    _ = 0 := by rw [he.one_sub_mul_self, mul_zero, zero_mul, zero_mul]

private def unitOfSqZero {w : _root_.Module.End R M} (hw : w ^ 2 = 0) :
    (_root_.Module.End R M)ˣ where
  val := 1 + w
  inv := 1 - w
  val_inv := by rw [add_mul, one_mul, mul_sub, mul_one, ← sq, hw, sub_zero, sub_add_cancel]
  inv_val := by
    rw [sub_mul, one_mul, mul_add, mul_one, ← sq, hw, add_zero, add_sub_cancel_right]

/-- Unipotent lower Peirce shear unit `1 + (1 - e) * u * e` in `(Module.End R M)ˣ`, with explicit
inverse `1 - (1 - e) * u * e`. -/
def peirceLowerShearUnit {e : _root_.Module.End R M} (he : IsIdempotentElem e)
    (u : _root_.Module.End R M) : (_root_.Module.End R M)ˣ :=
  unitOfSqZero (one_sub_mul_mul_sq_eq_zero he u)

/-- Underlying endomorphism of `peirceLowerShearUnit he u` is `1 + (1 - e) * u * e`. -/
@[simp]
theorem val_peirceLowerShearUnit {e : _root_.Module.End R M} (he : IsIdempotentElem e)
    (u : _root_.Module.End R M) :
    (peirceLowerShearUnit he u : _root_.Module.End R M) = 1 + (1 - e) * u * e := (rfl)

/-- Underlying endomorphism of `(peirceLowerShearUnit he u)⁻¹` is `1 - (1 - e) * u * e`. -/
@[simp]
theorem val_inv_peirceLowerShearUnit {e : _root_.Module.End R M} (he : IsIdempotentElem e)
    (u : _root_.Module.End R M) :
    ↑(peirceLowerShearUnit he u)⁻¹ = 1 - (1 - e) * u * e := (rfl)

/-- Unipotent upper Peirce shear unit `1 + e * u * (1 - e)` in `(Module.End R M)ˣ`, with explicit
inverse `1 - e * u * (1 - e)`. -/
def peirceUpperShearUnit {e : _root_.Module.End R M} (he : IsIdempotentElem e)
    (u : _root_.Module.End R M) : (_root_.Module.End R M)ˣ :=
  unitOfSqZero (mul_mul_one_sub_sq_eq_zero he u)

/-- Underlying endomorphism of `peirceUpperShearUnit he u` is `1 + e * u * (1 - e)`. -/
@[simp]
theorem val_peirceUpperShearUnit {e : _root_.Module.End R M} (he : IsIdempotentElem e)
    (u : _root_.Module.End R M) :
    (peirceUpperShearUnit he u : _root_.Module.End R M) = 1 + e * u * (1 - e) := (rfl)

/-- Underlying endomorphism of `(peirceUpperShearUnit he u)⁻¹` is `1 - e * u * (1 - e)`. -/
@[simp]
theorem val_inv_peirceUpperShearUnit {e : _root_.Module.End R M} (he : IsIdempotentElem e)
    (u : _root_.Module.End R M) :
    ↑(peirceUpperShearUnit he u)⁻¹ = 1 - e * u * (1 - e) := (rfl)

/-- Complementary corestriction `M →ₗ[R] LinearMap.ker e` given by `x ↦ x - e x` for an idempotent
`e : Module.End R M`. -/
def endKerRestrict {e : _root_.Module.End R M} (he : IsIdempotentElem e) :
    M →ₗ[R] LinearMap.ker e :=
  (1 - e).codRestrict (LinearMap.ker e) fun x ↦ by
    rw [LinearMap.mem_ker, ← mul_apply_eq_comp, he.mul_one_sub_self, LinearMap.zero_apply]

/-- Definitional expansion of `PaperLib.Module.End.endKerRestrict` as the codomain restriction of
`1 - e` onto `LinearMap.ker e`. -/
theorem endKerRestrict_def {e : _root_.Module.End R M} (he : IsIdempotentElem e) :
    endKerRestrict he =
      (1 - e).codRestrict (LinearMap.ker e) fun x ↦ by
        rw [LinearMap.mem_ker, ← mul_apply_eq_comp, he.mul_one_sub_self, LinearMap.zero_apply] :=
  (rfl)

/-- Coercion of `endKerRestrict he x` to `M` equals `x - e x`. -/
@[simp, grind =]
theorem coe_endKerRestrict_apply {e : _root_.Module.End R M} (he : IsIdempotentElem e) (x : M) :
    (endKerRestrict he x : M) = x - e x := by
  simp [endKerRestrict, LinearMap.sub_apply]

private lemma endKerRestrict_subtype {e : _root_.Module.End R M} (he : IsIdempotentElem e)
    (x : LinearMap.ker e) : endKerRestrict he (x : M) = x := by
  ext
  simp [LinearMap.mem_ker.mp x.2]

private lemma endKerRestrict_range_subtype {e : _root_.Module.End R M} (he : IsIdempotentElem e)
    (x : LinearMap.range e) : endKerRestrict he (x : M) = 0 := by
  ext
  simp [apply_eq_self_of_mem_range he x.2]

private lemma rangeRestrict_ker_subtype (e : _root_.Module.End R M) (x : LinearMap.ker e) :
    LinearMap.rangeRestrict e (x : M) = 0 := by
  ext
  exact LinearMap.mem_ker.mp x.2

/-- Four-block Peirce additive group isomorphism decomposing `Module.End R M` along an idempotent
`e : Module.End R M` into `End_R(im e) × Hom_R(ker e, im e) × Hom_R(im e, ker e) × End_R(ker e)`. -/
def peirceFourBlockAddEquiv {e : _root_.Module.End R M} (he : IsIdempotentElem e) :
    _root_.Module.End R M ≃+
      _root_.Module.End R (LinearMap.range e) ×
      (LinearMap.ker e →ₗ[R] LinearMap.range e) ×
      (LinearMap.range e →ₗ[R] LinearMap.ker e) ×
      _root_.Module.End R (LinearMap.ker e) where
  toFun u :=
    (endRangeRestrict e e u,
     LinearMap.rangeRestrict e ∘ₗ u ∘ₗ (LinearMap.ker e).subtype,
     endKerRestrict he ∘ₗ u ∘ₗ (LinearMap.range e).subtype,
     endKerRestrict he ∘ₗ u ∘ₗ (LinearMap.ker e).subtype)
  invFun φ :=
    endRangeLift e e φ.1 +
    (LinearMap.range e).subtype ∘ₗ φ.2.1 ∘ₗ endKerRestrict he +
    (LinearMap.ker e).subtype ∘ₗ φ.2.2.1 ∘ₗ LinearMap.rangeRestrict e +
    (LinearMap.ker e).subtype ∘ₗ φ.2.2.2 ∘ₗ endKerRestrict he
  left_inv u := by
    ext x
    simp only [LinearMap.add_apply, endRangeLift_apply, coe_endRangeRestrict_apply,
      LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.codRestrict_apply,
      coe_endKerRestrict_apply]
    have hu : u (e x) + u (x - e x) = u x := by rw [← map_add, add_sub_cancel]
    have hx : e (u (e x)) + e (u (x - e x)) = e (u x) := by rw [← map_add, hu]
    have hy : (u (e x) - e (u (e x))) + (u (x - e x) - e (u (x - e x))) = u x - e (u x) := by
      calc
        (u (e x) - e (u (e x))) + (u (x - e x) - e (u (x - e x))) =
            (u (e x) + u (x - e x)) - (e (u (e x)) + e (u (x - e x))) := by abel
        _ = u x - e (u x) := by rw [hu, hx]
    calc
      e (u (e x)) + e (u (x - e x)) + (u (e x) - e (u (e x))) +
          (u (x - e x) - e (u (x - e x))) =
          (e (u (e x)) + e (u (x - e x))) +
            ((u (e x) - e (u (e x))) + (u (x - e x) - e (u (x - e x)))) := by abel
      _ = e (u x) + (u x - e (u x)) := by rw [hx, hy]
      _ = u x := add_sub_cancel _ _
  right_inv := by
    rintro ⟨φ11, φ12, φ21, φ22⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · ext x
      simp [rangeRestrict_subtype_id he, endKerRestrict_range_subtype he,
        apply_eq_self_of_mem_range he (φ11 x).2, LinearMap.mem_ker.mp (φ21 x).2]
    · ext x
      simp [rangeRestrict_ker_subtype e, endKerRestrict_subtype he,
        apply_eq_self_of_mem_range he (φ12 x).2, LinearMap.mem_ker.mp (φ22 x).2]
    · ext x
      simp [rangeRestrict_subtype_id he, endKerRestrict_range_subtype he]
    · ext x
      simp [rangeRestrict_ker_subtype e, endKerRestrict_subtype he,
        apply_eq_self_of_mem_range he (φ12 x).2]
  map_add' u v := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ext x <;> simp

/-- Forward evaluation of `peirceFourBlockAddEquiv he` extracts the four Peirce blocks of `u`. -/
@[simp]
theorem peirceFourBlockAddEquiv_apply {e : _root_.Module.End R M} (he : IsIdempotentElem e)
    (u : _root_.Module.End R M) :
    peirceFourBlockAddEquiv he u =
      (endRangeRestrict e e u,
       LinearMap.rangeRestrict e ∘ₗ u ∘ₗ (LinearMap.ker e).subtype,
       endKerRestrict he ∘ₗ u ∘ₗ (LinearMap.range e).subtype,
       endKerRestrict he ∘ₗ u ∘ₗ (LinearMap.ker e).subtype) := (rfl)

/-- Inverse evaluation of `peirceFourBlockAddEquiv he` reassembles four Peirce blocks into an
endomorphism of `M`. -/
@[simp]
theorem peirceFourBlockAddEquiv_symm_apply {e : _root_.Module.End R M} (he : IsIdempotentElem e)
    (φ : _root_.Module.End R (LinearMap.range e) ×
      (LinearMap.ker e →ₗ[R] LinearMap.range e) ×
      (LinearMap.range e →ₗ[R] LinearMap.ker e) ×
      _root_.Module.End R (LinearMap.ker e)) :
    (peirceFourBlockAddEquiv he).symm φ =
      endRangeLift e e φ.1 +
      (LinearMap.range e).subtype ∘ₗ φ.2.1 ∘ₗ endKerRestrict he +
      (LinearMap.ker e).subtype ∘ₗ φ.2.2.1 ∘ₗ LinearMap.rangeRestrict e +
      (LinearMap.ker e).subtype ∘ₗ φ.2.2.2 ∘ₗ endKerRestrict he := (rfl)

/-- Canonical ring isomorphism between the centralizer subring `Subring.centralizer {e}` of an
idempotent `e` and `Module.End R (LinearMap.range e) × Module.End R (LinearMap.ker e)`. -/
def centralizerIdempotentRingEquiv {e : _root_.Module.End R M} (he : IsIdempotentElem e) :
    Subring.centralizer {e} ≃+*
      _root_.Module.End R (LinearMap.range e) × _root_.Module.End R (LinearMap.ker e) where
  toFun v :=
    (endRangeRestrict e e v.1, endKerRestrict he ∘ₗ v.1 ∘ₗ (LinearMap.ker e).subtype)
  invFun φ :=
    ⟨endRangeLift e e φ.1 + (LinearMap.ker e).subtype ∘ₗ φ.2 ∘ₗ endKerRestrict he, by
      rw [Subring.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      ext x
      have h1 : e (φ.1 (LinearMap.rangeRestrict e x)) = φ.1 (LinearMap.rangeRestrict e x) :=
        apply_eq_self_of_mem_range he (φ.1 _).2
      have h2 : e (φ.2 (endKerRestrict he x)) = 0 := LinearMap.mem_ker.mp (φ.2 _).2
      have h3 : LinearMap.rangeRestrict e (e x) = LinearMap.rangeRestrict e x :=
        rangeRestrict_mul_self he x
      have h4 : endKerRestrict he (e x) = 0 :=
        endKerRestrict_range_subtype he ⟨e x, LinearMap.mem_range_self e x⟩
      simp [mul_apply_eq_comp, h1, h2, h3, h4]⟩
  left_inv v := Subtype.ext <| by
    have hv : e * v.1 = v.1 * e := v.2 e (Set.mem_singleton e)
    have hve : ∀ x, e (v.1 x) = v.1 (e x) := fun x ↦ DFunLike.congr_fun hv x
    have he2 : ∀ x, e (e x) = e x := fun x ↦ DFunLike.congr_fun he.eq x
    ext x
    simp only [LinearMap.add_apply, endRangeLift_apply, coe_endRangeRestrict_apply,
      LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.codRestrict_apply,
      coe_endKerRestrict_apply]
    have hker : v.1 (x - e x) - e (v.1 (x - e x)) = v.1 x - v.1 (e x) := by
      rw [hve (x - e x), map_sub e, he2 x, sub_self, map_zero, sub_zero, map_sub]
    have her : e (v.1 (e x)) = v.1 (e x) := by rw [hve (e x), he2 x]
    rw [her, hker, add_sub_cancel]
  right_inv := by
    rintro ⟨φ1, φ2⟩
    refine Prod.ext ?_ ?_
    · ext x
      simp [rangeRestrict_subtype_id he, endKerRestrict_range_subtype he,
        apply_eq_self_of_mem_range he (φ1 x).2]
    · ext x
      simp [rangeRestrict_ker_subtype e, endKerRestrict_subtype he]
  map_mul' v w := by
    have hw : e * w.1 = w.1 * e := w.2 e (Set.mem_singleton e)
    have hwe : ∀ y, e (w.1 y) = w.1 (e y) := fun y ↦ DFunLike.congr_fun hw y
    refine Prod.ext ?_ ?_
    · ext x
      have hx : e (x : M) = (x : M) := apply_eq_self_of_mem_range he x.2
      simp only [Subring.coe_mul, mul_apply_eq_comp, Prod.fst_mul, coe_endRangeRestrict_apply]
      rw [hwe (x : M), hx]
    · ext x
      have hx : e (x : M) = 0 := LinearMap.mem_ker.mp x.2
      simp only [Subring.coe_mul, mul_apply_eq_comp, Prod.snd_mul, LinearMap.comp_apply,
        Submodule.coe_subtype, coe_endKerRestrict_apply]
      rw [hwe (x : M), hx, map_zero, sub_zero]
  map_add' v w := by
    refine Prod.ext ?_ ?_ <;> ext x <;> simp

/-- Forward evaluation of `centralizerIdempotentRingEquiv he` extracts the two diagonal Peirce
blocks. -/
@[simp]
theorem centralizerIdempotentRingEquiv_apply {e : _root_.Module.End R M} (he : IsIdempotentElem e)
    (v : Subring.centralizer {e}) :
    centralizerIdempotentRingEquiv he v =
      (endRangeRestrict e e v.1, endKerRestrict he ∘ₗ v.1 ∘ₗ (LinearMap.ker e).subtype) := (rfl)

/-- Coercion of `(centralizerIdempotentRingEquiv he).symm φ` to `Module.End R M` sums the two
lifted diagonal summand endomorphisms. -/
@[simp]
theorem coe_centralizerIdempotentRingEquiv_symm_apply {e : _root_.Module.End R M}
    (he : IsIdempotentElem e)
    (φ : _root_.Module.End R (LinearMap.range e) × _root_.Module.End R (LinearMap.ker e)) :
    ((centralizerIdempotentRingEquiv he).symm φ : _root_.Module.End R M) =
      endRangeLift e e φ.1 + (LinearMap.ker e).subtype ∘ₗ φ.2 ∘ₗ endKerRestrict he := (rfl)

end Ring

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Over a commutative ring `R`, the four-block Peirce decomposition along an idempotent
`e : Module.End R M` upgrades to an `R`-linear isomorphism. -/
def peirceFourBlockLinearEquiv {e : _root_.Module.End R M} (he : IsIdempotentElem e) :
    _root_.Module.End R M ≃ₗ[R]
      _root_.Module.End R (LinearMap.range e) ×
      (LinearMap.ker e →ₗ[R] LinearMap.range e) ×
      (LinearMap.range e →ₗ[R] LinearMap.ker e) ×
      _root_.Module.End R (LinearMap.ker e) :=
  { peirceFourBlockAddEquiv he with
    map_smul' := fun r u ↦ by
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ext x <;> simp }

/-- Forward evaluation of `peirceFourBlockLinearEquiv he` extracts the four Peirce blocks of `u`. -/
@[simp]
theorem peirceFourBlockLinearEquiv_apply {e : _root_.Module.End R M} (he : IsIdempotentElem e)
    (u : _root_.Module.End R M) :
    peirceFourBlockLinearEquiv he u =
      (endRangeRestrict e e u,
       LinearMap.rangeRestrict e ∘ₗ u ∘ₗ (LinearMap.ker e).subtype,
       endKerRestrict he ∘ₗ u ∘ₗ (LinearMap.range e).subtype,
       endKerRestrict he ∘ₗ u ∘ₗ (LinearMap.ker e).subtype) := (rfl)

/-- Inverse evaluation of `peirceFourBlockLinearEquiv he` reassembles four Peirce blocks into an
endomorphism of `M`. -/
@[simp]
theorem peirceFourBlockLinearEquiv_symm_apply {e : _root_.Module.End R M} (he : IsIdempotentElem e)
    (φ : _root_.Module.End R (LinearMap.range e) ×
      (LinearMap.ker e →ₗ[R] LinearMap.range e) ×
      (LinearMap.range e →ₗ[R] LinearMap.ker e) ×
      _root_.Module.End R (LinearMap.ker e)) :
    (peirceFourBlockLinearEquiv he).symm φ =
      endRangeLift e e φ.1 +
      (LinearMap.range e).subtype ∘ₗ φ.2.1 ∘ₗ endKerRestrict he +
      (LinearMap.ker e).subtype ∘ₗ φ.2.2.1 ∘ₗ LinearMap.rangeRestrict e +
      (LinearMap.ker e).subtype ∘ₗ φ.2.2.2 ∘ₗ endKerRestrict he := (rfl)

/-- Over a commutative ring `R`, the centralizer subalgebra `Subalgebra.centralizer R {e}` of an
idempotent `e : Module.End R M` is canonically isomorphic as an `R`-algebra to
`Module.End R (LinearMap.range e) × Module.End R (LinearMap.ker e)`. -/
def centralizerIdempotentAlgEquiv {e : _root_.Module.End R M} (he : IsIdempotentElem e) :
    Subalgebra.centralizer R {e} ≃ₐ[R]
      _root_.Module.End R (LinearMap.range e) × _root_.Module.End R (LinearMap.ker e) where
  toFun v :=
    (endRangeRestrict e e v.1, endKerRestrict he ∘ₗ v.1 ∘ₗ (LinearMap.ker e).subtype)
  invFun φ :=
    ⟨endRangeLift e e φ.1 + (LinearMap.ker e).subtype ∘ₗ φ.2 ∘ₗ endKerRestrict he,
      ((centralizerIdempotentRingEquiv he).symm φ).2⟩
  left_inv v := Subtype.ext <|
    congrArg Subtype.val ((centralizerIdempotentRingEquiv he).left_inv ⟨v.1, v.2⟩)
  right_inv φ := (centralizerIdempotentRingEquiv he).right_inv φ
  map_mul' v w := (centralizerIdempotentRingEquiv he).map_mul' ⟨v.1, v.2⟩ ⟨w.1, w.2⟩
  map_add' v w := (centralizerIdempotentRingEquiv he).map_add' ⟨v.1, v.2⟩ ⟨w.1, w.2⟩
  commutes' r := by
    refine Prod.ext ?_ ?_
    · ext x
      change e (r • (x : M)) = r • (x : M)
      rw [map_smul, apply_eq_self_of_mem_range he x.2]
    · ext x
      change r • (x : M) - e (r • (x : M)) = r • (x : M)
      rw [map_smul, LinearMap.mem_ker.mp x.2, smul_zero, sub_zero]

/-- Forward evaluation of `centralizerIdempotentAlgEquiv he` extracts the two diagonal Peirce
blocks. -/
@[simp]
theorem centralizerIdempotentAlgEquiv_apply {e : _root_.Module.End R M} (he : IsIdempotentElem e)
    (v : Subalgebra.centralizer R {e}) :
    centralizerIdempotentAlgEquiv he v =
      (endRangeRestrict e e v.1, endKerRestrict he ∘ₗ v.1 ∘ₗ (LinearMap.ker e).subtype) := (rfl)

/-- Coercion of `(centralizerIdempotentAlgEquiv he).symm φ` to `Module.End R M` sums the two
lifted diagonal summand endomorphisms. -/
@[simp]
theorem coe_centralizerIdempotentAlgEquiv_symm_apply {e : _root_.Module.End R M}
    (he : IsIdempotentElem e)
    (φ : _root_.Module.End R (LinearMap.range e) × _root_.Module.End R (LinearMap.ker e)) :
    ((centralizerIdempotentAlgEquiv he).symm φ : _root_.Module.End R M) =
      endRangeLift e e φ.1 + (LinearMap.ker e).subtype ∘ₗ φ.2 ∘ₗ endKerRestrict he := (rfl)

end CommRing

/-! ### 3. Complete orthogonal idempotent families and joint centralizers -/

section Family

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Fintype ι]

private lemma apply_ortho_mem_range {e : ι → _root_.Module.End R M}
    (he : CompleteOrthogonalIdempotents e) {i j : ι} (hij : i ≠ j) {y : M}
    (hy : y ∈ LinearMap.range (e j)) : e i y = 0 := by
  have hy' : y = e j y := (apply_eq_self_of_mem_range (he.idem j) hy).symm
  rw [hy', ← mul_apply_eq_comp, he.ortho hij, LinearMap.zero_apply]

private lemma rangeRestrict_ortho_apply {e : ι → _root_.Module.End R M}
    (he : CompleteOrthogonalIdempotents e) {i j : ι} (hij : i ≠ j) (x : M) :
    LinearMap.rangeRestrict (e i) (e j x) = 0 := by
  ext
  change e i (e j x) = 0
  rw [← mul_apply_eq_comp, he.ortho hij, LinearMap.zero_apply]

private lemma rangeRestrict_ortho_mem_range {e : ι → _root_.Module.End R M}
    (he : CompleteOrthogonalIdempotents e) {i j : ι} (hij : i ≠ j) {y : M}
    (hy : y ∈ LinearMap.range (e j)) : LinearMap.rangeRestrict (e i) y = 0 := by
  ext
  exact apply_ortho_mem_range he hij hy

/-- Full Peirce matrix `R`-linear isomorphism decomposing `Module.End R M` along a finite
`CompleteOrthogonalIdempotents` family `e : ι → Module.End R M` into the indexed product of summand
homomorphism modules `(i : ι) → (j : ι) → (LinearMap.range (e j) →ₗ[R] LinearMap.range (e i))`. -/
def peirceFamilyLinearEquiv {e : ι → _root_.Module.End R M}
    (he : CompleteOrthogonalIdempotents e) :
    _root_.Module.End R M ≃ₗ[R]
      ((i : ι) → (j : ι) → (LinearMap.range (e j) →ₗ[R] LinearMap.range (e i))) where
  toFun u i j := endRangeRestrict (e j) (e i) u
  invFun φ := ∑ i, ∑ j, endRangeLift (e j) (e i) (φ i j)
  map_add' u v := by ext i j x; simp
  map_smul' r u := by ext i j x; simp
  left_inv u := by
    calc
      (∑ i, ∑ j, endRangeLift (e j) (e i) (endRangeRestrict (e j) (e i) u))
        = ∑ i, ∑ j, e i * u * e j := by simp only [endRangeLift_endRangeRestrict]
      _ = ∑ i, (e i * u) * (∑ j, e j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
      _ = ∑ i, e i * u := by simp only [he.complete, mul_one]
      _ = (∑ i, e i) * u := by rw [Finset.sum_mul]
      _ = u := by rw [he.complete, one_mul]
  right_inv φ := by
    funext a b
    ext x
    simp only [coe_endRangeRestrict_apply, LinearMap.sum_apply, map_sum]
    have hinner : ∀ i,
        (∑ j, (e a) (endRangeLift (e j) (e i) (φ i j) x)) =
          (e a) (endRangeLift (e b) (e i) (φ i b) x) := fun i ↦ by
      refine Finset.sum_eq_single b (fun j _ hjb ↦ ?_) (fun hb ↦ absurd (Finset.mem_univ b) hb)
      simp [rangeRestrict_ortho_mem_range he hjb x.2]
    simp_rw [hinner]
    rw [Finset.sum_eq_single a (fun i _ hia ↦ ?_) (fun ha ↦ absurd (Finset.mem_univ a) ha)]
    · simp only [endRangeLift_apply, rangeRestrict_subtype_id (he.idem b)]
      exact apply_eq_self_of_mem_range (he.idem a) (φ a b x).2
    · simp only [endRangeLift_apply]
      exact apply_ortho_mem_range he hia.symm (φ i b (LinearMap.rangeRestrict (e b) x)).2

/-- Forward evaluation of `peirceFamilyLinearEquiv he` extracts the `(i, j)`-th Peirce block
`endRangeRestrict (e j) (e i) u`. -/
@[simp]
theorem peirceFamilyLinearEquiv_apply {e : ι → _root_.Module.End R M}
    (he : CompleteOrthogonalIdempotents e) (u : _root_.Module.End R M) (i j : ι) :
    peirceFamilyLinearEquiv he u i j = endRangeRestrict (e j) (e i) u := (rfl)

/-- Inverse evaluation of `peirceFamilyLinearEquiv he` sums `endRangeLift (e j) (e i) (φ i j)`
over all pairs `(i, j)`. -/
@[simp]
theorem peirceFamilyLinearEquiv_symm_apply {e : ι → _root_.Module.End R M}
    (he : CompleteOrthogonalIdempotents e)
    (φ : (i : ι) → (j : ι) → (LinearMap.range (e j) →ₗ[R] LinearMap.range (e i))) :
    (peirceFamilyLinearEquiv he).symm φ = ∑ i, ∑ j, endRangeLift (e j) (e i) (φ i j) := (rfl)

/-- For a finite `CompleteOrthogonalIdempotents` family `e : ι → Module.End R M`, an endomorphism
`u` commutes with `e i` for every `i : ι` if and only if all off-diagonal corners `e i * u * e j`
(`i ≠ j`) vanish. -/
theorem forall_commute_iff_mul_mul_eq_zero_of_ne {e : ι → _root_.Module.End R M}
    (he : CompleteOrthogonalIdempotents e) (u : _root_.Module.End R M) :
    (∀ i, Commute (e i) u) ↔ ∀ i j, i ≠ j → e i * u * e j = 0 := by
  refine ⟨fun hc i j hij ↦ ?_, fun ho k ↦ ?_⟩
  · rw [(hc i).eq, mul_assoc, he.ortho hij, mul_zero]
  · calc
      e k * u = e k * u * (∑ j, e j) := by rw [he.complete, mul_one]
      _ = ∑ j, e k * u * e j := by rw [Finset.mul_sum]
      _ = e k * u * e k :=
          Finset.sum_eq_single k (fun j _ hjk ↦ ho k j hjk.symm)
            (fun hk ↦ absurd (Finset.mem_univ k) hk)
      _ = ∑ i, e i * u * e k :=
          (Finset.sum_eq_single k (fun i _ hik ↦ ho i k hik)
            (fun hk ↦ absurd (Finset.mem_univ k) hk)).symm
      _ = (∑ i, e i) * u * e k := by simp only [Finset.sum_mul]
      _ = u * e k := by rw [he.complete, one_mul]

/-- Canonical `R`-algebra isomorphism between the joint centralizer subalgebra
`Subalgebra.centralizer R (Set.range e)` of a finite `CompleteOrthogonalIdempotents` family
`e : ι → Module.End R M` and `(i : ι) → Module.End R (LinearMap.range (e i))`. -/
def centralizerFamilyAlgEquiv {e : ι → _root_.Module.End R M}
    (he : CompleteOrthogonalIdempotents e) :
    Subalgebra.centralizer R (Set.range e) ≃ₐ[R]
      ((i : ι) → _root_.Module.End R (LinearMap.range (e i))) where
  toFun v i := endRangeRestrict (e i) (e i) v.1
  invFun ψ := ⟨∑ i, endRangeLift (e i) (e i) (ψ i), by
    have hall : ∀ k, Commute (e k) (∑ i, endRangeLift (e i) (e i) (ψ i)) := by
      refine (forall_commute_iff_mul_mul_eq_zero_of_ne he _).mpr fun a b hab ↦ ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hia : i = a
      · subst hia
        ext x
        simp [mul_apply_eq_comp, rangeRestrict_ortho_apply he hab x]
      · ext x
        simp only [mul_apply_eq_comp, endRangeLift_apply, LinearMap.zero_apply]
        exact apply_ortho_mem_range he (Ne.symm hia) (ψ i (LinearMap.rangeRestrict (e i) (e b x))).2
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨k, rfl⟩
    exact hall k⟩
  left_inv v := Subtype.ext <| by
    have hc : ∀ i, Commute (e i) v.1 := fun i ↦ v.2 (e i) ⟨i, rfl⟩
    have ho := (forall_commute_iff_mul_mul_eq_zero_of_ne he v.1).mp hc
    calc
      (∑ i, endRangeLift (e i) (e i) (endRangeRestrict (e i) (e i) v.1))
        = ∑ i, e i * v.1 * e i := by simp only [endRangeLift_endRangeRestrict]
      _ = ∑ i, ∑ j, e i * v.1 * e j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (Finset.sum_eq_single i (fun j _ hji ↦ ho i j hji.symm)
            (fun hi ↦ absurd (Finset.mem_univ i) hi)).symm
      _ = ∑ i, (e i * v.1) * (∑ j, e j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
      _ = ∑ i, e i * v.1 := by simp only [he.complete, mul_one]
      _ = (∑ i, e i) * v.1 := by rw [Finset.sum_mul]
      _ = v.1 := by rw [he.complete, one_mul]
  right_inv ψ := by
    funext a
    ext x
    simp only [coe_endRangeRestrict_apply, LinearMap.sum_apply, map_sum]
    rw [Finset.sum_eq_single a (fun i _ hia ↦ ?_) (fun ha ↦ absurd (Finset.mem_univ a) ha)]
    · simp only [endRangeLift_apply, rangeRestrict_subtype_id (he.idem a)]
      exact apply_eq_self_of_mem_range (he.idem a) (ψ a x).2
    · simp [rangeRestrict_ortho_mem_range he hia x.2]
  map_mul' v w := by
    funext i
    ext x
    have hw : e i * w.1 = w.1 * e i := w.2 (e i) ⟨i, rfl⟩
    have hwe : e i (w.1 (x : M)) = w.1 (e i (x : M)) := DFunLike.congr_fun hw (x : M)
    have hx : e i (x : M) = (x : M) := apply_eq_self_of_mem_range (he.idem i) x.2
    simp only [Subalgebra.coe_mul, mul_apply_eq_comp, Pi.mul_apply, coe_endRangeRestrict_apply]
    rw [hwe, hx]
  map_add' v w := by funext i; ext x; simp
  commutes' r := by
    funext i
    ext x
    change e i (r • (x : M)) = r • (x : M)
    rw [map_smul, apply_eq_self_of_mem_range (he.idem i) x.2]

/-- Forward evaluation of `centralizerFamilyAlgEquiv he` restricts `v.1` to each diagonal summand
`LinearMap.range (e i)`. -/
@[simp]
theorem centralizerFamilyAlgEquiv_apply {e : ι → _root_.Module.End R M}
    (he : CompleteOrthogonalIdempotents e) (v : Subalgebra.centralizer R (Set.range e)) (i : ι) :
    centralizerFamilyAlgEquiv he v i = endRangeRestrict (e i) (e i) v.1 := (rfl)

/-- Coercion of `(centralizerFamilyAlgEquiv he).symm ψ` to `Module.End R M` sums the diagonal
summand lifts `endRangeLift (e i) (e i) (ψ i)`. -/
@[simp]
theorem coe_centralizerFamilyAlgEquiv_symm_apply {e : ι → _root_.Module.End R M}
    (he : CompleteOrthogonalIdempotents e)
    (ψ : (i : ι) → _root_.Module.End R (LinearMap.range (e i))) :
    ((centralizerFamilyAlgEquiv he).symm ψ : _root_.Module.End R M) =
      ∑ i, endRangeLift (e i) (e i) (ψ i) := (rfl)

end Family

/-! ### 4. Concrete integral endomorphism corner and off-diagonal examples -/

section Examples

/-- First-coordinate projection `(x, y) ↦ (x, 0)` on `ℤ × ℤ` as a `ℤ`-linear endomorphism. -/
def intFstIdempotent : _root_.Module.End ℤ (ℤ × ℤ) :=
  LinearMap.inl ℤ ℤ ℤ ∘ₗ LinearMap.fst ℤ ℤ ℤ

/-- Definitional expansion of `PaperLib.Module.End.intFstIdempotent`. -/
theorem intFstIdempotent_def :
    intFstIdempotent = LinearMap.inl ℤ ℤ ℤ ∘ₗ LinearMap.fst ℤ ℤ ℤ := (rfl)

/-- Pointwise evaluation of `intFstIdempotent` sends `(x, y)` to `(x, 0)`. -/
@[simp]
theorem intFstIdempotent_apply (p : ℤ × ℤ) :
    intFstIdempotent p = (p.1, 0) := (rfl)

/-- Diagonal scaling endomorphism `(x, y) ↦ (2x, 3y)` on `ℤ × ℤ`. -/
def intDiagEndo : _root_.Module.End ℤ (ℤ × ℤ) :=
  LinearMap.prodMap ((2 : ℤ) • LinearMap.id) ((3 : ℤ) • LinearMap.id)

/-- Definitional expansion of `PaperLib.Module.End.intDiagEndo`. -/
theorem intDiagEndo_def :
    intDiagEndo = LinearMap.prodMap ((2 : ℤ) • LinearMap.id) ((3 : ℤ) • LinearMap.id) := (rfl)

/-- Pointwise evaluation of `intDiagEndo` sends `(x, y)` to `(2 * x, 3 * y)`. -/
@[simp]
theorem intDiagEndo_apply (p : ℤ × ℤ) :
    intDiagEndo p = (2 * p.1, 3 * p.2) := by
  simp [intDiagEndo]

/-- Upper-triangular shear endomorphism `(x, y) ↦ (x + y, y)` on `ℤ × ℤ`. -/
def intUpperTriEndo : _root_.Module.End ℤ (ℤ × ℤ) :=
  (LinearMap.fst ℤ ℤ ℤ + LinearMap.snd ℤ ℤ ℤ).prod (LinearMap.snd ℤ ℤ ℤ)

/-- Definitional expansion of `PaperLib.Module.End.intUpperTriEndo`. -/
theorem intUpperTriEndo_def :
    intUpperTriEndo =
      (LinearMap.fst ℤ ℤ ℤ + LinearMap.snd ℤ ℤ ℤ).prod (LinearMap.snd ℤ ℤ ℤ) :=
  (rfl)

/-- Pointwise evaluation of `intUpperTriEndo` sends `(x, y)` to `(x + y, y)`. -/
@[simp]
theorem intUpperTriEndo_apply (p : ℤ × ℤ) :
    intUpperTriEndo p = (p.1 + p.2, p.2) := (rfl)

/-- Lower-triangular shear endomorphism `(x, y) ↦ (x, x + y)` on `ℤ × ℤ`. -/
def intLowerTriEndo : _root_.Module.End ℤ (ℤ × ℤ) :=
  (LinearMap.fst ℤ ℤ ℤ).prod (LinearMap.fst ℤ ℤ ℤ + LinearMap.snd ℤ ℤ ℤ)

/-- Definitional expansion of `PaperLib.Module.End.intLowerTriEndo`. -/
theorem intLowerTriEndo_def :
    intLowerTriEndo =
      (LinearMap.fst ℤ ℤ ℤ).prod (LinearMap.fst ℤ ℤ ℤ + LinearMap.snd ℤ ℤ ℤ) :=
  (rfl)

/-- Pointwise evaluation of `intLowerTriEndo` sends `(x, y)` to `(x, x + y)`. -/
@[simp]
theorem intLowerTriEndo_apply (p : ℤ × ℤ) :
    intLowerTriEndo p = (p.1, p.1 + p.2) := (rfl)

/-- `PaperLib.Module.End.intFstIdempotent` is an idempotent endomorphism of `ℤ × ℤ`. -/
theorem isIdempotentElem_intFstIdempotent : IsIdempotentElem intFstIdempotent := by
  ext <;> simp

/-- `PaperLib.Module.End.intFstIdempotent` is nonzero. -/
theorem intFstIdempotent_ne_zero : intFstIdempotent ≠ 0 := by
  intro h
  have h1 := congrArg Prod.fst (DFunLike.congr_fun h (1, 0))
  simp at h1

/-- `PaperLib.Module.End.intFstIdempotent` is distinct from the identity endomorphism `1`. -/
theorem intFstIdempotent_ne_one : intFstIdempotent ≠ 1 := by
  intro h
  have h1 := congrArg Prod.snd (DFunLike.congr_fun h (0, 1))
  simp at h1

/-- The diagonal operator `intDiagEndo` commutes with `intFstIdempotent`. -/
theorem commute_intFstIdempotent_intDiagEndo : Commute intFstIdempotent intDiagEndo := by
  ext <;> simp

/-- The upper-triangular shear `intUpperTriEndo` preserves `LinearMap.range intFstIdempotent`
without commuting with `intFstIdempotent`. -/
theorem range_intFstIdempotent_mem_invtSubmodule_intUpperTriEndo_and_not_commute :
    LinearMap.range intFstIdempotent ∈ intUpperTriEndo.invtSubmodule ∧
      ¬ Commute intFstIdempotent intUpperTriEndo := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨⟨x, y⟩, rfl⟩
    exact ⟨(x, 0), by simp⟩
  · intro hc
    have h1 := congrArg Prod.fst (DFunLike.congr_fun hc.eq (0, 1))
    simp [mul_apply_eq_comp] at h1

/-- For `intUpperTriEndo`, the lower-left off-diagonal corner vanishes. -/
theorem one_sub_intFstIdempotent_mul_intUpperTriEndo_mul_eq_zero :
    (1 - intFstIdempotent) * intUpperTriEndo * intFstIdempotent = 0 := by
  ext <;> simp

/-- For `intUpperTriEndo`, the upper-right off-diagonal corner is nonzero. -/
theorem intFstIdempotent_mul_intUpperTriEndo_mul_one_sub_ne_zero :
    intFstIdempotent * intUpperTriEndo * (1 - intFstIdempotent) ≠ 0 := by
  intro h
  have h1 := congrArg Prod.fst (DFunLike.congr_fun h (0, 1))
  simp [mul_apply_eq_comp] at h1

/-- The lower-triangular shear `intLowerTriEndo` does not leave `LinearMap.range intFstIdempotent`
invariant. -/
theorem range_intFstIdempotent_notMem_invtSubmodule_intLowerTriEndo :
    LinearMap.range intFstIdempotent ∉ intLowerTriEndo.invtSubmodule := by
  intro hinv
  have hmem : intLowerTriEndo (intFstIdempotent (1, 0)) ∈ LinearMap.range intFstIdempotent :=
    hinv (LinearMap.mem_range_self intFstIdempotent (1, 0))
  rcases hmem with ⟨⟨a, b⟩, hab⟩
  have h2 := congrArg Prod.snd hab
  simp at h2

end Examples

end PaperLib.Module.End
