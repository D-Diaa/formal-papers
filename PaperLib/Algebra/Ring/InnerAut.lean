/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Ring.Action.ConjAct
public import Mathlib.Algebra.Ring.Action.End
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.ZMod.Defs

/-!
# Inner Ring Automorphisms and Square-Zero Unipotent Units

This module develops square-zero unipotent units in unital rings together with the conjugation
homomorphism, normal inner automorphism subgroup, and innerness predicate for semiring
automorphisms, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Square-zero unipotent units (`Units.ofSqZero`)**: for any element `u` of a ring `R` satisfying
   `u ^ 2 = 0`, constructs the unit `1 + u` with explicit inverse `1 - u`, together with its
   evaluation, zero, negation, orthogonal multiplication, injectivity, and ring-homomorphism
   functoriality API.
2. **Inner ring automorphisms (`RingAut.conj`, `RingAut.innerSubgroup`)**: defines the conjugation
   homomorphism `RingAut.conj : Rˣ →* RingAut R` via `ConjAct.unitsMulSemiringAction` and
   `MulSemiringAction.toRingAut`, identifies its kernel with the units lying in
   `Subsemiring.center R`, proves equivariance under `Units.map`, establishes normality of
   `RingAut.innerSubgroup R := (RingAut.conj (R := R)).range` in `RingAut R`, expands conjugation
   by `Units.ofSqZero`, and proves triviality over commutative semirings.
3. **Innerness predicate (`RingEquiv.IsInnerAut`) and nontrivial witnesses**: develops the subgroup
   closure, conjugation invariance, and ring-isomorphism transport API for `RingEquiv.IsInnerAut`,
   characterizes innerness on commutative semirings as equality with `RingEquiv.refl`, and exhibits
   both a non-identity inner automorphism of `Matrix (Fin 2) (Fin 2) (ZMod 2)` induced by
   `Units.ofSqZero (Matrix.single 1 0 1)` and a non-inner automorphism `RingEquiv.prodComm` of
   `ℤ × ℤ`.

## Main definitions

* `Units.ofSqZero`: unipotent unit `1 + u` associated to a square-zero element `u` of a ring `R`,
  with explicit inverse `1 - u`.
* `RingAut.conj`: conjugation group homomorphism `Rˣ →* RingAut R` induced by `ConjAct Rˣ`.
* `RingAut.innerSubgroup`: normal subgroup `(RingAut.conj (R := R)).range` of inner ring
  automorphisms of `R`.
* `RingEquiv.IsInnerAut`: predicate asserting that a ring automorphism `φ : R ≃+* R` lies in
  `RingAut.innerSubgroup R`.

## Main results

* `Units.val_ofSqZero`, `Units.val_inv_ofSqZero`, `Units.ofSqZero_zero`, `Units.ofSqZero_neg`,
  `Units.ofSqZero_mul_ofSqZero`, `Units.ofSqZero_eq_ofSqZero_iff`, `Units.ofSqZero_eq_one_iff`,
  `Units.map_ofSqZero`: algebraic API for square-zero unipotent units.
* `RingAut.conj_apply`, `RingAut.conj_symm_apply`, `RingAut.conj_one`, `RingAut.conj_mul`,
  `RingAut.conj_inv`, `RingAut.conj_eq_one_iff`, `RingAut.mem_ker_conj_iff`,
  `RingAut.conj_unitsMap`, `RingAut.conj_unitsMap_ringEquiv`, `RingAut.conj_ofSqZero_apply`,
  `RingAut.conj_ofSqZero_symm_apply`, `RingAut.conj_eq_one`: conjugation homomorphism properties,
  centralizer kernel, functoriality, and commutative triviality.
* `RingAut.mem_innerSubgroup_iff`, `RingAut.conj_mem_innerSubgroup`,
  `RingAut.instNormalInnerSubgroup`, `RingAut.innerSubgroup_eq_bot`: normal subgroup structure of
  `RingAut.innerSubgroup`.
* `RingEquiv.isInnerAut_iff`, `RingEquiv.isInner_conj`, `RingEquiv.isInnerAut_refl`,
  `RingEquiv.IsInnerAut.symm`, `RingEquiv.IsInnerAut.trans`, `RingEquiv.isInnerAut_one`,
  `RingEquiv.IsInnerAut.mul`, `RingEquiv.IsInnerAut.inv`, `RingEquiv.IsInnerAut.conj_by`,
  `RingEquiv.IsInnerAut.congr`, `RingEquiv.isInner_congr_iff`, `RingEquiv.isInner_iff_eq_refl`:
  subgroup closure, conjugation invariance, isomorphism transport, and commutative characterization
  of `RingEquiv.IsInnerAut`.
* `RingEquiv.exists_isInner_ne_refl_matrix_zmod_two`,
  `RingAut.innerSubgroup_matrix_zmod_two_ne_bot`, `RingEquiv.not_isInner_prodComm_int`,
  `RingEquiv.exists_not_isInner_prod_int`: nontrivial inner and non-inner automorphism witnesses.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, Graduate Texts in Mathematics, Springer,
  2001, doi:10.1007/978-1-4419-8616-0.
* I. Herstein, *Noncommutative Rings*, Carus Mathematical Monographs, American Mathematical Society,
  1994, doi:10.5948/upo9781614440154, ISBN 978-0-88385-015-2.
* N. Bourbaki, *Algebra. I. Chapters 1–3*, Elements of Mathematics, Springer-Verlag, Berlin, 1998,
  ISBN 3-540-64243-9.
* S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics, Springer, 2002,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

inner automorphism, conjugation, unipotent unit, square-zero element, matrix ring
-/

public section

/-! ### Square-zero unipotent units -/

namespace Units

variable {R : Type*} [Ring R]

/-- The unipotent unit `1 + u` associated to a square-zero element `u` of a ring `R`,
with explicit two-sided inverse `1 - u`. -/
@[expose]
def ofSqZero (u : R) (hu : u ^ 2 = 0) : Rˣ where
  val := 1 + u
  inv := 1 - u
  val_inv := by simp [mul_sub, add_mul, ← sq, hu]
  inv_val := by simp [sub_mul, mul_add, ← sq, hu]

/-- Definitional expansion of `Units.ofSqZero` into its value `1 + u` and inverse `1 - u`. -/
theorem ofSqZero_def (u : R) (hu : u ^ 2 = 0) :
    (ofSqZero u hu : R) = 1 + u ∧ (↑(ofSqZero u hu)⁻¹ : R) = 1 - u := ⟨rfl, rfl⟩

/-- Underlying ring element of `Units.ofSqZero u hu` is `1 + u`. -/
@[simp, grind =]
theorem val_ofSqZero (u : R) (hu : u ^ 2 = 0) : (ofSqZero u hu : R) = 1 + u := rfl

/-- Underlying ring element of the inverse `(Units.ofSqZero u hu)⁻¹` is `1 - u`. -/
@[simp, grind =]
theorem val_inv_ofSqZero (u : R) (hu : u ^ 2 = 0) : (↑(ofSqZero u hu)⁻¹ : R) = 1 - u := rfl

/-- The square-zero unit attached to `0` is `1`. -/
@[simp]
theorem ofSqZero_zero : ofSqZero (0 : R) (by simp) = 1 := by ext; simp

/-- Negating a square-zero element inverts the corresponding unipotent unit. -/
theorem ofSqZero_neg (u : R) (hu : u ^ 2 = 0) :
    ofSqZero (-u) (by rw [neg_sq]; exact hu) = (ofSqZero u hu)⁻¹ := by
  ext; simp [sub_eq_add_neg]

/-- Orthogonal square-zero elements (`u * v = 0` and `v * u = 0`) multiply additively under
`Units.ofSqZero`. -/
theorem ofSqZero_mul_ofSqZero {u v : R} (hu : u ^ 2 = 0) (hv : v ^ 2 = 0)
    (huv : u * v = 0) (hvu : v * u = 0) :
    ofSqZero u hu * ofSqZero v hv =
      ofSqZero (u + v) (by
        rw [sq, add_mul, mul_add, mul_add, ← sq, ← sq, hu, hv, huv, hvu]; simp) := by
  ext; simp [add_mul, mul_add, huv, add_assoc]

/-- Two square-zero units `1 + u` and `1 + v` are equal if and only if `u = v`. -/
theorem ofSqZero_eq_ofSqZero_iff {u v : R} (hu : u ^ 2 = 0) (hv : v ^ 2 = 0) :
    ofSqZero u hu = ofSqZero v hv ↔ u = v := by simp [Units.ext_iff]

/-- A square-zero unit `1 + u` equals `1` if and only if `u = 0`. -/
theorem ofSqZero_eq_one_iff {u : R} (hu : u ^ 2 = 0) :
    ofSqZero u hu = 1 ↔ u = 0 := by simp [Units.ext_iff]

/-- Ring homomorphisms commute with the construction of square-zero unipotent units. -/
theorem map_ofSqZero {S : Type*} [Ring S] (f : R →+* S) {u : R} (hu : u ^ 2 = 0) :
    Units.map f.toMonoidHom (ofSqZero u hu) =
      ofSqZero (f u) (by rw [← map_pow, hu, map_zero]) := by
  ext; simp

end Units

/-! ### Inner ring automorphisms via `ConjAct Rˣ` -/

namespace RingAut

section Semiring

variable {R : Type*} [Semiring R]

/-- The group homomorphism sending a unit `u : Rˣ` of a semiring `R` to the inner ring
automorphism `x ↦ u * x * u⁻¹`, built from `ConjAct.unitsMulSemiringAction` and
`MulSemiringAction.toRingAut`. -/
@[expose]
def conj : Rˣ →* RingAut R :=
  (MulSemiringAction.toRingAut (ConjAct Rˣ) R).comp ConjAct.toConjAct.toMonoidHom

/-- Definitional expansion of `RingAut.conj`. -/
theorem conj_def :
    conj (R := R) =
      (MulSemiringAction.toRingAut (ConjAct Rˣ) R).comp ConjAct.toConjAct.toMonoidHom := rfl

/-- Applying `RingAut.conj u` to `x` yields `u * x * u⁻¹`. -/
@[simp, grind =]
theorem conj_apply (u : Rˣ) (x : R) : conj u x = (u : R) * x * ↑u⁻¹ := rfl

/-- Applying the inverse `(RingAut.conj u).symm` to `x` yields `u⁻¹ * x * u`. -/
@[simp, grind =]
theorem conj_symm_apply (u : Rˣ) (x : R) : (conj u).symm x = (↑u⁻¹ : R) * x * u := by
  rw [← RingAut.inv_apply, ← map_inv, conj_apply, inv_inv]

/-- Conjugation by `1 : Rˣ` is the identity automorphism. -/
theorem conj_one : conj (1 : Rˣ) = 1 := map_one _

/-- Conjugation sends unit products to compositions of automorphisms. -/
theorem conj_mul (u v : Rˣ) : conj (u * v) = conj u * conj v := map_mul _ u v

/-- Conjugation sends unit inverses to inverse automorphisms. -/
theorem conj_inv (u : Rˣ) : conj u⁻¹ = (conj u)⁻¹ := map_inv _ u

/-- Conjugation by a unit `u : Rˣ` is the identity automorphism if and only if `u` lies in
`Subsemiring.center R`. -/
theorem conj_eq_one_iff (u : Rˣ) : conj u = 1 ↔ (u : R) ∈ Subsemiring.center R := by
  rw [Subsemiring.mem_center_iff, RingEquiv.ext_iff]
  constructor
  · intro h x
    have hx : (u : R) * x * ↑u⁻¹ = x := h x
    calc
      x * (u : R) = ((u : R) * x * ↑u⁻¹) * (u : R) := by rw [hx]
      _ = (u : R) * x := by simp [mul_assoc]
  · intro h x
    calc
      conj u x = (u : R) * x * ↑u⁻¹ := rfl
      _ = (x * (u : R)) * ↑u⁻¹ := by rw [h x]
      _ = x := by simp [mul_assoc]

/-- The kernel of `RingAut.conj` consists precisely of the central units of `R`. -/
theorem mem_ker_conj_iff (u : Rˣ) :
    u ∈ MonoidHom.ker (conj (R := R)) ↔ (u : R) ∈ Subsemiring.center R := by
  rw [MonoidHom.mem_ker, conj_eq_one_iff]

/-- Transporting conjugation along any ring isomorphism `e : R ≃+* S` agrees with conjugating by
the image unit `Units.map e.toMonoidHom u`. -/
theorem conj_unitsMap_ringEquiv {S : Type*} [Semiring S] (e : R ≃+* S) (u : Rˣ) :
    conj (Units.map e.toMonoidHom u) = (e.symm.trans (conj u)).trans e := by
  ext y; simp [RingEquiv.trans_apply]

/-- Conjugating an inner automorphism `RingAut.conj u` by any `φ : RingAut R` produces the inner
automorphism associated to `Units.map φ.toMonoidHom u`. -/
theorem conj_unitsMap (φ : RingAut R) (u : Rˣ) :
    conj (Units.map φ.toMonoidHom u) = φ * conj u * φ⁻¹ := by
  ext x; simp

variable (R) in
/-- The subgroup of inner ring automorphisms of a semiring `R`, defined as the range of
`RingAut.conj`. -/
@[expose]
def innerSubgroup : Subgroup (RingAut R) := (conj (R := R)).range

variable (R) in
/-- Definitional expansion of `RingAut.innerSubgroup`. -/
theorem innerSubgroup_def : innerSubgroup R = (conj (R := R)).range := rfl

/-- Membership characterization of `RingAut.innerSubgroup R`. -/
@[simp, grind =]
theorem mem_innerSubgroup_iff {φ : RingAut R} :
    φ ∈ innerSubgroup R ↔ ∃ u : Rˣ, conj u = φ := Iff.rfl

/-- Every conjugation automorphism `RingAut.conj u` lies in `RingAut.innerSubgroup R`. -/
theorem conj_mem_innerSubgroup (u : Rˣ) : conj u ∈ innerSubgroup R := ⟨u, rfl⟩

/-- The subgroup of inner automorphisms is normal in `RingAut R`. -/
instance instNormalInnerSubgroup : (innerSubgroup R).Normal where
  conj_mem := by
    rintro _ ⟨u, rfl⟩ φ
    exact ⟨Units.map φ.toMonoidHom u, conj_unitsMap φ u⟩

end Semiring

section Ring

variable {R : Type*} [Ring R]

/-- Explicit expansion of conjugation by a square-zero unipotent unit `1 + u`. -/
theorem conj_ofSqZero_apply {u : R} (hu : u ^ 2 = 0) (x : R) :
    conj (Units.ofSqZero u hu) x = x + u * x - x * u - u * x * u := by
  simp only [conj_apply, Units.val_ofSqZero, Units.val_inv_ofSqZero, add_mul, mul_sub, one_mul,
    mul_one, sub_add_eq_sub_sub]

/-- Explicit expansion of the inverse conjugation by a square-zero unipotent unit `1 + u`. -/
theorem conj_ofSqZero_symm_apply {u : R} (hu : u ^ 2 = 0) (x : R) :
    (conj (Units.ofSqZero u hu)).symm x = x - u * x + x * u - u * x * u := by
  simp only [conj_symm_apply, Units.val_ofSqZero, Units.val_inv_ofSqZero, sub_mul, mul_add, one_mul,
    mul_one, add_sub_assoc]

end Ring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Every inner automorphism of a commutative semiring is the identity. -/
theorem conj_eq_one (u : Rˣ) : conj u = 1 :=
  (conj_eq_one_iff u).2 (Subsemiring.mem_center_iff.2 fun x ↦ mul_comm x (u : R))

/-- Over a commutative semiring, the subgroup of inner automorphisms is trivial. -/
theorem innerSubgroup_eq_bot : innerSubgroup R = ⊥ := by
  ext φ; simp [conj_eq_one, eq_comm]

end CommSemiring

end RingAut

/-! ### Innerness predicate on ring automorphisms -/

namespace RingEquiv

section Semiring

variable {R : Type*} [Semiring R]

/-- Predicate asserting that a ring automorphism `φ : R ≃+* R` is inner, i.e. lies in
`RingAut.innerSubgroup R`. -/
@[expose]
def IsInnerAut (φ : R ≃+* R) : Prop := φ ∈ RingAut.innerSubgroup R

/-- Definitional expansion of `RingEquiv.IsInnerAut`. -/
theorem isInnerAut_def (φ : R ≃+* R) : φ.IsInnerAut = (φ ∈ RingAut.innerSubgroup R) := rfl

/-- A ring automorphism `φ` is inner if and only if `φ = RingAut.conj u` for some unit `u : Rˣ`. -/
@[simp, grind =]
theorem isInnerAut_iff (φ : R ≃+* R) : φ.IsInnerAut ↔ ∃ u : Rˣ, φ = RingAut.conj u := by
  simp [IsInnerAut, eq_comm]

/-- Every conjugation automorphism `RingAut.conj u` is inner. -/
theorem isInner_conj (u : Rˣ) : (RingAut.conj u).IsInnerAut := RingAut.conj_mem_innerSubgroup u

/-- The identity ring equivalence is inner. -/
theorem isInnerAut_refl : (RingEquiv.refl R).IsInnerAut := (RingAut.innerSubgroup R).one_mem

/-- The inverse of an inner ring automorphism is inner. -/
theorem IsInnerAut.symm {φ : R ≃+* R} (hφ : φ.IsInnerAut) : φ.symm.IsInnerAut :=
  (RingAut.innerSubgroup R).inv_mem hφ

/-- The composition of two inner ring automorphisms is inner. -/
theorem IsInnerAut.trans {φ ψ : R ≃+* R} (hφ : φ.IsInnerAut) (hψ : ψ.IsInnerAut) :
    (φ.trans ψ).IsInnerAut :=
  (RingAut.innerSubgroup R).mul_mem hψ hφ

/-- The identity element of `RingAut R` is inner. -/
theorem isInnerAut_one : (1 : RingAut R).IsInnerAut := (RingAut.innerSubgroup R).one_mem

/-- The product of two inner elements of `RingAut R` is inner. -/
theorem IsInnerAut.mul {φ ψ : RingAut R} (hφ : φ.IsInnerAut) (hψ : ψ.IsInnerAut) :
    (φ * ψ).IsInnerAut :=
  (RingAut.innerSubgroup R).mul_mem hφ hψ

/-- The group inverse of an inner element of `RingAut R` is inner. -/
theorem IsInnerAut.inv {φ : RingAut R} (hφ : φ.IsInnerAut) : φ⁻¹.IsInnerAut :=
  (RingAut.innerSubgroup R).inv_mem hφ

/-- Innerness is invariant under conjugation inside `RingAut R`. -/
theorem IsInnerAut.conj_by {φ : RingAut R} (hφ : φ.IsInnerAut) (ψ : RingAut R) :
    (ψ * φ * ψ⁻¹).IsInnerAut := RingAut.instNormalInnerSubgroup.conj_mem φ hφ ψ

/-- Transport of innerness along any ring isomorphism `e : R ≃+* S`. -/
theorem IsInnerAut.congr {S : Type*} [Semiring S] {φ : R ≃+* R} (hφ : φ.IsInnerAut) (e : R ≃+* S) :
    ((e.symm.trans φ).trans e).IsInnerAut := by
  rcases (isInnerAut_iff φ).1 hφ with ⟨u, rfl⟩
  rw [← RingAut.conj_unitsMap_ringEquiv]
  exact isInner_conj _

/-- Conjugating a ring automorphism by a ring isomorphism `e : R ≃+* S` preserves innerness. -/
theorem isInner_congr_iff {S : Type*} [Semiring S] (e : R ≃+* S) (φ : R ≃+* R) :
    ((e.symm.trans φ).trans e).IsInnerAut ↔ φ.IsInnerAut := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.congr e⟩
  have h' := h.congr e.symm
  have heq : ((e.symm.symm.trans ((e.symm.trans φ).trans e)).trans e.symm) = φ := by ext x; simp
  rwa [heq] at h'

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- On a commutative semiring, an automorphism is inner if and only if it is the identity. -/
theorem isInner_iff_eq_refl (φ : R ≃+* R) : φ.IsInnerAut ↔ φ = RingEquiv.refl R := by
  simp [RingAut.conj_eq_one, RingAut.one_eq_refl]

end CommSemiring

/-! ### Non-vacuity and non-tautology witnesses -/

/-- **Positive witness**: in `Matrix (Fin 2) (Fin 2) (ZMod 2)`, the square-zero matrix
`u = Matrix.single 1 0 1` yields a unipotent unit `Units.ofSqZero u` whose inner automorphism is
non-identity and sends `Matrix.single 0 0 1` to `Matrix.single 0 0 1 + Matrix.single 1 0 1`. -/
theorem exists_isInner_ne_refl_matrix_zmod_two :
    ∃ φ : Matrix (Fin 2) (Fin 2) (ZMod 2) ≃+* Matrix (Fin 2) (Fin 2) (ZMod 2),
      φ.IsInnerAut ∧ φ ≠ RingEquiv.refl _ ∧
        φ (Matrix.single 0 0 1) = Matrix.single 0 0 1 + Matrix.single 1 0 1 := by
  let u : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 1 0 1
  have hu : u ^ 2 = 0 := by rw [sq]; simp [u]
  let φ : RingAut (Matrix (Fin 2) (Fin 2) (ZMod 2)) := RingAut.conj (Units.ofSqZero u hu)
  have hφ_apply : φ (Matrix.single 0 0 1) = Matrix.single 0 0 1 + Matrix.single 1 0 1 := by
    rw [RingAut.conj_ofSqZero_apply]; simp [u]
  have hne : φ ≠ RingEquiv.refl _ := by
    intro h
    have hval : (1 : ZMod 2) = 0 := by
      simpa [hφ_apply] using congrArg (fun f ↦ f (Matrix.single 0 0 1) 1 0) h
    exact absurd hval (by decide)
  exact ⟨φ, isInner_conj _, hne, hφ_apply⟩

/-- **Negative witness**: swapping coordinates on the nontrivial commutative ring `ℤ × ℤ` is not
an inner ring automorphism. -/
theorem not_isInner_prodComm_int : ¬ (RingEquiv.prodComm (R := ℤ) (S := ℤ)).IsInnerAut := by
  rw [isInner_iff_eq_refl]
  intro h
  have h0 := congrArg (fun f ↦ (f (1, 0)).1) h
  simp at h0

/-- Existence of a non-inner ring automorphism on the nontrivial ring `ℤ × ℤ`. -/
theorem exists_not_isInner_prod_int : ∃ φ : (ℤ × ℤ) ≃+* (ℤ × ℤ), ¬ φ.IsInnerAut :=
  ⟨RingEquiv.prodComm, not_isInner_prodComm_int⟩

end RingEquiv

/-- Non-triviality witness: `RingAut.innerSubgroup` is nontrivial on
`Matrix (Fin 2) (Fin 2) (ZMod 2)`. -/
theorem RingAut.innerSubgroup_matrix_zmod_two_ne_bot :
    RingAut.innerSubgroup (Matrix (Fin 2) (Fin 2) (ZMod 2)) ≠ ⊥ := by
  rcases RingEquiv.exists_isInner_ne_refl_matrix_zmod_two with ⟨φ, hφ, hne, _⟩
  intro hbot
  have hmem : φ ∈ (⊥ : Subgroup (RingAut (Matrix (Fin 2) (Fin 2) (ZMod 2)))) := hbot ▸ hφ
  exact hne (Subgroup.mem_bot.1 hmem)
