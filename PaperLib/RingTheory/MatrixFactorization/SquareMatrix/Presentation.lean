module

public import PaperLib.RingTheory.MatrixFactorization.SquareMatrix.Basic
public import TauCeti.CommutativeAlgebra.MatrixFactorization.Cokernel.Basic
public import TauCeti.RingTheory.FittingIdeal.Basic

import PaperLib.RingTheory.MatrixFactorization.Basic
import TauCeti.RingTheory.FittingIdeal.Determinant

/-!
# Finite-Free Matrix Factorizations from Square Matrices, Fitting Ideals, and Contractibility

This module constructs finite-free matrix factorizations `ofMatrix h : MatrixFactorization S w`
on `FGModuleCat.of S (ι → S)` from square-matrix factorizations `Matrix.IsFactorization w A B`,
together with intertwining morphisms and isomorphisms (`ofMatrixHom`, `ofMatrixIso`,
`ofMatrixConjIso`), parity-shift symmetry (`parityShiftOfMatrixIso`), universal Cramer--adjugate
factorizations and zeroth Fitting ideal formulas (`adjugateFactorization`,
`fittingIdeal_cokernelFunctor_ofMatrix_zero`,
`fittingIdeal_cokernelFunctor_adjugateFactorization_zero`), unit-determinant contractibility
(`ofMatrixIsoDiskOfIsUnitDetLeft`, `id_ofMatrix_mem_nullHomotopic_of_isUnit_det_or`,
`isZero_quotientFunctor_obj_ofMatrix_of_isUnit_det_or`), rank-one triviality for irreducible
potentials (`id_rankOne_mem_nullHomotopic_of_irreducible`,
`isZero_quotientFunctor_obj_rankOne_of_irreducible`), and the non-contractible rank-two quadric
cone factorization (`quadricFactorization`).

## Main declarations

* `TauCeti.MatrixFactorization.ofMatrix`, `TauCeti.MatrixFactorization.ofMatrixHom`,
  `TauCeti.MatrixFactorization.ofMatrixIso`, `TauCeti.MatrixFactorization.ofMatrixConjIso`,
  `TauCeti.MatrixFactorization.parityShiftOfMatrixIso`.
* `TauCeti.MatrixFactorization.adjugateFactorization`,
  `TauCeti.MatrixFactorization.fittingIdeal_cokernelFunctor_ofMatrix_zero`,
  `TauCeti.MatrixFactorization.fittingIdeal_cokernelFunctor_adjugateFactorization_zero`.
* `TauCeti.MatrixFactorization.ofMatrixIsoDiskOfIsUnitDetLeft`,
  `TauCeti.MatrixFactorization.id_ofMatrix_mem_nullHomotopic_of_isUnit_det_left`,
  `TauCeti.MatrixFactorization.id_ofMatrix_mem_nullHomotopic_of_isUnit_det_right`,
  `TauCeti.MatrixFactorization.id_ofMatrix_mem_nullHomotopic_of_isUnit_det_or`,
  `TauCeti.MatrixFactorization.isZero_quotientFunctor_obj_ofMatrix_of_isUnit_det_left`,
  `TauCeti.MatrixFactorization.isZero_quotientFunctor_obj_ofMatrix_of_isUnit_det_right`,
  `TauCeti.MatrixFactorization.isZero_quotientFunctor_obj_ofMatrix_of_isUnit_det_or`.
* `TauCeti.MatrixFactorization.id_rankOne_mem_nullHomotopic_of_irreducible`,
  `TauCeti.MatrixFactorization.isZero_quotientFunctor_obj_rankOne_of_irreducible`,
  `TauCeti.MatrixFactorization.quadricFactorization`,
  `TauCeti.MatrixFactorization.not_id_quadricFactorization_mem_nullHomotopic`,
  `TauCeti.MatrixFactorization.not_isZero_quotientFunctor_obj_quadricFactorization`.
-/

public section

universe u

/-! ### Associated finite-free matrix factorizations, morphisms, Fitting ideals, and homotopies -/

namespace TauCeti.MatrixFactorization

open CategoryTheory CategoryTheory.Limits
open scoped Matrix

section OfMatrix

variable {S : Type u} [CommRing S] {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- Associated finite-free matrix factorization `F(A, B) : MatrixFactorization S w` on
`FGModuleCat.of S (ι → S)` with differentials `A.mulVecLin` and `B.mulVecLin`. -/
@[expose] def ofMatrix {w : S} {A B : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) : MatrixFactorization S w :=
  ofCurvedDuplex
    { X₀ := FGModuleCat.of S (ι → S)
      X₁ := FGModuleCat.of S (ι → S)
      d₀ := FGModuleCat.ofHom A.mulVecLin
      d₁ := FGModuleCat.ofHom B.mulVecLin
      d₀_comp_d₁ := ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
        simpa using h.mulVec_mulVec_symm x
      d₁_comp_d₀ := ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.ext fun y ↦ by
        simpa using h.mulVec_mulVec y }
    inferInstance inferInstance

/-- Definitional characterization of the components and differentials of `ofMatrix h`. -/
theorem ofMatrix_def {w : S} {A B : Matrix ι ι S} (h : Matrix.IsFactorization w A B) :
    (ofMatrix h).obj.X₀ = FGModuleCat.of S (ι → S) ∧
      (ofMatrix h).obj.X₁ = FGModuleCat.of S (ι → S) ∧
      (ofMatrix h).obj.d₀ = FGModuleCat.ofHom A.mulVecLin ∧
      (ofMatrix h).obj.d₁ = FGModuleCat.ofHom B.mulVecLin := ⟨rfl, rfl, rfl, rfl⟩

/-- Even component of `ofMatrix h`. -/
@[simp, grind =] theorem ofMatrix_X₀ {w : S} {A B : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) : (ofMatrix h).obj.X₀ = FGModuleCat.of S (ι → S) := rfl

/-- Odd component of `ofMatrix h`. -/
@[simp, grind =] theorem ofMatrix_X₁ {w : S} {A B : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) : (ofMatrix h).obj.X₁ = FGModuleCat.of S (ι → S) := rfl

/-- Even differential `d₀` of `ofMatrix h`. -/
@[simp, grind =] theorem ofMatrix_d₀ {w : S} {A B : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) : (ofMatrix h).obj.d₀ = FGModuleCat.ofHom A.mulVecLin := rfl

/-- Odd differential `d₁` of `ofMatrix h`. -/
@[simp, grind =] theorem ofMatrix_d₁ {w : S} {A B : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) : (ofMatrix h).obj.d₁ = FGModuleCat.ofHom B.mulVecLin := rfl

/-- Morphism `(L_P, L_Q) : ofMatrix h ⟶ ofMatrix h'` in `MatrixFactorization S w` induced by
intertwining matrices `P Q : Matrix ι ι S` satisfying `Q * A = A' * P` and `P * B = B' * Q`. -/
def ofMatrixHom {w : S} {A B A' B' : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) (h' : Matrix.IsFactorization w A' B')
    (P Q : Matrix ι ι S) (h₀ : Q * A = A' * P) (h₁ : P * B = B' * Q) :
    ofMatrix h ⟶ ofMatrix h' :=
  ObjectProperty.homMk <| CurvedDuplex.homMk
    (FGModuleCat.ofHom P.mulVecLin) (FGModuleCat.ofHom Q.mulVecLin)
    (ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.ext fun x : ι → S ↦ by
      change A' *ᵥ (P *ᵥ x) = Q *ᵥ (A *ᵥ x)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h₀])
    (ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.ext fun y : ι → S ↦ by
      change B' *ᵥ (Q *ᵥ y) = P *ᵥ (B *ᵥ y)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h₁])

/-- Definitional characterization of the even and odd components of `ofMatrixHom`. -/
theorem ofMatrixHom_def {w : S} {A B A' B' : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) (h' : Matrix.IsFactorization w A' B')
    (P Q : Matrix ι ι S) (h₀ : Q * A = A' * P) (h₁ : P * B = B' * Q) :
    (ofMatrixHom h h' P Q h₀ h₁).hom.f₀ = FGModuleCat.ofHom P.mulVecLin ∧
      (ofMatrixHom h h' P Q h₀ h₁).hom.f₁ = FGModuleCat.ofHom Q.mulVecLin := ⟨(rfl), (rfl)⟩

/-- Even component `f₀` of `ofMatrixHom`. -/
@[simp, grind =] theorem ofMatrixHom_hom_f₀ {w : S} {A B A' B' : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) (h' : Matrix.IsFactorization w A' B')
    (P Q : Matrix ι ι S) (h₀ : Q * A = A' * P) (h₁ : P * B = B' * Q) :
    (ofMatrixHom h h' P Q h₀ h₁).hom.f₀ = FGModuleCat.ofHom P.mulVecLin := (rfl)

/-- Odd component `f₁` of `ofMatrixHom`. -/
@[simp, grind =] theorem ofMatrixHom_hom_f₁ {w : S} {A B A' B' : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) (h' : Matrix.IsFactorization w A' B')
    (P Q : Matrix ι ι S) (h₀ : Q * A = A' * P) (h₁ : P * B = B' * Q) :
    (ofMatrixHom h h' P Q h₀ h₁).hom.f₁ = FGModuleCat.ofHom Q.mulVecLin := (rfl)

/-- `ofMatrixHom` at `(1, 1)` is the identity morphism of `ofMatrix h`. -/
@[simp] theorem ofMatrixHom_one {w : S} {A B : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B)
    (h₀ : (1 : Matrix ι ι S) * A = A * 1 := by simp)
    (h₁ : (1 : Matrix ι ι S) * B = B * 1 := by simp) :
    ofMatrixHom h h 1 1 h₀ h₁ = 𝟙 (ofMatrix h) := by
  apply ObjectProperty.hom_ext; apply CurvedDuplex.hom_ext <;>
    exact ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by simp

/-- Composition of intertwining matrix morphisms multiplies the underlying matrices in operator
order `(P' * P, Q' * Q)`. -/
theorem ofMatrixHom_comp {w : S} {A B A' B' A'' B'' : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) (h' : Matrix.IsFactorization w A' B')
    (h'' : Matrix.IsFactorization w A'' B'') (P Q P' Q' : Matrix ι ι S)
    (h₀ : Q * A = A' * P) (h₁ : P * B = B' * Q)
    (h₀' : Q' * A' = A'' * P') (h₁' : P' * B' = B'' * Q') :
    ofMatrixHom h h' P Q h₀ h₁ ≫ ofMatrixHom h' h'' P' Q' h₀' h₁' =
      ofMatrixHom h h'' (P' * P) (Q' * Q)
        (by rw [Matrix.mul_assoc, h₀, ← Matrix.mul_assoc, h₀', Matrix.mul_assoc])
        (by rw [Matrix.mul_assoc, h₁, ← Matrix.mul_assoc, h₁', Matrix.mul_assoc]) := by
  apply ObjectProperty.hom_ext; apply CurvedDuplex.hom_ext <;>
    exact ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by simp

/-- Isomorphism `ofMatrix h ≅ ofMatrix h'` in `MatrixFactorization S w` induced by invertible
intertwining matrices `P Q : (Matrix ι ι S)ˣ` satisfying `Q * A = A' * P` and `P * B = B' * Q`. -/
def ofMatrixIso {w : S} {A B A' B' : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) (h' : Matrix.IsFactorization w A' B')
    (P Q : (Matrix ι ι S)ˣ) (h₀ : Q.val * A = A' * P.val) (h₁ : P.val * B = B' * Q.val) :
    ofMatrix h ≅ ofMatrix h' where
  hom := ofMatrixHom h h' P.val Q.val h₀ h₁
  inv := ofMatrixHom h' h P⁻¹.val Q⁻¹.val
    (by rw [← Matrix.mul_one (Q⁻¹.val * A'), ← Units.mul_inv P, ← Matrix.mul_assoc,
          Matrix.mul_assoc Q⁻¹.val, ← h₀]; simp [← Matrix.mul_assoc])
    (by rw [← Matrix.mul_one (P⁻¹.val * B'), ← Units.mul_inv Q, ← Matrix.mul_assoc,
          Matrix.mul_assoc P⁻¹.val, ← h₁]; simp [← Matrix.mul_assoc])
  hom_inv_id := by rw [ofMatrixHom_comp]; simp
  inv_hom_id := by rw [ofMatrixHom_comp]; simp

/-- Definitional characterization of the forward morphism and inverse components of
`ofMatrixIso`. -/
theorem ofMatrixIso_def {w : S} {A B A' B' : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) (h' : Matrix.IsFactorization w A' B')
    (P Q : (Matrix ι ι S)ˣ) (h₀ : Q.val * A = A' * P.val) (h₁ : P.val * B = B' * Q.val) :
    (ofMatrixIso h h' P Q h₀ h₁).hom = ofMatrixHom h h' P.val Q.val h₀ h₁ ∧
      (ofMatrixIso h h' P Q h₀ h₁).inv.hom.f₀ = FGModuleCat.ofHom P⁻¹.val.mulVecLin ∧
      (ofMatrixIso h h' P Q h₀ h₁).inv.hom.f₁ = FGModuleCat.ofHom Q⁻¹.val.mulVecLin :=
  ⟨(rfl), (rfl), (rfl)⟩

/-- Forward morphism of `ofMatrixIso`. -/
@[simp, grind =] theorem ofMatrixIso_hom {w : S} {A B A' B' : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) (h' : Matrix.IsFactorization w A' B')
    (P Q : (Matrix ι ι S)ˣ) (h₀ : Q.val * A = A' * P.val) (h₁ : P.val * B = B' * Q.val) :
    (ofMatrixIso h h' P Q h₀ h₁).hom = ofMatrixHom h h' P.val Q.val h₀ h₁ := (rfl)

/-- Even component `f₀` of the inverse morphism of `ofMatrixIso`. -/
@[simp, grind =] theorem ofMatrixIso_inv_hom_f₀ {w : S} {A B A' B' : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) (h' : Matrix.IsFactorization w A' B')
    (P Q : (Matrix ι ι S)ˣ) (h₀ : Q.val * A = A' * P.val) (h₁ : P.val * B = B' * Q.val) :
    (ofMatrixIso h h' P Q h₀ h₁).inv.hom.f₀ = FGModuleCat.ofHom P⁻¹.val.mulVecLin := (rfl)

/-- Odd component `f₁` of the inverse morphism of `ofMatrixIso`. -/
@[simp, grind =] theorem ofMatrixIso_inv_hom_f₁ {w : S} {A B A' B' : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) (h' : Matrix.IsFactorization w A' B')
    (P Q : (Matrix ι ι S)ˣ) (h₀ : Q.val * A = A' * P.val) (h₁ : P.val * B = B' * Q.val) :
    (ofMatrixIso h h' P Q h₀ h₁).inv.hom.f₁ = FGModuleCat.ofHom Q⁻¹.val.mulVecLin := (rfl)

/-- Canonical change-of-basis isomorphism `ofMatrix h ≅ ofMatrix (h.conj_units P Q)` induced by
`P Q : (Matrix ι ι S)ˣ`. -/
def ofMatrixConjIso {w : S} {A B : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) (P Q : (Matrix ι ι S)ˣ) :
    ofMatrix h ≅ ofMatrix (h.conj_units P Q) :=
  ofMatrixIso h (h.conj_units P Q) P Q
    (by simp [Matrix.mul_assoc]) (by simp [Matrix.mul_assoc])

/-- Definitional formula expressing `ofMatrixConjIso` in terms of `ofMatrixIso`. -/
theorem ofMatrixConjIso_def {w : S} {A B : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) (P Q : (Matrix ι ι S)ˣ) :
    ofMatrixConjIso h P Q =
      ofMatrixIso h (h.conj_units P Q) P Q
        (by simp [Matrix.mul_assoc]) (by simp [Matrix.mul_assoc]) := (rfl)

/-- Even component `f₀` of the forward morphism of `ofMatrixConjIso`. -/
@[simp, grind =] theorem ofMatrixConjIso_hom_f₀ {w : S} {A B : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) (P Q : (Matrix ι ι S)ˣ) :
    (ofMatrixConjIso h P Q).hom.hom.f₀ = FGModuleCat.ofHom P.val.mulVecLin := (rfl)

/-- Odd component `f₁` of the forward morphism of `ofMatrixConjIso`. -/
@[simp, grind =] theorem ofMatrixConjIso_hom_f₁ {w : S} {A B : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) (P Q : (Matrix ι ι S)ˣ) :
    (ofMatrixConjIso h P Q).hom.hom.f₁ = FGModuleCat.ofHom Q.val.mulVecLin := (rfl)

/-- Even component `f₀` of the inverse morphism of `ofMatrixConjIso`. -/
@[simp, grind =] theorem ofMatrixConjIso_inv_f₀ {w : S} {A B : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) (P Q : (Matrix ι ι S)ˣ) :
    (ofMatrixConjIso h P Q).inv.hom.f₀ = FGModuleCat.ofHom P⁻¹.val.mulVecLin := (rfl)

/-- Odd component `f₁` of the inverse morphism of `ofMatrixConjIso`. -/
@[simp, grind =] theorem ofMatrixConjIso_inv_f₁ {w : S} {A B : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) (P Q : (Matrix ι ι S)ˣ) :
    (ofMatrixConjIso h P Q).inv.hom.f₁ = FGModuleCat.ofHom Q⁻¹.val.mulVecLin := (rfl)

/-- Canonical isomorphism `parityShift.obj (ofMatrix h) ≅ ofMatrix h.symm` acting as `(1, -1)` on
the even and odd components `FGModuleCat.of S (ι → S)`. -/
noncomputable def parityShiftOfMatrixIso {w : S} {A B : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) :
    parityShift.obj (ofMatrix h) ≅ ofMatrix h.symm :=
  ObjectProperty.isoMk (P := isProjective S w) <| CurvedDuplex.isoMk
    (X := (parityShift.obj (ofMatrix h)).obj) (Y := (ofMatrix h.symm).obj)
    (Iso.refl (FGModuleCat.of S (ι → S))) (-Iso.refl (FGModuleCat.of S (ι → S)))
    (by simp +instances) (by simp +instances)

/-- Definitional characterization of the forward and inverse components of
`parityShiftOfMatrixIso h`. -/
theorem parityShiftOfMatrixIso_def {w : S} {A B : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) :
    (parityShiftOfMatrixIso h).hom.hom.f₀ = 𝟙 (FGModuleCat.of S (ι → S)) ∧
      (parityShiftOfMatrixIso h).hom.hom.f₁ = -𝟙 (FGModuleCat.of S (ι → S)) ∧
      (parityShiftOfMatrixIso h).inv.hom.f₀ = 𝟙 (FGModuleCat.of S (ι → S)) ∧
      (parityShiftOfMatrixIso h).inv.hom.f₁ = -𝟙 (FGModuleCat.of S (ι → S)) :=
  ⟨(rfl), (rfl), (rfl), (rfl)⟩

/-- Even component `f₀` of the forward morphism of `parityShiftOfMatrixIso h`. -/
@[simp, grind =] theorem parityShiftOfMatrixIso_hom_f₀ {w : S} {A B : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) :
    (parityShiftOfMatrixIso h).hom.hom.f₀ = 𝟙 (FGModuleCat.of S (ι → S)) := (rfl)

/-- Odd component `f₁` of the forward morphism of `parityShiftOfMatrixIso h`. -/
@[simp, grind =] theorem parityShiftOfMatrixIso_hom_f₁ {w : S} {A B : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) :
    (parityShiftOfMatrixIso h).hom.hom.f₁ = -𝟙 (FGModuleCat.of S (ι → S)) := (rfl)

/-- Even component `f₀` of the inverse morphism of `parityShiftOfMatrixIso h`. -/
@[simp, grind =] theorem parityShiftOfMatrixIso_inv_f₀ {w : S} {A B : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) :
    (parityShiftOfMatrixIso h).inv.hom.f₀ = 𝟙 (FGModuleCat.of S (ι → S)) := (rfl)

/-- Odd component `f₁` of the inverse morphism of `parityShiftOfMatrixIso h`. -/
@[simp, grind =] theorem parityShiftOfMatrixIso_inv_f₁ {w : S} {A B : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) :
    (parityShiftOfMatrixIso h).inv.hom.f₁ = -𝟙 (FGModuleCat.of S (ι → S)) := (rfl)

end OfMatrix

/-! ### Universal Cramer--adjugate factorizations and zeroth Fitting ideals -/

section AdjugateAndFitting

variable {S : Type u} [CommRing S] {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- **Universal Cramer--adjugate matrix factorization** `ofMatrix (isFactorization_adjugate A)`
of potential `A.det`. -/
@[expose] def adjugateFactorization (A : Matrix ι ι S) : MatrixFactorization S A.det :=
  ofMatrix (Matrix.isFactorization_adjugate A)

/-- Definitional equation for `adjugateFactorization`. -/
theorem adjugateFactorization_def (A : Matrix ι ι S) :
    adjugateFactorization A = ofMatrix (Matrix.isFactorization_adjugate A) := rfl

/-- Even component of `adjugateFactorization A`. -/
@[simp, grind =] theorem adjugateFactorization_X₀ (A : Matrix ι ι S) :
    (adjugateFactorization A).obj.X₀ = FGModuleCat.of S (ι → S) := rfl

/-- Odd component of `adjugateFactorization A`. -/
@[simp, grind =] theorem adjugateFactorization_X₁ (A : Matrix ι ι S) :
    (adjugateFactorization A).obj.X₁ = FGModuleCat.of S (ι → S) := rfl

/-- Even differential `d₀` of `adjugateFactorization A`. -/
@[simp, grind =] theorem adjugateFactorization_d₀ (A : Matrix ι ι S) :
    (adjugateFactorization A).obj.d₀ = FGModuleCat.ofHom A.mulVecLin := rfl

/-- Odd differential `d₁` of `adjugateFactorization A`. -/
@[simp, grind =] theorem adjugateFactorization_d₁ (A : Matrix ι ι S) :
    (adjugateFactorization A).obj.d₁ = FGModuleCat.ofHom A.adjugate.mulVecLin := rfl

/-- Zeroth Fitting ideal over `S` of the cokernel of `ofMatrix h` equals `Ideal.span {A.det}`. -/
@[simp] theorem fittingIdeal_cokernelFunctor_ofMatrix_zero {w : S} {A B : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) :
    TauCeti.fittingIdeal S (cokernelFunctor.obj (ofMatrix h)).obj 0 = Ideal.span {A.det} :=
  A.fittingIdeal_zero_eq_span_det_of_ker_eq_range
    (cokernelπ_surjective (ofMatrix h))
    (exact_d₀_cokernelπ (ofMatrix h)).linearMap_ker_eq

/-- Zeroth Fitting ideal over `S` of `(cokernelFunctor.obj (adjugateFactorization A)).obj`
equals `Ideal.span {A.det}`. -/
@[simp] theorem fittingIdeal_cokernelFunctor_adjugateFactorization_zero (A : Matrix ι ι S) :
    TauCeti.fittingIdeal S (cokernelFunctor.obj (adjugateFactorization A)).obj 0 =
      Ideal.span {A.det} :=
  fittingIdeal_cokernelFunctor_ofMatrix_zero (Matrix.isFactorization_adjugate A)

end AdjugateAndFitting

/-! ### Unit-determinant contractibility, rank-one irreducible triviality, and quadric cones -/

section Contractibility

variable {S : Type u} [CommRing S]

section SquareUnitDet

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- When `IsUnit A.det`, `ofMatrix h` is isomorphic to the elementary disk
`disk (w := w) (FGModuleCat.of S (ι → S))` via `(𝟙, L_{A⁻¹})`. -/
noncomputable def ofMatrixIsoDiskOfIsUnitDetLeft {w : S} {A B : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) (hA : IsUnit A.det) :
    ofMatrix h ≅ disk (w := w) (FGModuleCat.of S (ι → S)) :=
  have hB : B = w • A⁻¹ := by
    calc B = (A⁻¹ * A) * B := by rw [Matrix.nonsing_inv_mul A hA, Matrix.one_mul]
      _ = A⁻¹ * (A * B) := by rw [Matrix.mul_assoc]
      _ = A⁻¹ * (w • 1) := by rw [h.mul_eq_smul_one]
      _ = w • A⁻¹ := by rw [Matrix.mul_smul, Matrix.mul_one]
  let e₁ : FGModuleCat.of S (ι → S) ≅ FGModuleCat.of S (ι → S) :=
    { hom := FGModuleCat.ofHom A⁻¹.mulVecLin
      inv := FGModuleCat.ofHom A.mulVecLin
      hom_inv_id := ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <|
        LinearMap.ext fun x : ι → S ↦ by
          change A *ᵥ (A⁻¹ *ᵥ x) = x
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec]
      inv_hom_id := ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <|
        LinearMap.ext fun x : ι → S ↦ by
          change A⁻¹ *ᵥ (A *ᵥ x) = x
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec] }
  ObjectProperty.isoMk (P := isProjective S w) <| CurvedDuplex.isoMk
    (X := (ofMatrix h).obj) (Y := (disk (w := w) (FGModuleCat.of S (ι → S))).obj)
    (Iso.refl (FGModuleCat.of S (ι → S))) e₁
    (ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.ext fun x : ι → S ↦ by
      change x = A⁻¹ *ᵥ (A *ᵥ x)
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec])
    (ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.ext fun y : ι → S ↦ by
      change w • (A⁻¹ *ᵥ y) = B *ᵥ y
      rw [hB, Matrix.smul_mulVec])

/-- Definitional characterization of the forward components of
`ofMatrixIsoDiskOfIsUnitDetLeft h hA`. -/
theorem ofMatrixIsoDiskOfIsUnitDetLeft_def {w : S} {A B : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) (hA : IsUnit A.det) :
    (ofMatrixIsoDiskOfIsUnitDetLeft h hA).hom.hom.f₀ = 𝟙 (FGModuleCat.of S (ι → S)) ∧
      (ofMatrixIsoDiskOfIsUnitDetLeft h hA).hom.hom.f₁ = FGModuleCat.ofHom A⁻¹.mulVecLin :=
  ⟨(rfl), (rfl)⟩

/-- Even component `f₀` of the forward morphism of `ofMatrixIsoDiskOfIsUnitDetLeft h hA`. -/
@[simp, grind =] theorem ofMatrixIsoDiskOfIsUnitDetLeft_hom_f₀ {w : S} {A B : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) (hA : IsUnit A.det) :
    (ofMatrixIsoDiskOfIsUnitDetLeft h hA).hom.hom.f₀ = 𝟙 (FGModuleCat.of S (ι → S)) := (rfl)

/-- Odd component `f₁` of the forward morphism of `ofMatrixIsoDiskOfIsUnitDetLeft h hA`. -/
@[simp, grind =] theorem ofMatrixIsoDiskOfIsUnitDetLeft_hom_f₁ {w : S} {A B : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) (hA : IsUnit A.det) :
    (ofMatrixIsoDiskOfIsUnitDetLeft h hA).hom.hom.f₁ = FGModuleCat.ofHom A⁻¹.mulVecLin := (rfl)

/-- Even component `f₀` of the inverse morphism of `ofMatrixIsoDiskOfIsUnitDetLeft h hA`. -/
@[simp, grind =] theorem ofMatrixIsoDiskOfIsUnitDetLeft_inv_f₀ {w : S} {A B : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) (hA : IsUnit A.det) :
    (ofMatrixIsoDiskOfIsUnitDetLeft h hA).inv.hom.f₀ = 𝟙 (FGModuleCat.of S (ι → S)) := (rfl)

/-- Odd component `f₁` of the inverse morphism of `ofMatrixIsoDiskOfIsUnitDetLeft h hA`. -/
@[simp, grind =] theorem ofMatrixIsoDiskOfIsUnitDetLeft_inv_f₁ {w : S} {A B : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) (hA : IsUnit A.det) :
    (ofMatrixIsoDiskOfIsUnitDetLeft h hA).inv.hom.f₁ = FGModuleCat.ofHom A.mulVecLin := (rfl)

/-- If `IsUnit A.det`, the identity morphism of `ofMatrix h` is null-homotopic. -/
theorem id_ofMatrix_mem_nullHomotopic_of_isUnit_det_left {w : S} {A B : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) (hA : IsUnit A.det) :
    𝟙 (ofMatrix h) ∈ (nullHomotopic (S := S) (w := w)).hom _ _ :=
  id_mem_nullHomotopic_of_iso (ofMatrixIsoDiskOfIsUnitDetLeft h hA)
    (id_disk_mem_nullHomotopic (FGModuleCat.of S (ι → S)))

/-- If `IsUnit B.det`, the identity morphism of `ofMatrix h` is null-homotopic. -/
theorem id_ofMatrix_mem_nullHomotopic_of_isUnit_det_right {w : S} {A B : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) (hB : IsUnit B.det) :
    𝟙 (ofMatrix h) ∈ (nullHomotopic (S := S) (w := w)).hom _ _ :=
  id_mem_nullHomotopic_of_parityShift
    (id_mem_nullHomotopic_of_iso (parityShiftOfMatrixIso h)
      (id_ofMatrix_mem_nullHomotopic_of_isUnit_det_left h.symm hB))

/-- If either `IsUnit A.det` or `IsUnit B.det`, the identity morphism of `ofMatrix h` is
null-homotopic. -/
theorem id_ofMatrix_mem_nullHomotopic_of_isUnit_det_or {w : S} {A B : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) (hAB : IsUnit A.det ∨ IsUnit B.det) :
    𝟙 (ofMatrix h) ∈ (nullHomotopic (S := S) (w := w)).hom _ _ :=
  hAB.elim (id_ofMatrix_mem_nullHomotopic_of_isUnit_det_left h)
    (id_ofMatrix_mem_nullHomotopic_of_isUnit_det_right h)

/-- If `IsUnit A.det`, `ofMatrix h` becomes a zero object in the homotopy category. -/
theorem isZero_quotientFunctor_obj_ofMatrix_of_isUnit_det_left {w : S} {A B : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) (hA : IsUnit A.det) :
    IsZero ((nullHomotopic (S := S) (w := w)).quotientFunctor.obj (ofMatrix h)) :=
  (MorphismIdeal.isZero_quotientFunctor_obj_iff _ _).mpr
    (id_ofMatrix_mem_nullHomotopic_of_isUnit_det_left h hA)

/-- If `IsUnit B.det`, `ofMatrix h` becomes a zero object in the homotopy category. -/
theorem isZero_quotientFunctor_obj_ofMatrix_of_isUnit_det_right {w : S} {A B : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) (hB : IsUnit B.det) :
    IsZero ((nullHomotopic (S := S) (w := w)).quotientFunctor.obj (ofMatrix h)) :=
  (MorphismIdeal.isZero_quotientFunctor_obj_iff _ _).mpr
    (id_ofMatrix_mem_nullHomotopic_of_isUnit_det_right h hB)

/-- If either `IsUnit A.det` or `IsUnit B.det`, `ofMatrix h` becomes a zero object in the homotopy
category. -/
theorem isZero_quotientFunctor_obj_ofMatrix_of_isUnit_det_or {w : S} {A B : Matrix ι ι S}
    (h : Matrix.IsFactorization w A B) (hAB : IsUnit A.det ∨ IsUnit B.det) :
    IsZero ((nullHomotopic (S := S) (w := w)).quotientFunctor.obj (ofMatrix h)) :=
  (MorphismIdeal.isZero_quotientFunctor_obj_iff _ _).mpr
    (id_ofMatrix_mem_nullHomotopic_of_isUnit_det_or h hAB)

end SquareUnitDet

section RankOneIrreducible

/-- **Rank-one triviality for irreducible potentials**: over any commutative ring `S`, if
`w : S` is irreducible and `a * b = w`, then `𝟙 (rankOne a b hab)` is null-homotopic. -/
theorem id_rankOne_mem_nullHomotopic_of_irreducible {w a b : S}
    (hw : Irreducible w) (hab : a * b = w) :
    𝟙 (rankOne a b hab) ∈ (nullHomotopic (S := S) (w := w)).hom _ _ :=
  (id_rankOne_mem_nullHomotopic_iff_isCoprime a b hab).mpr <|
    (hw.isUnit_or_isUnit hab.symm).elim
      (fun ha ↦ let ⟨u, hu⟩ := ha.exists_left_inv; ⟨u, 0, by simp [hu]⟩)
      (fun hb ↦ let ⟨u, hu⟩ := hb.exists_left_inv; ⟨0, u, by simp [hu]⟩)

/-- **Rank-one homotopy vanishing for irreducible potentials**: over any commutative ring `S`, if
`w : S` is irreducible and `a * b = w`, then `rankOne a b hab` is a zero object in the homotopy
category. -/
theorem isZero_quotientFunctor_obj_rankOne_of_irreducible {w a b : S}
    (hw : Irreducible w) (hab : a * b = w) :
    IsZero ((nullHomotopic (S := S) (w := w)).quotientFunctor.obj (rankOne a b hab)) :=
  (MorphismIdeal.isZero_quotientFunctor_obj_iff _ _).mpr
    (id_rankOne_mem_nullHomotopic_of_irreducible hw hab)

end RankOneIrreducible

section QuadricCone

/-- Rank-two finite-free matrix factorization of the quadric cone potential
`X 0 * X 1 - X 2 ^ 2` over `MvPolynomial (Fin 3) ℤ`. -/
@[expose] noncomputable def quadricFactorization :
    MatrixFactorization (MvPolynomial (Fin 3) ℤ)
      (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2) :=
  ofMatrix Matrix.isFactorization_quadricMatrix

/-- Definitional equation for `quadricFactorization`. -/
theorem quadricFactorization_def :
    quadricFactorization = ofMatrix Matrix.isFactorization_quadricMatrix := rfl

/-- Even component of `quadricFactorization`. -/
@[simp, grind =] theorem quadricFactorization_X₀ :
    quadricFactorization.obj.X₀ =
      FGModuleCat.of (MvPolynomial (Fin 3) ℤ) (Fin 2 → MvPolynomial (Fin 3) ℤ) := rfl

/-- Odd component of `quadricFactorization`. -/
@[simp, grind =] theorem quadricFactorization_X₁ :
    quadricFactorization.obj.X₁ =
      FGModuleCat.of (MvPolynomial (Fin 3) ℤ) (Fin 2 → MvPolynomial (Fin 3) ℤ) := rfl

/-- Even differential `d₀` of `quadricFactorization`. -/
@[simp, grind =] theorem quadricFactorization_d₀ :
    quadricFactorization.obj.d₀ = FGModuleCat.ofHom Matrix.quadricMatrixA.mulVecLin := rfl

/-- Odd differential `d₁` of `quadricFactorization`. -/
@[simp, grind =] theorem quadricFactorization_d₁ :
    quadricFactorization.obj.d₁ = FGModuleCat.ofHom Matrix.quadricMatrixB.mulVecLin := rfl

/-- The rank-two quadric cone factorization `quadricFactorization` is not contractible: its
identity morphism is not null-homotopic. -/
theorem not_id_quadricFactorization_mem_nullHomotopic :
    𝟙 quadricFactorization ∉
      (nullHomotopic (S := MvPolynomial (Fin 3) ℤ)
        (w := MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2)).hom _ _ := by
  rw [mem_nullHomotopic_iff]
  rintro ⟨h₀, h₁, hh⟩
  let φ₀ : (Fin 2 → MvPolynomial (Fin 3) ℤ) →ₗ[MvPolynomial (Fin 3) ℤ]
      (Fin 2 → MvPolynomial (Fin 3) ℤ) := h₀.hom.hom
  let φ₁ : (Fin 2 → MvPolynomial (Fin 3) ℤ) →ₗ[MvPolynomial (Fin 3) ℤ]
      (Fin 2 → MvPolynomial (Fin 3) ℤ) := h₁.hom.hom
  let e₀ : Fin 2 → MvPolynomial (Fin 3) ℤ := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → MvPolynomial (Fin 3) ℤ := fun i ↦ if i = 1 then 1 else 0
  have hAe₀ : Matrix.quadricMatrixA *ᵥ e₀ =
      MvPolynomial.X (R := ℤ) (0 : Fin 3) • e₀ +
        MvPolynomial.X (R := ℤ) (2 : Fin 3) • e₁ := by
    ext i; fin_cases i <;> simp [e₀, e₁, Matrix.mulVec, dotProduct]
  have hf₀ : φ₁ (Matrix.quadricMatrixA *ᵥ e₀) 0 + (Matrix.quadricMatrixB *ᵥ φ₀ e₀) 0 = 1 := by
    have hraw := congrFun (congrArg (fun k ↦ k.f₀.hom.hom e₀) hh) 0
    rw [CurvedDuplex.nullHomotopicMap_f₀] at hraw
    change (φ₁ (Matrix.quadricMatrixA *ᵥ e₀) + Matrix.quadricMatrixB *ᵥ φ₀ e₀) 0 = e₀ 0 at hraw
    simpa [e₀] using hraw
  rw [hAe₀, map_add, map_smul, map_smul] at hf₀
  have hexp :
      MvPolynomial.X (R := ℤ) 0 * φ₁ e₀ 0 + MvPolynomial.X (R := ℤ) 2 * φ₁ e₁ 0 +
        (MvPolynomial.X (R := ℤ) 1 * φ₀ e₀ 0 + -MvPolynomial.X (R := ℤ) 2 * φ₀ e₀ 1) = 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hf₀
  have hconst := congrArg MvPolynomial.constantCoeff hexp
  simp at hconst

/-- The image of `quadricFactorization` in the homotopy category is not a zero object. -/
theorem not_isZero_quotientFunctor_obj_quadricFactorization :
    ¬ IsZero ((nullHomotopic (S := MvPolynomial (Fin 3) ℤ)
      (w := MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2)).quotientFunctor.obj
      quadricFactorization) := by
  rw [MorphismIdeal.isZero_quotientFunctor_obj_iff]
  exact not_id_quadricFactorization_mem_nullHomotopic

end QuadricCone

end Contractibility

end TauCeti.MatrixFactorization
