module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCuspCompletion

import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Smooth.Locus
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.Descent
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import TauCeti.RingTheory.RegularLocalRing.Smooth
import TauCeti.RingTheory.Smooth.Field
import TauCeti.RingTheory.Smooth.Regular

/-!
# Special-Fiber Regularity at Infinity over a DVR Containing `ζ_L`

This module proves `isRegularRing_residueField_tensor_y1InfRing`: over a discrete valuation ring
`V` with characteristic-zero fraction field `K₁`, `IsUnit (L : V)` (`4 ≤ L`), primitive `L`-th
root of unity `ζ : V`, and uniformizer `ϖ`, the special fiber
`(V ⧸ Ideal.span {ϖ}) ⊗[V] Y1InfRing V K₁ L` is a regular ring.

## Main Declarations

* `ringHomTensorLift`, `ringHomTensorLift_tmul`: diamond-free universal lift on tensor products.
* `formallySmooth_of_isRegularRing_of_perfectField`: every finitely presented regular algebra over
  a perfect field is formally smooth.
* `isRegularRing_residueField_tensor_y1InfRing`: regularity of the special fiber at infinity over
  a DVR with `ζ_L`.
-/

public section

open AlgebraicGeometry CategoryTheory Polynomial PowerSeries TensorProduct
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveReduction
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveCover
open PaperLib.GaloisRepresentation.ModularNewform.ModularRigidifier
open PaperLib.GaloisRepresentation.ModularNewform.ModularJLine
open PaperLib.GaloisRepresentation.ModularNewform.ModularTateCusp
open PaperLib.GaloisRepresentation.ModularNewform.ModularTateSplitting
open PaperLib.GaloisRepresentation.ModularNewform.ModularTateSections
open PaperLib.GaloisRepresentation.ModularNewform.ModularTateEquivariance
open PaperLib.GaloisRepresentation.ModularNewform.ModularCuspAlgebra
open PaperLib.GaloisRepresentation.ModularNewform.ModularCuspInvariants
open PaperLib.GaloisRepresentation.ModularNewform.ModularInfinityChart
open PaperLib.GaloisRepresentation.ModularNewform.ModularCuspCompletion

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularFiberRegularity

universe u

/-! ### 1. Ring-Theoretic Tensor & Smoothness Helpers -/

section Helpers

/-- Universal `RingHom` lift out of `A ⊗[R] B` into any commutative ring `C` with no ambient
`R`-algebra diamond. -/
noncomputable def ringHomTensorLift {R A B C : Type*} [CommRing R] [CommRing A]
    [CommRing B] [CommRing C] [Algebra R A] [Algebra R B]
    (f : A →+* C) (g : B →+* C)
    (h : f.comp (algebraMap R A) = g.comp (algebraMap R B)) :
    A ⊗[R] B →+* C := by
  let : Algebra R C := (f.comp (algebraMap R A)).toAlgebra
  exact (Algebra.TensorProduct.lift (R := R) (S := R) (A := A) (B := B) (C := C)
    { toRingHom := f, commutes' := fun _ ↦ rfl }
    { toRingHom := g, commutes' := fun r ↦ (RingHom.congr_fun h r).symm }
    (fun _ _ ↦ Commute.all _ _)).toRingHom

theorem ringHomTensorLift_tmul {R A B C : Type*} [CommRing R] [CommRing A]
    [CommRing B] [CommRing C] [Algebra R A] [Algebra R B]
    (f : A →+* C) (g : B →+* C)
    (h : f.comp (algebraMap R A) = g.comp (algebraMap R B)) (a : A) (b : B) :
    ringHomTensorLift f g h (a ⊗ₜ[R] b) = f a * g b := by
  let : Algebra R C := (f.comp (algebraMap R A)).toAlgebra
  exact Algebra.TensorProduct.lift_tmul _ _ _ a b

/-- Diamond-free ring equivalence `S ⊗[B] (C ⊗[R] B) ≃+* C ⊗[R] S` sending
`s ⊗ₜ (c ⊗ₜ b) ↦ c ⊗ₜ (s * algebraMap B S b)`, with `B` acting on `C ⊗[R] B` on the right. -/
noncomputable def tensorCancelRightEquiv {R C B S : Type*} [CommRing R] [CommRing C]
    [CommRing B] [CommRing S] [Algebra R C] [Algebra R B] [Algebra R S] [Algebra B S]
    [IsScalarTower R B S] :
    let : Algebra B (C ⊗[R] B) := Algebra.TensorProduct.rightAlgebra
    S ⊗[B] (C ⊗[R] B) ≃+* C ⊗[R] S := by
  let : Algebra B (C ⊗[R] B) := Algebra.TensorProduct.rightAlgebra
  let fL : S →+* C ⊗[R] S :=
    (Algebra.TensorProduct.includeRight (R := R) (A := C) (B := S)).toRingHom
  let fR : C ⊗[R] B →+* C ⊗[R] S :=
    (Algebra.TensorProduct.map (AlgHom.id R C) (IsScalarTower.toAlgHom R B S)).toRingHom
  have hcommF : fL.comp (algebraMap B S) = fR.comp (algebraMap B (C ⊗[R] B)) := by
    ext b; rfl
  let fwd : S ⊗[B] (C ⊗[R] B) →+* C ⊗[R] S := ringHomTensorLift fL fR hcommF
  let gL : C →+* S ⊗[B] (C ⊗[R] B) :=
    (Algebra.TensorProduct.includeRight (R := B) (A := S) (B := C ⊗[R] B)).toRingHom.comp
      (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := C) (B := B))
  let gR : S →+* S ⊗[B] (C ⊗[R] B) :=
    Algebra.TensorProduct.includeLeftRingHom (R := B) (A := S) (B := C ⊗[R] B)
  have hcommG : gL.comp (algebraMap R C) = gR.comp (algebraMap R S) := by
    ext r
    simp only [RingHom.comp_apply, gL, gR, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeftRingHom_apply]
    have h1 : algebraMap R C r ⊗ₜ[R] (1 : B) = (1 : C) ⊗ₜ[R] algebraMap R B r := by
      rw [← mul_one (algebraMap R C r), ← Algebra.smul_def, TensorProduct.smul_tmul,
        Algebra.smul_def, mul_one]
    rw [h1]
    change (1 : S) ⊗ₜ[B] algebraMap B (C ⊗[R] B) (algebraMap R B r) = algebraMap R S r ⊗ₜ[B] 1
    rw [← mul_one (algebraMap B (C ⊗[R] B) (algebraMap R B r)), ← Algebra.smul_def,
      ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
      ← IsScalarTower.algebraMap_apply R B S]
  let bwd : C ⊗[R] S →+* S ⊗[B] (C ⊗[R] B) := ringHomTensorLift gL gR hcommG
  refine RingEquiv.ofRingHom fwd bwd ?_ ?_
  · refine RingHom.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ =>
      simp only [RingHom.comp_apply, RingHom.id_apply, map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
    | tmul c s =>
      simp only [RingHom.comp_apply, RingHom.id_apply, bwd, fwd, ringHomTensorLift_tmul,
        gL, gR, fL, fR, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one, one_mul, mul_one,
        Algebra.TensorProduct.tmul_mul_tmul]
  · refine RingHom.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ =>
      simp only [RingHom.comp_apply, RingHom.id_apply, map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
    | tmul s u =>
      induction u using TensorProduct.inductionOn with
      | add u₁ u₂ h₁ h₂ =>
        rw [TensorProduct.tmul_add, RingHom.comp_apply, map_add, map_add, RingHom.id_apply]
        simpa [RingHom.comp_apply, RingHom.id_apply] using congrArg₂ (· + ·) h₁ h₂
      | tmul c b =>
        simp only [RingHom.comp_apply, RingHom.id_apply, fwd, bwd, ringHomTensorLift_tmul,
          fL, fR, gL, gR, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, map_mul]
        rw [mul_one]
        change (s * algebraMap B S b) ⊗ₜ[B] (c ⊗ₜ[R] (1 : B)) = s ⊗ₜ[B] (c ⊗ₜ[R] b)
        rw [mul_comm s, ← Algebra.smul_def, TensorProduct.smul_tmul]
        congr 1
        change ((1 : C) ⊗ₜ[R] b) * (c ⊗ₜ[R] (1 : B)) = c ⊗ₜ[R] b
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- `tensorCancelRightEquiv` sends `1 ⊗ₜ z` to the base-changed image of `z`. -/
private theorem tensorCancelRightEquiv_one_tmul {R C B S : Type*} [CommRing R] [CommRing C]
    [CommRing B] [CommRing S] [Algebra R C] [Algebra R B] [Algebra R S] [Algebra B S]
    [IsScalarTower R B S] (z : C ⊗[R] B) :
    let : Algebra B (C ⊗[R] B) := Algebra.TensorProduct.rightAlgebra
    tensorCancelRightEquiv (R := R) (C := C) (B := B) (S := S) ((1 : S) ⊗ₜ[B] z) =
      Algebra.TensorProduct.map (AlgHom.id R C) (IsScalarTower.toAlgHom R B S) z := by
  let : Algebra B (C ⊗[R] B) := Algebra.TensorProduct.rightAlgebra
  dsimp only [tensorCancelRightEquiv]
  change ringHomTensorLift
    (Algebra.TensorProduct.includeRight (R := R) (A := C) (B := S)).toRingHom
    (Algebra.TensorProduct.map (AlgHom.id R C) (IsScalarTower.toAlgHom R B S)).toRingHom
    (by ext b; rfl) ((1 : S) ⊗ₜ[B] z) = _
  rw [ringHomTensorLift_tmul, map_one, one_mul]
  rfl

/-- Base change of a localization along `R → C`: if `S` is the localization of `B` at `M`, then
`C ⊗[R] S` is the localization of `C ⊗[R] B` at `Algebra.algebraMapSubmonoid (C ⊗[R] B) M`. -/
theorem isLocalization_tensorLeft {R C B S : Type*} [CommRing R] [CommRing C]
    [CommRing B] [CommRing S] [Algebra R C] [Algebra R B] [Algebra R S] [Algebra B S]
    [IsScalarTower R B S] (M : Submonoid B) [IsLocalization M S] :
    let : Algebra B (C ⊗[R] B) := Algebra.TensorProduct.rightAlgebra
    let : Algebra (C ⊗[R] B) (C ⊗[R] S) :=
      (Algebra.TensorProduct.map (AlgHom.id R C) (IsScalarTower.toAlgHom R B S)).toRingHom.toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid (C ⊗[R] B) M) (C ⊗[R] S) := by
  let : Algebra B (C ⊗[R] B) := Algebra.TensorProduct.rightAlgebra
  let : Algebra (C ⊗[R] B) (C ⊗[R] S) :=
    (Algebra.TensorProduct.map (AlgHom.id R C) (IsScalarTower.toAlgHom R B S)).toRingHom.toAlgebra
  let : Algebra (C ⊗[R] B) (S ⊗[B] (C ⊗[R] B)) := Algebra.TensorProduct.rightAlgebra
  have : IsLocalization (Algebra.algebraMapSubmonoid (C ⊗[R] B) M) (S ⊗[B] (C ⊗[R] B)) :=
    IsLocalization.tensorRight (S := C ⊗[R] B) S M
  let eAlg : (S ⊗[B] (C ⊗[R] B)) ≃ₐ[C ⊗[R] B] (C ⊗[R] S) :=
    { tensorCancelRightEquiv (R := R) (C := C) (B := B) (S := S) with
      commutes' := fun z ↦ tensorCancelRightEquiv_one_tmul z }
  exact IsLocalization.isLocalization_of_algEquiv (Algebra.algebraMapSubmonoid (C ⊗[R] B) M) eAlg

/-- Abstract change of base ring in a tensor product along a localization `R → S`:
`C ⊗[R] D ≃+* C ⊗[S] D`. -/
private noncomputable def tensorLocalizationChangeEquiv {R S C D : Type*} [CommRing R]
    [CommRing S] [CommRing C] [CommRing D] [Algebra R S] [Algebra R C] [Algebra S C]
    [IsScalarTower R S C] [Algebra R D] [Algebra S D] [IsScalarTower R S D]
    (M : Submonoid R) [IsLocalization M S] :
    C ⊗[R] D ≃+* C ⊗[S] D := by
  have hcomm1 : (Algebra.TensorProduct.includeLeftRingHom (R := S) (A := C) (B := D)).comp
      (algebraMap R C) =
      (Algebra.TensorProduct.includeRight (R := S) (A := C) (B := D)).toRingHom.comp
        (algebraMap R D) := by
    ext r
    simp only [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply,
      IsScalarTower.algebraMap_apply R S C, IsScalarTower.algebraMap_apply R S D]
    rw [← mul_one (algebraMap S D _), ← Algebra.smul_def, ← TensorProduct.smul_tmul,
      Algebra.smul_def, mul_one]
  have hcomm2 : (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := C) (B := D)).comp
      (algebraMap S C) =
      (Algebra.TensorProduct.includeRight (R := R) (A := C) (B := D)).toRingHom.comp
        (algebraMap S D) := by
    apply IsLocalization.ringHom_ext M
    ext r
    simp only [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply,
      ← IsScalarTower.algebraMap_apply R S C, ← IsScalarTower.algebraMap_apply R S D]
    rw [← mul_one (algebraMap R D r), ← Algebra.smul_def, ← TensorProduct.smul_tmul,
      Algebra.smul_def, mul_one]
  let f1 : C ⊗[R] D →+* C ⊗[S] D := ringHomTensorLift
    (Algebra.TensorProduct.includeLeftRingHom (R := S) (A := C) (B := D))
    (Algebra.TensorProduct.includeRight (R := S) (A := C) (B := D)).toRingHom hcomm1
  let f2 : C ⊗[S] D →+* C ⊗[R] D := ringHomTensorLift
    (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := C) (B := D))
    (Algebra.TensorProduct.includeRight (R := R) (A := C) (B := D)).toRingHom hcomm2
  refine RingEquiv.ofRingHom f1 f2 ?_ ?_
  · refine RingHom.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ =>
      simp only [RingHom.comp_apply, RingHom.id_apply, map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
    | tmul c d =>
      simp only [RingHom.comp_apply, RingHom.id_apply, f1, f2, ringHomTensorLift_tmul,
        Algebra.TensorProduct.includeLeftRingHom_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeRight_apply, mul_one, one_mul,
        Algebra.TensorProduct.tmul_mul_tmul]
  · refine RingHom.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ =>
      simp only [RingHom.comp_apply, RingHom.id_apply, map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
    | tmul c d =>
      simp only [RingHom.comp_apply, RingHom.id_apply, f1, f2, ringHomTensorLift_tmul,
        Algebra.TensorProduct.includeLeftRingHom_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeRight_apply, mul_one, one_mul,
        Algebra.TensorProduct.tmul_mul_tmul]

/-- Faithful flatness of `S ⊗[R] A` over `A` (with `rightAlgebra`) when `S` is faithfully flat
over `R`. -/
private theorem faithfullyFlat_rightAlgebra_tensor {R S A : Type*} [CommRing R] [CommRing S]
    [CommRing A] [Algebra R S] [Algebra R A] [Module.FaithfullyFlat R S] :
    let : Algebra A (S ⊗[R] A) := Algebra.TensorProduct.rightAlgebra
    Module.FaithfullyFlat A (S ⊗[R] A) := by
  let : Algebra A (S ⊗[R] A) := Algebra.TensorProduct.rightAlgebra
  have : Module.FaithfullyFlat A (A ⊗[R] S) := inferInstance
  let eComm : (S ⊗[R] A) ≃ₗ[A] (A ⊗[R] S) :=
    { (TensorProduct.comm R A S).symm with
      map_smul' := fun a z ↦ by
        induction z using TensorProduct.inductionOn with
        | add z₁ z₂ h₁ h₂ =>
          simp only [smul_add, LinearEquiv.toFun_eq_coe, RingHom.id_apply] at h₁ h₂ ⊢
          rw [map_add, map_add, h₁, h₂, smul_add]
        | tmul s a' =>
          change (TensorProduct.comm R A S).symm (((1 : S) ⊗ₜ[R] a) * (s ⊗ₜ[R] a')) =
            a • (TensorProduct.comm R A S).symm (s ⊗ₜ[R] a')
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          simp [TensorProduct.smul_tmul', smul_eq_mul] }
  exact Module.FaithfullyFlat.of_linearEquiv A (A ⊗[R] S) eComm

/-- Ring isomorphism `R ⊗[A] (ι → B) ≃+* (ι → R ⊗[A] B)` for finite `ι`. -/
private noncomputable def piScalarRight_ringEquiv {A R B : Type*} {ι : Type} [Fintype ι]
    [CommRing A] [CommRing R] [CommRing B] [Algebra A R] [Algebra A B] :
    R ⊗[A] (ι → B) ≃+* (ι → R ⊗[A] B) := by
  classical
  let fL : R →+* (ι → R ⊗[A] B) :=
    RingHom.pi fun _ ↦ Algebra.TensorProduct.includeLeftRingHom (R := A) (A := R) (B := B)
  let fR : (ι → B) →+* (ι → R ⊗[A] B) :=
    RingHom.pi fun i ↦
      (Algebra.TensorProduct.includeRight (R := A) (A := R) (B := B)).toRingHom.comp
        (Pi.evalRingHom (fun _ : ι ↦ B) i)
  have hcomm : fL.comp (algebraMap A R) = fR.comp (algebraMap A (ι → B)) := by
    ext a i
    simp only [RingHom.comp_apply, fL, fR, RingHom.pi_apply,
      Algebra.TensorProduct.includeLeftRingHom_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply, Pi.evalRingHom_apply, Pi.algebraMap_apply]
    rw [← mul_one (algebraMap A R a), ← Algebra.smul_def, TensorProduct.smul_tmul,
      Algebra.smul_def, mul_one]
  let fwd : R ⊗[A] (ι → B) →+* (ι → R ⊗[A] B) := ringHomTensorLift fL fR hcomm
  have hfwd_tmul : ∀ (r : R) (g : ι → B) (i : ι), fwd (r ⊗ₜ[A] g) i = r ⊗ₜ[A] g i := fun r g i ↦ by
    simp only [fwd, ringHomTensorLift_tmul, Pi.mul_apply, fL, fR, RingHom.pi_apply,
      RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply, Pi.evalRingHom_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  let bwd : (ι → R ⊗[A] B) → R ⊗[A] (ι → B) := fun h ↦
    ∑ i : ι, LinearMap.lTensor R (LinearMap.single A (fun _ : ι ↦ B) i) (h i)
  have hleft : Function.LeftInverse bwd fwd := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ =>
      simp only [bwd, map_add, Pi.add_apply, Finset.sum_add_distrib] at h₁ h₂ ⊢
      rw [h₁, h₂]
    | tmul r g =>
      dsimp only [bwd]
      have hterm : ∀ i : ι,
          LinearMap.lTensor R (LinearMap.single A (fun _ : ι ↦ B) i) (fwd (r ⊗ₜ[A] g) i) =
            r ⊗ₜ[A] Pi.single i (g i) := fun i ↦ by
        rw [hfwd_tmul, LinearMap.lTensor_tmul]
        rfl
      simp_rw [hterm, ← TensorProduct.tmul_sum, Finset.univ_sum_single]
  have hright : Function.RightInverse bwd fwd := fun h ↦ by
    ext j
    simp only [bwd, map_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · induction h j using TensorProduct.inductionOn with
      | add u₁ u₂ h₁ h₂ =>
        simp only [map_add, Pi.add_apply] at h₁ h₂ ⊢
        rw [h₁, h₂]
      | tmul r b =>
        rw [LinearMap.lTensor_tmul]
        change fwd (r ⊗ₜ[A] Pi.single j b) j = r ⊗ₜ[A] b
        rw [hfwd_tmul, Pi.single_eq_same]
    · intro i _ hij
      induction h i using TensorProduct.inductionOn with
      | add u₁ u₂ h₁ h₂ =>
        simp only [map_add, Pi.add_apply] at h₁ h₂ ⊢
        rw [h₁, h₂, add_zero]
      | tmul r b =>
        rw [LinearMap.lTensor_tmul]
        change fwd (r ⊗ₜ[A] Pi.single i b) j = 0
        rw [hfwd_tmul, Pi.single_eq_of_ne (Ne.symm hij), TensorProduct.tmul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  exact RingEquiv.ofBijective fwd ⟨hleft.injective, hright.surjective⟩

/-- Any regular ring of finite presentation over a perfect field is formally smooth. -/
theorem formallySmooth_of_isRegularRing_of_perfectField {k A : Type*} [Field k]
    [PerfectField k] [CommRing A] [Algebra k A] [Algebra.FinitePresentation k A]
    [IsRegularRing A] : Algebra.FormallySmooth k A := by
  rw [← Algebra.smoothLocus_eq_univ_iff, Set.eq_univ_iff_forall]
  intro p
  change Algebra.FormallySmooth k (Localization.AtPrime p.asIdeal)
  have : IsRegularLocalRing (Localization.AtPrime p.asIdeal) :=
    isRegularRing_iff.mp inferInstance p.asIdeal
  have : Algebra.EssFiniteType A (Localization.AtPrime p.asIdeal) :=
    Algebra.EssFiniteType.of_isLocalization _ p.asIdeal.primeCompl
  have : Algebra.EssFiniteType k (Localization.AtPrime p.asIdeal) :=
    Algebra.EssFiniteType.comp k A _
  have : Algebra.FormallySmooth k (IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal)) :=
    TauCeti.formallySmooth_of_perfectField
  exact TauCeti.formallySmooth_of_isRegularLocalRing

/-- For a polynomial ring `k[X]` over a field `k`, the ideal `(X)` is maximal and its prime
localization `k[X]_{(X)}` embeds into `k⟦X⟧` as a faithfully flat local homomorphism. -/
private theorem faithfullyFlat_localization_X_powerSeries (k : Type u) [Field k] :
    let P₀ : Ideal k[X] := Ideal.span {(Polynomial.X : k[X])}
    have : P₀.IsPrime := by
      rw [Ideal.span_singleton_prime Polynomial.X_ne_zero]
      exact Polynomial.prime_X
    let φ : Localization.AtPrime P₀ →+* k⟦X⟧ :=
      IsLocalization.lift (M := P₀.primeCompl)
        (g := Polynomial.coeToPowerSeries.ringHom (R := k))
        (by
          rintro ⟨p, hp⟩
          change IsUnit (p : k⟦X⟧)
          rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
            Polynomial.coeff_coe, isUnit_iff_ne_zero]
          intro h0
          apply hp
          dsimp only [P₀]
          rw [SetLike.mem_coe, Ideal.mem_span_singleton]
          exact Polynomial.X_dvd_iff.mpr h0)
    let : Algebra (Localization.AtPrime P₀) k⟦X⟧ := φ.toAlgebra
    Module.FaithfullyFlat (Localization.AtPrime P₀) k⟦X⟧ := by
  intro P₀ hP₀ φ instAlg
  let S₀ := Localization.AtPrime P₀
  have hS₀_flat : Module.Flat S₀ k⟦X⟧ := by
    have : Module.Flat k[X] k⟦X⟧ := flat_polynomial_powerSeries k
    have : Module.Flat S₀ (S₀ ⊗[k[X]] k⟦X⟧) := inferInstance
    let : Algebra k⟦X⟧ (S₀ ⊗[k[X]] k⟦X⟧) := Algebra.TensorProduct.rightAlgebra
    have hloc : IsLocalization (Algebra.algebraMapSubmonoid k⟦X⟧ P₀.primeCompl)
        (S₀ ⊗[k[X]] k⟦X⟧) :=
      IsLocalization.tensorRight (S := k⟦X⟧) S₀ P₀.primeCompl
    have hunits : Algebra.algebraMapSubmonoid k⟦X⟧ P₀.primeCompl ≤ IsUnit.submonoid k⟦X⟧ := by
      rintro _ ⟨p, hp, rfl⟩
      change IsUnit (p : k⟦X⟧)
      rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
        Polynomial.coeff_coe, isUnit_iff_ne_zero]
      intro h0
      apply hp
      dsimp only [P₀]
      rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      exact Polynomial.X_dvd_iff.mpr h0
    let eU : k⟦X⟧ ≃ₐ[k⟦X⟧] (S₀ ⊗[k[X]] k⟦X⟧) := IsLocalization.atUnits k⟦X⟧ _ hunits
    let eLin : (S₀ ⊗[k[X]] k⟦X⟧) ≃ₗ[S₀] k⟦X⟧ :=
      { toFun := eU.symm
        invFun := eU
        left_inv := eU.apply_symm_apply
        right_inv := eU.symm_apply_apply
        map_add' := eU.symm.map_add
        map_smul' := fun s z ↦ by
          apply eU.injective
          rw [eU.apply_symm_apply, RingHom.id_apply]
          obtain ⟨⟨p, ⟨q, hq⟩⟩, hs⟩ := IsLocalization.surj P₀.primeCompl s
          dsimp only at hs
          have hqU : IsUnit (algebraMap k[X] S₀ q) :=
            IsLocalization.map_units (M := P₀.primeCompl) S₀ ⟨q, hq⟩
          have hqU' : IsUnit (algebraMap S₀ (S₀ ⊗[k[X]] k⟦X⟧) (algebraMap k[X] S₀ q)) :=
            hqU.map (algebraMap S₀ (S₀ ⊗[k[X]] k⟦X⟧))
          apply hqU'.mul_right_cancel
          have h1 : (s • z) * algebraMap S₀ (S₀ ⊗[k[X]] k⟦X⟧) (algebraMap k[X] S₀ q) =
              algebraMap S₀ (S₀ ⊗[k[X]] k⟦X⟧) (algebraMap k[X] S₀ p) * z := by
            rw [Algebra.smul_def (A := S₀ ⊗[k[X]] k⟦X⟧), mul_comm (algebraMap S₀ _ s) z,
              mul_assoc, ← map_mul, hs, mul_comm]
          rw [h1]
          have heU_eq : ∀ f : k⟦X⟧, eU f = (1 : S₀) ⊗ₜ[k[X]] f := fun f ↦
            eU.commutes f
          rw [heU_eq, Algebra.smul_def]
          have hq_φ : φ (algebraMap k[X] S₀ q) = (q : k⟦X⟧) :=
            IsLocalization.lift_eq _ q
          have hp_φ : φ (algebraMap k[X] S₀ p) = (p : k⟦X⟧) :=
            IsLocalization.lift_eq _ p
          have hqs : φ s * (q : k⟦X⟧) = (p : k⟦X⟧) := by
            rw [← hq_φ, ← map_mul, hs, hp_φ]
          have hmul : ((1 : S₀) ⊗ₜ[k[X]] (algebraMap S₀ k⟦X⟧ s * eU.symm z)) *
              algebraMap S₀ (S₀ ⊗[k[X]] k⟦X⟧) (algebraMap k[X] S₀ q) =
              (1 : S₀) ⊗ₜ[k[X]] ((p : k⟦X⟧) * eU.symm z) := by
            change ((1 : S₀) ⊗ₜ[k[X]] (φ s * eU.symm z)) *
                (algebraMap k[X] S₀ q ⊗ₜ[k[X]] (1 : k⟦X⟧)) = _
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
              ← mul_one (algebraMap k[X] S₀ q), ← Algebra.smul_def, TensorProduct.smul_tmul]
            congr 1
            change (q : k⟦X⟧) * (φ s * eU.symm z) = (p : k⟦X⟧) * eU.symm z
            rw [← mul_assoc, mul_comm (q : k⟦X⟧), hqs]
          rw [hmul]
          have hmul2 : algebraMap S₀ (S₀ ⊗[k[X]] k⟦X⟧) (algebraMap k[X] S₀ p) * z =
              (1 : S₀) ⊗ₜ[k[X]] ((p : k⟦X⟧) * eU.symm z) := by
            conv_lhs => rw [← eU.apply_symm_apply z, heU_eq]
            change (algebraMap k[X] S₀ p ⊗ₜ[k[X]] (1 : k⟦X⟧)) *
                ((1 : S₀) ⊗ₜ[k[X]] eU.symm z) = _
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
              ← mul_one (algebraMap k[X] S₀ p), ← Algebra.smul_def, TensorProduct.smul_tmul]
            rfl
          exact hmul2 }
    exact Module.Flat.of_linearEquiv eLin.symm
  have hlocal : IsLocalHom (algebraMap S₀ k⟦X⟧) := by
    constructor
    intro s hs
    obtain ⟨⟨p, ⟨q, hq⟩⟩, hpq⟩ := IsLocalization.surj P₀.primeCompl s
    dsimp only at hpq
    have _hq_unit : IsUnit (algebraMap k[X] S₀ q) :=
      IsLocalization.map_units (M := P₀.primeCompl) S₀ ⟨q, hq⟩
    have hp_unit_ps : IsUnit (p : k⟦X⟧) := by
      have h1 : φ s * (q : k⟦X⟧) = (p : k⟦X⟧) := by
        have hq' : φ (algebraMap k[X] S₀ q) = (q : k⟦X⟧) := IsLocalization.lift_eq _ q
        have hp' : φ (algebraMap k[X] S₀ p) = (p : k⟦X⟧) := IsLocalization.lift_eq _ p
        rw [← hq', ← map_mul, hpq, hp']
      rw [← h1]
      exact hs.mul (by
        rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
          Polynomial.coeff_coe, isUnit_iff_ne_zero]
        intro h0
        apply hq
        dsimp only [P₀]
        rw [SetLike.mem_coe, Ideal.mem_span_singleton]
        exact Polynomial.X_dvd_iff.mpr h0)
    have hp_not_mem : p ∉ P₀ := by
      intro hmem
      rw [Ideal.mem_span_singleton] at hmem
      have h0 : p.coeff 0 = 0 := Polynomial.X_dvd_iff.mp hmem
      rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
        Polynomial.coeff_coe, h0] at hp_unit_ps
      exact not_isUnit_zero hp_unit_ps
    have hp_unit : IsUnit (algebraMap k[X] S₀ p) :=
      IsLocalization.map_units (M := P₀.primeCompl) S₀ ⟨p, hp_not_mem⟩
    have hprod : IsUnit (s * algebraMap k[X] S₀ q) := hpq ▸ hp_unit
    exact isUnit_of_mul_isUnit_left hprod
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

end Helpers

/-! ### 2. Regularity of the Special Fiber at Infinity over a DVR with `ζ_L` -/

/-- Abstract ring equivalence `(V ⧸ (ϖ))⟦X⟧ ⊗[(V ⧸ (ϖ))[X]] ((V ⧸ (ϖ)) ⊗[V] B) ≃+*
(V ⧸ (ϖ)) ⊗[V] (V⟦X⟧ ⊗[V[X]] B)` for any `V[X]`-algebra `B`. -/
private noncomputable def quotientPowerSeriesTensorEquiv {V B : Type u} [CommRing V] [CommRing B]
    [Algebra V B] [Algebra V[X] B] [IsScalarTower V V[X] B] (ϖ : V)
    [Algebra (V ⧸ Ideal.span {ϖ})[X] ((V ⧸ Ideal.span {ϖ}) ⊗[V] B)]
    (hAlgA : algebraMap (V ⧸ Ideal.span {ϖ})[X] ((V ⧸ Ideal.span {ϖ}) ⊗[V] B) =
      Polynomial.eval₂RingHom
        (Algebra.TensorProduct.includeLeftRingHom (R := V) (A := V ⧸ Ideal.span {ϖ}) (B := B))
        ((1 : V ⧸ Ideal.span {ϖ}) ⊗ₜ[V] algebraMap V[X] B Polynomial.X)) :
    (V ⧸ Ideal.span {ϖ})⟦X⟧ ⊗[(V ⧸ Ideal.span {ϖ})[X]] ((V ⧸ Ideal.span {ϖ}) ⊗[V] B) ≃+*
      (V ⧸ Ideal.span {ϖ}) ⊗[V] (V⟦X⟧ ⊗[V[X]] B) := by
  let κ₁ := V ⧸ Ideal.span {ϖ}
  let A := κ₁ ⊗[V] B
  let q : V →+* κ₁ := Ideal.Quotient.mk (Ideal.span {ϖ})
  let fL : κ₁⟦X⟧ →+* κ₁ ⊗[V] (V⟦X⟧ ⊗[V[X]] B) :=
    (Algebra.TensorProduct.map (AlgHom.id V κ₁)
      ({ toRingHom := Algebra.TensorProduct.includeLeftRingHom (R := V[X]) (A := V⟦X⟧) (B := B)
         commutes' := fun _ ↦ rfl } : V⟦X⟧ →ₐ[V] V⟦X⟧ ⊗[V[X]] B)).toRingHom.comp
      (tensorQuotientPowerSeriesPrincipalEquiv ϖ).symm.toRingHom
  let fR : A →+* κ₁ ⊗[V] (V⟦X⟧ ⊗[V[X]] B) :=
    (Algebra.TensorProduct.map (AlgHom.id V κ₁)
      ({ toRingHom :=
          (Algebra.TensorProduct.includeRight (R := V[X]) (A := V⟦X⟧) (B := B)).toRingHom
         commutes' := fun v ↦ by
           change (1 : V⟦X⟧) ⊗ₜ[V[X]] algebraMap V B v =
             (PowerSeries.C v : V⟦X⟧) ⊗ₜ[V[X]] (1 : B)
           rw [IsScalarTower.algebraMap_apply V V[X] B, ← mul_one (algebraMap V[X] B _),
             ← Algebra.smul_def, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
           change ((Polynomial.C v : V[X]) : V⟦X⟧) ⊗ₜ[V[X]] (1 : B) = _
           rw [Polynomial.coe_C] } :
        B →ₐ[V] V⟦X⟧ ⊗[V[X]] B)).toRingHom
  have hfL_tmul : ∀ (c : V) (s : V⟦X⟧),
      fL (PowerSeries.C (q c) * PowerSeries.map q s) =
        q c ⊗ₜ[V] (s ⊗ₜ[V[X]] (1 : B)) := fun c s ↦ by
    have h1 := tensorQuotientPowerSeriesPrincipalEquiv_tmul ϖ c s
    rw [← h1]
    simp only [fL, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.symm_apply_apply]
    exact Algebra.TensorProduct.map_tmul _ _ _ _
  let _ : CommRing (κ₁ ⊗[V] (V⟦X⟧ ⊗[V[X]] B)) := Algebra.TensorProduct.instCommRing
  let _ : Semiring (κ₁ ⊗[V] (V⟦X⟧ ⊗[V[X]] B)) := Algebra.TensorProduct.instSemiring
  have hcommF : fL.comp (algebraMap κ₁[X] κ₁⟦X⟧) = fR.comp (algebraMap κ₁[X] A) := by
    rw [hAlgA]
    apply Polynomial.ringHom_ext
    · intro c
      obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective c
      have hL : fL (algebraMap κ₁[X] κ₁⟦X⟧ (Polynomial.C (q v))) =
          q v ⊗ₜ[V] ((1 : V⟦X⟧) ⊗ₜ[V[X]] (1 : B)) := by
        have h1 : algebraMap κ₁[X] κ₁⟦X⟧ (Polynomial.C (q v)) =
            PowerSeries.C (q v) * PowerSeries.map q 1 := by
          rw [map_one, mul_one]
          exact Polynomial.coe_C (q v)
        rw [h1, hfL_tmul]
      rw [RingHom.comp_apply fL, RingHom.comp_apply fR, hL]
      change q v ⊗ₜ[V] ((1 : V⟦X⟧) ⊗ₜ[V[X]] (1 : B)) =
        fR (Polynomial.eval₂ (Algebra.TensorProduct.includeLeftRingHom (R := V) (A := κ₁) (B := B))
          ((1 : κ₁) ⊗ₜ[V] algebraMap V[X] B Polynomial.X) (Polynomial.C (q v)))
      rw [Polynomial.eval₂_C]
      change q v ⊗ₜ[V] ((1 : V⟦X⟧) ⊗ₜ[V[X]] (1 : B)) = fR (q v ⊗ₜ[V] (1 : B))
      exact (show fR (q v ⊗ₜ[V] (1 : B)) = q v ⊗ₜ[V] ((1 : V⟦X⟧) ⊗ₜ[V[X]] (1 : B)) from
        (Algebra.TensorProduct.map_tmul _ _ _ _).trans rfl).symm
    · have hL : fL (algebraMap κ₁[X] κ₁⟦X⟧ Polynomial.X) =
          (1 : κ₁) ⊗ₜ[V] ((PowerSeries.X : V⟦X⟧) ⊗ₜ[V[X]] (1 : B)) := by
        have h1 : algebraMap κ₁[X] κ₁⟦X⟧ Polynomial.X =
            PowerSeries.C (q 1) * PowerSeries.map q PowerSeries.X := by
          rw [map_one, map_one, one_mul, PowerSeries.map_X]
          exact Polynomial.coe_X
        rw [h1, hfL_tmul, map_one]
      rw [RingHom.comp_apply fL, RingHom.comp_apply fR, hL]
      change (1 : κ₁) ⊗ₜ[V] ((PowerSeries.X : V⟦X⟧) ⊗ₜ[V[X]] (1 : B)) =
        fR (Polynomial.eval₂ (Algebra.TensorProduct.includeLeftRingHom (R := V) (A := κ₁) (B := B))
          ((1 : κ₁) ⊗ₜ[V] algebraMap V[X] B Polynomial.X) Polynomial.X)
      rw [Polynomial.eval₂_X]
      have hR : fR ((1 : κ₁) ⊗ₜ[V] algebraMap V[X] B Polynomial.X) =
          (1 : κ₁) ⊗ₜ[V] ((1 : V⟦X⟧) ⊗ₜ[V[X]] algebraMap V[X] B Polynomial.X) :=
        (Algebra.TensorProduct.map_tmul _ _ _ _).trans rfl
      rw [hR]
      congr 1
      rw [← mul_one (algebraMap V[X] B Polynomial.X), ← Algebra.smul_def,
        ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      change ((PowerSeries.X : V⟦X⟧) ⊗ₜ[V[X]] (1 : B)) =
        ((Polynomial.X : V[X]) : V⟦X⟧) ⊗ₜ[V[X]] (1 : B)
      rw [Polynomial.coe_X]
  let fwd : κ₁⟦X⟧ ⊗[κ₁[X]] A →+* κ₁ ⊗[V] (V⟦X⟧ ⊗[V[X]] B) :=
    ringHomTensorLift fL fR hcommF
  let _ : CommSemiring κ₁[X] := inferInstance
  let _ : Module κ₁[X] A := Algebra.toModule
  let _ : Module κ₁[X] κ₁⟦X⟧ := Algebra.toModule
  let _ : CommRing (κ₁⟦X⟧ ⊗[κ₁[X]] A) := Algebra.TensorProduct.instCommRing
  let _ : Semiring (κ₁⟦X⟧ ⊗[κ₁[X]] A) := Algebra.TensorProduct.instSemiring
  let gMidL : V⟦X⟧ →+* κ₁⟦X⟧ ⊗[κ₁[X]] A :=
    (Algebra.TensorProduct.includeLeftRingHom (R := κ₁[X]) (A := κ₁⟦X⟧) (B := A)).comp
      (PowerSeries.map q)
  let gMidR : B →+* κ₁⟦X⟧ ⊗[κ₁[X]] A :=
    (Algebra.TensorProduct.includeRight (R := κ₁[X]) (A := κ₁⟦X⟧) (B := A)).toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := V) (A := κ₁) (B := B)).toRingHom
  have hqv : ∀ v : V, PowerSeries.C (q v) ⊗ₜ[κ₁[X]] (1 : A) =
      (1 : κ₁⟦X⟧) ⊗ₜ[κ₁[X]] (q v ⊗ₜ[V] (1 : B)) := fun v ↦ by
    have h2 : q v ⊗ₜ[V] (1 : B) = algebraMap κ₁[X] A (Polynomial.C (q v)) := by
      rw [hAlgA]
      change q v ⊗ₜ[V] (1 : B) = Polynomial.eval₂
        (Algebra.TensorProduct.includeLeftRingHom (R := V) (A := κ₁) (B := B))
        ((1 : κ₁) ⊗ₜ[V] algebraMap V[X] B Polynomial.X) (Polynomial.C (q v))
      rw [Polynomial.eval₂_C]
      rfl
    rw [h2, ← mul_one (algebraMap κ₁[X] A (Polynomial.C (q v))), ← Algebra.smul_def,
      ← TensorProduct.smul_tmul (R := κ₁[X]), Algebra.smul_def, mul_one]
    change PowerSeries.C (q v) ⊗ₜ[κ₁[X]] (1 : A) =
      ((Polynomial.C (q v) : κ₁[X]) : κ₁⟦X⟧) ⊗ₜ[κ₁[X]] (1 : A)
    rw [Polynomial.coe_C]
  have hcommMid : gMidL.comp (algebraMap V[X] V⟦X⟧) = gMidR.comp (algebraMap V[X] B) := by
    apply Polynomial.ringHom_ext
    · intro v
      simp only [RingHom.comp_apply, gMidL, gMidR, Algebra.TensorProduct.includeLeftRingHom_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
      have hL : PowerSeries.map q ((Polynomial.C v : V[X]) : V⟦X⟧) = PowerSeries.C (q v) := by
        rw [Polynomial.coe_C, PowerSeries.map_C]
      have hR : algebraMap V[X] B (Polynomial.C v) = algebraMap V B v :=
        (IsScalarTower.algebraMap_apply V V[X] B v).symm
      change PowerSeries.map q ((Polynomial.C v : V[X]) : V⟦X⟧) ⊗ₜ[κ₁[X]] (1 : A) =
        (1 : κ₁⟦X⟧) ⊗ₜ[κ₁[X]] ((1 : κ₁) ⊗ₜ[V] algebraMap V[X] B (Polynomial.C v))
      rw [hL, hR]
      have h1 : (1 : κ₁) ⊗ₜ[V] algebraMap V B v = q v ⊗ₜ[V] (1 : B) := by
        rw [← mul_one (algebraMap V B v), ← Algebra.smul_def, ← TensorProduct.smul_tmul,
          Algebra.smul_def, mul_one]
        rfl
      rw [h1]
      exact hqv v
    · simp only [RingHom.comp_apply, gMidL, gMidR, Algebra.TensorProduct.includeLeftRingHom_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
      change PowerSeries.map q ((Polynomial.X : V[X]) : V⟦X⟧) ⊗ₜ[κ₁[X]] (1 : A) =
        (1 : κ₁⟦X⟧) ⊗ₜ[κ₁[X]] ((1 : κ₁) ⊗ₜ[V] algebraMap V[X] B Polynomial.X)
      rw [Polynomial.coe_X, PowerSeries.map_X]
      have h2 : (1 : κ₁) ⊗ₜ[V] algebraMap V[X] B Polynomial.X =
          algebraMap κ₁[X] A Polynomial.X := by
        rw [hAlgA]
        change _ = Polynomial.eval₂
          (Algebra.TensorProduct.includeLeftRingHom (R := V) (A := κ₁) (B := B))
          ((1 : κ₁) ⊗ₜ[V] algebraMap V[X] B Polynomial.X) Polynomial.X
        rw [Polynomial.eval₂_X]
      rw [h2, ← mul_one (algebraMap κ₁[X] A Polynomial.X), ← Algebra.smul_def,
        ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      change (PowerSeries.X : κ₁⟦X⟧) ⊗ₜ[κ₁[X]] (1 : A) =
        ((Polynomial.X : κ₁[X]) : κ₁⟦X⟧) ⊗ₜ[κ₁[X]] (1 : A)
      rw [Polynomial.coe_X]
  let gMid : V⟦X⟧ ⊗[V[X]] B →+* κ₁⟦X⟧ ⊗[κ₁[X]] A :=
    ringHomTensorLift gMidL gMidR hcommMid
  let gL : κ₁ →+* κ₁⟦X⟧ ⊗[κ₁[X]] A :=
    (Algebra.TensorProduct.includeLeftRingHom (R := κ₁[X]) (A := κ₁⟦X⟧) (B := A)).comp
      PowerSeries.C
  have hcommB : gL.comp (algebraMap V κ₁) = gMid.comp (algebraMap V (V⟦X⟧ ⊗[V[X]] B)) := by
    ext v
    simp only [RingHom.comp_apply, gL, Algebra.TensorProduct.includeLeftRingHom_apply]
    change PowerSeries.C (q v) ⊗ₜ[κ₁[X]] (1 : A) =
      gMid ((PowerSeries.C v : V⟦X⟧) ⊗ₜ[V[X]] (1 : B))
    rw [ringHomTensorLift_tmul]
    simp only [gMidL, gMidR, RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply,
      PowerSeries.map_C, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rfl
  let bwd : κ₁ ⊗[V] (V⟦X⟧ ⊗[V[X]] B) →+* κ₁⟦X⟧ ⊗[κ₁[X]] A :=
    ringHomTensorLift gL gMid hcommB
  refine RingEquiv.ofRingHom fwd bwd ?_ ?_
  · refine RingHom.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ =>
      simp only [RingHom.comp_apply, RingHom.id_apply, map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
    | tmul c w =>
      obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective c
      induction w using TensorProduct.inductionOn with
      | add w₁ w₂ h₁ h₂ =>
        rw [TensorProduct.tmul_add, map_add, RingHom.id_apply]
        simpa [RingHom.id_apply] using congrArg₂ (· + ·) h₁ h₂
      | tmul s b =>
        simp only [RingHom.comp_apply, RingHom.id_apply, bwd, ringHomTensorLift_tmul, gL, gMid,
          gMidL, gMidR, Algebra.TensorProduct.includeLeftRingHom_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply, map_mul]
        have h1 : fwd ((PowerSeries.C (q v) ⊗ₜ[κ₁[X]] (1 : A)) *
            (PowerSeries.map q s ⊗ₜ[κ₁[X]] (1 : A))) = q v ⊗ₜ[V] (s ⊗ₜ[V[X]] (1 : B)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ringHomTensorLift_tmul, map_one,
            mul_one, hfL_tmul]
        have h2 : fwd ((1 : κ₁⟦X⟧) ⊗ₜ[κ₁[X]] ((1 : κ₁) ⊗ₜ[V] b)) =
            (1 : κ₁) ⊗ₜ[V] ((1 : V⟦X⟧) ⊗ₜ[V[X]] b) := by
          rw [ringHomTensorLift_tmul, map_one, one_mul]
          exact (Algebra.TensorProduct.map_tmul _ _ _ _).trans rfl
        rw [← mul_assoc, ← map_mul, h1, h2, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  · refine RingHom.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ =>
      simp only [RingHom.comp_apply, RingHom.id_apply, map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
    | tmul s a =>
      obtain ⟨s₀, rfl⟩ := PowerSeries.map_surjective q Ideal.Quotient.mk_surjective s
      induction a using TensorProduct.inductionOn with
      | add a₁ a₂ h₁ h₂ =>
        rw [TensorProduct.tmul_add, map_add, RingHom.id_apply]
        simpa [RingHom.id_apply] using congrArg₂ (· + ·) h₁ h₂
      | tmul c b =>
        obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective c
        change bwd (ringHomTensorLift fL fR hcommF
          (PowerSeries.map q s₀ ⊗ₜ[κ₁[X]] (q v ⊗ₜ[V] b))) =
          PowerSeries.map q s₀ ⊗ₜ[κ₁[X]] (q v ⊗ₜ[V] b)
        rw [ringHomTensorLift_tmul, map_mul]
        have hfL1 : fL (PowerSeries.map q s₀) = (1 : κ₁) ⊗ₜ[V] (s₀ ⊗ₜ[V[X]] (1 : B)) := by
          have h := hfL_tmul 1 s₀
          simpa using h
        have hfR1 : fR (q v ⊗ₜ[V] b) = q v ⊗ₜ[V] ((1 : V⟦X⟧) ⊗ₜ[V[X]] b) :=
          (Algebra.TensorProduct.map_tmul _ _ _ _).trans rfl
        rw [hfL1, hfR1]
        dsimp only [bwd, gMid]
        rw [ringHomTensorLift_tmul, ringHomTensorLift_tmul, map_one, one_mul,
          ringHomTensorLift_tmul, ringHomTensorLift_tmul, map_one, mul_one, map_one, one_mul]
        simp only [gL, gMidL, gMidR, RingHom.comp_apply,
          Algebra.TensorProduct.includeLeftRingHom_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Algebra.TensorProduct.includeRight_apply]
        have hprod1 : (PowerSeries.C (q v) ⊗ₜ[κ₁[X]] (1 : A)) *
            ((1 : κ₁⟦X⟧) ⊗ₜ[κ₁[X]] ((1 : κ₁) ⊗ₜ[V] b)) =
            (1 : κ₁⟦X⟧) ⊗ₜ[κ₁[X]] (q v ⊗ₜ[V] b) := by
          rw [hqv v, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
          congr 1
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        have hprod2 : (PowerSeries.map q s₀ ⊗ₜ[κ₁[X]] (1 : A)) *
            ((1 : κ₁⟦X⟧) ⊗ₜ[κ₁[X]] (q v ⊗ₜ[V] b)) =
            PowerSeries.map q s₀ ⊗ₜ[κ₁[X]] (q v ⊗ₜ[V] b) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [hprod1, hprod2]

section SpecialFiberRegular

variable {V K₁ : Type u} [CommRing V] [Field K₁] [Algebra V K₁]
  [IsDomain V] [IsDiscreteValuationRing V] [IsFractionRing V K₁] [CharZero K₁]
  {L : ℕ} [NeZero L]

/-- Tensoring the formal completion at infinity with `κ₁ = V ⧸ (ϖ)` identifies
`κ₁⟦X⟧ ⊗[κ₁[X]] (κ₁ ⊗[V] Y1InfRing V K₁ L)` with a finite product `ι → κ₁⟦X⟧`. -/
private theorem exists_residueField_tensor_y1InfRing_powerSeries_equiv (ζ : V) (h4 : 4 ≤ L)
    (hLV : IsUnit (L : V)) (hζ : IsPrimitiveRoot ζ L) [IsDomain (Y1CoordRing K₁ L)] (ϖ : V)
    [Algebra (V ⧸ Ideal.span {ϖ})[X] ((V ⧸ Ideal.span {ϖ}) ⊗[V] Y1InfRing V K₁ L)]
    (hAlgA : algebraMap (V ⧸ Ideal.span {ϖ})[X] ((V ⧸ Ideal.span {ϖ}) ⊗[V] Y1InfRing V K₁ L) =
      Polynomial.eval₂RingHom
        (Algebra.TensorProduct.includeLeftRingHom (R := V) (A := V ⧸ Ideal.span {ϖ})
          (B := Y1InfRing V K₁ L))
        ((1 : V ⧸ Ideal.span {ϖ}) ⊗ₜ[V] y1InfT V K₁ L)) :
    ∃ (ι : Type) (_ : Fintype ι),
      Nonempty ((V ⧸ Ideal.span {ϖ})⟦X⟧ ⊗[(V ⧸ Ideal.span {ϖ})[X]]
        ((V ⧸ Ideal.span {ϖ}) ⊗[V] Y1InfRing V K₁ L) ≃+* (ι → (V ⧸ Ideal.span {ϖ})⟦X⟧)) := by
  let κ₁ := V ⧸ Ideal.span {ϖ}
  let B := Y1InfRing V K₁ L
  let : Algebra V[X] B := (y1InfPolyHom V K₁ L).toRingHom.toAlgebra
  have hAlg : algebraMap V[X] B = (y1InfPolyHom V K₁ L).toRingHom := rfl
  have : IsScalarTower V V[X] B := IsScalarTower.of_algebraMap_eq fun v ↦ by
    change algebraMap V B v = y1InfPolyHom V K₁ L (Polynomial.C v)
    exact ((y1InfPolyHom V K₁ L).commutes v).symm
  obtain ⟨ι, hfin, ePi, hePi⟩ :=
    exists_y1InfRing_tensor_powerSeries_equiv_pi (V := V) (K₁ := K₁) ζ h4 hLV hζ hAlg
  have hePi_V : ∀ v : V, ePi (algebraMap V (V⟦X⟧ ⊗[V[X]] B) v) = algebraMap V (ι → V⟦X⟧) v := by
    intro v
    funext i
    exact hePi v i
  let ePiAlg : (V⟦X⟧ ⊗[V[X]] B) ≃ₐ[V] (ι → V⟦X⟧) := { ePi with commutes' := hePi_V }
  let e1 : κ₁ ⊗[V] (V⟦X⟧ ⊗[V[X]] B) ≃+* κ₁ ⊗[V] (ι → V⟦X⟧) :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := V) (A₁ := κ₁)) ePiAlg).toRingEquiv
  let e2 : κ₁ ⊗[V] (ι → V⟦X⟧) ≃+* (ι → κ₁ ⊗[V] V⟦X⟧) := piScalarRight_ringEquiv
  let e3 : (ι → κ₁ ⊗[V] V⟦X⟧) ≃+* (ι → κ₁⟦X⟧) :=
    RingEquiv.piCongrRight fun _ ↦ tensorQuotientPowerSeriesPrincipalEquiv ϖ
  let eRHS : κ₁ ⊗[V] (V⟦X⟧ ⊗[V[X]] B) ≃+* (ι → κ₁⟦X⟧) := (e1.trans e2).trans e3
  have hAlgA' : algebraMap κ₁[X] (κ₁ ⊗[V] B) =
      Polynomial.eval₂RingHom
        (Algebra.TensorProduct.includeLeftRingHom (R := V) (A := κ₁) (B := B))
        ((1 : κ₁) ⊗ₜ[V] algebraMap V[X] B Polynomial.X) := by
    rw [hAlgA]
    congr 2
    exact (y1InfPolyHom_X V K₁ L).symm
  let eLHS : κ₁⟦X⟧ ⊗[κ₁[X]] (κ₁ ⊗[V] B) ≃+* κ₁ ⊗[V] (V⟦X⟧ ⊗[V[X]] B) :=
    quotientPowerSeriesTensorEquiv ϖ hAlgA'
  exact ⟨ι, hfin, ⟨eLHS.trans eRHS⟩⟩

private theorem isRegularLocalRing_atPrime_of_away_regular {R₀ : Type u} [CommRing R₀]
    (tA : R₀) (𝔮 : Ideal R₀) [𝔮.IsPrime] (ht : tA ∈ 𝔮.primeCompl)
    (hreg_At : IsRegularRing (Localization.Away tA)) :
    IsRegularLocalRing (Localization.AtPrime 𝔮) := by
  let φ : Localization.Away tA →+* Localization.AtPrime 𝔮 :=
    IsLocalization.Away.lift tA (g := algebraMap R₀ (Localization.AtPrime 𝔮))
      (IsLocalization.map_units (M := 𝔮.primeCompl) (Localization.AtPrime 𝔮) ⟨tA, ht⟩)
  let _ : Algebra (Localization.Away tA) (Localization.AtPrime 𝔮) := φ.toAlgebra
  have : IsScalarTower R₀ (Localization.Away tA) (Localization.AtPrime 𝔮) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (IsLocalization.Away.lift_eq tA _ a).symm
  have _hloc_q : IsLocalization
      (Algebra.algebraMapSubmonoid (Localization.Away tA) 𝔮.primeCompl)
      (Localization.AtPrime 𝔮) :=
    IsLocalization.isLocalization_of_submonoid_le
      (Localization.Away tA) (Localization.AtPrime 𝔮) (Submonoid.powers tA) 𝔮.primeCompl
      (by rintro _ ⟨n, rfl⟩; exact 𝔮.primeCompl.pow_mem ht n)
  have _hreg_q : IsRegularRing (Localization.AtPrime 𝔮) :=
    TauCeti.IsRegularRing.of_isLocalization
      (Algebra.algebraMapSubmonoid (Localization.Away tA) 𝔮.primeCompl) _
  exact IsRegularLocalRing.of_isRegularRing_of_isLocalRing _

omit [CharZero K₁] in
private theorem isRegularRing_away_tA_of_isUnit_L (h4 : 4 ≤ L) (hLV : IsUnit (L : V))
    [IsDomain (Y1CoordRing K₁ L)] (ϖ : V) (hϖ : Irreducible ϖ) :
    IsRegularRing (Localization.Away ((1 : V ⧸ Ideal.span {ϖ}) ⊗ₜ[V] y1InfT V K₁ L)) := by
  classical
  let κ₁ := V ⧸ Ideal.span {ϖ}
  let q : V →+* κ₁ := Ideal.Quotient.mk (Ideal.span {ϖ})
  have _hmax : (Ideal.span {ϖ}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hϖ
  let : Field κ₁ := Ideal.Quotient.field (Ideal.span {ϖ})
  let B := Y1InfRing V K₁ L
  let A := κ₁ ⊗[V] B
  let tA : A := (1 : κ₁) ⊗ₜ[V] y1InfT V K₁ L
  have hLκ₁ : IsUnit (L : κ₁) := by simpa [map_natCast] using hLV.map q
  have : Algebra.Smooth κ₁ (Y1CoordRing κ₁ L) := smooth_y1CoordRing_of_isUnit κ₁ L h4 hLκ₁
  have : IsRegularRing (Y1CoordRing κ₁ L) := TauCeti.IsRegularRing.of_smooth (R := κ₁)
  have hreg_Y : IsRegularRing (Localization.Away (y1JInvariant κ₁ L)) :=
    TauCeti.IsRegularRing.of_isLocalization (Submonoid.powers (y1JInvariant κ₁ L)) _
  let eB_loc : Localization.Away tA ≃+* κ₁ ⊗[V] Localization.Away (y1InfT V K₁ L) := by
    let : Algebra A (κ₁ ⊗[V] Localization.Away (y1InfT V K₁ L)) :=
      (Algebra.TensorProduct.map (AlgHom.id V κ₁)
        (IsScalarTower.toAlgHom V B (Localization.Away (y1InfT V K₁ L)))).toRingHom.toAlgebra
    have hloc : IsLocalization.Away tA (κ₁ ⊗[V] Localization.Away (y1InfT V K₁ L)) := by
      let : Algebra B A := Algebra.TensorProduct.rightAlgebra
      have hsub : Algebra.algebraMapSubmonoid A (Submonoid.powers (y1InfT V K₁ L)) =
          Submonoid.powers tA := by
        ext x
        constructor
        · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
          refine ⟨n, ?_⟩
          change ((1 : κ₁) ⊗ₜ[V] y1InfT V K₁ L) ^ n = (1 : κ₁) ⊗ₜ[V] (y1InfT V K₁ L ^ n)
          induction n with
          | zero => rw [pow_zero, pow_zero]; rfl
          | succ k ih => rw [pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, one_mul, pow_succ]
        · rintro ⟨n, rfl⟩
          refine ⟨y1InfT V K₁ L ^ n, ⟨n, rfl⟩, ?_⟩
          change (1 : κ₁) ⊗ₜ[V] (y1InfT V K₁ L ^ n) = ((1 : κ₁) ⊗ₜ[V] y1InfT V K₁ L) ^ n
          induction n with
          | zero => rw [pow_zero, pow_zero]; rfl
          | succ k ih =>
            rw [pow_succ (a := y1InfT V K₁ L), pow_succ (a := (1 : κ₁) ⊗ₜ[V] y1InfT V K₁ L),
              ← ih, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      have h1 : IsLocalization (Algebra.algebraMapSubmonoid A (Submonoid.powers (y1InfT V K₁ L)))
          (κ₁ ⊗[V] Localization.Away (y1InfT V K₁ L)) :=
        isLocalization_tensorLeft (R := V) (C := κ₁) (B := B)
          (S := Localization.Away (y1InfT V K₁ L)) (Submonoid.powers (y1InfT V K₁ L))
      rwa [hsub] at h1
    exact (IsLocalization.algEquiv (Submonoid.powers tA)
      (Localization.Away tA) (κ₁ ⊗[V] Localization.Away (y1InfT V K₁ L))).toRingEquiv
  let eGL : κ₁ ⊗[V] Localization.Away (y1InfT V K₁ L) ≃+*
      κ₁ ⊗[V] Localization.Away (y1JInvariant V L) :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := V) (A₁ := κ₁))
      (y1InfAwayEquiv V K₁ L h4 hLV)).toRingEquiv
  let eY_loc : κ₁ ⊗[V] Localization.Away (y1JInvariant V L) ≃+*
      Localization.Away (y1JInvariant κ₁ L) := by
    let Y := Y1CoordRing V L
    let eBC := y1CoordRingBaseChangeEquiv V κ₁ L h4 hLV
    let : Algebra (Y1CoordRing κ₁ L) (κ₁ ⊗[V] Localization.Away (y1JInvariant V L)) :=
      ((Algebra.TensorProduct.map (AlgHom.id V κ₁)
        (IsScalarTower.toAlgHom V Y (Localization.Away (y1JInvariant V L)))).toRingHom.comp
        eBC.symm.toRingHom).toAlgebra
    have hloc : IsLocalization.Away (y1JInvariant κ₁ L)
        (κ₁ ⊗[V] Localization.Away (y1JInvariant V L)) := by
      let jA : κ₁ ⊗[V] Y := (1 : κ₁) ⊗ₜ[V] y1JInvariant V L
      have hjA : eBC jA = y1JInvariant κ₁ L := by
        dsimp only [eBC, jA]
        rw [y1CoordRingBaseChangeEquiv_tmul, map_one, one_mul, y1CoordRingMap_y1JInvariant]
      let : Algebra Y (κ₁ ⊗[V] Y) := Algebra.TensorProduct.rightAlgebra
      have hsub : Algebra.algebraMapSubmonoid (κ₁ ⊗[V] Y) (Submonoid.powers (y1JInvariant V L)) =
          Submonoid.powers jA := by
        ext x
        constructor
        · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
          refine ⟨n, ?_⟩
          change ((1 : κ₁) ⊗ₜ[V] y1JInvariant V L) ^ n = (1 : κ₁) ⊗ₜ[V] (y1JInvariant V L ^ n)
          induction n with
          | zero => rw [pow_zero, pow_zero]; rfl
          | succ k ih => rw [pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, one_mul, pow_succ]
        · rintro ⟨n, rfl⟩
          refine ⟨y1JInvariant V L ^ n, ⟨n, rfl⟩, ?_⟩
          change (1 : κ₁) ⊗ₜ[V] (y1JInvariant V L ^ n) = ((1 : κ₁) ⊗ₜ[V] y1JInvariant V L) ^ n
          induction n with
          | zero => rw [pow_zero, pow_zero]; rfl
          | succ k ih =>
            rw [pow_succ (a := y1JInvariant V L), pow_succ (a := (1 : κ₁) ⊗ₜ[V] y1JInvariant V L),
              ← ih, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      let : Algebra (κ₁ ⊗[V] Y) (κ₁ ⊗[V] Localization.Away (y1JInvariant V L)) :=
        (Algebra.TensorProduct.map (AlgHom.id V κ₁)
          (IsScalarTower.toAlgHom V Y (Localization.Away (y1JInvariant V L)))).toRingHom.toAlgebra
      have _h2 : IsLocalization.Away jA (κ₁ ⊗[V] Localization.Away (y1JInvariant V L)) := by
        have h1 : IsLocalization
            (Algebra.algebraMapSubmonoid (κ₁ ⊗[V] Y) (Submonoid.powers (y1JInvariant V L)))
            (κ₁ ⊗[V] Localization.Away (y1JInvariant V L)) :=
          isLocalization_tensorLeft (R := V) (C := κ₁) (B := Y)
            (S := Localization.Away (y1JInvariant V L)) (Submonoid.powers (y1JInvariant V L))
        rwa [hsub] at h1
      refine ⟨⟨?_, ?_, ?_⟩⟩
      · rintro ⟨_, n, rfl⟩
        have hu : IsUnit (algebraMap (κ₁ ⊗[V] Y)
            (κ₁ ⊗[V] Localization.Away (y1JInvariant V L)) (jA ^ n)) :=
          IsLocalization.map_units (M := Submonoid.powers jA) _ ⟨jA ^ n, n, rfl⟩
        simpa [RingHom.algebraMap_toAlgebra, ← hjA, map_pow] using hu
      · intro z
        obtain ⟨⟨u, ⟨_, n, rfl⟩⟩, hu⟩ := IsLocalization.surj (Submonoid.powers jA) z
        refine ⟨⟨eBC u, ⟨y1JInvariant κ₁ L ^ n, n, rfl⟩⟩, ?_⟩
        simpa [RingHom.algebraMap_toAlgebra, ← hjA, map_pow] using hu
      · intro x y hxy
        have h1' : algebraMap (κ₁ ⊗[V] Y) (κ₁ ⊗[V] Localization.Away (y1JInvariant V L))
            (eBC.symm x) =
            algebraMap (κ₁ ⊗[V] Y) (κ₁ ⊗[V] Localization.Away (y1JInvariant V L))
              (eBC.symm y) := hxy
        obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
          (IsLocalization.eq_iff_exists (Submonoid.powers jA) _).mp h1'
        refine ⟨⟨y1JInvariant κ₁ L ^ n, n, rfl⟩, ?_⟩
        have h2' := congrArg eBC hn
        simpa [map_mul, map_pow, hjA] using h2'
    exact (IsLocalization.algEquiv (Submonoid.powers (y1JInvariant κ₁ L))
      (κ₁ ⊗[V] Localization.Away (y1JInvariant V L))
      (Localization.Away (y1JInvariant κ₁ L))).toRingEquiv
  exact IsRegularRing.of_ringEquiv ((eB_loc.trans eGL).trans eY_loc).symm

/-- **Regularity of the special fiber at infinity**: over a discrete valuation ring `V` with
char-0 fraction field `K₁`, `IsUnit (L : V)` (`4 ≤ L`), primitive `L`-th root of unity `ζ : V`,
and uniformizer `ϖ`, the special fiber `(V ⧸ (ϖ)) ⊗[V] Y1InfRing V K₁ L` is a regular ring. -/
theorem isRegularRing_residueField_tensor_y1InfRing (ζ : V) (h4 : 4 ≤ L) (hLV : IsUnit (L : V))
    (hζ : IsPrimitiveRoot ζ L) [IsDomain (Y1CoordRing K₁ L)] (ϖ : V) (hϖ : Irreducible ϖ) :
    IsRegularRing ((V ⧸ Ideal.span {ϖ}) ⊗[V] Y1InfRing V K₁ L) := by
  classical
  let κ₁ := V ⧸ Ideal.span {ϖ}
  let q : V →+* κ₁ := Ideal.Quotient.mk (Ideal.span {ϖ})
  have hmax : (Ideal.span {ϖ}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hϖ
  let : Field κ₁ := Ideal.Quotient.field (Ideal.span {ϖ})
  let B := Y1InfRing V K₁ L
  let A := κ₁ ⊗[V] B
  let : Algebra V[X] B := (y1InfPolyHom V K₁ L).toRingHom.toAlgebra
  have hAlg : algebraMap V[X] B = (y1InfPolyHom V K₁ L).toRingHom := rfl
  have : IsScalarTower V V[X] B := IsScalarTower.of_algebraMap_eq fun v ↦ by
    change algebraMap V B v = y1InfPolyHom V K₁ L (Polynomial.C v)
    exact ((y1InfPolyHom V K₁ L).commutes v).symm
  have : Module.Finite V[X] B := finite_y1InfRing V K₁ L h4 hLV hAlg
  let φPoly : κ₁[X] →+* A :=
    Polynomial.eval₂RingHom (Algebra.TensorProduct.includeLeftRingHom (R := V) (A := κ₁) (B := B))
      ((1 : κ₁) ⊗ₜ[V] y1InfT V K₁ L)
  let : Algebra κ₁[X] A := φPoly.toAlgebra
  -- `A` is Noetherian since it is finite over `κ₁[X]`
  have hA_fin : Module.Finite κ₁[X] A := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := V[X]) (M := B)
    refine ⟨⟨s.image (fun b : B ↦ (1 : κ₁) ⊗ₜ[V] b), ?_⟩⟩
    rw [eq_top_iff]
    rintro a -
    induction a using TensorProduct.inductionOn with
    | add a₁ a₂ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
    | tmul c b =>
      have hcb : c ⊗ₜ[V] b = (Polynomial.C c : κ₁[X]) • ((1 : κ₁) ⊗ₜ[V] b) := by
        change c ⊗ₜ[V] b = φPoly (Polynomial.C c) * ((1 : κ₁) ⊗ₜ[V] b)
        simp only [φPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        change c ⊗ₜ[V] b = (c ⊗ₜ[V] (1 : B)) * ((1 : κ₁) ⊗ₜ[V] b)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hcb]
      refine Submodule.smul_mem _ (Polynomial.C c) ?_
      have hb : b ∈ Submodule.span V[X] (s : Set B) := hs.symm ▸ Submodule.mem_top
      refine Submodule.span_induction (fun x hx ↦ Submodule.subset_span (by aesop))
        (by rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _)
        (fun x y _ _ hx hy ↦ by rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ hx hy)
        (fun p x _ hx ↦ ?_) hb
      have hsmul : (1 : κ₁) ⊗ₜ[V] (p • x) = (p.map q) • ((1 : κ₁) ⊗ₜ[V] x) := by
        change (1 : κ₁) ⊗ₜ[V] (y1InfPolyHom V K₁ L p * x) = φPoly (p.map q) * ((1 : κ₁) ⊗ₜ[V] x)
        have hφp : φPoly (p.map q) = (1 : κ₁) ⊗ₜ[V] y1InfPolyHom V K₁ L p := by
          induction p using Polynomial.induction_on' with
          | add p₁ p₂ h₁ h₂ =>
            rw [Polynomial.map_add, map_add, map_add, TensorProduct.tmul_add, h₁, h₂]
          | monomial n v =>
            rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
              ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
            simp only [φPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
              y1InfPolyHom_X]
            have hC : y1InfPolyHom V K₁ L (Polynomial.C v) = algebraMap V B v :=
              (y1InfPolyHom V K₁ L).commutes v
            rw [hC, ← Algebra.smul_def]
            have hpow : ((1 : κ₁) ⊗ₜ[V] y1InfT V K₁ L) ^ n =
                (1 : κ₁) ⊗ₜ[V] (y1InfT V K₁ L ^ n) := by
              induction n with
              | zero => rw [pow_zero, pow_zero]; rfl
              | succ k ih =>
                rw [pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, one_mul, pow_succ]
            rw [hpow]
            change (algebraMap V κ₁ v ⊗ₜ[V] (1 : B)) * ((1 : κ₁) ⊗ₜ[V] (y1InfT V K₁ L ^ n)) =
              (1 : κ₁) ⊗ₜ[V] (v • (y1InfT V K₁ L ^ n))
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
              ← mul_one (algebraMap V κ₁ v), ← Algebra.smul_def, TensorProduct.smul_tmul]
        rw [hφp, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [hsmul]
      exact Submodule.smul_mem _ (p.map q) hx
  have : IsNoetherianRing A :=
    isNoetherian_of_tower κ₁[X] (isNoetherian_of_isNoetherianRing_of_finite κ₁[X] A)
  rw [isRegularRing_iff]
  intro 𝔮 h𝔮
  let tA : A := (1 : κ₁) ⊗ₜ[V] y1InfT V K₁ L
  by_cases ht : tA ∈ 𝔮
  · -- Case 1 (`tA ∈ 𝔮`): faithfully flat descent from `κ₁⟦X⟧ ⊗[κ₁[X]] A ≃ (ι → κ₁⟦X⟧)`.
    let P₀ : Ideal κ₁[X] := Ideal.span {(Polynomial.X : κ₁[X])}
    have hP₀_max : P₀.IsMaximal := by
      have hirr : Irreducible (Polynomial.X : κ₁[X]) := Polynomial.irreducible_X
      exact PrincipalIdealRing.isMaximal_of_irreducible hirr
    have hP₀_prime : P₀.IsPrime := hP₀_max.isPrime
    have hunder : 𝔮.under κ₁[X] = P₀ := by
      have hle : P₀ ≤ 𝔮.under κ₁[X] := by
        rw [Ideal.span_singleton_le_iff_mem]
        change φPoly Polynomial.X ∈ 𝔮
        simpa [φPoly, tA] using ht
      exact (hP₀_max.eq_of_le (h𝔮.comap _).ne_top hle).symm
    have : 𝔮.LiesOver P₀ := ⟨hunder.symm⟩
    let S₀ := Localization.AtPrime P₀
    let A𝔮 := Localization.AtPrime 𝔮
    let : Algebra S₀ A𝔮 := Localization.AtPrime.algebraOfLiesOver P₀ 𝔮
    let φPS : S₀ →+* κ₁⟦X⟧ :=
      IsLocalization.lift (M := P₀.primeCompl)
        (g := Polynomial.coeToPowerSeries.ringHom (R := κ₁))
        (by
          rintro ⟨p, hp⟩
          change IsUnit (p : κ₁⟦X⟧)
          rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
            Polynomial.coeff_coe, isUnit_iff_ne_zero]
          intro h0
          apply hp
          dsimp only [P₀]
          rw [SetLike.mem_coe, Ideal.mem_span_singleton]
          exact Polynomial.X_dvd_iff.mpr h0)
    let : Algebra S₀ κ₁⟦X⟧ := φPS.toAlgebra
    have : IsScalarTower κ₁[X] S₀ κ₁⟦X⟧ := IsScalarTower.of_algebraMap_eq fun p ↦
      (IsLocalization.lift_eq (M := P₀.primeCompl) _ p).symm
    have : Module.FaithfullyFlat S₀ κ₁⟦X⟧ := faithfullyFlat_localization_X_powerSeries κ₁
    let : Algebra A𝔮 (κ₁⟦X⟧ ⊗[S₀] A𝔮) := Algebra.TensorProduct.rightAlgebra
    have : Module.FaithfullyFlat A𝔮 (κ₁⟦X⟧ ⊗[S₀] A𝔮) :=
      faithfullyFlat_rightAlgebra_tensor (R := S₀) (S := κ₁⟦X⟧) (A := A𝔮)
    let eTen : κ₁⟦X⟧ ⊗[κ₁[X]] A𝔮 ≃+* κ₁⟦X⟧ ⊗[S₀] A𝔮 :=
      tensorLocalizationChangeEquiv (R := κ₁[X]) (S := S₀) (C := κ₁⟦X⟧) (D := A𝔮) P₀.primeCompl
    obtain ⟨ι, hfin, ⟨eProd⟩⟩ :=
      exists_residueField_tensor_y1InfRing_powerSeries_equiv (K₁ := K₁) ζ h4 hLV hζ ϖ rfl
    have hreg_prod : IsRegularRing (ι → κ₁⟦X⟧) := by
      have : IsRegularLocalRing κ₁⟦X⟧ := TauCeti.PowerSeries.isRegularLocalRing
      have : IsRegularRing κ₁⟦X⟧ := TauCeti.isRegularRing_of_isRegularLocalRing
      have : Algebra.Etale κ₁⟦X⟧ (ι → κ₁⟦X⟧) := inferInstance
      exact TauCeti.IsRegularRing.of_smooth (R := κ₁⟦X⟧)
    have hreg_compl : IsRegularRing (κ₁⟦X⟧ ⊗[κ₁[X]] A) :=
      IsRegularRing.of_ringEquiv eProd.symm
    let _ : CommSemiring κ₁[X] := inferInstance
    let _ : CommRing (κ₁⟦X⟧ ⊗[κ₁[X]] A) := Algebra.TensorProduct.instCommRing
    let _ : CommRing (κ₁⟦X⟧ ⊗[κ₁[X]] A𝔮) := Algebra.TensorProduct.instCommRing
    let _ : CommSemiring (κ₁⟦X⟧ ⊗[κ₁[X]] A) := Algebra.TensorProduct.instCommSemiring
    let _ : CommSemiring (κ₁⟦X⟧ ⊗[κ₁[X]] A𝔮) := Algebra.TensorProduct.instCommSemiring
    let _ : IsScalarTower κ₁[X] κ₁[X] κ₁⟦X⟧ := IsScalarTower.left κ₁[X]
    let _ : Algebra A (κ₁⟦X⟧ ⊗[κ₁[X]] A) := Algebra.TensorProduct.rightAlgebra
    let _ : Algebra (κ₁⟦X⟧ ⊗[κ₁[X]] A) (κ₁⟦X⟧ ⊗[κ₁[X]] A𝔮) :=
      (Algebra.TensorProduct.map (AlgHom.id κ₁[X] κ₁⟦X⟧)
        (IsScalarTower.toAlgHom κ₁[X] A A𝔮)).toAlgebra
    let M : Submonoid (κ₁⟦X⟧ ⊗[κ₁[X]] A) :=
      Algebra.algebraMapSubmonoid (κ₁⟦X⟧ ⊗[κ₁[X]] A) 𝔮.primeCompl
    have : IsLocalization M (κ₁⟦X⟧ ⊗[κ₁[X]] A𝔮) :=
      isLocalization_tensorLeft (R := κ₁[X]) (C := κ₁⟦X⟧) (B := A) (S := A𝔮) 𝔮.primeCompl
    have hreg_loc1 : IsRegularRing (κ₁⟦X⟧ ⊗[κ₁[X]] A𝔮) :=
      TauCeti.IsRegularRing.of_isLocalization (R := κ₁⟦X⟧ ⊗[κ₁[X]] A) M _
    have hreg_loc2 : IsRegularRing (κ₁⟦X⟧ ⊗[S₀] A𝔮) :=
      IsRegularRing.of_ringEquiv eTen
    have hreg_A𝔮 : IsRegularRing A𝔮 :=
      TauCeti.IsRegularRing.of_faithfullyFlat (R := A𝔮) (S := κ₁⟦X⟧ ⊗[S₀] A𝔮)
    exact IsRegularLocalRing.of_isRegularRing_of_isLocalRing _
  · -- Case 2 (`tA ∉ 𝔮`): localize at `tA` and compare with `Localization.Away (y1JInvariant κ₁ L)`.
    exact isRegularLocalRing_atPrime_of_away_regular tA 𝔮 ht
      (isRegularRing_away_tA_of_isUnit_L (K₁ := K₁) h4 hLV ϖ hϖ)

end SpecialFiberRegular


end PaperLib.GaloisRepresentation.ModularNewform.ModularFiberRegularity
