/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.CuspFormalIsomorphism

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Locus
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.Descent
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import TauCeti.RingTheory.RegularLocalRing.Smooth
import TauCeti.RingTheory.Smooth.Field
import TauCeti.RingTheory.Smooth.Regular

/-!
# Smoothness of the Infinity Chart `Y1InfRing` over `ℤ[1/L]`

Using the formal cusp completion isomorphism `y1InfRingCycloTensorPowerSeriesEquiv` over
`D := CycloBase L = ℤ[1/L, ζ_L]`, this module proves that every field fiber
`k ⊗[D] Y1InfRingCyclo L h4` is a regular ring (`isRegularRing_fiber_y1InfRingCyclo`). Applying
formal smoothness of regular algebras over perfect fields to the algebraic closure of every residue
field of `D`, descending along the flat finitely presented morphism `D → Y1InfRingCyclo L h4` via
`Algebra.Smooth.of_formallySmooth_fiber`, and descending further along the faithfully flat finite
free cyclotomic cover `ℤ[1/L] → CycloBase L` yields smoothness of the infinity chart over `ℤ[1/L]`:

* `cycloBaseBasis`, `faithfullyFlat_cycloBase`: `CycloBase L` is finite free of rank `φ(L) ≥ 1`,
  hence faithfully flat over `Localization.Away (L : ℤ)`.
* `y1InfRingCycloFiberPowerSeriesEquiv`: for any field `k` over `CycloBase L`,
  `k⟦X⟧ ⊗[k[X]] (k ⊗[D] Y1InfRingCyclo L h4) ≃+* (CuspIndex L → k⟦X⟧)`.
* `isRegularRing_fiber_y1InfRingCyclo`: regularity of every field fiber `k ⊗[D] Y1InfRingCyclo`.
* `smooth_y1InfRingCyclo`: `Algebra.Smooth (CycloBase L) (Y1InfRingCyclo L h4)`.
* `smooth_y1InfRing`: `Algebra.Smooth (Localization.Away (L : ℤ)) (Y1InfRing L h4)`.

All results are proved under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

## References

* P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, Lecture Notes in
  Mathematics 349, Springer, 1973, Chapitre VII.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, Chapter 8.
-/

public noncomputable section

open scoped Polynomial PowerSeries NumberField TensorProduct
open CategoryTheory AlgebraicGeometry TauCeti

namespace PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

/-! ### Section 1: Commutative Algebra Helpers for Fiber Regularity and Smoothness -/

section Helpers

/-- Diamond-free ring equivalence `S ⊗[B] (C ⊗[R] B) ≃+* C ⊗[R] S` with `B` acting on `C ⊗[R] B`
via `rightAlgebra`. -/
private def tensorCancelRightEquiv {R C B S : Type*} [CommRing R] [CommRing C]
    [CommRing B] [CommRing S] [Algebra R C] [Algebra R B] [Algebra R S] [Algebra B S]
    [IsScalarTower R B S] :
    let _ : Algebra B (C ⊗[R] B) := Algebra.TensorProduct.rightAlgebra
    S ⊗[B] (C ⊗[R] B) ≃+* C ⊗[R] S := by
  let _ : Algebra B (C ⊗[R] B) := Algebra.TensorProduct.rightAlgebra
  let fL : S →+* C ⊗[R] S :=
    (Algebra.TensorProduct.includeRight (R := R) (A := C) (B := S)).toRingHom
  let fR : C ⊗[R] B →+* C ⊗[R] S :=
    (Algebra.TensorProduct.map (AlgHom.id R C) (IsScalarTower.toAlgHom R B S)).toRingHom
  have hcommF : fL.comp (algebraMap B S) = fR.comp (algebraMap B (C ⊗[R] B)) := by
    ext b; rfl
  let fwd := ringHomTensorLift fL fR hcommF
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
  let bwd := ringHomTensorLift gL gR hcommG
  refine RingEquiv.ofRingHom fwd bwd ?_ ?_
  · refine RingHom.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ => simp only [RingHom.comp_apply, RingHom.id_apply, map_add] at h₁ h₂ ⊢
                         rw [h₁, h₂]
    | tmul c s =>
      simp only [RingHom.comp_apply, RingHom.id_apply, bwd, fwd, ringHomTensorLift_tmul,
        gL, gR, fL, fR, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one, one_mul, mul_one,
        Algebra.TensorProduct.tmul_mul_tmul]
  · refine RingHom.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ => simp only [RingHom.comp_apply, RingHom.id_apply, map_add] at h₁ h₂ ⊢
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
          one_mul, map_mul, mul_one]
        change (s * algebraMap B S b) ⊗ₜ[B] (c ⊗ₜ[R] (1 : B)) = s ⊗ₜ[B] (c ⊗ₜ[R] b)
        rw [mul_comm s, ← Algebra.smul_def, TensorProduct.smul_tmul]
        congr 1
        change ((1 : C) ⊗ₜ[R] b) * (c ⊗ₜ[R] (1 : B)) = c ⊗ₜ[R] b
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

private theorem tensorCancelRightEquiv_one_tmul {R C B S : Type*} [CommRing R] [CommRing C]
    [CommRing B] [CommRing S] [Algebra R C] [Algebra R B] [Algebra R S] [Algebra B S]
    [IsScalarTower R B S] (z : C ⊗[R] B) :
    let _ : Algebra B (C ⊗[R] B) := Algebra.TensorProduct.rightAlgebra
    tensorCancelRightEquiv (R := R) (C := C) (B := B) (S := S) ((1 : S) ⊗ₜ[B] z) =
      Algebra.TensorProduct.map (AlgHom.id R C) (IsScalarTower.toAlgHom R B S) z := by
  let _ : Algebra B (C ⊗[R] B) := Algebra.TensorProduct.rightAlgebra
  dsimp only [tensorCancelRightEquiv, RingEquiv.ofRingHom, RingEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [ringHomTensorLift_tmul, map_one, one_mul]
  rfl

/-- Base change of a localization along `R → C`: `C ⊗[R] S` is the localization of `C ⊗[R] B` at
the image of `M`. -/
private theorem isLocalization_tensorLeft {R C B S : Type*} [CommRing R] [CommRing C]
    [CommRing B] [CommRing S] [Algebra R C] [Algebra R B] [Algebra R S] [Algebra B S]
    [IsScalarTower R B S] (M : Submonoid B) [IsLocalization M S] :
    let _ : Algebra B (C ⊗[R] B) := Algebra.TensorProduct.rightAlgebra
    let _ : Algebra (C ⊗[R] B) (C ⊗[R] S) :=
      (Algebra.TensorProduct.map (AlgHom.id R C) (IsScalarTower.toAlgHom R B S)).toRingHom.toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid (C ⊗[R] B) M) (C ⊗[R] S) := by
  let _ : Algebra B (C ⊗[R] B) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra (C ⊗[R] B) (C ⊗[R] S) :=
    (Algebra.TensorProduct.map (AlgHom.id R C) (IsScalarTower.toAlgHom R B S)).toRingHom.toAlgebra
  let _ : Algebra (C ⊗[R] B) (S ⊗[B] (C ⊗[R] B)) := Algebra.TensorProduct.rightAlgebra
  have _ : IsLocalization (Algebra.algebraMapSubmonoid (C ⊗[R] B) M) (S ⊗[B] (C ⊗[R] B)) :=
    IsLocalization.tensorRight (S := C ⊗[R] B) S M
  let eAlg : (S ⊗[B] (C ⊗[R] B)) ≃ₐ[C ⊗[R] B] (C ⊗[R] S) :=
    { tensorCancelRightEquiv (R := R) (C := C) (B := B) (S := S) with
      commutes' := fun z ↦ tensorCancelRightEquiv_one_tmul z }
  exact IsLocalization.isLocalization_of_algEquiv (Algebra.algebraMapSubmonoid (C ⊗[R] B) M) eAlg

/-- Change of base ring in a tensor product along a localization `R → S`:
`C ⊗[R] D ≃+* C ⊗[S] D`. -/
private def tensorLocalizationChangeEquiv {R S C D : Type*} [CommRing R]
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
  let f1 := ringHomTensorLift
    (Algebra.TensorProduct.includeLeftRingHom (R := S) (A := C) (B := D))
    (Algebra.TensorProduct.includeRight (R := S) (A := C) (B := D)).toRingHom hcomm1
  let f2 := ringHomTensorLift
    (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := C) (B := D))
    (Algebra.TensorProduct.includeRight (R := R) (A := C) (B := D)).toRingHom hcomm2
  refine RingEquiv.ofRingHom f1 f2 ?_ ?_
  · refine RingHom.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ => simp only [RingHom.comp_apply, RingHom.id_apply, map_add] at h₁ h₂ ⊢
                         rw [h₁, h₂]
    | tmul c d =>
      simp only [RingHom.comp_apply, RingHom.id_apply, f1, f2, ringHomTensorLift_tmul,
        Algebra.TensorProduct.includeLeftRingHom_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeRight_apply, mul_one, one_mul,
        Algebra.TensorProduct.tmul_mul_tmul]
  · refine RingHom.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ => simp only [RingHom.comp_apply, RingHom.id_apply, map_add] at h₁ h₂ ⊢
                         rw [h₁, h₂]
    | tmul c d =>
      simp only [RingHom.comp_apply, RingHom.id_apply, f1, f2, ringHomTensorLift_tmul,
        Algebra.TensorProduct.includeLeftRingHom_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeRight_apply, mul_one, one_mul,
        Algebra.TensorProduct.tmul_mul_tmul]

private theorem faithfullyFlat_rightAlgebra_tensor {R S A : Type*} [CommRing R] [CommRing S]
    [CommRing A] [Algebra R S] [Algebra R A] [Module.FaithfullyFlat R S] :
    let _ : Algebra A (S ⊗[R] A) := Algebra.TensorProduct.rightAlgebra
    Module.FaithfullyFlat A (S ⊗[R] A) := by
  let _ : Algebra A (S ⊗[R] A) := Algebra.TensorProduct.rightAlgebra
  have _ : Module.FaithfullyFlat A (A ⊗[R] S) := inferInstance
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

/-- Distributivity of tensor product over a finite product of `A`-algebras:
`R ⊗[A] ((i : ι) → B i) ≃+* ((i : ι) → R ⊗[A] B i)`. -/
private def piDepScalarRightEquiv {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ι → Type*) [∀ i, CommRing (B i)]
    [∀ i, Algebra A (B i)] :
    (R ⊗[A] ((i : ι) → B i)) ≃+* ((i : ι) → R ⊗[A] B i) := by
  let fL : R →+* ((i : ι) → R ⊗[A] B i) :=
    RingHom.pi fun i ↦ Algebra.TensorProduct.includeLeftRingHom (R := A) (A := R) (B := B i)
  let fR : ((i : ι) → B i) →+* ((i : ι) → R ⊗[A] B i) :=
    RingHom.pi fun i ↦
      (Algebra.TensorProduct.includeRight (R := A) (A := R) (B := B i)).toRingHom.comp
        (Pi.evalRingHom B i)
  have hcomm : fL.comp (algebraMap A R) = fR.comp (algebraMap A ((i : ι) → B i)) := by
    ext a i
    simp only [RingHom.comp_apply, fL, fR, RingHom.pi_apply,
      Algebra.TensorProduct.includeLeftRingHom_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply, Pi.evalRingHom_apply, Pi.algebraMap_apply]
    rw [← mul_one (algebraMap A R a), ← Algebra.smul_def, TensorProduct.smul_tmul,
      Algebra.smul_def, mul_one]
  let fwd := ringHomTensorLift fL fR hcomm
  have hfwd_tmul (r : R) (g : (i : ι) → B i) (i : ι) : fwd (r ⊗ₜ[A] g) i = r ⊗ₜ[A] g i := by
    simp only [fwd, ringHomTensorLift_tmul, Pi.mul_apply, fL, fR, RingHom.pi_apply,
      RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply, Pi.evalRingHom_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  let bwd : ((i : ι) → R ⊗[A] B i) → R ⊗[A] ((i : ι) → B i) := fun h ↦
    ∑ i : ι, LinearMap.lTensor R (LinearMap.single A B i) (h i)
  have hleft : Function.LeftInverse bwd fwd := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ => simp only [bwd, map_add, Pi.add_apply, Finset.sum_add_distrib] at h₁ h₂ ⊢
                         rw [h₁, h₂]
    | tmul r g =>
      dsimp only [bwd]
      have hterm (i : ι) :
          LinearMap.lTensor R (LinearMap.single A B i) (fwd (r ⊗ₜ[A] g) i) =
            r ⊗ₜ[A] Pi.single i (g i) := by
        rw [hfwd_tmul, LinearMap.lTensor_tmul]; rfl
      simp_rw [hterm, ← TensorProduct.tmul_sum, Finset.univ_sum_single]
  have hright : Function.RightInverse bwd fwd := fun h ↦ by
    ext j
    simp only [bwd, map_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · induction h j using TensorProduct.inductionOn with
      | add u₁ u₂ h₁ h₂ => simp only [map_add, Pi.add_apply] at h₁ h₂ ⊢; rw [h₁, h₂]
      | tmul r b =>
        rw [LinearMap.lTensor_tmul]
        change fwd (r ⊗ₜ[A] Pi.single j b) j = r ⊗ₜ[A] b
        rw [hfwd_tmul, Pi.single_eq_same]
    · intro i _ hij
      induction h i using TensorProduct.inductionOn with
      | add u₁ u₂ h₁ h₂ => simp only [map_add, Pi.add_apply] at h₁ h₂ ⊢; rw [h₁, h₂, add_zero]
      | tmul r b =>
        rw [LinearMap.lTensor_tmul]
        change fwd (r ⊗ₜ[A] Pi.single i b) j = 0
        rw [hfwd_tmul, Pi.single_eq_of_ne (Ne.symm hij), TensorProduct.tmul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  exact RingEquiv.ofBijective fwd ⟨hleft.injective, hright.surjective⟩

/-- For any `D`-algebra `k` and `D[X]`-algebra `B` (compatible with `D → D[X]`), equipping
`k ⊗[D] B` with the `k[X]`-algebra structure `X ↦ 1 ⊗ₜ algebraMap D[X] B X` and `k⟦X⟧` with the
`D[X]`-algebra structure `D[X] → D⟦X⟧ → k⟦X⟧` yields a canonical ring equivalence
`k⟦X⟧ ⊗[k[X]] (k ⊗[D] B) ≃+* k⟦X⟧ ⊗[D[X]] B`. -/
private def powerSeriesFiberTensorEquiv {D k B : Type*} [CommRing D] [CommRing k] [CommRing B]
    [Algebra D k] [Algebra D B] [Algebra D[X] B] [IsScalarTower D D[X] B] :
    let _ : Algebra k[X] (k ⊗[D] B) :=
      (Polynomial.eval₂RingHom
        (Algebra.TensorProduct.includeLeftRingHom (R := D) (A := k) (B := B))
        ((1 : k) ⊗ₜ[D] algebraMap D[X] B Polynomial.X)).toAlgebra
    let _ : Algebra D[X] k⟦X⟧ :=
      ((PowerSeries.map (algebraMap D k)).comp Polynomial.coeToPowerSeries.ringHom).toAlgebra
    (k⟦X⟧ ⊗[k[X]] (k ⊗[D] B)) ≃+* (k⟦X⟧ ⊗[D[X]] B) := by
  let A := k ⊗[D] B
  let φPoly : k[X] →+* A :=
    Polynomial.eval₂RingHom (Algebra.TensorProduct.includeLeftRingHom (R := D) (A := k) (B := B))
      ((1 : k) ⊗ₜ[D] algebraMap D[X] B Polynomial.X)
  let _ : Algebra k[X] A := φPoly.toAlgebra
  let _ : Algebra D[X] k⟦X⟧ :=
    ((PowerSeries.map (algebraMap D k)).comp Polynomial.coeToPowerSeries.ringHom).toAlgebra
  let f₁ : k⟦X⟧ →+* k⟦X⟧ ⊗[D[X]] B :=
    Algebra.TensorProduct.includeLeftRingHom (R := D[X]) (A := k⟦X⟧) (B := B)
  have hf₂_comm : (f₁.comp (PowerSeries.C (R := k))).comp (algebraMap D k) =
      (Algebra.TensorProduct.includeRight (R := D[X]) (A := k⟦X⟧) (B := B)).toRingHom.comp
        (algebraMap D B) := by
    refine RingHom.ext fun d ↦ ?_
    have hL : algebraMap D[X] k⟦X⟧ (Polynomial.C d) = PowerSeries.C (algebraMap D k d) := by
      change PowerSeries.map (algebraMap D k) (Polynomial.coeToPowerSeries.ringHom (Polynomial.C d))
        = PowerSeries.C (algebraMap D k d)
      rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, PowerSeries.map_C]
    change PowerSeries.C (algebraMap D k d) ⊗ₜ[D[X]] (1 : B) = (1 : k⟦X⟧) ⊗ₜ[D[X]] algebraMap D B d
    rw [← hL, ← mul_one (algebraMap D[X] k⟦X⟧ (Polynomial.C d)), ← Algebra.smul_def,
      TensorProduct.smul_tmul, Algebra.smul_def, mul_one, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply D D[X] B]
  let f₂ : A →+* k⟦X⟧ ⊗[D[X]] B := ringHomTensorLift (f₁.comp PowerSeries.C)
    (Algebra.TensorProduct.includeRight (R := D[X]) (A := k⟦X⟧) (B := B)).toRingHom hf₂_comm
  have hf : f₁.comp (algebraMap k[X] k⟦X⟧) = f₂.comp (algebraMap k[X] A) := by
    refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_
    · change (Polynomial.coeToPowerSeries.ringHom (Polynomial.C c)) ⊗ₜ[D[X]] (1 : B) =
        f₂ (φPoly (Polynomial.C c))
      rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
      simp only [φPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      change PowerSeries.C c ⊗ₜ[D[X]] (1 : B) = f₂ (c ⊗ₜ[D] (1 : B))
      rw [ringHomTensorLift_tmul, map_one, mul_one]; rfl
    · have hX : algebraMap D[X] k⟦X⟧ Polynomial.X = PowerSeries.X := by
        change PowerSeries.map (algebraMap D k) (Polynomial.coeToPowerSeries.ringHom Polynomial.X) =
          PowerSeries.X
        rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, PowerSeries.map_X]
      change (Polynomial.coeToPowerSeries.ringHom Polynomial.X) ⊗ₜ[D[X]] (1 : B) =
        f₂ (φPoly Polynomial.X)
      rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
      simp only [φPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      rw [ringHomTensorLift_tmul, map_one, one_mul, ← hX,
        ← mul_one (algebraMap D[X] k⟦X⟧ Polynomial.X), ← Algebra.smul_def,
        TensorProduct.smul_tmul, Algebra.smul_def, mul_one]; rfl
  let fwd := ringHomTensorLift f₁ f₂ hf
  let g₁ : k⟦X⟧ →+* k⟦X⟧ ⊗[k[X]] A :=
    Algebra.TensorProduct.includeLeftRingHom (R := k[X]) (A := k⟦X⟧) (B := A)
  let g₂ : B →+* k⟦X⟧ ⊗[k[X]] A :=
    (Algebra.TensorProduct.includeRight (R := k[X]) (A := k⟦X⟧) (B := A)).toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := D) (A := k) (B := B)).toRingHom
  have hg : g₁.comp (algebraMap D[X] k⟦X⟧) = g₂.comp (algebraMap D[X] B) := by
    refine Polynomial.ringHom_ext (fun d ↦ ?_) ?_
    · change PowerSeries.map (algebraMap D k) (Polynomial.coeToPowerSeries.ringHom (Polynomial.C d))
        ⊗ₜ[k[X]] (1 : A) = (1 : k⟦X⟧) ⊗ₜ[k[X]] ((1 : k) ⊗ₜ[D] algebraMap D[X] B (Polynomial.C d))
      rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, PowerSeries.map_C]
      have h1 : (PowerSeries.C (algebraMap D k d) : k⟦X⟧) =
          algebraMap k[X] k⟦X⟧ (Polynomial.C (algebraMap D k d)) := by
        change PowerSeries.C _ = Polynomial.coeToPowerSeries.ringHom (Polynomial.C _)
        rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
      rw [h1, ← mul_one (algebraMap k[X] k⟦X⟧ _), ← Algebra.smul_def, TensorProduct.smul_tmul,
        Algebra.smul_def, mul_one]
      congr 1
      change φPoly (Polynomial.C (algebraMap D k d)) =
        (1 : k) ⊗ₜ[D] algebraMap D[X] B (Polynomial.C d)
      simp only [φPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      change (algebraMap D k d) ⊗ₜ[D] (1 : B) = (1 : k) ⊗ₜ[D] algebraMap D[X] B (Polynomial.C d)
      rw [← mul_one (algebraMap D k d), ← Algebra.smul_def, TensorProduct.smul_tmul,
        Algebra.smul_def, mul_one, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply D D[X] B]
    · change PowerSeries.map (algebraMap D k) (Polynomial.coeToPowerSeries.ringHom Polynomial.X)
        ⊗ₜ[k[X]] (1 : A) = (1 : k⟦X⟧) ⊗ₜ[k[X]] ((1 : k) ⊗ₜ[D] algebraMap D[X] B Polynomial.X)
      rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, PowerSeries.map_X]
      have h1 : (PowerSeries.X : k⟦X⟧) = algebraMap k[X] k⟦X⟧ Polynomial.X := by
        change PowerSeries.X = Polynomial.coeToPowerSeries.ringHom Polynomial.X
        rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
      rw [h1, ← mul_one (algebraMap k[X] k⟦X⟧ _), ← Algebra.smul_def, TensorProduct.smul_tmul,
        Algebra.smul_def, mul_one]
      congr 1
      change φPoly Polynomial.X = _
      simp only [φPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  let bwd := ringHomTensorLift g₁ g₂ hg
  refine RingEquiv.ofRingHom fwd bwd ?_ ?_
  · apply Algebra.TensorProduct.ringHom_ext
    · exact RingHom.ext fun s ↦ by
        change fwd (bwd (s ⊗ₜ[D[X]] 1)) = s ⊗ₜ[D[X]] 1
        rw [ringHomTensorLift_tmul, map_one, mul_one]
        change fwd (s ⊗ₜ[k[X]] 1) = s ⊗ₜ[D[X]] 1
        rw [ringHomTensorLift_tmul, map_one, mul_one]; rfl
    · exact RingHom.ext fun b ↦ by
        change fwd (bwd (1 ⊗ₜ[D[X]] b)) = 1 ⊗ₜ[D[X]] b
        rw [ringHomTensorLift_tmul, map_one, one_mul]
        change fwd (1 ⊗ₜ[k[X]] ((1 : k) ⊗ₜ[D] b)) = 1 ⊗ₜ[D[X]] b
        rw [ringHomTensorLift_tmul, map_one, one_mul]
        change f₂ ((1 : k) ⊗ₜ[D] b) = 1 ⊗ₜ[D[X]] b
        rw [ringHomTensorLift_tmul, map_one, one_mul]; rfl
  · apply Algebra.TensorProduct.ringHom_ext
    · exact RingHom.ext fun s ↦ by
        change bwd (fwd (s ⊗ₜ[k[X]] 1)) = s ⊗ₜ[k[X]] 1
        rw [ringHomTensorLift_tmul, map_one, mul_one]
        change bwd (s ⊗ₜ[D[X]] 1) = s ⊗ₜ[k[X]] 1
        rw [ringHomTensorLift_tmul, map_one, mul_one]; rfl
    · apply Algebra.TensorProduct.ringHom_ext
      · exact RingHom.ext fun c ↦ by
          change bwd (fwd ((1 : k⟦X⟧) ⊗ₜ[k[X]] (c ⊗ₜ[D] (1 : B)))) =
            (1 : k⟦X⟧) ⊗ₜ[k[X]] (c ⊗ₜ[D] (1 : B))
          rw [ringHomTensorLift_tmul, map_one, one_mul]
          change bwd (f₂ (c ⊗ₜ[D] (1 : B))) = _
          rw [ringHomTensorLift_tmul, map_one, mul_one]
          change bwd (PowerSeries.C c ⊗ₜ[D[X]] (1 : B)) = _
          rw [ringHomTensorLift_tmul, map_one, mul_one]
          change PowerSeries.C c ⊗ₜ[k[X]] (1 : A) = (1 : k⟦X⟧) ⊗ₜ[k[X]] (c ⊗ₜ[D] (1 : B))
          have hc : (PowerSeries.C c : k⟦X⟧) = algebraMap k[X] k⟦X⟧ (Polynomial.C c) := by
            change PowerSeries.C c = Polynomial.coeToPowerSeries.ringHom (Polynomial.C c)
            rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
          rw [hc, ← mul_one (algebraMap k[X] k⟦X⟧ _), ← Algebra.smul_def, TensorProduct.smul_tmul,
            Algebra.smul_def, mul_one]
          congr 1
          change φPoly (Polynomial.C c) = c ⊗ₜ[D] (1 : B)
          simp only [φPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
          rfl
      · exact RingHom.ext fun b ↦ by
          change bwd (fwd ((1 : k⟦X⟧) ⊗ₜ[k[X]] ((1 : k) ⊗ₜ[D] b))) = 1 ⊗ₜ[k[X]] ((1 : k) ⊗ₜ[D] b)
          rw [ringHomTensorLift_tmul, map_one, one_mul]
          change bwd (f₂ ((1 : k) ⊗ₜ[D] b)) = _
          rw [ringHomTensorLift_tmul, map_one, one_mul]
          change bwd (1 ⊗ₜ[D[X]] b) = _
          rw [ringHomTensorLift_tmul, map_one, one_mul]; rfl

/-- Finiteness of the field fiber `k ⊗[D] B` over `k[X]` when `B` is finite over `D[X]`. -/
private theorem moduleFinite_fiber_polynomial {D k B : Type*} [CommRing D] [CommRing k] [CommRing B]
    [Algebra D k] [Algebra D B] [Algebra D[X] B] [IsScalarTower D D[X] B] [Module.Finite D[X] B] :
    let _ : Algebra k[X] (k ⊗[D] B) :=
      (Polynomial.eval₂RingHom
        (Algebra.TensorProduct.includeLeftRingHom (R := D) (A := k) (B := B))
        ((1 : k) ⊗ₜ[D] algebraMap D[X] B Polynomial.X)).toAlgebra
    Module.Finite k[X] (k ⊗[D] B) := by
  classical
  let A := k ⊗[D] B
  let tB : B := algebraMap D[X] B Polynomial.X
  let tA : A := (1 : k) ⊗ₜ[D] tB
  let φPoly : k[X] →+* A :=
    Polynomial.eval₂RingHom (Algebra.TensorProduct.includeLeftRingHom (R := D) (A := k) (B := B)) tA
  let _ : Algebra k[X] A := φPoly.toAlgebra
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := D[X]) (M := B)
  refine ⟨⟨s.image (fun b : B ↦ (1 : k) ⊗ₜ[D] b), ?_⟩⟩
  rw [eq_top_iff]; rintro a -
  induction a using TensorProduct.inductionOn with
  | add a₁ a₂ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
  | tmul c b =>
    have hcb : c ⊗ₜ[D] b = (Polynomial.C c : k[X]) • ((1 : k) ⊗ₜ[D] b) := by
      change c ⊗ₜ[D] b = φPoly (Polynomial.C c) * ((1 : k) ⊗ₜ[D] b)
      simp only [φPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      change c ⊗ₜ[D] b = (c ⊗ₜ[D] (1 : B)) * ((1 : k) ⊗ₜ[D] b)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hcb]; refine Submodule.smul_mem _ (Polynomial.C c) ?_
    have hb : b ∈ Submodule.span D[X] (s : Set B) := hs.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (fun x hx ↦ Submodule.subset_span (by aesop))
      (by rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _)
      (fun x y _ _ hx hy ↦ by rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ hx hy)
      (fun p x _ hx ↦ ?_) hb
    have hφp : φPoly (p.map (algebraMap D k)) = (1 : k) ⊗ₜ[D] algebraMap D[X] B p := by
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ =>
        rw [Polynomial.map_add, map_add, map_add, TensorProduct.tmul_add, h₁, h₂]
      | monomial n d =>
        rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
          ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
        simp only [φPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
        have hpow : tA ^ n = (1 : k) ⊗ₜ[D] (tB ^ n) := by
          induction n with
          | zero => rw [pow_zero, pow_zero]; rfl
          | succ m ih => rw [pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, one_mul, pow_succ]
        rw [hpow, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply D D[X] B]
        change (algebraMap D k d ⊗ₜ[D] (1 : B)) * ((1 : k) ⊗ₜ[D] (tB ^ n)) =
          (1 : k) ⊗ₜ[D] (algebraMap D B d * tB ^ n)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
          ← mul_one (algebraMap D k d), ← Algebra.smul_def, TensorProduct.smul_tmul,
          Algebra.smul_def]
    have hsmul : (1 : k) ⊗ₜ[D] (p • x) = (p.map (algebraMap D k)) • ((1 : k) ⊗ₜ[D] x) := by
      rw [Algebra.smul_def, Algebra.smul_def]
      change (1 : k) ⊗ₜ[D] (algebraMap D[X] B p * x) =
        φPoly (p.map (algebraMap D k)) * ((1 : k) ⊗ₜ[D] x)
      rw [hφp, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [hsmul]; exact Submodule.smul_mem _ (p.map (algebraMap D k)) hx

/-- Any regular ring of finite presentation over a perfect field is formally smooth. -/
theorem formallySmooth_of_isRegularRing_of_perfectField {k A : Type*} [Field k]
    [PerfectField k] [CommRing A] [Algebra k A] [Algebra.FinitePresentation k A]
    [IsRegularRing A] : Algebra.FormallySmooth k A := by
  rw [← Algebra.smoothLocus_eq_univ_iff, Set.eq_univ_iff_forall]
  intro p
  change Algebra.FormallySmooth k (Localization.AtPrime p.asIdeal)
  have _ : IsRegularLocalRing (Localization.AtPrime p.asIdeal) :=
    isRegularRing_iff.mp inferInstance p.asIdeal
  have _ : Algebra.EssFiniteType A (Localization.AtPrime p.asIdeal) :=
    Algebra.EssFiniteType.of_isLocalization _ p.asIdeal.primeCompl
  have _ : Algebra.EssFiniteType k (Localization.AtPrime p.asIdeal) :=
    Algebra.EssFiniteType.comp k A _
  have _ : Algebra.FormallySmooth k (IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal)) :=
    TauCeti.formallySmooth_of_perfectField
  exact TauCeti.formallySmooth_of_isRegularLocalRing

/-- The localization `k[X]_{(X)} → k⟦X⟧` is faithfully flat for any field `k`. -/
private theorem faithfullyFlat_localization_X_powerSeries (k : Type*) [Field k] :
    let P₀ : Ideal k[X] := Ideal.span {(Polynomial.X : k[X])}
    have _ : P₀.IsPrime := by
      rw [Ideal.span_singleton_prime Polynomial.X_ne_zero]; exact Polynomial.prime_X
    let φ : Localization.AtPrime P₀ →+* k⟦X⟧ :=
      IsLocalization.lift (M := P₀.primeCompl)
        (g := Polynomial.coeToPowerSeries.ringHom (R := k))
        (by
          rintro ⟨p, hp⟩
          change IsUnit (p : k⟦X⟧)
          rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
            Polynomial.coeff_coe, isUnit_iff_ne_zero]
          intro h0; apply hp
          rw [SetLike.mem_coe, Ideal.mem_span_singleton]
          exact Polynomial.X_dvd_iff.mpr h0)
    let _ : Algebra (Localization.AtPrime P₀) k⟦X⟧ := φ.toAlgebra
    Module.FaithfullyFlat (Localization.AtPrime P₀) k⟦X⟧ := by
  intro P₀ hP₀ φ instAlg
  let S₀ := Localization.AtPrime P₀
  have hS₀_flat : Module.Flat S₀ k⟦X⟧ := by
    have _ : Module.Flat k[X] k⟦X⟧ := moduleFlat_polynomial_powerSeries k
    have _ : Module.Flat S₀ (S₀ ⊗[k[X]] k⟦X⟧) := inferInstance
    let _ : Algebra k⟦X⟧ (S₀ ⊗[k[X]] k⟦X⟧) := Algebra.TensorProduct.rightAlgebra
    have _ : IsLocalization (Algebra.algebraMapSubmonoid k⟦X⟧ P₀.primeCompl)
        (S₀ ⊗[k[X]] k⟦X⟧) :=
      IsLocalization.tensorRight (S := k⟦X⟧) S₀ P₀.primeCompl
    have hunits : Algebra.algebraMapSubmonoid k⟦X⟧ P₀.primeCompl ≤ IsUnit.submonoid k⟦X⟧ := by
      rintro _ ⟨p, hp, rfl⟩
      change IsUnit (p : k⟦X⟧)
      rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
        Polynomial.coeff_coe, isUnit_iff_ne_zero]
      intro h0; apply hp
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
            rw [Algebra.smul_def, mul_comm (algebraMap S₀ _ s) z, mul_assoc, ← map_mul, hs,
              mul_comm]
          rw [h1]
          have heU_eq (f : k⟦X⟧) : eU f = (1 : S₀) ⊗ₜ[k[X]] f := eU.commutes f
          rw [heU_eq, Algebra.smul_def]
          have hqs : φ s * (q : k⟦X⟧) = (p : k⟦X⟧) := by
            have hq' : φ (algebraMap k[X] S₀ q) = (q : k⟦X⟧) := IsLocalization.lift_eq _ q
            have hp' : φ (algebraMap k[X] S₀ p) = (p : k⟦X⟧) := IsLocalization.lift_eq _ p
            rw [← hq', ← map_mul, hs, hp']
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
            change (algebraMap k[X] S₀ p ⊗ₜ[k[X]] (1 : k⟦X⟧)) * ((1 : S₀) ⊗ₜ[k[X]] eU.symm z) = _
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
              ← mul_one (algebraMap k[X] S₀ p), ← Algebra.smul_def, TensorProduct.smul_tmul]
            rfl
          exact hmul2 }
    exact Module.Flat.of_linearEquiv eLin.symm
  have hlocal : IsLocalHom (algebraMap S₀ k⟦X⟧) := by
    refine ⟨fun s hs ↦ ?_⟩
    obtain ⟨⟨p, ⟨q, hq⟩⟩, hpq⟩ := IsLocalization.surj P₀.primeCompl s
    dsimp only at hpq
    have hp_unit_ps : IsUnit (p : k⟦X⟧) := by
      have h1 : φ s * (q : k⟦X⟧) = (p : k⟦X⟧) := by
        have hq' : φ (algebraMap k[X] S₀ q) = (q : k⟦X⟧) := IsLocalization.lift_eq _ q
        have hp' : φ (algebraMap k[X] S₀ p) = (p : k⟦X⟧) := IsLocalization.lift_eq _ p
        rw [← hq', ← map_mul, hpq, hp']
      rw [← h1]
      exact hs.mul (by
        rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
          Polynomial.coeff_coe, isUnit_iff_ne_zero]
        intro h0; apply hq
        rw [SetLike.mem_coe, Ideal.mem_span_singleton]
        exact Polynomial.X_dvd_iff.mpr h0)
    have hp_not_mem : p ∉ P₀ := by
      intro hmem
      have h0 : p.coeff 0 = 0 := Polynomial.X_dvd_iff.mp (Ideal.mem_span_singleton.mp hmem)
      rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
        Polynomial.coeff_coe, h0] at hp_unit_ps
      exact not_isUnit_zero hp_unit_ps
    have hp_unit : IsUnit (algebraMap k[X] S₀ p) :=
      IsLocalization.map_units (M := P₀.primeCompl) S₀ ⟨p, hp_not_mem⟩
    exact isUnit_of_mul_isUnit_left (hpq ▸ hp_unit)
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

end Helpers

/-! ### Section 2: Finite Freeness and Faithful Flatness of `ℤ[1/L] → CycloBase L` -/

section CycloBaseFlat

/-- `ℤ[1/L]`-basis `{1, ζ_L, ..., ζ_L^{φ(L) - 1}}` of `CycloBase L`. -/
def cycloBaseBasis (L : ℕ) [NeZero L] :
    let _ : Algebra (Localization.Away (L : ℤ)) (CycloBase L) := (awayIntToCycloBase L).toAlgebra
    Module.Basis (Fin L.totient) (Localization.Away (L : ℤ)) (CycloBase L) := by
  classical
  let R := Localization.Away (L : ℤ)
  let D := CycloBase L
  let _ : Algebra R D := (awayIntToCycloBase L).toAlgebra
  let hspec := exists_traceDual_basis_cycloBase L
  let dual := hspec.choose
  have hdual := hspec.choose_spec.1
  have hspan := hspec.choose_spec.2
  have hli : LinearIndependent R (fun i : Fin L.totient ↦ cycloZeta L ^ (i : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    apply localizationAwayIntToRat_injective L
    rw [map_zero]
    have hmul : (∑ i : Fin L.totient, awayIntToCycloBase L (c i) * cycloZeta L ^ (i : ℕ)) *
        dual j = 0 := by
      have hc' : ∑ i : Fin L.totient, awayIntToCycloBase L (c i) * cycloZeta L ^ (i : ℕ) = 0 := hc
      rw [hc', zero_mul]
    have htr := congrArg (fun x : D ↦ Algebra.trace ℚ (CycloField L)
      (algebraMap D (CycloField L) x)) hmul
    rw [map_zero, map_zero, Finset.sum_mul, map_sum, map_sum] at htr
    have hcomp_R (r : R) : algebraMap D (CycloField L) (awayIntToCycloBase L r) =
        algebraMap ℚ (CycloField L) (localizationAwayIntToRat L r) := by
      have hc : (algebraMap D (CycloField L)).comp (awayIntToCycloBase L) =
          (algebraMap ℚ (CycloField L)).comp (localizationAwayIntToRat L) := by
        apply IsLocalization.ringHom_ext (Submonoid.powers (L : ℤ))
        exact RingHom.ext_int _ _
      exact RingHom.congr_fun hc r
    have hterm (i : Fin L.totient) :
        Algebra.trace ℚ (CycloField L)
          (algebraMap D (CycloField L) (awayIntToCycloBase L (c i) * cycloZeta L ^ (i : ℕ) *
            dual j)) =
          localizationAwayIntToRat L (c i) * (if i = j then 1 else 0) := by
      rw [mul_assoc, map_mul, hcomp_R (c i),
        ← Algebra.smul_def, map_smul, smul_eq_mul, hdual i j]
    simp only [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      at htr
    exact htr
  have hsp : ⊤ ≤ Submodule.span R (Set.range fun i : Fin L.totient ↦ cycloZeta L ^ (i : ℕ)) := by
    rintro x -
    obtain ⟨c, rfl⟩ := hspan x
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨i, rfl⟩)
  exact Module.Basis.mk hli hsp

/-- `CycloBase L` is faithfully flat over `Localization.Away (L : ℤ)`. -/
theorem faithfullyFlat_cycloBase (L : ℕ) [NeZero L] :
    let _ : Algebra (Localization.Away (L : ℤ)) (CycloBase L) := (awayIntToCycloBase L).toAlgebra
    Module.FaithfullyFlat (Localization.Away (L : ℤ)) (CycloBase L) := by
  let _ : Algebra (Localization.Away (L : ℤ)) (CycloBase L) := (awayIntToCycloBase L).toAlgebra
  have _ : Module.Free (Localization.Away (L : ℤ)) (CycloBase L) :=
    Module.Free.of_basis (cycloBaseBasis L)
  infer_instance

end CycloBaseFlat

/-! ### Section 3: Field-Fiber Regularity of `Y1InfRingCyclo` -/

section FiberRegularity

/-- Formal cusp completion of any field fiber `k ⊗[CycloBase L] Y1InfRingCyclo L h4`:
`k⟦X⟧ ⊗[k[X]] (k ⊗[D] Y1InfRingCyclo L h4) ≃+* (CuspIndex L → k⟦X⟧)`. -/
def y1InfRingCycloFiberPowerSeriesEquiv (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (k : Type) [Field k] [Algebra (CycloBase L) k] :
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    let D := CycloBase L
    let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
    let _ : Algebra D (Y1InfRingCyclo L h4) :=
      ((algebraMap D[X] (Y1InfRingCyclo L h4)).comp Polynomial.C).toAlgebra
    let _ : Algebra k[X] (k ⊗[D] Y1InfRingCyclo L h4) :=
      (Polynomial.eval₂RingHom
        (Algebra.TensorProduct.includeLeftRingHom (R := D) (A := k) (B := Y1InfRingCyclo L h4))
        ((1 : k) ⊗ₜ[D] algebraMap D[X] (Y1InfRingCyclo L h4) Polynomial.X)).toAlgebra
    (k⟦X⟧ ⊗[k[X]] (k ⊗[D] Y1InfRingCyclo L h4)) ≃+* (CuspIndex L → k⟦X⟧) := by
  classical
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  let D := CycloBase L
  let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
  let _ : Algebra D (Y1InfRingCyclo L h4) :=
    ((algebraMap D[X] (Y1InfRingCyclo L h4)).comp Polynomial.C).toAlgebra
  have _ : IsScalarTower D D[X] (Y1InfRingCyclo L h4) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let B := Y1InfRingCyclo L h4
  let _ : Algebra k[X] (k ⊗[D] B) :=
    (Polynomial.eval₂RingHom
      (Algebra.TensorProduct.includeLeftRingHom (R := D) (A := k) (B := B))
      ((1 : k) ⊗ₜ[D] algebraMap D[X] B Polynomial.X)).toAlgebra
  let _ : Algebra D⟦X⟧ k⟦X⟧ := (PowerSeries.map (algebraMap D k)).toAlgebra
  let _ : Algebra D[X] k⟦X⟧ :=
    ((PowerSeries.map (algebraMap D k)).comp Polynomial.coeToPowerSeries.ringHom).toAlgebra
  have _ : IsScalarTower D[X] D⟦X⟧ k⟦X⟧ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let e1 : (k⟦X⟧ ⊗[k[X]] (k ⊗[D] B)) ≃+* (k⟦X⟧ ⊗[D[X]] B) :=
    powerSeriesFiberTensorEquiv (D := D) (k := k) (B := B)
  let e2 : (k⟦X⟧ ⊗[D[X]] B) ≃+* (k⟦X⟧ ⊗[D⟦X⟧] (D⟦X⟧ ⊗[D[X]] B)) :=
    (Algebra.TensorProduct.cancelBaseChange D[X] D⟦X⟧ k⟦X⟧ k⟦X⟧ B).symm.toRingEquiv
  let e3 : (k⟦X⟧ ⊗[D⟦X⟧] (D⟦X⟧ ⊗[D[X]] B)) ≃+*
      (k⟦X⟧ ⊗[D⟦X⟧] ((c : CuspIndex L) → TateBranchSeries D (cuspWidth c : ℕ))) :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : k⟦X⟧ ≃ₐ[k⟦X⟧] k⟦X⟧)
      (y1InfRingCycloTensorPowerSeriesEquiv L h4)).toRingEquiv
  let e4 : (k⟦X⟧ ⊗[D⟦X⟧] ((c : CuspIndex L) → TateBranchSeries D (cuspWidth c : ℕ))) ≃+*
      ((c : CuspIndex L) → k⟦X⟧ ⊗[D⟦X⟧] TateBranchSeries D (cuspWidth c : ℕ)) :=
    piDepScalarRightEquiv (A := D⟦X⟧) (R := k⟦X⟧) (fun c : CuspIndex L ↦
      TateBranchSeries D (cuspWidth c : ℕ))
  let e5 : ((c : CuspIndex L) → k⟦X⟧ ⊗[D⟦X⟧] TateBranchSeries D (cuspWidth c : ℕ)) ≃+*
      (CuspIndex L → k⟦X⟧) :=
    RingEquiv.piCongrRight fun c ↦
      (tateBranchBaseChangeEquiv (algebraMap D k) (cuspWidth c : ℕ)).toRingEquiv.trans
        (TateBranchSeries.toPowerSeriesEquiv k (cuspWidth c : ℕ))
  exact e1.trans (e2.trans (e3.trans (e4.trans e5)))

/-- Abstract faithfully flat descent of regularity at a prime `𝔮` containing `X` when
`k⟦X⟧ ⊗[k[X]] A ≃+* (ι → k⟦X⟧)`. -/
private theorem isRegularLocalRing_atPrime_of_powerSeries_ringEquiv {k A : Type} {ι : Type}
    [Field k] [CommRing A] [Algebra k[X] A] [Finite ι]
    (eProd : (k⟦X⟧ ⊗[k[X]] A) ≃+* (ι → k⟦X⟧))
    (𝔮 : Ideal A) [𝔮.IsPrime] (hX : algebraMap k[X] A Polynomial.X ∈ 𝔮) :
    IsRegularLocalRing (Localization.AtPrime 𝔮) := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  let P₀ : Ideal k[X] := Ideal.span {(Polynomial.X : k[X])}
  have hP₀_max : P₀.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
  have _ : P₀.IsPrime := hP₀_max.isPrime
  have hunder : 𝔮.under k[X] = P₀ := by
    have hle : P₀ ≤ 𝔮.under k[X] := by
      rw [Ideal.span_singleton_le_iff_mem]
      exact hX
    exact (hP₀_max.eq_of_le (‹𝔮.IsPrime›.comap _).ne_top hle).symm
  have _ : 𝔮.LiesOver P₀ := ⟨hunder.symm⟩
  let S₀ := Localization.AtPrime P₀
  let A𝔮 := Localization.AtPrime 𝔮
  let _ : Algebra S₀ A𝔮 := Localization.AtPrime.algebraOfLiesOver P₀ 𝔮
  let φPS : S₀ →+* k⟦X⟧ :=
    IsLocalization.lift (M := P₀.primeCompl)
      (g := Polynomial.coeToPowerSeries.ringHom (R := k))
      (by
        rintro ⟨p, hp⟩
        change IsUnit (p : k⟦X⟧)
        rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
          Polynomial.coeff_coe, isUnit_iff_ne_zero]
        intro h0; apply hp
        rw [SetLike.mem_coe, Ideal.mem_span_singleton]
        exact Polynomial.X_dvd_iff.mpr h0)
  let _ : Algebra S₀ k⟦X⟧ := φPS.toAlgebra
  have _ : IsScalarTower k[X] S₀ k⟦X⟧ := IsScalarTower.of_algebraMap_eq fun p ↦
    (IsLocalization.lift_eq (M := P₀.primeCompl) _ p).symm
  have _ : Module.FaithfullyFlat S₀ k⟦X⟧ := faithfullyFlat_localization_X_powerSeries k
  let _ : Algebra A𝔮 (k⟦X⟧ ⊗[S₀] A𝔮) := Algebra.TensorProduct.rightAlgebra
  have _ : Module.FaithfullyFlat A𝔮 (k⟦X⟧ ⊗[S₀] A𝔮) :=
    faithfullyFlat_rightAlgebra_tensor (R := S₀) (S := k⟦X⟧) (A := A𝔮)
  let eTen : k⟦X⟧ ⊗[k[X]] A𝔮 ≃+* k⟦X⟧ ⊗[S₀] A𝔮 :=
    tensorLocalizationChangeEquiv (R := k[X]) (S := S₀) (C := k⟦X⟧) (D := A𝔮) P₀.primeCompl
  have _ : IsRegularRing (ι → k⟦X⟧) := by
    have _ : IsRegularLocalRing k⟦X⟧ := TauCeti.PowerSeries.isRegularLocalRing
    have _ : IsRegularRing k⟦X⟧ := TauCeti.isRegularRing_of_isRegularLocalRing
    have _ : Algebra.Etale k⟦X⟧ (ι → k⟦X⟧) := inferInstance
    exact TauCeti.IsRegularRing.of_smooth (R := k⟦X⟧)
  have _ : IsRegularRing (k⟦X⟧ ⊗[k[X]] A) := IsRegularRing.of_ringEquiv eProd.symm
  let _ : Algebra A (k⟦X⟧ ⊗[k[X]] A) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra (k⟦X⟧ ⊗[k[X]] A) (k⟦X⟧ ⊗[k[X]] A𝔮) :=
    (Algebra.TensorProduct.map (AlgHom.id k[X] k⟦X⟧)
      (IsScalarTower.toAlgHom k[X] A A𝔮)).toRingHom.toAlgebra
  let M : Submonoid (k⟦X⟧ ⊗[k[X]] A) :=
    Algebra.algebraMapSubmonoid (k⟦X⟧ ⊗[k[X]] A) 𝔮.primeCompl
  have _ : IsLocalization M (k⟦X⟧ ⊗[k[X]] A𝔮) :=
    isLocalization_tensorLeft (R := k[X]) (C := k⟦X⟧) (B := A) (S := A𝔮) 𝔮.primeCompl
  have _ : IsRegularRing (k⟦X⟧ ⊗[k[X]] A𝔮) := TauCeti.IsRegularRing.of_isLocalization M _
  have _ : IsRegularRing (k⟦X⟧ ⊗[S₀] A𝔮) := IsRegularRing.of_ringEquiv eTen
  have _ : IsRegularRing A𝔮 :=
    TauCeti.IsRegularRing.of_faithfullyFlat (R := A𝔮) (S := k⟦X⟧ ⊗[S₀] A𝔮)
  exact IsRegularLocalRing.of_isRegularRing_of_isLocalRing _

/-- Base change of `Localization.Away b` along `D → k`:
`Localization.Away ((1 : k) ⊗ₜ[D] b) ≃+* k ⊗[D] Localization.Away b`. -/
private def localizationAwayTensorEquiv {D k B : Type*} [CommRing D] [CommRing k] [CommRing B]
    [Algebra D k] [Algebra D B] (b : B) :
    Localization.Away ((1 : k) ⊗ₜ[D] b) ≃+* (k ⊗[D] Localization.Away b) := by
  let A := k ⊗[D] B
  let tA : A := (1 : k) ⊗ₜ[D] b
  let B_loc := Localization.Away b
  let _ : Algebra A (k ⊗[D] B_loc) :=
    (Algebra.TensorProduct.map (AlgHom.id D k)
      (IsScalarTower.toAlgHom D B B_loc)).toRingHom.toAlgebra
  have _ : IsLocalization.Away tA (k ⊗[D] B_loc) := by
    let _ : Algebra B A := Algebra.TensorProduct.rightAlgebra
    have hsub : Algebra.algebraMapSubmonoid A (Submonoid.powers b) = Submonoid.powers tA := by
      ext x
      constructor
      · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
        refine ⟨n, ?_⟩
        change tA ^ n = (1 : k) ⊗ₜ[D] (b ^ n)
        induction n with
        | zero => rw [pow_zero, pow_zero]; rfl
        | succ m ih => rw [pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, one_mul, pow_succ]
      · rintro ⟨n, rfl⟩
        refine ⟨b ^ n, ⟨n, rfl⟩, ?_⟩
        change (1 : k) ⊗ₜ[D] (b ^ n) = tA ^ n
        induction n with
        | zero => rw [pow_zero, pow_zero]; rfl
        | succ m ih =>
          rw [pow_succ (a := b), pow_succ (a := tA), ← ih,
            Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have h1 : IsLocalization (Algebra.algebraMapSubmonoid A (Submonoid.powers b)) (k ⊗[D] B_loc) :=
      isLocalization_tensorLeft (R := D) (C := k) (B := B) (S := B_loc) (Submonoid.powers b)
    rwa [hsub] at h1
  exact (IsLocalization.algEquiv (Submonoid.powers tA)
    (Localization.Away tA) (k ⊗[D] B_loc)).toRingEquiv

/-- Transport of `Localization.Away` across a ring equivalence `e : A ≃+* B` sending `a ↦ b`. -/
private def localizationAwayRingEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    {a : A} {b : B} (hab : e a = b) :
    Localization.Away a ≃+* Localization.Away b := by
  let _ : Algebra B (Localization.Away a) :=
    ((algebraMap A (Localization.Away a)).comp e.symm.toRingHom).toAlgebra
  have _ : IsLocalization.Away b (Localization.Away a) := by
    refine ⟨⟨?_, ?_, ?_⟩⟩
    · rintro ⟨_, n, rfl⟩
      have hu : IsUnit (algebraMap A (Localization.Away a) (a ^ n)) :=
        IsLocalization.map_units (M := Submonoid.powers a) _ ⟨a ^ n, n, rfl⟩
      simpa [RingHom.algebraMap_toAlgebra, ← hab, map_pow] using hu
    · intro z
      obtain ⟨⟨u, ⟨_, n, rfl⟩⟩, hu⟩ := IsLocalization.surj (Submonoid.powers a) z
      refine ⟨⟨e u, ⟨b ^ n, n, rfl⟩⟩, ?_⟩
      simpa [RingHom.algebraMap_toAlgebra, ← hab, map_pow] using hu
    · intro x y hxy
      obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers a) _).mp hxy
      refine ⟨⟨b ^ n, n, rfl⟩, ?_⟩
      have h2 := congrArg e hn
      simpa [map_mul, map_pow, hab] using h2
  exact (IsLocalization.algEquiv (Submonoid.powers b)
    (Localization.Away a) (Localization.Away b)).toRingEquiv

/-- Abstract localization-at-a-prime regularity from regularity of `Localization.Away t`. -/
private theorem isRegularLocalRing_atPrime_of_away {A : Type*} [CommRing A] (t : A)
    [IsRegularRing (Localization.Away t)] (𝔮 : Ideal A) [𝔮.IsPrime] (ht : t ∉ 𝔮) :
    IsRegularLocalRing (Localization.AtPrime 𝔮) := by
  let φ : Localization.Away t →+* Localization.AtPrime 𝔮 :=
    IsLocalization.Away.lift t (g := algebraMap A (Localization.AtPrime 𝔮))
      (IsLocalization.map_units (M := 𝔮.primeCompl) (Localization.AtPrime 𝔮) ⟨t, ht⟩)
  let _ : Algebra (Localization.Away t) (Localization.AtPrime 𝔮) := φ.toAlgebra
  have _ : IsScalarTower A (Localization.Away t) (Localization.AtPrime 𝔮) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (IsLocalization.Away.lift_eq t _ a).symm
  have _ : IsLocalization
      (Algebra.algebraMapSubmonoid (Localization.Away t) 𝔮.primeCompl)
      (Localization.AtPrime 𝔮) :=
    IsLocalization.isLocalization_of_submonoid_le
      (Localization.Away t) (Localization.AtPrime 𝔮) (Submonoid.powers t) 𝔮.primeCompl
      (by rintro _ ⟨n, rfl⟩; exact 𝔮.primeCompl.pow_mem ht n)
  have _ : IsRegularRing (Localization.AtPrime 𝔮) :=
    TauCeti.IsRegularRing.of_isLocalization
      (Algebra.algebraMapSubmonoid (Localization.Away t) 𝔮.primeCompl) _
  exact IsRegularLocalRing.of_isRegularRing_of_isLocalRing _

/-- **Every field fiber `k ⊗[CycloBase L] Y1InfRingCyclo L h4` is a regular ring**. -/
theorem isRegularRing_fiber_y1InfRingCyclo (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (k : Type) [Field k] [Algebra (CycloBase L) k] :
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    let D := CycloBase L
    let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
    let _ : Algebra D (Y1InfRingCyclo L h4) :=
      ((algebraMap D[X] (Y1InfRingCyclo L h4)).comp Polynomial.C).toAlgebra
    IsRegularRing (k ⊗[D] Y1InfRingCyclo L h4) := by
  classical
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  let D := CycloBase L
  let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
  let _ : Algebra D (Y1InfRingCyclo L h4) :=
    ((algebraMap D[X] (Y1InfRingCyclo L h4)).comp Polynomial.C).toAlgebra
  have _ : IsScalarTower D D[X] (Y1InfRingCyclo L h4) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let B := Y1InfRingCyclo L h4
  let A := k ⊗[D] B
  have _ : Module.Finite D[X] B := moduleFinite_y1InfRingCyclo L h4
  let tB : B := algebraMap D[X] B Polynomial.X
  let tA : A := (1 : k) ⊗ₜ[D] tB
  let φPoly : k[X] →+* A :=
    Polynomial.eval₂RingHom (Algebra.TensorProduct.includeLeftRingHom (R := D) (A := k) (B := B)) tA
  let _ : Algebra k[X] A := φPoly.toAlgebra
  have hA_fin : Module.Finite k[X] A := moduleFinite_fiber_polynomial (D := D) (k := k) (B := B)
  have _ : IsNoetherianRing A :=
    isNoetherian_of_tower k[X] (isNoetherian_of_isNoetherianRing_of_finite k[X] A)
  rw [isRegularRing_iff]
  intro 𝔮 h𝔮
  by_cases ht : tA ∈ 𝔮
  · -- Case 1 (`tA ∈ 𝔮`): faithfully flat descent from `k⟦X⟧ ⊗[k[X]] A ≃+* (CuspIndex L → k⟦X⟧)`.
    exact isRegularLocalRing_atPrime_of_powerSeries_ringEquiv
      (y1InfRingCycloFiberPowerSeriesEquiv L h4 k) 𝔮 (by
        change φPoly Polynomial.X ∈ 𝔮
        simpa [φPoly, tA] using ht)
  · -- Case 2 (`tA ∉ 𝔮`): localize at `tA` and compare with `Localization.Away (y1JInvariant k L)`.
    have hLD : IsUnit (L : D) := by
      have hLR : IsUnit (L : Localization.Away (L : ℤ)) := by
        simpa only [map_natCast] using
          IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (L : ℤ)) (L : ℤ)
      simpa only [map_natCast] using hLR.map (awayIntToCycloBase L)
    have hLk : IsUnit (L : k) := by simpa only [map_natCast] using hLD.map (algebraMap D k)
    have _ : Algebra.Smooth k (Y1CoordRing k L) := smooth_y1CoordRing_of_isUnit k L h4 hLk
    have _ : IsRegularRing (Y1CoordRing k L) := TauCeti.IsRegularRing.of_smooth (R := k)
    have _ : IsRegularRing (Localization.Away (y1JInvariant k L)) :=
      TauCeti.IsRegularRing.of_isLocalization (Submonoid.powers (y1JInvariant k L)) _
    let eB_loc : Localization.Away tA ≃+* k ⊗[D] Localization.Away tB :=
      localizationAwayTensorEquiv (D := D) (k := k) (B := B) tB
    let eGL : k ⊗[D] Localization.Away tB ≃+* k ⊗[D] Localization.Away (y1JInvariant D L) :=
      (Algebra.TensorProduct.congr (AlgEquiv.refl (R := D) (A₁ := k))
        (y1InfCycloOverlapEquiv L h4)).toRingEquiv
    let eBC := y1CoordRingBaseChangeEquiv D k L h4 hLD
    have hjA : eBC ((1 : k) ⊗ₜ[D] y1JInvariant D L) = y1JInvariant k L := by
      dsimp only [eBC]
      rw [y1CoordRingBaseChangeEquiv_tmul, map_one, one_mul, y1CoordRingMap_y1JInvariant]
    let eY_loc : k ⊗[D] Localization.Away (y1JInvariant D L) ≃+*
        Localization.Away (y1JInvariant k L) :=
      (localizationAwayTensorEquiv (D := D) (k := k) (B := Y1CoordRing D L)
        (y1JInvariant D L)).symm.trans (localizationAwayRingEquiv eBC.toRingEquiv hjA)
    have _ : IsRegularRing (Localization.Away tA) :=
      IsRegularRing.of_ringEquiv ((eB_loc.trans eGL).trans eY_loc).symm
    exact isRegularLocalRing_atPrime_of_away tA 𝔮 ht

end FiberRegularity

/-! ### Section 4: Smoothness of `Y1InfRingCyclo` and Descent to `Y1InfRing` over `ℤ[1/L]` -/

section SmoothDescent

/-- **Smoothness of `Y1InfRingCyclo L h4` over `CycloBase L`**. -/
theorem smooth_y1InfRingCyclo (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    let D := CycloBase L
    let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
    let _ : Algebra D (Y1InfRingCyclo L h4) :=
      ((algebraMap D[X] (Y1InfRingCyclo L h4)).comp Polynomial.C).toAlgebra
    Algebra.Smooth D (Y1InfRingCyclo L h4) := by
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  let D := CycloBase L
  let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
  let _ : Algebra D (Y1InfRingCyclo L h4) :=
    ((algebraMap D[X] (Y1InfRingCyclo L h4)).comp Polynomial.C).toAlgebra
  let B := Y1InfRingCyclo L h4
  have hfl_fp := moduleFlat_y1InfRingCyclo L h4
  have _ : Module.Flat D B := hfl_fp.1
  have _ : Algebra.FinitePresentation D B := hfl_fp.2
  refine Algebra.Smooth.of_formallySmooth_fiber fun I _ ↦ ?_
  let F := I.ResidueField
  let Ω := AlgebraicClosure F
  have _ : PerfectField Ω := inferInstance
  have _ : IsRegularRing (Ω ⊗[D] B) := isRegularRing_fiber_y1InfRingCyclo L h4 Ω
  have _ : Algebra.FinitePresentation Ω (Ω ⊗[D] B) := inferInstance
  have _ : Algebra.FormallySmooth Ω (Ω ⊗[D] B) :=
    formallySmooth_of_isRegularRing_of_perfectField (k := Ω) (A := Ω ⊗[D] B)
  have _ : Algebra.Smooth Ω (Ω ⊗[D] B) :=
    { formallySmooth := inferInstance, finitePresentation := inferInstance }
  let eCan : (Ω ⊗[F] (F ⊗[D] B)) ≃ₐ[Ω] (Ω ⊗[D] B) :=
    Algebra.TensorProduct.cancelBaseChange D F Ω Ω B
  have _ : Algebra.Smooth Ω (Ω ⊗[F] (F ⊗[D] B)) :=
    { formallySmooth := Algebra.FormallySmooth.of_equiv eCan.symm
      finitePresentation := Algebra.FinitePresentation.equiv eCan.symm }
  have _ : Module.FaithfullyFlat F Ω := inferInstance
  have _ : Algebra.Smooth F (F ⊗[D] B) :=
    Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat Ω
  exact inferInstance

/-- **Smoothness of the infinity chart `Y1InfRing L h4` over `Localization.Away (L : ℤ)`** for
every integer level `L ≥ 4`. -/
theorem smooth_y1InfRing (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) :=
      isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
    let R := Localization.Away (L : ℤ)
    let _ : Algebra R[X] (Y1FunctionField ℚ L) := (y1InvJPolyHom L h4).toAlgebra
    let _ : Algebra R (Y1InfRing L h4) :=
      ((algebraMap R[X] (Y1InfRing L h4)).comp Polynomial.C).toAlgebra
    Algebra.Smooth R (Y1InfRing L h4) := by
  let _ : IsDomain (Y1CoordRing ℚ L) :=
    isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  let R := Localization.Away (L : ℤ)
  let D := CycloBase L
  let _ : Algebra R D := (awayIntToCycloBase L).toAlgebra
  let _ : Algebra R[X] (Y1FunctionField ℚ L) := (y1InvJPolyHom L h4).toAlgebra
  let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
  let _ : Algebra R (Y1InfRing L h4) :=
    ((algebraMap R[X] (Y1InfRing L h4)).comp Polynomial.C).toAlgebra
  let _ : Algebra D (Y1InfRingCyclo L h4) :=
    ((algebraMap D[X] (Y1InfRingCyclo L h4)).comp Polynomial.C).toAlgebra
  have _ : Module.FaithfullyFlat R D := faithfullyFlat_cycloBase L
  have _ : Algebra.Smooth D (Y1InfRingCyclo L h4) := smooth_y1InfRingCyclo L h4
  have _ : Algebra.Smooth D (D ⊗[R] Y1InfRing L h4) :=
    { formallySmooth := Algebra.FormallySmooth.of_equiv (y1InfRingBaseChangeCycloEquiv L h4).symm
      finitePresentation :=
        Algebra.FinitePresentation.equiv (y1InfRingBaseChangeCycloEquiv L h4).symm }
  exact Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat D

end SmoothDescent

end PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization
