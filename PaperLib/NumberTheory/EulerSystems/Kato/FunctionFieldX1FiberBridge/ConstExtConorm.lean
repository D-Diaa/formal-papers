/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import
  PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge.FunctionFieldPicardEquiv
public import
  PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.AlgebraicPicardDescent

import all PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge.FunctionFieldPicardEquiv
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.AlgebraicPicardDescent

import Mathlib.RingTheory.Flat.Basic
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Existence

/-!
# Polymorphic Constant-Extension Base Change and Conorm Equivariance

Proves polymorphic constant-extension tower base-change equivalences and automorphism equivariance
of the degree-zero Picard conorm for algebraic function fields:

1. `constExtBaseChangeEquiv`: `FractionRing (FractionRing (F ⊗[k] K) ⊗[K] M) ≃ₐ[M]
   FractionRing (F ⊗[k] M)`.
2. `placeConorm_equivOfAlgEquiv` & `conormPicZero_algEquiv`: equivariance of `placeConorm` and
   `conormPicZero` under base-field-fixing automorphisms `e : F ≃ₐ[k] F`.
3. `coe_degreeZeroClassGroupEquivOfAlgEquiv_eq_smul`: compatibility of
   `degreeZeroClassGroupEquivOfAlgEquiv` with the automorphism action on `ClassGroup`.
-/

public noncomputable section

open Function TauCeti TauCeti.AlgebraicGeometry TensorProduct
open PaperLib.GaloisRepresentation.ModularNewform.AlgebraicPicardDescent
open scoped TensorProduct

namespace PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

/-! ### Section 1: Polymorphic Base-Change Equivalence and Conorm Equivariance -/

section PolymorphicConstExtBaseChange

private lemma algebraMap_tensor_injective {k K M F : Type*} [Field k] [Field K] [Field M]
    [Algebra k K] [Algebra k M] [Algebra K M] [IsScalarTower k K M] [Field F] [Algebra k F] :
    Function.Injective
      (Algebra.TensorProduct.map (AlgHom.id k F) (IsScalarTower.toAlgHom k K M)) := by
  have hinj : Function.Injective
      (LinearMap.lTensor F (IsScalarTower.toAlgHom k K M).toLinearMap) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (algebraMap K M).injective
  have heq : ⇑(Algebra.TensorProduct.map (AlgHom.id k F) (IsScalarTower.toAlgHom k K M)) =
      ⇑(LinearMap.lTensor F (IsScalarTower.toAlgHom k K M).toLinearMap) := by
    funext x
    induction x using TensorProduct.inductionOn with
    | tmul f c => rfl
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy]
  rw [heq]
  exact hinj

private def constExtTowerMapToBaseChangeGen {k K M F FK FM FKM : Type*}
    [Field k] [Field K] [Field M] [Algebra k K] [Algebra k M] [Algebra K M] [IsScalarTower k K M]
    [Field F] [Algebra k F]
    [Field FK] [Algebra (F ⊗[k] K) FK] [IsFractionRing (F ⊗[k] K) FK]
    [Algebra k FK] [Algebra K FK] [Algebra F FK]
    [IsScalarTower k (F ⊗[k] K) FK] [IsScalarTower K (F ⊗[k] K) FK] [IsScalarTower F (F ⊗[k] K) FK]
    [IsScalarTower k K FK] [IsScalarTower k F FK]
    [Field FM] [Algebra (F ⊗[k] M) FM] [IsFractionRing (F ⊗[k] M) FM]
    [Algebra k FM] [Algebra M FM]
    [IsScalarTower k (F ⊗[k] M) FM] [IsScalarTower M (F ⊗[k] M) FM]
    [Field FKM] [Algebra (FK ⊗[K] M) FKM] [IsFractionRing (FK ⊗[K] M) FKM]
    [Algebra k FKM] [Algebra M FKM]
    [IsScalarTower k (FK ⊗[K] M) FKM] [IsScalarTower M (FK ⊗[K] M) FKM] :
    { Θ : FM →ₐ[M] FKM // ∀ (f : F) (m : M),
      Θ (algebraMap (F ⊗[k] M) FM (f ⊗ₜ[k] m)) =
        algebraMap (FK ⊗[K] M) FKM (algebraMap F FK f ⊗ₜ[K] m) } := by
  let ιFM : F ⊗[k] K →ₐ[k] FM :=
    (IsScalarTower.toAlgHom k (F ⊗[k] M) FM).comp
      (Algebra.TensorProduct.map (AlgHom.id k F) (IsScalarTower.toAlgHom k K M))
  have hιFM_inj : Function.Injective ιFM :=
    (IsFractionRing.injective (F ⊗[k] M) FM).comp
      (algebraMap_tensor_injective (k := k) (K := K) (M := M) (F := F))
  let jFK_k : FK →ₐ[k] FM := IsFractionRing.liftAlgHom hιFM_inj
  let _ : Algebra K FM := ((algebraMap M FM).comp (algebraMap K M)).toAlgebra
  have _ : IsScalarTower K M FM := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hjFK_K : ∀ c : K, jFK_k (algebraMap K FK c) = algebraMap K FM c := fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K (F ⊗[k] K) FK, IsFractionRing.liftAlgHom_apply,
      IsFractionRing.lift_algebraMap]
    change algebraMap (F ⊗[k] M) FM ((1 : F) ⊗ₜ[k] algebraMap K M c) = algebraMap K FM c
    rw [IsScalarTower.algebraMap_apply K M FM, IsScalarTower.algebraMap_apply M (F ⊗[k] M) FM]
    rfl
  let jFK : FK →ₐ[K] FM := { jFK_k with commutes' := hjFK_K }
  let ψ : FK ⊗[K] M →ₐ[K] FM :=
    Algebra.TensorProduct.lift jFK (IsScalarTower.toAlgHom K M FM) fun _ _ ↦ Commute.all _ _
  let fToTens : F →ₐ[k] FK ⊗[K] M :=
    { toRingHom := Algebra.TensorProduct.includeLeftRingHom.comp (algebraMap F FK)
      commutes' := fun r ↦ by
        change algebraMap F FK (algebraMap k F r) ⊗ₜ[K] (1 : M) =
          algebraMap k (FK ⊗[K] M) r
        rw [← IsScalarTower.algebraMap_apply k F FK, IsScalarTower.algebraMap_apply k K FK,
          IsScalarTower.algebraMap_apply k K (FK ⊗[K] M)]
        rfl }
  let mToTens : M →ₐ[k] FK ⊗[K] M :=
    { toRingHom := (Algebra.TensorProduct.includeRight (R := K) (A := FK) (B := M)).toRingHom
      commutes' := fun r ↦ by
        change (1 : FK) ⊗ₜ[K] algebraMap k M r = algebraMap k (FK ⊗[K] M) r
        rw [IsScalarTower.algebraMap_apply k K M, show algebraMap K M (algebraMap k K r) =
            algebraMap k K r • (1 : M) by rw [Algebra.smul_def, mul_one],
          TensorProduct.tmul_smul, show (1 : FK) ⊗ₜ[K] (1 : M) = 1 from rfl,
          Algebra.smul_def, mul_one, ← IsScalarTower.algebraMap_apply k K (FK ⊗[K] M)] }
  let θ₀ : F ⊗[k] M →ₐ[k] FK ⊗[K] M :=
    Algebra.TensorProduct.lift fToTens mToTens fun _ _ ↦ Commute.all _ _
  have hθ_tmul : ∀ (f : F) (m : M), θ₀ (f ⊗ₜ[k] m) = algebraMap F FK f ⊗ₜ[K] m := fun f m ↦ by
    dsimp only [θ₀]
    rw [Algebra.TensorProduct.lift_tmul]
    change (algebraMap F FK f ⊗ₜ[K] (1 : M)) * ((1 : FK) ⊗ₜ[K] m) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hψθ : ∀ x : F ⊗[k] M, ψ (θ₀ x) = algebraMap (F ⊗[k] M) FM x := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul f m =>
      rw [hθ_tmul f m]
      dsimp only [ψ]
      rw [Algebra.TensorProduct.lift_tmul]
      have hjf : jFK (algebraMap F FK f) = algebraMap (F ⊗[k] M) FM (f ⊗ₜ[k] (1 : M)) := by
        change jFK_k (algebraMap F FK f) = _
        rw [IsScalarTower.algebraMap_apply F (F ⊗[k] K) FK, IsFractionRing.liftAlgHom_apply,
          IsFractionRing.lift_algebraMap]
        change algebraMap (F ⊗[k] M) FM (f ⊗ₜ[k] algebraMap K M 1) = _
        rw [map_one]
      have hjm : IsScalarTower.toAlgHom K M FM m =
          algebraMap (F ⊗[k] M) FM ((1 : F) ⊗ₜ[k] m) := by
        rw [IsScalarTower.toAlgHom_apply, IsScalarTower.algebraMap_apply M (F ⊗[k] M) FM]
        rfl
      rw [hjf, hjm, ← RingHom.map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy => rw [map_add θ₀, map_add ψ, RingHom.map_add, hx, hy]
  have hθ₀_inj : Function.Injective θ₀ := fun x y hxy ↦
    IsFractionRing.injective (F ⊗[k] M) FM <| by rw [← hψθ x, ← hψθ y, hxy]
  let θ : F ⊗[k] M →ₐ[k] FKM := (IsScalarTower.toAlgHom k (FK ⊗[K] M) FKM).comp θ₀
  have hθ_inj : Function.Injective θ := (IsFractionRing.injective (FK ⊗[K] M) FKM).comp hθ₀_inj
  let Θ_k : FM →ₐ[k] FKM := IsFractionRing.liftAlgHom hθ_inj
  have hΘ_M : ∀ m : M, Θ_k (algebraMap M FM m) = algebraMap M FKM m := fun m ↦ by
    rw [IsScalarTower.algebraMap_apply M (F ⊗[k] M) FM, IsFractionRing.liftAlgHom_apply,
      IsFractionRing.lift_algebraMap]
    change algebraMap (FK ⊗[K] M) FKM (θ₀ ((1 : F) ⊗ₜ[k] m)) = algebraMap M FKM m
    rw [hθ_tmul 1 m, map_one, IsScalarTower.algebraMap_apply M (FK ⊗[K] M) FKM]
    rfl
  refine ⟨{ Θ_k with commutes' := hΘ_M }, fun f m ↦ ?_⟩
  change Θ_k (algebraMap (F ⊗[k] M) FM (f ⊗ₜ[k] m)) = _
  rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  exact congrArg (algebraMap (FK ⊗[K] M) FKM) (hθ_tmul f m)

private def constExtBaseChangeEquivGen {k K M F FK FM FKM : Type*}
    [Field k] [Field K] [Field M] [Algebra k K] [Algebra k M] [Algebra K M] [IsScalarTower k K M]
    [Field F] [Algebra k F]
    [Field FK] [Algebra (F ⊗[k] K) FK] [IsFractionRing (F ⊗[k] K) FK]
    [Algebra k FK] [Algebra K FK] [Algebra F FK]
    [IsScalarTower k (F ⊗[k] K) FK] [IsScalarTower K (F ⊗[k] K) FK] [IsScalarTower F (F ⊗[k] K) FK]
    [IsScalarTower k K FK] [IsScalarTower k F FK]
    [Field FM] [Algebra (F ⊗[k] M) FM] [IsFractionRing (F ⊗[k] M) FM]
    [Algebra k FM] [Algebra M FM]
    [IsScalarTower k (F ⊗[k] M) FM] [IsScalarTower M (F ⊗[k] M) FM]
    [Field FKM] [Algebra (FK ⊗[K] M) FKM] [IsFractionRing (FK ⊗[K] M) FKM]
    [Algebra k FKM] [Algebra M FKM]
    [IsScalarTower k (FK ⊗[K] M) FKM] [IsScalarTower M (FK ⊗[K] M) FKM] :
    FKM ≃ₐ[M] FM := by
  let Θpair :=
    constExtTowerMapToBaseChangeGen (k := k) (K := K) (M := M) (F := F) (FK := FK) (FM := FM)
      (FKM := FKM)
  let Θ : FM →ₐ[M] FKM := Θpair.1
  have hmem_base : ∀ a : F ⊗[k] K,
      algebraMap (FK ⊗[K] M) FKM (algebraMap (F ⊗[k] K) FK a ⊗ₜ[K] (1 : M)) ∈ Θ.fieldRange := by
    intro a
    induction a using TensorProduct.inductionOn with
    | tmul f c =>
      refine ⟨algebraMap (F ⊗[k] M) FM (f ⊗ₜ[k] algebraMap K M c), ?_⟩
      change Θ (algebraMap (F ⊗[k] M) FM (f ⊗ₜ[k] algebraMap K M c)) = _
      rw [Θpair.2 f (algebraMap K M c)]
      congr 1
      have h1 : algebraMap (F ⊗[k] K) FK (f ⊗ₜ[k] c) =
          algebraMap F FK f * algebraMap K FK c := by
        rw [show f ⊗ₜ[k] c = (f ⊗ₜ[k] (1 : K)) * ((1 : F) ⊗ₜ[k] c) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul], RingHom.map_mul,
          IsScalarTower.algebraMap_apply F (F ⊗[k] K) FK,
          IsScalarTower.algebraMap_apply K (F ⊗[k] K) FK]
        rfl
      rw [h1, show algebraMap F FK f * algebraMap K FK c = c • algebraMap F FK f by
        rw [Algebra.smul_def, mul_comm], TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    | add a₁ a₂ h₁ h₂ =>
      rw [RingHom.map_add, TensorProduct.add_tmul, RingHom.map_add]
      exact Θ.fieldRange.add_mem h₁ h₂
  have hmem_FK : ∀ x : FK, algebraMap (FK ⊗[K] M) FKM (x ⊗ₜ[K] (1 : M)) ∈ Θ.fieldRange := by
    intro x
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := F ⊗[k] K) x
    have hb_ne : algebraMap (F ⊗[k] K) FK b ≠ 0 := fun hb2 ↦
      nonZeroDivisors.ne_zero hb (IsFractionRing.injective (F ⊗[k] K) FK
        (hb2.trans (map_zero _).symm))
    have hb0 : algebraMap (FK ⊗[K] M) FKM (algebraMap (F ⊗[k] K) FK b ⊗ₜ[K] (1 : M)) ≠ 0 := by
      intro h0
      have hb1 : algebraMap (F ⊗[k] K) FK b ⊗ₜ[K] (1 : M) = 0 :=
        IsFractionRing.injective (FK ⊗[K] M) FKM (h0.trans (map_zero _).symm)
      have heq : (fun u : FK ↦ u ⊗ₜ[K] (1 : M)) =
          ⇑(LinearMap.lTensor FK (Algebra.linearMap K M)) ∘ ⇑(TensorProduct.rid K FK).symm :=
        funext fun u ↦ by simp
      have hinj : Function.Injective (fun u : FK ↦ u ⊗ₜ[K] (1 : M)) := by
        rw [heq]
        exact (Module.Flat.lTensor_preserves_injective_linearMap (R := K) (M := FK)
          (Algebra.linearMap K M) (algebraMap K M).injective).comp
          (TensorProduct.rid K FK).symm.injective
      exact hb_ne (hinj (hb1.trans (TensorProduct.zero_tmul _ _).symm))
    have hdiv : algebraMap (FK ⊗[K] M) FKM
        ((algebraMap (F ⊗[k] K) FK a / algebraMap (F ⊗[k] K) FK b) ⊗ₜ[K] (1 : M)) =
        algebraMap (FK ⊗[K] M) FKM (algebraMap (F ⊗[k] K) FK a ⊗ₜ[K] (1 : M)) /
        algebraMap (FK ⊗[K] M) FKM (algebraMap (F ⊗[k] K) FK b ⊗ₜ[K] (1 : M)) := by
      rw [eq_div_iff hb0, ← RingHom.map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        div_mul_cancel₀ _ hb_ne]
    rw [hdiv]
    exact Θ.fieldRange.div_mem (hmem_base a) (hmem_base b)
  have hmem_tens : ∀ t : FK ⊗[K] M, algebraMap (FK ⊗[K] M) FKM t ∈ Θ.fieldRange := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul x m =>
      rw [show x ⊗ₜ[K] m = (x ⊗ₜ[K] (1 : M)) * ((1 : FK) ⊗ₜ[K] m) by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul], RingHom.map_mul]
      refine Θ.fieldRange.mul_mem (hmem_FK x) ⟨algebraMap M FM m, ?_⟩
      change Θ (algebraMap M FM m) = _
      rw [Θ.commutes, IsScalarTower.algebraMap_apply M (FK ⊗[K] M) FKM]
      rfl
    | add t₁ t₂ h₁ h₂ => rw [RingHom.map_add]; exact Θ.fieldRange.add_mem h₁ h₂
  have hsurj : Function.Surjective Θ := fun z ↦ by
    obtain ⟨t₁, t₂, _, rfl⟩ := IsFractionRing.div_surjective (A := FK ⊗[K] M) z
    exact Θ.fieldRange.div_mem (hmem_tens t₁) (hmem_tens t₂)
  exact (AlgEquiv.ofBijective Θ ⟨Θ.injective, hsurj⟩).symm

/-- **Polymorphic Base-Change Equivalence for Constant-Field Extensions**:
`FractionRing (FractionRing (F ⊗[k] K) ⊗[K] M) ≃ₐ[M] FractionRing (F ⊗[k] M)`. -/
def constExtBaseChangeEquiv {k K M F : Type*} [Field k] [Field K] [Field M]
    [Algebra k K] [Algebra k M] [Algebra K M] [IsScalarTower k K M] [Field F] [Algebra k F]
    [IsDomain (F ⊗[k] K)] [IsDomain (F ⊗[k] M)] [IsDomain (FractionRing (F ⊗[k] K) ⊗[K] M)] :
    FractionRing (FractionRing (F ⊗[k] K) ⊗[K] M) ≃ₐ[M] FractionRing (F ⊗[k] M) :=
  constExtBaseChangeEquivGen (k := k) (K := K) (M := M) (F := F)
    (FK := FractionRing (F ⊗[k] K)) (FM := FractionRing (F ⊗[k] M))
    (FKM := FractionRing (FractionRing (F ⊗[k] K) ⊗[K] M))

theorem constExtBaseChangeEquiv_symm_algebraMap {k K M F : Type*} [Field k] [Field K] [Field M]
    [Algebra k K] [Algebra k M] [Algebra K M] [IsScalarTower k K M] [Field F] [Algebra k F]
    [IsDomain (F ⊗[k] K)] [IsDomain (F ⊗[k] M)] [IsDomain (FractionRing (F ⊗[k] K) ⊗[K] M)]
    (f : F) (m : M) :
    (constExtBaseChangeEquiv (k := k) (K := K) (M := M) (F := F)).symm
        (algebraMap (F ⊗[k] M) (FractionRing (F ⊗[k] M)) (f ⊗ₜ[k] m)) =
      algebraMap (FractionRing (F ⊗[k] K) ⊗[K] M)
        (FractionRing (FractionRing (F ⊗[k] K) ⊗[K] M))
        (algebraMap F (FractionRing (F ⊗[k] K)) f ⊗ₜ[K] m) := by
  dsimp only [constExtBaseChangeEquiv, constExtBaseChangeEquivGen, AlgEquiv.symm_symm]
  exact (constExtTowerMapToBaseChangeGen (k := k) (K := K) (M := M) (F := F)
    (FK := FractionRing (F ⊗[k] K)) (FM := FractionRing (F ⊗[k] M))
    (FKM := FractionRing (FractionRing (F ⊗[k] K) ⊗[K] M))).2 f m

theorem constExtBaseChangeEquiv_constExtAlgEquiv {k K M F : Type*} [Field k] [Field K] [Field M]
    [Algebra k K] [Algebra k M] [Algebra K M] [IsScalarTower k K M] [Field F] [Algebra k F]
    [IsDomain (F ⊗[k] K)] [IsDomain (F ⊗[k] M)] [IsDomain (FractionRing (F ⊗[k] K) ⊗[K] M)]
    (d : F ≃ₐ[k] F) (z : FractionRing (FractionRing (F ⊗[k] K) ⊗[K] M)) :
    constExtBaseChangeEquiv (k := k) (K := K) (M := M) (F := F)
        (constExtAlgEquiv (K := M) (constExtAlgEquiv (K := K) d) z) =
      constExtAlgEquiv (K := M) d
        (constExtBaseChangeEquiv (k := k) (K := K) (M := M) (F := F) z) := by
  let eBC := constExtBaseChangeEquiv (k := k) (K := K) (M := M) (F := F)
  let e₁ := constExtAlgEquiv (K := M) (constExtAlgEquiv (K := K) d)
  let e₂ := constExtAlgEquiv (K := M) d
  have hsymm : ∀ w : FractionRing (F ⊗[k] M), eBC.symm (e₂ w) = e₁ (eBC.symm w) := by
    have hring : eBC.symm.toRingHom.comp e₂.toRingHom = e₁.toRingHom.comp eBC.symm.toRingHom := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (F ⊗[k] M))
      apply RingHom.ext
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul f m =>
        change eBC.symm (e₂ (algebraMap (F ⊗[k] M) _ (f ⊗ₜ[k] m))) =
          e₁ (eBC.symm (algebraMap (F ⊗[k] M) _ (f ⊗ₜ[k] m)))
        rw [constExtBaseChangeEquiv_symm_algebraMap]
        have he₂ : e₂ (algebraMap (F ⊗[k] M) _ (f ⊗ₜ[k] m)) =
            algebraMap (F ⊗[k] M) _ (d f ⊗ₜ[k] m) := by
          dsimp only [e₂]
          rw [constExtAlgEquiv_apply, constExtAlgHom_algebraMap_tensor, AlgEquiv.coe_toAlgHom]
        have he₁ : e₁ (algebraMap (FractionRing (F ⊗[k] K) ⊗[K] M) _
              (algebraMap F (FractionRing (F ⊗[k] K)) f ⊗ₜ[K] m)) =
            algebraMap (FractionRing (F ⊗[k] K) ⊗[K] M) _
              (constExtAlgEquiv (K := K) d (algebraMap F (FractionRing (F ⊗[k] K)) f) ⊗ₜ[K] m) := by
          dsimp only [e₁]
          rw [constExtAlgEquiv_apply, constExtAlgHom_algebraMap_tensor, AlgEquiv.coe_toAlgHom]
        have hdK : constExtAlgEquiv (K := K) d (algebraMap F (FractionRing (F ⊗[k] K)) f) =
            algebraMap F (FractionRing (F ⊗[k] K)) (d f) := by
          rw [IsScalarTower.algebraMap_apply F (F ⊗[k] K) (FractionRing (F ⊗[k] K)),
            constExtAlgEquiv_apply]
          change constExtAlgHom (K := K) d.toAlgHom
              (algebraMap (F ⊗[k] K) (FractionRing (F ⊗[k] K)) (f ⊗ₜ[k] (1 : K))) = _
          rw [constExtAlgHom_algebraMap_tensor, AlgEquiv.coe_toAlgHom]
          rfl
        rw [he₂, constExtBaseChangeEquiv_symm_algebraMap, he₁, hdK]
      | add t₁ t₂ h₁ h₂ =>
        let L := (eBC.symm.toRingHom.comp e₂.toRingHom).comp
          (algebraMap (F ⊗[k] M) (FractionRing (F ⊗[k] M)))
        let R := (e₁.toRingHom.comp eBC.symm.toRingHom).comp
          (algebraMap (F ⊗[k] M) (FractionRing (F ⊗[k] M)))
        exact ((L.map_add t₁ t₂).trans (congrArg₂ (· + ·) h₁ h₂)).trans (R.map_add t₁ t₂).symm
    exact fun w ↦ RingHom.congr_fun hring w
  apply eBC.symm.injective
  rw [eBC.symm_apply_apply, hsymm, eBC.symm_apply_apply]

/-- **Equivariance of `placeConorm` under `F ≃ₐ[k] F`**:
`(e ⊗ id) • placeConorm hF P = placeConorm hF (e • P)`. -/
theorem placeConorm_equivOfAlgEquiv {k K F : Type*} [Field k] [IsAlgClosed k] [Field K]
    [Algebra k K] [Field F] [Algebra k F] [IsDomain (F ⊗[k] K)]
    (hF : IsFunctionField k F) (e : F ≃ₐ[k] F) (P : Place k F) :
    Place.equivOfRingEquiv (RingEquiv.refl K) (constExtAlgEquiv (K := K) e).toRingEquiv
        (fun c ↦ (constExtAlgEquiv (K := K) e).commutes c) (placeConorm (K := K) hF P) =
      placeConorm (K := K) hF
        (Place.equivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv (fun c ↦ e.commutes c) P) := by
  let eK := constExtAlgEquiv (K := K) e
  let P' := Place.equivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv (fun c ↦ e.commutes c) P
  have hsymm_tensor : ∀ x : F ⊗[k] K,
      eK.symm (algebraMap (F ⊗[k] K) (FractionRing (F ⊗[k] K)) x) =
        algebraMap (F ⊗[k] K) (FractionRing (F ⊗[k] K))
          (Algebra.TensorProduct.map e.symm.toAlgHom (AlgHom.id k K) x) := fun x ↦ by
    apply eK.injective
    rw [eK.apply_symm_apply]
    induction x using TensorProduct.inductionOn with
    | tmul f c =>
      simp only [Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, AlgHom.id_apply]
      dsimp only [eK]
      rw [constExtAlgEquiv_apply, constExtAlgHom_algebraMap_tensor, AlgEquiv.coe_toAlgHom,
        e.apply_symm_apply]
    | add x₁ x₂ h₁ h₂ =>
      let m := Algebra.TensorProduct.map e.symm.toAlgHom (AlgHom.id k K)
      change algebraMap _ _ (x₁ + x₂) = eK (algebraMap _ _ (m.toRingHom (x₁ + x₂)))
      rw [RingHom.map_add, RingHom.map_add, RingHom.map_add, map_add eK]
      exact congrArg₂ (· + ·) h₁ h₂
  have hrepr : ∀ (x : F ⊗[k] K) (i : _),
      ((Module.Basis.ofVectorSpace k K).baseChange F).repr
          (Algebra.TensorProduct.map e.symm.toAlgHom (AlgHom.id k K) x) i =
        e.symm (((Module.Basis.ofVectorSpace k K).baseChange F).repr x i) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul f c =>
      intro i
      simp only [Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, AlgHom.id_apply,
        Module.Basis.baseChange_repr_tmul, Algebra.smul_def, map_mul, e.symm.commutes]
    | add x₁ x₂ h₁ h₂ =>
      intro i
      simp only [map_add, Finsupp.add_apply, h₁ i, h₂ i]
  have hval_tensor : ∀ x : F ⊗[k] K,
      tensorBasisValuation (K := K) hF P
          (Algebra.TensorProduct.map e.symm.toAlgHom (AlgHom.id k K) x) =
        tensorBasisValuation (K := K) hF P' x := fun x ↦ by
    classical
    let bF := (Module.Basis.ofVectorSpace k K).baseChange F
    let y := Algebra.TensorProduct.map e.symm.toAlgHom (AlgHom.id k K) x
    change (bF.repr y).support.sup (fun i ↦ P.valuation (bF.repr y i)) =
      (bF.repr x).support.sup (fun i ↦ P'.valuation (bF.repr x i))
    have hsupp : (bF.repr y).support = (bF.repr x).support := by
      ext i
      simp only [Finsupp.mem_support_iff, y, bF, hrepr x i, ne_eq,
        map_eq_zero_iff e.symm e.symm.injective]
    rw [hsupp]
    refine Finset.sup_congr rfl fun i _ ↦ ?_
    change P.valuation (bF.repr (Algebra.TensorProduct.map e.symm.toAlgHom (AlgHom.id k K) x) i) =
      P'.valuation (bF.repr x i)
    rw [hrepr x i]
    exact (Place.valuation_equivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv
      (fun c ↦ e.commutes c) P (bF.repr x i)).symm
  apply Place.ext
  apply Valuation.ext
  intro z
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := F ⊗[k] K) z
  rw [map_div₀, map_div₀]
  have hon : ∀ x : F ⊗[k] K,
      (Place.equivOfRingEquiv (RingEquiv.refl K) eK.toRingEquiv (fun c ↦ eK.commutes c)
        (placeConorm (K := K) hF P)).valuation
        (algebraMap (F ⊗[k] K) (FractionRing (F ⊗[k] K)) x) =
      (placeConorm (K := K) hF P').valuation
        (algebraMap (F ⊗[k] K) (FractionRing (F ⊗[k] K)) x) := fun x ↦ by
    refine (Place.valuation_equivOfRingEquiv (RingEquiv.refl K) eK.toRingEquiv
      (fun c ↦ eK.commutes c) (placeConorm (K := K) hF P)
      (algebraMap (F ⊗[k] K) (FractionRing (F ⊗[k] K)) x)).trans ?_
    change (placeConorm (K := K) hF P).valuation (eK.symm (algebraMap _ _ x)) = _
    rw [hsymm_tensor x]
    change Valuation.extendToLocalization (tensorBasisValuation (K := K) hF P)
        (tensorBasisValuation_nonZeroDivisors_le hF P) _ _ =
      Valuation.extendToLocalization (tensorBasisValuation (K := K) hF P')
        (tensorBasisValuation_nonZeroDivisors_le hF P') _ _
    rw [Valuation.extendToLocalization_apply_map_apply,
      Valuation.extendToLocalization_apply_map_apply]
    exact hval_tensor x
  rw [hon a, hon b]

private lemma domCongr_ofPoint {α : Type*} (σ : α ≃ α) (a : α) :
    Finsupp.domCongr σ (WeilDivisor.ofPoint a) = WeilDivisor.ofPoint (σ a) :=
  Finsupp.ext fun b ↦ by
    rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
    change (WeilDivisor.ofPoint a).coeff (σ.symm b) = (WeilDivisor.ofPoint (σ a)).coeff b
    by_cases hb : b = σ a
    · subst hb; rw [σ.symm_apply_apply]; simp
    · rw [WeilDivisor.coeff_ofPoint_of_ne (fun h ↦ hb (σ.symm_apply_eq.mp h)),
        WeilDivisor.coeff_ofPoint_of_ne hb]

/-- **Equivariance of `conormPicZero` under `F ≃ₐ[k] F`**. -/
theorem conormPicZero_algEquiv {k K F : Type*} [Field k] [IsAlgClosed k] [Field K] [IsAlgClosed K]
    [Algebra k K] [Field F] [Algebra k F] [IsDomain (F ⊗[k] K)]
    (hF : IsFunctionField k F) (e : F ≃ₐ[k] F) (c : (Divisor.degreeClass hF).ker) :
    let hF_K := isFunctionFieldConstExt (K := K) hF
    conormPicZero (K := K) hF (degreeZeroClassGroupEquivOfAlgEquiv hF hF e c) =
      degreeZeroClassGroupEquivOfAlgEquiv hF_K hF_K (constExtAlgEquiv (K := K) e)
        (conormPicZero (K := K) hF c) := by
  intro hF_K
  apply Subtype.ext
  obtain ⟨D, hD⟩ := (Place.orderSystem hF).divisorClass_surjective c.1
  let eP : Place k F ≃ Place k F :=
    Place.equivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv (fun r ↦ e.commutes r)
  let ePK : Place K (FractionRing (F ⊗[k] K)) ≃ Place K (FractionRing (F ⊗[k] K)) :=
    Place.equivOfRingEquiv (RingEquiv.refl K) (constExtAlgEquiv (K := K) e).toRingEquiv
      (fun r ↦ (constExtAlgEquiv (K := K) e).commutes r)
  have hL : ((conormPicZero (K := K) hF (degreeZeroClassGroupEquivOfAlgEquiv hF hF e c)).1 :
      (Place.orderSystem hF_K).ClassGroup) =
      (Place.orderSystem hF_K).divisorClass
        (divisorConorm (K := K) hF (Finsupp.domCongr eP D)) := by
    dsimp only [degreeZeroClassGroupEquivOfAlgEquiv]
    rw [coe_conormPicZero_apply, Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply, ← hD,
      Divisor.classGroupEquivOfRingEquiv_divisorClass, conormClassGroup_divisorClass]
  have hR : ((degreeZeroClassGroupEquivOfAlgEquiv hF_K hF_K (constExtAlgEquiv (K := K) e)
        (conormPicZero (K := K) hF c)).1 : (Place.orderSystem hF_K).ClassGroup) =
      (Place.orderSystem hF_K).divisorClass
        (Finsupp.domCongr ePK (divisorConorm (K := K) hF D)) := by
    dsimp only [degreeZeroClassGroupEquivOfAlgEquiv]
    rw [Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply, coe_conormPicZero_apply, ← hD,
      conormClassGroup_divisorClass, Divisor.classGroupEquivOfRingEquiv_divisorClass]
  rw [hL, hR]
  congr 1
  have hP : ∀ P : Place k F, ePK (placeConorm (K := K) hF P) = placeConorm (K := K) hF (eP P) :=
    placeConorm_equivOfAlgEquiv hF e
  have hpoint : ∀ P : Place k F,
      divisorConorm (K := K) hF (Finsupp.domCongr eP (WeilDivisor.ofPoint P)) =
        Finsupp.domCongr ePK (divisorConorm (K := K) hF (WeilDivisor.ofPoint P)) := fun P ↦ by
    rw [domCongr_ofPoint eP P, divisorConorm_ofPoint, divisorConorm_ofPoint, domCongr_ofPoint ePK,
      hP P]
  refine Finsupp.induction D ?_ ?_
  · simp
  · intro P m D' _ _ ih
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_add, map_add, map_add, map_add, map_zsmul,
      map_zsmul, map_zsmul, map_zsmul, hpoint P, ih]

/-- For an algebraically closed function field `F / K` and `e : F ≃ₐ[K] F`,
`degreeZeroClassGroupEquivOfAlgEquiv hF hF e` agrees with `e • ·` on `ClassGroup`. -/
theorem coe_degreeZeroClassGroupEquivOfAlgEquiv_eq_smul {K F : Type*} [Field K] [Field F]
    [Algebra K F] (hF : IsFunctionField K F) (e : F ≃ₐ[K] F) (c : (Divisor.degreeClass hF).ker) :
    ((degreeZeroClassGroupEquivOfAlgEquiv hF hF e c).1 : (Place.orderSystem hF).ClassGroup) =
      e • c.1 := by
  obtain ⟨D, hD⟩ := (Place.orderSystem hF).divisorClass_surjective c.1
  dsimp only [degreeZeroClassGroupEquivOfAlgEquiv]
  rw [Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply,
    ← hD, Divisor.classGroupEquivOfRingEquiv_divisorClass, Divisor.smul_divisorClass]
  congr 1
  ext Q
  rw [Finsupp.domCongr_apply]
  change (Finsupp.equivMapDomain
    (Place.equivOfRingEquiv (RingEquiv.refl K) e.toRingEquiv (fun r ↦ e.commutes r)) D) Q =
    (e • D).coeff Q
  rw [Finsupp.equivMapDomain_apply, WeilDivisor.coeff_smul]
  congr 1
  apply Place.ext
  apply Valuation.ext
  intro x
  rw [Place.valuation_smul]
  set R := (Place.equivOfRingEquiv (RingEquiv.refl K) e.toRingEquiv (fun r ↦ e.commutes r)).symm Q
  have hQR : Q = Place.equivOfRingEquiv (RingEquiv.refl K) e.toRingEquiv
      (fun r ↦ e.commutes r) R :=
    ((Place.equivOfRingEquiv (RingEquiv.refl K) e.toRingEquiv
      (fun r ↦ e.commutes r)).apply_symm_apply Q).symm
  have hv := Place.valuation_equivOfRingEquiv (RingEquiv.refl K) e.toRingEquiv
    (fun r ↦ e.commutes r) R (e x)
  rw [← hQR] at hv
  have hs : e.symm (e x) = x := e.symm_apply_apply x
  have heinv : (e⁻¹ : F ≃ₐ[K] F).symm x = e x := rfl
  rw [heinv, hv]
  exact congrArg R.valuation hs.symm

end PolymorphicConstExtBaseChange


end PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge
