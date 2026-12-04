/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenWord

/-!
# Global Continuity of Braiding and Ribbon Twist on Tensor Words

Proves global continuity down to $t = 0$ of the braiding `braidingWordExt` and ribbon twist
`twistWordExt` on all tensor words of minuscule $U_q(\mathfrak{so}_{2r})$-modules, and identifies
them with the categorical braiding and ribbon twist on `tensorWordMod` for all `t` with
`qDiff t ≠ 0`.
-/

@[expose] public section

open scoped TensorProduct BigOperators
open CategoryTheory MonoidalCategory BraidedCategory

namespace CategoryTheory

/-! ### Coordinate Hexagon Helpers -/

private lemma tensorProduct_congr_eq_map {A B C D : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D]
    (e₁ : A ≃ₗ[ℂ] B) (e₂ : C ≃ₗ[ℂ] D) (w : A ⊗[ℂ] C) :
    TensorProduct.congr e₁ e₂ w = TensorProduct.map e₁.toLinearMap e₂.toLinearMap w := by
  induction w using TensorProduct.inductionOn with
  | tmul a c => rw [TensorProduct.congr_tmul, TensorProduct.map_tmul]; rfl
  | add x y ihx ihy => rw [map_add, map_add, ihx, ihy]

private lemma braiding_tensor_right_coord {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {X Y Z : SoEvenMod r hr t ht} {ιX ιY ιZ : Type}
    [Fintype ιX] [Fintype ιY] [Fintype ιZ]
    (eX : X.carrier ≃ₗ[ℂ] (ιX → ℂ)) (eY : Y.carrier ≃ₗ[ℂ] (ιY → ℂ))
    (eZ : Z.carrier ≃ₗ[ℂ] (ιZ → ℂ))
    (bXY : (ιX × ιY → ℂ) →ₗ[ℂ] (ιY × ιX → ℂ))
    (bXZ : (ιX × ιZ → ℂ) →ₗ[ℂ] (ιZ × ιX → ℂ))
    (hXY : bXY = toPairCoord eX eY eY eX (β_ X Y).hom)
    (hXZ : bXZ = toPairCoord eX eZ eZ eX (β_ X Z).hom) :
    (reindexLinear (Equiv.prodAssoc ιY ιZ ιX).symm).toLinearMap ∘ₗ
        kroneckerMap (LinearMap.id : (ιY → ℂ) →ₗ[ℂ] _) bXZ ∘ₗ
        (reindexLinear (Equiv.prodAssoc ιY ιX ιZ)).toLinearMap ∘ₗ
        kroneckerMap bXY (LinearMap.id : (ιZ → ℂ) →ₗ[ℂ] _) ∘ₗ
        (reindexLinear (Equiv.prodAssoc ιX ιY ιZ).symm).toLinearMap =
      toPairCoord eX (tensorPairEquiv eY eZ) (tensorPairEquiv eY eZ) eX
        (β_ X (Y ⊗ Z)).hom := by
  classical
  let fXY : X.carrier ⊗[ℂ] Y.carrier →ₗ[ℂ] Y.carrier ⊗[ℂ] X.carrier :=
    (tensorCarrierEquiv Y X).toLinearMap ∘ₗ (β_ X Y).hom.toLinearMap ∘ₗ
      (tensorCarrierEquiv X Y).symm.toLinearMap
  let fXZ : X.carrier ⊗[ℂ] Z.carrier →ₗ[ℂ] Z.carrier ⊗[ℂ] X.carrier :=
    (tensorCarrierEquiv Z X).toLinearMap ∘ₗ (β_ X Z).hom.toLinearMap ∘ₗ
      (tensorCarrierEquiv X Z).symm.toLinearMap
  let fXYZ : X.carrier ⊗[ℂ] (Y.carrier ⊗[ℂ] Z.carrier) →ₗ[ℂ]
      (Y.carrier ⊗[ℂ] Z.carrier) ⊗[ℂ] X.carrier :=
    (TensorProduct.congr (tensorCarrierEquiv Y Z) (LinearEquiv.refl ℂ X.carrier)).toLinearMap ∘ₗ
      (tensorCarrierEquiv (Y ⊗ Z) X).toLinearMap ∘ₗ (β_ X (Y ⊗ Z)).hom.toLinearMap ∘ₗ
      (tensorCarrierEquiv X (Y ⊗ Z)).symm.toLinearMap ∘ₗ
      (TensorProduct.congr (LinearEquiv.refl ℂ X.carrier) (tensorCarrierEquiv Y Z).symm).toLinearMap
  have hlin : fXYZ =
      (TensorProduct.assoc ℂ Y.carrier Z.carrier X.carrier).symm.toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id fXZ ∘ₗ
      (TensorProduct.assoc ℂ Y.carrier X.carrier Z.carrier).toLinearMap ∘ₗ
      TensorProduct.map fXY LinearMap.id ∘ₗ
      (TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).symm.toLinearMap := by
    have hhex := congrArg SoEvenModHom.toLinearMap
      (BraidedCategory.braiding_tensor_right_hom X Y Z)
    simp only [SoEvenMod.comp_toLinearMap, SoEvenMod.associator_inv_toLinearMap,
      SoEvenMod.associator_hom_toLinearMap, SoEvenMod.whiskerRight_toLinearMap,
      SoEvenMod.whiskerLeft_toLinearMap] at hhex
    have hmap1 : TensorProduct.map fXY (LinearMap.id : Z.carrier →ₗ[ℂ] _) =
        TensorProduct.map (β_ X Y).hom.toLinearMap (LinearMap.id : Z.carrier →ₗ[ℂ] _) :=
      TensorProduct.ext' fun _ _ ↦ rfl
    have hmap2 : TensorProduct.map (LinearMap.id : Y.carrier →ₗ[ℂ] _) fXZ =
        TensorProduct.map (LinearMap.id : Y.carrier →ₗ[ℂ] _) (β_ X Z).hom.toLinearMap :=
      TensorProduct.ext' fun _ _ ↦ rfl
    have hcongr_in : (TensorProduct.congr (LinearEquiv.refl ℂ X.carrier)
        (tensorCarrierEquiv Y Z).symm).toLinearMap = LinearMap.id :=
      TensorProduct.ext' fun _ _ ↦ rfl
    have hcongr_out : (TensorProduct.congr (tensorCarrierEquiv Y Z)
        (LinearEquiv.refl ℂ X.carrier)).toLinearMap = LinearMap.id :=
      TensorProduct.ext' fun _ _ ↦ rfl
    have hf : fXYZ = (β_ X (Y ⊗ Z)).hom.toLinearMap := by
      dsimp only [fXYZ]
      rw [hcongr_out, hcongr_in]
      exact TensorProduct.ext' fun _ _ ↦ rfl
    rw [hf, hmap1, hmap2]
    exact hhex
  have hbXY : bXY = tensorPiEquiv.toLinearMap ∘ₗ
      TensorProduct.map eY.toLinearMap eX.toLinearMap ∘ₗ fXY ∘ₗ
      TensorProduct.map eX.symm.toLinearMap eY.symm.toLinearMap ∘ₗ
      tensorPiEquiv.symm.toLinearMap := by
    rw [hXY]; apply (Pi.basisFun ℂ (ιX × ιY)).ext; rintro ⟨x, y⟩
    simp only [Pi.basisFun_apply, toPairCoord_apply, tensorPairEquiv_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tensorPairEquiv_symm_single,
      tensorPiEquiv_symm_single, TensorProduct.map_tmul, fXY]
    rw [tensorProduct_congr_eq_map]
  have hbXZ : bXZ = tensorPiEquiv.toLinearMap ∘ₗ
      TensorProduct.map eZ.toLinearMap eX.toLinearMap ∘ₗ fXZ ∘ₗ
      TensorProduct.map eX.symm.toLinearMap eZ.symm.toLinearMap ∘ₗ
      tensorPiEquiv.symm.toLinearMap := by
    rw [hXZ]; apply (Pi.basisFun ℂ (ιX × ιZ)).ext; rintro ⟨x, z⟩
    simp only [Pi.basisFun_apply, toPairCoord_apply, tensorPairEquiv_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tensorPairEquiv_symm_single,
      tensorPiEquiv_symm_single, TensorProduct.map_tmul, fXZ]
    rw [tensorProduct_congr_eq_map]
  let bX := (Pi.basisFun ℂ ιX).map eX.symm
  let bY := (Pi.basisFun ℂ ιY).map eY.symm
  let bZ := (Pi.basisFun ℂ ιZ).map eZ.symm
  let A1 := tensorPiEquiv.toLinearMap ∘ₗ
    TensorProduct.map eX.toLinearMap
      (tensorPiEquiv.toLinearMap ∘ₗ TensorProduct.map eY.toLinearMap eZ.toLinearMap)
  let A2 := tensorPiEquiv.toLinearMap ∘ₗ
    TensorProduct.map
      (tensorPiEquiv.toLinearMap ∘ₗ TensorProduct.map eX.toLinearMap eY.toLinearMap)
      eZ.toLinearMap
  let A3 := tensorPiEquiv.toLinearMap ∘ₗ
    TensorProduct.map
      (tensorPiEquiv.toLinearMap ∘ₗ TensorProduct.map eY.toLinearMap eX.toLinearMap)
      eZ.toLinearMap
  let A4 := tensorPiEquiv.toLinearMap ∘ₗ
    TensorProduct.map eY.toLinearMap
      (tensorPiEquiv.toLinearMap ∘ₗ TensorProduct.map eX.toLinearMap eZ.toLinearMap)
  let A5 := tensorPiEquiv.toLinearMap ∘ₗ
    TensorProduct.map eY.toLinearMap
      (tensorPiEquiv.toLinearMap ∘ₗ TensorProduct.map eZ.toLinearMap eX.toLinearMap)
  let A6 := tensorPiEquiv.toLinearMap ∘ₗ
    TensorProduct.map
      (tensorPiEquiv.toLinearMap ∘ₗ TensorProduct.map eY.toLinearMap eZ.toLinearMap)
      eX.toLinearMap
  have hs1 : A2 ∘ₗ (TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).symm.toLinearMap =
      (reindexLinear (Equiv.prodAssoc ιX ιY ιZ).symm).toLinearMap ∘ₗ A1 := by
    apply (bX.tensorProduct (bY.tensorProduct bZ)).ext; rintro ⟨x, ⟨y, z⟩⟩
    simp [A1, A2, bX, bY, bZ, reindexLinear_single]
  have hs2 : A3 ∘ₗ TensorProduct.map fXY (LinearMap.id : Z.carrier →ₗ[ℂ] _) =
      kroneckerMap bXY (LinearMap.id : (ιZ → ℂ) →ₗ[ℂ] _) ∘ₗ A2 := by
    rw [hbXY]; apply ((bX.tensorProduct bY).tensorProduct bZ).ext; rintro ⟨⟨x, y⟩, z⟩
    simp [A2, A3, bX, bY, bZ, kroneckerMap_eq]
  have hs3 : A4 ∘ₗ (TensorProduct.assoc ℂ Y.carrier X.carrier Z.carrier).toLinearMap =
      (reindexLinear (Equiv.prodAssoc ιY ιX ιZ)).toLinearMap ∘ₗ A3 := by
    apply ((bY.tensorProduct bX).tensorProduct bZ).ext; rintro ⟨⟨y, x⟩, z⟩
    simp [A3, A4, bX, bY, bZ, reindexLinear_single]
  have hs4 : A5 ∘ₗ TensorProduct.map (LinearMap.id : Y.carrier →ₗ[ℂ] _) fXZ =
      kroneckerMap (LinearMap.id : (ιY → ℂ) →ₗ[ℂ] _) bXZ ∘ₗ A4 := by
    rw [hbXZ]; apply (bY.tensorProduct (bX.tensorProduct bZ)).ext; rintro ⟨y, ⟨x, z⟩⟩
    simp [A4, A5, bX, bY, bZ, kroneckerMap_eq]
  have hs5 : A6 ∘ₗ (TensorProduct.assoc ℂ Y.carrier Z.carrier X.carrier).symm.toLinearMap =
      (reindexLinear (Equiv.prodAssoc ιY ιZ ιX).symm).toLinearMap ∘ₗ A5 := by
    apply (bY.tensorProduct (bZ.tensorProduct bX)).ext; rintro ⟨y, ⟨z, x⟩⟩
    simp [A5, A6, bX, bY, bZ, reindexLinear_single]
  have htot : A6 ∘ₗ fXYZ =
      ((reindexLinear (Equiv.prodAssoc ιY ιZ ιX).symm).toLinearMap ∘ₗ
        kroneckerMap (LinearMap.id : (ιY → ℂ) →ₗ[ℂ] _) bXZ ∘ₗ
        (reindexLinear (Equiv.prodAssoc ιY ιX ιZ)).toLinearMap ∘ₗ
        kroneckerMap bXY (LinearMap.id : (ιZ → ℂ) →ₗ[ℂ] _) ∘ₗ
        (reindexLinear (Equiv.prodAssoc ιX ιY ιZ).symm).toLinearMap) ∘ₗ A1 := by
    apply LinearMap.ext; intro v
    rw [LinearMap.comp_apply, hlin]
    simp only [LinearMap.comp_apply]
    rw [← LinearMap.comp_apply (f := A6), hs5, LinearMap.comp_apply,
      ← LinearMap.comp_apply (f := A5), hs4, LinearMap.comp_apply,
      ← LinearMap.comp_apply (f := A4), hs3, LinearMap.comp_apply,
      ← LinearMap.comp_apply (f := A3), hs2, LinearMap.comp_apply,
      ← LinearMap.comp_apply (f := A2), hs1, LinearMap.comp_apply]
  apply (Pi.basisFun ℂ (ιX × (ιY × ιZ))).ext; rintro ⟨x, ⟨y, z⟩⟩
  let u : X.carrier ⊗[ℂ] (Y.carrier ⊗[ℂ] Z.carrier) :=
    eX.symm (Pi.single x 1) ⊗ₜ[ℂ] (eY.symm (Pi.single y 1) ⊗ₜ[ℂ] eZ.symm (Pi.single z 1))
  have hA1 : A1 u = Pi.single (x, (y, z)) 1 := by simp [A1, u]
  have hRHS : toPairCoord eX (tensorPairEquiv eY eZ) (tensorPairEquiv eY eZ) eX
      (β_ X (Y ⊗ Z)).hom (Pi.single (x, (y, z)) 1) = A6 (fXYZ u) := by
    simp only [toPairCoord_apply, tensorPairEquiv_symm_single]
    have hA6 : ∀ w : ((Y ⊗ Z) ⊗ X).carrier,
        tensorPairEquiv (tensorPairEquiv eY eZ) eX w =
          A6 ((TensorProduct.congr (tensorCarrierEquiv Y Z)
            (LinearEquiv.refl ℂ X.carrier)) (tensorCarrierEquiv (Y ⊗ Z) X w)) := by
      intro w
      obtain ⟨w', rfl⟩ := (tensorCarrierEquiv (Y ⊗ Z) X).symm.surjective w
      induction w' using TensorProduct.inductionOn with
      | tmul w₁ w₂ =>
        obtain ⟨w₁', rfl⟩ := (tensorCarrierEquiv Y Z).symm.surjective w₁
        induction w₁' using TensorProduct.inductionOn with
        | tmul a b =>
          simp only [A6, tensorPairEquiv_apply, LinearEquiv.apply_symm_apply,
            TensorProduct.congr_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            TensorProduct.map_tmul, LinearEquiv.refl_apply]
        | add a b iha ihb =>
          rw [map_add, TensorProduct.add_tmul, map_add, map_add, map_add, map_add, map_add,
            iha, ihb]
      | add a b iha ihb => rw [map_add, map_add, map_add, map_add, map_add, iha, ihb]
    rw [hA6]
    congr 1
  have hc : A6 (fXYZ u) =
      ((reindexLinear (Equiv.prodAssoc ιY ιZ ιX).symm).toLinearMap ∘ₗ
        kroneckerMap (LinearMap.id : (ιY → ℂ) →ₗ[ℂ] _) bXZ ∘ₗ
        (reindexLinear (Equiv.prodAssoc ιY ιX ιZ)).toLinearMap ∘ₗ
        kroneckerMap bXY (LinearMap.id : (ιZ → ℂ) →ₗ[ℂ] _) ∘ₗ
        (reindexLinear (Equiv.prodAssoc ιX ιY ιZ).symm).toLinearMap) (A1 u) :=
    congrArg (fun f : _ →ₗ[ℂ] _ ↦ f u) htot
  rw [hA1] at hc
  rw [Pi.basisFun_apply, hRHS, hc]

private lemma braiding_tensor_left_coord {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {X Y Z : SoEvenMod r hr t ht} {ιX ιY ιZ : Type}
    [Fintype ιX] [Fintype ιY] [Fintype ιZ]
    (eX : X.carrier ≃ₗ[ℂ] (ιX → ℂ)) (eY : Y.carrier ≃ₗ[ℂ] (ιY → ℂ))
    (eZ : Z.carrier ≃ₗ[ℂ] (ιZ → ℂ))
    (bYZ : (ιY × ιZ → ℂ) →ₗ[ℂ] (ιZ × ιY → ℂ))
    (bXZ : (ιX × ιZ → ℂ) →ₗ[ℂ] (ιZ × ιX → ℂ))
    (hYZ : bYZ = toPairCoord eY eZ eZ eY (β_ Y Z).hom)
    (hXZ : bXZ = toPairCoord eX eZ eZ eX (β_ X Z).hom) :
    (reindexLinear (Equiv.prodAssoc ιZ ιX ιY)).toLinearMap ∘ₗ
        kroneckerMap bXZ (LinearMap.id : (ιY → ℂ) →ₗ[ℂ] _) ∘ₗ
        (reindexLinear (Equiv.prodAssoc ιX ιZ ιY).symm).toLinearMap ∘ₗ
        kroneckerMap (LinearMap.id : (ιX → ℂ) →ₗ[ℂ] _) bYZ ∘ₗ
        (reindexLinear (Equiv.prodAssoc ιX ιY ιZ)).toLinearMap =
      toPairCoord (tensorPairEquiv eX eY) eZ eZ (tensorPairEquiv eX eY)
        (β_ (X ⊗ Y) Z).hom := by
  classical
  let fYZ : Y.carrier ⊗[ℂ] Z.carrier →ₗ[ℂ] Z.carrier ⊗[ℂ] Y.carrier :=
    (tensorCarrierEquiv Z Y).toLinearMap ∘ₗ (β_ Y Z).hom.toLinearMap ∘ₗ
      (tensorCarrierEquiv Y Z).symm.toLinearMap
  let fXZ : X.carrier ⊗[ℂ] Z.carrier →ₗ[ℂ] Z.carrier ⊗[ℂ] X.carrier :=
    (tensorCarrierEquiv Z X).toLinearMap ∘ₗ (β_ X Z).hom.toLinearMap ∘ₗ
      (tensorCarrierEquiv X Z).symm.toLinearMap
  let fXYZ : (X.carrier ⊗[ℂ] Y.carrier) ⊗[ℂ] Z.carrier →ₗ[ℂ]
      Z.carrier ⊗[ℂ] (X.carrier ⊗[ℂ] Y.carrier) :=
    (TensorProduct.congr (LinearEquiv.refl ℂ Z.carrier) (tensorCarrierEquiv X Y)).toLinearMap ∘ₗ
      (tensorCarrierEquiv Z (X ⊗ Y)).toLinearMap ∘ₗ (β_ (X ⊗ Y) Z).hom.toLinearMap ∘ₗ
      (tensorCarrierEquiv (X ⊗ Y) Z).symm.toLinearMap ∘ₗ
      (TensorProduct.congr (tensorCarrierEquiv X Y).symm (LinearEquiv.refl ℂ Z.carrier)).toLinearMap
  have hlin : fXYZ =
      (TensorProduct.assoc ℂ Z.carrier X.carrier Y.carrier).toLinearMap ∘ₗ
      TensorProduct.map fXZ LinearMap.id ∘ₗ
      (TensorProduct.assoc ℂ X.carrier Z.carrier Y.carrier).symm.toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id fYZ ∘ₗ
      (TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).toLinearMap := by
    have hhex := congrArg SoEvenModHom.toLinearMap
      (BraidedCategory.braiding_tensor_left_hom X Y Z)
    simp only [SoEvenMod.comp_toLinearMap, SoEvenMod.associator_inv_toLinearMap,
      SoEvenMod.associator_hom_toLinearMap, SoEvenMod.whiskerRight_toLinearMap,
      SoEvenMod.whiskerLeft_toLinearMap] at hhex
    have hmap1 : TensorProduct.map (LinearMap.id : X.carrier →ₗ[ℂ] _) fYZ =
        TensorProduct.map (LinearMap.id : X.carrier →ₗ[ℂ] _) (β_ Y Z).hom.toLinearMap :=
      TensorProduct.ext' fun _ _ ↦ rfl
    have hmap2 : TensorProduct.map fXZ (LinearMap.id : Y.carrier →ₗ[ℂ] _) =
        TensorProduct.map (β_ X Z).hom.toLinearMap (LinearMap.id : Y.carrier →ₗ[ℂ] _) :=
      TensorProduct.ext' fun _ _ ↦ rfl
    have hcongr_in : (TensorProduct.congr (tensorCarrierEquiv X Y).symm
        (LinearEquiv.refl ℂ Z.carrier)).toLinearMap = LinearMap.id :=
      TensorProduct.ext' fun _ _ ↦ rfl
    have hcongr_out : (TensorProduct.congr (LinearEquiv.refl ℂ Z.carrier)
        (tensorCarrierEquiv X Y)).toLinearMap = LinearMap.id :=
      TensorProduct.ext' fun _ _ ↦ rfl
    have hf : fXYZ = (β_ (X ⊗ Y) Z).hom.toLinearMap := by
      dsimp only [fXYZ]
      rw [hcongr_out, hcongr_in]
      exact TensorProduct.ext' fun _ _ ↦ rfl
    rw [hf, hmap1, hmap2]
    exact hhex
  have hbYZ : bYZ = tensorPiEquiv.toLinearMap ∘ₗ
      TensorProduct.map eZ.toLinearMap eY.toLinearMap ∘ₗ fYZ ∘ₗ
      TensorProduct.map eY.symm.toLinearMap eZ.symm.toLinearMap ∘ₗ
      tensorPiEquiv.symm.toLinearMap := by
    rw [hYZ]; apply (Pi.basisFun ℂ (ιY × ιZ)).ext; rintro ⟨y, z⟩
    simp only [Pi.basisFun_apply, toPairCoord_apply, tensorPairEquiv_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tensorPairEquiv_symm_single,
      tensorPiEquiv_symm_single, TensorProduct.map_tmul, fYZ]
    rw [tensorProduct_congr_eq_map]
  have hbXZ : bXZ = tensorPiEquiv.toLinearMap ∘ₗ
      TensorProduct.map eZ.toLinearMap eX.toLinearMap ∘ₗ fXZ ∘ₗ
      TensorProduct.map eX.symm.toLinearMap eZ.symm.toLinearMap ∘ₗ
      tensorPiEquiv.symm.toLinearMap := by
    rw [hXZ]; apply (Pi.basisFun ℂ (ιX × ιZ)).ext; rintro ⟨x, z⟩
    simp only [Pi.basisFun_apply, toPairCoord_apply, tensorPairEquiv_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tensorPairEquiv_symm_single,
      tensorPiEquiv_symm_single, TensorProduct.map_tmul, fXZ]
    rw [tensorProduct_congr_eq_map]
  let bX := (Pi.basisFun ℂ ιX).map eX.symm
  let bY := (Pi.basisFun ℂ ιY).map eY.symm
  let bZ := (Pi.basisFun ℂ ιZ).map eZ.symm
  let A1 := tensorPiEquiv.toLinearMap ∘ₗ
    TensorProduct.map
      (tensorPiEquiv.toLinearMap ∘ₗ TensorProduct.map eX.toLinearMap eY.toLinearMap)
      eZ.toLinearMap
  let A2 := tensorPiEquiv.toLinearMap ∘ₗ
    TensorProduct.map eX.toLinearMap
      (tensorPiEquiv.toLinearMap ∘ₗ TensorProduct.map eY.toLinearMap eZ.toLinearMap)
  let A3 := tensorPiEquiv.toLinearMap ∘ₗ
    TensorProduct.map eX.toLinearMap
      (tensorPiEquiv.toLinearMap ∘ₗ TensorProduct.map eZ.toLinearMap eY.toLinearMap)
  let A4 := tensorPiEquiv.toLinearMap ∘ₗ
    TensorProduct.map
      (tensorPiEquiv.toLinearMap ∘ₗ TensorProduct.map eX.toLinearMap eZ.toLinearMap)
      eY.toLinearMap
  let A5 := tensorPiEquiv.toLinearMap ∘ₗ
    TensorProduct.map
      (tensorPiEquiv.toLinearMap ∘ₗ TensorProduct.map eZ.toLinearMap eX.toLinearMap)
      eY.toLinearMap
  let A6 := tensorPiEquiv.toLinearMap ∘ₗ
    TensorProduct.map eZ.toLinearMap
      (tensorPiEquiv.toLinearMap ∘ₗ TensorProduct.map eX.toLinearMap eY.toLinearMap)
  have hs1 : A2 ∘ₗ (TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).toLinearMap =
      (reindexLinear (Equiv.prodAssoc ιX ιY ιZ)).toLinearMap ∘ₗ A1 := by
    apply ((bX.tensorProduct bY).tensorProduct bZ).ext; rintro ⟨⟨x, y⟩, z⟩
    simp [A1, A2, bX, bY, bZ, reindexLinear_single]
  have hs2 : A3 ∘ₗ TensorProduct.map (LinearMap.id : X.carrier →ₗ[ℂ] _) fYZ =
      kroneckerMap (LinearMap.id : (ιX → ℂ) →ₗ[ℂ] _) bYZ ∘ₗ A2 := by
    rw [hbYZ]; apply (bX.tensorProduct (bY.tensorProduct bZ)).ext; rintro ⟨x, ⟨y, z⟩⟩
    simp [A2, A3, bX, bY, bZ, kroneckerMap_eq]
  have hs3 : A4 ∘ₗ (TensorProduct.assoc ℂ X.carrier Z.carrier Y.carrier).symm.toLinearMap =
      (reindexLinear (Equiv.prodAssoc ιX ιZ ιY).symm).toLinearMap ∘ₗ A3 := by
    apply (bX.tensorProduct (bZ.tensorProduct bY)).ext; rintro ⟨x, ⟨z, y⟩⟩
    simp [A3, A4, bX, bY, bZ, reindexLinear_single]
  have hs4 : A5 ∘ₗ TensorProduct.map fXZ (LinearMap.id : Y.carrier →ₗ[ℂ] _) =
      kroneckerMap bXZ (LinearMap.id : (ιY → ℂ) →ₗ[ℂ] _) ∘ₗ A4 := by
    rw [hbXZ]; apply ((bX.tensorProduct bZ).tensorProduct bY).ext; rintro ⟨⟨x, z⟩, y⟩
    simp [A4, A5, bX, bY, bZ, kroneckerMap_eq]
  have hs5 : A6 ∘ₗ (TensorProduct.assoc ℂ Z.carrier X.carrier Y.carrier).toLinearMap =
      (reindexLinear (Equiv.prodAssoc ιZ ιX ιY)).toLinearMap ∘ₗ A5 := by
    apply ((bZ.tensorProduct bX).tensorProduct bY).ext; rintro ⟨⟨z, x⟩, y⟩
    simp [A5, A6, bX, bY, bZ, reindexLinear_single]
  have htot : A6 ∘ₗ fXYZ =
      ((reindexLinear (Equiv.prodAssoc ιZ ιX ιY)).toLinearMap ∘ₗ
        kroneckerMap bXZ (LinearMap.id : (ιY → ℂ) →ₗ[ℂ] _) ∘ₗ
        (reindexLinear (Equiv.prodAssoc ιX ιZ ιY).symm).toLinearMap ∘ₗ
        kroneckerMap (LinearMap.id : (ιX → ℂ) →ₗ[ℂ] _) bYZ ∘ₗ
        (reindexLinear (Equiv.prodAssoc ιX ιY ιZ)).toLinearMap) ∘ₗ A1 := by
    apply LinearMap.ext; intro v
    rw [LinearMap.comp_apply, hlin]
    simp only [LinearMap.comp_apply]
    rw [← LinearMap.comp_apply (f := A6), hs5, LinearMap.comp_apply,
      ← LinearMap.comp_apply (f := A5), hs4, LinearMap.comp_apply,
      ← LinearMap.comp_apply (f := A4), hs3, LinearMap.comp_apply,
      ← LinearMap.comp_apply (f := A3), hs2, LinearMap.comp_apply,
      ← LinearMap.comp_apply (f := A2), hs1, LinearMap.comp_apply]
  apply (Pi.basisFun ℂ ((ιX × ιY) × ιZ)).ext; rintro ⟨⟨x, y⟩, z⟩
  let u : (X.carrier ⊗[ℂ] Y.carrier) ⊗[ℂ] Z.carrier :=
    (eX.symm (Pi.single x 1) ⊗ₜ[ℂ] eY.symm (Pi.single y 1)) ⊗ₜ[ℂ] eZ.symm (Pi.single z 1)
  have hA1 : A1 u = Pi.single ((x, y), z) 1 := by simp [A1, u]
  have hRHS : toPairCoord (tensorPairEquiv eX eY) eZ eZ (tensorPairEquiv eX eY)
      (β_ (X ⊗ Y) Z).hom (Pi.single ((x, y), z) 1) = A6 (fXYZ u) := by
    simp only [toPairCoord_apply, tensorPairEquiv_symm_single]
    have hA6 : ∀ w : (Z ⊗ (X ⊗ Y)).carrier,
        tensorPairEquiv eZ (tensorPairEquiv eX eY) w =
          A6 ((TensorProduct.congr (LinearEquiv.refl ℂ Z.carrier)
            (tensorCarrierEquiv X Y)) (tensorCarrierEquiv Z (X ⊗ Y) w)) := by
      intro w
      obtain ⟨w', rfl⟩ := (tensorCarrierEquiv Z (X ⊗ Y)).symm.surjective w
      induction w' using TensorProduct.inductionOn with
      | tmul w₁ w₂ =>
        obtain ⟨w₂', rfl⟩ := (tensorCarrierEquiv X Y).symm.surjective w₂
        induction w₂' using TensorProduct.inductionOn with
        | tmul a b =>
          simp only [A6, tensorPairEquiv_apply, LinearEquiv.apply_symm_apply,
            TensorProduct.congr_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            TensorProduct.map_tmul, LinearEquiv.refl_apply]
        | add a b iha ihb =>
          rw [map_add, TensorProduct.tmul_add, map_add, map_add, map_add, map_add, map_add,
            iha, ihb]
      | add a b iha ihb => rw [map_add, map_add, map_add, map_add, map_add, iha, ihb]
    rw [hA6]
    congr 1
  have hc : A6 (fXYZ u) =
      ((reindexLinear (Equiv.prodAssoc ιZ ιX ιY)).toLinearMap ∘ₗ
        kroneckerMap bXZ (LinearMap.id : (ιY → ℂ) →ₗ[ℂ] _) ∘ₗ
        (reindexLinear (Equiv.prodAssoc ιX ιZ ιY).symm).toLinearMap ∘ₗ
        kroneckerMap (LinearMap.id : (ιX → ℂ) →ₗ[ℂ] _) bYZ ∘ₗ
        (reindexLinear (Equiv.prodAssoc ιX ιY ιZ)).toLinearMap) (A1 u) :=
    congrArg (fun f : _ →ₗ[ℂ] _ ↦ f u) htot
  rw [hA1] at hc
  rw [Pi.basisFun_apply, hRHS, hc]

/-! ### Globally Continuous Braiding on Tensor Words -/

private lemma braidingMinPiExt_eq_toPairCoord {r : ℕ} (G H : MinusculeRep r)
    (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0) :
    braidingMinPiExt G H t =
      toPairCoord (minCarrierEquiv G hr t ht) (minCarrierEquiv H hr t ht)
        (minCarrierEquiv H hr t ht) (minCarrierEquiv G hr t ht)
        (β_ (G.toSoEvenMod hr t ht) (H.toSoEvenMod hr t ht)).hom := by
  rw [braidingMinPiExt_eq_braiding G H hr t ht]
  apply (Pi.basisFun ℂ (G.idx × H.idx)).ext; rintro ⟨a, b⟩
  simp only [Pi.basisFun_apply, toPairCoord_apply, tensorPairEquiv_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tensorPairEquiv_symm_single]
  change tensorPiEquiv ((β_ (G.toSoEvenMod hr t ht) (H.toSoEvenMod hr t ht)).hom.toLinearMap
    (tensorPiEquiv.symm (Pi.single (a, b) 1))) = _
  rw [tensorPiEquiv_symm_single]
  have hcongr : (TensorProduct.congr (minCarrierEquiv H hr t ht)
      (minCarrierEquiv G hr t ht)).toLinearMap =
      (LinearMap.id : ((H.idx → ℂ) ⊗[ℂ] (G.idx → ℂ)) →ₗ[ℂ] _) :=
    TensorProduct.ext' fun _ _ ↦ rfl
  exact congrArg tensorPiEquiv
    (congrArg (fun f : _ →ₗ[ℂ] _ ↦ f _) hcongr).symm

/-- Globally continuous extension of the braiding `G ⊗ tensorWordMod L ⟶ tensorWordMod L ⊗ G`
in coordinate space `G.idx × TensorWordIdx L → ℂ` to `TensorWordIdx L × G.idx → ℂ`. -/
noncomputable def braidingLeftWordExt {r : ℕ} (G : MinusculeRep r) :
    (L : List (MinusculeRep r)) → ℝ →
      (G.idx × TensorWordIdx L → ℂ) →ₗ[ℂ] (TensorWordIdx L × G.idx → ℂ)
  | [], _ => (reindexLinear (Equiv.prodComm G.idx (TensorWordIdx []))).toLinearMap
  | H :: L, t =>
    (reindexLinear (Equiv.prodAssoc H.idx (TensorWordIdx L) G.idx).symm).toLinearMap ∘ₗ
      kroneckerMap (LinearMap.id : (H.idx → ℂ) →ₗ[ℂ] _) (braidingLeftWordExt G L t) ∘ₗ
      (reindexLinear (Equiv.prodAssoc H.idx G.idx (TensorWordIdx L))).toLinearMap ∘ₗ
      kroneckerMap (braidingMinPiExt G H t)
        (LinearMap.id : (TensorWordIdx L → ℂ) →ₗ[ℂ] _) ∘ₗ
      (reindexLinear (Equiv.prodAssoc G.idx H.idx (TensorWordIdx L)).symm).toLinearMap

@[simp] lemma braidingLeftWordExt_nil {r : ℕ} (G : MinusculeRep r) (t : ℝ) :
    braidingLeftWordExt G [] t =
      (reindexLinear (Equiv.prodComm G.idx (TensorWordIdx []))).toLinearMap := rfl

lemma continuousPiFamily_braidingLeftWordExt {r : ℕ} (G : MinusculeRep r)
    (L : List (MinusculeRep r)) :
    ContinuousPiFamily Set.univ (fun t ↦ braidingLeftWordExt G L t) := by
  induction L with
  | nil => exact continuousPiFamily_const _ _
  | cons H L ih =>
    exact continuousPiFamily_comp (continuousPiFamily_const _ _)
      (continuousPiFamily_comp
        (continuousPiFamily_kronecker (continuousPiFamily_const _ _) ih)
        (continuousPiFamily_comp (continuousPiFamily_const _ _)
          (continuousPiFamily_comp
            (continuousPiFamily_kronecker (continuousPiFamily_braidingMinPiExt G H)
              (continuousPiFamily_const _ _))
            (continuousPiFamily_const _ _))))

lemma braidingLeftWordExt_eq_braiding {r : ℕ} (G : MinusculeRep r)
    (L : List (MinusculeRep r)) (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0) :
    braidingLeftWordExt G L t =
      toPairCoord (minCarrierEquiv G hr t ht) (tensorWordEquiv hr t ht L)
        (tensorWordEquiv hr t ht L) (minCarrierEquiv G hr t ht)
        (β_ (G.toSoEvenMod hr t ht) (tensorWordMod hr t ht L)).hom := by
  induction L with
  | nil =>
    have hunit : (β_ (G.toSoEvenMod hr t ht) (tensorWordMod hr t ht [])).hom =
        (ρ_ (G.toSoEvenMod hr t ht)).hom ≫ (λ_ (G.toSoEvenMod hr t ht)).inv :=
      braiding_tensorUnit_right (G.toSoEvenMod hr t ht)
    have hlin := congrArg SoEvenModHom.toLinearMap hunit
    simp only [SoEvenMod.comp_toLinearMap, SoEvenMod.rightUnitor_hom_toLinearMap,
      SoEvenMod.leftUnitor_inv_toLinearMap] at hlin
    apply (Pi.basisFun ℂ (G.idx × TensorWordIdx ([] : List (MinusculeRep r)))).ext
    rintro ⟨a, ⟨⟩⟩
    simp only [Pi.basisFun_apply, braidingLeftWordExt_nil, toPairCoord_apply,
      LinearEquiv.coe_toLinearMap, reindexLinear_single, Equiv.prodComm_apply,
      tensorPairEquiv_symm_single]
    have hbr : (β_ (G.toSoEvenMod hr t ht) (tensorWordMod hr t ht [])).hom.toLinearMap
          ((tensorCarrierEquiv (G.toSoEvenMod hr t ht) (tensorWordMod hr t ht [])).symm
            ((minCarrierEquiv G hr t ht).symm (Pi.single a 1) ⊗ₜ[ℂ]
              (tensorWordEquiv hr t ht []).symm (Pi.single PUnit.unit 1))) =
        (tensorCarrierEquiv (tensorWordMod hr t ht []) (G.toSoEvenMod hr t ht)).symm
          ((tensorWordEquiv hr t ht []).symm (Pi.single PUnit.unit 1) ⊗ₜ[ℂ]
            (minCarrierEquiv G hr t ht).symm (Pi.single a 1)) := by
      rw [hlin]
      change (TensorProduct.lid ℂ (G.toSoEvenMod hr t ht).carrier).symm
        ((TensorProduct.rid ℂ (G.toSoEvenMod hr t ht).carrier)
          ((minCarrierEquiv G hr t ht).symm (Pi.single a 1) ⊗ₜ[ℂ] (1 : ℂ))) = _
      rw [TensorProduct.rid_tmul, one_smul, TensorProduct.lid_symm_apply]; rfl
    rw [hbr, tensorPairEquiv_apply_tmul, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, tensorPiEquiv_tmul_single]; rfl
  | cons H L ih =>
    exact braiding_tensor_right_coord (minCarrierEquiv G hr t ht) (minCarrierEquiv H hr t ht)
      (tensorWordEquiv hr t ht L) (braidingMinPiExt G H t) (braidingLeftWordExt G L t)
      (braidingMinPiExt_eq_toPairCoord G H hr t ht) ih

/-- Globally continuous extension of the braiding `tensorWordMod L ⊗ G ⟶ G ⊗ tensorWordMod L`
in coordinate space `TensorWordIdx L × G.idx → ℂ` to `G.idx × TensorWordIdx L → ℂ`. -/
noncomputable def braidingRightWordExt {r : ℕ} :
    (L : List (MinusculeRep r)) → (G : MinusculeRep r) → ℝ →
      (TensorWordIdx L × G.idx → ℂ) →ₗ[ℂ] (G.idx × TensorWordIdx L → ℂ)
  | [], G, _ => (reindexLinear (Equiv.prodComm (TensorWordIdx []) G.idx)).toLinearMap
  | H :: L, G, t =>
    (reindexLinear (Equiv.prodAssoc G.idx H.idx (TensorWordIdx L))).toLinearMap ∘ₗ
      kroneckerMap (braidingMinPiExt H G t)
        (LinearMap.id : (TensorWordIdx L → ℂ) →ₗ[ℂ] _) ∘ₗ
      (reindexLinear (Equiv.prodAssoc H.idx G.idx (TensorWordIdx L)).symm).toLinearMap ∘ₗ
      kroneckerMap (LinearMap.id : (H.idx → ℂ) →ₗ[ℂ] _) (braidingRightWordExt L G t) ∘ₗ
      (reindexLinear (Equiv.prodAssoc H.idx (TensorWordIdx L) G.idx)).toLinearMap

@[simp] lemma braidingRightWordExt_nil {r : ℕ} (G : MinusculeRep r) (t : ℝ) :
    braidingRightWordExt [] G t =
      (reindexLinear (Equiv.prodComm (TensorWordIdx []) G.idx)).toLinearMap := rfl

lemma continuousPiFamily_braidingRightWordExt {r : ℕ} (L : List (MinusculeRep r))
    (G : MinusculeRep r) :
    ContinuousPiFamily Set.univ (fun t ↦ braidingRightWordExt L G t) := by
  induction L with
  | nil => exact continuousPiFamily_const _ _
  | cons H L ih =>
    exact continuousPiFamily_comp (continuousPiFamily_const _ _)
      (continuousPiFamily_comp
        (continuousPiFamily_kronecker (continuousPiFamily_braidingMinPiExt H G)
          (continuousPiFamily_const _ _))
        (continuousPiFamily_comp (continuousPiFamily_const _ _)
          (continuousPiFamily_comp
            (continuousPiFamily_kronecker (continuousPiFamily_const _ _) ih)
            (continuousPiFamily_const _ _))))

lemma braidingRightWordExt_eq_braiding {r : ℕ} (L : List (MinusculeRep r))
    (G : MinusculeRep r) (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0) :
    braidingRightWordExt L G t =
      toPairCoord (tensorWordEquiv hr t ht L) (minCarrierEquiv G hr t ht)
        (minCarrierEquiv G hr t ht) (tensorWordEquiv hr t ht L)
        (β_ (tensorWordMod hr t ht L) (G.toSoEvenMod hr t ht)).hom := by
  induction L with
  | nil =>
    have hunit : (β_ (tensorWordMod hr t ht []) (G.toSoEvenMod hr t ht)).hom =
        (λ_ (G.toSoEvenMod hr t ht)).hom ≫ (ρ_ (G.toSoEvenMod hr t ht)).inv :=
      braiding_tensorUnit_left (G.toSoEvenMod hr t ht)
    have hlin := congrArg SoEvenModHom.toLinearMap hunit
    simp only [SoEvenMod.comp_toLinearMap, SoEvenMod.leftUnitor_hom_toLinearMap,
      SoEvenMod.rightUnitor_inv_toLinearMap] at hlin
    apply (Pi.basisFun ℂ (TensorWordIdx ([] : List (MinusculeRep r)) × G.idx)).ext
    rintro ⟨⟨⟩, a⟩
    simp only [Pi.basisFun_apply, braidingRightWordExt_nil, toPairCoord_apply,
      LinearEquiv.coe_toLinearMap, reindexLinear_single, Equiv.prodComm_apply,
      tensorPairEquiv_symm_single]
    have hbr : (β_ (tensorWordMod hr t ht []) (G.toSoEvenMod hr t ht)).hom.toLinearMap
          ((tensorCarrierEquiv (tensorWordMod hr t ht []) (G.toSoEvenMod hr t ht)).symm
            ((tensorWordEquiv hr t ht []).symm (Pi.single PUnit.unit 1) ⊗ₜ[ℂ]
              (minCarrierEquiv G hr t ht).symm (Pi.single a 1))) =
        (tensorCarrierEquiv (G.toSoEvenMod hr t ht) (tensorWordMod hr t ht [])).symm
          ((minCarrierEquiv G hr t ht).symm (Pi.single a 1) ⊗ₜ[ℂ]
            (tensorWordEquiv hr t ht []).symm (Pi.single PUnit.unit 1)) := by
      rw [hlin]
      change (TensorProduct.rid ℂ (G.toSoEvenMod hr t ht).carrier).symm
        ((TensorProduct.lid ℂ (G.toSoEvenMod hr t ht).carrier)
          ((1 : ℂ) ⊗ₜ[ℂ] (minCarrierEquiv G hr t ht).symm (Pi.single a 1))) = _
      rw [TensorProduct.lid_tmul, one_smul, TensorProduct.rid_symm_apply]; rfl
    rw [hbr, tensorPairEquiv_apply_tmul, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, tensorPiEquiv_tmul_single]; rfl
  | cons H L ih =>
    exact braiding_tensor_left_coord (minCarrierEquiv H hr t ht) (tensorWordEquiv hr t ht L)
      (minCarrierEquiv G hr t ht) (braidingRightWordExt L G t) (braidingMinPiExt H G t)
      ih (braidingMinPiExt_eq_toPairCoord H G hr t ht)

/-- Globally continuous extension of the general tensor-word braiding
`tensorWordMod L₁ ⊗ tensorWordMod L₂ ⟶ tensorWordMod L₂ ⊗ tensorWordMod L₁`. -/
noncomputable def braidingWordExt {r : ℕ} :
    (L₁ L₂ : List (MinusculeRep r)) → ℝ →
      (TensorWordIdx L₁ × TensorWordIdx L₂ → ℂ) →ₗ[ℂ]
        (TensorWordIdx L₂ × TensorWordIdx L₁ → ℂ)
  | [], L₂, _ => (reindexLinear (Equiv.prodComm (TensorWordIdx []) (TensorWordIdx L₂))).toLinearMap
  | G :: L₁, L₂, t =>
    (reindexLinear (Equiv.prodAssoc (TensorWordIdx L₂) G.idx (TensorWordIdx L₁))).toLinearMap ∘ₗ
      kroneckerMap (braidingLeftWordExt G L₂ t)
        (LinearMap.id : (TensorWordIdx L₁ → ℂ) →ₗ[ℂ] _) ∘ₗ
      (reindexLinear (Equiv.prodAssoc G.idx (TensorWordIdx L₂) (TensorWordIdx L₁)).symm).toLinearMap
        ∘ₗ
      kroneckerMap (LinearMap.id : (G.idx → ℂ) →ₗ[ℂ] _) (braidingWordExt L₁ L₂ t) ∘ₗ
      (reindexLinear (Equiv.prodAssoc G.idx (TensorWordIdx L₁) (TensorWordIdx L₂))).toLinearMap

@[simp] lemma braidingWordExt_nil {r : ℕ} (L₂ : List (MinusculeRep r)) (t : ℝ) :
    braidingWordExt [] L₂ t =
      (reindexLinear (Equiv.prodComm (TensorWordIdx []) (TensorWordIdx L₂))).toLinearMap := rfl

lemma continuousPiFamily_braidingWordExt {r : ℕ} (L₁ L₂ : List (MinusculeRep r)) :
    ContinuousPiFamily Set.univ (fun t ↦ braidingWordExt L₁ L₂ t) := by
  induction L₁ with
  | nil => exact continuousPiFamily_const _ _
  | cons G L₁ ih =>
    exact continuousPiFamily_comp (continuousPiFamily_const _ _)
      (continuousPiFamily_comp
        (continuousPiFamily_kronecker (continuousPiFamily_braidingLeftWordExt G L₂)
          (continuousPiFamily_const _ _))
        (continuousPiFamily_comp (continuousPiFamily_const _ _)
          (continuousPiFamily_comp
            (continuousPiFamily_kronecker (continuousPiFamily_const _ _) ih)
            (continuousPiFamily_const _ _))))

lemma braidingWordExt_eq_braiding {r : ℕ} (L₁ L₂ : List (MinusculeRep r))
    (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0) :
    braidingWordExt L₁ L₂ t =
      toWordPairMap (β_ (tensorWordMod hr t ht L₁) (tensorWordMod hr t ht L₂)).hom := by
  induction L₁ with
  | nil =>
    have hunit : (β_ (tensorWordMod hr t ht []) (tensorWordMod hr t ht L₂)).hom =
        (λ_ (tensorWordMod hr t ht L₂)).hom ≫ (ρ_ (tensorWordMod hr t ht L₂)).inv :=
      braiding_tensorUnit_left (tensorWordMod hr t ht L₂)
    have hlin := congrArg SoEvenModHom.toLinearMap hunit
    simp only [SoEvenMod.comp_toLinearMap, SoEvenMod.leftUnitor_hom_toLinearMap,
      SoEvenMod.rightUnitor_inv_toLinearMap] at hlin
    apply (Pi.basisFun ℂ (TensorWordIdx ([] : List (MinusculeRep r)) × TensorWordIdx L₂)).ext
    rintro ⟨⟨⟩, b⟩
    simp only [Pi.basisFun_apply, braidingWordExt_nil, toWordPairMap_eq, toPairCoord_apply,
      LinearEquiv.coe_toLinearMap, reindexLinear_single, Equiv.prodComm_apply,
      tensorPairEquiv_symm_single]
    have hbr : (β_ (tensorWordMod hr t ht []) (tensorWordMod hr t ht L₂)).hom.toLinearMap
          ((tensorCarrierEquiv (tensorWordMod hr t ht []) (tensorWordMod hr t ht L₂)).symm
            ((tensorWordEquiv hr t ht []).symm (Pi.single PUnit.unit 1) ⊗ₜ[ℂ]
              (tensorWordEquiv hr t ht L₂).symm (Pi.single b 1))) =
        (tensorCarrierEquiv (tensorWordMod hr t ht L₂) (tensorWordMod hr t ht [])).symm
          ((tensorWordEquiv hr t ht L₂).symm (Pi.single b 1) ⊗ₜ[ℂ]
            (tensorWordEquiv hr t ht []).symm (Pi.single PUnit.unit 1)) := by
      rw [hlin]
      change (TensorProduct.rid ℂ (tensorWordMod hr t ht L₂).carrier).symm
        ((TensorProduct.lid ℂ (tensorWordMod hr t ht L₂).carrier)
          ((1 : ℂ) ⊗ₜ[ℂ] (tensorWordEquiv hr t ht L₂).symm (Pi.single b 1))) = _
      rw [TensorProduct.lid_tmul, one_smul, TensorProduct.rid_symm_apply]; rfl
    rw [hbr, tensorPairEquiv_apply_tmul, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, tensorPiEquiv_tmul_single]; rfl
  | cons G L₁ ih =>
    exact braiding_tensor_left_coord (minCarrierEquiv G hr t ht) (tensorWordEquiv hr t ht L₁)
      (tensorWordEquiv hr t ht L₂) (braidingWordExt L₁ L₂ t) (braidingLeftWordExt G L₂ t)
      ih (braidingLeftWordExt_eq_braiding G L₂ hr t ht)

/-! ### Globally Continuous Ribbon Twist on Tensor Words -/

/-- Globally continuous extension of the ribbon twist $\theta_L$ on `TensorWordIdx L → ℂ`. -/
noncomputable def twistWordExt {r : ℕ} :
    (L : List (MinusculeRep r)) → ℝ → (TensorWordIdx L → ℂ) →ₗ[ℂ] (TensorWordIdx L → ℂ)
  | [], _ => LinearMap.id
  | G :: L, t =>
    braidingRightWordExt L G t ∘ₗ braidingLeftWordExt G L t ∘ₗ
      kroneckerMap
        (qZeta t ^ soEvenInner4 (G.wt G.pMax).1 (G.wt G.pMax + soEvenFourRho r).1 •
          (LinearMap.id : (G.idx → ℂ) →ₗ[ℂ] _))
        (twistWordExt L t)

@[simp] lemma twistWordExt_nil {r : ℕ} (t : ℝ) :
    twistWordExt ([] : List (MinusculeRep r)) t = LinearMap.id := rfl

lemma continuousPiFamily_twistWordExt {r : ℕ} (L : List (MinusculeRep r)) :
    ContinuousPiFamily Set.univ (fun t ↦ twistWordExt L t) := by
  induction L with
  | nil => exact continuousPiFamily_const _ _
  | cons G L ih =>
    exact continuousPiFamily_comp (continuousPiFamily_braidingRightWordExt L G)
      (continuousPiFamily_comp (continuousPiFamily_braidingLeftWordExt G L)
        (continuousPiFamily_kronecker
          (continuousPiFamily_smul (continuous_qZeta_zpow _).continuousOn
            (continuousPiFamily_const _ _)) ih))

lemma twistWordExt_eq_twist {r : ℕ} (L : List (MinusculeRep r)) (hr : 2 ≤ r) (t : ℝ)
    (ht : qDiff t ≠ 0) :
    twistWordExt L t =
      toWordMap (TauCeti.BalancedCategory.twist.hom.app (tensorWordMod hr t ht L)) := by
  induction L with
  | nil =>
    have htw : TauCeti.BalancedCategory.twist.hom.app (tensorWordMod hr t ht []) =
        𝟙 (tensorWordMod hr t ht []) :=
      TauCeti.BalancedCategory.twist_hom_app_unit
    rw [htw, toWordMap_id]; rfl
  | cons G L ih =>
    have htw := TauCeti.BalancedCategory.twist_tensor
      (G.toSoEvenMod hr t ht) (tensorWordMod hr t ht L)
    have hBL := braidingLeftWordExt_eq_braiding G L hr t ht
    have hBR := braidingRightWordExt_eq_braiding L G hr t ht
    let eG := minCarrierEquiv G hr t ht
    let eL := tensorWordEquiv hr t ht L
    have hGtw : (TauCeti.BalancedCategory.twist.hom.app (G.toSoEvenMod hr t ht)) =
        qZeta t ^ soEvenInner4 (G.wt G.pMax).1 (G.wt G.pMax + soEvenFourRho r).1 •
          𝟙 (G.toSoEvenMod hr t ht) :=
      G.toSoEvenMod_twist (hr := hr) (t := t) (ht := ht)
    have htw_pair : toWordMap (TauCeti.BalancedCategory.twist.hom.app
          (tensorWordMod hr t ht (G :: L))) =
        toPairCoord eG eL eG eL (TauCeti.BalancedCategory.twist.hom.app
          (G.toSoEvenMod hr t ht ⊗ tensorWordMod hr t ht L)) := rfl
    rw [htw_pair, htw, twistWordExt, hBR, hBL, ih]
    dsimp only [Functor.id_obj]
    apply (Pi.basisFun ℂ (G.idx × TensorWordIdx L)).ext; rintro ⟨a, b⟩
    rw [Pi.basisFun_apply]
    simp only [toPairCoord_apply, kroneckerMap_eq, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, SoEvenMod.comp_toLinearMap, LinearEquiv.symm_apply_apply]
    congr 3
    have htensor : ((TauCeti.BalancedCategory.twist.hom.app (G.toSoEvenMod hr t ht) ⊗ₘ
          TauCeti.BalancedCategory.twist.hom.app (tensorWordMod hr t ht L))).toLinearMap
          ((tensorPairEquiv eG eL).symm (Pi.single (a, b) 1)) =
        (tensorPairEquiv eG eL).symm (tensorPiEquiv
          ((qZeta t ^ soEvenInner4 (G.wt G.pMax).1 (G.wt G.pMax + soEvenFourRho r).1 •
              Pi.single a 1) ⊗ₜ[ℂ]
            eL ((TauCeti.BalancedCategory.twist.hom.app (tensorWordMod hr t ht L)).toLinearMap
              (eL.symm (Pi.single b 1))))) := by
      rw [tensorPairEquiv_symm_single, hGtw]
      apply (tensorPairEquiv eG eL).injective
      rw [LinearEquiv.apply_symm_apply]
      have h1 : ((qZeta t ^ soEvenInner4 (G.wt G.pMax).1 (G.wt G.pMax + soEvenFourRho r).1 •
            𝟙 (G.toSoEvenMod hr t ht)) ⊗ₘ
          TauCeti.BalancedCategory.twist.hom.app (tensorWordMod hr t ht L)).toLinearMap
          ((tensorCarrierEquiv (G.toSoEvenMod hr t ht) (tensorWordMod hr t ht L)).symm
            (eG.symm (Pi.single a 1) ⊗ₜ[ℂ] eL.symm (Pi.single b 1))) =
        (tensorCarrierEquiv (G.toSoEvenMod hr t ht) (tensorWordMod hr t ht L)).symm
          ((qZeta t ^ soEvenInner4 (G.wt G.pMax).1 (G.wt G.pMax + soEvenFourRho r).1 •
              eG.symm (Pi.single a 1)) ⊗ₜ[ℂ]
            (TauCeti.BalancedCategory.twist.hom.app (tensorWordMod hr t ht L)).toLinearMap
              (eL.symm (Pi.single b 1))) :=
        TensorProduct.map_tmul _ _ _ _
      rw [h1, tensorPairEquiv_apply_tmul, map_smul, LinearEquiv.apply_symm_apply]
    rw [tensorPiEquiv_symm_single, TensorProduct.map_tmul, LinearMap.smul_apply, LinearMap.id_apply,
      toWordMap_apply]
    exact htensor.symm

end CategoryTheory
