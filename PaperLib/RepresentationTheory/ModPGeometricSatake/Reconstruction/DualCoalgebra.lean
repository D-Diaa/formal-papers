module

public import PaperLib.Algebra.Coalgebra.Duality
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Finite
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict
public import TauCeti.Algebra.Coalgebra.Comodule.Preadditive

import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Finite-Projective Dual Coalgebra Comodule Equivalence and Transition Compatibility

Duality between left modules over a finite projective `k`-algebra `E` and right comodules over its
convolution dual coalgebra `TauCeti.ConvolutionDual k E`, together with functoriality under algebra
transition maps and the Tannakian comodule comparison functor:

* Proves the module finiteness equivalence `Module.Finite.iff_base_of_finite` over finite
  `k`-algebras and upgrades double-dual evaluation to the `k`-algebra isomorphism
  `TauCeti.ConvolutionDual.evalAlgEquiv : E ≃ₐ[k] ConvolutionDual k (ConvolutionDual k E)`.
* Constructs `TauCeti.Comodule.ofDualCoalgModule`, the category equivalences
  `TauCeti.ComoduleCat.dualCoalgEquivalence` (`ModuleCat E ≌ ComoduleCat k E*`) and
  `TauCeti.FGComoduleCat.dualCoalgEquivalence` (`FGModuleCat E ≌ FGComoduleCat k E*`) preserving
  underlying `k`-modules and `k`-linear maps, and the `k`-linear morphism equivalence
  `TauCeti.ComoduleCat.dualCoalgHomLinearEquiv`.
* Proves exact and natural compatibility between scalar restriction along `φ : E₁ →ₐ[k] E₂` and
  comodule corestriction along `TauCeti.ConvolutionDual.mapAlgHom k φ`, and defines the Tannakian
  comodule comparison functor `CategoryTheory.tannakianComoduleFunctor`.

## Main declarations

* `Module.Finite.iff_base_of_finite`: equivalence between `Module.Finite E M` and
  `Module.Finite k M` over a finite `k`-algebra `E`.
* `TauCeti.ConvolutionDual.evalLinearEquiv`, `TauCeti.ConvolutionDual.evalAlgEquiv`: double-dual
  evaluation `k`-algebra isomorphism for finite projective `k`-algebras.
* `TauCeti.Comodule.ofDualCoalgModule`,
  `TauCeti.Comodule.ofDualCoalgModule_restrictScalars_eq_corestrict`: canonical dual-coalgebra
  comodule structure and object-level compatibility with corestriction.
* `TauCeti.ComoduleCat.fromModuleCatFunctor`, `TauCeti.ComoduleCat.toModuleCatFunctor`,
  `TauCeti.ComoduleCat.dualCoalgEquivalence`, `TauCeti.ComoduleCat.dualCoalgHomLinearEquiv`,
  `TauCeti.ComoduleCat.restrictScalarsFromModuleCatIso`,
  `TauCeti.ComoduleCat.restrictScalars_comp_fromModuleCatFunctor_eq`: bundled comodule equivalence
  and transition compatibility.
* `TauCeti.FGComoduleCat.fromFGModuleCatFunctor`, `TauCeti.FGComoduleCat.toFGModuleCatFunctor`,
  `TauCeti.FGComoduleCat.dualCoalgEquivalence`, `TauCeti.FGComoduleCat.fgRestrictScalarsFunctor`,
  `TauCeti.FGComoduleCat.restrictScalarsFromFGModuleCatIso`: finitely generated comodule
  equivalence and transition compatibility.
* `CategoryTheory.instProjectiveEndMulOpposite`, `CategoryTheory.tannakianComoduleFunctor`,
  `CategoryTheory.instAdditiveTannakianComoduleFunctor`: Tannakian comodule comparison functor.
-/

@[expose] public section

open CategoryTheory TensorProduct WithConv
open scoped TensorProduct ModuleCat.Algebra

section ModuleFiniteTrans
universe u v z

/-- For a module `M` over a `k`-algebra `E` that is finitely generated as a `k`-module, `M` is
finitely generated over `E` if and only if `M` is finitely generated over `k`. -/
theorem Module.Finite.iff_base_of_finite (k : Type u) (E : Type v) (M : Type z)
    [CommSemiring k] [Semiring E] [Algebra k E] [Module.Finite k E]
    [AddCommMonoid M] [Module k M] [Module E M] [IsScalarTower k E M] :
    Module.Finite E M ↔ Module.Finite k M :=
  ⟨fun _ ↦ Module.Finite.trans E M, fun _ ↦ Module.Finite.of_restrictScalars_finite k E M⟩
end ModuleFiniteTrans

namespace TauCeti
universe u v w w' z

namespace ConvolutionDual
section EvalAndCoalgMap
variable (k : Type u) [CommSemiring k]

section Eval
variable (E : Type v) [Semiring E] [Algebra k E] [Module.Finite k E] [Module.Projective k E]

/-- Canonical `k`-linear double-dual evaluation equivalence
`E ≃ₗ[k] ConvolutionDual k (ConvolutionDual k E)` for a finite projective `k`-algebra `E`. -/
noncomputable def evalLinearEquiv : E ≃ₗ[k] ConvolutionDual k (ConvolutionDual k E) :=
  (Module.evalEquiv k E).trans ((WithConv.linearEquiv k (Module.Dual k E)).dualMap.trans
    (WithConv.linearEquiv k (Module.Dual k (ConvolutionDual k E))).symm)

@[simp, grind =] theorem evalLinearEquiv_apply_apply (x : E) (φ : ConvolutionDual k E) :
    (evalLinearEquiv k E x).ofConv φ = φ.ofConv x := rfl

/-- Double-dual evaluation upgrades to an isomorphism of `k`-algebras
`E ≃ₐ[k] ConvolutionDual k (ConvolutionDual k E)` for any finite projective `k`-algebra `E`. -/
noncomputable def evalAlgEquiv : E ≃ₐ[k] ConvolutionDual k (ConvolutionDual k E) :=
  AlgEquiv.ofLinearEquiv (evalLinearEquiv k E)
    (WithConv.ofConv_injective <| by ext φ; simp [counit_apply])
    (fun x y ↦ WithConv.ofConv_injective <| by
      ext φ; rw [evalLinearEquiv_apply_apply, ← dualDistribEquiv_comul_apply k E φ x y,
        LinearMap.convMul_apply]
      generalize Coalgebra.comul (R := k) φ = z
      induction z using TensorProduct.inductionOn with
      | add _ _ hz₁ hz₂ => simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) hz₁ hz₂
      | tmul _ _ => simp)

/-- Evaluation formula for `TauCeti.ConvolutionDual.evalAlgEquiv`. -/
@[simp, grind =] theorem evalAlgEquiv_apply_apply (x : E) (φ : ConvolutionDual k E) :
    (evalAlgEquiv k E x).ofConv φ = φ.ofConv x := rfl

@[simp, grind =] theorem evalAlgEquiv_symm_apply_apply
    (Φ : ConvolutionDual k (ConvolutionDual k E)) (φ : ConvolutionDual k E) :
    φ.ofConv ((evalAlgEquiv k E).symm Φ) = Φ.ofConv φ := by
  rw [← evalAlgEquiv_apply_apply]; simp
end Eval

end EvalAndCoalgMap
end ConvolutionDual

namespace Comodule
section DualCoalgModule
variable (k : Type u) [CommSemiring k]

/-- Equip any left `E`-module `M` over a finite projective `k`-algebra `E` with its canonical right
`ConvolutionDual k E`-comodule structure via `Comodule.ofConvolutionAction` and double-dual
evaluation. -/
@[implicit_reducible] noncomputable def ofDualCoalgModule (E : Type v) [Semiring E] [Algebra k E]
    [Module.Finite k E] [Module.Projective k E] (M : Type z) [AddCommMonoid M] [Module k M]
    [Module E M] [IsScalarTower k E M] : Comodule k (ConvolutionDual k E) M :=
  ofConvolutionAction
    ((Algebra.lsmul k k M).comp (ConvolutionDual.evalAlgEquiv k E).symm.toAlgHom)

/-- Definitional unfolding of `TauCeti.Comodule.ofDualCoalgModule`. -/
theorem ofDualCoalgModule_def (E : Type v) [Semiring E] [Algebra k E]
    [Module.Finite k E] [Module.Projective k E] (M : Type z) [AddCommMonoid M] [Module k M]
    [Module E M] [IsScalarTower k E M] :
    ofDualCoalgModule k E M = ofConvolutionAction
      ((Algebra.lsmul k k M).comp (ConvolutionDual.evalAlgEquiv k E).symm.toAlgHom) := rfl

@[grind =] theorem tensorComponent_ofDualCoalgModule {E : Type v} [Semiring E] [Algebra k E]
    [Module.Finite k E] [Module.Projective k E] {M : Type z} [AddCommMonoid M] [Module k M]
    [Module E M] [IsScalarTower k E M] (Φ : Module.Dual k (ConvolutionDual k E)) (m : M) :
    LinearMap.tensorComponent Φ ((ofDualCoalgModule k E M).coact m) =
      ((ConvolutionDual.evalAlgEquiv k E).symm (toConv Φ)) • m :=
  tensorComponent_ofConvolutionAction _ Φ m

@[grind =] theorem tensorComponent_eval_ofDualCoalgModule {E : Type v} [Semiring E]
    [Algebra k E] [Module.Finite k E] [Module.Projective k E] {M : Type z} [AddCommMonoid M]
    [Module k M] [Module E M] [IsScalarTower k E M] (a : E) (m : M) :
    LinearMap.tensorComponent (ConvolutionDual.evalAlgEquiv k E a).ofConv
        ((ofDualCoalgModule k E M).coact m) = a • m := by
  rw [tensorComponent_ofDualCoalgModule, WithConv.toConv_ofConv, AlgEquiv.symm_apply_apply]

/-- Inverse double-dual precomposition along `ConvolutionDual.mapAlgHom` applies `φ`. -/
theorem evalAlgEquiv_symm_comp_mapAlgHom {E₁ : Type v} {E₂ : Type w}
    [Semiring E₁] [Algebra k E₁] [Module.Finite k E₁] [Module.Projective k E₁]
    [Semiring E₂] [Algebra k E₂] [Module.Finite k E₂] [Module.Projective k E₂]
    (φ : E₁ →ₐ[k] E₂) (Φ : Module.Dual k (ConvolutionDual k E₁)) :
    (ConvolutionDual.evalAlgEquiv k E₂).symm
        (toConv (Φ ∘ₗ (ConvolutionDual.mapAlgHom k φ).toLinearMap)) =
      φ ((ConvolutionDual.evalAlgEquiv k E₁).symm (toConv Φ)) := by
  apply (ConvolutionDual.evalAlgEquiv k E₂).injective
  apply WithConv.ofConv_injective; ext ξ
  rw [AlgEquiv.apply_symm_apply, ConvolutionDual.evalAlgEquiv_apply_apply]
  have hξ := ConvolutionDual.evalAlgEquiv_symm_apply_apply k E₁ (toConv Φ)
    (ConvolutionDual.mapAlgHom k φ ξ)
  rw [ConvolutionDual.mapAlgHom_apply_apply, WithConv.ofConv_toConv] at hξ; exact hξ.symm

/-- Object-level commutation between scalar restriction along `φ : E₁ →ₐ[k] E₂` and comodule
corestriction along `ConvolutionDual.mapAlgHom k φ`. -/
theorem ofDualCoalgModule_restrictScalars_eq_corestrict {E₁ : Type v} {E₂ : Type w}
    [Semiring E₁] [Algebra k E₁] [Module.Finite k E₁] [Module.Projective k E₁]
    [Semiring E₂] [Algebra k E₂] [Module.Finite k E₂] [Module.Projective k E₂]
    (φ : E₁ →ₐ[k] E₂) (M : Type z) [AddCommMonoid M] [Module k M] [Module E₂ M]
    [IsScalarTower k E₂ M] :
    (let _ : Module E₁ M := Module.compHom M φ.toRingHom
     have : IsScalarTower k E₁ M := IsScalarTower.of_algebraMap_smul fun r m ↦ by
       change φ (algebraMap k E₁ r) • m = r • m; rw [φ.commutes, algebraMap_smul]
     ofDualCoalgModule k E₁ M) =
      (let _ : Comodule k (ConvolutionDual k E₂) M := ofDualCoalgModule k E₂ M
       Corestrict (ConvolutionDual.mapAlgHom k φ)) := by
  let _ : Module E₁ M := Module.compHom M φ.toRingHom
  have : IsScalarTower k E₁ M := IsScalarTower.of_algebraMap_smul fun r m ↦ by
    change φ (algebraMap k E₁ r) • m = r • m; rw [φ.commutes, algebraMap_smul]
  let _ : Comodule k (ConvolutionDual k E₂) M := ofDualCoalgModule k E₂ M
  apply Comodule.ext; ext m
  refine TensorProduct.tensor_eq_of_forall_tensorComponent_eq fun Φ ↦ ?_
  rw [tensorComponent_ofDualCoalgModule]
  change φ ((ConvolutionDual.evalAlgEquiv k E₁).symm (toConv Φ)) • m = _
  have h1 := LinearMap.tensorComponent_map Φ (LinearMap.id : M →ₗ[k] M)
    (ConvolutionDual.mapAlgHom k φ).toLinearMap ((ofDualCoalgModule k E₂ M).coact m)
  rw [LinearMap.id_apply] at h1
  have h2 := tensorComponent_ofDualCoalgModule (k := k) (E := E₂)
    (Φ ∘ₗ (ConvolutionDual.mapAlgHom k φ).toLinearMap) m
  rw [evalAlgEquiv_symm_comp_mapAlgHom k φ Φ] at h2; exact (h1.trans h2).symm
end DualCoalgModule
end Comodule

namespace ComoduleCat
section DualEquivalence
variable (k : Type u) [CommRing k]
attribute [local instance] ModuleCat.moduleOfAlgebra ModuleCat.isScalarTower_moduleOfAlgebra

section FixedAlgebra
variable (E : Type v) [Ring E] [Algebra k E] [Module.Finite k E] [Module.Projective k E]

/-- Functor `ModuleCat E ⥤ ComoduleCat k (ConvolutionDual k E)` equipping every left `E`-module
with its right `ConvolutionDual k E`-coaction while preserving underlying `k`-modules and `k`-linear
maps on the nose. -/
noncomputable def fromModuleCatFunctor :
    ModuleCat.{z} E ⥤ ComoduleCat.{u, max u v, z} k (ConvolutionDual k E) where
  obj M := let _ := Comodule.ofDualCoalgModule k E M; ComoduleCat.of k (ConvolutionDual k E) M
  map {M N} f :=
    let _ := Comodule.ofDualCoalgModule k E M; let _ := Comodule.ofDualCoalgModule k E N
    { toLinearMap := f.hom.restrictScalars k
      map_coact := by
        ext (m : M); refine TensorProduct.tensor_eq_of_forall_tensorComponent_eq fun Φ ↦ ?_
        have hmap := LinearMap.tensorComponent_map Φ (f.hom.restrictScalars k)
          (LinearMap.id : ConvolutionDual k E →ₗ[k] ConvolutionDual k E)
          ((Comodule.ofDualCoalgModule k E M).coact m)
        rw [LinearMap.comp_id] at hmap
        exact hmap.trans <|
          (congrArg f.hom (Comodule.tensorComponent_ofDualCoalgModule k Φ m)).trans <|
            (f.hom.map_smul ((ConvolutionDual.evalAlgEquiv k E).symm (toConv Φ)) m).trans
              (Comodule.tensorComponent_ofDualCoalgModule (k := k) (E := E) Φ (f.hom m)).symm }
  map_id _ := ComoduleCat.hom_ext _ _ fun _ ↦ rfl
  map_comp _ _ := ComoduleCat.hom_ext _ _ fun _ ↦ rfl

@[simp, grind =] theorem fromModuleCatFunctor_obj_coe (M : ModuleCat.{z} E) :
    ((fromModuleCatFunctor k E).obj M : Type z) = M := rfl

@[simp, grind =] theorem fromModuleCatFunctor_map_toLinearMap {M N : ModuleCat.{z} E}
    (f : M ⟶ N) : ((fromModuleCatFunctor k E).map f).toLinearMap = f.hom.restrictScalars k := rfl

@[grind =] theorem fromModuleCatFunctor_map_apply {M N : ModuleCat.{z} E} (f : M ⟶ N)
    (m : M) : (fromModuleCatFunctor k E).map f m = f m := rfl

/-- `fromModuleCatFunctor k E` is additive. -/
instance instAdditiveFromModuleCatFunctor : (fromModuleCatFunctor.{u, v, z} k E).Additive where
  map_add := rfl

/-- Reconstruction of a bundled left `E`-module from a right `ConvolutionDual k E`-comodule via
contraction against double-dual evaluation. -/
noncomputable def toModuleCatObj
    (M : ComoduleCat.{u, max u v, z} k (ConvolutionDual k E)) : ModuleCat.{z} E where
  carrier := M; isAddCommGroup := inferInstanceAs (AddCommGroup M)
  isModule := Module.compHom M
    ((Comodule.convolutionAction (R := k) (C := ConvolutionDual k E) (M := M)).comp
      (ConvolutionDual.evalAlgEquiv k E).toAlgHom).toRingHom

@[simp, grind =] theorem toModuleCatObj_coe
    (M : ComoduleCat.{u, max u v, z} k (ConvolutionDual k E)) :
    (toModuleCatObj k E M : Type z) = M := rfl

/-- Scalar action of `E` on `toModuleCatObj k E M` contracts the coaction with evaluation. -/
theorem toModuleCatObj_smul (M : ComoduleCat.{u, max u v, z} k (ConvolutionDual k E))
    (a : E) (m : M) : (toModuleCatObj k E M).isModule.smul a m =
      LinearMap.tensorComponent (ConvolutionDual.evalAlgEquiv k E a).ofConv
        (Comodule.coact (R := k) (C := ConvolutionDual k E) (M := M) m) :=
  Comodule.convolutionAction_apply (ConvolutionDual.evalAlgEquiv k E a) m

/-- Inverse functor `ComoduleCat k (ConvolutionDual k E) ⥤ ModuleCat E` reconstructing the left
`E`-action from the right `ConvolutionDual k E`-coaction. -/
noncomputable def toModuleCatFunctor :
    ComoduleCat.{u, max u v, z} k (ConvolutionDual k E) ⥤ ModuleCat.{z} E where
  obj := toModuleCatObj k E
  map {M N} f := ModuleCat.ofHom (X := toModuleCatObj k E M) (Y := toModuleCatObj k E N)
    { toFun := fun (m : toModuleCatObj k E M) ↦ (f (m : M) : toModuleCatObj k E N)
      map_add' := fun x y ↦ f.map_add (x : M) (y : M)
      map_smul' := fun a m ↦
        Comodule.Hom.map_convolutionAction f (ConvolutionDual.evalAlgEquiv k E a) (m : M) }
  map_id _ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl
  map_comp _ _ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

@[simp, grind =] theorem toModuleCatFunctor_map_apply
    {M N : ComoduleCat.{u, max u v, z} k (ConvolutionDual k E)} (f : M ⟶ N)
    (m : toModuleCatObj k E M) : (toModuleCatFunctor k E).map f m = f m := rfl

/-- Compatibility of `algebraMap k E` scalar action on `toModuleCatObj k E M` with `k`-action. -/
theorem scalar_tower_smul_toModuleCatObj
    (M : ComoduleCat.{u, max u v, z} k (ConvolutionDual k E)) (r : k) (m : M) :
    (toModuleCatObj k E M).isModule.smul (algebraMap k E r) m = r • m :=
  DFunLike.congr_fun (((Comodule.convolutionAction (R := k) (C := ConvolutionDual k E)
    (M := M)).comp (ConvolutionDual.evalAlgEquiv k E).toAlgHom).commutes r) m

/-- Underlying `k`-linear equivalence `(toModuleCatObj k E M : Type z) ≃ₗ[k] M`. -/
noncomputable def toModuleCatLinearEquiv
    (M : ComoduleCat.{u, max u v, z} k (ConvolutionDual k E)) :
    (toModuleCatObj k E M : Type z) ≃ₗ[k] (M : Type z) where
  toFun := id; invFun := id; map_add' _ _ := rfl
  map_smul' := scalar_tower_smul_toModuleCatObj k E M; left_inv _ := rfl; right_inv _ := rfl

@[grind =] theorem toModuleCatLinearEquiv_apply
    (M : ComoduleCat.{u, max u v, z} k (ConvolutionDual k E)) (m : toModuleCatObj k E M) :
    toModuleCatLinearEquiv k E M m = m := rfl

@[grind =] theorem toModuleCatLinearEquiv_symm_apply
    (M : ComoduleCat.{u, max u v, z} k (ConvolutionDual k E)) (m : M) :
    (toModuleCatLinearEquiv k E M).symm m = m := rfl

/-- **Finite-projective comodule comparison equivalence**: for any `k`-algebra `E` that is finitely
generated and projective over `k`, the category `ModuleCat E` of left `E`-modules is equivalent to
`ComoduleCat k (ConvolutionDual k E)` via functors acting as the identity on underlying `k`-modules
and `k`-linear maps. -/
noncomputable def dualCoalgEquivalence :
    ModuleCat.{z} E ≌ ComoduleCat.{u, max u v, z} k (ConvolutionDual k E) where
  functor := fromModuleCatFunctor k E; inverse := toModuleCatFunctor k E
  unitIso := NatIso.ofComponents (fun M ↦
    let FM := (fromModuleCatFunctor k E).obj M
    have hsmul : ∀ (a : E) (m : M), (toModuleCatObj k E FM).isModule.smul a m = a • m :=
      fun a m ↦ (toModuleCatObj_smul k E FM a m).trans
        (Comodule.tensorComponent_eval_ofDualCoalgModule k a m)
    { hom := ModuleCat.ofHom (X := M) (Y := toModuleCatObj k E FM)
        { toFun := fun (m : M) ↦ (m : toModuleCatObj k E FM), map_add' := fun _ _ ↦ rfl
          map_smul' := fun a (m : M) ↦ (hsmul a m).symm }
      inv := ModuleCat.ofHom (X := toModuleCatObj k E FM) (Y := M)
        { toFun := fun (m : toModuleCatObj k E FM) ↦ (m : M), map_add' := fun _ _ ↦ rfl
          map_smul' := fun a (m : toModuleCatObj k E FM) ↦ hsmul a (m : M) }
      hom_inv_id := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl
      inv_hom_id := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl })
    (fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl)
  counitIso := NatIso.ofComponents
    (fun M ↦ ComoduleCat.isoOfLinearEquiv (R := k) (C := ConvolutionDual k E)
      (M := (toModuleCatFunctor k E ⋙ fromModuleCatFunctor k E).obj M)
      (N := (𝟭 (ComoduleCat.{u, max u v, z} k (ConvolutionDual k E))).obj M)
      (toModuleCatLinearEquiv k E M) <| by
        ext (m : M); refine TensorProduct.tensor_eq_of_forall_tensorComponent_eq fun Φ ↦ ?_
        let N0 := toModuleCatObj k E M
        have hmap := LinearMap.tensorComponent_map Φ (toModuleCatLinearEquiv k E M).toLinearMap
          (LinearMap.id : ConvolutionDual k E →ₗ[k] ConvolutionDual k E)
          ((Comodule.ofConvolutionAction ((Algebra.lsmul k k N0).comp
            (ConvolutionDual.evalAlgEquiv k E).symm.toAlgHom)).coact (m : N0))
        rw [LinearMap.comp_id] at hmap
        have hact := Comodule.tensorComponent_ofConvolutionAction
          ((Algebra.lsmul k k N0).comp (ConvolutionDual.evalAlgEquiv k E).symm.toAlgHom) Φ (m : N0)
        have hsmul : (((Algebra.lsmul k k N0).comp
              (ConvolutionDual.evalAlgEquiv k E).symm.toAlgHom) (toConv Φ)) (m : N0) =
            LinearMap.tensorComponent Φ
              (Comodule.coact (R := k) (C := ConvolutionDual k E) (M := M) m) :=
          (toModuleCatObj_smul k E M ((ConvolutionDual.evalAlgEquiv k E).symm (toConv Φ)) m).trans
            (by rw [AlgEquiv.apply_symm_apply, WithConv.ofConv_toConv])
        exact hmap.trans (hact.trans hsmul))
    (fun _ ↦ ComoduleCat.hom_ext _ _ fun _ ↦ rfl)
  functor_unitIso_comp _ := ComoduleCat.hom_ext _ _ fun _ ↦ rfl

/-- Morphisms in `ModuleCat E` correspond `k`-linearly to comodule morphisms under
`fromModuleCatFunctor k E`. -/
noncomputable def dualCoalgHomLinearEquiv (M N : ModuleCat.{z} E) :
    (M ⟶ N) ≃ₗ[k] ((fromModuleCatFunctor k E).obj M ⟶ (fromModuleCatFunctor k E).obj N) where
  toFun f := (fromModuleCatFunctor k E).map f
  invFun g := ((dualCoalgEquivalence k E).unitIso.hom.app M) ≫
    (toModuleCatFunctor k E).map g ≫ ((dualCoalgEquivalence k E).unitIso.inv.app N)
  left_inv _ := by ext; rfl
  right_inv _ := ComoduleCat.hom_ext _ _ fun _ ↦ rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem dualCoalgHomLinearEquiv_apply_toLinearMap {M N : ModuleCat.{z} E}
    (f : M ⟶ N) : (dualCoalgHomLinearEquiv k E M N f).toLinearMap = f.hom.restrictScalars k := rfl

@[grind =] theorem dualCoalgHomLinearEquiv_apply {M N : ModuleCat.{z} E} (f : M ⟶ N) (m : M) :
    dualCoalgHomLinearEquiv k E M N f m = f m := rfl

@[simp, grind =] theorem dualCoalgHomLinearEquiv_symm_apply {M N : ModuleCat.{z} E}
    (g : (fromModuleCatFunctor k E).obj M ⟶ (fromModuleCatFunctor k E).obj N) (m : M) :
    (dualCoalgHomLinearEquiv k E M N).symm g m = g m := rfl
end FixedAlgebra

section Transition
variable {E₁ : Type v} {E₂ : Type w}
  [Ring E₁] [Algebra k E₁] [Module.Finite k E₁] [Module.Projective k E₁]
  [Ring E₂] [Algebra k E₂] [Module.Finite k E₂] [Module.Projective k E₂]

/-- Identity-on-carriers `k`-linear equivalence between `(ModuleCat.restrictScalars φ).obj M`
and `M`. -/
noncomputable def restrictScalarsCarrierLinearEquiv (φ : E₁ →ₐ[k] E₂) (M : ModuleCat.{z} E₂) :
    ((ModuleCat.restrictScalars φ.toRingHom).obj M : Type z) ≃ₗ[k] (M : Type z) where
  toFun := id; invFun := id; map_add' _ _ := rfl
  map_smul' r (m : M) := by
    change φ (algebraMap k E₁ r) • m = algebraMap k E₂ r • m; rw [φ.commutes]
  left_inv _ := rfl; right_inv _ := rfl

/-- Identity-on-carriers `k`-linear equivalence between scalar restriction followed by
`fromModuleCatFunctor k E₁` and `fromModuleCatFunctor k E₂` followed by corestriction along
`ConvolutionDual.mapAlgHom k φ`. -/
noncomputable abbrev restrictLinearEquiv (φ : E₁ →ₐ[k] E₂) (M : ModuleCat.{z} E₂) :
    ((ModuleCat.restrictScalars φ.toRingHom ⋙ fromModuleCatFunctor.{u, v, z} k E₁).obj M : Type z)
      ≃ₗ[k]
    ((fromModuleCatFunctor.{u, w, z} k E₂ ⋙
      ComoduleCat.corestrict (ConvolutionDual.mapAlgHom k φ)).obj M : Type z) :=
  restrictScalarsCarrierLinearEquiv k φ M

/-- Coaction intertwining identity for `restrictLinearEquiv k φ M`. -/
theorem restrict_coact_comm (φ : E₁ →ₐ[k] E₂) (M : ModuleCat.{z} E₂) :
    let LHS : ComoduleCat.{u, max u v, z} k (ConvolutionDual k E₁) :=
      (ModuleCat.restrictScalars φ.toRingHom ⋙ fromModuleCatFunctor.{u, v, z} k E₁).obj M
    let RHS : ComoduleCat.{u, max u v, z} k (ConvolutionDual k E₁) :=
      (fromModuleCatFunctor.{u, w, z} k E₂ ⋙
        ComoduleCat.corestrict (ConvolutionDual.mapAlgHom k φ)).obj M
    TensorProduct.map (restrictLinearEquiv k φ M).toLinearMap
        (LinearMap.id : ConvolutionDual k E₁ →ₗ[k] ConvolutionDual k E₁) ∘ₗ
      Comodule.coact (R := k) (C := ConvolutionDual k E₁) (M := LHS) =
    Comodule.coact (R := k) (C := ConvolutionDual k E₁) (M := RHS) ∘ₗ
      (restrictLinearEquiv k φ M).toLinearMap := by
  intro LHS RHS; ext (m : LHS); let m₂ : M := m
  refine TensorProduct.tensor_eq_of_forall_tensorComponent_eq
    (R := k) (M := (RHS : Type z)) (N := ConvolutionDual k E₁) fun Φ ↦ ?_
  let RM : ModuleCat.{z} E₁ := (ModuleCat.restrictScalars φ.toRingHom).obj M
  have hmap := LinearMap.tensorComponent_map (R := k) (M := (LHS : Type z)) (M' := (RHS : Type z))
    (N := ConvolutionDual k E₁) (N' := ConvolutionDual k E₁) Φ
    (restrictLinearEquiv k φ M).toLinearMap (LinearMap.id : ConvolutionDual k E₁ →ₗ[k] _)
    (Comodule.coact (R := k) (C := ConvolutionDual k E₁) (M := LHS) m)
  rw [LinearMap.comp_id] at hmap
  have hLHS' : (restrictLinearEquiv k φ M).toLinearMap
      (LinearMap.tensorComponent Φ
        (Comodule.coact (R := k) (C := ConvolutionDual k E₁) (M := LHS) m)) =
      φ ((ConvolutionDual.evalAlgEquiv k E₁).symm (toConv Φ)) • m₂ :=
    Comodule.tensorComponent_ofDualCoalgModule (k := k) (E := E₁) (M := RM) Φ m₂
  have h1 := LinearMap.tensorComponent_map Φ (LinearMap.id : M →ₗ[k] M)
    (ConvolutionDual.mapAlgHom k φ).toLinearMap ((Comodule.ofDualCoalgModule k E₂ M).coact m₂)
  rw [LinearMap.id_apply] at h1
  have h2 := Comodule.tensorComponent_ofDualCoalgModule (k := k) (E := E₂) (M := M)
    (Φ ∘ₗ (ConvolutionDual.mapAlgHom k φ).toLinearMap) m₂
  rw [Comodule.evalAlgEquiv_symm_comp_mapAlgHom k φ Φ] at h2
  exact (hmap.trans hLHS').trans (h1.trans h2).symm

/-- Natural isomorphism `ModuleCat.restrictScalars φ ⋙ D_{E₁} ≅ D_{E₂} ⋙ corestrict φ*` acting as
the identity on underlying vectors. -/
noncomputable def restrictScalarsFromModuleCatIso (φ : E₁ →ₐ[k] E₂) :
    ModuleCat.restrictScalars.{z} φ.toRingHom ⋙ fromModuleCatFunctor.{u, v, z} k E₁ ≅
      fromModuleCatFunctor.{u, w, z} k E₂ ⋙
        ComoduleCat.corestrict (ConvolutionDual.mapAlgHom k φ) :=
  NatIso.ofComponents (fun M ↦ ComoduleCat.isoOfLinearEquiv (R := k) (C := ConvolutionDual k E₁)
    (M := (ModuleCat.restrictScalars φ.toRingHom ⋙ fromModuleCatFunctor.{u, v, z} k E₁).obj M)
    (N := (fromModuleCatFunctor.{u, w, z} k E₂ ⋙
      ComoduleCat.corestrict (ConvolutionDual.mapAlgHom k φ)).obj M)
    (restrictLinearEquiv k φ M) (restrict_coact_comm k φ M))
    (fun _ ↦ ComoduleCat.hom_ext _ _ fun _ ↦ rfl)

@[grind =] theorem restrictScalarsFromModuleCatIso_hom_app_apply (φ : E₁ →ₐ[k] E₂)
    (M : ModuleCat.{z} E₂) (m : M) : (restrictScalarsFromModuleCatIso k φ).hom.app M m = m := rfl

@[grind =] theorem restrictScalarsFromModuleCatIso_inv_app_apply (φ : E₁ →ₐ[k] E₂)
    (M : ModuleCat.{z} E₂) (m : M) : (restrictScalarsFromModuleCatIso k φ).inv.app M m = m := rfl

private theorem comoduleCat_obj_eq_of_unbundled
    {X : Type z} [AddCommGroup X] [Module E₂ X] (φ : E₁ →ₐ[k] E₂) :
    (ModuleCat.restrictScalars.{z} φ.toRingHom ⋙ fromModuleCatFunctor.{u, v, z} k E₁).obj
        (ModuleCat.of E₂ X) =
      (fromModuleCatFunctor.{u, w, z} k E₂ ⋙
        ComoduleCat.corestrict (ConvolutionDual.mapAlgHom k φ)).obj (ModuleCat.of E₂ X) := by
  let RM : ModuleCat.{z} E₁ := (ModuleCat.restrictScalars φ.toRingHom).obj (ModuleCat.of E₂ X)
  let m₁ : Module k X := ModuleCat.moduleOfAlgebra k RM
  let m₂ : Module k X := ModuleCat.moduleOfAlgebra k (ModuleCat.of E₂ X)
  have hm : m₁ = m₂ := Module.ext' _ _ fun r x ↦ by
    change φ (algebraMap k E₁ r) • x = algebraMap k E₂ r • x; rw [φ.commutes]
  let iE₁ : Module E₁ X := Module.compHom X φ.toRingHom
  have hgen : ∀ (m₀ : Module k X), m₀ = m₂ →
      ∀ (hT₀ : @IsScalarTower k E₁ X Algebra.toSMul iE₁.toSMul m₀.toSMul),
      ({ toSemimoduleCat := @SemimoduleCat.of k _ X _ m₀
         instComodule := @Comodule.ofDualCoalgModule k _ E₁ _ _ _ _ X _ m₀ iE₁ hT₀ } :
        ComoduleCat.{u, max u v, z} k (ConvolutionDual k E₁)) =
      (fromModuleCatFunctor.{u, w, z} k E₂ ⋙
        ComoduleCat.corestrict (ConvolutionDual.mapAlgHom k φ)).obj (ModuleCat.of E₂ X) := by
    rintro _ rfl hT₀; let _ : Module k X := m₂
    have : IsScalarTower k E₂ X := ModuleCat.isScalarTower_moduleOfAlgebra k (ModuleCat.of E₂ X)
    exact congrArg
      (fun c ↦ ({ toSemimoduleCat := @SemimoduleCat.of k _ X _ m₂, instComodule := c } :
        ComoduleCat.{u, max u v, z} k (ConvolutionDual k E₁)))
      (Comodule.ofDualCoalgModule_restrictScalars_eq_corestrict k φ X)
  exact hgen m₁ hm (ModuleCat.isScalarTower_moduleOfAlgebra k RM)

/-- Exact equality of functors `D_{E₁} ∘ Res_φ = (-)^{[φ*]} ∘ D_{E₂}` from `ModuleCat E₂` to
`ComoduleCat k (ConvolutionDual k E₁)`. -/
theorem restrictScalars_comp_fromModuleCatFunctor_eq (φ : E₁ →ₐ[k] E₂) :
    ModuleCat.restrictScalars.{z} φ.toRingHom ⋙ fromModuleCatFunctor.{u, v, z} k E₁ =
      fromModuleCatFunctor.{u, w, z} k E₂ ⋙
        ComoduleCat.corestrict (ConvolutionDual.mapAlgHom k φ) := by
  have hobj : ∀ M : ModuleCat.{z} E₂,
      (ModuleCat.restrictScalars.{z} φ.toRingHom ⋙ fromModuleCatFunctor.{u, v, z} k E₁).obj M =
        (fromModuleCatFunctor.{u, w, z} k E₂ ⋙
          ComoduleCat.corestrict (ConvolutionDual.mapAlgHom k φ)).obj M :=
    fun M ↦ comoduleCat_obj_eq_of_unbundled (X := M) k φ
  refine CategoryTheory.Functor.ext_of_iso (restrictScalarsFromModuleCatIso k φ) hobj (fun M ↦ ?_)
  apply ComoduleCat.hom_ext; intro x
  have heq : ∀ {A B : ComoduleCat.{u, max u v, z} k (ConvolutionDual k E₁)} (h : A = B) (a : A),
      ((eqToHom h : A ⟶ B) a : B) = Eq.mp (congrArg
        (fun Z : ComoduleCat.{u, max u v, z} k (ConvolutionDual k E₁) ↦ (Z : Type z)) h) a := by
    rintro _ _ rfl _; rfl
  exact (heq (hobj M) x).symm
end Transition
end DualEquivalence
end ComoduleCat

namespace FGComoduleCat
section FGDualEquivalence
variable (k : Type u) [CommRing k]
attribute [local instance] ModuleCat.moduleOfAlgebra ModuleCat.isScalarTower_moduleOfAlgebra

section FixedAlgebra
variable (E : Type v) [Ring E] [Algebra k E] [Module.Finite k E] [Module.Projective k E]

/-- Lift of `ComoduleCat.fromModuleCatFunctor` to `FGModuleCat E ⥤ FGComoduleCat k E*`. -/
noncomputable def fromFGModuleCatFunctor :
    FGModuleCat.{z} E ⥤ FGComoduleCat.{u, max u v, z} k (ConvolutionDual k E) :=
  ObjectProperty.lift (ComoduleCat.isFG k (ConvolutionDual k E))
    ((ModuleCat.isFG E).ι ⋙ ComoduleCat.fromModuleCatFunctor.{u, v, z} k E) fun M ↦ by
      rw [ComoduleCat.isFG_iff]; let X : ModuleCat.{z} E := M.obj
      have : Module.Finite E X := M.property
      exact @Module.Finite.trans k E X _ _ _ _ _ _
        (ModuleCat.isScalarTower_moduleOfAlgebra k X) _ _

/-- Lift of `ComoduleCat.toModuleCatFunctor` to `FGComoduleCat k E* ⥤ FGModuleCat E`. -/
noncomputable def toFGModuleCatFunctor :
    FGComoduleCat.{u, max u v, z} k (ConvolutionDual k E) ⥤ FGModuleCat.{z} E :=
  ObjectProperty.lift (ModuleCat.isFG E)
    (FGComoduleCat.incl ⋙ ComoduleCat.toModuleCatFunctor.{u, v, z} k E) fun M ↦ by
      rw [ModuleCat.isFG_iff]; let X := M.obj; let N := ComoduleCat.toModuleCatObj k E X
      have : Module.Finite k X := M.property
      have : Module.Finite k N :=
        Module.Finite.equiv (ComoduleCat.toModuleCatLinearEquiv k E X).symm
      exact @Module.Finite.of_restrictScalars_finite k E N _ _ _ _ _ _
        (ModuleCat.isScalarTower_moduleOfAlgebra k N) _

/-- Equivalence of categories `FGModuleCat E ≌ FGComoduleCat k (ConvolutionDual k E)` between
finitely generated left `E`-modules and finitely generated right `ConvolutionDual k E`-comodules. -/
noncomputable def dualCoalgEquivalence :
    FGModuleCat.{z} E ≌ FGComoduleCat.{u, max u v, z} k (ConvolutionDual k E) where
  functor := fromFGModuleCatFunctor k E; inverse := toFGModuleCatFunctor k E
  unitIso := ((ModuleCat.isFG E).fullyFaithfulι.whiskeringRight _).preimageIso
    ((ModuleCat.isFG E).ι.isoWhiskerLeft (ComoduleCat.dualCoalgEquivalence.{u, v, z} k E).unitIso)
  counitIso :=
    ((ComoduleCat.isFG k (ConvolutionDual k E)).fullyFaithfulι.whiskeringRight _).preimageIso
      (FGComoduleCat.incl.isoWhiskerLeft (ComoduleCat.dualCoalgEquivalence.{u, v, z} k E).counitIso)
  functor_unitIso_comp M := ObjectProperty.hom_ext _ <|
    (ComoduleCat.dualCoalgEquivalence.{u, v, z} k E).functor_unitIso_comp M.obj

@[simp, grind =] theorem fromFGModuleCatFunctor_obj_obj (M : FGModuleCat.{z} E) :
    ((fromFGModuleCatFunctor k E).obj M).obj =
      (ComoduleCat.fromModuleCatFunctor k E).obj M.obj := rfl

@[simp, grind =] theorem fromFGModuleCatFunctor_map_hom {M N : FGModuleCat.{z} E} (f : M ⟶ N) :
    ((fromFGModuleCatFunctor k E).map f).hom =
      (ComoduleCat.fromModuleCatFunctor k E).map f.hom := rfl

@[grind =] theorem fromFGModuleCatFunctor_map_apply {M N : FGModuleCat.{z} E} (f : M ⟶ N)
    (m : M) : (fromFGModuleCatFunctor k E).map f m = f.hom m := rfl
end FixedAlgebra

section FGTransition
variable {E₁ : Type v} {E₂ : Type w}
  [Ring E₁] [Algebra k E₁] [Module.Finite k E₁] [Module.Projective k E₁]
  [Ring E₂] [Algebra k E₂] [Module.Finite k E₂] [Module.Projective k E₂]

/-- Scalar restriction along `φ : E₁ →ₐ[k] E₂` between finite-projective `k`-algebras lifts to
`FGModuleCat E₂ ⥤ FGModuleCat E₁`. -/
noncomputable def fgRestrictScalarsFunctor (φ : E₁ →ₐ[k] E₂) :
    FGModuleCat.{z} E₂ ⥤ FGModuleCat.{z} E₁ :=
  ObjectProperty.lift (ModuleCat.isFG E₁)
    ((ModuleCat.isFG E₂).ι ⋙ ModuleCat.restrictScalars φ.toRingHom) fun M ↦ by
      rw [ModuleCat.isFG_iff]; let X : ModuleCat.{z} E₂ := M.obj
      have : Module.Finite E₂ X := M.property
      have : Module.Finite k X := @Module.Finite.trans k E₂ X _ _ _ _ _ _
        (ModuleCat.isScalarTower_moduleOfAlgebra k X) _ _
      let Y : ModuleCat.{z} E₁ := (ModuleCat.restrictScalars φ.toRingHom).obj X
      have : Module.Finite k Y :=
        Module.Finite.equiv (ComoduleCat.restrictScalarsCarrierLinearEquiv k φ X).symm
      exact @Module.Finite.of_restrictScalars_finite k E₁ Y _ _ _ _ _ _
        (ModuleCat.isScalarTower_moduleOfAlgebra k Y) _

/-- Commutation natural isomorphism between `fgRestrictScalarsFunctor k φ` and
`FGComoduleCat.corestrict (ConvolutionDual.mapAlgHom k φ)` on `FGModuleCat` / `FGComoduleCat`,
acting as the identity on underlying vectors. -/
noncomputable def restrictScalarsFromFGModuleCatIso (φ : E₁ →ₐ[k] E₂) :
    fgRestrictScalarsFunctor.{u, v, w, z} k φ ⋙ fromFGModuleCatFunctor.{u, v, z} k E₁ ≅
      fromFGModuleCatFunctor.{u, w, z} k E₂ ⋙
        FGComoduleCat.corestrict (ConvolutionDual.mapAlgHom k φ) :=
  ((ComoduleCat.isFG k (ConvolutionDual k E₁)).fullyFaithfulι.whiskeringRight _).preimageIso
    ((ModuleCat.isFG E₂).ι.isoWhiskerLeft
      (ComoduleCat.restrictScalarsFromModuleCatIso.{u, v, w, z} k φ))

@[grind =] theorem restrictScalarsFromFGModuleCatIso_hom_app_apply (φ : E₁ →ₐ[k] E₂)
    (M : FGModuleCat.{z} E₂) (m : M) :
    (restrictScalarsFromFGModuleCatIso k φ).hom.app M m = m := rfl
end FGTransition
end FGDualEquivalence
end FGComoduleCat
end TauCeti

namespace CategoryTheory
section TannakianComoduleFunctor
universe u u' v
variable (k : Type u) [CommRing k] {A : Type u'} [Category.{v} A] [Preadditive A] [Linear k A]
variable (P : A) [Module.Finite k (End P)] [Module.Projective k (End P)]

/-- When `End P` is finitely generated and projective over `k`, `(End P)ᵐᵒᵖ` is also projective
over `k`. -/
noncomputable instance instProjectiveEndMulOpposite : Module.Projective k (End P)ᵐᵒᵖ :=
  Module.Projective.of_equiv (MulOpposite.opLinearEquiv k)

/-- **Tannakian comodule comparison functor** `Φ_P : A ⥤ ComoduleCat k ((End P)ᵐᵒᵖ)*` sending
each `X : A` to `Hom_A(P, X)` equipped with the right `((End P)ᵐᵒᵖ)*`-coaction dual to the
precomposition `(End P)ᵐᵒᵖ`-module structure. -/
noncomputable def tannakianComoduleFunctor :
    A ⥤ TauCeti.ComoduleCat.{u, max u v, v} k (TauCeti.ConvolutionDual k (End P)ᵐᵒᵖ) :=
  preadditiveCoyonedaObj P ⋙ TauCeti.ComoduleCat.fromModuleCatFunctor k (End P)ᵐᵒᵖ

/-- Definitional formula for `CategoryTheory.tannakianComoduleFunctor`. -/
theorem tannakianComoduleFunctor_def : tannakianComoduleFunctor k P =
    preadditiveCoyonedaObj P ⋙ TauCeti.ComoduleCat.fromModuleCatFunctor k (End P)ᵐᵒᵖ := rfl

@[simp, grind =] theorem tannakianComoduleFunctor_obj_coe (X : A) :
    ((tannakianComoduleFunctor k P).obj X : Type v) = (P ⟶ X) := rfl

@[simp, grind =] theorem tannakianComoduleFunctor_map_toLinearMap {X Y : A} (g : X ⟶ Y) :
    ((tannakianComoduleFunctor k P).map g).toLinearMap =
      ((preadditiveCoyonedaObj P).map g).hom.restrictScalars k := rfl

@[grind =] theorem tannakianComoduleFunctor_map_apply {X Y : A} (g : X ⟶ Y) (f : P ⟶ X) :
    (tannakianComoduleFunctor k P).map g f = f ≫ g := rfl

/-- `tannakianComoduleFunctor k P` is additive. -/
instance instAdditiveTannakianComoduleFunctor : (tannakianComoduleFunctor k P).Additive :=
  inferInstanceAs
    ((preadditiveCoyonedaObj P ⋙ TauCeti.ComoduleCat.fromModuleCatFunctor k (End P)ᵐᵒᵖ).Additive)
end TannakianComoduleFunctor
end CategoryTheory
