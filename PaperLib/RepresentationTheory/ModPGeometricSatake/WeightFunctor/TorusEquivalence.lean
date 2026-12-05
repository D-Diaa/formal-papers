module

public import PaperLib.AlgebraicGeometry.Motives.NoriDiagram.Basic
public import PaperLib.AlgebraicGeometry.Motives.NoriDiagram.Coalgebra
public import PaperLib.AlgebraicGeometry.Motives.NoriDiagram.Universal
public import PaperLib.RepresentationTheory.ModPGeometricSatake.FrobeniusTwist.Corestrict
public import PaperLib.RepresentationTheory.ModPGeometricSatake.WeightFunctor.Basic
public import Mathlib.Algebra.DirectSum.Decomposition

/-!
# Ambient Dual-Torus Equivalence and Strong Braided Monoidality

This module establishes the `R`-linear braided strong monoidal equivalence between coweight-graded
`R`-modules and right `MonoidAlgebra R (Multiplicative Λ)`-comodules over any commutative ring `R`:

1. **Day-convolution compatibility**: constructs the canonical `R`-linear isomorphism
   `torusComoduleTensorLinearEquiv` identifying
   `(⨁ μ, X μ) ⊗[R] (⨁ ν, Y ν) ≃ₗ[R] ⨁ κ, (X ⊗ Y) κ`, verifies comodule-coaction compatibility
   (`torusComoduleTensorLinearEquiv_map_coact`), and packages the resulting comodule isomorphism
   `torusComoduleTensorIso`.
2. **Ambient dual-torus equivalence**: constructs the inverse weight-space grading functor
   `torusWeightFunctor`, proves `R`-linearity and additivity of both `torusComoduleFunctor` and
   `torusWeightFunctor`, constructs the unit and counit natural isomorphisms (`torusUnitIso`,
   `torusCounitIso`) via `weightSpaceDirectSumLinearEquiv`, and packages the categorical
   equivalence `torusComoduleEquivalence`.
3. **Strong and braided monoidal structure**: constructs the unit comparison isomorphism
   `torusComoduleEpsilonIso` and equips `torusComoduleFunctor R Λ` with its strong monoidal
   (`instMonoidalTorusComoduleFunctor`) and braided strong monoidal
   (`instBraidedTorusComoduleFunctor`) functor instances.

## Main declarations

* `CategoryTheory.GradedObject.torusTensorFwd`, `CategoryTheory.GradedObject.torusTensorBwd`,
  `CategoryTheory.GradedObject.torusComoduleTensorLinearEquiv`,
  `CategoryTheory.GradedObject.torusComoduleTensorLinearEquiv_map_coact`,
  `CategoryTheory.GradedObject.torusComoduleTensorIso`.
* `CategoryTheory.GradedObject.instAdditiveTorusComoduleFunctor`,
  `CategoryTheory.GradedObject.instLinearTorusComoduleFunctor`,
  `CategoryTheory.GradedObject.torusWeightFunctor`,
  `CategoryTheory.GradedObject.instAdditiveTorusWeightFunctor`,
  `CategoryTheory.GradedObject.instLinearTorusWeightFunctor`,
  `CategoryTheory.GradedObject.weightSpaceDirectSumLinearEquiv`,
  `CategoryTheory.GradedObject.torusUnitIso`, `CategoryTheory.GradedObject.torusCounitIso`,
  `CategoryTheory.GradedObject.torusComoduleEquivalence`.
* `CategoryTheory.GradedObject.torusComoduleEpsilonIso`,
  `CategoryTheory.GradedObject.instMonoidalTorusComoduleFunctor`,
  `CategoryTheory.GradedObject.instBraidedTorusComoduleFunctor`.
-/

@[expose] public section

noncomputable section
open CategoryTheory Category Limits MonoidalCategory DirectSum
open scoped TensorProduct PaperLib.CategoryTheory

namespace CategoryTheory.GradedObject
/-! ### 1. Day-Convolution Compatibility of the Dual-Torus Comodule Lift -/
section TorusComoduleMonoidal
universe u
variable {R : Type u} [CommRing R] {Λ : Type u} [AddMonoid Λ] [DecidableEq Λ]
attribute [local instance] DirectSum.torusComodule TauCeti.Comodule.tensor
/-- Canonical forward `R`-linear map assembling pure summand tensors via `Monoidal.ιTensorObj`. -/
def torusTensorFwd (X Y : GradedObject Λ (ModuleCat.{u} R)) [HasTensor X Y] :
    ((⨁ μ : Λ, (X μ : Type u)) ⊗[R] (⨁ ν : Λ, (Y ν : Type u))) →ₗ[R]
      ⨁ κ : Λ, ((Monoidal.tensorObj X Y) κ : Type u) :=
  TensorProduct.lift <| DirectSum.toModule R Λ _ fun μ ↦ LinearMap.flip <|
    DirectSum.toModule R Λ _ fun ν ↦ LinearMap.flip <| TensorProduct.curry <|
      (DirectSum.lof R Λ _ (μ + ν)).comp (Monoidal.ιTensorObj X Y μ ν (μ + ν) rfl).hom

/-- Canonical inverse `R`-linear map descending inclusions via `Monoidal.tensorObjDesc`. -/
def torusTensorBwd (X Y : GradedObject Λ (ModuleCat.{u} R)) [HasTensor X Y] :
    (⨁ κ : Λ, ((Monoidal.tensorObj X Y) κ : Type u)) →ₗ[R]
      (⨁ μ : Λ, (X μ : Type u)) ⊗[R] (⨁ ν : Λ, (Y ν : Type u)) :=
  DirectSum.toModule R Λ _ fun κ ↦ (Monoidal.tensorObjDesc (X₁ := X) (X₂ := Y)
    (A := ModuleCat.of R ((⨁ μ : Λ, (X μ : Type u)) ⊗[R] (⨁ ν : Λ, (Y ν : Type u)))) (k := κ)
    fun μ ν _ ↦ ModuleCat.ofHom (TensorProduct.map
      (DirectSum.lof R Λ (fun a ↦ (X a : Type u)) μ)
      (DirectSum.lof R Λ (fun b ↦ (Y b : Type u)) ν))).hom

private lemma torusTensorFwd_lof_tmul_lof (X Y : GradedObject Λ (ModuleCat.{u} R)) [HasTensor X Y]
    (μ ν : Λ) (x : X μ) (y : Y ν) :
    torusTensorFwd X Y (DirectSum.lof R Λ (fun a ↦ (X a : Type u)) μ x ⊗ₜ[R]
      DirectSum.lof R Λ (fun b ↦ (Y b : Type u)) ν y) =
      DirectSum.lof R Λ (fun κ ↦ ((Monoidal.tensorObj X Y) κ : Type u)) (μ + ν)
        ((Monoidal.ιTensorObj X Y μ ν (μ + ν) rfl).hom (x ⊗ₜ[R] y)) := by simp [torusTensorFwd]

private lemma torusTensorBwd_lof_ιTensorObj (X Y : GradedObject Λ (ModuleCat.{u} R)) [HasTensor X Y]
    (μ ν κ : Λ) (h : μ + ν = κ) (x : X μ) (y : Y ν) :
    torusTensorBwd X Y (DirectSum.lof R Λ (fun k ↦ ((Monoidal.tensorObj X Y) k : Type u)) κ
      ((Monoidal.ιTensorObj X Y μ ν κ h).hom (x ⊗ₜ[R] y))) =
      DirectSum.lof R Λ (fun a ↦ (X a : Type u)) μ x ⊗ₜ[R]
        DirectSum.lof R Λ (fun b ↦ (Y b : Type u)) ν y := by
  unfold torusTensorBwd; rw [DirectSum.toModule_lof]
  exact congrArg (fun f ↦ f.hom (x ⊗ₜ[R] y)) (Monoidal.ι_tensorObjDesc (X₁ := X) (X₂ := Y)
    (A := ModuleCat.of R ((⨁ μ : Λ, (X μ : Type u)) ⊗[R] (⨁ ν : Λ, (Y ν : Type u)))) (k := κ)
    (fun a b _ ↦ ModuleCat.ofHom (TensorProduct.map
      (DirectSum.lof R Λ (fun a ↦ (X a : Type u)) a)
      (DirectSum.lof R Λ (fun b ↦ (Y b : Type u)) b))) μ ν h)

/-- Canonical `R`-linear isomorphism `(⨁ μ, X μ) ⊗[R] (⨁ ν, Y ν) ≃ₗ[R] ⨁ κ, (X ⊗ Y) κ`. -/
def torusComoduleTensorLinearEquiv (X Y : GradedObject Λ (ModuleCat.{u} R)) [HasTensor X Y] :
    ((⨁ μ : Λ, (X μ : Type u)) ⊗[R] (⨁ ν : Λ, (Y ν : Type u))) ≃ₗ[R]
      ⨁ κ : Λ, ((Monoidal.tensorObj X Y) κ : Type u) :=
  LinearEquiv.ofLinearMap (torusTensorFwd X Y) (torusTensorBwd X Y)
    (by
      refine DirectSum.linearMap_ext R fun κ ↦ ?_
      have heq : ModuleCat.ofHom (((torusTensorFwd X Y).comp (torusTensorBwd X Y)).comp
          (DirectSum.lof R Λ (fun k ↦ ((Monoidal.tensorObj X Y) k : Type u)) κ)) =
          ModuleCat.ofHom
            (DirectSum.lof R Λ (fun k ↦ ((Monoidal.tensorObj X Y) k : Type u)) κ) := by
        refine Monoidal.tensorObj_ext _ _ fun μ ν h ↦ ?_
        subst h; ext1; refine TensorProduct.ext' fun x y ↦ ?_
        change torusTensorFwd X Y (torusTensorBwd X Y (DirectSum.lof R Λ _ (μ + ν)
          ((Monoidal.ιTensorObj X Y μ ν (μ + ν) rfl).hom (x ⊗ₜ[R] y)))) =
          DirectSum.lof R Λ _ (μ + ν) ((Monoidal.ιTensorObj X Y μ ν (μ + ν) rfl).hom (x ⊗ₜ[R] y))
        rw [torusTensorBwd_lof_ιTensorObj, torusTensorFwd_lof_tmul_lof]
      exact congrArg ModuleCat.Hom.hom heq)
    (TensorProduct.ext' fun a b ↦ by
      induction a using DirectSum.induction_on with
      | zero => simp
      | of μ x =>
        induction b using DirectSum.induction_on with
        | zero => simp
        | of ν y =>
          rw [← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R, LinearMap.comp_apply,
            LinearMap.id_apply, torusTensorFwd_lof_tmul_lof, torusTensorBwd_lof_ιTensorObj]
        | add b₁ b₂ hb₁ hb₂ => rw [TensorProduct.tmul_add, map_add, map_add, hb₁, hb₂]
      | add a₁ a₂ ha₁ ha₂ => rw [TensorProduct.add_tmul, map_add, map_add, ha₁, ha₂])

@[simp, grind =] theorem torusComoduleTensorLinearEquiv_lof_tmul_lof
    (X Y : GradedObject Λ (ModuleCat.{u} R)) [HasTensor X Y] (μ ν : Λ) (x : X μ) (y : Y ν) :
    torusComoduleTensorLinearEquiv X Y (DirectSum.lof R Λ (fun a ↦ (X a : Type u)) μ x ⊗ₜ[R]
      DirectSum.lof R Λ (fun b ↦ (Y b : Type u)) ν y) =
      DirectSum.lof R Λ _ (μ + ν) ((Monoidal.ιTensorObj X Y μ ν (μ + ν) rfl).hom (x ⊗ₜ[R] y)) :=
  torusTensorFwd_lof_tmul_lof X Y μ ν x y

@[simp, grind =] theorem torusComoduleTensorLinearEquiv_symm_lof_ιTensorObj
    (X Y : GradedObject Λ (ModuleCat.{u} R)) [HasTensor X Y] (μ ν κ : Λ) (h : μ + ν = κ)
    (x : X μ) (y : Y ν) :
    (torusComoduleTensorLinearEquiv X Y).symm (DirectSum.lof R Λ _ κ
      ((Monoidal.ιTensorObj X Y μ ν κ h).hom (x ⊗ₜ[R] y))) =
      DirectSum.lof R Λ _ μ x ⊗ₜ[R] DirectSum.lof R Λ _ ν y :=
  torusTensorBwd_lof_ιTensorObj X Y μ ν κ h x y

/-- `torusComoduleTensorLinearEquiv` intertwines tensor coaction with `DirectSum.torusCoact`. -/
theorem torusComoduleTensorLinearEquiv_map_coact (X Y : GradedObject Λ (ModuleCat.{u} R))
    [HasTensor X Y] :
    TensorProduct.map (torusComoduleTensorLinearEquiv X Y).toLinearMap LinearMap.id ∘ₗ
      TauCeti.Comodule.coact (R := R) (C := MonoidAlgebra R (Multiplicative Λ))
        (M := (⨁ μ : Λ, (X μ : Type u)) ⊗[R] (⨁ ν : Λ, (Y ν : Type u))) =
    TauCeti.Comodule.coact (R := R) (C := MonoidAlgebra R (Multiplicative Λ))
        (M := ⨁ κ : Λ, ((Monoidal.tensorObj X Y) κ : Type u)) ∘ₗ
      (torusComoduleTensorLinearEquiv X Y).toLinearMap := by
  refine TensorProduct.ext' fun a b ↦ ?_
  induction a using DirectSum.induction_on with
  | zero => simp
  | of μ x =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | of ν y =>
      rw [← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R]
      simp [TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul, ofAdd_add]
    | add b₁ b₂ hb₁ hb₂ => rw [TensorProduct.tmul_add, map_add, map_add, hb₁, hb₂]
  | add a₁ a₂ ha₁ ha₂ => rw [TensorProduct.add_tmul, map_add, map_add, ha₁, ha₂]

/-- **Monoidal compatibility** of `torusComoduleFunctor` with Day convolution `X ⊗ Y`. -/
def torusComoduleTensorIso (X Y : GradedObject Λ (ModuleCat.{u} R)) :
    TauCeti.ComoduleCat.of R (MonoidAlgebra R (Multiplicative Λ))
      ((⨁ μ : Λ, (X μ : Type u)) ⊗[R] (⨁ ν : Λ, (Y ν : Type u))) ≅
      (torusComoduleFunctor.{u, u, u} R Λ).obj (X ⊗ Y) :=
  TauCeti.ComoduleCat.isoOfLinearEquiv (R := R) (C := MonoidAlgebra R (Multiplicative Λ))
    (torusComoduleTensorLinearEquiv X Y) (torusComoduleTensorLinearEquiv_map_coact X Y)

@[simp] theorem torusComoduleTensorIso_hom_toLinearMap (X Y : GradedObject Λ (ModuleCat.{u} R)) :
    (torusComoduleTensorIso X Y).hom.toLinearMap =
      (torusComoduleTensorLinearEquiv X Y).toLinearMap := rfl

@[simp] theorem torusComoduleTensorIso_inv_toLinearMap (X Y : GradedObject Λ (ModuleCat.{u} R)) :
    (torusComoduleTensorIso X Y).inv.toLinearMap =
      (torusComoduleTensorLinearEquiv X Y).symm.toLinearMap := rfl
end TorusComoduleMonoidal
/-! ### 2. Ambient Dual-Torus Equivalence and Braided Strong Monoidality -/
section TorusComoduleEquivalence
universe u v w

/-- `torusComoduleFunctor R Λ` is additive over any commutative ring `R`. -/
instance instAdditiveTorusComoduleFunctor (R : Type u) [CommRing R] (Λ : Type w) :
    (torusComoduleFunctor.{u, v, w} R Λ).Additive where
  map_add {X Y} f g := by
    apply TauCeti.Comodule.Hom.toLinearMap_injective
    classical
    rw [TauCeti.ComoduleCat.toLinearMap_add, torusComoduleFunctor_map_toLinearMap,
      torusComoduleFunctor_map_toLinearMap, torusComoduleFunctor_map_toLinearMap]
    refine DirectSum.linearMap_ext R fun μ ↦ LinearMap.ext fun x ↦ ?_
    change DirectSum.lmap (fun ν ↦ ((f + g) ν).hom) (DirectSum.lof R Λ _ μ x) =
      DirectSum.lmap (fun ν ↦ (f ν).hom) (DirectSum.lof R Λ _ μ x) +
        DirectSum.lmap (fun ν ↦ (g ν).hom) (DirectSum.lof R Λ _ μ x)
    rw [DirectSum.lmap_lof, DirectSum.lmap_lof, DirectSum.lmap_lof,
      GradedObject.add_apply, ModuleCat.hom_add, LinearMap.add_apply, map_add]

/-- `torusComoduleFunctor R Λ` is `R`-linear over any commutative ring `R`. -/
instance instLinearTorusComoduleFunctor (R : Type u) [CommRing R] (Λ : Type w) :
    (torusComoduleFunctor.{u, v, w} R Λ).Linear R where
  map_smul {X Y} f r := by
    apply TauCeti.Comodule.Hom.toLinearMap_injective
    classical
    rw [TauCeti.ComoduleCat.toLinearMap_smul, torusComoduleFunctor_map_toLinearMap,
      torusComoduleFunctor_map_toLinearMap]
    refine DirectSum.linearMap_ext R fun μ ↦ LinearMap.ext fun x ↦ ?_
    change DirectSum.lmap (fun ν ↦ ((r • f) ν).hom) (DirectSum.lof R Λ _ μ x) =
      r • DirectSum.lmap (fun ν ↦ (f ν).hom) (DirectSum.lof R Λ _ μ x)
    rw [DirectSum.lmap_lof, DirectSum.lmap_lof,
      GradedObject.smul_apply, ModuleCat.hom_smul, LinearMap.smul_apply, map_smul]

/-- Ambient inverse weight-space grading functor from
`ComoduleCat R (MonoidAlgebra R (Multiplicative Λ))` to `GradedObject Λ (ModuleCat R)`. -/
def torusWeightFunctor (R : Type u) [CommRing R] (Λ : Type u) :
    TauCeti.ComoduleCat.{u, u, u} R (MonoidAlgebra R (Multiplicative Λ)) ⥤
      GradedObject Λ (ModuleCat.{u} R) where
  obj M μ := ModuleCat.of R
    (TauCeti.Comodule.weightSpace R (Multiplicative Λ) M (Multiplicative.ofAdd μ))
  map {M N} f μ := ModuleCat.ofHom <|
    (f.toLinearMap.comp
      (TauCeti.Comodule.weightSpace R (Multiplicative Λ) M
        (Multiplicative.ofAdd μ)).subtype).codRestrict
      (TauCeti.Comodule.weightSpace R (Multiplicative Λ) N (Multiplicative.ofAdd μ))
      (fun x ↦ f.map_mem_weightSpace x.2)
  map_id _ := by funext μ; exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subtype.ext rfl)
  map_comp _ _ := by funext μ; exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subtype.ext rfl)

@[simp, grind =] theorem torusWeightFunctor_obj_apply (R : Type u) [CommRing R] (Λ : Type u)
    (M : TauCeti.ComoduleCat.{u, u, u} R (MonoidAlgebra R (Multiplicative Λ))) (μ : Λ) :
    (torusWeightFunctor R Λ).obj M μ =
      ModuleCat.of R
        (TauCeti.Comodule.weightSpace R (Multiplicative Λ) M (Multiplicative.ofAdd μ)) := rfl

/-- `torusWeightFunctor R Λ` is additive. -/
instance instAdditiveTorusWeightFunctor (R : Type u) [CommRing R] (Λ : Type u) :
    (torusWeightFunctor R Λ).Additive where
  map_add {_ _} _ _ := by
    funext μ; exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subtype.ext rfl)

/-- `torusWeightFunctor R Λ` is `R`-linear. -/
instance instLinearTorusWeightFunctor (R : Type u) [CommRing R] (Λ : Type u) :
    (torusWeightFunctor R Λ).Linear R where
  map_smul {_ _} _ _ := by
    funext μ; exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subtype.ext rfl)

attribute [local instance] DirectSum.torusComodule TauCeti.Comodule.tensor

/-- Direct sum of `Λ`-indexed weight spaces is `R`-linearly isomorphic to `M` for any right
`R[Multiplicative Λ]`-comodule `M`. -/
def weightSpaceDirectSumLinearEquiv (R : Type u) [CommRing R] (Λ : Type u) [DecidableEq Λ]
    (M : Type u) [AddCommGroup M] [Module R M]
    [TauCeti.Comodule R (MonoidAlgebra R (Multiplicative Λ)) M] :
    (⨁ μ : Λ,
      (TauCeti.Comodule.weightSpace R (Multiplicative Λ) M
        (Multiplicative.ofAdd μ) : Type u)) ≃ₗ[R] M :=
  let _ : DecidableEq (Multiplicative Λ) := Classical.decEq (Multiplicative Λ)
  let hIntG := TauCeti.Comodule.isInternal_weightSpace R (Multiplicative Λ) M
  let _ := hIntG.chooseDecomposition
  let eG : (⨁ g : Multiplicative Λ,
      (TauCeti.Comodule.weightSpace R (Multiplicative Λ) M g : Type u)) ≃ₗ[R] M :=
    (DirectSum.decomposeLinearEquiv
      (TauCeti.Comodule.weightSpace R (Multiplicative Λ) M)).symm
  let eReidx : (⨁ μ : Λ,
      (TauCeti.Comodule.weightSpace R (Multiplicative Λ) M
        (Multiplicative.ofAdd μ) : Type u)) ≃ₗ[R]
      (⨁ g : Multiplicative Λ,
        (TauCeti.Comodule.weightSpace R (Multiplicative Λ) M g : Type u)) :=
    LinearEquiv.ofLinearMap
      (DirectSum.toModule R Λ _ fun μ ↦
        DirectSum.lof R (Multiplicative Λ)
          (fun g ↦ (TauCeti.Comodule.weightSpace R (Multiplicative Λ) M g : Type u))
          (Multiplicative.ofAdd μ))
      (DirectSum.toModule R (Multiplicative Λ) _ fun g ↦
        (DirectSum.lof R Λ
          (fun μ ↦ (TauCeti.Comodule.weightSpace R (Multiplicative Λ) M
            (Multiplicative.ofAdd μ) : Type u))
          (Multiplicative.toAdd g)).comp
          (LinearEquiv.ofEq _ _
            (congrArg (TauCeti.Comodule.weightSpace R (Multiplicative Λ) M)
              (ofAdd_toAdd g).symm)).toLinearMap)
      (DirectSum.linearMap_ext R fun g ↦ LinearMap.ext fun v ↦ by
        simp only [LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.id_apply]
        cases g with | ofAdd μ => rfl)
      (DirectSum.linearMap_ext R fun μ ↦ LinearMap.ext fun v ↦ by
        simp only [LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.id_apply]; rfl)
  eReidx.trans eG

@[simp, grind =] theorem weightSpaceDirectSumLinearEquiv_lof (R : Type u) [CommRing R] (Λ : Type u)
    [DecidableEq Λ] (M : Type u) [AddCommGroup M] [Module R M]
    [TauCeti.Comodule R (MonoidAlgebra R (Multiplicative Λ)) M] (μ : Λ)
    (v : TauCeti.Comodule.weightSpace R (Multiplicative Λ) M (Multiplicative.ofAdd μ)) :
    weightSpaceDirectSumLinearEquiv R Λ M
      (DirectSum.lof R Λ
        (fun α ↦ (TauCeti.Comodule.weightSpace R (Multiplicative Λ) M
          (Multiplicative.ofAdd α) : Type u)) μ v) = (v : M) := by
  let _ : DecidableEq (Multiplicative Λ) := Classical.decEq (Multiplicative Λ)
  let hIntG := TauCeti.Comodule.isInternal_weightSpace R (Multiplicative Λ) M
  let _ := hIntG.chooseDecomposition
  dsimp [weightSpaceDirectSumLinearEquiv]
  rw [DirectSum.toModule_lof, DirectSum.decomposeLinearEquiv_symm_lof]

/-- Unit natural isomorphism `𝟭 _ ≅ torusComoduleFunctor R Λ ⋙ torusWeightFunctor R Λ`. -/
def torusUnitIso (R : Type u) [CommRing R] (Λ : Type u) :
    𝟭 (GradedObject Λ (ModuleCat.{u} R)) ≅
      torusComoduleFunctor.{u, u, u} R Λ ⋙ torusWeightFunctor R Λ :=
  NatIso.ofComponents
    (fun X ↦ GradedObject.isoMk _ _ fun μ ↦
      LinearEquiv.toModuleIso
        (DirectSum.torusWeightSpaceLinearEquiv R (fun α ↦ (X α : Type u)) μ).symm)
    (fun {X Y} f ↦ by
      let _ := Classical.decEq Λ
      funext μ; refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext ?_)
      change ((DirectSum.torusWeightSpaceLinearEquiv R (fun α ↦ (Y α : Type u)) μ).symm
        ((f μ).hom x) : ⨁ α : Λ, (Y α : Type u)) =
        DirectSum.lmap (fun α ↦ (f α).hom)
          ((DirectSum.torusWeightSpaceLinearEquiv R (fun α ↦ (X α : Type u)) μ).symm x :
            ⨁ α : Λ, (X α : Type u))
      rw [DirectSum.torusWeightSpaceLinearEquiv_symm_apply_coe,
        DirectSum.torusWeightSpaceLinearEquiv_symm_apply_coe, DirectSum.lmap_lof])

/-- Counit natural isomorphism `torusWeightFunctor R Λ ⋙ torusComoduleFunctor R Λ ≅ 𝟭 _`. -/
def torusCounitIso (R : Type u) [CommRing R] (Λ : Type u) [DecidableEq Λ] :
    torusWeightFunctor R Λ ⋙ torusComoduleFunctor.{u, u, u} R Λ ≅
      𝟭 (TauCeti.ComoduleCat.{u, u, u} R (MonoidAlgebra R (Multiplicative Λ))) :=
  NatIso.ofComponents
    (fun M ↦ TauCeti.ComoduleCat.isoOfLinearEquiv (R := R)
      (C := MonoidAlgebra R (Multiplicative Λ))
      (M := (torusWeightFunctor R Λ ⋙ torusComoduleFunctor.{u, u, u} R Λ).obj M) (N := M)
      (weightSpaceDirectSumLinearEquiv R Λ M) <| by
        let W_fn : Λ → Type u := fun α ↦
          (TauCeti.Comodule.weightSpace R (Multiplicative Λ) M (Multiplicative.ofAdd α) : Type u)
        refine DirectSum.linearMap_ext R fun μ ↦ LinearMap.ext fun (v : W_fn μ) ↦ ?_
        change TensorProduct.map (weightSpaceDirectSumLinearEquiv R Λ M).toLinearMap LinearMap.id
            (DirectSum.torusCoact R W_fn (DirectSum.lof R Λ W_fn μ v)) =
          TauCeti.Comodule.coact (R := R) (C := MonoidAlgebra R (Multiplicative Λ))
            (weightSpaceDirectSumLinearEquiv R Λ M (DirectSum.lof R Λ W_fn μ v))
        rw [DirectSum.torusCoact_lof, TensorProduct.map_tmul, LinearMap.id_apply,
          LinearEquiv.coe_coe, weightSpaceDirectSumLinearEquiv_lof,
          TauCeti.Comodule.mem_weightSpace.mp v.2])
    (fun {M N} f ↦ by
      apply TauCeti.Comodule.Hom.toLinearMap_injective
      let W_M : Λ → Type u := fun α ↦
        (TauCeti.Comodule.weightSpace R (Multiplicative Λ) M (Multiplicative.ofAdd α) : Type u)
      let W_N : Λ → Type u := fun α ↦
        (TauCeti.Comodule.weightSpace R (Multiplicative Λ) N (Multiplicative.ofAdd α) : Type u)
      let map_fn : ∀ α, W_M α →ₗ[R] W_N α := fun α ↦ (((torusWeightFunctor R Λ).map f) α).hom
      refine DirectSum.linearMap_ext R fun μ ↦ LinearMap.ext fun (v : W_M μ) ↦ ?_
      change weightSpaceDirectSumLinearEquiv R Λ N
          (DirectSum.lmap map_fn (DirectSum.lof R Λ W_M μ v)) =
        f (weightSpaceDirectSumLinearEquiv R Λ M (DirectSum.lof R Λ W_M μ v))
      rw [DirectSum.lmap_lof, weightSpaceDirectSumLinearEquiv_lof,
        weightSpaceDirectSumLinearEquiv_lof]; rfl)

/-- **Ambient Dual-Torus Categorical Equivalence**: over any commutative ring `R` and grading type
`Λ`, `GradedObject Λ (ModuleCat R) ≌ ComoduleCat R (MonoidAlgebra R (Multiplicative Λ))`. -/
def torusComoduleEquivalence (R : Type u) [CommRing R] (Λ : Type u) :
    GradedObject Λ (ModuleCat.{u} R) ≌
      TauCeti.ComoduleCat.{u, u, u} R (MonoidAlgebra R (Multiplicative Λ)) :=
  let _ := Classical.decEq Λ
  { functor := torusComoduleFunctor.{u, u, u} R Λ
    inverse := torusWeightFunctor R Λ
    unitIso := torusUnitIso R Λ
    counitIso := torusCounitIso R Λ
    functor_unitIso_comp := fun X ↦ by
      apply TauCeti.Comodule.Hom.toLinearMap_injective
      let X_fn : Λ → Type u := fun α ↦ (X α : Type u)
      let W_X : Λ → Type u := fun α ↦
        (TauCeti.Comodule.weightSpace R (Multiplicative Λ) (⨁ β : Λ, X_fn β)
          (Multiplicative.ofAdd α) : Type u)
      let u_fn : ∀ α, X_fn α →ₗ[R] W_X α := fun α ↦ (((torusUnitIso R Λ).hom.app X) α).hom
      refine DirectSum.linearMap_ext R fun μ ↦ LinearMap.ext fun (x : X_fn μ) ↦ ?_
      change weightSpaceDirectSumLinearEquiv R Λ (⨁ β : Λ, X_fn β)
          (DirectSum.lmap u_fn (DirectSum.lof R Λ X_fn μ x)) = DirectSum.lof R Λ X_fn μ x
      rw [DirectSum.lmap_lof, weightSpaceDirectSumLinearEquiv_lof]
      exact DirectSum.torusWeightSpaceLinearEquiv_symm_apply_coe μ x }

@[simp, grind =] theorem torusComoduleEquivalence_functor (R : Type u) [CommRing R] (Λ : Type u) :
    (torusComoduleEquivalence R Λ).functor = torusComoduleFunctor.{u, u, u} R Λ := rfl

@[simp, grind =] theorem torusComoduleEquivalence_inverse (R : Type u) [CommRing R] (Λ : Type u) :
    (torusComoduleEquivalence R Λ).inverse = torusWeightFunctor R Λ := rfl

/-- Unit comparison isomorphism
`𝟙_ (ComoduleCat R R[Λ]) ≅ (torusComoduleFunctor R Λ).obj (𝟙_ _)`. -/
def torusComoduleEpsilonIso (R : Type u) [CommRing R] (Λ : Type u) [AddMonoid Λ] [DecidableEq Λ] :
    𝟙_ (TauCeti.ComoduleCat.{u, u, u} R (MonoidAlgebra R (Multiplicative Λ))) ≅
      (torusComoduleFunctor.{u, u, u} R Λ).obj (𝟙_ (GradedObject Λ (ModuleCat.{u} R))) := by
  let U : GradedObject Λ (ModuleCat.{u} R) := (single₀ Λ).obj (ModuleCat.of R R)
  let fwd : R →ₗ[R] ⨁ μ : Λ, (U μ : Type u) :=
    (DirectSum.lof R Λ (fun μ ↦ (U μ : Type u)) 0).comp
      (singleObjApplyIso (0 : Λ) (ModuleCat.of R R)).inv.hom
  let bwd : (⨁ μ : Λ, (U μ : Type u)) →ₗ[R] R :=
    DirectSum.toModule R Λ R fun μ ↦
      if h : μ = 0 then (singleObjApplyIsoOfEq (0 : Λ) (ModuleCat.of R R) μ h).hom.hom else 0
  let e : R ≃ₗ[R] ⨁ μ : Λ, (U μ : Type u) :=
    LinearEquiv.ofLinearMap fwd bwd
      (DirectSum.linearMap_ext R fun μ ↦ LinearMap.ext fun x ↦ by
        dsimp [fwd, bwd]; rw [DirectSum.toModule_lof]
        by_cases h : μ = 0
        · subst h; rw [dite_eq_left rfl]
          change DirectSum.lof R Λ (fun ν ↦ (U ν : Type u)) 0
            (((singleObjApplyIso (0 : Λ) (ModuleCat.of R R)).hom ≫
              (singleObjApplyIso (0 : Λ) (ModuleCat.of R R)).inv).hom x) = _
          rw [Iso.hom_inv_id, ModuleCat.hom_id, LinearMap.id_apply]
        · have : Subsingleton (U μ) := ModuleCat.isZero_iff_subsingleton.mp
            (isInitialSingleObjApply (0 : Λ) (ModuleCat.of R R) μ h).isZero
          rw [dite_eq_right h, LinearMap.zero_apply, map_zero, map_zero, Subsingleton.elim x 0,
            map_zero])
      (LinearMap.ext fun r ↦ by
        dsimp [fwd, bwd]; rw [DirectSum.toModule_lof, dite_eq_left rfl]
        change ((singleObjApplyIso (0 : Λ) (ModuleCat.of R R)).inv ≫
          (singleObjApplyIso (0 : Λ) (ModuleCat.of R R)).hom).hom r = r
        rw [Iso.inv_hom_id, ModuleCat.hom_id, LinearMap.id_apply])
  let _ : TauCeti.Comodule R (MonoidAlgebra R (Multiplicative Λ)) R := TauCeti.Comodule.trivial
  refine TauCeti.ComoduleCat.isoOfLinearEquiv (R := R)
    (C := MonoidAlgebra R (Multiplicative Λ))
    (M := 𝟙_ (TauCeti.ComoduleCat.{u, u, u} R (MonoidAlgebra R (Multiplicative Λ))))
    (N := (torusComoduleFunctor.{u, u, u} R Λ).obj (𝟙_ (GradedObject Λ (ModuleCat.{u} R)))) e ?_
  ext1
  change TensorProduct.map e.toLinearMap LinearMap.id
      (TauCeti.Comodule.coact (R := R) (C := MonoidAlgebra R (Multiplicative Λ))
        (M := R) (1 : R)) = DirectSum.torusCoact R (fun μ ↦ (U μ : Type u)) (e (1 : R))
  simp [e, fwd, MonoidAlgebra.one_def]

private lemma directSum_tensor_lhom_ext {R : Type u} [CommRing R] {Λ : Type u} [DecidableEq Λ]
    {X Y : Λ → Type u} [∀ μ, AddCommGroup (X μ)] [∀ μ, Module R (X μ)]
    [∀ ν, AddCommGroup (Y ν)] [∀ ν, Module R (Y ν)]
    {M : Type u} [AddCommGroup M] [Module R M]
    {g₁ g₂ : ((⨁ μ, X μ) ⊗[R] (⨁ ν, Y ν)) →ₗ[R] M}
    (h : ∀ μ ν x y, g₁ (DirectSum.lof R Λ X μ x ⊗ₜ[R] DirectSum.lof R Λ Y ν y) =
      g₂ (DirectSum.lof R Λ X μ x ⊗ₜ[R] DirectSum.lof R Λ Y ν y)) : g₁ = g₂ :=
  TensorProduct.ext <| DirectSum.linearMap_ext R fun μ ↦ LinearMap.ext fun x ↦
    DirectSum.linearMap_ext R fun ν ↦ LinearMap.ext fun y ↦ h μ ν x y

private lemma directSum_tensor₃_lhom_ext {R : Type u} [CommRing R] {Λ : Type u} [DecidableEq Λ]
    {X Y Z : Λ → Type u} [∀ μ, AddCommGroup (X μ)] [∀ μ, Module R (X μ)]
    [∀ ν, AddCommGroup (Y ν)] [∀ ν, Module R (Y ν)]
    [∀ κ, AddCommGroup (Z κ)] [∀ κ, Module R (Z κ)]
    {M : Type u} [AddCommGroup M] [Module R M]
    {g₁ g₂ : (((⨁ μ, X μ) ⊗[R] (⨁ ν, Y ν)) ⊗[R] (⨁ κ, Z κ)) →ₗ[R] M}
    (h : ∀ μ ν κ x y z,
      g₁ ((DirectSum.lof R Λ X μ x ⊗ₜ[R] DirectSum.lof R Λ Y ν y) ⊗ₜ[R]
        DirectSum.lof R Λ Z κ z) =
      g₂ ((DirectSum.lof R Λ X μ x ⊗ₜ[R] DirectSum.lof R Λ Y ν y) ⊗ₜ[R]
        DirectSum.lof R Λ Z κ z)) : g₁ = g₂ := by
  refine TensorProduct.ext_threefold fun a b c ↦ ?_
  have hf : TensorProduct.curry (TensorProduct.curry g₁) =
      TensorProduct.curry (TensorProduct.curry g₂) :=
    DirectSum.linearMap_ext R fun μ ↦ LinearMap.ext fun x ↦
      DirectSum.linearMap_ext R fun ν ↦ LinearMap.ext fun y ↦
        DirectSum.linearMap_ext R fun κ ↦ LinearMap.ext fun z ↦ h μ ν κ x y z
  exact LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun hf a) b) c

private lemma lof_ιTensorObj_eq_of_eq {R : Type u} [CommRing R] {Λ : Type u} [AddMonoid Λ]
    [DecidableEq Λ] (A B : GradedObject Λ (ModuleCat.{u} R))
    (i j τ₁ τ₂ : Λ) (h₁ : i + j = τ₁) (h₂ : i + j = τ₂)
    (u : (A i : Type u) ⊗[R] (B j : Type u)) :
    DirectSum.lof R Λ (fun τ ↦ ((Monoidal.tensorObj A B) τ : Type u)) τ₁
      ((Monoidal.ιTensorObj A B i j τ₁ h₁).hom u) =
    DirectSum.lof R Λ (fun τ ↦ ((Monoidal.tensorObj A B) τ : Type u)) τ₂
      ((Monoidal.ιTensorObj A B i j τ₂ h₂).hom u) := by
  have hτ : τ₁ = τ₂ := h₁.symm.trans h₂; subst hτ; cases Subsingleton.elim h₁ h₂; rfl

/-- Strong monoidal functor structure on `torusComoduleFunctor R Λ` intertwining Day convolution on
`GradedObject Λ (ModuleCat R)` with diagonal tensor products on
`ComoduleCat R (MonoidAlgebra R (Multiplicative Λ))`. -/
instance instMonoidalTorusComoduleFunctor (R : Type u) [CommRing R] (Λ : Type u) [AddMonoid Λ]
    [DecidableEq Λ] : (torusComoduleFunctor.{u, u, u} R Λ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := torusComoduleEpsilonIso R Λ
      μIso := fun X Y ↦ torusComoduleTensorIso X Y
      μIso_hom_natural_left := fun {X Y} f Z ↦ by
        apply TauCeti.Comodule.Hom.toLinearMap_injective
        rw [TauCeti.ComoduleCat.toLinearMap_comp, TauCeti.ComoduleCat.toLinearMap_comp,
          TauCeti.ComoduleCat.whiskerRight_toLinearMap,
          torusComoduleTensorIso_hom_toLinearMap, torusComoduleTensorIso_hom_toLinearMap,
          torusComoduleFunctor_map_toLinearMap, torusComoduleFunctor_map_toLinearMap]
        refine directSum_tensor_lhom_ext (X := fun α ↦ (X α : Type u))
          (Y := fun β ↦ (Z β : Type u)) fun μ ν x z ↦ ?_
        change torusComoduleTensorLinearEquiv Y Z
            ((DirectSum.lmap fun α ↦ (f α).hom) (DirectSum.lof R Λ _ μ x) ⊗ₜ[R]
              DirectSum.lof R Λ _ ν z) =
          (DirectSum.lmap fun κ ↦ ((GradedObject.Monoidal.tensorHom f (𝟙 Z)) κ).hom)
            (torusComoduleTensorLinearEquiv X Z
              (DirectSum.lof R Λ _ μ x ⊗ₜ[R] DirectSum.lof R Λ _ ν z))
        rw [DirectSum.lmap_lof, torusComoduleTensorLinearEquiv_lof_tmul_lof,
          torusComoduleTensorLinearEquiv_lof_tmul_lof,
          DirectSum.lmap_lof (f := fun κ ↦ ((GradedObject.Monoidal.tensorHom f (𝟙 Z)) κ).hom)]
        have h := GradedObject.Monoidal.ι_tensorHom f (𝟙 Z) μ ν (μ + ν) rfl
        exact congrArg (DirectSum.lof R Λ _ (μ + ν))
          (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp h).symm (x ⊗ₜ[R] z))
      μIso_hom_natural_right := fun {X Y} Z f ↦ by
        apply TauCeti.Comodule.Hom.toLinearMap_injective
        rw [TauCeti.ComoduleCat.toLinearMap_comp, TauCeti.ComoduleCat.toLinearMap_comp,
          TauCeti.ComoduleCat.whiskerLeft_toLinearMap,
          torusComoduleTensorIso_hom_toLinearMap, torusComoduleTensorIso_hom_toLinearMap,
          torusComoduleFunctor_map_toLinearMap, torusComoduleFunctor_map_toLinearMap]
        refine directSum_tensor_lhom_ext (X := fun α ↦ (Z α : Type u))
          (Y := fun β ↦ (X β : Type u)) fun μ ν z x ↦ ?_
        change torusComoduleTensorLinearEquiv Z Y
            (DirectSum.lof R Λ _ μ z ⊗ₜ[R]
              (DirectSum.lmap fun α ↦ (f α).hom) (DirectSum.lof R Λ _ ν x)) =
          (DirectSum.lmap fun κ ↦ ((GradedObject.Monoidal.tensorHom (𝟙 Z) f) κ).hom)
            (torusComoduleTensorLinearEquiv Z X
              (DirectSum.lof R Λ _ μ z ⊗ₜ[R] DirectSum.lof R Λ _ ν x))
        rw [DirectSum.lmap_lof, torusComoduleTensorLinearEquiv_lof_tmul_lof,
          torusComoduleTensorLinearEquiv_lof_tmul_lof,
          DirectSum.lmap_lof (f := fun κ ↦ ((GradedObject.Monoidal.tensorHom (𝟙 Z) f) κ).hom)]
        have h := GradedObject.Monoidal.ι_tensorHom (𝟙 Z) f μ ν (μ + ν) rfl
        exact congrArg (DirectSum.lof R Λ _ (μ + ν))
          (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp h).symm (z ⊗ₜ[R] x))
      associativity := fun X Y Z ↦ by
        apply TauCeti.Comodule.Hom.toLinearMap_injective
        simp only [TauCeti.ComoduleCat.toLinearMap_comp,
          TauCeti.ComoduleCat.whiskerRight_toLinearMap,
          TauCeti.ComoduleCat.whiskerLeft_toLinearMap,
          TauCeti.ComoduleCat.associator_hom_toLinearMap,
          torusComoduleTensorIso_hom_toLinearMap,
          torusComoduleFunctor_map_toLinearMap]
        refine directSum_tensor₃_lhom_ext (X := fun α ↦ (X α : Type u))
          (Y := fun β ↦ (Y β : Type u)) (Z := fun γ ↦ (Z γ : Type u)) fun μ ν κ x y z ↦ ?_
        change (DirectSum.lmap fun τ ↦ ((Monoidal.associator X Y Z).hom τ).hom)
            (torusComoduleTensorLinearEquiv (Monoidal.tensorObj X Y) Z
              (torusComoduleTensorLinearEquiv X Y
                (DirectSum.lof R Λ _ μ x ⊗ₜ[R] DirectSum.lof R Λ _ ν y) ⊗ₜ[R]
                DirectSum.lof R Λ _ κ z)) =
          torusComoduleTensorLinearEquiv X (Monoidal.tensorObj Y Z)
            (DirectSum.lof R Λ _ μ x ⊗ₜ[R]
              torusComoduleTensorLinearEquiv Y Z
                (DirectSum.lof R Λ _ ν y ⊗ₜ[R] DirectSum.lof R Λ _ κ z))
        rw [torusComoduleTensorLinearEquiv_lof_tmul_lof,
          torusComoduleTensorLinearEquiv_lof_tmul_lof,
          torusComoduleTensorLinearEquiv_lof_tmul_lof,
          torusComoduleTensorLinearEquiv_lof_tmul_lof,
          DirectSum.lmap_lof (f := fun τ ↦ ((Monoidal.associator X Y Z).hom τ).hom)]
        have hassoc : μ + ν + κ = μ + (ν + κ) := add_assoc μ ν κ
        have h3 := GradedObject.Monoidal.ιTensorObj₃'_associator_hom X Y Z μ ν κ (μ + ν + κ) rfl
        rw [GradedObject.Monoidal.ιTensorObj₃'_eq X Y Z μ ν κ (μ + ν + κ) rfl (μ + ν) rfl,
          GradedObject.Monoidal.ιTensorObj₃_eq X Y Z μ ν κ (μ + ν + κ) rfl (ν + κ) rfl] at h3
        have h3_eval := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp h3) ((x ⊗ₜ[R] y) ⊗ₜ[R] z)
        change ((Monoidal.associator X Y Z).hom (μ + ν + κ)).hom
          ((Monoidal.ιTensorObj (Monoidal.tensorObj X Y) Z (μ + ν) κ (μ + ν + κ) rfl).hom
            ((Monoidal.ιTensorObj X Y μ ν (μ + ν) rfl).hom (x ⊗ₜ[R] y) ⊗ₜ[R] z)) =
          (Monoidal.ιTensorObj X (Monoidal.tensorObj Y Z) μ (ν + κ) (μ + ν + κ) hassoc.symm).hom
            (x ⊗ₜ[R] (Monoidal.ιTensorObj Y Z ν κ (ν + κ) rfl).hom (y ⊗ₜ[R] z)) at h3_eval
        rw [h3_eval]
        exact lof_ιTensorObj_eq_of_eq X (Monoidal.tensorObj Y Z) μ (ν + κ)
          (μ + ν + κ) (μ + (ν + κ)) hassoc.symm rfl _
      left_unitality := fun X ↦ by
        let fX := (torusComoduleFunctor.{u, u, u} R Λ).obj X
        rw [← cancel_epi (λ_ fX).inv, Iso.inv_hom_id]
        apply TauCeti.Comodule.Hom.toLinearMap_injective
        simp only [TauCeti.ComoduleCat.toLinearMap_comp, TauCeti.ComoduleCat.toLinearMap_id,
          TauCeti.ComoduleCat.whiskerRight_toLinearMap,
          TauCeti.ComoduleCat.leftUnitor_inv_toLinearMap,
          torusComoduleTensorIso_hom_toLinearMap, torusComoduleFunctor_map_toLinearMap]
        let U : GradedObject Λ (ModuleCat.{u} R) := Monoidal.tensorUnit
        let X_fn : Λ → Type u := fun α ↦ (X α : Type u)
        refine DirectSum.linearMap_ext R (M := X_fn) fun μ ↦ LinearMap.ext fun (x : X_fn μ) ↦ ?_
        symm
        have hε : ((torusComoduleEpsilonIso R Λ).hom).toLinearMap (1 : R) =
            DirectSum.lof R Λ (fun α ↦ (U α : Type u)) 0
              ((Monoidal.tensorUnit₀ (I := Λ) (C := ModuleCat.{u} R)).inv.hom (1 : R)) := rfl
        change (DirectSum.lmap fun τ ↦ ((Monoidal.leftUnitor X).hom τ).hom)
            (torusComoduleTensorLinearEquiv U X
              (((torusComoduleEpsilonIso R Λ).hom).toLinearMap (1 : R) ⊗ₜ[R]
                DirectSum.lof R Λ X_fn μ x)) = DirectSum.lof R Λ X_fn μ x
        rw [hε, torusComoduleTensorLinearEquiv_lof_tmul_lof,
          lof_ιTensorObj_eq_of_eq U X 0 μ (0 + μ) μ rfl (zero_add μ),
          DirectSum.lmap_lof (f := fun τ ↦ ((Monoidal.leftUnitor X).hom τ).hom)]
        congr 1
        have hlinv := GradedObject.Monoidal.leftUnitor_inv_apply X μ
        have hlhom : ((λ_ (X μ)).inv ≫
            (Monoidal.tensorUnit₀ (I := Λ) (C := ModuleCat.{u} R)).inv ▷ X μ ≫
            Monoidal.ιTensorObj U X 0 μ μ (zero_add μ) ≫
            (GradedObject.Monoidal.leftUnitor X).hom μ) = 𝟙 (X μ) := by
          have hl : (Monoidal.leftUnitor X).inv μ ≫ (Monoidal.leftUnitor X).hom μ = 𝟙 (X μ) :=
            Iso.inv_hom_id_eval _ _
          rw [hlinv] at hl; simpa only [Category.assoc] using hl
        exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hlhom) x
      right_unitality := fun X ↦ by
        let fX := (torusComoduleFunctor.{u, u, u} R Λ).obj X
        rw [← cancel_epi (ρ_ fX).inv, Iso.inv_hom_id]
        apply TauCeti.Comodule.Hom.toLinearMap_injective
        simp only [TauCeti.ComoduleCat.toLinearMap_comp, TauCeti.ComoduleCat.toLinearMap_id,
          TauCeti.ComoduleCat.whiskerLeft_toLinearMap,
          TauCeti.ComoduleCat.rightUnitor_inv_toLinearMap,
          torusComoduleTensorIso_hom_toLinearMap, torusComoduleFunctor_map_toLinearMap]
        let U : GradedObject Λ (ModuleCat.{u} R) := Monoidal.tensorUnit
        let X_fn : Λ → Type u := fun α ↦ (X α : Type u)
        refine DirectSum.linearMap_ext R (M := X_fn) fun μ ↦ LinearMap.ext fun (x : X_fn μ) ↦ ?_
        symm
        have hε : ((torusComoduleEpsilonIso R Λ).hom).toLinearMap (1 : R) =
            DirectSum.lof R Λ (fun α ↦ (U α : Type u)) 0
              ((Monoidal.tensorUnit₀ (I := Λ) (C := ModuleCat.{u} R)).inv.hom (1 : R)) := rfl
        change (DirectSum.lmap fun τ ↦ ((Monoidal.rightUnitor X).hom τ).hom)
            (torusComoduleTensorLinearEquiv X U
              (DirectSum.lof R Λ X_fn μ x ⊗ₜ[R]
                ((torusComoduleEpsilonIso R Λ).hom).toLinearMap (1 : R))) =
          DirectSum.lof R Λ X_fn μ x
        rw [hε, torusComoduleTensorLinearEquiv_lof_tmul_lof,
          lof_ιTensorObj_eq_of_eq X U μ 0 (μ + 0) μ rfl (add_zero μ),
          DirectSum.lmap_lof (f := fun τ ↦ ((Monoidal.rightUnitor X).hom τ).hom)]
        congr 1
        have hrinv := GradedObject.Monoidal.rightUnitor_inv_apply X μ
        have hrhom : ((ρ_ (X μ)).inv ≫
            X μ ◁ (Monoidal.tensorUnit₀ (I := Λ) (C := ModuleCat.{u} R)).inv ≫
            Monoidal.ιTensorObj X U μ 0 μ (add_zero μ) ≫
            (GradedObject.Monoidal.rightUnitor X).hom μ) = 𝟙 (X μ) := by
          have hr : (Monoidal.rightUnitor X).inv μ ≫ (Monoidal.rightUnitor X).hom μ = 𝟙 (X μ) :=
            Iso.inv_hom_id_eval _ _
          rw [hrinv] at hr; simpa only [Category.assoc] using hr
        exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hrhom) x }

/-- Braided (hence symmetric) strong monoidal structure on `torusComoduleFunctor R Λ`. -/
instance instBraidedTorusComoduleFunctor (R : Type u) [CommRing R] (Λ : Type u)
    [AddCommMonoid Λ] [DecidableEq Λ] : (torusComoduleFunctor.{u, u, u} R Λ).Braided where
  braided X Y := by
    apply TauCeti.Comodule.Hom.toLinearMap_injective
    have hμ : ∀ A B : GradedObject Λ (ModuleCat.{u} R),
        (Functor.LaxMonoidal.μ (torusComoduleFunctor.{u, u, u} R Λ) A B).toLinearMap =
          (torusComoduleTensorLinearEquiv A B).toLinearMap :=
      fun A B ↦ torusComoduleTensorIso_hom_toLinearMap A B
    rw [TauCeti.ComoduleCat.toLinearMap_comp, TauCeti.ComoduleCat.toLinearMap_comp,
      hμ X Y, hμ Y X, TauCeti.ComoduleCat.braiding_hom_toLinearMap,
      torusComoduleFunctor_map_toLinearMap]
    refine directSum_tensor_lhom_ext (X := fun α ↦ (X α : Type u))
      (Y := fun β ↦ (Y β : Type u)) fun μ ν x y ↦ ?_
    change (DirectSum.lmap fun τ ↦ ((Monoidal.braiding X Y).hom τ).hom)
        (torusComoduleTensorLinearEquiv X Y
          (DirectSum.lof R Λ _ μ x ⊗ₜ[R] DirectSum.lof R Λ _ ν y)) =
      torusComoduleTensorLinearEquiv Y X
        (DirectSum.lof R Λ _ ν y ⊗ₜ[R] DirectSum.lof R Λ _ μ x)
    rw [torusComoduleTensorLinearEquiv_lof_tmul_lof,
      torusComoduleTensorLinearEquiv_lof_tmul_lof,
      DirectSum.lmap_lof (f := fun τ ↦ ((Monoidal.braiding X Y).hom τ).hom)]
    have hbr : Monoidal.ιTensorObj X Y μ ν (μ + ν) rfl ≫
        (GradedObject.Monoidal.braiding X Y).hom (μ + ν) =
        (β_ (X μ) (Y ν)).hom ≫
          Monoidal.ιTensorObj Y X ν μ (μ + ν) (add_comm ν μ) := by
      dsimp [GradedObject.Monoidal.braiding]; exact Monoidal.ι_tensorObjDesc _ μ ν rfl
    have hbr_eval := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hbr) (x ⊗ₜ[R] y)
    change ((Monoidal.braiding X Y).hom (μ + ν)).hom
      ((Monoidal.ιTensorObj X Y μ ν (μ + ν) rfl).hom (x ⊗ₜ[R] y)) =
      (Monoidal.ιTensorObj Y X ν μ (μ + ν) (add_comm ν μ)).hom (y ⊗ₜ[R] x) at hbr_eval
    rw [hbr_eval]
    exact lof_ιTensorObj_eq_of_eq Y X ν μ (μ + ν) (ν + μ) (add_comm ν μ) rfl _
end TorusComoduleEquivalence
end CategoryTheory.GradedObject
