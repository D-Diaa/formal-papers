module

public import PaperLib.CategoryTheory.Monoidal.GradedObject.SingleMonoidal
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
public import TauCeti.CategoryTheory.GradedObject.Module

/-!
# Mirković–Vilonen Total Fiber Functors and Dual-Torus Comodule Lifts

This module constructs the Mirković–Vilonen total fiber functor attached to a coweight-graded
weight functor together with the canonical right `MonoidAlgebra R (Multiplicative Λ)`-comodule
structure on direct sums of weight spaces:

1. **Mirković–Vilonen total fiber functor**: for `F : C ⥤ GradedObject Λ D`, defines
   `F.mvTotalFiber := F ⋙ GradedObject.total Λ D`, the canonical weight-summand inclusions
   `F.ιMVWeight`, strong and braided monoidal functor structures inherited from
   `GradedObject.total`, and single-degree recovery isomorphisms `mvTotalFiberSingleIso` and
   `mvTotalFiberSingle₀Iso`.
2. **Canonical dual-torus comodule lift**: equips `⨁ μ : Λ, X μ` with the diagonal right
   `MonoidAlgebra R (Multiplicative Λ)`-coaction `DirectSum.torusCoact`, proves weight-space
   recovery (`DirectSum.torusWeightSpace_eq_range_lof`, `DirectSum.torusWeightSpaceLinearEquiv`),
   and lifts this construction to functors `CategoryTheory.GradedObject.torusComoduleFunctor`
   and `CategoryTheory.GradedObject.fgTorusComoduleFunctor` (via the finitely supported
   degreewise-finite object property `CategoryTheory.GradedObject.isFiniteGradedModule`).

## Main declarations

* `CategoryTheory.Functor.mvTotalFiber`, `CategoryTheory.Functor.ιMVWeight`,
  `CategoryTheory.Functor.ιMVWeight_def`, `CategoryTheory.Functor.mvTotalFiberLaxMonoidal`,
  `CategoryTheory.Functor.mvTotalFiberMonoidal`, `CategoryTheory.Functor.mvTotalFiberBraided`,
  `CategoryTheory.GradedObject.mvTotalFiberSingleIso`,
  `CategoryTheory.GradedObject.mvTotalFiberSingle₀Iso`.
* `DirectSum.torusCoact`, `DirectSum.torusComodule`, `DirectSum.torusWeightSpace_eq_range_lof`,
  `DirectSum.torusWeightSpaceLinearEquiv`, `DirectSum.torusComoduleHom`.
* `CategoryTheory.GradedObject.directSumRestrictLinearEquiv`,
  `CategoryTheory.GradedObject.torusComoduleFunctor`,
  `CategoryTheory.GradedObject.isFiniteGradedModule`,
  `CategoryTheory.GradedObject.module_finite_directSum_of_isFiniteGradedModule`,
  `CategoryTheory.GradedObject.fgTorusComoduleFunctor`.
-/

@[expose] public section

noncomputable section
open CategoryTheory Category Limits MonoidalCategory DirectSum
open scoped TensorProduct PaperLib.CategoryTheory.GradedObject
/-! ### 1. Mirković–Vilonen Total Fiber Functor from a Coweight-Graded Weight Functor -/
namespace CategoryTheory.Functor
section MVTotalFiberBasic
universe v₁ v₂ u₁ u₂
variable {Λ : Type} {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  [HasCoproducts.{0} D]
/-- The **Mirković–Vilonen total fiber functor** `F.mvTotalFiber := F ⋙ GradedObject.total Λ D`. -/
def mvTotalFiber (F : C ⥤ GradedObject Λ D) : C ⥤ D := F ⋙ GradedObject.total Λ D

/-- Definitional expansion of `mvTotalFiber`. -/
theorem mvTotalFiber_def (F : C ⥤ GradedObject Λ D) :
    F.mvTotalFiber = F ⋙ GradedObject.total Λ D := rfl

@[simp, grind =] theorem mvTotalFiber_obj (F : C ⥤ GradedObject Λ D) (X : C) :
    F.mvTotalFiber.obj X = (GradedObject.total Λ D).obj (F.obj X) := rfl

@[simp, grind =] theorem mvTotalFiber_map (F : C ⥤ GradedObject Λ D) {X Y : C} (f : X ⟶ Y) :
    F.mvTotalFiber.map f = (GradedObject.total Λ D).map (F.map f) := rfl

/-- The canonical weight-summand inclusion `F.obj X μ ⟶ F.mvTotalFiber.obj X` of weight `μ : Λ`. -/
def ιMVWeight (F : C ⥤ GradedObject Λ D) (X : C) (μ : Λ) : F.obj X μ ⟶ F.mvTotalFiber.obj X :=
  GradedObject.ιTotal (F.obj X) μ

/-- Definitional characterization of `ιMVWeight`. -/
theorem ιMVWeight_def (F : C ⥤ GradedObject Λ D) (X : C) (μ : Λ) :
    F.ιMVWeight X μ = GradedObject.ιTotal (F.obj X) μ := rfl

@[reassoc, grind =] theorem ιMVWeight_naturality (F : C ⥤ GradedObject Λ D)
    {X Y : C} (f : X ⟶ Y) (μ : Λ) :
    F.ιMVWeight X μ ≫ F.mvTotalFiber.map f = F.map f μ ≫ F.ιMVWeight Y μ :=
  GradedObject.ιTotal_total_map (F.map f) μ

/-- Extensionality for morphisms out of `F.mvTotalFiber.obj X`. -/
theorem mvTotalFiber_hom_ext (F : C ⥤ GradedObject Λ D) {X : C} {A : D}
    {g₁ g₂ : F.mvTotalFiber.obj X ⟶ A} (h : ∀ μ, F.ιMVWeight X μ ≫ g₁ = F.ιMVWeight X μ ≫ g₂) :
    g₁ = g₂ := GradedObject.total_hom_ext h
end MVTotalFiberBasic
section MVTotalFiberMonoidal
universe v₁ v₂ u₁ u₂
variable {Λ : Type} {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  [HasCoproducts.{0} D] [MonoidalCategory C] [MonoidalCategory D] [AddMonoid Λ]
  [∀ A : D, PreservesColimitsOfShape (Discrete Λ) (tensorLeft A)] [DecidableEq Λ] [HasInitial D]
  [∀ A : D, PreservesColimitsOfShape (Discrete Λ) (tensorRight A)]
  [∀ X₁ X₂ : GradedObject Λ D, GradedObject.HasTensor X₁ X₂]
  [∀ X₁ X₂ X₃ : GradedObject Λ D, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject Λ D, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ X₁, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).flip.obj X₂)]
  [∀ X₁ X₂ X₃ X₄ : GradedObject Λ D, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
/-- Lax monoidal structure on `F.mvTotalFiber` when `F : C ⥤ GradedObject Λ D` is lax monoidal. -/
@[instance_reducible, instance] def mvTotalFiberLaxMonoidal (F : C ⥤ GradedObject Λ D)
    [F.LaxMonoidal] : F.mvTotalFiber.LaxMonoidal :=
  inferInstanceAs ((F ⋙ GradedObject.total Λ D).LaxMonoidal)

@[simp] theorem mvTotalFiber_ε (F : C ⥤ GradedObject Λ D) [F.LaxMonoidal] :
    LaxMonoidal.ε F.mvTotalFiber = LaxMonoidal.ε (GradedObject.total Λ D) ≫
      (GradedObject.total Λ D).map (LaxMonoidal.ε F) := rfl

@[simp] theorem mvTotalFiber_μ (F : C ⥤ GradedObject Λ D) [F.LaxMonoidal] (X Y : C) :
    LaxMonoidal.μ F.mvTotalFiber X Y = LaxMonoidal.μ (GradedObject.total Λ D) (F.obj X) (F.obj Y) ≫
      (GradedObject.total Λ D).map (LaxMonoidal.μ F X Y) := rfl

/-- Compatibility of `LaxMonoidal.μ F.mvTotalFiber` with `(F.ιMVWeight X μ ⊗ₘ F.ιMVWeight Y ν)`. -/
@[reassoc] theorem ιMVWeight_tensorHom_mvTotalFiber_μ (F : C ⥤ GradedObject Λ D) [F.LaxMonoidal]
    (X Y : C) (μ ν κ : Λ) (h : μ + ν = κ) :
    (F.ιMVWeight X μ ⊗ₘ F.ιMVWeight Y ν) ≫ LaxMonoidal.μ F.mvTotalFiber X Y =
      GradedObject.Monoidal.ιTensorObj (F.obj X) (F.obj Y) μ ν κ h ≫
        LaxMonoidal.μ F X Y κ ≫ F.ιMVWeight (X ⊗ Y) κ := by
  change (GradedObject.ιTotal (F.obj X) μ ⊗ₘ GradedObject.ιTotal (F.obj Y) ν) ≫
      LaxMonoidal.μ (GradedObject.total Λ D) (F.obj X) (F.obj Y) ≫
      (GradedObject.total Λ D).map (LaxMonoidal.μ F X Y) =
    GradedObject.Monoidal.ιTensorObj (F.obj X) (F.obj Y) μ ν κ h ≫
      LaxMonoidal.μ F X Y κ ≫ GradedObject.ιTotal (F.obj (X ⊗ Y)) κ
  rw [GradedObject.ιTotal_tensorHom_ιTotal_total_μ_assoc (F.obj X) (F.obj Y) μ ν κ h,
    GradedObject.ιTotal_total_map]

/-- Strong monoidal structure on `F.mvTotalFiber` via `GradedObject.totalMonoidal`. -/
@[instance_reducible, instance] def mvTotalFiberMonoidal (F : C ⥤ GradedObject Λ D) [F.Monoidal] :
    F.mvTotalFiber.Monoidal := inferInstanceAs ((F ⋙ GradedObject.total Λ D).Monoidal)

@[simp] theorem mvTotalFiber_δ (F : C ⥤ GradedObject Λ D) [F.Monoidal] (X Y : C) :
    OplaxMonoidal.δ F.mvTotalFiber X Y = (GradedObject.total Λ D).map (OplaxMonoidal.δ F X Y) ≫
      PaperLib.CategoryTheory.GradedObject.totalTensorInv (F.obj X) (F.obj Y) := by
  change (GradedObject.total Λ D).map _ ≫ OplaxMonoidal.δ (GradedObject.total Λ D) _ _ = _
  rw [PaperLib.CategoryTheory.GradedObject.total_δ]
end MVTotalFiberMonoidal
section MVTotalFiberBraided
universe v₁ v₂ u₁ u₂
variable {Λ : Type} {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  [HasCoproducts.{0} D] [MonoidalCategory C] [MonoidalCategory D] [AddCommMonoid Λ]
  [BraidedCategory C] [BraidedCategory D]
  [∀ A : D, PreservesColimitsOfShape (Discrete Λ) (tensorLeft A)] [DecidableEq Λ] [HasInitial D]
  [∀ A : D, PreservesColimitsOfShape (Discrete Λ) (tensorRight A)]
  [∀ X₁ X₂ : GradedObject Λ D, GradedObject.HasTensor X₁ X₂]
  [∀ X₁ X₂ X₃ : GradedObject Λ D, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject Λ D, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ X₁, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).flip.obj X₂)]
  [∀ X₁ X₂ X₃ X₄ : GradedObject Λ D, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
/-- Lax braided structure on `F.mvTotalFiber` when `Λ` is commutative and `F` is lax braided. -/
instance mvTotalFiberLaxBraided (F : C ⥤ GradedObject Λ D) [F.LaxBraided] :
    F.mvTotalFiber.LaxBraided := inferInstanceAs ((F ⋙ GradedObject.total Λ D).LaxBraided)

/-- Braided strong monoidal structure on `F.mvTotalFiber` via `GradedObject.totalBraided`. -/
instance mvTotalFiberBraided (F : C ⥤ GradedObject Λ D) [F.Braided] :
    F.mvTotalFiber.Braided := inferInstanceAs ((F ⋙ GradedObject.total Λ D).Braided)
end MVTotalFiberBraided
end CategoryTheory.Functor
namespace CategoryTheory.GradedObject
section MVTotalFiberSingle
universe v u
variable (Λ : Type) (D : Type u) [Category.{v} D] [HasCoproducts.{0} D] [DecidableEq Λ]
/-- Natural isomorphism `(single j).mvTotalFiber ≅ 𝟭 D` for single-degree inclusion. -/
def mvTotalFiberSingleIso (j : Λ) : (single j : D ⥤ GradedObject Λ D).mvTotalFiber ≅ 𝟭 D :=
  NatIso.ofComponents (TauCeti.gradedObjectTotalSingleIso D j) fun {X Y} f ↦
    GradedObject.total_hom_ext fun i ↦ by
      by_cases hi : i = j
      · subst hi; dsimp only [Functor.mvTotalFiber_obj, Functor.mvTotalFiber_map, Functor.id_obj,
          Functor.id_map]; rw [ιTotal_total_map_assoc]
        have hY : GradedObject.ιTotal ((single i).obj Y) i ≫ _ = _ :=
          TauCeti.ι_gradedObjectTotalSingleIso_hom D i Y
        have hX : GradedObject.ιTotal ((single i).obj X) i ≫
            (TauCeti.gradedObjectTotalSingleIso D i X).hom ≫ f =
            (singleObjApplyIso i X).hom ≫ f := by
          rw [← Category.assoc]; exact TauCeti.ι_gradedObjectTotalSingleIso_hom_assoc D i X f
        rw [hY, hX, single_map_singleObjApplyIso_hom]
      · exact (isInitialSingleObjApply j X i hi).hom_ext _ _

@[simp, grind =] theorem mvTotalFiberSingleIso_hom_app (j : Λ) (X : D) :
    (mvTotalFiberSingleIso Λ D j).hom.app X = (TauCeti.gradedObjectTotalSingleIso D j X).hom := rfl

@[simp, grind =] theorem mvTotalFiberSingleIso_inv_app (j : Λ) (X : D) :
    (mvTotalFiberSingleIso Λ D j).inv.app X = (TauCeti.gradedObjectTotalSingleIso D j X).inv := rfl

/-- Natural isomorphism `(single₀ Λ).mvTotalFiber ≅ 𝟭 D` recovering `𝟭 D` in degree `0`. -/
def mvTotalFiberSingle₀Iso [Zero Λ] : (single₀ Λ : D ⥤ GradedObject Λ D).mvTotalFiber ≅ 𝟭 D :=
  mvTotalFiberSingleIso Λ D 0

/-- Definitional characterization of `mvTotalFiberSingle₀Iso`. -/
theorem mvTotalFiberSingle₀Iso_def [Zero Λ] :
    mvTotalFiberSingle₀Iso Λ D = mvTotalFiberSingleIso Λ D 0 := rfl

@[simp, grind =] theorem mvTotalFiberSingle₀Iso_hom_app [Zero Λ] (X : D) :
    (mvTotalFiberSingle₀Iso Λ D).hom.app X =
      (TauCeti.gradedObjectTotalSingleIso D (0 : Λ) X).hom := rfl

@[simp, grind =] theorem mvTotalFiberSingle₀Iso_inv_app [Zero Λ] (X : D) :
    (mvTotalFiberSingle₀Iso Λ D).inv.app X =
      (TauCeti.gradedObjectTotalSingleIso D (0 : Λ) X).inv := rfl

@[reassoc] theorem ιMVWeight_mvTotalFiberSingle₀Iso_hom [Zero Λ] (X : D) :
    (single₀ Λ : D ⥤ GradedObject Λ D).ιMVWeight X 0 ≫ (mvTotalFiberSingle₀Iso Λ D).hom.app X =
      (singleObjApplyIso (0 : Λ) X).hom := TauCeti.ι_gradedObjectTotalSingleIso_hom D (0 : Λ) X
end MVTotalFiberSingle
end CategoryTheory.GradedObject
/-! ### 2. Canonical Dual-Torus Comodule Lift and Finitely Generated Weight Subcategory -/
namespace DirectSum
section TorusComodule
universe u v w
variable (R : Type u) [CommSemiring R] {Λ : Type v} (X : Λ → Type w)
  [∀ μ, AddCommMonoid (X μ)] [∀ μ, Module R (X μ)]
/-- Diagonal right coaction sending `x ∈ X μ` to `x ⊗ₜ single (Multiplicative.ofAdd μ) 1`. -/
def torusCoact : (⨁ μ, X μ) →ₗ[R] (⨁ μ, X μ) ⊗[R] MonoidAlgebra R (Multiplicative Λ) :=
  let _ := Classical.decEq Λ; DirectSum.toModule R Λ _ fun μ ↦
    ((TensorProduct.mk R _ _).flip (MonoidAlgebra.single (Multiplicative.ofAdd μ) 1)).comp
      (DirectSum.lof R Λ X μ)

/-- Definitional characterization of `torusCoact`. -/
theorem torusCoact_def : torusCoact R X = let _ := Classical.decEq Λ
    DirectSum.toModule R Λ _ fun μ ↦
      ((TensorProduct.mk R _ _).flip (MonoidAlgebra.single (Multiplicative.ofAdd μ) 1)).comp
        (DirectSum.lof R Λ X μ) := rfl
variable {R X}
@[simp, grind =] theorem torusCoact_lof [DecidableEq Λ] (μ : Λ) (x : X μ) :
    torusCoact R X (DirectSum.lof R Λ X μ x) =
      DirectSum.lof R Λ X μ x ⊗ₜ[R] MonoidAlgebra.single (Multiplicative.ofAdd μ) 1 := by
  have hdec : Classical.decEq Λ = ‹DecidableEq Λ› := Subsingleton.elim _ _
  rw [torusCoact_def, hdec, DirectSum.toModule_lof]; rfl

@[simp] theorem torusCoact_of [DecidableEq Λ] (μ : Λ) (x : X μ) :
    torusCoact R X (DirectSum.of X μ x) =
      DirectSum.of X μ x ⊗ₜ[R] MonoidAlgebra.single (Multiplicative.ofAdd μ) 1 := by
  rw [← DirectSum.lof_eq_of R, torusCoact_lof]

variable (R X) in
/-- Canonical right `MonoidAlgebra R (Multiplicative Λ)`-comodule structure on `⨁ μ : Λ, X μ`. -/
@[instance_reducible] def torusComodule :
    TauCeti.Comodule R (MonoidAlgebra R (Multiplicative Λ)) (⨁ μ, X μ) where
  coact := torusCoact R X
  coassoc := by
    classical
    exact DirectSum.linearMap_ext R fun μ ↦ LinearMap.ext fun x ↦ by simp [TensorProduct.assoc_tmul]
  lTensor_counit_comp_coact := by
    classical
    exact DirectSum.linearMap_ext R fun μ ↦ LinearMap.ext fun x ↦ by simp
attribute [local instance] torusComodule
@[simp] theorem torusComodule_coact : TauCeti.Comodule.coact (R := R)
    (C := MonoidAlgebra R (Multiplicative Λ)) (M := ⨁ μ, X μ) = torusCoact R X := rfl

/-- Homogeneous summands `DirectSum.lof R Λ X μ x` lie in weight `Multiplicative.ofAdd μ`. -/
theorem lof_mem_torusWeightSpace [DecidableEq Λ] (μ : Λ) (x : X μ) :
    DirectSum.lof R Λ X μ x ∈
      TauCeti.Comodule.weightSpace R (Multiplicative Λ) (⨁ ν, X ν) (Multiplicative.ofAdd μ) :=
  (TauCeti.Comodule.mem_weightSpace ..).mpr (torusCoact_lof μ x)

@[simp, grind =] theorem torusWeightProj_apply [DecidableEq Λ] (ν : Λ) (z : ⨁ μ, X μ) :
    TauCeti.Comodule.weightProj R (Multiplicative Λ) (⨁ μ, X μ) (Multiplicative.ofAdd ν) z =
      DirectSum.lof R Λ X ν (z ν) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | of μ x =>
    rw [← DirectSum.lof_eq_of R]
    have hmem := lof_mem_torusWeightSpace (R := R) (X := X) μ x
    by_cases h : μ = ν
    · subst h; rw [TauCeti.Comodule.weightProj_of_mem hmem, DirectSum.lof_apply]
    · have hne : Multiplicative.ofAdd ν ≠ Multiplicative.ofAdd μ :=
        fun heq ↦ h (Multiplicative.ofAdd.injective heq).symm
      have h0 : DirectSum.lof R Λ X μ x ν = 0 := by
        rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
      rw [TauCeti.Comodule.weightProj_of_mem_of_ne hne hmem, h0, map_zero]
  | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]

/-- **Weight-space range recovery**: weight `ofAdd ν` equals `range (DirectSum.lof R Λ X ν)`. -/
@[simp] theorem torusWeightSpace_eq_range_lof [DecidableEq Λ] (ν : Λ) :
    TauCeti.Comodule.weightSpace R (Multiplicative Λ) (⨁ μ, X μ) (Multiplicative.ofAdd ν) =
      LinearMap.range (DirectSum.lof R Λ X ν) := by
  refine le_antisymm (fun z hz ↦ ?_) (by rintro _ ⟨x, rfl⟩; exact lof_mem_torusWeightSpace ν x)
  exact ⟨z ν, (torusWeightProj_apply ν z).symm.trans (TauCeti.Comodule.weightProj_of_mem hz)⟩

variable (R X) in
/-- **Weight-space linear isomorphism recovery**: weight `ofAdd ν` of `⨁ μ, X μ` is `≃ₗ[R] X ν`. -/
def torusWeightSpaceLinearEquiv (ν : Λ) :
    TauCeti.Comodule.weightSpace R (Multiplicative Λ) (⨁ μ, X μ) (Multiplicative.ofAdd ν) ≃ₗ[R]
      X ν where
  toFun z := z.1 ν; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun x := let _ := Classical.decEq Λ; ⟨DirectSum.lof R Λ X ν x, lof_mem_torusWeightSpace ν x⟩
  left_inv z := by
    let _ := Classical.decEq Λ; refine Subtype.ext ?_; change DirectSum.lof R Λ X ν (z.1 ν) = z.1
    rw [← torusWeightProj_apply (R := R) ν z.1, TauCeti.Comodule.weightProj_of_mem z.2]
  right_inv x := by let _ := Classical.decEq Λ; exact DirectSum.lof_apply R ν x

@[simp, grind =] theorem torusWeightSpaceLinearEquiv_apply (ν : Λ)
    (z : TauCeti.Comodule.weightSpace R (Multiplicative Λ) (⨁ μ, X μ) (Multiplicative.ofAdd ν)) :
    torusWeightSpaceLinearEquiv R X ν z = z.1 ν := rfl

@[simp, grind =] theorem torusWeightSpaceLinearEquiv_symm_apply_coe [DecidableEq Λ] (ν : Λ)
    (x : X ν) :
    ((torusWeightSpaceLinearEquiv R X ν).symm x : ⨁ μ, X μ) = DirectSum.lof R Λ X ν x := by
  have hdec : Classical.decEq Λ = ‹DecidableEq Λ› := Subsingleton.elim _ _
  change @DirectSum.lof R _ Λ X _ _ (Classical.decEq Λ) ν x = DirectSum.lof R Λ X ν x; rw [hdec]

/-- A degreewise family `f : ∀ μ, X μ →ₗ[R] Y μ` induces a right-comodule hom on direct sums. -/
def torusComoduleHom {Y : Λ → Type*} [∀ μ, AddCommMonoid (Y μ)] [∀ μ, Module R (Y μ)]
    (f : ∀ μ, X μ →ₗ[R] Y μ) :
    TauCeti.Comodule.Hom R (MonoidAlgebra R (Multiplicative Λ)) (⨁ μ, X μ) (⨁ μ, Y μ) where
  toLinearMap := DirectSum.lmap f
  map_coact := by
    classical
    exact DirectSum.linearMap_ext R fun μ ↦ LinearMap.ext fun x ↦ by simp

/-- The underlying linear map of `torusComoduleHom f` is `DirectSum.lmap f`. -/
@[simp, grind =] theorem torusComoduleHom_toLinearMap {Y : Λ → Type*} [∀ μ, AddCommMonoid (Y μ)]
    [∀ μ, Module R (Y μ)] (f : ∀ μ, X μ →ₗ[R] Y μ) :
    (torusComoduleHom (R := R) f).toLinearMap = DirectSum.lmap f := rfl

@[simp, grind =] theorem torusComoduleHom_lof [DecidableEq Λ] {Y : Λ → Type*}
    [∀ μ, AddCommMonoid (Y μ)]
    [∀ μ, Module R (Y μ)] (f : ∀ μ, X μ →ₗ[R] Y μ) (μ : Λ) (x : X μ) :
    torusComoduleHom (R := R) f (DirectSum.lof R Λ X μ x) = DirectSum.lof R Λ Y μ (f μ x) :=
  DirectSum.lmap_lof f μ x

@[simp] theorem torusComoduleHom_id :
    torusComoduleHom (R := R) (fun μ : Λ ↦ (LinearMap.id : X μ →ₗ[R] X μ)) =
      TauCeti.Comodule.Hom.id R (MonoidAlgebra R (Multiplicative Λ)) (⨁ μ, X μ) := by
  apply TauCeti.Comodule.Hom.toLinearMap_injective
  classical
  refine DirectSum.linearMap_ext R fun μ ↦ LinearMap.ext fun x ↦ ?_
  change DirectSum.lmap (fun _ ↦ LinearMap.id) (DirectSum.lof R Λ X μ x) = _; simp

@[simp] theorem torusComoduleHom_comp {Y Z : Λ → Type*} [∀ μ, AddCommMonoid (Y μ)]
    [∀ μ, Module R (Y μ)] [∀ μ, AddCommMonoid (Z μ)] [∀ μ, Module R (Z μ)]
    (f : ∀ μ, X μ →ₗ[R] Y μ) (g : ∀ μ, Y μ →ₗ[R] Z μ) :
    torusComoduleHom (R := R) (fun μ ↦ (g μ).comp (f μ)) =
      (torusComoduleHom (R := R) g).comp (torusComoduleHom (R := R) f) := by
  apply TauCeti.Comodule.Hom.toLinearMap_injective
  classical
  refine DirectSum.linearMap_ext R fun μ ↦ LinearMap.ext fun x ↦ ?_
  change DirectSum.lmap (fun ν ↦ (g ν).comp (f ν)) (DirectSum.lof R Λ X μ x) =
    DirectSum.lmap g (DirectSum.lmap f (DirectSum.lof R Λ X μ x)); simp
end TorusComodule
end DirectSum
namespace CategoryTheory.GradedObject
section TorusComoduleFunctors
universe u v w
attribute [local instance] DirectSum.torusComodule
/-- Restricting coordinates of `X` supported in `s` gives `(⨁ μ, X μ) ≃ₗ[R] (∀ i : s, X i)`. -/
def directSumRestrictLinearEquiv {R : Type u} [CommRing R] {Λ : Type w} [DecidableEq Λ]
    (X : GradedObject Λ (ModuleCat.{v} R)) (s : Finset Λ) (hs : ∀ μ ∉ s, IsZero (X μ)) :
    (⨁ μ : Λ, (X μ : Type v)) ≃ₗ[R] ∀ i : s, (X i : Type v) :=
  LinearEquiv.ofLinearMap
    { toFun := fun f i ↦ f i, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun r f ↦ funext fun i ↦ DirectSum.smul_apply r f i }
    (DirectSum.lmk R Λ (fun μ ↦ (X μ : Type v)) s)
    (LinearMap.ext fun g ↦ funext fun ⟨μ, hμ⟩ ↦ by
      change DirectSum.lmk R Λ (fun a ↦ (X a : Type v)) s g μ = g ⟨μ, hμ⟩
      exact DFinsupp.mk_of_mem hμ)
    (DirectSum.linearMap_ext R fun μ ↦ LinearMap.ext fun x ↦ by
      ext ν; by_cases hν : ν ∈ s
      · exact DFinsupp.mk_of_mem hν
      · have : Subsingleton (X ν) := ModuleCat.isZero_iff_subsingleton.mp (hs ν hν)
        exact Subsingleton.elim _ _)

@[simp, grind =] theorem directSumRestrictLinearEquiv_apply {R : Type u} [CommRing R] {Λ : Type w}
    [DecidableEq Λ]
    (X : GradedObject Λ (ModuleCat.{v} R)) (s : Finset Λ) (hs : ∀ μ ∉ s, IsZero (X μ))
    (f : ⨁ μ : Λ, (X μ : Type v)) (i : s) :
    directSumRestrictLinearEquiv X s hs f i = f i := rfl

/-- Functor lifting `GradedObject Λ (ModuleCat R)` to `ComoduleCat R R[Multiplicative Λ]`. -/
def torusComoduleFunctor (R : Type u) [CommRing R] (Λ : Type w) :
    GradedObject Λ (ModuleCat.{v} R) ⥤
      TauCeti.ComoduleCat.{u, max u w, max w v} R (MonoidAlgebra R (Multiplicative Λ)) where
  obj X := TauCeti.ComoduleCat.of R (MonoidAlgebra R (Multiplicative Λ)) (⨁ μ : Λ, (X μ : Type v))
  map f := TauCeti.ComoduleCat.ofHom (R := R) (C := MonoidAlgebra R (Multiplicative Λ))
    (DirectSum.torusComoduleHom fun μ ↦ (f μ).hom)
  map_id _ := DirectSum.torusComoduleHom_id
  map_comp f g := DirectSum.torusComoduleHom_comp (fun μ ↦ (f μ).hom) (fun μ ↦ (g μ).hom)

@[simp, grind =] theorem torusComoduleFunctor_obj_coe (R : Type u) [CommRing R] (Λ : Type w)
    (X : GradedObject Λ (ModuleCat.{v} R)) :
    ((torusComoduleFunctor.{u, v, w} R Λ).obj X : Type _) = ⨁ μ : Λ, (X μ : Type v) := rfl

@[simp, grind =] theorem torusComoduleFunctor_map_toLinearMap (R : Type u) [CommRing R] (Λ : Type w)
    {X Y : GradedObject Λ (ModuleCat.{v} R)} (f : X ⟶ Y) :
    ((torusComoduleFunctor.{u, v, w} R Λ).map f).toLinearMap = DirectSum.lmap fun μ ↦ (f μ).hom :=
  rfl

/-- Object property cutting out finitely supported graded modules with degreewise finite weights. -/
def isFiniteGradedModule {R : Type u} [CommRing R] {Λ : Type w} :
    ObjectProperty (GradedObject Λ (ModuleCat.{v} R)) :=
  fun X ↦ X.HasFiniteSupport ∧ ∀ μ : Λ, Module.Finite R (X μ)

@[simp, grind =] theorem isFiniteGradedModule_iff {R : Type u} [CommRing R] {Λ : Type w}
    (X : GradedObject Λ (ModuleCat.{v} R)) :
    isFiniteGradedModule X ↔ X.HasFiniteSupport ∧ ∀ μ : Λ, Module.Finite R (X μ) := Iff.rfl

/-- Any `X` satisfying `isFiniteGradedModule` has finitely generated direct sum `⨁ μ : Λ, X μ`. -/
theorem module_finite_directSum_of_isFiniteGradedModule {R : Type u} [CommRing R] {Λ : Type w}
    {X : GradedObject Λ (ModuleCat.{v} R)} (hX : isFiniteGradedModule X) :
    Module.Finite R (⨁ μ : Λ, (X μ : Type v)) := by
  classical
  obtain ⟨s, hs⟩ := (hasFiniteSupport_iff X).mp hX.1
  have : ∀ i : s, Module.Finite R (X i) := fun i ↦ hX.2 i
  exact Module.Finite.equiv (directSumRestrictLinearEquiv X s hs).symm

/-- Functor lifting `isFiniteGradedModule.FullSubcategory` into `FGComoduleCat`. -/
def fgTorusComoduleFunctor (R : Type u) [CommRing R] (Λ : Type w) :
    (isFiniteGradedModule.{u, v, w} (R := R) (Λ := Λ)).FullSubcategory ⥤
      TauCeti.FGComoduleCat.{u, max u w, max w v} R (MonoidAlgebra R (Multiplicative Λ)) :=
  ObjectProperty.lift _
    ((isFiniteGradedModule.{u, v, w} (R := R) (Λ := Λ)).ι ⋙ torusComoduleFunctor.{u, v, w} R Λ)
    fun X ↦ module_finite_directSum_of_isFiniteGradedModule X.property

@[simp] theorem fgTorusComoduleFunctor_comp_incl (R : Type u) [CommRing R] (Λ : Type w) :
    fgTorusComoduleFunctor.{u, v, w} R Λ ⋙ TauCeti.FGComoduleCat.incl =
      (isFiniteGradedModule.{u, v, w} (R := R) (Λ := Λ)).ι ⋙ torusComoduleFunctor R Λ := rfl
end TorusComoduleFunctors
end CategoryTheory.GradedObject
