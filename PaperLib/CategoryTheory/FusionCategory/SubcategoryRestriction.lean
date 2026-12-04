/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.FusionCategory.ConjugacyClasses
public import PaperLib.CategoryTheory.FusionCategory.Subcategories

import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import TauCeti.CategoryTheory.Linear.Biproduct
import TauCeti.CategoryTheory.Monoidal.Pivotal.Basic
import TauCeti.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Restriction of Class Functions and Projection of Conjugacy Class Sums

Let `C` be a pivotal fusion category over an algebraically closed field `k` with commutative
Grothendieck ring `SplitK0 C`, and let `P : ObjectProperty C` be a fusion subcategory
(`[IsFusionSubcategory P]`) with underlying category `D := P.FullSubcategory`.

Using the multiplicity-free biproduct decomposition of `adjointObj C` and the bijection
`simpleClassesFullSubcategoryEquiv P : SimpleClasses D ≃ { S : SimpleClasses C // P S.repr }`,
this module constructs:

1. **Direct-summand projection `adjointObjProj P` (`q₁`) and inclusion `adjointObjIncl P` (`s₁`)**:
   explicit biproduct projection `adjointObj C ⟶ P.ι.obj (adjointObj D)` and right-inverse
   section `P.ι.obj (adjointObj D) ⟶ adjointObj C` preserving both `unitSummandHom` and
   `irredCharComponent`.
2. **Restriction of class functions `cfResHom` ($\pi_f$) and projection of central elements
   `ceProjHom` ($\pi_e$)**: an injective `k`-algebra homomorphism
   `ClassFunctions k D →ₐ[k] ClassFunctions k C` sending `irredChar k T` to
   `irredChar k (simpleClassesFullSubcategoryEquiv P T).1`, and a surjective `k`-algebra
   homomorphism `CentralElements k C →ₐ[k] CentralElements k D` projecting `centralIdempotent k S`
   to `centralIdempotent k T` when `P S.repr` holds and `0` otherwise, adjoint with respect to the
   canonical pairings (`canonicalPairing_cfResHom_ceProjHom`, Lemma 3.3).
3. **Relative character classes and conjugacy-class projection**: the surjective map
   `relClassMap : ConjClassIndex k C → ConjClassIndex k D` induced by restricting $\mu_j$ along
   `cfResHom`, Proposition 3.2 (`cfResHom_primClassIdem`), Theorem 3.4 (`ceProjHom_conjClassSum`),
   Lemma 3.5 (`ceProjHom_idempotentIntegral`, `ceProjHom_scaledIntegral`,
   `cfResHom_augmentationChar`), and the subcategory support `subcatSupport` (`J_D`) with its
   idempotent decomposition `cfResHom_normalizedCointegral`.

## Main declarations

* `CategoryTheory.adjointObjProj`, `CategoryTheory.adjointObjIncl`,
  `CategoryTheory.adjointObjIncl_comp_proj`.
* `CategoryTheory.cfResHom`, `CategoryTheory.cfResHom_injective`,
  `CategoryTheory.cfResHom_irredChar`, `CategoryTheory.cfResHom_augmentationChar`.
* `CategoryTheory.ceProjHom`, `CategoryTheory.ceProjHom_surjective`,
  `CategoryTheory.ceProjHom_centralIdempotent`, `CategoryTheory.ceProjHom_idempotentIntegral`,
  `CategoryTheory.ceProjHom_scaledIntegral`.
* `CategoryTheory.canonicalPairing_cfResHom_ceProjHom`.
* `CategoryTheory.relClassMap`, `CategoryTheory.relClassMap_surjective`,
  `CategoryTheory.cfResHom_primClassIdem`, `CategoryTheory.ceProjHom_conjClassSum`,
  `CategoryTheory.ceProjHom_invLeftDim_smul_conjClassSum`.
* `CategoryTheory.subcatSupport`, `CategoryTheory.cfResHom_normalizedCointegral`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.ExactPairing TauCeti

namespace CategoryTheory

universe w w' v u

section SummandProjection

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [Fintype (SimpleClasses C)]
  (P : ObjectProperty C) [IsFusionSubcategory P]

attribute [local instance] Abelian.hasFiniteBiproducts fullSubcategoryRigidCategory

private def summandTransferIso (T : SimpleClasses P.FullSubcategory) :
    Center.inductionSummand (𝟙_ C) (simpleClassesFullSubcategoryEquiv P T).1 ≅
      P.ι.obj (Center.inductionSummand (𝟙_ P.FullSubcategory) T) :=
  let φ := simpleClassesFullSubcategoryEquivReprIso P T
  let φdual : ((simpleClassesFullSubcategoryEquiv P T).1.reprᘁ) ≅ T.repr.objᘁ :=
    { hom := (φ.inv)ᘁ
      inv := (φ.hom)ᘁ
      hom_inv_id := by rw [← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id]
      inv_hom_id := by rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id] }
  tensorIso φ (tensorIso (Iso.refl (𝟙_ C)) φdual)

private def fullSubcatAdjointBiproductIso :
    P.ι.obj (adjointObj P.FullSubcategory) ≅
      ⨁ fun T : SimpleClasses P.FullSubcategory ↦
        P.ι.obj (Center.inductionSummand (𝟙_ P.FullSubcategory) T) :=
  P.ι.mapBiproduct (Center.inductionSummand (𝟙_ P.FullSubcategory))

omit [IsFiniteSemisimpleCategory C] in
private lemma ι_comp_fullSubcatAdjointBiproductIso_inv (T : SimpleClasses P.FullSubcategory) :
    biproduct.ι (fun T' : SimpleClasses P.FullSubcategory ↦
        P.ι.obj (Center.inductionSummand (𝟙_ P.FullSubcategory) T')) T ≫
      (fullSubcatAdjointBiproductIso P).inv =
    P.ι.map (biproduct.ι (Center.inductionSummand (𝟙_ P.FullSubcategory)) T) := by
  rw [fullSubcatAdjointBiproductIso, Functor.mapBiproduct_inv, biproduct.ι_desc]

/-- Direct-summand projection `q₁ : adjointObj C ⟶ P.ι.obj (adjointObj P.FullSubcategory)`
retaining only the simple summands of `C` belonging to `P`. -/
def adjointObjProj : adjointObj C ⟶ P.ι.obj (adjointObj P.FullSubcategory) :=
  (∑ T : SimpleClasses P.FullSubcategory,
    biproduct.π (Center.inductionSummand (𝟙_ C)) (simpleClassesFullSubcategoryEquiv P T).1 ≫
      (summandTransferIso P T).hom ≫
      biproduct.ι (fun T' : SimpleClasses P.FullSubcategory ↦
        P.ι.obj (Center.inductionSummand (𝟙_ P.FullSubcategory) T')) T) ≫
    (fullSubcatAdjointBiproductIso P).inv

/-- Direct-summand inclusion `s₁ : P.ι.obj (adjointObj P.FullSubcategory) ⟶ adjointObj C`
providing a right inverse to `adjointObjProj P`. -/
def adjointObjIncl : P.ι.obj (adjointObj P.FullSubcategory) ⟶ adjointObj C :=
  (fullSubcatAdjointBiproductIso P).hom ≫
    ∑ T : SimpleClasses P.FullSubcategory,
      biproduct.π (fun T' : SimpleClasses P.FullSubcategory ↦
        P.ι.obj (Center.inductionSummand (𝟙_ P.FullSubcategory) T')) T ≫
        (summandTransferIso P T).inv ≫
        biproduct.ι (Center.inductionSummand (𝟙_ C)) (simpleClassesFullSubcategoryEquiv P T).1

omit [IsFiniteSemisimpleCategory C] in
/-- `adjointObjIncl P` is a right inverse to `adjointObjProj P`: `s₁ ≫ q₁ = 𝟙 _`. -/
theorem adjointObjIncl_comp_proj :
    adjointObjIncl P ≫ adjointObjProj P = 𝟙 (P.ι.obj (adjointObj P.FullSubcategory)) := by
  classical
  dsimp only [adjointObjIncl, adjointObjProj]
  rw [Category.assoc]
  have hmid :
      (∑ T : SimpleClasses P.FullSubcategory,
        biproduct.π (fun T' : SimpleClasses P.FullSubcategory ↦
            P.ι.obj (Center.inductionSummand (𝟙_ P.FullSubcategory) T')) T ≫
          (summandTransferIso P T).inv ≫
          biproduct.ι (Center.inductionSummand (𝟙_ C))
            (simpleClassesFullSubcategoryEquiv P T).1) ≫
      (∑ T₁ : SimpleClasses P.FullSubcategory,
        biproduct.π (Center.inductionSummand (𝟙_ C))
            (simpleClassesFullSubcategoryEquiv P T₁).1 ≫
          (summandTransferIso P T₁).hom ≫
          biproduct.ι (fun T' : SimpleClasses P.FullSubcategory ↦
            P.ι.obj (Center.inductionSummand (𝟙_ P.FullSubcategory) T')) T₁) =
      𝟙 _ := by
    rw [Preadditive.sum_comp]
    have hterm (T : SimpleClasses P.FullSubcategory) :
        (biproduct.π (fun T' : SimpleClasses P.FullSubcategory ↦
              P.ι.obj (Center.inductionSummand (𝟙_ P.FullSubcategory) T')) T ≫
            (summandTransferIso P T).inv ≫
            biproduct.ι (Center.inductionSummand (𝟙_ C))
              (simpleClassesFullSubcategoryEquiv P T).1) ≫
          (∑ T₁ : SimpleClasses P.FullSubcategory,
            biproduct.π (Center.inductionSummand (𝟙_ C))
                (simpleClassesFullSubcategoryEquiv P T₁).1 ≫
              (summandTransferIso P T₁).hom ≫
              biproduct.ι (fun T' : SimpleClasses P.FullSubcategory ↦
                P.ι.obj (Center.inductionSummand (𝟙_ P.FullSubcategory) T')) T₁) =
        biproduct.π (fun T' : SimpleClasses P.FullSubcategory ↦
            P.ι.obj (Center.inductionSummand (𝟙_ P.FullSubcategory) T')) T ≫
          biproduct.ι (fun T' : SimpleClasses P.FullSubcategory ↦
            P.ι.obj (Center.inductionSummand (𝟙_ P.FullSubcategory) T')) T := by
      rw [Preadditive.comp_sum, Finset.sum_eq_single T]
      · simp only [Category.assoc, biproduct.ι_π_self_assoc, Iso.inv_hom_id_assoc]
      · intro T₁ _ hT₁
        have hne : (simpleClassesFullSubcategoryEquiv P T).1 ≠
            (simpleClassesFullSubcategoryEquiv P T₁).1 :=
          fun h ↦ hT₁ ((simpleClassesFullSubcategoryEquiv P).injective (Subtype.ext h)).symm
        simp only [Category.assoc, biproduct.ι_π_ne_assoc _ hne, zero_comp, comp_zero]
      · intro hT; exact absurd (Finset.mem_univ T) hT
    rw [Finset.sum_congr rfl fun T _ ↦ hterm T, biproduct.total]
  rw [← Category.assoc _ _ (fullSubcatAdjointBiproductIso P).inv, hmid, Category.id_comp,
    Iso.hom_inv_id]

omit [Fintype (SimpleClasses C)] [IsFiniteSemisimpleCategory C] in
private theorem summandTransferIso_hom_unit (T : SimpleClasses P.FullSubcategory) :
    let S := (simpleClassesFullSubcategoryEquiv P T).1
    (η_ S.repr S.reprᘁ ≫ S.repr ◁ (λ_ S.reprᘁ).inv) ≫ (summandTransferIso P T).hom =
      η_ T.repr.obj T.repr.objᘁ ≫ T.repr.obj ◁ (λ_ T.repr.objᘁ).inv := by
  let S := (simpleClassesFullSubcategoryEquiv P T).1
  let φ := simpleClassesFullSubcategoryEquivReprIso P T
  dsimp only [summandTransferIso, S]
  have hcoev : η_ S.repr S.reprᘁ ≫ (φ.hom ⊗ₘ (φ.inv)ᘁ) = η_ T.repr.obj T.repr.objᘁ := by
    rw [tensorHom_def, ← whisker_exchange, ← Category.assoc,
      coevaluation_comp_rightAdjointMate, Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id,
      id_whiskerRight, Category.comp_id]
  have hnat : S.repr ◁ (λ_ S.reprᘁ).inv ≫
        (φ.hom ⊗ₘ (𝟙 (𝟙_ C) ⊗ₘ (φ.inv)ᘁ)) =
      (φ.hom ⊗ₘ (φ.inv)ᘁ) ≫ T.repr.obj ◁ (λ_ T.repr.objᘁ).inv := by
    rw [id_tensorHom, tensorHom_def, ← Category.assoc, whisker_exchange, Category.assoc,
      ← whiskerLeft_comp, ← leftUnitor_inv_naturality, whiskerLeft_comp,
      ← Category.assoc, ← tensorHom_def]
  calc (η_ S.repr S.reprᘁ ≫ S.repr ◁ (λ_ S.reprᘁ).inv) ≫
        (φ.hom ⊗ₘ (Iso.refl (𝟙_ C)).hom ⊗ₘ (φ.inv)ᘁ)
      = η_ S.repr S.reprᘁ ≫ (S.repr ◁ (λ_ S.reprᘁ).inv ≫
          (φ.hom ⊗ₘ (𝟙 (𝟙_ C) ⊗ₘ (φ.inv)ᘁ))) := by
        simp only [Iso.refl_hom, Category.assoc]
    _ = (η_ S.repr S.reprᘁ ≫ (φ.hom ⊗ₘ (φ.inv)ᘁ)) ≫ T.repr.obj ◁ (λ_ T.repr.objᘁ).inv := by
        rw [hnat, Category.assoc]
    _ = η_ T.repr.obj T.repr.objᘁ ≫ T.repr.obj ◁ (λ_ T.repr.objᘁ).inv := by rw [hcoev]

omit [Fintype (SimpleClasses C)] [IsFiniteSemisimpleCategory C] in
private theorem summandTransferIso_hom_irredChar [PivotalCategory C]
    (T : SimpleClasses P.FullSubcategory) :
    let S := (simpleClassesFullSubcategoryEquiv P T).1
    (summandTransferIso P T).hom ≫
        T.repr.obj ◁ (λ_ T.repr.objᘁ).hom ≫
        @ExactPairing.evaluation C _ _ T.repr.objᘁ T.repr.obj (pivotalExactPairing T.repr.obj) =
      S.repr ◁ (λ_ S.reprᘁ).hom ≫
        @ExactPairing.evaluation C _ _ S.reprᘁ S.repr (pivotalExactPairing S.repr) := by
  let S := (simpleClassesFullSubcategoryEquiv P T).1
  let φ := simpleClassesFullSubcategoryEquivReprIso P T
  dsimp only [summandTransferIso, S]
  have heval : (φ.hom ⊗ₘ (φ.inv)ᘁ) ≫
        @ExactPairing.evaluation C _ _ T.repr.objᘁ T.repr.obj (pivotalExactPairing T.repr.obj) =
      @ExactPairing.evaluation C _ _ S.reprᘁ S.repr (pivotalExactPairing S.repr) := by
    rw [pivotalExactPairing_evaluation, pivotalExactPairing_evaluation, tensorHom_def,
      Category.assoc]
    have hdinat := whiskerLeft_rightAdjointMate_comp_pivotalIsoApp_hom_whiskerRight φ.inv
    have hcomp := congrArg (φ.hom ▷ S.reprᘁ ≫ ·) hdinat
    rw [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp] at hcomp
    exact hcomp
  have hnat : (φ.hom ⊗ₘ (𝟙 (𝟙_ C) ⊗ₘ (φ.inv)ᘁ)) ≫ T.repr.obj ◁ (λ_ T.repr.objᘁ).hom =
      S.repr ◁ (λ_ S.reprᘁ).hom ≫ (φ.hom ⊗ₘ (φ.inv)ᘁ) := by
    rw [id_tensorHom, tensorHom_def, tensorHom_def, Category.assoc, ← whiskerLeft_comp,
      leftUnitor_naturality, whiskerLeft_comp, ← whisker_exchange_assoc]
  calc (φ.hom ⊗ₘ (Iso.refl (𝟙_ C)).hom ⊗ₘ (φ.inv)ᘁ) ≫ T.repr.obj ◁ (λ_ T.repr.objᘁ).hom ≫
        @ExactPairing.evaluation C _ _ T.repr.objᘁ T.repr.obj (pivotalExactPairing T.repr.obj)
      = ((φ.hom ⊗ₘ (𝟙 (𝟙_ C) ⊗ₘ (φ.inv)ᘁ)) ≫ T.repr.obj ◁ (λ_ T.repr.objᘁ).hom) ≫
          @ExactPairing.evaluation C _ _ T.repr.objᘁ T.repr.obj
            (pivotalExactPairing T.repr.obj) := by
        simp only [Iso.refl_hom, Category.assoc]
    _ = S.repr ◁ (λ_ S.reprᘁ).hom ≫ (φ.hom ⊗ₘ (φ.inv)ᘁ) ≫
          @ExactPairing.evaluation C _ _ T.repr.objᘁ T.repr.obj
            (pivotalExactPairing T.repr.obj) := by
        rw [hnat, Category.assoc]
    _ = _ := by rw [heval]

end SummandProjection

section RestrictionAndProjectionMaps

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [Fintype (SimpleClasses C)] [Simple (𝟙_ C)]
variable (P : ObjectProperty C) [IsFusionSubcategory P]

attribute [local instance] Abelian.hasFiniteBiproducts fullSubcategoryRigidCategory
  fullSubcategoryPivotalCategory

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)] in
private theorem proj_comp_map_hom_iota_eq (f : ClassFunctions k P.FullSubcategory) :
    adjointObjProj P ≫ P.ι.map f.hom =
      ∑ T : SimpleClasses P.FullSubcategory,
        biproduct.π (Center.inductionSummand (𝟙_ C)) (simpleClassesFullSubcategoryEquiv P T).1 ≫
          (summandTransferIso P T).hom ≫
          P.ι.map (biproduct.ι (Center.inductionSummand (𝟙_ P.FullSubcategory)) T ≫ f.hom) := by
  classical
  dsimp only [adjointObjProj]
  rw [Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  simp only [Category.assoc]
  congr 2
  rw [← Category.assoc, ι_comp_fullSubcatAdjointBiproductIso_inv P T, P.ι.map_comp]

/-- Linear restriction map `π_f : ClassFunctions k P.FullSubcategory →ₗ[k] ClassFunctions k C`
given by precomposition with `adjointObjProj P`. -/
def cfResLinear : ClassFunctions k P.FullSubcategory →ₗ[k] ClassFunctions k C where
  toFun f := ⟨adjointObjProj P ≫ P.ι.map f.hom⟩
  map_add' f g := by
    ext1
    change adjointObjProj P ≫ P.ι.map (f + g).hom =
      adjointObjProj P ≫ P.ι.map f.hom + adjointObjProj P ≫ P.ι.map g.hom
    rw [ClassFunctions.add_hom, P.ι.map_add, Preadditive.comp_add]
  map_smul' r f := by
    ext1
    change adjointObjProj P ≫ P.ι.map (r • f).hom =
      (RingHom.id k r) • (adjointObjProj P ≫ P.ι.map f.hom)
    rw [ClassFunctions.smul_hom, P.ι.map_smul, Linear.comp_smul, RingHom.id_apply]

/-- Linear projection map `π_e : CentralElements k C →ₗ[k] CentralElements k P.FullSubcategory`
given by postcomposition with `adjointObjProj P`. -/
def ceProjLinear : CentralElements k C →ₗ[k] CentralElements k P.FullSubcategory where
  toFun a := ⟨P.ι.preimage (a.hom ≫ adjointObjProj P)⟩
  map_add' a b := by
    ext1; apply P.ι.map_injective
    have lhs : P.ι.map (P.ι.preimage (X := 𝟙_ P.FullSubcategory)
        (Y := adjointObj P.FullSubcategory) ((a + b).hom ≫ adjointObjProj P)) =
        (a + b).hom ≫ adjointObjProj P := P.ι.map_preimage _
    have rhs : P.ι.map (P.ι.preimage (X := 𝟙_ P.FullSubcategory)
        (Y := adjointObj P.FullSubcategory) (a.hom ≫ adjointObjProj P) +
        P.ι.preimage (X := 𝟙_ P.FullSubcategory)
        (Y := adjointObj P.FullSubcategory) (b.hom ≫ adjointObjProj P)) =
        a.hom ≫ adjointObjProj P + b.hom ≫ adjointObjProj P := by
      rw [P.ι.map_add, P.ι.map_preimage, P.ι.map_preimage]
    change P.ι.map (P.ι.preimage (X := 𝟙_ P.FullSubcategory)
        (Y := adjointObj P.FullSubcategory) ((a + b).hom ≫ adjointObjProj P)) =
      P.ι.map (P.ι.preimage (X := 𝟙_ P.FullSubcategory)
        (Y := adjointObj P.FullSubcategory) (a.hom ≫ adjointObjProj P) +
        P.ι.preimage (X := 𝟙_ P.FullSubcategory)
        (Y := adjointObj P.FullSubcategory) (b.hom ≫ adjointObjProj P))
    rw [lhs, rhs, CentralElements.add_hom, Preadditive.add_comp]
  map_smul' r a := by
    ext1; apply P.ι.map_injective
    have lhs : P.ι.map (P.ι.preimage (X := 𝟙_ P.FullSubcategory)
        (Y := adjointObj P.FullSubcategory) ((r • a).hom ≫ adjointObjProj P)) =
        (r • a).hom ≫ adjointObjProj P := P.ι.map_preimage _
    have rhs : P.ι.map ((RingHom.id k r) • P.ι.preimage (X := 𝟙_ P.FullSubcategory)
        (Y := adjointObj P.FullSubcategory) (a.hom ≫ adjointObjProj P)) =
        (RingHom.id k r) • (a.hom ≫ adjointObjProj P) := by
      rw [P.ι.map_smul, P.ι.map_preimage]
    change P.ι.map (P.ι.preimage (X := 𝟙_ P.FullSubcategory)
        (Y := adjointObj P.FullSubcategory) ((r • a).hom ≫ adjointObjProj P)) =
      P.ι.map ((RingHom.id k r) • P.ι.preimage (X := 𝟙_ P.FullSubcategory)
        (Y := adjointObj P.FullSubcategory) (a.hom ≫ adjointObjProj P))
    rw [lhs, rhs, CentralElements.smul_hom, Linear.smul_comp, RingHom.id_apply]

/-- Action of `cfResLinear` on irreducible characters: `π_f(χ_T) = χ_{e T}`. -/
theorem cfResLinear_irredChar (T : SimpleClasses P.FullSubcategory) :
    cfResLinear k P (irredChar k T) = irredChar k (simpleClassesFullSubcategoryEquiv P T).1 := by
  classical
  ext1
  change adjointObjProj P ≫ P.ι.map (irredChar k T).hom = _
  rw [proj_comp_map_hom_iota_eq]
  have hterm_self :
      P.ι.map (biproduct.ι (Center.inductionSummand (𝟙_ P.FullSubcategory)) T ≫
          (irredChar k T).hom) =
        T.repr.obj ◁ (λ_ T.repr.objᘁ).hom ≫
          @ExactPairing.evaluation C _ _ T.repr.objᘁ T.repr.obj
            (pivotalExactPairing T.repr.obj) := by
    rw [irredChar_hom, biproduct.ι_π_self_assoc, P.ι.map_comp, ObjectProperty.ι_map]
    congr 1
    rw [pivotalExactPairing_evaluation, pivotalExactPairing_evaluation, P.ι.map_comp,
      ObjectProperty.ι_map, ObjectProperty.ι_map]
    refine congrArg₂ (· ≫ ·) ?_ ?_
    · change ((pivotalIsoApp T.repr).hom).hom ▷ T.repr.objᘁ =
        (pivotalIsoApp T.repr.obj).hom ▷ T.repr.objᘁ
      congr 1; rw [← pivotalIso_hom_app]; rfl
    · exact ObjectProperty.exactPairingFullSubcategory_evaluation_hom T.reprᘁ
        ⟨T.reprᘁ.objᘁ, IsFusionSubcategory.rightDual T.reprᘁ.property⟩
  have hterm_ne {T' : SimpleClasses P.FullSubcategory} (hT' : T' ≠ T) :
      P.ι.map (biproduct.ι (Center.inductionSummand (𝟙_ P.FullSubcategory)) T' ≫
          (irredChar k T).hom) = 0 := by
    rw [irredChar_hom, biproduct.ι_π_ne_assoc _ hT', zero_comp, P.ι.map_zero]
  have hsum :
      ∑ T' : SimpleClasses P.FullSubcategory,
        biproduct.π (Center.inductionSummand (𝟙_ C)) (simpleClassesFullSubcategoryEquiv P T').1 ≫
          (summandTransferIso P T').hom ≫
          P.ι.map (biproduct.ι (Center.inductionSummand (𝟙_ P.FullSubcategory)) T' ≫
            (irredChar k T).hom) =
      biproduct.π (Center.inductionSummand (𝟙_ C)) (simpleClassesFullSubcategoryEquiv P T).1 ≫
        (summandTransferIso P T).hom ≫
        (T.repr.obj ◁ (λ_ T.repr.objᘁ).hom ≫
          @ExactPairing.evaluation C _ _ T.repr.objᘁ T.repr.obj
            (pivotalExactPairing T.repr.obj)) := by
    rw [Finset.sum_eq_single T]
    · rw [hterm_self]
    · intro T' _ hT'; rw [hterm_ne hT', comp_zero, comp_zero]
    · intro hT; exact absurd (Finset.mem_univ T) hT
  rw [hsum, summandTransferIso_hom_irredChar P T, irredChar_hom]

omit [PivotalCategory C] in
/-- Action of `ceProjLinear` on primitive central idempotents: `π_e(E_S) = E_T` when
`S = e T`, and `0` when `¬ P S.repr`. -/
theorem ceProjLinear_centralIdempotent (S : SimpleClasses C) [Decidable (P S.repr)] :
    ceProjLinear k P (centralIdempotent k S) =
      if h : P S.repr then
        centralIdempotent k ((simpleClassesFullSubcategoryEquiv P).symm ⟨S, h⟩)
      else 0 := by
  classical
  ext1; apply P.ι.map_injective
  change P.ι.map (P.ι.preimage (X := 𝟙_ P.FullSubcategory)
    (Y := adjointObj P.FullSubcategory) ((centralIdempotent k S).hom ≫ adjointObjProj P)) = _
  rw [P.ι.map_preimage, centralIdempotent_hom, Center.inductionUnitComponent_tensorUnit]
  dsimp only [adjointObjProj]
  have hcomp :
      ((η_ S.repr S.reprᘁ ≫ S.repr ◁ (λ_ S.reprᘁ).inv) ≫
          biproduct.ι (Center.inductionSummand (𝟙_ C)) S) ≫
        ((∑ T : SimpleClasses P.FullSubcategory,
          biproduct.π (Center.inductionSummand (𝟙_ C)) (simpleClassesFullSubcategoryEquiv P T).1 ≫
            (summandTransferIso P T).hom ≫
            biproduct.ι (fun T' : SimpleClasses P.FullSubcategory ↦
              P.ι.obj (Center.inductionSummand (𝟙_ P.FullSubcategory) T')) T) ≫
        (fullSubcatAdjointBiproductIso P).inv) =
      if h : P S.repr then
        P.ι.map (centralIdempotent k ((simpleClassesFullSubcategoryEquiv P).symm ⟨S, h⟩)).hom
      else 0 := by
    rw [← Category.assoc, Preadditive.comp_sum, Preadditive.sum_comp]
    by_cases hP : P S.repr
    · simp only [hP, ↓reduceDIte]
      let T₀ := (simpleClassesFullSubcategoryEquiv P).symm ⟨S, hP⟩
      have hT₀ : (simpleClassesFullSubcategoryEquiv P T₀).1 = S :=
        congrArg Subtype.val ((simpleClassesFullSubcategoryEquiv P).apply_symm_apply ⟨S, hP⟩)
      have hev : P.ι.map (centralIdempotent k T₀).hom =
          η_ T₀.repr.obj T₀.repr.objᘁ ≫ T₀.repr.obj ◁ (λ_ T₀.repr.objᘁ).inv ≫
            biproduct.ι (fun T' : SimpleClasses P.FullSubcategory ↦
              P.ι.obj (Center.inductionSummand (𝟙_ P.FullSubcategory) T')) T₀ ≫
            (fullSubcatAdjointBiproductIso P).inv := by
        rw [centralIdempotent_hom, Center.inductionUnitComponent_tensorUnit]
        calc P.ι.map ((η_ T₀.repr T₀.reprᘁ ≫ T₀.repr ◁ (λ_ T₀.reprᘁ).inv) ≫
                biproduct.ι (Center.inductionSummand (𝟙_ P.FullSubcategory)) T₀)
            = P.ι.map (η_ T₀.repr T₀.reprᘁ ≫ T₀.repr ◁ (λ_ T₀.reprᘁ).inv) ≫
                P.ι.map (biproduct.ι (Center.inductionSummand (𝟙_ P.FullSubcategory)) T₀) :=
              P.ι.map_comp _ _
          _ = (P.ι.map (η_ T₀.repr T₀.reprᘁ) ≫ P.ι.map (T₀.repr ◁ (λ_ T₀.reprᘁ).inv)) ≫
                (biproduct.ι (fun T' : SimpleClasses P.FullSubcategory ↦
                  P.ι.obj (Center.inductionSummand (𝟙_ P.FullSubcategory) T')) T₀ ≫
                  (fullSubcatAdjointBiproductIso P).inv) := by
              rw [P.ι.map_comp _ _, ι_comp_fullSubcatAdjointBiproductIso_inv P T₀]
          _ = _ := by
              rw [ObjectProperty.ι_map, ObjectProperty.ι_map,
                ObjectProperty.exactPairingFullSubcategory_coevaluation_hom]
              simp only [Category.assoc]
              rfl
      have hterm_T₀ (S' : SimpleClasses C)
          (hS' : S' = (simpleClassesFullSubcategoryEquiv P T₀).1) :
          (((η_ S'.repr S'.reprᘁ ≫ S'.repr ◁ (λ_ S'.reprᘁ).inv) ≫
              biproduct.ι (Center.inductionSummand (𝟙_ C)) S') ≫
            biproduct.π (Center.inductionSummand (𝟙_ C))
                (simpleClassesFullSubcategoryEquiv P T₀).1 ≫
              (summandTransferIso P T₀).hom ≫
              biproduct.ι (fun T' : SimpleClasses P.FullSubcategory ↦
                P.ι.obj (Center.inductionSummand (𝟙_ P.FullSubcategory) T')) T₀) ≫
            (fullSubcatAdjointBiproductIso P).inv =
          P.ι.map (centralIdempotent k T₀).hom := by
        subst hS'
        simp only [Category.assoc]
        rw [biproduct.ι_π_self_assoc, ← Category.assoc (η_ _ _),
          ← Category.assoc _ (summandTransferIso P T₀).hom _,
          summandTransferIso_hom_unit P T₀, Category.assoc, hev]
      rw [Finset.sum_eq_single T₀]
      · exact hterm_T₀ S hT₀.symm
      · intro T' _ hT'
        have hne : S ≠ (simpleClassesFullSubcategoryEquiv P T').1 := fun h ↦
          hT' ((simpleClassesFullSubcategoryEquiv P).symm_apply_eq.mpr (Subtype.ext h)).symm
        simp only [Category.assoc, biproduct.ι_π_ne_assoc _ hne, zero_comp, comp_zero]
      · intro hT'; exact absurd (Finset.mem_univ T₀) hT'
    · simp only [hP, ↓reduceDIte]
      refine Finset.sum_eq_zero fun T' _ ↦ ?_
      have hne : S ≠ (simpleClassesFullSubcategoryEquiv P T').1 := fun h ↦
        hP (h ▸ (simpleClassesFullSubcategoryEquiv P T').2)
      simp only [Category.assoc, biproduct.ι_π_ne_assoc _ hne, zero_comp, comp_zero]
  by_cases hP : P S.repr
  · simp only [hP, ↓reduceDIte] at hcomp ⊢; exact hcomp
  · simp only [hP, ↓reduceDIte, CentralElements.zero_hom, P.ι.map_zero] at hcomp ⊢; exact hcomp

omit [PivotalCategory C] in
/-- **Lemma 3.3**: compatibility of canonical pairings under `cfResLinear` and `ceProjLinear`,
`⟨π_f(f), a⟩_C = ⟨f, π_e(a)⟩_D`. -/
theorem canonicalPairing_cfResLinear_ceProjLinear
    (f : ClassFunctions k P.FullSubcategory) (a : CentralElements k C) :
    canonicalPairing k C (cfResLinear k P f) a =
      canonicalPairing k P.FullSubcategory f (ceProjLinear k P a) := by
  rw [canonicalPairing_apply, canonicalPairing_apply]
  refine (endAlgEquivOfSimple_apply_eq_iff _ _).2 ?_
  have hD := endAlgEquivOfSimple_smul_id (k := k) (End.of ((ceProjLinear k P a).hom ≫ f.hom))
  have hmap := congrArg P.ι.map hD
  rw [P.ι.map_smul, P.ι.map_id] at hmap
  change _ = P.ι.map ((ceProjLinear k P a).hom ≫ f.hom) at hmap
  rw [P.ι.map_comp, ceProjLinear, LinearMap.coe_mk, AddHom.coe_mk, P.ι.map_preimage,
    Category.assoc] at hmap
  exact hmap.symm

private lemma cfResLinear_map_one :
    cfResLinear k P (1 : ClassFunctions k P.FullSubcategory) = 1 := by
  rw [← irredChar_unit k (C := P.FullSubcategory), cfResLinear_irredChar,
    simpleClassesFullSubcategoryEquiv_classOf]
  exact irredChar_unit k (C := C)

private lemma cfResLinear_map_mul (f g : ClassFunctions k P.FullSubcategory) :
    cfResLinear k P (f * g) = cfResLinear k P f * cfResLinear k P g := by
  let e := simpleClassesFullSubcategoryEquiv P
  rw [← (irredCharBasis k P.FullSubcategory).sum_equivFun f,
    ← (irredCharBasis k P.FullSubcategory).sum_equivFun g]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm,
    map_smul, irredCharBasis_apply]
  refine Finset.sum_congr rfl fun T₂ _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun T₁ _ ↦ ?_
  congr 1
  rw [cfResLinear_irredChar, cfResLinear_irredChar, irredChar_mul, irredChar_mul, map_sum]
  classical
  have hzero : ∀ U : SimpleClasses C, ¬ P U.repr →
      fusionCoeff k (e T₁).1 (e T₂).1 U = 0 := fun U hPU ↦ by
    rw [fusionCoeff_eq_finrank_hom]
    by_contra hpos
    obtain ⟨h, hh⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero hpos)
    have hten : P ((e T₁).1.repr ⊗ (e T₂).1.repr) := P.prop_tensor (e T₁).2 (e T₂).2
    have _ : Mono h := mono_of_ne_zero_from_simple hh
    exact hPU (P.prop_of_mono h hten)
  have hfc (T₃ : SimpleClasses P.FullSubcategory) :
      fusionCoeff k T₁ T₂ T₃ = fusionCoeff k (e T₁).1 (e T₂).1 (e T₃).1 := by
    let i₁ := simpleClassesFullSubcategoryEquivReprIso P T₁
    let i₂ := simpleClassesFullSubcategoryEquivReprIso P T₂
    let i₃ := simpleClassesFullSubcategoryEquivReprIso P T₃
    have he : (P.ι.obj T₃.repr ⟶ P.ι.obj (T₁.repr ⊗ T₂.repr)) ≃ₗ[k]
        ((e T₃).1.repr ⟶ (e T₁).1.repr ⊗ (e T₂).1.repr) :=
      Linear.homCongr k i₃.symm (tensorIso i₁.symm i₂.symm)
    have hPι : (T₃.repr ⟶ T₁.repr ⊗ T₂.repr) ≃ₗ[k]
        (P.ι.obj T₃.repr ⟶ P.ι.obj (T₁.repr ⊗ T₂.repr)) :=
      { toFun := P.ι.map, invFun := P.ι.preimage
        left_inv := P.ι.preimage_map, right_inv := P.ι.map_preimage
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    rw [fusionCoeff_eq_finrank_hom, fusionCoeff_eq_finrank_hom, (hPι.trans he).finrank_eq]
  simp_rw [map_smul, cfResLinear_irredChar, hfc]
  have hfilter : ∑ S ∈ Finset.univ.filter (fun S : SimpleClasses C ↦ P S.repr),
      (fusionCoeff k (e T₁).1 (e T₂).1 S : k) • irredChar k S =
      ∑ S : SimpleClasses C, (fusionCoeff k (e T₁).1 (e T₂).1 S : k) • irredChar k S :=
    Finset.sum_subset (Finset.filter_subset _ _) fun U _ hU ↦ by
      have hPU : ¬ P U.repr := by simpa using hU
      rw [hzero U hPU, Nat.cast_zero, zero_smul]
  have hsub : ∑ U : { S : SimpleClasses C // P S.repr },
      (fusionCoeff k (e T₁).1 (e T₂).1 U.1 : k) • irredChar k U.1 =
      ∑ S ∈ Finset.univ.filter (fun S : SimpleClasses C ↦ P S.repr),
        (fusionCoeff k (e T₁).1 (e T₂).1 S : k) • irredChar k S :=
    (Finset.sum_subtype (Finset.univ.filter (fun S : SimpleClasses C ↦ P S.repr))
      (p := fun S ↦ P S.repr) (fun _ ↦ by simp)
      (fun S ↦ (fusionCoeff k (e T₁).1 (e T₂).1 S : k) • irredChar k S)).symm
  rw [← hfilter, ← hsub]
  exact Fintype.sum_equiv e
    (fun T₃ ↦ (fusionCoeff k (e T₁).1 (e T₂).1 (e T₃).1 : k) • irredChar k (e T₃).1)
    (fun U ↦ (fusionCoeff k (e T₁).1 (e T₂).1 U.1 : k) • irredChar k U.1)
    fun _ ↦ rfl

/-- `cfResLinear` upgraded to a `k`-algebra homomorphism
`π_f : ClassFunctions k P.FullSubcategory →ₐ[k] ClassFunctions k C`. -/
def cfResHom : ClassFunctions k P.FullSubcategory →ₐ[k] ClassFunctions k C :=
  AlgHom.ofLinearMap (cfResLinear k P) (cfResLinear_map_one k P) (cfResLinear_map_mul k P)

theorem cfResHom_toLinearMap : (cfResHom k P).toLinearMap = cfResLinear k P :=
  AlgHom.toLinearMap_ofLinearMap (cfResLinear k P) _ _

theorem cfResHom_apply (f : ClassFunctions k P.FullSubcategory) :
    cfResHom k P f = cfResLinear k P f :=
  AlgHom.ofLinearMap_apply (cfResLinear k P) _ _ f

/-- `cfResHom k P` sends `irredChar k T` to
`irredChar k (simpleClassesFullSubcategoryEquiv P T).1`. -/
theorem cfResHom_irredChar (T : SimpleClasses P.FullSubcategory) :
    cfResHom k P (irredChar k T) = irredChar k (simpleClassesFullSubcategoryEquiv P T).1 :=
  (cfResHom_apply k P _).trans (cfResLinear_irredChar k P T)

/-- `cfResHom k P` is injective (`π_f` embeds `CF(D)` as a `k`-subalgebra of `CF(C)`). -/
theorem cfResHom_injective : Function.Injective (cfResHom k P) := by
  intro f g hfg
  rw [cfResHom_apply, cfResHom_apply] at hfg
  ext1; apply P.ι.map_injective
  have hcomp := congrArg (fun x : ClassFunctions k C ↦ adjointObjIncl P ≫ x.hom) hfg
  change adjointObjIncl P ≫ adjointObjProj P ≫ P.ι.map f.hom =
    adjointObjIncl P ≫ adjointObjProj P ≫ P.ι.map g.hom at hcomp
  simpa only [← Category.assoc, adjointObjIncl_comp_proj P, Category.id_comp] using hcomp

/-- `cfResHom k P` preserves the augmentation character: `π_f(ε_D) = ε_C`. -/
theorem cfResHom_augmentationChar :
    cfResHom k P (augmentationChar k P.FullSubcategory) = augmentationChar k C := by
  rw [augmentationChar_def, augmentationChar_def, map_one]

omit [PivotalCategory C] in
private lemma ceProjLinear_map_one :
    ceProjLinear k P (1 : CentralElements k C) = 1 := by
  rw [← sum_centralIdempotent k (C := C), map_sum]
  classical
  simp_rw [ceProjLinear_centralIdempotent k P]
  rw [← Finset.sum_subset (Finset.filter_subset (fun S : SimpleClasses C ↦ P S.repr)
      Finset.univ) (fun S _ hS ↦ by
        have hPS : ¬ P S.repr := by simpa using hS
        simp only [hPS, ↓reduceDIte])]
  have hsub : ∑ S : { S : SimpleClasses C // P S.repr },
      centralIdempotent k ((simpleClassesFullSubcategoryEquiv P).symm S) =
      ∑ S ∈ Finset.univ.filter (fun S : SimpleClasses C ↦ P S.repr),
        (if h : P S.repr then
          centralIdempotent k ((simpleClassesFullSubcategoryEquiv P).symm ⟨S, h⟩)
        else 0) := by
    rw [Finset.sum_subtype (Finset.univ.filter (fun S : SimpleClasses C ↦ P S.repr))
      (p := fun S ↦ P S.repr) (fun _ ↦ by simp) (fun S ↦ if h : P S.repr then
        centralIdempotent k ((simpleClassesFullSubcategoryEquiv P).symm ⟨S, h⟩) else 0)]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hPS : P S.1.repr := S.2
    simp only [hPS, ↓reduceDIte]
  rw [← hsub, (Fintype.sum_equiv (simpleClassesFullSubcategoryEquiv P)
    (fun T ↦ centralIdempotent k T)
    (fun U ↦ centralIdempotent k ((simpleClassesFullSubcategoryEquiv P).symm U))
    fun T ↦ by simp only [Equiv.symm_apply_apply]).symm, sum_centralIdempotent k]

omit [PivotalCategory C] in
private lemma ceProjLinear_map_mul (a b : CentralElements k C) :
    ceProjLinear k P (a * b) = ceProjLinear k P a * ceProjLinear k P b := by
  rw [← (centralIdempotentBasis k C).sum_equivFun a,
    ← (centralIdempotentBasis k C).sum_equivFun b]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm,
    map_smul, centralIdempotentBasis_apply]
  refine Finset.sum_congr rfl fun S₂ _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
  congr 1
  classical
  rw [centralIdempotent_mul, ceProjLinear_centralIdempotent, ceProjLinear_centralIdempotent]
  by_cases h12 : S₁ = S₂
  · subst h12; simp only [↓reduceIte, ceProjLinear_centralIdempotent]
    by_cases hP : P S₁.repr
    · simp only [hP, ↓reduceDIte, centralIdempotent_mul, ↓reduceIte]
    · simp only [hP, ↓reduceDIte, mul_zero]
  · simp only [h12, ↓reduceIte, map_zero]
    by_cases h1 : P S₁.repr
    · by_cases h2 : P S₂.repr
      · simp only [h1, h2, ↓reduceDIte]
        have hne : (simpleClassesFullSubcategoryEquiv P).symm ⟨S₁, h1⟩ ≠
            (simpleClassesFullSubcategoryEquiv P).symm ⟨S₂, h2⟩ := fun h ↦ by
          have hval := congrArg (fun x ↦ (simpleClassesFullSubcategoryEquiv P x).1) h
          simp only [Equiv.apply_symm_apply] at hval
          exact h12 hval
        rw [centralIdempotent_mul, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      · simp only [h1, h2, ↓reduceDIte, mul_zero]
    · simp only [h1, ↓reduceDIte, zero_mul]

/-- `ceProjLinear` upgraded to a `k`-algebra homomorphism
`π_e : CentralElements k C →ₐ[k] CentralElements k P.FullSubcategory`. -/
def ceProjHom : CentralElements k C →ₐ[k] CentralElements k P.FullSubcategory :=
  AlgHom.ofLinearMap (ceProjLinear k P) (ceProjLinear_map_one k P) (ceProjLinear_map_mul k P)

omit [PivotalCategory C] in
theorem ceProjHom_toLinearMap : (ceProjHom k P).toLinearMap = ceProjLinear k P :=
  AlgHom.toLinearMap_ofLinearMap (ceProjLinear k P) _ _

omit [PivotalCategory C] in
theorem ceProjHom_apply (a : CentralElements k C) : ceProjHom k P a = ceProjLinear k P a :=
  AlgHom.ofLinearMap_apply (ceProjLinear k P) _ _ a

omit [PivotalCategory C] in
/-- Action of `ceProjHom k P` on primitive central idempotents. -/
theorem ceProjHom_centralIdempotent (S : SimpleClasses C) [Decidable (P S.repr)] :
    ceProjHom k P (centralIdempotent k S) =
      if h : P S.repr then
        centralIdempotent k ((simpleClassesFullSubcategoryEquiv P).symm ⟨S, h⟩)
      else 0 :=
  (ceProjHom_apply k P _).trans (ceProjLinear_centralIdempotent k P S)

omit [PivotalCategory C] in
/-- `ceProjHom k P` is surjective (`π_e : CE(C) → CE(D)` is an epimorphism). -/
theorem ceProjHom_surjective : Function.Surjective (ceProjHom k P) := by
  classical
  intro b
  let e := simpleClassesFullSubcategoryEquiv P
  refine ⟨∑ T : SimpleClasses P.FullSubcategory,
      centralElementChar k T b • centralIdempotent k (e T).1, ?_⟩
  rw [map_sum]
  simp only [map_smul, ceProjHom_centralIdempotent]
  have hterm (T : SimpleClasses P.FullSubcategory) :
      centralElementChar k T b •
          (if h : P (e T).1.repr then
            centralIdempotent k (e.symm ⟨(e T).1, h⟩) else 0) =
        centralElementChar k T b • centralIdempotent k T := by
    have hP : P (e T).1.repr := (e T).2
    simp only [hP, ↓reduceDIte]
    congr 2; exact e.left_inv T
  rw [Finset.sum_congr rfl fun T _ ↦ hterm T]
  exact (eq_sum_centralElementChar_smul k b).symm

/-- **Lemma 3.3**: pairing compatibility `⟨π_f(f), a⟩_C = ⟨f, π_e(a)⟩_D`. -/
theorem canonicalPairing_cfResHom_ceProjHom
    (f : ClassFunctions k P.FullSubcategory) (a : CentralElements k C) :
    canonicalPairing k C (cfResHom k P f) a =
      canonicalPairing k P.FullSubcategory f (ceProjHom k P a) := by
  rw [cfResHom_apply, ceProjHom_apply]
  exact canonicalPairing_cfResLinear_ceProjLinear k P f a

omit [PivotalCategory C] in
/-- **Lemma 3.5 (unscaled integral)**: `π_e(Λ_C) = Λ_D`. -/
theorem ceProjHom_idempotentIntegral :
    ceProjHom k P (idempotentIntegral k C) = idempotentIntegral k P.FullSubcategory := by
  classical
  rw [idempotentIntegral_def, ceProjHom_centralIdempotent]
  have h1 : P (SimpleClasses.classOf (𝟙_ C)).repr :=
    P.prop_of_iso (SimpleClasses.classOfReprIso (𝟙_ C)).symm P.prop_unit
  simp only [h1, ↓reduceDIte, idempotentIntegral_def]
  congr 1
  rw [Equiv.symm_apply_eq]
  apply Subtype.ext
  exact (simpleClassesFullSubcategoryEquiv_classOf P (𝟙_ P.FullSubcategory)).symm

/-- **Lemma 3.5 (scaled integral)**:
`π_e(Λ̂_C) = (globalDimScalar C / globalDimScalar D) • Λ̂_D`. -/
theorem ceProjHom_scaledIntegral (hdimD : TauCeti.globalDim P.FullSubcategory ≠ 0) :
    ceProjHom k P (scaledIntegral k C) =
      (Center.globalDimScalar k C / Center.globalDimScalar k P.FullSubcategory) •
        scaledIntegral k P.FullSubcategory := by
  rw [scaledIntegral_def, map_smul, ceProjHom_idempotentIntegral, scaledIntegral_def, smul_smul]
  congr 1
  have hd : Center.globalDimScalar k P.FullSubcategory ≠ 0 :=
    (Center.globalDimScalar_ne_zero_iff k P.FullSubcategory).2 hdimD
  exact (div_mul_cancel₀ _ hd).symm

end RestrictionAndProjectionMaps

section RelativeClassAndSupport

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [Fintype (SimpleClasses C)] [Simple (𝟙_ C)] [EssentiallySmall.{w'} C]
  [IsFiniteSemisimpleCategory (Center C)] [Finite (SimpleClasses (Center C))]
variable (P : ObjectProperty C) [IsFusionSubcategory P]

attribute [local instance] fullSubcategoryRigidCategory fullSubcategoryPivotalCategory

/-- Given `j : ConjClassIndex k C`, the unique conjugacy class index `relClassMap j` of
`P.FullSubcategory` representing the restriction `μ_j ∘ π_f : CF(D) →ₐ[k] k`. -/
def relClassMap
    [IsFiniteSemisimpleCategory (Center P.FullSubcategory)]
    [Finite (SimpleClasses (Center P.FullSubcategory))]
    (hcommC : ∀ x y : SplitK0.{w'} C, x * y = y * x)
    (hcommD : ∀ x y : SplitK0.{w'} P.FullSubcategory, x * y = y * x)
    (j : ConjClassIndex k C) :
    ConjClassIndex k P.FullSubcategory :=
  (existsUnique_conjClassIndex_of_algHom k P.FullSubcategory hcommD
    ((classFuncChar k C hcommC j).comp (cfResHom k P))).choose

/-- Defining character identity:
`classFuncChar k P.FullSubcategory hcommD (relClassMap ... j) f =
classFuncChar k C hcommC j (cfResHom k P f)`. -/
theorem classFuncChar_relClassMap
    [IsFiniteSemisimpleCategory (Center P.FullSubcategory)]
    [Finite (SimpleClasses (Center P.FullSubcategory))]
    (hcommC : ∀ x y : SplitK0.{w'} C, x * y = y * x)
    (hcommD : ∀ x y : SplitK0.{w'} P.FullSubcategory, x * y = y * x)
    (j : ConjClassIndex k C)
    (f : ClassFunctions k P.FullSubcategory) :
    classFuncChar k P.FullSubcategory hcommD (relClassMap k P hcommC hcommD j) f =
      classFuncChar k C hcommC j (cfResHom k P f) := by
  have hspec := (existsUnique_conjClassIndex_of_algHom k P.FullSubcategory hcommD
    ((classFuncChar k C hcommC j).comp (cfResHom k P))).choose_spec.1
  exact (DFunLike.congr_fun hspec f).symm

/-- `relClassMap` characterizes when `μ_j` restricts to `ν_t` on `CF(D)`. -/
theorem relClassMap_eq_iff
    [IsFiniteSemisimpleCategory (Center P.FullSubcategory)]
    [Finite (SimpleClasses (Center P.FullSubcategory))]
    (hcommC : ∀ x y : SplitK0.{w'} C, x * y = y * x)
    (hcommD : ∀ x y : SplitK0.{w'} P.FullSubcategory, x * y = y * x)
    (j : ConjClassIndex k C) (t : ConjClassIndex k P.FullSubcategory) :
    relClassMap k P hcommC hcommD j = t ↔
      classFuncChar k C hcommC j
        (cfResHom k P (primClassIdem k P.FullSubcategory hcommD t)) = 1 := by
  classical
  rw [← classFuncChar_relClassMap k P hcommC hcommD j
    (primClassIdem k P.FullSubcategory hcommD t), classFuncChar_primClassIdem]
  constructor
  · intro h; simp [h]
  · intro h; by_contra hne
    rw [ite_eq_right_iff.mpr fun h' ↦ absurd h'.symm hne] at h
    exact zero_ne_one h

/-- `relClassMap` is surjective: every central character of `CF(D)` extends to a central
character of `CF(C)`. -/
theorem relClassMap_surjective
    [IsFiniteSemisimpleCategory (Center P.FullSubcategory)]
    [Finite (SimpleClasses (Center P.FullSubcategory))]
    (hcommC : ∀ x y : SplitK0.{w'} C, x * y = y * x)
    (hcommD : ∀ x y : SplitK0.{w'} P.FullSubcategory, x * y = y * x) :
    Function.Surjective (relClassMap k P hcommC hcommD) := by
  classical
  intro t
  have hne : cfResHom k P (primClassIdem k P.FullSubcategory hcommD t) ≠ 0 := fun h0 ↦
    primClassIdem_ne_zero k P.FullSubcategory hcommD t
      (cfResHom_injective k P (h0.trans (map_zero _).symm))
  by_contra hnone
  push Not at hnone
  have h0 : cfResHom k P (primClassIdem k P.FullSubcategory hcommD t) = 0 := by
    rw [eq_sum_classFuncChar_smul_primClassIdem k C hcommC
      (cfResHom k P (primClassIdem k P.FullSubcategory hcommD t))]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hm : classFuncChar k C hcommC j
        (cfResHom k P (primClassIdem k P.FullSubcategory hcommD t)) = 0 := by
      rw [← classFuncChar_relClassMap k P hcommC hcommD j, classFuncChar_primClassIdem]
      exact ite_eq_right_iff.mpr fun h' ↦ absurd h'.symm (hnone j)
    rw [hm, zero_smul]
  exact hne h0

/-- **Proposition 3.2**: restriction of a primitive idempotent `G_t ∈ CF(D)` decomposes as the sum
of all `F_j ∈ CF(C)` in the fiber `relClassMap j = t`. -/
theorem cfResHom_primClassIdem
    [IsFiniteSemisimpleCategory (Center P.FullSubcategory)]
    [Finite (SimpleClasses (Center P.FullSubcategory))]
    [DecidableEq (ConjClassIndex k P.FullSubcategory)]
    (hcommC : ∀ x y : SplitK0.{w'} C, x * y = y * x)
    (hcommD : ∀ x y : SplitK0.{w'} P.FullSubcategory, x * y = y * x)
    (t : ConjClassIndex k P.FullSubcategory) :
    cfResHom k P (primClassIdem k P.FullSubcategory hcommD t) =
      ∑ j : ConjClassIndex k C with relClassMap k P hcommC hcommD j = t,
        primClassIdem k C hcommC j := by
  classical
  conv_lhs =>
    rw [eq_sum_classFuncChar_smul_primClassIdem k C hcommC
      (cfResHom k P (primClassIdem k P.FullSubcategory hcommD t))]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← classFuncChar_relClassMap k P hcommC hcommD j, classFuncChar_primClassIdem]
  by_cases hj : relClassMap k P hcommC hcommD j = t
  · simp [hj]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj, zero_smul,
      ite_eq_right_iff.mpr fun h ↦ absurd h hj]

/-- **Theorem 3.4 (normalized form)**:
`π_e(dim_L(C^j)⁻¹ • C_j) = dim_L(D^{relClassMap j})⁻¹ • D_{relClassMap j}`. -/
theorem ceProjHom_invLeftDim_smul_conjClassSum
    (hdimC : TauCeti.globalDim C ≠ 0)
    [IsFiniteSemisimpleCategory (Center P.FullSubcategory)]
    [Finite (SimpleClasses (Center P.FullSubcategory))]
    (hdimD : TauCeti.globalDim P.FullSubcategory ≠ 0)
    (hcommC : ∀ x y : SplitK0.{w'} C, x * y = y * x)
    (hcommD : ∀ x y : SplitK0.{w'} P.FullSubcategory, x * y = y * x)
    (j : ConjClassIndex k C) :
    ceProjHom k P ((leftDimScalar k j.1.repr.1)⁻¹ • conjClassSum k C hdimC hcommC j) =
      (leftDimScalar k (relClassMap k P hcommC hcommD j).1.repr.1)⁻¹ •
        conjClassSum k P.FullSubcategory hdimD hcommD (relClassMap k P hcommC hcommD j) := by
  classical
  let lhs := ceProjHom k P ((leftDimScalar k j.1.repr.1)⁻¹ • conjClassSum k C hdimC hcommC j)
  let t₀ := relClassMap k P hcommC hcommD j
  let rhs := (leftDimScalar k t₀.1.repr.1)⁻¹ •
    conjClassSum k P.FullSubcategory hdimD hcommD t₀
  have hpair (t : ConjClassIndex k P.FullSubcategory) :
      canonicalPairing k P.FullSubcategory (primClassIdem k P.FullSubcategory hcommD t) lhs =
        canonicalPairing k P.FullSubcategory (primClassIdem k P.FullSubcategory hcommD t) rhs := by
    have hL : canonicalPairing k P.FullSubcategory
          (primClassIdem k P.FullSubcategory hcommD t) lhs =
        if relClassMap k P hcommC hcommD j = t then 1 else 0 := by
      rw [← canonicalPairing_cfResHom_ceProjHom, cfResHom_primClassIdem k P hcommC hcommD t,
        map_sum, LinearMap.sum_apply]
      simp_rw [map_smul, smul_eq_mul, canonicalPairing_primClassIdem_conjClassSum,
        mul_ite, mul_zero]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : relClassMap k P hcommC hcommD j = t
      · simp [h, inv_mul_cancel₀ (leftDimScalar_conjClass_ne_zero k C j)]
      · simp [h]
    have hR : canonicalPairing k P.FullSubcategory
          (primClassIdem k P.FullSubcategory hcommD t) rhs =
        if relClassMap k P hcommC hcommD j = t then 1 else 0 := by
      rw [map_smul, smul_eq_mul, canonicalPairing_primClassIdem_conjClassSum]
      by_cases h : t₀ = t
      · subst h
        simp only [↓reduceIte, t₀, inv_mul_cancel₀ (leftDimScalar_conjClass_ne_zero k _ _)]
      · have h' : t ≠ t₀ := fun e ↦ h e.symm
        rw [ite_eq_right_iff.mpr fun e ↦ absurd e h',
          ite_eq_right_iff.mpr fun e ↦ absurd e h, mul_zero]
    exact hL.trans hR.symm
  change lhs = rhs
  rw [← (conjClassSumBasis k P.FullSubcategory hdimD hcommD).sum_repr lhs,
    ← (conjClassSumBasis k P.FullSubcategory hdimD hcommD).sum_repr rhs]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  have hlhs_pair := hpair t
  have hcoeff (a : CentralElements k P.FullSubcategory) :
      (conjClassSumBasis k P.FullSubcategory hdimD hcommD).repr a t *
          leftDimScalar k t.1.repr.1 =
        canonicalPairing k P.FullSubcategory (primClassIdem k P.FullSubcategory hcommD t) a := by
    conv_rhs => rw [← (conjClassSumBasis k P.FullSubcategory hdimD hcommD).sum_repr a]
    rw [map_sum]
    simp_rw [map_smul, smul_eq_mul, conjClassSumBasis_apply,
      canonicalPairing_primClassIdem_conjClassSum]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact mul_right_cancel₀ (leftDimScalar_conjClass_ne_zero k P.FullSubcategory t)
    ((hcoeff lhs).trans (hlhs_pair.trans (hcoeff rhs).symm))

/-- **Theorem 3.4**: `π_e(C_j) = (dim_L(C^j) / dim_L(D^{relClassMap j})) • D_{relClassMap j}`. -/
theorem ceProjHom_conjClassSum
    (hdimC : TauCeti.globalDim C ≠ 0)
    [IsFiniteSemisimpleCategory (Center P.FullSubcategory)]
    [Finite (SimpleClasses (Center P.FullSubcategory))]
    (hdimD : TauCeti.globalDim P.FullSubcategory ≠ 0)
    (hcommC : ∀ x y : SplitK0.{w'} C, x * y = y * x)
    (hcommD : ∀ x y : SplitK0.{w'} P.FullSubcategory, x * y = y * x)
    (j : ConjClassIndex k C) :
    ceProjHom k P (conjClassSum k C hdimC hcommC j) =
      (leftDimScalar k j.1.repr.1 /
          leftDimScalar k (relClassMap k P hcommC hcommD j).1.repr.1) •
        conjClassSum k P.FullSubcategory hdimD hcommD (relClassMap k P hcommC hcommD j) := by
  have h1 := congrArg (leftDimScalar k j.1.repr.1 • ·)
    (ceProjHom_invLeftDim_smul_conjClassSum k P hdimC hdimD hcommC hcommD j)
  rw [← map_smul, smul_smul, mul_inv_cancel₀ (leftDimScalar_conjClass_ne_zero k C j), one_smul,
    smul_smul] at h1
  simpa only [div_eq_mul_inv] using h1

/-- **Subcategory support** `J_D ⊆ ConjClassIndex k C` of a fusion subcategory `P`: those
conjugacy class indices `j` on which `π_f(λ_D)` evaluates to `1` (equivalently `≠ 0`). -/
def subcatSupport (hcommC : ∀ x y : SplitK0.{w'} C, x * y = y * x) :
    Finset (ConjClassIndex k C) := by
  classical
  exact Finset.univ.filter fun j : ConjClassIndex k C ↦
    classFuncChar k C hcommC j (cfResHom k P (normalizedCointegral k P.FullSubcategory)) ≠ 0

/-- Membership characterization for `subcatSupport`. -/
@[simp] theorem mem_subcatSupport_iff
    (hcommC : ∀ x y : SplitK0.{w'} C, x * y = y * x) (j : ConjClassIndex k C) :
    j ∈ subcatSupport k P hcommC ↔
      classFuncChar k C hcommC j
        (cfResHom k P (normalizedCointegral k P.FullSubcategory)) ≠ 0 := by
  classical
  change j ∈ Finset.univ.filter _ ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Equation (2.8)**: when `dim(D) ≠ 0`, `π_f(λ_D)` is an idempotent in `CF(C)` expanding as
`∑ j ∈ subcatSupport k P hcommC, primClassIdem k C hcommC j`. -/
theorem cfResHom_normalizedCointegral
    (hdimD : TauCeti.globalDim P.FullSubcategory ≠ 0)
    (hcommC : ∀ x y : SplitK0.{w'} C, x * y = y * x) :
    cfResHom k P (normalizedCointegral k P.FullSubcategory) =
      ∑ j ∈ subcatSupport k P hcommC, primClassIdem k C hcommC j := by
  classical
  have hidem :
      cfResHom k P (normalizedCointegral k P.FullSubcategory) *
        cfResHom k P (normalizedCointegral k P.FullSubcategory) =
      cfResHom k P (normalizedCointegral k P.FullSubcategory) := by
    rw [← map_mul, normalizedCointegral_mul_self k P.FullSubcategory hdimD]
  have hchar (j : ConjClassIndex k C) :
      classFuncChar k C hcommC j (cfResHom k P (normalizedCointegral k P.FullSubcategory)) =
        if j ∈ subcatSupport k P hcommC then 1 else 0 := by
    have hmul := congrArg (classFuncChar k C hcommC j) hidem
    rw [map_mul] at hmul
    simp only [mem_subcatSupport_iff]
    by_cases h0 :
        classFuncChar k C hcommC j (cfResHom k P (normalizedCointegral k P.FullSubcategory)) = 0
    · simp [h0]
    · have h1 :
          classFuncChar k C hcommC j
            (cfResHom k P (normalizedCointegral k P.FullSubcategory)) = 1 :=
        mul_right_cancel₀ h0 (by rw [hmul, one_mul])
      simp [h1]
  conv_lhs =>
    rw [eq_sum_classFuncChar_smul_primClassIdem k C hcommC
      (cfResHom k P (normalizedCointegral k P.FullSubcategory))]
  simp_rw [hchar, ite_smul, one_smul, zero_smul, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j; simp

end RelativeClassAndSupport

end CategoryTheory
