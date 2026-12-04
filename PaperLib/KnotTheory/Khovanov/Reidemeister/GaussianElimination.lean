/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# Gaussian Elimination and Mapping Cone Contractions for Cochain Complexes

Homotopy equivalences and triangulated-category comparisons for mapping cones of split
monomorphisms, split epimorphisms, and commutative `2 × 2` squares of cochain complexes, following
Bar-Natan's Gaussian elimination lemma for Khovanov homology.

## Main definitions

* `PaperLib.KhovanovReidemeister.mappingConeIsoOfHomotopyIso`: isomorphism of mapping cones in the
  homotopy category induced by a commutative square of homotopy isomorphisms.
* `PaperLib.KhovanovReidemeister.mappingConeSplitMonoHomotopyEquiv`: contraction of the mapping
  cone of a split-monomorphic cochain map `A ⟶ B₁ ⊞ B₂` whose first component is an isomorphism.
* `PaperLib.KhovanovReidemeister.mappingConeSplitEpiHomotopyEquiv`: contraction of the mapping cone
  of a split-epimorphic cochain map `A₁ ⊞ A₂ ⟶ B` whose first component is an isomorphism.
* `PaperLib.KhovanovReidemeister.squareContractionHomotopyEquiv`: two-step Gaussian elimination of
  a commutative square of cochain complexes with a split-summand pair of isomorphisms, providing an
  explicit retraction and inclusion onto the surviving corner.
* `PaperLib.KhovanovReidemeister.homologyIsoOfHomotopyIso`: homology isomorphism induced by an
  isomorphism in the homotopy category.

## References

* D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*, Algebr. Geom. Topol.
  **2** (2002), 337–370, DOI `10.2140/agt.2002.2.337`.
* D. Bar-Natan, *Khovanov's homology for tangles and cobordisms*, Geom. Topol. **9** (2005),
  1443–1499, DOI `10.2140/gt.2005.9.1443`.
* D. Bar-Natan, *Fast Khovanov homology computations*, J. Knot Theory Ramifications **16** (2007),
  no. 3, 243–255, Lemma 4.2, DOI `10.1142/S0218216507005294`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CochainComplex HomologicalComplex HomComplex

namespace PaperLib.KhovanovReidemeister

section HomotopyCategoryHelpers

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- Homotopy-category isomorphism between mapping cones induced by a homotopy-commutative square
whose vertical arrows are isomorphisms in `HomotopyCategory C (ComplexShape.up ℤ)`. -/
def mappingConeIsoOfHomotopyIso {X₁ Y₁ X₂ Y₂ : CochainComplex C ℤ}
    {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    (e₁ : (HomotopyCategory.quotient C (.up ℤ)).obj X₁ ≅
      (HomotopyCategory.quotient C (.up ℤ)).obj X₂)
    (e₂ : (HomotopyCategory.quotient C (.up ℤ)).obj Y₁ ≅
      (HomotopyCategory.quotient C (.up ℤ)).obj Y₂)
    (comm : (HomotopyCategory.quotient C (.up ℤ)).map f₁ ≫ e₂.hom =
      e₁.hom ≫ (HomotopyCategory.quotient C (.up ℤ)).map f₂) :
    (HomotopyCategory.quotient C (.up ℤ)).obj (mappingCone f₁) ≅
      (HomotopyCategory.quotient C (.up ℤ)).obj (mappingCone f₂) :=
  Triangle.π₃.mapIso
    (isoTriangleOfIso₁₂ _ _
      (HomotopyCategory.mappingCone_triangleh_distinguished f₁)
      (HomotopyCategory.mappingCone_triangleh_distinguished f₂)
      e₁ e₂ comm)

/-- Homology isomorphism induced by an isomorphism in the homotopy category of cochain complexes
over an abelian category. -/
def homologyIsoOfHomotopyIso {A : Type*} [Category* A] [Abelian A]
    {K L : CochainComplex A ℤ}
    (e : (HomotopyCategory.quotient A (.up ℤ)).obj K ≅
      (HomotopyCategory.quotient A (.up ℤ)).obj L) (i : ℤ) :
    K.homology i ≅ L.homology i :=
  ((HomotopyCategory.homologyFunctorFactors A (.up ℤ) i).app K).symm ≪≫
    (HomotopyCategory.homologyFunctor A (.up ℤ) i).mapIso e ≪≫
    (HomotopyCategory.homologyFunctorFactors A (.up ℤ) i).app L

/-- An isomorphism of shifted objects `K⟦n⟧ ≅ L⟦n⟧` in the homotopy category implies `K ≅ L` in the
homotopy category. -/
def unshiftHomotopyIso {K L : CochainComplex C ℤ} (n : ℤ)
    (e : (HomotopyCategory.quotient C (.up ℤ)).obj (K⟦n⟧) ≅
      (HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧)) :
    (HomotopyCategory.quotient C (.up ℤ)).obj K ≅
      (HomotopyCategory.quotient C (.up ℤ)).obj L :=
  let Q := HomotopyCategory.quotient C (.up ℤ)
  have e' : (Q.obj K)⟦n⟧ ≅ (Q.obj L)⟦n⟧ :=
    ((Q.commShiftIso n).app K).symm ≪≫ e ≪≫ (Q.commShiftIso n).app L
  ((CategoryTheory.shiftEquiv (HomotopyCategory C (.up ℤ)) n).unitIso.app (Q.obj K)) ≪≫
    (CategoryTheory.shiftFunctor (HomotopyCategory C (.up ℤ)) (-n)).mapIso e' ≪≫
    ((CategoryTheory.shiftEquiv (HomotopyCategory C (.up ℤ)) n).unitIso.app (Q.obj L)).symm

end HomotopyCategoryHelpers

section SplitMonoContraction

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]

/-- Forward contraction morphism `mappingCone φ ⟶ B₂` for a map `φ : A ⟶ B₁ ⊞ B₂` whose first
component `φ ≫ biprod.fst` is an isomorphism. -/
def mappingConeSplitMonoHom {A B₁ B₂ : CochainComplex C ℤ} (φ : A ⟶ B₁ ⊞ B₂)
    [IsIso (φ ≫ biprod.fst)] : mappingCone φ ⟶ B₂ :=
  mappingCone.desc φ 0 (biprod.desc (-(inv (φ ≫ biprod.fst)) ≫ φ ≫ biprod.snd) (𝟙 B₂)) (by
    rw [δ_zero]
    symm
    have hzero : φ ≫ biprod.desc (-(inv (φ ≫ biprod.fst)) ≫ φ ≫ biprod.snd) (𝟙 B₂) = 0 := by
      calc φ ≫ biprod.desc (-(inv (φ ≫ biprod.fst)) ≫ φ ≫ biprod.snd) (𝟙 B₂)
        _ = (φ ≫ 𝟙 (B₁ ⊞ B₂)) ≫
              biprod.desc (-(inv (φ ≫ biprod.fst)) ≫ φ ≫ biprod.snd) (𝟙 B₂) := by
            rw [Category.comp_id]
        _ = (φ ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr)) ≫
              biprod.desc (-(inv (φ ≫ biprod.fst)) ≫ φ ≫ biprod.snd) (𝟙 B₂) := by
            rw [biprod.total]
        _ = (φ ≫ biprod.fst) ≫ (-(inv (φ ≫ biprod.fst)) ≫ φ ≫ biprod.snd) +
              (φ ≫ biprod.snd) ≫ 𝟙 B₂ := by
            rw [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, Category.assoc,
              biprod.inl_desc, Category.assoc, Category.assoc, biprod.inr_desc,
              ← Category.assoc φ biprod.fst, ← Category.assoc φ biprod.snd]
        _ = 0 := by
            rw [Preadditive.comp_neg, ← Category.assoc (φ ≫ biprod.fst),
              IsIso.hom_inv_id, Category.id_comp, Category.comp_id, neg_add_cancel]
    rw [hzero, Cochain.ofHom_zero])

/-- Backward inclusion morphism `B₂ ⟶ mappingCone φ` for a split-monomorphic cone map. -/
def mappingConeSplitMonoInv {A B₁ B₂ : CochainComplex C ℤ} (φ : A ⟶ B₁ ⊞ B₂) :
    B₂ ⟶ mappingCone φ :=
  biprod.inr ≫ mappingCone.inr φ

@[simp]
theorem mappingConeSplitMonoInv_comp_hom {A B₁ B₂ : CochainComplex C ℤ} (φ : A ⟶ B₁ ⊞ B₂)
    [IsIso (φ ≫ biprod.fst)] :
    mappingConeSplitMonoInv φ ≫ mappingConeSplitMonoHom φ = 𝟙 B₂ := by
  simp [mappingConeSplitMonoInv, mappingConeSplitMonoHom]

@[simp]
theorem inr_comp_mappingConeSplitMonoHom {A B₁ B₂ : CochainComplex C ℤ} (φ : A ⟶ B₁ ⊞ B₂)
    [IsIso (φ ≫ biprod.fst)] :
    mappingCone.inr φ ≫ mappingConeSplitMonoHom φ =
      biprod.desc (-(inv (φ ≫ biprod.fst)) ≫ φ ≫ biprod.snd) (𝟙 B₂) := by
  simp [mappingConeSplitMonoHom]

@[simp]
theorem inl_comp_mappingConeSplitMonoHom {A B₁ B₂ : CochainComplex C ℤ} (φ : A ⟶ B₁ ⊞ B₂)
    [IsIso (φ ≫ biprod.fst)] :
    (mappingCone.inl φ).comp (Cochain.ofHom (mappingConeSplitMonoHom φ)) (add_zero (-1)) = 0 := by
  simp [mappingConeSplitMonoHom]

/-- **Split-monomorphism mapping cone contraction**: if `φ : A ⟶ B₁ ⊞ B₂` has `φ ≫ biprod.fst`
invertible, then `mappingCone φ` is homotopy equivalent to `B₂`. -/
def mappingConeSplitMonoHomotopyEquiv {A B₁ B₂ : CochainComplex C ℤ} (φ : A ⟶ B₁ ⊞ B₂)
    [IsIso (φ ≫ biprod.fst)] : HomotopyEquiv (mappingCone φ) B₂ where
  hom := mappingConeSplitMonoHom φ
  inv := mappingConeSplitMonoInv φ
  homotopyInvHomId := Homotopy.ofEq (mappingConeSplitMonoInv_comp_hom φ)
  homotopyHomInvId := by
    symm
    refine mappingCone.descHomotopy φ (𝟙 (mappingCone φ))
      (mappingConeSplitMonoHom φ ≫ mappingConeSplitMonoInv φ) 0
      ((Cochain.ofHom (biprod.fst ≫ inv (φ ≫ biprod.fst))).comp (mappingCone.inl φ)
        (zero_add (-1))) ?_ ?_
    · rw [δ_zero, zero_add,
        Cochain.ofHom_comp (mappingConeSplitMonoHom φ) (mappingConeSplitMonoInv φ),
        ← Cochain.comp_assoc (mappingCone.inl φ) _ _ (add_zero (-1)) (zero_add 0) (add_zero (-1)),
        inl_comp_mappingConeSplitMonoHom, Cochain.zero_comp, add_zero,
        ← Cochain.comp_assoc _ _ _ (zero_add 0) (zero_add (-1)) (zero_add (-1)),
        ← Cochain.ofHom_comp, ← Category.assoc φ biprod.fst, IsIso.hom_inv_id]
      apply Cochain.ext
      intro p q hpq
      simp
    · rw [Category.comp_id, ← Category.assoc, inr_comp_mappingConeSplitMonoHom,
        δ_comp (Cochain.ofHom (biprod.fst ≫ inv (φ ≫ biprod.fst))) (mappingCone.inl φ)
          (zero_add (-1)) (1 : ℤ) (0 : ℤ) (0 : ℤ) (neg_add_cancel 1) (zero_add 1)
          (neg_add_cancel 1),
        δ_ofHom, Cochain.zero_comp, smul_zero, add_zero, mappingCone.δ_inl,
        ← Cochain.ofHom_comp, ← Cochain.ofHom_add]
      congr 1
      have htot : (biprod.fst ≫ inv (φ ≫ biprod.fst)) ≫ φ +
          biprod.desc (-(inv (φ ≫ biprod.fst)) ≫ φ ≫ biprod.snd) (𝟙 B₂) ≫ biprod.inr =
          𝟙 (B₁ ⊞ B₂) := by
        apply biprod.hom_ext'
        · rw [Preadditive.comp_add, Category.assoc, Category.comp_id, biprod.inl_fst_assoc,
            biprod.inl_desc_assoc, Preadditive.neg_comp]
          have hdecomp : φ = (φ ≫ biprod.fst) ≫ biprod.inl + (φ ≫ biprod.snd) ≫ biprod.inr := by
            calc φ = φ ≫ 𝟙 (B₁ ⊞ B₂) := (Category.comp_id φ).symm
              _ = φ ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) := by rw [biprod.total]
              _ = (φ ≫ biprod.fst) ≫ biprod.inl + (φ ≫ biprod.snd) ≫ biprod.inr := by
                  rw [Preadditive.comp_add, Category.assoc, Category.assoc]
          calc inv (φ ≫ biprod.fst) ≫ φ +
                -(inv (φ ≫ biprod.fst) ≫ φ ≫ biprod.snd) ≫ biprod.inr
            _ = inv (φ ≫ biprod.fst) ≫ ((φ ≫ biprod.fst) ≫ biprod.inl +
                  (φ ≫ biprod.snd) ≫ biprod.inr) +
                -(inv (φ ≫ biprod.fst) ≫ φ ≫ biprod.snd) ≫ biprod.inr := by
                congr 2
            _ = biprod.inl := by
                rw [Preadditive.comp_add, ← Category.assoc _ (φ ≫ biprod.fst), IsIso.inv_hom_id,
                  Category.id_comp, Category.assoc, Category.assoc, Category.assoc,
                  add_neg_cancel_right]
        · simp
      rw [mappingConeSplitMonoInv, ← Category.assoc, ← Category.assoc, ← Preadditive.add_comp,
        htot, Category.id_comp]

end SplitMonoContraction

section SplitEpiContraction

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]

/-- Forward contraction morphism `mappingCone φ ⟶ A₂⟦1⟧` for a map `φ : A₁ ⊞ A₂ ⟶ B` whose first
component `biprod.inl ≫ φ` is an isomorphism. -/
def mappingConeSplitEpiHom {A₁ A₂ B : CochainComplex C ℤ} (φ : A₁ ⊞ A₂ ⟶ B) :
    mappingCone φ ⟶ A₂⟦(1 : ℤ)⟧ :=
  (mappingCone.triangle φ).mor₃ ≫
    (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ)).map biprod.snd

/-- Backward inclusion morphism `A₂⟦1⟧ ⟶ mappingCone φ` for a split-epimorphic cone map. -/
def mappingConeSplitEpiInv {A₁ A₂ B : CochainComplex C ℤ} (φ : A₁ ⊞ A₂ ⟶ B)
    [IsIso (biprod.inl ≫ φ)] : A₂⟦(1 : ℤ)⟧ ⟶ mappingCone φ :=
  let s : A₂ ⟶ A₁ ⊞ A₂ := biprod.lift (-(biprod.inr ≫ φ) ≫ inv (biprod.inl ≫ φ)) (𝟙 A₂)
  mappingCone.lift φ ((Cocycle.ofHom s).leftShift 1 1 (zero_add 1)) 0 (by
    rw [δ_zero, zero_add]
    apply Cochain.ext
    intro p q hpq
    subst hpq
    simp only [Cochain.comp_v _ _ (add_zero 1) p (p + 1) (p + 1) rfl (add_zero _),
      Cocycle.leftShift_coe,
      Cochain.leftShift_v _ 1 1 (zero_add 1) p (p + 1) rfl (p + 1) (add_zero _),
      Cocycle.ofHom_coe, Cochain.ofHom_v, Cochain.zero_v]
    have hsφ : s ≫ φ = 0 := by
      calc s ≫ φ = s ≫ (𝟙 (A₁ ⊞ A₂) ≫ φ) := by rw [Category.id_comp]
        _ = s ≫ ((biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ φ) := by rw [biprod.total]
        _ = (s ≫ biprod.fst) ≫ (biprod.inl ≫ φ) + (s ≫ biprod.snd) ≫ (biprod.inr ≫ φ) := by
            rw [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.assoc,
              Category.assoc, Category.assoc]
        _ = 0 := by
            rw [biprod.lift_fst, biprod.lift_snd, Preadditive.neg_comp, Category.assoc,
              IsIso.inv_hom_id, Category.comp_id, Category.id_comp, neg_add_cancel]
    have hpt : s.f (p + 1) ≫ φ.f (p + 1) = 0 := by
      simpa using congrArg (fun g ↦ g.f (p + 1)) hsφ
    rw [Units.smul_def, Preadditive.zsmul_comp, Category.assoc, hpt, Limits.comp_zero, smul_zero])

@[simp]
theorem mappingConeSplitEpiInv_comp_hom {A₁ A₂ B : CochainComplex C ℤ} (φ : A₁ ⊞ A₂ ⟶ B)
    [IsIso (biprod.inl ≫ φ)] :
    mappingConeSplitEpiInv φ ≫ mappingConeSplitEpiHom φ = 𝟙 (A₂⟦(1 : ℤ)⟧) := by
  ext p
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, mappingConeSplitEpiHom,
    mappingConeSplitEpiInv, Category.assoc]
  rw [mappingCone.lift_f _ _ _ _ p (p + 1) rfl]
  simp only [Category.assoc, Cochain.zero_v, Limits.zero_comp, add_zero,
    mappingCone.inl_v_triangle_mor₃_f_assoc (p := p + 1) (q := p) (by omega),
    Cocycle.leftShift_coe,
    Cochain.leftShift_v _ 1 1 (zero_add 1) p (p + 1) rfl (p + 1) (add_zero _),
    Cocycle.ofHom_coe, Cochain.ofHom_v]
  have hsign : ((1 : ℤ) * 1 + 1 * (1 - 1) / 2).negOnePow = -1 := by decide
  rw [hsign, Units.neg_smul, one_smul]
  simp only [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Category.assoc]
  have hshift : ((A₁ ⊞ A₂).shiftFunctorObjXIso 1 p (p + 1) rfl).inv ≫
      ((CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ)).map biprod.snd).f p =
      (biprod.snd : A₁ ⊞ A₂ ⟶ A₂).f (p + 1) ≫ (A₂.shiftFunctorObjXIso 1 p (p + 1) rfl).inv := by
    simp [CochainComplex.shiftFunctorObjXIso, CochainComplex.shiftFunctor_map_f']
  rw [hshift]
  have hsnd : (biprod.lift (-biprod.inr ≫ φ ≫ inv (biprod.inl ≫ φ)) (𝟙 A₂)).f (p + 1) ≫
      (biprod.snd : A₁ ⊞ A₂ ⟶ A₂).f (p + 1) = 𝟙 _ := by
    rw [← HomologicalComplex.comp_f, biprod.lift_snd]
    rfl
  rw [← Category.assoc _ ((biprod.snd : A₁ ⊞ A₂ ⟶ A₂).f (p + 1)), hsnd, Category.id_comp,
    Iso.hom_inv_id]

/-- **Split-epimorphism mapping cone contraction**: if `φ : A₁ ⊞ A₂ ⟶ B` has `biprod.inl ≫ φ`
invertible, then `mappingCone φ` is homotopy equivalent to `A₂⟦1⟧`. -/
def mappingConeSplitEpiHomotopyEquiv {A₁ A₂ B : CochainComplex C ℤ} (φ : A₁ ⊞ A₂ ⟶ B)
    [IsIso (biprod.inl ≫ φ)] : HomotopyEquiv (mappingCone φ) (A₂⟦(1 : ℤ)⟧) where
  hom := mappingConeSplitEpiHom φ
  inv := mappingConeSplitEpiInv φ
  homotopyInvHomId := Homotopy.ofEq (mappingConeSplitEpiInv_comp_hom φ)
  homotopyHomInvId := by
    symm
    refine mappingCone.liftHomotopy φ (𝟙 (mappingCone φ))
      (mappingConeSplitEpiHom φ ≫ mappingConeSplitEpiInv φ)
      ((mappingCone.snd φ).comp (Cochain.ofHom (inv (biprod.inl ≫ φ) ≫ biprod.inl))
        (add_zero 0)) 0 ?_ ?_
    · rw [δ_comp (mappingCone.snd φ) (Cochain.ofHom (inv (biprod.inl ≫ φ) ≫ biprod.inl))
          (add_zero 0) (1 : ℤ) (1 : ℤ) (1 : ℤ) (zero_add 1) (zero_add 1) (zero_add 1),
        mappingCone.δ_snd, δ_ofHom, Cochain.comp_zero, zero_add,
        Int.negOnePow_zero, one_smul, Cochain.neg_comp, neg_neg,
        Cochain.ofHom_comp (mappingConeSplitEpiHom φ) (mappingConeSplitEpiInv φ),
        Cochain.comp_assoc (Cochain.ofHom (mappingConeSplitEpiHom φ)) _ _ (zero_add 0)
          (zero_add 1) (zero_add 1),
        mappingConeSplitEpiInv, mappingCone.lift_fst]
      apply Cochain.ext
      intro p q hpq
      simp only [Cochain.add_v,
        Cochain.comp_v _ _ (add_zero 1) p q q hpq (add_zero q),
        Cochain.comp_v _ _ (zero_add 1) p p q (add_zero p) hpq,
        Cocycle.leftShift_coe,
        Cochain.leftShift_v _ 1 1 (zero_add 1) p q hpq q (add_zero q),
        Cocycle.ofHom_coe, Cochain.ofHom_v, mappingConeSplitEpiHom, HomologicalComplex.comp_f,
        HomologicalComplex.id_f, Category.id_comp, Category.assoc]
      have hsign : ((1 : ℤ) * 1 + 1 * (1 - 1) / 2).negOnePow = -1 := by decide
      rw [hsign, Units.neg_smul, one_smul, Preadditive.comp_neg, Preadditive.comp_neg]
      have htri : (mappingCone.triangle φ).mor₃.f p ≫
          ((CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ)).map biprod.snd).f p ≫
          (A₂.shiftFunctorObjXIso 1 p q hpq.symm).hom =
          -((mappingCone.fst φ).1.v p q hpq ≫ (biprod.snd : A₁ ⊞ A₂ ⟶ A₂).f q) := by
        have hm3 : (mappingCone.triangle φ).mor₃.f p =
            -((mappingCone.fst φ).1.v p q hpq ≫
              ((A₁ ⊞ A₂).shiftFunctorObjXIso 1 p q hpq.symm).inv) := by
          simp [mappingCone.triangle,
            Cochain.rightShift_v _ 1 0 (zero_add 1) p p (add_zero p) q hpq]
        rw [hm3, Preadditive.neg_comp, Category.assoc]
        congr 1
        subst hpq
        simp [CochainComplex.shiftFunctorObjXIso, CochainComplex.shiftFunctor_map_f']
      have htri_assoc := reassoc_of% htri
      rw [htri_assoc, Preadditive.neg_comp, neg_neg, Category.assoc, ← Preadditive.comp_add]
      have htot :
          φ.f q ≫ (inv (biprod.inl ≫ φ)).f q ≫ (biprod.inl : A₁ ⟶ A₁ ⊞ A₂).f q +
            (biprod.snd : A₁ ⊞ A₂ ⟶ A₂).f q ≫
              (biprod.lift (-biprod.inr ≫ φ ≫ inv (biprod.inl ≫ φ)) (𝟙 A₂)).f q =
          𝟙 ((A₁ ⊞ A₂).X q) := by
        have hglob : φ ≫ inv (biprod.inl ≫ φ) ≫ biprod.inl +
            biprod.snd ≫ biprod.lift (-biprod.inr ≫ φ ≫ inv (biprod.inl ≫ φ)) (𝟙 A₂) =
            𝟙 (A₁ ⊞ A₂) := by
          apply biprod.hom_ext'
          · rw [Preadditive.comp_add, biprod.inl_snd_assoc, Limits.zero_comp, add_zero,
              ← Category.assoc biprod.inl φ, IsIso.hom_inv_id_assoc, Category.comp_id]
          · apply biprod.hom_ext
            · simp [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
            · simp [Preadditive.comp_add, Preadditive.add_comp]
        simpa [Category.assoc] using congrArg (fun g ↦ g.f q) hglob
      rw [htot, Category.comp_id]
    · rw [δ_zero, zero_add,
        Cochain.ofHom_comp (mappingConeSplitEpiHom φ) (mappingConeSplitEpiInv φ),
        Cochain.comp_assoc (Cochain.ofHom (mappingConeSplitEpiHom φ)) _ _ (zero_add 0)
          (zero_add 0) (zero_add 0),
        mappingConeSplitEpiInv, mappingCone.lift_snd, Cochain.comp_zero, add_zero,
        Cochain.comp_assoc (mappingCone.snd φ) _ _ (add_zero 0) (zero_add 0) (add_zero 0),
        ← Cochain.ofHom_comp, Category.assoc, IsIso.inv_hom_id]
      apply Cochain.ext
      intro p q hpq
      have hqp : p = q := by omega
      subst hqp
      simp

end SplitEpiContraction

section SquareContraction

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]

/-- Forward contraction morphism `mappingCone (mappingCone.map f k g h hsq) ⟶ C⟦1⟧` for a
commutative square `f ≫ h = g ≫ k` with `f : A ⟶ B₁ ⊞ B₂`, `f ≫ biprod.fst` invertible, and
`biprod.inr ≫ h` invertible. -/
def squareContractionHom {A B₁ B₂ C' D : CochainComplex C ℤ}
    (f : A ⟶ B₁ ⊞ B₂) (g : A ⟶ C') (h : B₁ ⊞ B₂ ⟶ D) (k : C' ⟶ D)
    (hsq : f ≫ h = g ≫ k) [IsIso (f ≫ biprod.fst)] :
    mappingCone (mappingCone.map f k g h hsq) ⟶ C'⟦(1 : ℤ)⟧ :=
  let u : B₁ ⊞ B₂ ⟶ C' := biprod.fst ≫ inv (f ≫ biprod.fst) ≫ g
  mappingCone.desc (mappingCone.map f k g h hsq)
    (-((mappingCone.snd f).comp (Cochain.ofHom u) (add_zero 0)).rightShift 1 (-1)
      (neg_add_cancel 1))
    (mappingCone.triangle k).mor₃ (by
      have hcomm : mappingCone.map f k g h hsq ≫ (mappingCone.triangle k).mor₃ =
          (mappingCone.triangle f).mor₃ ≫
            (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ)).map g :=
        (mappingCone.triangleMap f k g h hsq).comm₃.symm
      rw [hcomm, δ_neg,
        Cochain.δ_rightShift _ 1 (-1) 0 (neg_add_cancel 1) 1 (zero_add 1),
        Int.negOnePow_one, Units.neg_smul, one_smul, neg_neg,
        δ_comp (mappingCone.snd f) (Cochain.ofHom u) (add_zero 0) (1 : ℤ) (1 : ℤ) (1 : ℤ)
          (zero_add 1) (zero_add 1) (zero_add 1),
        mappingCone.δ_snd, δ_ofHom, Cochain.comp_zero, zero_add,
        Int.negOnePow_zero, one_smul, Cochain.neg_comp,
        Cochain.comp_assoc (mappingCone.fst f).1 _ _ (add_zero 1) (zero_add 0) (add_zero 1),
        ← Cochain.ofHom_comp]
      have hfu : f ≫ u = g := by
        simp [u, ← Category.assoc f biprod.fst]
      rw [hfu, Cochain.rightShift_neg]
      apply Cochain.ext
      intro p q hpq
      have hqp : p = q := by omega
      subst hqp
      simp only [Cochain.neg_v,
        Cochain.rightShift_v _ 1 0 (zero_add 1) p p (add_zero p) (p + 1) rfl,
        Cochain.comp_v _ _ (add_zero 1) p (p + 1) (p + 1) rfl (add_zero _),
        Cochain.ofHom_v, HomologicalComplex.comp_f]
      have hm3 : (mappingCone.triangle f).mor₃.f p =
          -((mappingCone.fst f).1.v p (p + 1) rfl ≫
            (A.shiftFunctorObjXIso 1 p (p + 1) rfl).inv) := by
        simp [mappingCone.triangle, Cochain.rightShift_v _ 1 0 (zero_add 1) p p (add_zero p)
          (p + 1) rfl]
      rw [hm3, Preadditive.neg_comp, Category.assoc]
      congr 1
      simp [CochainComplex.shiftFunctorObjXIso, CochainComplex.shiftFunctor_map_f'])

/-- Backward inclusion morphism `C⟦1⟧ ⟶ mappingCone (mappingCone.map f k g h hsq)` for a
contractible commutative square. -/
def squareContractionInv {A B₁ B₂ C' D : CochainComplex C ℤ}
    (f : A ⟶ B₁ ⊞ B₂) (g : A ⟶ C') (h : B₁ ⊞ B₂ ⟶ D) (k : C' ⟶ D)
    (hsq : f ≫ h = g ≫ k) [IsIso (biprod.inr ≫ h)] :
    C'⟦(1 : ℤ)⟧ ⟶ mappingCone (mappingCone.map f k g h hsq) :=
  let v : C' ⟶ B₁ ⊞ B₂ := k ≫ inv (biprod.inr ≫ h) ≫ biprod.inr
  mappingCone.lift (mappingCone.map f k g h hsq)
    (-(Cocycle.ofHom (v ≫ mappingCone.inr f)).leftShift 1 1 (zero_add 1))
    (-(mappingCone.inl k).leftShift 1 0 (neg_add_cancel 1)) (by
      have hvh : v ≫ h = k := by
        simp [v, Category.assoc]
      simp only [δ_neg, Cochain.δ_leftShift _ 1 0 1 (neg_add_cancel 1) 0 (zero_add 1),
        Int.negOnePow_one, mappingCone.δ_inl, Units.neg_smul, one_smul, neg_neg,
        Cocycle.coe_neg, Cocycle.leftShift_coe, Cocycle.ofHom_coe, Cochain.neg_comp,
        ← Cochain.leftShift_comp_zero_cochain _ 1 1 (zero_add 1), ← Cochain.ofHom_comp,
        Category.assoc]
      have hinr : mappingCone.inr f ≫ mappingCone.map f k g h hsq = h ≫ mappingCone.inr k := by
        simp [mappingCone.map]
      rw [hinr, ← Category.assoc v h, hvh, add_neg_cancel])

@[simp]
theorem squareContractionInv_comp_hom {A B₁ B₂ C' D : CochainComplex C ℤ}
    (f : A ⟶ B₁ ⊞ B₂) (g : A ⟶ C') (h : B₁ ⊞ B₂ ⟶ D) (k : C' ⟶ D)
    (hsq : f ≫ h = g ≫ k) [IsIso (f ≫ biprod.fst)] [IsIso (biprod.inr ≫ h)] :
    squareContractionInv f g h k hsq ≫ squareContractionHom f g h k hsq = 𝟙 (C'⟦(1 : ℤ)⟧) := by
  ext p
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, squareContractionInv,
    squareContractionHom]
  rw [mappingCone.lift_desc_f _ _ _ _ _ _ _ p (p + 1) rfl]
  simp only [Cocycle.coe_neg, Cocycle.leftShift_coe, Cocycle.ofHom_coe, Cochain.neg_v,
    Cochain.leftShift_v _ 1 1 (zero_add 1) p (p + 1) rfl (p + 1) (add_zero _),
    Cochain.leftShift_v _ 1 0 (neg_add_cancel 1) p p (add_zero p) (p + 1) (by omega),
    Cochain.rightShift_v _ 1 (-1) (neg_add_cancel 1) (p + 1) p (by omega) (p + 1) (by omega),
    Cochain.comp_v _ _ (add_zero 0) (p + 1) (p + 1) (p + 1) (add_zero _) (add_zero _),
    Cochain.ofHom_v, Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Category.assoc]
  have hfirst : (k ≫ inv (biprod.inr ≫ h) ≫ biprod.inr ≫ mappingCone.inr f).f (p + 1) ≫
      (mappingCone.snd f).v (p + 1) (p + 1) (add_zero _) ≫
      (biprod.fst ≫ inv (f ≫ biprod.fst) ≫ g).f (p + 1) = 0 := by
    have hinrfst : (biprod.inr : B₂ ⟶ B₁ ⊞ B₂).f (p + 1) ≫
        (biprod.fst : B₁ ⊞ B₂ ⟶ B₁).f (p + 1) = 0 := by
      rw [← HomologicalComplex.comp_f, biprod.inr_fst]
      rfl
    simp only [HomologicalComplex.comp_f, Category.assoc, mappingCone.inr_f_snd_v_assoc,
      reassoc_of% hinrfst, Limits.zero_comp, Limits.comp_zero]
  rw [Units.smul_def, Preadditive.zsmul_comp, Category.assoc, reassoc_of% hfirst, Limits.zero_comp,
    Limits.comp_zero, smul_zero, zero_add]
  have hsign0 : ((1 : ℤ) * 0 + 1 * (1 - 1) / 2).negOnePow = 1 := by decide
  rw [hsign0, one_smul, Category.assoc]
  erw [mappingCone.inl_v_triangle_mor₃_f k (p + 1) p (by omega)]
  rw [Preadditive.comp_neg, neg_neg, Iso.hom_inv_id]

@[simp]
theorem inr_comp_squareContractionHom {A B₁ B₂ C' D : CochainComplex C ℤ}
    (f : A ⟶ B₁ ⊞ B₂) (g : A ⟶ C') (h : B₁ ⊞ B₂ ⟶ D) (k : C' ⟶ D)
    (hsq : f ≫ h = g ≫ k) [IsIso (f ≫ biprod.fst)] :
    mappingCone.inr (mappingCone.map f k g h hsq) ≫ squareContractionHom f g h k hsq =
      (mappingCone.triangle k).mor₃ := by
  simp [squareContractionHom]

@[simp]
theorem inl_comp_squareContractionHom {A B₁ B₂ C' D : CochainComplex C ℤ}
    (f : A ⟶ B₁ ⊞ B₂) (g : A ⟶ C') (h : B₁ ⊞ B₂ ⟶ D) (k : C' ⟶ D)
    (hsq : f ≫ h = g ≫ k) [IsIso (f ≫ biprod.fst)] :
    (mappingCone.inl (mappingCone.map f k g h hsq)).comp
      (Cochain.ofHom (squareContractionHom f g h k hsq)) (add_zero (-1)) =
      -((mappingCone.snd f).comp
        (Cochain.ofHom (biprod.fst ≫ inv (f ≫ biprod.fst) ≫ g)) (add_zero 0)).rightShift 1 (-1)
          (neg_add_cancel 1) := by
  simp [squareContractionHom]

@[simp]
theorem squareContractionInv_comp_fst {A B₁ B₂ C' D : CochainComplex C ℤ}
    (f : A ⟶ B₁ ⊞ B₂) (g : A ⟶ C') (h : B₁ ⊞ B₂ ⟶ D) (k : C' ⟶ D)
    (hsq : f ≫ h = g ≫ k) [IsIso (biprod.inr ≫ h)] :
    (Cochain.ofHom (squareContractionInv f g h k hsq)).comp
      (mappingCone.fst (mappingCone.map f k g h hsq)).1 (zero_add 1) =
      -((Cocycle.ofHom (k ≫ inv (biprod.inr ≫ h) ≫ biprod.inr ≫ mappingCone.inr f)).leftShift
        1 1 (zero_add 1)).1 := by
  simp [squareContractionInv]

@[simp]
theorem squareContractionInv_comp_snd {A B₁ B₂ C' D : CochainComplex C ℤ}
    (f : A ⟶ B₁ ⊞ B₂) (g : A ⟶ C') (h : B₁ ⊞ B₂ ⟶ D) (k : C' ⟶ D)
    (hsq : f ≫ h = g ≫ k) [IsIso (biprod.inr ≫ h)] :
    (Cochain.ofHom (squareContractionInv f g h k hsq)).comp
      (mappingCone.snd (mappingCone.map f k g h hsq)) (zero_add 0) =
      -((mappingCone.inl k).leftShift 1 0 (neg_add_cancel 1)) := by
  simp [squareContractionInv]

/-- **2×2 square contraction (Bar-Natan Gaussian elimination)**: for a commutative square
`f ≫ h = g ≫ k` with `f : A ⟶ B₁ ⊞ B₂`, `f ≫ biprod.fst` invertible, and `biprod.inr ≫ h`
invertible, the double mapping cone `mappingCone (mappingCone.map f k g h hsq)` is homotopy
equivalent to `C'⟦1⟧`. -/
def squareContractionHomotopyEquiv {A B₁ B₂ C' D : CochainComplex C ℤ}
    (f : A ⟶ B₁ ⊞ B₂) (g : A ⟶ C') (h : B₁ ⊞ B₂ ⟶ D) (k : C' ⟶ D)
    (hsq : f ≫ h = g ≫ k) [IsIso (f ≫ biprod.fst)] [IsIso (biprod.inr ≫ h)] :
    HomotopyEquiv (mappingCone (mappingCone.map f k g h hsq)) (C'⟦(1 : ℤ)⟧) where
  hom := squareContractionHom f g h k hsq
  inv := squareContractionInv f g h k hsq
  homotopyInvHomId := Homotopy.ofEq (squareContractionInv_comp_hom f g h k hsq)
  homotopyHomInvId := by
    let Φ := mappingCone.map f k g h hsq
    let q_f : B₁ ⊞ B₂ ⟶ A := biprod.fst ≫ inv (f ≫ biprod.fst)
    let u : B₁ ⊞ B₂ ⟶ C' := q_f ≫ g
    let w : D ⟶ mappingCone f := inv (biprod.inr ≫ h) ≫ biprod.inr ≫ mappingCone.inr f
    let v : C' ⟶ B₁ ⊞ B₂ := k ≫ inv (biprod.inr ≫ h) ≫ biprod.inr
    have hfq : f ≫ q_f = 𝟙 A := by simp [q_f, ← Category.assoc f biprod.fst]
    have hwΦ : w ≫ Φ = mappingCone.inr k := by
      have hinr : mappingCone.inr f ≫ Φ = h ≫ mappingCone.inr k := by simp [Φ, mappingCone.map]
      simp [w, Category.assoc, hinr]
    have hkw : k ≫ w = v ≫ mappingCone.inr f := by simp [w, v, Category.assoc]
    symm
    refine mappingCone.descHomotopy Φ (𝟙 (mappingCone Φ))
      (squareContractionHom f g h k hsq ≫ squareContractionInv f g h k hsq)
      (-(((mappingCone.snd f).comp (Cochain.ofHom q_f) (add_zero 0)).comp
        ((mappingCone.inl f).comp (mappingCone.inl Φ) (by omega)) (zero_add (-2))))
      (((mappingCone.snd k).comp (Cochain.ofHom w) (add_zero 0)).comp
        (mappingCone.inl Φ) (zero_add (-1))) ?_ ?_
    · have hδinlfΦ : δ (-2) (-1) ((mappingCone.inl f).comp (mappingCone.inl Φ) (by omega)) =
          -(Cochain.ofHom (f ≫ mappingCone.inr f)).comp (mappingCone.inl Φ) (zero_add (-1)) +
            (mappingCone.inl f).comp (Cochain.ofHom (Φ ≫ mappingCone.inr Φ)) (add_zero (-1)) := by
        rw [δ_comp (mappingCone.inl f) (mappingCone.inl Φ) (by omega) 0 0 (-1)
          (zero_add (-1)) (neg_add_cancel 1) (neg_add_cancel 1),
          mappingCone.δ_inl, mappingCone.δ_inl, Int.negOnePow_neg, Int.negOnePow_one,
          Units.neg_smul, one_smul, add_comm]
      rw [δ_neg,
        δ_comp ((mappingCone.snd f).comp (Cochain.ofHom q_f) (add_zero 0))
          ((mappingCone.inl f).comp (mappingCone.inl Φ) (by omega)) (zero_add (-2))
          (1 : ℤ) (-1 : ℤ) (-1 : ℤ) (by omega) (zero_add 1) (by omega),
        δ_comp (mappingCone.snd f) (Cochain.ofHom q_f) (add_zero 0) (1 : ℤ) (1 : ℤ) (1 : ℤ)
          (zero_add 1) (zero_add 1) (zero_add 1),
        mappingCone.δ_snd, δ_ofHom, Cochain.comp_zero, zero_add, Int.negOnePow_zero, one_smul,
        show (-2 : ℤ).negOnePow = 1 by decide, one_smul, Cochain.neg_comp,
        Cochain.comp_assoc (mappingCone.fst f).1 _ _ (add_zero 1) (zero_add 0) (add_zero 1),
        ← Cochain.ofHom_comp, hfq, hδinlfΦ,
        Cochain.comp_add, Cochain.comp_neg, neg_add, neg_add, Cochain.neg_comp, neg_neg, neg_neg,
        Cochain.ofHom_comp (squareContractionHom f g h k hsq)
          (squareContractionInv f g h k hsq),
        ← Cochain.comp_assoc (mappingCone.inl Φ) _ _ (add_zero (-1)) (zero_add 0) (add_zero (-1)),
        inl_comp_squareContractionHom]
      apply Cochain.ext
      intro p q hpq
      have hqp : q = p - 1 := by omega
      subst hqp
      rw [mappingCone.ext_from_iff f (p + 1) p rfl]
      constructor
      · simp only [Cochain.add_v, Cochain.neg_v,
          Cochain.comp_v _ _ (add_zero (-1)) p (p - 1) (p - 1) (by omega) (add_zero _),
          Cochain.comp_v _ _ (zero_add (-1)) p p (p - 1) (add_zero p) (by omega),
          Cochain.comp_v _ _ (add_zero 0) p p p (add_zero p) (add_zero p),
          Cochain.comp_v _ _ (by omega : (1 : ℤ) + (-2) = -1) p (p + 1) (p - 1) rfl (by omega),
          Cochain.comp_v _ _ (by omega : (-1 : ℤ) + (-1) = -2) (p + 1) p (p - 1) (by omega)
            (by omega),
          Cochain.comp_v _ _ (add_zero 1) p (p + 1) (p + 1) rfl (add_zero _),
          Cochain.rightShift_v _ 1 (-1) (neg_add_cancel 1) p (p - 1) (by omega) p (by omega),
          Cochain.ofHom_v, HomologicalComplex.id_f, Category.comp_id, Preadditive.comp_add,
          Preadditive.comp_neg, Preadditive.neg_comp, Category.assoc,
          mappingCone.inl_v_fst_v_assoc, mappingCone.inl_v_snd_v_assoc,
          Limits.zero_comp, neg_zero, add_zero, zero_add]
        have hinlΦ : (mappingCone.inl f).v (p + 1) p (by omega) ≫ Φ.f p =
            g.f (p + 1) ≫ (mappingCone.inl k).v (p + 1) p (by omega) := by
          simp [Φ, mappingCone.map]
        rw [reassoc_of% hinlΦ, mappingCone.inl_v_snd_v_assoc, Limits.zero_comp, Limits.comp_zero,
          add_zero]
      · simp only [Cochain.add_v, Cochain.neg_v,
          Cochain.comp_v _ _ (add_zero (-1)) p (p - 1) (p - 1) (by omega) (add_zero _),
          Cochain.comp_v _ _ (zero_add (-1)) p p (p - 1) (add_zero p) (by omega),
          Cochain.comp_v _ _ (add_zero 0) p p p (add_zero p) (add_zero p),
          Cochain.comp_v _ _ (by omega : (1 : ℤ) + (-2) = -1) p (p + 1) (p - 1) rfl (by omega),
          Cochain.comp_v _ _ (by omega : (-1 : ℤ) + (-1) = -2) (p + 1) p (p - 1) (by omega)
            (by omega),
          Cochain.comp_v _ _ (add_zero 1) p (p + 1) (p + 1) rfl (add_zero _),
          Cochain.rightShift_v _ 1 (-1) (neg_add_cancel 1) p (p - 1) (by omega) p (by omega),
          Cochain.ofHom_v, HomologicalComplex.id_f, Category.comp_id, Preadditive.comp_add,
          Preadditive.comp_neg, Preadditive.neg_comp, Category.assoc, mappingCone.inr_f_fst_v_assoc,
          mappingCone.inr_f_snd_v_assoc, Limits.zero_comp, add_zero]
        have hinrΦ : (mappingCone.inr f).f p ≫ Φ.f p = h.f p ≫ (mappingCone.inr k).f p := by
          simpa using congrArg (fun m ↦ m.f p) (show mappingCone.inr f ≫ Φ =
            h ≫ mappingCone.inr k by simp [Φ, mappingCone.map])
        have hinlΦ : (mappingCone.inl f).v p (p - 1) (by omega) ≫ Φ.f (p - 1) =
            g.f p ≫ (mappingCone.inl k).v p (p - 1) (by omega) := by
          simp [Φ, mappingCone.map]
        rw [HomologicalComplex.comp_f Φ (mappingCone.inr Φ), reassoc_of% hinrΦ,
          mappingCone.inr_f_snd_v_assoc, reassoc_of% hinlΦ, squareContractionInv,
          mappingCone.lift_f _ _ _ _ (p - 1) p (by omega)]
        simp only [Cocycle.coe_neg, Cocycle.leftShift_coe, Cocycle.ofHom_coe, Cochain.neg_v,
          Cochain.leftShift_v _ 1 1 (zero_add 1) (p - 1) p (by omega) p (add_zero p),
          Cochain.leftShift_v _ 1 0 (neg_add_cancel 1) (p - 1) (p - 1) (add_zero _) p (by omega),
          Cochain.ofHom_v, Preadditive.comp_add, Preadditive.comp_neg, Preadditive.neg_comp,
          Category.assoc]
        have hsign1 : ((1 : ℤ) * 1 + 1 * (1 - 1) / 2).negOnePow = -1 := by decide
        have hsign0 : ((1 : ℤ) * 0 + 1 * (1 - 1) / 2).negOnePow = 1 := by decide
        rw [hsign1, hsign0, Units.neg_smul, one_smul, one_smul]
        simp only [Preadditive.neg_comp, Preadditive.comp_neg, neg_add, neg_neg,
          Category.assoc, Iso.inv_hom_id_assoc]
        have hB : q_f ≫ f + h ≫ inv (biprod.inr ≫ h) ≫ biprod.inr - u ≫ v = 𝟙 (B₁ ⊞ B₂) := by
          apply biprod.hom_ext'
          · rw [Preadditive.comp_sub, Preadditive.comp_add, Category.comp_id]
            have hdecomp : f = (f ≫ biprod.fst) ≫ biprod.inl + (f ≫ biprod.snd) ≫ biprod.inr := by
              calc f = f ≫ 𝟙 (B₁ ⊞ B₂) := (Category.comp_id f).symm
                _ = f ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) := by rw [biprod.total]
                _ = (f ≫ biprod.fst) ≫ biprod.inl + (f ≫ biprod.snd) ≫ biprod.inr := by
                    rw [Preadditive.comp_add, Category.assoc, Category.assoc]
            have hgk : biprod.inl ≫ u ≫ v =
                inv (f ≫ biprod.fst) ≫ f ≫ h ≫ inv (biprod.inr ≫ h) ≫
                  (biprod.inr : B₂ ⟶ B₁ ⊞ B₂) := by
              simp only [u, q_f, v, Category.assoc, biprod.inl_fst_assoc, reassoc_of% hsq]
            have hgk' : inv (f ≫ biprod.fst) ≫ f ≫ h ≫ inv (biprod.inr ≫ h) ≫
                  (biprod.inr : B₂ ⟶ B₁ ⊞ B₂) =
                biprod.inl ≫ h ≫ inv (biprod.inr ≫ h) ≫ (biprod.inr : B₂ ⟶ B₁ ⊞ B₂) +
                  inv (f ≫ biprod.fst) ≫ (f ≫ biprod.snd) ≫ (biprod.inr : B₂ ⟶ B₁ ⊞ B₂) := by
              calc inv (f ≫ biprod.fst) ≫ f ≫ h ≫ inv (biprod.inr ≫ h) ≫ biprod.inr
                _ = inv (f ≫ biprod.fst) ≫
                      ((f ≫ biprod.fst) ≫ biprod.inl + (f ≫ biprod.snd) ≫ biprod.inr) ≫
                      h ≫ inv (biprod.inr ≫ h) ≫ biprod.inr := by
                    rw [← hdecomp]
                _ = biprod.inl ≫ h ≫ inv (biprod.inr ≫ h) ≫ biprod.inr +
                      inv (f ≫ biprod.fst) ≫ (f ≫ biprod.snd) ≫ biprod.inr := by
                    rw [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
                      ← Category.assoc _ (f ≫ biprod.fst), IsIso.inv_hom_id, Category.id_comp,
                      Category.assoc, Category.assoc, ← Category.assoc biprod.inr h,
                      IsIso.hom_inv_id_assoc, ← Category.assoc f biprod.snd]
            have hqf : biprod.inl ≫ q_f ≫ f =
                biprod.inl + inv (f ≫ biprod.fst) ≫ (f ≫ biprod.snd) ≫ biprod.inr := by
              calc biprod.inl ≫ q_f ≫ f
                _ = inv (f ≫ biprod.fst) ≫ f := by simp [q_f]
                _ = inv (f ≫ biprod.fst) ≫
                      ((f ≫ biprod.fst) ≫ biprod.inl + (f ≫ biprod.snd) ≫ biprod.inr) := by
                    rw [← hdecomp]
                _ = biprod.inl + inv (f ≫ biprod.fst) ≫ (f ≫ biprod.snd) ≫ biprod.inr := by
                    rw [Preadditive.comp_add, ← Category.assoc _ (f ≫ biprod.fst),
                      IsIso.inv_hom_id, Category.id_comp, Category.assoc]
            rw [hqf, hgk, hgk']
            abel
          · simp [q_f, u, ← Category.assoc biprod.inr h]
        trans (q_f ≫ f + h ≫ inv (biprod.inr ≫ h) ≫ biprod.inr - u ≫ v).f p ≫
            (mappingCone.inr f).f p ≫ (mappingCone.inl Φ).v p (p - 1) (by omega)
        · rw [hB, HomologicalComplex.id_f, Category.id_comp]
        · dsimp only [Φ, u, v, w, q_f]
          simp only [HomologicalComplex.sub_f_apply, HomologicalComplex.add_f_apply,
            HomologicalComplex.comp_f, Preadditive.sub_comp, Preadditive.add_comp, Category.assoc]
          abel
    · rw [Category.comp_id, ← Category.assoc, inr_comp_squareContractionHom,
        δ_comp ((mappingCone.snd k).comp (Cochain.ofHom w) (add_zero 0)) (mappingCone.inl Φ)
          (zero_add (-1)) (1 : ℤ) (0 : ℤ) (0 : ℤ) (neg_add_cancel (1 : ℤ)) (zero_add 1)
          (neg_add_cancel (1 : ℤ)),
        δ_comp (mappingCone.snd k) (Cochain.ofHom w) (add_zero 0) (1 : ℤ) (1 : ℤ) (1 : ℤ)
          (zero_add 1) (zero_add 1) (zero_add 1),
        mappingCone.δ_snd, δ_ofHom, Cochain.comp_zero, zero_add, Int.negOnePow_zero, one_smul,
        Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul, Cochain.neg_comp,
        Cochain.neg_comp, neg_neg, mappingCone.δ_inl,
        Cochain.comp_assoc (mappingCone.fst k).1 _ _ (add_zero 1) (zero_add 0) (add_zero 1),
        ← Cochain.ofHom_comp, hkw,
        Cochain.comp_assoc (mappingCone.snd k) _ _ (add_zero 0) (zero_add 0) (add_zero 0),
        ← Cochain.ofHom_comp, ← Category.assoc w Φ, hwΦ]
      apply Cochain.ext
      intro p q hpq
      have hqp : p = q := by omega
      subst hqp
      rw [mappingCone.ext_from_iff k (p + 1) p rfl]
      constructor
      · simp only [Cochain.add_v,
          Cochain.comp_v _ _ (add_neg_cancel (1 : ℤ)) p (p + 1) p rfl (by omega),
          Cochain.comp_v _ _ (add_zero 1) p (p + 1) (p + 1) rfl (add_zero _),
          Cochain.comp_v _ _ (add_zero 0) p p p (add_zero p) (add_zero p),
          Cochain.ofHom_v, HomologicalComplex.comp_f, Preadditive.comp_add, Category.assoc,
          mappingCone.inl_v_fst_v_assoc, mappingCone.inl_v_snd_v_assoc,
          Limits.zero_comp, zero_add]
        dsimp only [Φ]
        rw [← Category.assoc ((mappingCone.inl k).v (p + 1) p (by omega))]
        erw [mappingCone.inl_v_triangle_mor₃_f k (p + 1) p (by omega)]
        rw [squareContractionInv, mappingCone.lift_f _ _ _ _ p (p + 1) rfl]
        simp only [Cocycle.coe_neg, Cocycle.leftShift_coe, Cocycle.ofHom_coe, Cochain.neg_v,
          Cochain.leftShift_v _ 1 1 (zero_add 1) p (p + 1) rfl (p + 1) (add_zero _),
          Cochain.leftShift_v _ 1 0 (neg_add_cancel 1) p p (add_zero p) (p + 1) (by omega),
          Cochain.ofHom_v, Preadditive.neg_comp, Preadditive.comp_add, Preadditive.comp_neg,
          neg_neg, Category.assoc]
        have hsign1 : ((1 : ℤ) * 1 + 1 * (1 - 1) / 2).negOnePow = -1 := by decide
        have hsign0 : ((1 : ℤ) * 0 + 1 * (1 - 1) / 2).negOnePow = 1 := by decide
        rw [hsign1, hsign0, Units.neg_smul, one_smul, one_smul]
        simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc,
          Iso.inv_hom_id_assoc, v, HomologicalComplex.comp_f]
        abel
      · simp only [Cochain.add_v,
          Cochain.comp_v _ _ (add_neg_cancel (1 : ℤ)) p (p + 1) p rfl (by omega),
          Cochain.comp_v _ _ (add_zero 1) p (p + 1) (p + 1) rfl (add_zero _),
          Cochain.comp_v _ _ (add_zero 0) p p p (add_zero p) (add_zero p),
          Cochain.ofHom_v, HomologicalComplex.comp_f, Preadditive.comp_add, Category.assoc,
          mappingCone.inr_f_fst_v_assoc, mappingCone.inr_f_snd_v_assoc,
          Limits.zero_comp]
        have hzero : (mappingCone.inr k).f p ≫ (mappingCone.triangle k).mor₃.f p = 0 := by
          simp [← HomologicalComplex.comp_f, mappingCone.inr_triangleδ]
        simp [reassoc_of% hzero]

@[simp]
theorem squareContractionHomotopyEquiv_hom {A B₁ B₂ C' D : CochainComplex C ℤ}
    (f : A ⟶ B₁ ⊞ B₂) (g : A ⟶ C') (h : B₁ ⊞ B₂ ⟶ D) (k : C' ⟶ D)
    (hsq : f ≫ h = g ≫ k) [IsIso (f ≫ biprod.fst)] [IsIso (biprod.inr ≫ h)] :
    (squareContractionHomotopyEquiv f g h k hsq).hom = squareContractionHom f g h k hsq := by
  simp [squareContractionHomotopyEquiv]

@[simp]
theorem squareContractionHomotopyEquiv_inv {A B₁ B₂ C' D : CochainComplex C ℤ}
    (f : A ⟶ B₁ ⊞ B₂) (g : A ⟶ C') (h : B₁ ⊞ B₂ ⟶ D) (k : C' ⟶ D)
    (hsq : f ≫ h = g ≫ k) [IsIso (f ≫ biprod.fst)] [IsIso (biprod.inr ≫ h)] :
    (squareContractionHomotopyEquiv f g h k hsq).inv = squareContractionInv f g h k hsq := by
  simp [squareContractionHomotopyEquiv]

end SquareContraction

end PaperLib.KhovanovReidemeister
