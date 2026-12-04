/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.Khovanov.Reidemeister.GaussianElimination
public import TauCeti.Algebra.Homology.Cube.MappingCone

/-!
# Homological Algebra for Reidemeister III Invariance

This module proves the pure homological algebra underlying Bar-Natan's proof of Reidemeister III
invariance for Khovanov homology:

- `cubeComplexMappingConeIsoAt_naturality`: naturality of `Functor.cubeComplexMappingConeIsoAt`
  with respect to a morphism of `(n + 1)`-cubes.
- `twoFaceMappingConeIso` and `twoFaceMappingConeIso_naturality`: canonical identification of an
  `(n + 2)`-cube complex shifted by `2` with the double mapping cone of its four `n`-cube corners.
- `r3RightContractionIso`: given two triple mapping cones `Cone(Φ : A ⟶ B)` and
  `Cone(Φ' : A' ⟶ B')` where `B` and `B'` are contractible 2×2 clasp squares with common target `T`,
  `A` is transposed-isomorphic to `A'`, and the two Bar-Natan corner equations hold, we have
  `Cone(Φ) ≅ Cone(Φ')` in `HomotopyCategory`.
- `r3LeftContractionIso`: exact dual for `Cone(Φ : B ⟶ A)` and `Cone(Φ' : B' ⟶ A')`.

## References

- D. Bar-Natan, *Khovanov's homology for tangles and cobordisms*, Geom. Topol. **9** (2005),
  1443–1499, §4.3.
- D. Bar-Natan, *Fast Khovanov homology computations*, J. Knot Theory Ramifications **16** (2007),
  no. 3, 243–255, Lemma 4.2.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CochainComplex HomologicalComplex HomComplex Finset

namespace PaperLib.KhovanovReidemeister

section CubeSplitting

variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]

attribute [local instance] CategoryTheory.Limits.hasBinaryBiproducts_of_finite_biproducts

/-- Natural transformation on the `0`-face at `c` induced by a morphism of cubes `α : F ⟶ G`. -/
def cubeFaceZeroAtMap {n : ℕ} {F G : Finset (Fin (n + 1)) ⥤ C} (α : F ⟶ G) (c : Fin (n + 1)) :
    F.cubeFaceZeroAt c ⟶ G.cubeFaceZeroAt c :=
  Functor.whiskerLeft _ α

/-- Natural transformation on the `1`-face at `c` induced by a morphism of cubes `α : F ⟶ G`. -/
def cubeFaceOneAtMap {n : ℕ} {F G : Finset (Fin (n + 1)) ⥤ C} (α : F ⟶ G) (c : Fin (n + 1)) :
    F.cubeFaceOneAt c ⟶ G.cubeFaceOneAt c :=
  Functor.whiskerLeft _ α

omit [Preadditive C] [HasFiniteBiproducts C] in
@[simp] theorem cubeFaceZeroAtMap_app {n : ℕ} {F G : Finset (Fin (n + 1)) ⥤ C} (α : F ⟶ G)
    (c : Fin (n + 1)) (S : Finset (Fin n)) :
    (cubeFaceZeroAtMap α c).app S = α.app (S.map c.succAboveEmb) := by rfl

omit [Preadditive C] [HasFiniteBiproducts C] in
@[simp] theorem cubeFaceOneAtMap_app {n : ℕ} {F G : Finset (Fin (n + 1)) ⥤ C} (α : F ⟶ G)
    (c : Fin (n + 1)) (S : Finset (Fin n)) :
    (cubeFaceOneAtMap α c).app S = α.app (insert c (S.map c.succAboveEmb)) := by rfl

omit [Preadditive C] [HasFiniteBiproducts C] in
theorem cubeFaceZeroAtMap_comp_cubeFaceMapAt {n : ℕ} {F G : Finset (Fin (n + 1)) ⥤ C}
    (α : F ⟶ G) (c : Fin (n + 1)) :
    F.cubeFaceMapAt c ≫ cubeFaceOneAtMap α c = cubeFaceZeroAtMap α c ≫ G.cubeFaceMapAt c := by
  ext S
  simp [cubeFaceZeroAtMap, cubeFaceOneAtMap]

/-- Naturality of `Functor.cubeComplexMappingConeIsoAt` with respect to a natural transformation
`α : F ⟶ G` of `(n + 1)`-cubes. -/
theorem cubeComplexMappingConeIsoAt_naturality {n : ℕ} {F G : Finset (Fin (n + 1)) ⥤ C}
    (α : F ⟶ G) (c : Fin (n + 1)) :
    mappingCone.map (NatTrans.cubeComplexMap (F.cubeFaceMapAt c))
      (NatTrans.cubeComplexMap (G.cubeFaceMapAt c))
      (NatTrans.cubeComplexMap (cubeFaceZeroAtMap α c))
      (NatTrans.cubeComplexMap (cubeFaceOneAtMap α c))
      (by simp only [← NatTrans.cubeComplexMap_comp, cubeFaceZeroAtMap_comp_cubeFaceMapAt]) ≫
      (G.cubeComplexMappingConeIsoAt c).hom =
      (F.cubeComplexMappingConeIsoAt c).hom ≫
        (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ)).map
          (NatTrans.cubeComplexMap α) := by
  ext p
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    mappingCone.ext_from_iff _ (p + 1) p rfl]
  constructor
  · apply (F.cubeFaceZeroAt c).cubeComplex_hom_ext
    intro S
    rw [mappingCone.inl_v_map_f_assoc,
      ← Category.assoc ((F.cubeFaceZeroAt c).cubeComplexι S),
      NatTrans.ι_cubeComplexMap_f, Category.assoc,
      Functor.inl_v_cubeComplexMappingConeIsoAt_hom_f,
      Functor.inl_v_cubeComplexMappingConeIsoAt_hom_f_assoc]
    simp only [CochainComplex.shiftFunctor_map_f', cubeFaceZeroAtMap, Functor.whiskerLeft_app]
    exact (NatTrans.ι_cubeComplexMap_f α ⟨S.1.map c.succAboveEmb, by simp [S.2]⟩).symm
  · apply (F.cubeFaceOneAt c).cubeComplex_hom_ext
    intro S
    rw [mappingCone.inr_f_map_f_assoc,
      ← Category.assoc ((F.cubeFaceOneAt c).cubeComplexι S),
      NatTrans.ι_cubeComplexMap_f, Category.assoc,
      Functor.inr_f_cubeComplexMappingConeIsoAt_hom_f,
      Functor.inr_f_cubeComplexMappingConeIsoAt_hom_f_assoc]
    simp only [CochainComplex.shiftFunctor_map_f', cubeFaceOneAtMap, Functor.whiskerLeft_app,
      Preadditive.comp_neg, Preadditive.neg_comp, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    congr 2
    exact (NatTrans.ι_cubeComplexMap_f α
      ⟨insert c (S.1.map c.succAboveEmb), by simp [S.2]⟩).symm

/-- For an `(n + 2)`-cube `F`, the four `n`-cube corners along `Fin.last (n + 1)` and `Fin.last n`
form a commutative square of `n`-cube complexes. -/
theorem twoFaceCubeSquare_comm {n : ℕ} (F : Finset (Fin (n + 2)) ⥤ C) :
    NatTrans.cubeComplexMap ((F.cubeFaceZeroAt (Fin.last (n + 1))).cubeFaceMapAt (Fin.last n)) ≫
      NatTrans.cubeComplexMap
        (cubeFaceOneAtMap (F.cubeFaceMapAt (Fin.last (n + 1))) (Fin.last n)) =
    NatTrans.cubeComplexMap
      (cubeFaceZeroAtMap (F.cubeFaceMapAt (Fin.last (n + 1))) (Fin.last n)) ≫
      NatTrans.cubeComplexMap
        ((F.cubeFaceOneAt (Fin.last (n + 1))).cubeFaceMapAt (Fin.last n)) := by
  simp only [← NatTrans.cubeComplexMap_comp, cubeFaceZeroAtMap_comp_cubeFaceMapAt]

/-- Canonical isomorphism identifying the double mapping cone of an `(n + 2)`-cube `F` (split along
`Fin.last (n + 1)` and then `Fin.last n`) with `F.cubeComplex⟦2⟧`. -/
def twoFaceMappingConeIso {n : ℕ} (F : Finset (Fin (n + 2)) ⥤ C) :
    mappingCone (mappingCone.map
      (NatTrans.cubeComplexMap ((F.cubeFaceZeroAt (Fin.last (n + 1))).cubeFaceMapAt (Fin.last n)))
      (NatTrans.cubeComplexMap ((F.cubeFaceOneAt (Fin.last (n + 1))).cubeFaceMapAt (Fin.last n)))
      (NatTrans.cubeComplexMap
        (cubeFaceZeroAtMap (F.cubeFaceMapAt (Fin.last (n + 1))) (Fin.last n)))
      (NatTrans.cubeComplexMap
        (cubeFaceOneAtMap (F.cubeFaceMapAt (Fin.last (n + 1))) (Fin.last n)))
      (twoFaceCubeSquare_comm F)) ≅
      F.cubeComplex⟦(2 : ℤ)⟧ :=
  mappingCone.mapIso
      ((F.cubeFaceZeroAt (Fin.last (n + 1))).cubeComplexMappingConeIsoAt (Fin.last n))
      ((F.cubeFaceOneAt (Fin.last (n + 1))).cubeComplexMappingConeIsoAt (Fin.last n))
      (cubeComplexMappingConeIsoAt_naturality (F.cubeFaceMapAt (Fin.last (n + 1))) (Fin.last n)) ≪≫
    (mappingCone.shiftIso (NatTrans.cubeComplexMap (F.cubeFaceMapAt (Fin.last (n + 1)))) 1).symm ≪≫
    (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ)).mapIso
      (F.cubeComplexMappingConeIsoAt (Fin.last (n + 1))) ≪≫
    (shiftFunctorAdd (CochainComplex C ℤ) (1 : ℤ) (1 : ℤ)).symm.app F.cubeComplex ≪≫
    eqToIso (congrArg (fun k : ℤ ↦ F.cubeComplex⟦k⟧) (by norm_num))

/-- The double mapping cone map induced by a morphism `α : F ⟶ G` of `(n + 2)`-cubes. -/
def twoFaceDoubleConeMap {n : ℕ} {F G : Finset (Fin (n + 2)) ⥤ C} (α : F ⟶ G) :
    mappingCone (mappingCone.map
      (NatTrans.cubeComplexMap ((F.cubeFaceZeroAt (Fin.last (n + 1))).cubeFaceMapAt (Fin.last n)))
      (NatTrans.cubeComplexMap ((F.cubeFaceOneAt (Fin.last (n + 1))).cubeFaceMapAt (Fin.last n)))
      (NatTrans.cubeComplexMap
        (cubeFaceZeroAtMap (F.cubeFaceMapAt (Fin.last (n + 1))) (Fin.last n)))
      (NatTrans.cubeComplexMap
        (cubeFaceOneAtMap (F.cubeFaceMapAt (Fin.last (n + 1))) (Fin.last n)))
      (twoFaceCubeSquare_comm F)) ⟶
    mappingCone (mappingCone.map
      (NatTrans.cubeComplexMap ((G.cubeFaceZeroAt (Fin.last (n + 1))).cubeFaceMapAt (Fin.last n)))
      (NatTrans.cubeComplexMap ((G.cubeFaceOneAt (Fin.last (n + 1))).cubeFaceMapAt (Fin.last n)))
      (NatTrans.cubeComplexMap
        (cubeFaceZeroAtMap (G.cubeFaceMapAt (Fin.last (n + 1))) (Fin.last n)))
      (NatTrans.cubeComplexMap
        (cubeFaceOneAtMap (G.cubeFaceMapAt (Fin.last (n + 1))) (Fin.last n)))
      (twoFaceCubeSquare_comm G)) :=
  mappingCone.map _ _
    (mappingCone.map _ _
      (NatTrans.cubeComplexMap (cubeFaceZeroAtMap (cubeFaceZeroAtMap α (Fin.last (n + 1)))
        (Fin.last n)))
      (NatTrans.cubeComplexMap (cubeFaceOneAtMap (cubeFaceZeroAtMap α (Fin.last (n + 1)))
        (Fin.last n)))
      (by simp only [← NatTrans.cubeComplexMap_comp, cubeFaceZeroAtMap_comp_cubeFaceMapAt]))
    (mappingCone.map _ _
      (NatTrans.cubeComplexMap (cubeFaceZeroAtMap (cubeFaceOneAtMap α (Fin.last (n + 1)))
        (Fin.last n)))
      (NatTrans.cubeComplexMap (cubeFaceOneAtMap (cubeFaceOneAtMap α (Fin.last (n + 1)))
        (Fin.last n)))
      (by simp only [← NatTrans.cubeComplexMap_comp, cubeFaceZeroAtMap_comp_cubeFaceMapAt]))
    (by
      ext p
      rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
        mappingCone.ext_from_iff _ (p + 1) p rfl]
      constructor
      · rw [mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f,
          mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f]
        have hnat : cubeFaceZeroAtMap (F.cubeFaceMapAt (Fin.last (n + 1))) (Fin.last n) ≫
            cubeFaceZeroAtMap (cubeFaceOneAtMap α (Fin.last (n + 1))) (Fin.last n) =
            cubeFaceZeroAtMap (cubeFaceZeroAtMap α (Fin.last (n + 1))) (Fin.last n) ≫
            cubeFaceZeroAtMap (G.cubeFaceMapAt (Fin.last (n + 1))) (Fin.last n) := by
          ext S
          simp [cubeFaceZeroAtMap, cubeFaceOneAtMap]
        have hmap := congrArg (fun φ ↦ (NatTrans.cubeComplexMap φ).f (p + 1)) hnat
        simp only [NatTrans.cubeComplexMap_comp, HomologicalComplex.comp_f] at hmap
        rw [reassoc_of% hmap]
      · rw [mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f,
          mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f]
        have hnat : cubeFaceOneAtMap (F.cubeFaceMapAt (Fin.last (n + 1))) (Fin.last n) ≫
            cubeFaceOneAtMap (cubeFaceOneAtMap α (Fin.last (n + 1))) (Fin.last n) =
            cubeFaceOneAtMap (cubeFaceZeroAtMap α (Fin.last (n + 1))) (Fin.last n) ≫
            cubeFaceOneAtMap (G.cubeFaceMapAt (Fin.last (n + 1))) (Fin.last n) := by
          ext S
          simp [cubeFaceZeroAtMap, cubeFaceOneAtMap]
        have hmap := congrArg (fun φ ↦ (NatTrans.cubeComplexMap φ).f p) hnat
        simp only [NatTrans.cubeComplexMap_comp, HomologicalComplex.comp_f] at hmap
        rw [reassoc_of% hmap])

/-- Unfolding equation for `twoFaceDoubleConeMap`. -/
theorem twoFaceDoubleConeMap_eq {n : ℕ} {F G : Finset (Fin (n + 2)) ⥤ C} (α : F ⟶ G) {h1 h2 h3} :
    twoFaceDoubleConeMap α = mappingCone.map _ _
      (mappingCone.map _ _
        (NatTrans.cubeComplexMap (cubeFaceZeroAtMap (cubeFaceZeroAtMap α (Fin.last (n + 1)))
          (Fin.last n)))
        (NatTrans.cubeComplexMap (cubeFaceOneAtMap (cubeFaceZeroAtMap α (Fin.last (n + 1)))
          (Fin.last n))) h1)
      (mappingCone.map _ _
        (NatTrans.cubeComplexMap (cubeFaceZeroAtMap (cubeFaceOneAtMap α (Fin.last (n + 1)))
          (Fin.last n)))
        (NatTrans.cubeComplexMap (cubeFaceOneAtMap (cubeFaceOneAtMap α (Fin.last (n + 1)))
          (Fin.last n))) h2) h3 := by rfl

/-- Naturality of `twoFaceMappingConeIso` with respect to a morphism `α : F ⟶ G` of
`(n + 2)`-cubes. -/
theorem twoFaceMappingConeIso_naturality {n : ℕ} {F G : Finset (Fin (n + 2)) ⥤ C} (α : F ⟶ G) :
    twoFaceDoubleConeMap α ≫ (twoFaceMappingConeIso G).hom =
      (twoFaceMappingConeIso F).hom ≫
        (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (2 : ℤ)).map
          (NatTrans.cubeComplexMap α) := by
  dsimp only [twoFaceMappingConeIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  have h1 :
      twoFaceDoubleConeMap α ≫
        (mappingCone.mapIso
          ((G.cubeFaceZeroAt (Fin.last (n + 1))).cubeComplexMappingConeIsoAt (Fin.last n))
          ((G.cubeFaceOneAt (Fin.last (n + 1))).cubeComplexMappingConeIsoAt (Fin.last n))
          (cubeComplexMappingConeIsoAt_naturality
            (G.cubeFaceMapAt (Fin.last (n + 1))) (Fin.last n))).hom =
      (mappingCone.mapIso
          ((F.cubeFaceZeroAt (Fin.last (n + 1))).cubeComplexMappingConeIsoAt (Fin.last n))
          ((F.cubeFaceOneAt (Fin.last (n + 1))).cubeComplexMappingConeIsoAt (Fin.last n))
          (cubeComplexMappingConeIsoAt_naturality
            (F.cubeFaceMapAt (Fin.last (n + 1))) (Fin.last n))).hom ≫
        mappingCone.map
          ((CategoryTheory.shiftFunctor _ (1 : ℤ)).map
            (NatTrans.cubeComplexMap (F.cubeFaceMapAt (Fin.last (n + 1)))))
          ((CategoryTheory.shiftFunctor _ (1 : ℤ)).map
            (NatTrans.cubeComplexMap (G.cubeFaceMapAt (Fin.last (n + 1)))))
          ((CategoryTheory.shiftFunctor _ (1 : ℤ)).map
            (NatTrans.cubeComplexMap (cubeFaceZeroAtMap α (Fin.last (n + 1)))))
          ((CategoryTheory.shiftFunctor _ (1 : ℤ)).map
            (NatTrans.cubeComplexMap (cubeFaceOneAtMap α (Fin.last (n + 1)))))
          (by
            simp only [← Functor.map_comp, ← NatTrans.cubeComplexMap_comp,
              cubeFaceZeroAtMap_comp_cubeFaceMapAt]) := by
    ext p
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      mappingCone.ext_from_iff _ (p + 1) p rfl]
    constructor
    · simp only [twoFaceDoubleConeMap, mappingCone.mapIso_hom]
      rw [mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f,
        mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f]
      have h := congrArg (fun φ ↦ φ.f (p + 1))
        (cubeComplexMappingConeIsoAt_naturality
          (cubeFaceZeroAtMap α (Fin.last (n + 1))) (Fin.last n))
      simp only [HomologicalComplex.comp_f] at h
      rw [reassoc_of% h]
    · simp only [twoFaceDoubleConeMap, mappingCone.mapIso_hom]
      rw [mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f,
        mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f]
      have h := congrArg (fun φ ↦ φ.f p)
        (cubeComplexMappingConeIsoAt_naturality
          (cubeFaceOneAtMap α (Fin.last (n + 1))) (Fin.last n))
      simp only [HomologicalComplex.comp_f] at h
      rw [reassoc_of% h]
  have h2 :
      mappingCone.map
          ((CategoryTheory.shiftFunctor _ (1 : ℤ)).map
            (NatTrans.cubeComplexMap (F.cubeFaceMapAt (Fin.last (n + 1)))))
          ((CategoryTheory.shiftFunctor _ (1 : ℤ)).map
            (NatTrans.cubeComplexMap (G.cubeFaceMapAt (Fin.last (n + 1)))))
          ((CategoryTheory.shiftFunctor _ (1 : ℤ)).map
            (NatTrans.cubeComplexMap (cubeFaceZeroAtMap α (Fin.last (n + 1)))))
          ((CategoryTheory.shiftFunctor _ (1 : ℤ)).map
            (NatTrans.cubeComplexMap (cubeFaceOneAtMap α (Fin.last (n + 1)))))
          (by
            simp only [← Functor.map_comp, ← NatTrans.cubeComplexMap_comp,
              cubeFaceZeroAtMap_comp_cubeFaceMapAt]) ≫
        (mappingCone.shiftIso
          (NatTrans.cubeComplexMap (G.cubeFaceMapAt (Fin.last (n + 1)))) 1).inv =
      (mappingCone.shiftIso
          (NatTrans.cubeComplexMap (F.cubeFaceMapAt (Fin.last (n + 1)))) 1).inv ≫
        (CategoryTheory.shiftFunctor _ (1 : ℤ)).map
          (mappingCone.map (NatTrans.cubeComplexMap (F.cubeFaceMapAt (Fin.last (n + 1))))
            (NatTrans.cubeComplexMap (G.cubeFaceMapAt (Fin.last (n + 1))))
            (NatTrans.cubeComplexMap (cubeFaceZeroAtMap α (Fin.last (n + 1))))
            (NatTrans.cubeComplexMap (cubeFaceOneAtMap α (Fin.last (n + 1))))
            (by simp only [← NatTrans.cubeComplexMap_comp,
              cubeFaceZeroAtMap_comp_cubeFaceMapAt])) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (mappingCone.shiftIso_hom_naturality _ _ _ _
      (by simp only [← NatTrans.cubeComplexMap_comp, cubeFaceZeroAtMap_comp_cubeFaceMapAt]) 1).symm
  have h3 := congrArg (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ)).map
    (cubeComplexMappingConeIsoAt_naturality α (Fin.last (n + 1)))
  simp only [Functor.map_comp] at h3
  have h4 : (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ)).map
      ((CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ)).map
        (NatTrans.cubeComplexMap α)) ≫
      ((shiftFunctorAdd (CochainComplex C ℤ) (1 : ℤ) (1 : ℤ)).symm.app G.cubeComplex).hom =
      ((shiftFunctorAdd (CochainComplex C ℤ) (1 : ℤ) (1 : ℤ)).symm.app F.cubeComplex).hom ≫
        (CategoryTheory.shiftFunctor (CochainComplex C ℤ) ((1 : ℤ) + 1)).map
          (NatTrans.cubeComplexMap α) :=
    (shiftFunctorAdd (CochainComplex C ℤ) (1 : ℤ) (1 : ℤ)).inv.naturality
      (NatTrans.cubeComplexMap α)
  have h5 :
      (eqToIso (congrArg (fun k : ℤ ↦ F.cubeComplex⟦k⟧) (by norm_num : (1 : ℤ) + 1 = 2))).inv ≫
        (CategoryTheory.shiftFunctor (CochainComplex C ℤ) ((1 : ℤ) + 1)).map
          (NatTrans.cubeComplexMap α) ≫
        (eqToIso (congrArg (fun k : ℤ ↦ G.cubeComplex⟦k⟧) (by norm_num : (1 : ℤ) + 1 = 2))).hom =
      (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (2 : ℤ)).map
        (NatTrans.cubeComplexMap α) := by
    ext p
    simp [eqToIso, CochainComplex.shiftFunctor_map_f']
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3]
  simp only [Category.assoc]
  rw [reassoc_of% h4]
  conv_rhs => rw [← h5]
  simp only [Iso.hom_inv_id_assoc]

end CubeSplitting

section R3Contraction

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

omit [HasZeroObject C] [HasBinaryBiproducts C] in
private lemma shift_map_f_comp_shiftFunctorObjXIso_hom {X Y : CochainComplex C ℤ}
    (f : X ⟶ Y) (p : ℤ) :
    ((CategoryTheory.shiftFunctor _ (1 : ℤ)).map f).f p ≫
      (Y.shiftFunctorObjXIso 1 p (p + 1) rfl).hom =
    (X.shiftFunctorObjXIso 1 p (p + 1) rfl).hom ≫ f.f (p + 1) := by
  simp [CochainComplex.shiftFunctorObjXIso, CochainComplex.shiftFunctor_map_f']

private noncomputable def localTransposeHom {X₁ X₂ Y₁ Y₂ : CochainComplex C ℤ}
    (a : X₁ ⟶ X₂) (b : Y₁ ⟶ Y₂) (u : X₁ ⟶ Y₁) (v : X₂ ⟶ Y₂) (comm : a ≫ v = u ≫ b) :
    mappingCone (mappingCone.map a b u v comm) ⟶
      mappingCone (mappingCone.map u v a b comm.symm) :=
  mappingCone.lift _
    (mappingCone.descCocycle _
      (-(mappingCone.fst a).1.comp (mappingCone.inl u) (add_neg_cancel 1))
      (Cocycle.mk ((mappingCone.fst b).1.comp (Cochain.ofHom (mappingCone.inr u)) (add_zero 1))
        2 (by omega) (by simp [HomComplex.δ_comp_zero_cochain]))
      (zero_add 1) (by
        rw [HomComplex.δ_neg, HomComplex.δ_comp (mappingCone.fst a).1 (mappingCone.inl u) _
          2 0 1 (by omega) rfl (by omega)]
        ext p q hpq
        simp))
    (mappingCone.descCochain _
      ((mappingCone.snd a).comp (mappingCone.inl v) (zero_add _))
      ((mappingCone.snd b).comp (Cochain.ofHom (mappingCone.inr v)) (zero_add 0))
      (neg_add_cancel 1))
    (by
      ext p _ rfl
      simp [mappingCone.ext_from_iff _ (p + 1) p rfl,
        mappingCone.ext_from_iff _ (p + 2) (p + 1) (by omega),
        mappingCone.inl_v_d_assoc _ (p + 1) p (p + 2) (by omega) (by omega),
        mappingCone.inl_v_d _ (p + 1) p (p + 2) (by omega) (by omega),
        mappingCone.inl_v_d_assoc _ (p + 2) (p + 1) (p + 3) (by omega) (by omega),
        Cochain.comp_v _ _ (add_neg_cancel 1) (p + 1) (p + 2) (p + 1) (by omega) (by omega)])

omit [HasZeroObject C] in
private lemma localTransposeHom_comp {X₁ X₂ Y₁ Y₂ : CochainComplex C ℤ}
    (a : X₁ ⟶ X₂) (b : Y₁ ⟶ Y₂) (u : X₁ ⟶ Y₁) (v : X₂ ⟶ Y₂) (comm : a ≫ v = u ≫ b) :
    localTransposeHom a b u v comm ≫ localTransposeHom u v a b comm.symm = 𝟙 _ := by
  ext n
  simp [localTransposeHom, mappingCone.lift_f _ _ _ _ n (n + 1) rfl,
    mappingCone.ext_from_iff _ (n + 1) n rfl,
    Cochain.comp_v _ _ (add_neg_cancel 1) (n + 1) (n + 2) (n + 1) (by omega) (by omega),
    mappingCone.ext_from_iff _ (n + 2) (n + 1) (by omega)]

private noncomputable def localTransposeIso {X₁ X₂ Y₁ Y₂ : CochainComplex C ℤ}
    (a : X₁ ⟶ X₂) (b : Y₁ ⟶ Y₂) (u : X₁ ⟶ Y₁) (v : X₂ ⟶ Y₂) (comm : a ≫ v = u ≫ b) :
    mappingCone (mappingCone.map a b u v comm) ≅
      mappingCone (mappingCone.map u v a b comm.symm) where
  hom := localTransposeHom a b u v comm
  inv := localTransposeHom u v a b comm.symm
  hom_inv_id := localTransposeHom_comp a b u v comm
  inv_hom_id := localTransposeHom_comp u v a b comm.symm

/-- **Bar-Natan R3 Cone Cancellation (right contraction, `t_iso = true`)**:
Given two triple mapping cones `Cone(Φ : Cone(A) ⟶ Cone(B))` and
`Cone(Φ' : Cone(A') ⟶ Cone(B'))` where `B` and `B'` are contractible 2×2 clasp squares with
isomorphic surviving corners `eT : B₁₀ ≅ B'₁₀`, `A` is transposed-isomorphic to `A'`, and the
two Bar-Natan corner equations hold, we have `Cone(Φ) ≅ Cone(Φ')` in `HomotopyCategory`. -/
def r3RightContractionIso
    {A00 A01 A10 A11 B00 B1 B2 T B11 : CochainComplex C ℤ}
    {A00' A01' A10' A11' B00' B1' B2' T' B11' : CochainComplex C ℤ}
    {fA : A00 ⟶ A01} {gA : A00 ⟶ A10} {hA : A01 ⟶ A11} {kA : A10 ⟶ A11}
    (hsqA : fA ≫ hA = gA ≫ kA)
    {fB : B00 ⟶ B1 ⊞ B2} {gB : B00 ⟶ T} {hB : B1 ⊞ B2 ⟶ B11} {kB : T ⟶ B11}
    (hsqB : fB ≫ hB = gB ≫ kB)
    [IsIso (fB ≫ biprod.fst)] [IsIso (biprod.inr ≫ hB)]
    {φ00 : A00 ⟶ B00} {φ01 : A01 ⟶ B1 ⊞ B2} {φ10 : A10 ⟶ T} {φ11 : A11 ⟶ B11}
    (hφf : fA ≫ φ01 = φ00 ≫ fB) (hφk : kA ≫ φ11 = φ10 ≫ kB)
    (hφg : gA ≫ φ10 = φ00 ≫ gB) (hφh : hA ≫ φ11 = φ01 ≫ hB)
    {fA' : A00' ⟶ A01'} {gA' : A00' ⟶ A10'} {hA' : A01' ⟶ A11'} {kA' : A10' ⟶ A11'}
    (hsqA' : fA' ≫ hA' = gA' ≫ kA')
    {fB' : B00' ⟶ B1' ⊞ B2'} {gB' : B00' ⟶ T'} {hB' : B1' ⊞ B2' ⟶ B11'} {kB' : T' ⟶ B11'}
    (hsqB' : fB' ≫ hB' = gB' ≫ kB')
    [IsIso (fB' ≫ biprod.fst)] [IsIso (biprod.inr ≫ hB')]
    {φ00' : A00' ⟶ B00'} {φ01' : A01' ⟶ B1' ⊞ B2'} {φ10' : A10' ⟶ T'} {φ11' : A11' ⟶ B11'}
    (hφf' : fA' ≫ φ01' = φ00' ≫ fB') (hφk' : kA' ≫ φ11' = φ10' ≫ kB')
    (hφg' : gA' ≫ φ10' = φ00' ≫ gB') (hφh' : hA' ≫ φ11' = φ01' ≫ hB')
    (e00 : A00 ≅ A00') (e01 : A01 ≅ A10') (e10 : A10 ≅ A01') (e11 : A11 ≅ A11')
    (hef : fA ≫ e01.hom = e00.hom ≫ gA') (heg : gA ≫ e10.hom = e00.hom ≫ fA')
    (heh : hA ≫ e11.hom = e01.hom ≫ kA') (hek : kA ≫ e11.hom = e10.hom ≫ hA')
    (eT : T ≅ T')
    (hBN1 : φ01 ≫ biprod.fst ≫ inv (fB ≫ biprod.fst) ≫ gB ≫ eT.hom = e01.hom ≫ φ10')
    (hBN2 : φ10 ≫ eT.hom = e10.hom ≫ φ01' ≫ biprod.fst ≫ inv (fB' ≫ biprod.fst) ≫ gB') :
    let Φ := mappingCone.map (mappingCone.map fA kA gA hA hsqA)
      (mappingCone.map fB kB gB hB hsqB)
      (mappingCone.map fA fB φ00 φ01 hφf)
      (mappingCone.map kA kB φ10 φ11 hφk)
      (by
        ext p
        rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
          mappingCone.ext_from_iff _ (p + 1) p rfl]
        constructor
        · rw [mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f,
            mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f]
          have := congrArg (fun x ↦ x.f (p + 1)) hφg
          simp only [HomologicalComplex.comp_f] at this
          rw [reassoc_of% this]
        · rw [mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f,
            mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f]
          have := congrArg (fun x ↦ x.f p) hφh
          simp only [HomologicalComplex.comp_f] at this
          rw [reassoc_of% this])
    let Φ' := mappingCone.map (mappingCone.map fA' kA' gA' hA' hsqA')
      (mappingCone.map fB' kB' gB' hB' hsqB')
      (mappingCone.map fA' fB' φ00' φ01' hφf')
      (mappingCone.map kA' kB' φ10' φ11' hφk')
      (by
        ext p
        rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
          mappingCone.ext_from_iff _ (p + 1) p rfl]
        constructor
        · rw [mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f,
            mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f]
          have := congrArg (fun x ↦ x.f (p + 1)) hφg'
          simp only [HomologicalComplex.comp_f] at this
          rw [reassoc_of% this]
        · rw [mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f,
            mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f]
          have := congrArg (fun x ↦ x.f p) hφh'
          simp only [HomologicalComplex.comp_f] at this
          rw [reassoc_of% this])
    (HomotopyCategory.quotient C (.up ℤ)).obj (mappingCone Φ) ≅
      (HomotopyCategory.quotient C (.up ℤ)).obj (mappingCone Φ') := by
  intro Φ Φ'
  let Q := HomotopyCategory.quotient C (.up ℤ)
  let α : mappingCone (mappingCone.map fA kA gA hA hsqA) ≅
      mappingCone (mappingCone.map fA' kA' gA' hA' hsqA') :=
    localTransposeIso fA kA gA hA hsqA ≪≫
      mappingCone.mapIso
        (mappingCone.mapIso e00 e10 heg)
        (mappingCone.mapIso e01 e11 heh)
        (by
          ext p
          rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
            mappingCone.ext_from_iff _ (p + 1) p rfl]
          constructor
          · simp only [mappingCone.mapIso_hom]
            rw [mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f,
              mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f]
            have := congrArg (fun x ↦ x.f (p + 1)) hef
            simp only [HomologicalComplex.comp_f] at this
            rw [reassoc_of% this]
          · simp only [mappingCone.mapIso_hom]
            rw [mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f,
              mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f]
            have := congrArg (fun x ↦ x.f p) hek
            simp only [HomologicalComplex.comp_f] at this
            rw [reassoc_of% this])
  let rB := squareContractionHomotopyEquiv fB gB hB kB hsqB
  let rB' := squareContractionHomotopyEquiv fB' gB' hB' kB' hsqB'
  have hcomm_strict :
      Φ ≫ rB.hom ≫ (CategoryTheory.shiftFunctor _ (1 : ℤ)).map eT.hom =
        α.hom ≫ Φ' ≫ rB'.hom := by
    ext p
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      HomologicalComplex.comp_f, mappingCone.ext_from_iff _ (p + 1) p rfl]
    constructor
    · rw [mappingCone.ext_from_iff fA (p + 2) (p + 1) (by omega)]
      constructor
      · -- A00 component: both sides are 0
        have hlhs :
            (mappingCone.inl fA).v (p + 2) (p + 1) (by omega) ≫
              (mappingCone.inl (mappingCone.map fA kA gA hA hsqA)).v (p + 1) p (by omega) ≫
              Φ.f p ≫ rB.hom.f p = 0 := by
          rw [mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f_assoc]
          have h := congrArg (fun c ↦ c.v (p + 1) p (by omega))
            (inl_comp_squareContractionHom fB gB hB kB hsqB)
          simp only [Cochain.comp_v _ _ (add_zero (-1)) (p + 1) p p (by omega) (add_zero p),
            Cochain.ofHom_v, Cochain.neg_v,
            Cochain.rightShift_v _ 1 (-1) (neg_add_cancel 1)
              (p + 1) p (by omega) (p + 1) (by omega),
            Cochain.comp_v _ _ (add_zero 0) (p + 1) (p + 1) (p + 1) (add_zero _) (add_zero _)] at h
          rw [show rB.hom = squareContractionHom fB gB hB kB hsqB from
            squareContractionHomotopyEquiv_hom fB gB hB kB hsqB]
          rw [h, Preadditive.comp_neg, Preadditive.comp_neg, Category.assoc,
            mappingCone.inl_v_snd_v_assoc, Limits.zero_comp, Limits.comp_zero, neg_zero]
        have hrhs :
            (mappingCone.inl fA).v (p + 2) (p + 1) (by omega) ≫
              (mappingCone.inl (mappingCone.map fA kA gA hA hsqA)).v (p + 1) p (by omega) ≫
              α.hom.f p ≫ Φ'.f p ≫ rB'.hom.f p = 0 := by
          dsimp only [α, Iso.trans_hom, localTransposeIso]
          simp only [HomologicalComplex.comp_f, Category.assoc, mappingCone.mapIso_hom]
          rw [localTransposeHom, mappingCone.lift_f _ _ _ _ p (p + 1) rfl]
          simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
            mappingCone.descCocycle_coe, mappingCone.inl_v_descCochain_v_assoc, Cochain.neg_v,
            Cochain.comp_v _ _ (add_neg_cancel 1) (p + 1) (p + 2) (p + 1) (by omega) (by omega),
            Cochain.comp_v _ _ (zero_add (-1)) (p + 1) (p + 1) p (add_zero _) (by omega),
            mappingCone.inl_v_fst_v_assoc, mappingCone.inl_v_snd_v_assoc, Limits.zero_comp,
            Preadditive.comp_neg, Preadditive.neg_comp, add_zero]
          rw [mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f_assoc,
            mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f_assoc]
          have h := congrArg (fun c ↦ c.v (p + 1) p (by omega))
            (inl_comp_squareContractionHom fB' gB' hB' kB' hsqB')
          simp only [Cochain.comp_v _ _ (add_zero (-1)) (p + 1) p p (by omega) (add_zero p),
            Cochain.ofHom_v, Cochain.neg_v,
            Cochain.rightShift_v _ 1 (-1) (neg_add_cancel 1)
              (p + 1) p (by omega) (p + 1) (by omega),
            Cochain.comp_v _ _ (add_zero 0) (p + 1) (p + 1) (p + 1) (add_zero _) (add_zero _)] at h
          rw [show rB'.hom = squareContractionHom fB' gB' hB' kB' hsqB' from
            squareContractionHomotopyEquiv_hom fB' gB' hB' kB' hsqB']
          rw [h, Preadditive.comp_neg, Preadditive.comp_neg, Category.assoc,
            mappingCone.inl_v_snd_v_assoc, Limits.zero_comp, Limits.comp_zero, neg_zero,
            Limits.comp_zero, neg_zero]
        rw [← Category.assoc _ _ (((CategoryTheory.shiftFunctor _ (1 : ℤ)).map eT.hom).f p),
          ← Category.assoc _ _ (((CategoryTheory.shiftFunctor _ (1 : ℤ)).map eT.hom).f p),
          ← Category.assoc _ _ (((CategoryTheory.shiftFunctor _ (1 : ℤ)).map eT.hom).f p),
          hlhs, Limits.zero_comp, hrhs]
      · -- A01 component: matches via hBN1
        have hlhs :
            (mappingCone.inr fA).f (p + 1) ≫
              (mappingCone.inl (mappingCone.map fA kA gA hA hsqA)).v (p + 1) p (by omega) ≫
              Φ.f p ≫ rB.hom.f p ≫
              ((CategoryTheory.shiftFunctor _ (1 : ℤ)).map eT.hom).f p =
            -((φ01 ≫ biprod.fst ≫ inv (fB ≫ biprod.fst) ≫ gB ≫ eT.hom).f (p + 1) ≫
              (T'.shiftFunctorObjXIso 1 p (p + 1) rfl).inv) := by
          rw [mappingCone.inl_v_map_f_assoc, mappingCone.inr_f_map_f_assoc]
          have h := congrArg (fun c ↦ c.v (p + 1) p (by omega))
            (inl_comp_squareContractionHom fB gB hB kB hsqB)
          simp only [Cochain.comp_v _ _ (add_zero (-1)) (p + 1) p p (by omega) (add_zero p),
            Cochain.ofHom_v, Cochain.neg_v,
            Cochain.rightShift_v _ 1 (-1) (neg_add_cancel 1)
              (p + 1) p (by omega) (p + 1) (by omega),
            Cochain.comp_v _ _ (add_zero 0) (p + 1) (p + 1) (p + 1) (add_zero _) (add_zero _)] at h
          rw [show rB.hom = squareContractionHom fB gB hB kB hsqB from
            squareContractionHomotopyEquiv_hom fB gB hB kB hsqB]
          rw [reassoc_of% h, Preadditive.neg_comp, Preadditive.comp_neg, Preadditive.comp_neg,
            Category.assoc, mappingCone.inr_f_snd_v_assoc, Category.assoc]
          congr 1
          simp only [HomologicalComplex.comp_f, Category.assoc, CochainComplex.shiftFunctorObjXIso,
            CochainComplex.shiftFunctor_map_f', HomologicalComplex.XIsoOfEq, eqToIso_refl,
            Iso.refl_inv]
          simp only [Category.id_comp, Category.comp_id]
        have hrhs :
            (mappingCone.inr fA).f (p + 1) ≫
              (mappingCone.inl (mappingCone.map fA kA gA hA hsqA)).v (p + 1) p (by omega) ≫
              α.hom.f p ≫ Φ'.f p ≫ rB'.hom.f p =
            -((e01.hom ≫ φ10').f (p + 1) ≫ (T'.shiftFunctorObjXIso 1 p (p + 1) rfl).inv) := by
          dsimp only [α, Iso.trans_hom, localTransposeIso]
          simp only [HomologicalComplex.comp_f, Category.assoc, mappingCone.mapIso_hom]
          rw [localTransposeHom, mappingCone.lift_f _ _ _ _ p (p + 1) rfl]
          simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
            mappingCone.descCocycle_coe, mappingCone.inl_v_descCochain_v_assoc, Cochain.neg_v,
            Cochain.comp_v _ _ (add_neg_cancel 1) (p + 1) (p + 2) (p + 1) (by omega) (by omega),
            Cochain.comp_v _ _ (zero_add (-1)) (p + 1) (p + 1) p (add_zero _) (by omega),
            Preadditive.neg_comp, Preadditive.comp_neg,
            mappingCone.inr_f_fst_v_assoc, mappingCone.inr_f_snd_v_assoc, Limits.zero_comp,
            neg_zero, zero_add]
          rw [mappingCone.inr_f_map_f_assoc, mappingCone.inl_v_map_f_assoc,
            mappingCone.inr_f_map_f_assoc, mappingCone.inl_v_map_f_assoc]
          have h := congrArg (fun x ↦ x.f p) (inr_comp_squareContractionHom fB' gB' hB' kB' hsqB')
          simp only [HomologicalComplex.comp_f] at h
          rw [show rB'.hom = squareContractionHom fB' gB' hB' kB' hsqB' from
            squareContractionHomotopyEquiv_hom fB' gB' hB' kB' hsqB']
          rw [h]
          erw [mappingCone.inl_v_triangle_mor₃_f kB' (p + 1) p (by omega)]
          simp only [Preadditive.comp_neg]
        rw [hlhs, hrhs, hBN1]
    · rw [mappingCone.ext_from_iff kA (p + 1) p rfl]
      constructor
      · -- A10 component: matches via hBN2
        have hlhs :
            (mappingCone.inl kA).v (p + 1) p (by omega) ≫
              (mappingCone.inr (mappingCone.map fA kA gA hA hsqA)).f p ≫
              Φ.f p ≫ rB.hom.f p ≫
              ((CategoryTheory.shiftFunctor _ (1 : ℤ)).map eT.hom).f p =
            -((φ10 ≫ eT.hom).f (p + 1) ≫ (T'.shiftFunctorObjXIso 1 p (p + 1) rfl).inv) := by
          rw [mappingCone.inr_f_map_f_assoc, mappingCone.inl_v_map_f_assoc]
          have h := congrArg (fun x ↦ x.f p) (inr_comp_squareContractionHom fB gB hB kB hsqB)
          simp only [HomologicalComplex.comp_f] at h
          rw [show rB.hom = squareContractionHom fB gB hB kB hsqB from
            squareContractionHomotopyEquiv_hom fB gB hB kB hsqB]
          rw [reassoc_of% h, ← Category.assoc ((mappingCone.inl kB).v (p + 1) p (by omega))]
          erw [mappingCone.inl_v_triangle_mor₃_f kB (p + 1) p (by omega)]
          simp only [Preadditive.neg_comp, Preadditive.comp_neg, HomologicalComplex.comp_f,
            CochainComplex.shiftFunctorObjXIso, CochainComplex.shiftFunctor_map_f',
            HomologicalComplex.XIsoOfEq, eqToIso_refl, Iso.refl_inv]
          simp only [Category.id_comp, Category.comp_id]
        have hrhs :
            (mappingCone.inl kA).v (p + 1) p (by omega) ≫
              (mappingCone.inr (mappingCone.map fA kA gA hA hsqA)).f p ≫
              α.hom.f p ≫ Φ'.f p ≫ rB'.hom.f p =
            -((e10.hom ≫ φ01' ≫ biprod.fst ≫ inv (fB' ≫ biprod.fst) ≫ gB').f (p + 1) ≫
              (T'.shiftFunctorObjXIso 1 p (p + 1) rfl).inv) := by
          dsimp only [α, Iso.trans_hom, localTransposeIso]
          simp only [HomologicalComplex.comp_f, Category.assoc, mappingCone.mapIso_hom]
          rw [localTransposeHom, mappingCone.lift_f _ _ _ _ p (p + 1) rfl]
          simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
            mappingCone.descCocycle_coe, mappingCone.inr_f_descCochain_v_assoc, Cocycle.mk_coe,
            Cochain.comp_v _ _ (add_zero 1) p (p + 1) (p + 1) rfl (add_zero _),
            Cochain.comp_v _ _ (zero_add 0) p p p (add_zero _) (add_zero _),
            Cochain.ofHom_v, mappingCone.inl_v_fst_v_assoc, mappingCone.inl_v_snd_v_assoc,
            Limits.zero_comp, add_zero]
          rw [mappingCone.inl_v_map_f_assoc, mappingCone.inr_f_map_f_assoc,
            mappingCone.inl_v_map_f_assoc, mappingCone.inr_f_map_f_assoc]
          have h := congrArg (fun c ↦ c.v (p + 1) p (by omega))
            (inl_comp_squareContractionHom fB' gB' hB' kB' hsqB')
          simp only [Cochain.comp_v _ _ (add_zero (-1)) (p + 1) p p (by omega) (add_zero p),
            Cochain.ofHom_v, Cochain.neg_v,
            Cochain.rightShift_v _ 1 (-1) (neg_add_cancel 1)
              (p + 1) p (by omega) (p + 1) (by omega),
            Cochain.comp_v _ _ (add_zero 0) (p + 1) (p + 1) (p + 1) (add_zero _) (add_zero _)] at h
          rw [show rB'.hom = squareContractionHom fB' gB' hB' kB' hsqB' from
            squareContractionHomotopyEquiv_hom fB' gB' hB' kB' hsqB']
          rw [h, Preadditive.comp_neg, Preadditive.comp_neg, Preadditive.comp_neg, Category.assoc,
            mappingCone.inr_f_snd_v_assoc]
          simp only [HomologicalComplex.comp_f, Category.assoc]
        rw [hlhs, hrhs, hBN2]
      · -- A11 component: both sides are 0
        have hlhs :
            (mappingCone.inr kA).f p ≫
              (mappingCone.inr (mappingCone.map fA kA gA hA hsqA)).f p ≫
              Φ.f p ≫ rB.hom.f p = 0 := by
          rw [mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f_assoc]
          have h := congrArg (fun x ↦ x.f p) (inr_comp_squareContractionHom fB gB hB kB hsqB)
          simp only [HomologicalComplex.comp_f] at h
          rw [show rB.hom = squareContractionHom fB gB hB kB hsqB from
            squareContractionHomotopyEquiv_hom fB gB hB kB hsqB]
          rw [h]
          have hz : (mappingCone.inr kB).f p ≫ (mappingCone.triangle kB).mor₃.f p = 0 := by
            simp [← HomologicalComplex.comp_f, mappingCone.inr_triangleδ]
          rw [hz, Limits.comp_zero]
        have hrhs :
            (mappingCone.inr kA).f p ≫
              (mappingCone.inr (mappingCone.map fA kA gA hA hsqA)).f p ≫
              α.hom.f p ≫ Φ'.f p ≫ rB'.hom.f p = 0 := by
          dsimp only [α, Iso.trans_hom, localTransposeIso]
          simp only [HomologicalComplex.comp_f, Category.assoc, mappingCone.mapIso_hom]
          rw [localTransposeHom, mappingCone.lift_f _ _ _ _ p (p + 1) rfl]
          simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
            mappingCone.descCocycle_coe, mappingCone.inr_f_descCochain_v_assoc, Cocycle.mk_coe,
            Cochain.comp_v _ _ (add_zero 1) p (p + 1) (p + 1) rfl (add_zero _),
            Cochain.comp_v _ _ (zero_add 0) p p p (add_zero _) (add_zero _),
            Cochain.ofHom_v, mappingCone.inr_f_fst_v_assoc, mappingCone.inr_f_snd_v_assoc,
            Limits.zero_comp, zero_add]
          rw [mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f_assoc,
            mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f_assoc]
          have h := congrArg (fun x ↦ x.f p) (inr_comp_squareContractionHom fB' gB' hB' kB' hsqB')
          simp only [HomologicalComplex.comp_f] at h
          rw [show rB'.hom = squareContractionHom fB' gB' hB' kB' hsqB' from
            squareContractionHomotopyEquiv_hom fB' gB' hB' kB' hsqB']
          rw [h]
          have hz : (mappingCone.inr kB').f p ≫ (mappingCone.triangle kB').mor₃.f p = 0 := by
            simp [← HomologicalComplex.comp_f, mappingCone.inr_triangleδ]
          rw [hz, Limits.comp_zero, Limits.comp_zero]
        rw [← Category.assoc _ _ (((CategoryTheory.shiftFunctor _ (1 : ℤ)).map eT.hom).f p),
          ← Category.assoc _ _ (((CategoryTheory.shiftFunctor _ (1 : ℤ)).map eT.hom).f p),
          ← Category.assoc _ _ (((CategoryTheory.shiftFunctor _ (1 : ℤ)).map eT.hom).f p),
          hlhs, Limits.zero_comp, hrhs]
  let eB : Q.obj (mappingCone (mappingCone.map fB kB gB hB hsqB)) ≅
      Q.obj (mappingCone (mappingCone.map fB' kB' gB' hB' hsqB')) :=
    HomotopyCategory.isoOfHomotopyEquiv rB ≪≫
      Q.mapIso ((CategoryTheory.shiftFunctor _ (1 : ℤ)).mapIso eT) ≪≫
      (HomotopyCategory.isoOfHomotopyEquiv rB').symm
  refine mappingConeIsoOfHomotopyIso (Q.mapIso α) eB ?_
  dsimp only [eB, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  simp only [← Category.assoc]
  rw [Iso.comp_inv_eq]
  have hQ := congrArg Q.map hcomm_strict
  simpa only [Q.map_comp, HomotopyCategory.isoOfHomotopyEquiv_hom, Category.assoc] using hQ

/-- **Bar-Natan R3 Cone Cancellation (left contraction, `t_iso = false`)**:
Dual to `r3RightContractionIso`: given `Cone(Φ : Cone(B) ⟶ Cone(A))` and
`Cone(Φ' : Cone(B') ⟶ Cone(A'))` where `B, B'` are contractible 2×2 clasp squares with common
target `eT : T ≅ T'`, `A` is transposed-isomorphic to `A'`, and the two dual Bar-Natan corner
equations hold, we have `Cone(Φ) ≅ Cone(Φ')` in `HomotopyCategory`. -/
def r3LeftContractionIso
    {A00 A01 A10 A11 B00 B1 B2 T B11 : CochainComplex C ℤ}
    {A00' A01' A10' A11' B00' B1' B2' T' B11' : CochainComplex C ℤ}
    {fA : A00 ⟶ A01} {gA : A00 ⟶ A10} {hA : A01 ⟶ A11} {kA : A10 ⟶ A11}
    (hsqA : fA ≫ hA = gA ≫ kA)
    {fB : B00 ⟶ B1 ⊞ B2} {gB : B00 ⟶ T} {hB : B1 ⊞ B2 ⟶ B11} {kB : T ⟶ B11}
    (hsqB : fB ≫ hB = gB ≫ kB)
    [IsIso (fB ≫ biprod.fst)] [IsIso (biprod.inr ≫ hB)]
    {φ00 : B00 ⟶ A00} {φ01 : B1 ⊞ B2 ⟶ A01} {φ10 : T ⟶ A10} {φ11 : B11 ⟶ A11}
    (hφf : fB ≫ φ01 = φ00 ≫ fA) (hφk : kB ≫ φ11 = φ10 ≫ kA)
    (hφg : gB ≫ φ10 = φ00 ≫ gA) (hφh : hB ≫ φ11 = φ01 ≫ hA)
    {fA' : A00' ⟶ A01'} {gA' : A00' ⟶ A10'} {hA' : A01' ⟶ A11'} {kA' : A10' ⟶ A11'}
    (hsqA' : fA' ≫ hA' = gA' ≫ kA')
    {fB' : B00' ⟶ B1' ⊞ B2'} {gB' : B00' ⟶ T'} {hB' : B1' ⊞ B2' ⟶ B11'} {kB' : T' ⟶ B11'}
    (hsqB' : fB' ≫ hB' = gB' ≫ kB')
    [IsIso (fB' ≫ biprod.fst)] [IsIso (biprod.inr ≫ hB')]
    {φ00' : B00' ⟶ A00'} {φ01' : B1' ⊞ B2' ⟶ A01'} {φ10' : T' ⟶ A10'} {φ11' : B11' ⟶ A11'}
    (hφf' : fB' ≫ φ01' = φ00' ≫ fA') (hφk' : kB' ≫ φ11' = φ10' ≫ kA')
    (hφg' : gB' ≫ φ10' = φ00' ≫ gA') (hφh' : hB' ≫ φ11' = φ01' ≫ hA')
    (e00 : A00 ≅ A00') (e01 : A01 ≅ A10') (e10 : A10 ≅ A01') (e11 : A11 ≅ A11')
    (hef : fA ≫ e01.hom = e00.hom ≫ gA') (heg : gA ≫ e10.hom = e00.hom ≫ fA')
    (heh : hA ≫ e11.hom = e01.hom ≫ kA') (hek : kA ≫ e11.hom = e10.hom ≫ hA')
    (eT : T ≅ T')
    (hBN1 : kB ≫ inv (biprod.inr ≫ hB) ≫ biprod.inr ≫ φ01 ≫ e01.hom = eT.hom ≫ φ10')
    (hBN2 : φ10 ≫ e10.hom = eT.hom ≫ kB' ≫ inv (biprod.inr ≫ hB') ≫ biprod.inr ≫ φ01') :
    let Φ := mappingCone.map (mappingCone.map fB kB gB hB hsqB)
      (mappingCone.map fA kA gA hA hsqA)
      (mappingCone.map fB fA φ00 φ01 hφf)
      (mappingCone.map kB kA φ10 φ11 hφk)
      (by
        ext p
        rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
          mappingCone.ext_from_iff _ (p + 1) p rfl]
        constructor
        · rw [mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f,
            mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f]
          have := congrArg (fun x ↦ x.f (p + 1)) hφg
          simp only [HomologicalComplex.comp_f] at this
          rw [reassoc_of% this]
        · rw [mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f,
            mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f]
          have := congrArg (fun x ↦ x.f p) hφh
          simp only [HomologicalComplex.comp_f] at this
          rw [reassoc_of% this])
    let Φ' := mappingCone.map (mappingCone.map fB' kB' gB' hB' hsqB')
      (mappingCone.map fA' kA' gA' hA' hsqA')
      (mappingCone.map fB' fA' φ00' φ01' hφf')
      (mappingCone.map kB' kA' φ10' φ11' hφk')
      (by
        ext p
        rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
          mappingCone.ext_from_iff _ (p + 1) p rfl]
        constructor
        · rw [mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f,
            mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f]
          have := congrArg (fun x ↦ x.f (p + 1)) hφg'
          simp only [HomologicalComplex.comp_f] at this
          rw [reassoc_of% this]
        · rw [mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f,
            mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f]
          have := congrArg (fun x ↦ x.f p) hφh'
          simp only [HomologicalComplex.comp_f] at this
          rw [reassoc_of% this])
    (HomotopyCategory.quotient C (.up ℤ)).obj (mappingCone Φ) ≅
      (HomotopyCategory.quotient C (.up ℤ)).obj (mappingCone Φ') := by
  intro Φ Φ'
  let Q := HomotopyCategory.quotient C (.up ℤ)
  let α : mappingCone (mappingCone.map fA kA gA hA hsqA) ≅
      mappingCone (mappingCone.map fA' kA' gA' hA' hsqA') :=
    localTransposeIso fA kA gA hA hsqA ≪≫
      mappingCone.mapIso
        (mappingCone.mapIso e00 e10 heg)
        (mappingCone.mapIso e01 e11 heh)
        (by
          ext p
          rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
            mappingCone.ext_from_iff _ (p + 1) p rfl]
          constructor
          · simp only [mappingCone.mapIso_hom]
            rw [mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f,
              mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f]
            have := congrArg (fun x ↦ x.f (p + 1)) hef
            simp only [HomologicalComplex.comp_f] at this
            rw [reassoc_of% this]
          · simp only [mappingCone.mapIso_hom]
            rw [mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f,
              mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f]
            have := congrArg (fun x ↦ x.f p) hek
            simp only [HomologicalComplex.comp_f] at this
            rw [reassoc_of% this])
  let rB := squareContractionHomotopyEquiv fB gB hB kB hsqB
  let rB' := squareContractionHomotopyEquiv fB' gB' hB' kB' hsqB'
  have hcomm_strict :
      rB.inv ≫ Φ ≫ α.hom =
        -((CategoryTheory.shiftFunctor _ (1 : ℤ)).map eT.hom ≫ rB'.inv ≫ Φ') := by
    have hsign1 : ((1 : ℤ) * 1 + 1 * (1 - 1) / 2).negOnePow = -1 := by decide
    have hsign0 : ((1 : ℤ) * 0 + 1 * (1 - 1) / 2).negOnePow = 1 := by decide
    have hrB_fst (p : ℤ) :
        rB.inv.f p ≫ (mappingCone.fst (mappingCone.map fB kB gB hB hsqB)).1.v p (p + 1) rfl =
          (T.shiftFunctorObjXIso 1 p (p + 1) rfl).hom ≫
            (kB ≫ inv (biprod.inr ≫ hB) ≫ biprod.inr ≫ mappingCone.inr fB).f (p + 1) := by
      rw [show rB.inv = squareContractionInv fB gB hB kB hsqB from
        squareContractionHomotopyEquiv_inv fB gB hB kB hsqB]
      have h := congrArg (fun c ↦ c.v p (p + 1) rfl)
        (squareContractionInv_comp_fst fB gB hB kB hsqB)
      simp only [Cochain.comp_v _ _ (zero_add 1) p p (p + 1) (add_zero p) rfl, Cochain.ofHom_v,
        Cochain.neg_v, Cocycle.leftShift_coe, Cocycle.ofHom_coe,
        Cochain.leftShift_v _ 1 1 (zero_add 1) p (p + 1) rfl (p + 1) (add_zero _),
        hsign1, Units.neg_smul, one_smul, neg_neg] at h
      exact h
    have hrB_snd (p : ℤ) :
        rB.inv.f p ≫ (mappingCone.snd (mappingCone.map fB kB gB hB hsqB)).v p p (add_zero _) =
          -((T.shiftFunctorObjXIso 1 p (p + 1) rfl).hom ≫
            (mappingCone.inl kB).v (p + 1) p (by omega)) := by
      rw [show rB.inv = squareContractionInv fB gB hB kB hsqB from
        squareContractionHomotopyEquiv_inv fB gB hB kB hsqB]
      have h := congrArg (fun c ↦ c.v p p (add_zero _))
        (squareContractionInv_comp_snd fB gB hB kB hsqB)
      simp only [Cochain.comp_v _ _ (zero_add 0) p p p (add_zero p) (add_zero p), Cochain.ofHom_v,
        Cochain.neg_v,
        Cochain.leftShift_v _ 1 0 (neg_add_cancel 1) p p (add_zero p) (p + 1) (by omega),
        hsign0, one_smul] at h
      exact h
    have hrB'_fst (p : ℤ) :
        rB'.inv.f p ≫
            (mappingCone.fst (mappingCone.map fB' kB' gB' hB' hsqB')).1.v p (p + 1) rfl =
          (T'.shiftFunctorObjXIso 1 p (p + 1) rfl).hom ≫
            (kB' ≫ inv (biprod.inr ≫ hB') ≫ biprod.inr ≫ mappingCone.inr fB').f (p + 1) := by
      rw [show rB'.inv = squareContractionInv fB' gB' hB' kB' hsqB' from
        squareContractionHomotopyEquiv_inv fB' gB' hB' kB' hsqB']
      have h := congrArg (fun c ↦ c.v p (p + 1) rfl)
        (squareContractionInv_comp_fst fB' gB' hB' kB' hsqB')
      simp only [Cochain.comp_v _ _ (zero_add 1) p p (p + 1) (add_zero p) rfl, Cochain.ofHom_v,
        Cochain.neg_v, Cocycle.leftShift_coe, Cocycle.ofHom_coe,
        Cochain.leftShift_v _ 1 1 (zero_add 1) p (p + 1) rfl (p + 1) (add_zero _),
        hsign1, Units.neg_smul, one_smul, neg_neg] at h
      exact h
    have hrB'_snd (p : ℤ) :
        rB'.inv.f p ≫
            (mappingCone.snd (mappingCone.map fB' kB' gB' hB' hsqB')).v p p (add_zero _) =
          -((T'.shiftFunctorObjXIso 1 p (p + 1) rfl).hom ≫
            (mappingCone.inl kB').v (p + 1) p (by omega)) := by
      rw [show rB'.inv = squareContractionInv fB' gB' hB' kB' hsqB' from
        squareContractionHomotopyEquiv_inv fB' gB' hB' kB' hsqB']
      have h := congrArg (fun c ↦ c.v p p (add_zero _))
        (squareContractionInv_comp_snd fB' gB' hB' kB' hsqB')
      simp only [Cochain.comp_v _ _ (zero_add 0) p p p (add_zero p) (add_zero p), Cochain.ofHom_v,
        Cochain.neg_v,
        Cochain.leftShift_v _ 1 0 (neg_add_cancel 1) p p (add_zero p) (p + 1) (by omega),
        hsign0, one_smul] at h
      exact h
    have hα_fst (p : ℤ) :
        α.hom.f p ≫ (mappingCone.fst (mappingCone.map fA' kA' gA' hA' hsqA')).1.v p (p + 1) rfl =
          -((mappingCone.fst (mappingCone.map fA kA gA hA hsqA)).1.v p (p + 1) rfl ≫
              (mappingCone.fst fA).1.v (p + 1) (p + 2) (by omega) ≫
              e00.hom.f (p + 2) ≫ (mappingCone.inl fA').v (p + 2) (p + 1) (by omega)) +
            (mappingCone.snd (mappingCone.map fA kA gA hA hsqA)).v p p (add_zero _) ≫
              (mappingCone.fst kA).1.v p (p + 1) rfl ≫
              e10.hom.f (p + 1) ≫ (mappingCone.inr fA').f (p + 1) := by
      rw [mappingCone.ext_from_iff _ (p + 1) p rfl]
      constructor
      · dsimp only [α, Iso.trans_hom, localTransposeIso]
        simp only [HomologicalComplex.comp_f, Category.assoc, mappingCone.mapIso_hom]
        rw [mappingCone.map_f_fst_v _ _ _ _ _ p (p + 1) rfl, localTransposeHom,
          mappingCone.lift_f_fst_v_assoc _ _ _ _ p (p + 1) rfl]
        simp only [Preadditive.comp_add, Preadditive.comp_neg, mappingCone.descCocycle_coe,
          mappingCone.inl_v_descCochain_v_assoc, Cochain.neg_v,
          Cochain.comp_v _ _ (add_neg_cancel 1) (p + 1) (p + 2) (p + 1) (by omega) (by omega),
          mappingCone.inl_v_fst_v_assoc, mappingCone.inl_v_snd_v_assoc,
          mappingCone.inl_v_map_f, Limits.zero_comp, Preadditive.neg_comp,
          add_zero, Category.assoc]
      · dsimp only [α, Iso.trans_hom, localTransposeIso]
        simp only [HomologicalComplex.comp_f, Category.assoc, mappingCone.mapIso_hom]
        rw [mappingCone.map_f_fst_v _ _ _ _ _ p (p + 1) rfl, localTransposeHom,
          mappingCone.lift_f_fst_v_assoc _ _ _ _ p (p + 1) rfl]
        simp only [Preadditive.comp_add, Preadditive.comp_neg, mappingCone.descCocycle_coe,
          mappingCone.inr_f_descCochain_v_assoc, Cocycle.mk_coe,
          Cochain.comp_v _ _ (add_zero 1) p (p + 1) (p + 1) rfl (add_zero _), Cochain.ofHom_v,
          mappingCone.inr_f_fst_v_assoc, mappingCone.inr_f_snd_v_assoc,
          mappingCone.inr_f_map_f, Limits.zero_comp, neg_zero, zero_add, Category.assoc]
    have hα_snd (p : ℤ) :
        α.hom.f p ≫ (mappingCone.snd (mappingCone.map fA' kA' gA' hA' hsqA')).v p p (add_zero _) =
          (mappingCone.fst (mappingCone.map fA kA gA hA hsqA)).1.v p (p + 1) rfl ≫
            (mappingCone.snd fA).v (p + 1) (p + 1) (add_zero _) ≫
            e01.hom.f (p + 1) ≫ (mappingCone.inl kA').v (p + 1) p (by omega) +
          (mappingCone.snd (mappingCone.map fA kA gA hA hsqA)).v p p (add_zero _) ≫
            (mappingCone.snd kA).v p p (add_zero _) ≫
            e11.hom.f p ≫ (mappingCone.inr kA').f p := by
      rw [mappingCone.ext_from_iff _ (p + 1) p rfl]
      constructor
      · dsimp only [α, Iso.trans_hom, localTransposeIso]
        simp only [HomologicalComplex.comp_f, Category.assoc, mappingCone.mapIso_hom]
        rw [mappingCone.map_f_snd_v _ _ _ _ _ p, localTransposeHom,
          mappingCone.lift_f_snd_v_assoc _ _ _ _ p]
        simp only [Preadditive.comp_add, mappingCone.inl_v_descCochain_v_assoc,
          Cochain.comp_v _ _ (zero_add (-1)) (p + 1) (p + 1) p (add_zero _) (by omega),
          mappingCone.inl_v_fst_v_assoc, mappingCone.inl_v_snd_v_assoc,
          mappingCone.inl_v_map_f, Limits.zero_comp, add_zero, Category.assoc]
      · dsimp only [α, Iso.trans_hom, localTransposeIso]
        simp only [HomologicalComplex.comp_f, Category.assoc, mappingCone.mapIso_hom]
        rw [mappingCone.map_f_snd_v _ _ _ _ _ p, localTransposeHom,
          mappingCone.lift_f_snd_v_assoc _ _ _ _ p]
        simp only [Preadditive.comp_add, mappingCone.inr_f_descCochain_v_assoc,
          Cochain.comp_v _ _ (zero_add 0) p p p (add_zero _) (add_zero _), Cochain.ofHom_v,
          mappingCone.inr_f_fst_v_assoc, mappingCone.inr_f_snd_v_assoc,
          mappingCone.inr_f_map_f, Limits.zero_comp, zero_add, Category.assoc]
    ext p
    simp only [HomologicalComplex.comp_f, HomologicalComplex.neg_f_apply]
    rw [mappingCone.ext_to_iff _ p (p + 1) rfl]
    constructor
    · rw [mappingCone.ext_to_iff fA' (p + 1) (p + 2) (by omega)]
      constructor
      · -- A00' component: both sides are 0
        have hlhs :
            rB.inv.f p ≫ Φ.f p ≫ α.hom.f p ≫
              (mappingCone.fst (mappingCone.map fA' kA' gA' hA' hsqA')).1.v p (p + 1) rfl ≫
              (mappingCone.fst fA').1.v (p + 1) (p + 2) (by omega) = 0 := by
          rw [reassoc_of% hα_fst p]
          simp only [Preadditive.add_comp, Preadditive.neg_comp, Preadditive.comp_neg,
            Category.assoc, mappingCone.inl_v_fst_v, mappingCone.inr_f_fst_v,
            Limits.comp_zero, add_zero, Category.comp_id]
          rw [mappingCone.map_f_fst_v_assoc _ _ _ _ _ p (p + 1) rfl,
            mappingCone.map_f_fst_v_assoc _ _ _ _ _ (p + 1) (p + 2) (by omega),
            reassoc_of% hrB_fst p]
          simp only [HomologicalComplex.comp_f, Category.assoc, mappingCone.inr_f_fst_v_assoc,
            Limits.zero_comp, Limits.comp_zero, neg_zero]
        have hrhs :
            ((CategoryTheory.shiftFunctor _ (1 : ℤ)).map eT.hom).f p ≫
              rB'.inv.f p ≫ Φ'.f p ≫
              (mappingCone.fst (mappingCone.map fA' kA' gA' hA' hsqA')).1.v p (p + 1) rfl ≫
              (mappingCone.fst fA').1.v (p + 1) (p + 2) (by omega) = 0 := by
          rw [mappingCone.map_f_fst_v_assoc _ _ _ _ _ p (p + 1) rfl,
            mappingCone.map_f_fst_v _ _ _ _ _ (p + 1) (p + 2) (by omega),
            reassoc_of% hrB'_fst p]
          simp only [HomologicalComplex.comp_f, Category.assoc, mappingCone.inr_f_fst_v_assoc,
            Limits.zero_comp, Limits.comp_zero]
        simp only [Preadditive.neg_comp, Category.assoc, hlhs, hrhs, neg_zero]
      · -- A01' component: matches via hBN2
        have hlhs :
            rB.inv.f p ≫ Φ.f p ≫ α.hom.f p ≫
              (mappingCone.fst (mappingCone.map fA' kA' gA' hA' hsqA')).1.v p (p + 1) rfl ≫
              (mappingCone.snd fA').v (p + 1) (p + 1) (add_zero _) =
            -((T.shiftFunctorObjXIso 1 p (p + 1) rfl).hom ≫ (φ10 ≫ e10.hom).f (p + 1)) := by
          rw [reassoc_of% hα_fst p]
          simp only [Preadditive.add_comp, Preadditive.neg_comp, Category.assoc,
            mappingCone.inl_v_snd_v, mappingCone.inr_f_snd_v, Limits.comp_zero, neg_zero,
            zero_add, Category.comp_id]
          rw [mappingCone.map_f_snd_v_assoc _ _ _ _ _ p,
            mappingCone.map_f_fst_v_assoc _ _ _ _ _ p (p + 1) rfl,
            reassoc_of% hrB_snd p]
          simp only [Preadditive.neg_comp, Category.assoc, mappingCone.inl_v_fst_v_assoc,
            HomologicalComplex.comp_f]
        have hrhs :
            ((CategoryTheory.shiftFunctor _ (1 : ℤ)).map eT.hom).f p ≫
              rB'.inv.f p ≫ Φ'.f p ≫
              (mappingCone.fst (mappingCone.map fA' kA' gA' hA' hsqA')).1.v p (p + 1) rfl ≫
              (mappingCone.snd fA').v (p + 1) (p + 1) (add_zero _) =
            (T.shiftFunctorObjXIso 1 p (p + 1) rfl).hom ≫
              (eT.hom ≫ kB' ≫ inv (biprod.inr ≫ hB') ≫ biprod.inr ≫ φ01').f (p + 1) := by
          rw [mappingCone.map_f_fst_v_assoc _ _ _ _ _ p (p + 1) rfl,
            mappingCone.map_f_snd_v _ _ _ _ _ (p + 1),
            reassoc_of% hrB'_fst p,
            reassoc_of% shift_map_f_comp_shiftFunctorObjXIso_hom eT.hom p]
          simp only [HomologicalComplex.comp_f, Category.assoc, mappingCone.inr_f_snd_v_assoc]
        simp only [Preadditive.neg_comp, Category.assoc]
        rw [hlhs, hrhs, hBN2]
    · rw [mappingCone.ext_to_iff kA' p (p + 1) rfl]
      constructor
      · -- A10' component: matches via hBN1
        have hlhs :
            rB.inv.f p ≫ Φ.f p ≫ α.hom.f p ≫
              (mappingCone.snd (mappingCone.map fA' kA' gA' hA' hsqA')).v p p (add_zero _) ≫
              (mappingCone.fst kA').1.v p (p + 1) rfl =
            (T.shiftFunctorObjXIso 1 p (p + 1) rfl).hom ≫
              (kB ≫ inv (biprod.inr ≫ hB) ≫ biprod.inr ≫ φ01 ≫ e01.hom).f (p + 1) := by
          rw [reassoc_of% hα_snd p]
          simp only [Preadditive.add_comp, Category.assoc, mappingCone.inl_v_fst_v,
            mappingCone.inr_f_fst_v, Limits.comp_zero, add_zero, Category.comp_id]
          rw [mappingCone.map_f_fst_v_assoc _ _ _ _ _ p (p + 1) rfl,
            mappingCone.map_f_snd_v_assoc _ _ _ _ _ (p + 1),
            reassoc_of% hrB_fst p]
          simp only [HomologicalComplex.comp_f, Category.assoc, mappingCone.inr_f_snd_v_assoc]
        have hrhs :
            ((CategoryTheory.shiftFunctor _ (1 : ℤ)).map eT.hom).f p ≫
              rB'.inv.f p ≫ Φ'.f p ≫
              (mappingCone.snd (mappingCone.map fA' kA' gA' hA' hsqA')).v p p (add_zero _) ≫
              (mappingCone.fst kA').1.v p (p + 1) rfl =
            -((T.shiftFunctorObjXIso 1 p (p + 1) rfl).hom ≫ (eT.hom ≫ φ10').f (p + 1)) := by
          rw [mappingCone.map_f_snd_v_assoc _ _ _ _ _ p,
            mappingCone.map_f_fst_v _ _ _ _ _ p (p + 1) rfl,
            reassoc_of% hrB'_snd p]
          simp only [Preadditive.comp_neg, Preadditive.neg_comp, Category.assoc]
          rw [reassoc_of% shift_map_f_comp_shiftFunctorObjXIso_hom eT.hom p]
          simp only [HomologicalComplex.comp_f, mappingCone.inl_v_fst_v_assoc]
        simp only [Preadditive.neg_comp, Category.assoc]
        rw [hlhs, hrhs, neg_neg, hBN1]
      · -- A11' component: both sides are 0
        have hlhs :
            rB.inv.f p ≫ Φ.f p ≫ α.hom.f p ≫
              (mappingCone.snd (mappingCone.map fA' kA' gA' hA' hsqA')).v p p (add_zero _) ≫
              (mappingCone.snd kA').v p p (add_zero _) = 0 := by
          rw [reassoc_of% hα_snd p]
          simp only [Preadditive.add_comp, Category.assoc, mappingCone.inl_v_snd_v,
            mappingCone.inr_f_snd_v, Limits.comp_zero, zero_add, Category.comp_id]
          rw [mappingCone.map_f_snd_v_assoc _ _ _ _ _ p,
            mappingCone.map_f_snd_v_assoc _ _ _ _ _ p,
            reassoc_of% hrB_snd p]
          simp only [Preadditive.neg_comp, Category.assoc, mappingCone.inl_v_snd_v_assoc,
            Limits.zero_comp, Limits.comp_zero, neg_zero]
        have hrhs :
            ((CategoryTheory.shiftFunctor _ (1 : ℤ)).map eT.hom).f p ≫
              rB'.inv.f p ≫ Φ'.f p ≫
              (mappingCone.snd (mappingCone.map fA' kA' gA' hA' hsqA')).v p p (add_zero _) ≫
              (mappingCone.snd kA').v p p (add_zero _) = 0 := by
          rw [mappingCone.map_f_snd_v_assoc _ _ _ _ _ p,
            mappingCone.map_f_snd_v _ _ _ _ _ p,
            reassoc_of% hrB'_snd p]
          simp only [Preadditive.neg_comp, Category.assoc,
            mappingCone.inl_v_snd_v_assoc, Limits.zero_comp, Limits.comp_zero, neg_zero]
        simp only [Preadditive.neg_comp, Category.assoc, hlhs, hrhs, neg_zero]
  let negIso : Q.obj (T'⟦(1 : ℤ)⟧) ≅ Q.obj (T'⟦(1 : ℤ)⟧) :=
    { hom := -𝟙 _
      inv := -𝟙 _
      hom_inv_id := by simp
      inv_hom_id := by simp }
  let eB : Q.obj (mappingCone (mappingCone.map fB kB gB hB hsqB)) ≅
      Q.obj (mappingCone (mappingCone.map fB' kB' gB' hB' hsqB')) :=
    HomotopyCategory.isoOfHomotopyEquiv rB ≪≫
      Q.mapIso ((CategoryTheory.shiftFunctor _ (1 : ℤ)).mapIso eT) ≪≫
      negIso ≪≫
      (HomotopyCategory.isoOfHomotopyEquiv rB').symm
  refine mappingConeIsoOfHomotopyIso eB (Q.mapIso α) ?_
  dsimp only [eB, negIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [← Category.id_comp (Q.map Φ ≫ Q.map α.hom),
    ← (HomotopyCategory.isoOfHomotopyEquiv rB).hom_inv_id, Category.assoc, Category.assoc]
  congr 1
  have hQ := congrArg Q.map hcomm_strict
  simp only [Q.map_comp, Q.map_neg, Preadditive.comp_neg, Preadditive.neg_comp,
    HomotopyCategory.isoOfHomotopyEquiv_inv, Category.id_comp, Category.assoc] at hQ ⊢
  exact hQ

end R3Contraction

section TripleConeAndReindex

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  [HasFiniteBiproducts C]

/-- Splitting an `(m + 3)`-cube complex shifted by `3` into the triple mapping cone along the last
three coordinates `Fin.last (m + 2)`, `Fin.last (m + 1)`, `Fin.last m`. -/
def threeFaceMappingConeIso {m : ℕ} (F : Finset (Fin (m + 3)) ⥤ C) :
    mappingCone (twoFaceDoubleConeMap (F.cubeFaceMapAt (Fin.last (m + 2)))) ≅
      F.cubeComplex⟦(3 : ℤ)⟧ :=
  mappingCone.mapIso
    (twoFaceMappingConeIso (F.cubeFaceZeroAt (Fin.last (m + 2))))
    (twoFaceMappingConeIso (F.cubeFaceOneAt (Fin.last (m + 2))))
    (twoFaceMappingConeIso_naturality (F.cubeFaceMapAt (Fin.last (m + 2)))) ≪≫
    (mappingCone.shiftIso (NatTrans.cubeComplexMap (F.cubeFaceMapAt (Fin.last (m + 2)))) 2).symm ≪≫
    (CategoryTheory.shiftFunctor _ (2 : ℤ)).mapIso
      (F.cubeComplexMappingConeIsoAt (Fin.last (m + 2))) ≪≫
    (shiftFunctorAdd (CochainComplex C ℤ) (1 : ℤ) (2 : ℤ)).symm.app F.cubeComplex ≪≫
    eqToIso (congrArg (fun k : ℤ ↦ F.cubeComplex⟦k⟧) (by norm_num : (1 : ℤ) + 2 = 3))

/-- Pull back a cube functor `G : Finset (Fin n) ⥤ C` along an equivalence `e : Fin n ≃ Fin m'`. -/
@[expose] def mapCubeFunctor {n m' : ℕ} (e : Fin n ≃ Fin m') (G : Finset (Fin n) ⥤ C) :
    Finset (Fin m') ⥤ C where
  obj T := G.obj (T.map e.symm.toEmbedding)
  map f := G.map (homOfLE (Finset.map_subset_map.mpr (leOfHom f)))
  map_id T := by
    rw [← G.map_id]
    exact congrArg G.map (Subsingleton.elim _ _)
  map_comp f g := by
    rw [← G.map_comp]
    exact congrArg G.map (Subsingleton.elim _ _)

private theorem map_symm_map_eq {n m' : ℕ} (e : Fin n ≃ Fin m') (S : Finset (Fin n)) :
    (S.map e.toEmbedding).map e.symm.toEmbedding = S := by
  ext x; simp

private theorem eqToHom_comp_homOfLE {D : Type*} [Category* D] {n : ℕ} (G : Finset (Fin n) ⥤ D)
    {U V W : Finset (Fin n)} (hUV : U = V) (hVW : V ≤ W) (hUW : U ≤ W) :
    eqToHom (congrArg G.obj hUV) ≫ G.map (homOfLE hVW) = G.map (homOfLE hUW) := by
  subst hUV
  simp [Subsingleton.elim (homOfLE hVW) (homOfLE hUW)]

private theorem homOfLE_comp_eqToHom {D : Type*} [Category* D] {n : ℕ} (G : Finset (Fin n) ⥤ D)
    {U V W : Finset (Fin n)} (hUV : U ≤ V) (hVW : V = W) (hUW : U ≤ W) :
    G.map (homOfLE hUV) ≫ eqToHom (congrArg G.obj hVW) = G.map (homOfLE hUW) := by
  subst hVW
  simp [Subsingleton.elim (homOfLE hUV) (homOfLE hUW)]

/-- Isomorphism of cube complexes induced by pulling back a cube functor along
`e : Fin n ≃ Fin m'`. -/
def mapCubeFunctorCubeComplexIso {n m' : ℕ} (e : Fin n ≃ Fin m') (G : Finset (Fin n) ⥤ C) :
    G.cubeComplex ≅ (mapCubeFunctor e G).cubeComplex :=
  G.cubeComplexReindexIso e
    (fun S ↦ eqToIso (congrArg G.obj (map_symm_map_eq e S).symm))
    (by
      rw [Functor.isCubeReindexCompatible_iff]
      intro S a _
      dsimp only [mapCubeFunctor, eqToIso.hom]
      have hS := map_symm_map_eq e S
      have hT := map_symm_map_eq e (insert a S)
      have hUW : S ≤ ((insert a S).map e.toEmbedding).map e.symm.toEmbedding := by
        rw [hT]; exact Finset.subset_insert a S
      exact (homOfLE_comp_eqToHom G _ hT.symm hUW).trans
        (eqToHom_comp_homOfLE G hS.symm _ hUW).symm)

end TripleConeAndReindex

/-! ### 5. Lifting vertices, corner cubes, and crossing reindexing -/

section VerticesAndCorners

/-- Insert `Fin.last k` when `bit = true` after embedding `S` via `(Fin.last k).succAboveEmb`. -/
@[expose] def r3LiftBit {k : ℕ} (bit : Bool) (S : Finset (Fin k)) : Finset (Fin (k + 1)) :=
  if bit then insert (Fin.last k) (S.map (Fin.last k).succAboveEmb)
  else S.map (Fin.last k).succAboveEmb

/-- Vertex subset of `Fin (m + 3)` at corner bits `(a, b, c_bit)` and exterior subset `S`. -/
@[expose] def r3Vert (m : ℕ) (a b c_bit : Bool) (S : Finset (Fin m)) : Finset (Fin (m + 3)) :=
  r3LiftBit a (r3LiftBit b (r3LiftBit c_bit S))

/-- Monotonicity of `r3LiftBit`. -/
theorem r3LiftBit_mono {k : ℕ} (bit : Bool) {S T : Finset (Fin k)} (h : S ⊆ T) :
    r3LiftBit bit S ⊆ r3LiftBit bit T := by
  cases bit
  · exact Finset.map_subset_map.mpr h
  · exact Finset.insert_subset_insert _ (Finset.map_subset_map.mpr h)

/-- Monotonicity of `r3Vert`. -/
theorem r3Vert_mono {m : ℕ} (a b c_bit : Bool) {S T : Finset (Fin m)} (h : S ⊆ T) :
    r3Vert m a b c_bit S ⊆ r3Vert m a b c_bit T :=
  r3LiftBit_mono a (r3LiftBit_mono b (r3LiftBit_mono c_bit h))

private theorem mem_r3LiftBit_last {k : ℕ} (bit : Bool) (S : Finset (Fin k)) :
    Fin.last k ∈ r3LiftBit bit S ↔ bit = true := by
  cases bit <;> simp [r3LiftBit]

private theorem mem_r3LiftBit_castSucc {k : ℕ} (bit : Bool) (S : Finset (Fin k)) (x : Fin k) :
    x.castSucc ∈ r3LiftBit bit S ↔ x ∈ S := by
  have hne : x.castSucc ≠ Fin.last k := Fin.castSucc_ne_last x
  have hsu : (Fin.last k).succAboveEmb x = x.castSucc := by
    ext; simp [Fin.succAbove, Fin.lt_def]
  have hinj := (Fin.last k).succAboveEmb.injective
  cases bit
  · simp only [r3LiftBit, Bool.false_eq_true, ↓reduceIte, ← hsu, Finset.mem_map,
      hinj.eq_iff, exists_eq_right]
  · simp only [r3LiftBit, ↓reduceIte, Finset.mem_insert, hne, false_or]
    rw [← hsu]
    simp only [Finset.mem_map, hinj.eq_iff, exists_eq_right]

private theorem card_r3LiftBit {k : ℕ} (bit : Bool) (S : Finset (Fin k)) :
    #(r3LiftBit bit S) = #S + bit.toNat := by
  cases bit
  · simp [r3LiftBit]
  · have hnm : Fin.last k ∉ S.map (Fin.last k).succAboveEmb := by simp
    simp [r3LiftBit, Finset.card_insert_of_notMem hnm]

/-- Membership of an exterior index `Fin.castAdd 3 i` in `r3Vert`. -/
theorem mem_r3Vert_castAdd {m : ℕ} (a b c_bit : Bool) (S : Finset (Fin m)) (i : Fin m) :
    Fin.castAdd 3 i ∈ r3Vert m a b c_bit S ↔ i ∈ S := by
  have h : Fin.castAdd 3 i = i.castSucc.castSucc.castSucc := by ext; simp
  rw [h, r3Vert, mem_r3LiftBit_castSucc, mem_r3LiftBit_castSucc, mem_r3LiftBit_castSucc]

/-- Membership of `Fin.natAdd m 0` in `r3Vert`. -/
theorem mem_r3Vert_natAdd_zero {m : ℕ} (a b c_bit : Bool) (S : Finset (Fin m)) :
    Fin.natAdd m (0 : Fin 3) ∈ r3Vert m a b c_bit S ↔ c_bit = true := by
  have h : Fin.natAdd m (0 : Fin 3) = (Fin.last m).castSucc.castSucc := by ext; simp
  rw [h, r3Vert, mem_r3LiftBit_castSucc, mem_r3LiftBit_castSucc, mem_r3LiftBit_last]

/-- Membership of `Fin.natAdd m 1` in `r3Vert`. -/
theorem mem_r3Vert_natAdd_one {m : ℕ} (a b c_bit : Bool) (S : Finset (Fin m)) :
    Fin.natAdd m (1 : Fin 3) ∈ r3Vert m a b c_bit S ↔ b = true := by
  have h : Fin.natAdd m (1 : Fin 3) = (Fin.last (m + 1)).castSucc := by ext; simp
  rw [h, r3Vert, mem_r3LiftBit_castSucc, mem_r3LiftBit_last]

/-- Membership of `Fin.natAdd m 2` in `r3Vert`. -/
theorem mem_r3Vert_natAdd_two {m : ℕ} (a b c_bit : Bool) (S : Finset (Fin m)) :
    Fin.natAdd m (2 : Fin 3) ∈ r3Vert m a b c_bit S ↔ a = true := by
  have h : Fin.natAdd m (2 : Fin 3) = Fin.last (m + 2) := by ext; simp
  rw [h, r3Vert, mem_r3LiftBit_last]

/-- Cardinality of `r3Vert`. -/
theorem card_r3Vert {m : ℕ} (a b c_bit : Bool) (S : Finset (Fin m)) :
    #(r3Vert m a b c_bit S) = #S + c_bit.toNat + b.toNat + a.toNat := by
  simp only [r3Vert, card_r3LiftBit]

/-- Inserting an exterior index commutes with `r3Vert`. -/
theorem r3Vert_insert_castAdd {m : ℕ} (a b c_bit : Bool) (S : Finset (Fin m)) (x : Fin m) :
    r3Vert m a b c_bit (insert x S) = insert (Fin.castAdd 3 x) (r3Vert m a b c_bit S) := by
  have hsu {k : ℕ} (y : Fin k) : (Fin.last k).succAboveEmb y = y.castSucc := by
    ext; simp [Fin.succAbove, Fin.lt_def]
  have hstep : ∀ {k : ℕ} (bit : Bool) (T : Finset (Fin k)) (y : Fin k),
      r3LiftBit bit (insert y T) = insert y.castSucc (r3LiftBit bit T) := by
    intro k bit T y
    cases bit
    · simp [r3LiftBit, Finset.map_insert, hsu]
    · simp only [r3LiftBit, ↓reduceIte, Finset.map_insert, hsu]
      exact Finset.insert_comm _ _ _
  have hcast : Fin.castAdd 3 x = x.castSucc.castSucc.castSucc := by ext; simp
  rw [r3Vert, hstep, hstep, hstep, ← hcast, r3Vert]

/-- Flipping the `c` bit inserts `Fin.natAdd m 0` into `r3Vert`. -/
theorem r3Vert_flip_c {m : ℕ} (a b : Bool) (S : Finset (Fin m)) :
    r3Vert m a b true S = insert (Fin.natAdd m (0 : Fin 3)) (r3Vert m a b false S) := by
  ext y
  induction y using Fin.addCases with
  | left i =>
    have hne : Fin.castAdd 3 i ≠ Fin.natAdd m (0 : Fin 3) := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [mem_r3Vert_castAdd, hne]
  | right k =>
    fin_cases k
    · simp [mem_r3Vert_natAdd_zero]
    · have hne : Fin.natAdd m (1 : Fin 3) ≠ Fin.natAdd m (0 : Fin 3) := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [mem_r3Vert_natAdd_one, hne]
    · have hne : Fin.natAdd m (2 : Fin 3) ≠ Fin.natAdd m (0 : Fin 3) := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [mem_r3Vert_natAdd_two, hne]

/-- Flipping the `b` bit inserts `Fin.natAdd m 1` into `r3Vert`. -/
theorem r3Vert_flip_b {m : ℕ} (a c_bit : Bool) (S : Finset (Fin m)) :
    r3Vert m a true c_bit S = insert (Fin.natAdd m (1 : Fin 3)) (r3Vert m a false c_bit S) := by
  ext y
  induction y using Fin.addCases with
  | left i =>
    have hne : Fin.castAdd 3 i ≠ Fin.natAdd m (1 : Fin 3) := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [mem_r3Vert_castAdd, hne]
  | right k =>
    fin_cases k
    · have hne : Fin.natAdd m (0 : Fin 3) ≠ Fin.natAdd m (1 : Fin 3) := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [mem_r3Vert_natAdd_zero, hne]
    · simp [mem_r3Vert_natAdd_one]
    · have hne : Fin.natAdd m (2 : Fin 3) ≠ Fin.natAdd m (1 : Fin 3) := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [mem_r3Vert_natAdd_two, hne]

/-- Flipping the `a` bit inserts `Fin.natAdd m 2` into `r3Vert`. -/
theorem r3Vert_flip_a {m : ℕ} (b c_bit : Bool) (S : Finset (Fin m)) :
    r3Vert m true b c_bit S = insert (Fin.natAdd m (2 : Fin 3)) (r3Vert m false b c_bit S) := by
  ext y
  induction y using Fin.addCases with
  | left i =>
    have hne : Fin.castAdd 3 i ≠ Fin.natAdd m (2 : Fin 3) := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [mem_r3Vert_castAdd, hne]
  | right k =>
    fin_cases k
    · have hne : Fin.natAdd m (0 : Fin 3) ≠ Fin.natAdd m (2 : Fin 3) := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [mem_r3Vert_natAdd_zero, hne]
    · have hne : Fin.natAdd m (1 : Fin 3) ≠ Fin.natAdd m (2 : Fin 3) := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [mem_r3Vert_natAdd_one, hne]
    · simp [mem_r3Vert_natAdd_two]

/-- Select the `0`-face (`bit = false`) or `1`-face (`bit = true`) at `Fin.last k`. -/
@[expose] def cubeFaceAt {C : Type*} [Category* C] {k : ℕ} (bit : Bool)
    (F : Finset (Fin (k + 1)) ⥤ C) : Finset (Fin k) ⥤ C :=
  if bit then F.cubeFaceOneAt (Fin.last k) else F.cubeFaceZeroAt (Fin.last k)

/-- Restrict a morphism of `(k + 1)`-cubes to the `0`-face or `1`-face at `Fin.last k`. -/
@[expose] def cubeFaceAtMap {C : Type*} [Category* C] {k : ℕ} (bit : Bool)
    {F G : Finset (Fin (k + 1)) ⥤ C} (α : F ⟶ G) : cubeFaceAt bit F ⟶ cubeFaceAt bit G :=
  match bit with
  | false => cubeFaceZeroAtMap α (Fin.last k)
  | true => cubeFaceOneAtMap α (Fin.last k)

/-- The `m`-cube at corner `(a, b, c_bit)` of an `(m + 3)`-cube `F`. -/
@[expose] def r3CornerCube {C : Type*} [Category* C] {m : ℕ}
    (F : Finset (Fin (m + 3)) ⥤ C) (a b c_bit : Bool) : Finset (Fin m) ⥤ C :=
  cubeFaceAt c_bit (cubeFaceAt b (cubeFaceAt a F))

/-- Object of `r3CornerCube` at `S` equals `F.obj (r3Vert m a b c_bit S)`. -/
theorem r3CornerCube_obj {C : Type*} [Category* C] {m : ℕ}
    (F : Finset (Fin (m + 3)) ⥤ C) (a b c_bit : Bool) (S : Finset (Fin m)) :
    (r3CornerCube F a b c_bit).obj S = F.obj (r3Vert m a b c_bit S) := by
  cases a <;> cases b <;> cases c_bit <;> rfl

private theorem eqToHom_comp_eq_of_eq {C : Type*} [Category* C] {X Y : C}
    (h1 : X = X) (h2 : Y = Y) {f g : X ⟶ Y} (h : f = g) :
    eqToHom h1 ≫ f ≫ eqToHom h2 = g := by
  simp [h]

/-- Evaluation of `r3CornerCube (mapCubeFunctor e F)` on a morphism `f : S ⟶ T`. -/
theorem r3CornerCube_map_mapCubeFunctor {C : Type*} [Category* C] {n m : ℕ}
    (e : Fin n ≃ Fin (m + 3)) (F : Finset (Fin n) ⥤ C) (a b c_bit : Bool)
    {S T : Finset (Fin m)} (f : S ⟶ T) :
    eqToHom (r3CornerCube_obj (mapCubeFunctor e F) a b c_bit S).symm ≫
      (r3CornerCube (mapCubeFunctor e F) a b c_bit).map f ≫
      eqToHom (r3CornerCube_obj (mapCubeFunctor e F) a b c_bit T) =
    F.map (homOfLE (Finset.map_subset_map.mpr (r3Vert_mono a b c_bit (leOfHom f)))) := by
  cases a <;> cases b <;> cases c_bit <;>
    exact eqToHom_comp_eq_of_eq _ _ (congrArg F.map (Subsingleton.elim _ _))

/-- Evaluation of the `c`-direction face map on `mapCubeFunctor e F`. -/
theorem r3CornerCube_faceMap_c_mapCubeFunctor {C : Type*} [Category* C] {n m : ℕ}
    (e : Fin n ≃ Fin (m + 3)) (F : Finset (Fin n) ⥤ C) (a b : Bool) (S : Finset (Fin m))
    (hle : (r3Vert m a b false S).map e.symm.toEmbedding ≤
      (r3Vert m a b true S).map e.symm.toEmbedding) :
    eqToHom (r3CornerCube_obj (mapCubeFunctor e F) a b false S).symm ≫
      ((cubeFaceAt b (cubeFaceAt a (mapCubeFunctor e F))).cubeFaceMapAt (Fin.last m)).app S ≫
      eqToHom (r3CornerCube_obj (mapCubeFunctor e F) a b true S) =
    F.map (homOfLE hle) := by
  cases a <;> cases b <;>
    exact eqToHom_comp_eq_of_eq _ _
      (by simp only [Functor.cubeFaceMapAt_app]; exact congrArg F.map (Subsingleton.elim _ _))

/-- Evaluation of the `b`-direction face map on `mapCubeFunctor e F`. -/
theorem r3CornerCube_faceMap_b_mapCubeFunctor {C : Type*} [Category* C] {n m : ℕ}
    (e : Fin n ≃ Fin (m + 3)) (F : Finset (Fin n) ⥤ C) (a c_bit : Bool) (S : Finset (Fin m))
    (hle : (r3Vert m a false c_bit S).map e.symm.toEmbedding ≤
      (r3Vert m a true c_bit S).map e.symm.toEmbedding) :
    eqToHom (r3CornerCube_obj (mapCubeFunctor e F) a false c_bit S).symm ≫
      (cubeFaceAtMap c_bit
        ((cubeFaceAt a (mapCubeFunctor e F)).cubeFaceMapAt (Fin.last (m + 1)))).app S ≫
      eqToHom (r3CornerCube_obj (mapCubeFunctor e F) a true c_bit S) =
    F.map (homOfLE hle) := by
  cases a <;> cases c_bit <;>
    exact eqToHom_comp_eq_of_eq _ _
      (by
        simp only [cubeFaceAtMap, cubeFaceZeroAtMap_app, cubeFaceOneAtMap_app,
          Functor.cubeFaceMapAt_app]
        exact congrArg F.map (Subsingleton.elim _ _))

/-- Evaluation of the `a`-direction face map on `mapCubeFunctor e F`. -/
theorem r3CornerCube_faceMap_a_mapCubeFunctor {C : Type*} [Category* C] {n m : ℕ}
    (e : Fin n ≃ Fin (m + 3)) (F : Finset (Fin n) ⥤ C) (b c_bit : Bool) (S : Finset (Fin m))
    (hle : (r3Vert m false b c_bit S).map e.symm.toEmbedding ≤
      (r3Vert m true b c_bit S).map e.symm.toEmbedding) :
    eqToHom (r3CornerCube_obj (mapCubeFunctor e F) false b c_bit S).symm ≫
      (cubeFaceAtMap c_bit (cubeFaceAtMap b
        ((mapCubeFunctor e F).cubeFaceMapAt (Fin.last (m + 2))))).app S ≫
      eqToHom (r3CornerCube_obj (mapCubeFunctor e F) true b c_bit S) =
    F.map (homOfLE hle) := by
  cases b <;> cases c_bit <;>
    exact eqToHom_comp_eq_of_eq _ _
      ((Functor.cubeFaceMapAt_app (mapCubeFunctor e F) (Fin.last (m + 2)) _).trans
        (congrArg F.map (Subsingleton.elim _ _)))

/-- Crossing reindexing equivalence placing exterior crossings on `Fin.castAdd 3` and the three
triangle crossings `c k` at `Fin.natAdd m (σ3 k)`. -/
def r3FullEquiv {n m : ℕ} (c : Fin 3 ↪ Fin n)
    (extEquiv : { i : Fin n // i ∉ Set.range c } ≃ Fin m)
    (σ3 : Equiv.Perm (Fin 3)) : Fin n ≃ Fin (m + 3) :=
  (Equiv.sumCompl (· ∈ Set.range c)).symm.trans <|
    (Equiv.sumComm _ _).trans <|
      (Equiv.sumCongr extEquiv ((Equiv.ofInjective c c.injective).symm.trans σ3)).trans
        finSumFinEquiv

/-- Action of `r3FullEquiv` on a triangle crossing `c k`. -/
theorem r3FullEquiv_apply_c {n m : ℕ} (c : Fin 3 ↪ Fin n)
    (extEquiv : { i : Fin n // i ∉ Set.range c } ≃ Fin m) (σ3 : Equiv.Perm (Fin 3))
    (k : Fin 3) :
    r3FullEquiv c extEquiv σ3 (c k) = Fin.natAdd m (σ3 k) := by
  have hmem : c k ∈ Set.range c := ⟨k, rfl⟩
  simp only [r3FullEquiv, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hmem,
    Equiv.sumComm_apply, Sum.swap_inl, Equiv.sumCongr_apply, Sum.map_inr,
    finSumFinEquiv_apply_right]
  congr 1
  exact congrArg σ3 (Equiv.ofInjective_symm_apply c.injective k)

/-- Action of `r3FullEquiv` on an exterior crossing `i ∉ Set.range c`. -/
theorem r3FullEquiv_apply_notMem {n m : ℕ} (c : Fin 3 ↪ Fin n)
    (extEquiv : { i : Fin n // i ∉ Set.range c } ≃ Fin m) (σ3 : Equiv.Perm (Fin 3))
    {i : Fin n} (hi : i ∉ Set.range c) :
    r3FullEquiv c extEquiv σ3 i = Fin.castAdd 3 (extEquiv ⟨i, hi⟩) := by
  simp [r3FullEquiv, Equiv.sumCompl_symm_apply_of_neg hi]

/-- Action of `(r3FullEquiv ...).symm` on `Fin.natAdd m k`. -/
theorem r3FullEquiv_symm_natAdd {n m : ℕ} (c : Fin 3 ↪ Fin n)
    (extEquiv : { i : Fin n // i ∉ Set.range c } ≃ Fin m) (σ3 : Equiv.Perm (Fin 3))
    (k : Fin 3) :
    (r3FullEquiv c extEquiv σ3).symm (Fin.natAdd m k) = c (σ3.symm k) := by
  apply (r3FullEquiv c extEquiv σ3).injective
  rw [Equiv.apply_symm_apply, r3FullEquiv_apply_c, Equiv.apply_symm_apply]

/-- Action of `(r3FullEquiv ...).symm` on `Fin.castAdd 3 i`. -/
theorem r3FullEquiv_symm_castAdd {n m : ℕ} (c : Fin 3 ↪ Fin n)
    (extEquiv : { i : Fin n // i ∉ Set.range c } ≃ Fin m) (σ3 : Equiv.Perm (Fin 3))
    (i : Fin m) :
    (r3FullEquiv c extEquiv σ3).symm (Fin.castAdd 3 i) = (extEquiv.symm i).1 := by
  apply (r3FullEquiv c extEquiv σ3).injective
  rw [Equiv.apply_symm_apply, r3FullEquiv_apply_notMem c extEquiv σ3 (extEquiv.symm i).2]
  simp

end VerticesAndCorners

end PaperLib.KhovanovReidemeister
