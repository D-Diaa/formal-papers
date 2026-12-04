module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import TauCeti.KnotTheory.Khovanov.Complex
public import TauCeti.KnotTheory.PDCode.Reidemeister.Three.Planar
import PaperLib.KnotTheory.Khovanov.Reidemeister.GaussianElimination
import PaperLib.KnotTheory.Khovanov.Reidemeister.R3Cube

/-!
# Reidemeister III Invariance of the Khovanov Bracket

This module completes Bar-Natan's Gaussian-elimination proof of Reidemeister III invariance for
the unnormalized Khovanov bracket `PDCode.khovanovBracket`:
for any planar `PDCode n` with an acyclic R3 triangle `c : Fin 3 ↪ Fin n`, the brackets of `D`
and `D.reidemeisterThree c` are isomorphic in `HomotopyCategory (ModuleCat R) (.up ℤ)` in every
quantum degree `j`.

## References

- M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. **101** (2000),
  no. 3, 359–426, Theorem 1.
- D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*, Algebr. Geom. Topol.
  **2** (2002), 337–370, §3.5.3.
- D. Bar-Natan, *Fast Khovanov homology computations*, J. Knot Theory Ramifications **16**
  (2007), no. 3, 243–255, Lemma 4.2.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex Finset
open TauCeti TauCeti.Khovanov TauCeti.PDCode

namespace PaperLib.KhovanovReidemeister

universe u

private def cubeComplexMapIso {R : Type u} [CommRing R] {ι : Type*} [LinearOrder ι] [Fintype ι]
    {F G : Finset ι ⥤ ModuleCat.{u} R} (e : F ≅ G) : F.cubeComplex ≅ G.cubeComplex where
  hom := NatTrans.cubeComplexMap e.hom
  inv := NatTrans.cubeComplexMap e.inv
  hom_inv_id := by rw [← NatTrans.cubeComplexMap_comp, e.hom_inv_id, NatTrans.cubeComplexMap_id]
  inv_hom_id := by rw [← NatTrans.cubeComplexMap_comp, e.inv_hom_id, NatTrans.cubeComplexMap_id]

private theorem cubeComplexMapIso_hom {R : Type u} [CommRing R] {ι : Type*} [LinearOrder ι]
    [Fintype ι] {F G : Finset ι ⥤ ModuleCat.{u} R} (e : F ≅ G) :
    (cubeComplexMapIso e).hom = NatTrans.cubeComplexMap e.hom := rfl

/-! ### 1. Transporting the triple mapping cone across `B01 ≅ B00 ⊞ B11` -/

private def transportDoubleConeRight {C : Type*} [Category* C] [Preadditive C]
    [HasBinaryBiproducts C]
    {A00 A01 A10 A11 B00 B01 B10 B11 M : CochainComplex C ℤ}
    {fA : A00 ⟶ A01} {gA : A00 ⟶ A10} {hA : A01 ⟶ A11} {kA : A10 ⟶ A11} (hsqA : fA ≫ hA = gA ≫ kA)
    {fB : B00 ⟶ B01} {gB : B00 ⟶ B10} {hB : B01 ⟶ B11} {kB : B10 ⟶ B11} (hsqB : fB ≫ hB = gB ≫ kB)
    {φ00 : A00 ⟶ B00} {φ01 : A01 ⟶ B01} {φ10 : A10 ⟶ B10} {φ11 : A11 ⟶ B11}
    (hφf : fA ≫ φ01 = φ00 ≫ fB) (hφk : kA ≫ φ11 = φ10 ≫ kB)
    (hφg : gA ≫ φ10 = φ00 ≫ gB) (hφh : hA ≫ φ11 = φ01 ≫ hB)
    (e : B01 ≅ M) :
    mappingCone (mappingCone.map (mappingCone.map fA kA gA hA hsqA)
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
            simp only [HomologicalComplex.comp_f] at this; rw [reassoc_of% this]
          · rw [mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f,
              mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f]
            have := congrArg (fun x ↦ x.f p) hφh
            simp only [HomologicalComplex.comp_f] at this; rw [reassoc_of% this])) ≅
      mappingCone (mappingCone.map (mappingCone.map fA kA gA hA hsqA)
        (mappingCone.map (fB ≫ e.hom) kB gB (e.inv ≫ hB) (by simp [hsqB]))
        (mappingCone.map fA (fB ≫ e.hom) φ00 (φ01 ≫ e.hom) (by simp [reassoc_of% hφf]))
        (mappingCone.map kA kB φ10 φ11 hφk)
        (by
          ext p
          rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
            mappingCone.ext_from_iff _ (p + 1) p rfl]
          constructor
          · rw [mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f,
              mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f]
            have := congrArg (fun x ↦ x.f (p + 1)) hφg
            simp only [HomologicalComplex.comp_f] at this; rw [reassoc_of% this]
          · rw [mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f,
              mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f]
            have h' : hA ≫ φ11 = (φ01 ≫ e.hom) ≫ e.inv ≫ hB := by simp [hφh]
            have := congrArg (fun x ↦ x.f p) h'
            simp only [HomologicalComplex.comp_f, Category.assoc] at this ⊢
            rw [reassoc_of% this])) :=
  mappingCone.mapIso (Iso.refl _)
    (mappingCone.mapIso (mappingCone.mapIso (Iso.refl _) e (by simp)) (Iso.refl _)
      (by
        ext p
        rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
          mappingCone.ext_from_iff _ (p + 1) p rfl]
        constructor
        · simp [mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f]
        · simp only [mappingCone.mapIso_hom, mappingCone.inr_f_map_f_assoc,
            mappingCone.inr_f_map_f, Iso.refl_hom, HomologicalComplex.id_f, Category.comp_id,
            HomologicalComplex.comp_f]
          have h := congrArg (fun x ↦ x.f p) e.hom_inv_id
          simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f] at h
          rw [← Category.assoc, reassoc_of% h]))
    (by
      ext p
      rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
        mappingCone.ext_from_iff _ (p + 1) p rfl]
      constructor
      · simp only [Iso.refl_hom, mappingCone.mapIso_hom, HomologicalComplex.id_f, Category.id_comp]
        have hmap : mappingCone.map fA fB φ00 φ01 hφf ≫
            mappingCone.map fB (fB ≫ e.hom) (𝟙 B00) e.hom (by simp) =
            mappingCone.map fA (fB ≫ e.hom) φ00 (φ01 ≫ e.hom) (by simp [reassoc_of% hφf]) := by
          ext q
          rw [HomologicalComplex.comp_f, mappingCone.ext_from_iff _ (q + 1) q rfl]
          constructor
          · simp [mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f]
          · simp [mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f]
        have hf := congrArg (fun x ↦ x.f (p + 1)) hmap
        simp only [HomologicalComplex.comp_f] at hf
        rw [mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f, mappingCone.inl_v_map_f,
          reassoc_of% hf]
      · simp only [Iso.refl_hom, mappingCone.mapIso_hom, HomologicalComplex.id_f, Category.id_comp]
        rw [mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f, mappingCone.inr_f_map_f]
        simp)

private def transportDoubleConeLeft {C : Type*} [Category* C] [Preadditive C]
    [HasBinaryBiproducts C]
    {A00 A01 A10 A11 B00 B01 B10 B11 M : CochainComplex C ℤ}
    {fA : A00 ⟶ A01} {gA : A00 ⟶ A10} {hA : A01 ⟶ A11} {kA : A10 ⟶ A11} (hsqA : fA ≫ hA = gA ≫ kA)
    {fB : B00 ⟶ B01} {gB : B00 ⟶ B10} {hB : B01 ⟶ B11} {kB : B10 ⟶ B11} (hsqB : fB ≫ hB = gB ≫ kB)
    {φ00 : B00 ⟶ A00} {φ01 : B01 ⟶ A01} {φ10 : B10 ⟶ A10} {φ11 : B11 ⟶ A11}
    (hφf : fB ≫ φ01 = φ00 ≫ fA) (hφk : kB ≫ φ11 = φ10 ≫ kA)
    (hφg : gB ≫ φ10 = φ00 ≫ gA) (hφh : hB ≫ φ11 = φ01 ≫ hA)
    (e : B01 ≅ M) :
    mappingCone (mappingCone.map (mappingCone.map fB kB gB hB hsqB)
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
            simp only [HomologicalComplex.comp_f] at this; rw [reassoc_of% this]
          · rw [mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f,
              mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f]
            have := congrArg (fun x ↦ x.f p) hφh
            simp only [HomologicalComplex.comp_f] at this; rw [reassoc_of% this])) ≅
      mappingCone (mappingCone.map
        (mappingCone.map (fB ≫ e.hom) kB gB (e.inv ≫ hB) (by simp [hsqB]))
        (mappingCone.map fA kA gA hA hsqA)
        (mappingCone.map (fB ≫ e.hom) fA φ00 (e.inv ≫ φ01) (by simp [hφf]))
        (mappingCone.map kB kA φ10 φ11 hφk)
        (by
          ext p
          rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
            mappingCone.ext_from_iff _ (p + 1) p rfl]
          constructor
          · rw [mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f,
              mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f]
            have := congrArg (fun x ↦ x.f (p + 1)) hφg
            simp only [HomologicalComplex.comp_f] at this; rw [reassoc_of% this]
          · rw [mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f,
              mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f]
            have h' : (e.inv ≫ hB) ≫ φ11 = (e.inv ≫ φ01) ≫ hA := by simp [hφh]
            have := congrArg (fun x ↦ x.f p) h'
            simp only [HomologicalComplex.comp_f, Category.assoc] at this ⊢
            rw [reassoc_of% this])) :=
  mappingCone.mapIso
    (mappingCone.mapIso (mappingCone.mapIso (Iso.refl _) e (by simp)) (Iso.refl _)
      (by
        ext p
        rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
          mappingCone.ext_from_iff _ (p + 1) p rfl]
        constructor
        · simp [mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f]
        · simp only [mappingCone.mapIso_hom, mappingCone.inr_f_map_f_assoc,
            mappingCone.inr_f_map_f, Iso.refl_hom, HomologicalComplex.id_f, Category.comp_id,
            HomologicalComplex.comp_f]
          have h := congrArg (fun x ↦ x.f p) e.hom_inv_id
          simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f] at h
          rw [← Category.assoc, reassoc_of% h]))
    (Iso.refl _)
    (by
      ext p
      rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
        mappingCone.ext_from_iff _ (p + 1) p rfl]
      constructor
      · simp only [Iso.refl_hom, mappingCone.mapIso_hom, HomologicalComplex.id_f, Category.comp_id]
        have hmap : mappingCone.map fB (fB ≫ e.hom) (𝟙 B00) e.hom (by simp) ≫
            mappingCone.map (fB ≫ e.hom) fA φ00 (e.inv ≫ φ01) (by simp [hφf]) =
            mappingCone.map fB fA φ00 φ01 hφf := by
          ext q
          rw [HomologicalComplex.comp_f, mappingCone.ext_from_iff _ (q + 1) q rfl]
          constructor
          · simp [mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f]
          · simp only [mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f,
              HomologicalComplex.comp_f]
            have h := congrArg (fun x ↦ x.f q) e.hom_inv_id
            simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f] at h
            rw [← Category.assoc, reassoc_of% h]
        have hf := congrArg (fun x ↦ x.f (p + 1)) hmap
        simp only [HomologicalComplex.comp_f] at hf
        rw [mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f, mappingCone.inl_v_map_f,
          reassoc_of% hf]
      · simp only [Iso.refl_hom, mappingCone.mapIso_hom, HomologicalComplex.id_f, Category.comp_id]
        rw [mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f, mappingCone.inr_f_map_f]
        simp)

private theorem cubeFaceZeroAtMap_nat {m : ℕ} {R : Type u} [CommRing R]
    (F : Finset (Fin (m + 3)) ⥤ ModuleCat.{u} R) :
    cubeFaceZeroAtMap ((F.cubeFaceZeroAt (Fin.last (m + 2))).cubeFaceMapAt (Fin.last (m + 1)))
        (Fin.last m) ≫
      cubeFaceZeroAtMap (cubeFaceOneAtMap (F.cubeFaceMapAt (Fin.last (m + 2)))
        (Fin.last (m + 1))) (Fin.last m) =
    cubeFaceZeroAtMap (cubeFaceZeroAtMap (F.cubeFaceMapAt (Fin.last (m + 2)))
        (Fin.last (m + 1))) (Fin.last m) ≫
      cubeFaceZeroAtMap ((F.cubeFaceOneAt (Fin.last (m + 2))).cubeFaceMapAt (Fin.last (m + 1)))
        (Fin.last m) := by
  apply NatTrans.ext; funext S
  simp only [NatTrans.comp_app, cubeFaceZeroAtMap_app, cubeFaceOneAtMap_app]
  simpa only [Functor.cubeFaceMapAt_app] using
    (F.cubeFaceMapAt (Fin.last (m + 2))).naturality
      (homOfLE (Finset.subset_insert (Fin.last (m + 1)) _))

private theorem cubeFaceOneAtMap_nat {m : ℕ} {R : Type u} [CommRing R]
    (F : Finset (Fin (m + 3)) ⥤ ModuleCat.{u} R) :
    cubeFaceOneAtMap ((F.cubeFaceZeroAt (Fin.last (m + 2))).cubeFaceMapAt (Fin.last (m + 1)))
        (Fin.last m) ≫
      cubeFaceOneAtMap (cubeFaceOneAtMap (F.cubeFaceMapAt (Fin.last (m + 2)))
        (Fin.last (m + 1))) (Fin.last m) =
    cubeFaceOneAtMap (cubeFaceZeroAtMap (F.cubeFaceMapAt (Fin.last (m + 2)))
        (Fin.last (m + 1))) (Fin.last m) ≫
      cubeFaceOneAtMap ((F.cubeFaceOneAt (Fin.last (m + 2))).cubeFaceMapAt (Fin.last (m + 1)))
        (Fin.last m) := by
  apply NatTrans.ext; funext S
  simp only [NatTrans.comp_app, cubeFaceZeroAtMap_app, cubeFaceOneAtMap_app]
  simpa only [Functor.cubeFaceMapAt_app] using
    (F.cubeFaceMapAt (Fin.last (m + 2))).naturality
      (homOfLE (Finset.subset_insert (Fin.last (m + 1)) _))

private theorem inv_eq_id_of_eq_id {C : Type*} [Category* C] {X : C} {f : X ⟶ X}
    [IsIso f] (h : f = 𝟙 X) : inv f = 𝟙 X :=
  calc inv f = 𝟙 X ≫ inv f := (Category.id_comp _).symm
    _ = f ≫ inv f := congrArg (· ≫ _) h.symm
    _ = 𝟙 X := IsIso.hom_inv_id f

private theorem cubeComplexMap_square_eq {m : ℕ} {R : Type u} [CommRing R]
    {F₁ F₂ F₃ F₄ : Finset (Fin m) ⥤ ModuleCat.{u} R}
    {f₁ : F₁ ⟶ F₂} {g₁ : F₂ ⟶ F₄} {f₂ : F₁ ⟶ F₃} {g₂ : F₃ ⟶ F₄} (h : f₁ ≫ g₁ = f₂ ≫ g₂) :
    NatTrans.cubeComplexMap f₁ ≫ NatTrans.cubeComplexMap g₁ =
      NatTrans.cubeComplexMap f₂ ≫ NatTrans.cubeComplexMap g₂ := by
  rw [← NatTrans.cubeComplexMap_comp, ← NatTrans.cubeComplexMap_comp, h]

private theorem cubeComplexMap_comp3_left_eq {m : ℕ} {R : Type u} [CommRing R]
    {F₁ F₂ F₃ F₄ F₅ : Finset (Fin m) ⥤ ModuleCat.{u} R}
    {f₁ : F₁ ⟶ F₂} {f₂ : F₂ ⟶ F₃} {f₃ : F₃ ⟶ F₅} {g₁ : F₁ ⟶ F₄} {g₂ : F₄ ⟶ F₅}
    (h : f₁ ≫ f₂ ≫ f₃ = g₁ ≫ g₂) :
    NatTrans.cubeComplexMap f₁ ≫ NatTrans.cubeComplexMap f₂ ≫ NatTrans.cubeComplexMap f₃ =
      NatTrans.cubeComplexMap g₁ ≫ NatTrans.cubeComplexMap g₂ := by
  rw [← NatTrans.cubeComplexMap_comp, ← NatTrans.cubeComplexMap_comp,
    ← NatTrans.cubeComplexMap_comp, h]

private theorem cubeComplexMap_comp3_right_eq {m : ℕ} {R : Type u} [CommRing R]
    {F₁ F₂ F₃ F₄ F₅ : Finset (Fin m) ⥤ ModuleCat.{u} R}
    {f₁ : F₁ ⟶ F₂} {f₂ : F₂ ⟶ F₅} {g₁ : F₁ ⟶ F₃} {g₂ : F₃ ⟶ F₄} {g₃ : F₄ ⟶ F₅}
    (h : f₁ ≫ f₂ = g₁ ≫ g₂ ≫ g₃) :
    NatTrans.cubeComplexMap f₁ ≫ NatTrans.cubeComplexMap f₂ =
      NatTrans.cubeComplexMap g₁ ≫ NatTrans.cubeComplexMap g₂ ≫ NatTrans.cubeComplexMap g₃ := by
  rw [← NatTrans.cubeComplexMap_comp, ← NatTrans.cubeComplexMap_comp,
    ← NatTrans.cubeComplexMap_comp, h]

private def transportCubeDoubleConeRight {m : ℕ} {R : Type u} [CommRing R]
    (F : Finset (Fin (m + 3)) ⥤ ModuleCat.{u} R) {M : CochainComplex (ModuleCat.{u} R) ℤ}
    (e : (((F.cubeFaceOneAt (Fin.last (m + 2))).cubeFaceZeroAt
      (Fin.last (m + 1))).cubeFaceOneAt (Fin.last m)).cubeComplex ≅ M) :
    mappingCone (twoFaceDoubleConeMap (F.cubeFaceMapAt (Fin.last (m + 2)))) ≅
      mappingCone (mappingCone.map
        (mappingCone.map
          (NatTrans.cubeComplexMap (((F.cubeFaceZeroAt (Fin.last (m + 2))).cubeFaceZeroAt
            (Fin.last (m + 1))).cubeFaceMapAt (Fin.last m)))
          (NatTrans.cubeComplexMap (((F.cubeFaceZeroAt (Fin.last (m + 2))).cubeFaceOneAt
            (Fin.last (m + 1))).cubeFaceMapAt (Fin.last m)))
          (NatTrans.cubeComplexMap (cubeFaceZeroAtMap
            ((F.cubeFaceZeroAt (Fin.last (m + 2))).cubeFaceMapAt (Fin.last (m + 1))) (Fin.last m)))
          (NatTrans.cubeComplexMap (cubeFaceOneAtMap
            ((F.cubeFaceZeroAt (Fin.last (m + 2))).cubeFaceMapAt (Fin.last (m + 1))) (Fin.last m)))
          (twoFaceCubeSquare_comm _))
        (mappingCone.map
          (NatTrans.cubeComplexMap (((F.cubeFaceOneAt (Fin.last (m + 2))).cubeFaceZeroAt
            (Fin.last (m + 1))).cubeFaceMapAt (Fin.last m)) ≫ e.hom)
          (NatTrans.cubeComplexMap (((F.cubeFaceOneAt (Fin.last (m + 2))).cubeFaceOneAt
            (Fin.last (m + 1))).cubeFaceMapAt (Fin.last m)))
          (NatTrans.cubeComplexMap (cubeFaceZeroAtMap
            ((F.cubeFaceOneAt (Fin.last (m + 2))).cubeFaceMapAt (Fin.last (m + 1))) (Fin.last m)))
          (e.inv ≫ NatTrans.cubeComplexMap (cubeFaceOneAtMap
            ((F.cubeFaceOneAt (Fin.last (m + 2))).cubeFaceMapAt (Fin.last (m + 1))) (Fin.last m)))
          (by simp [twoFaceCubeSquare_comm]))
        (mappingCone.map
          (NatTrans.cubeComplexMap (((F.cubeFaceZeroAt (Fin.last (m + 2))).cubeFaceZeroAt
            (Fin.last (m + 1))).cubeFaceMapAt (Fin.last m)))
          (NatTrans.cubeComplexMap (((F.cubeFaceOneAt (Fin.last (m + 2))).cubeFaceZeroAt
            (Fin.last (m + 1))).cubeFaceMapAt (Fin.last m)) ≫ e.hom)
          (NatTrans.cubeComplexMap (cubeFaceZeroAtMap
            (cubeFaceZeroAtMap (F.cubeFaceMapAt (Fin.last (m + 2))) (Fin.last (m + 1)))
            (Fin.last m)))
          (NatTrans.cubeComplexMap (cubeFaceOneAtMap
            (cubeFaceZeroAtMap (F.cubeFaceMapAt (Fin.last (m + 2))) (Fin.last (m + 1)))
            (Fin.last m)) ≫ e.hom)
          (by simp only [← Category.assoc, ← NatTrans.cubeComplexMap_comp,
            cubeFaceZeroAtMap_comp_cubeFaceMapAt]))
        (mappingCone.map
          (NatTrans.cubeComplexMap (((F.cubeFaceZeroAt (Fin.last (m + 2))).cubeFaceOneAt
            (Fin.last (m + 1))).cubeFaceMapAt (Fin.last m)))
          (NatTrans.cubeComplexMap (((F.cubeFaceOneAt (Fin.last (m + 2))).cubeFaceOneAt
            (Fin.last (m + 1))).cubeFaceMapAt (Fin.last m)))
          (NatTrans.cubeComplexMap (cubeFaceZeroAtMap
            (cubeFaceOneAtMap (F.cubeFaceMapAt (Fin.last (m + 2))) (Fin.last (m + 1)))
            (Fin.last m)))
          (NatTrans.cubeComplexMap (cubeFaceOneAtMap
            (cubeFaceOneAtMap (F.cubeFaceMapAt (Fin.last (m + 2))) (Fin.last (m + 1)))
            (Fin.last m)))
          (by simp only [← NatTrans.cubeComplexMap_comp, cubeFaceZeroAtMap_comp_cubeFaceMapAt]))
        (by
          apply HomologicalComplex.hom_ext; intro p
          rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
            mappingCone.ext_from_iff _ (p + 1) p rfl]
          constructor
          · rw [mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f,
              mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f]
            have h := congrArg (fun φ ↦ (NatTrans.cubeComplexMap φ).f (p + 1))
              (cubeFaceZeroAtMap_nat F)
            simp only [NatTrans.cubeComplexMap_comp, HomologicalComplex.comp_f] at h
            rw [reassoc_of% h]
          · rw [mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f,
              mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f]
            have h := congrArg (fun φ ↦ (NatTrans.cubeComplexMap φ).f p) (cubeFaceOneAtMap_nat F)
            simp only [NatTrans.cubeComplexMap_comp, HomologicalComplex.comp_f] at h
            have he := congrArg (fun x ↦ x.f p) e.hom_inv_id
            simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f] at he
            simp only [HomologicalComplex.comp_f, Category.assoc]
            rw [reassoc_of% he, reassoc_of% h])) := by
  rw [twoFaceDoubleConeMap_eq]
  exact transportDoubleConeRight (twoFaceCubeSquare_comm _) (twoFaceCubeSquare_comm _)
    (by simp only [← NatTrans.cubeComplexMap_comp, cubeFaceZeroAtMap_comp_cubeFaceMapAt])
    (by simp only [← NatTrans.cubeComplexMap_comp, cubeFaceZeroAtMap_comp_cubeFaceMapAt])
    (by simp only [← NatTrans.cubeComplexMap_comp, cubeFaceZeroAtMap_nat])
    (by simp only [← NatTrans.cubeComplexMap_comp, cubeFaceOneAtMap_nat])
    e

private def transportCubeDoubleConeLeft {m : ℕ} {R : Type u} [CommRing R]
    (F : Finset (Fin (m + 3)) ⥤ ModuleCat.{u} R) {M : CochainComplex (ModuleCat.{u} R) ℤ}
    (e : (((F.cubeFaceZeroAt (Fin.last (m + 2))).cubeFaceZeroAt
      (Fin.last (m + 1))).cubeFaceOneAt (Fin.last m)).cubeComplex ≅ M) :
    mappingCone (twoFaceDoubleConeMap (F.cubeFaceMapAt (Fin.last (m + 2)))) ≅
      mappingCone (mappingCone.map
        (mappingCone.map
          (NatTrans.cubeComplexMap (((F.cubeFaceZeroAt (Fin.last (m + 2))).cubeFaceZeroAt
            (Fin.last (m + 1))).cubeFaceMapAt (Fin.last m)) ≫ e.hom)
          (NatTrans.cubeComplexMap (((F.cubeFaceZeroAt (Fin.last (m + 2))).cubeFaceOneAt
            (Fin.last (m + 1))).cubeFaceMapAt (Fin.last m)))
          (NatTrans.cubeComplexMap (cubeFaceZeroAtMap
            ((F.cubeFaceZeroAt (Fin.last (m + 2))).cubeFaceMapAt (Fin.last (m + 1))) (Fin.last m)))
          (e.inv ≫ NatTrans.cubeComplexMap (cubeFaceOneAtMap
            ((F.cubeFaceZeroAt (Fin.last (m + 2))).cubeFaceMapAt (Fin.last (m + 1))) (Fin.last m)))
          (by simp [twoFaceCubeSquare_comm]))
        (mappingCone.map
          (NatTrans.cubeComplexMap (((F.cubeFaceOneAt (Fin.last (m + 2))).cubeFaceZeroAt
            (Fin.last (m + 1))).cubeFaceMapAt (Fin.last m)))
          (NatTrans.cubeComplexMap (((F.cubeFaceOneAt (Fin.last (m + 2))).cubeFaceOneAt
            (Fin.last (m + 1))).cubeFaceMapAt (Fin.last m)))
          (NatTrans.cubeComplexMap (cubeFaceZeroAtMap
            ((F.cubeFaceOneAt (Fin.last (m + 2))).cubeFaceMapAt (Fin.last (m + 1))) (Fin.last m)))
          (NatTrans.cubeComplexMap (cubeFaceOneAtMap
            ((F.cubeFaceOneAt (Fin.last (m + 2))).cubeFaceMapAt (Fin.last (m + 1))) (Fin.last m)))
          (twoFaceCubeSquare_comm _))
        (mappingCone.map
          (NatTrans.cubeComplexMap (((F.cubeFaceZeroAt (Fin.last (m + 2))).cubeFaceZeroAt
            (Fin.last (m + 1))).cubeFaceMapAt (Fin.last m)) ≫ e.hom)
          (NatTrans.cubeComplexMap (((F.cubeFaceOneAt (Fin.last (m + 2))).cubeFaceZeroAt
            (Fin.last (m + 1))).cubeFaceMapAt (Fin.last m)))
          (NatTrans.cubeComplexMap (cubeFaceZeroAtMap
            (cubeFaceZeroAtMap (F.cubeFaceMapAt (Fin.last (m + 2))) (Fin.last (m + 1)))
            (Fin.last m)))
          (e.inv ≫ NatTrans.cubeComplexMap (cubeFaceOneAtMap
            (cubeFaceZeroAtMap (F.cubeFaceMapAt (Fin.last (m + 2))) (Fin.last (m + 1)))
            (Fin.last m)))
          (by simp only [Category.assoc, Iso.hom_inv_id_assoc, ← NatTrans.cubeComplexMap_comp,
            cubeFaceZeroAtMap_comp_cubeFaceMapAt]))
        (mappingCone.map
          (NatTrans.cubeComplexMap (((F.cubeFaceZeroAt (Fin.last (m + 2))).cubeFaceOneAt
            (Fin.last (m + 1))).cubeFaceMapAt (Fin.last m)))
          (NatTrans.cubeComplexMap (((F.cubeFaceOneAt (Fin.last (m + 2))).cubeFaceOneAt
            (Fin.last (m + 1))).cubeFaceMapAt (Fin.last m)))
          (NatTrans.cubeComplexMap (cubeFaceZeroAtMap
            (cubeFaceOneAtMap (F.cubeFaceMapAt (Fin.last (m + 2))) (Fin.last (m + 1)))
            (Fin.last m)))
          (NatTrans.cubeComplexMap (cubeFaceOneAtMap
            (cubeFaceOneAtMap (F.cubeFaceMapAt (Fin.last (m + 2))) (Fin.last (m + 1)))
            (Fin.last m)))
          (by simp only [← NatTrans.cubeComplexMap_comp, cubeFaceZeroAtMap_comp_cubeFaceMapAt]))
        (by
          apply HomologicalComplex.hom_ext; intro p
          rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
            mappingCone.ext_from_iff _ (p + 1) p rfl]
          constructor
          · rw [mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f,
              mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f]
            have h := congrArg (fun φ ↦ (NatTrans.cubeComplexMap φ).f (p + 1))
              (cubeFaceZeroAtMap_nat F)
            simp only [NatTrans.cubeComplexMap_comp, HomologicalComplex.comp_f] at h
            rw [reassoc_of% h]
          · rw [mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f,
              mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f]
            have h := congrArg (fun φ ↦ (NatTrans.cubeComplexMap φ).f p) (cubeFaceOneAtMap_nat F)
            simp only [NatTrans.cubeComplexMap_comp, HomologicalComplex.comp_f] at h
            simp only [HomologicalComplex.comp_f, Category.assoc]
            rw [reassoc_of% h])) := by
  rw [twoFaceDoubleConeMap_eq]
  exact transportDoubleConeLeft (twoFaceCubeSquare_comm _) (twoFaceCubeSquare_comm _)
    (by simp only [← NatTrans.cubeComplexMap_comp, cubeFaceZeroAtMap_comp_cubeFaceMapAt])
    (by simp only [← NatTrans.cubeComplexMap_comp, cubeFaceZeroAtMap_comp_cubeFaceMapAt])
    (by simp only [← NatTrans.cubeComplexMap_comp, cubeFaceZeroAtMap_nat])
    (by simp only [← NatTrans.cubeComplexMap_comp, cubeFaceOneAtMap_nat])
    e

/-! ### 2. Homotopy equivalences on the right (`r3TIso = true`) and left (`r3TIso = false`) -/

section HomotopyAssembly

variable {n m : ℕ} (D : PDCode n) (hD : D.IsPlanar) (c : Fin 3 ↪ Fin n)
  (ht : D.HasReidemeisterThreeTriangle c)
  (extEquiv : { i : Fin n // i ∉ Set.range c } ≃ Fin m)
  (R : Type u) [CommRing R] (j : ℤ)

private theorem isIso_of_eq_id {C : Type*} [Category* C] {X : C} {f : X ⟶ X} (h : f = 𝟙 X) :
    IsIso f := by
  rw [h]; infer_instance

private def r3LoopBiprodIsoAt (t : Bool) (htiso : r3TIso (r3Over D c) = t) (isDp : Bool) :
    (r3CornerCube (r3Cube D hD c ht extEquiv R j isDp) t false true).cubeComplex ≅
      (r3CornerCube (r3Cube D hD c ht extEquiv R j isDp) t false false).cubeComplex ⊞
        (r3CornerCube (r3Cube D hD c ht extEquiv R j isDp) t true true).cubeComplex :=
  cubeComplexMapIso (eqToIso (by rw [htiso])) ≪≫
    r3LoopBiprodIso D hD c ht extEquiv R j isDp ≪≫
    biprod.mapIso (cubeComplexMapIso (eqToIso (by rw [htiso])))
      (cubeComplexMapIso (eqToIso (by rw [htiso])))

private theorem r3LoopBiprodIsoAt_hom_fst (t : Bool) (htiso : r3TIso (r3Over D c) = t)
    (isDp : Bool) :
    (r3LoopBiprodIsoAt D hD c ht extEquiv R j t htiso isDp).hom ≫ biprod.fst =
      NatTrans.cubeComplexMap
        (eqToHom (by rw [htiso]) ≫ r3LoopProjEpsNat D hD c ht extEquiv R j isDp ≫
          eqToHom (by rw [htiso])) := by
  simp only [r3LoopBiprodIsoAt, Iso.trans_hom, biprod.mapIso_hom, Category.assoc, biprod.map_fst,
    reassoc_of% (r3LoopBiprodIso_hom_fst D hD c ht extEquiv R j isDp), cubeComplexMapIso_hom,
    eqToIso.hom, ← NatTrans.cubeComplexMap_comp]

private theorem biprod_inr_r3LoopBiprodIsoAt_inv (t : Bool) (htiso : r3TIso (r3Over D c) = t)
    (isDp : Bool) :
    biprod.inr ≫ (r3LoopBiprodIsoAt D hD c ht extEquiv R j t htiso isDp).inv =
      NatTrans.cubeComplexMap
        (eqToHom (by rw [htiso]) ≫ r3LoopInclOneNat D hD c ht extEquiv R j isDp ≫
          eqToHom (by rw [htiso])) := by
  simp only [r3LoopBiprodIsoAt, Iso.trans_inv, biprod.mapIso_inv, biprod.inr_map_assoc,
    reassoc_of% (biprod_inr_r3LoopBiprodIso_inv D hD c ht extEquiv R j isDp),
    cubeComplexMapIso, eqToIso.inv, ← NatTrans.cubeComplexMap_comp, Category.assoc]

private theorem r3Edge_comp_projEpsAt {t isDp a_s b_s c_s : Bool}
    (htiso : r3TIso (r3Over D c) = t) {cr : Fin n}
    {edge : r3CornerCube (r3Cube D hD c ht extEquiv R j isDp) a_s b_s c_s ⟶
      r3CornerCube (r3Cube D hD c ht extEquiv R j isDp) t false true}
    (hsub : ∀ S, r3Sub D c extEquiv isDp t false true S =
      insert cr (r3Sub D c extEquiv isDp a_s b_s c_s S))
    (hnm : ∀ S, cr ∉ r3Sub D c extEquiv isDp a_s b_s c_s S)
    (hedge : ∀ S, (r3CornerObjIso D hD c ht extEquiv R j isDp a_s b_s c_s S).inv ≫ edge.app S ≫
        (r3CornerObjIso D hD c ht extEquiv R j isDp t false true S).hom =
      ((r3Code D c isDp).resolutionCube (r3Code_isPlanar D c ht.arcs hD isDp) R j).map
        (homOfLE (by rw [hsub S]; exact Finset.subset_insert _ _)))
    (hcard : a_s.toNat + b_s.toNat + c_s.toNat = t.toNat + 0 + 0)
    (hlfs : r3LoopFree isDp (r3CornerSm (r3Over D c) isDp a_s b_s c_s) = true)
    (hmatch : ∀ p, r3PortMatch isDp (r3CornerSm (r3Over D c) isDp a_s b_s c_s) p =
      r3PortMatch isDp (r3CornerSm (r3Over D c) isDp t false false) p) :
    edge ≫ eqToHom (by rw [htiso]) ≫ r3LoopProjEpsNat D hD c ht extEquiv R j isDp ≫
        eqToHom (by rw [htiso]) =
      (r3CornerNatIso D hD c ht extEquiv R j isDp isDp a_s b_s c_s t false false
        hcard hlfs
        (r3Corner_loopFree_nonB01 (r3Over D c) (r3Over_acyclic D c ht) isDp t false false (by simp))
        hmatch).hom := by
  subst htiso
  simpa using r3Edge_comp_projEps_eq_cornerNat D hD c ht extEquiv R j hsub hnm hedge hcard hlfs
    hmatch

private theorem r3InclOneAt_comp_edge {t isDp a_t b_t c_t : Bool}
    (htiso : r3TIso (r3Over D c) = t) {cr : Fin n}
    {edge : r3CornerCube (r3Cube D hD c ht extEquiv R j isDp) t false true ⟶
      r3CornerCube (r3Cube D hD c ht extEquiv R j isDp) a_t b_t c_t}
    (hsub : ∀ S, r3Sub D c extEquiv isDp a_t b_t c_t S =
      insert cr (r3Sub D c extEquiv isDp t false true S))
    (hnm : ∀ S, cr ∉ r3Sub D c extEquiv isDp t false true S)
    (hedge : ∀ S,
        (r3CornerObjIso D hD c ht extEquiv R j isDp t false true S).inv ≫ edge.app S ≫
          (r3CornerObjIso D hD c ht extEquiv R j isDp a_t b_t c_t S).hom =
      ((r3Code D c isDp).resolutionCube (r3Code_isPlanar D c ht.arcs hD isDp) R j).map
        (homOfLE (by rw [hsub S]; exact Finset.subset_insert _ _)))
    (hcard : t.toNat + 1 + 1 = a_t.toNat + b_t.toNat + c_t.toNat)
    (hlft : r3LoopFree isDp (r3CornerSm (r3Over D c) isDp a_t b_t c_t) = true)
    (hmatch : ∀ p, r3PortMatch isDp (r3CornerSm (r3Over D c) isDp t true true) p =
      r3PortMatch isDp (r3CornerSm (r3Over D c) isDp a_t b_t c_t) p) :
    (eqToHom (by rw [htiso]) ≫ r3LoopInclOneNat D hD c ht extEquiv R j isDp ≫
        eqToHom (by rw [htiso])) ≫ edge =
      (r3CornerNatIso D hD c ht extEquiv R j isDp isDp t true true a_t b_t c_t
        hcard
        (r3Corner_loopFree_nonB01 (r3Over D c) (r3Over_acyclic D c ht) isDp t true true (by simp))
        hlft hmatch).hom := by
  subst htiso
  simpa using r3InclOne_comp_edge_eq_cornerNat D hD c ht extEquiv R j hsub hnm hedge hcard hlft
    hmatch

private def r3CubeHomotopyIso_right (htiso : r3TIso (r3Over D c) = true) :
    let Q := HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)
    Q.obj (mappingCone (twoFaceDoubleConeMap
        ((r3Cube D hD c ht extEquiv R j false).cubeFaceMapAt (Fin.last (m + 2))))) ≅
      Q.obj (mappingCone (twoFaceDoubleConeMap
        ((r3Cube D hD c ht extEquiv R j true).cubeFaceMapAt (Fin.last (m + 2))))) := by
  intro Q
  have ho := r3Over_acyclic D c ht
  have hlf (isDp a b c_bit : Bool) (h : !(a == true && b == false && c_bit == true) = true) :
      r3LoopFree isDp (r3CornerSm (r3Over D c) isDp a b c_bit) = true :=
    r3Corner_loopFree_nonB01 _ ho isDp a b c_bit (by simpa [htiso] using h)
  have hmA00 : ∀ p, r3PortMatch false (r3CornerSm (r3Over D c) false false false false) p =
      r3PortMatch true (r3CornerSm (r3Over D c) true false false false) p := by
    simpa [htiso] using r3Corner_A00_match (r3Over D c) ho
  have hmA01 : ∀ p, r3PortMatch false (r3CornerSm (r3Over D c) false false false true) p =
      r3PortMatch true (r3CornerSm (r3Over D c) true false true false) p := by
    simpa [htiso] using r3Corner_A01_A10'_match (r3Over D c) ho
  have hmA10 : ∀ p, r3PortMatch false (r3CornerSm (r3Over D c) false false true false) p =
      r3PortMatch true (r3CornerSm (r3Over D c) true false false true) p := by
    simpa [htiso] using r3Corner_A10_A01'_match (r3Over D c) ho
  have hmA11 : ∀ p, r3PortMatch false (r3CornerSm (r3Over D c) false false true true) p =
      r3PortMatch true (r3CornerSm (r3Over D c) true false true true) p := by
    simpa [htiso] using r3Corner_A11_match (r3Over D c) ho
  have hmB10 : ∀ p, r3PortMatch false (r3CornerSm (r3Over D c) false true true false) p =
      r3PortMatch true (r3CornerSm (r3Over D c) true true true false) p := by
    simpa [htiso] using r3Corner_B10_match (r3Over D c) ho
  have hmB00_B01 (isDp : Bool) : ∀ p,
      r3PortMatch isDp (r3CornerSm (r3Over D c) isDp true false false) p =
      r3PortMatch isDp (r3CornerSm (r3Over D c) isDp true false true) p := by
    simpa [htiso] using r3Corner_B00_B01_match (r3Over D c) ho isDp
  have hmA01_B00 (isDp : Bool) : ∀ p,
      r3PortMatch isDp (r3CornerSm (r3Over D c) isDp false false true) p =
      r3PortMatch isDp (r3CornerSm (r3Over D c) isDp true false false) p := fun p ↦ by
    have h1 : r3PortMatch isDp (r3CornerSm (r3Over D c) isDp false false true) p =
        r3PortMatch isDp (r3CornerSm (r3Over D c) isDp true false true) p := by
      simpa [htiso] using r3Corner_A01_B01_match (r3Over D c) ho isDp p
    exact h1.trans (hmB00_B01 isDp p).symm
  let eB01 (isDp : Bool) :
      ((((r3Cube D hD c ht extEquiv R j isDp).cubeFaceOneAt (Fin.last (m + 2))).cubeFaceZeroAt
          (Fin.last (m + 1))).cubeFaceOneAt (Fin.last m)).cubeComplex ≅
        ((((r3Cube D hD c ht extEquiv R j isDp).cubeFaceOneAt (Fin.last (m + 2))).cubeFaceZeroAt
            (Fin.last (m + 1))).cubeFaceZeroAt (Fin.last m)).cubeComplex ⊞
          ((((r3Cube D hD c ht extEquiv R j isDp).cubeFaceOneAt (Fin.last (m + 2))).cubeFaceOneAt
              (Fin.last (m + 1))).cubeFaceOneAt (Fin.last m)).cubeComplex :=
    r3LoopBiprodIsoAt D hD c ht extEquiv R j true htiso isDp
  let e00 : ((((r3Cube D hD c ht extEquiv R j false).cubeFaceZeroAt
        (Fin.last (m + 2))).cubeFaceZeroAt (Fin.last (m + 1))).cubeFaceZeroAt
        (Fin.last m)).cubeComplex ≅
      ((((r3Cube D hD c ht extEquiv R j true).cubeFaceZeroAt (Fin.last (m + 2))).cubeFaceZeroAt
        (Fin.last (m + 1))).cubeFaceZeroAt (Fin.last m)).cubeComplex :=
    cubeComplexMapIso (r3CornerNatIso D hD c ht extEquiv R j false true
      false false false false false false rfl (hlf false false false false (by decide))
      (hlf true false false false (by decide)) hmA00)
  let e01 : ((((r3Cube D hD c ht extEquiv R j false).cubeFaceZeroAt
        (Fin.last (m + 2))).cubeFaceZeroAt (Fin.last (m + 1))).cubeFaceOneAt
        (Fin.last m)).cubeComplex ≅
      ((((r3Cube D hD c ht extEquiv R j true).cubeFaceZeroAt (Fin.last (m + 2))).cubeFaceOneAt
        (Fin.last (m + 1))).cubeFaceZeroAt (Fin.last m)).cubeComplex :=
    cubeComplexMapIso (r3CornerNatIso D hD c ht extEquiv R j false true
      false false true false true false (by decide) (hlf false false false true (by decide))
      (hlf true false true false (by decide)) hmA01)
  let e10 : ((((r3Cube D hD c ht extEquiv R j false).cubeFaceZeroAt
        (Fin.last (m + 2))).cubeFaceOneAt (Fin.last (m + 1))).cubeFaceZeroAt
        (Fin.last m)).cubeComplex ≅
      ((((r3Cube D hD c ht extEquiv R j true).cubeFaceZeroAt (Fin.last (m + 2))).cubeFaceZeroAt
        (Fin.last (m + 1))).cubeFaceOneAt (Fin.last m)).cubeComplex :=
    cubeComplexMapIso (r3CornerNatIso D hD c ht extEquiv R j false true
      false true false false false true (by decide) (hlf false false true false (by decide))
      (hlf true false false true (by decide)) hmA10)
  let e11 : ((((r3Cube D hD c ht extEquiv R j false).cubeFaceZeroAt
        (Fin.last (m + 2))).cubeFaceOneAt (Fin.last (m + 1))).cubeFaceOneAt
        (Fin.last m)).cubeComplex ≅
      ((((r3Cube D hD c ht extEquiv R j true).cubeFaceZeroAt (Fin.last (m + 2))).cubeFaceOneAt
        (Fin.last (m + 1))).cubeFaceOneAt (Fin.last m)).cubeComplex :=
    cubeComplexMapIso (r3CornerNatIso D hD c ht extEquiv R j false true
      false true true false true true rfl (hlf false false true true (by decide))
      (hlf true false true true (by decide)) hmA11)
  let eT : ((((r3Cube D hD c ht extEquiv R j false).cubeFaceOneAt (Fin.last (m + 2))).cubeFaceOneAt
        (Fin.last (m + 1))).cubeFaceZeroAt (Fin.last m)).cubeComplex ≅
      ((((r3Cube D hD c ht extEquiv R j true).cubeFaceOneAt (Fin.last (m + 2))).cubeFaceOneAt
        (Fin.last (m + 1))).cubeFaceZeroAt (Fin.last m)).cubeComplex :=
    cubeComplexMapIso (r3CornerNatIso D hD c ht extEquiv R j false true
      true true false true true false rfl (hlf false true true false (by decide))
      (hlf true true true false (by decide)) hmB10)
  have hfB_fst (isDp : Bool) :
      NatTrans.cubeComplexMap
          (((r3Cube D hD c ht extEquiv R j isDp).cubeFaceOneAt (Fin.last (m + 2))).cubeFaceZeroAt
            (Fin.last (m + 1)) |>.cubeFaceMapAt (Fin.last m)) ≫
        (eB01 isDp).hom ≫ biprod.fst = 𝟙 _ := by
    have h1 := r3LoopBiprodIsoAt_hom_fst D hD c ht extEquiv R j true htiso isDp
    have h2 := (r3Edge_comp_projEpsAt D hD c ht extEquiv R j htiso
        (r3Sub_flip_c D c extEquiv isDp true false)
        (notMem_r3Sub_flip_c D c extEquiv isDp true false)
        (faceMap_c_eq D hD c ht extEquiv R j isDp true false)
        rfl (hlf isDp true false false (by decide)) (fun _ ↦ rfl)).trans
      (r3CornerNatIso_refl D hD c ht extEquiv R j isDp true false false
        (hlf isDp true false false (by decide)))
    calc _ = NatTrans.cubeComplexMap _ ≫ NatTrans.cubeComplexMap _ := congrArg (_ ≫ ·) h1
      _ = NatTrans.cubeComplexMap _ := (NatTrans.cubeComplexMap_comp _ _).symm
      _ = NatTrans.cubeComplexMap (𝟙 _) := congrArg NatTrans.cubeComplexMap h2
      _ = 𝟙 _ := NatTrans.cubeComplexMap_id _
  have hhB_inr (isDp : Bool) :
      biprod.inr ≫ (eB01 isDp).inv ≫
        NatTrans.cubeComplexMap
          (cubeFaceOneAtMap
            (((r3Cube D hD c ht extEquiv R j isDp).cubeFaceOneAt
              (Fin.last (m + 2))).cubeFaceMapAt (Fin.last (m + 1))) (Fin.last m)) = 𝟙 _ := by
    have h1 := biprod_inr_r3LoopBiprodIsoAt_inv D hD c ht extEquiv R j true htiso isDp
    have h2 := (r3InclOneAt_comp_edge D hD c ht extEquiv R j htiso
        (r3Sub_flip_b D c extEquiv isDp true true)
        (notMem_r3Sub_flip_b D c extEquiv isDp true true)
        (faceMap_b_eq D hD c ht extEquiv R j isDp true true)
        rfl (hlf isDp true true true (by decide)) (fun _ ↦ rfl)).trans
      (r3CornerNatIso_refl D hD c ht extEquiv R j isDp true true true
        (hlf isDp true true true (by decide)))
    calc _ = (biprod.inr ≫ (eB01 isDp).inv) ≫ _ := (Category.assoc _ _ _).symm
      _ = NatTrans.cubeComplexMap _ ≫ NatTrans.cubeComplexMap _ := congrArg (· ≫ _) h1
      _ = NatTrans.cubeComplexMap _ := (NatTrans.cubeComplexMap_comp _ _).symm
      _ = NatTrans.cubeComplexMap (𝟙 _) := congrArg NatTrans.cubeComplexMap h2
      _ = 𝟙 _ := NatTrans.cubeComplexMap_id _
  have hφ01_fst (isDp : Bool) :
      NatTrans.cubeComplexMap
          (cubeFaceOneAtMap
            (cubeFaceZeroAtMap
              ((r3Cube D hD c ht extEquiv R j isDp).cubeFaceMapAt (Fin.last (m + 2)))
              (Fin.last (m + 1))) (Fin.last m)) ≫
        (eB01 isDp).hom ≫ biprod.fst =
      NatTrans.cubeComplexMap (r3CornerNatIso D hD c ht extEquiv R j isDp isDp
        false false true true false false (by decide)
        (hlf isDp false false true (by decide))
        (hlf isDp true false false (by decide)) (hmA01_B00 isDp)).hom := by
    have h1 := r3LoopBiprodIsoAt_hom_fst D hD c ht extEquiv R j true htiso isDp
    have h2 := r3Edge_comp_projEpsAt D hD c ht extEquiv R j htiso
      (r3Sub_flip_a D c extEquiv isDp false true)
      (notMem_r3Sub_flip_a D c extEquiv isDp false true)
      (faceMap_a_eq D hD c ht extEquiv R j isDp false true)
      (by decide) (hlf isDp false false true (by decide)) (hmA01_B00 isDp)
    calc _ = NatTrans.cubeComplexMap _ ≫ NatTrans.cubeComplexMap _ := congrArg (_ ≫ ·) h1
      _ = NatTrans.cubeComplexMap _ := (NatTrans.cubeComplexMap_comp _ _).symm
      _ = _ := congrArg NatTrans.cubeComplexMap h2
  have _ : IsIso ((NatTrans.cubeComplexMap
      ((((r3Cube D hD c ht extEquiv R j false).cubeFaceOneAt (Fin.last (m + 2))).cubeFaceZeroAt
        (Fin.last (m + 1))).cubeFaceMapAt (Fin.last m)) ≫ (eB01 false).hom) ≫ biprod.fst) :=
    isIso_of_eq_id ((Category.assoc _ _ _).trans (hfB_fst false))
  have _ : IsIso (biprod.inr ≫ (eB01 false).inv ≫ NatTrans.cubeComplexMap
      (cubeFaceOneAtMap (((r3Cube D hD c ht extEquiv R j false).cubeFaceOneAt
        (Fin.last (m + 2))).cubeFaceMapAt (Fin.last (m + 1))) (Fin.last m))) :=
    isIso_of_eq_id (hhB_inr false)
  have _ : IsIso ((NatTrans.cubeComplexMap
      ((((r3Cube D hD c ht extEquiv R j true).cubeFaceOneAt (Fin.last (m + 2))).cubeFaceZeroAt
        (Fin.last (m + 1))).cubeFaceMapAt (Fin.last m)) ≫ (eB01 true).hom) ≫ biprod.fst) :=
    isIso_of_eq_id ((Category.assoc _ _ _).trans (hfB_fst true))
  have _ : IsIso (biprod.inr ≫ (eB01 true).inv ≫ NatTrans.cubeComplexMap
      (cubeFaceOneAtMap (((r3Cube D hD c ht extEquiv R j true).cubeFaceOneAt
        (Fin.last (m + 2))).cubeFaceMapAt (Fin.last (m + 1))) (Fin.last m))) :=
    isIso_of_eq_id (hhB_inr true)
  let iso1 := Q.mapIso (transportCubeDoubleConeRight (r3Cube D hD c ht extEquiv R j false)
    (eB01 false))
  let iso3 := Q.mapIso (transportCubeDoubleConeRight (r3Cube D hD c ht extEquiv R j true)
    (eB01 true))
  refine iso1 ≪≫
    r3RightContractionIso (twoFaceCubeSquare_comm _) (by simp [twoFaceCubeSquare_comm])
      (by simp only [← Category.assoc, ← NatTrans.cubeComplexMap_comp,
        cubeFaceZeroAtMap_comp_cubeFaceMapAt])
      (by simp only [← NatTrans.cubeComplexMap_comp, cubeFaceZeroAtMap_comp_cubeFaceMapAt])
      (by simp only [← NatTrans.cubeComplexMap_comp, cubeFaceZeroAtMap_nat])
      (by simp only [Category.assoc, Iso.hom_inv_id_assoc, ← NatTrans.cubeComplexMap_comp,
        cubeFaceOneAtMap_nat])
      (twoFaceCubeSquare_comm _) (by simp [twoFaceCubeSquare_comm])
      (by simp only [← Category.assoc, ← NatTrans.cubeComplexMap_comp,
        cubeFaceZeroAtMap_comp_cubeFaceMapAt])
      (by simp only [← NatTrans.cubeComplexMap_comp, cubeFaceZeroAtMap_comp_cubeFaceMapAt])
      (by simp only [← NatTrans.cubeComplexMap_comp, cubeFaceZeroAtMap_nat])
      (by simp only [Category.assoc, Iso.hom_inv_id_assoc, ← NatTrans.cubeComplexMap_comp,
        cubeFaceOneAtMap_nat])
      e00 e01 e10 e11
      (by
        dsimp only [e00, e01, cubeComplexMapIso_hom]
        exact cubeComplexMap_square_eq
          (r3CornerNatIso_edge_comm D hD c ht extEquiv R j
            (r3Sub_flip_c D c extEquiv false false false)
            (notMem_r3Sub_flip_c D c extEquiv false false false)
            (faceMap_c_eq D hD c ht extEquiv R j false false false)
            (r3Sub_flip_b D c extEquiv true false false)
            (notMem_r3Sub_flip_b D c extEquiv true false false)
            (faceMap_b_eq D hD c ht extEquiv R j true false false)
            rfl (by decide) (hlf false false false false (by decide))
            (hlf true false false false (by decide)) (hlf false false false true (by decide))
            (hlf true false true false (by decide)) hmA00 hmA01))
      (by
        dsimp only [e00, e10, cubeComplexMapIso_hom]
        exact cubeComplexMap_square_eq
          (r3CornerNatIso_edge_comm D hD c ht extEquiv R j
            (r3Sub_flip_b D c extEquiv false false false)
            (notMem_r3Sub_flip_b D c extEquiv false false false)
            (faceMap_b_eq D hD c ht extEquiv R j false false false)
            (r3Sub_flip_c D c extEquiv true false false)
            (notMem_r3Sub_flip_c D c extEquiv true false false)
            (faceMap_c_eq D hD c ht extEquiv R j true false false)
            rfl (by decide) (hlf false false false false (by decide))
            (hlf true false false false (by decide)) (hlf false false true false (by decide))
            (hlf true false false true (by decide)) hmA00 hmA10))
      (by
        dsimp only [e01, e11, cubeComplexMapIso_hom]
        exact cubeComplexMap_square_eq
          (r3CornerNatIso_edge_comm D hD c ht extEquiv R j
            (r3Sub_flip_b D c extEquiv false false true)
            (notMem_r3Sub_flip_b D c extEquiv false false true)
            (faceMap_b_eq D hD c ht extEquiv R j false false true)
            (r3Sub_flip_c D c extEquiv true false true)
            (notMem_r3Sub_flip_c D c extEquiv true false true)
            (faceMap_c_eq D hD c ht extEquiv R j true false true)
            (by decide) rfl (hlf false false false true (by decide))
            (hlf true false true false (by decide)) (hlf false false true true (by decide))
            (hlf true false true true (by decide)) hmA01 hmA11))
      (by
        dsimp only [e10, e11, cubeComplexMapIso_hom]
        exact cubeComplexMap_square_eq
          (r3CornerNatIso_edge_comm D hD c ht extEquiv R j
            (r3Sub_flip_c D c extEquiv false false true)
            (notMem_r3Sub_flip_c D c extEquiv false false true)
            (faceMap_c_eq D hD c ht extEquiv R j false false true)
            (r3Sub_flip_b D c extEquiv true false true)
            (notMem_r3Sub_flip_b D c extEquiv true false true)
            (faceMap_b_eq D hD c ht extEquiv R j true false true)
            (by decide) rfl (hlf false false true false (by decide))
            (hlf true false false true (by decide)) (hlf false false true true (by decide))
            (hlf true false true true (by decide)) hmA10 hmA11))
      eT
      (by
        have hinv : inv ((NatTrans.cubeComplexMap
            ((((r3Cube D hD c ht extEquiv R j false).cubeFaceOneAt
              (Fin.last (m + 2))).cubeFaceZeroAt (Fin.last (m + 1))).cubeFaceMapAt (Fin.last m)) ≫
            (eB01 false).hom) ≫ biprod.fst) = 𝟙 _ :=
          inv_eq_id_of_eq_id ((Category.assoc _ _ _).trans (hfB_fst false))
        rw [hinv, Category.id_comp, Category.assoc, reassoc_of% (hφ01_fst false)]
        dsimp only [e01, eT, cubeComplexMapIso_hom]
        refine cubeComplexMap_comp3_left_eq ?_
        have hedge := r3CornerNatIso_edge_comm D hD c ht extEquiv R j
          (r3Sub_flip_b D c extEquiv false true false)
          (notMem_r3Sub_flip_b D c extEquiv false true false)
          (faceMap_b_eq D hD c ht extEquiv R j false true false)
          (r3Sub_flip_a D c extEquiv true true false)
          (notMem_r3Sub_flip_a D c extEquiv true true false)
          (faceMap_a_eq D hD c ht extEquiv R j true true false)
          (by decide) rfl (hlf false true false false (by decide))
          (hlf true false true false (by decide)) (hlf false true true false (by decide))
          (hlf true true true false (by decide))
          (fun p ↦ (hmA01_B00 false p).symm.trans (hmA01 p)) hmB10
        have htrans := r3CornerNatIso_trans D hD c ht extEquiv R j (by decide) (by decide)
          (hlf false false false true (by decide)) (hlf false true false false (by decide))
          (hlf true false true false (by decide)) (hmA01_B00 false)
          (fun p ↦ (hmA01_B00 false p).symm.trans (hmA01 p))
        exact (congrArg (_ ≫ ·) hedge).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) htrans)))
      (by
        have hinv : inv ((NatTrans.cubeComplexMap
            ((((r3Cube D hD c ht extEquiv R j true).cubeFaceOneAt
              (Fin.last (m + 2))).cubeFaceZeroAt (Fin.last (m + 1))).cubeFaceMapAt (Fin.last m)) ≫
            (eB01 true).hom) ≫ biprod.fst) = 𝟙 _ :=
          inv_eq_id_of_eq_id ((Category.assoc _ _ _).trans (hfB_fst true))
        rw [hinv, Category.id_comp, Category.assoc, reassoc_of% (hφ01_fst true)]
        dsimp only [e10, eT, cubeComplexMapIso_hom]
        refine cubeComplexMap_comp3_right_eq ?_
        have hedge := r3CornerNatIso_edge_comm D hD c ht extEquiv R j
          (r3Sub_flip_a D c extEquiv false true false)
          (notMem_r3Sub_flip_a D c extEquiv false true false)
          (faceMap_a_eq D hD c ht extEquiv R j false true false)
          (r3Sub_flip_b D c extEquiv true true false)
          (notMem_r3Sub_flip_b D c extEquiv true true false)
          (faceMap_b_eq D hD c ht extEquiv R j true true false)
          (by decide) rfl (hlf false false true false (by decide))
          (hlf true true false false (by decide)) (hlf false true true false (by decide))
          (hlf true true true false (by decide))
          (fun p ↦ (hmA10 p).trans (hmA01_B00 true p)) hmB10
        have htrans := r3CornerNatIso_trans D hD c ht extEquiv R j (by decide) (by decide)
          (hlf false false true false (by decide)) (hlf true false false true (by decide))
          (hlf true true false false (by decide)) hmA10 (hmA01_B00 true)
        exact hedge.trans ((congrArg (· ≫ _) htrans.symm).trans (Category.assoc _ _ _))) ≪≫
    iso3.symm

private def r3CubeHomotopyIso_left (htiso : r3TIso (r3Over D c) = false) :
    let Q := HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)
    Q.obj (mappingCone (twoFaceDoubleConeMap
        ((r3Cube D hD c ht extEquiv R j false).cubeFaceMapAt (Fin.last (m + 2))))) ≅
      Q.obj (mappingCone (twoFaceDoubleConeMap
        ((r3Cube D hD c ht extEquiv R j true).cubeFaceMapAt (Fin.last (m + 2))))) := by
  intro Q
  have ho := r3Over_acyclic D c ht
  have hlf (isDp a b c_bit : Bool) (h : !(a == false && b == false && c_bit == true) = true) :
      r3LoopFree isDp (r3CornerSm (r3Over D c) isDp a b c_bit) = true :=
    r3Corner_loopFree_nonB01 _ ho isDp a b c_bit (by simpa [htiso] using h)
  have hmA00 : ∀ p, r3PortMatch false (r3CornerSm (r3Over D c) false true false false) p =
      r3PortMatch true (r3CornerSm (r3Over D c) true true false false) p := by
    simpa [htiso] using r3Corner_A00_match (r3Over D c) ho
  have hmA01 : ∀ p, r3PortMatch false (r3CornerSm (r3Over D c) false true false true) p =
      r3PortMatch true (r3CornerSm (r3Over D c) true true true false) p := by
    simpa [htiso] using r3Corner_A01_A10'_match (r3Over D c) ho
  have hmA10 : ∀ p, r3PortMatch false (r3CornerSm (r3Over D c) false true true false) p =
      r3PortMatch true (r3CornerSm (r3Over D c) true true false true) p := by
    simpa [htiso] using r3Corner_A10_A01'_match (r3Over D c) ho
  have hmA11 : ∀ p, r3PortMatch false (r3CornerSm (r3Over D c) false true true true) p =
      r3PortMatch true (r3CornerSm (r3Over D c) true true true true) p := by
    simpa [htiso] using r3Corner_A11_match (r3Over D c) ho
  have hmB10 : ∀ p, r3PortMatch false (r3CornerSm (r3Over D c) false false true false) p =
      r3PortMatch true (r3CornerSm (r3Over D c) true false true false) p := by
    simpa [htiso] using r3Corner_B10_match (r3Over D c) ho
  have hmB11_B01 (isDp : Bool) : ∀ p,
      r3PortMatch isDp (r3CornerSm (r3Over D c) isDp false true true) p =
      r3PortMatch isDp (r3CornerSm (r3Over D c) isDp false false true) p := by
    simpa [htiso] using r3Corner_B11_B01_match (r3Over D c) ho isDp
  have hmB11_A01 (isDp : Bool) : ∀ p,
      r3PortMatch isDp (r3CornerSm (r3Over D c) isDp false true true) p =
      r3PortMatch isDp (r3CornerSm (r3Over D c) isDp true false true) p := fun p ↦ by
    have h1 : r3PortMatch isDp (r3CornerSm (r3Over D c) isDp true false true) p =
        r3PortMatch isDp (r3CornerSm (r3Over D c) isDp false false true) p := by
      simpa [htiso] using r3Corner_A01_B01_match (r3Over D c) ho isDp p
    exact (hmB11_B01 isDp p).trans h1.symm
  let eB01 (isDp : Bool) :
      ((((r3Cube D hD c ht extEquiv R j isDp).cubeFaceZeroAt (Fin.last (m + 2))).cubeFaceZeroAt
          (Fin.last (m + 1))).cubeFaceOneAt (Fin.last m)).cubeComplex ≅
        ((((r3Cube D hD c ht extEquiv R j isDp).cubeFaceZeroAt (Fin.last (m + 2))).cubeFaceZeroAt
            (Fin.last (m + 1))).cubeFaceZeroAt (Fin.last m)).cubeComplex ⊞
          ((((r3Cube D hD c ht extEquiv R j isDp).cubeFaceZeroAt (Fin.last (m + 2))).cubeFaceOneAt
              (Fin.last (m + 1))).cubeFaceOneAt (Fin.last m)).cubeComplex :=
    r3LoopBiprodIsoAt D hD c ht extEquiv R j false htiso isDp
  let e00 : ((((r3Cube D hD c ht extEquiv R j false).cubeFaceOneAt
        (Fin.last (m + 2))).cubeFaceZeroAt (Fin.last (m + 1))).cubeFaceZeroAt
        (Fin.last m)).cubeComplex ≅
      ((((r3Cube D hD c ht extEquiv R j true).cubeFaceOneAt (Fin.last (m + 2))).cubeFaceZeroAt
        (Fin.last (m + 1))).cubeFaceZeroAt (Fin.last m)).cubeComplex :=
    cubeComplexMapIso (r3CornerNatIso D hD c ht extEquiv R j false true
      true false false true false false rfl (hlf false true false false (by decide))
      (hlf true true false false (by decide)) hmA00)
  let e01 : ((((r3Cube D hD c ht extEquiv R j false).cubeFaceOneAt
        (Fin.last (m + 2))).cubeFaceZeroAt (Fin.last (m + 1))).cubeFaceOneAt
        (Fin.last m)).cubeComplex ≅
      ((((r3Cube D hD c ht extEquiv R j true).cubeFaceOneAt (Fin.last (m + 2))).cubeFaceOneAt
        (Fin.last (m + 1))).cubeFaceZeroAt (Fin.last m)).cubeComplex :=
    cubeComplexMapIso (r3CornerNatIso D hD c ht extEquiv R j false true
      true false true true true false (by decide) (hlf false true false true (by decide))
      (hlf true true true false (by decide)) hmA01)
  let e10 : ((((r3Cube D hD c ht extEquiv R j false).cubeFaceOneAt (Fin.last (m + 2))).cubeFaceOneAt
        (Fin.last (m + 1))).cubeFaceZeroAt (Fin.last m)).cubeComplex ≅
      ((((r3Cube D hD c ht extEquiv R j true).cubeFaceOneAt (Fin.last (m + 2))).cubeFaceZeroAt
        (Fin.last (m + 1))).cubeFaceOneAt (Fin.last m)).cubeComplex :=
    cubeComplexMapIso (r3CornerNatIso D hD c ht extEquiv R j false true
      true true false true false true (by decide) (hlf false true true false (by decide))
      (hlf true true false true (by decide)) hmA10)
  let e11 : ((((r3Cube D hD c ht extEquiv R j false).cubeFaceOneAt (Fin.last (m + 2))).cubeFaceOneAt
        (Fin.last (m + 1))).cubeFaceOneAt (Fin.last m)).cubeComplex ≅
      ((((r3Cube D hD c ht extEquiv R j true).cubeFaceOneAt (Fin.last (m + 2))).cubeFaceOneAt
        (Fin.last (m + 1))).cubeFaceOneAt (Fin.last m)).cubeComplex :=
    cubeComplexMapIso (r3CornerNatIso D hD c ht extEquiv R j false true
      true true true true true true rfl (hlf false true true true (by decide))
      (hlf true true true true (by decide)) hmA11)
  let eT : ((((r3Cube D hD c ht extEquiv R j false).cubeFaceZeroAt (Fin.last (m + 2))).cubeFaceOneAt
        (Fin.last (m + 1))).cubeFaceZeroAt (Fin.last m)).cubeComplex ≅
      ((((r3Cube D hD c ht extEquiv R j true).cubeFaceZeroAt (Fin.last (m + 2))).cubeFaceOneAt
        (Fin.last (m + 1))).cubeFaceZeroAt (Fin.last m)).cubeComplex :=
    cubeComplexMapIso (r3CornerNatIso D hD c ht extEquiv R j false true
      false true false false true false rfl (hlf false false true false (by decide))
      (hlf true false true false (by decide)) hmB10)
  have hfB_fst (isDp : Bool) :
      NatTrans.cubeComplexMap
          (((r3Cube D hD c ht extEquiv R j isDp).cubeFaceZeroAt (Fin.last (m + 2))).cubeFaceZeroAt
            (Fin.last (m + 1)) |>.cubeFaceMapAt (Fin.last m)) ≫
        (eB01 isDp).hom ≫ biprod.fst = 𝟙 _ := by
    have h1 := r3LoopBiprodIsoAt_hom_fst D hD c ht extEquiv R j false htiso isDp
    have h2 := (r3Edge_comp_projEpsAt D hD c ht extEquiv R j htiso
        (r3Sub_flip_c D c extEquiv isDp false false)
        (notMem_r3Sub_flip_c D c extEquiv isDp false false)
        (faceMap_c_eq D hD c ht extEquiv R j isDp false false)
        rfl (hlf isDp false false false (by decide)) (fun _ ↦ rfl)).trans
      (r3CornerNatIso_refl D hD c ht extEquiv R j isDp false false false
        (hlf isDp false false false (by decide)))
    calc _ = NatTrans.cubeComplexMap _ ≫ NatTrans.cubeComplexMap _ := congrArg (_ ≫ ·) h1
      _ = NatTrans.cubeComplexMap _ := (NatTrans.cubeComplexMap_comp _ _).symm
      _ = NatTrans.cubeComplexMap (𝟙 _) := congrArg NatTrans.cubeComplexMap h2
      _ = 𝟙 _ := NatTrans.cubeComplexMap_id _
  have hhB_inr (isDp : Bool) :
      biprod.inr ≫ (eB01 isDp).inv ≫
        NatTrans.cubeComplexMap
          (cubeFaceOneAtMap
            (((r3Cube D hD c ht extEquiv R j isDp).cubeFaceZeroAt
              (Fin.last (m + 2))).cubeFaceMapAt (Fin.last (m + 1))) (Fin.last m)) = 𝟙 _ := by
    have h1 := biprod_inr_r3LoopBiprodIsoAt_inv D hD c ht extEquiv R j false htiso isDp
    have h2 := (r3InclOneAt_comp_edge D hD c ht extEquiv R j htiso
        (r3Sub_flip_b D c extEquiv isDp false true)
        (notMem_r3Sub_flip_b D c extEquiv isDp false true)
        (faceMap_b_eq D hD c ht extEquiv R j isDp false true)
        rfl (hlf isDp false true true (by decide)) (fun _ ↦ rfl)).trans
      (r3CornerNatIso_refl D hD c ht extEquiv R j isDp false true true
        (hlf isDp false true true (by decide)))
    calc _ = (biprod.inr ≫ (eB01 isDp).inv) ≫ _ := (Category.assoc _ _ _).symm
      _ = NatTrans.cubeComplexMap _ ≫ NatTrans.cubeComplexMap _ := congrArg (· ≫ _) h1
      _ = NatTrans.cubeComplexMap _ := (NatTrans.cubeComplexMap_comp _ _).symm
      _ = NatTrans.cubeComplexMap (𝟙 _) := congrArg NatTrans.cubeComplexMap h2
      _ = 𝟙 _ := NatTrans.cubeComplexMap_id _
  have hinr_φ01 (isDp : Bool) :
      biprod.inr ≫ (eB01 isDp).inv ≫
        NatTrans.cubeComplexMap
          (cubeFaceOneAtMap
            (cubeFaceZeroAtMap
              ((r3Cube D hD c ht extEquiv R j isDp).cubeFaceMapAt (Fin.last (m + 2)))
              (Fin.last (m + 1))) (Fin.last m)) =
      NatTrans.cubeComplexMap (r3CornerNatIso D hD c ht extEquiv R j isDp isDp
        false true true true false true (by decide)
        (hlf isDp false true true (by decide))
        (hlf isDp true false true (by decide)) (hmB11_A01 isDp)).hom := by
    have h1 := biprod_inr_r3LoopBiprodIsoAt_inv D hD c ht extEquiv R j false htiso isDp
    have h2 := r3InclOneAt_comp_edge D hD c ht extEquiv R j htiso
      (r3Sub_flip_a D c extEquiv isDp false true)
      (notMem_r3Sub_flip_a D c extEquiv isDp false true)
      (faceMap_a_eq D hD c ht extEquiv R j isDp false true)
      (by decide) (hlf isDp true false true (by decide)) (hmB11_A01 isDp)
    calc _ = (biprod.inr ≫ (eB01 isDp).inv) ≫ _ := (Category.assoc _ _ _).symm
      _ = NatTrans.cubeComplexMap _ ≫ NatTrans.cubeComplexMap _ := congrArg (· ≫ _) h1
      _ = NatTrans.cubeComplexMap _ := (NatTrans.cubeComplexMap_comp _ _).symm
      _ = _ := congrArg NatTrans.cubeComplexMap h2
  have _ : IsIso ((NatTrans.cubeComplexMap
      ((((r3Cube D hD c ht extEquiv R j false).cubeFaceZeroAt (Fin.last (m + 2))).cubeFaceZeroAt
        (Fin.last (m + 1))).cubeFaceMapAt (Fin.last m)) ≫ (eB01 false).hom) ≫ biprod.fst) :=
    isIso_of_eq_id ((Category.assoc _ _ _).trans (hfB_fst false))
  have _ : IsIso (biprod.inr ≫ (eB01 false).inv ≫ NatTrans.cubeComplexMap
      (cubeFaceOneAtMap (((r3Cube D hD c ht extEquiv R j false).cubeFaceZeroAt
        (Fin.last (m + 2))).cubeFaceMapAt (Fin.last (m + 1))) (Fin.last m))) :=
    isIso_of_eq_id (hhB_inr false)
  have _ : IsIso ((NatTrans.cubeComplexMap
      ((((r3Cube D hD c ht extEquiv R j true).cubeFaceZeroAt (Fin.last (m + 2))).cubeFaceZeroAt
        (Fin.last (m + 1))).cubeFaceMapAt (Fin.last m)) ≫ (eB01 true).hom) ≫ biprod.fst) :=
    isIso_of_eq_id ((Category.assoc _ _ _).trans (hfB_fst true))
  have _ : IsIso (biprod.inr ≫ (eB01 true).inv ≫ NatTrans.cubeComplexMap
      (cubeFaceOneAtMap (((r3Cube D hD c ht extEquiv R j true).cubeFaceZeroAt
        (Fin.last (m + 2))).cubeFaceMapAt (Fin.last (m + 1))) (Fin.last m))) :=
    isIso_of_eq_id (hhB_inr true)
  let iso1 := Q.mapIso (transportCubeDoubleConeLeft (r3Cube D hD c ht extEquiv R j false)
    (eB01 false))
  let iso3 := Q.mapIso (transportCubeDoubleConeLeft (r3Cube D hD c ht extEquiv R j true)
    (eB01 true))
  refine iso1 ≪≫
    r3LeftContractionIso (twoFaceCubeSquare_comm _) (by simp [twoFaceCubeSquare_comm])
      (by simp only [Category.assoc, Iso.hom_inv_id_assoc, ← NatTrans.cubeComplexMap_comp,
        cubeFaceZeroAtMap_comp_cubeFaceMapAt])
      (by simp only [← NatTrans.cubeComplexMap_comp, cubeFaceZeroAtMap_comp_cubeFaceMapAt])
      (by simp only [← NatTrans.cubeComplexMap_comp, cubeFaceZeroAtMap_nat])
      (by simp only [Category.assoc, ← NatTrans.cubeComplexMap_comp, cubeFaceOneAtMap_nat])
      (twoFaceCubeSquare_comm _) (by simp [twoFaceCubeSquare_comm])
      (by simp only [Category.assoc, Iso.hom_inv_id_assoc, ← NatTrans.cubeComplexMap_comp,
        cubeFaceZeroAtMap_comp_cubeFaceMapAt])
      (by simp only [← NatTrans.cubeComplexMap_comp, cubeFaceZeroAtMap_comp_cubeFaceMapAt])
      (by simp only [← NatTrans.cubeComplexMap_comp, cubeFaceZeroAtMap_nat])
      (by simp only [Category.assoc, ← NatTrans.cubeComplexMap_comp, cubeFaceOneAtMap_nat])
      e00 e01 e10 e11
      (by
        dsimp only [e00, e01, cubeComplexMapIso_hom]
        exact cubeComplexMap_square_eq
          (r3CornerNatIso_edge_comm D hD c ht extEquiv R j
            (r3Sub_flip_c D c extEquiv false true false)
            (notMem_r3Sub_flip_c D c extEquiv false true false)
            (faceMap_c_eq D hD c ht extEquiv R j false true false)
            (r3Sub_flip_b D c extEquiv true true false)
            (notMem_r3Sub_flip_b D c extEquiv true true false)
            (faceMap_b_eq D hD c ht extEquiv R j true true false)
            rfl (by decide) (hlf false true false false (by decide))
            (hlf true true false false (by decide)) (hlf false true false true (by decide))
            (hlf true true true false (by decide)) hmA00 hmA01))
      (by
        dsimp only [e00, e10, cubeComplexMapIso_hom]
        exact cubeComplexMap_square_eq
          (r3CornerNatIso_edge_comm D hD c ht extEquiv R j
            (r3Sub_flip_b D c extEquiv false true false)
            (notMem_r3Sub_flip_b D c extEquiv false true false)
            (faceMap_b_eq D hD c ht extEquiv R j false true false)
            (r3Sub_flip_c D c extEquiv true true false)
            (notMem_r3Sub_flip_c D c extEquiv true true false)
            (faceMap_c_eq D hD c ht extEquiv R j true true false)
            rfl (by decide) (hlf false true false false (by decide))
            (hlf true true false false (by decide)) (hlf false true true false (by decide))
            (hlf true true false true (by decide)) hmA00 hmA10))
      (by
        dsimp only [e01, e11, cubeComplexMapIso_hom]
        exact cubeComplexMap_square_eq
          (r3CornerNatIso_edge_comm D hD c ht extEquiv R j
            (r3Sub_flip_b D c extEquiv false true true)
            (notMem_r3Sub_flip_b D c extEquiv false true true)
            (faceMap_b_eq D hD c ht extEquiv R j false true true)
            (r3Sub_flip_c D c extEquiv true true true)
            (notMem_r3Sub_flip_c D c extEquiv true true true)
            (faceMap_c_eq D hD c ht extEquiv R j true true true)
            (by decide) rfl (hlf false true false true (by decide))
            (hlf true true true false (by decide)) (hlf false true true true (by decide))
            (hlf true true true true (by decide)) hmA01 hmA11))
      (by
        dsimp only [e10, e11, cubeComplexMapIso_hom]
        exact cubeComplexMap_square_eq
          (r3CornerNatIso_edge_comm D hD c ht extEquiv R j
            (r3Sub_flip_c D c extEquiv false true true)
            (notMem_r3Sub_flip_c D c extEquiv false true true)
            (faceMap_c_eq D hD c ht extEquiv R j false true true)
            (r3Sub_flip_b D c extEquiv true true true)
            (notMem_r3Sub_flip_b D c extEquiv true true true)
            (faceMap_b_eq D hD c ht extEquiv R j true true true)
            (by decide) rfl (hlf false true true false (by decide))
            (hlf true true false true (by decide)) (hlf false true true true (by decide))
            (hlf true true true true (by decide)) hmA10 hmA11))
      eT
      (by
        have hinv : inv (biprod.inr ≫ (eB01 false).inv ≫ NatTrans.cubeComplexMap
            (cubeFaceOneAtMap (((r3Cube D hD c ht extEquiv R j false).cubeFaceZeroAt
              (Fin.last (m + 2))).cubeFaceMapAt (Fin.last (m + 1))) (Fin.last m))) = 𝟙 _ :=
          inv_eq_id_of_eq_id (hhB_inr false)
        rw [hinv, Category.id_comp, Category.assoc, reassoc_of% (hinr_φ01 false)]
        dsimp only [e01, eT, cubeComplexMapIso_hom]
        refine cubeComplexMap_comp3_left_eq ?_
        have hedge := r3CornerNatIso_edge_comm D hD c ht extEquiv R j
          (r3Sub_flip_c D c extEquiv false false true)
          (notMem_r3Sub_flip_c D c extEquiv false false true)
          (faceMap_c_eq D hD c ht extEquiv R j false false true)
          (r3Sub_flip_a D c extEquiv true true false)
          (notMem_r3Sub_flip_a D c extEquiv true true false)
          (faceMap_a_eq D hD c ht extEquiv R j true true false)
          rfl (by decide) (hlf false false true false (by decide))
          (hlf true false true false (by decide)) (hlf false false true true (by decide))
          (hlf true true true false (by decide)) hmB10
          (fun p ↦ (hmB11_A01 false p).trans (hmA01 p))
        have htrans := r3CornerNatIso_trans D hD c ht extEquiv R j (by decide) (by decide)
          (hlf false false true true (by decide)) (hlf false true false true (by decide))
          (hlf true true true false (by decide)) (hmB11_A01 false) hmA01
        exact (congrArg (_ ≫ ·) htrans).trans hedge)
      (by
        have hinv : inv (biprod.inr ≫ (eB01 true).inv ≫ NatTrans.cubeComplexMap
            (cubeFaceOneAtMap (((r3Cube D hD c ht extEquiv R j true).cubeFaceZeroAt
              (Fin.last (m + 2))).cubeFaceMapAt (Fin.last (m + 1))) (Fin.last m))) = 𝟙 _ :=
          inv_eq_id_of_eq_id (hhB_inr true)
        rw [hinv, Category.id_comp, hinr_φ01 true]
        dsimp only [e10, eT, cubeComplexMapIso_hom]
        refine cubeComplexMap_comp3_right_eq ?_
        have hedge := r3CornerNatIso_edge_comm D hD c ht extEquiv R j
          (r3Sub_flip_a D c extEquiv false true false)
          (notMem_r3Sub_flip_a D c extEquiv false true false)
          (faceMap_a_eq D hD c ht extEquiv R j false true false)
          (r3Sub_flip_c D c extEquiv true false true)
          (notMem_r3Sub_flip_c D c extEquiv true false true)
          (faceMap_c_eq D hD c ht extEquiv R j true false true)
          rfl (by decide) (hlf false false true false (by decide))
          (hlf true false true false (by decide)) (hlf false true true false (by decide))
          (hlf true false true true (by decide)) hmB10
          (fun p ↦ (hmA10 p).trans (hmB11_A01 true p).symm)
        have htrans := r3CornerNatIso_trans D hD c ht extEquiv R j (by decide) (by decide)
          (hlf false true true false (by decide)) (hlf true false true true (by decide))
          (hlf true true false true (by decide))
          (fun p ↦ (hmA10 p).trans (hmB11_A01 true p).symm) (hmB11_A01 true)
        exact (congrArg (_ ≫ ·) htrans.symm).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) hedge).trans (Category.assoc _ _ _)))) ≪≫
    iso3.symm

end HomotopyAssembly

/-! ### 3. Main Reidemeister III bracket invariance theorem -/

/-- **Reidemeister III invariance of the Khovanov bracket**: for any planar `PDCode n` with an
acyclic R3 triangle `c : Fin 3 ↪ Fin n`, the unnormalized Khovanov brackets of `D` and
`D.reidemeisterThree c` are isomorphic in `HomotopyCategory (ModuleCat R) (.up ℤ)` in every
quantum degree `j`. -/
def reidemeisterThreeBracketHomotopyIso {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    (c : Fin 3 ↪ Fin n) (ht : D.HasReidemeisterThreeTriangle c) (R : Type u) [CommRing R]
    (j : ℤ) :
    (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).obj
        (D.khovanovBracket hD R j) ≅
      (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).obj
        ((D.reidemeisterThree c).khovanovBracket
          ((isPlanar_reidemeisterThree_iff D c ht.arcs).mpr hD) R j) := by
  let Q := HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)
  let m : ℕ := n - 3
  have hcard : Fintype.card { i : Fin n // i ∉ Set.range c } = Fintype.card (Fin m) := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin,
      Set.card_range_of_injective c.injective, Fintype.card_fin]
  let extEquiv : { i : Fin n // i ∉ Set.range c } ≃ Fin m := Fintype.equivOfCardEq hcard
  have hcone :
      Q.obj (mappingCone (twoFaceDoubleConeMap
          ((r3Cube D hD c ht extEquiv R j false).cubeFaceMapAt (Fin.last (m + 2))))) ≅
        Q.obj (mappingCone (twoFaceDoubleConeMap
          ((r3Cube D hD c ht extEquiv R j true).cubeFaceMapAt (Fin.last (m + 2))))) := by
    cases htiso : r3TIso (r3Over D c)
    · exact r3CubeHomotopyIso_left D hD c ht extEquiv R j htiso
    · exact r3CubeHomotopyIso_right D hD c ht extEquiv R j htiso
  have hshift :
      Q.obj ((r3Cube D hD c ht extEquiv R j false).cubeComplex⟦(3 : ℤ)⟧) ≅
        Q.obj ((r3Cube D hD c ht extEquiv R j true).cubeComplex⟦(3 : ℤ)⟧) :=
    (Q.mapIso (threeFaceMappingConeIso (r3Cube D hD c ht extEquiv R j false))).symm ≪≫
      hcone ≪≫ Q.mapIso (threeFaceMappingConeIso (r3Cube D hD c ht extEquiv R j true))
  have hcube :
      Q.obj (r3Cube D hD c ht extEquiv R j false).cubeComplex ≅
        Q.obj (r3Cube D hD c ht extEquiv R j true).cubeComplex :=
    unshiftHomotopyIso 3 hshift
  have hf : (D.resolutionCube hD R j).cubeComplex =
      ((r3Code D c false).resolutionCube (r3Code_isPlanar D c ht.arcs hD false) R j).cubeComplex :=
    by simp only [r3Code_false]
  have ht' : ((D.reidemeisterThree c).resolutionCube
        ((isPlanar_reidemeisterThree_iff D c ht.arcs).mpr hD) R j).cubeComplex =
      ((r3Code D c true).resolutionCube (r3Code_isPlanar D c ht.arcs hD true) R j).cubeComplex :=
    by simp only [r3Code_true]
  exact Q.mapIso (eqToIso ((D.khovanovBracket_apply hD R j).trans hf)) ≪≫
    Q.mapIso (r3CubeComplexIso D hD c ht extEquiv R j false) ≪≫
    hcube ≪≫
    (Q.mapIso (r3CubeComplexIso D hD c ht extEquiv R j true)).symm ≪≫
    (Q.mapIso (eqToIso (((D.reidemeisterThree c).khovanovBracket_apply
      ((isPlanar_reidemeisterThree_iff D c ht.arcs).mpr hD) R j).trans ht'))).symm

end PaperLib.KhovanovReidemeister

end
