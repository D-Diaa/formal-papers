/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import PaperLib.KnotTheory.Khovanov.Reidemeister.MoveOne

/-!
# Two-Crossing Squares and 2×2 Clasp Contraction for Khovanov Homology

This module decomposes the unnormalized Khovanov bracket along two crossings `(c, d)` of a planar
PD-code as an iterated mapping cone of a strictly commutative square of cube complexes, proves
the face-level merge golden identity along the `01 → 11` edge, and establishes Bar-Natan's 2×2
clasp-square contraction via `squareContractionHomotopyEquiv`.

## Main definitions

* `PaperLib.KhovanovReidemeister.twoCrossingFaceSaddle`: the saddle natural transformation along
  `c` restricted to the `d`-face `t` of a planar diagram with `n + 2` crossings.
* `PaperLib.KhovanovReidemeister.twoCrossingMappingConeIso`: identification of the iterated
  mapping cone of the 2×2 cube square at `(c, d)` with `⟦D⟧ʲ⟦2⟧`.
* `PaperLib.KhovanovReidemeister.claspSquareHomotopyEquiv`: explicit homotopy equivalence
  `⟦D⟧ʲ⟦2⟧ ≃ ⟦D_target⟧ʲ⁻¹⟦1⟧` for any contractible 2×2 clasp square.
* `PaperLib.KhovanovReidemeister.bracketHomotopyIsoOfClaspSquare`,
  `PaperLib.KhovanovReidemeister.bracketHomotopyIsoOfClaspEq`: homotopy category isomorphisms
  `⟦D⟧ʲ⟦1⟧ ≅ ⟦D_target⟧ʲ⁻¹` for contractible 2×2 clasp squares.

## Main results

* `PaperLib.KhovanovReidemeister.twoCrossingSquare_comm`: strict commutativity of the 2×2 cube
  square at `(c, d)`.
* `PaperLib.KhovanovReidemeister.inclOne_comp_conjugatedTwoCrossingFaceSaddle_eq_id`: cube-level
  merge golden identity along the `01 → 11` face edge of a 2×2 square.

## References

* M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. **101** (2000),
  no. 3, 359–426, §5.3.
* D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*, Algebr. Geom. Topol.
  **2** (2002), 337–370, §3.5.2.
* D. Bar-Natan, *Fast Khovanov homology computations*, J. Knot Theory Ramifications **16** (2007),
  no. 3, 243–255, Lemma 4.2.
-/

public section

noncomputable section

open CategoryTheory Limits Finset PiTensorProduct DualNumber CochainComplex Equiv Equiv.Perm
open TauCeti TauCeti.Khovanov TauCeti.PDCode

namespace PaperLib.KhovanovReidemeister

universe u

section TwoCrossingSquare

/-- The saddle map along crossing `c` restricted to the `d`-face `t` of `D.resolveCrossing c true`
and `D.resolveCrossing c false`. -/
def twoCrossingFaceSaddle {n : ℕ} (D : PDCode (n + 2)) (c : Fin (n + 2)) (d : Fin (n + 1))
    (t : Bool) (hD : D.IsPlanar) (R : Type u) [CommRing R] (j j' : ℤ)
    (hj : j' + (bif t then 0 else 1) = j) :
    ((D.resolveCrossing c true).resolveCrossing d t).resolutionCube
        ((hD.resolveCrossing _ c true).resolveCrossing _ d t) R j' ⟶
      ((D.resolveCrossing c false).resolveCrossing d t).resolutionCube
        ((hD.resolveCrossing _ c false).resolveCrossing _ d t) R (j' - 1) :=
  ((D.resolveCrossing c true).resolveCrossingCubeIso d t (hD.resolveCrossing _ c true)
      ((hD.resolveCrossing _ c true).resolveCrossing _ d t) R hj).hom ≫
    Functor.whiskerLeft (monotone_resolveCrossingVertex d t).functor
      (D.resolveCrossingSaddle c hD R j) ≫
    ((D.resolveCrossing c false).resolveCrossingCubeIso d t (hD.resolveCrossing _ c false)
      ((hD.resolveCrossing _ c false).resolveCrossing _ d t) R (j := j - 1) (j' := j' - 1)
      (by omega)).inv

/-- Strict commutativity of the 2×2 square of cube natural transformations obtained by resolving
crossing `c` and then crossing `d`. -/
theorem twoCrossingSquare_comm {n : ℕ} (D : PDCode (n + 2)) (c : Fin (n + 2)) (d : Fin (n + 1))
    (hD : D.IsPlanar) (R : Type u) [CommRing R] (j : ℤ) :
    (D.resolveCrossing c true).resolveCrossingSaddle d (hD.resolveCrossing _ c true) R j ≫
      twoCrossingFaceSaddle D c d false hD R j (j - 1) (by simp) =
    twoCrossingFaceSaddle D c d true hD R j j (by simp) ≫
      (D.resolveCrossing c false).resolveCrossingSaddle d
        (hD.resolveCrossing _ c false) R (j - 1) := by
  ext S x
  have h1 := (D.resolveCrossing c true).resolveCrossingSaddle_app d (hD.resolveCrossing _ c true)
    R j S
  have h2 := (D.resolveCrossing c false).resolveCrossingSaddle_app d (hD.resolveCrossing _ c false)
    R (j - 1) S
  have hnat := (D.resolveCrossingSaddle c hD R j).naturality
    (homOfLE (resolveCrossingVertex_true_subset_false d S))
  have hS :
      ((D.resolveCrossing c true).resolveCrossingSaddle d (hD.resolveCrossing _ c true) R j ≫
          twoCrossingFaceSaddle D c d false hD R j (j - 1) (by simp)).app S =
        (twoCrossingFaceSaddle D c d true hD R j j (by simp) ≫
          (D.resolveCrossing c false).resolveCrossingSaddle d
            (hD.resolveCrossing _ c false) R (j - 1)).app S := by
    simp only [twoCrossingFaceSaddle, NatTrans.comp_app, Functor.whiskerLeft_app,
      Monotone.functor_obj, h1, h2, Category.assoc, Iso.inv_hom_id_app_assoc]
    rw [← Category.assoc ((D.resolveCrossing c true).resolutionCube _ R j |>.map _), hnat,
      Category.assoc]
  exact congrArg (fun φ ↦ φ x) hS

/-- The 2×2 square of cube complexes induced by `twoCrossingSquare_comm` commutes strictly. -/
theorem twoCrossingComplexSquare_comm {n : ℕ} (D : PDCode (n + 2)) (c : Fin (n + 2))
    (d : Fin (n + 1)) (hD : D.IsPlanar) (R : Type u) [CommRing R] (j : ℤ) :
    NatTrans.cubeComplexMap
        ((D.resolveCrossing c true).resolveCrossingSaddle d (hD.resolveCrossing _ c true) R j) ≫
      NatTrans.cubeComplexMap (twoCrossingFaceSaddle D c d false hD R j (j - 1) (by simp)) =
    NatTrans.cubeComplexMap (twoCrossingFaceSaddle D c d true hD R j j (by simp)) ≫
      NatTrans.cubeComplexMap
        ((D.resolveCrossing c false).resolveCrossingSaddle d
          (hD.resolveCrossing _ c false) R (j - 1)) := by
  rw [← NatTrans.cubeComplexMap_comp, ← NatTrans.cubeComplexMap_comp,
    twoCrossingSquare_comm]

/-- Compatibility of the mapping cone map `Φ = mappingCone.map f k g h _` with the `d`-face
mapping cone identifications on `D_A` and `D_B`. -/
theorem twoCrossingMappingCone_comm {n : ℕ} (D : PDCode (n + 2)) (c : Fin (n + 2))
    (d : Fin (n + 1)) (hD : D.IsPlanar) (R : Type u) [CommRing R] (j : ℤ) :
    mappingCone.map
        (NatTrans.cubeComplexMap
          ((D.resolveCrossing c true).resolveCrossingSaddle d (hD.resolveCrossing _ c true) R j))
        (NatTrans.cubeComplexMap
          ((D.resolveCrossing c false).resolveCrossingSaddle d
            (hD.resolveCrossing _ c false) R (j - 1)))
        (NatTrans.cubeComplexMap (twoCrossingFaceSaddle D c d true hD R j j (by simp)))
        (NatTrans.cubeComplexMap (twoCrossingFaceSaddle D c d false hD R j (j - 1) (by simp)))
        (twoCrossingComplexSquare_comm D c d hD R j) ≫
      ((D.resolveCrossing c false).khovanovBracketMappingConeIso d
        (hD.resolveCrossing _ c false) R (j - 1)).hom =
    ((D.resolveCrossing c true).khovanovBracketMappingConeIso d
        (hD.resolveCrossing _ c true) R j).hom ≫
      ((CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (1 : ℤ)).map
        (eqToHom ((D.resolveCrossing c true).khovanovBracket_apply _ R j) ≫
          NatTrans.cubeComplexMap (D.resolveCrossingSaddle c hD R j) ≫
          eqToHom ((D.resolveCrossing c false).khovanovBracket_apply _ R (j - 1)).symm)) := by
  have hA := hD.resolveCrossing _ c true
  have hB := hD.resolveCrossing _ c false
  apply HomologicalComplex.hom_ext
  intro p
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    mappingCone.ext_from_iff _ (p + 1) p rfl]
  have hshift :
      eqToHom (by rw [khovanovBracket_apply]) ≫
        (eqToHom ((D.resolveCrossing c true).khovanovBracket_apply hA R j)).f (p + 1) ≫
        (NatTrans.cubeComplexMap (D.resolveCrossingSaddle c hD R j)).f (p + 1) ≫
        (eqToHom ((D.resolveCrossing c false).khovanovBracket_apply hB R (j - 1)).symm).f
          (p + 1) =
      (NatTrans.cubeComplexMap (D.resolveCrossingSaddle c hD R j)).f (p + 1) ≫
        eqToHom (by rw [khovanovBracket_apply]) := by
    have h1 :
        eqToHom (by rw [khovanovBracket_apply]) ≫
          (eqToHom ((D.resolveCrossing c true).khovanovBracket_apply hA R j)).f (p + 1) =
        𝟙 (((D.resolveCrossing c true).resolutionCube hA R j).cubeComplex.X (p + 1)) := by
      simp [HomologicalComplex.eqToHom_f]
    have h2 :
        (eqToHom ((D.resolveCrossing c false).khovanovBracket_apply hB R (j - 1)).symm).f
          (p + 1) =
        eqToHom (by rw [khovanovBracket_apply]) := by
      simp [HomologicalComplex.eqToHom_f]
    rw [← Category.assoc, h1, Category.id_comp, h2]
  constructor
  · apply Functor.cubeComplex_hom_ext
    intro S
    rw [mappingCone.inl_v_map_f_assoc,
      NatTrans.ι_cubeComplexMap_f_assoc,
      (D.resolveCrossing c false).inl_v_khovanovBracketMappingConeIso_hom_f d hB R (j - 1) p S,
      (D.resolveCrossing c true).inl_v_khovanovBracketMappingConeIso_hom_f_assoc d hA R j p S]
    simp only [twoCrossingFaceSaddle, NatTrans.comp_app, Functor.whiskerLeft_app,
      Monotone.functor_obj, Category.assoc, Iso.inv_hom_id_app_assoc,
      CochainComplex.shiftFunctor_map_f', HomologicalComplex.comp_f]
    congr 1
    rw [hshift, NatTrans.ι_cubeComplexMap_f_assoc]
  · apply Functor.cubeComplex_hom_ext
    intro S
    rw [mappingCone.inr_f_map_f_assoc,
      NatTrans.ι_cubeComplexMap_f_assoc,
      (D.resolveCrossing c false).inr_f_khovanovBracketMappingConeIso_hom_f d hB R (j - 1) p S,
      (D.resolveCrossing c true).inr_f_khovanovBracketMappingConeIso_hom_f_assoc d hA R j p S]
    simp only [twoCrossingFaceSaddle, NatTrans.comp_app, Functor.whiskerLeft_app,
      Monotone.functor_obj, Preadditive.comp_neg, Preadditive.neg_comp, Linear.comp_smul,
      Linear.smul_comp, Category.assoc, Iso.inv_hom_id_app_assoc,
      CochainComplex.shiftFunctor_map_f', HomologicalComplex.comp_f]
    congr 3
    rw [hshift, NatTrans.ι_cubeComplexMap_f_assoc]

/-- **Iterated mapping cone isomorphism** for resolving two crossings `c` and `d` of a planar
diagram `D`: the double mapping cone of the 2×2 cube square is isomorphic to `⟦D⟧ʲ⟦2⟧`. -/
def twoCrossingMappingConeIso {n : ℕ} (D : PDCode (n + 2)) (c : Fin (n + 2)) (d : Fin (n + 1))
    (hD : D.IsPlanar) (R : Type u) [CommRing R] (j : ℤ) :
    mappingCone
      (mappingCone.map
        (NatTrans.cubeComplexMap
          ((D.resolveCrossing c true).resolveCrossingSaddle d (hD.resolveCrossing _ c true) R j))
        (NatTrans.cubeComplexMap
          ((D.resolveCrossing c false).resolveCrossingSaddle d
            (hD.resolveCrossing _ c false) R (j - 1)))
        (NatTrans.cubeComplexMap (twoCrossingFaceSaddle D c d true hD R j j (by simp)))
        (NatTrans.cubeComplexMap (twoCrossingFaceSaddle D c d false hD R j (j - 1) (by simp)))
        (twoCrossingComplexSquare_comm D c d hD R j)) ≅
      (D.khovanovBracket hD R j)⟦(2 : ℤ)⟧ :=
  let hA := hD.resolveCrossing _ c true
  let hB := hD.resolveCrossing _ c false
  let eA := (D.resolveCrossing c true).khovanovBracketMappingConeIso d hA R j
  let eB := (D.resolveCrossing c false).khovanovBracketMappingConeIso d hB R (j - 1)
  let eShiftA := (CategoryTheory.shiftFunctor _ (1 : ℤ)).mapIso
    (eqToIso ((D.resolveCrossing c true).khovanovBracket_apply hA R j))
  let eShiftB := (CategoryTheory.shiftFunctor _ (1 : ℤ)).mapIso
    (eqToIso ((D.resolveCrossing c false).khovanovBracket_apply hB R (j - 1)))
  mappingCone.mapIso (eA ≪≫ eShiftA) (eB ≪≫ eShiftB) (by
    simp only [Iso.trans_hom, Category.assoc, eShiftA, eShiftB]
    rw [← Category.assoc _ eB.hom, twoCrossingMappingCone_comm D c d hD R j, Category.assoc]
    congr 1
    simp [← Functor.map_comp]) ≪≫
    (mappingCone.shiftIso (NatTrans.cubeComplexMap (D.resolveCrossingSaddle c hD R j)) 1).symm ≪≫
    (CategoryTheory.shiftFunctor _ (1 : ℤ)).mapIso (D.khovanovBracketMappingConeIso c hD R j) ≪≫
    (shiftFunctorAdd (CochainComplex (ModuleCat.{u} R) ℤ) (1 : ℤ) (1 : ℤ)).symm.app
      (D.khovanovBracket hD R j) ≪≫
    eqToIso (congrArg (fun k : ℤ ↦ (D.khovanovBracket hD R j)⟦k⟧) (by norm_num))

private theorem reindex_trans_apply' {α β γ : Type*} {R : Type u} [CommRing R]
    (e₁ : α ≃ β) (e₂ : β ≃ γ) (x : CircleTensor R α) :
    reindex R (fun _ ↦ R[ε]) (e₁.trans e₂) x =
      reindex R (fun _ ↦ R[ε]) e₂ (reindex R (fun _ ↦ R[ε]) e₁ x) := by
  rw [← PiTensorProduct.reindex_trans, LinearEquiv.trans_apply]

/-- Circle equivalence identifying circles of `D_01` or `D_11` with circles of `D` at the
corresponding double-resolved vertex. -/
def twoCrossingCubeCircleEquiv {n : ℕ} (D : PDCode (n + 2)) (c : Fin (n + 2)) (d : Fin (n + 1))
    (tc td : Bool) (S : Finset (Fin n)) :
    ((D.resolveCrossing c tc).resolveCrossing d td).ResolvedCircle (cubeState S) ≃
      D.ResolvedCircle (cubeState (resolveCrossingVertex c tc (resolveCrossingVertex d td S))) :=
  ((D.resolveCrossing c tc).resolveCrossingCubeCircleEquiv d td S).trans
    (D.resolveCrossingCubeCircleEquiv c tc (resolveCrossingVertex d td S))

@[simp]
theorem twoCrossingCubeCircleEquiv_apply {n : ℕ} (D : PDCode (n + 2)) (c : Fin (n + 2))
    (d : Fin (n + 1)) (tc td : Bool) (S : Finset (Fin n))
    (C : ((D.resolveCrossing c tc).resolveCrossing d td).ResolvedCircle (cubeState S)) :
    twoCrossingCubeCircleEquiv D c d tc td S C =
      D.resolveCrossingCubeCircleEquiv c tc (resolveCrossingVertex d td S)
        ((D.resolveCrossing c tc).resolveCrossingCubeCircleEquiv d td S C) := by
  simp [twoCrossingCubeCircleEquiv]

/-- Action of `twoCrossingFaceSaddle` on circle tensors: it acts as `D.resolutionEdgeMap` at
crossing `c`, over the vertex `resolveCrossingVertex d t S`. -/
theorem twoCrossingFaceSaddle_app_comp_resolutionCubeι {n : ℕ} (D : PDCode (n + 2))
    (c : Fin (n + 2)) (d : Fin (n + 1)) (t : Bool) (hD : D.IsPlanar) (R : Type u) [CommRing R]
    (j j' : ℤ) (hj : j' + (bif t then 0 else 1) = j) (S : Finset (Fin n))
    (hst : ∀ i, i ≠ c →
      cubeState (resolveCrossingVertex c true (resolveCrossingVertex d t S)) i =
        cubeState (resolveCrossingVertex c false (resolveCrossingVertex d t S)) i)
    (hc : cubeState (resolveCrossingVertex c true (resolveCrossingVertex d t S)) c ≠
      cubeState (resolveCrossingVertex c false (resolveCrossingVertex d t S)) c)
    (h : #(D.circlesAt (cubeState (resolveCrossingVertex c true (resolveCrossingVertex d t S))) c)
        = 2 ∨
      #(D.circlesAt (cubeState (resolveCrossingVertex c false (resolveCrossingVertex d t S))) c)
        = 2) :
    (twoCrossingFaceSaddle D c d t hD R j j' hj).app S ≫
        ((D.resolveCrossing c false).resolveCrossing d t).resolutionCubeι
          ((hD.resolveCrossing _ c false).resolveCrossing _ d t) R (j' - 1) S ≫
          ModuleCat.ofHom
            (reindex R (fun _ ↦ R[ε]) (twoCrossingCubeCircleEquiv D c d false t S)).toLinearMap =
      ((D.resolveCrossing c true).resolveCrossing d t).resolutionCubeι
        ((hD.resolveCrossing _ c true).resolveCrossing _ d t) R j' S ≫
        ModuleCat.ofHom
          (reindex R (fun _ ↦ R[ε]) (twoCrossingCubeCircleEquiv D c d true t S)).toLinearMap ≫
          ModuleCat.ofHom (D.resolutionEdgeMap hst hc h R) := by
  have hre_false :
      ModuleCat.ofHom
        (reindex R (fun _ ↦ R[ε]) (twoCrossingCubeCircleEquiv D c d false t S)).toLinearMap =
      ModuleCat.ofHom
        (reindex R (fun _ ↦ R[ε])
          ((D.resolveCrossing c false).resolveCrossingCubeCircleEquiv d t S)).toLinearMap ≫
        ModuleCat.ofHom
          (reindex R (fun _ ↦ R[ε])
            (D.resolveCrossingCubeCircleEquiv c false
              (resolveCrossingVertex d t S))).toLinearMap := by
    ext x
    simp [twoCrossingCubeCircleEquiv]
  have hre_true :
      ModuleCat.ofHom
        (reindex R (fun _ ↦ R[ε]) (twoCrossingCubeCircleEquiv D c d true t S)).toLinearMap =
      ModuleCat.ofHom
        (reindex R (fun _ ↦ R[ε])
          ((D.resolveCrossing c true).resolveCrossingCubeCircleEquiv d t S)).toLinearMap ≫
        ModuleCat.ofHom
          (reindex R (fun _ ↦ R[ε])
            (D.resolveCrossingCubeCircleEquiv c true
              (resolveCrossingVertex d t S))).toLinearMap := by
    ext x
    simp [twoCrossingCubeCircleEquiv]
  rw [hre_false, hre_true]
  simp only [twoCrossingFaceSaddle, NatTrans.comp_app, Functor.whiskerLeft_app,
    Monotone.functor_obj, Category.assoc]
  rw [← (D.resolveCrossing c false).resolveCrossingCubeIso_hom_app_comp_resolutionCubeι_assoc d t
      (hD.resolveCrossing _ c false) ((hD.resolveCrossing _ c false).resolveCrossing _ d t) R
      (j := j - 1) (j' := j' - 1) (by omega) S,
    Iso.inv_hom_id_app_assoc,
    D.resolveCrossingSaddle_app_comp_resolutionCubeι c hD R j (resolveCrossingVertex d t S)
      hst hc h,
    (D.resolveCrossing c true).resolveCrossingCubeIso_hom_app_comp_resolutionCubeι_assoc d t
      (hD.resolveCrossing _ c true) ((hD.resolveCrossing _ c true).resolveCrossing _ d t) R hj S]

/-- Automatic 2-circle count for the `01 → 11` merge edge of a 2×2 clasp square: if `D_01` is
equivalent to `E.adjoinCircle` and `D_11` is equivalent to `E`, then `c` meets 2 circles at
every vertex of `D_01`. -/
theorem card_circlesAt_eq_two_of_twoCrossingFaceSaddle {n : ℕ} {D : PDCode (n + 2)}
    (c : Fin (n + 2)) (d : Fin (n + 1)) {E : PDCode n}
    (e01 : E.adjoinCircle.ResolutionEquiv ((D.resolveCrossing c true).resolveCrossing d false))
    (he01 : e01.crossingEquiv = Equiv.refl _)
    (e11 : E.ResolutionEquiv ((D.resolveCrossing c false).resolveCrossing d false))
    (he11 : e11.crossingEquiv = Equiv.refl _)
    (hD : D.IsPlanar) (S : Finset (Fin n)) :
    #(D.circlesAt (cubeState (resolveCrossingVertex c true (resolveCrossingVertex d false S))) c) =
      2 := by
  let T := resolveCrossingVertex d false S
  have hst := cubeState_resolveCrossingVertex_eq_of_ne c true false T
  have hc := cubeState_resolveCrossingVertex_self_ne c true T
  have hcardA : Fintype.card (D.ResolvedCircle (cubeState (resolveCrossingVertex c true T))) =
      Fintype.card (E.ResolvedCircle (cubeState S)) + 1 := by
    let eqA := (adjoinCircleResolvedCircleEquiv E (cubeState S)).symm.trans <|
      (e01.smoothingEquiv (s := cubeState S) (t := cubeState S)
        (by intro i; simp [he01])).resolvedCircleCongr.trans
        (twoCrossingCubeCircleEquiv D c d true false S)
    rw [← Fintype.card_congr eqA, Fintype.card_sum, Fintype.card_unit]
  have hcardB : Fintype.card (D.ResolvedCircle (cubeState (resolveCrossingVertex c false T))) =
      Fintype.card (E.ResolvedCircle (cubeState S)) := by
    let eqB := (e11.smoothingEquiv (s := cubeState S) (t := cubeState S)
      (by intro i; simp [he11])).resolvedCircleCongr.trans
      (twoCrossingCubeCircleEquiv D c d false false S)
    exact (Fintype.card_congr eqB).symm
  rcases D.card_resolvedCircle_of_saddle hst hc
      (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc) with ⟨h2, _⟩ | ⟨_, hbad⟩
  · exact h2
  · omega

/-- **Face-level Merge Golden Identity**: if `D_01 ≃ E.adjoinCircle`, `D_11 ≃ E`, and the `c`-saddle
merge on the `d = false` slice fixes every circle of `E`, then including `E` via the `1`-summand
followed by the conjugated `twoCrossingFaceSaddle` is the identity natural transformation. -/
theorem inclOne_comp_conjugatedTwoCrossingFaceSaddle_eq_id {n : ℕ} {D : PDCode (n + 2)}
    (c : Fin (n + 2)) (d : Fin (n + 1)) {E : PDCode n}
    (e01 : E.adjoinCircle.ResolutionEquiv ((D.resolveCrossing c true).resolveCrossing d false))
    (he01 : e01.crossingEquiv = Equiv.refl _)
    (e11 : E.ResolutionEquiv ((D.resolveCrossing c false).resolveCrossing d false))
    (he11 : e11.crossingEquiv = Equiv.refl _)
    (hD : D.IsPlanar) (hE : E.IsPlanar) (R : Type u) [CommRing R] (j : ℤ)
    (hfix : ∀ (S : Finset (Fin n)) (C : E.ResolvedCircle (cubeState S))
      (ht : #(D.circlesAt
        (cubeState (resolveCrossingVertex c false (resolveCrossingVertex d false S))) c) = 1),
      D.saddleResolvedCircleMap
        (cubeState_resolveCrossingVertex_eq_of_ne c true false (resolveCrossingVertex d false S)) ht
        (twoCrossingCubeCircleEquiv D c d true false S
          ((e01.smoothingEquiv (s := cubeState S) (t := cubeState S)
            (by intro i; simp [he01])).resolvedCircleCongr
            ((adjoinCircleResolvedCircleEquiv E (cubeState S)).symm (.inl C)))) =
        twoCrossingCubeCircleEquiv D c d false false S
          ((e11.smoothingEquiv (s := cubeState S) (t := cubeState S)
            (by intro i; simp [he11])).resolvedCircleCongr C)) :
    adjoinCircleInclOneNat E hE R (j - 1) ≫
      (resolutionEquivCubeNatIso e01 he01 ((isPlanar_adjoinCircle E).mpr hE)
        ((hD.resolveCrossing _ c true).resolveCrossing _ d false) R (j - 1)).hom ≫
      twoCrossingFaceSaddle D c d false hD R j (j - 1) (by simp) ≫
      (resolutionEquivCubeNatIso e11 he11 hE
        ((hD.resolveCrossing _ c false).resolveCrossing _ d false) R (j - 1 - 1)).inv =
    𝟙 (E.resolutionCube hE R (j - 1 - 1)) := by
  ext S x
  apply E.resolutionCubeι_injective hE R (j - 1 - 1) S
  let T := resolveCrossingVertex d false S
  have hst := cubeState_resolveCrossingVertex_eq_of_ne c true false T
  have hc := cubeState_resolveCrossingVertex_self_ne c true T
  have h2 := card_circlesAt_eq_two_of_twoCrossingFaceSaddle c d e01 he01 e11 he11 hD S
  have h1 : #(D.circlesAt (cubeState (resolveCrossingVertex c false T)) c) = 1 :=
    D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc h2
  let eqA : E.ResolvedCircle (cubeState S) ⊕ Unit ≃
      D.ResolvedCircle (cubeState (resolveCrossingVertex c true T)) :=
    (adjoinCircleResolvedCircleEquiv E (cubeState S)).symm.trans <|
      (e01.smoothingEquiv (s := cubeState S) (t := cubeState S)
        (by intro i; simp [he01])).resolvedCircleCongr.trans
        (twoCrossingCubeCircleEquiv D c d true false S)
  let eqB : E.ResolvedCircle (cubeState S) ≃
      D.ResolvedCircle (cubeState (resolveCrossingVertex c false T)) :=
    (e11.smoothingEquiv (s := cubeState S) (t := cubeState S)
      (by intro i; simp [he11])).resolvedCircleCongr.trans
      (twoCrossingCubeCircleEquiv D c d false false S)
  apply (reindex R (fun _ ↦ R[ε]) eqB).injective
  simp only [NatTrans.comp_app, NatTrans.id_app, ModuleCat.hom_comp, ModuleCat.hom_id,
    LinearMap.comp_apply, LinearMap.id_apply]
  rw [resolutionEquivCubeNatIso_inv_comp_ι e11 he11 hE
    ((hD.resolveCrossing _ c false).resolveCrossing _ d false) R (j - 1 - 1) S]
  have heqB_lhs :
      reindex R (fun _ ↦ R[ε]) eqB
        (reindex R (fun _ ↦ R[ε])
          (e11.smoothingEquiv (s := cubeState S) (t := cubeState S)
            (by intro i; simp [he11])).resolvedCircleCongr.symm
          (((D.resolveCrossing c false).resolveCrossing d false).resolutionCubeι
            ((hD.resolveCrossing _ c false).resolveCrossing _ d false) R (j - 1 - 1) S
            ((twoCrossingFaceSaddle D c d false hD R j (j - 1) (by simp)).app S
              ((resolutionEquivCubeNatIso e01 he01 ((isPlanar_adjoinCircle E).mpr hE)
                ((hD.resolveCrossing _ c true).resolveCrossing _ d false) R (j - 1)).hom.app S
                ((adjoinCircleInclOneNat E hE R (j - 1)).app S x))))) =
      reindex R (fun _ ↦ R[ε]) (twoCrossingCubeCircleEquiv D c d false false S)
        (((D.resolveCrossing c false).resolveCrossing d false).resolutionCubeι
          ((hD.resolveCrossing _ c false).resolveCrossing _ d false) R (j - 1 - 1) S
          ((twoCrossingFaceSaddle D c d false hD R j (j - 1) (by simp)).app S
            ((resolutionEquivCubeNatIso e01 he01 ((isPlanar_adjoinCircle E).mpr hE)
              ((hD.resolveCrossing _ c true).resolveCrossing _ d false) R (j - 1)).hom.app S
              ((adjoinCircleInclOneNat E hE R (j - 1)).app S x)))) := by
    simp only [eqB, reindex_trans_apply', ← reindex_symm, LinearEquiv.apply_symm_apply]
  rw [heqB_lhs]
  have hsad := congrArg (fun φ ↦ φ
    ((resolutionEquivCubeNatIso e01 he01 ((isPlanar_adjoinCircle E).mpr hE)
      ((hD.resolveCrossing _ c true).resolveCrossing _ d false) R (j - 1)).hom.app S
      ((adjoinCircleInclOneNat E hE R (j - 1)).app S x)))
    (twoCrossingFaceSaddle_app_comp_resolutionCubeι D c d false hD R j (j - 1) (by simp) S
      hst hc (Or.inl h2))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    LinearEquiv.coe_coe] at hsad
  rw [hsad, resolutionEquivCubeNatIso_hom_comp_ι, adjoinCircleInclOneNat_app_comp_resolutionCubeι]
  rw [D.resolutionEdgeMap_eq_resolutionMergeMap hst hc (Or.inl h2) R h2, resolutionMergeMap_def]
  have htrans :
      reindex R (fun _ ↦ R[ε]) (twoCrossingCubeCircleEquiv D c d true false S)
        (reindex R (fun _ ↦ R[ε])
          (e01.smoothingEquiv (s := cubeState S) (t := cubeState S)
            (by intro i; simp [he01])).resolvedCircleCongr
          (reindex R (fun _ ↦ R[ε]) (adjoinCircleResolvedCircleEquiv E (cubeState S)).symm
            (inclOneLinear R (E.ResolvedCircle (cubeState S))
              (E.resolutionCubeι hE R (j - 1 - 1) S x)))) =
      reindex R (fun _ ↦ R[ε]) eqA
        (inclOneLinear R (E.ResolvedCircle (cubeState S))
          (E.resolutionCubeι hE R (j - 1 - 1) S x)) := by
    simp only [eqA, reindex_trans_apply']
  rw [htrans]
  let f : E.ResolvedCircle (cubeState S) ⊕ Unit → E.ResolvedCircle (cubeState S) :=
    fun u ↦ eqB.symm (D.saddleResolvedCircleMap hst h1 (eqA u))
  have hcomm :
      eqB ∘ f = D.saddleResolvedCircleMap hst h1 ∘ eqA := by
    funext u; simp [f]
  have hmul := reindex_fiberwiseMul eqA eqB hcomm
    (inclOneLinear R (E.ResolvedCircle (cubeState S)) (E.resolutionCubeι hE R (j - 1 - 1) S x))
  rw [AlgHom.toLinearMap_apply, ← hmul]
  congr 1
  have hfi : ∀ C, f (.inl C) = C := by
    intro C
    simp only [f]
    exact eqB.symm_apply_eq.mpr (hfix S C h1)
  have hgold := LinearMap.congr_fun (fiberwiseMul_comp_inclOneLinear R f hfi)
    (E.resolutionCubeι hE R (j - 1 - 1) S x)
  simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply] using hgold

private theorem cubeComplexMap_eqToHom {ι : Type*} [LinearOrder ι] [Fintype ι]
    {R : Type u} [CommRing R] {F G : Finset ι ⥤ ModuleCat.{u} R} (h : F = G) :
    NatTrans.cubeComplexMap (eqToHom h) = (eqToIso (congrArg Functor.cubeComplex h)).hom := by
  subst h
  simp [NatTrans.cubeComplexMap_id]

private def cubeComplexMapIso {ι : Type*} [LinearOrder ι] [Fintype ι]
    {R : Type u} [CommRing R] {F G : Finset ι ⥤ ModuleCat.{u} R} (e : F ≅ G) :
    F.cubeComplex ≅ G.cubeComplex where
  hom := NatTrans.cubeComplexMap e.hom
  inv := NatTrans.cubeComplexMap e.inv
  hom_inv_id := by rw [← NatTrans.cubeComplexMap_comp, e.hom_inv_id, NatTrans.cubeComplexMap_id]
  inv_hom_id := by rw [← NatTrans.cubeComplexMap_comp, e.inv_hom_id, NatTrans.cubeComplexMap_id]

/-- **Explicit 2×2 clasp-square homotopy equivalence**: given a planar diagram `D` with crossings
`c` and `d` whose four resolutions form a clasp square `(E, E ⊔ ◯, D_target, E)` with the split
and merge golden identities on `E`, `⟦D⟧ʲ⟦2⟧` is homotopy equivalent to `⟦D_target⟧ʲ⁻¹⟦1⟧`. -/
def claspSquareHomotopyEquiv {n : ℕ} {D : PDCode (n + 2)} (c : Fin (n + 2)) (d : Fin (n + 1))
    {E D_target : PDCode n}
    (e00 : E.ResolutionEquiv ((D.resolveCrossing c true).resolveCrossing d true))
    (he00 : e00.crossingEquiv = Equiv.refl _)
    (e01 : E.adjoinCircle.ResolutionEquiv ((D.resolveCrossing c true).resolveCrossing d false))
    (he01 : e01.crossingEquiv = Equiv.refl _)
    (e10 : D_target.ResolutionEquiv ((D.resolveCrossing c false).resolveCrossing d true))
    (he10 : e10.crossingEquiv = Equiv.refl _)
    (e11 : E.ResolutionEquiv ((D.resolveCrossing c false).resolveCrossing d false))
    (he11 : e11.crossingEquiv = Equiv.refl _)
    (hD : D.IsPlanar) (hE : E.IsPlanar) (hDt : D_target.IsPlanar)
    (R : Type u) [CommRing R] (j : ℤ)
    (hfixSplit : ∀ (S : Finset (Fin n)) (C : E.ResolvedCircle (cubeState S))
      (ht : #((D.resolveCrossing c true).circlesAt
        (cubeState (resolveCrossingVertex d true S)) d) = 1),
      (D.resolveCrossing c true).saddleResolvedCircleMap
        (cubeState_resolveCrossingVertex_eq_of_ne d false true S) ht
        ((D.resolveCrossing c true).resolveCrossingCubeCircleEquiv d false S
          ((e01.smoothingEquiv (s := cubeState S) (t := cubeState S)
            (by intro i; simp [he01])).resolvedCircleCongr
            ((adjoinCircleResolvedCircleEquiv E (cubeState S)).symm (.inl C)))) =
        (D.resolveCrossing c true).resolveCrossingCubeCircleEquiv d true S
          ((e00.smoothingEquiv (s := cubeState S) (t := cubeState S)
            (by intro i; simp [he00])).resolvedCircleCongr C))
    (hfixMerge : ∀ (S : Finset (Fin n)) (C : E.ResolvedCircle (cubeState S))
      (ht : #(D.circlesAt
        (cubeState (resolveCrossingVertex c false (resolveCrossingVertex d false S))) c) = 1),
      D.saddleResolvedCircleMap
        (cubeState_resolveCrossingVertex_eq_of_ne c true false (resolveCrossingVertex d false S)) ht
        (twoCrossingCubeCircleEquiv D c d true false S
          ((e01.smoothingEquiv (s := cubeState S) (t := cubeState S)
            (by intro i; simp [he01])).resolvedCircleCongr
            ((adjoinCircleResolvedCircleEquiv E (cubeState S)).symm (.inl C)))) =
        twoCrossingCubeCircleEquiv D c d false false S
          ((e11.smoothingEquiv (s := cubeState S) (t := cubeState S)
            (by intro i; simp [he11])).resolvedCircleCongr C)) :
    HomotopyEquiv ((D.khovanovBracket hD R j)⟦(2 : ℤ)⟧)
      ((D_target.khovanovBracket hDt R (j - 1))⟦(1 : ℤ)⟧) := by
  let hA := hD.resolveCrossing _ c true
  let hB := hD.resolveCrossing _ c false
  let h00 := hA.resolveCrossing _ d true
  let h01 := hA.resolveCrossing _ d false
  let h10 := hB.resolveCrossing _ d true
  let h11 := hB.resolveCrossing _ d false
  let iso00 := cubeComplexMapIso (resolutionEquivCubeNatIso e00 he00 hE h00 R j)
  let iso01 := cubeComplexMapIso
    (resolutionEquivCubeNatIso e01 he01 ((isPlanar_adjoinCircle E).mpr hE) h01 R (j - 1))
  let iso10 := cubeComplexMapIso (resolutionEquivCubeNatIso e10 he10 hDt h10 R (j - 1))
  let iso11 := cubeComplexMapIso (resolutionEquivCubeNatIso e11 he11 hE h11 R (j - 1 - 1))
  let splitIso := adjoinCircleCubeComplexIso E hE R (j - 1)
  let f₀ := NatTrans.cubeComplexMap ((D.resolveCrossing c true).resolveCrossingSaddle d hA R j)
  let k₀ := NatTrans.cubeComplexMap
    ((D.resolveCrossing c false).resolveCrossingSaddle d hB R (j - 1))
  let g₀ := NatTrans.cubeComplexMap (twoCrossingFaceSaddle D c d true hD R j j (by simp))
  let h₀ := NatTrans.cubeComplexMap (twoCrossingFaceSaddle D c d false hD R j (j - 1) (by simp))
  let f' := iso00.hom ≫ f₀ ≫ iso01.inv ≫ splitIso.hom
  let h' := splitIso.inv ≫ iso01.hom ≫ h₀ ≫ iso11.inv
  let g' := iso00.hom ≫ g₀ ≫ iso10.inv
  let k' := iso10.hom ≫ k₀ ≫ iso11.inv
  have hsq' : f' ≫ h' = g' ≫ k' := by
    simp only [f', h', g', k', Category.assoc]
    rw [Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc,
      ← Category.assoc f₀ h₀, twoCrossingComplexSquare_comm D c d hD R j, Category.assoc]
  have hf_fst : f' ≫ biprod.fst =
      (eqToIso (congrArg Functor.cubeComplex
        (show E.resolutionCube hE R (j - 1 + 1) = E.resolutionCube hE R j by
          rw [sub_add_cancel]))).inv := by
    have hgold := conjugatedSaddle_comp_projEps_eq_id d e00 he00 e01 he01 hA hE R j hfixSplit
    have hmap := congrArg NatTrans.cubeComplexMap hgold
    simp only [NatTrans.cubeComplexMap_comp, NatTrans.cubeComplexMap_id] at hmap
    rw [cubeComplexMap_eqToHom] at hmap
    have hf' : (f' ≫ biprod.fst) ≫
        (eqToIso (congrArg Functor.cubeComplex
          (show E.resolutionCube hE R (j - 1 + 1) = E.resolutionCube hE R j by
            rw [sub_add_cancel]))).hom = 𝟙 _ := by
      dsimp only [f', iso00, iso01, splitIso, f₀, cubeComplexMapIso]
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
        ← Category.assoc (adjoinCircleCubeComplexIso E hE R (j - 1)).hom biprod.fst,
        adjoinCircleCubeComplexIso_hom_fst]
      simpa only [Category.assoc] using hmap
    rw [← Category.comp_id (f' ≫ biprod.fst),
      ← Iso.hom_inv_id (eqToIso (congrArg Functor.cubeComplex
        (show E.resolutionCube hE R (j - 1 + 1) = E.resolutionCube hE R j by
          rw [sub_add_cancel]))),
      ← Category.assoc, hf', Category.id_comp]
  have hh_inr : biprod.inr ≫ h' = 𝟙 _ := by
    have hgold := inclOne_comp_conjugatedTwoCrossingFaceSaddle_eq_id c d e01 he01 e11 he11
      hD hE R j hfixMerge
    have hmap := congrArg NatTrans.cubeComplexMap hgold
    simp only [NatTrans.cubeComplexMap_comp, NatTrans.cubeComplexMap_id] at hmap
    dsimp only [h', iso01, iso11, splitIso, h₀, cubeComplexMapIso]
    rw [← Category.assoc biprod.inr, biprod_inr_adjoinCircleCubeComplexIso_inv]
    simpa only [Category.assoc] using hmap
  have hisoF : IsIso (f' ≫ biprod.fst) := hf_fst ▸ inferInstance
  have hisoH : IsIso (biprod.inr ≫ h') := hh_inr ▸ inferInstance
  let coneIsoA : mappingCone f₀ ≅ mappingCone f' :=
    mappingCone.mapIso iso00.symm (iso01.symm ≪≫ splitIso) (by
      simp [f'])
  let coneIsoB : mappingCone k₀ ≅ mappingCone k' :=
    mappingCone.mapIso iso10.symm iso11.symm (by
      simp [k'])
  let doubleConeIso :
      mappingCone (mappingCone.map f₀ k₀ g₀ h₀ (twoCrossingComplexSquare_comm D c d hD R j)) ≅
      mappingCone (mappingCone.map f' k' g' h' hsq') :=
    mappingCone.mapIso coneIsoA coneIsoB (by
      apply HomologicalComplex.hom_ext
      intro p
      rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
        mappingCone.ext_from_iff _ (p + 1) p rfl]
      constructor
      · dsimp only [coneIsoA, coneIsoB, mappingCone.mapIso, Iso.symm, Iso.trans]
        rw [mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f,
          mappingCone.inl_v_map_f_assoc, mappingCone.inl_v_map_f]
        dsimp only [g']
        simp only [HomologicalComplex.comp_f, Category.assoc]
        rw [← HomologicalComplex.comp_f_assoc iso00.inv iso00.hom, iso00.inv_hom_id,
          HomologicalComplex.id_f, Category.id_comp]
      · dsimp only [coneIsoA, coneIsoB, mappingCone.mapIso, Iso.symm, Iso.trans]
        rw [mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f,
          mappingCone.inr_f_map_f_assoc, mappingCone.inr_f_map_f]
        dsimp only [h']
        simp only [HomologicalComplex.comp_f, Category.assoc]
        rw [← HomologicalComplex.comp_f_assoc splitIso.hom splitIso.inv, splitIso.hom_inv_id,
          HomologicalComplex.id_f, Category.id_comp,
          ← HomologicalComplex.comp_f_assoc iso01.inv iso01.hom, iso01.inv_hom_id,
          HomologicalComplex.id_f, Category.id_comp])
  let targetIso :
      ((D_target.resolutionCube hDt R (j - 1)).cubeComplex)⟦(1 : ℤ)⟧ ≅
      (D_target.khovanovBracket hDt R (j - 1))⟦(1 : ℤ)⟧ :=
    (CategoryTheory.shiftFunctor _ (1 : ℤ)).mapIso
      (eqToIso (D_target.khovanovBracket_apply hDt R (j - 1)).symm)
  exact (HomotopyEquiv.ofIso ((twoCrossingMappingConeIso D c d hD R j).symm ≪≫
      doubleConeIso)).trans <|
    (@squareContractionHomotopyEquiv _ _ _ _ _ _ _ _ _ f' g' h' k' hsq' hisoF hisoH).trans
      (HomotopyEquiv.ofIso targetIso)

/-- **2×2 Clasp-Square Contraction** in the homotopy category: `⟦D⟧ʲ⟦1⟧ ≅ ⟦D_target⟧ʲ⁻¹`. -/
def bracketHomotopyIsoOfClaspSquare {n : ℕ} {D : PDCode (n + 2)} (c : Fin (n + 2))
    (d : Fin (n + 1)) {E D_target : PDCode n}
    (e00 : E.ResolutionEquiv ((D.resolveCrossing c true).resolveCrossing d true))
    (he00 : e00.crossingEquiv = Equiv.refl _)
    (e01 : E.adjoinCircle.ResolutionEquiv ((D.resolveCrossing c true).resolveCrossing d false))
    (he01 : e01.crossingEquiv = Equiv.refl _)
    (e10 : D_target.ResolutionEquiv ((D.resolveCrossing c false).resolveCrossing d true))
    (he10 : e10.crossingEquiv = Equiv.refl _)
    (e11 : E.ResolutionEquiv ((D.resolveCrossing c false).resolveCrossing d false))
    (he11 : e11.crossingEquiv = Equiv.refl _)
    (hD : D.IsPlanar) (hE : E.IsPlanar) (hDt : D_target.IsPlanar)
    (R : Type u) [CommRing R] (j : ℤ)
    (hfixSplit : ∀ (S : Finset (Fin n)) (C : E.ResolvedCircle (cubeState S))
      (ht : #((D.resolveCrossing c true).circlesAt
        (cubeState (resolveCrossingVertex d true S)) d) = 1),
      (D.resolveCrossing c true).saddleResolvedCircleMap
        (cubeState_resolveCrossingVertex_eq_of_ne d false true S) ht
        ((D.resolveCrossing c true).resolveCrossingCubeCircleEquiv d false S
          ((e01.smoothingEquiv (s := cubeState S) (t := cubeState S)
            (by intro i; simp [he01])).resolvedCircleCongr
            ((adjoinCircleResolvedCircleEquiv E (cubeState S)).symm (.inl C)))) =
        (D.resolveCrossing c true).resolveCrossingCubeCircleEquiv d true S
          ((e00.smoothingEquiv (s := cubeState S) (t := cubeState S)
            (by intro i; simp [he00])).resolvedCircleCongr C))
    (hfixMerge : ∀ (S : Finset (Fin n)) (C : E.ResolvedCircle (cubeState S))
      (ht : #(D.circlesAt
        (cubeState (resolveCrossingVertex c false (resolveCrossingVertex d false S))) c) = 1),
      D.saddleResolvedCircleMap
        (cubeState_resolveCrossingVertex_eq_of_ne c true false (resolveCrossingVertex d false S)) ht
        (twoCrossingCubeCircleEquiv D c d true false S
          ((e01.smoothingEquiv (s := cubeState S) (t := cubeState S)
            (by intro i; simp [he01])).resolvedCircleCongr
            ((adjoinCircleResolvedCircleEquiv E (cubeState S)).symm (.inl C)))) =
        twoCrossingCubeCircleEquiv D c d false false S
          ((e11.smoothingEquiv (s := cubeState S) (t := cubeState S)
            (by intro i; simp [he11])).resolvedCircleCongr C)) :
    (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).obj
        ((D.khovanovBracket hD R j)⟦(1 : ℤ)⟧) ≅
      (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).obj
        (D_target.khovanovBracket hDt R (j - 1)) := by
  let Q := HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)
  have h2 :
      Q.obj (((D.khovanovBracket hD R j)⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧) ≅
      Q.obj ((D_target.khovanovBracket hDt R (j - 1))⟦(1 : ℤ)⟧) :=
    Q.mapIso ((shiftFunctorAdd (CochainComplex (ModuleCat.{u} R) ℤ) (1 : ℤ) (1 : ℤ)).symm.app
        (D.khovanovBracket hD R j) ≪≫
        eqToIso (congrArg (fun k : ℤ ↦ (D.khovanovBracket hD R j)⟦k⟧) (by norm_num))) ≪≫
      HomotopyCategory.isoOfHomotopyEquiv
        (claspSquareHomotopyEquiv c d e00 he00 e01 he01 e10 he10 e11 he11 hD hE hDt R j
          hfixSplit hfixMerge)
  exact unshiftHomotopyIso 1 h2

theorem resolvedCircleCongr_ofEq_inl_mk {n : ℕ} {D₁ D₂ : PDCode n} (h : D₁ = D₂)
    (s : Fin n → Bool) (x : Fin (4 * n)) :
    ((ResolutionEquiv.ofEq h).smoothingEquiv (s := s) (t := s)
      (by intro i; simp)).resolvedCircleCongr (.inl ⟦x⟧) = .inl ⟦x⟧ := by
  subst h
  simp

theorem resolvedCircleCongr_ofEq_inr {n : ℕ} {D₁ D₂ : PDCode n} (h : D₁ = D₂)
    (s : Fin n → Bool) (i : Fin D₁.crossinglessComponentCount) :
    ((ResolutionEquiv.ofEq h).smoothingEquiv (s := s) (t := s)
      (by intro i; simp)).resolvedCircleCongr (.inr i) =
    .inr (i.cast (congrArg PDCode.crossinglessComponentCount h)) := by
  subst h
  simp

/-- Automatic `bracketHomotopyIsoOfClaspSquare` when `D_01 = D_00.adjoinCircle`, `D_11 = D_00`,
and neither `c=true` nor `(c=true, d=true)` creates detached circles: both `hfixSplit` and
`hfixMerge` hold automatically on all old crossing circles and crossing-free circles. -/
def bracketHomotopyIsoOfClaspEq {n : ℕ} {D : PDCode (n + 2)} (c : Fin (n + 2))
    (d : Fin (n + 1)) {D_target : PDCode n}
    (h01 : (D.resolveCrossing c true).resolveCrossing d false =
      ((D.resolveCrossing c true).resolveCrossing d true).adjoinCircle)
    (h11 : (D.resolveCrossing c false).resolveCrossing d false =
      (D.resolveCrossing c true).resolveCrossing d true)
    (e10 : D_target.ResolutionEquiv ((D.resolveCrossing c false).resolveCrossing d true))
    (he10 : e10.crossingEquiv = Equiv.refl _)
    (hdA : D.detachedCircleCount c true = 0)
    (hd00 : (D.resolveCrossing c true).detachedCircleCount d true = 0)
    (hD : D.IsPlanar) (hDt : D_target.IsPlanar) (R : Type u) [CommRing R] (j : ℤ) :
    (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).obj
        ((D.khovanovBracket hD R j)⟦(1 : ℤ)⟧) ≅
      (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).obj
        (D_target.khovanovBracket hDt R (j - 1)) := by
  let E := (D.resolveCrossing c true).resolveCrossing d true
  have hE : E.IsPlanar := (hD.resolveCrossing _ c true).resolveCrossing _ d true
  refine bracketHomotopyIsoOfClaspSquare c d
    (ResolutionEquiv.refl E) (by simp)
    (ResolutionEquiv.ofEq h01.symm) (by simp)
    e10 he10
    (ResolutionEquiv.ofEq h11.symm) (by simp)
    hD hE hDt R j ?_ ?_
  · intro S C ht
    rcases C with q | i
    · refine Quotient.inductionOn q fun x ↦ ?_
      obtain ⟨⟨m, k⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
      rw [adjoinCircleResolvedCircleEquiv_symm_inl_inl_mk, resolvedCircleCongr_ofEq_inl_mk,
        resolveCrossingCubeCircleEquiv_inl_mk]
      simp only [ResolutionEquiv.refl_smoothingEquiv, SmoothingEquiv.resolvedCircleCongr_refl,
        Equiv.refl_apply]
      rw [resolveCrossingCubeCircleEquiv_inl_mk, saddleResolvedCircleMap_inl, saddleCircleMap_mk]
    · have hi0 : i.val < (D.resolveCrossing c true).crossinglessComponentCount := by
        have := i.isLt
        simpa [E, hd00] using this
      let i' : Fin (D.resolveCrossing c true).crossinglessComponentCount := ⟨i.val, hi0⟩
      have hcast01 :
          ((finCongr E.adjoinCircle_crossinglessComponentCount).symm i.castSucc).cast
              (congrArg PDCode.crossinglessComponentCount h01.symm) =
          (Fin.castAdd ((D.resolveCrossing c true).detachedCircleCount d false) i').cast
            ((D.resolveCrossing c true).resolveCrossing_crossinglessComponentCount d false).symm :=
        Fin.ext rfl
      have hcast00 :
          i = (Fin.castAdd ((D.resolveCrossing c true).detachedCircleCount d true) i').cast
            ((D.resolveCrossing c true).resolveCrossing_crossinglessComponentCount d true).symm :=
        Fin.ext rfl
      rw [adjoinCircleResolvedCircleEquiv_symm_inl_inr, resolvedCircleCongr_ofEq_inr, hcast01,
        resolveCrossingCubeCircleEquiv_inr_castAdd]
      simp only [ResolutionEquiv.refl_smoothingEquiv, SmoothingEquiv.resolvedCircleCongr_refl,
        Equiv.refl_apply]
      rw [hcast00, resolveCrossingCubeCircleEquiv_inr_castAdd]
      exact (D.resolveCrossing c true).saddleResolvedCircleMap_inr
        (cubeState_resolveCrossingVertex_eq_of_ne d false true S) ht i'
  · intro S C ht
    rcases C with q | i
    · refine Quotient.inductionOn q fun x ↦ ?_
      obtain ⟨⟨m, k⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
      rw [adjoinCircleResolvedCircleEquiv_symm_inl_inl_mk, resolvedCircleCongr_ofEq_inl_mk,
        resolvedCircleCongr_ofEq_inl_mk]
      simp only [twoCrossingCubeCircleEquiv, Equiv.trans_apply,
        resolveCrossingCubeCircleEquiv_inl_mk, crossing_resolveCrossing,
        saddleResolvedCircleMap_inl, saddleCircleMap_mk]
    · have hi0 : i.val < D.crossinglessComponentCount := by
        have := i.isLt
        simpa [E, hd00, hdA] using this
      let iD : Fin D.crossinglessComponentCount := ⟨i.val, hi0⟩
      have hcastA :
          ((finCongr E.adjoinCircle_crossinglessComponentCount).symm i.castSucc).cast
              (congrArg PDCode.crossinglessComponentCount h01.symm) =
          (Fin.castAdd ((D.resolveCrossing c true).detachedCircleCount d false)
            ((Fin.castAdd (D.detachedCircleCount c true) iD).cast
              (D.resolveCrossing_crossinglessComponentCount c true).symm)).cast
            ((D.resolveCrossing c true).resolveCrossing_crossinglessComponentCount d false).symm :=
        Fin.ext rfl
      have hcastB :
          i.cast (congrArg PDCode.crossinglessComponentCount h11.symm) =
          (Fin.castAdd ((D.resolveCrossing c false).detachedCircleCount d false)
            ((Fin.castAdd (D.detachedCircleCount c false) iD).cast
              (D.resolveCrossing_crossinglessComponentCount c false).symm)).cast
            ((D.resolveCrossing c false).resolveCrossing_crossinglessComponentCount d false).symm :=
        Fin.ext rfl
      rw [adjoinCircleResolvedCircleEquiv_symm_inl_inr, resolvedCircleCongr_ofEq_inr,
        resolvedCircleCongr_ofEq_inr, hcastA, hcastB]
      simp only [twoCrossingCubeCircleEquiv, Equiv.trans_apply,
        resolveCrossingCubeCircleEquiv_inr_castAdd]
      exact D.saddleResolvedCircleMap_inr
        (cubeState_resolveCrossingVertex_eq_of_ne c true false (resolveCrossingVertex d false S))
        ht iD

end TwoCrossingSquare

end PaperLib.KhovanovReidemeister
