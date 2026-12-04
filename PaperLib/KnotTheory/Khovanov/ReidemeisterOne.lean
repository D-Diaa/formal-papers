module

public import PaperLib.KnotTheory.Khovanov.DisjointCircle

import PaperLib.KnotTheory.Khovanov.OrientationTransport
import TauCeti.Algebra.Homology.HomotopyCategory.MappingCocone.Basic
import TauCeti.Algebra.Homology.HomotopyCofiber
import TauCeti.KnotTheory.Khovanov.Resolution.Skein
import TauCeti.KnotTheory.PDCode.Reidemeister.One.Planar
import TauCeti.KnotTheory.PDCode.Reidemeister.One.ResolveCrossing

/-!
# Invariance of Khovanov Homology Under First Reidemeister Moves

Explicit chain homotopy equivalences of normalized Khovanov cochain complexes and induced
isomorphisms on Khovanov cohomology and graded Euler characteristics over every commutative ring
under positive and negative first Reidemeister moves on diagram arcs and on isolated crossing-free
circles.

## Main declarations

* `OrientedPDCode.positiveCrossingCount_reidemeisterOne`, `negativeCrossingCount_reidemeisterOne`,
  `positiveCrossingCount_adjoinKink`, `negativeCrossingCount_adjoinKink`,
  `isPlanar_reidemeisterOne_iff`, `isPlanar_adjoinKink_iff`: crossing counts and planarity under
  first Reidemeister moves.
* `OrientedPDCode.khovanovComplexReidemeisterOneHomotopyEquiv`,
  `khovanovHomologyReidemeisterOneIso`, `khovanovHomologyReidemeisterOneEquiv`,
  `khovanovEulerChar_reidemeisterOne`: arc kink homotopy equivalence, cohomology isomorphisms, and
  graded Euler characteristic invariance.
* `OrientedPDCode.khovanovComplexAdjoinKinkHomotopyEquiv`, `khovanovHomologyAdjoinKinkIso`,
  `khovanovHomologyAdjoinKinkEquiv`, `khovanovHomologyAdjoinKinkBiprodIso`,
  `khovanovEulerChar_adjoinKink`: isolated kink homotopy equivalence, biproduct splitting, and
  graded Euler characteristic invariance.
* `nontrivial_khovanovHomology_adjoinKink_empty`, `nontrivial_khovanovHomology_arcKink`: integral
  non-vacuity witnesses.
-/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
open CochainComplex.HomComplex Finset PiTensorProduct DualNumber LaurentPolynomial

namespace TauCeti

universe u

/-! ### Section 1: Crossing Counts and Planarity Under First Reidemeister Moves -/

namespace OrientedPDCode
variable {n : ℕ}

/-- Positive crossing count under `D.reidemeisterOne h b`
(`\label{thm:khovanov-reidemeister-one-invariance}`). -/
@[simp] theorem positiveCrossingCount_reidemeisterOne (D : OrientedPDCode n) (h : Fin (4 * n))
    (b : Bool) :
    (D.reidemeisterOne h b).positiveCrossingCount = D.positiveCrossingCount + if b then 1 else 0 :=
  by simp only [positiveCrossingCount_def, card_filter, Fin.sum_univ_castSucc,
    crossingSign_reidemeisterOne_castSucc, crossingSign_reidemeisterOne_last]; cases b <;> simp

/-- Negative crossing count under `D.reidemeisterOne h b`
(`\label{thm:khovanov-reidemeister-one-invariance}`). -/
@[simp] theorem negativeCrossingCount_reidemeisterOne (D : OrientedPDCode n) (h : Fin (4 * n))
    (b : Bool) :
    (D.reidemeisterOne h b).negativeCrossingCount = D.negativeCrossingCount + if b then 0 else 1 :=
  by have := D.positiveCrossingCount_add_negativeCrossingCount
     have := (D.reidemeisterOne h b).positiveCrossingCount_add_negativeCrossingCount
     cases b <;> simp_all <;> omega

/-- Positive crossing count under `D.adjoinKink o b`
(`\label{thm:khovanov-reidemeister-one-invariance}`). -/
@[simp] theorem positiveCrossingCount_adjoinKink (D : OrientedPDCode n) (o b : Bool) :
    (D.adjoinKink o b).positiveCrossingCount = D.positiveCrossingCount + if b then 1 else 0 := by
  simp only [positiveCrossingCount_def, card_filter, Fin.sum_univ_castSucc,
    crossingSign_adjoinKink_castSucc, crossingSign_adjoinKink_last]; cases b <;> simp

/-- Negative crossing count under `D.adjoinKink o b`
(`\label{thm:khovanov-reidemeister-one-invariance}`). -/
@[simp] theorem negativeCrossingCount_adjoinKink (D : OrientedPDCode n) (o b : Bool) :
    (D.adjoinKink o b).negativeCrossingCount = D.negativeCrossingCount + if b then 0 else 1 := by
  have := D.positiveCrossingCount_add_negativeCrossingCount
  have := (D.adjoinKink o b).positiveCrossingCount_add_negativeCrossingCount
  cases b <;> simp_all <;> omega

/-- Inserting an oriented kink into an arc preserves and reflects spherical planarity. -/
theorem isPlanar_reidemeisterOne_iff (D : OrientedPDCode n) (h : Fin (4 * n)) (b : Bool) :
    (D.reidemeisterOne h b).toPDCode.IsPlanar ↔ D.toPDCode.IsPlanar :=
  D.toPDCode_reidemeisterOne h b ▸ PDCode.isPlanar_reidemeisterOne D.toPDCode h b

/-- Adjoining an oriented isolated kink preserves and reflects spherical planarity. -/
theorem isPlanar_adjoinKink_iff (D : OrientedPDCode n) (o b : Bool) :
    (D.adjoinKink o b).toPDCode.IsPlanar ↔ D.toPDCode.IsPlanar :=
  D.toPDCode_adjoinKink o b ▸ PDCode.isPlanar_adjoinKink_iff D.toPDCode b

end OrientedPDCode

/-! ### Section 2: Contracting Split Mapping Cones and Shifted Cones -/

section SplitMappingCone
variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]

private def coneLiftIdHomotopyEquiv {A K : CochainComplex C ℤ} (X : A ⟶ K) :
    HomotopyEquiv (mappingCone (biprod.lift X (𝟙 A))) K :=
  ({ r := biprod.snd, s := biprod.inl, f_r := by simp, s_g := by simp
     id := by apply biprod.hom_ext <;> apply biprod.hom_ext' <;> simp [Preadditive.add_comp] } :
    (ShortComplex.mk (biprod.lift X (𝟙 A))
      (biprod.fst - biprod.snd ≫ X) (by simp)).Splitting).homotopyCofiberHomotopyEquiv
    (fun j ↦ ⟨j - 1, by simp⟩)

private def biconeIso {X X₁ X₂ : CochainComplex C ℤ}
    (ι₁ : X₁ ⟶ X) (ι₂ : X₂ ⟶ X) (π₁ : X ⟶ X₁) (π₂ : X ⟶ X₂)
    (h11 : ι₁ ≫ π₁ = 𝟙 X₁) (h12 : ι₁ ≫ π₂ = 0) (h21 : ι₂ ≫ π₁ = 0) (h22 : ι₂ ≫ π₂ = 𝟙 X₂)
    (hid : π₁ ≫ ι₁ + π₂ ≫ ι₂ = 𝟙 X) : X ≅ X₁ ⊞ X₂ where
  hom := biprod.lift π₁ π₂; inv := biprod.desc ι₁ ι₂
  hom_inv_id := by rw [biprod.lift_desc, hid]
  inv_hom_id := by apply biprod.hom_ext <;> apply biprod.hom_ext' <;> simp [h11, h12, h21, h22]

private def coconeDescIdHomotopyEquiv {A K : CochainComplex C ℤ} (X : K ⟶ A) :
    HomotopyEquiv (mappingCocone (biprod.desc (𝟙 A) X)) K := by
  let φ : A ⊞ K ⟶ A := biprod.desc (𝟙 A) X
  let ι₁ : mappingCocone (𝟙 A) ⟶ mappingCocone φ :=
    (mappingCone.map (𝟙 A) φ biprod.inl (𝟙 A) (by simp [φ]))⟦(-1 : ℤ)⟧'
  let π₁ : mappingCocone φ ⟶ mappingCocone (𝟙 A) :=
    (mappingCone.map φ (𝟙 A) φ (𝟙 A) (by simp))⟦(-1 : ℤ)⟧'
  let ι₂ : K ⟶ mappingCocone φ :=
    mappingCocone.lift φ (biprod.lift (-X) (𝟙 K)) 0 (by rw [δ_zero, zero_add]; simp [φ])
  let π₂ : mappingCocone φ ⟶ K := mappingCocone.fst φ ≫ biprod.snd
  have hι₁_fst : ι₁ ≫ mappingCocone.fst φ = mappingCocone.fst (𝟙 A) ≫ biprod.inl :=
    mappingCocone.shiftFunctor_map_mappingCone_map_comp_fst _ _ _ _ _
  have hπ₁_fst : π₁ ≫ mappingCocone.fst (𝟙 A) = mappingCocone.fst φ ≫ φ :=
    mappingCocone.shiftFunctor_map_mappingCone_map_comp_fst _ _ _ _ _
  have hι₁_snd p : ι₁.f p ≫ (mappingCocone.snd φ).v p (p + -1) rfl =
      (mappingCocone.snd (𝟙 A)).v p (p + -1) rfl :=
    (mappingCocone.shiftFunctor_map_mappingCone_map_f_snd_v (𝟙 A) φ biprod.inl (𝟙 A) _ p).trans
      (by rw [HomologicalComplex.id_f, Category.comp_id])
  have hπ₁_snd p : π₁.f p ≫ (mappingCocone.snd (𝟙 A)).v p (p + -1) rfl =
      (mappingCocone.snd φ).v p (p + -1) rfl :=
    (mappingCocone.shiftFunctor_map_mappingCone_map_f_snd_v φ (𝟙 A) φ (𝟙 A) _ p).trans
      (by rw [HomologicalComplex.id_f, Category.comp_id])
  have h0 : Homotopy (0 : mappingCocone (𝟙 A) ⟶ mappingCocone (𝟙 A)) (𝟙 _) :=
    ((Homotopy.ofEq (Functor.map_zero _ _ _).symm).trans
      ((mappingCone.homotopyToZeroOfId A).shift (-1)).symm).trans
      (Homotopy.ofEq (CategoryTheory.Functor.map_id _ _))
  exact (HomotopyEquiv.ofIso (biconeIso ι₁ ι₂ π₁ π₂
    (by ext p; exact mappingCocone.ext_to _ p (p + -1) rfl
          (by simp [← comp_f, Category.assoc, hπ₁_fst, reassoc_of% hι₁_fst, φ])
          (by simp [hπ₁_snd, hι₁_snd]))
    (by rw [← Category.assoc, hι₁_fst]; simp)
    (by ext p; exact mappingCocone.ext_to _ p (p + -1) rfl
          (by simp [← comp_f, Category.assoc, hπ₁_fst, ι₂, φ]) (by simp [hπ₁_snd, ι₂]))
    (by simp [ι₂, π₂])
    (by ext p; apply mappingCocone.ext_to _ p (p + -1) rfl
        · have hf1 : (π₁ ≫ ι₁ ≫ mappingCocone.fst φ).f p =
              (mappingCocone.fst φ ≫ φ ≫ biprod.inl).f p :=
            congrArg (fun g : mappingCocone φ ⟶ A ⊞ K ↦ g.f p)
              (by rw [hι₁_fst, reassoc_of% hπ₁_fst])
          simpa [Preadditive.add_comp, ← comp_f, Category.assoc, π₂, ι₂, hf1] using
            congrArg (fun g ↦ (mappingCocone.fst φ ≫ g).f p)
              (show φ ≫ biprod.inl + biprod.snd ≫ biprod.lift (-X) (𝟙 K) = 𝟙 (A ⊞ K) by
                apply biprod.hom_ext <;> apply biprod.hom_ext' <;> simp [φ, Preadditive.add_comp])
        · simp [Preadditive.add_comp, hι₁_snd, hπ₁_snd, ι₂]))).trans
    { hom := biprod.snd, inv := biprod.inr, homotopyInvHomId := Homotopy.ofEq (by simp)
      homotopyHomInvId :=
        ((Homotopy.ofEq (show biprod.snd ≫ biprod.inr = 0 + biprod.snd ≫ biprod.inr by simp)).trans
          (((Homotopy.ofEq (by simp)).trans ((h0.compLeft biprod.fst).compRight biprod.inl)).add
            (Homotopy.refl (biprod.snd ≫ biprod.inr)))).trans
        (Homotopy.ofEq (by simp [biprod.total])) }

private def shiftHomotopyEquiv {K L : CochainComplex C ℤ} (e : HomotopyEquiv K L) (m : ℤ) :
    HomotopyEquiv (K⟦m⟧) (L⟦m⟧) where
  hom := e.hom⟦m⟧'; inv := e.inv⟦m⟧'
  homotopyHomInvId := (Homotopy.ofEq (CategoryTheory.Functor.map_comp _ e.hom e.inv).symm).trans
    ((e.homotopyHomInvId.shift m).trans (Homotopy.ofEq (CategoryTheory.Functor.map_id _ K)))
  homotopyInvHomId := (Homotopy.ofEq (CategoryTheory.Functor.map_comp _ e.inv e.hom).symm).trans
    ((e.homotopyInvHomId.shift m).trans (Homotopy.ofEq (CategoryTheory.Functor.map_id _ L)))

end SplitMappingCone

/-! ### Section 3: Cube-Level Circle Splitting and Unified Kink Contraction -/

section KinkContraction
variable {n : ℕ}

private theorem cubeNatTrans_ext_of_ι {P Q : PDCode n} (hP : P.IsPlanar) (hQ : Q.IsPlanar)
    (R : Type u) [CommRing R] {k k' : ℤ} {α β : P.resolutionCube hP R k ⟶ Q.resolutionCube hQ R k'}
    (h : ∀ S, α.app S ≫ Q.resolutionCubeι hQ R k' S = β.app S ≫ Q.resolutionCubeι hQ R k' S) :
    α = β := by
  ext S : 2; exact (cancel_mono (Q.resolutionCubeι hQ R k' S)).mp (h S)

private def cubeComplexAdjoinCircleBiprodIso (P : PDCode n) (hP : P.IsPlanar) (R : Type u)
    [CommRing R] (k : ℤ) :
    (P.adjoinCircle.resolutionCube ((PDCode.isPlanar_adjoinCircle P).mpr hP) R k).cubeComplex ≅
      (P.resolutionCube hP R (k - 1)).cubeComplex ⊞
        (P.resolutionCube hP R (k + 1)).cubeComplex :=
  eqToIso (P.adjoinCircle.khovanovBracket_apply ((PDCode.isPlanar_adjoinCircle P).mpr hP) R k).symm
    ≪≫ P.khovanovBracketAdjoinCircleBiprodIso hP ((PDCode.isPlanar_adjoinCircle P).mpr hP) R k ≪≫
    biprod.mapIso (eqToIso (P.khovanovBracket_apply hP R (k - 1)))
      (eqToIso (P.khovanovBracket_apply hP R (k + 1)))

@[reassoc]
private theorem inl_cubeComplexAdjoinCircleBiprodIso_inv (P : PDCode n) (hP : P.IsPlanar)
    (R : Type u) [CommRing R] (k : ℤ) :
    biprod.inl ≫ (cubeComplexAdjoinCircleBiprodIso P hP R k).inv =
      NatTrans.cubeComplexMap
        (P.resolutionCubeAdjoinCircleInlOne hP ((PDCode.isPlanar_adjoinCircle P).mpr hP) R k) := by
  simp only [cubeComplexAdjoinCircleBiprodIso, Iso.trans_inv, biprod.mapIso_inv,
    biprod.inl_map_assoc, eqToIso.inv, Category.assoc,
    PDCode.inl_khovanovBracketAdjoinCircleBiprodIso_inv_assoc,
    PDCode.khovanovBracketAdjoinCircleInlOne_def, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id]

@[reassoc]
private theorem inr_cubeComplexAdjoinCircleBiprodIso_inv (P : PDCode n) (hP : P.IsPlanar)
    (R : Type u) [CommRing R] (k : ℤ) :
    biprod.inr ≫ (cubeComplexAdjoinCircleBiprodIso P hP R k).inv =
      NatTrans.cubeComplexMap
        (P.resolutionCubeAdjoinCircleInrX hP ((PDCode.isPlanar_adjoinCircle P).mpr hP) R k) := by
  simp only [cubeComplexAdjoinCircleBiprodIso, Iso.trans_inv, biprod.mapIso_inv,
    biprod.inr_map_assoc, eqToIso.inv, Category.assoc,
    PDCode.inr_khovanovBracketAdjoinCircleBiprodIso_inv_assoc,
    PDCode.khovanovBracketAdjoinCircleInrX_def, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id]

@[reassoc]
private theorem cubeComplexAdjoinCircleBiprodIso_hom_fst (P : PDCode n) (hP : P.IsPlanar)
    (R : Type u) [CommRing R] (k : ℤ) :
    (cubeComplexAdjoinCircleBiprodIso P hP R k).hom ≫ biprod.fst =
      NatTrans.cubeComplexMap
        (P.resolutionCubeAdjoinCircleFstOne hP ((PDCode.isPlanar_adjoinCircle P).mpr hP) R k) := by
  simp only [cubeComplexAdjoinCircleBiprodIso, Iso.trans_hom, biprod.mapIso_hom, Category.assoc,
    biprod.map_fst, PDCode.khovanovBracketAdjoinCircleBiprodIso_hom_fst_assoc, eqToIso.hom,
    PDCode.khovanovBracketAdjoinCircleFstOne_def, eqToHom_trans_assoc,
    eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]

@[reassoc]
private theorem cubeComplexAdjoinCircleBiprodIso_hom_snd (P : PDCode n) (hP : P.IsPlanar)
    (R : Type u) [CommRing R] (k : ℤ) :
    (cubeComplexAdjoinCircleBiprodIso P hP R k).hom ≫ biprod.snd =
      NatTrans.cubeComplexMap
        (P.resolutionCubeAdjoinCircleSndX hP ((PDCode.isPlanar_adjoinCircle P).mpr hP) R k) := by
  simp only [cubeComplexAdjoinCircleBiprodIso, Iso.trans_hom, biprod.mapIso_hom, Category.assoc,
    biprod.map_snd, PDCode.khovanovBracketAdjoinCircleBiprodIso_hom_snd_assoc, eqToIso.hom,
    PDCode.khovanovBracketAdjoinCircleSndX_def, eqToHom_trans_assoc,
    eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]

private def resolutionCubeIsoOfRefl {P Q : PDCode n} (E : P.ResolutionEquiv Q)
    (hE : E.crossingEquiv = Equiv.refl (Fin n)) (hP : P.IsPlanar) (hQ : Q.IsPlanar)
    (R : Type u) [CommRing R] (k : ℤ) : P.resolutionCube hP R k ≅ Q.resolutionCube hQ R k :=
  NatIso.ofComponents (fun S ↦ E.resolutionCubeIso hP hQ R k S ≪≫
    eqToIso (congrArg (Q.resolutionCube hQ R k).obj (by simp [hE]))) fun {S T} f ↦ by
    simpa only [NatTrans.ofCubeEdges_app, Iso.trans_hom, eqToIso.hom] using (NatTrans.ofCubeEdges
      (fun U ↦ (E.resolutionCubeIso hP hQ R k U).hom ≫
        eqToHom (congrArg (Q.resolutionCube hQ R k).obj (by simp [hE]))) fun U V hUV ↦ by
        obtain ⟨a, ha, rfl⟩ := hUV.exists_finset_insert
        have hmapU : U.map E.crossingEquiv.toEmbedding = U := by simp [hE]
        have hmapI : (insert a U).map E.crossingEquiv.toEmbedding = insert a U := by simp [hE]
        rw [Category.assoc,
          ← cancel_mono (eqToHom (congrArg (Q.resolutionCube hQ R k).obj hmapI.symm))]
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        exact ((Functor.isCubeReindexCompatible_iff.mp
          (E.isCubeReindexCompatible hP hQ R k)) U a ha).trans
          ((show ∀ {X Y X' Y' : Finset (Fin n)} (hx : X = X') (hy : Y = Y') (h1 : X ⊆ Y)
              (h2 : X' ⊆ Y'), (Q.resolutionCube hQ R k).map (homOfLE h1) =
                eqToHom (congrArg (Q.resolutionCube hQ R k).obj hx) ≫
                  (Q.resolutionCube hQ R k).map (homOfLE h2) ≫
                  eqToHom (congrArg (Q.resolutionCube hQ R k).obj hy.symm) from by
            rintro _ _ _ _ rfl rfl _ _; simp) hmapU hmapI _ _ ▸ rfl)).naturality f

private abbrev resCircleEquiv {P Q : PDCode n} (E : P.ResolutionEquiv Q)
    (hE : E.crossingEquiv = Equiv.refl (Fin n)) (S : Finset (Fin n)) :
    P.ResolvedCircle (PDCode.cubeState S) ≃ Q.ResolvedCircle (PDCode.cubeState S) :=
  (E.smoothingEquiv (t := PDCode.cubeState S) (by simp [hE])).resolvedCircleCongr

private abbrev resolveCircleEquiv {P : PDCode n} {K : PDCode (n + 1)} {t : Bool}
    (E : P.ResolutionEquiv (K.resolveCrossing (Fin.last n) t))
    (hE : E.crossingEquiv = Equiv.refl (Fin n)) (S : Finset (Fin n)) :
    P.ResolvedCircle (PDCode.cubeState S) ≃
      K.ResolvedCircle (PDCode.cubeState (PDCode.resolveCrossingVertex (Fin.last n) t S)) :=
  (resCircleEquiv E hE S).trans (K.resolveCrossingCubeCircleEquiv (Fin.last n) t S)

@[reassoc]
private theorem resolutionCubeIsoOfRefl_hom_app_comp_ι {P Q : PDCode n} (E : P.ResolutionEquiv Q)
    (hE : E.crossingEquiv = Equiv.refl (Fin n)) (hP : P.IsPlanar) (hQ : Q.IsPlanar)
    (R : Type u) [CommRing R] (k : ℤ) (S : Finset (Fin n)) :
    (resolutionCubeIsoOfRefl E hE hP hQ R k).hom.app S ≫ Q.resolutionCubeι hQ R k S =
      P.resolutionCubeι hP R k S ≫
        (reindex R (fun _ ↦ R[ε]) (resCircleEquiv E hE S)).toModuleIso.hom := by
  dsimp only [resolutionCubeIsoOfRefl, NatIso.ofComponents_hom_app, Iso.trans_hom, eqToIso.hom]
  rw [Category.assoc]
  exact (show ∀ (T) (hT : S.map E.crossingEquiv.toEmbedding = T)
      (hs : ∀ i, PDCode.cubeState T (E.crossingEquiv i) = PDCode.cubeState S i),
      (E.resolutionCubeIso hP hQ R k S).hom ≫
        eqToHom (congrArg (Q.resolutionCube hQ R k).obj hT) ≫ Q.resolutionCubeι hQ R k T =
      P.resolutionCubeι hP R k S ≫
        (reindex R (fun _ ↦ R[ε]) (E.smoothingEquiv hs).resolvedCircleCongr).toModuleIso.hom by
    rintro _ rfl _; rw [eqToHom_refl, Category.id_comp]
    exact E.resolutionCubeIso_hom_comp_resolutionCubeι hP hQ R k S) S (by simp [hE]) _

private theorem resolutionCubeι_comp_reindex_trans {P : PDCode n} {K : PDCode (n + 1)} {t : Bool}
    (E : P.ResolutionEquiv (K.resolveCrossing (Fin.last n) t))
    (hE : E.crossingEquiv = Equiv.refl (Fin n)) (hP : P.IsPlanar) (hK : K.IsPlanar)
    (R : Type u) [CommRing R] (k : ℤ) (S : Finset (Fin n)) :
    P.resolutionCubeι hP R k S ≫
        (reindex R (fun _ ↦ R[ε]) (resolveCircleEquiv E hE S)).toModuleIso.hom =
      (resolutionCubeIsoOfRefl E hE hP (hK.resolveCrossing _ (Fin.last n) t) R k).hom.app S ≫
        (K.resolveCrossing (Fin.last n) t).resolutionCubeι _ R k S ≫
        (reindex R (fun _ ↦ R[ε])
          (K.resolveCrossingCubeCircleEquiv (Fin.last n) t S)).toModuleIso.hom := by
  rw [resolutionCubeIsoOfRefl_hom_app_comp_ι_assoc]; ext x; simp [reindex_trans]

private theorem kink_hst (b : Bool) (S : Finset (Fin n)) (i : Fin (n + 1)) (hi : i ≠ Fin.last n) :
    PDCode.cubeState (PDCode.resolveCrossingVertex (Fin.last n) b S) i =
      PDCode.cubeState (PDCode.resolveCrossingVertex (Fin.last n) (!b) S) i := by
  obtain ⟨a, rfl⟩ := (Fin.last n).eq_self_or_eq_succAbove i |>.resolve_left hi
  simp only [PDCode.cubeState_apply, PDCode.succAbove_mem_resolveCrossingVertex_iff]

/-- Unified combinatorial kink data at crossing `Fin.last n` shared by `reidemeisterOne` and
`adjoinKink`. -/
private structure KinkSaddleData (P : PDCode n) (K : PDCode (n + 1)) (b : Bool) where
  p : P.Mark
  eNot : P.ResolutionEquiv (K.resolveCrossing (Fin.last n) (!b))
  heNot : eNot.crossingEquiv = Equiv.refl (Fin n)
  eSelf : P.adjoinCircle.ResolutionEquiv (K.resolveCrossing (Fin.last n) b)
  heSelf : eSelf.crossingEquiv = Equiv.refl (Fin n)
  card_not (S : Finset (Fin n)) :
    #(K.circlesAt (PDCode.cubeState (PDCode.resolveCrossingVertex (Fin.last n) (!b) S))
      (Fin.last n)) = 1
  saddle_old (S : Finset (Fin n)) (c : P.ResolvedCircle (PDCode.cubeState S)) :
    (resolveCircleEquiv eNot heNot S).symm (K.saddleResolvedCircleMap (kink_hst b S) (card_not S)
      (resolveCircleEquiv eSelf heSelf S
        ((P.adjoinCircleResolvedCircleEquiv (PDCode.cubeState S)).symm (.inl c)))) = c
  saddle_new (S : Finset (Fin n)) :
    (resolveCircleEquiv eNot heNot S).symm (K.saddleResolvedCircleMap (kink_hst b S) (card_not S)
      (resolveCircleEquiv eSelf heSelf S (.inr P.adjoinCircleLastIndex))) =
      p.resolvedCircle (PDCode.cubeState S)

private theorem card_circlesAt_kink_self {P : PDCode n} {K : PDCode (n + 1)} {b : Bool}
    (hK : K.IsPlanar) (M : KinkSaddleData P K b) (S : Finset (Fin n)) :
    #(K.circlesAt (PDCode.cubeState (PDCode.resolveCrossingVertex (Fin.last n) b S))
      (Fin.last n)) = 2 := by
  rcases hK.card_circlesAt_eq_two_or_card_circlesAt_eq_two (kink_hst b S)
    (by cases b <;> simp [PDCode.cubeState_apply]) with h2 | h2
  · exact h2
  · rw [M.card_not S] at h2; norm_num at h2

private def bracketKinkPosHomotopyEquiv {P : PDCode n} {K : PDCode (n + 1)}
    (hP : P.IsPlanar) (hK : K.IsPlanar) (M : KinkSaddleData P K true)
    (R : Type u) [CommRing R] (k : ℤ) :
    HomotopyEquiv (K.khovanovBracket hK R (k - 1)) (P.khovanovBracket hP R k) := by
  have hPa := (PDCode.isPlanar_adjoinCircle P).mpr hP
  let A := (P.resolutionCube hP R (k - 1 - 1)).cubeComplex
  let L := (P.resolutionCube hP R (k - 1 + 1)).cubeComplex
  let X : L ⟶ A := NatTrans.cubeComplexMap (P.resolutionCubeMarkX M.p hP R (by omega))
  let iSelf := resolutionCubeIsoOfRefl M.eSelf M.heSelf hPa (hK.resolveCrossing _ _ true) R (k - 1)
  let iNot := resolutionCubeIsoOfRefl M.eNot M.heNot hP (hK.resolveCrossing _ _ false) R (k - 1 - 1)
  let eSrc : ((K.resolveCrossing (Fin.last n) true).resolutionCube
      (hK.resolveCrossing _ _ true) R (k - 1)).cubeComplex ≅ A ⊞ L :=
    (cubeComplexFunctor _ _).mapIso iSelf.symm ≪≫ cubeComplexAdjoinCircleBiprodIso P hP R (k - 1)
  let eTgt : ((K.resolveCrossing (Fin.last n) false).resolutionCube
      (hK.resolveCrossing _ _ false) R (k - 1 - 1)).cubeComplex ≅ A :=
    (cubeComplexFunctor _ _).mapIso iNot.symm
  have happ (S : Finset (Fin n)) :
      iSelf.hom.app S ≫ (K.resolveCrossingSaddle (Fin.last n) hK R (k - 1)).app S ≫
        iNot.inv.app S ≫ P.resolutionCubeι hP R (k - 1 - 1) S =
        P.adjoinCircle.resolutionCubeι hPa R (k - 1) S ≫ ModuleCat.ofHom
          (fiberwiseMul (R := R) (A := fun _ ↦ R[ε]) fun c ↦
            (resolveCircleEquiv M.eNot M.heNot S).symm
              (K.saddleResolvedCircleMap (kink_hst true S) (M.card_not S)
                (resolveCircleEquiv M.eSelf M.heSelf S c))).toLinearMap := by
    let eA := resolveCircleEquiv M.eSelf M.heSelf S; let eB := resolveCircleEquiv M.eNot M.heNot S
    rw [← cancel_mono (reindex R (fun _ ↦ R[ε]) eB).toModuleIso.hom]; simp only [Category.assoc]
    rw [resolutionCubeι_comp_reindex_trans (t := !true) M.eNot M.heNot hP hK R (k - 1 - 1) S,
      Iso.inv_hom_id_app_assoc, LinearEquiv.toModuleIso_hom]
    change iSelf.hom.app S ≫ (K.resolveCrossingSaddle (Fin.last n) hK R (k - 1)).app S ≫
      (K.resolveCrossing (Fin.last n) false).resolutionCubeι _ R (k - 1 - 1) S ≫
      ModuleCat.ofHom (reindex R (fun _ ↦ R[ε])
        (K.resolveCrossingCubeCircleEquiv (Fin.last n) false S)).toLinearMap = _
    rw [K.resolveCrossingSaddle_app_comp_resolutionCubeι (Fin.last n) hK R (k - 1) S
      (kink_hst true S) (by simp [PDCode.cubeState_apply])
      (Or.inl (card_circlesAt_kink_self hK M S)),
      resolutionCubeIsoOfRefl_hom_app_comp_ι_assoc]; ext x
    simp only [ModuleCat.hom_comp, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom,
      LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply]
    rw [K.resolutionEdgeMap_eq_resolutionMergeMap (kink_hst true S) _ _ R
      (card_circlesAt_kink_self hK M S), AlgHom.toLinearMap_apply, K.resolutionMergeMap_def,
      ← LinearEquiv.trans_apply, reindex_trans]
    exact (reindex_fiberwiseMul (R := R) (B := R[ε]) eA eB
      (f := fun c ↦ eB.symm (K.saddleResolvedCircleMap (kink_hst true S) (M.card_not S) (eA c)))
      (f' := K.saddleResolvedCircleMap (kink_hst true S) (M.card_not S))
      (by funext c; simp) ((P.adjoinCircle.resolutionCubeι hPa R (k - 1) S).hom x)).symm
  have hsq : NatTrans.cubeComplexMap (K.resolveCrossingSaddle (Fin.last n) hK R (k - 1)) ≫
      eTgt.hom = eSrc.hom ≫ biprod.desc (𝟙 A) X := by
    rw [← cancel_epi eSrc.inv, Iso.inv_hom_id_assoc]; apply biprod.hom_ext'
    · dsimp only [eSrc, eTgt, A, L, cubeComplexFunctor, Functor.mapIso]
      simpa only [Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, Category.assoc,
        inl_cubeComplexAdjoinCircleBiprodIso_inv_assoc, biprod.inl_desc,
        ← NatTrans.cubeComplexMap_comp, NatTrans.cubeComplexMap_id] using
        congrArg (NatTrans.cubeComplexMap (C := ModuleCat.{u} R))
          (cubeNatTrans_ext_of_ι hP hP R
            (α := P.resolutionCubeAdjoinCircleInlOne hP hPa R (k - 1) ≫ iSelf.hom ≫
              K.resolveCrossingSaddle (Fin.last n) hK R (k - 1) ≫ iNot.inv) (β := 𝟙 _) fun S ↦ by
              simp only [NatTrans.comp_app, NatTrans.id_app, Category.assoc, Category.id_comp,
                happ S, PDCode.resolutionCubeAdjoinCircleInlOne_app_comp_resolutionCubeι_assoc]
              ext x; exact P.fiberwiseMul_adjoinCircleInlOne _ R (M.saddle_old S) _)
    · dsimp only [eSrc, eTgt, A, L, cubeComplexFunctor, Functor.mapIso]
      simpa only [Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, X, Category.assoc,
        inr_cubeComplexAdjoinCircleBiprodIso_inv_assoc, biprod.inr_desc,
        ← NatTrans.cubeComplexMap_comp] using
        congrArg (NatTrans.cubeComplexMap (C := ModuleCat.{u} R))
          (cubeNatTrans_ext_of_ι hP hP R
            (α := P.resolutionCubeAdjoinCircleInrX hP hPa R (k - 1) ≫ iSelf.hom ≫
              K.resolveCrossingSaddle (Fin.last n) hK R (k - 1) ≫ iNot.inv)
            (β := P.resolutionCubeMarkX M.p hP R (by omega)) fun S ↦ by
              simp only [NatTrans.comp_app, Category.assoc, happ S,
                PDCode.resolutionCubeAdjoinCircleInrX_app_comp_resolutionCubeι_assoc,
                P.resolutionCubeMarkX_app_comp_resolutionCubeι M.p hP R _ S]
              ext x; exact P.fiberwiseMul_adjoinCircleInrX _ R (M.saddle_old S) (M.saddle_new S) _)
  exact (HomotopyEquiv.ofIso (((CategoryTheory.shiftFunctorCompIsoId _ (1 : ℤ) (-1 : ℤ)
      (by omega)).app _).symm ≪≫ (CategoryTheory.shiftFunctor _ (-1 : ℤ)).mapIso
      ((K.khovanovBracketMappingConeIso (Fin.last n) hK R (k - 1)).symm ≪≫
        mappingCone.mapIso eSrc eTgt hsq))).trans ((coconeDescIdHomotopyEquiv X).trans
    (HomotopyEquiv.ofIso (eqToIso
      (by dsimp only [L]; rw [P.khovanovBracket_apply]; congr 2; omega))))

private def bracketKinkNegHomotopyEquiv {P : PDCode n} {K : PDCode (n + 1)}
    (hP : P.IsPlanar) (hK : K.IsPlanar) (M : KinkSaddleData P K false)
    (R : Type u) [CommRing R] (k : ℤ) :
    HomotopyEquiv ((K.khovanovBracket hK R (k + 2))⟦(1 : ℤ)⟧) (P.khovanovBracket hP R k) := by
  have hPa := (PDCode.isPlanar_adjoinCircle P).mpr hP
  let A := (P.resolutionCube hP R (k + 2)).cubeComplex
  let L := (P.resolutionCube hP R (k + 2 - 1 - 1)).cubeComplex
  let X : A ⟶ L := NatTrans.cubeComplexMap (P.resolutionCubeMarkX M.p hP R (by omega))
  let iNot := resolutionCubeIsoOfRefl M.eNot M.heNot hP (hK.resolveCrossing _ _ true) R (k + 2)
  let iSelf := resolutionCubeIsoOfRefl M.eSelf M.heSelf hPa
    (hK.resolveCrossing _ _ false) R (k + 2 - 1)
  let eSrc : ((K.resolveCrossing (Fin.last n) true).resolutionCube
      (hK.resolveCrossing _ _ true) R (k + 2)).cubeComplex ≅ A :=
    (cubeComplexFunctor _ _).mapIso iNot.symm
  let eTgt : ((K.resolveCrossing (Fin.last n) false).resolutionCube
      (hK.resolveCrossing _ _ false) R (k + 2 - 1)).cubeComplex ≅ L ⊞ A :=
    (cubeComplexFunctor _ _).mapIso iSelf.symm ≪≫
      cubeComplexAdjoinCircleBiprodIso P hP R (k + 2 - 1) ≪≫
      biprod.mapIso (Iso.refl L) (eqToIso (by congr 2; omega) : _ ≅ A)
  have happ (S : Finset (Fin n)) :
      iNot.hom.app S ≫ (K.resolveCrossingSaddle (Fin.last n) hK R (k + 2)).app S ≫
        iSelf.inv.app S ≫ P.adjoinCircle.resolutionCubeι hPa R (k + 2 - 1) S =
        P.resolutionCubeι hP R (k + 2) S ≫ ModuleCat.ofHom
          (Khovanov.fiberwiseSplit (R := R) fun c ↦ (resolveCircleEquiv M.eNot M.heNot S).symm
            (K.saddleResolvedCircleMap (kink_hst false S) (M.card_not S)
              (resolveCircleEquiv M.eSelf M.heSelf S c))) := by
    let eA' := resolveCircleEquiv M.eNot M.heNot S; let eB := resolveCircleEquiv M.eSelf M.heSelf S
    have hst : ∀ i, i ≠ Fin.last n →
        PDCode.cubeState (PDCode.resolveCrossingVertex (Fin.last n) true S) i = _ :=
      fun i hi ↦ (kink_hst false S i hi).symm
    rw [← cancel_mono (reindex R (fun _ ↦ R[ε]) eB).toModuleIso.hom]; simp only [Category.assoc]
    rw [resolutionCubeι_comp_reindex_trans (t := false) M.eSelf M.heSelf hPa hK R (k + 2 - 1) S,
      Iso.inv_hom_id_app_assoc, LinearEquiv.toModuleIso_hom,
      K.resolveCrossingSaddle_app_comp_resolutionCubeι (Fin.last n) hK R (k + 2) S hst
        (by simp [PDCode.cubeState_apply]) (Or.inr (card_circlesAt_kink_self hK M S)),
      resolutionCubeIsoOfRefl_hom_app_comp_ι_assoc (Q := K.resolveCrossing (Fin.last n) true)
        M.eNot M.heNot]
    ext x; simp only [ModuleCat.hom_comp, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom,
      LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [K.resolutionEdgeMap_eq_resolutionSplitMap hst _ (Or.inr (card_circlesAt_kink_self hK M S)) R
      (card_circlesAt_kink_self hK M S), K.resolutionSplitMap_def, ← LinearEquiv.trans_apply,
      reindex_trans]
    exact (Khovanov.reindex_fiberwiseSplit (R := R) eB eA'
      (f := fun c ↦ eA'.symm (K.saddleResolvedCircleMap (kink_hst false S) (M.card_not S) (eB c)))
      (f' := K.saddleResolvedCircleMap (kink_hst false S) (M.card_not S))
      (by funext c; simp) ((P.resolutionCubeι hP R (k + 2) S).hom x)).symm
  have hsq : NatTrans.cubeComplexMap (K.resolveCrossingSaddle (Fin.last n) hK R (k + 2)) ≫
      eTgt.hom = eSrc.hom ≫ biprod.lift X (𝟙 A) := by
    rw [← cancel_epi eSrc.inv, Iso.inv_hom_id_assoc]; apply biprod.hom_ext
    · have hnat' := congrArg (NatTrans.cubeComplexMap (C := ModuleCat.{u} R))
        (cubeNatTrans_ext_of_ι hP hP R (α := iNot.hom ≫
          K.resolveCrossingSaddle (Fin.last n) hK R (k + 2) ≫ iSelf.inv ≫
          P.resolutionCubeAdjoinCircleFstOne hP hPa R (k + 2 - 1))
          (β := P.resolutionCubeMarkX M.p hP R (by omega)) fun S ↦ by
            simp only [NatTrans.comp_app, Category.assoc,
              PDCode.resolutionCubeAdjoinCircleFstOne_app_comp_resolutionCubeι,
              reassoc_of% (happ S), P.resolutionCubeMarkX_app_comp_resolutionCubeι M.p hP R _ S]
            ext x
            exact P.adjoinCircleFstOne_fiberwiseSplit _ R (M.saddle_old S) (M.saddle_new S) _)
      simp only [NatTrans.cubeComplexMap_comp] at hnat'
      dsimp only [eSrc, eTgt, cubeComplexFunctor, Functor.mapIso]
      simp only [Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, X, biprod.mapIso_hom, Category.assoc,
        biprod.map_fst, Iso.refl_hom, cubeComplexAdjoinCircleBiprodIso_hom_fst_assoc,
        biprod.lift_fst]
      rw [Category.comp_id]; exact hnat'
    · have h2' := congrArg (NatTrans.cubeComplexMap (C := ModuleCat.{u} R))
        (cubeNatTrans_ext_of_ι hP hP R (α := (iNot.hom ≫
          K.resolveCrossingSaddle (Fin.last n) hK R (k + 2) ≫ iSelf.inv) ≫
          P.resolutionCubeAdjoinCircleSndX hP hPa R (k + 2 - 1))
          (β := eqToHom (by congr 1; omega)) fun S ↦ by
            have hι : ∀ (k₁ k₂ : ℤ) (hk : k₁ = k₂),
                eqToHom (congrArg (fun m ↦ (P.resolutionCube hP R m).obj S) hk) ≫
                  P.resolutionCubeι hP R k₂ S = P.resolutionCubeι hP R k₁ S := by
              rintro _ _ rfl; simp
            simp only [NatTrans.comp_app, eqToHom_app, Category.assoc,
              PDCode.resolutionCubeAdjoinCircleSndX_app_comp_resolutionCubeι,
              reassoc_of% (happ S), hι (k + 2) (k + 2 - 1 + 1) (by omega)]
            ext x; exact P.adjoinCircleSndX_fiberwiseSplit _ R (M.saddle_old S) _)
      simp only [NatTrans.cubeComplexMap_comp, Category.assoc] at h2'
      dsimp only [eSrc, eTgt, cubeComplexFunctor, Functor.mapIso]
      simp only [Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, eqToIso.hom, biprod.mapIso_hom,
        Category.assoc, biprod.map_snd, cubeComplexAdjoinCircleBiprodIso_hom_snd_assoc,
        biprod.lift_snd]
      rw [reassoc_of% h2']
      exact (show ∀ (k₁ k₂ : ℤ) (hk : k₁ = k₂),
        NatTrans.cubeComplexMap (eqToHom (congrArg (P.resolutionCube hP R) hk)) ≫
          eqToHom (congrArg (fun m ↦ (P.resolutionCube hP R m).cubeComplex) hk.symm) = 𝟙 _ by
        rintro _ _ rfl; simp) (k + 2) (k + 2 - 1 + 1) (by omega)
  exact (HomotopyEquiv.ofIso ((K.khovanovBracketMappingConeIso (Fin.last n) hK R (k + 2)).symm ≪≫
      mappingCone.mapIso eSrc eTgt hsq)).trans ((coneLiftIdHomotopyEquiv X).trans
    (HomotopyEquiv.ofIso (eqToIso
      (by dsimp only [L]; rw [P.khovanovBracket_apply]; congr 2; omega))))

private def khovanovComplexOfKinkData {D₀ : OrientedPDCode n} {D₁ : OrientedPDCode (n + 1)}
    {P : PDCode n} {K : PDCode (n + 1)} {b : Bool}
    (hD₀ : D₀.toPDCode.IsPlanar) (hD₁ : D₁.toPDCode.IsPlanar)
    (hPeq : D₀.toPDCode = P) (hKeq : D₁.toPDCode = K) (M : KinkSaddleData P K b)
    (hpos : D₁.positiveCrossingCount = D₀.positiveCrossingCount + if b then 1 else 0)
    (hneg : D₁.negativeCrossingCount = D₀.negativeCrossingCount + if b then 0 else 1)
    (R : Type u) [CommRing R] (j : ℤ) :
    HomotopyEquiv (D₁.khovanovComplex hD₁ R j) (D₀.khovanovComplex hD₀ R j) := by
  subst hPeq; subst hKeq
  set k := j - D₀.positiveCrossingCount + 2 * D₀.negativeCrossingCount
  set m : ℤ := (D₀.negativeCrossingCount : ℤ)
  have htail := HomotopyEquiv.ofIso (D₀.khovanovComplexShiftIso hD₀ R j).symm
  cases b
  · exact (HomotopyEquiv.ofIso (D₁.khovanovComplexShiftIso hD₁ R j ≪≫
        eqToIso (by rw [show j - D₁.positiveCrossingCount + 2 * D₁.negativeCrossingCount = k + 2 by
            simp [hpos, hneg, k]; omega,
          show (D₁.negativeCrossingCount : ℤ) = 1 + m by simp [hneg, m]; omega]) ≪≫
        (CategoryTheory.shiftFunctorAdd' _ 1 m (1 + m) rfl).app _)).trans
      ((shiftHomotopyEquiv (bracketKinkNegHomotopyEquiv hD₀ hD₁ M R k) m).trans htail)
  · exact (HomotopyEquiv.ofIso (D₁.khovanovComplexShiftIso hD₁ R j ≪≫
        eqToIso (by rw [show j - D₁.positiveCrossingCount + 2 * D₁.negativeCrossingCount = k - 1 by
            simp [hpos, hneg, k]; omega,
          show (D₁.negativeCrossingCount : ℤ) = m by simp [hneg, m]]))).trans
      ((shiftHomotopyEquiv (bracketKinkPosHomotopyEquiv hD₀ hD₁ M R k) m).trans htail)

end KinkContraction

/-! ### Section 4: First Reidemeister Move on Diagram Arcs -/

section KinkHelpers
variable {n : ℕ}

private theorem crossingCircle_slot2_eq_slot0 (K : PDCode (n + 1)) (b : Bool) (S : Finset (Fin n))
    (hover : K.overPair (Fin.last n) = b)
    (hcr : ∀ l : Fin 4, K.crossing (Fin.last n) l = PDCode.halfEdgeSuccEquiv n (.inr l))
    (h23 : K.edgePair.val (PDCode.halfEdgeSuccEquiv n (.inr 2)) =
      PDCode.halfEdgeSuccEquiv n (.inr 3)) :
    let u := PDCode.cubeState (PDCode.resolveCrossingVertex (Fin.last n) (!b) S)
    (⟦PDCode.halfEdgeSuccEquiv n (.inr 2)⟧ : K.CrossingCircle u) =
      ⟦PDCode.halfEdgeSuccEquiv n (.inr 0)⟧ := by
  intro u
  have hsm : K.smoothingChoice u (Fin.last n) = false := by
    cases b; · rw [K.smoothingChoice_of_true (by simp [u]), hover]
    · rw [K.smoothingChoice_of_false (by simp [u]), hover]; rfl
  have ht := PDCode.CrossingCircle.mk_crossing_slotSmoothing (D := K) (s := u) (Fin.last n) 0
  rw [hsm, show PDCode.slotSmoothing false (0 : Fin 4) = 3 by
      simp only [PDCode.slotSmoothing_false]; decide, hcr 3, hcr 0] at ht
  exact (h23 ▸ PDCode.CrossingCircle.mk_edgePair (D := K) (s := u)
    (PDCode.halfEdgeSuccEquiv n (.inr 2))).symm.trans ht

private theorem card_circlesAt_eq_one_of_loop23 (K : PDCode (n + 1)) (b : Bool) (S : Finset (Fin n))
    (hover : K.overPair (Fin.last n) = b)
    (hcr : ∀ l : Fin 4, K.crossing (Fin.last n) l = PDCode.halfEdgeSuccEquiv n (.inr l))
    (h23 : K.edgePair.val (PDCode.halfEdgeSuccEquiv n (.inr 2)) =
      PDCode.halfEdgeSuccEquiv n (.inr 3)) :
    #(K.circlesAt (PDCode.cubeState (PDCode.resolveCrossingVertex (Fin.last n) (!b) S))
      (Fin.last n)) = 1 := by
  rw [K.circlesAt_eq_pair, card_eq_one]; refine ⟨⟦K.crossing (Fin.last n) 0⟧, ?_⟩
  rw [hcr 2, hcr 0, crossingCircle_slot2_eq_slot0 K b S hover hcr h23, pair_eq_singleton]

private theorem resEquiv_trans_resolve_inl {P : PDCode n} {K : PDCode (n + 1)} {b : Bool}
    (E : P.ResolutionEquiv (K.resolveCrossing (Fin.last n) b))
    (hE : E.crossingEquiv = Equiv.refl (Fin n)) (hH : E.halfEdgeEquiv = P.halfEdge.symm)
    (hK : ∀ j l, K.crossing j.castSucc l = PDCode.halfEdgeSuccEquiv n (.inl (P.crossing j l)))
    (S : Finset (Fin n)) (x : Fin (4 * n)) :
    resolveCircleEquiv E hE S (.inl ⟦x⟧) = .inl ⟦PDCode.halfEdgeSuccEquiv n (.inl x)⟧ := by
  obtain ⟨⟨j, l⟩, hjl⟩ := (PDCode.crossingSlotEquiv n).surjective (P.halfEdge.symm x)
  rw [← show P.crossing j l = x by rw [PDCode.crossing_apply, hjl, Equiv.apply_symm_apply],
    ← hK j l]; simp [resolveCircleEquiv, resCircleEquiv, hH, PDCode.crossing_apply,
    Fin.succAbove_last]

private theorem resEquiv_trans_resolve_inr_castAdd {P : PDCode n} {K : PDCode (n + 1)} {b : Bool}
    (E : P.ResolutionEquiv (K.resolveCrossing (Fin.last n) b))
    (hE : E.crossingEquiv = Equiv.refl (Fin n)) (S : Finset (Fin n))
    (i : Fin P.crossinglessComponentCount) (i' : Fin K.crossinglessComponentCount)
    (hval : (E.crossinglessEquiv i : ℕ) = i') : resolveCircleEquiv E hE S (.inr i) = .inr i' := by
  rw [Equiv.trans_apply, PDCode.SmoothingEquiv.resolvedCircleCongr_inr,
    PDCode.ResolutionEquiv.smoothingEquiv_crossinglessEquiv,
    show E.crossinglessEquiv i = (Fin.castAdd (K.detachedCircleCount (Fin.last n) b) i').cast
      (K.resolveCrossing_crossinglessComponentCount (Fin.last n) b).symm from
      Fin.ext (by simp [hval]), PDCode.resolveCrossingCubeCircleEquiv_inr_castAdd]

private theorem resEquiv_trans_resolve_inr_natAdd {P : PDCode n} {K : PDCode (n + 1)} {b : Bool}
    (E : P.ResolutionEquiv (K.resolveCrossing (Fin.last n) b))
    (hE : E.crossingEquiv = Equiv.refl (Fin n)) (S : Finset (Fin n))
    (i : Fin P.crossinglessComponentCount) (j : Fin (K.detachedCircleCount (Fin.last n) b))
    (hval : (E.crossinglessEquiv i : ℕ) = K.crossinglessComponentCount + j) :
    resolveCircleEquiv E hE S (.inr i) = .inl ⟦K.crossing (Fin.last n) (if (j : ℕ) = 0 ∧
        K.edgePair.val (K.crossing (Fin.last n) 0) = K.crossing (Fin.last n) (PDCode.slotSmoothing
          (bif b then K.overPair (Fin.last n) else !K.overPair (Fin.last n)) 0) then 0 else 2)⟧ :=
  by rw [Equiv.trans_apply, PDCode.SmoothingEquiv.resolvedCircleCongr_inr,
    PDCode.ResolutionEquiv.smoothingEquiv_crossinglessEquiv,
    show E.crossinglessEquiv i = (Fin.natAdd K.crossinglessComponentCount j).cast
      (K.resolveCrossing_crossinglessComponentCount (Fin.last n) b).symm from
      Fin.ext (by simp [hval]), PDCode.resolveCrossingCubeCircleEquiv_inr_natAdd]

private theorem saddle_old_inl {P : PDCode n} {K : PDCode (n + 1)} {b : Bool}
    {eNot : P.ResolutionEquiv (K.resolveCrossing (Fin.last n) (!b))}
    {eSelf : P.adjoinCircle.ResolutionEquiv (K.resolveCrossing (Fin.last n) b)}
    (heNot : eNot.crossingEquiv = Equiv.refl (Fin n))
    (heSelf : eSelf.crossingEquiv = Equiv.refl (Fin n))
    (hHN : eNot.halfEdgeEquiv = P.halfEdge.symm)
    (hHS : eSelf.halfEdgeEquiv = P.adjoinCircle.halfEdge.symm)
    (hK : ∀ j l, K.crossing j.castSucc l = PDCode.halfEdgeSuccEquiv n (.inl (P.crossing j l)))
    (S : Finset (Fin n))
    (h1 : #(K.circlesAt (PDCode.cubeState (PDCode.resolveCrossingVertex (Fin.last n) (!b) S))
      (Fin.last n)) = 1) (cx : P.CrossingCircle (PDCode.cubeState S)) :
    K.saddleResolvedCircleMap (kink_hst b S) h1 (resolveCircleEquiv eSelf heSelf S
        ((P.adjoinCircleResolvedCircleEquiv (PDCode.cubeState S)).symm (.inl (.inl cx)))) =
      resolveCircleEquiv eNot heNot S (.inl cx) := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep cx
  rw [P.adjoinCircleResolvedCircleEquiv_symm_inl_inl_mk,
    resEquiv_trans_resolve_inl eSelf heSelf hHS
      (fun j l ↦ by simpa [PDCode.crossing_apply] using hK j l) S x,
    resEquiv_trans_resolve_inl eNot heNot hHN hK S x,
    PDCode.saddleResolvedCircleMap_inl, PDCode.saddleCircleMap_mk]

private theorem khovanovEulerChar_eq_of_homologyEquiv {n₁ n₂ : ℕ} {D₁ : OrientedPDCode n₁}
    {D₂ : OrientedPDCode n₂} {hD₁ : D₁.toPDCode.IsPlanar} {hD₂ : D₂.toPDCode.IsPlanar}
    {R : Type*} [CommRing R] [Nontrivial R]
    (e : ∀ i j : ℤ, D₁.khovanovHomology hD₁ R i j ≃ₗ[R] D₂.khovanovHomology hD₂ R i j) :
    D₁.khovanovEulerChar hD₁ R = D₂.khovanovEulerChar hD₂ R := by
  ext j; simp only [OrientedPDCode.coeff_khovanovEulerChar, homologyEulerChar,
    GradedObject.eulerChar]
  exact finsum_congr fun i ↦ congrArg _ (congrArg Nat.cast (e i j).finrank_eq)

section ArcKinkData
open PDCode.ResolutionEquiv
variable (P : PDCode n) (h : Fin (4 * n)) (b : Bool)

private def reidemeisterOneKinkData : KinkSaddleData P (P.reidemeisterOne h b) b where
  p := PDCode.Mark.onArc P h
  eNot := resolveCrossingReidemeisterOneNot P h b
  heNot := resolveCrossingReidemeisterOneNot_crossingEquiv P h b
  eSelf := resolveCrossingReidemeisterOneSelf P h b
  heSelf := resolveCrossingReidemeisterOneSelf_crossingEquiv P h b
  card_not S := card_circlesAt_eq_one_of_loop23 (P.reidemeisterOne h b) b S (by simp)
    (fun _ ↦ by simp) (by simp)
  saddle_old S c := by
    apply (resolveCircleEquiv (resolveCrossingReidemeisterOneNot P h b) _ S).injective
    rw [Equiv.apply_symm_apply]; rcases c with cx | i
    · exact saddle_old_inl _ _ (by simp) (by simp)
        (fun _ _ ↦ by simp [PDCode.crossing_apply]) S _ cx
    · set i' : Fin (P.reidemeisterOne h b).crossinglessComponentCount :=
        i.cast (P.reidemeisterOne_crossinglessComponentCount h b).symm
      rw [P.adjoinCircleResolvedCircleEquiv_symm_inl_inr,
        resEquiv_trans_resolve_inr_castAdd _ _ S _ i' (by
          rw [resolveCrossingReidemeisterOneSelf_crossinglessEquiv_val]
          simp [i', PDCode.adjoinCircleCastIndex_def]),
        resEquiv_trans_resolve_inr_castAdd _ _ S _ i' (by
          rw [resolveCrossingReidemeisterOneNot_crossinglessEquiv_val]; simp [i']),
        PDCode.saddleResolvedCircleMap_inr]
  saddle_new S := by
    apply (resolveCircleEquiv (resolveCrossingReidemeisterOneNot P h b) _ S).injective
    rw [Equiv.apply_symm_apply, PDCode.Mark.resolvedCircle_onArc,
      resEquiv_trans_resolve_inl _ _ (by simp) (fun _ _ ↦ by simp [PDCode.crossing_apply]) S h]
    let j0 : Fin ((P.reidemeisterOne h b).detachedCircleCount (Fin.last n) b) :=
      ⟨0, by simp [PDCode.detachedCircleCount_reidemeisterOne_last]⟩
    have hself : resolveCircleEquiv (resolveCrossingReidemeisterOneSelf P h b)
        (resolveCrossingReidemeisterOneSelf_crossingEquiv P h b) S
        (.inr P.adjoinCircleLastIndex) = .inl ⟦PDCode.halfEdgeSuccEquiv n (.inr 2)⟧ := by
      rw [resEquiv_trans_resolve_inr_natAdd _ _ S _ j0 (by
        rw [resolveCrossingReidemeisterOneSelf_crossinglessEquiv_val]
        simp [j0, PDCode.adjoinCircleLastIndex_def])]; simp [j0]
    rw [hself, PDCode.saddleResolvedCircleMap_inl, PDCode.saddleCircleMap_mk]; congr 1
    exact (crossingCircle_slot2_eq_slot0 (P.reidemeisterOne h b) b S (by simp) (fun _ ↦ by simp)
      (by simp)).trans (by simpa using (PDCode.CrossingCircle.mk_edgePair
        (D := P.reidemeisterOne h b) (PDCode.halfEdgeSuccEquiv n (.inr 0))).symm)

end ArcKinkData
end KinkHelpers

namespace OrientedPDCode
variable {n : ℕ} (D : OrientedPDCode n) (hD : D.toPDCode.IsPlanar) (h : Fin (4 * n)) (b : Bool)
  (R : Type u) [CommRing R]

/-- **First Reidemeister invariance of the normalized Khovanov complex on diagram arcs**:
explicit chain homotopy equivalence for `D.reidemeisterOne h b` over any commutative ring `R`
(`\label{thm:khovanov-reidemeister-one-invariance}`). -/
def khovanovComplexReidemeisterOneHomotopyEquiv (j : ℤ) :
    HomotopyEquiv
      ((D.reidemeisterOne h b).khovanovComplex ((D.isPlanar_reidemeisterOne_iff h b).mpr hD) R j)
      (D.khovanovComplex hD R j) :=
  khovanovComplexOfKinkData hD ((D.isPlanar_reidemeisterOne_iff h b).mpr hD) rfl
    (D.toPDCode_reidemeisterOne h b) (reidemeisterOneKinkData D.toPDCode h b)
    (D.positiveCrossingCount_reidemeisterOne h b) (D.negativeCrossingCount_reidemeisterOne h b) R j

/-- **First Reidemeister invariance of Khovanov cohomology** in `ModuleCat.{u} R` on diagram arcs
(`\label{thm:khovanov-reidemeister-one-invariance}`). -/
def khovanovHomologyReidemeisterOneIso (i j : ℤ) :
    (D.reidemeisterOne h b).khovanovHomology ((D.isPlanar_reidemeisterOne_iff h b).mpr hD) R i j ≅
      D.khovanovHomology hD R i j :=
  (D.khovanovComplexReidemeisterOneHomotopyEquiv hD h b R j).toHomologyIso i

/-- **First Reidemeister invariance of Khovanov cohomology** as an `R`-linear equivalence on diagram
arcs (`\label{thm:khovanov-reidemeister-one-invariance}`). -/
def khovanovHomologyReidemeisterOneEquiv (i j : ℤ) :
    ((D.reidemeisterOne h b).khovanovHomology
        ((D.isPlanar_reidemeisterOne_iff h b).mpr hD) R i j) ≃ₗ[R]
      (D.khovanovHomology hD R i j) :=
  (D.khovanovHomologyReidemeisterOneIso hD h b R i j).toLinearEquiv

/-- Defining formula for `khovanovHomologyReidemeisterOneIso`. -/
theorem khovanovHomologyReidemeisterOneIso_def (i j : ℤ) :
    D.khovanovHomologyReidemeisterOneIso hD h b R i j =
      (D.khovanovComplexReidemeisterOneHomotopyEquiv hD h b R j).toHomologyIso i := (rfl)

/-- Forward evaluation of `khovanovHomologyReidemeisterOneEquiv`. -/
@[simp] theorem khovanovHomologyReidemeisterOneEquiv_apply (i j : ℤ)
    (x : (D.reidemeisterOne h b).khovanovHomology
      ((D.isPlanar_reidemeisterOne_iff h b).mpr hD) R i j) :
    D.khovanovHomologyReidemeisterOneEquiv hD h b R i j x =
      (D.khovanovHomologyReidemeisterOneIso hD h b R i j).hom x := (rfl)

/-- Inverse evaluation of `khovanovHomologyReidemeisterOneEquiv`. -/
@[simp] theorem khovanovHomologyReidemeisterOneEquiv_symm_apply (i j : ℤ)
    (x : D.khovanovHomology hD R i j) :
    (D.khovanovHomologyReidemeisterOneEquiv hD h b R i j).symm x =
      (D.khovanovHomologyReidemeisterOneIso hD h b R i j).inv x := (rfl)

/-- Graded Euler characteristic invariance under first Reidemeister moves on diagram arcs
(`\label{thm:khovanov-reidemeister-one-invariance}`). -/
@[simp] theorem khovanovEulerChar_reidemeisterOne [Nontrivial R] :
    (D.reidemeisterOne h b).khovanovEulerChar ((D.isPlanar_reidemeisterOne_iff h b).mpr hD) R =
      D.khovanovEulerChar hD R :=
  khovanovEulerChar_eq_of_homologyEquiv (D.khovanovHomologyReidemeisterOneEquiv hD h b R)

end OrientedPDCode

/-! ### Section 5: First Reidemeister Move on Isolated Crossing-Free Circles -/

section AdjoinKinkData
open PDCode.ResolutionEquiv
variable {n : ℕ} (P : PDCode n) (b : Bool)

private theorem adjoinKink_edgePair_inr_two :
    (P.adjoinKink b).edgePair.val (PDCode.halfEdgeSuccEquiv n (.inr 2)) =
      PDCode.halfEdgeSuccEquiv n (.inr 3) := by
  rw [PDCode.adjoinKink_edgePair_inr, show PDCode.slotSmoothing true (2 : Fin 4) = 3 by
    simp only [PDCode.slotSmoothing_true]; decide]

private theorem adjoinKink_phiNot_last (S : Finset (Fin n)) :
    resolveCircleEquiv (resolveCrossingAdjoinKinkNot P b)
      (resolveCrossingAdjoinKinkNot_crossingEquiv P b) S (.inr P.adjoinCircleLastIndex) =
      .inl ⟦PDCode.halfEdgeSuccEquiv n (.inr 2)⟧ := by
  let j0 : Fin ((P.adjoinKink b).detachedCircleCount (Fin.last n) (!b)) :=
    ⟨0, by simp [PDCode.detachedCircleCount_adjoinKink_last]⟩
  rw [resEquiv_trans_resolve_inr_natAdd _ _ S _ j0 (by
    rw [resolveCrossingAdjoinKinkNot_crossinglessEquiv_val]
    simp [j0, PDCode.adjoinCircleLastIndex_def])]
  have hne : (Equiv.swap (0 : Fin 4) 1) ((Equiv.swap 2 3) 0) ≠
      (Equiv.swap 0 3) ((Equiv.swap 1 2) 0) := by decide
  cases b <;> simp [j0, PDCode.adjoinKink_edgePair_inr, hne]

private def adjoinKinkData : KinkSaddleData P.adjoinCircle (P.adjoinKink b) b where
  p := P.adjoinCircleMark
  eNot := resolveCrossingAdjoinKinkNot P b
  heNot := resolveCrossingAdjoinKinkNot_crossingEquiv P b
  eSelf := resolveCrossingAdjoinKinkSelf P b
  heSelf := resolveCrossingAdjoinKinkSelf_crossingEquiv P b
  card_not S := card_circlesAt_eq_one_of_loop23 (P.adjoinKink b) b S (by simp)
    (fun _ ↦ by simp) (adjoinKink_edgePair_inr_two P b)
  saddle_old S c := by
    set K := P.adjoinKink b
    apply (resolveCircleEquiv (resolveCrossingAdjoinKinkNot P b) _ S).injective
    rw [Equiv.apply_symm_apply]
    rcases c with cx | idx
    · exact saddle_old_inl _ _ (by simp) (by simp)
        (fun _ _ ↦ by simp [PDCode.crossing_apply]) S _ cx
    · rw [P.adjoinCircle.adjoinCircleResolvedCircleEquiv_symm_inl_inr]
      obtain ⟨j, rfl⟩ := (finCongr P.adjoinCircle_crossinglessComponentCount.symm).surjective idx
      induction j using Fin.lastCases with
      | last =>
        let j0 : Fin (K.detachedCircleCount (Fin.last n) b) :=
          ⟨0, by simp [K, PDCode.detachedCircleCount_adjoinKink_last]⟩
        rw [← PDCode.adjoinCircleLastIndex_def, adjoinKink_phiNot_last,
          resEquiv_trans_resolve_inr_natAdd _ _ S _ j0 (by
            rw [resolveCrossingAdjoinKinkSelf_crossinglessEquiv_val]
            simp [j0, K, PDCode.adjoinCircleCastIndex_def, PDCode.adjoinCircleLastIndex_def]),
          show (if (j0 : ℕ) = 0 ∧ K.edgePair.val (K.crossing (Fin.last n) 0) =
              K.crossing (Fin.last n) (PDCode.slotSmoothing
                (bif b then K.overPair (Fin.last n) else !K.overPair (Fin.last n)) 0)
              then (0 : Fin 4) else 2) = 0 by
                cases b <;> simp [j0, K, PDCode.adjoinKink_edgePair_inr],
          PDCode.adjoinKink_crossing_last, PDCode.saddleResolvedCircleMap_inl,
          PDCode.saddleCircleMap_mk]
        exact congrArg Sum.inl (crossingCircle_slot2_eq_slot0 K b S (by simp [K])
          (fun _ ↦ by simp [K]) (adjoinKink_edgePair_inr_two P b)).symm
      | cast i =>
        set i' : Fin K.crossinglessComponentCount :=
          i.cast (P.adjoinKink_crossinglessComponentCount b).symm
        rw [← PDCode.adjoinCircleCastIndex_def, resEquiv_trans_resolve_inr_castAdd _ _ S _ i' (by
            rw [resolveCrossingAdjoinKinkSelf_crossinglessEquiv_val]
            simp [i', PDCode.adjoinCircleCastIndex_def]),
          resEquiv_trans_resolve_inr_castAdd _ _ S _ i' (by
            rw [resolveCrossingAdjoinKinkNot_crossinglessEquiv_val]
            simp [i', PDCode.adjoinCircleCastIndex_def]), PDCode.saddleResolvedCircleMap_inr]
  saddle_new S := by
    set K := P.adjoinKink b
    let j1 : Fin (K.detachedCircleCount (Fin.last n) b) :=
      ⟨1, by simp [K, PDCode.detachedCircleCount_adjoinKink_last]⟩
    apply (resolveCircleEquiv (resolveCrossingAdjoinKinkNot P b) _ S).injective
    rw [Equiv.apply_symm_apply, PDCode.resolvedCircle_adjoinCircleMark, adjoinKink_phiNot_last,
      resEquiv_trans_resolve_inr_natAdd _ _ S _ j1 (by
        rw [resolveCrossingAdjoinKinkSelf_crossinglessEquiv_val]
        simp [j1, K, PDCode.adjoinCircleLastIndex_def])]
    simp [j1, K, PDCode.saddleResolvedCircleMap_inl, PDCode.saddleCircleMap_mk]

end AdjoinKinkData

namespace OrientedPDCode
variable {n : ℕ} (D : OrientedPDCode n) (hD : D.toPDCode.IsPlanar) (o b : Bool)
  (R : Type u) [CommRing R]

/-- **First Reidemeister invariance of the normalized Khovanov complex on isolated circles**:
explicit chain homotopy equivalence for `D.adjoinKink o b` over any commutative ring `R`,
including when `D` has zero crossings (`\label{thm:khovanov-reidemeister-one-invariance}`). -/
def khovanovComplexAdjoinKinkHomotopyEquiv (j : ℤ) :
    HomotopyEquiv
      ((D.adjoinKink o b).khovanovComplex ((D.isPlanar_adjoinKink_iff o b).mpr hD) R j)
      ((D.adjoinCircle o).khovanovComplex ((D.isPlanar_adjoinCircle o).mpr hD) R j) :=
  khovanovComplexOfKinkData ((D.isPlanar_adjoinCircle o).mpr hD)
    ((D.isPlanar_adjoinKink_iff o b).mpr hD) (D.toPDCode_adjoinCircle o)
    (D.toPDCode_adjoinKink o b) (adjoinKinkData D.toPDCode b) (by simp) (by simp) R j

/-- **First Reidemeister invariance of Khovanov cohomology** in `ModuleCat.{u} R` on isolated
kinked circles (`\label{thm:khovanov-reidemeister-one-invariance}`). -/
def khovanovHomologyAdjoinKinkIso (i j : ℤ) :
    (D.adjoinKink o b).khovanovHomology ((D.isPlanar_adjoinKink_iff o b).mpr hD) R i j ≅
      (D.adjoinCircle o).khovanovHomology ((D.isPlanar_adjoinCircle o).mpr hD) R i j :=
  (D.khovanovComplexAdjoinKinkHomotopyEquiv hD o b R j).toHomologyIso i

/-- **First Reidemeister invariance of Khovanov cohomology** as an `R`-linear equivalence on
isolated kinked circles (`\label{thm:khovanov-reidemeister-one-invariance}`). -/
def khovanovHomologyAdjoinKinkEquiv (i j : ℤ) :
    ((D.adjoinKink o b).khovanovHomology ((D.isPlanar_adjoinKink_iff o b).mpr hD) R i j) ≃ₗ[R]
      ((D.adjoinCircle o).khovanovHomology ((D.isPlanar_adjoinCircle o).mpr hD) R i j) :=
  (D.khovanovHomologyAdjoinKinkIso hD o b R i j).toLinearEquiv

/-- Defining formula for `khovanovHomologyAdjoinKinkIso`. -/
theorem khovanovHomologyAdjoinKinkIso_def (i j : ℤ) :
    D.khovanovHomologyAdjoinKinkIso hD o b R i j =
      (D.khovanovComplexAdjoinKinkHomotopyEquiv hD o b R j).toHomologyIso i := (rfl)

/-- Forward evaluation of `khovanovHomologyAdjoinKinkEquiv`. -/
@[simp] theorem khovanovHomologyAdjoinKinkEquiv_apply (i j : ℤ)
    (x : (D.adjoinKink o b).khovanovHomology ((D.isPlanar_adjoinKink_iff o b).mpr hD) R i j) :
    D.khovanovHomologyAdjoinKinkEquiv hD o b R i j x =
      (D.khovanovHomologyAdjoinKinkIso hD o b R i j).hom x := (rfl)

/-- Inverse evaluation of `khovanovHomologyAdjoinKinkEquiv`. -/
@[simp] theorem khovanovHomologyAdjoinKinkEquiv_symm_apply (i j : ℤ)
    (x : (D.adjoinCircle o).khovanovHomology ((D.isPlanar_adjoinCircle o).mpr hD) R i j) :
    (D.khovanovHomologyAdjoinKinkEquiv hD o b R i j).symm x =
      (D.khovanovHomologyAdjoinKinkIso hD o b R i j).inv x := (rfl)

/-- **Khovanov cohomology biproduct splitting for an adjoined kinked circle**:
$\mathrm{Kh}^{i, j}(D^{\mathrm{kink}}(o, b); R) \cong
\mathrm{Kh}^{i, j - 1}(D; R) \oplus \mathrm{Kh}^{i, j + 1}(D; R)$ in `ModuleCat.{u} R`
(`\label{thm:khovanov-reidemeister-one-invariance}`). -/
def khovanovHomologyAdjoinKinkBiprodIso (i j : ℤ) :
    (D.adjoinKink o b).khovanovHomology ((D.isPlanar_adjoinKink_iff o b).mpr hD) R i j ≅
      D.khovanovHomology hD R i (j - 1) ⊞ D.khovanovHomology hD R i (j + 1) :=
  D.khovanovHomologyAdjoinKinkIso hD o b R i j ≪≫
    D.khovanovHomologyAdjoinCircleBiprodIso o hD ((D.isPlanar_adjoinCircle o).mpr hD) R i j

/-- Defining formula for `khovanovHomologyAdjoinKinkBiprodIso`. -/
theorem khovanovHomologyAdjoinKinkBiprodIso_def (i j : ℤ) :
    D.khovanovHomologyAdjoinKinkBiprodIso hD o b R i j =
      D.khovanovHomologyAdjoinKinkIso hD o b R i j ≪≫
        D.khovanovHomologyAdjoinCircleBiprodIso o hD
          ((D.isPlanar_adjoinCircle o).mpr hD) R i j := (rfl)

/-- Graded Euler characteristic invariance under adjoining an isolated kinked circle
(`\label{thm:khovanov-reidemeister-one-invariance}`). -/
@[simp] theorem khovanovEulerChar_adjoinKink [Nontrivial R] :
    (D.adjoinKink o b).khovanovEulerChar ((D.isPlanar_adjoinKink_iff o b).mpr hD) R =
      (D.adjoinCircle o).khovanovEulerChar ((D.isPlanar_adjoinCircle o).mpr hD) R :=
  khovanovEulerChar_eq_of_homologyEquiv (D.khovanovHomologyAdjoinKinkEquiv hD o b R)

end OrientedPDCode

/-! ### Section 6: Concrete Non-Vacuity Witnesses -/

section Witnesses
open OrientedPDCode

/-- Concrete integral non-vacuity witness for isolated circle kinks: `empty.adjoinKink o b` has
`[Nontrivial]` integral Khovanov cohomology in bidegrees `(0, 1)` and `(0, -1)` and vanishes in
`(1, 1)`. -/
theorem nontrivial_khovanovHomology_adjoinKink_empty (o b : Bool) :
    let h0 := PDCode.isPlanar_of_zero empty.toPDCode
    let h1 := (empty.isPlanar_adjoinKink_iff o b).mpr h0
    Nontrivial ((empty.adjoinKink o b).khovanovHomology h1 ℤ 0 1) ∧
    Nontrivial ((empty.adjoinKink o b).khovanovHomology h1 ℤ 0 (-1)) ∧
    IsZero ((empty.adjoinKink o b).khovanovHomology h1 ℤ 1 1) := by
  have h0 := PDCode.isPlanar_of_zero empty.toPDCode
  have hu := PDCode.isPlanar_of_zero (unknot o).toPDCode
  have hIso (i j : ℤ) :
      (empty.adjoinCircle o).khovanovHomology ((empty.isPlanar_adjoinCircle o).mpr h0) ℤ i j ≅
      (unknot o).khovanovHomology hu ℤ i j := by
    revert hu; rw [← empty_adjoinCircle_eq_unknot o]; intro hu; exact Iso.refl _
  exact ⟨(empty.khovanovHomologyAdjoinKinkIso h0 o b ℤ 0 1 ≪≫ hIso 0 1 ≪≫
        khovanovComplexHomologyUnknotIso ℤ o hu (.inl rfl)).toLinearEquiv.toEquiv.nontrivial,
    (empty.khovanovHomologyAdjoinKinkIso h0 o b ℤ 0 (-1) ≪≫ hIso 0 (-1) ≪≫
        khovanovComplexHomologyUnknotIso ℤ o hu (.inr rfl)).toLinearEquiv.toEquiv.nontrivial,
    IsZero.of_iso (isZero_homology_khovanovComplex_unknot ℤ o hu (.inl (by decide)))
      (empty.khovanovHomologyAdjoinKinkIso h0 o b ℤ 1 1 ≪≫ hIso 1 1)⟩

/-- Concrete integral non-vacuity witness for arc kinks: inserting a negative kink into a positive
one-crossing kink yields a writhe-`0` two-crossing diagram with `[Nontrivial]` integral Khovanov
cohomology in bidegrees `(0, 1)` and `(0, -1)`. -/
theorem nontrivial_khovanovHomology_arcKink :
    let h0 := PDCode.isPlanar_of_zero empty.toPDCode
    let D₁ := empty.adjoinKink true true
    let hD₁ := (empty.isPlanar_adjoinKink_iff true true).mpr h0
    let D₂ := D₁.reidemeisterOne 0 false
    let hD₂ := (D₁.isPlanar_reidemeisterOne_iff 0 false).mpr hD₁
    D₂.writhe = 0 ∧ Nontrivial (D₂.khovanovHomology hD₂ ℤ 0 1) ∧
      Nontrivial (D₂.khovanovHomology hD₂ ℤ 0 (-1)) := by
  have h0 := PDCode.isPlanar_of_zero empty.toPDCode
  have hw := nontrivial_khovanovHomology_adjoinKink_empty true true
  exact ⟨by rw [writhe_reidemeisterOne, writhe_adjoinKink]; simp [writhe_def],
    have := hw.1; ((empty.adjoinKink true true).khovanovHomologyReidemeisterOneEquiv
      ((empty.isPlanar_adjoinKink_iff true true).mpr h0) 0 false ℤ 0 1).toEquiv.nontrivial,
    have := hw.2.1; ((empty.adjoinKink true true).khovanovHomologyReidemeisterOneEquiv
      ((empty.isPlanar_adjoinKink_iff true true).mpr h0) 0 false ℤ 0 (-1)).toEquiv.nontrivial⟩

end Witnesses

end TauCeti
