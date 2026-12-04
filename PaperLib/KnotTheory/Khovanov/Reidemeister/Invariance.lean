module

public import TauCeti.KnotTheory.Khovanov.Homology
public import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Equivalence
import PaperLib.KnotTheory.Khovanov.Reidemeister.AdjoinCircle
import PaperLib.KnotTheory.Khovanov.Reidemeister.MoveOne
import PaperLib.KnotTheory.Khovanov.Reidemeister.MoveTwo
import PaperLib.KnotTheory.Khovanov.Reidemeister.MoveTwoCircle
import PaperLib.KnotTheory.Khovanov.Reidemeister.MoveThree
import TauCeti.KnotTheory.Khovanov.Resolution.Reindex
import TauCeti.KnotTheory.PDCode.ClaspInsertion.Planar
import TauCeti.KnotTheory.PDCode.Oriented.ClaspInsertion
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Circle.Basic
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.One.Basic
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Three.Basic
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Two.Basic
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Two.Circles
import TauCeti.KnotTheory.PDCode.Reidemeister.Circle
import TauCeti.KnotTheory.PDCode.Reidemeister.One.Planar
import TauCeti.KnotTheory.PDCode.Reidemeister.Three.Planar
import TauCeti.KnotTheory.PDCode.Reidemeister.Two.Basic
import TauCeti.KnotTheory.PDCode.Reidemeister.Two.Circles
import TauCeti.KnotTheory.PDCode.RotateCrossing

/-!
# Reidemeister Invariance of Khovanov Homology

This module assembles the chain-homotopy equivalences for Reidemeister moves I, II, and III
(together with crossing relabelling and slot rotation) to prove Khovanov's Reidemeister invariance
theorem for `TauCeti.OrientedPDCode.khovanovHomology` over every commutative ring `R`.

## References

- M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. **101** (2000),
  no. 3, 359–426, Theorem 1.
- D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*, Algebr. Geom. Topol.
  **2** (2002), 337–370, Theorem 1 & §3.5.
- D. Bar-Natan, *Fast Khovanov homology computations*, J. Knot Theory Ramifications **16**
  (2007), no. 3, 243–255, Lemma 4.2.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex
open TauCeti

namespace PaperLib.KhovanovReidemeister

universe u

/-! ### 1. Homology isomorphisms from homotopy equivalences -/

private def bracketHomologyIsoOfHomotopy {R : Type u} [CommRing R]
    {K L : CochainComplex (ModuleCat.{u} R) ℤ}
    (e : (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).obj K ≅
      (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).obj L) (p : ℤ) :
    K.homology p ≅ L.homology p :=
  ((HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} R) (.up ℤ) p).app K).symm ≪≫
    (HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) p).mapIso e ≪≫
    (HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} R) (.up ℤ) p).app L

private def bracketHomologyIsoOfHomotopyShift {R : Type u} [CommRing R]
    {K L : CochainComplex (ModuleCat.{u} R) ℤ}
    (e : (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).obj (K⟦(1 : ℤ)⟧) ≅
      (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).obj L) (p : ℤ) :
    K.homology (p + 1) ≅ L.homology p :=
  ((CochainComplex.ShiftSequence.shiftIso (ModuleCat.{u} R) (1 : ℤ) p (p + 1) (by omega)).app
    K).symm ≪≫ bracketHomologyIsoOfHomotopy e p

private def bracketHomologyCongr {n : ℕ} {P Q : PDCode n} (hP : P.IsPlanar) (hQ : Q.IsPlanar)
    (hPQ : P = Q) (R : Type u) [CommRing R] {k₁ k₂ a₁ a₂ : ℤ} (hk : k₁ = k₂) (ha : a₁ = a₂) :
    (P.khovanovBracket hP R k₁).homology a₁ ≅ (Q.khovanovBracket hQ R k₂).homology a₂ :=
  eqToIso (by subst hPQ hk ha; rfl)

/-! ### 2. Preservation of planarity under Reidemeister equivalence -/

/-- Every generating Reidemeister move preserves planarity of the underlying unoriented diagram. -/
theorem isPlanar_iff_of_isReidemeisterMove {x y : Σ n, OrientedPDCode n}
    (h : OrientedPDCode.IsReidemeisterMove x y) :
    x.2.toPDCode.IsPlanar ↔ y.2.toPDCode.IsPlanar := by
  cases h with
  | relabel D half cross =>
    rw [OrientedPDCode.relabel_toPDCode, PDCode.isPlanar_relabel]
  | rotateCrossing D i =>
    rw [OrientedPDCode.toPDCode_rotateCrossing, PDCode.isPlanar_rotateCrossing]
  | reidemeisterOne D h b =>
    rw [OrientedPDCode.toPDCode_reidemeisterOne, PDCode.isPlanar_reidemeisterOne]
  | adjoinKink D o b =>
    rw [OrientedPDCode.toPDCode_adjoinCircle, OrientedPDCode.toPDCode_adjoinKink,
      isPlanar_adjoinCircle, PDCode.isPlanar_adjoinKink_iff]
  | insertClasp D p q b hqp hqe hpq =>
    rw [OrientedPDCode.toPDCode_insertClasp,
      PDCode.isPlanar_insertClasp_iff_face_eq_or_not_mem_orbit]
    exact ⟨fun hD ↦ ⟨hD, hpq⟩, fun hD ↦ hD.1⟩
  | insertCircleClasp D p o b =>
    rw [OrientedPDCode.toPDCode_adjoinCircle, OrientedPDCode.toPDCode_insertCircleClasp,
      isPlanar_adjoinCircle, PDCode.isPlanar_insertCircleClasp_iff]
  | adjoinTwoCircleClasp D o₁ o₂ b =>
    rw [OrientedPDCode.toPDCode_adjoinCircle, OrientedPDCode.toPDCode_adjoinCircle,
      OrientedPDCode.toPDCode_adjoinTwoCircleClasp, isPlanar_adjoinCircle,
      isPlanar_adjoinCircle, PDCode.isPlanar_adjoinTwoCircleClasp]
  | reidemeisterThree D c ht =>
    rw [OrientedPDCode.toPDCode_reidemeisterThree,
      PDCode.isPlanar_reidemeisterThree_iff D.toPDCode c ht.arcs]

/-- Reidemeister equivalence preserves planarity of the underlying unoriented diagram. -/
theorem isPlanar_iff_of_reidemeisterEquiv {n m : ℕ} {D : OrientedPDCode n} {D' : OrientedPDCode m}
    (h : D.ReidemeisterEquiv D') : D.toPDCode.IsPlanar ↔ D'.toPDCode.IsPlanar :=
  h.induction
    (motive := fun x y ↦ x.2.toPDCode.IsPlanar ↔ y.2.toPDCode.IsPlanar)
    (fun hmove ↦ isPlanar_iff_of_isReidemeisterMove hmove)
    (fun _ ↦ Iff.rfl)
    (fun _ ih ↦ ih.symm)
    (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)

/-! ### 3. Khovanov homology invariance under generating Reidemeister moves -/

private def khovanovHomologyIso_of_bracketHomotopyIso {n m : ℕ}
    {D : OrientedPDCode n} {D' : OrientedPDCode m}
    (hD : D.toPDCode.IsPlanar) (hD' : D'.toPDCode.IsPlanar) (R : Type u) [CommRing R] (i j : ℤ)
    {P : PDCode n} {Q : PDCode m} (hP : P.IsPlanar) (hQ : Q.IsPlanar)
    (hDP : D.toPDCode = P) (hDQ : D'.toPDCode = Q)
    {k₁ k₂ a : ℤ}
    (hk₁ : j - D.positiveCrossingCount + 2 * D.negativeCrossingCount = k₁)
    (hk₂ : j - D'.positiveCrossingCount + 2 * D'.negativeCrossingCount = k₂)
    (ha₁ : i + D.negativeCrossingCount = a) (ha₂ : i + D'.negativeCrossingCount = a)
    (e : (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).obj (P.khovanovBracket hP R k₁) ≅
      (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).obj (Q.khovanovBracket hQ R k₂)) :
    D.khovanovHomology hD R i j ≅ D'.khovanovHomology hD' R i j :=
  D.khovanovHomologyBracketIso hD R i j ≪≫
    bracketHomologyCongr hD hP hDP R hk₁ ha₁ ≪≫
    bracketHomologyIsoOfHomotopy e a ≪≫
    bracketHomologyCongr hQ hD' hDQ.symm R hk₂.symm ha₂.symm ≪≫
    (D'.khovanovHomologyBracketIso hD' R i j).symm

private def khovanovHomologyIso_of_bracketHomotopyShiftIso {n m : ℕ}
    {D : OrientedPDCode n} {D' : OrientedPDCode m}
    (hD : D.toPDCode.IsPlanar) (hD' : D'.toPDCode.IsPlanar) (R : Type u) [CommRing R] (i j : ℤ)
    {P : PDCode n} {Q : PDCode m} (hP : P.IsPlanar) (hQ : Q.IsPlanar)
    (hDP : D.toPDCode = P) (hDQ : D'.toPDCode = Q)
    {k₁ k₂ a : ℤ}
    (hk₁ : j - D.positiveCrossingCount + 2 * D.negativeCrossingCount = k₁)
    (hk₂ : j - D'.positiveCrossingCount + 2 * D'.negativeCrossingCount = k₂)
    (ha₁ : i + D.negativeCrossingCount = a) (ha₂ : i + D'.negativeCrossingCount = a + 1)
    (e : (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).obj
        ((Q.khovanovBracket hQ R k₂)⟦(1 : ℤ)⟧) ≅
      (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).obj (P.khovanovBracket hP R k₁)) :
    D.khovanovHomology hD R i j ≅ D'.khovanovHomology hD' R i j :=
  D.khovanovHomologyBracketIso hD R i j ≪≫
    bracketHomologyCongr hD hP hDP R hk₁ ha₁ ≪≫
    (bracketHomologyIsoOfHomotopyShift e a).symm ≪≫
    bracketHomologyCongr hQ hD' hDQ.symm R hk₂.symm ha₂.symm ≪≫
    (D'.khovanovHomologyBracketIso hD' R i j).symm

private theorem khovanovHomology_of_isReidemeisterMove {x y : Σ n, OrientedPDCode n}
    (h : OrientedPDCode.IsReidemeisterMove x y)
    (hx : x.2.toPDCode.IsPlanar) (hy : y.2.toPDCode.IsPlanar)
    (R : Type u) [CommRing R] (i j : ℤ) :
    Nonempty ((x.2.khovanovHomology hx R i j) ≃ₗ[R] (y.2.khovanovHomology hy R i j)) := by
  cases h with
  | relabel D half cross =>
    have hmn : Fintype.card (Fin _) = Fintype.card (Fin _) := Fintype.card_congr cross
    simp only [Fintype.card_fin] at hmn
    have hsum₁ := D.positiveCrossingCount_add_negativeCrossingCount
    have hsum₂ := (D.relabel half cross).positiveCrossingCount_add_negativeCrossingCount
    have hw₁ := D.writhe_eq_positiveCrossingCount_sub_negativeCrossingCount
    have hw₂ := (D.relabel half cross).writhe_eq_positiveCrossingCount_sub_negativeCrossingCount
    have hw : (D.relabel half cross).writhe = D.writhe := D.writhe_relabel half cross
    have hP' : (D.toPDCode.relabel half cross).IsPlanar :=
      (PDCode.isPlanar_relabel D.toPDCode half cross).mpr hx
    let k : ℤ := j - D.positiveCrossingCount + 2 * D.negativeCrossingCount
    let eB := (PDCode.ResolutionEquiv.relabel D.toPDCode half cross).khovanovBracketIso hx hP' R
    let eK : D.toPDCode.khovanovBracket hx R k ≅ (D.toPDCode.relabel half cross).khovanovBracket
        hP' R k :=
      { hom := eB.hom k
        inv := eB.inv k
        hom_inv_id := congrFun eB.hom_inv_id k
        inv_hom_id := congrFun eB.inv_hom_id k }
    exact ⟨(khovanovHomologyIso_of_bracketHomotopyIso hx hy R i j hx hP' rfl
      (D.relabel_toPDCode half cross) (k₁ := k) (k₂ := k) rfl (by dsimp only [k]; omega)
      rfl (by dsimp only; omega)
      ((HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).mapIso eK)).toLinearEquiv⟩
  | rotateCrossing D cr =>
    have hsum₁ := D.positiveCrossingCount_add_negativeCrossingCount
    have hsum₂ := (D.rotateCrossing cr).positiveCrossingCount_add_negativeCrossingCount
    have hw₁ := D.writhe_eq_positiveCrossingCount_sub_negativeCrossingCount
    have hw₂ := (D.rotateCrossing cr).writhe_eq_positiveCrossingCount_sub_negativeCrossingCount
    have hw : (D.rotateCrossing cr).writhe = D.writhe := D.writhe_rotateCrossing cr
    have hP' : (D.toPDCode.rotateCrossing cr).IsPlanar :=
      (PDCode.isPlanar_rotateCrossing D.toPDCode cr).mpr hx
    let k : ℤ := j - D.positiveCrossingCount + 2 * D.negativeCrossingCount
    let eB := (PDCode.ResolutionEquiv.rotateCrossing D.toPDCode cr).khovanovBracketIso hx hP' R
    let eK : D.toPDCode.khovanovBracket hx R k ≅ (D.toPDCode.rotateCrossing cr).khovanovBracket
        hP' R k :=
      { hom := eB.hom k
        inv := eB.inv k
        hom_inv_id := congrFun eB.hom_inv_id k
        inv_hom_id := congrFun eB.inv_hom_id k }
    exact ⟨(khovanovHomologyIso_of_bracketHomotopyIso hx hy R i j hx hP' rfl
      (D.toPDCode_rotateCrossing cr) (k₁ := k) (k₂ := k) rfl (by dsimp only [k]; omega)
      rfl (by dsimp only; omega)
      ((HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).mapIso eK)).toLinearEquiv⟩
  | reidemeisterOne D h b =>
    have hsum₁ := D.positiveCrossingCount_add_negativeCrossingCount
    have hsum₂ := (D.reidemeisterOne h b).positiveCrossingCount_add_negativeCrossingCount
    have hw₁ := D.writhe_eq_positiveCrossingCount_sub_negativeCrossingCount
    have hw₂ := (D.reidemeisterOne h b).writhe_eq_positiveCrossingCount_sub_negativeCrossingCount
    have hw := D.writhe_reidemeisterOne h b
    cases b with
    | true =>
      let k' : ℤ := j - (D.reidemeisterOne h true).positiveCrossingCount +
        2 * (D.reidemeisterOne h true).negativeCrossingCount
      exact ⟨(khovanovHomologyIso_of_bracketHomotopyIso hx hy R i j hx
        ((D.toPDCode.isPlanar_reidemeisterOne h true).mpr hx) rfl
        (D.toPDCode_reidemeisterOne h true)
        (by dsimp only; simp only [↓reduceIte] at hw; omega) rfl rfl
        (by dsimp only; simp only [↓reduceIte] at hw; omega)
        (reidemeisterOneBracketHomotopyIsoTrue D.toPDCode h hx R k').symm).toLinearEquiv⟩
    | false =>
      let k' : ℤ := j - (D.reidemeisterOne h false).positiveCrossingCount +
        2 * (D.reidemeisterOne h false).negativeCrossingCount
      exact ⟨(khovanovHomologyIso_of_bracketHomotopyShiftIso hx hy R i j hx
        ((D.toPDCode.isPlanar_reidemeisterOne h false).mpr hx) rfl
        (D.toPDCode_reidemeisterOne h false)
        (by dsimp only; simp only [Bool.false_eq_true, ↓reduceIte] at hw; omega) rfl rfl
        (by dsimp only; simp only [Bool.false_eq_true, ↓reduceIte] at hw; omega)
        (reidemeisterOneBracketHomotopyIsoFalse D.toPDCode h hx R k')).toLinearEquiv⟩
  | adjoinKink D o b =>
    have hsum₁ := (D.adjoinCircle o).positiveCrossingCount_add_negativeCrossingCount
    have hsum₂ := (D.adjoinKink o b).positiveCrossingCount_add_negativeCrossingCount
    have hw₁ := (D.adjoinCircle o).writhe_eq_positiveCrossingCount_sub_negativeCrossingCount
    have hw₂ := (D.adjoinKink o b).writhe_eq_positiveCrossingCount_sub_negativeCrossingCount
    have hw0 := D.writhe_adjoinCircle o
    have hw := D.writhe_adjoinKink o b
    have hD0 : D.toPDCode.IsPlanar :=
      (isPlanar_adjoinCircle D.toPDCode).mp
        (by simpa [OrientedPDCode.toPDCode_adjoinCircle] using hx)
    cases b with
    | true =>
      let k' : ℤ := j - (D.adjoinKink o true).positiveCrossingCount +
        2 * (D.adjoinKink o true).negativeCrossingCount
      exact ⟨(khovanovHomologyIso_of_bracketHomotopyIso hx hy R i j
        ((isPlanar_adjoinCircle D.toPDCode).mpr hD0)
        ((PDCode.isPlanar_adjoinKink_iff D.toPDCode true).mpr hD0)
        (D.toPDCode_adjoinCircle o) (D.toPDCode_adjoinKink o true)
        (by dsimp only; simp only [↓reduceIte] at hw; omega) rfl rfl
        (by dsimp only; simp only [↓reduceIte] at hw; omega)
        (adjoinKinkBracketHomotopyIsoTrue D.toPDCode hD0 R k').symm).toLinearEquiv⟩
    | false =>
      let k' : ℤ := j - (D.adjoinKink o false).positiveCrossingCount +
        2 * (D.adjoinKink o false).negativeCrossingCount
      exact ⟨(khovanovHomologyIso_of_bracketHomotopyShiftIso hx hy R i j
        ((isPlanar_adjoinCircle D.toPDCode).mpr hD0)
        ((PDCode.isPlanar_adjoinKink_iff D.toPDCode false).mpr hD0)
        (D.toPDCode_adjoinCircle o) (D.toPDCode_adjoinKink o false)
        (by dsimp only; simp only [Bool.false_eq_true, ↓reduceIte] at hw; omega) rfl rfl
        (by dsimp only; simp only [Bool.false_eq_true, ↓reduceIte] at hw; omega)
        (adjoinKinkBracketHomotopyIsoFalse D.toPDCode hD0 R k')).toLinearEquiv⟩
  | insertClasp D p q b hqp hqe hpq =>
    have hsum₁ := D.positiveCrossingCount_add_negativeCrossingCount
    have hsum₂ := (D.insertClasp p q b hqp hqe).positiveCrossingCount_add_negativeCrossingCount
    have hw₁ := D.writhe_eq_positiveCrossingCount_sub_negativeCrossingCount
    have hw₂ :=
      (D.insertClasp p q b hqp hqe).writhe_eq_positiveCrossingCount_sub_negativeCrossingCount
    have hw := D.writhe_insertClasp p q b hqp hqe
    have hQ : (D.toPDCode.insertClasp p q b hqp hqe).IsPlanar :=
      (PDCode.isPlanar_insertClasp_iff_face_eq_or_not_mem_orbit D.toPDCode p q b hqp hqe).mpr
        ⟨hx, hpq⟩
    let k' : ℤ := j - (D.insertClasp p q b hqp hqe).positiveCrossingCount +
      2 * (D.insertClasp p q b hqp hqe).negativeCrossingCount
    exact ⟨(khovanovHomologyIso_of_bracketHomotopyShiftIso hx hy R i j hx hQ rfl
      (D.toPDCode_insertClasp p q b hqp hqe) (by dsimp only; omega) rfl rfl (by dsimp only; omega)
      (insertClaspBracketHomotopyIso D.toPDCode p q b hqp hqe hx hQ R k')).toLinearEquiv⟩
  | insertCircleClasp D p o b =>
    have hsum₁ := (D.adjoinCircle o).positiveCrossingCount_add_negativeCrossingCount
    have hsum₂ := (D.insertCircleClasp p o b).positiveCrossingCount_add_negativeCrossingCount
    have hw₁ := (D.adjoinCircle o).writhe_eq_positiveCrossingCount_sub_negativeCrossingCount
    have hw₂ :=
      (D.insertCircleClasp p o b).writhe_eq_positiveCrossingCount_sub_negativeCrossingCount
    have hw0 := D.writhe_adjoinCircle o
    have hw := D.writhe_insertCircleClasp p o b
    have hD0 : D.toPDCode.IsPlanar :=
      (isPlanar_adjoinCircle D.toPDCode).mp
        (by simpa [OrientedPDCode.toPDCode_adjoinCircle] using hx)
    have hQ : (D.toPDCode.insertCircleClasp p b).IsPlanar :=
      (PDCode.isPlanar_insertCircleClasp_iff D.toPDCode p b).mpr hD0
    let k' : ℤ := j - (D.insertCircleClasp p o b).positiveCrossingCount +
      2 * (D.insertCircleClasp p o b).negativeCrossingCount
    exact ⟨(khovanovHomologyIso_of_bracketHomotopyShiftIso hx hy R i j
      ((isPlanar_adjoinCircle D.toPDCode).mpr hD0) hQ
      (D.toPDCode_adjoinCircle o) (D.toPDCode_insertCircleClasp p o b)
      (by dsimp only; omega) rfl rfl (by dsimp only; omega)
      (insertCircleClaspBracketHomotopyIso D.toPDCode p b hD0 hQ R k')).toLinearEquiv⟩
  | adjoinTwoCircleClasp D o₁ o₂ b =>
    have hsum₁ :=
      ((D.adjoinCircle o₁).adjoinCircle o₂).positiveCrossingCount_add_negativeCrossingCount
    have hsum₂ := (D.adjoinTwoCircleClasp o₁ o₂ b).positiveCrossingCount_add_negativeCrossingCount
    have hw₁ := ((D.adjoinCircle o₁).adjoinCircle
      o₂).writhe_eq_positiveCrossingCount_sub_negativeCrossingCount
    have hw₂ :=
      (D.adjoinTwoCircleClasp o₁ o₂ b).writhe_eq_positiveCrossingCount_sub_negativeCrossingCount
    have hw0 := (D.adjoinCircle o₁).writhe_adjoinCircle o₂
    have hw0' := D.writhe_adjoinCircle o₁
    have hw := D.writhe_adjoinTwoCircleClasp o₁ o₂ b
    have hD0 : D.toPDCode.IsPlanar :=
      (isPlanar_adjoinCircle D.toPDCode).mp <|
        (isPlanar_adjoinCircle D.toPDCode.adjoinCircle).mp <| by
          simpa [OrientedPDCode.toPDCode_adjoinCircle] using hx
    have hQ : (D.toPDCode.adjoinTwoCircleClasp b).IsPlanar :=
      (PDCode.isPlanar_adjoinTwoCircleClasp D.toPDCode b).mpr hD0
    let k' : ℤ := j - (D.adjoinTwoCircleClasp o₁ o₂ b).positiveCrossingCount +
      2 * (D.adjoinTwoCircleClasp o₁ o₂ b).negativeCrossingCount
    exact ⟨(khovanovHomologyIso_of_bracketHomotopyShiftIso hx hy R i j
      ((isPlanar_adjoinCircle _).mpr ((isPlanar_adjoinCircle D.toPDCode).mpr hD0)) hQ
      (by simp [OrientedPDCode.toPDCode_adjoinCircle])
      (D.toPDCode_adjoinTwoCircleClasp o₁ o₂ b) (by dsimp only; omega) rfl rfl
      (by dsimp only; omega)
      (adjoinTwoCircleClaspBracketHomotopyIso D.toPDCode b hD0 hQ R k')).toLinearEquiv⟩
  | reidemeisterThree D c ht =>
    have hsum₁ := D.positiveCrossingCount_add_negativeCrossingCount
    have hsum₂ := (D.reidemeisterThree c).positiveCrossingCount_add_negativeCrossingCount
    have hw₁ := D.writhe_eq_positiveCrossingCount_sub_negativeCrossingCount
    have hw₂ := (D.reidemeisterThree c).writhe_eq_positiveCrossingCount_sub_negativeCrossingCount
    have hw := D.writhe_reidemeisterThree c ht.arcs
    let k : ℤ := j - D.positiveCrossingCount + 2 * D.negativeCrossingCount
    exact ⟨(khovanovHomologyIso_of_bracketHomotopyIso hx hy R i j hx
      ((PDCode.isPlanar_reidemeisterThree_iff D.toPDCode c ht.arcs).mpr hx) rfl
      (D.toPDCode_reidemeisterThree c) rfl (by dsimp only; omega) rfl (by dsimp only; omega)
      (reidemeisterThreeBracketHomotopyIso D.toPDCode hx c ht R k)).toLinearEquiv⟩

/-! ### 4. Main Reidemeister invariance theorem -/

/-- **Reidemeister invariance of Khovanov homology** (Khovanov 2000, Theorem 1; Bar-Natan 2002,
Theorem 1): if two planar oriented link diagrams `D` and `D'` are Reidemeister equivalent, then
their Khovanov homology modules `Khⁱʲ(D; R)` and `Khⁱʲ(D'; R)` are `R`-linearly isomorphic in
every bidegree `(i, j)` over every commutative ring `R`. -/
theorem khovanovHomology_reidemeisterEquiv {n m : ℕ}
    {D : OrientedPDCode n} {D' : OrientedPDCode m}
    (hD : D.toPDCode.IsPlanar) (hD' : D'.toPDCode.IsPlanar)
    (h : D.ReidemeisterEquiv D') (R : Type u) [CommRing R] (i j : ℤ) :
    Nonempty ((D.khovanovHomology hD R i j) ≃ₗ[R] (D'.khovanovHomology hD' R i j)) :=
  (h.induction
    (motive := fun x y ↦ ∀ (hx : x.2.toPDCode.IsPlanar) (hy : y.2.toPDCode.IsPlanar),
      Nonempty ((x.2.khovanovHomology hx R i j) ≃ₗ[R] (y.2.khovanovHomology hy R i j)))
    (fun hmove hx hy ↦ khovanovHomology_of_isReidemeisterMove hmove hx hy R i j)
    (fun _ _ _ ↦ ⟨LinearEquiv.refl R _⟩)
    (fun _ ih hx hy ↦ (ih hy hx).map LinearEquiv.symm)
    (fun hxy _ ih₁ ih₂ hx hz ↦
      have hy := (isPlanar_iff_of_reidemeisterEquiv hxy).mp hx
      (ih₁ hx hy).elim fun e₁ ↦ (ih₂ hy hz).elim fun e₂ ↦ ⟨e₁.trans e₂⟩))
    hD hD'

end PaperLib.KhovanovReidemeister

end

end
