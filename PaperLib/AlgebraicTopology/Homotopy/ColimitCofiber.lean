/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Comma
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated

import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Algebra.Homology.Periodic.Triangulated
import TauCeti.Algebra.Homology.Semisimple
import TauCeti.Algebra.Homology.ShortComplex.Colimit

/-!
# Cofibration Sequences of Sequential Colimits in Pretriangulated Categories

Let $\mathcal{C}$ be a pretriangulated category admitting sequential colimits (colimits of shape
$\mathbb{N}$), equipped with a functorial mapping cone `cone : Arrow C ⥤ C`, canonical inclusion
`inr : Arrow.rightFunc ⟶ cone`, and connecting morphism
`δ : cone ⟶ Arrow.leftFunc ⋙ shiftFunctor C (1 : ℤ)` producing distinguished triangles
$X \xrightarrow{g} Y \xrightarrow{\mathrm{inr}(g)} \mathrm{cone}(g) \xrightarrow{\delta(g)} X[1]$
for every morphism $g$ in $\mathcal{C}$.

Assuming both `shiftFunctor C (1 : ℤ)` and `cone` preserve sequential colimits, we define the
iterated cone-arrow endofunctor `PaperLib.CategoryTheory.Pretriangulated.coneArrow cone inr`
sending $g : X \to Y$ to $\mathrm{inr}(g) : Y \to \mathrm{cone}(g)$, prove that it preserves
sequential colimits
(`PaperLib.CategoryTheory.Pretriangulated.instPreservesColimitsOfShapeNatConeArrow`), and prove
that for any $\mathbb{N}$-indexed diagram of arrows $f_n : E_n \to F_n$ with a compatible natural
isomorphism $E_n[1] \cong \mathrm{cone}(i_n)$ intertwining $\delta(i_n)$ with $-f_n[1]$, the
colimit arrow $u = \varinjlim f_n : E \to F$ fits into a distinguished triangle
$F \xrightarrow{i} \mathrm{cone}(u) \xrightarrow{j} E[1] \xrightarrow{-u[1]} F[1]$
(`PaperLib.CategoryTheory.Pretriangulated.colimit_cofibration_distinguished`).

We also verify joint satisfiability of the full hypothesis bundle via a nontrivial active witness
in the $1$-periodic homotopy category of $\mathbb{Q}$-vector spaces
`HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up (ZMod 1))`
(`PaperLib.CategoryTheory.Pretriangulated.exists_nontrivial_colimit_cofibration_distinguished`).
All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.CategoryTheory.Pretriangulated.coneArrow`: endofunctor `Arrow C ⥤ Arrow C` sending an
  arrow `g` to its cone inclusion `inr.app g : g.right ⟶ cone.obj g`.

## Main results

* `PaperLib.CategoryTheory.Pretriangulated.coneArrow_obj`,
  `PaperLib.CategoryTheory.Pretriangulated.coneArrow_map_left`,
  `PaperLib.CategoryTheory.Pretriangulated.coneArrow_map_right`: `@[simp, grind =]`
  characterization of `coneArrow`.
* `PaperLib.CategoryTheory.Pretriangulated.instPreservesColimitsOfShapeNatConeArrow`:
  `coneArrow cone inr` preserves sequential colimits whenever `cone` does.
* `PaperLib.CategoryTheory.Pretriangulated.colimit_cofibration_distinguished`: cofibration sequence
  of a sequential colimit of morphisms in a pretriangulated category.
* `PaperLib.CategoryTheory.Pretriangulated.exists_nontrivial_colimit_cofibration_distinguished`:
  active nontrivial witness instantiating the full hypothesis bundle of
  `colimit_cofibration_distinguished`.

## References

* Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics **38**, Cambridge University Press (1994), Chapter 10, Exercise 10.2.3,
  ISBN 0-521-43500-5, doi:10.1017/CBO9781139644136, MR1269324.

## Tags

pretriangulated category, cofibration sequence, mapping cone, sequential colimit
-/

public section

noncomputable section

namespace PaperLib.CategoryTheory.Pretriangulated

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Pretriangulated

section ConeArrow

variable {C : Type*} [Category C]

/-- Given a functorial mapping cone `cone : Arrow C ⥤ C` and canonical inclusion
`inr : Arrow.rightFunc ⟶ cone`, `coneArrow cone inr` sends each morphism `g : X ⟶ Y` to
`inr.app g : Y ⟶ cone.obj g`. -/
@[expose] def coneArrow (cone : Arrow C ⥤ C) (inr : Arrow.rightFunc ⟶ cone) :
    Arrow C ⥤ Arrow C where
  obj g := Arrow.mk (inr.app g)
  map {g₁ g₂} φ := Arrow.homMk φ.right (cone.map φ) (inr.naturality φ)
  map_id g := by ext <;> simp
  map_comp φ ψ := by ext <;> simp

/-- On objects, `coneArrow cone inr` sends `g` to the arrow `inr.app g : g.right ⟶ cone.obj g`. -/
@[simp, grind =]
theorem coneArrow_obj (cone : Arrow C ⥤ C) (inr : Arrow.rightFunc ⟶ cone) (g : Arrow C) :
    (coneArrow cone inr).obj g = Arrow.mk (inr.app g) :=
  rfl

/-- On morphisms, the left component of `(coneArrow cone inr).map φ` is `φ.right`. -/
@[simp, grind =]
theorem coneArrow_map_left (cone : Arrow C ⥤ C) (inr : Arrow.rightFunc ⟶ cone)
    {g₁ g₂ : Arrow C} (φ : g₁ ⟶ g₂) :
    ((coneArrow cone inr).map φ).left = φ.right :=
  rfl

/-- On morphisms, the right component of `(coneArrow cone inr).map φ` is `cone.map φ`. -/
@[simp, grind =]
theorem coneArrow_map_right (cone : Arrow C ⥤ C) (inr : Arrow.rightFunc ⟶ cone)
    {g₁ g₂ : Arrow C} (φ : g₁ ⟶ g₂) :
    ((coneArrow cone inr).map φ).right = cone.map φ :=
  rfl

/-- If the mapping cone functor `cone : Arrow C ⥤ C` preserves sequential colimits, then so does
the cone-arrow endofunctor `coneArrow cone inr : Arrow C ⥤ Arrow C`. -/
instance instPreservesColimitsOfShapeNatConeArrow [HasColimitsOfShape ℕ C] (cone : Arrow C ⥤ C)
    (inr : Arrow.rightFunc ⟶ cone) [PreservesColimitsOfShape ℕ cone] :
    PreservesColimitsOfShape ℕ (coneArrow cone inr) where
  preservesColimit {K} := ⟨fun {c} hc ↦ ⟨Comma.fstSndJointlyReflectColimit
    (F := K ⋙ coneArrow cone inr) (c := (coneArrow cone inr).mapCocone c)
    (isColimitOfPreserves (K := K) Arrow.rightFunc hc)
    (isColimitOfPreserves (K := K) cone hc)⟩⟩

end ConeArrow

section ColimitCofibration

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasColimitsOfShape ℕ C]

/-- **Cofibration sequence of a sequential colimit.** Let $f_n : E_n \to F_n$ be a sequential
diagram of morphisms in a pretriangulated category with sequential colimit $u = \varinjlim f_n :
E \to F$. If suspension `[1]` and the functorial cone `cone` preserve sequential colimits, and
$E_n[1] \cong \mathrm{cone}(i_n)$ compatibly in $n$ intertwining $\delta(i_n)$ with $-f_n[1]$,
then $F \xrightarrow{i} \mathrm{cone}(u) \xrightarrow{j} E[1] \xrightarrow{-u[1]} F[1]$ is a
distinguished triangle. -/
theorem colimit_cofibration_distinguished
    (cone : Arrow C ⥤ C) (inr : Arrow.rightFunc ⟶ cone)
    (δ : cone ⟶ Arrow.leftFunc ⋙ shiftFunctor C (1 : ℤ))
    (h_cone : ∀ g : Arrow C, Triangle.mk g.hom (inr.app g) (δ.app g) ∈ distTriang C)
    [PreservesColimitsOfShape ℕ (shiftFunctor C (1 : ℤ))]
    [PreservesColimitsOfShape ℕ cone]
    (f : ℕ ⥤ Arrow C)
    (e : f ⋙ Arrow.leftFunc ⋙ shiftFunctor C (1 : ℤ) ≅ f ⋙ coneArrow cone inr ⋙ cone)
    (he : ∀ n : ℕ, e.hom.app n ≫ δ.app ((coneArrow cone inr).obj (f.obj n)) =
      -((f.obj n).hom⟦(1 : ℤ)⟧')) :
    let E : C := (colimit f).left
    let F : C := (colimit f).right
    let u : E ⟶ F := (colimit f).hom
    let i : F ⟶ cone.obj (colimit f) := inr.app (colimit f)
    let α : E⟦(1 : ℤ)⟧ ≅ cone.obj ((coneArrow cone inr).obj (colimit f)) :=
      preservesColimitIso (Arrow.leftFunc ⋙ shiftFunctor C (1 : ℤ)) f ≪≫
        HasColimit.isoOfNatIso e ≪≫
        (preservesColimitIso (coneArrow cone inr ⋙ cone) f).symm
    let j : cone.obj (colimit f) ⟶ E⟦(1 : ℤ)⟧ :=
      inr.app ((coneArrow cone inr).obj (colimit f)) ≫ α.inv
    Triangle.mk i j (-u⟦(1 : ℤ)⟧') ∈ distTriang C := by
  intro E F u i α j
  -- Step 1: Transport the cone triangle at `inr (colimit f)` along `α`.
  refine isomorphic_distinguished _ (h_cone ((coneArrow cone inr).obj (colimit f))) _ ?_
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) α
    (by
      change i ≫ 𝟙 (cone.obj (colimit f)) = 𝟙 F ≫ i
      rw [Category.comp_id, Category.id_comp])
    (by
      change (inr.app ((coneArrow cone inr).obj (colimit f)) ≫ α.inv) ≫ α.hom =
        𝟙 (Arrow.rightFunc.obj ((coneArrow cone inr).obj (colimit f))) ≫
          inr.app ((coneArrow cone inr).obj (colimit f))
      rw [Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]) ?_
  -- Step 2: Check compatibility of connecting morphisms on colimit legs.
  change (-u⟦(1 : ℤ)⟧') ≫ (𝟙 F)⟦(1 : ℤ)⟧' =
    (α.hom ≫ δ.app ((coneArrow cone inr).obj (colimit f)) : E⟦(1 : ℤ)⟧ ⟶ F⟦(1 : ℤ)⟧)
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  suffices h3 : α.hom ≫ δ.app ((coneArrow cone inr).obj (colimit f)) =
      (show E⟦(1 : ℤ)⟧ ⟶ (Arrow.leftFunc ⋙ shiftFunctor C (1 : ℤ)).obj
        ((coneArrow cone inr).obj (colimit f)) from -u⟦(1 : ℤ)⟧') from h3.symm
  rw [← cancel_epi (preservesColimitIso (Arrow.leftFunc ⋙ shiftFunctor C (1 : ℤ)) f).inv]
  apply colimit.hom_ext
  intro n
  have h1 : colimit.ι (f ⋙ Arrow.leftFunc ⋙ shiftFunctor C (1 : ℤ)) n ≫
      (preservesColimitIso (Arrow.leftFunc ⋙ shiftFunctor C (1 : ℤ)) f).inv ≫
        α.hom ≫ δ.app ((coneArrow cone inr).obj (colimit f)) =
      e.hom.app n ≫ (coneArrow cone inr ⋙ cone).map (colimit.ι f n) ≫
        δ.app ((coneArrow cone inr).obj (colimit f)) := by
    dsimp only [α, Iso.trans_hom, Iso.symm_hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, HasColimit.ι_isoOfNatIso_hom_assoc,
      ι_preservesColimitIso_inv_assoc]
  have h2 : (coneArrow cone inr ⋙ cone).map (colimit.ι f n) ≫
        δ.app ((coneArrow cone inr).obj (colimit f)) =
      δ.app ((coneArrow cone inr).obj (f.obj n)) ≫
        (Arrow.leftFunc ⋙ shiftFunctor C (1 : ℤ)).map ((coneArrow cone inr).map (colimit.ι f n)) :=
    δ.naturality ((coneArrow cone inr).map (colimit.ι f n))
  rw [h1, h2, ← Category.assoc, he n]
  change (-(f.obj n).hom⟦(1 : ℤ)⟧') ≫ (colimit.ι f n).right⟦(1 : ℤ)⟧' =
    colimit.ι (f ⋙ Arrow.leftFunc ⋙ shiftFunctor C (1 : ℤ)) n ≫
      (preservesColimitIso (Arrow.leftFunc ⋙ shiftFunctor C (1 : ℤ)) f).inv ≫ (-u⟦(1 : ℤ)⟧')
  rw [Preadditive.neg_comp, ← Functor.map_comp, ι_preservesColimitIso_inv_assoc]
  dsimp only [u, Functor.comp_map, Arrow.leftFunc_map]
  rw [Preadditive.comp_neg, ← Functor.map_comp]
  congr 2
  exact ((colimit.ι f n).w).symm

end ColimitCofibration

section ActiveWitness

private abbrev RatMod := ModuleCat.{0} ℚ

private abbrev RatPer := CochainComplex RatMod (ZMod 1)

private abbrev RatPerH := HomotopyCategory RatMod (ComplexShape.up (ZMod 1))

private def ratToPer : RatMod ⥤ RatPer where
  obj M := HomologicalComplex.graded (ComplexShape.up (ZMod 1)) fun _ ↦ M
  map φ :=
    { f := fun _ ↦ φ
      comm' := fun _ _ _ ↦ (Limits.comp_zero).trans Limits.zero_comp.symm }

private def ratToPerH : RatMod ⥤ RatPerH :=
  ratToPer ⋙ HomotopyCategory.quotient RatMod (ComplexShape.up (ZMod 1))

private theorem ratPer_homotopyEquiv_zeroDiff (Y : RatPer) :
    ∃ (H : RatMod), Nonempty (HomotopyEquiv (ratToPer.obj H) Y) := by
  have (i : ZMod 1) : IsSemisimpleModule ℚ (Y.X i) := {}
  obtain ⟨L, hL, ⟨e⟩⟩ := Y.exists_homotopyEquiv_d_eq_zero
  let iso : ratToPer.obj (L.X 0) ≅ L :=
    HomologicalComplex.Hom.isoOfComponents
      (fun i ↦ eqToIso (congrArg L.X (Subsingleton.elim 0 i)))
      fun i j _ ↦ by
        obtain rfl : i = 0 := Subsingleton.elim i 0
        obtain rfl : j = 0 := Subsingleton.elim j 0
        simp [ratToPer, hL 0 0]
  exact ⟨L.X 0, ⟨(HomotopyEquiv.ofIso iso).trans e.symm⟩⟩

private instance isEquivalence_ratToPerH : ratToPerH.IsEquivalence where
  faithful := ⟨fun {M N} _ _ h ↦ by
    have hc := (HomotopyCategory.homotopyOfEq _ _ h).comm 0
    have hrel : (ComplexShape.up (ZMod 1)).Rel 0 0 := Subsingleton.elim _ _
    rw [dNext_eq _ hrel, prevD_eq _ hrel] at hc
    have hd₁ : (ratToPer.obj M).d 0 0 = 0 := rfl
    have hd₂ : (ratToPer.obj N).d 0 0 = 0 := rfl
    rw [hd₁, hd₂, Limits.zero_comp, Limits.comp_zero, add_zero, zero_add] at hc
    exact hc⟩
  full := ⟨fun {_ _} f ↦ by
    obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective f
    refine ⟨g.f 0, (HomotopyCategory.quotient _ _).congr_map ?_⟩
    ext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rfl⟩
  essSurj := ⟨fun Y ↦ by
    obtain ⟨H, ⟨e⟩⟩ := ratPer_homotopyEquiv_zeroDiff Y.as
    exact ⟨H, ⟨HomotopyCategory.isoOfHomotopyEquiv e⟩⟩⟩

private def ratPerEquiv : RatMod ≌ RatPerH :=
  ratToPerH.asEquivalence

private def ratLiftIso (X : RatPerH) :
    (HomotopyCategory.quotient RatMod (ComplexShape.up (ZMod 1))).obj
      (ratToPer.obj (ratPerEquiv.inverse.obj X)) ≅ X :=
  ratPerEquiv.counitIso.app X

private theorem ratLiftIso_hom_naturality {X Y : RatPerH} (f : X ⟶ Y) :
    (HomotopyCategory.quotient RatMod (ComplexShape.up (ZMod 1))).map
        (ratToPer.map (ratPerEquiv.inverse.map f)) ≫ (ratLiftIso Y).hom =
      (ratLiftIso X).hom ≫ f :=
  ratPerEquiv.counitIso.hom.naturality f

private theorem ratLiftIso_inv_naturality {X Y : RatPerH} (f : X ⟶ Y) :
    f ≫ (ratLiftIso Y).inv =
      (ratLiftIso X).inv ≫
        (HomotopyCategory.quotient RatMod (ComplexShape.up (ZMod 1))).map
          (ratToPer.map (ratPerEquiv.inverse.map f)) :=
  ratPerEquiv.counitIso.inv.naturality f

private abbrev ratLiftPer : Arrow RatPerH ⥤ Arrow RatPer :=
  ratPerEquiv.inverse.mapArrow ⋙ ratToPer.mapArrow

@[implicit_reducible]
private def ratPerCone : Arrow RatPer ⥤ RatPer where
  obj g := HomologicalComplex.homotopyCofiber g.hom
  map {g₁ g₂} φ :=
    HomologicalComplex.homotopyCofiber.mapArrowHom g₁.hom g₂.hom (fun j ↦ ⟨j - 1, by simp⟩) φ
  map_id g := HomologicalComplex.homotopyCofiber.mapArrowHom_id g.hom _
  map_comp φ ψ := HomologicalComplex.homotopyCofiber.mapArrowHom_comp _ _ _ _ φ ψ

private def ratCone : Arrow RatPerH ⥤ RatPerH :=
  ratLiftPer ⋙ ratPerCone ⋙ HomotopyCategory.quotient RatMod (ComplexShape.up (ZMod 1))

private def ratInr : Arrow.rightFunc ⟶ ratCone where
  app g :=
    (ratLiftIso g.right).inv ≫
      (HomotopyCategory.quotient RatMod (ComplexShape.up (ZMod 1))).map
        (HomologicalComplex.homotopyCofiber.inr (ratLiftPer.obj g).hom)
  naturality g₁ g₂ φ := by
    let Q := HomotopyCategory.quotient RatMod (ComplexShape.up (ZMod 1))
    have hnat : φ.right ≫ (ratLiftIso g₂.right).inv =
        (ratLiftIso g₁.right).inv ≫ Q.map (ratLiftPer.map φ).right :=
      ratLiftIso_inv_naturality φ.right
    have hcone : HomologicalComplex.homotopyCofiber.inr (ratLiftPer.obj g₁).hom ≫
        ratPerCone.map (ratLiftPer.map φ) =
        (ratLiftPer.map φ).right ≫
          HomologicalComplex.homotopyCofiber.inr (ratLiftPer.obj g₂).hom :=
      HomologicalComplex.homotopyCofiber.inr_mapArrowHom _ _ _ _
    change φ.right ≫ (ratLiftIso g₂.right).inv ≫
        Q.map (HomologicalComplex.homotopyCofiber.inr (ratLiftPer.obj g₂).hom) =
      ((ratLiftIso g₁.right).inv ≫
        Q.map (HomologicalComplex.homotopyCofiber.inr (ratLiftPer.obj g₁).hom)) ≫
        Q.map (ratPerCone.map (ratLiftPer.map φ))
    rw [← Category.assoc, hnat, Category.assoc, ← Q.map_comp, ← hcone, Q.map_comp,
      ← Category.assoc]

private def ratDelta : ratCone ⟶ Arrow.leftFunc ⋙ shiftFunctor RatPerH (1 : ℤ) where
  app g :=
    (HomotopyCategory.quotient RatMod (ComplexShape.up (ZMod 1))).map
        (-TauCeti.PeriodicComplex.coneProjection (ratLiftPer.obj g).hom) ≫
      ((HomotopyCategory.quotient RatMod (ComplexShape.up (ZMod 1))).commShiftIso
        (1 : ℤ)).hom.app (ratLiftPer.obj g).left ≫
      (ratLiftIso g.left).hom⟦(1 : ℤ)⟧'
  naturality g₁ g₂ φ := by
    let Q := HomotopyCategory.quotient RatMod (ComplexShape.up (ZMod 1))
    have hproj : ratPerCone.map (ratLiftPer.map φ) ≫
        (-TauCeti.PeriodicComplex.coneProjection (ratLiftPer.obj g₂).hom) =
        (-TauCeti.PeriodicComplex.coneProjection (ratLiftPer.obj g₁).hom) ≫
          (ratLiftPer.map φ).left⟦(1 : ℤ)⟧' := by
      dsimp only [ratPerCone]
      rw [Preadditive.comp_neg, Preadditive.neg_comp,
        TauCeti.PeriodicComplex.mapArrowHom_comp_coneProjection]
    have hshift : Q.map ((ratLiftPer.map φ).left⟦(1 : ℤ)⟧') ≫
        (Q.commShiftIso (1 : ℤ)).hom.app (ratLiftPer.obj g₂).left =
        (Q.commShiftIso (1 : ℤ)).hom.app (ratLiftPer.obj g₁).left ≫
          (Q.map (ratLiftPer.map φ).left)⟦(1 : ℤ)⟧' :=
      (Q.commShiftIso (1 : ℤ)).hom.naturality (ratLiftPer.map φ).left
    have hcounit : Q.map (ratLiftPer.map φ).left ≫ (ratLiftIso g₂.left).hom =
        (ratLiftIso g₁.left).hom ≫ φ.left :=
      ratLiftIso_hom_naturality φ.left
    have hshift_counit : (Q.map (ratLiftPer.map φ).left)⟦(1 : ℤ)⟧' ≫
        (ratLiftIso g₂.left).hom⟦(1 : ℤ)⟧' =
        (ratLiftIso g₁.left).hom⟦(1 : ℤ)⟧' ≫ φ.left⟦(1 : ℤ)⟧' := by
      rw [← Functor.map_comp, ← Functor.map_comp, hcounit]
    have hshift' : Q.map ((ratLiftPer.map φ).left⟦(1 : ℤ)⟧') ≫
        (Q.commShiftIso (1 : ℤ)).hom.app (ratLiftPer.obj g₂).left ≫
        (ratLiftIso g₂.left).hom⟦(1 : ℤ)⟧' =
        (Q.commShiftIso (1 : ℤ)).hom.app (ratLiftPer.obj g₁).left ≫
          (Q.map (ratLiftPer.map φ).left)⟦(1 : ℤ)⟧' ≫
          (ratLiftIso g₂.left).hom⟦(1 : ℤ)⟧' := by
      rw [← Category.assoc, hshift, Category.assoc]
    change Q.map (ratPerCone.map (ratLiftPer.map φ)) ≫
        Q.map (-TauCeti.PeriodicComplex.coneProjection (ratLiftPer.obj g₂).hom) ≫
        (Q.commShiftIso (1 : ℤ)).hom.app (ratLiftPer.obj g₂).left ≫
        (ratLiftIso g₂.left).hom⟦(1 : ℤ)⟧' =
      (Q.map (-TauCeti.PeriodicComplex.coneProjection (ratLiftPer.obj g₁).hom) ≫
        (Q.commShiftIso (1 : ℤ)).hom.app (ratLiftPer.obj g₁).left ≫
        (ratLiftIso g₁.left).hom⟦(1 : ℤ)⟧') ≫ φ.left⟦(1 : ℤ)⟧'
    rw [← Q.map_comp_assoc, hproj, Q.map_comp_assoc, hshift', hshift_counit]
    simp only [Category.assoc]

private theorem ratCone_distinguished (g : Arrow RatPerH) :
    Triangle.mk g.hom (ratInr.app g) (ratDelta.app g) ∈ distTriang RatPerH := by
  refine isomorphic_distinguished _
    (TauCeti.PeriodicComplex.mappingCone_mem_distTriang (ratLiftPer.obj g).hom) _ ?_
  refine Triangle.isoMk _ _ (ratLiftIso g.left).symm
    (ratLiftIso g.right).symm (Iso.refl _) ?_ ?_ ?_
  · exact ratLiftIso_inv_naturality g.hom
  · change ((ratLiftIso g.right).inv ≫
        (HomotopyCategory.quotient RatMod (ComplexShape.up (ZMod 1))).map
          (HomologicalComplex.homotopyCofiber.inr (ratLiftPer.obj g).hom)) ≫ 𝟙 _ =
      (ratLiftIso g.right).inv ≫
        (HomotopyCategory.quotient RatMod (ComplexShape.up (ZMod 1))).map
          (HomologicalComplex.homotopyCofiber.inr (ratLiftPer.obj g).hom)
    exact Category.comp_id _
  · let Q := HomotopyCategory.quotient RatMod (ComplexShape.up (ZMod 1))
    change (Q.map (-TauCeti.PeriodicComplex.coneProjection (ratLiftPer.obj g).hom) ≫
        (Q.commShiftIso (1 : ℤ)).hom.app (ratLiftPer.obj g).left ≫
        (ratLiftIso g.left).hom⟦(1 : ℤ)⟧') ≫ (ratLiftIso g.left).inv⟦(1 : ℤ)⟧' =
      𝟙 _ ≫ Q.map (-TauCeti.PeriodicComplex.coneProjection (ratLiftPer.obj g).hom) ≫
        (Q.commShiftIso (1 : ℤ)).hom.app (ratLiftPer.obj g).left
    rw [Category.id_comp, Category.assoc, Category.assoc, ← Functor.map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id]
    exact congrArg (Q.map _ ≫ ·) (Category.comp_id _)

private theorem preservesColimitsOfShape_ratPerQuotient :
    PreservesColimitsOfShape ℕ
      (HomotopyCategory.quotient RatMod (ComplexShape.up (ZMod 1))) := by
  let Q := HomotopyCategory.quotient RatMod (ComplexShape.up (ZMod 1))
  let H₀ := HomotopyCategory.homologyFunctor RatMod (ComplexShape.up (ZMod 1)) 0
  have hcomp : ratToPer ⋙ HomologicalComplex.homologyFunctor RatMod (ComplexShape.up (ZMod 1)) 0 ≅
      𝟭 RatMod :=
    NatIso.ofComponents
      (fun M ↦
        (ShortComplex.LeftHomologyData.ofZeros ((ratToPer.obj M).sc 0) rfl rfl).homologyIso)
      (fun {M N} φ ↦ by
        have h := (ShortComplex.LeftHomologyMapData.ofZeros
          ((HomologicalComplex.shortComplexFunctor RatMod (ComplexShape.up (ZMod 1)) 0).map
            (ratToPer.map φ)) rfl rfl rfl rfl).homologyMap_eq
        change ShortComplex.homologyMap
            ((HomologicalComplex.shortComplexFunctor RatMod (ComplexShape.up (ZMod 1)) 0).map
              (ratToPer.map φ)) ≫
            (ShortComplex.LeftHomologyData.ofZeros ((ratToPer.obj N).sc 0)
              rfl rfl).homologyIso.hom =
          (ShortComplex.LeftHomologyData.ofZeros ((ratToPer.obj M).sc 0)
            rfl rfl).homologyIso.hom ≫ φ
        rw [h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rfl)
  have hH₀_eq : ratPerEquiv.functor ⋙ H₀ ≅ 𝟭 RatMod :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft ratToPer
        (HomotopyCategory.homologyFunctorFactors RatMod (ComplexShape.up (ZMod 1)) 0) ≪≫ hcomp
  have hH₀_inv : H₀ ≅ ratPerEquiv.inverse :=
    (Functor.leftUnitor H₀).symm ≪≫
      Functor.isoWhiskerRight ratPerEquiv.counitIso.symm H₀ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft ratPerEquiv.inverse hH₀_eq ≪≫
      Functor.rightUnitor ratPerEquiv.inverse
  have hH₀_equiv : H₀.IsEquivalence := Functor.isEquivalence_of_iso hH₀_inv.symm
  have : PreservesColimitsOfShape ℕ (Q ⋙ H₀) :=
    preservesColimitsOfShape_of_natIso
      (HomotopyCategory.homologyFunctorFactors RatMod (ComplexShape.up (ZMod 1)) 0).symm
  exact preservesColimitsOfShape_of_reflects_of_preserves Q H₀

private theorem preservesColimitsOfShape_ratCone : PreservesColimitsOfShape ℕ ratCone := by
  have : PreservesColimitsOfShape ℕ ratPerEquiv.inverse.mapArrow := inferInstance
  have hBiprod : PreservesColimitsOfShape ℕ (ratToPer.mapArrow ⋙ ratPerCone) := by
    refine HomologicalComplex.preservesColimitsOfShape_of_eval _ fun i ↦ ?_
    let sumFun : Arrow RatMod ⥤ RatMod :=
      { obj := fun g ↦ g.left ⊞ g.right
        map := fun φ ↦ biprod.map φ.left φ.right
        map_id := fun _ ↦ by apply biprod.hom_ext' <;> simp
        map_comp := fun _ _ ↦ by apply biprod.hom_ext' <;> simp }
    have hsum : PreservesColimitsOfShape ℕ sumFun :=
      ⟨fun {F} ↦ ⟨fun {c} hc ↦
        let cL (s : Cocone (F ⋙ sumFun)) : Cocone (F ⋙ Arrow.leftFunc) :=
          Cocone.mk s.pt
            { app := fun n ↦ biprod.inl ≫ s.ι.app n
              naturality := fun _ _ f ↦ by
                have hw := s.w f
                simp only [Functor.comp_map, Functor.const_obj_map] at hw ⊢
                change (F.map f).left ≫ biprod.inl ≫ s.ι.app _ = biprod.inl ≫ s.ι.app _
                rw [← hw, biprod.inl_map_assoc] }
        let cR (s : Cocone (F ⋙ sumFun)) : Cocone (F ⋙ Arrow.rightFunc) :=
          Cocone.mk s.pt
            { app := fun n ↦ biprod.inr ≫ s.ι.app n
              naturality := fun _ _ f ↦ by
                have hw := s.w f
                simp only [Functor.comp_map, Functor.const_obj_map] at hw ⊢
                change (F.map f).right ≫ biprod.inr ≫ s.ι.app _ = biprod.inr ≫ s.ι.app _
                rw [← hw, biprod.inr_map_assoc] }
        ⟨{
          desc := fun s ↦ biprod.desc
            ((isColimitOfPreserves Arrow.leftFunc hc).desc (cL s))
            ((isColimitOfPreserves Arrow.rightFunc hc).desc (cR s))
          fac := fun s n ↦ by
            apply biprod.hom_ext'
            · dsimp only [Functor.mapCocone_ι_app, sumFun]
              rw [biprod.inl_map_assoc, biprod.inl_desc]
              exact (isColimitOfPreserves Arrow.leftFunc hc).fac (cL s) n
            · dsimp only [Functor.mapCocone_ι_app, sumFun]
              rw [biprod.inr_map_assoc, biprod.inr_desc]
              exact (isColimitOfPreserves Arrow.rightFunc hc).fac (cR s) n
          uniq := fun s m hm ↦ by
            apply biprod.hom_ext'
            · rw [biprod.inl_desc]
              refine (isColimitOfPreserves Arrow.leftFunc hc).uniq (cL s) (biprod.inl ≫ m)
                fun n ↦ ?_
              have hn := congrArg (fun k ↦ biprod.inl ≫ k) (hm n)
              dsimp only [Functor.mapCocone_ι_app, sumFun, cL] at hn ⊢
              rwa [biprod.inl_map_assoc] at hn
            · rw [biprod.inr_desc]
              refine (isColimitOfPreserves Arrow.rightFunc hc).uniq (cR s) (biprod.inr ≫ m)
                fun n ↦ ?_
              have hn := congrArg (fun k ↦ biprod.inr ≫ k) (hm n)
              dsimp only [Functor.mapCocone_ι_app, sumFun, cR] at hn ⊢
              rwa [biprod.inr_map_assoc] at hn }⟩⟩⟩
    have hiso : (ratToPer.mapArrow ⋙ ratPerCone) ⋙
        HomologicalComplex.eval RatMod (ComplexShape.up (ZMod 1)) i ≅ sumFun :=
      NatIso.ofComponents
        (fun g ↦ HomologicalComplex.homotopyCofiber.XIsoBiprod (ratToPer.map g.hom) i
          (i + 1) (by simp))
        (fun {g₁ g₂} φ ↦ by
          apply HomologicalComplex.homotopyCofiber.ext_from_X (ratToPer.map g₁.hom) (i + 1) i
            (by simp)
          · change HomologicalComplex.homotopyCofiber.inlX (ratToPer.map g₁.hom) (i + 1) i _ ≫
                (HomologicalComplex.homotopyCofiber.mapArrowHom (ratToPer.map g₁.hom)
                  (ratToPer.map g₂.hom) (fun j ↦ ⟨j - 1, by simp⟩) (ratToPer.mapArrow.map φ)).f i ≫
                (HomologicalComplex.homotopyCofiber.XIsoBiprod (ratToPer.map g₂.hom) i
                  (i + 1) _).hom =
              HomologicalComplex.homotopyCofiber.inlX (ratToPer.map g₁.hom) (i + 1) i _ ≫
                (HomologicalComplex.homotopyCofiber.XIsoBiprod (ratToPer.map g₁.hom) i
                  (i + 1) _).hom ≫ biprod.map φ.left φ.right
            rw [HomologicalComplex.homotopyCofiber.inlX_mapArrowHom_f_assoc,
              HomologicalComplex.homotopyCofiber.inlX_XIsoBiprod_hom,
              HomologicalComplex.homotopyCofiber.inlX_XIsoBiprod_hom_assoc]
            exact (biprod.inl_map φ.left φ.right).symm
          · change HomologicalComplex.homotopyCofiber.inrX (ratToPer.map g₁.hom) i ≫
                (HomologicalComplex.homotopyCofiber.mapArrowHom (ratToPer.map g₁.hom)
                  (ratToPer.map g₂.hom) (fun j ↦ ⟨j - 1, by simp⟩) (ratToPer.mapArrow.map φ)).f i ≫
                (HomologicalComplex.homotopyCofiber.XIsoBiprod (ratToPer.map g₂.hom) i
                  (i + 1) _).hom =
              HomologicalComplex.homotopyCofiber.inrX (ratToPer.map g₁.hom) i ≫
                (HomologicalComplex.homotopyCofiber.XIsoBiprod (ratToPer.map g₁.hom) i
                  (i + 1) _).hom ≫ biprod.map φ.left φ.right
            rw [HomologicalComplex.homotopyCofiber.inrX_mapArrowHom_f_assoc,
              HomologicalComplex.homotopyCofiber.inrX_XIsoBiprod_hom,
              HomologicalComplex.homotopyCofiber.inrX_XIsoBiprod_hom_assoc]
            exact (biprod.inr_map φ.left φ.right).symm)
    exact preservesColimitsOfShape_of_natIso hiso.symm
  have := preservesColimitsOfShape_ratPerQuotient
  change PreservesColimitsOfShape ℕ
    (ratPerEquiv.inverse.mapArrow ⋙ (ratToPer.mapArrow ⋙ ratPerCone) ⋙
      HomotopyCategory.quotient RatMod (ComplexShape.up (ZMod 1)))
  infer_instance

/-- Active `[Nontrivial]` witness: the $1$-periodic homotopy category of $\mathbb{Q}$-vector spaces
satisfies the full hypothesis bundle of `colimit_cofibration_distinguished` with a sequential
diagram whose colimit arrow `u : E ⟶ F` is nonzero and whose vertices `E`, `F`, and `cone(u)` are
all nonzero, producing a nontrivial distinguished triangle `F ⟶ cone(u) ⟶ E[1] ⟶ F[1]`. -/
theorem exists_nontrivial_colimit_cofibration_distinguished :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : HasZeroObject C) (_ : HasShift C ℤ)
      (_ : Preadditive C) (_ : ∀ n : ℤ, (shiftFunctor C n).Additive)
      (_ : Pretriangulated C) (_ : HasColimitsOfShape ℕ C)
      (cone : Arrow C ⥤ C) (inr : Arrow.rightFunc ⟶ cone)
      (δ : cone ⟶ Arrow.leftFunc ⋙ shiftFunctor C (1 : ℤ))
      (_ : PreservesColimitsOfShape ℕ (shiftFunctor C (1 : ℤ)))
      (_ : PreservesColimitsOfShape ℕ cone)
      (f : ℕ ⥤ Arrow C),
      (∀ g : Arrow C, Triangle.mk g.hom (inr.app g) (δ.app g) ∈ distTriang C) ∧
      (∃ e : f ⋙ Arrow.leftFunc ⋙ shiftFunctor C (1 : ℤ) ≅ f ⋙ coneArrow cone inr ⋙ cone,
        ∀ n : ℕ, e.hom.app n ≫ δ.app ((coneArrow cone inr).obj (f.obj n)) =
          -((f.obj n).hom⟦(1 : ℤ)⟧')) ∧
      ¬ IsZero (colimit f).left ∧ ¬ IsZero (colimit f).right ∧
      ¬ IsZero (cone.obj (colimit f)) ∧ (colimit f).hom ≠ 0 ∧
      ∀ (e : f ⋙ Arrow.leftFunc ⋙ shiftFunctor C (1 : ℤ) ≅ f ⋙ coneArrow cone inr ⋙ cone),
        (∀ n : ℕ, e.hom.app n ≫ δ.app ((coneArrow cone inr).obj (f.obj n)) =
          -((f.obj n).hom⟦(1 : ℤ)⟧')) →
        let α := preservesColimitIso (Arrow.leftFunc ⋙ shiftFunctor C (1 : ℤ)) f ≪≫
          HasColimit.isoOfNatIso e ≪≫ (preservesColimitIso (coneArrow cone inr ⋙ cone) f).symm
        Triangle.mk (inr.app (colimit f))
          (inr.app ((coneArrow cone inr).obj (colimit f)) ≫ α.inv)
          (-(colimit f).hom⟦(1 : ℤ)⟧') ∈ distTriang C := by
  have : HasColimitsOfShape ℕ RatPerH :=
    Adjunction.hasColimitsOfShape_of_equivalence ratPerEquiv.inverse
  have : PreservesColimitsOfShape ℕ (shiftFunctor RatPerH (1 : ℤ)) :=
    show PreservesColimitsOfShape ℕ (shiftEquiv RatPerH (1 : ℤ)).functor from inferInstance
  have : PreservesColimitsOfShape ℕ ratCone := preservesColimitsOfShape_ratCone
  let qMod : RatMod := ModuleCat.of ℚ ℚ
  let g₀ : Arrow RatPerH :=
    Arrow.mk (ratPerEquiv.functor.map (biprod.inl : qMod ⟶ qMod ⊞ qMod))
  let f : ℕ ⥤ Arrow RatPerH := (Functor.const ℕ).obj g₀
  let cConst : Cocone f :=
    Cocone.mk g₀ { app := fun _ ↦ 𝟙 g₀, naturality := fun _ _ _ ↦ by simp [f] }
  let hcConst : IsColimit cConst :=
    { desc := fun s ↦ s.ι.app 0
      fac := fun s n ↦ by
        have hw := s.w (homOfLE (Nat.zero_le n))
        simpa [f, cConst] using hw.symm
      uniq := fun s m hm ↦ (Category.id_comp m).symm.trans (hm 0) }
  let colIso : colimit f ≅ g₀ := (colimit.isColimit f).coconePointUniqueUpToIso hcConst
  have hq_nz : ¬ IsZero qMod := fun hz ↦ by
    have h10 : (𝟙 qMod : qMod ⟶ qMod) = 0 := hz.eq_of_src _ _
    have hval := congrArg (fun φ : qMod ⟶ qMod ↦ φ (1 : ℚ)) h10
    exact one_ne_zero hval
  refine ⟨RatPerH, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ratCone, ratInr, ratDelta, inferInstance, inferInstance, f,
    ratCone_distinguished, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hrot := rot_of_distTriang _ (ratCone_distinguished g₀)
    have hnext := ratCone_distinguished ((coneArrow ratCone ratInr).obj g₀)
    let τ := isoTriangleOfIso₁₂ _ _ hrot hnext (eqToIso rfl) (eqToIso rfl)
      (by
        change ratInr.app g₀ ≫ 𝟙 (ratCone.obj g₀) = 𝟙 g₀.right ≫ ratInr.app g₀
        rw [Category.comp_id, Category.id_comp])
    let e₀ : g₀.left⟦(1 : ℤ)⟧ ≅ ratCone.obj ((coneArrow ratCone ratInr).obj g₀) :=
      { hom := τ.hom.hom₃
        inv := τ.inv.hom₃
        hom_inv_id := congrArg TriangleMorphism.hom₃ τ.hom_inv_id
        inv_hom_id := congrArg TriangleMorphism.hom₃ τ.inv_hom_id }
    refine ⟨NatIso.ofComponents (fun _ ↦ e₀) (fun _ ↦ by simp [f]), fun _ ↦ ?_⟩
    have h1 : τ.hom.hom₁ = 𝟙 g₀.right := by
      simp only [τ, isoTriangleOfIso₁₂_hom_hom₁]
      rfl
    have hc3 : (-g₀.hom⟦(1 : ℤ)⟧') ≫ (𝟙 g₀.right)⟦(1 : ℤ)⟧' =
        e₀.hom ≫ ratDelta.app ((coneArrow ratCone ratInr).obj g₀) := by
      rw [← h1]
      exact τ.hom.comm₃
    rw [CategoryTheory.Functor.map_id, Category.comp_id] at hc3
    exact hc3.symm
  · intro hz
    have hzg : IsZero g₀.left := hz.of_iso (Arrow.leftFunc.mapIso colIso).symm
    exact hq_nz ((ratPerEquiv.inverse.map_isZero hzg).of_iso (ratPerEquiv.unitIso.app qMod))
  · intro hz
    have hzg : IsZero g₀.right := hz.of_iso (Arrow.rightFunc.mapIso colIso).symm
    have hzM : IsZero (qMod ⊞ qMod) :=
      (ratPerEquiv.inverse.map_isZero hzg).of_iso (ratPerEquiv.unitIso.app (qMod ⊞ qMod))
    have h0 : (biprod.inl : qMod ⟶ qMod ⊞ qMod) ≫ biprod.fst = 0 := by
      rw [hzM.eq_of_tgt (biprod.inl : qMod ⟶ qMod ⊞ qMod) 0, zero_comp]
    rw [biprod.inl_fst] at h0
    exact hq_nz ((IsZero.iff_id_eq_zero qMod).mpr h0)
  · intro hz
    have hzg : IsZero (ratCone.obj g₀) := hz.of_iso (ratCone.mapIso colIso).symm
    let ψ : ratPerEquiv.functor.obj qMod ⟶ g₀.right :=
      ratPerEquiv.functor.map (biprod.inr : qMod ⟶ qMod ⊞ qMod)
    obtain ⟨h, hh⟩ := Triangle.coyoneda_exact₂ _ (ratCone_distinguished g₀) ψ (hzg.eq_of_tgt _ _)
    have h0 : ratPerEquiv.functor.map (𝟙 qMod) = 0 := by
      calc ratPerEquiv.functor.map (𝟙 qMod)
          = ψ ≫ ratPerEquiv.functor.map (biprod.snd : qMod ⊞ qMod ⟶ qMod) := by
            rw [← Functor.map_comp, biprod.inr_snd]
        _ = h ≫ ratPerEquiv.functor.map (biprod.inl ≫ biprod.snd : qMod ⟶ qMod) := by
            rw [hh, Category.assoc]
            exact congrArg (h ≫ ·) (ratPerEquiv.functor.map_comp biprod.inl biprod.snd).symm
        _ = 0 := by rw [biprod.inl_snd, Functor.map_zero, comp_zero]
    have hid : (𝟙 qMod : qMod ⟶ qMod) = 0 :=
      ratPerEquiv.functor.map_injective
        (h0.trans (CategoryTheory.Functor.map_zero ratPerEquiv.functor _ _).symm)
    exact hq_nz ((IsZero.iff_id_eq_zero qMod).mpr hid)
  · intro h0
    have hg0 : g₀.hom = 0 := by
      calc g₀.hom = g₀.hom ≫ colIso.inv.right ≫ colIso.hom.right := by
            rw [← Arrow.comp_right, colIso.inv_hom_id, Arrow.id_right, Category.comp_id]
        _ = colIso.inv.left ≫ (colimit f).hom ≫ colIso.hom.right := by
            rw [colIso.inv.w_assoc]
        _ = 0 := by rw [h0, zero_comp, comp_zero]
    have hinl0 : (biprod.inl : qMod ⟶ qMod ⊞ qMod) = 0 :=
      ratPerEquiv.functor.map_injective
        (hg0.trans (CategoryTheory.Functor.map_zero ratPerEquiv.functor _ _).symm)
    have hid : (𝟙 qMod : qMod ⟶ qMod) = 0 := by
      rw [← biprod.inl_fst, hinl0, zero_comp]
    exact hq_nz ((IsZero.iff_id_eq_zero qMod).mpr hid)
  · intro e he
    exact colimit_cofibration_distinguished ratCone ratInr ratDelta ratCone_distinguished f e he

end ActiveWitness

end PaperLib.CategoryTheory.Pretriangulated
