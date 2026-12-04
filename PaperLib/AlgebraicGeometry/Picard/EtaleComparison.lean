/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Fppf

import PaperLib.AlgebraicGeometry.Sites.Syntomic
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine

/-!
# Zariski, Étale, and Fppf Comparison of Relative Picard Sheaves

For a morphism of schemes `f : X ⟶ S`, the additive relative Picard presheaf
`TauCeti.AlgebraicGeometry.relativePicardAddPresheaf f` on `Over S` can be sheafified with respect
to the Zariski, étale, and fppf topologies. Along the site inclusions `Zariski ≤ étale ≤ fppf` on
`Over S`, the universal property of sheafification produces canonical comparison transformations
`relativePicardZariskiSheaf f ⟶ relativePicardEtaleSheaf f ⟶ relativePicardFppfSheaf f`, together
with their degree-zero counterparts and étale Abel–Jacobi maps for smooth proper geometrically
connected curves. Pre-sheafification Zariski separatedness of `relativePicardPresheaf f` via Čech
`1`-cocycle descent is proved in `PaperLib.AlgebraicGeometry.Picard.ZariskiSeparated`. All results
are proved under standard Lean axioms.

## Main definitions

* `PaperLib.AlgebraicGeometry.relativePicardZariskiSheaf`,
  `PaperLib.AlgebraicGeometry.relativePicardToZariskiSheaf`,
  `PaperLib.AlgebraicGeometry.relativePicardZariskiSheafHomEquiv`: the Zariski relative Picard
  sheaf on `Over S`, its sheafification unit, and its universal adjunction equivalence.
* `PaperLib.AlgebraicGeometry.relativePicardEtaleSheaf`,
  `PaperLib.AlgebraicGeometry.relativePicardToEtaleSheaf`,
  `PaperLib.AlgebraicGeometry.relativePicardEtaleSheafHomEquiv`: the étale relative Picard sheaf on
  `Over S`, its sheafification unit, and its universal adjunction equivalence.
* `PaperLib.AlgebraicGeometry.relativePicardZariskiToEtale`,
  `PaperLib.AlgebraicGeometry.relativePicardEtaleToFppf`,
  `PaperLib.AlgebraicGeometry.relativePicardZariskiToFppf`: canonical site comparison morphisms
  between Zariski, étale, and fppf relative Picard sheaves.
* `PaperLib.AlgebraicGeometry.relativePicardDegreeZeroEtaleSheaf`,
  `PaperLib.AlgebraicGeometry.relativePicardDegreeZeroToEtaleSheaf`,
  `PaperLib.AlgebraicGeometry.relativePicardDegreeZeroToEtaleSheafOfMul`,
  `PaperLib.AlgebraicGeometry.relativePicardDegreeZeroEtaleSheafHomEquiv`,
  `PaperLib.AlgebraicGeometry.relativePicardDegreeZeroEtaleSheafι`,
  `PaperLib.AlgebraicGeometry.relativePicardDegreeZeroEtaleToFppf`: the degree-zero étale
  relative Picard sheaf of a smooth proper geometrically connected curve, its monomorphic inclusion
  into `relativePicardEtaleSheaf`, and its comparison to `relativePicardDegreeZeroFppfSheaf`.
* `PaperLib.AlgebraicGeometry.abelJacobiMapOfDegreeToPicZeroEtale`,
  `PaperLib.AlgebraicGeometry.abelJacobiMapToPicZeroEtale`: normalized degree-`d` and pointed étale
  Abel–Jacobi maps into `relativePicardDegreeZeroEtaleSheaf`.

## Main results

* `PaperLib.AlgebraicGeometry.zariskiTopology_over_le_etaleTopology_over`,
  `PaperLib.AlgebraicGeometry.etaleTopology_over_le_fppfTopology_over`,
  `PaperLib.AlgebraicGeometry.zariskiTopology_over_le_fppfTopology_over`: Grothendieck topology
  inequalities comparing the Zariski, étale, and fppf sites on `Over S`.
* `PaperLib.AlgebraicGeometry.relativePicardToZariskiSheaf_comp_homEquiv_symm`,
  `PaperLib.AlgebraicGeometry.relativePicardToEtaleSheaf_comp_homEquiv_symm`,
  `PaperLib.AlgebraicGeometry.relativePicardDegreeZeroToEtaleSheaf_comp_homEquiv_symm`:
  unit-cancellation laws for the universal sheafification equivalences.
* `PaperLib.AlgebraicGeometry.relativePicardZariskiToEtale_unique`,
  `PaperLib.AlgebraicGeometry.relativePicardEtaleToFppf_unique`,
  `PaperLib.AlgebraicGeometry.relativePicardZariskiToFppf_unique`,
  `PaperLib.AlgebraicGeometry.relativePicardZariskiToEtale_comp_relativePicardEtaleToFppf`:
  uniqueness and transitivity coherence of the Zariski–étale–fppf comparison triangle.
* `PaperLib.AlgebraicGeometry.instMonoRelativePicardDegreeZeroEtaleSheafι`,
  `PaperLib.AlgebraicGeometry.relativePicardDegreeZeroToEtale_comp_iota_hom`,
  `PaperLib.AlgebraicGeometry.relativePicardDegreeZeroToEtale_comp_etaleToFppf`,
  `PaperLib.AlgebraicGeometry.relativePicardDegreeZeroEtaleToFppf_unique`,
  `PaperLib.AlgebraicGeometry.relativePicardDegreeZeroToEtaleOfMul_comp_whiskerRight`,
`PaperLib.AlgebraicGeometry.relativePicardDegreeZeroEtaleSheafι_hom_comp_relativePicardEtaleToFppf`:
  left-exact monomorphism of the degree-zero étale subsheaf and its compatibility square with fppf.
* `PaperLib.AlgebraicGeometry.abelJacobiMapOfDegreeToPicZeroEtale_comp_whiskerRight`,
  `PaperLib.AlgebraicGeometry.abelJacobiMapToPicZeroEtale_app_basePoint`,
  `PaperLib.AlgebraicGeometry.abelJacobiMapToPicZeroEtale_comp_whiskerRight`: factorization of the
  fppf Abel–Jacobi maps through the étale Abel–Jacobi maps and base-point vanishing.
* `PaperLib.AlgebraicGeometry.exists_nontrivial_relativePicard_etale_comparison`,
  `PaperLib.AlgebraicGeometry.exists_nontrivial_relativePicard_etale_comparison_rat`: concrete
  non-vacuity witnesses built on `ℙ¹_K → Spec K` and `ℙ¹_ℚ → Spec ℚ`.

## References

* S. Bosch, W. Lütkebohmert, and M. Raynaud, *Néron Models*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete 21, Springer-Verlag, Berlin (1990), Section 8.1, doi:10.1007/978-3-642-51438-8.
* B. Fantechi, L. Göttsche, L. Illusie, S. L. Kleiman, N. Nitsure, and A. Vistoli, *Fundamental
  Algebraic Geometry: Grothendieck's FGA Explained*, Mathematical Surveys and Monographs 123,
  Amer. Math. Soc., Providence, RI (2006), Ch. 9, doi:10.1090/surv/123.
* M. Artin, A. Grothendieck, and J.-L. Verdier, *Théorie des topos et cohomologie étale des
  schémas (SGA 4), Tome 1*, Lecture Notes in Mathematics 269, Springer-Verlag, Berlin (1972),
  Exposés II–III, doi:10.1007/bfb0081551.

## Tags

relative Picard sheaf, Zariski topology, étale topology, fppf topology, Abel-Jacobi map
-/

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry

universe u

noncomputable section

/-! ### Site topology inequalities -/

/-- On schemes over `S`, the Zariski Grothendieck topology is coarser than the étale Grothendieck
topology. -/
theorem zariskiTopology_over_le_etaleTopology_over (S : Scheme.{u}) :
    Scheme.zariskiTopology.over S ≤ Scheme.etaleTopology.over S :=
  fun Y _ hR ↦ Scheme.zariskiTopology_le_etaleTopology Y.left hR

/-- On schemes over `S`, the étale Grothendieck topology is coarser than the fppf Grothendieck
topology. -/
theorem etaleTopology_over_le_fppfTopology_over (S : Scheme.{u}) :
    Scheme.etaleTopology.over S ≤ Scheme.fppfTopology.over S :=
  fun Y _ hR ↦ Scheme.etaleTopology_le_fppfTopology Y.left hR

/-- On schemes over `S`, the Zariski Grothendieck topology is coarser than the fppf Grothendieck
topology. -/
theorem zariskiTopology_over_le_fppfTopology_over (S : Scheme.{u}) :
    Scheme.zariskiTopology.over S ≤ Scheme.fppfTopology.over S :=
  (zariskiTopology_over_le_etaleTopology_over S).trans
    (etaleTopology_over_le_fppfTopology_over S)

private lemma sheafify_comparison_unique {C : Type*} [Category* C] {A : Type*} [Category* A]
    {J₁ J₂ : GrothendieckTopology C} [HasWeakSheafify J₁ A] (hle : J₁ ≤ J₂)
    {P : Cᵒᵖ ⥤ A} {F : Sheaf J₁ A} (hF : F.obj = sheafify J₁ P)
    {Q : Sheaf J₂ A} {η₁ : P ⟶ F.obj} (hη₁ : η₁ = toSheafify J₁ P ≫ eqToHom hF.symm)
    {η₂ : P ⟶ Q.obj} {κ γ : F.obj ⟶ Q.obj}
    (hκ : η₁ ≫ κ = η₂) (hγ : η₁ ≫ γ = η₂) : γ = κ := by
  have hQ := Q.property.of_le hle
  rw [← cancel_epi (eqToHom hF.symm)]
  apply sheafify_hom_ext J₁ _ _ hQ
  calc
    toSheafify J₁ P ≫ eqToHom hF.symm ≫ γ = η₁ ≫ γ := by rw [← Category.assoc, ← hη₁]
    _ = η₂ := hγ
    _ = η₁ ≫ κ := hκ.symm
    _ = toSheafify J₁ P ≫ eqToHom hF.symm ≫ κ := by rw [hη₁, Category.assoc]

private lemma sheafification_homEquiv_apply {C : Type*} [Category* C] {A : Type*} [Category* A]
    (J : GrothendieckTopology C) [HasSheafify J A] {P : Cᵒᵖ ⥤ A}
    {S₀ : Sheaf J A} (hS₀ : S₀ = (presheafToSheaf J A).obj P)
    (hobj : S₀.obj = sheafify J P) (F : Sheaf J A) (g : S₀ ⟶ F) :
    ((Iso.homCongr (eqToIso hS₀) (Iso.refl F)).trans <|
        (sheafificationAdjunction J A).homEquiv P F) g =
      (toSheafify J P ≫ eqToHom hobj.symm) ≫ g.hom := by
  dsimp only [Equiv.trans_apply, Iso.homCongr_apply]
  rw [Adjunction.homEquiv_unit]
  simp [Category.assoc]

private lemma toSheafify_comp_sheafifyLift {C : Type*} [Category* C] {A : Type*} [Category* A]
    (J : GrothendieckTopology C) [HasWeakSheafify J A] {P Q : Cᵒᵖ ⥤ A}
    {F : Sheaf J A} (hF : F.obj = sheafify J P) (η : P ⟶ Q) (hQ : Presheaf.IsSheaf J Q) :
    (toSheafify J P ≫ eqToHom hF.symm) ≫ (eqToHom hF ≫ sheafifyLift J η hQ) = η := by
  rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact toSheafify_sheafifyLift J η hQ

/-! ### Zariski and étale relative Picard sheaves and site comparisons -/

section SiteSheaves

variable {S X : Scheme.{u}} (f : X ⟶ S)

/-- The **Zariski relative Picard sheaf** of `f : X ⟶ S`, obtained by sheafifying the additive
relative Picard presheaf on the big Zariski site `Over S`. -/
def relativePicardZariskiSheaf :
    Sheaf (Scheme.zariskiTopology.over S) AddCommGrpCat.{u + 1} :=
  (presheafToSheaf (Scheme.zariskiTopology.over S) AddCommGrpCat.{u + 1}).obj
    (relativePicardAddPresheaf f)

/-- The Zariski relative Picard sheaf is obtained by applying Zariski sheafification to
`relativePicardAddPresheaf f`. -/
theorem relativePicardZariskiSheaf_def :
    relativePicardZariskiSheaf f =
      (presheafToSheaf (Scheme.zariskiTopology.over S) AddCommGrpCat.{u + 1}).obj
        (relativePicardAddPresheaf f) := by rfl

/-- The underlying presheaf of `relativePicardZariskiSheaf f` is the Zariski sheafification of
`relativePicardAddPresheaf f`. -/
@[simp]
theorem relativePicardZariskiSheaf_obj :
    (relativePicardZariskiSheaf f).obj =
      sheafify (Scheme.zariskiTopology.over S) (relativePicardAddPresheaf f) := by
  rw [relativePicardZariskiSheaf]

/-- The canonical sheafification morphism from the additive relative Picard presheaf to its Zariski
sheafification. -/
def relativePicardToZariskiSheaf :
    relativePicardAddPresheaf f ⟶ (relativePicardZariskiSheaf f).obj :=
  (toSheafify (Scheme.zariskiTopology.over S) (relativePicardAddPresheaf f) :
      relativePicardAddPresheaf f ⟶
        sheafify (Scheme.zariskiTopology.over S) (relativePicardAddPresheaf f)) ≫
    eqToHom (relativePicardZariskiSheaf_obj f).symm

/-- The canonical map to `relativePicardZariskiSheaf f` is the unit of Zariski sheafification. -/
theorem relativePicardToZariskiSheaf_def :
    relativePicardToZariskiSheaf f =
      toSheafify (Scheme.zariskiTopology.over S) (relativePicardAddPresheaf f) ≫
        eqToHom (relativePicardZariskiSheaf_obj f).symm := by rfl

/-- **Universal property of the Zariski relative Picard sheaf.** Morphisms from
`relativePicardZariskiSheaf f` to a Zariski sheaf `F` correspond bijectively to presheaf morphisms
from `relativePicardAddPresheaf f` to `F.obj`. -/
def relativePicardZariskiSheafHomEquiv
    (F : Sheaf (Scheme.zariskiTopology.over S) AddCommGrpCat.{u + 1}) :
    (relativePicardZariskiSheaf f ⟶ F) ≃ (relativePicardAddPresheaf f ⟶ F.obj) :=
  (Iso.homCongr (eqToIso (relativePicardZariskiSheaf_def f)) (Iso.refl F)).trans <|
    (sheafificationAdjunction (Scheme.zariskiTopology.over S) AddCommGrpCat.{u + 1}).homEquiv
      (relativePicardAddPresheaf f) F

/-- `relativePicardZariskiSheafHomEquiv f F` is the Zariski sheafification adjunction
hom-equivalence transported along `relativePicardZariskiSheaf_def`. -/
theorem relativePicardZariskiSheafHomEquiv_def
    (F : Sheaf (Scheme.zariskiTopology.over S) AddCommGrpCat.{u + 1}) :
    relativePicardZariskiSheafHomEquiv f F =
      ((Iso.homCongr (eqToIso (relativePicardZariskiSheaf_def f)) (Iso.refl F)).trans <|
        (sheafificationAdjunction (Scheme.zariskiTopology.over S) AddCommGrpCat.{u + 1}).homEquiv
          (relativePicardAddPresheaf f) F) := by rfl

/-- The universal equivalence of `relativePicardZariskiSheaf f` restricts a sheaf morphism along
`relativePicardToZariskiSheaf f`. -/
@[simp]
theorem relativePicardZariskiSheafHomEquiv_apply
    (F : Sheaf (Scheme.zariskiTopology.over S) AddCommGrpCat.{u + 1})
    (g : relativePicardZariskiSheaf f ⟶ F) :
    relativePicardZariskiSheafHomEquiv f F g = relativePicardToZariskiSheaf f ≫ g.hom :=
  sheafification_homEquiv_apply _ (relativePicardZariskiSheaf_def f)
    (relativePicardZariskiSheaf_obj f) F g

/-- Precomposing the Zariski sheaf morphism corresponding to `g` under
`relativePicardZariskiSheafHomEquiv f F` with `relativePicardToZariskiSheaf f` recovers `g`. -/
@[reassoc (attr := simp)]
theorem relativePicardToZariskiSheaf_comp_homEquiv_symm
    (F : Sheaf (Scheme.zariskiTopology.over S) AddCommGrpCat.{u + 1})
    (g : relativePicardAddPresheaf f ⟶ F.obj) :
    relativePicardToZariskiSheaf f ≫
      ((relativePicardZariskiSheafHomEquiv f F).symm g).hom = g := by
  rw [← relativePicardZariskiSheafHomEquiv_apply, Equiv.apply_symm_apply]

/-- The **étale relative Picard sheaf** of `f : X ⟶ S`, obtained by sheafifying the additive
relative Picard presheaf on the big étale site `Over S`. -/
def relativePicardEtaleSheaf :
    Sheaf (Scheme.etaleTopology.over S) AddCommGrpCat.{u + 1} :=
  (presheafToSheaf (Scheme.etaleTopology.over S) AddCommGrpCat.{u + 1}).obj
    (relativePicardAddPresheaf f)

/-- The étale relative Picard sheaf is obtained by applying étale sheafification to
`relativePicardAddPresheaf f`. -/
theorem relativePicardEtaleSheaf_def :
    relativePicardEtaleSheaf f =
      (presheafToSheaf (Scheme.etaleTopology.over S) AddCommGrpCat.{u + 1}).obj
        (relativePicardAddPresheaf f) := by rfl

/-- The underlying presheaf of `relativePicardEtaleSheaf f` is the étale sheafification of
`relativePicardAddPresheaf f`. -/
@[simp]
theorem relativePicardEtaleSheaf_obj :
    (relativePicardEtaleSheaf f).obj =
      sheafify (Scheme.etaleTopology.over S) (relativePicardAddPresheaf f) := by
  rw [relativePicardEtaleSheaf]

/-- The canonical sheafification morphism from the additive relative Picard presheaf to its étale
sheafification. -/
def relativePicardToEtaleSheaf :
    relativePicardAddPresheaf f ⟶ (relativePicardEtaleSheaf f).obj :=
  (toSheafify (Scheme.etaleTopology.over S) (relativePicardAddPresheaf f) :
      relativePicardAddPresheaf f ⟶
        sheafify (Scheme.etaleTopology.over S) (relativePicardAddPresheaf f)) ≫
    eqToHom (relativePicardEtaleSheaf_obj f).symm

/-- The canonical map to `relativePicardEtaleSheaf f` is the unit of étale sheafification. -/
theorem relativePicardToEtaleSheaf_def :
    relativePicardToEtaleSheaf f =
      toSheafify (Scheme.etaleTopology.over S) (relativePicardAddPresheaf f) ≫
        eqToHom (relativePicardEtaleSheaf_obj f).symm := by rfl

/-- **Universal property of the étale relative Picard sheaf.** Morphisms from
`relativePicardEtaleSheaf f` to an étale sheaf `F` correspond bijectively to presheaf morphisms
from `relativePicardAddPresheaf f` to `F.obj`. -/
def relativePicardEtaleSheafHomEquiv
    (F : Sheaf (Scheme.etaleTopology.over S) AddCommGrpCat.{u + 1}) :
    (relativePicardEtaleSheaf f ⟶ F) ≃ (relativePicardAddPresheaf f ⟶ F.obj) :=
  (Iso.homCongr (eqToIso (relativePicardEtaleSheaf_def f)) (Iso.refl F)).trans <|
    (sheafificationAdjunction (Scheme.etaleTopology.over S) AddCommGrpCat.{u + 1}).homEquiv
      (relativePicardAddPresheaf f) F

/-- `relativePicardEtaleSheafHomEquiv f F` is the étale sheafification adjunction hom-equivalence
transported along `relativePicardEtaleSheaf_def`. -/
theorem relativePicardEtaleSheafHomEquiv_def
    (F : Sheaf (Scheme.etaleTopology.over S) AddCommGrpCat.{u + 1}) :
    relativePicardEtaleSheafHomEquiv f F =
      ((Iso.homCongr (eqToIso (relativePicardEtaleSheaf_def f)) (Iso.refl F)).trans <|
        (sheafificationAdjunction (Scheme.etaleTopology.over S) AddCommGrpCat.{u + 1}).homEquiv
          (relativePicardAddPresheaf f) F) := by rfl

/-- The universal equivalence of `relativePicardEtaleSheaf f` restricts a sheaf morphism along
`relativePicardToEtaleSheaf f`. -/
@[simp]
theorem relativePicardEtaleSheafHomEquiv_apply
    (F : Sheaf (Scheme.etaleTopology.over S) AddCommGrpCat.{u + 1})
    (g : relativePicardEtaleSheaf f ⟶ F) :
    relativePicardEtaleSheafHomEquiv f F g = relativePicardToEtaleSheaf f ≫ g.hom :=
  sheafification_homEquiv_apply _ (relativePicardEtaleSheaf_def f)
    (relativePicardEtaleSheaf_obj f) F g

/-- Precomposing the étale sheaf morphism corresponding to `g` under
`relativePicardEtaleSheafHomEquiv f F` with `relativePicardToEtaleSheaf f` recovers `g`. -/
@[reassoc (attr := simp)]
theorem relativePicardToEtaleSheaf_comp_homEquiv_symm
    (F : Sheaf (Scheme.etaleTopology.over S) AddCommGrpCat.{u + 1})
    (g : relativePicardAddPresheaf f ⟶ F.obj) :
    relativePicardToEtaleSheaf f ≫
      ((relativePicardEtaleSheafHomEquiv f F).symm g).hom = g := by
  rw [← relativePicardEtaleSheafHomEquiv_apply, Equiv.apply_symm_apply]

/-- The canonical comparison morphism from the Zariski relative Picard sheaf to the étale relative
Picard sheaf, induced by the universal property of Zariski sheafification since every étale sheaf
is a Zariski sheaf. -/
def relativePicardZariskiToEtale :
    (relativePicardZariskiSheaf f).obj ⟶ (relativePicardEtaleSheaf f).obj :=
  eqToHom (relativePicardZariskiSheaf_obj f) ≫
    sheafifyLift (Scheme.zariskiTopology.over S) (relativePicardToEtaleSheaf f)
      (fun E ↦ Presieve.isSheaf_of_le _ (zariskiTopology_over_le_etaleTopology_over S)
        ((relativePicardEtaleSheaf f).property E))

/-- `relativePicardZariskiToEtale f` lifts `relativePicardToEtaleSheaf f` out of Zariski
sheafification. -/
theorem relativePicardZariskiToEtale_def :
    relativePicardZariskiToEtale f =
      eqToHom (relativePicardZariskiSheaf_obj f) ≫
        sheafifyLift (Scheme.zariskiTopology.over S) (relativePicardToEtaleSheaf f)
          (fun E ↦ Presieve.isSheaf_of_le _ (zariskiTopology_over_le_etaleTopology_over S)
            ((relativePicardEtaleSheaf f).property E)) := by rfl

/-- The Zariski-to-étale comparison morphism commutes with the sheafification units. -/
@[reassoc (attr := simp)]
theorem relativePicardToZariskiSheaf_comp_relativePicardZariskiToEtale :
    relativePicardToZariskiSheaf f ≫ relativePicardZariskiToEtale f =
      relativePicardToEtaleSheaf f :=
  toSheafify_comp_sheafifyLift _ (relativePicardZariskiSheaf_obj f) _ _

/-- `relativePicardZariskiToEtale f` is the unique presheaf morphism out of
`(relativePicardZariskiSheaf f).obj` commuting with the Zariski and étale sheafification units. -/
theorem relativePicardZariskiToEtale_unique
    (γ : (relativePicardZariskiSheaf f).obj ⟶ (relativePicardEtaleSheaf f).obj)
    (hγ : relativePicardToZariskiSheaf f ≫ γ = relativePicardToEtaleSheaf f) :
    γ = relativePicardZariskiToEtale f :=
  sheafify_comparison_unique (zariskiTopology_over_le_etaleTopology_over S)
    (relativePicardZariskiSheaf_obj f) (relativePicardToZariskiSheaf_def f)
    (relativePicardToZariskiSheaf_comp_relativePicardZariskiToEtale f) hγ

/-- The canonical comparison morphism from the étale relative Picard sheaf to the fppf relative
Picard sheaf, induced by the universal property of étale sheafification since every fppf sheaf is
an étale sheaf. -/
def relativePicardEtaleToFppf :
    (relativePicardEtaleSheaf f).obj ⟶ (relativePicardFppfSheaf f).obj :=
  eqToHom (relativePicardEtaleSheaf_obj f) ≫
    sheafifyLift (Scheme.etaleTopology.over S) (relativePicardToFppfSheaf f)
      (fun E ↦ Presieve.isSheaf_of_le _ (etaleTopology_over_le_fppfTopology_over S)
        ((relativePicardFppfSheaf f).property E))

/-- `relativePicardEtaleToFppf f` lifts `relativePicardToFppfSheaf f` out of étale
sheafification. -/
theorem relativePicardEtaleToFppf_def :
    relativePicardEtaleToFppf f =
      eqToHom (relativePicardEtaleSheaf_obj f) ≫
        sheafifyLift (Scheme.etaleTopology.over S) (relativePicardToFppfSheaf f)
          (fun E ↦ Presieve.isSheaf_of_le _ (etaleTopology_over_le_fppfTopology_over S)
            ((relativePicardFppfSheaf f).property E)) := by rfl

/-- The étale-to-fppf comparison morphism commutes with the sheafification units. -/
@[reassoc (attr := simp)]
theorem relativePicardToEtaleSheaf_comp_relativePicardEtaleToFppf :
    relativePicardToEtaleSheaf f ≫ relativePicardEtaleToFppf f =
      relativePicardToFppfSheaf f :=
  toSheafify_comp_sheafifyLift _ (relativePicardEtaleSheaf_obj f) _ _

/-- `relativePicardEtaleToFppf f` is the unique presheaf morphism out of
`(relativePicardEtaleSheaf f).obj` commuting with the étale and fppf sheafification units. -/
theorem relativePicardEtaleToFppf_unique
    (γ : (relativePicardEtaleSheaf f).obj ⟶ (relativePicardFppfSheaf f).obj)
    (hγ : relativePicardToEtaleSheaf f ≫ γ = relativePicardToFppfSheaf f) :
    γ = relativePicardEtaleToFppf f :=
  sheafify_comparison_unique (etaleTopology_over_le_fppfTopology_over S)
    (relativePicardEtaleSheaf_obj f) (relativePicardToEtaleSheaf_def f)
    (relativePicardToEtaleSheaf_comp_relativePicardEtaleToFppf f) hγ

/-- The canonical comparison morphism from the Zariski relative Picard sheaf directly to the fppf
relative Picard sheaf. -/
def relativePicardZariskiToFppf :
    (relativePicardZariskiSheaf f).obj ⟶ (relativePicardFppfSheaf f).obj :=
  eqToHom (relativePicardZariskiSheaf_obj f) ≫
    sheafifyLift (Scheme.zariskiTopology.over S) (relativePicardToFppfSheaf f)
      (fun E ↦ Presieve.isSheaf_of_le _ (zariskiTopology_over_le_fppfTopology_over S)
        ((relativePicardFppfSheaf f).property E))

/-- `relativePicardZariskiToFppf f` lifts `relativePicardToFppfSheaf f` out of Zariski
sheafification. -/
theorem relativePicardZariskiToFppf_def :
    relativePicardZariskiToFppf f =
      eqToHom (relativePicardZariskiSheaf_obj f) ≫
        sheafifyLift (Scheme.zariskiTopology.over S) (relativePicardToFppfSheaf f)
          (fun E ↦ Presieve.isSheaf_of_le _ (zariskiTopology_over_le_fppfTopology_over S)
            ((relativePicardFppfSheaf f).property E)) := by rfl

/-- The Zariski-to-fppf comparison morphism commutes with the sheafification units. -/
@[reassoc (attr := simp)]
theorem relativePicardToZariskiSheaf_comp_relativePicardZariskiToFppf :
    relativePicardToZariskiSheaf f ≫ relativePicardZariskiToFppf f =
      relativePicardToFppfSheaf f :=
  toSheafify_comp_sheafifyLift _ (relativePicardZariskiSheaf_obj f) _ _

/-- `relativePicardZariskiToFppf f` is the unique presheaf morphism out of
`(relativePicardZariskiSheaf f).obj` commuting with the Zariski and fppf sheafification units. -/
theorem relativePicardZariskiToFppf_unique
    (γ : (relativePicardZariskiSheaf f).obj ⟶ (relativePicardFppfSheaf f).obj)
    (hγ : relativePicardToZariskiSheaf f ≫ γ = relativePicardToFppfSheaf f) :
    γ = relativePicardZariskiToFppf f :=
  sheafify_comparison_unique (zariskiTopology_over_le_fppfTopology_over S)
    (relativePicardZariskiSheaf_obj f) (relativePicardToZariskiSheaf_def f)
    (relativePicardToZariskiSheaf_comp_relativePicardZariskiToFppf f) hγ

/-- Coherence of site comparison morphisms: composing the Zariski-to-étale comparison with the
étale-to-fppf comparison yields the Zariski-to-fppf comparison. -/
@[reassoc (attr := simp)]
theorem relativePicardZariskiToEtale_comp_relativePicardEtaleToFppf :
    relativePicardZariskiToEtale f ≫ relativePicardEtaleToFppf f =
      relativePicardZariskiToFppf f := by
  apply relativePicardZariskiToFppf_unique
  rw [relativePicardToZariskiSheaf_comp_relativePicardZariskiToEtale_assoc,
    relativePicardToEtaleSheaf_comp_relativePicardEtaleToFppf]

end SiteSheaves

/-! ### Degree-zero étale relative Picard sheaf and étale Abel–Jacobi maps -/

section DegreeZeroEtale

variable {S X : Scheme.{u}} (f : X ⟶ S)
variable [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]

/-- The **degree-zero étale relative Picard sheaf** of a smooth proper geometrically connected
family of curves `f : X ⟶ S`, obtained by sheafifying `relativePicardDegreeZeroAddPresheaf f` on
the big étale site `Over S`. -/
def relativePicardDegreeZeroEtaleSheaf :
    Sheaf (Scheme.etaleTopology.over S) AddCommGrpCat.{u + 1} :=
  (presheafToSheaf (Scheme.etaleTopology.over S) AddCommGrpCat.{u + 1}).obj
    (relativePicardDegreeZeroAddPresheaf f)

/-- The degree-zero étale relative Picard sheaf is the étale sheafification of
`relativePicardDegreeZeroAddPresheaf f`. -/
theorem relativePicardDegreeZeroEtaleSheaf_def :
    relativePicardDegreeZeroEtaleSheaf f =
      (presheafToSheaf (Scheme.etaleTopology.over S) AddCommGrpCat.{u + 1}).obj
        (relativePicardDegreeZeroAddPresheaf f) := by rfl

/-- The underlying presheaf of `relativePicardDegreeZeroEtaleSheaf f` is the étale sheafification
of `relativePicardDegreeZeroAddPresheaf f`. -/
@[simp]
theorem relativePicardDegreeZeroEtaleSheaf_obj :
    (relativePicardDegreeZeroEtaleSheaf f).obj =
      sheafify (Scheme.etaleTopology.over S) (relativePicardDegreeZeroAddPresheaf f) :=
  congrArg (fun F : Sheaf (Scheme.etaleTopology.over S) AddCommGrpCat.{u + 1} ↦ F.obj)
    (relativePicardDegreeZeroEtaleSheaf_def f)

/-- The canonical morphism from the additive degree-zero relative Picard presheaf to its étale
sheafification. -/
def relativePicardDegreeZeroToEtaleSheaf :
    relativePicardDegreeZeroAddPresheaf f ⟶ (relativePicardDegreeZeroEtaleSheaf f).obj :=
  (toSheafify (Scheme.etaleTopology.over S) (relativePicardDegreeZeroAddPresheaf f) :
      relativePicardDegreeZeroAddPresheaf f ⟶
        sheafify (Scheme.etaleTopology.over S) (relativePicardDegreeZeroAddPresheaf f)) ≫
    eqToHom (relativePicardDegreeZeroEtaleSheaf_obj f).symm

/-- The canonical map to `relativePicardDegreeZeroEtaleSheaf f` is the unit of étale
sheafification. -/
theorem relativePicardDegreeZeroToEtaleSheaf_def :
    relativePicardDegreeZeroToEtaleSheaf f =
      toSheafify (Scheme.etaleTopology.over S) (relativePicardDegreeZeroAddPresheaf f) ≫
        eqToHom (relativePicardDegreeZeroEtaleSheaf_obj f).symm := by rfl

/-- The canonical map from the multiplicatively written degree-zero relative Picard functor to the
underlying presheaf of types of `relativePicardDegreeZeroEtaleSheaf f`. -/
def relativePicardDegreeZeroToEtaleSheafOfMul :
    relativePicardDegreeZeroFunctor f ⋙ forget CommGrpCat ⟶
      (relativePicardDegreeZeroEtaleSheaf f).obj ⋙ forget AddCommGrpCat where
  app T := TypeCat.ofHom fun c ↦
    (relativePicardDegreeZeroToEtaleSheaf f).app T
      (relativePicardDegreeZeroAddPresheafAddEquiv f T (Additive.ofMul c))
  naturality T T' φ := by
    ext c
    change (relativePicardDegreeZeroToEtaleSheaf f).app T'
        (relativePicardDegreeZeroAddPresheafAddEquiv f T'
          (Additive.ofMul ((relativePicardDegreeZeroFunctor f).map φ c))) =
      ((relativePicardDegreeZeroEtaleSheaf f).obj.map φ)
        ((relativePicardDegreeZeroToEtaleSheaf f).app T
          (relativePicardDegreeZeroAddPresheafAddEquiv f T (Additive.ofMul c)))
    rw [← relativePicardDegreeZeroAddPresheaf_map_addEquiv_ofMul]
    exact ConcreteCategory.congr_hom
      (NatTrans.naturality (relativePicardDegreeZeroToEtaleSheaf f) φ)
      (relativePicardDegreeZeroAddPresheafAddEquiv f T (Additive.ofMul c))

/-- Each component of `relativePicardDegreeZeroToEtaleSheafOfMul f` wraps the étale sheafification
image of `Additive.ofMul c` via `TypeCat.ofHom`. -/
theorem relativePicardDegreeZeroToEtaleSheafOfMul_def (T : (Over S)ᵒᵖ) :
    (relativePicardDegreeZeroToEtaleSheafOfMul f).app T =
      TypeCat.ofHom fun c ↦
        (relativePicardDegreeZeroToEtaleSheaf f).app T
          (relativePicardDegreeZeroAddPresheafAddEquiv f T (Additive.ofMul c)) := by rfl

/-- `relativePicardDegreeZeroToEtaleSheafOfMul f` sends a multiplicative degree-zero section `c` to
the étale sheafification image of `Additive.ofMul c`. -/
@[simp]
lemma relativePicardDegreeZeroToEtaleSheafOfMul_app_apply {T : (Over S)ᵒᵖ}
    (c : (relativePicardDegreeZeroFunctor f).obj T) :
    ConcreteCategory.hom (C := Type (u + 1))
        (X := ToType ((relativePicardDegreeZeroFunctor f).obj T))
        (Y := ToType ((relativePicardDegreeZeroEtaleSheaf f).obj.obj T))
        ((relativePicardDegreeZeroToEtaleSheafOfMul f).app T) c =
      (relativePicardDegreeZeroToEtaleSheaf f).app T
        (relativePicardDegreeZeroAddPresheafAddEquiv f T (Additive.ofMul c)) := by
  rw [relativePicardDegreeZeroToEtaleSheafOfMul]
  rfl

/-- **Universal property of the degree-zero étale relative Picard sheaf.** Morphisms from
`relativePicardDegreeZeroEtaleSheaf f` to an étale sheaf `F` correspond bijectively to presheaf
morphisms from `relativePicardDegreeZeroAddPresheaf f` to `F.obj`. -/
def relativePicardDegreeZeroEtaleSheafHomEquiv
    (F : Sheaf (Scheme.etaleTopology.over S) AddCommGrpCat.{u + 1}) :
    (relativePicardDegreeZeroEtaleSheaf f ⟶ F) ≃
      (relativePicardDegreeZeroAddPresheaf f ⟶ F.obj) :=
  (Iso.homCongr (eqToIso (relativePicardDegreeZeroEtaleSheaf_def f)) (Iso.refl F)).trans <|
    (sheafificationAdjunction (Scheme.etaleTopology.over S) AddCommGrpCat.{u + 1}).homEquiv
      (relativePicardDegreeZeroAddPresheaf f) F

/-- `relativePicardDegreeZeroEtaleSheafHomEquiv f F` is the étale sheafification adjunction
hom-equivalence transported along `relativePicardDegreeZeroEtaleSheaf_def`. -/
theorem relativePicardDegreeZeroEtaleSheafHomEquiv_def
    (F : Sheaf (Scheme.etaleTopology.over S) AddCommGrpCat.{u + 1}) :
    relativePicardDegreeZeroEtaleSheafHomEquiv f F =
      ((Iso.homCongr (eqToIso (relativePicardDegreeZeroEtaleSheaf_def f)) (Iso.refl F)).trans <|
        (sheafificationAdjunction (Scheme.etaleTopology.over S) AddCommGrpCat.{u + 1}).homEquiv
          (relativePicardDegreeZeroAddPresheaf f) F) := by rfl

/-- The universal equivalence of `relativePicardDegreeZeroEtaleSheaf f` restricts a sheaf morphism
along `relativePicardDegreeZeroToEtaleSheaf f`. -/
@[simp]
theorem relativePicardDegreeZeroEtaleSheafHomEquiv_apply
    (F : Sheaf (Scheme.etaleTopology.over S) AddCommGrpCat.{u + 1})
    (g : relativePicardDegreeZeroEtaleSheaf f ⟶ F) :
    relativePicardDegreeZeroEtaleSheafHomEquiv f F g =
      relativePicardDegreeZeroToEtaleSheaf f ≫ g.hom :=
  sheafification_homEquiv_apply _ (relativePicardDegreeZeroEtaleSheaf_def f)
    (relativePicardDegreeZeroEtaleSheaf_obj f) F g

/-- Precomposing the degree-zero étale sheaf morphism corresponding to `g` under
`relativePicardDegreeZeroEtaleSheafHomEquiv f F` with `relativePicardDegreeZeroToEtaleSheaf f`
recovers `g`. -/
@[reassoc (attr := simp)]
theorem relativePicardDegreeZeroToEtaleSheaf_comp_homEquiv_symm
    (F : Sheaf (Scheme.etaleTopology.over S) AddCommGrpCat.{u + 1})
    (g : relativePicardDegreeZeroAddPresheaf f ⟶ F.obj) :
    relativePicardDegreeZeroToEtaleSheaf f ≫
      ((relativePicardDegreeZeroEtaleSheafHomEquiv f F).symm g).hom = g := by
  rw [← relativePicardDegreeZeroEtaleSheafHomEquiv_apply, Equiv.apply_symm_apply]

/-- The canonical inclusion of the degree-zero étale relative Picard sheaf into the full étale
relative Picard sheaf, obtained by étale sheafification of `relativePicardDegreeZeroAddPresheafι`.
-/
def relativePicardDegreeZeroEtaleSheafι :
    relativePicardDegreeZeroEtaleSheaf f ⟶ relativePicardEtaleSheaf f :=
  eqToHom (relativePicardDegreeZeroEtaleSheaf_def f) ≫
    (presheafToSheaf (Scheme.etaleTopology.over S) AddCommGrpCat.{u + 1}).map
      (relativePicardDegreeZeroAddPresheafι f) ≫
    eqToHom (relativePicardEtaleSheaf_def f).symm

/-- `relativePicardDegreeZeroEtaleSheafι f` is induced by applying `presheafToSheaf` to
`relativePicardDegreeZeroAddPresheafι f`. -/
theorem relativePicardDegreeZeroEtaleSheafι_def :
    relativePicardDegreeZeroEtaleSheafι f =
      eqToHom (relativePicardDegreeZeroEtaleSheaf_def f) ≫
        (presheafToSheaf (Scheme.etaleTopology.over S) AddCommGrpCat.{u + 1}).map
          (relativePicardDegreeZeroAddPresheafι f) ≫
        eqToHom (relativePicardEtaleSheaf_def f).symm := by rfl

/-- Left-exactness of abelian-group étale sheafification preserves the monomorphism
`relativePicardDegreeZeroAddPresheafι f`, so `relativePicardDegreeZeroEtaleSheafι f` is a
monomorphism of étale sheaves. -/
instance instMonoRelativePicardDegreeZeroEtaleSheafι :
    Mono (relativePicardDegreeZeroEtaleSheafι f) := by
  unfold relativePicardDegreeZeroEtaleSheafι
  infer_instance

/-- The inclusion `relativePicardDegreeZeroEtaleSheafι f` commutes with the étale sheafification
units of the degree-zero and full relative Picard presheaves. -/
@[reassoc (attr := simp)]
theorem relativePicardDegreeZeroToEtale_comp_iota_hom :
    relativePicardDegreeZeroToEtaleSheaf f ≫ (relativePicardDegreeZeroEtaleSheafι f).hom =
      relativePicardDegreeZeroAddPresheafι f ≫ relativePicardToEtaleSheaf f := by
  rw [relativePicardToEtaleSheaf_def, ← Category.assoc, toSheafify_naturality]
  simp [relativePicardDegreeZeroToEtaleSheaf, relativePicardDegreeZeroEtaleSheafι, sheafifyMap]

/-- The canonical comparison morphism from the degree-zero étale relative Picard sheaf to the
degree-zero fppf relative Picard sheaf. -/
def relativePicardDegreeZeroEtaleToFppf :
    (relativePicardDegreeZeroEtaleSheaf f).obj ⟶
      (relativePicardDegreeZeroFppfSheaf f).obj :=
  eqToHom (relativePicardDegreeZeroEtaleSheaf_obj f) ≫
    sheafifyLift (Scheme.etaleTopology.over S) (relativePicardDegreeZeroToFppfSheaf f)
      (fun E ↦ Presieve.isSheaf_of_le _ (etaleTopology_over_le_fppfTopology_over S)
        ((relativePicardDegreeZeroFppfSheaf f).property E))

/-- `relativePicardDegreeZeroEtaleToFppf f` lifts `relativePicardDegreeZeroToFppfSheaf f` out of
degree-zero étale sheafification. -/
theorem relativePicardDegreeZeroEtaleToFppf_def :
    relativePicardDegreeZeroEtaleToFppf f =
      eqToHom (relativePicardDegreeZeroEtaleSheaf_obj f) ≫
        sheafifyLift (Scheme.etaleTopology.over S) (relativePicardDegreeZeroToFppfSheaf f)
          (fun E ↦ Presieve.isSheaf_of_le _ (etaleTopology_over_le_fppfTopology_over S)
            ((relativePicardDegreeZeroFppfSheaf f).property E)) := by rfl

/-- The degree-zero étale-to-fppf comparison morphism commutes with the sheafification units. -/
@[reassoc (attr := simp)]
theorem relativePicardDegreeZeroToEtale_comp_etaleToFppf :
    relativePicardDegreeZeroToEtaleSheaf f ≫ relativePicardDegreeZeroEtaleToFppf f =
      relativePicardDegreeZeroToFppfSheaf f :=
  toSheafify_comp_sheafifyLift _ (relativePicardDegreeZeroEtaleSheaf_obj f) _ _

/-- `relativePicardDegreeZeroEtaleToFppf f` is the unique presheaf morphism out of
`(relativePicardDegreeZeroEtaleSheaf f).obj` commuting with the degree-zero étale and fppf
sheafification units. -/
theorem relativePicardDegreeZeroEtaleToFppf_unique
    (γ : (relativePicardDegreeZeroEtaleSheaf f).obj ⟶
      (relativePicardDegreeZeroFppfSheaf f).obj)
    (hγ : relativePicardDegreeZeroToEtaleSheaf f ≫ γ =
      relativePicardDegreeZeroToFppfSheaf f) :
    γ = relativePicardDegreeZeroEtaleToFppf f :=
  sheafify_comparison_unique (etaleTopology_over_le_fppfTopology_over S)
    (relativePicardDegreeZeroEtaleSheaf_obj f) (relativePicardDegreeZeroToEtaleSheaf_def f)
    (relativePicardDegreeZeroToEtale_comp_etaleToFppf f) hγ

/-- The étale and fppf degree-zero inclusions fit into a commutative square under the
étale-to-fppf comparison morphisms. -/
@[reassoc]
theorem relativePicardDegreeZeroEtaleSheafι_hom_comp_relativePicardEtaleToFppf :
    (relativePicardDegreeZeroEtaleSheafι f).hom ≫ relativePicardEtaleToFppf f =
      relativePicardDegreeZeroEtaleToFppf f ≫
        (relativePicardDegreeZeroFppfSheafι f).hom :=
  sheafify_comparison_unique (etaleTopology_over_le_fppfTopology_over S)
    (relativePicardDegreeZeroEtaleSheaf_obj f) (relativePicardDegreeZeroToEtaleSheaf_def f)
    (by rw [relativePicardDegreeZeroToEtale_comp_etaleToFppf_assoc,
      relativePicardDegreeZeroToFppfSheaf_comp_relativePicardDegreeZeroFppfSheafι_hom])
    (by rw [relativePicardDegreeZeroToEtale_comp_iota_hom_assoc,
      relativePicardToEtaleSheaf_comp_relativePicardEtaleToFppf])

/-- On underlying presheaves of types, `relativePicardDegreeZeroToFppfSheafOfMul f` factors through
`relativePicardDegreeZeroToEtaleSheafOfMul f` via `relativePicardDegreeZeroEtaleToFppf f`. -/
@[reassoc (attr := simp)]
theorem relativePicardDegreeZeroToEtaleOfMul_comp_whiskerRight :
    relativePicardDegreeZeroToEtaleSheafOfMul f ≫
      Functor.whiskerRight (relativePicardDegreeZeroEtaleToFppf f) (forget AddCommGrpCat) =
        relativePicardDegreeZeroToFppfSheafOfMul f := by
  ext T c
  change ((relativePicardDegreeZeroEtaleToFppf f).app T)
      (ConcreteCategory.hom (C := Type (u + 1))
        (X := ToType ((relativePicardDegreeZeroFunctor f).obj T))
        (Y := ToType ((relativePicardDegreeZeroEtaleSheaf f).obj.obj T))
        ((relativePicardDegreeZeroToEtaleSheafOfMul f).app T) c) =
    ConcreteCategory.hom (C := Type (u + 1))
      (X := ToType ((relativePicardDegreeZeroFunctor f).obj T))
      (Y := ToType ((relativePicardDegreeZeroFppfSheaf f).obj.obj T))
      ((relativePicardDegreeZeroToFppfSheafOfMul f).app T) c
  rw [relativePicardDegreeZeroToEtaleSheafOfMul_app_apply,
    relativePicardDegreeZeroToFppfSheafOfMul_app_apply]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (relativePicardDegreeZeroToEtale_comp_etaleToFppf f) T)
    (relativePicardDegreeZeroAddPresheafAddEquiv f T (Additive.ofMul c))

variable {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S)

/-- **The normalized degree-`d` Abel–Jacobi map into the degree-zero étale relative Picard sheaf.**
It sends a relative effective Cartier divisor `D` of degree `d` to the étale-local class of
`𝒪(D - d • x₀)`. -/
def abelJacobiMapOfDegreeToPicZeroEtale (d : ℕ) :
    (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor ⋙ uliftFunctor.{u + 1} ⟶
      (relativePicardDegreeZeroEtaleSheaf f).obj ⋙ forget AddCommGrpCat :=
  abelJacobiMapOfDegreeToPicZero f hx₀ d ≫
    (relativePicardDegreeZeroSubfunctorIsoFunctor f).hom ≫
    relativePicardDegreeZeroToEtaleSheafOfMul f

/-- `abelJacobiMapOfDegreeToPicZeroEtale f hx₀ d` is `abelJacobiMapOfDegreeToPicZero f hx₀ d`
followed by `(relativePicardDegreeZeroSubfunctorIsoFunctor f).hom` and
`relativePicardDegreeZeroToEtaleSheafOfMul f`. -/
theorem abelJacobiMapOfDegreeToPicZeroEtale_def (d : ℕ) :
    abelJacobiMapOfDegreeToPicZeroEtale f hx₀ d =
      abelJacobiMapOfDegreeToPicZero f hx₀ d ≫
        (relativePicardDegreeZeroSubfunctorIsoFunctor f).hom ≫
        relativePicardDegreeZeroToEtaleSheafOfMul f := by rfl

/-- `abelJacobiMapOfDegreeToPicZeroEtale f hx₀ d` evaluates on a divisor `D` to the étale
sheafification image of its degree-zero Picard class. -/
@[simp]
lemma abelJacobiMapOfDegreeToPicZeroEtale_app_apply (d : ℕ) {T : (Over S)ᵒᵖ}
    (D : ((relativeEffectiveCartierDegreeSubfunctor f d).toFunctor ⋙
      uliftFunctor.{u + 1}).obj T) :
    ConcreteCategory.hom (C := Type (u + 1))
        (X := ULift.{u + 1}
          ((relativeEffectiveCartierDegreeSubfunctor f d).obj T))
        (Y := ToType ((relativePicardDegreeZeroEtaleSheaf f).obj.obj T))
        ((abelJacobiMapOfDegreeToPicZeroEtale f hx₀ d).app T) D =
      (relativePicardDegreeZeroToEtaleSheaf f).app T
        (relativePicardDegreeZeroAddPresheafAddEquiv f T
          (Additive.ofMul (relativePicardDegreeZeroFunctor.mk f
            ((abelJacobiMapOfDegreeToPicZero f hx₀ d).app T D).1
            ((abelJacobiMapOfDegreeToPicZero f hx₀ d).app T D).2))) := by
  rw [abelJacobiMapOfDegreeToPicZeroEtale]
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [relativePicardDegreeZeroSubfunctorIsoFunctor_hom_app,
    relativePicardDegreeZeroToEtaleSheafOfMul_app_apply]

/-- The degree-`d` fppf Abel–Jacobi map factors through the degree-`d` étale Abel–Jacobi map via
`relativePicardDegreeZeroEtaleToFppf f`. -/
@[reassoc (attr := simp)]
theorem abelJacobiMapOfDegreeToPicZeroEtale_comp_whiskerRight (d : ℕ) :
    abelJacobiMapOfDegreeToPicZeroEtale f hx₀ d ≫
      Functor.whiskerRight (relativePicardDegreeZeroEtaleToFppf f) (forget AddCommGrpCat) =
        abelJacobiMapOfDegreeToPicZeroFppf f hx₀ d := by
  ext T D
  change ((relativePicardDegreeZeroEtaleToFppf f).app T)
      (ConcreteCategory.hom (C := Type (u + 1))
        (X := ULift.{u + 1} ((relativeEffectiveCartierDegreeSubfunctor f d).obj T))
        (Y := ToType ((relativePicardDegreeZeroEtaleSheaf f).obj.obj T))
        ((abelJacobiMapOfDegreeToPicZeroEtale f hx₀ d).app T) D) =
    ConcreteCategory.hom (C := Type (u + 1))
      (X := ULift.{u + 1} ((relativeEffectiveCartierDegreeSubfunctor f d).obj T))
      (Y := ToType ((relativePicardDegreeZeroFppfSheaf f).obj.obj T))
      ((abelJacobiMapOfDegreeToPicZeroFppf f hx₀ d).app T) D
  rw [abelJacobiMapOfDegreeToPicZeroEtale_app_apply,
    abelJacobiMapOfDegreeToPicZeroFppf_app_apply]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (relativePicardDegreeZeroToEtale_comp_etaleToFppf f) T) _

/-- **The pointed Abel–Jacobi map into the degree-zero étale relative Picard sheaf.** It sends an
`S`-point `x : T ⟶ X` to the étale-local class of `𝒪(Γₓ - x₀,T)`. -/
def abelJacobiMapToPicZeroEtale :
    yoneda.obj (Over.mk f) ⋙ uliftFunctor.{u + 1} ⟶
      (relativePicardDegreeZeroEtaleSheaf f).obj ⋙ forget AddCommGrpCat :=
  Functor.whiskerRight (graphDivisorDegreeOne f) uliftFunctor.{u + 1} ≫
    abelJacobiMapOfDegreeToPicZeroEtale f hx₀ 1

/-- `abelJacobiMapToPicZeroEtale f hx₀` is the degree-one graph-divisor transformation followed by
`abelJacobiMapOfDegreeToPicZeroEtale f hx₀ 1`. -/
theorem abelJacobiMapToPicZeroEtale_def :
    abelJacobiMapToPicZeroEtale f hx₀ =
      Functor.whiskerRight (graphDivisorDegreeOne f) uliftFunctor.{u + 1} ≫
        abelJacobiMapOfDegreeToPicZeroEtale f hx₀ 1 := by rfl

/-- `abelJacobiMapToPicZeroEtale f hx₀` is `abelJacobiMapToPicZero f hx₀` followed by the
group-valued degree-zero comparison and étale sheafification. -/
theorem abelJacobiMapToPicZeroEtale_eq :
    abelJacobiMapToPicZeroEtale f hx₀ =
      abelJacobiMapToPicZero f hx₀ ≫
        (relativePicardDegreeZeroSubfunctorIsoFunctor f).hom ≫
        relativePicardDegreeZeroToEtaleSheafOfMul f := by
  rw [abelJacobiMapToPicZeroEtale, abelJacobiMapOfDegreeToPicZeroEtale,
    abelJacobiMapToPicZero_eq, Category.assoc]

/-- `abelJacobiMapToPicZeroEtale f hx₀` evaluates on an `S`-point `x` to the étale sheafification
image of its degree-zero Picard class. -/
@[simp]
lemma abelJacobiMapToPicZeroEtale_app_apply {T : (Over S)ᵒᵖ}
    (x : (yoneda.obj (Over.mk f) ⋙ uliftFunctor.{u + 1}).obj T) :
    ConcreteCategory.hom (C := Type (u + 1))
        (X := ULift.{u + 1} (T.unop ⟶ Over.mk f))
        (Y := ToType ((relativePicardDegreeZeroEtaleSheaf f).obj.obj T))
        ((abelJacobiMapToPicZeroEtale f hx₀).app T) x =
      (relativePicardDegreeZeroToEtaleSheaf f).app T
        (relativePicardDegreeZeroAddPresheafAddEquiv f T
          (Additive.ofMul (relativePicardDegreeZeroFunctor.mk f
            ((abelJacobiMapToPicZero f hx₀).app T x).1
            ((abelJacobiMapToPicZero f hx₀).app T x).2))) := by
  rw [abelJacobiMapToPicZeroEtale_eq]
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [relativePicardDegreeZeroSubfunctorIsoFunctor_hom_app,
    relativePicardDegreeZeroToEtaleSheafOfMul_app_apply]

/-- **The pointed étale Abel–Jacobi map sends the base section `x₀` to zero.** -/
-- Fire before `abelJacobiMapToPicZeroEtale_app_apply` expands the sheafification map.
@[simp↓]
theorem abelJacobiMapToPicZeroEtale_app_basePoint (T : (Over S)ᵒᵖ) :
    ConcreteCategory.hom (C := Type (u + 1))
        (X := ULift.{u + 1} (T.unop ⟶ Over.mk f))
        (Y := ToType ((relativePicardDegreeZeroEtaleSheaf f).obj.obj T))
        ((abelJacobiMapToPicZeroEtale f hx₀).app T)
        (ULift.up (basePoint hx₀ T.unop)) = 0 := by
  rw [abelJacobiMapToPicZeroEtale]
  change (abelJacobiMapOfDegreeToPicZeroEtale f hx₀ 1).app T
    ((Functor.whiskerRight (graphDivisorDegreeOne f) uliftFunctor.{u + 1}).app T
      (ULift.up (basePoint hx₀ T.unop))) = 0
  rw [abelJacobiMapOfDegreeToPicZeroEtale_app_apply]
  have h : relativePicardDegreeZeroFunctor.mk f
      ((abelJacobiMapOfDegreeToPicZero f hx₀ 1).app T
        ((Functor.whiskerRight (graphDivisorDegreeOne f) uliftFunctor.{u + 1}).app T
          (ULift.up (basePoint hx₀ T.unop)))).1
      ((abelJacobiMapOfDegreeToPicZero f hx₀ 1).app T
        ((Functor.whiskerRight (graphDivisorDegreeOne f) uliftFunctor.{u + 1}).app T
          (ULift.up (basePoint hx₀ T.unop)))).2 = 1 := by
    apply relativePicardDegreeZeroFunctorι_app_injective f T
    rw [relativePicardDegreeZeroFunctorι_app_mk, map_one]
    have hcomp := ConcreteCategory.congr_hom (C := Type (u + 1))
      (NatTrans.congr_app (abelJacobiMapToPicZero_eq f hx₀) T)
      (ULift.up (basePoint hx₀ T.unop) :
        (yoneda.obj (Over.mk f) ⋙ uliftFunctor.{u + 1}).obj T)
    calc
      ((abelJacobiMapOfDegreeToPicZero f hx₀ 1).app T
          ((Functor.whiskerRight (graphDivisorDegreeOne f) uliftFunctor.{u + 1}).app T
            (ULift.up (basePoint hx₀ T.unop)))).1 =
          ((abelJacobiMapToPicZero f hx₀).app T
            (ULift.up (basePoint hx₀ T.unop))).1 := (congrArg Subtype.val hcomp).symm
      _ = 1 := abelJacobiMapToPicZero_app_basePoint_val f hx₀ T
  rw [h, ofMul_one, map_zero, map_zero]
  rfl

/-- The pointed fppf Abel–Jacobi map factors through the pointed étale Abel–Jacobi map via
`relativePicardDegreeZeroEtaleToFppf f`. -/
@[reassoc (attr := simp)]
theorem abelJacobiMapToPicZeroEtale_comp_whiskerRight :
    abelJacobiMapToPicZeroEtale f hx₀ ≫
      Functor.whiskerRight (relativePicardDegreeZeroEtaleToFppf f) (forget AddCommGrpCat) =
        abelJacobiMapToPicZeroFppf f hx₀ := by
  rw [abelJacobiMapToPicZeroEtale_eq, Category.assoc, Category.assoc,
    relativePicardDegreeZeroToEtaleOfMul_comp_whiskerRight, abelJacobiMapToPicZeroFppf_eq]

end DegreeZeroEtale

/-! ### Non-vacuity witnesses -/

section Witnesses

open Limits

private lemma projectiveLine_geometricallyConnected (K : Type u) [Field K] :
    GeometricallyConnected (projectiveLine K ↘ Spec (.of K)) :=
  ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun L _ x ↦ by
    let _ : Algebra K L := (Spec.preimage x).hom.toAlgebra
    have hpb : IsPullback (projectiveLine.baseChangeProjection K L)
        (projectiveLine L ↘ Spec (.of L)) (projectiveLine K ↘ Spec (.of K)) x := by
      rw [← Spec.map_preimage x]
      exact projectiveLine.isPullback_baseChangeProjection K L
    have : IsIntegral (projectiveLine L) := inferInstance
    exact hpb.isoPullback.hom.homeomorph.connectedSpace_iff.mp inferInstance⟩

/-- Non-vacuity witness over any field `K`, realized by `ℙ¹_K → Spec K` with base section `[0 : 1]`:
exhibits a proper, smooth relative-dimension-`1`, geometrically connected curve `f : X ⟶ Spec K`
with nontrivial total space, nontrivial relative Picard group `Pic_{X/K}(Spec K)`, commuting
Zariski–étale–fppf comparison triangle, monomorphic degree-zero inclusion
`relativePicardDegreeZeroEtaleSheafι f`, and base-point vanishing of
`abelJacobiMapToPicZeroEtale f hx₀`. -/
theorem exists_nontrivial_relativePicard_etale_comparison (K : Type u) [Field K] :
    ∃ (X : Scheme.{u}) (f : X ⟶ Spec (.of K)) (_ : IsProper f)
      (_ : SmoothOfRelativeDimension 1 f) (_ : GeometricallyConnected f)
      (x₀ : Spec (.of K) ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 (Spec (.of K))),
      Nontrivial X ∧
      Nontrivial ((relativePicardPresheaf f).obj
        (Opposite.op (Over.mk (𝟙 (Spec (.of K)))))) ∧
      relativePicardZariskiToEtale f ≫ relativePicardEtaleToFppf f =
        relativePicardZariskiToFppf f ∧
      Mono (relativePicardDegreeZeroEtaleSheafι f) ∧
      ∀ T : (Over (Spec (.of K)))ᵒᵖ,
        ConcreteCategory.hom (C := Type (u + 1))
          (X := ULift.{u + 1} (T.unop ⟶ Over.mk f))
          (Y := ToType ((relativePicardDegreeZeroEtaleSheaf f).obj.obj T))
          ((abelJacobiMapToPicZeroEtale f hx₀).app T)
          (ULift.up (basePoint hx₀ T.unop)) = 0 := by
  let f : projectiveLine K ⟶ Spec (.of K) := projectiveLine K ↘ Spec (.of K)
  have : GeometricallyConnected f := projectiveLine_geometricallyConnected K
  refine ⟨projectiveLine K, f, inferInstance, inferInstance, inferInstance,
    projectiveLine.infinitySection K, projectiveLine.infinitySection_over K, ?_, ?_,
    relativePicardZariskiToEtale_comp_relativePicardEtaleToFppf f, inferInstance,
    abelJacobiMapToPicZeroEtale_app_basePoint f (projectiveLine.infinitySection_over K)⟩
  · obtain ⟨y⟩ := (inferInstance : Nonempty (Spec (.of (Polynomial K))))
    obtain ⟨z⟩ := (inferInstance : Nonempty (Spec (.of K)))
    refine ⟨⟨projectiveLine.polynomialChartι K 0 y, projectiveLine.infinitySection K z,
      fun h ↦ projectiveLine.infinitySection_notMem_range_polynomialChartι K z ⟨y, h⟩⟩⟩
  · let T : (Over (Spec (.of K)))ᵒᵖ := Opposite.op (Over.mk (𝟙 (Spec (.of K))))
    let e : pullback T.unop.hom f ⟶ projectiveLine K := pullback.snd T.unop.hom f
    have : IsIso T.unop.hom := inferInstanceAs (IsIso (𝟙 (Spec (.of K))))
    have : IsIso e := inferInstance
    let a : LineBundleClass (projectiveLine K) :=
      ((projectiveLine.picardDegreeEquiv K).symm 1).toMul
    let c : (relativePicardPresheaf f).obj T :=
      QuotientGroup.mk (LineBundleClass.pullback e a)
    refine ⟨⟨c, 1, fun hc ↦ ?_⟩⟩
    obtain ⟨b, hb⟩ := (QuotientGroup.eq_one_iff _).mp hc
    have h1 : LineBundleClass.pullback e a = 1 := by
      have hb1 : b = 1 := Subsingleton.elim (α := LineBundleClass (Spec (.of K))) b 1
      rw [← hb, hb1, map_one]
    have ha1 : a = 1 := by
      calc a = LineBundleClass.pullback (inv e) (LineBundleClass.pullback e a) := by
            rw [LineBundleClass.pullback_comp, IsIso.inv_hom_id, LineBundleClass.pullback_id]
        _ = 1 := by rw [h1, ← LineBundleClass.pullbackHom_apply, map_one]
    have h := congrArg (fun x ↦ projectiveLine.picardDegreeEquiv K (Additive.ofMul x)) ha1
    simp [a] at h

/-- Concrete rational non-vacuity witness specialized to `ℙ¹_ℚ → Spec ℚ`. -/
theorem exists_nontrivial_relativePicard_etale_comparison_rat :
    ∃ (X : Scheme.{0}) (f : X ⟶ Spec (.of ℚ)) (_ : IsProper f)
      (_ : SmoothOfRelativeDimension 1 f) (_ : GeometricallyConnected f)
      (x₀ : Spec (.of ℚ) ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 (Spec (.of ℚ))),
      Nontrivial X ∧
      Nontrivial ((relativePicardPresheaf f).obj
        (Opposite.op (Over.mk (𝟙 (Spec (.of ℚ)))))) ∧
      relativePicardZariskiToEtale f ≫ relativePicardEtaleToFppf f =
        relativePicardZariskiToFppf f ∧
      Mono (relativePicardDegreeZeroEtaleSheafι f) ∧
      ∀ T : (Over (Spec (.of ℚ)))ᵒᵖ,
        ConcreteCategory.hom (C := Type 1)
          (X := ULift.{1} (T.unop ⟶ Over.mk f))
          (Y := ToType ((relativePicardDegreeZeroEtaleSheaf f).obj.obj T))
          ((abelJacobiMapToPicZeroEtale f hx₀).app T)
          (ULift.up (basePoint hx₀ T.unop)) = 0 :=
  exists_nontrivial_relativePicard_etale_comparison ℚ

end Witnesses

end

end PaperLib.AlgebraicGeometry
