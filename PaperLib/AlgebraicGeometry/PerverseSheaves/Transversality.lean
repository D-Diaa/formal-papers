module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.Recollement
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Six-Functor Transversality, Recollement Defect Triangles, Categorical Traces, and Excision

This module develops five reusable categorical pillars of Grothendieck's six-functor formalism
across monoidal, closed symmetric monoidal, and pretriangulated categories:

* **Generalized six-functor transversality (`c_{δ, f, F, G}`)**: base-change, self-transversality,
  and generalized transversality morphisms, adjoint characterization, horizontal/vertical pasting,
  pullback/pushforward compatibility, and cohomological smoothness transversality.
* **Recollement defect functors (`δ^Δ`)**: localization defect triangles over
  `CategoryTheory.Triangulated.Recollement` and `IsIso c ↔ IsZero (deltaDefectObj ...)`.
* **Relative Verdier duality and categorical traces**: `verdierDual`, `categoricalTrace`,
  `characteristicClass`, `kunnethTwistMap`, and categorical rank-twist formulas.
* **Triangulated cohomological excision**: canonical `AddEquiv`s `homAddEquivOfDistTriangLeft` and
  `homAddEquivOfDistTriangRight` with forward and inverse triangle-morphism naturality.
* **Concrete `[Nontrivial]` models**: positive/negative witnesses and sharpness counterexamples in
  `ModuleCat.{0} ℚ` and `DerivedCategory (ModuleCat.{0} ℚ)`.

## Main definitions

* `PaperLib.AlgebraicGeometry.SixFunctors.upperShriekBaseChange`,
  `PaperLib.AlgebraicGeometry.SixFunctors.selfTransversalityMap`,
  `PaperLib.AlgebraicGeometry.SixFunctors.transversalityMap`,
  `PaperLib.AlgebraicGeometry.SixFunctors.IsTransversalAt`,
  `PaperLib.AlgebraicGeometry.SixFunctors.IsTransversal`: base-change and transversality maps.
* `PaperLib.AlgebraicGeometry.SixFunctors.deltaDefectFunctor`,
  `PaperLib.AlgebraicGeometry.SixFunctors.deltaDefectObj`,
  `PaperLib.AlgebraicGeometry.SixFunctors.transversalityDeltaDefectIso`: recollement defect
  functors and defect triangles.
* `PaperLib.AlgebraicGeometry.SixFunctors.verdierDual`,
  `PaperLib.AlgebraicGeometry.SixFunctors.verdierDualMap`,
  `PaperLib.AlgebraicGeometry.SixFunctors.verdierEval`,
  `PaperLib.AlgebraicGeometry.SixFunctors.categoricalTrace`,
  `PaperLib.AlgebraicGeometry.SixFunctors.categoricalTraceAddMonoidHom`,
  `PaperLib.AlgebraicGeometry.SixFunctors.characteristicClass`,
  `PaperLib.AlgebraicGeometry.SixFunctors.kunnethTwistMap`: relative Verdier duality, categorical
  traces, and characteristic classes.
* `PaperLib.AlgebraicGeometry.SixFunctors.homAddEquivOfDistTriangLeft`,
  `PaperLib.AlgebraicGeometry.SixFunctors.homAddEquivOfDistTriangRight`: triangulated excision
  additive equivalences.

## Main results

* `PaperLib.AlgebraicGeometry.SixFunctors.transversalityMap_eq_adj`,
  `PaperLib.AlgebraicGeometry.SixFunctors.upperShriekBaseChange_comp_horiz`,
  `PaperLib.AlgebraicGeometry.SixFunctors.transversalityMap_comp_horiz`,
  `PaperLib.AlgebraicGeometry.SixFunctors.upperShriekBaseChange_comp_vert`,
  `PaperLib.AlgebraicGeometry.SixFunctors.transversalityMap_comp_vert`,
  `PaperLib.AlgebraicGeometry.SixFunctors.pullback_transversalityMap`,
  `PaperLib.AlgebraicGeometry.SixFunctors.pushforward_transversalityMap`,
  `PaperLib.AlgebraicGeometry.SixFunctors.isTransversalAt_of_cohomologicallySmooth`: functoriality,
  pasting, and smoothness criteria for transversality.
* `PaperLib.AlgebraicGeometry.SixFunctors.distTriang_transversality_deltaDefect`,
  `PaperLib.AlgebraicGeometry.SixFunctors.isIso_iff_isZero_deltaDefect`: recollement defect
  characterization of transversality.
* `PaperLib.AlgebraicGeometry.SixFunctors.characteristicClass_tensor_twist`,
  `PaperLib.AlgebraicGeometry.SixFunctors.characteristicClass_tensor_twist_smul`,
  `PaperLib.AlgebraicGeometry.SixFunctors.homAddEquivOfDistTriangLeft_naturality`,
  `PaperLib.AlgebraicGeometry.SixFunctors.homAddEquivOfDistTriangRight_naturality`: categorical
  trace twist formulas and naturality of triangulated excision.

## References

* D.-C. Cisinski and F. Déglise, *Triangulated Categories of Mixed Motives*, Springer, 2019,
  DOI `10.1007/978-3-030-33242-6`.
* M. Hoyois, *The six operations in equivariant motivic homotopy theory*, Adv. Math. 305 (2017),
  197–279, DOI `10.1016/j.aim.2016.09.031`.
* M. Artin, A. Grothendieck, and J.-L. Verdier, *Théorie des Topos et Cohomologie Étale des
  Schémas (SGA 4)*, Springer, 1972, DOI `10.1007/bfb0081551`.
* M. Kashiwara and P. Schapira, *Sheaves on Manifolds*, Springer, 1990,
  DOI `10.1007/978-3-662-02661-8`; *Categories and Sheaves*, Springer, 2005,
  DOI `10.1007/3-540-27950-4`.
-/

public section

namespace PaperLib.AlgebraicGeometry.SixFunctors

open CategoryTheory MonoidalCategory Limits Pretriangulated ZeroObject

/-! ### Part 1: Generalized six-functor transversality morphism `c_{δ, f, F, G}` -/

section UpperShriekBaseChange

variable {D_X D_Y D_W D_T : Type*} [Category* D_X] [Category* D_Y] [Category* D_W] [Category* D_T]
  {pStar : D_W ⥤ D_X} {fStar : D_T ⥤ D_Y}
  {iShriek : D_X ⥤ D_Y} {iUpperShriek : D_Y ⥤ D_X}
  {δShriek : D_W ⥤ D_T} {δUpperShriek : D_T ⥤ D_W}
  (adjI : iShriek ⊣ iUpperShriek) (adjδ : δShriek ⊣ δUpperShriek)
  (bc : pStar ⋙ iShriek ≅ δShriek ⋙ fStar)

/-- The upper-shriek base-change morphism `p^* δ^! G ⟶ i^! f^* G` associated to right adjunctions
`i_! ⊣ i^!` and `δ_! ⊣ δ^!` and a proper base-change isomorphism `i_! p^* ≅ f^* δ_!`, defined as the
right adjunct of `(bc.hom.app (δ^! G)) ≫ f^* (adjδ.counit.app G)`. -/
def upperShriekBaseChange (G : D_T) :
    pStar.obj (δUpperShriek.obj G) ⟶ iUpperShriek.obj (fStar.obj G) :=
  adjI.homEquiv (pStar.obj (δUpperShriek.obj G)) (fStar.obj G)
    (bc.hom.app (δUpperShriek.obj G) ≫ fStar.map (adjδ.counit.app G))

lemma upperShriekBaseChange_def (G : D_T) :
    upperShriekBaseChange adjI adjδ bc G =
      adjI.homEquiv (pStar.obj (δUpperShriek.obj G)) (fStar.obj G)
        (bc.hom.app (δUpperShriek.obj G) ≫ fStar.map (adjδ.counit.app G)) := by rfl

@[simp, grind =]
lemma homEquiv_symm_upperShriekBaseChange (G : D_T) :
    (adjI.homEquiv (pStar.obj (δUpperShriek.obj G)) (fStar.obj G)).symm
        (upperShriekBaseChange adjI adjδ bc G) =
      bc.hom.app (δUpperShriek.obj G) ≫ fStar.map (adjδ.counit.app G) :=
  (adjI.homEquiv _ _).left_inv _

@[reassoc (attr := simp)]
lemma map_upperShriekBaseChange_comp_counit (G : D_T) :
    iShriek.map (upperShriekBaseChange adjI adjδ bc G) ≫ adjI.counit.app (fStar.obj G) =
      bc.hom.app (δUpperShriek.obj G) ≫ fStar.map (adjδ.counit.app G) := by
  simpa only [Adjunction.homEquiv_counit] using homEquiv_symm_upperShriekBaseChange adjI adjδ bc G

/-- Naturality of `upperShriekBaseChange` in `G : D_T`. -/
@[reassoc]
theorem upperShriekBaseChange_naturality {G₁ G₂ : D_T} (g : G₁ ⟶ G₂) :
    pStar.map (δUpperShriek.map g) ≫ upperShriekBaseChange adjI adjδ bc G₂ =
      upperShriekBaseChange adjI adjδ bc G₁ ≫ iUpperShriek.map (fStar.map g) := by
  apply (adjI.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm,
    homEquiv_symm_upperShriekBaseChange, homEquiv_symm_upperShriekBaseChange]
  have hbc := bc.hom.naturality (δUpperShriek.map g)
  have hε := adjδ.counit.naturality g
  dsimp at hbc hε
  rw [reassoc_of% hbc, ← fStar.map_comp, hε, fStar.map_comp, Category.assoc]

/-- Bundled natural transformation `δ^! ⋙ p^* ⟶ f^* ⋙ i^!` induced by `upperShriekBaseChange`. -/
@[expose, simps]
def upperShriekBaseChangeNatTrans : δUpperShriek ⋙ pStar ⟶ fStar ⋙ iUpperShriek where
  app G := upperShriekBaseChange adjI adjδ bc G
  naturality _ _ g := upperShriekBaseChange_naturality adjI adjδ bc g

lemma upperShriekBaseChangeNatTrans_def :
    upperShriekBaseChangeNatTrans adjI adjδ bc =
      { app := fun G ↦ upperShriekBaseChange adjI adjδ bc G
        naturality := fun _ _ g ↦ upperShriekBaseChange_naturality adjI adjδ bc g } := by rfl

end UpperShriekBaseChange

section SelfTransversality

variable {D_X D_Y : Type*} [Category* D_X] [MonoidalCategory D_X] [Category* D_Y]
  [MonoidalCategory D_Y] {iStar : D_Y ⥤ D_X} {iShriek : D_X ⥤ D_Y} {iUpperShriek : D_Y ⥤ D_X}
  (adjI : iShriek ⊣ iUpperShriek)
  (projI : ∀ (A : D_Y) (B : D_X), iShriek.obj (iStar.obj A ⊗ B) ≅ A ⊗ iShriek.obj B)

/-- The self-transversality morphism `i^* F ⊗ i^! G ⟶ i^! (F ⊗ G)` via `i_! ⊣ i^!` and `projI`. -/
def selfTransversalityMap (F G : D_Y) :
    iStar.obj F ⊗ iUpperShriek.obj G ⟶ iUpperShriek.obj (F ⊗ G) :=
  adjI.homEquiv (iStar.obj F ⊗ iUpperShriek.obj G) (F ⊗ G)
    ((projI F (iUpperShriek.obj G)).hom ≫ F ◁ adjI.counit.app G)

lemma selfTransversalityMap_def (F G : D_Y) :
    selfTransversalityMap adjI projI F G =
      adjI.homEquiv (iStar.obj F ⊗ iUpperShriek.obj G) (F ⊗ G)
        ((projI F (iUpperShriek.obj G)).hom ≫ F ◁ adjI.counit.app G) := by rfl

@[simp, grind =]
lemma homEquiv_symm_selfTransversalityMap (F G : D_Y) :
    (adjI.homEquiv (iStar.obj F ⊗ iUpperShriek.obj G) (F ⊗ G)).symm
        (selfTransversalityMap adjI projI F G) =
      (projI F (iUpperShriek.obj G)).hom ≫ F ◁ adjI.counit.app G :=
  (adjI.homEquiv _ _).left_inv _

/-- Naturality of `selfTransversalityMap` in its first argument `F : D_Y`. -/
@[reassoc]
theorem selfTransversalityMap_naturality_left {F₁ F₂ : D_Y} (u : F₁ ⟶ F₂) (G : D_Y)
    (hproj : iShriek.map (iStar.map u ▷ iUpperShriek.obj G) ≫ (projI F₂ (iUpperShriek.obj G)).hom =
      (projI F₁ (iUpperShriek.obj G)).hom ≫ (u ▷ iShriek.obj (iUpperShriek.obj G))) :
    (iStar.map u ▷ iUpperShriek.obj G) ≫ selfTransversalityMap adjI projI F₂ G =
      selfTransversalityMap adjI projI F₁ G ≫ iUpperShriek.map (u ▷ G) := by
  apply (adjI.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm,
    homEquiv_symm_selfTransversalityMap, homEquiv_symm_selfTransversalityMap,
    reassoc_of% hproj, ← whisker_exchange, Category.assoc]
  rfl

/-- Naturality of `selfTransversalityMap` in its second argument `G : D_Y`. -/
@[reassoc]
theorem selfTransversalityMap_naturality_right (F : D_Y) {G₁ G₂ : D_Y} (v : G₁ ⟶ G₂)
    (hproj : iShriek.map (iStar.obj F ◁ iUpperShriek.map v) ≫ (projI F (iUpperShriek.obj G₂)).hom =
      (projI F (iUpperShriek.obj G₁)).hom ≫ (F ◁ iShriek.map (iUpperShriek.map v))) :
    (iStar.obj F ◁ iUpperShriek.map v) ≫ selfTransversalityMap adjI projI F G₂ =
      selfTransversalityMap adjI projI F G₁ ≫ iUpperShriek.map (F ◁ v) := by
  apply (adjI.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm,
    homEquiv_symm_selfTransversalityMap, homEquiv_symm_selfTransversalityMap]
  have hε := adjI.counit.naturality v
  dsimp at hε
  rw [reassoc_of% hproj, ← whiskerLeft_comp, hε, whiskerLeft_comp, Category.assoc]

end SelfTransversality

section GeneralTransversality

variable {D_X D_Y D_W D_T : Type*}
  [Category* D_X] [MonoidalCategory D_X] [Category* D_Y] [MonoidalCategory D_Y]
  [Category* D_W] [Category* D_T]
  {iStar : D_Y ⥤ D_X} {pStar : D_W ⥤ D_X} {fStar : D_T ⥤ D_Y}
  {iShriek : D_X ⥤ D_Y} {iUpperShriek : D_Y ⥤ D_X}
  {δShriek : D_W ⥤ D_T} {δUpperShriek : D_T ⥤ D_W}
  (adjI : iShriek ⊣ iUpperShriek) (adjδ : δShriek ⊣ δUpperShriek)
  (projI : ∀ (A : D_Y) (B : D_X), iShriek.obj (iStar.obj A ⊗ B) ≅ A ⊗ iShriek.obj B)
  (bc : pStar ⋙ iShriek ≅ δShriek ⋙ fStar)

/-- The generalized six-functor transversality morphism
`c_{δ, f, F, G} : i^* F ⊗ p^* (δ^! G) ⟶ i^! (F ⊗ f^* G)`, defined by whiskering
`upperShriekBaseChange` with `i^* F` and composing with `selfTransversalityMap`. -/
def transversalityMap (F : D_Y) (G : D_T) :
    iStar.obj F ⊗ pStar.obj (δUpperShriek.obj G) ⟶ iUpperShriek.obj (F ⊗ fStar.obj G) :=
  (iStar.obj F ◁ upperShriekBaseChange adjI adjδ bc G) ≫
    selfTransversalityMap adjI projI F (fStar.obj G)

lemma transversalityMap_def (F : D_Y) (G : D_T) :
    transversalityMap adjI adjδ projI bc F G =
      (iStar.obj F ◁ upperShriekBaseChange adjI adjδ bc G) ≫
        selfTransversalityMap adjI projI F (fStar.obj G) := by rfl

/-- Naturality of `transversalityMap` in `F : D_Y`. -/
@[reassoc]
theorem transversalityMap_naturality_left {F₁ F₂ : D_Y} (u : F₁ ⟶ F₂) (G : D_T)
    (hproj : iShriek.map (iStar.map u ▷ iUpperShriek.obj (fStar.obj G)) ≫
        (projI F₂ (iUpperShriek.obj (fStar.obj G))).hom =
      (projI F₁ (iUpperShriek.obj (fStar.obj G))).hom ≫
        (u ▷ iShriek.obj (iUpperShriek.obj (fStar.obj G)))) :
    (iStar.map u ▷ pStar.obj (δUpperShriek.obj G)) ≫
        transversalityMap adjI adjδ projI bc F₂ G =
      transversalityMap adjI adjδ projI bc F₁ G ≫ iUpperShriek.map (u ▷ fStar.obj G) := by
  rw [transversalityMap_def, transversalityMap_def, ← whisker_exchange_assoc,
    selfTransversalityMap_naturality_left adjI projI u (fStar.obj G) hproj, Category.assoc]

/-- Naturality of `transversalityMap` in `G : D_T`. -/
@[reassoc]
theorem transversalityMap_naturality_right (F : D_Y) {G₁ G₂ : D_T} (v : G₁ ⟶ G₂)
    (hproj : iShriek.map (iStar.obj F ◁ iUpperShriek.map (fStar.map v)) ≫
        (projI F (iUpperShriek.obj (fStar.obj G₂))).hom =
      (projI F (iUpperShriek.obj (fStar.obj G₁))).hom ≫
        (F ◁ iShriek.map (iUpperShriek.map (fStar.map v)))) :
    (iStar.obj F ◁ pStar.map (δUpperShriek.map v)) ≫
        transversalityMap adjI adjδ projI bc F G₂ =
      transversalityMap adjI adjδ projI bc F G₁ ≫ iUpperShriek.map (F ◁ fStar.map v) := by
  rw [transversalityMap_def, transversalityMap_def, ← whiskerLeft_comp_assoc,
    upperShriekBaseChange_naturality, whiskerLeft_comp_assoc,
    selfTransversalityMap_naturality_right adjI projI F (fStar.map v) hproj, Category.assoc]

/-- Direct adjoint characterization of `transversalityMap`: whenever `projI F -` is natural along
`upperShriekBaseChange`, `transversalityMap` is the right adjunct under `adjI : iShriek ⊣
iUpperShriek` of `(projI F _).hom ≫ (F ◁ bc.hom.app _) ≫ (F ◁ fStar.map (adjδ.counit.app G))`. -/
theorem transversalityMap_eq_adj (F : D_Y) (G : D_T)
    (hproj : iShriek.map (iStar.obj F ◁ upperShriekBaseChange adjI adjδ bc G) ≫
        (projI F (iUpperShriek.obj (fStar.obj G))).hom =
      (projI F (pStar.obj (δUpperShriek.obj G))).hom ≫
        (F ◁ iShriek.map (upperShriekBaseChange adjI adjδ bc G))) :
    transversalityMap adjI adjδ projI bc F G =
      adjI.homEquiv (iStar.obj F ⊗ pStar.obj (δUpperShriek.obj G)) (F ⊗ fStar.obj G)
        ((projI F (pStar.obj (δUpperShriek.obj G))).hom ≫
          (F ◁ bc.hom.app (δUpperShriek.obj G)) ≫
          (F ◁ fStar.map (adjδ.counit.app G))) := by
  apply (adjI.homEquiv _ _).symm.injective
  rw [Equiv.symm_apply_apply, transversalityMap_def, Adjunction.homEquiv_naturality_left_symm,
    homEquiv_symm_selfTransversalityMap, reassoc_of% hproj, ← whiskerLeft_comp,
    map_upperShriekBaseChange_comp_counit, whiskerLeft_comp]

/-- Pairwise six-functor transversality at `(F, G)`: `c_{δ, f, F, G}` is an isomorphism in `D_X`. -/
def IsTransversalAt (F : D_Y) (G : D_T) : Prop := IsIso (transversalityMap adjI adjδ projI bc F G)

@[simp, grind =]
lemma isTransversalAt_iff (F : D_Y) (G : D_T) :
    IsTransversalAt adjI adjδ projI bc F G ↔ IsIso (transversalityMap adjI adjδ projI bc F G) :=
  Iff.rfl

/-- Six-functor `F`-transversality at the monoidal unit `𝟙_ D_T`. -/
def IsTransversal [MonoidalCategory D_T] (F : D_Y) : Prop :=
  IsTransversalAt adjI adjδ projI bc F (𝟙_ D_T)

@[simp, grind =]
lemma isTransversal_iff [MonoidalCategory D_T] (F : D_Y) :
    IsTransversal adjI adjδ projI bc F ↔
      IsIso (transversalityMap adjI adjδ projI bc F (𝟙_ D_T)) := Iff.rfl

/-- Invariance of `IsTransversalAt` under an isomorphism `F₁ ≅ F₂` in `D_Y`. -/
theorem isTransversalAt_congr_left {F₁ F₂ : D_Y} (eF : F₁ ≅ F₂) (G : D_T)
    (hproj : iShriek.map (iStar.map eF.hom ▷ iUpperShriek.obj (fStar.obj G)) ≫
        (projI F₂ (iUpperShriek.obj (fStar.obj G))).hom =
      (projI F₁ (iUpperShriek.obj (fStar.obj G))).hom ≫
        (eF.hom ▷ iShriek.obj (iUpperShriek.obj (fStar.obj G)))) :
    IsTransversalAt adjI adjδ projI bc F₁ G ↔ IsTransversalAt adjI adjδ projI bc F₂ G := by
  rw [isTransversalAt_iff, isTransversalAt_iff]
  let eSrc := tensorIso (iStar.mapIso eF) (Iso.refl (pStar.obj (δUpperShriek.obj G)))
  let eTgt := iUpperShriek.mapIso (tensorIso eF (Iso.refl (fStar.obj G)))
  have hcomm : eSrc.hom ≫ transversalityMap adjI adjδ projI bc F₂ G =
      transversalityMap adjI adjδ projI bc F₁ G ≫ eTgt.hom := by
    simpa [eSrc, eTgt] using transversalityMap_naturality_left adjI adjδ projI bc eF.hom G hproj
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have hcomp : IsIso (transversalityMap adjI adjδ projI bc F₁ G ≫ eTgt.hom) := inferInstance
    rw [← hcomm] at hcomp; exact IsIso.of_isIso_comp_left eSrc.hom _
  · have hcomp : IsIso (eSrc.hom ≫ transversalityMap adjI adjδ projI bc F₂ G) := inferInstance
    rw [hcomm] at hcomp; exact IsIso.of_isIso_comp_right _ eTgt.hom

/-- Invariance of `IsTransversalAt` under an isomorphism `G₁ ≅ G₂` in `D_T`. -/
theorem isTransversalAt_congr_right (F : D_Y) {G₁ G₂ : D_T} (eG : G₁ ≅ G₂)
    (hproj : iShriek.map (iStar.obj F ◁ iUpperShriek.map (fStar.map eG.hom)) ≫
        (projI F (iUpperShriek.obj (fStar.obj G₂))).hom =
      (projI F (iUpperShriek.obj (fStar.obj G₁))).hom ≫
        (F ◁ iShriek.map (iUpperShriek.map (fStar.map eG.hom)))) :
    IsTransversalAt adjI adjδ projI bc F G₁ ↔ IsTransversalAt adjI adjδ projI bc F G₂ := by
  rw [isTransversalAt_iff, isTransversalAt_iff]
  let eSrc := tensorIso (Iso.refl (iStar.obj F)) (pStar.mapIso (δUpperShriek.mapIso eG))
  let eTgt := iUpperShriek.mapIso (tensorIso (Iso.refl F) (fStar.mapIso eG))
  have hcomm : eSrc.hom ≫ transversalityMap adjI adjδ projI bc F G₂ =
      transversalityMap adjI adjδ projI bc F G₁ ≫ eTgt.hom := by
    simpa [eSrc, eTgt] using transversalityMap_naturality_right adjI adjδ projI bc F eG.hom hproj
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have hcomp : IsIso (transversalityMap adjI adjδ projI bc F G₁ ≫ eTgt.hom) := inferInstance
    rw [← hcomm] at hcomp; exact IsIso.of_isIso_comp_left eSrc.hom _
  · have hcomp : IsIso (eSrc.hom ≫ transversalityMap adjI adjδ projI bc F G₂) := inferInstance
    rw [hcomm] at hcomp; exact IsIso.of_isIso_comp_right _ eTgt.hom

/-- Invariance of `IsTransversal` under an isomorphism `F₁ ≅ F₂` in `D_Y`. -/
theorem isTransversal_congr [MonoidalCategory D_T] {F₁ F₂ : D_Y} (eF : F₁ ≅ F₂)
    (hproj : iShriek.map (iStar.map eF.hom ▷ iUpperShriek.obj (fStar.obj (𝟙_ D_T))) ≫
        (projI F₂ (iUpperShriek.obj (fStar.obj (𝟙_ D_T)))).hom =
      (projI F₁ (iUpperShriek.obj (fStar.obj (𝟙_ D_T)))).hom ≫
        (eF.hom ▷ iShriek.obj (iUpperShriek.obj (fStar.obj (𝟙_ D_T))))) :
    IsTransversal adjI adjδ projI bc F₁ ↔ IsTransversal adjI adjδ projI bc F₂ :=
  isTransversalAt_congr_left adjI adjδ projI bc eF (𝟙_ D_T) hproj

end GeneralTransversality

/-! ### Horizontal and vertical pasting and cohomological smoothness -/

section HorizontalPasting

variable {D_X' D_X D_Y D_W' D_W D_T : Type*}
  [Category* D_X'] [Category* D_X] [Category* D_Y] [Category* D_W'] [Category* D_W] [Category* D_T]
  {p'Star : D_W' ⥤ D_X'} {pStar : D_W ⥤ D_X} {fStar : D_T ⥤ D_Y}
  {sShriek : D_X' ⥤ D_X} {iShriek : D_X ⥤ D_Y} {rShriek : D_W' ⥤ D_W} {δShriek : D_W ⥤ D_T}

/-- Horizontally pasted proper base-change `p'^* ⋙ (s_! ⋙ i_!) ≅ (r_! ⋙ δ_!) ⋙ f^*`. -/
def horizPasteBaseChange (bcLeft : p'Star ⋙ sShriek ≅ rShriek ⋙ pStar)
    (bcRight : pStar ⋙ iShriek ≅ δShriek ⋙ fStar) :
    p'Star ⋙ (sShriek ⋙ iShriek) ≅ (rShriek ⋙ δShriek) ⋙ fStar :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight bcLeft iShriek ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft rShriek bcRight ≪≫
    (Functor.associator _ _ _).symm

lemma horizPasteBaseChange_def (bcLeft : p'Star ⋙ sShriek ≅ rShriek ⋙ pStar)
    (bcRight : pStar ⋙ iShriek ≅ δShriek ⋙ fStar) :
    horizPasteBaseChange bcLeft bcRight =
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight bcLeft iShriek ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft rShriek bcRight ≪≫
        (Functor.associator _ _ _).symm := by rfl

@[simp]
lemma horizPasteBaseChange_hom_app (bcLeft : p'Star ⋙ sShriek ≅ rShriek ⋙ pStar)
    (bcRight : pStar ⋙ iShriek ≅ δShriek ⋙ fStar) (W : D_W') :
    (horizPasteBaseChange bcLeft bcRight).hom.app W =
      iShriek.map (bcLeft.hom.app W) ≫ bcRight.hom.app (rShriek.obj W) := by
  simp [horizPasteBaseChange]

/-- Unconditional horizontal pasting of `upperShriekBaseChange` under `adjS.comp adjI`. -/
theorem upperShriekBaseChange_comp_horiz {sUpperShriek : D_X ⥤ D_X'} {iUpperShriek : D_Y ⥤ D_X}
    {rUpperShriek : D_W ⥤ D_W'} {δUpperShriek : D_T ⥤ D_W}
    (adjS : sShriek ⊣ sUpperShriek) (adjI : iShriek ⊣ iUpperShriek)
    (adjR : rShriek ⊣ rUpperShriek) (adjδ : δShriek ⊣ δUpperShriek)
    (bcLeft : p'Star ⋙ sShriek ≅ rShriek ⋙ pStar) (bcRight : pStar ⋙ iShriek ≅ δShriek ⋙ fStar)
    (G : D_T) :
    upperShriekBaseChange (adjS.comp adjI) (adjR.comp adjδ)
        (horizPasteBaseChange bcLeft bcRight) G =
      upperShriekBaseChange adjS adjR bcLeft (δUpperShriek.obj G) ≫
        sUpperShriek.map (upperShriekBaseChange adjI adjδ bcRight G) := by
  apply ((adjS.comp adjI).homEquiv _ _).symm.injective
  rw [homEquiv_symm_upperShriekBaseChange, Adjunction.comp_homEquiv]
  dsimp only [Equiv.symm_trans_apply, Functor.comp_obj]
  rw [Adjunction.comp_counit_app, Adjunction.homEquiv_naturality_right_symm,
    homEquiv_symm_upperShriekBaseChange, Category.assoc, Adjunction.homEquiv_naturality_left_symm,
    Adjunction.homEquiv_naturality_left_symm, homEquiv_symm_upperShriekBaseChange]
  have hnat := bcRight.hom.naturality (adjR.counit.app (δUpperShriek.obj G))
  dsimp at hnat ⊢
  rw [horizPasteBaseChange_hom_app, Functor.map_comp, Category.assoc, reassoc_of% hnat]

/-- Horizontal pasting diagram for generalized transversality morphisms across composable squares
`(s, r, p', p)` and `(i, δ, p, f)` equipped with compatible composition isomorphisms. -/
theorem transversalityMap_comp_horiz [MonoidalCategory D_X'] [MonoidalCategory D_X]
    [MonoidalCategory D_Y] {sStar : D_X ⥤ D_X'} {iStar : D_Y ⥤ D_X} {isStar : D_Y ⥤ D_X'}
    {sUpperShriek : D_X ⥤ D_X'} {iUpperShriek : D_Y ⥤ D_X}
    {isShriek : D_X' ⥤ D_Y} {isUpperShriek : D_Y ⥤ D_X'}
    {rUpperShriek : D_W ⥤ D_W'} {δUpperShriek : D_T ⥤ D_W}
    {δrShriek : D_W' ⥤ D_T} {δrUpperShriek : D_T ⥤ D_W'}
    (adjS : sShriek ⊣ sUpperShriek) (adjI : iShriek ⊣ iUpperShriek)
    (adjIS : isShriek ⊣ isUpperShriek) (adjR : rShriek ⊣ rUpperShriek)
    (adjδ : δShriek ⊣ δUpperShriek) (adjδR : δrShriek ⊣ δrUpperShriek)
    (projS : ∀ (A : D_X) (B : D_X'), sShriek.obj (sStar.obj A ⊗ B) ≅ A ⊗ sShriek.obj B)
    (projI : ∀ (A : D_Y) (B : D_X), iShriek.obj (iStar.obj A ⊗ B) ≅ A ⊗ iShriek.obj B)
    (projIS : ∀ (A : D_Y) (B : D_X'), isShriek.obj (isStar.obj A ⊗ B) ≅ A ⊗ isShriek.obj B)
    (bcLeft : p'Star ⋙ sShriek ≅ rShriek ⋙ pStar)
    (bcRight : pStar ⋙ iShriek ≅ δShriek ⋙ fStar)
    (bcComp : p'Star ⋙ isShriek ≅ δrShriek ⋙ fStar) (F : D_Y) (G : D_T)
    (isoStar : sStar.obj (iStar.obj F) ≅ isStar.obj F)
    (isoUpperI₁ : sUpperShriek.obj (iUpperShriek.obj (fStar.obj G)) ≅
      isUpperShriek.obj (fStar.obj G))
    (isoUpperI₂ : sUpperShriek.obj (iUpperShriek.obj (F ⊗ fStar.obj G)) ≅
      isUpperShriek.obj (F ⊗ fStar.obj G))
    (isoUpperδ : rUpperShriek.obj (δUpperShriek.obj G) ≅ δrUpperShriek.obj G)
    (hbc : upperShriekBaseChange adjS adjR bcLeft (δUpperShriek.obj G) ≫
        sUpperShriek.map (upperShriekBaseChange adjI adjδ bcRight G) ≫ isoUpperI₁.hom =
      p'Star.map isoUpperδ.hom ≫ upperShriekBaseChange adjIS adjδR bcComp G)
    (hself : selfTransversalityMap adjS projS (iStar.obj F) (iUpperShriek.obj (fStar.obj G)) ≫
        sUpperShriek.map (selfTransversalityMap adjI projI F (fStar.obj G)) ≫ isoUpperI₂.hom =
      (isoStar.hom ⊗ₘ isoUpperI₁.hom) ≫ selfTransversalityMap adjIS projIS F (fStar.obj G))
    (hprojS : sShriek.map (sStar.obj (iStar.obj F) ◁
        sUpperShriek.map (upperShriekBaseChange adjI adjδ bcRight G)) ≫
        (projS (iStar.obj F) (sUpperShriek.obj (iUpperShriek.obj (fStar.obj G)))).hom =
      (projS (iStar.obj F) (sUpperShriek.obj (pStar.obj (δUpperShriek.obj G)))).hom ≫
        (iStar.obj F ◁ sShriek.map
          (sUpperShriek.map (upperShriekBaseChange adjI adjδ bcRight G)))) :
    transversalityMap adjS adjR projS bcLeft (iStar.obj F) (δUpperShriek.obj G) ≫
        sUpperShriek.map (transversalityMap adjI adjδ projI bcRight F G) ≫ isoUpperI₂.hom =
      (isoStar.hom ⊗ₘ p'Star.map isoUpperδ.hom) ≫
        transversalityMap adjIS adjδR projIS bcComp F G := by
  rw [transversalityMap_def adjS, transversalityMap_def adjI, transversalityMap_def adjIS,
    sUpperShriek.map_comp, Category.assoc, Category.assoc,
    ← selfTransversalityMap_naturality_right_assoc adjS projS (iStar.obj F)
      (upperShriekBaseChange adjI adjδ bcRight G) hprojS,
    hself, ← whiskerLeft_comp_assoc]
  have hexch : (sStar.obj (iStar.obj F) ◁
      (upperShriekBaseChange adjS adjR bcLeft (δUpperShriek.obj G) ≫
        sUpperShriek.map (upperShriekBaseChange adjI adjδ bcRight G))) ≫
      (isoStar.hom ⊗ₘ isoUpperI₁.hom) =
      (isoStar.hom ⊗ₘ p'Star.map isoUpperδ.hom) ≫
        (isStar.obj F ◁ upperShriekBaseChange adjIS adjδR bcComp G) := by
    simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
      Category.assoc, hbc]
  rw [reassoc_of% hexch]

end HorizontalPasting

section VerticalPasting

variable {D_X' D_Y' D_X D_Y D_W D_T : Type*}
  [Category* D_X'] [Category* D_Y'] [Category* D_X] [Category* D_Y] [Category* D_W] [Category* D_T]
  {hStar : D_X ⥤ D_X'} {gStar : D_Y ⥤ D_Y'} {pStar : D_W ⥤ D_X} {fStar : D_T ⥤ D_Y}
  {i'Shriek : D_X' ⥤ D_Y'} {i'UpperShriek : D_Y' ⥤ D_X'}
  {iShriek : D_X ⥤ D_Y} {iUpperShriek : D_Y ⥤ D_X}
  {δShriek : D_W ⥤ D_T} {δUpperShriek : D_T ⥤ D_W}

/-- Vertically pasted proper base-change isomorphism `(p^* ⋙ h^*) ⋙ i'_! ≅ δ_! ⋙ (f^* ⋙ g^*)`. -/
def vertPasteBaseChange (bcTop : hStar ⋙ i'Shriek ≅ iShriek ⋙ gStar)
    (bcBot : pStar ⋙ iShriek ≅ δShriek ⋙ fStar) :
    (pStar ⋙ hStar) ⋙ i'Shriek ≅ δShriek ⋙ (fStar ⋙ gStar) :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft pStar bcTop ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight bcBot gStar ≪≫
    Functor.associator _ _ _

lemma vertPasteBaseChange_def (bcTop : hStar ⋙ i'Shriek ≅ iShriek ⋙ gStar)
    (bcBot : pStar ⋙ iShriek ≅ δShriek ⋙ fStar) :
    vertPasteBaseChange bcTop bcBot =
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft pStar bcTop ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight bcBot gStar ≪≫
        Functor.associator _ _ _ := by rfl

@[simp]
lemma vertPasteBaseChange_hom_app (bcTop : hStar ⋙ i'Shriek ≅ iShriek ⋙ gStar)
    (bcBot : pStar ⋙ iShriek ≅ δShriek ⋙ fStar) (W : D_W) :
    (vertPasteBaseChange bcTop bcBot).hom.app W =
      bcTop.hom.app (pStar.obj W) ≫ gStar.map (bcBot.hom.app W) := by
  simp [vertPasteBaseChange]

/-- Unconditional vertical pasting of `upperShriekBaseChange`:
`b_{δ, fg, G} = h^*(b_{δ, f, G}) ≫ b_{i, g, f^* G}`. -/
theorem upperShriekBaseChange_comp_vert (adjI' : i'Shriek ⊣ i'UpperShriek)
    (adjI : iShriek ⊣ iUpperShriek) (adjδ : δShriek ⊣ δUpperShriek)
    (bcTop : hStar ⋙ i'Shriek ≅ iShriek ⋙ gStar) (bcBot : pStar ⋙ iShriek ≅ δShriek ⋙ fStar)
    (G : D_T) :
    upperShriekBaseChange adjI' adjδ (vertPasteBaseChange bcTop bcBot) G =
      hStar.map (upperShriekBaseChange adjI adjδ bcBot G) ≫
        upperShriekBaseChange adjI' adjI bcTop (fStar.obj G) := by
  apply (adjI'.homEquiv _ _).symm.injective
  rw [homEquiv_symm_upperShriekBaseChange, Adjunction.homEquiv_naturality_left_symm]
  dsimp only [Functor.comp_obj, Functor.comp_map]
  rw [homEquiv_symm_upperShriekBaseChange]
  have hnat := bcTop.hom.naturality (upperShriekBaseChange adjI adjδ bcBot G)
  dsimp at hnat ⊢
  rw [reassoc_of% hnat, ← gStar.map_comp, map_upperShriekBaseChange_comp_counit,
    gStar.map_comp, vertPasteBaseChange_hom_app, Category.assoc]

/-- Unconditional vertical pasting of `transversalityMap`. -/
theorem transversalityMap_comp_vert [MonoidalCategory D_X'] [MonoidalCategory D_Y']
    {i'Star : D_Y' ⥤ D_X'} (adjI' : i'Shriek ⊣ i'UpperShriek)
    (adjI : iShriek ⊣ iUpperShriek) (adjδ : δShriek ⊣ δUpperShriek)
    (projI' : ∀ (A : D_Y') (B : D_X'), i'Shriek.obj (i'Star.obj A ⊗ B) ≅ A ⊗ i'Shriek.obj B)
    (bcTop : hStar ⋙ i'Shriek ≅ iShriek ⋙ gStar) (bcBot : pStar ⋙ iShriek ≅ δShriek ⋙ fStar)
    (F : D_Y') (G : D_T) :
    transversalityMap adjI' adjδ projI' (vertPasteBaseChange bcTop bcBot) F G =
      (i'Star.obj F ◁ hStar.map (upperShriekBaseChange adjI adjδ bcBot G)) ≫
        transversalityMap adjI' adjI projI' bcTop F (fStar.obj G) := by
  rw [transversalityMap_def, transversalityMap_def,
    upperShriekBaseChange_comp_vert adjI' adjI adjδ bcTop bcBot G, whiskerLeft_comp, Category.assoc]
  rfl

/-- Pullback compatibility of `transversalityMap` along strong monoidal `(h^*, g^*)`. -/
theorem pullback_transversalityMap [MonoidalCategory D_X'] [MonoidalCategory D_Y']
    [MonoidalCategory D_X] [MonoidalCategory D_Y] {i'Star : D_Y' ⥤ D_X'} {iStar : D_Y ⥤ D_X}
    [hStar.Monoidal] [gStar.Monoidal] (adjI' : i'Shriek ⊣ i'UpperShriek)
    (adjI : iShriek ⊣ iUpperShriek) (adjδ : δShriek ⊣ δUpperShriek)
    (projI' : ∀ (A : D_Y') (B : D_X'), i'Shriek.obj (i'Star.obj A ⊗ B) ≅ A ⊗ i'Shriek.obj B)
    (projI : ∀ (A : D_Y) (B : D_X), iShriek.obj (iStar.obj A ⊗ B) ≅ A ⊗ iShriek.obj B)
    (bcTop : hStar ⋙ i'Shriek ≅ iShriek ⋙ gStar) (bcBot : pStar ⋙ iShriek ≅ δShriek ⋙ fStar)
    (commStar : iStar ⋙ hStar ≅ gStar ⋙ i'Star) (H : D_Y) (G : D_T)
    (hselfPull : hStar.map (selfTransversalityMap adjI projI H (fStar.obj G)) ≫
        upperShriekBaseChange adjI' adjI bcTop (H ⊗ fStar.obj G) =
      Functor.OplaxMonoidal.δ hStar (iStar.obj H) (iUpperShriek.obj (fStar.obj G)) ≫
        (commStar.hom.app H ▷ hStar.obj (iUpperShriek.obj (fStar.obj G))) ≫
        transversalityMap adjI' adjI projI' bcTop (gStar.obj H) (fStar.obj G) ≫
        i'UpperShriek.map (Functor.LaxMonoidal.μ gStar H (fStar.obj G))) :
    hStar.map (transversalityMap adjI adjδ projI bcBot H G) ≫
        upperShriekBaseChange adjI' adjI bcTop (H ⊗ fStar.obj G) =
      Functor.OplaxMonoidal.δ hStar (iStar.obj H) (pStar.obj (δUpperShriek.obj G)) ≫
        (commStar.hom.app H ▷ hStar.obj (pStar.obj (δUpperShriek.obj G))) ≫
        transversalityMap adjI' adjδ projI' (vertPasteBaseChange bcTop bcBot) (gStar.obj H) G ≫
        i'UpperShriek.map (Functor.LaxMonoidal.μ gStar H (fStar.obj G)) := by
  rw [transversalityMap_def adjI, hStar.map_comp, Category.assoc, hselfPull,
    Functor.Monoidal.map_whiskerLeft_assoc, Functor.Monoidal.μ_δ_assoc, whisker_exchange_assoc,
    transversalityMap_comp_vert adjI' adjI adjδ projI' bcTop bcBot (gStar.obj H) G, Category.assoc]
  rfl

/-- Left vertical pushforward comparison morphism induced by `adjH : h^* ⊣ h_*` and `g^* ⊣ g_*`. -/
def pushforwardTransversalityLeft [MonoidalCategory D_X'] [MonoidalCategory D_X]
    {i'Star : D_Y' ⥤ D_X'} {iStar : D_Y ⥤ D_X} [hStar.Monoidal]
    {hLowerStar : D_X' ⥤ D_X} {gLowerStar : D_Y' ⥤ D_Y}
    (adjH : hStar ⊣ hLowerStar) (adjG : gStar ⊣ gLowerStar)
    (commStar : iStar ⋙ hStar ≅ gStar ⋙ i'Star) (F : D_Y') (G : D_T) :
    iStar.obj (gLowerStar.obj F) ⊗ pStar.obj (δUpperShriek.obj G) ⟶
      hLowerStar.obj (i'Star.obj F ⊗ hStar.obj (pStar.obj (δUpperShriek.obj G))) :=
  adjH.homEquiv (iStar.obj (gLowerStar.obj F) ⊗ pStar.obj (δUpperShriek.obj G))
    (i'Star.obj F ⊗ hStar.obj (pStar.obj (δUpperShriek.obj G)))
    (Functor.OplaxMonoidal.δ hStar (iStar.obj (gLowerStar.obj F))
        (pStar.obj (δUpperShriek.obj G)) ≫
      ((commStar.hom.app (gLowerStar.obj F) ≫ i'Star.map (adjG.counit.app F)) ▷
        hStar.obj (pStar.obj (δUpperShriek.obj G))))

lemma pushforwardTransversalityLeft_def [MonoidalCategory D_X'] [MonoidalCategory D_X]
    {i'Star : D_Y' ⥤ D_X'} {iStar : D_Y ⥤ D_X} [hStar.Monoidal]
    {hLowerStar : D_X' ⥤ D_X} {gLowerStar : D_Y' ⥤ D_Y}
    (adjH : hStar ⊣ hLowerStar) (adjG : gStar ⊣ gLowerStar)
    (commStar : iStar ⋙ hStar ≅ gStar ⋙ i'Star) (F : D_Y') (G : D_T) :
    pushforwardTransversalityLeft adjH adjG commStar F G =
      adjH.homEquiv (iStar.obj (gLowerStar.obj F) ⊗ pStar.obj (δUpperShriek.obj G))
        (i'Star.obj F ⊗ hStar.obj (pStar.obj (δUpperShriek.obj G)))
        (Functor.OplaxMonoidal.δ hStar (iStar.obj (gLowerStar.obj F))
            (pStar.obj (δUpperShriek.obj G)) ≫
          ((commStar.hom.app (gLowerStar.obj F) ≫ i'Star.map (adjG.counit.app F)) ▷
            hStar.obj (pStar.obj (δUpperShriek.obj G)))) := by rfl

/-- Right vertical pushforward comparison morphism induced by `adjH`, `adjG`, and base change. -/
def pushforwardTransversalityRight [MonoidalCategory D_Y'] [MonoidalCategory D_Y]
    {hLowerStar : D_X' ⥤ D_X} [gStar.Monoidal] {gLowerStar : D_Y' ⥤ D_Y}
    (adjH : hStar ⊣ hLowerStar) (adjG : gStar ⊣ gLowerStar)
    (adjI' : i'Shriek ⊣ i'UpperShriek) (adjI : iShriek ⊣ iUpperShriek)
    (bcTop : hStar ⋙ i'Shriek ≅ iShriek ⋙ gStar) (F : D_Y') (G : D_T) :
    iUpperShriek.obj (gLowerStar.obj F ⊗ fStar.obj G) ⟶
      hLowerStar.obj (i'UpperShriek.obj (F ⊗ gStar.obj (fStar.obj G))) :=
  adjH.homEquiv (iUpperShriek.obj (gLowerStar.obj F ⊗ fStar.obj G))
    (i'UpperShriek.obj (F ⊗ gStar.obj (fStar.obj G)))
    (upperShriekBaseChange adjI' adjI bcTop (gLowerStar.obj F ⊗ fStar.obj G) ≫
      i'UpperShriek.map (Functor.OplaxMonoidal.δ gStar (gLowerStar.obj F) (fStar.obj G) ≫
        (adjG.counit.app F ▷ gStar.obj (fStar.obj G))))

lemma pushforwardTransversalityRight_def [MonoidalCategory D_Y'] [MonoidalCategory D_Y]
    {hLowerStar : D_X' ⥤ D_X} [gStar.Monoidal] {gLowerStar : D_Y' ⥤ D_Y}
    (adjH : hStar ⊣ hLowerStar) (adjG : gStar ⊣ gLowerStar)
    (adjI' : i'Shriek ⊣ i'UpperShriek) (adjI : iShriek ⊣ iUpperShriek)
    (bcTop : hStar ⋙ i'Shriek ≅ iShriek ⋙ gStar) (F : D_Y') (G : D_T) :
    pushforwardTransversalityRight adjH adjG adjI' adjI bcTop F G =
      adjH.homEquiv (iUpperShriek.obj (gLowerStar.obj F ⊗ fStar.obj G))
        (i'UpperShriek.obj (F ⊗ gStar.obj (fStar.obj G)))
        (upperShriekBaseChange adjI' adjI bcTop (gLowerStar.obj F ⊗ fStar.obj G) ≫
          i'UpperShriek.map (Functor.OplaxMonoidal.δ gStar (gLowerStar.obj F) (fStar.obj G) ≫
            (adjG.counit.app F ▷ gStar.obj (fStar.obj G)))) := by rfl

/-- Pushforward compatibility of `transversalityMap` along `adjH : h^* ⊣ h_*` and `g^* ⊣ g_*`. -/
theorem pushforward_transversalityMap [MonoidalCategory D_X'] [MonoidalCategory D_Y']
    [MonoidalCategory D_X] [MonoidalCategory D_Y] {i'Star : D_Y' ⥤ D_X'} {iStar : D_Y ⥤ D_X}
    [hStar.Monoidal] {hLowerStar : D_X' ⥤ D_X} [gStar.Monoidal] {gLowerStar : D_Y' ⥤ D_Y}
    (adjH : hStar ⊣ hLowerStar) (adjG : gStar ⊣ gLowerStar) (adjI' : i'Shriek ⊣ i'UpperShriek)
    (adjI : iShriek ⊣ iUpperShriek) (adjδ : δShriek ⊣ δUpperShriek)
    (projI' : ∀ (A : D_Y') (B : D_X'), i'Shriek.obj (i'Star.obj A ⊗ B) ≅ A ⊗ i'Shriek.obj B)
    (projI : ∀ (A : D_Y) (B : D_X), iShriek.obj (iStar.obj A ⊗ B) ≅ A ⊗ iShriek.obj B)
    (bcTop : hStar ⋙ i'Shriek ≅ iShriek ⋙ gStar) (bcBot : pStar ⋙ iShriek ≅ δShriek ⋙ fStar)
    (commStar : iStar ⋙ hStar ≅ gStar ⋙ i'Star) (F : D_Y') (G : D_T)
    (hselfPull : hStar.map (selfTransversalityMap adjI projI (gLowerStar.obj F) (fStar.obj G)) ≫
        upperShriekBaseChange adjI' adjI bcTop (gLowerStar.obj F ⊗ fStar.obj G) =
      Functor.OplaxMonoidal.δ hStar (iStar.obj (gLowerStar.obj F))
          (iUpperShriek.obj (fStar.obj G)) ≫
        (commStar.hom.app (gLowerStar.obj F) ▷ hStar.obj (iUpperShriek.obj (fStar.obj G))) ≫
        transversalityMap adjI' adjI projI' bcTop (gStar.obj (gLowerStar.obj F)) (fStar.obj G) ≫
        i'UpperShriek.map (Functor.LaxMonoidal.μ gStar (gLowerStar.obj F) (fStar.obj G)))
    (hprojI' : i'Shriek.map (i'Star.map (adjG.counit.app F) ▷
        i'UpperShriek.obj (gStar.obj (fStar.obj G))) ≫
        (projI' F (i'UpperShriek.obj (gStar.obj (fStar.obj G)))).hom =
      (projI' (gStar.obj (gLowerStar.obj F))
        (i'UpperShriek.obj (gStar.obj (fStar.obj G)))).hom ≫
        (adjG.counit.app F ▷ i'Shriek.obj (i'UpperShriek.obj (gStar.obj (fStar.obj G))))) :
    transversalityMap adjI adjδ projI bcBot (gLowerStar.obj F) G ≫
        pushforwardTransversalityRight adjH adjG adjI' adjI bcTop F G =
      pushforwardTransversalityLeft adjH adjG commStar F G ≫
        hLowerStar.map
          (transversalityMap adjI' adjδ projI' (vertPasteBaseChange bcTop bcBot) F G) := by
  apply (adjH.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm,
    pushforwardTransversalityRight_def, pushforwardTransversalityLeft_def,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← Category.assoc,
    pullback_transversalityMap adjI' adjI adjδ projI' projI bcTop bcBot commStar
      (gLowerStar.obj F) G hselfPull]
  simp only [Category.assoc, ← i'UpperShriek.map_comp, Functor.Monoidal.μ_δ_assoc]
  have hnat := transversalityMap_naturality_left adjI' adjδ projI' (vertPasteBaseChange bcTop bcBot)
    (adjG.counit.app F) G hprojI'
  dsimp at hnat ⊢
  rw [comp_whiskerRight, Category.assoc, hnat]

end VerticalPasting

section CohomologicalSmoothness

variable {D_X D_Y D_W D_T : Type*}
  [Category* D_X] [MonoidalCategory D_X] [Category* D_Y] [MonoidalCategory D_Y]
  [Category* D_W] [MonoidalCategory D_W] [Category* D_T]

/-- Cohomological smoothness transversality under relative purity `δ^! G ≅ δ^* G ⊗ ω`. -/
theorem isTransversalAt_of_cohomologicallySmooth
    {iStar : D_Y ⥤ D_X} [iStar.Monoidal] {pStar : D_W ⥤ D_X} [pStar.Monoidal]
    {fStar : D_T ⥤ D_Y} {δStar : D_T ⥤ D_W} {iShriek : D_X ⥤ D_Y} {iUpperShriek : D_Y ⥤ D_X}
    {δShriek : D_W ⥤ D_T} {δUpperShriek : D_T ⥤ D_W}
    (adjI : iShriek ⊣ iUpperShriek) (adjδ : δShriek ⊣ δUpperShriek)
    (projI : ∀ (A : D_Y) (B : D_X), iShriek.obj (iStar.obj A ⊗ B) ≅ A ⊗ iShriek.obj B)
    (bc : pStar ⋙ iShriek ≅ δShriek ⋙ fStar) (commPull : δStar ⋙ pStar ≅ fStar ⋙ iStar)
    {F : D_Y} {G : D_T} {ω : D_W} (tδ : δStar.obj G ⊗ ω ≅ δUpperShriek.obj G)
    (tI : iStar.obj (F ⊗ fStar.obj G) ⊗ pStar.obj ω ≅ iUpperShriek.obj (F ⊗ fStar.obj G))
    (hpurity : (iStar.obj F ◁ (Functor.LaxMonoidal.μ pStar (δStar.obj G) ω ≫ pStar.map tδ.hom)) ≫
        transversalityMap adjI adjδ projI bc F G =
      (α_ (iStar.obj F) (pStar.obj (δStar.obj G)) (pStar.obj ω)).inv ≫
        (((iStar.obj F ◁ commPull.hom.app G) ≫ Functor.LaxMonoidal.μ iStar F (fStar.obj G)) ▷
          pStar.obj ω) ≫ tI.hom) :
    IsTransversalAt adjI adjδ projI bc F G := by
  rw [isTransversalAt_iff]
  let eLeft := tensorIso (Iso.refl (iStar.obj F))
    (Functor.Monoidal.μIso pStar (δStar.obj G) ω ≪≫ pStar.mapIso tδ)
  let eRight := (α_ (iStar.obj F) (pStar.obj (δStar.obj G)) (pStar.obj ω)).symm ≪≫
    tensorIso (tensorIso (Iso.refl _) (commPull.app G) ≪≫
      Functor.Monoidal.μIso iStar F (fStar.obj G)) (Iso.refl _) ≪≫ tI
  have hfac : eLeft.hom ≫ transversalityMap adjI adjδ projI bc F G = eRight.hom := by
    simpa [eLeft, eRight, Category.assoc] using hpurity
  have : IsIso (eLeft.hom ≫ transversalityMap adjI adjδ projI bc F G) := by
    rw [hfac]; infer_instance
  exact IsIso.of_isIso_comp_left eLeft.hom _

end CohomologicalSmoothness

/-! ### Part 2: Recollement defect functor `δ^Δ` and distinguished triangle -/

section RecollementDefect

variable {D_W D_T D_V D_X D_Y : Type*}
  [Category* D_W] [Preadditive D_W] [HasZeroObject D_W] [HasShift D_W ℤ]
  [∀ n : ℤ, (shiftFunctor D_W n).Additive] [Pretriangulated D_W]
  [Category* D_T] [Preadditive D_T] [HasZeroObject D_T] [HasShift D_T ℤ]
  [∀ n : ℤ, (shiftFunctor D_T n).Additive] [Pretriangulated D_T]
  [Category* D_V] [Preadditive D_V] [HasZeroObject D_V] [HasShift D_V ℤ]
  [∀ n : ℤ, (shiftFunctor D_V n).Additive] [Pretriangulated D_V]
  (R : CategoryTheory.Triangulated.Recollement D_W D_T D_V)

section Def

variable [Category* D_X] [Category* D_Y] (tensorF : D_T ⥤ D_Y) (iUpperShriek : D_Y ⥤ D_X)

/-- The recollement defect functor `δ^Δ_F := j^* ⋙ j_* ⋙ tensorF ⋙ i^! : D_T ⥤ D_X`. -/
@[expose]
def deltaDefectFunctor : D_T ⥤ D_X := R.jStar ⋙ R.jLowerStar ⋙ tensorF ⋙ iUpperShriek

lemma deltaDefectFunctor_def :
    deltaDefectFunctor R tensorF iUpperShriek =
      R.jStar ⋙ R.jLowerStar ⋙ tensorF ⋙ iUpperShriek := by rfl

/-- The recollement defect object `δ^Δ_F(G) := i^! (tensorF (j_* (j^* G)))` in `D_X`. -/
def deltaDefectObj (G : D_T) : D_X :=
  iUpperShriek.obj (tensorF.obj (R.jLowerStar.obj (R.jStar.obj G)))

lemma deltaDefectObj_def (G : D_T) :
    deltaDefectObj R tensorF iUpperShriek G =
      iUpperShriek.obj (tensorF.obj (R.jLowerStar.obj (R.jStar.obj G))) := by rfl

@[simp, grind =]
lemma deltaDefectFunctor_obj (G : D_T) :
    (deltaDefectFunctor R tensorF iUpperShriek).obj G =
      deltaDefectObj R tensorF iUpperShriek G := by rfl

@[simp, grind =]
lemma deltaDefectFunctor_map {G₁ G₂ : D_T} (g : G₁ ⟶ G₂) :
    (deltaDefectFunctor R tensorF iUpperShriek).map g =
      iUpperShriek.map (tensorF.map (R.jLowerStar.map (R.jStar.map g))) := by rfl

end Def

section Triang

variable [Category* D_X] [Preadditive D_X] [HasZeroObject D_X] [HasShift D_X ℤ]
  [∀ n : ℤ, (shiftFunctor D_X n).Additive] [Pretriangulated D_X]
  [Category* D_Y] [Preadditive D_Y] [HasZeroObject D_Y] [HasShift D_Y ℤ]
  [∀ n : ℤ, (shiftFunctor D_Y n).Additive] [Pretriangulated D_Y]
  (tensorF : D_T ⥤ D_Y) [Functor.CommShift tensorF ℤ] [Functor.IsTriangulated tensorF]
  (iUpperShriek : D_Y ⥤ D_X)
  [Functor.CommShift iUpperShriek ℤ] [Functor.IsTriangulated iUpperShriek]

/-- Shift-commutation instance on `deltaDefectFunctor`. -/
noncomputable instance instCommShiftDeltaDefectFunctor :
    (deltaDefectFunctor R tensorF iUpperShriek).CommShift ℤ := by
  dsimp [deltaDefectFunctor]; infer_instance

/-- Triangulated-functor instance on `deltaDefectFunctor`. -/
instance instIsTriangulatedDeltaDefectFunctor :
    (deltaDefectFunctor R tensorF iUpperShriek).IsTriangulated := by
  dsimp [deltaDefectFunctor]; infer_instance

/-- Exact distinguished triangle `A ⟶ i^!(tensorF G) ⟶ δ^Δ_F(G) ⟶ A⟦1⟧` obtained from
`R.distTriang₂ G` and any compatible `e : A ≅ i^!(tensorF(δ_* δ^! G))`. -/
theorem distTriang_transversality_deltaDefect (G : D_T) {A : D_X}
    (e : A ≅ iUpperShriek.obj (tensorF.obj (R.iLowerStar.obj (R.iShriek.obj G))))
    (c : A ⟶ iUpperShriek.obj (tensorF.obj G))
    (hc : c = e.hom ≫ iUpperShriek.map (tensorF.map (R.adjILowerStarIShriek.counit.app G))) :
    Triangle.mk c (iUpperShriek.map (tensorF.map (R.adjJStarJLowerStar.unit.app G)))
      (iUpperShriek.map (tensorF.map (R.δ₂ G)) ≫
        ((tensorF ⋙ iUpperShriek).commShiftIso (1 : ℤ)).hom.app
          (R.iLowerStar.obj (R.iShriek.obj G)) ≫ e.inv⟦(1 : ℤ)⟧') ∈ distTriang D_X := by
  have hmap := (tensorF ⋙ iUpperShriek).map_distinguished _ (R.distTriang₂ G)
  refine isomorphic_distinguished _ hmap _
    (Triangle.isoMk _ _ e (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
  · dsimp; rw [hc, Category.comp_id]
  · dsimp; rw [Category.id_comp, Category.comp_id]
  · dsimp
    rw [Category.id_comp, Category.assoc, Category.assoc, ← (shiftFunctor D_X (1 : ℤ)).map_comp,
      e.inv_hom_id, (shiftFunctor D_X (1 : ℤ)).map_id, Category.comp_id]

/-- Acyclicity criterion for the recollement defect: `IsIso c ↔ IsZero (deltaDefectObj ...)`. -/
theorem isIso_iff_isZero_deltaDefect (G : D_T) {A : D_X}
    (e : A ≅ iUpperShriek.obj (tensorF.obj (R.iLowerStar.obj (R.iShriek.obj G))))
    (c : A ⟶ iUpperShriek.obj (tensorF.obj G))
    (hc : c = e.hom ≫ iUpperShriek.map (tensorF.map (R.adjILowerStarIShriek.counit.app G))) :
    IsIso c ↔ IsZero (deltaDefectObj R tensorF iUpperShriek G) :=
  (Triangle.isZero₃_iff_isIso₁ _
    (distTriang_transversality_deltaDefect R tensorF iUpperShriek G e c hc)).symm

end Triang

section Bridge

variable [Category* D_X] [MonoidalCategory D_X] [Category* D_Y] [MonoidalCategory D_Y]
  {iStar : D_Y ⥤ D_X} {pStar : D_W ⥤ D_X} {fStar : D_T ⥤ D_Y}
  {iShriek : D_X ⥤ D_Y} {iUpperShriek : D_Y ⥤ D_X}
  (adjI : iShriek ⊣ iUpperShriek)
  (projI : ∀ (A : D_Y) (B : D_X), iShriek.obj (iStar.obj A ⊗ B) ≅ A ⊗ iShriek.obj B)
  (bc : pStar ⋙ iShriek ≅ R.iLowerStar ⋙ fStar)

/-- Canonical isomorphism `i^* F ⊗ p^* δ^! G ≅ i^!(F ⊗ f^* δ_* δ^! G)` when `adjI.unit` is an
isomorphism at `i^* F ⊗ p^* δ^! G`. -/
noncomputable def transversalityDeltaDefectIso (F : D_Y) (G : D_T)
    [IsIso (adjI.unit.app (iStar.obj F ⊗ pStar.obj (R.iShriek.obj G)))] :
    iStar.obj F ⊗ pStar.obj (R.iShriek.obj G) ≅
      iUpperShriek.obj (F ⊗ fStar.obj (R.iLowerStar.obj (R.iShriek.obj G))) :=
  asIso (adjI.unit.app (iStar.obj F ⊗ pStar.obj (R.iShriek.obj G))) ≪≫
    iUpperShriek.mapIso (projI F (pStar.obj (R.iShriek.obj G)) ≪≫
      tensorIso (Iso.refl F) (bc.app (R.iShriek.obj G)))

lemma transversalityDeltaDefectIso_def (F : D_Y) (G : D_T)
    [IsIso (adjI.unit.app (iStar.obj F ⊗ pStar.obj (R.iShriek.obj G)))] :
    transversalityDeltaDefectIso R adjI projI bc F G =
      asIso (adjI.unit.app (iStar.obj F ⊗ pStar.obj (R.iShriek.obj G))) ≪≫
        iUpperShriek.mapIso (projI F (pStar.obj (R.iShriek.obj G)) ≪≫
          tensorIso (Iso.refl F) (bc.app (R.iShriek.obj G))) := by rfl

/-- Factorization of `transversalityMap` through `transversalityDeltaDefectIso`. -/
theorem transversalityMap_eq_deltaDefectIso_comp_counit (F : D_Y) (G : D_T)
    [IsIso (adjI.unit.app (iStar.obj F ⊗ pStar.obj (R.iShriek.obj G)))]
    (hproj : iShriek.map (iStar.obj F ◁ upperShriekBaseChange adjI R.adjILowerStarIShriek bc G) ≫
        (projI F (iUpperShriek.obj (fStar.obj G))).hom =
      (projI F (pStar.obj (R.iShriek.obj G))).hom ≫
        (F ◁ iShriek.map (upperShriekBaseChange adjI R.adjILowerStarIShriek bc G))) :
    transversalityMap adjI R.adjILowerStarIShriek projI bc F G =
      (transversalityDeltaDefectIso R adjI projI bc F G).hom ≫
        iUpperShriek.map (F ◁ fStar.map (R.adjILowerStarIShriek.counit.app G)) := by
  rw [transversalityMap_eq_adj adjI R.adjILowerStarIShriek projI bc F G hproj, adjI.homEquiv_unit]
  dsimp [transversalityDeltaDefectIso]
  simp only [Category.assoc, ← iUpperShriek.map_comp, id_tensorHom]

end Bridge

end RecollementDefect

/-! ### Part 3: Categorical Verdier duality, trace, characteristic class, and twist formula -/

section VerdierTrace

variable {C : Type*} [Category* C] [MonoidalCategory C] [MonoidalClosed C]

/-- Relative categorical Verdier dual `D_K(X) := (ihom X).obj K` in a closed monoidal category. -/
@[expose]
def verdierDual (K X : C) : C := (ihom X).obj K

@[grind =]
lemma verdierDual_def (K X : C) : verdierDual K X = (ihom X).obj K := by rfl

/-- Contravariant action `D_K(f) : D_K(Y) ⟶ D_K(X)` of relative Verdier duality on `f : X ⟶ Y`. -/
def verdierDualMap (K : C) {X Y : C} (f : X ⟶ Y) : verdierDual K Y ⟶ verdierDual K X :=
  (MonoidalClosed.pre f).app K

lemma verdierDualMap_def (K : C) {X Y : C} (f : X ⟶ Y) :
    verdierDualMap K f = (MonoidalClosed.pre f).app K := by rfl

@[simp, grind =]
lemma verdierDualMap_id (K X : C) : verdierDualMap K (𝟙 X) = 𝟙 (verdierDual K X) := by
  rw [verdierDualMap_def, MonoidalClosed.pre_id, NatTrans.id_app]; rfl

@[simp, grind =]
lemma verdierDualMap_comp (K : C) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    verdierDualMap K (f ≫ g) = verdierDualMap K g ≫ verdierDualMap K f := by
  dsimp [verdierDualMap, verdierDual]; rw [MonoidalClosed.pre_map, NatTrans.comp_app]

/-- Relative Verdier evaluation morphism `X ⊗ D_K(X) ⟶ K`, given by `(ihom.ev X).app K`. -/
def verdierEval (K X : C) : X ⊗ verdierDual K X ⟶ K := (ihom.ev X).app K

lemma verdierEval_def (K X : C) : verdierEval K X = (ihom.ev X).app K := by rfl

/-- Curried adjunct `Y ⟶ D_K(X)` of `g : X ⊗ Y ⟶ K` landing in `verdierDual K X`. -/
def verdierCurry {K X Y : C} (g : X ⊗ Y ⟶ K) : Y ⟶ verdierDual K X := MonoidalClosed.curry g

lemma verdierCurry_def {K X Y : C} (g : X ⊗ Y ⟶ K) :
    verdierCurry g = MonoidalClosed.curry g := by rfl

@[simp, grind =]
lemma whiskerLeft_verdierCurry_verdierEval {K X Y : C} (g : X ⊗ Y ⟶ K) :
    X ◁ verdierCurry g ≫ verdierEval K X = g :=
  MonoidalClosed.whiskerLeft_curry_ihom_ev_app X K g

/-- Categorical trace `Tr(α) : 𝟙_ C ⟶ K` of `α : F ⟶ F` with respect to `c_inv`. -/
def categoricalTrace {K F : C} (c_inv : (ihom F).obj F ⟶ F ⊗ verdierDual K F) (α : F ⟶ F) :
    𝟙_ C ⟶ K :=
  MonoidalClosed.curry ((ρ_ F).hom ≫ α) ≫ c_inv ≫ verdierEval K F

lemma categoricalTrace_def {K F : C} (c_inv : (ihom F).obj F ⟶ F ⊗ verdierDual K F) (α : F ⟶ F) :
    categoricalTrace c_inv α =
      MonoidalClosed.curry ((ρ_ F).hom ≫ α) ≫ c_inv ≫ verdierEval K F := by rfl

/-- Categorical characteristic class `C(F) := Tr(𝟙 F) : 𝟙_ C ⟶ K` associated to `c_inv`. -/
def characteristicClass {K F : C} (c_inv : (ihom F).obj F ⟶ F ⊗ verdierDual K F) : 𝟙_ C ⟶ K :=
  categoricalTrace c_inv (𝟙 F)

lemma characteristicClass_def {K F : C} (c_inv : (ihom F).obj F ⟶ F ⊗ verdierDual K F) :
    characteristicClass c_inv = categoricalTrace c_inv (𝟙 F) := by rfl

/-- In a preadditive monoidal closed category, the categorical trace of `0` is `0`. -/
@[simp, grind =]
theorem categoricalTrace_zero [Preadditive C] [MonoidalPreadditive C] {K F : C}
    (c_inv : (ihom F).obj F ⟶ F ⊗ verdierDual K F) :
    categoricalTrace c_inv (0 : F ⟶ F) = 0 := by
  have h0 : MonoidalClosed.curry ((ρ_ F).hom ≫ (0 : F ⟶ F)) = 0 := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_curry, comp_zero, MonoidalClosed.uncurry_eq,
      MonoidalPreadditive.whiskerLeft_zero, zero_comp]
  rw [categoricalTrace_def, h0, zero_comp]

/-- In a preadditive monoidal closed category, `categoricalTrace` is additive in `α`. -/
@[simp, grind =]
theorem categoricalTrace_add [Preadditive C] [MonoidalPreadditive C] {K F : C}
    (c_inv : (ihom F).obj F ⟶ F ⊗ verdierDual K F) (α β : F ⟶ F) :
    categoricalTrace c_inv (α + β) = categoricalTrace c_inv α + categoricalTrace c_inv β := by
  have hadd : MonoidalClosed.curry ((ρ_ F).hom ≫ (α + β)) =
      MonoidalClosed.curry ((ρ_ F).hom ≫ α) + MonoidalClosed.curry ((ρ_ F).hom ≫ β) := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_curry, Preadditive.comp_add, MonoidalClosed.uncurry_eq,
      MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
      MonoidalClosed.whiskerLeft_curry_ihom_ev_app, MonoidalClosed.whiskerLeft_curry_ihom_ev_app]
  rw [categoricalTrace_def, categoricalTrace_def, categoricalTrace_def, hadd, Preadditive.add_comp]

/-- Bundled `AddMonoidHom` `(F ⟶ F) →+ (𝟙_ C ⟶ K)` induced by `categoricalTrace`. -/
@[expose, simps]
def categoricalTraceAddMonoidHom [Preadditive C] [MonoidalPreadditive C] {K F : C}
    (c_inv : (ihom F).obj F ⟶ F ⊗ verdierDual K F) : (F ⟶ F) →+ (𝟙_ C ⟶ K) where
  toFun := categoricalTrace c_inv
  map_zero' := categoricalTrace_zero c_inv
  map_add' := categoricalTrace_add c_inv

lemma categoricalTraceAddMonoidHom_def [Preadditive C] [MonoidalPreadditive C] {K F : C}
    (c_inv : (ihom F).obj F ⟶ F ⊗ verdierDual K F) :
    categoricalTraceAddMonoidHom c_inv =
      { toFun := categoricalTrace c_inv
        map_zero' := categoricalTrace_zero c_inv
        map_add' := categoricalTrace_add c_inv } := by rfl

/-- In an `R`-linear monoidal closed category, `categoricalTrace` is `R`-linear in `α`. -/
@[simp, grind =]
theorem categoricalTrace_smul {R : Type*} [Semiring R] [Preadditive C] [Linear R C]
    [MonoidalPreadditive C] [MonoidalLinear R C] {K F : C}
    (c_inv : (ihom F).obj F ⟶ F ⊗ verdierDual K F) (r : R) (α : F ⟶ F) :
    categoricalTrace c_inv (r • α) = r • categoricalTrace c_inv α := by
  have hsmul : MonoidalClosed.curry ((ρ_ F).hom ≫ (r • α)) =
      r • MonoidalClosed.curry ((ρ_ F).hom ≫ α) := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_curry, Linear.comp_smul, MonoidalClosed.uncurry_eq,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      MonoidalClosed.whiskerLeft_curry_ihom_ev_app]
  rw [categoricalTrace_def, categoricalTrace_def, hsmul, Linear.smul_comp]

end VerdierTrace

section SymmetricTwist

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]

/-- Canonical pairing `D_K(F) ⊗ D_𝟙(L) ⟶ D_K(F ⊗ L)` in a symmetric monoidal closed category. -/
def verdierDualTensorProduct (K F L : C) :
    verdierDual K F ⊗ verdierDual (𝟙_ C) L ⟶ verdierDual K (F ⊗ L) :=
  verdierCurry (tensorμ F L (verdierDual K F) (verdierDual (𝟙_ C) L) ≫
    (verdierEval K F ⊗ₘ verdierEval (𝟙_ C) L) ≫ (ρ_ K).hom)

lemma verdierDualTensorProduct_def (K F L : C) :
    verdierDualTensorProduct K F L =
      verdierCurry (tensorμ F L (verdierDual K F) (verdierDual (𝟙_ C) L) ≫
        (verdierEval K F ⊗ₘ verdierEval (𝟙_ C) L) ≫ (ρ_ K).hom) := by rfl

/-- Canonical Künneth-twist morphism `(F ⊗ D_K(F)) ⊗ (L ⊗ D_𝟙(L)) ⟶ (F ⊗ L) ⊗ D_K(F ⊗ L)`. -/
def kunnethTwistMap (K F L : C) :
    (F ⊗ verdierDual K F) ⊗ (L ⊗ verdierDual (𝟙_ C) L) ⟶ (F ⊗ L) ⊗ verdierDual K (F ⊗ L) :=
  tensorδ F L (verdierDual K F) (verdierDual (𝟙_ C) L) ≫
    ((F ⊗ L) ◁ verdierDualTensorProduct K F L)

lemma kunnethTwistMap_def (K F L : C) :
    kunnethTwistMap K F L =
      tensorδ F L (verdierDual K F) (verdierDual (𝟙_ C) L) ≫
        ((F ⊗ L) ◁ verdierDualTensorProduct K F L) := by rfl

/-- Composing `kunnethTwistMap K F L` with `verdierEval K (F ⊗ L)` factors into the tensor product
of `verdierEval K F` and `verdierEval (𝟙_ C) L`. -/
@[simp]
theorem kunnethTwistMap_comp_verdierEval (K F L : C) :
    kunnethTwistMap K F L ≫ verdierEval K (F ⊗ L) =
      (verdierEval K F ⊗ₘ verdierEval (𝟙_ C) L) ≫ (ρ_ K).hom := by
  rw [kunnethTwistMap_def, verdierDualTensorProduct_def, Category.assoc,
    whiskerLeft_verdierCurry_verdierEval, tensorδ_tensorμ_assoc]

/-- Categorical rank-twist formula for `characteristicClass (F ⊗ L)` with `rkL := coevL ≫
verdierEval (𝟙_ C) L`. -/
theorem characteristicClass_tensor_twist {K F L : C}
    (cF_inv : (ihom F).obj F ⟶ F ⊗ verdierDual K F)
    (cFL_inv : (ihom (F ⊗ L)).obj (F ⊗ L) ⟶ (F ⊗ L) ⊗ verdierDual K (F ⊗ L))
    (coevL : 𝟙_ C ⟶ L ⊗ verdierDual (𝟙_ C) L)
    (hkunneth : MonoidalClosed.curry ((ρ_ (F ⊗ L)).hom ≫ 𝟙 (F ⊗ L)) ≫ cFL_inv =
      (λ_ (𝟙_ C)).inv ≫ (coevL ⊗ₘ (MonoidalClosed.curry ((ρ_ F).hom ≫ 𝟙 F) ≫ cF_inv)) ≫
        (β_ (L ⊗ verdierDual (𝟙_ C) L) (F ⊗ verdierDual K F)).hom ≫ kunnethTwistMap K F L) :
    characteristicClass cFL_inv =
      (λ_ (𝟙_ C)).inv ≫ ((coevL ≫ verdierEval (𝟙_ C) L) ⊗ₘ characteristicClass cF_inv) ≫
        (λ_ K).hom := by
  rw [characteristicClass_def, categoricalTrace_def, ← Category.assoc, hkunneth]
  simp only [Category.assoc, kunnethTwistMap_comp_verdierEval]
  have hbraid : (β_ (L ⊗ verdierDual (𝟙_ C) L) (F ⊗ verdierDual K F)).hom ≫
      (verdierEval K F ⊗ₘ verdierEval (𝟙_ C) L) ≫ (ρ_ K).hom =
      (verdierEval (𝟙_ C) L ⊗ₘ verdierEval K F) ≫ (λ_ K).hom := by
    rw [← BraidedCategory.braiding_naturality_assoc, braiding_tensorUnit_left,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hbraid, ← Category.assoc (coevL ⊗ₘ _), tensorHom_comp_tensorHom]
  simp only [Category.assoc, characteristicClass_def, categoricalTrace_def]

/-- Specialization of `characteristicClass_tensor_twist` when `L` carries `cL_inv`. -/
theorem characteristicClass_tensor_twist_of_kunneth {K F L : C}
    (cF_inv : (ihom F).obj F ⟶ F ⊗ verdierDual K F)
    (cL_inv : (ihom L).obj L ⟶ L ⊗ verdierDual (𝟙_ C) L)
    (cFL_inv : (ihom (F ⊗ L)).obj (F ⊗ L) ⟶ (F ⊗ L) ⊗ verdierDual K (F ⊗ L))
    (hkunneth : MonoidalClosed.curry ((ρ_ (F ⊗ L)).hom ≫ 𝟙 (F ⊗ L)) ≫ cFL_inv =
      (λ_ (𝟙_ C)).inv ≫ ((MonoidalClosed.curry ((ρ_ L).hom ≫ 𝟙 L) ≫ cL_inv) ⊗ₘ
          (MonoidalClosed.curry ((ρ_ F).hom ≫ 𝟙 F) ≫ cF_inv)) ≫
        (β_ (L ⊗ verdierDual (𝟙_ C) L) (F ⊗ verdierDual K F)).hom ≫ kunnethTwistMap K F L) :
    characteristicClass cFL_inv =
      (λ_ (𝟙_ C)).inv ≫ (characteristicClass cL_inv ⊗ₘ characteristicClass cF_inv) ≫
        (λ_ K).hom := by
  simpa only [Category.assoc, characteristicClass_def, categoricalTrace_def] using
    characteristicClass_tensor_twist cF_inv cFL_inv
      (MonoidalClosed.curry ((ρ_ L).hom ≫ 𝟙 L) ≫ cL_inv) hkunneth

/-- Scalar rank-twist formula when `coevL ≫ verdierEval (𝟙_ C) L = r • 𝟙 (𝟙_ C)`. -/
theorem characteristicClass_tensor_twist_smul {R : Type*} [Semiring R]
    [Preadditive C] [Linear R C] [MonoidalPreadditive C] [MonoidalLinear R C] {K F L : C}
    (cF_inv : (ihom F).obj F ⟶ F ⊗ verdierDual K F)
    (cFL_inv : (ihom (F ⊗ L)).obj (F ⊗ L) ⟶ (F ⊗ L) ⊗ verdierDual K (F ⊗ L))
    (coevL : 𝟙_ C ⟶ L ⊗ verdierDual (𝟙_ C) L) (r : R)
    (hrk : coevL ≫ verdierEval (𝟙_ C) L = r • 𝟙 (𝟙_ C))
    (hkunneth : MonoidalClosed.curry ((ρ_ (F ⊗ L)).hom ≫ 𝟙 (F ⊗ L)) ≫ cFL_inv =
      (λ_ (𝟙_ C)).inv ≫ (coevL ⊗ₘ (MonoidalClosed.curry ((ρ_ F).hom ≫ 𝟙 F) ≫ cF_inv)) ≫
        (β_ (L ⊗ verdierDual (𝟙_ C) L) (F ⊗ verdierDual K F)).hom ≫ kunnethTwistMap K F L) :
    characteristicClass cFL_inv = r • characteristicClass cF_inv := by
  rw [characteristicClass_tensor_twist cF_inv cFL_inv coevL hkunneth, hrk, tensorHom_def,
    MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Category.id_comp,
    Linear.smul_comp, Linear.comp_smul, leftUnitor_naturality, Iso.inv_hom_id_assoc]

end SymmetricTwist

/-! ### Part 4: Triangulated cohomological excision `AddEquiv` -/

section TriangulatedExcision

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- If `E ⟶ T.obj₁` and `E ⟶ T.obj₁⟦1⟧` are subsingletons for `T ∈ distTriang D`, then
post-composition `(_ ≫ T.mor₂) : (E ⟶ T.obj₂) → (E ⟶ T.obj₃)` is bijective. -/
theorem bijective_comp_mor₂_of_subsingleton (T : Triangle D) (hT : T ∈ distTriang D) (E : D)
    (h₀ : Subsingleton (E ⟶ T.obj₁)) (h₁ : Subsingleton (E ⟶ T.obj₁⟦(1 : ℤ)⟧)) :
    Function.Bijective (fun (f : E ⟶ T.obj₂) ↦ f ≫ T.mor₂) := by
  refine ⟨fun f₁ f₂ hfg ↦ ?_, fun k ↦ ?_⟩
  · dsimp at hfg
    have hdiff : (f₁ - f₂) ≫ T.mor₂ = 0 := by rw [Preadditive.sub_comp, hfg, sub_self]
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ T hT (f₁ - f₂) hdiff
    rw [Subsingleton.elim g 0, zero_comp] at hg
    exact sub_eq_zero.mp hg
  · obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₃ T hT k (Subsingleton.elim (k ≫ T.mor₃) 0)
    exact ⟨f, hf.symm⟩

/-- Left triangulated cohomological excision `(E ⟶ T.obj₂) ≃+ (E ⟶ T.obj₃)` via `(_ ≫ T.mor₂)`. -/
noncomputable def homAddEquivOfDistTriangLeft (T : Triangle D) (hT : T ∈ distTriang D) (E : D)
    (h₀ : Subsingleton (E ⟶ T.obj₁)) (h₁ : Subsingleton (E ⟶ T.obj₁⟦(1 : ℤ)⟧)) :
    (E ⟶ T.obj₂) ≃+ (E ⟶ T.obj₃) :=
  AddEquiv.ofBijective (Preadditive.rightComp E T.mor₂)
    (bijective_comp_mor₂_of_subsingleton T hT E h₀ h₁)

lemma homAddEquivOfDistTriangLeft_def (T : Triangle D) (hT : T ∈ distTriang D) (E : D)
    (h₀ : Subsingleton (E ⟶ T.obj₁)) (h₁ : Subsingleton (E ⟶ T.obj₁⟦(1 : ℤ)⟧)) :
    homAddEquivOfDistTriangLeft T hT E h₀ h₁ =
      AddEquiv.ofBijective (Preadditive.rightComp E T.mor₂)
        (bijective_comp_mor₂_of_subsingleton T hT E h₀ h₁) := by rfl

@[simp, grind =]
lemma homAddEquivOfDistTriangLeft_apply (T : Triangle D) (hT : T ∈ distTriang D) (E : D)
    (h₀ : Subsingleton (E ⟶ T.obj₁)) (h₁ : Subsingleton (E ⟶ T.obj₁⟦(1 : ℤ)⟧)) (f : E ⟶ T.obj₂) :
    homAddEquivOfDistTriangLeft T hT E h₀ h₁ f = f ≫ T.mor₂ := by rfl

@[simp, grind =]
lemma homAddEquivOfDistTriangLeft_symm_comp_mor₂ (T : Triangle D) (hT : T ∈ distTriang D) (E : D)
    (h₀ : Subsingleton (E ⟶ T.obj₁)) (h₁ : Subsingleton (E ⟶ T.obj₁⟦(1 : ℤ)⟧)) (g : E ⟶ T.obj₃) :
    (homAddEquivOfDistTriangLeft T hT E h₀ h₁).symm g ≫ T.mor₂ = g :=
  (homAddEquivOfDistTriangLeft T hT E h₀ h₁).apply_symm_apply g

@[simp, grind =]
lemma homAddEquivOfDistTriangLeft_symm_apply_comp (T : Triangle D) (hT : T ∈ distTriang D) (E : D)
    (h₀ : Subsingleton (E ⟶ T.obj₁)) (h₁ : Subsingleton (E ⟶ T.obj₁⟦(1 : ℤ)⟧)) (f : E ⟶ T.obj₂) :
    (homAddEquivOfDistTriangLeft T hT E h₀ h₁).symm (f ≫ T.mor₂) = f :=
  (homAddEquivOfDistTriangLeft T hT E h₀ h₁).symm_apply_apply f

/-- If `E ⟶ T.obj₃` and `E ⟶ T.obj₃⟦-1⟧` are subsingletons for `T ∈ distTriang D`, then
post-composition `(_ ≫ T.mor₁) : (E ⟶ T.obj₁) → (E ⟶ T.obj₂)` is bijective. -/
theorem bijective_comp_mor₁_of_subsingleton (T : Triangle D) (hT : T ∈ distTriang D) (E : D)
    (h₀ : Subsingleton (E ⟶ T.obj₃)) (h_neg₁ : Subsingleton (E ⟶ T.obj₃⟦(-1 : ℤ)⟧)) :
    Function.Bijective (fun (f : E ⟶ T.obj₁) ↦ f ≫ T.mor₁) := by
  let eShift : T.invRotate.obj₁⟦(1 : ℤ)⟧ ≅ T.obj₃ :=
    (shiftFunctorCompIsoId D (-1 : ℤ) (1 : ℤ) (by lia)).app T.obj₃
  have hShift : Subsingleton (E ⟶ T.invRotate.obj₁⟦(1 : ℤ)⟧) :=
    ⟨fun u v ↦ (cancel_mono eShift.hom).mp (h₀.elim (u ≫ eShift.hom) (v ≫ eShift.hom))⟩
  exact bijective_comp_mor₂_of_subsingleton T.invRotate (inv_rot_of_distTriang T hT) E
    h_neg₁ hShift

/-- Right triangulated cohomological excision `(E ⟶ T.obj₁) ≃+ (E ⟶ T.obj₂)` via `(_ ≫ T.mor₁)`. -/
noncomputable def homAddEquivOfDistTriangRight (T : Triangle D) (hT : T ∈ distTriang D) (E : D)
    (h₀ : Subsingleton (E ⟶ T.obj₃)) (h_neg₁ : Subsingleton (E ⟶ T.obj₃⟦(-1 : ℤ)⟧)) :
    (E ⟶ T.obj₁) ≃+ (E ⟶ T.obj₂) :=
  AddEquiv.ofBijective (Preadditive.rightComp E T.mor₁)
    (bijective_comp_mor₁_of_subsingleton T hT E h₀ h_neg₁)

lemma homAddEquivOfDistTriangRight_def (T : Triangle D) (hT : T ∈ distTriang D) (E : D)
    (h₀ : Subsingleton (E ⟶ T.obj₃)) (h_neg₁ : Subsingleton (E ⟶ T.obj₃⟦(-1 : ℤ)⟧)) :
    homAddEquivOfDistTriangRight T hT E h₀ h_neg₁ =
      AddEquiv.ofBijective (Preadditive.rightComp E T.mor₁)
        (bijective_comp_mor₁_of_subsingleton T hT E h₀ h_neg₁) := by rfl

@[simp, grind =]
lemma homAddEquivOfDistTriangRight_apply (T : Triangle D) (hT : T ∈ distTriang D) (E : D)
    (h₀ : Subsingleton (E ⟶ T.obj₃)) (h_neg₁ : Subsingleton (E ⟶ T.obj₃⟦(-1 : ℤ)⟧))
    (f : E ⟶ T.obj₁) :
    homAddEquivOfDistTriangRight T hT E h₀ h_neg₁ f = f ≫ T.mor₁ := by rfl

@[simp, grind =]
lemma homAddEquivOfDistTriangRight_symm_comp_mor₁ (T : Triangle D) (hT : T ∈ distTriang D) (E : D)
    (h₀ : Subsingleton (E ⟶ T.obj₃)) (h_neg₁ : Subsingleton (E ⟶ T.obj₃⟦(-1 : ℤ)⟧))
    (g : E ⟶ T.obj₂) :
    (homAddEquivOfDistTriangRight T hT E h₀ h_neg₁).symm g ≫ T.mor₁ = g :=
  (homAddEquivOfDistTriangRight T hT E h₀ h_neg₁).apply_symm_apply g

@[simp, grind =]
lemma homAddEquivOfDistTriangRight_symm_apply_comp (T : Triangle D) (hT : T ∈ distTriang D) (E : D)
    (h₀ : Subsingleton (E ⟶ T.obj₃)) (h_neg₁ : Subsingleton (E ⟶ T.obj₃⟦(-1 : ℤ)⟧))
    (f : E ⟶ T.obj₁) :
    (homAddEquivOfDistTriangRight T hT E h₀ h_neg₁).symm (f ≫ T.mor₁) = f :=
  (homAddEquivOfDistTriangRight T hT E h₀ h_neg₁).symm_apply_apply f

/-- Forward naturality of `homAddEquivOfDistTriangLeft` under `φ : T ⟶ T'`. -/
theorem homAddEquivOfDistTriangLeft_naturality {T T' : Triangle D}
    (hT : T ∈ distTriang D) (hT' : T' ∈ distTriang D) (φ : T ⟶ T') (E : D)
    (h₀ : Subsingleton (E ⟶ T.obj₁)) (h₁ : Subsingleton (E ⟶ T.obj₁⟦(1 : ℤ)⟧))
    (h₀' : Subsingleton (E ⟶ T'.obj₁)) (h₁' : Subsingleton (E ⟶ T'.obj₁⟦(1 : ℤ)⟧))
    (f : E ⟶ T.obj₂) :
    homAddEquivOfDistTriangLeft T' hT' E h₀' h₁' (f ≫ φ.hom₂) =
      homAddEquivOfDistTriangLeft T hT E h₀ h₁ f ≫ φ.hom₃ := by simp [Category.assoc, φ.comm₂]

/-- Inverse naturality of `homAddEquivOfDistTriangLeft` under `φ : T ⟶ T'`. -/
theorem homAddEquivOfDistTriangLeft_symm_naturality {T T' : Triangle D}
    (hT : T ∈ distTriang D) (hT' : T' ∈ distTriang D) (φ : T ⟶ T') (E : D)
    (h₀ : Subsingleton (E ⟶ T.obj₁)) (h₁ : Subsingleton (E ⟶ T.obj₁⟦(1 : ℤ)⟧))
    (h₀' : Subsingleton (E ⟶ T'.obj₁)) (h₁' : Subsingleton (E ⟶ T'.obj₁⟦(1 : ℤ)⟧))
    (g : E ⟶ T.obj₃) :
    (homAddEquivOfDistTriangLeft T' hT' E h₀' h₁').symm (g ≫ φ.hom₃) =
      (homAddEquivOfDistTriangLeft T hT E h₀ h₁).symm g ≫ φ.hom₂ := by
  apply (homAddEquivOfDistTriangLeft T' hT' E h₀' h₁').injective
  rw [AddEquiv.apply_symm_apply, homAddEquivOfDistTriangLeft_apply, Category.assoc, ← φ.comm₂,
    ← Category.assoc, homAddEquivOfDistTriangLeft_symm_comp_mor₂]

/-- Forward naturality of `homAddEquivOfDistTriangRight` under `φ : T ⟶ T'`. -/
theorem homAddEquivOfDistTriangRight_naturality {T T' : Triangle D}
    (hT : T ∈ distTriang D) (hT' : T' ∈ distTriang D) (φ : T ⟶ T') (E : D)
    (h₀ : Subsingleton (E ⟶ T.obj₃)) (h_neg₁ : Subsingleton (E ⟶ T.obj₃⟦(-1 : ℤ)⟧))
    (h₀' : Subsingleton (E ⟶ T'.obj₃)) (h_neg₁' : Subsingleton (E ⟶ T'.obj₃⟦(-1 : ℤ)⟧))
    (f : E ⟶ T.obj₁) :
    homAddEquivOfDistTriangRight T' hT' E h₀' h_neg₁' (f ≫ φ.hom₁) =
      homAddEquivOfDistTriangRight T hT E h₀ h_neg₁ f ≫ φ.hom₂ := by simp [Category.assoc, φ.comm₁]

/-- Inverse naturality of `homAddEquivOfDistTriangRight` under `φ : T ⟶ T'`. -/
theorem homAddEquivOfDistTriangRight_symm_naturality {T T' : Triangle D}
    (hT : T ∈ distTriang D) (hT' : T' ∈ distTriang D) (φ : T ⟶ T') (E : D)
    (h₀ : Subsingleton (E ⟶ T.obj₃)) (h_neg₁ : Subsingleton (E ⟶ T.obj₃⟦(-1 : ℤ)⟧))
    (h₀' : Subsingleton (E ⟶ T'.obj₃)) (h_neg₁' : Subsingleton (E ⟶ T'.obj₃⟦(-1 : ℤ)⟧))
    (g : E ⟶ T.obj₂) :
    (homAddEquivOfDistTriangRight T' hT' E h₀' h_neg₁').symm (g ≫ φ.hom₂) =
      (homAddEquivOfDistTriangRight T hT E h₀ h_neg₁).symm g ≫ φ.hom₁ := by
  apply (homAddEquivOfDistTriangRight T' hT' E h₀' h_neg₁').injective
  rw [AddEquiv.apply_symm_apply, homAddEquivOfDistTriangRight_apply, Category.assoc, ← φ.comm₁,
    ← Category.assoc, homAddEquivOfDistTriangRight_symm_comp_mor₁]

end TriangulatedExcision

/-! ### Part 5: Concrete `[Nontrivial]` positive & sharpness witnesses -/

section IdentityTransversalityAndModuleWitnesses

universe u

@[simp]
theorem upperShriekBaseChange_id {C : Type*} [Category* C] (G : C) :
    upperShriekBaseChange (Adjunction.id (C := C)) (Adjunction.id (C := C))
      (Iso.refl (𝟭 C ⋙ 𝟭 C)) G = 𝟙 G := by
  apply (Adjunction.id (C := C).homEquiv _ _).symm.injective
  rw [homEquiv_symm_upperShriekBaseChange, Adjunction.homEquiv_counit]
  simp [Adjunction.id]

@[simp]
theorem selfTransversalityMap_id {C : Type*} [Category* C] [MonoidalCategory C] (F G : C) :
    selfTransversalityMap (iStar := 𝟭 C) (Adjunction.id (C := C))
      (fun A B ↦ Iso.refl (A ⊗ B)) F G = 𝟙 (F ⊗ G) := by
  apply (Adjunction.id (C := C).homEquiv _ _).symm.injective
  rw [homEquiv_symm_selfTransversalityMap, Adjunction.homEquiv_counit]
  simp [Adjunction.id]

@[simp]
theorem transversalityMap_id {C : Type*} [Category* C] [MonoidalCategory C] (F G : C) :
    transversalityMap (iStar := 𝟭 C) (pStar := 𝟭 C) (fStar := 𝟭 C)
      (Adjunction.id (C := C)) (Adjunction.id (C := C))
      (fun A B ↦ Iso.refl (A ⊗ B)) (Iso.refl (𝟭 C ⋙ 𝟭 C)) F G = 𝟙 (F ⊗ G) := by
  rw [transversalityMap_def, upperShriekBaseChange_id, selfTransversalityMap_id]; simp

/-- Every pair `(F, G)` is transversal on the identity-functor square in a monoidal category. -/
theorem isTransversalAt_id {C : Type*} [Category* C] [MonoidalCategory C] (F G : C) :
    IsTransversalAt (iStar := 𝟭 C) (pStar := 𝟭 C) (fStar := 𝟭 C)
      (Adjunction.id (C := C)) (Adjunction.id (C := C))
      (fun A B ↦ Iso.refl (A ⊗ B)) (Iso.refl (𝟭 C ⋙ 𝟭 C)) F G := by
  rw [isTransversalAt_iff, transversalityMap_id]; exact inferInstanceAs (IsIso (𝟙 (F ⊗ G)))

/-- Every object `F` is transversal on the identity-functor square in a monoidal category. -/
theorem isTransversal_id {C : Type*} [Category* C] [MonoidalCategory C] (F : C) :
    IsTransversal (iStar := 𝟭 C) (pStar := 𝟭 C) (fStar := 𝟭 C)
      (Adjunction.id (C := C)) (Adjunction.id (C := C))
      (fun A B ↦ Iso.refl (A ⊗ B)) (Iso.refl (𝟭 C ⋙ 𝟭 C)) F :=
  isTransversalAt_id F (𝟙_ C)

/-- Positive `[Nontrivial]` transversality witness on `ℚ²` in `ModuleCat.{0} ℚ`. -/
theorem exists_nontrivial_isTransversal_rat_module :
    ∃ F : ModuleCat.{0} ℚ, Nontrivial (F ⟶ F) ∧
      IsTransversal (iStar := 𝟭 _) (pStar := 𝟭 _) (fStar := 𝟭 _)
        (Adjunction.id (C := ModuleCat.{0} ℚ)) (Adjunction.id (C := ModuleCat.{0} ℚ))
        (fun A B ↦ Iso.refl (A ⊗ B)) (Iso.refl (𝟭 _ ⋙ 𝟭 _)) F := by
  let F : ModuleCat.{0} ℚ := ModuleCat.of ℚ (Fin 2 → ℚ)
  refine ⟨F, ⟨⟨𝟙 F, 0, fun h ↦ one_ne_zero (congrFun (DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom h) (fun _ : Fin 2 ↦ (1 : ℚ))) (0 : Fin 2))⟩⟩, isTransversal_id F⟩

/-- Negative `[Nontrivial]` transversality witness on `ℚ` in `ModuleCat.{0} ℚ` with `p^* = 0`. -/
theorem exists_nontrivial_not_isTransversal_rat_module :
    ∃ (pStar δShriek δUpperShriek : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℚ)
      (adjδ : δShriek ⊣ δUpperShriek)
      (bc : pStar ⋙ 𝟭 (ModuleCat.{0} ℚ) ≅ δShriek ⋙ 𝟭 (ModuleCat.{0} ℚ)) (F : ModuleCat.{0} ℚ),
      Nontrivial (F ⟶ F) ∧
      ¬ IsTransversal (iStar := 𝟭 _) (pStar := pStar) (fStar := 𝟭 _)
          (Adjunction.id (C := ModuleCat.{0} ℚ)) adjδ (fun A B ↦ Iso.refl (A ⊗ B)) bc F := by
  let Z : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℚ := (Functor.const _).obj (0 : ModuleCat.{0} ℚ)
  let hZ : IsZero (0 : ModuleCat.{0} ℚ) := isZero_zero (ModuleCat.{0} ℚ)
  let adjZ : Z ⊣ Z := Adjunction.mkOfUnitCounit
    { unit := { app := fun _ ↦ 0, naturality := fun _ _ _ ↦ hZ.eq_of_tgt _ _ }
      counit := { app := fun _ ↦ 0, naturality := fun _ _ _ ↦ hZ.eq_of_src _ _ }
      left_triangle := NatTrans.ext (funext fun _ ↦ hZ.eq_of_src _ _)
      right_triangle := NatTrans.ext (funext fun _ ↦ hZ.eq_of_src _ _) }
  let F : ModuleCat.{0} ℚ := 𝟙_ (ModuleCat.{0} ℚ)
  have hF0 : ¬ IsZero F := fun h ↦ by
    have h0 : (1 : ℚ) = 0 :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (h.eq_of_src (𝟙 F) 0)) (1 : ℚ)
    exact one_ne_zero h0
  refine ⟨Z, Z, Z, adjZ, Iso.refl _, F,
    ⟨⟨𝟙 F, 0, fun h ↦ hF0 (IsZero.iff_id_eq_zero F |>.mpr h)⟩⟩, fun hiso ↦ ?_⟩
  rw [isTransversal_iff] at hiso
  let c := transversalityMap (iStar := 𝟭 _) (pStar := Z) (fStar := 𝟭 _)
    (Adjunction.id (C := ModuleCat.{0} ℚ)) adjZ (fun A B ↦ Iso.refl (A ⊗ B)) (Iso.refl _) F F
  have hc : IsIso c := hiso
  have hdom : IsZero ((𝟭 (ModuleCat.{0} ℚ)).obj F ⊗ Z.obj (Z.obj F)) := by
    dsimp [Z]
    rw [IsZero.iff_id_eq_zero, ← whiskerLeft_id, hZ.eq_of_src (𝟙 (0 : ModuleCat.{0} ℚ)) 0,
      MonoidalPreadditive.whiskerLeft_zero]
  exact hF0 ((hdom.of_iso (asIso c).symm).of_iso (λ_ F).symm)

@[reassoc]
private lemma curry_comp_ev {C : Type*} [Category* C] [MonoidalCategory C] [MonoidalClosed C]
    {F : C} (e : 𝟙_ C ⟶ F) (α : F ⟶ F) :
    MonoidalClosed.curry ((ρ_ F).hom ≫ α) ≫ (λ_ ((ihom F).obj F)).inv ≫
      (e ▷ (ihom F).obj F) ≫ (ihom.ev F).app F = e ≫ α := by
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    MonoidalClosed.whiskerLeft_curry_ihom_ev_app, rightUnitor_naturality_assoc,
    ← unitors_equal, Iso.inv_hom_id_assoc]

/-- Categorical Künneth morphism `(ihom F).obj F ⟶ F ⊗ D_𝟙(F)` associated to `e : ι → (𝟙_ C ⟶ F)`
and `π : ι → (F ⟶ 𝟙_ C)` in a preadditive closed monoidal category. -/
def dualBasisKunnethInv {C : Type*} [Category* C] [MonoidalCategory C] [MonoidalClosed C]
    [Preadditive C] {ι : Type*} [Fintype ι] {F : C}
    (e : ι → (𝟙_ C ⟶ F)) (π : ι → (F ⟶ 𝟙_ C)) : (ihom F).obj F ⟶ F ⊗ verdierDual (𝟙_ C) F :=
  ∑ i : ι, (λ_ ((ihom F).obj F)).inv ≫ (e i ▷ (ihom F).obj F) ≫ (ihom.ev F).app F ≫
    (ρ_ F).inv ≫ (F ◁ verdierCurry ((ρ_ F).hom ≫ π i))

lemma dualBasisKunnethInv_def {C : Type*} [Category* C] [MonoidalCategory C] [MonoidalClosed C]
    [Preadditive C] {ι : Type*} [Fintype ι] {F : C}
    (e : ι → (𝟙_ C ⟶ F)) (π : ι → (F ⟶ 𝟙_ C)) :
    dualBasisKunnethInv e π =
      ∑ i : ι, (λ_ ((ihom F).obj F)).inv ≫ (e i ▷ (ihom F).obj F) ≫ (ihom.ev F).app F ≫
        (ρ_ F).inv ≫ (F ◁ verdierCurry ((ρ_ F).hom ≫ π i)) := by rfl

/-- Tensored Künneth morphism on `F ⊗ L` built from `(e, π)` and `(f, ρ)` via `kunnethTwistMap`. -/
def tensorDualBasisKunnethInv {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
    [MonoidalClosed C] [Preadditive C] {ι κ : Type*} [Fintype ι] [Fintype κ] {F L : C}
    (e : ι → (𝟙_ C ⟶ F)) (π : ι → (F ⟶ 𝟙_ C)) (f : κ → (𝟙_ C ⟶ L)) (ρ : κ → (L ⟶ 𝟙_ C)) :
    (ihom (F ⊗ L)).obj (F ⊗ L) ⟶ (F ⊗ L) ⊗ verdierDual (𝟙_ C) (F ⊗ L) :=
  ∑ j : ι, ∑ i : κ, (λ_ ((ihom (F ⊗ L)).obj (F ⊗ L))).inv ≫
    (((λ_ (𝟙_ C)).inv ≫ (e j ⊗ₘ f i)) ▷ (ihom (F ⊗ L)).obj (F ⊗ L)) ≫
    (ihom.ev (F ⊗ L)).app (F ⊗ L) ≫
    ((((ρ_ F).inv ≫ (F ◁ verdierCurry ((ρ_ F).hom ≫ π j))) ⊗ₘ
      ((ρ_ L).inv ≫ (L ◁ verdierCurry ((ρ_ L).hom ≫ ρ i)))) ≫ kunnethTwistMap (𝟙_ C) F L)

lemma tensorDualBasisKunnethInv_def {C : Type*} [Category* C] [MonoidalCategory C]
    [SymmetricCategory C] [MonoidalClosed C] [Preadditive C] {ι κ : Type*} [Fintype ι] [Fintype κ]
    {F L : C} (e : ι → (𝟙_ C ⟶ F)) (π : ι → (F ⟶ 𝟙_ C))
    (f : κ → (𝟙_ C ⟶ L)) (ρ : κ → (L ⟶ 𝟙_ C)) :
    tensorDualBasisKunnethInv e π f ρ =
      ∑ j : ι, ∑ i : κ, (λ_ ((ihom (F ⊗ L)).obj (F ⊗ L))).inv ≫
        (((λ_ (𝟙_ C)).inv ≫ (e j ⊗ₘ f i)) ▷ (ihom (F ⊗ L)).obj (F ⊗ L)) ≫
        (ihom.ev (F ⊗ L)).app (F ⊗ L) ≫
        ((((ρ_ F).inv ≫ (F ◁ verdierCurry ((ρ_ F).hom ≫ π j))) ⊗ₘ
          ((ρ_ L).inv ≫ (L ◁ verdierCurry ((ρ_ L).hom ≫ ρ i)))) ≫
          kunnethTwistMap (𝟙_ C) F L) := by rfl

/-- Standard Künneth morphism `ihom(Rⁿ, Rⁿ) ⟶ Rⁿ ⊗ (Rⁿ)∨` on `ModuleCat.of R (Fin n → R)`. -/
noncomputable def freeModuleKunnethInv (R : Type u) [CommRing R] (n : ℕ) :
    (ihom (ModuleCat.of R (Fin n → R))).obj (ModuleCat.of R (Fin n → R)) ⟶
      ModuleCat.of R (Fin n → R) ⊗
        verdierDual (𝟙_ (ModuleCat.{u} R)) (ModuleCat.of R (Fin n → R)) :=
  dualBasisKunnethInv (fun i : Fin n ↦ ModuleCat.ofHom (LinearMap.single R (fun _ ↦ R) i))
    (fun i : Fin n ↦ ModuleCat.ofHom (LinearMap.proj (R := R) (φ := fun _ : Fin n ↦ R) i))

lemma freeModuleKunnethInv_def (R : Type u) [CommRing R] (n : ℕ) :
    freeModuleKunnethInv R n =
      dualBasisKunnethInv (fun i : Fin n ↦ ModuleCat.ofHom (LinearMap.single R (fun _ ↦ R) i))
        (fun i : Fin n ↦
          ModuleCat.ofHom (LinearMap.proj (R := R) (φ := fun _ : Fin n ↦ R) i)) := by rfl

/-- Explicit categorical trace formula on `ModuleCat.of R (Fin n → R)`: `categoricalTrace` equals
`∑ i, eᵢ ≫ α ≫ πᵢ`. -/
theorem categoricalTrace_freeModuleKunnethInv (R : Type u) [CommRing R] (n : ℕ)
    (α : ModuleCat.of R (Fin n → R) ⟶ ModuleCat.of R (Fin n → R)) :
    categoricalTrace (freeModuleKunnethInv R n) α =
      ∑ i : Fin n,
        (ModuleCat.ofHom (LinearMap.single R (fun _ : Fin n ↦ R) i) :
            𝟙_ (ModuleCat.{u} R) ⟶ ModuleCat.of R (Fin n → R)) ≫ α ≫
          (ModuleCat.ofHom (LinearMap.proj (R := R) (φ := fun _ : Fin n ↦ R) i) :
            ModuleCat.of R (Fin n → R) ⟶ 𝟙_ (ModuleCat.{u} R)) := by
  rw [categoricalTrace_def, freeModuleKunnethInv_def, dualBasisKunnethInv_def,
    Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Category.assoc]
  rw [curry_comp_ev_assoc, whiskerLeft_verdierCurry_verdierEval, Iso.inv_hom_id_assoc]

/-- On `ModuleCat.of R (Fin n → R)`, `characteristicClass` equals `(n : R) • 𝟙 _`. -/
@[simp]
theorem characteristicClass_freeModuleKunnethInv (R : Type u) [CommRing R] (n : ℕ) :
    characteristicClass (freeModuleKunnethInv R n) = (n : R) • 𝟙 (𝟙_ (ModuleCat.{u} R)) := by
  rw [characteristicClass_def, categoricalTrace_freeModuleKunnethInv]
  have hdiag (i : Fin n) :
      (ModuleCat.ofHom (LinearMap.single R (fun _ : Fin n ↦ R) i) :
          𝟙_ (ModuleCat.{u} R) ⟶ ModuleCat.of R (Fin n → R)) ≫
        (ModuleCat.ofHom (LinearMap.proj (R := R) (φ := fun _ : Fin n ↦ R) i) :
          ModuleCat.of R (Fin n → R) ⟶ 𝟙_ (ModuleCat.{u} R)) =
      𝟙 (𝟙_ (ModuleCat.{u} R)) := by ext; simp; rfl
  simp [Category.id_comp, hdiag, Finset.sum_const, Nat.cast_smul_eq_nsmul]

/-- Tensored Künneth morphism on `ModuleCat.of R (Fin m → R) ⊗ ModuleCat.of R (Fin n → R)`. -/
noncomputable def freeModuleTensorKunnethInv (R : Type u) [CommRing R] (m n : ℕ) :
    (ihom (ModuleCat.of R (Fin m → R) ⊗ ModuleCat.of R (Fin n → R))).obj
        (ModuleCat.of R (Fin m → R) ⊗ ModuleCat.of R (Fin n → R)) ⟶
      (ModuleCat.of R (Fin m → R) ⊗ ModuleCat.of R (Fin n → R)) ⊗
        verdierDual (𝟙_ (ModuleCat.{u} R))
          (ModuleCat.of R (Fin m → R) ⊗ ModuleCat.of R (Fin n → R)) :=
  tensorDualBasisKunnethInv (fun j : Fin m ↦ ModuleCat.ofHom (LinearMap.single R (fun _ ↦ R) j))
    (fun j : Fin m ↦ ModuleCat.ofHom (LinearMap.proj (R := R) (φ := fun _ : Fin m ↦ R) j))
    (fun i : Fin n ↦ ModuleCat.ofHom (LinearMap.single R (fun _ ↦ R) i))
    (fun i : Fin n ↦ ModuleCat.ofHom (LinearMap.proj (R := R) (φ := fun _ : Fin n ↦ R) i))

lemma freeModuleTensorKunnethInv_def (R : Type u) [CommRing R] (m n : ℕ) :
    freeModuleTensorKunnethInv R m n =
      tensorDualBasisKunnethInv
        (fun j : Fin m ↦ ModuleCat.ofHom (LinearMap.single R (fun _ ↦ R) j))
        (fun j : Fin m ↦ ModuleCat.ofHom (LinearMap.proj (R := R) (φ := fun _ : Fin m ↦ R) j))
        (fun i : Fin n ↦ ModuleCat.ofHom (LinearMap.single R (fun _ ↦ R) i))
        (fun i : Fin n ↦
          ModuleCat.ofHom (LinearMap.proj (R := R) (φ := fun _ : Fin n ↦ R) i)) := by rfl

/-- Explicit rank-twist multiplicativity on `ModuleCat.{0} ℚ`: `((n : ℚ) * (m : ℚ)) • 𝟙 _`. -/
theorem characteristicClass_freeModuleTensorKunnethInv_rat (m n : ℕ) :
    characteristicClass (freeModuleTensorKunnethInv ℚ m n) =
      ((n : ℚ) * (m : ℚ)) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) := by
  let U := 𝟙_ (ModuleCat.{0} ℚ)
  let Vn := ModuleCat.of ℚ (Fin n → ℚ)
  have hrk : (MonoidalClosed.curry ((ρ_ Vn).hom ≫ 𝟙 Vn) ≫ freeModuleKunnethInv ℚ n) ≫
      verdierEval U Vn = (n : ℚ) • 𝟙 U := by
    simpa only [Category.assoc, characteristicClass_def, categoricalTrace_def] using
      characteristicClass_freeModuleKunnethInv ℚ n
  rw [characteristicClass_tensor_twist_smul (freeModuleKunnethInv ℚ m)
      (freeModuleTensorKunnethInv ℚ m n)
      (MonoidalClosed.curry ((ρ_ Vn).hom ≫ 𝟙 Vn) ≫ freeModuleKunnethInv ℚ n) (n : ℚ) hrk,
    characteristicClass_freeModuleKunnethInv ℚ m, smul_smul]
  have hcur {k : ℕ} (e : Fin k → (U ⟶ ModuleCat.of ℚ (Fin k → ℚ)))
      (π : Fin k → (ModuleCat.of ℚ (Fin k → ℚ) ⟶ U)) :
      MonoidalClosed.curry ((ρ_ (ModuleCat.of ℚ (Fin k → ℚ))).hom ≫ 𝟙 _) ≫
        dualBasisKunnethInv e π =
      ∑ i : Fin k, e i ≫ (ρ_ _).inv ≫ (_ ◁ verdierCurry ((ρ_ _).hom ≫ π i)) := by
    rw [dualBasisKunnethInv_def, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [curry_comp_ev_assoc, Category.id_comp]
  rw [freeModuleTensorKunnethInv_def, tensorDualBasisKunnethInv_def, freeModuleKunnethInv_def,
    freeModuleKunnethInv_def, hcur, hcur, Preadditive.comp_sum, tensor_sum,
    Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Preadditive.comp_sum, sum_tensor, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [curry_comp_ev_assoc, Category.id_comp, Category.assoc, tensorHom_comp_tensorHom_assoc,
    BraidedCategory.braiding_naturality_assoc, braiding_tensorUnit_right, ← unitors_equal,
    Category.assoc, Iso.inv_hom_id_assoc]

end IdentityTransversalityAndModuleWitnesses

section DerivedCategoryWitnesses

private lemma singleRat_id_ne_zero [HasDerivedCategory (ModuleCat.{0} ℚ)] :
    (𝟙 ((DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)) :
      (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)) ≠ 0 := fun h ↦
  one_ne_zero (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    ((DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).map_injective
      (((DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).map_id _).trans
        (h.trans ((DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).map_zero _ _).symm))))
    (1 : ℚ))

/-- Positive and negative recollement-defect witnesses on `DerivedCategory (ModuleCat.{0} ℚ)` via
`Recollement.prod D D` at `(ℚ[0], 0)` and `(0, ℚ[0])`. -/
private theorem exists_rat_derived_deltaDefect_witnesses :
    let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let D := DerivedCategory (ModuleCat.{0} ℚ)
    let R := CategoryTheory.Triangulated.Recollement.prod D D
    ∃ G₁ G₂ : D × D, Nontrivial (G₁ ⟶ G₁) ∧ Nontrivial (G₂ ⟶ G₂) ∧
      IsZero (deltaDefectObj R (𝟭 (D × D)) (𝟭 (D × D)) G₁) ∧
      IsIso (R.adjILowerStarIShriek.counit.app G₁) ∧
      ¬ IsZero (deltaDefectObj R (𝟭 (D × D)) (𝟭 (D × D)) G₂) ∧
      ¬ IsIso (R.adjILowerStarIShriek.counit.app G₂) := by
  let : HasDerivedCategory (ModuleCat.{0} ℚ) := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  let D := DerivedCategory (ModuleCat.{0} ℚ)
  let R := CategoryTheory.Triangulated.Recollement.prod D D
  let Q0 : D := (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
  have hQ0 : (𝟙 Q0 : Q0 ⟶ Q0) ≠ 0 := singleRat_id_ne_zero
  have hdef₁ : IsZero (deltaDefectObj R (𝟭 (D × D)) (𝟭 (D × D)) (Q0, 0)) := by
    rw [deltaDefectObj_def]; exact R.jLowerStar.map_isZero (isZero_zero D)
  have hdef₂ : ¬ IsZero (deltaDefectObj R (𝟭 (D × D)) (𝟭 (D × D)) (0, Q0)) := fun hz ↦
    hQ0 (((CategoryTheory.Prod.snd D D).map_isZero hz).eq_of_src (𝟙 Q0) 0)
  exact ⟨(Q0, 0), (0, Q0), ⟨⟨𝟙 _, 0, fun h ↦ hQ0 (congrArg Prod.fst h)⟩⟩,
    ⟨⟨𝟙 _, 0, fun h ↦ hQ0 (congrArg Prod.snd h)⟩⟩, hdef₁,
    (isIso_iff_isZero_deltaDefect R (𝟭 _) (𝟭 _) (Q0, 0) (Iso.refl _) _
      (Category.id_comp _).symm).mpr hdef₁, hdef₂, fun hiso ↦
    hdef₂ ((isIso_iff_isZero_deltaDefect R (𝟭 _) (𝟭 _) (0, Q0) (Iso.refl _) _
      (Category.id_comp _).symm).mp hiso)⟩

/-- Positive `[Nontrivial]` witnesses in `DerivedCategory (ModuleCat.{0} ℚ)` for both
`homAddEquivOfDistTriangLeft` and `homAddEquivOfDistTriangRight` on `E = ℚ[0]`. -/
private theorem exists_rat_derived_excision_witnesses :
    let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let D := DerivedCategory (ModuleCat.{0} ℚ)
    ∃ (E : D) (T_left T_right : Triangle D)
      (hL : T_left ∈ distTriang D) (hR : T_right ∈ distTriang D)
      (hL₀ : Subsingleton (E ⟶ T_left.obj₁)) (hL₁ : Subsingleton (E ⟶ T_left.obj₁⟦(1 : ℤ)⟧))
      (hR₀ : Subsingleton (E ⟶ T_right.obj₃)) (hR₁ : Subsingleton (E ⟶ T_right.obj₃⟦(-1 : ℤ)⟧)),
      Nontrivial (E ⟶ T_left.obj₂) ∧ Nontrivial (E ⟶ T_right.obj₁) ∧
      ∃ (u : E ⟶ T_left.obj₂) (v : E ⟶ T_right.obj₁),
        homAddEquivOfDistTriangLeft T_left hL E hL₀ hL₁ u ≠ 0 ∧
        homAddEquivOfDistTriangRight T_right hR E hR₀ hR₁ v ≠ 0 := by
  let : HasDerivedCategory (ModuleCat.{0} ℚ) := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  let D := DerivedCategory (ModuleCat.{0} ℚ)
  let Q0 : D := (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
  have hQ0 : (𝟙 Q0 : Q0 ⟶ Q0) ≠ 0 := singleRat_id_ne_zero
  let T_left : Triangle D := Triangle.mk (0 : (0 : D) ⟶ Q0) (𝟙 Q0) (0 : Q0 ⟶ (0 : D)⟦(1 : ℤ)⟧)
  have hL : T_left ∈ distTriang D := by
    rw [Triangle.distinguished_iff_of_isZero₁ _ (isZero_zero D)]; dsimp [T_left]; infer_instance
  refine ⟨Q0, T_left, contractibleTriangle Q0, hL, contractible_distinguished Q0,
    ⟨fun f g ↦ (isZero_zero D).eq_of_tgt f g⟩,
    ⟨fun f g ↦ ((shiftFunctor D (1 : ℤ)).map_isZero (isZero_zero D)).eq_of_tgt f g⟩,
    ⟨fun f g ↦ (isZero_zero D).eq_of_tgt f g⟩,
    ⟨fun f g ↦ ((shiftFunctor D (-1 : ℤ)).map_isZero (isZero_zero D)).eq_of_tgt f g⟩,
    ⟨⟨𝟙 Q0, 0, hQ0⟩⟩, ⟨⟨𝟙 Q0, 0, hQ0⟩⟩, 𝟙 Q0, 𝟙 Q0, ?_, ?_⟩
  · change 𝟙 Q0 ≫ 𝟙 Q0 ≠ 0; simpa using hQ0
  · change 𝟙 Q0 ≫ 𝟙 Q0 ≠ 0; simpa using hQ0

/-- Hypothesis-sharpness counterexample for `homAddEquivOfDistTriangLeft` in
`DerivedCategory (ModuleCat.{0} ℚ)`: on `contractibleTriangle ℚ[0]`, `Subsingleton (E ⟶ T.obj₁)`
fails and post-composition `(_ ≫ T.mor₂)` is NOT injective. -/
theorem not_injective_comp_mor₂_contractible_rat :
    let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let D := DerivedCategory (ModuleCat.{0} ℚ)
    let Q0 : D := (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
    let T : Triangle D := contractibleTriangle Q0
    T ∈ distTriang D ∧ ¬ Subsingleton (Q0 ⟶ T.obj₁) ∧
      ¬ Function.Injective (fun (f : Q0 ⟶ T.obj₂) ↦ f ≫ T.mor₂) := by
  let : HasDerivedCategory (ModuleCat.{0} ℚ) := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  let D := DerivedCategory (ModuleCat.{0} ℚ)
  let Q0 : D := (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
  let T : Triangle D := contractibleTriangle Q0
  have hQ0 : (𝟙 Q0 : Q0 ⟶ Q0) ≠ 0 := singleRat_id_ne_zero
  refine ⟨contractible_distinguished Q0, fun hsub ↦ hQ0 (hsub.elim (𝟙 Q0) 0), fun hinj ↦ ?_⟩
  exact hQ0 (hinj ((isZero_zero D).eq_of_tgt (𝟙 Q0 ≫ T.mor₂) (0 ≫ T.mor₂)))

end DerivedCategoryWitnesses

end PaperLib.AlgebraicGeometry.SixFunctors
