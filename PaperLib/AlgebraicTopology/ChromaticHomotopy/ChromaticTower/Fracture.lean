module

public import PaperLib.AlgebraicTopology.ChromaticHomotopy.ChromaticTower.Localization

import TauCeti.CategoryTheory.Triangulated.Orthogonal.Localization
import TauCeti.CategoryTheory.Triangulated.Signs
import TauCeti.CategoryTheory.Triangulated.TriangleIso

/-!
# Nested Bousfield Localizations, Monochromatic Fibers, and Chromatic Fracture

Nested triangulated Bousfield localization towers, monochromatic fibers, the octahedral
Mayer–Vietoris chromatic fracture distinguished triangle, and finite chromatic towers on
pretriangulated and triangulated categories:
1. Transition transformations `transitionNatTrans` (`transitionMap`), `MonochromaticFiber`, and
   the canonical monochromatic functor `monochromaticFunctor L₁ L₀ = L₁.loc ⋙ L₀.coloc`.
2. Nested localization coherence (`locCompLocIsoOfLE`, `locCompLocIsoOfLE'`), monochromaticity and
   idempotence of monochromatic fibers (`canonicalMonochromaticFiber`, `isoMonochromaticFunctor`,
   `monochromaticFunctorIdemIso`), and the octahedral Mayer–Vietoris chromatic fracture triangle
   (`fractureMap`, `monochromaticIsoColocAux`, `chromatic_fracture_distinguished`).
3. Cocycle transition laws and asymmetric Hom-orthogonality of monochromatic layers for `ℕ`-indexed
   and finite `Fin (m + 1)`-indexed chromatic towers.

## Main declarations

- `CategoryTheory.BousfieldLocalization.transitionMap`,
  `CategoryTheory.BousfieldLocalization.transitionNatTrans`,
  `CategoryTheory.BousfieldLocalization.monochromaticFunctor`,
  `CategoryTheory.MonochromaticFiber`.
- `CategoryTheory.BousfieldLocalization.locCompLocIsoOfLE`,
  `CategoryTheory.BousfieldLocalization.locCompLocIsoOfLE'`,
  `CategoryTheory.BousfieldLocalization.canonicalMonochromaticFiber`,
  `CategoryTheory.MonochromaticFiber.isoMonochromaticFunctor`,
  `CategoryTheory.BousfieldLocalization.monochromaticFunctorIdemIso`,
  `CategoryTheory.BousfieldLocalization.fractureMap`,
  `CategoryTheory.BousfieldLocalization.monochromaticIsoColocAux`,
  `CategoryTheory.BousfieldLocalization.chromatic_fracture_distinguished`.
- `CategoryTheory.BousfieldLocalization.towerTransition`,
  `CategoryTheory.BousfieldLocalization.towerMonochromatic_orthogonal`,
  `CategoryTheory.BousfieldLocalization.finTowerTransition`,
  `CategoryTheory.BousfieldLocalization.finTowerMonochromatic_orthogonal`.
-/

@[expose] public section

namespace CategoryTheory
open Category Limits Pretriangulated Triangulated ZeroObject
universe v u

/-! ### 1. Nested Bousfield Localizations and Monochromatic Fibers -/

section MonochromaticDefs
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace BousfieldLocalization
section Transition
variable {P₁ P₀ : ObjectProperty C} [P₁.IsTriangulated]
  (L₁ : BousfieldLocalization P₁) (L₀ : BousfieldLocalization P₀)
/-- Given `hP : P₁ ≤ P₀`, `transitionMap L₁ L₀ hP X` is the unique chromatic transition morphism
`L₁.loc.obj X ⟶ L₀.loc.obj X` satisfying `L₁.η.app X ≫ transitionMap L₁ L₀ hP X = L₀.η.app X`. -/
noncomputable def transitionMap (hP : P₁ ≤ P₀) (X : C) : L₁.loc.obj X ⟶ L₀.loc.obj X :=
  (L₁.homEquivOfRightOrthogonal X
    (ObjectProperty.antitone_rightOrthogonal hP _ (L₀.loc_mem X))).symm (L₀.η.app X)

/-- Definitional unfolding of `transitionMap L₁ L₀ hP X`. -/
lemma transitionMap_def (hP : P₁ ≤ P₀) (X : C) :
    transitionMap L₁ L₀ hP X =
      (L₁.homEquivOfRightOrthogonal X
        (ObjectProperty.antitone_rightOrthogonal hP _ (L₀.loc_mem X))).symm (L₀.η.app X) := rfl

/-- Compatibility of the chromatic transition morphism with the localization units:
`L₁.η.app X ≫ transitionMap L₁ L₀ hP X = L₀.η.app X`. -/
@[simp, reassoc, grind =] theorem η_comp_transitionMap (hP : P₁ ≤ P₀) (X : C) :
    L₁.η.app X ≫ transitionMap L₁ L₀ hP X = L₀.η.app X :=
  L₁.η_comp_homEquivOfRightOrthogonal_symm X
    (ObjectProperty.antitone_rightOrthogonal hP _ (L₀.loc_mem X)) (L₀.η.app X)

/-- Uniqueness criterion for `transitionMap L₁ L₀ hP X` from compatibility with the units. -/
theorem eq_transitionMap_of_η_comp {hP : P₁ ≤ P₀} {X : C} {g : L₁.loc.obj X ⟶ L₀.loc.obj X}
    (hg : L₁.η.app X ≫ g = L₀.η.app X) : g = transitionMap L₁ L₀ hP X :=
  (L₁.bijective_precomp_η X (ObjectProperty.antitone_rightOrthogonal hP _ (L₀.loc_mem X))).1
    (hg.trans (η_comp_transitionMap L₁ L₀ hP X).symm)

/-- Unique characterization of the chromatic transition morphism `L₁.loc.obj X ⟶ L₀.loc.obj X`. -/
theorem existsUnique_transitionMap (hP : P₁ ≤ P₀) (X : C) :
    ∃! g : L₁.loc.obj X ⟶ L₀.loc.obj X, L₁.η.app X ≫ g = L₀.η.app X :=
  ⟨transitionMap L₁ L₀ hP X, η_comp_transitionMap L₁ L₀ hP X,
    fun _ hg ↦ eq_transitionMap_of_η_comp L₁ L₀ hg⟩

/-- Naturality of the chromatic transition morphism `transitionMap L₁ L₀ hP`. -/
@[reassoc] theorem transitionMap_naturality (hP : P₁ ≤ P₀) {X Y : C} (f : X ⟶ Y) :
    L₁.loc.map f ≫ transitionMap L₁ L₀ hP Y = transitionMap L₁ L₀ hP X ≫ L₀.loc.map f := by
  apply (L₁.bijective_precomp_η X (ObjectProperty.antitone_rightOrthogonal hP _ (L₀.loc_mem Y))).1
  have hnat₁ : f ≫ L₁.η.app Y = L₁.η.app X ≫ L₁.loc.map f := L₁.η.naturality f
  have hnat₀ : f ≫ L₀.η.app Y = L₀.η.app X ≫ L₀.loc.map f := L₀.η.naturality f
  dsimp
  rw [← Category.assoc, ← hnat₁, Category.assoc, η_comp_transitionMap, hnat₀, ← Category.assoc,
    η_comp_transitionMap]

/-- The chromatic transition natural transformation `L₁.loc ⟶ L₀.loc` for `hP : P₁ ≤ P₀`. -/
@[simps app]
noncomputable def transitionNatTrans (hP : P₁ ≤ P₀) : L₁.loc ⟶ L₀.loc where
  app X := transitionMap L₁ L₀ hP X
  naturality _ _ f := transitionMap_naturality L₁ L₀ hP f

/-- Definitional unfolding of `transitionNatTrans L₁ L₀ hP`. -/
lemma transitionNatTrans_def (hP : P₁ ≤ P₀) :
    transitionNatTrans L₁ L₀ hP =
      ⟨fun X ↦ transitionMap L₁ L₀ hP X, fun _ _ f ↦ transitionMap_naturality L₁ L₀ hP f⟩ := rfl

/-- Compatibility `transitionMap L₁ L₀ hP X ≫ L₀.loc.map (L₁.η.app X) = L₀.η.app (L₁.loc.obj X)`. -/
@[reassoc] theorem transitionMap_comp_loc_map_η (hP : P₁ ≤ P₀) (X : C) :
    transitionMap L₁ L₀ hP X ≫ L₀.loc.map (L₁.η.app X) = L₀.η.app (L₁.loc.obj X) := by
  apply (L₁.bijective_precomp_η X
    (ObjectProperty.antitone_rightOrthogonal hP _ (L₀.loc_mem (L₁.loc.obj X)))).1
  have hnat : L₁.η.app X ≫ L₀.η.app (L₁.loc.obj X) = L₀.η.app X ≫ L₀.loc.map (L₁.η.app X) :=
    L₀.η.naturality (L₁.η.app X)
  dsimp
  rw [← Category.assoc, η_comp_transitionMap, hnat]
end Transition
/-- Canonical *monochromatic functor* $M_n = C_{n-1} \circ L_n : C \to C$ (`L₁.loc ⋙ L₀.coloc`). -/
def monochromaticFunctor {P₁ P₀ : ObjectProperty C}
    (L₁ : BousfieldLocalization P₁) (L₀ : BousfieldLocalization P₀) : C ⥤ C :=
  L₁.loc ⋙ L₀.coloc

/-- Definitional unfolding of `monochromaticFunctor L₁ L₀`. -/
lemma monochromaticFunctor_def {P₁ P₀ : ObjectProperty C}
    (L₁ : BousfieldLocalization P₁) (L₀ : BousfieldLocalization P₀) :
    monochromaticFunctor L₁ L₀ = L₁.loc ⋙ L₀.coloc := rfl

/-- Object action of `monochromaticFunctor L₁ L₀`: `L₀.coloc.obj (L₁.loc.obj X)`. -/
@[simp, grind =] lemma monochromaticFunctor_obj {P₁ P₀ : ObjectProperty C}
    (L₁ : BousfieldLocalization P₁) (L₀ : BousfieldLocalization P₀) (X : C) :
    (monochromaticFunctor L₁ L₀).obj X = L₀.coloc.obj (L₁.loc.obj X) := rfl

/-- Morphism action of `monochromaticFunctor L₁ L₀`: `L₀.coloc.map (L₁.loc.map f)`. -/
@[simp, grind =] lemma monochromaticFunctor_map {P₁ P₀ : ObjectProperty C}
    (L₁ : BousfieldLocalization P₁) (L₀ : BousfieldLocalization P₀) {X Y : C} (f : X ⟶ Y) :
    (monochromaticFunctor L₁ L₀).map f = L₀.coloc.map (L₁.loc.map f) := rfl
end BousfieldLocalization
/-- A *monochromatic fiber* for nested Bousfield localizations `L₁` and `L₀` (`hP : P₁ ≤ P₀`) on
`X : C` is a distinguished fiber triangle `fiber ⟶ L₁.loc.obj X ⟶ L₀.loc.obj X ⟶ fiber⟦1⟧`. -/
structure MonochromaticFiber {P₁ P₀ : ObjectProperty C} [P₁.IsTriangulated]
    (L₁ : BousfieldLocalization P₁) (L₀ : BousfieldLocalization P₀) (hP : P₁ ≤ P₀) (X : C) where
  /-- The monochromatic fiber object $M_n X$. -/
  fiber : C
  /-- The fiber inclusion morphism $\iota_X : M_n X \to L_n X$. -/
  ι : fiber ⟶ L₁.loc.obj X
  /-- The connecting morphism $\partial_X : L_{n-1} X \to (M_n X)[1]$. -/
  δ : L₀.loc.obj X ⟶ fiber⟦(1 : ℤ)⟧
  /-- The fiber triangle `fiber ⟶ L₁.loc.obj X ⟶ L₀.loc.obj X ⟶ fiber⟦1⟧` is distinguished. -/
  distinguished :
    Triangle.mk ι (BousfieldLocalization.transitionMap L₁ L₀ hP X) δ ∈ distTriang C

namespace MonochromaticFiber
variable {P₁ P₀ : ObjectProperty C} [P₁.IsTriangulated]
  {L₁ : BousfieldLocalization P₁} {L₀ : BousfieldLocalization P₀} {hP : P₁ ≤ P₀} {X : C}
/-- The distinguished triangle `M.fiber ⟶ L₁.loc.obj X ⟶ L₀.loc.obj X ⟶ M.fiber⟦1⟧`. -/
@[simps! obj₁ obj₂ obj₃ mor₁ mor₂ mor₃]
noncomputable def triangle (M : MonochromaticFiber L₁ L₀ hP X) : Triangle C :=
  Triangle.mk M.ι (BousfieldLocalization.transitionMap L₁ L₀ hP X) M.δ

/-- Definitional unfolding of `MonochromaticFiber.triangle`. -/
lemma triangle_def (M : MonochromaticFiber L₁ L₀ hP X) :
    M.triangle = Triangle.mk M.ι (BousfieldLocalization.transitionMap L₁ L₀ hP X) M.δ := rfl
end MonochromaticFiber
end MonochromaticDefs

/-! ### 2. Monochromatic Layer Characterization and Chromatic Mayer–Vietoris Fracture -/

section ChromaticTowerFracture
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace BousfieldLocalization
section NestedLower
variable {P₁ P₀ : ObjectProperty C} [P₁.IsTriangulated]
  (L₁ : BousfieldLocalization P₁) (L₀ : BousfieldLocalization P₀)
/-- For `hP : P₁ ≤ P₀`, `L₁.η.app (L₀.loc.obj X)` is an isomorphism. -/
theorem isIso_η_loc_of_le (hP : P₁ ≤ P₀) (X : C) : IsIso (L₁.η.app (L₀.loc.obj X)) :=
  (L₁.rightOrthogonal_iff_isIso_η (L₀.loc.obj X)).mp
    (ObjectProperty.antitone_rightOrthogonal hP _ (L₀.loc_mem X))

/-- Canonical isomorphism `L₀.loc.obj X ≅ L₁.loc.obj (L₀.loc.obj X)` for `hP : P₁ ≤ P₀`. -/
noncomputable def locCompLocIsoOfLE' (hP : P₁ ≤ P₀) (X : C) :
    L₀.loc.obj X ≅ L₁.loc.obj (L₀.loc.obj X) :=
  @asIso _ _ _ _ (L₁.η.app (L₀.loc.obj X)) (isIso_η_loc_of_le L₁ L₀ hP X)

/-- The forward morphism of `locCompLocIsoOfLE' L₁ L₀ hP X` is `L₁.η.app (L₀.loc.obj X)`. -/
@[simp, grind =] lemma locCompLocIsoOfLE'_hom (hP : P₁ ≤ P₀) (X : C) :
    (locCompLocIsoOfLE' L₁ L₀ hP X).hom = L₁.η.app (L₀.loc.obj X) := rfl
end NestedLower

section NestedUpper
variable {P₁ P₀ : ObjectProperty C} [P₀.IsTriangulated]
  (L₁ : BousfieldLocalization P₁) (L₀ : BousfieldLocalization P₀)
/-- For `hP : P₁ ≤ P₀`, `L₀.loc.map (L₁.η.app X)` is an isomorphism. -/
theorem isIso_loc_map_η_of_le (hP : P₁ ≤ P₀) (X : C) : IsIso (L₀.loc.map (L₁.η.app X)) :=
  (Triangle.isZero₁_iff_isIso₂ _ (L₀.loc.map_distinguished _ (L₁.distinguished X))).mp
    (L₀.isZero_loc_of_mem (hP _ (L₁.coloc_mem X)))

/-- Canonical isomorphism `L₀.loc.obj X ≅ L₀.loc.obj (L₁.loc.obj X)` for `hP : P₁ ≤ P₀`. -/
noncomputable def locCompLocIsoOfLE (hP : P₁ ≤ P₀) (X : C) :
    L₀.loc.obj X ≅ L₀.loc.obj (L₁.loc.obj X) :=
  @asIso _ _ _ _ (L₀.loc.map (L₁.η.app X)) (isIso_loc_map_η_of_le L₁ L₀ hP X)

/-- The forward morphism of `locCompLocIsoOfLE L₁ L₀ hP X` is `L₀.loc.map (L₁.η.app X)`. -/
@[simp, grind =] lemma locCompLocIsoOfLE_hom (hP : P₁ ≤ P₀) (X : C) :
    (locCompLocIsoOfLE L₁ L₀ hP X).hom = L₀.loc.map (L₁.η.app X) := rfl
end NestedUpper

section NestedCoherence
variable {P₁ P₀ : ObjectProperty C} [P₁.IsTriangulated] [P₀.IsTriangulated]
  (L₁ : BousfieldLocalization P₁) (L₀ : BousfieldLocalization P₀)
/-- Compatibility of `locCompLocIsoOfLE` with `transitionMap L₁ L₀ hP X`. -/
@[simp, reassoc, grind =] theorem η_comp_locCompLocIsoOfLE_inv (hP : P₁ ≤ P₀) (X : C) :
    L₀.η.app (L₁.loc.obj X) ≫ (locCompLocIsoOfLE L₁ L₀ hP X).inv = transitionMap L₁ L₀ hP X := by
  rw [← transitionMap_comp_loc_map_η L₁ L₀ hP X, Category.assoc]
  change transitionMap L₁ L₀ hP X ≫
    (locCompLocIsoOfLE L₁ L₀ hP X).hom ≫ (locCompLocIsoOfLE L₁ L₀ hP X).inv = _
  rw [Iso.hom_inv_id, Category.comp_id]

/-- The chromatic transition morphism `transitionMap L₁ L₀ hP X` belongs to `P₀.trW`. -/
theorem transitionMap_mem_trW (hP : P₁ ≤ P₀) (X : C) : P₀.trW (transitionMap L₁ L₀ hP X) := by
  rw [← η_comp_locCompLocIsoOfLE_inv L₁ L₀ hP X]
  exact MorphismProperty.RespectsIso.postcomp P₀.trW (locCompLocIsoOfLE L₁ L₀ hP X).inv
    (L₀.η.app (L₁.loc.obj X)) (L₀.η_app_mem_trW (L₁.loc.obj X))

/-- Canonical `MonochromaticFiber` on `X` with fiber `(monochromaticFunctor L₁ L₀).obj X`. -/
@[simps fiber ι δ]
noncomputable def canonicalMonochromaticFiber (hP : P₁ ≤ P₀) (X : C) :
    MonochromaticFiber L₁ L₀ hP X where
  fiber := (monochromaticFunctor L₁ L₀).obj X
  ι := L₀.ε.app (L₁.loc.obj X)
  δ := (locCompLocIsoOfLE L₁ L₀ hP X).hom ≫ L₀.δ.app (L₁.loc.obj X)
  distinguished := isomorphic_distinguished _ (L₀.distinguished (L₁.loc.obj X)) _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (locCompLocIsoOfLE L₁ L₀ hP X)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((transitionMap_comp_loc_map_η L₁ L₀ hP X).trans (Category.id_comp _).symm)
      (by dsimp; rw [Functor.map_id, Category.comp_id]))
end NestedCoherence
end BousfieldLocalization

namespace MonochromaticFiber
section LocalLayer
variable {P₁ P₀ : ObjectProperty C} [P₁.IsTriangulated]
  {L₁ : BousfieldLocalization P₁} {L₀ : BousfieldLocalization P₀} {hP : P₁ ≤ P₀} {X : C}
/-- Every monochromatic fiber `M.fiber` is `P₁`-local (`P₁.rightOrthogonal M.fiber`). -/
theorem rightOrthogonal_fiber (M : MonochromaticFiber L₁ L₀ hP X) : P₁.rightOrthogonal M.fiber :=
  P₁.rightOrthogonal.ext_of_isTriangulatedClosed₁ _ M.distinguished
    (L₁.loc_mem X) (ObjectProperty.antitone_rightOrthogonal hP _ (L₀.loc_mem X))

/-- Since `M.fiber` is `P₁`-local, `L₁.η.app M.fiber` is an isomorphism. -/
theorem isIso_η_fiber (M : MonochromaticFiber L₁ L₀ hP X) : IsIso (L₁.η.app M.fiber) :=
  (L₁.rightOrthogonal_iff_isIso_η M.fiber).mp M.rightOrthogonal_fiber

/-- Canonical isomorphism `L₁.loc.obj M.fiber ≅ M.fiber`. -/
noncomputable def locIso (M : MonochromaticFiber L₁ L₀ hP X) : L₁.loc.obj M.fiber ≅ M.fiber :=
  (@asIso _ _ _ _ (L₁.η.app M.fiber) M.isIso_η_fiber).symm

/-- The inverse morphism of `M.locIso` is `L₁.η.app M.fiber`. -/
@[simp, grind =] lemma locIso_inv (M : MonochromaticFiber L₁ L₀ hP X) :
    M.locIso.inv = L₁.η.app M.fiber := rfl
end LocalLayer

section AcyclicLayer
variable {P₁ P₀ : ObjectProperty C} [P₁.IsTriangulated] [P₀.IsTriangulated]
  [P₀.IsClosedUnderIsomorphisms]
  {L₁ : BousfieldLocalization P₁} {L₀ : BousfieldLocalization P₀} {hP : P₁ ≤ P₀} {X : C}
/-- Every monochromatic fiber `M.fiber` is `P₀`-acyclic (`P₀ M.fiber`). -/
theorem prop_fiber (M : MonochromaticFiber L₁ L₀ hP X) : P₀ M.fiber :=
  (P₀.trW_iff_of_distinguished' _ M.distinguished).mp
    (BousfieldLocalization.transitionMap_mem_trW L₁ L₀ hP X)

/-- Any monochromatic fiber `M` on `X` defines a `P₀`-localization sequence on `L₁.loc.obj X`. -/
noncomputable def toLocalizationSeq (M : MonochromaticFiber L₁ L₀ hP X) :
    BousfieldLocalizationSeq P₀ (L₁.loc.obj X) :=
  ⟨M.fiber, L₀.loc.obj X, M.ι, BousfieldLocalization.transitionMap L₁ L₀ hP X, M.δ,
    M.distinguished, M.prop_fiber, L₀.loc_mem X⟩

/-- Since `M.fiber` is `P₀`-acyclic, `L₀.loc.obj M.fiber` is a zero object. -/
theorem isZero_loc (M : MonochromaticFiber L₁ L₀ hP X) : IsZero (L₀.loc.obj M.fiber) :=
  L₀.isZero_loc_of_mem M.prop_fiber

/-- Canonical isomorphism `M.fiber ≅ (monochromaticFunctor L₁ L₀).obj X`. -/
noncomputable def isoMonochromaticFunctor (M : MonochromaticFiber L₁ L₀ hP X) :
    M.fiber ≅ (BousfieldLocalization.monochromaticFunctor L₁ L₀).obj X :=
  M.toLocalizationSeq.uniqueColocIso (L₀.seq (L₁.loc.obj X))
end AcyclicLayer
end MonochromaticFiber

namespace BousfieldLocalization
section MonochromaticIdempotence
variable {P₁ P₀ : ObjectProperty C} [P₁.IsTriangulated] [P₀.IsTriangulated]
  (L₁ : BousfieldLocalization P₁) (L₀ : BousfieldLocalization P₀)
/-- Idempotence of the monochromatic functor: `M_n (M_n X) ≅ M_n X`. -/
noncomputable def monochromaticFunctorIdemIso (hP : P₁ ≤ P₀) (X : C) :
    (monochromaticFunctor L₁ L₀).obj ((monochromaticFunctor L₁ L₀).obj X) ≅
      (monochromaticFunctor L₁ L₀).obj X :=
  L₀.coloc.mapIso (canonicalMonochromaticFiber L₁ L₀ hP X).locIso ≪≫
    @asIso _ _ _ _ (L₀.ε.app (L₀.coloc.obj (L₁.loc.obj X))) (L₀.isIso_ε_coloc (L₁.loc.obj X))

/-- Vanishing of the monochromatic functor on `P₀`-localizations: `IsZero (M_n (L_{n-1} X))`. -/
theorem isZero_monochromaticFunctor_loc (hP : P₁ ≤ P₀) (X : C) :
    IsZero ((monochromaticFunctor L₁ L₀).obj (L₀.loc.obj X)) :=
  (L₀.isZero_coloc_loc X).of_iso (L₀.coloc.mapIso (locCompLocIsoOfLE' L₁ L₀ hP X)).symm
end MonochromaticIdempotence

section ChromaticFracture
private lemma mayer_vietoris_distTriang [IsTriangulated C] {M A A' B B' : C}
    {i₁ : M ⟶ A} {α : A ⟶ A'} {d₁ : A' ⟶ M⟦(1 : ℤ)⟧}
    {i₂ : M ⟶ B} {γ : B ⟶ B'} {d₂ : B' ⟶ M⟦(1 : ℤ)⟧} {β : A ⟶ B} {φ : A' ⟶ B'}
    (hT₁ : Triangle.mk i₁ α d₁ ∈ distTriang C) (hT₂ : Triangle.mk i₂ γ d₂ ∈ distTriang C)
    (hcomm₁ : i₁ ≫ β = i₂) (hcomm₂ : α ≫ φ = β ≫ γ) (hzero_AB : ∀ f : A' ⟶ B, f = 0)
    (hinj : Function.Injective (fun g : A' ⟶ B' ↦ α ≫ g)) :
    ∃ d : B' ⟶ A⟦(1 : ℤ)⟧,
      Triangle.mk (biprod.lift α β) (biprod.desc φ (-γ)) d ∈ distTriang C := by
  let u₁₂ : A'⟦(-1 : ℤ)⟧ ⟶ M := -d₁⟦(-1 : ℤ)⟧' ≫ (shiftEquiv C (1 : ℤ)).unitIso.inv.app M
  let w₁₂ : A ⟶ (A'⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ := α ≫ (shiftEquiv C (1 : ℤ)).counitIso.inv.app A'
  let w₁₃ : A' ⊞ B ⟶ (A'⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ :=
    biprod.fst ≫ (shiftEquiv C (1 : ℤ)).counitIso.inv.app A'
  have h₁₂ : Triangle.mk u₁₂ i₁ w₁₂ ∈ distTriang C := inv_rot_of_distTriang _ hT₁
  have h_biprod : Triangle.mk (biprod.inr : B ⟶ A' ⊞ B) biprod.fst (0 : A' ⟶ B⟦(1 : ℤ)⟧) ∈
      distTriang C := by
    refine isomorphic_distinguished _ (binaryBiproductTriangle_distinguished B A') _ ?_
    refine Triangle.isoMk _ _ (Iso.refl B) (biprod.braiding A' B) (Iso.refl A') ?_ ?_ ?_
    · change (biprod.inr : B ⟶ A' ⊞ B) ≫ biprod.lift biprod.snd biprod.fst =
        𝟙 B ≫ (biprod.inl : B ⟶ B ⊞ A')
      exact biprod.hom_ext _ _ (by simp) (by simp)
    · change (biprod.fst : A' ⊞ B ⟶ A') ≫ 𝟙 A' =
        biprod.lift biprod.snd biprod.fst ≫ (biprod.snd : B ⊞ A' ⟶ A')
      exact biprod.hom_ext' _ _ (by simp) (by simp)
    · change (0 : A' ⟶ B⟦(1 : ℤ)⟧) ≫ (𝟙 B)⟦(1 : ℤ)⟧' = 𝟙 A' ≫ (0 : A' ⟶ B⟦(1 : ℤ)⟧)
      simp
  have h₁₃ : Triangle.mk (0 : A'⟦(-1 : ℤ)⟧ ⟶ B) (biprod.inr : B ⟶ A' ⊞ B) w₁₃ ∈ distTriang C := by
    have hinv : Triangle.mk
        (-(0 : A' ⟶ B⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧' ≫ (shiftEquiv C (1 : ℤ)).unitIso.inv.app B)
        (biprod.inr : B ⟶ A' ⊞ B) w₁₃ ∈ distTriang C := inv_rot_of_distTriang _ h_biprod
    have hz0 : -(0 : A' ⟶ B⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧' ≫ (shiftEquiv C (1 : ℤ)).unitIso.inv.app B =
        (0 : A'⟦(-1 : ℤ)⟧ ⟶ B) := by simp
    rwa [hz0] at hinv
  have hcomp : u₁₂ ≫ i₂ = (0 : A'⟦(-1 : ℤ)⟧ ⟶ B) := by
    have hz : u₁₂ ≫ i₁ = 0 := comp_distTriang_mor_zero₁₂ _ h₁₂
    rw [← hcomm₁, ← Category.assoc, hz, zero_comp]
  let o := someOctahedron hcomp h₁₂ hT₂ h₁₃
  have hm₁_fst : o.m₁ ≫ biprod.fst = α :=
    (cancel_mono ((shiftEquiv C (1 : ℤ)).counitIso.inv.app A')).mp
      ((Category.assoc o.m₁ biprod.fst _).trans o.comm₂)
  have hm₁_snd : o.m₁ ≫ biprod.snd = β := by
    have hc₁ : i₁ ≫ o.m₁ = i₂ ≫ biprod.inr := o.comm₁
    have hdiff : i₁ ≫ (o.m₁ ≫ biprod.snd - β) = 0 := by
      rw [Preadditive.comp_sub, ← Category.assoc, hc₁, Category.assoc, biprod.inr_snd,
        Category.comp_id, hcomm₁, sub_self]
    obtain ⟨q, hq⟩ := Triangle.yoneda_exact₂ _ hT₁ _ hdiff
    have hq' : o.m₁ ≫ biprod.snd - β = α ≫ q := hq
    rw [hzero_AB q, comp_zero] at hq'
    exact sub_eq_zero.mp hq'
  have hm₁ : o.m₁ = biprod.lift α β :=
    biprod.hom_ext _ _ (by simpa using hm₁_fst) (by simpa using hm₁_snd)
  have hm₃_inr : biprod.inr ≫ o.m₃ = γ := o.comm₃
  have hm₃_inl : biprod.inl ≫ o.m₃ = -φ := by
    have hz : o.m₁ ≫ o.m₃ = 0 := comp_distTriang_mor_zero₁₂ _ o.mem
    have hz' : α ≫ (biprod.inl ≫ o.m₃) + β ≫ (biprod.inr ≫ o.m₃) = 0 := by
      calc α ≫ (biprod.inl ≫ o.m₃) + β ≫ (biprod.inr ≫ o.m₃)
        _ = (α ≫ biprod.inl + β ≫ biprod.inr) ≫ o.m₃ := by simp
        _ = biprod.lift α β ≫ o.m₃ := by congr 1; exact biprod.hom_ext _ _ (by simp) (by simp)
        _ = 0 := by rw [← hm₁, hz]
    rw [hm₃_inr, ← hcomm₂] at hz'
    have heq : α ≫ (biprod.inl ≫ o.m₃) = α ≫ (-φ) := by
      rw [Preadditive.comp_neg, eq_neg_iff_add_eq_zero]; exact hz'
    exact hinj heq
  have hm₃ : o.m₃ = -biprod.desc φ (-γ) :=
    biprod.hom_ext' _ _ (by simp [hm₃_inl]) (by simp [hm₃_inr])
  refine ⟨-(d₂ ≫ i₁⟦(1 : ℤ)⟧'), ?_⟩
  have hmem : Triangle.mk o.m₁ o.m₃ (d₂ ≫ i₁⟦(1 : ℤ)⟧') ∈ distTriang C := o.mem
  rw [hm₁, hm₃] at hmem
  have hmem' : Triangle.mk (biprod.lift α β) (-biprod.desc φ (-γ))
      (-(-(d₂ ≫ i₁⟦(1 : ℤ)⟧'))) ∈ distTriang C := by simpa [neg_neg] using hmem
  exact isomorphic_distinguished _ hmem' _ (Triangle.isoNegThird _ _ _).symm

section FractureMap
variable {P₁ P₀ K : ObjectProperty C} [P₁.IsTriangulated] [P₀.IsTriangulated]
  (L₁ : BousfieldLocalization P₁) (L₀ : BousfieldLocalization P₀) (LK : BousfieldLocalization K)
/-- Given `hPK : P₁ = P₀ ⊓ K`, `fractureMap L₁ L₀ LK hPK X` is the unique morphism
`L₀.loc.obj X ⟶ L₀.loc.obj (LK.loc.obj X)` satisfying `α_X ≫ φ_X = β_X ≫ γ_X`. -/
noncomputable def fractureMap (hPK : P₁ = P₀ ⊓ K) (X : C) :
    L₀.loc.obj X ⟶ L₀.loc.obj (LK.loc.obj X) :=
  let hP₀ : P₁ ≤ P₀ := hPK.trans_le inf_le_left
  let hK : P₁ ≤ K := hPK.trans_le inf_le_right
  have hloc : P₀.trW.isLocal (L₀.loc.obj (LK.loc.obj X)) := by
    rw [P₀.isLocal_trW]; exact L₀.loc_mem (LK.loc.obj X)
  (Equiv.ofBijective _ (hloc (transitionMap L₁ L₀ hP₀ X)
    (transitionMap_mem_trW L₁ L₀ hP₀ X))).symm
    (transitionMap L₁ LK hK X ≫ L₀.η.app (LK.loc.obj X))

/-- Commutativity of the chromatic fracture square: `α_X ≫ φ_X = β_X ≫ L₀.η.app (LK.loc.obj X)`. -/
@[simp, reassoc, grind =] theorem transitionMap_comp_fractureMap (hPK : P₁ = P₀ ⊓ K) (X : C) :
    transitionMap L₁ L₀ (hPK.trans_le inf_le_left) X ≫ fractureMap L₁ L₀ LK hPK X =
      transitionMap L₁ LK (hPK.trans_le inf_le_right) X ≫ L₀.η.app (LK.loc.obj X) := by
  let hP₀ : P₁ ≤ P₀ := hPK.trans_le inf_le_left
  have hloc : P₀.trW.isLocal (L₀.loc.obj (LK.loc.obj X)) := by
    rw [P₀.isLocal_trW]; exact L₀.loc_mem (LK.loc.obj X)
  exact (Equiv.ofBijective _ (hloc (transitionMap L₁ L₀ hP₀ X)
    (transitionMap_mem_trW L₁ L₀ hP₀ X))).apply_symm_apply _

/-- Uniqueness criterion for `fractureMap L₁ L₀ LK hPK X` from the fracture square identity. -/
theorem eq_fractureMap_of_comp {hPK : P₁ = P₀ ⊓ K} {X : C}
    {φ : L₀.loc.obj X ⟶ L₀.loc.obj (LK.loc.obj X)}
    (hφ : transitionMap L₁ L₀ (hPK.trans_le inf_le_left) X ≫ φ =
      transitionMap L₁ LK (hPK.trans_le inf_le_right) X ≫ L₀.η.app (LK.loc.obj X)) :
    φ = fractureMap L₁ L₀ LK hPK X := by
  let hP₀ : P₁ ≤ P₀ := hPK.trans_le inf_le_left
  have hloc : P₀.trW.isLocal (L₀.loc.obj (LK.loc.obj X)) := by
    rw [P₀.isLocal_trW]; exact L₀.loc_mem (LK.loc.obj X)
  exact (hloc (transitionMap L₁ L₀ hP₀ X) (transitionMap_mem_trW L₁ L₀ hP₀ X)).1
    (hφ.trans (transitionMap_comp_fractureMap L₁ L₀ LK hPK X).symm)

/-- Existence and uniqueness of `fractureMap L₁ L₀ LK hPK X`. -/
theorem existsUnique_fractureMap (hPK : P₁ = P₀ ⊓ K) (X : C) :
    ∃! φ : L₀.loc.obj X ⟶ L₀.loc.obj (LK.loc.obj X),
      transitionMap L₁ L₀ (hPK.trans_le inf_le_left) X ≫ φ =
        transitionMap L₁ LK (hPK.trans_le inf_le_right) X ≫ L₀.η.app (LK.loc.obj X) :=
  ⟨fractureMap L₁ L₀ LK hPK X, transitionMap_comp_fractureMap L₁ L₀ LK hPK X,
    fun _ hφ ↦ eq_fractureMap_of_comp L₁ L₀ LK hφ⟩

/-- Explicit identification `fractureMap L₁ L₀ LK hPK X = L₀.loc.map (LK.η.app X)`. -/
theorem fractureMap_eq_loc_map_η (hPK : P₁ = P₀ ⊓ K) (X : C) :
    fractureMap L₁ L₀ LK hPK X = L₀.loc.map (LK.η.app X) := by
  symm
  apply eq_fractureMap_of_comp L₁ L₀ LK
  apply (L₁.bijective_precomp_η X
    (ObjectProperty.antitone_rightOrthogonal (hPK.trans_le inf_le_left) _
      (L₀.loc_mem (LK.loc.obj X)))).1
  have hnat : LK.η.app X ≫ L₀.η.app (LK.loc.obj X) = L₀.η.app X ≫ L₀.loc.map (LK.η.app X) :=
    L₀.η.naturality (LK.η.app X)
  dsimp
  rw [← Category.assoc, η_comp_transitionMap, ← Category.assoc, η_comp_transitionMap, hnat]
end FractureMap

section AuxIso
variable {P₁ P₀ K : ObjectProperty C} [K.IsTriangulated]
  (L₁ : BousfieldLocalization P₁) (LK : BousfieldLocalization K)
/-- Under `hPK : P₁ = P₀ ⊓ K`, `LK.loc.map (L₁.η.app X)` is an isomorphism. -/
theorem isIso_aux_map_η (hPK : P₁ = P₀ ⊓ K) (X : C) : IsIso (LK.loc.map (L₁.η.app X)) :=
  isIso_loc_map_η_of_le L₁ LK (hPK.trans_le inf_le_right) X
end AuxIso

section FractureTheorem
variable {P₁ P₀ K : ObjectProperty C}
  [P₁.IsTriangulated] [P₀.IsTriangulated] [K.IsTriangulated] [K.IsStableUnderRetracts]
  (L₁ : BousfieldLocalization P₁) (L₀ : BousfieldLocalization P₀) (LK : BousfieldLocalization K)
/-- Under `hPK : P₁ = P₀ ⊓ K` and `horth : P₀.rightOrthogonal ≤ K`, `L₀.coloc.map` sends the
transition morphism `β_X : L₁.loc.obj X ⟶ LK.loc.obj X` to an isomorphism. -/
theorem isIso_coloc_map_transition (hPK : P₁ = P₀ ⊓ K) (horth : P₀.rightOrthogonal ≤ K) (X : C) :
    IsIso (L₀.coloc.map (transitionMap L₁ LK (hPK.trans_le inf_le_right) X)) := by
  let hK : P₁ ≤ K := hPK.trans_le inf_le_right
  let fibK := canonicalMonochromaticFiber L₁ LK hK X
  let F := fibK.fiber
  have hF_orth₁ : P₁.rightOrthogonal F := fibK.rightOrthogonal_fiber
  have hCF_K : K (L₀.coloc.obj F) :=
    K.ext_of_isTriangulatedClosed₁ _ (L₀.distinguished F) fibK.prop_fiber (horth _ (L₀.loc_mem F))
  have hCF_P₁ : P₁ (L₀.coloc.obj F) := hPK.symm ▸ ⟨L₀.coloc_mem F, hCF_K⟩
  have hε0 : L₀.ε.app F = 0 := hF_orth₁ (L₀.ε.app F) hCF_P₁
  have hmono : Mono (L₀.η.app F) := (Triangle.mk _ _ _).mono₂ (L₀.distinguished F) hε0
  have hsplit : IsSplitMono (L₀.η.app F) := isSplitMono_of_mono (L₀.η.app F)
  have hF_orth₀ : P₀.rightOrthogonal F := fun _ g hP₀Y ↦ by
    have hzero : g ≫ L₀.η.app F = 0 := L₀.loc_mem F (g ≫ L₀.η.app F) hP₀Y
    have hret : L₀.η.app F ≫ retraction (L₀.η.app F) = 𝟙 F := IsSplitMono.id (L₀.η.app F)
    rw [← Category.comp_id g, ← hret, ← Category.assoc, hzero, zero_comp]
  exact (Triangle.isZero₁_iff_isIso₂ _ (L₀.coloc.map_distinguished _ fibK.distinguished)).mp
    ((L₀.rightOrthogonal_iff_isZero_coloc F).mp hF_orth₀)

/-- Canonical isomorphism `(monochromaticFunctor L₁ L₀).obj X ≅ L₀.coloc.obj (LK.loc.obj X)`. -/
noncomputable def monochromaticIsoColocAux (hPK : P₁ = P₀ ⊓ K) (horth : P₀.rightOrthogonal ≤ K)
    (X : C) : (monochromaticFunctor L₁ L₀).obj X ≅ L₀.coloc.obj (LK.loc.obj X) :=
  @asIso _ _ _ _ (L₀.coloc.map (transitionMap L₁ LK (hPK.trans_le inf_le_right) X))
    (isIso_coloc_map_transition L₁ L₀ LK hPK horth X)

/-- **Chromatic Mayer–Vietoris fracture triangle**: in a triangulated category `C`, if
`hPK : P₁ = P₀ ⊓ K` and `horth : P₀.rightOrthogonal ≤ K`, then for every `X : C` there exists a
connecting morphism assembling `(α_X, β_X)` and `φ_X - γ_X` into a distinguished triangle
`L₁.loc.obj X ⟶ L₀.loc.obj X ⊞ LK.loc.obj X ⟶ L₀.loc.obj (LK.loc.obj X) ⟶ (L₁.loc.obj X)⟦1⟧`. -/
theorem chromatic_fracture_distinguished [IsTriangulated C]
    (hPK : P₁ = P₀ ⊓ K) (horth : P₀.rightOrthogonal ≤ K) (X : C) :
    ∃ d : L₀.loc.obj (LK.loc.obj X) ⟶ (L₁.loc.obj X)⟦(1 : ℤ)⟧,
      Triangle.mk
        (biprod.lift (transitionMap L₁ L₀ (hPK.trans_le inf_le_left) X)
          (transitionMap L₁ LK (hPK.trans_le inf_le_right) X))
        (biprod.desc (fractureMap L₁ L₀ LK hPK X) (-L₀.η.app (LK.loc.obj X)))
        d ∈ distTriang C := by
  let hP₀ : P₁ ≤ P₀ := hPK.trans_le inf_le_left
  let hK : P₁ ≤ K := hPK.trans_le inf_le_right
  let α := transitionMap L₁ L₀ hP₀ X
  let β := transitionMap L₁ LK hK X
  let γ := L₀.η.app (LK.loc.obj X)
  let φ := fractureMap L₁ L₀ LK hPK X
  let T₁ := (canonicalMonochromaticFiber L₁ L₀ hP₀ X).triangle
  have hT₁ : T₁ ∈ distTriang C := (canonicalMonochromaticFiber L₁ L₀ hP₀ X).distinguished
  let T₂ := Triangle.mk (L₀.ε.app (LK.loc.obj X)) γ (L₀.δ.app (LK.loc.obj X))
  have hT₂ : T₂ ∈ distTriang C := L₀.distinguished (LK.loc.obj X)
  let eM : T₂.obj₁ ≅ T₁.obj₁ := (monochromaticIsoColocAux L₁ L₀ LK hPK horth X).symm
  have hT₂' := distinguished_mk_of_iso₁ hT₂ eM
  have hcomm₁ : L₀.ε.app (L₁.loc.obj X) ≫ β = eM.inv ≫ L₀.ε.app (LK.loc.obj X) :=
    (L₀.ε.naturality β).symm
  have hcomm₂ : α ≫ φ = β ≫ γ := transitionMap_comp_fractureMap L₁ L₀ LK hPK X
  have hzero_AB : ∀ f : L₀.loc.obj X ⟶ LK.loc.obj X, f = 0 :=
    fun f ↦ LK.loc_mem X f (horth _ (L₀.loc_mem X))
  have hloc : P₀.trW.isLocal (L₀.loc.obj (LK.loc.obj X)) := by
    rw [P₀.isLocal_trW]; exact L₀.loc_mem (LK.loc.obj X)
  have hinj : Function.Injective (fun g : L₀.loc.obj X ⟶ L₀.loc.obj (LK.loc.obj X) ↦ α ≫ g) :=
    (hloc α (transitionMap_mem_trW L₁ L₀ hP₀ X)).1
  exact mayer_vietoris_distTriang hT₁ hT₂' hcomm₁ hcomm₂ hzero_AB hinj
end FractureTheorem
end ChromaticFracture
end BousfieldLocalization
end ChromaticTowerFracture

/-! ### 3. Finite Chromatic Towers and Iterated Monochromatic Filtration -/

section FiniteChromaticTowers
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace BousfieldLocalization
section NatTower
variable {P : ℕ → ObjectProperty C} [∀ k, (P k).IsTriangulated]
  (L : ∀ k, BousfieldLocalization (P k))
/-- Transition morphism $\pi_{k, j, X} : L_k X \to L_j X$ for `j ≤ k` along an antitone tower. -/
noncomputable def towerTransition (hP : Antitone P) {j k : ℕ} (hjk : j ≤ k) (X : C) :
    (L k).loc.obj X ⟶ (L j).loc.obj X :=
  transitionMap (L k) (L j) (hP hjk) X

/-- Definitional unfolding of `towerTransition L hP hjk X`. -/
lemma towerTransition_def (hP : Antitone P) {j k : ℕ} (hjk : j ≤ k) (X : C) :
    towerTransition L hP hjk X = transitionMap (L k) (L j) (hP hjk) X := rfl

/-- Identity law $\pi_{k, k, X} = \mathrm{id}_{L_k X}$ along a chromatic tower. -/
@[simp, grind =] theorem towerTransition_self (hP : Antitone P) (k : ℕ) (X : C) :
    towerTransition L hP (le_refl k) X = 𝟙 ((L k).loc.obj X) :=
  (eq_transitionMap_of_η_comp (L k) (L k) (Category.comp_id _)).symm

/-- Cocycle composition law $\pi_{k, j, X} \gg \pi_{j, i, X} = \pi_{k, i, X}$ for `i ≤ j ≤ k`. -/
@[reassoc] theorem towerTransition_comp (hP : Antitone P) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) (X : C) :
    towerTransition L hP hjk X ≫ towerTransition L hP hij X =
      towerTransition L hP (hij.trans hjk) X :=
  eq_transitionMap_of_η_comp (L k) (L i) (by rw [← Category.assoc]; simp [towerTransition])

/-- **Asymmetric Hom-orthogonality of monochromatic layers**: along an antitone tower `P` of
isomorphism-closed triangulated subcategories, for `j < k`, every morphism
`M_{k+1} X ⟶ (M_{j+1} Y)⟦s⟧` vanishes for all `X, Y : C` and `s : ℤ`. -/
theorem towerMonochromatic_orthogonal [∀ k, (P k).IsClosedUnderIsomorphisms]
    (hP : Antitone P) {j k : ℕ} (hjk : j < k) (X Y : C) (s : ℤ)
    (f : (monochromaticFunctor (L (k + 1)) (L k)).obj X ⟶
      ((monochromaticFunctor (L (j + 1)) (L j)).obj Y)⟦s⟧) :
    f = 0 :=
  (P (j + 1)).rightOrthogonal.le_shift s _
    (canonicalMonochromaticFiber (L (j + 1)) (L j) (hP (Nat.le_succ j)) Y).rightOrthogonal_fiber f
    (hP (Nat.succ_le_of_lt hjk) _
      (canonicalMonochromaticFiber (L (k + 1)) (L k) (hP (Nat.le_succ k)) X).prop_fiber)
end NatTower

section FinTower
variable {m : ℕ} {P : Fin (m + 1) → ObjectProperty C} [∀ k, (P k).IsTriangulated]
  (L : ∀ k, BousfieldLocalization (P k))
/-- Transition morphism $\pi_{k, j, X} : L_k X \to L_j X$ for `j ≤ k` in a finite chromatic tower
indexed by `Fin (m + 1)`. -/
noncomputable def finTowerTransition (hP : Antitone P) {j k : Fin (m + 1)} (hjk : j ≤ k) (X : C) :
    (L k).loc.obj X ⟶ (L j).loc.obj X :=
  transitionMap (L k) (L j) (hP hjk) X

/-- Definitional unfolding of `finTowerTransition L hP hjk X`. -/
lemma finTowerTransition_def (hP : Antitone P) {j k : Fin (m + 1)} (hjk : j ≤ k) (X : C) :
    finTowerTransition L hP hjk X = transitionMap (L k) (L j) (hP hjk) X := rfl

/-- Identity law $\pi_{k, k, X} = \mathrm{id}_{L_k X}$ for a finite chromatic tower. -/
@[simp, grind =] theorem finTowerTransition_self (hP : Antitone P) (k : Fin (m + 1)) (X : C) :
    finTowerTransition L hP (le_refl k) X = 𝟙 ((L k).loc.obj X) :=
  (eq_transitionMap_of_η_comp (L k) (L k) (Category.comp_id _)).symm

/-- Cocycle composition law $\pi_{k, j, X} \gg \pi_{j, i, X} = \pi_{k, i, X}$ (`i ≤ j ≤ k`). -/
@[reassoc] theorem finTowerTransition_comp (hP : Antitone P) {i j k : Fin (m + 1)}
    (hij : i ≤ j) (hjk : j ≤ k) (X : C) :
    finTowerTransition L hP hjk X ≫ finTowerTransition L hP hij X =
      finTowerTransition L hP (hij.trans hjk) X :=
  eq_transitionMap_of_η_comp (L k) (L i) (by rw [← Category.assoc]; simp [finTowerTransition])

/-- **Asymmetric Hom-orthogonality for finite chromatic towers**: for `0 ≤ j < k` with `k + 1 ≤ m`,
every morphism `M_{k+1} X ⟶ (M_{j+1} Y)⟦s⟧` vanishes for all `X, Y : C` and `s : ℤ`. -/
theorem finTowerMonochromatic_orthogonal [∀ k, (P k).IsClosedUnderIsomorphisms]
    (hP : Antitone P) {j k : ℕ} (hjk : j < k) (hkm : k + 1 ≤ m) (X Y : C) (s : ℤ)
    (f : (monochromaticFunctor (L ⟨k + 1, Nat.lt_succ_of_le hkm⟩)
        (L ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hkm)⟩)).obj X ⟶
      ((monochromaticFunctor (L ⟨j + 1, Nat.lt_succ_of_le ((Nat.succ_le_of_lt hjk).trans
          (Nat.le_of_succ_le hkm))⟩)
        (L ⟨j, Nat.lt_succ_of_le ((Nat.le_of_lt hjk).trans
          (Nat.le_of_succ_le hkm))⟩)).obj Y)⟦s⟧) :
    f = 0 := by
  let jk1 : Fin (m + 1) := ⟨j + 1, Nat.lt_succ_of_le ((Nat.succ_le_of_lt hjk).trans
    (Nat.le_of_succ_le hkm))⟩
  let j0 : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le ((Nat.le_of_lt hjk).trans (Nat.le_of_succ_le hkm))⟩
  let kk1 : Fin (m + 1) := ⟨k + 1, Nat.lt_succ_of_le hkm⟩
  let k0 : Fin (m + 1) := ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hkm)⟩
  exact (P jk1).rightOrthogonal.le_shift s _
    (canonicalMonochromaticFiber (L jk1) (L j0) (hP (Fin.mk_le_mk.mpr (Nat.le_succ j)))
      Y).rightOrthogonal_fiber f
    (hP (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hjk)) _
      (canonicalMonochromaticFiber (L kk1) (L k0) (hP (Fin.mk_le_mk.mpr (Nat.le_succ k)))
        X).prop_fiber)
end FinTower
end BousfieldLocalization
end FiniteChromaticTowers
end CategoryTheory
