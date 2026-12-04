module

public import PaperLib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Monad.Products
public import Mathlib.CategoryTheory.Monoidal.Discrete
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Comonadic Comparison, Monoidal Projection Formulas, and Postcomposition Conservativity

Develops three general categorical tools built around conjugate mates and adjunctions:

1. **Comonadic comparison across triangles of adjunctions**: covariant functoriality
   of Eilenberg–Moore coalgebras along comonad morphisms, the induced comonad comparison across a
   commutative triangle `F ⋙ L_Y ≅ L_X`, its mate conjugation to a whiskered counit, and the full
   square-of-adjunctions equivalence criterion.
2. **Fausk–Hu–May projection formula and rigid monoidal fully-faithfulness**: canonical left and
   right projection morphisms for `F ⊣ G` with `F` oplax monoidal, invertibility on objects with
   right or left duals via conjugate mates, unit factorizations, and rigid fully-faithfulness from
   invertibility of the unit at `𝟙_ C`.
3. **Postcomposition conservativity and evaluation-adjoint intertwining**: exact characterization
   of `((whiskeringRight J C C').obj F).ReflectsIsomorphisms` for nonempty `J`, and the conjugate
   mate intertwining `F` with left adjoints to evaluation.
4. **Nontrivial positive and negative witnesses**: rigid monoidal structure on discrete groups
   (`Discrete ℤ`), sharpness failure for `Functor.diag (Type 0)`, and positive/negative witnesses
   for the comonadic square criterion on `prodComonad Bool`.

## Main declarations

- `CategoryTheory.Comonad.coalgebraFunctorOfComonadHom`,
  `CategoryTheory.Comonad.coalgebraEquivOfIsoComonads`,
  `CategoryTheory.Comonad.isEquivalence_coalgebraFunctorOfComonadHom`.
- `CategoryTheory.Comonad.comonadComparison`,
  `CategoryTheory.Comonad.comparisonCompCoalgebraFunctorIso`,
  `CategoryTheory.Comonad.comonadComparison_comp`,
  `CategoryTheory.Comonad.comonadComparison_congr`,
  `CategoryTheory.Comonad.comonadComparison_toNatTrans_eq_conjugate_whisker_counit`,
  `CategoryTheory.Comonad.isEquivalence_comparison_of_comonadicLeftAdjoint`,
  `CategoryTheory.Comonad.isEquivalence_iff_isIso_comonadComparison`,
  `CategoryTheory.Comonad.isEquivalence_iff_isIso_comonadComparison_of_comonadic`,
- `CategoryTheory.ExactPairing.map`,
  `CategoryTheory.Adjunction.projectionHom`,
  `CategoryTheory.Adjunction.rightProjectionHom`,
  `CategoryTheory.Adjunction.isIso_projectionHom_of_exactPairing`,
  `CategoryTheory.Adjunction.isIso_projectionHom_of_hasRightDual`,
  `CategoryTheory.Adjunction.isIso_rightProjectionHom_of_hasLeftDual`,
  `CategoryTheory.Adjunction.isIso_projectionHom_of_hasLeftDual`,
  `CategoryTheory.Adjunction.isIso_unit_of_hasLeftDual_of_isIso_unit_tensorUnit`,
  `CategoryTheory.Adjunction.fullyFaithfulOfIsIsoUnitTensorUnitOfProjectionIso`,
  `CategoryTheory.Adjunction.fullyFaithfulOfIsIsoUnitTensorUnitOfLeftRigid`.
- `CategoryTheory.Functor.reflectsIsomorphisms_whiskeringRight`,
  `CategoryTheory.Functor.reflectsIsomorphisms_whiskeringRight_iff`,
  `CategoryTheory.Adjunction.postcompLeftAdjointEvaluationIso`,
  `CategoryTheory.Adjunction.postcompEvaluationLeftAdjointIso`.
- `CategoryTheory.Discrete.leftRigidCategory`,
  `CategoryTheory.Discrete.rightRigidCategory`,
  `CategoryTheory.Types.diagProdAdjunction`,
  `CategoryTheory.Types.not_isIso_projectionHom_diagProd`,
  `CategoryTheory.Types.not_full_diag`,
-/

@[expose] public section

namespace CategoryTheory

open Category CategoryTheory.Functor

/-! ### 1. Coalgebra functoriality along comonad morphisms -/

namespace Comonad

section CoalgebraFunctoriality

variable {C : Type*} [Category* C]

/-- Covariant coalgebra pushforward functor `G₁.Coalgebra ⥤ G₂.Coalgebra` along `h : G₁ ⟶ G₂`. -/
@[simps]
def coalgebraFunctorOfComonadHom {G₁ G₂ : Comonad C} (h : G₁ ⟶ G₂) :
    G₁.Coalgebra ⥤ G₂.Coalgebra where
  obj A :=
    { A := A.A
      a := A.a ≫ h.app A.A
      counit := by simp [A.counit]
      coassoc := by
        rw [assoc, h.app_δ, ← assoc, A.coassoc, assoc, h.toNatTrans.naturality_assoc A.a,
          G₂.map_comp, assoc] }
  map f :=
    { f := f.f
      h := by rw [assoc, ← h.toNatTrans.naturality f.f, f.h_assoc] }

/-- Pushing forward coalgebras commutes strictly with the forgetful functors to `C`. -/
@[simp, grind =]
theorem coalgebraFunctorOfComonadHom_comp_forget {G₁ G₂ : Comonad C} (h : G₁ ⟶ G₂) :
    coalgebraFunctorOfComonadHom h ⋙ G₂.forget = G₁.forget := rfl

/-- Canonical isomorphism `coalgebraFunctorOfComonadHom (𝟙 G) ≅ 𝟭 G.Coalgebra`. -/
def coalgebraFunctorOfComonadHomId (G : Comonad C) :
    coalgebraFunctorOfComonadHom (𝟙 G) ≅ 𝟭 G.Coalgebra :=
  NatIso.ofComponents
    (fun _ ↦ Coalgebra.isoMk (Iso.refl _) (by simp [coalgebraFunctorOfComonadHom]))
    (fun _ ↦ by ext; simp [coalgebraFunctorOfComonadHom, Coalgebra.isoMk])

/-- Canonical isomorphism for composition of comonad morphisms on coalgebra categories. -/
def coalgebraFunctorOfComonadHomComp {G₁ G₂ G₃ : Comonad C} (f : G₁ ⟶ G₂) (g : G₂ ⟶ G₃) :
    coalgebraFunctorOfComonadHom (f ≫ g) ≅
      coalgebraFunctorOfComonadHom f ⋙ coalgebraFunctorOfComonadHom g :=
  NatIso.ofComponents
    (fun _ ↦ Coalgebra.isoMk (Iso.refl _) (by simp [coalgebraFunctorOfComonadHom]))
    (fun _ ↦ by ext; simp [coalgebraFunctorOfComonadHom, Coalgebra.isoMk])

/-- An isomorphism of comonads `e : G₁ ≅ G₂` induces an equivalence
`G₁.Coalgebra ≌ G₂.Coalgebra`. -/
@[simps functor inverse]
def coalgebraEquivOfIsoComonads {G₁ G₂ : Comonad C} (e : G₁ ≅ G₂) :
    G₁.Coalgebra ≌ G₂.Coalgebra where
  functor := coalgebraFunctorOfComonadHom e.hom
  inverse := coalgebraFunctorOfComonadHom e.inv
  unitIso := NatIso.ofComponents
    (fun A ↦ Coalgebra.isoMk (Iso.refl A.A) (by
      have h := congrArg (fun k : G₁ ⟶ G₁ ↦ k.app A.A) e.hom_inv_id
      simp only [ComonadHom.comp_toNatTrans, NatTrans.comp_app, ComonadHom.id_toNatTrans,
        NatTrans.id_app] at h
      simp [coalgebraFunctorOfComonadHom, assoc, h]))
    (fun _ ↦ by ext; simp [coalgebraFunctorOfComonadHom, Coalgebra.isoMk])
  counitIso := NatIso.ofComponents
    (fun A ↦ Coalgebra.isoMk (Iso.refl A.A) (by
      have h := congrArg (fun k : G₂ ⟶ G₂ ↦ k.app A.A) e.inv_hom_id
      simp only [ComonadHom.comp_toNatTrans, NatTrans.comp_app, ComonadHom.id_toNatTrans,
        NatTrans.id_app] at h
      simp [coalgebraFunctorOfComonadHom, assoc, h]))
    (fun _ ↦ by ext; simp [coalgebraFunctorOfComonadHom, Coalgebra.isoMk])
  functor_unitIso_comp _ := by ext; simp [coalgebraFunctorOfComonadHom, Coalgebra.isoMk]

/-- If `h : G₁ ⟶ G₂` is an isomorphism of comonads, `coalgebraFunctorOfComonadHom h` is an
equivalence. -/
instance isEquivalence_coalgebraFunctorOfComonadHom {G₁ G₂ : Comonad C} (h : G₁ ⟶ G₂)
    [IsIso h] : (coalgebraFunctorOfComonadHom h).IsEquivalence :=
  (coalgebraEquivOfIsoComonads (asIso h)).isEquivalence_functor

end CoalgebraFunctoriality

/-! ### 2. Comonadic comparison across triangles of adjunctions -/

section ComonadComparison

variable {X Y Z C : Type*} [Category* X] [Category* Y] [Category* Z] [Category* C]

/-- Given adjunctions `adjLX : L_X ⊣ R_X`, `adjLY : L_Y ⊣ R_Y`, a functor `F : X ⥤ Y`, and a
commutation isomorphism `eBot : F ⋙ L_Y ≅ L_X`, the induced comonad morphism
`adjLX.toComonad ⟶ adjLY.toComonad`. -/
def comonadComparison {L_X : X ⥤ C} {R_X : C ⥤ X} {L_Y : Y ⥤ C} {R_Y : C ⥤ Y} {F : X ⥤ Y}
    (adjLX : L_X ⊣ R_X) (adjLY : L_Y ⊣ R_Y) (eBot : F ⋙ L_Y ≅ L_X) :
    adjLX.toComonad ⟶ adjLY.toComonad where
  toNatTrans :=
    { app := fun c ↦
        eBot.inv.app (R_X.obj c) ≫
          L_Y.map (adjLY.unit.app (F.obj (R_X.obj c))) ≫
          L_Y.map (R_Y.map (eBot.hom.app (R_X.obj c) ≫ adjLX.counit.app c))
      naturality := fun c₁ c₂ f ↦ by
        let x₁ := R_X.obj c₁; let x₂ := R_X.obj c₂
        change L_X.map (R_X.map f) ≫ eBot.inv.app x₂ ≫ L_Y.map (adjLY.unit.app (F.obj x₂)) ≫
            L_Y.map (R_Y.map (eBot.hom.app x₂ ≫ adjLX.counit.app c₂)) =
          (eBot.inv.app x₁ ≫ L_Y.map (adjLY.unit.app (F.obj x₁)) ≫
            L_Y.map (R_Y.map (eBot.hom.app x₁ ≫ adjLX.counit.app c₁))) ≫ L_Y.map (R_Y.map f)
        have h1 : L_X.map (R_X.map f) ≫ eBot.inv.app x₂ =
            eBot.inv.app x₁ ≫ L_Y.map (F.map (R_X.map f)) := eBot.inv.naturality (R_X.map f)
        have h2 : F.map (R_X.map f) ≫ adjLY.unit.app (F.obj x₂) =
            adjLY.unit.app (F.obj x₁) ≫ R_Y.map (L_Y.map (F.map (R_X.map f))) :=
          adjLY.unit.naturality (F.map (R_X.map f))
        have h3 : L_Y.map (F.map (R_X.map f)) ≫ eBot.hom.app x₂ =
            eBot.hom.app x₁ ≫ L_X.map (R_X.map f) := eBot.hom.naturality (R_X.map f)
        have h4 : L_X.map (R_X.map f) ≫ adjLX.counit.app c₂ = adjLX.counit.app c₁ ≫ f :=
          adjLX.counit.naturality f
        rw [← assoc, h1, assoc, assoc]
        congr 1
        rw [← L_Y.map_comp, ← L_Y.map_comp, ← L_Y.map_comp, ← L_Y.map_comp]
        congr 1
        rw [← assoc, h2, assoc, assoc, ← R_Y.map_comp, ← R_Y.map_comp, ← assoc, h3, assoc, h4,
          assoc] }
  app_ε c := by
    let x := R_X.obj c
    change (eBot.inv.app x ≫ L_Y.map (adjLY.unit.app (F.obj x)) ≫
      L_Y.map (R_Y.map (eBot.hom.app x ≫ adjLX.counit.app c))) ≫ adjLY.counit.app c =
      adjLX.counit.app c
    have hc : L_Y.map (R_Y.map (eBot.hom.app x ≫ adjLX.counit.app c)) ≫ adjLY.counit.app c =
        adjLY.counit.app (L_Y.obj (F.obj x)) ≫ eBot.hom.app x ≫ adjLX.counit.app c :=
      adjLY.counit.naturality _
    rw [assoc, assoc, hc]
    slice_lhs 2 3 => rw [adjLY.left_triangle_components]
    simp
  app_δ c := by
    let x := R_X.obj c; let x' := R_X.obj (L_X.obj x); let u := adjLX.unit.app x
    change (eBot.inv.app x ≫ L_Y.map (adjLY.unit.app (F.obj x)) ≫
        L_Y.map (R_Y.map (eBot.hom.app x ≫ adjLX.counit.app c))) ≫
        L_Y.map (adjLY.unit.app (R_Y.obj c)) =
      L_X.map u ≫ (eBot.inv.app x' ≫ L_Y.map (adjLY.unit.app (F.obj x')) ≫
        L_Y.map (R_Y.map (eBot.hom.app x' ≫ adjLX.counit.app (L_X.obj x)))) ≫
        L_Y.map (R_Y.map (eBot.inv.app x ≫ L_Y.map (adjLY.unit.app (F.obj x)) ≫
          L_Y.map (R_Y.map (eBot.hom.app x ≫ adjLX.counit.app c))))
    have h1 : L_X.map u ≫ eBot.inv.app x' = eBot.inv.app x ≫ L_Y.map (F.map u) :=
      eBot.inv.naturality u
    have h2 : F.map u ≫ adjLY.unit.app (F.obj x') =
        adjLY.unit.app (F.obj x) ≫ R_Y.map (L_Y.map (F.map u)) := adjLY.unit.naturality (F.map u)
    have h3 : L_Y.map (F.map u) ≫ eBot.hom.app x' = eBot.hom.app x ≫ L_X.map u :=
      eBot.hom.naturality u
    simp only [assoc]
    rw [← assoc (L_X.map u), h1, assoc]
    congr 1
    rw [← L_Y.map_comp, ← L_Y.map_comp, ← L_Y.map_comp, ← L_Y.map_comp, ← L_Y.map_comp]
    congr 1
    rw [← assoc (F.map u), h2, assoc, ← R_Y.map_comp, ← R_Y.map_comp]
    have hmid : L_Y.map (F.map u) ≫
        (eBot.hom.app x' ≫ adjLX.counit.app (L_X.obj x)) ≫
        eBot.inv.app x ≫ L_Y.map (adjLY.unit.app (F.obj x)) ≫
        L_Y.map (R_Y.map (eBot.hom.app x ≫ adjLX.counit.app c)) =
      L_Y.map (adjLY.unit.app (F.obj x)) ≫
        L_Y.map (R_Y.map (eBot.hom.app x ≫ adjLX.counit.app c)) := by
      simp only [assoc]
      rw [← assoc (L_Y.map (F.map u)), h3, assoc]
      slice_lhs 2 3 => rw [adjLX.left_triangle_components]
      simp
    rw [hmid]
    simp [assoc, Functor.map_comp]

/-- Component formula for `comonadComparison`. -/
@[simp, grind =]
lemma comonadComparison_app {L_X : X ⥤ C} {R_X : C ⥤ X} {L_Y : Y ⥤ C} {R_Y : C ⥤ Y} {F : X ⥤ Y}
    (adjLX : L_X ⊣ R_X) (adjLY : L_Y ⊣ R_Y) (eBot : F ⋙ L_Y ≅ L_X) (c : C) :
    (comonadComparison adjLX adjLY eBot).app c =
      eBot.inv.app (R_X.obj c) ≫ L_Y.map (adjLY.unit.app (F.obj (R_X.obj c))) ≫
        L_Y.map (R_Y.map (eBot.hom.app (R_X.obj c) ≫ adjLX.counit.app c)) := rfl

/-- Underlying natural-transformation component formula for `comonadComparison`. -/
@[simp, grind =]
lemma comonadComparison_toNatTrans_app {L_X : X ⥤ C} {R_X : C ⥤ X} {L_Y : Y ⥤ C} {R_Y : C ⥤ Y}
    {F : X ⥤ Y} (adjLX : L_X ⊣ R_X) (adjLY : L_Y ⊣ R_Y) (eBot : F ⋙ L_Y ≅ L_X) (c : C) :
    (comonadComparison adjLX adjLY eBot).toNatTrans.app c =
      eBot.inv.app (R_X.obj c) ≫ L_Y.map (adjLY.unit.app (F.obj (R_X.obj c))) ≫
        L_Y.map (R_Y.map (eBot.hom.app (R_X.obj c) ≫ adjLX.counit.app c)) := rfl

/-- Underlying natural transformation `R_X ⋙ L_X ⟶ R_Y ⋙ L_Y` of `comonadComparison`. -/
def comonadComparisonNatTrans {L_X : X ⥤ C} {R_X : C ⥤ X} {L_Y : Y ⥤ C} {R_Y : C ⥤ Y} {F : X ⥤ Y}
    (adjLX : L_X ⊣ R_X) (adjLY : L_Y ⊣ R_Y) (eBot : F ⋙ L_Y ≅ L_X) :
    R_X ⋙ L_X ⟶ R_Y ⋙ L_Y :=
  (comonadComparison adjLX adjLY eBot).toNatTrans

/-- Component formula for `comonadComparisonNatTrans`. -/
@[simp, grind =]
lemma comonadComparisonNatTrans_app {L_X : X ⥤ C} {R_X : C ⥤ X} {L_Y : Y ⥤ C} {R_Y : C ⥤ Y}
    {F : X ⥤ Y} (adjLX : L_X ⊣ R_X) (adjLY : L_Y ⊣ R_Y) (eBot : F ⋙ L_Y ≅ L_X) (c : C) :
    (comonadComparisonNatTrans adjLX adjLY eBot).app c =
      eBot.inv.app (R_X.obj c) ≫ L_Y.map (adjLY.unit.app (F.obj (R_X.obj c))) ≫
        L_Y.map (R_Y.map (eBot.hom.app (R_X.obj c) ≫ adjLX.counit.app c)) := rfl

/-- `comonadComparison` is an isomorphism in `Comonad C` iff its underlying natural transformation
`comonadComparisonNatTrans` is a natural isomorphism. -/
theorem isIso_comonadComparison_iff_isIso_toNatTrans
    {L_X : X ⥤ C} {R_X : C ⥤ X} {L_Y : Y ⥤ C} {R_Y : C ⥤ Y} {F : X ⥤ Y}
    (adjLX : L_X ⊣ R_X) (adjLY : L_Y ⊣ R_Y) (eBot : F ⋙ L_Y ≅ L_X) :
    IsIso (comonadComparison adjLX adjLY eBot) ↔
      IsIso (comonadComparisonNatTrans adjLX adjLY eBot) :=
  ⟨fun _ ↦ (comonadToFunctor C).map_isIso (comonadComparison adjLX adjLY eBot), fun h ↦ by
    have : IsIso ((comonadToFunctor C).map (comonadComparison adjLX adjLY eBot)) := h
    exact isIso_of_reflects_iso (comonadComparison adjLX adjLY eBot) (comonadToFunctor C)⟩

private lemma map_unit_comp_comonadComparison_app
    {L_X : X ⥤ C} {R_X : C ⥤ X} {L_Y : Y ⥤ C} {R_Y : C ⥤ Y} {F : X ⥤ Y}
    (adjLX : L_X ⊣ R_X) (adjLY : L_Y ⊣ R_Y) (eBot : F ⋙ L_Y ≅ L_X) (x : X) :
    L_X.map (adjLX.unit.app x) ≫ (comonadComparison adjLX adjLY eBot).app (L_X.obj x) ≫
      L_Y.map (R_Y.map (eBot.inv.app x)) =
      eBot.inv.app x ≫ L_Y.map (adjLY.unit.app (F.obj x)) := by
  let x' := R_X.obj (L_X.obj x); let u := adjLX.unit.app x
  change L_X.map u ≫ (eBot.inv.app x' ≫ L_Y.map (adjLY.unit.app (F.obj x')) ≫
      L_Y.map (R_Y.map (eBot.hom.app x' ≫ adjLX.counit.app (L_X.obj x)))) ≫
      L_Y.map (R_Y.map (eBot.inv.app x)) = eBot.inv.app x ≫ L_Y.map (adjLY.unit.app (F.obj x))
  have h1 : L_X.map u ≫ eBot.inv.app x' = eBot.inv.app x ≫ L_Y.map (F.map u) :=
    eBot.inv.naturality u
  have h2 : F.map u ≫ adjLY.unit.app (F.obj x') =
      adjLY.unit.app (F.obj x) ≫ R_Y.map (L_Y.map (F.map u)) := adjLY.unit.naturality (F.map u)
  have h3 : L_Y.map (F.map u) ≫ eBot.hom.app x' = eBot.hom.app x ≫ L_X.map u :=
    eBot.hom.naturality u
  simp only [assoc]
  rw [← assoc (L_X.map u), h1, assoc]; congr 1
  rw [← L_Y.map_comp, ← L_Y.map_comp, ← L_Y.map_comp]; congr 1
  rw [← assoc (F.map u), h2, assoc, ← R_Y.map_comp, ← R_Y.map_comp]
  have hmid : L_Y.map (F.map u) ≫ (eBot.hom.app x' ≫ adjLX.counit.app (L_X.obj x)) ≫
      eBot.inv.app x = 𝟙 (L_Y.obj (F.obj x)) := by
    rw [← assoc, ← assoc, h3, assoc]
    slice_lhs 2 3 => rw [adjLX.left_triangle_components]
    simp
  rw [hmid, R_Y.map_id]; exact comp_id _

/-- The coalgebra functor induced by `comonadComparison adjLX adjLY eBot` intertwines
`Comonad.comparison adjLX` and `Comonad.comparison adjLY` with `F`. -/
def comparisonCompCoalgebraFunctorIso
    {L_X : X ⥤ C} {R_X : C ⥤ X} {L_Y : Y ⥤ C} {R_Y : C ⥤ Y} {F : X ⥤ Y}
    (adjLX : L_X ⊣ R_X) (adjLY : L_Y ⊣ R_Y) (eBot : F ⋙ L_Y ≅ L_X) :
    Comonad.comparison adjLX ⋙ coalgebraFunctorOfComonadHom (comonadComparison adjLX adjLY eBot) ≅
      F ⋙ Comonad.comparison adjLY :=
  NatIso.ofComponents
    (fun x ↦ Coalgebra.isoMk (eBot.symm.app x)
      (by exact (assoc _ _ _).trans (map_unit_comp_comonadComparison_app adjLX adjLY eBot x)))
    (fun f ↦ by ext; exact eBot.inv.naturality f)

/-- Underlying morphism of the forward component of `comparisonCompCoalgebraFunctorIso`. -/
@[simp, grind =]
lemma comparisonCompCoalgebraFunctorIso_hom_app_f
    {L_X : X ⥤ C} {R_X : C ⥤ X} {L_Y : Y ⥤ C} {R_Y : C ⥤ Y} {F : X ⥤ Y}
    (adjLX : L_X ⊣ R_X) (adjLY : L_Y ⊣ R_Y) (eBot : F ⋙ L_Y ≅ L_X) (x : X) :
    ((comparisonCompCoalgebraFunctorIso adjLX adjLY eBot).hom.app x).f = eBot.inv.app x := rfl

/-- Underlying morphism of the inverse component of `comparisonCompCoalgebraFunctorIso`. -/
@[simp, grind =]
lemma comparisonCompCoalgebraFunctorIso_inv_app_f
    {L_X : X ⥤ C} {R_X : C ⥤ X} {L_Y : Y ⥤ C} {R_Y : C ⥤ Y} {F : X ⥤ Y}
    (adjLX : L_X ⊣ R_X) (adjLY : L_Y ⊣ R_Y) (eBot : F ⋙ L_Y ≅ L_X) (x : X) :
    ((comparisonCompCoalgebraFunctorIso adjLX adjLY eBot).inv.app x).f = eBot.hom.app x := rfl

/-- Identity law for `comonadComparison`. -/
@[simp, grind =]
theorem comonadComparison_id {L_X : X ⥤ C} {R_X : C ⥤ X} (adjLX : L_X ⊣ R_X) :
    comonadComparison adjLX adjLX (Functor.leftUnitor L_X) = 𝟙 adjLX.toComonad := by
  ext c; let x := R_X.obj c
  change 𝟙 (L_X.obj x) ≫ L_X.map (adjLX.unit.app x) ≫
      L_X.map (R_X.map (𝟙 (L_X.obj x) ≫ adjLX.counit.app c)) = 𝟙 (L_X.obj x)
  rw [id_comp, id_comp, ← L_X.map_comp, adjLX.right_triangle_components, L_X.map_id]

/-- Strict composition law for `comonadComparison` across two composable triangles. -/
theorem comonadComparison_comp
    {L_X : X ⥤ C} {R_X : C ⥤ X} {L_Y : Y ⥤ C} {R_Y : C ⥤ Y} {L_Z : Z ⥤ C} {R_Z : C ⥤ Z}
    {F₁ : X ⥤ Y} {F₂ : Y ⥤ Z} (adjLX : L_X ⊣ R_X) (adjLY : L_Y ⊣ R_Y) (adjLZ : L_Z ⊣ R_Z)
    (e₁ : F₁ ⋙ L_Y ≅ L_X) (e₂ : F₂ ⋙ L_Z ≅ L_Y) :
    comonadComparison adjLX adjLY e₁ ≫ comonadComparison adjLY adjLZ e₂ =
      comonadComparison adjLX adjLZ
        (Functor.associator F₁ F₂ L_Z ≪≫ isoWhiskerLeft F₁ e₂ ≪≫ e₁) := by
  ext c
  let x := R_X.obj c; let y := F₁.obj x; let φ := comonadComparisonNatTrans adjLY adjLZ e₂
  change (e₁.inv.app x ≫ L_Y.map (adjLY.unit.app y) ≫
        L_Y.map (R_Y.map (e₁.hom.app x ≫ adjLX.counit.app c))) ≫ φ.app c =
    ((e₁.inv.app x ≫ e₂.inv.app y) ≫ 𝟙 _) ≫ L_Z.map (adjLZ.unit.app (F₂.obj y)) ≫
      L_Z.map (R_Z.map ((𝟙 _ ≫ e₂.hom.app y ≫ e₁.hom.app x) ≫ adjLX.counit.app c))
  simp only [id_comp, assoc]
  have hnat : L_Y.map (R_Y.map (e₁.hom.app x ≫ adjLX.counit.app c)) ≫ φ.app c =
      φ.app (L_Y.obj y) ≫ L_Z.map (R_Z.map (e₁.hom.app x ≫ adjLX.counit.app c)) :=
    φ.naturality _
  rw [hnat]
  have hinter' : L_Y.map (adjLY.unit.app y) ≫ φ.app (L_Y.obj y) =
      e₂.inv.app y ≫ L_Z.map (adjLZ.unit.app (F₂.obj y)) ≫ L_Z.map (R_Z.map (e₂.hom.app y)) := by
    rw [← cancel_mono (L_Z.map (R_Z.map (e₂.inv.app y))), assoc, assoc, assoc, ← L_Z.map_comp,
      ← R_Z.map_comp, show e₂.hom.app y ≫ e₂.inv.app y = 𝟙 (L_Z.obj (F₂.obj y)) from
        Iso.hom_inv_id_app e₂ y,
      R_Z.map_id, show L_Z.map (𝟙 (R_Z.obj (L_Z.obj (F₂.obj y)))) = 𝟙 _ from L_Z.map_id _]
    exact (map_unit_comp_comonadComparison_app adjLY adjLZ e₂ y).trans
      (congrArg (e₂.inv.app y ≫ ·) (comp_id _).symm)
  slice_lhs 2 3 => rw [hinter']
  simp only [assoc, ← L_Z.map_comp, ← R_Z.map_comp]

/-- Congruence of `comonadComparison` under a natural isomorphism `α : F₁ ≅ F₂`. -/
theorem comonadComparison_congr
    {L_X : X ⥤ C} {R_X : C ⥤ X} {L_Y : Y ⥤ C} {R_Y : C ⥤ Y} {F₁ F₂ : X ⥤ Y}
    (adjLX : L_X ⊣ R_X) (adjLY : L_Y ⊣ R_Y) (α : F₁ ≅ F₂)
    (e₁ : F₁ ⋙ L_Y ≅ L_X) (e₂ : F₂ ⋙ L_Y ≅ L_X)
    (h : isoWhiskerRight α L_Y ≪≫ e₂ = e₁) :
    comonadComparison adjLX adjLY e₁ = comonadComparison adjLX adjLY e₂ := by
  subst h; ext c; let x := R_X.obj c
  dsimp only [comonadComparison_toNatTrans_app, Iso.trans_hom, Iso.trans_inv,
    isoWhiskerRight_hom, isoWhiskerRight_inv, NatTrans.comp_app, whiskerRight_app]
  rw [assoc, ← L_Y.map_comp, ← L_Y.map_comp]
  have hnat : α.inv.app x ≫ adjLY.unit.app (F₁.obj x) =
      adjLY.unit.app (F₂.obj x) ≫ R_Y.map (L_Y.map (α.inv.app x)) :=
    adjLY.unit.naturality (α.inv.app x)
  rw [← assoc, hnat, assoc, ← R_Y.map_comp, ← assoc, ← assoc, ← L_Y.map_comp, Iso.inv_hom_id_app,
    L_Y.map_id, id_comp, L_Y.map_comp]

/-- For a composite adjunction `adjA.comp adjL`, the comonad comparison to `adjL` along
`Iso.refl (A ⋙ L)` has components `L.map (adjA.counit.app (R.obj c))`. -/
@[grind =]
theorem comonadComparison_refl_comp_app
    {X' : Type*} [Category* X'] {A : X' ⥤ X} {B : X ⥤ X'} {L : X ⥤ C} {R : C ⥤ X}
    (adjA : A ⊣ B) (adjL : L ⊣ R) (c : C) :
    (comonadComparison (adjA.comp adjL) adjL (Iso.refl (A ⋙ L))).app c =
      L.map (adjA.counit.app (R.obj c)) := by
  rw [comonadComparison_app, Adjunction.comp_counit_app]
  dsimp only [Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, comp_obj]
  have hnat : adjA.counit.app (R.obj c) ≫ adjL.unit.app (R.obj c) =
      adjL.unit.app (A.obj (B.obj (R.obj c))) ≫ R.map (L.map (adjA.counit.app (R.obj c))) :=
    adjL.unit.naturality (adjA.counit.app (R.obj c))
  rw [id_comp, id_comp, ← L.map_comp, R.map_comp, ← assoc, ← hnat, assoc,
    adjL.right_triangle_components]
  exact congrArg L.map (comp_id _)

/-- When `B` is fully faithful in `adjA : A ⊣ B`, the comonad comparison from
`(adjA.comp adjL).toComonad` to `adjL.toComonad` is an isomorphism. -/
instance isIso_comonadComparison_refl_comp
    {X' : Type*} [Category* X'] {A : X' ⥤ X} {B : X ⥤ X'} {L : X ⥤ C} {R : C ⥤ X}
    (adjA : A ⊣ B) (adjL : L ⊣ R) [B.Full] [B.Faithful] :
    IsIso (comonadComparison (adjA.comp adjL) adjL (Iso.refl (A ⋙ L))) := by
  rw [isIso_comonadComparison_iff_isIso_toNatTrans]
  have : ∀ c, IsIso ((comonadComparisonNatTrans (adjA.comp adjL) adjL
      (Iso.refl (A ⋙ L))).app c) := fun c ↦ by
    change IsIso ((comonadComparison (adjA.comp adjL) adjL (Iso.refl (A ⋙ L))).app c)
    rw [comonadComparison_refl_comp_app]
    have : IsIso adjA.counit := Adjunction.counit_isIso_of_R_fully_faithful adjA
    exact L.map_isIso (adjA.counit.app (R.obj c))
  exact NatIso.isIso_of_isIso_app _

section TriangleMateConjugation

variable {L_X : X ⥤ C} {R_X : C ⥤ X} {L_Y : Y ⥤ C} {R_Y : C ⥤ Y} {F : X ⥤ Y} {G : Y ⥤ X}

/-- Right-adjoint mate isomorphism `R_X ≅ R_Y ⋙ G` induced by `eBot : F ⋙ L_Y ≅ L_X`. -/
def triangleMateIso (adjLX : L_X ⊣ R_X) (adjLY : L_Y ⊣ R_Y) (adjF : F ⊣ G)
    (eBot : F ⋙ L_Y ≅ L_X) : R_X ≅ R_Y ⋙ G :=
  conjugateIsoEquiv adjLX (adjF.comp adjLY) eBot

/-- Definitional unfolding of `triangleMateIso`. -/
lemma triangleMateIso_def (adjLX : L_X ⊣ R_X) (adjLY : L_Y ⊣ R_Y) (adjF : F ⊣ G)
    (eBot : F ⋙ L_Y ≅ L_X) :
    triangleMateIso adjLX adjLY adjF eBot = conjugateIsoEquiv adjLX (adjF.comp adjLY) eBot := rfl

/-- Domain conjugating isomorphism `R_X ⋙ L_X ≅ R_Y ⋙ (G ⋙ F) ⋙ L_Y`. -/
def comonadComparisonDomainIso (adjLX : L_X ⊣ R_X) (adjLY : L_Y ⊣ R_Y) (adjF : F ⊣ G)
    (eBot : F ⋙ L_Y ≅ L_X) : R_X ⋙ L_X ≅ R_Y ⋙ (G ⋙ F) ⋙ L_Y :=
  isoWhiskerRight (triangleMateIso adjLX adjLY adjF eBot) L_X ≪≫
    isoWhiskerLeft (R_Y ⋙ G) eBot.symm ≪≫ Functor.associator R_Y G (F ⋙ L_Y) ≪≫
    isoWhiskerLeft R_Y (Functor.associator G F L_Y).symm

/-- Codomain conjugating isomorphism `R_Y ⋙ 𝟭 Y ⋙ L_Y ≅ R_Y ⋙ L_Y`. -/
def comonadComparisonCodomainIso (R_Y : C ⥤ Y) (L_Y : Y ⥤ C) :
    R_Y ⋙ 𝟭 Y ⋙ L_Y ≅ R_Y ⋙ L_Y :=
  isoWhiskerLeft R_Y (Functor.leftUnitor L_Y)

/-- Explicit 2-categorical mate conjugation of `comonadComparison adjLX adjLY eBot` to
`Functor.whiskerLeft R_Y (Functor.whiskerRight adjF.counit L_Y)`. -/
theorem comonadComparison_toNatTrans_eq_conjugate_whisker_counit
    (adjLX : L_X ⊣ R_X) (adjLY : L_Y ⊣ R_Y) (adjF : F ⊣ G) (eBot : F ⋙ L_Y ≅ L_X) :
    comonadComparisonNatTrans adjLX adjLY eBot =
      (comonadComparisonDomainIso adjLX adjLY adjF eBot).hom ≫
        Functor.whiskerLeft R_Y (Functor.whiskerRight adjF.counit L_Y) ≫
        (comonadComparisonCodomainIso R_Y L_Y).hom := by
  ext c; let x := R_X.obj c; let m := (triangleMateIso adjLX adjLY adjF eBot).hom.app c
  change eBot.inv.app x ≫ L_Y.map (adjLY.unit.app (F.obj x)) ≫
      L_Y.map (R_Y.map (eBot.hom.app x ≫ adjLX.counit.app c)) =
    (L_X.map m ≫ eBot.inv.app (G.obj (R_Y.obj c)) ≫ 𝟙 _ ≫ 𝟙 _) ≫
      L_Y.map (adjF.counit.app (R_Y.obj c)) ≫ 𝟙 _
  simp only [comp_id, assoc]
  have hnat : L_X.map m ≫ eBot.inv.app (G.obj (R_Y.obj c)) = eBot.inv.app x ≫ L_Y.map (F.map m) :=
    eBot.inv.naturality m
  rw [← assoc (L_X.map m), hnat, assoc, ← L_Y.map_comp, ← L_Y.map_comp]; congr 2; dsimp only [m]
  rw [triangleMateIso_def, conjugateIsoEquiv_apply_hom, conjugateEquiv_apply_app,
    Adjunction.comp_unit_app]
  dsimp only [comp_obj, Functor.comp_map, id_obj]
  have hc₁ : F.map (G.map (R_Y.map (eBot.hom.app x ≫ adjLX.counit.app c))) ≫
      adjF.counit.app (R_Y.obj c) =
      adjF.counit.app (R_Y.obj (L_Y.obj (F.obj x))) ≫
        R_Y.map (eBot.hom.app x ≫ adjLX.counit.app c) := adjF.counit.naturality _
  have hc₂ : F.map (G.map (adjLY.unit.app (F.obj x))) ≫
      adjF.counit.app (R_Y.obj (L_Y.obj (F.obj x))) =
      adjF.counit.app (F.obj x) ≫ adjLY.unit.app (F.obj x) := adjF.counit.naturality _
  rw [← G.map_comp, ← R_Y.map_comp, F.map_comp, F.map_comp, assoc, assoc, hc₁,
    ← assoc (F.map (G.map _)), hc₂, ← assoc, ← assoc, adjF.left_triangle_components, id_comp]

/-- Across a triangle of adjunctions, `comonadComparison adjLX adjLY eBot` is an isomorphism iff
`Functor.whiskerLeft R_Y (Functor.whiskerRight adjF.counit L_Y)` is an isomorphism. -/
theorem isIso_comonadComparison_iff_isIso_whisker_counit
    (adjLX : L_X ⊣ R_X) (adjLY : L_Y ⊣ R_Y) (adjF : F ⊣ G) (eBot : F ⋙ L_Y ≅ L_X) :
    IsIso (comonadComparison adjLX adjLY eBot) ↔
      IsIso (Functor.whiskerLeft R_Y (Functor.whiskerRight adjF.counit L_Y)) := by
  rw [isIso_comonadComparison_iff_isIso_toNatTrans,
    comonadComparison_toNatTrans_eq_conjugate_whisker_counit adjLX adjLY adjF eBot]
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  have : IsIso (Functor.whiskerLeft R_Y (Functor.whiskerRight adjF.counit L_Y) ≫
      (comonadComparisonCodomainIso R_Y L_Y).hom) :=
    IsIso.of_isIso_comp_left (comonadComparisonDomainIso adjLX adjLY adjF eBot).hom _
  exact IsIso.of_isIso_comp_right _ (comonadComparisonCodomainIso R_Y L_Y).hom

end TriangleMateConjugation

/-- If `F : X ⥤ Y` is an equivalence, `comonadComparison adjLX adjLY eBot` is an isomorphism. -/
theorem isIso_comonadComparison_of_isEquivalence
    {L_X : X ⥤ C} {R_X : C ⥤ X} {L_Y : Y ⥤ C} {R_Y : C ⥤ Y} {F : X ⥤ Y}
    (adjLX : L_X ⊣ R_X) (adjLY : L_Y ⊣ R_Y) (eBot : F ⋙ L_Y ≅ L_X) [F.IsEquivalence] :
    IsIso (comonadComparison adjLX adjLY eBot) := by
  rw [isIso_comonadComparison_iff_isIso_whisker_counit
    adjLX adjLY F.asEquivalence.toAdjunction eBot]
  have := Adjunction.counit_isIso_of_R_fully_faithful F.asEquivalence.toAdjunction
  infer_instance

/-- If `L : X ⥤ C` is a comonadic left adjoint, `Comonad.comparison adj` is an equivalence for
every adjunction `adj : L ⊣ R`. -/
theorem isEquivalence_comparison_of_comonadicLeftAdjoint
    {L : X ⥤ C} {R : C ⥤ X} (adj : L ⊣ R) [ComonadicLeftAdjoint L] :
    (Comonad.comparison adj).IsEquivalence := by
  have :=
    isIso_comonadComparison_of_isEquivalence adj (comonadicAdjunction L) (Functor.leftUnitor L)
  have e := comparisonCompCoalgebraFunctorIso adj (comonadicAdjunction L) (Functor.leftUnitor L) ≪≫
    Functor.leftUnitor _
  have := Functor.isEquivalence_of_iso e.symm
  exact Functor.isEquivalence_of_comp_right (Comonad.comparison adj)
    (coalgebraFunctorOfComonadHom
      (comonadComparison adj (comonadicAdjunction L) (Functor.leftUnitor L)))

/-- Triangle comonadic equivalence criterion: when `Comonad.comparison adjLX` and
`Comonad.comparison adjLY` are equivalences, `F.IsEquivalence` holds iff
`comonadComparison adjLX adjLY eBot` is an isomorphism. -/
theorem isEquivalence_iff_isIso_comonadComparison
    {L_X : X ⥤ C} {R_X : C ⥤ X} {L_Y : Y ⥤ C} {R_Y : C ⥤ Y} {F : X ⥤ Y}
    (adjLX : L_X ⊣ R_X) (adjLY : L_Y ⊣ R_Y) (eBot : F ⋙ L_Y ≅ L_X)
    [(Comonad.comparison adjLX).IsEquivalence] [(Comonad.comparison adjLY).IsEquivalence] :
    F.IsEquivalence ↔ IsIso (comonadComparison adjLX adjLY eBot) := by
  refine ⟨fun _ ↦ isIso_comonadComparison_of_isEquivalence adjLX adjLY eBot, fun _ ↦ ?_⟩
  have := Functor.isEquivalence_of_iso (comparisonCompCoalgebraFunctorIso adjLX adjLY eBot)
  exact Functor.isEquivalence_of_comp_right F (Comonad.comparison adjLY)

/-- Triangle comonadic equivalence criterion stated with `[ComonadicLeftAdjoint L_X]` and
`[ComonadicLeftAdjoint L_Y]`. -/
theorem isEquivalence_iff_isIso_comonadComparison_of_comonadic
    {L_X : X ⥤ C} {R_X : C ⥤ X} {L_Y : Y ⥤ C} {R_Y : C ⥤ Y} {F : X ⥤ Y}
    (adjLX : L_X ⊣ R_X) (adjLY : L_Y ⊣ R_Y) (eBot : F ⋙ L_Y ≅ L_X)
    [ComonadicLeftAdjoint L_X] [ComonadicLeftAdjoint L_Y] :
    F.IsEquivalence ↔ IsIso (comonadComparison adjLX adjLY eBot) := by
  have := isEquivalence_comparison_of_comonadicLeftAdjoint adjLX
  have := isEquivalence_comparison_of_comonadicLeftAdjoint adjLY
  exact isEquivalence_iff_isIso_comonadComparison adjLX adjLY eBot

end ComonadComparison

end Comonad

/-! ### 3. Projection formula for dualizable objects and rigid monoidal fully-faithfulness -/

section MonoidalProjectionFormula

open MonoidalCategory

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

private lemma monoidal_map_associator_inv (F : C ⥤ D) [F.Monoidal] (X Y Z : C) :
    Functor.OplaxMonoidal.δ F X (Y ⊗ Z) ≫ F.obj X ◁ Functor.OplaxMonoidal.δ F Y Z ≫
      (α_ (F.obj X) (F.obj Y) (F.obj Z)).inv ≫
      Functor.LaxMonoidal.μ F X Y ▷ F.obj Z ≫ Functor.LaxMonoidal.μ F (X ⊗ Y) Z =
      F.map (α_ X Y Z).inv := by
  rw [← cancel_epi (Functor.LaxMonoidal.μ F X (Y ⊗ Z)),
    ← cancel_epi (F.obj X ◁ Functor.LaxMonoidal.μ F Y Z)]
  simp only [Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerLeft_μ_δ_assoc]
  exact (Functor.LaxMonoidal.associativity_inv F X Y Z).symm

private lemma monoidal_map_associator_hom (F : C ⥤ D) [F.Monoidal] (X Y Z : C) :
    Functor.OplaxMonoidal.δ F (X ⊗ Y) Z ≫ Functor.OplaxMonoidal.δ F X Y ▷ F.obj Z ≫
      (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫
      F.obj X ◁ Functor.LaxMonoidal.μ F Y Z ≫ Functor.LaxMonoidal.μ F X (Y ⊗ Z) =
      F.map (α_ X Y Z).hom := by
  rw [← cancel_epi (Functor.LaxMonoidal.μ F (X ⊗ Y) Z),
    ← cancel_epi (Functor.LaxMonoidal.μ F X Y ▷ F.obj Z)]
  simp only [Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerRight_μ_δ_assoc]
  exact (Functor.LaxMonoidal.associativity F X Y Z).symm

/-- A strong monoidal functor `F : C ⥤ D` preserves exact pairings. -/
@[instance_reducible]
def ExactPairing.map (F : C ⥤ D) [F.Monoidal] {X Y : C} [ExactPairing X Y] :
    ExactPairing (F.obj X) (F.obj Y) where
  coevaluation' :=
    Functor.LaxMonoidal.ε F ≫ F.map (ExactPairing.coevaluation X Y) ≫
      Functor.OplaxMonoidal.δ F X Y
  evaluation' :=
    Functor.LaxMonoidal.μ F Y X ≫ F.map (ExactPairing.evaluation X Y) ≫
      Functor.OplaxMonoidal.η F
  coevaluation_evaluation' := by
    have hF := congrArg F.map (ExactPairing.coevaluation_evaluation X Y)
    simp only [F.map_comp] at hF
    have hL : F.obj Y ◁ Functor.LaxMonoidal.ε F ≫
        F.obj Y ◁ F.map (ExactPairing.coevaluation X Y) =
        (ρ_ (F.obj Y)).hom ≫ F.map (ρ_ Y).inv ≫ F.map (Y ◁ ExactPairing.coevaluation X Y) ≫
          Functor.OplaxMonoidal.δ F Y (X ⊗ Y) := by
      have hr : F.obj Y ◁ Functor.LaxMonoidal.ε F ≫ Functor.LaxMonoidal.μ F Y (𝟙_ C) =
          (ρ_ (F.obj Y)).hom ≫ F.map (ρ_ Y).inv := by
        rw [Functor.LaxMonoidal.right_unitality F Y, assoc, assoc, ← F.map_comp, Iso.hom_inv_id,
          F.map_id, comp_id]
      rw [← assoc, ← hr, assoc, ← Functor.LaxMonoidal.μ_natural_right_assoc, Functor.Monoidal.μ_δ,
        comp_id]
    have hR : F.map (ExactPairing.evaluation X Y) ▷ F.obj Y ≫ Functor.OplaxMonoidal.η F ▷ F.obj Y =
        Functor.LaxMonoidal.μ F (Y ⊗ X) Y ≫ F.map (ExactPairing.evaluation X Y ▷ Y) ≫
          F.map (λ_ Y).hom ≫ (λ_ (F.obj Y)).inv := by
      have hl : Functor.OplaxMonoidal.δ F (𝟙_ C) Y ≫ Functor.OplaxMonoidal.η F ▷ F.obj Y =
          F.map (λ_ Y).hom ≫ (λ_ (F.obj Y)).inv := by
        rw [Functor.OplaxMonoidal.oplax_left_unitality F Y, ← F.map_comp_assoc, Iso.hom_inv_id,
          F.map_id, id_comp]
      rw [← hl, ← Functor.OplaxMonoidal.δ_natural_left_assoc, Functor.Monoidal.μ_δ_assoc]
    simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, assoc]
    rw [← assoc (F.obj Y ◁ Functor.LaxMonoidal.ε F), hL, assoc, assoc, assoc, hR]
    slice_lhs 4 8 => rw [monoidal_map_associator_inv F Y X Y]
    slice_lhs 3 5 => rw [hF]
    rw [assoc, assoc, ← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, id_comp, ← F.map_comp_assoc,
      Iso.inv_hom_id, F.map_id, id_comp]
  evaluation_coevaluation' := by
    have hF := congrArg F.map (ExactPairing.evaluation_coevaluation X Y)
    simp only [F.map_comp] at hF
    have hL : Functor.LaxMonoidal.ε F ▷ F.obj X ≫
        F.map (ExactPairing.coevaluation X Y) ▷ F.obj X =
        (λ_ (F.obj X)).hom ≫ F.map (λ_ X).inv ≫ F.map (ExactPairing.coevaluation X Y ▷ X) ≫
          Functor.OplaxMonoidal.δ F (X ⊗ Y) X := by
      have hl : Functor.LaxMonoidal.ε F ▷ F.obj X ≫ Functor.LaxMonoidal.μ F (𝟙_ C) X =
          (λ_ (F.obj X)).hom ≫ F.map (λ_ X).inv := by
        rw [Functor.LaxMonoidal.left_unitality F X, assoc, assoc, ← F.map_comp, Iso.hom_inv_id,
          F.map_id, comp_id]
      rw [← assoc, ← hl, assoc, ← Functor.LaxMonoidal.μ_natural_left_assoc, Functor.Monoidal.μ_δ,
        comp_id]
    have hR : F.obj X ◁ F.map (ExactPairing.evaluation X Y) ≫ F.obj X ◁ Functor.OplaxMonoidal.η F =
        Functor.LaxMonoidal.μ F X (Y ⊗ X) ≫ F.map (X ◁ ExactPairing.evaluation X Y) ≫
          F.map (ρ_ X).hom ≫ (ρ_ (F.obj X)).inv := by
      have hr : Functor.OplaxMonoidal.δ F X (𝟙_ C) ≫ F.obj X ◁ Functor.OplaxMonoidal.η F =
          F.map (ρ_ X).hom ≫ (ρ_ (F.obj X)).inv := by
        rw [Functor.OplaxMonoidal.oplax_right_unitality F X, ← F.map_comp_assoc, Iso.hom_inv_id,
          F.map_id, id_comp]
      rw [← hr, ← Functor.OplaxMonoidal.δ_natural_right_assoc, Functor.Monoidal.μ_δ_assoc]
    simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, assoc]
    rw [← assoc (Functor.LaxMonoidal.ε F ▷ F.obj X), hL, assoc, assoc, assoc, hR]
    slice_lhs 4 8 => rw [monoidal_map_associator_hom F X Y X]
    slice_lhs 3 5 => rw [hF]
    rw [assoc, assoc, ← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, id_comp, ← F.map_comp_assoc,
      Iso.inv_hom_id, F.map_id, id_comp]

/-- Coevaluation of the exact pairing transported by a strong monoidal functor `F`. -/
@[simp, grind =]
lemma ExactPairing.map_coevaluation (F : C ⥤ D) [F.Monoidal] {X Y : C} [ExactPairing X Y] :
    @ExactPairing.coevaluation D _ _ (F.obj X) (F.obj Y) (ExactPairing.map F) =
      Functor.LaxMonoidal.ε F ≫ F.map (ExactPairing.coevaluation X Y) ≫
        Functor.OplaxMonoidal.δ F X Y := rfl

/-- Evaluation of the exact pairing transported by a strong monoidal functor `F`. -/
@[simp, grind =]
lemma ExactPairing.map_evaluation (F : C ⥤ D) [F.Monoidal] {X Y : C} [ExactPairing X Y] :
    @ExactPairing.evaluation D _ _ (F.obj X) (F.obj Y) (ExactPairing.map F) =
      Functor.LaxMonoidal.μ F Y X ≫ F.map (ExactPairing.evaluation X Y) ≫
        Functor.OplaxMonoidal.η F := rfl

private lemma tensorLeftAdjunction_counit_app (X X' Z : C) [ExactPairing X X'] :
    (tensorLeftAdjunction X X').counit.app Z =
      (α_ X' X Z).inv ≫ ExactPairing.evaluation X X' ▷ Z ≫ (λ_ Z).hom := by
  simp [tensorLeftAdjunction, tensorLeftHomEquiv]

private lemma tensorRightAdjunction_counit_app (X' X Z : C) [ExactPairing X' X] :
    (tensorRightAdjunction X' X).counit.app Z =
      (α_ Z X X').hom ≫ Z ◁ ExactPairing.evaluation X' X ≫ (ρ_ Z).hom := by
  simp [tensorRightAdjunction, tensorRightHomEquiv]

namespace Adjunction

section ProjectionDefs

variable {F : C ⥤ D} {G : D ⥤ C} [F.OplaxMonoidal]

/-- Canonical left projection morphism `X ⊗ G.obj Y ⟶ G.obj (F.obj X ⊗ Y)` for an adjunction
`adj : F ⊣ G` with `F` oplax monoidal. -/
def projectionHom (adj : F ⊣ G) (X : C) (Y : D) : X ⊗ G.obj Y ⟶ G.obj (F.obj X ⊗ Y) :=
  adj.homEquiv (X ⊗ G.obj Y) (F.obj X ⊗ Y)
    (Functor.OplaxMonoidal.δ F X (G.obj Y) ≫ F.obj X ◁ adj.counit.app Y)

/-- Definitional unfolding of `projectionHom`. -/
lemma projectionHom_def (adj : F ⊣ G) (X : C) (Y : D) :
    projectionHom adj X Y =
      adj.homEquiv (X ⊗ G.obj Y) (F.obj X ⊗ Y)
        (Functor.OplaxMonoidal.δ F X (G.obj Y) ≫ F.obj X ◁ adj.counit.app Y) := rfl

/-- Left adjunction transpose of `projectionHom`. -/
@[simp, grind =]
lemma homEquiv_symm_projectionHom (adj : F ⊣ G) (X : C) (Y : D) :
    (adj.homEquiv (X ⊗ G.obj Y) (F.obj X ⊗ Y)).symm (projectionHom adj X Y) =
      Functor.OplaxMonoidal.δ F X (G.obj Y) ≫ F.obj X ◁ adj.counit.app Y :=
  (adj.homEquiv _ _).symm_apply_apply _

/-- Unit-and-counit formula for `projectionHom`. -/
lemma projectionHom_eq_unit_map (adj : F ⊣ G) (X : C) (Y : D) :
    projectionHom adj X Y =
      adj.unit.app (X ⊗ G.obj Y) ≫ G.map (Functor.OplaxMonoidal.δ F X (G.obj Y)) ≫
        G.map (F.obj X ◁ adj.counit.app Y) := by
  simp [projectionHom_def, Adjunction.homEquiv_unit]

/-- Naturality of `projectionHom` in its first argument `X : C`. -/
@[reassoc]
theorem projectionHom_natural_left (adj : F ⊣ G) {X₁ X₂ : C} (f : X₁ ⟶ X₂) (Y : D) :
    f ▷ G.obj Y ≫ projectionHom adj X₂ Y = projectionHom adj X₁ Y ≫ G.map (F.map f ▷ Y) := by
  apply (adj.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm,
    homEquiv_symm_projectionHom, homEquiv_symm_projectionHom,
    ← Functor.OplaxMonoidal.δ_natural_left_assoc, assoc, ← MonoidalCategory.whisker_exchange]
  rfl

/-- Naturality of `projectionHom` in its second argument `Y : D`. -/
@[reassoc]
theorem projectionHom_natural_right (adj : F ⊣ G) (X : C) {Y₁ Y₂ : D} (g : Y₁ ⟶ Y₂) :
    X ◁ G.map g ≫ projectionHom adj X Y₂ = projectionHom adj X Y₁ ≫ G.map (F.obj X ◁ g) := by
  apply (adj.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm,
    homEquiv_symm_projectionHom, homEquiv_symm_projectionHom,
    ← Functor.OplaxMonoidal.δ_natural_right_assoc, assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp]
  congr 2; exact adj.counit.naturality g

/-- Canonical right projection morphism `G.obj Y ⊗ X ⟶ G.obj (Y ⊗ F.obj X)` for an adjunction
`adj : F ⊣ G` with `F` oplax monoidal. -/
def rightProjectionHom (adj : F ⊣ G) (Y : D) (X : C) : G.obj Y ⊗ X ⟶ G.obj (Y ⊗ F.obj X) :=
  adj.homEquiv (G.obj Y ⊗ X) (Y ⊗ F.obj X)
    (Functor.OplaxMonoidal.δ F (G.obj Y) X ≫ adj.counit.app Y ▷ F.obj X)

/-- Definitional unfolding of `rightProjectionHom`. -/
lemma rightProjectionHom_def (adj : F ⊣ G) (Y : D) (X : C) :
    rightProjectionHom adj Y X =
      adj.homEquiv (G.obj Y ⊗ X) (Y ⊗ F.obj X)
        (Functor.OplaxMonoidal.δ F (G.obj Y) X ≫ adj.counit.app Y ▷ F.obj X) := rfl

/-- Left adjunction transpose of `rightProjectionHom`. -/
@[simp, grind =]
lemma homEquiv_symm_rightProjectionHom (adj : F ⊣ G) (Y : D) (X : C) :
    (adj.homEquiv (G.obj Y ⊗ X) (Y ⊗ F.obj X)).symm (rightProjectionHom adj Y X) =
      Functor.OplaxMonoidal.δ F (G.obj Y) X ≫ adj.counit.app Y ▷ F.obj X :=
  (adj.homEquiv _ _).symm_apply_apply _

/-- Unit-and-counit formula for `rightProjectionHom`. -/
lemma rightProjectionHom_eq_unit_map (adj : F ⊣ G) (Y : D) (X : C) :
    rightProjectionHom adj Y X =
      adj.unit.app (G.obj Y ⊗ X) ≫ G.map (Functor.OplaxMonoidal.δ F (G.obj Y) X) ≫
        G.map (adj.counit.app Y ▷ F.obj X) := by
  simp [rightProjectionHom_def, Adjunction.homEquiv_unit]

/-- Naturality of `rightProjectionHom` in its first argument `Y : D`. -/
@[reassoc]
theorem rightProjectionHom_natural_left (adj : F ⊣ G) {Y₁ Y₂ : D} (g : Y₁ ⟶ Y₂) (X : C) :
    G.map g ▷ X ≫ rightProjectionHom adj Y₂ X =
      rightProjectionHom adj Y₁ X ≫ G.map (g ▷ F.obj X) := by
  apply (adj.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm,
    homEquiv_symm_rightProjectionHom, homEquiv_symm_rightProjectionHom,
    ← Functor.OplaxMonoidal.δ_natural_left_assoc, assoc, ← MonoidalCategory.comp_whiskerRight,
    ← MonoidalCategory.comp_whiskerRight]
  congr 2; exact adj.counit.naturality g

/-- Naturality of `rightProjectionHom` in its second argument `X : C`. -/
@[reassoc]
theorem rightProjectionHom_natural_right (adj : F ⊣ G) (Y : D) {X₁ X₂ : C} (f : X₁ ⟶ X₂) :
    G.obj Y ◁ f ≫ rightProjectionHom adj Y X₂ =
      rightProjectionHom adj Y X₁ ≫ G.map (Y ◁ F.map f) := by
  apply (adj.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm,
    homEquiv_symm_rightProjectionHom, homEquiv_symm_rightProjectionHom,
    ← Functor.OplaxMonoidal.δ_natural_right_assoc, assoc, MonoidalCategory.whisker_exchange]
  rfl

/-- Factorization of `adj.unit.app X` through `projectionHom adj X (𝟙_ D)`. -/
theorem unit_app_eq_projectionHom (adj : F ⊣ G) (X : C) :
    adj.unit.app X =
      (ρ_ X).inv ≫ X ◁ (adj.unit.app (𝟙_ C) ≫ G.map (Functor.OplaxMonoidal.η F)) ≫
        projectionHom adj X (𝟙_ D) ≫ G.map (ρ_ (F.obj X)).hom := by
  apply (adj.homEquiv X (F.obj X)).symm.injective
  simp only [Adjunction.homEquiv_counit, F.map_comp, assoc]
  rw [adj.left_triangle_components, adj.counit_naturality]
  have hproj : F.map (projectionHom adj X (𝟙_ D)) ≫ adj.counit.app (F.obj X ⊗ 𝟙_ D) =
      Functor.OplaxMonoidal.δ F X (G.obj (𝟙_ D)) ≫ F.obj X ◁ adj.counit.app (𝟙_ D) := by
    simpa [Adjunction.homEquiv_counit] using homEquiv_symm_projectionHom adj X (𝟙_ D)
  slice_rhs 3 4 => rw [hproj]
  rw [assoc, ← Functor.OplaxMonoidal.δ_natural_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc]
  have hunit : F.map (adj.unit.app (𝟙_ C) ≫ G.map (Functor.OplaxMonoidal.η F)) ≫
      adj.counit.app (𝟙_ D) = Functor.OplaxMonoidal.η F := by
    rw [F.map_comp, assoc, adj.counit_naturality (Functor.OplaxMonoidal.η F), ← assoc]
    exact (congrArg (· ≫ Functor.OplaxMonoidal.η F) (adj.left_triangle_components (𝟙_ C))).trans
      (id_comp _)
  rw [hunit]
  dsimp only [id_obj]
  have hru : (F.map (ρ_ X).inv ≫ Functor.OplaxMonoidal.δ F X (𝟙_ C) ≫
      F.obj X ◁ Functor.OplaxMonoidal.η F) ≫ (ρ_ (F.obj X)).hom = 𝟙 (F.obj X) := by
    rw [← Functor.OplaxMonoidal.oplax_right_unitality F X, Iso.inv_hom_id]
  simpa only [assoc] using hru.symm

/-- Factorization of `adj.unit.app X` through `rightProjectionHom adj (𝟙_ D) X`. -/
theorem unit_app_eq_rightProjectionHom (adj : F ⊣ G) (X : C) :
    adj.unit.app X =
      (λ_ X).inv ≫ (adj.unit.app (𝟙_ C) ≫ G.map (Functor.OplaxMonoidal.η F)) ▷ X ≫
        rightProjectionHom adj (𝟙_ D) X ≫ G.map (λ_ (F.obj X)).hom := by
  apply (adj.homEquiv X (F.obj X)).symm.injective
  simp only [Adjunction.homEquiv_counit, F.map_comp, assoc]
  rw [adj.left_triangle_components, adj.counit_naturality]
  have hproj : F.map (rightProjectionHom adj (𝟙_ D) X) ≫ adj.counit.app (𝟙_ D ⊗ F.obj X) =
      Functor.OplaxMonoidal.δ F (G.obj (𝟙_ D)) X ≫ adj.counit.app (𝟙_ D) ▷ F.obj X := by
    simpa [Adjunction.homEquiv_counit] using homEquiv_symm_rightProjectionHom adj (𝟙_ D) X
  slice_rhs 3 4 => rw [hproj]
  rw [assoc, ← Functor.OplaxMonoidal.δ_natural_left_assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc]
  have hunit : F.map (adj.unit.app (𝟙_ C) ≫ G.map (Functor.OplaxMonoidal.η F)) ≫
      adj.counit.app (𝟙_ D) = Functor.OplaxMonoidal.η F := by
    rw [F.map_comp, assoc, adj.counit_naturality (Functor.OplaxMonoidal.η F), ← assoc]
    exact (congrArg (· ≫ Functor.OplaxMonoidal.η F) (adj.left_triangle_components (𝟙_ C))).trans
      (id_comp _)
  rw [hunit]
  dsimp only [id_obj]
  have hlu : (F.map (λ_ X).inv ≫ Functor.OplaxMonoidal.δ F (𝟙_ C) X ≫
      Functor.OplaxMonoidal.η F ▷ F.obj X) ≫ (λ_ (F.obj X)).hom = 𝟙 (F.obj X) := by
    rw [← Functor.OplaxMonoidal.oplax_left_unitality F X, Iso.inv_hom_id]
  simpa only [assoc] using hlu.symm

end ProjectionDefs

section FauskHuMay

variable {F : C ⥤ D} {G : D ⥤ C} [F.Monoidal]

/-- Fausk–Hu–May projection isomorphism for left tensoring: whenever `ExactPairing X X'` holds in
`C` and `F` is strong monoidal with `adj : F ⊣ G`, `projectionHom adj X Y` is an isomorphism. -/
theorem isIso_projectionHom_of_exactPairing (adj : F ⊣ G) (X X' : C) [ExactPairing X X']
    (Y : D) : IsIso (projectionHom adj X Y) := by
  let epF : ExactPairing (F.obj X) (F.obj X') := ExactPairing.map F
  let adj₁ := tensorLeftAdjunction X X'
  let adj₂ := @tensorLeftAdjunction D _ _ (F.obj X) (F.obj X') epF
  let α : F ⋙ tensorLeft (F.obj X') ≅ tensorLeft X' ⋙ F :=
    NatIso.ofComponents (fun Z ↦ Functor.Monoidal.μIso F X' Z)
      (fun f ↦ by simp [Functor.LaxMonoidal.μ_natural_right])
  let mate : G ⋙ tensorLeft X ≅ tensorLeft (F.obj X) ⋙ G :=
    conjugateCommIsoEquiv adj₁ adj₂ adj adj α
  suffices h : projectionHom adj X Y = mate.hom.app Y by
    rw [h]; infer_instance
  apply ((adj.comp adj₂).homEquiv (X ⊗ G.obj Y) Y).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  have hmate := conjugateEquiv_counit (adj₁.comp adj) (adj.comp adj₂) α.hom Y
  change (F ⋙ tensorLeft (F.obj X')).map (projectionHom adj X Y) ≫ (adj.comp adj₂).counit.app Y =
    (F ⋙ tensorLeft (F.obj X')).map (mate.hom.app Y) ≫ (adj.comp adj₂).counit.app Y
  rw [show mate.hom = conjugateEquiv (adj₁.comp adj) (adj.comp adj₂) α.hom from rfl, hmate,
    Adjunction.comp_counit_app, Adjunction.comp_counit_app]
  change F.obj X' ◁ F.map (projectionHom adj X Y) ≫
      F.obj X' ◁ adj.counit.app (F.obj X ⊗ Y) ≫ adj₂.counit.app Y =
    Functor.LaxMonoidal.μ F X' (X ⊗ G.obj Y) ≫ F.map (adj₁.counit.app (G.obj Y)) ≫
      adj.counit.app Y
  have hproj : F.map (projectionHom adj X Y) ≫ adj.counit.app (F.obj X ⊗ Y) =
      Functor.OplaxMonoidal.δ F X (G.obj Y) ≫ F.obj X ◁ adj.counit.app Y := by
    simpa [Adjunction.homEquiv_counit] using homEquiv_symm_projectionHom adj X Y
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, hproj, MonoidalCategory.whiskerLeft_comp, assoc,
    tensorLeftAdjunction_counit_app X X' (G.obj Y),
    @tensorLeftAdjunction_counit_app D _ _ (F.obj X) (F.obj X') Y epF]
  let cY : F.obj (G.obj Y) ⟶ Y := adj.counit.app Y
  change F.obj X' ◁ Functor.OplaxMonoidal.δ F X (G.obj Y) ≫
      F.obj X' ◁ (F.obj X ◁ cY) ≫ (α_ (F.obj X') (F.obj X) Y).inv ≫
      (Functor.LaxMonoidal.μ F X' X ≫ F.map (ExactPairing.evaluation X X') ≫
        Functor.OplaxMonoidal.η F) ▷ Y ≫ (λ_ Y).hom =
    Functor.LaxMonoidal.μ F X' (X ⊗ G.obj Y) ≫
      F.map ((α_ X' X (G.obj Y)).inv ≫ ExactPairing.evaluation X X' ▷ G.obj Y ≫
        (λ_ (G.obj Y)).hom) ≫ cY
  have hmain : F.obj X' ◁ Functor.OplaxMonoidal.δ F X (G.obj Y) ≫
      (α_ (F.obj X') (F.obj X) (F.obj (G.obj Y))).inv ≫
      (Functor.LaxMonoidal.μ F X' X ≫ F.map (ExactPairing.evaluation X X') ≫
        Functor.OplaxMonoidal.η F) ▷ F.obj (G.obj Y) ≫ (λ_ (F.obj (G.obj Y))).hom =
    Functor.LaxMonoidal.μ F X' (X ⊗ G.obj Y) ≫
      F.map ((α_ X' X (G.obj Y)).inv ≫ ExactPairing.evaluation X X' ▷ G.obj Y ≫
        (λ_ (G.obj Y)).hom) := by
    rw [← cancel_epi (F.obj X' ◁ Functor.LaxMonoidal.μ F X (G.obj Y)),
      ← MonoidalCategory.whiskerLeft_comp_assoc, Functor.Monoidal.μ_δ,
      MonoidalCategory.whiskerLeft_id, id_comp, F.map_comp, F.map_comp,
      Functor.LaxMonoidal.associativity_inv_assoc F X' X (G.obj Y)]
    simp only [MonoidalCategory.comp_whiskerRight, assoc]
    congr 2; rw [← Functor.LaxMonoidal.μ_natural_left_assoc]; congr 1
    rw [← cancel_epi (Functor.LaxMonoidal.ε F ▷ F.obj (G.obj Y)),
      ← MonoidalCategory.comp_whiskerRight_assoc, Functor.Monoidal.ε_η,
      MonoidalCategory.id_whiskerRight, id_comp, Functor.LaxMonoidal.left_unitality]
  rw [MonoidalCategory.associator_inv_naturality_right_assoc,
    MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.leftUnitor_naturality]
  simpa only [assoc] using congrArg (· ≫ cY) hmain

/-- Fausk–Hu–May projection isomorphism for an object with a right dual `Xᘁ`. -/
theorem isIso_projectionHom_of_hasRightDual (adj : F ⊣ G) (X : C) [HasRightDual X] (Y : D) :
    IsIso (projectionHom adj X Y) :=
  isIso_projectionHom_of_exactPairing adj X Xᘁ Y

/-- Fausk–Hu–May projection isomorphism for right tensoring: whenever `ExactPairing X' X` holds in
`C` and `F` is strong monoidal with `adj : F ⊣ G`, `rightProjectionHom adj Y X` is an
isomorphism. -/
theorem isIso_rightProjectionHom_of_exactPairing (adj : F ⊣ G) (X' X : C) [ExactPairing X' X]
    (Y : D) : IsIso (rightProjectionHom adj Y X) := by
  let epF : ExactPairing (F.obj X') (F.obj X) := ExactPairing.map F
  let adj₁ := tensorRightAdjunction X' X
  let adj₂ := @tensorRightAdjunction D _ _ (F.obj X') (F.obj X) epF
  let α : F ⋙ tensorRight (F.obj X') ≅ tensorRight X' ⋙ F :=
    NatIso.ofComponents (fun Z ↦ Functor.Monoidal.μIso F Z X')
      (fun f ↦ by simp [Functor.LaxMonoidal.μ_natural_left])
  let mate : G ⋙ tensorRight X ≅ tensorRight (F.obj X) ⋙ G :=
    conjugateCommIsoEquiv adj₁ adj₂ adj adj α
  suffices h : rightProjectionHom adj Y X = mate.hom.app Y by rw [h]; infer_instance
  apply ((adj.comp adj₂).homEquiv (G.obj Y ⊗ X) Y).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  have hmate := conjugateEquiv_counit (adj₁.comp adj) (adj.comp adj₂) α.hom Y
  change (F ⋙ tensorRight (F.obj X')).map (rightProjectionHom adj Y X) ≫
      (adj.comp adj₂).counit.app Y =
    (F ⋙ tensorRight (F.obj X')).map (mate.hom.app Y) ≫ (adj.comp adj₂).counit.app Y
  rw [show mate.hom = conjugateEquiv (adj₁.comp adj) (adj.comp adj₂) α.hom from rfl, hmate,
    Adjunction.comp_counit_app, Adjunction.comp_counit_app]
  change F.map (rightProjectionHom adj Y X) ▷ F.obj X' ≫
      adj.counit.app (Y ⊗ F.obj X) ▷ F.obj X' ≫ adj₂.counit.app Y =
    Functor.LaxMonoidal.μ F (G.obj Y ⊗ X) X' ≫ F.map (adj₁.counit.app (G.obj Y)) ≫
      adj.counit.app Y
  have hproj : F.map (rightProjectionHom adj Y X) ≫ adj.counit.app (Y ⊗ F.obj X) =
      Functor.OplaxMonoidal.δ F (G.obj Y) X ≫ adj.counit.app Y ▷ F.obj X := by
    simpa [Adjunction.homEquiv_counit] using homEquiv_symm_rightProjectionHom adj Y X
  rw [← MonoidalCategory.comp_whiskerRight_assoc, hproj, MonoidalCategory.comp_whiskerRight, assoc,
    tensorRightAdjunction_counit_app X' X (G.obj Y),
    @tensorRightAdjunction_counit_app D _ _ (F.obj X') (F.obj X) Y epF]
  let cY : F.obj (G.obj Y) ⟶ Y := adj.counit.app Y
  change Functor.OplaxMonoidal.δ F (G.obj Y) X ▷ F.obj X' ≫ (cY ▷ F.obj X) ▷ F.obj X' ≫
      (α_ Y (F.obj X) (F.obj X')).hom ≫ Y ◁ (Functor.LaxMonoidal.μ F X X' ≫
        F.map (ExactPairing.evaluation X' X) ≫ Functor.OplaxMonoidal.η F) ≫ (ρ_ Y).hom =
    Functor.LaxMonoidal.μ F (G.obj Y ⊗ X) X' ≫
      F.map ((α_ (G.obj Y) X X').hom ≫ G.obj Y ◁ ExactPairing.evaluation X' X ≫
        (ρ_ (G.obj Y)).hom) ≫ cY
  have hmain : Functor.OplaxMonoidal.δ F (G.obj Y) X ▷ F.obj X' ≫
      (α_ (F.obj (G.obj Y)) (F.obj X) (F.obj X')).hom ≫
      F.obj (G.obj Y) ◁ (Functor.LaxMonoidal.μ F X X' ≫ F.map (ExactPairing.evaluation X' X) ≫
        Functor.OplaxMonoidal.η F) ≫ (ρ_ (F.obj (G.obj Y))).hom =
    Functor.LaxMonoidal.μ F (G.obj Y ⊗ X) X' ≫
      F.map ((α_ (G.obj Y) X X').hom ≫ G.obj Y ◁ ExactPairing.evaluation X' X ≫
        (ρ_ (G.obj Y)).hom) := by
    rw [← cancel_epi (Functor.LaxMonoidal.μ F (G.obj Y) X ▷ F.obj X'),
      ← MonoidalCategory.comp_whiskerRight_assoc, Functor.Monoidal.μ_δ,
      MonoidalCategory.id_whiskerRight, id_comp, F.map_comp, F.map_comp,
      Functor.LaxMonoidal.associativity_assoc F (G.obj Y) X X']
    simp only [MonoidalCategory.whiskerLeft_comp, assoc]
    congr 2; rw [← Functor.LaxMonoidal.μ_natural_right_assoc]; congr 1
    rw [← cancel_epi (F.obj (G.obj Y) ◁ Functor.LaxMonoidal.ε F),
      ← MonoidalCategory.whiskerLeft_comp_assoc, Functor.Monoidal.ε_η,
      MonoidalCategory.whiskerLeft_id, id_comp, Functor.LaxMonoidal.right_unitality]
  rw [MonoidalCategory.associator_naturality_left_assoc,
    ← MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.rightUnitor_naturality]
  simpa only [assoc] using congrArg (· ≫ cY) hmain

/-- Fausk–Hu–May right projection isomorphism for an object with a left dual `ᘁX`. -/
theorem isIso_rightProjectionHom_of_hasLeftDual (adj : F ⊣ G) (Y : D) (X : C) [HasLeftDual X] :
    IsIso (rightProjectionHom adj Y X) :=
  isIso_rightProjectionHom_of_exactPairing adj (ᘁX) X Y

/-- In a braided monoidal category `C`, `projectionHom adj X Y` is an isomorphism whenever `X`
has a left dual `ᘁX`. -/
theorem isIso_projectionHom_of_hasLeftDual [BraidedCategory C] (adj : F ⊣ G) (X : C)
    [HasLeftDual X] (Y : D) : IsIso (projectionHom adj X Y) := by
  have : HasRightDual X := BraidedCategory.hasRightDualOfHasLeftDual
  exact isIso_projectionHom_of_hasRightDual adj X Y

/-- If `adj.unit.app (𝟙_ C)` and `projectionHom adj X (𝟙_ D)` are isomorphisms, then
`adj.unit.app X` is an isomorphism. -/
theorem isIso_unit_of_isIso_projectionHom (adj : F ⊣ G) (X : C)
    [IsIso (adj.unit.app (𝟙_ C))] [IsIso (projectionHom adj X (𝟙_ D))] :
    IsIso (adj.unit.app X) := by
  rw [unit_app_eq_projectionHom adj X]; infer_instance

/-- If `adj.unit.app (𝟙_ C)` and `rightProjectionHom adj (𝟙_ D) X` are isomorphisms, then
`adj.unit.app X` is an isomorphism. -/
theorem isIso_unit_of_isIso_rightProjectionHom (adj : F ⊣ G) (X : C)
    [IsIso (adj.unit.app (𝟙_ C))] [IsIso (rightProjectionHom adj (𝟙_ D) X)] :
    IsIso (adj.unit.app X) := by
  rw [unit_app_eq_rightProjectionHom adj X]; infer_instance

/-- If `adj.unit.app (𝟙_ C)` is an isomorphism and `X` has a left dual, then `adj.unit.app X` is
an isomorphism. -/
theorem isIso_unit_of_hasLeftDual_of_isIso_unit_tensorUnit (adj : F ⊣ G) (X : C) [HasLeftDual X]
    [IsIso (adj.unit.app (𝟙_ C))] : IsIso (adj.unit.app X) := by
  have := isIso_rightProjectionHom_of_hasLeftDual adj (𝟙_ D) X
  exact isIso_unit_of_isIso_rightProjectionHom adj X

/-- If `adj.unit.app (𝟙_ C)` is an isomorphism and `X` has a right dual, then `adj.unit.app X` is
an isomorphism. -/
theorem isIso_unit_of_hasRightDual_of_isIso_unit_tensorUnit (adj : F ⊣ G) (X : C) [HasRightDual X]
    [IsIso (adj.unit.app (𝟙_ C))] : IsIso (adj.unit.app X) := by
  have := isIso_projectionHom_of_hasRightDual adj X (𝟙_ D)
  exact isIso_unit_of_isIso_projectionHom adj X

/-- If `F` is strong monoidal with `adj : F ⊣ G`, `adj.unit.app (𝟙_ C)` is an isomorphism, and
every `projectionHom adj X (𝟙_ D)` is an isomorphism, then `F` is fully faithful. -/
noncomputable def fullyFaithfulOfIsIsoUnitTensorUnitOfProjectionIso (adj : F ⊣ G)
    [IsIso (adj.unit.app (𝟙_ C))] [∀ X, IsIso (projectionHom adj X (𝟙_ D))] :
    F.FullyFaithful := by
  have : ∀ X, IsIso (adj.unit.app X) := fun X ↦ isIso_unit_of_isIso_projectionHom adj X
  have : IsIso adj.unit := NatIso.isIso_of_isIso_app adj.unit
  exact adj.fullyFaithfulLOfIsIsoUnit

/-- If `F` is strong monoidal with `adj : F ⊣ G`, `adj.unit.app (𝟙_ C)` is an isomorphism, and
every `rightProjectionHom adj (𝟙_ D) X` is an isomorphism, then `F` is fully faithful. -/
noncomputable def fullyFaithfulOfIsIsoUnitTensorUnitOfRightProjectionIso (adj : F ⊣ G)
    [IsIso (adj.unit.app (𝟙_ C))] [∀ X, IsIso (rightProjectionHom adj (𝟙_ D) X)] :
    F.FullyFaithful := by
  have : ∀ X, IsIso (adj.unit.app X) := fun X ↦ isIso_unit_of_isIso_rightProjectionHom adj X
  have : IsIso adj.unit := NatIso.isIso_of_isIso_app adj.unit
  exact adj.fullyFaithfulLOfIsIsoUnit

/-- Rigid monoidal fully-faithfulness criterion: for left rigid `C` and strong monoidal `F ⊣ G`,
invertibility of `adj.unit.app (𝟙_ C)` implies `F.FullyFaithful`. -/
noncomputable def fullyFaithfulOfIsIsoUnitTensorUnitOfLeftRigid [LeftRigidCategory C]
    (adj : F ⊣ G) [IsIso (adj.unit.app (𝟙_ C))] : F.FullyFaithful := by
  have : ∀ X, IsIso (rightProjectionHom adj (𝟙_ D) X) :=
    fun X ↦ isIso_rightProjectionHom_of_hasLeftDual adj (𝟙_ D) X
  exact fullyFaithfulOfIsIsoUnitTensorUnitOfRightProjectionIso adj

/-- Dual rigid monoidal fully-faithfulness criterion for right rigid `C`. -/
noncomputable def fullyFaithfulOfIsIsoUnitTensorUnitOfRightRigid [RightRigidCategory C]
    (adj : F ⊣ G) [IsIso (adj.unit.app (𝟙_ C))] : F.FullyFaithful := by
  have : ∀ X, IsIso (projectionHom adj X (𝟙_ D)) :=
    fun X ↦ isIso_projectionHom_of_hasRightDual adj X (𝟙_ D)
  exact fullyFaithfulOfIsIsoUnitTensorUnitOfProjectionIso adj

end FauskHuMay

end Adjunction

end MonoidalProjectionFormula

/-! ### 4. Postcomposition conservativity and evaluation-adjoint intertwining -/

section PostcompConservativityAndEvaluation

variable {J C C' : Type*} [Category* J] [Category* C] [Category* C']

/-- If `F : C ⥤ C'` reflects isomorphisms, then postcomposition `(whiskeringRight J C C').obj F`
reflects isomorphisms. -/
theorem Functor.reflectsIsomorphisms_whiskeringRight (J : Type*) [Category* J] (F : C ⥤ C')
    [F.ReflectsIsomorphisms] : ((whiskeringRight J C C').obj F).ReflectsIsomorphisms :=
  inferInstance

/-- For any nonempty index category `J`, postcomposition `(whiskeringRight J C C').obj F` reflects
isomorphisms if and only if `F` reflects isomorphisms. -/
theorem Functor.reflectsIsomorphisms_whiskeringRight_iff (J : Type*) [Category* J] [Nonempty J]
    (F : C ⥤ C') :
    ((whiskeringRight J C C').obj F).ReflectsIsomorphisms ↔ F.ReflectsIsomorphisms := by
  refine ⟨fun _ ↦ ⟨fun {X Y} f hf ↦ ?_⟩, fun _ ↦ inferInstance⟩
  obtain ⟨j⟩ := ‹Nonempty J›
  have : ∀ k : J, IsIso ((((whiskeringRight J C C').obj F).map ((Functor.const J).map f)).app k) :=
    fun _ ↦ hf
  have := NatIso.isIso_of_isIso_app (((whiskeringRight J C C').obj F).map ((Functor.const J).map f))
  have := isIso_of_reflects_iso ((Functor.const J).map f) ((whiskeringRight J C C').obj F)
  exact ((evaluation J C).obj j).map_isIso ((Functor.const J).map f)

/-- Given `adj : F ⊣ G` and left adjoints `adjEv : L ⊣ (evaluation J C).obj d`,
`adjEv' : L' ⊣ (evaluation J C').obj d`, conjugate mates yield a canonical natural isomorphism
`F ⋙ L' ≅ L ⋙ (whiskeringRight J C C').obj F`. -/
def Adjunction.postcompLeftAdjointEvaluationIso {F : C ⥤ C'} {G : C' ⥤ C}
    {L : C ⥤ J ⥤ C} {L' : C' ⥤ J ⥤ C'} {d : J}
    (adj : F ⊣ G) (adjEv : L ⊣ (evaluation J C).obj d)
    (adjEv' : L' ⊣ (evaluation J C').obj d) :
    F ⋙ L' ≅ L ⋙ (whiskeringRight J C C').obj F :=
  (Adjunction.conjugateCommIsoEquiv adjEv adjEv' adj (adj.whiskerRight J)).symm (Iso.refl _)

/-- Definitional unfolding of `Adjunction.postcompLeftAdjointEvaluationIso`. -/
lemma Adjunction.postcompLeftAdjointEvaluationIso_def {F : C ⥤ C'} {G : C' ⥤ C}
    {L : C ⥤ J ⥤ C} {L' : C' ⥤ J ⥤ C'} {d : J}
    (adj : F ⊣ G) (adjEv : L ⊣ (evaluation J C).obj d)
    (adjEv' : L' ⊣ (evaluation J C').obj d) :
    Adjunction.postcompLeftAdjointEvaluationIso adj adjEv adjEv' =
      (Adjunction.conjugateCommIsoEquiv adjEv adjEv' adj (adj.whiskerRight J)).symm (Iso.refl _) :=
  rfl

/-- Explicit forward component formula for `Adjunction.postcompLeftAdjointEvaluationIso`. -/
lemma Adjunction.postcompLeftAdjointEvaluationIso_hom_app {F : C ⥤ C'} {G : C' ⥤ C}
    {L : C ⥤ J ⥤ C} {L' : C' ⥤ J ⥤ C'} {d : J}
    (adj : F ⊣ G) (adjEv : L ⊣ (evaluation J C).obj d)
    (adjEv' : L' ⊣ (evaluation J C').obj d) (X : C) :
    (Adjunction.postcompLeftAdjointEvaluationIso adj adjEv adjEv').hom.app X =
      L'.map (F.map (adjEv.unit.app X ≫ adj.unit.app ((L.obj X).obj d))) ≫
        L'.map (adj.counit.app (F.obj ((L.obj X).obj d))) ≫
        adjEv'.counit.app (L.obj X ⋙ F) := by
  simpa [Adjunction.postcompLeftAdjointEvaluationIso_def] using
    Adjunction.conjugateCommIsoEquiv_symm_hom_app adjEv adjEv' adj (adj.whiskerRight J)
      (Iso.refl _) X

/-- Specialization of `postcompLeftAdjointEvaluationIso` to `evaluationLeftAdjoint`. -/
noncomputable def Adjunction.postcompEvaluationLeftAdjointIso {F : C ⥤ C'} {G : C' ⥤ C}
    [∀ a b : J, Limits.HasCoproductsOfShape (a ⟶ b) C]
    [∀ a b : J, Limits.HasCoproductsOfShape (a ⟶ b) C']
    (adj : F ⊣ G) (d : J) :
    F ⋙ evaluationLeftAdjoint C' d ≅
      evaluationLeftAdjoint C d ⋙ (whiskeringRight J C C').obj F :=
  Adjunction.postcompLeftAdjointEvaluationIso adj
    (evaluationAdjunctionRight C d) (evaluationAdjunctionRight C' d)

end PostcompConservativityAndEvaluation

/-! ### 5. Nontrivial positive and negative witnesses -/

section Witnesses

section DiscreteGroupWitness

/-- Exact pairing `(g, g⁻¹)` in the discrete monoidal category on a group `G`. -/
@[to_additive Discrete.addExactPairingNeg
/-- Exact pairing `(g, -g)` in the discrete additive monoidal category on an additive group `G`. -/]
instance Discrete.exactPairingInv {G : Type*} [Group G] (g : G) :
    ExactPairing (Discrete.mk g) (Discrete.mk g⁻¹) where
  coevaluation' := Discrete.eqToHom (mul_inv_cancel g).symm
  evaluation' := Discrete.eqToHom (inv_mul_cancel g)
  coevaluation_evaluation' := Subsingleton.elim _ _
  evaluation_coevaluation' := Subsingleton.elim _ _

/-- Every discrete monoidal category on a group `G` is right rigid. -/
@[to_additive Discrete.addRightRigidCategory
/-- Every discrete additive monoidal category on an additive group `G` is right rigid. -/]
instance Discrete.rightRigidCategory {G : Type*} [Group G] : RightRigidCategory (Discrete G) where
  rightDual X := { rightDual := Discrete.mk X.as⁻¹, exact := Discrete.exactPairingInv X.as }

/-- Every discrete monoidal category on a group `G` is left rigid. -/
@[to_additive Discrete.addLeftRigidCategory
/-- Every discrete additive monoidal category on an additive group `G` is left rigid. -/]
instance Discrete.leftRigidCategory {G : Type*} [Group G] : LeftRigidCategory (Discrete G) where
  leftDual X :=
    { leftDual := Discrete.mk X.as⁻¹
      exact := by simpa [inv_inv] using Discrete.exactPairingInv X.as⁻¹ }

/-- Strong monoidal negation endofunctor on `Discrete ℤ`. -/
def discreteIntNegFunctor : Discrete ℤ ⥤ Discrete ℤ :=
  Discrete.addMonoidalFunctor (AddMonoidHom.mk' (fun n : ℤ ↦ -n) (fun _ _ ↦ Int.neg_add))

/-- Monoidal instance on `discreteIntNegFunctor`. -/
instance : discreteIntNegFunctor.Monoidal :=
  Discrete.addMonoidalFunctorMonoidal
    (AddMonoidHom.mk' (fun n : ℤ ↦ -n) (fun _ _ ↦ Int.neg_add))

/-- Self-adjunction `discreteIntNegFunctor ⊣ discreteIntNegFunctor` on `Discrete ℤ`. -/
def discreteIntNegAdjunction : discreteIntNegFunctor ⊣ discreteIntNegFunctor :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun X ↦ Discrete.eqToHom (Int.neg_neg X.as).symm
          naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
      counit :=
        { app := fun X ↦ Discrete.eqToHom (Int.neg_neg X.as)
          naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
      left_triangle := by ext X; exact Subsingleton.elim _ _
      right_triangle := by ext X; exact Subsingleton.elim _ _ }

/-- `discreteIntNegFunctor` does not fix `Discrete.mk 1`. -/
theorem discreteIntNegFunctor_obj_one_ne :
    discreteIntNegFunctor.obj (Discrete.mk (1 : ℤ)) ≠ Discrete.mk (1 : ℤ) := by
  intro h; have h1 : (-1 : ℤ) = 1 := congrArg Discrete.as h; omega

/-- Positive witness for `fullyFaithfulOfIsIsoUnitTensorUnitOfLeftRigid` on `Discrete ℤ`. -/
noncomputable def fullyFaithfulDiscreteIntNegFunctor : discreteIntNegFunctor.FullyFaithful :=
  Adjunction.fullyFaithfulOfIsIsoUnitTensorUnitOfLeftRigid discreteIntNegAdjunction

end DiscreteGroupWitness

section DiagProdWitness

open MonoidalCategory

/-- Cartesian product functor `Type 0 × Type 0 ⥤ Type 0`. -/
def Types.prodFunctor : Type 0 × Type 0 ⥤ Type 0 where
  obj P := P.1 × P.2
  map f := TypeCat.ofHom fun p ↦ (f.1 p.1, f.2 p.2)

/-- Adjunction `Functor.diag (Type 0) ⊣ Types.prodFunctor`. -/
def Types.diagProdAdjunction : Functor.diag (Type 0) ⊣ Types.prodFunctor :=
  Adjunction.mkOfUnitCounit
    { unit := { app := fun _ ↦ TypeCat.ofHom fun x ↦ (x, x), naturality := fun _ _ _ ↦ rfl }
      counit :=
        { app := fun _ ↦ (TypeCat.ofHom _root_.Prod.fst, TypeCat.ofHom _root_.Prod.snd)
          naturality := fun _ _ _ ↦ rfl }
      left_triangle := by ext X : 2; rfl
      right_triangle := by ext P : 2; rfl }

/-- The unit of `Types.diagProdAdjunction` at `𝟙_ (Type 0)` is an isomorphism. -/
instance Types.isIso_diagProdAdjunction_unit_tensorUnit :
    IsIso (Types.diagProdAdjunction.unit.app (𝟙_ (Type 0))) :=
  ⟨⟨TypeCat.ofHom _root_.Prod.fst, rfl, rfl⟩⟩

/-- Negative witness: `Functor.diag (Type 0)` has invertible unit at `𝟙_ (Type 0)`, yet its left
projection morphism at `(Bool, 𝟙_ _)` is not an isomorphism. -/
theorem Types.not_isIso_projectionHom_diagProd :
    ¬ IsIso (Adjunction.projectionHom Types.diagProdAdjunction Bool (𝟙_ (Type 0 × Type 0))) := by
  intro h
  obtain ⟨⟨b, ⟨u₁, u₂⟩⟩, hb⟩ :=
    ((isIso_iff_bijective _).mp h).2 ((true, PUnit.unit), (false, PUnit.unit))
  have hval : (Adjunction.projectionHom Types.diagProdAdjunction Bool (𝟙_ (Type 0 × Type 0)))
      (b, (u₁, u₂)) = ((b, u₁), (b, u₂)) := rfl
  rw [hval] at hb
  exact Bool.noConfusion ((congrArg (fun p ↦ p.1.1) hb).symm.trans (congrArg (fun p ↦ p.2.1) hb))

/-- Negative witness: `Functor.diag (Type 0)` is strong monoidal with invertible unit at
`𝟙_ (Type 0)` yet fails to be full. -/
theorem Types.not_full_diag : ¬ (Functor.diag (Type 0)).Full := by
  intro _
  have : (Functor.diag (Type 0)).Faithful :=
    { map_injective := fun {_ _ _ _} hfg ↦ congrArg _root_.Prod.fst hfg }
  have : IsIso (Types.diagProdAdjunction.unit.app Bool) := inferInstance
  obtain ⟨b, hb⟩ := ((isIso_iff_bijective _).mp this).2 (true, false)
  exact Bool.noConfusion
    ((congrArg _root_.Prod.fst hb).symm.trans (congrArg _root_.Prod.snd hb))

end DiagProdWitness

end Witnesses

end CategoryTheory
