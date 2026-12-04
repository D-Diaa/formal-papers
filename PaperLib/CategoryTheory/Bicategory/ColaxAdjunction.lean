/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import PaperLib.CategoryTheory.Bicategory.StrictTwoFunctor

/-!
# Colax Adjunctions Between Pseudofunctors

This module develops colax adjunctions `F ⊣_c U` between pseudofunctors `F : C ⥤ᵖ D` and
`U : D ⥤ᵖ C` of bicategories (Gray 1974, Section I.7.1; Bunge 1974; Betti–Carboni–Street–Walters
1983), proves that pseudofunctors preserve colax natural transformations under precomposition and
postcomposition, establishes the induced family of ordinary hom-category adjunctions
`(A ⟶ U.obj B) ⇄ (F.obj A ⟶ B)` via the swallowtail identities, embeds strict 2-adjunctions into
colax adjunctions, and exhibits a concrete non-degenerate colax adjunction on `Cat.{0, 0}` whose
right triangulator 2-cell is non-invertible. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `CategoryTheory.Pseudofunctor.precompOplaxTrans`,
  `CategoryTheory.Pseudofunctor.postcompOplaxTrans`: precomposition and postcomposition of colax
  natural transformations (`Oplax.OplaxTrans`) with oplax functors and pseudofunctors.
* `CategoryTheory.Pseudofunctor.ColaxAdjunction`: colax adjunction `(Ψ, Φ) : (ε, η) : F ⊣_c U`
  between pseudofunctors `F : C ⥤ᵖ D` and `U : D ⥤ᵖ C`, with colax unit `unit`, colax counit
  `counit`, modification components `psi` and `phi`, and swallowtail identities
  `swallowtail_unit` and `swallowtail_counit`.
* `CategoryTheory.Pseudofunctor.ColaxAdjunction.homLeftFunctor`,
  `CategoryTheory.Pseudofunctor.ColaxAdjunction.homRightFunctor`,
  `CategoryTheory.Pseudofunctor.ColaxAdjunction.homUnit`,
  `CategoryTheory.Pseudofunctor.ColaxAdjunction.homCounit`,
  `CategoryTheory.Pseudofunctor.ColaxAdjunction.homAdjunction`: the induced categorical adjunction
  `homLeftFunctor A B ⊣ homRightFunctor A B` between `(A ⟶ U.obj B)` and `(F.obj A ⟶ B)`.
* `CategoryTheory.StrictPseudofunctor.TwoAdjunction`,
  `CategoryTheory.StrictPseudofunctor.TwoAdjunction.toColaxAdjunction`: strict 2-adjunctions
  between strict 2-functors and their canonical embedding into colax adjunctions.
* `locFin1_hom_eq`, `locFin1_hom₂_eq`: uniqueness lemmas for 1- and 2-morphisms in
  `LocallyDiscrete (Fin 1)`, used in the concrete `Fin 2` colax adjunction example.
* `CategoryTheory.terminalPointColaxAdjunction`: concrete colax adjunction
  `terminalCatFunctor ⊣_c pointFin2Functor` on `Cat.{0, 0}` picking out the terminal object `1`.

## Main results

* `CategoryTheory.Pseudofunctor.map₂_associator_inv`,
  `CategoryTheory.Pseudofunctor.map₂_leftUnitor_inv`,
  `CategoryTheory.Pseudofunctor.map₂_rightUnitor_inv`: inverse-associator and inverse-unitor
  pseudofunctor coherence formulas.
* `CategoryTheory.Pseudofunctor.ColaxAdjunction.homAdjunction_left_triangle`,
  `CategoryTheory.Pseudofunctor.ColaxAdjunction.homAdjunction_right_triangle`: triangle identities
  for the induced hom-category adjunctions derived from modification naturality and swallowtail
  identities.
* `CategoryTheory.exists_nontrivial_colaxAdjunction`: concrete witness on `Cat.{0, 0}` whose
  right triangulator 2-cell is non-invertible.

## References

* J. W. Gray, *Formal Category Theory: Adjointness for 2-Categories*, Lecture Notes in
  Mathematics **391**, Springer-Verlag, Berlin, 1974, Section I.7.1,
  `doi:10.1007/bfb0061280`.
* M. C. Bunge, *Coherent extensions and relational algebras*, Trans. Amer. Math. Soc. **197**
  (1974), 355–390, `doi:10.1090/s0002-9947-1974-0344305-0`.
* R. Betti, A. Carboni, R. Street, and R. Walters, *Variation through enrichment*, J. Pure Appl.
  Algebra **29** (1983), 109–127, `doi:10.1016/0022-4049(83)90100-7`.
* N. Johnson and D. Yau, *2-Dimensional Categories*, Oxford University Press, 2021,
  `doi:10.1093/oso/9780198871378.001.0001`, ISBN `978-0-19-887137-8`.

## Tags

bicategory, pseudofunctor, colax adjunction, colax natural transformation, strict 2-adjunction
-/

public section

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory CategoryTheory.Category CategoryTheory.Bicategory
open scoped Bicategory

namespace CategoryTheory

namespace Pseudofunctor

section Helpers

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {D : Type u₃} [Bicategory.{w₃, v₃} D]

/-- Action of a pseudofunctor `F` on the inverse associator `(α_ f g h).inv`. -/
lemma map₂_associator_inv (F : B ⥤ᵖ C) {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    F.map₂ (α_ f g h).inv =
      (F.mapComp f (g ≫ h)).hom ≫ F.map f ◁ (F.mapComp g h).hom ≫
        (α_ (F.map f) (F.map g) (F.map h)).inv ≫
        (F.mapComp f g).inv ▷ F.map h ≫ (F.mapComp (f ≫ g) h).inv := by
  rw [← cancel_epi (F.map₂ (α_ f g h).hom), ← PrelaxFunctor.map₂_comp, Iso.hom_inv_id,
    PrelaxFunctor.map₂_id, F.map₂_associator]
  simp

/-- Action of a pseudofunctor `F` on the inverse left unitor `(λ_ f).inv`. -/
lemma map₂_leftUnitor_inv (F : B ⥤ᵖ C) {a b : B} (f : a ⟶ b) :
    F.map₂ (λ_ f).inv =
      (λ_ (F.map f)).inv ≫ (F.mapId a).inv ▷ F.map f ≫ (F.mapComp (𝟙 a) f).inv := by
  rw [← cancel_epi (F.map₂ (λ_ f).hom), ← PrelaxFunctor.map₂_comp, Iso.hom_inv_id,
    PrelaxFunctor.map₂_id, F.map₂_left_unitor]
  simp

/-- Action of a pseudofunctor `F` on the inverse right unitor `(ρ_ f).inv`. -/
lemma map₂_rightUnitor_inv (F : B ⥤ᵖ C) {a b : B} (f : a ⟶ b) :
    F.map₂ (ρ_ f).inv =
      (ρ_ (F.map f)).inv ≫ F.map f ◁ (F.mapId b).inv ≫ (F.mapComp f (𝟙 b)).inv := by
  rw [← cancel_epi (F.map₂ (ρ_ f).hom), ← PrelaxFunctor.map₂_comp, Iso.hom_inv_id,
    PrelaxFunctor.map₂_id, F.map₂_right_unitor]
  simp

/-- Precomposing a colax natural transformation `α : Oplax.OplaxTrans F G` with an oplax functor
`K : B ⥤ᵒᵖᴸ C` produces a colax natural transformation `K.comp F ⟶ K.comp G`. -/
@[expose] def precompOplaxTrans (K : B ⥤ᵒᵖᴸ C) {F G : C ⥤ᵒᵖᴸ D} (α : Oplax.OplaxTrans F G) :
    Oplax.OplaxTrans (K.comp F) (K.comp G) where
  app X := α.app (K.obj X)
  naturality f := α.naturality (K.map f)
  naturality_naturality θ := α.naturality_naturality (K.map₂ θ)
  naturality_id X := by
    change α.naturality (K.map (𝟙 X)) ≫
        α.app (K.obj X) ◁ (G.map₂ (K.mapId X) ≫ G.mapId (K.obj X)) =
      (F.map₂ (K.mapId X) ≫ F.mapId (K.obj X)) ▷ α.app (K.obj X) ≫
        (λ_ (α.app (K.obj X))).hom ≫ (ρ_ (α.app (K.obj X))).inv
    rw [whiskerLeft_comp, comp_whiskerRight, ← α.naturality_naturality_assoc (K.mapId X),
      Category.assoc, α.naturality_id]
  naturality_comp {X Y Z} f g := by
    change α.naturality (K.map (f ≫ g)) ≫
        α.app (K.obj X) ◁ (G.map₂ (K.mapComp f g) ≫ G.mapComp (K.map f) (K.map g)) =
      (F.map₂ (K.mapComp f g) ≫ F.mapComp (K.map f) (K.map g)) ▷ α.app (K.obj Z) ≫
        (α_ (F.map (K.map f)) (F.map (K.map g)) (α.app (K.obj Z))).hom ≫
        F.map (K.map f) ◁ α.naturality (K.map g) ≫
        (α_ (F.map (K.map f)) (α.app (K.obj Y)) (G.map (K.map g))).inv ≫
        α.naturality (K.map f) ▷ G.map (K.map g) ≫
        (α_ (α.app (K.obj X)) (G.map (K.map f)) (G.map (K.map g))).hom
    rw [whiskerLeft_comp, comp_whiskerRight, ← α.naturality_naturality_assoc (K.mapComp f g),
      Category.assoc, α.naturality_comp]

/-- Component formula for `precompOplaxTrans K α` at an object `X`. -/
@[simp]
lemma precompOplaxTrans_app (K : B ⥤ᵒᵖᴸ C) {F G : C ⥤ᵒᵖᴸ D} (α : Oplax.OplaxTrans F G) (X : B) :
    (precompOplaxTrans K α).app X = α.app (K.obj X) := rfl

/-- Postcomposing a colax natural transformation `α : Oplax.OplaxTrans F G` with a pseudofunctor
`H : C ⥤ᵖ D` produces a colax natural transformation `F.comp H.toOplax ⟶ G.comp H.toOplax` whose
2-cell component at `f` conjugates `H.map₂ (α.naturality f)` by `H.mapComp`. -/
@[expose] def postcompOplaxTrans {F G : B ⥤ᵒᵖᴸ C} (H : C ⥤ᵖ D) (α : Oplax.OplaxTrans F G) :
    Oplax.OplaxTrans (F.comp H.toOplax) (G.comp H.toOplax) where
  app X := H.map (α.app X)
  naturality {X Y} f :=
    (H.mapComp (F.map f) (α.app Y)).inv ≫ H.map₂ (α.naturality f) ≫
      (H.mapComp (α.app X) (G.map f)).hom
  naturality_naturality {X Y f g} θ := by
    have hL := H.toOplax.mapComp_naturality_left (F.map₂ θ) (α.app Y)
    have hL' :
        H.map₂ (F.map₂ θ) ▷ H.map (α.app Y) ≫ (H.mapComp (F.map g) (α.app Y)).inv =
          (H.mapComp (F.map f) (α.app Y)).inv ≫ H.map₂ (F.map₂ θ ▷ α.app Y) := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact hL.symm
    change H.map₂ (F.map₂ θ) ▷ H.map (α.app Y) ≫
        ((H.mapComp (F.map g) (α.app Y)).inv ≫ H.map₂ (α.naturality g) ≫
          (H.mapComp (α.app X) (G.map g)).hom) =
      ((H.mapComp (F.map f) (α.app Y)).inv ≫ H.map₂ (α.naturality f) ≫
          (H.mapComp (α.app X) (G.map f)).hom) ≫
        H.map (α.app X) ◁ H.map₂ (G.map₂ θ)
    rw [← Category.assoc, hL', Category.assoc, ← H.map₂_comp_assoc, α.naturality_naturality,
      H.map₂_comp_assoc, H.map₂_whisker_left, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    simp only [Category.assoc]
  naturality_id X := by
    have hR :
        (H.mapComp (α.app X) (G.map (𝟙 X))).hom ≫ H.map (α.app X) ◁ H.map₂ (G.mapId X) =
          H.map₂ (α.app X ◁ G.mapId X) ≫ (H.mapComp (α.app X) (𝟙 (G.obj X))).hom :=
      (H.toOplax.mapComp_naturality_right (α.app X) (G.mapId X)).symm
    change ((H.mapComp (F.map (𝟙 X)) (α.app X)).inv ≫ H.map₂ (α.naturality (𝟙 X)) ≫
        (H.mapComp (α.app X) (G.map (𝟙 X))).hom) ≫
        H.map (α.app X) ◁ (H.map₂ (G.mapId X) ≫ (H.mapId (G.obj X)).hom) =
      (H.map₂ (F.mapId X) ≫ (H.mapId (F.obj X)).hom) ▷ H.map (α.app X) ≫
        (λ_ (H.map (α.app X))).hom ≫ (ρ_ (H.map (α.app X))).inv
    calc
      _ = (H.mapComp (F.map (𝟙 X)) (α.app X)).inv ≫
            H.map₂ (α.naturality (𝟙 X)) ≫
            ((H.mapComp (α.app X) (G.map (𝟙 X))).hom ≫
              H.map (α.app X) ◁ H.map₂ (G.mapId X)) ≫
            H.map (α.app X) ◁ (H.mapId (G.obj X)).hom := by
            rw [whiskerLeft_comp]
            simp only [Category.assoc]
      _ = (H.mapComp (F.map (𝟙 X)) (α.app X)).inv ≫
            (H.map₂ (α.naturality (𝟙 X)) ≫ H.map₂ (α.app X ◁ G.mapId X)) ≫
            (H.mapComp (α.app X) (𝟙 (G.obj X))).hom ≫
            H.map (α.app X) ◁ (H.mapId (G.obj X)).hom := by
            rw [hR]
            simp only [Category.assoc]
      _ = (H.mapComp (F.map (𝟙 X)) (α.app X)).inv ≫
            H.map₂ (F.mapId X ▷ α.app X ≫ (λ_ (α.app X)).hom ≫ (ρ_ (α.app X)).inv) ≫
            (H.mapComp (α.app X) (𝟙 (G.obj X))).hom ≫
            H.map (α.app X) ◁ (H.mapId (G.obj X)).hom := by
            rw [← H.map₂_comp, α.naturality_id]
      _ = _ := by
            simp only [PrelaxFunctor.map₂_comp, H.map₂_whisker_right, H.map₂_left_unitor,
              H.map₂_rightUnitor_inv, comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc,
              whiskerLeft_inv_hom, Category.comp_id]
  naturality_comp {X Y Z} f g := by
    have hR :
        (H.mapComp (α.app X) (G.map (f ≫ g))).hom ≫ H.map (α.app X) ◁ H.map₂ (G.mapComp f g) =
          H.map₂ (α.app X ◁ G.mapComp f g) ≫
            (H.mapComp (α.app X) (G.map f ≫ G.map g)).hom :=
      (H.toOplax.mapComp_naturality_right (α.app X) (G.mapComp f g)).symm
    change ((H.mapComp (F.map (f ≫ g)) (α.app Z)).inv ≫ H.map₂ (α.naturality (f ≫ g)) ≫
        (H.mapComp (α.app X) (G.map (f ≫ g))).hom) ≫
        H.map (α.app X) ◁ (H.map₂ (G.mapComp f g) ≫ (H.mapComp (G.map f) (G.map g)).hom) =
      (H.map₂ (F.mapComp f g) ≫ (H.mapComp (F.map f) (F.map g)).hom) ▷ H.map (α.app Z) ≫
        (α_ (H.map (F.map f)) (H.map (F.map g)) (H.map (α.app Z))).hom ≫
        H.map (F.map f) ◁
          ((H.mapComp (F.map g) (α.app Z)).inv ≫ H.map₂ (α.naturality g) ≫
            (H.mapComp (α.app Y) (G.map g)).hom) ≫
        (α_ (H.map (F.map f)) (H.map (α.app Y)) (H.map (G.map g))).inv ≫
        ((H.mapComp (F.map f) (α.app Y)).inv ≫ H.map₂ (α.naturality f) ≫
          (H.mapComp (α.app X) (G.map f)).hom) ▷ H.map (G.map g) ≫
        (α_ (H.map (α.app X)) (H.map (G.map f)) (H.map (G.map g))).hom
    calc
      _ = (H.mapComp (F.map (f ≫ g)) (α.app Z)).inv ≫
            H.map₂ (α.naturality (f ≫ g)) ≫
            ((H.mapComp (α.app X) (G.map (f ≫ g))).hom ≫
              H.map (α.app X) ◁ H.map₂ (G.mapComp f g)) ≫
            H.map (α.app X) ◁ (H.mapComp (G.map f) (G.map g)).hom := by
            rw [whiskerLeft_comp]
            simp only [Category.assoc]
      _ = (H.mapComp (F.map (f ≫ g)) (α.app Z)).inv ≫
            (H.map₂ (α.naturality (f ≫ g)) ≫ H.map₂ (α.app X ◁ G.mapComp f g)) ≫
            (H.mapComp (α.app X) (G.map f ≫ G.map g)).hom ≫
            H.map (α.app X) ◁ (H.mapComp (G.map f) (G.map g)).hom := by
            rw [hR]
            simp only [Category.assoc]
      _ = (H.mapComp (F.map (f ≫ g)) (α.app Z)).inv ≫
            H.map₂ (F.mapComp f g ▷ α.app Z ≫ (α_ _ _ _).hom ≫
              F.map f ◁ α.naturality g ≫ (α_ _ _ _).inv ≫
              α.naturality f ▷ G.map g ≫ (α_ _ _ _).hom) ≫
            (H.mapComp (α.app X) (G.map f ≫ G.map g)).hom ≫
            H.map (α.app X) ◁ (H.mapComp (G.map f) (G.map g)).hom := by
            rw [← H.map₂_comp, α.naturality_comp]
      _ = _ := by
            simp only [PrelaxFunctor.map₂_comp, H.map₂_whisker_right, H.map₂_whisker_left,
              H.map₂_associator, H.map₂_associator_inv, comp_whiskerRight, whiskerLeft_comp,
              Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom, Category.comp_id]

/-- Component formula for `postcompOplaxTrans H α` at an object `X`. -/
@[simp]
lemma postcompOplaxTrans_app {F G : B ⥤ᵒᵖᴸ C} (H : C ⥤ᵖ D) (α : Oplax.OplaxTrans F G) (X : B) :
    (postcompOplaxTrans H α).app X = H.map (α.app X) := rfl

end Helpers

/-! ### Colax Adjunctions -/

section ColaxAdjunction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]
  {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- A *colax adjunction* `(Ψ, Φ) : (ε, η) : F ⊣_c U` between pseudofunctors `F : C ⥤ᵖ D` and
`U : D ⥤ᵖ C` (Gray 1974, Section I.7.1; Bunge 1974) consists of colax natural transformations
`unit : Id_C ⇒ U ∘ F` and `counit : F ∘ U ⇒ Id_D`, modification components
`psi A : F.map (unit.app A) ≫ counit.app (F.obj A) ⟶ 𝟙 (F.obj A)` and
`phi B : 𝟙 (U.obj B) ⟶ unit.app (U.obj B) ≫ U.map (counit.app B)` satisfying modification
naturality, and the two swallowtail identities `swallowtail_unit` and `swallowtail_counit`. -/
structure ColaxAdjunction (F : C ⥤ᵖ D) (U : D ⥤ᵖ C) where
  /-- Colax unit transformation `Id_C ⇒ U ∘ F`. -/
  unit : Oplax.OplaxTrans (Pseudofunctor.id C).toOplax (F.comp U).toOplax
  /-- Colax counit transformation `F ∘ U ⇒ Id_D`. -/
  counit : Oplax.OplaxTrans (U.comp F).toOplax (Pseudofunctor.id D).toOplax
  /-- Left triangulator component `Ψ_A : F(η_A) ≫ ε_{FA} ⟶ 𝟙_{FA}`. -/
  psi (A : C) : F.map (unit.app A) ≫ counit.app (F.obj A) ⟶ 𝟙 (F.obj A)
  /-- Modification naturality of `Ψ` on `f : A₁ ⟶ A₂`. -/
  psi_naturality {A₁ A₂ : C} (f : A₁ ⟶ A₂) :
    F.map f ◁ psi A₂ ≫ (ρ_ (F.map f)).hom =
      (α_ (F.map f) (F.map (unit.app A₂)) (counit.app (F.obj A₂))).inv ≫
        ((F.mapComp f (unit.app A₂)).inv ≫ F.map₂ (unit.naturality f) ≫
          (F.mapComp (unit.app A₁) (U.map (F.map f))).hom) ▷ counit.app (F.obj A₂) ≫
        (α_ (F.map (unit.app A₁)) (F.map (U.map (F.map f))) (counit.app (F.obj A₂))).hom ≫
        F.map (unit.app A₁) ◁ counit.naturality (F.map f) ≫
        (α_ (F.map (unit.app A₁)) (counit.app (F.obj A₁)) (F.map f)).inv ≫
        psi A₁ ▷ F.map f ≫ (λ_ (F.map f)).hom := by cat_disch
  /-- Right triangulator component `Φ_B : 𝟙_{UB} ⟶ η_{UB} ≫ U(ε_B)`. -/
  phi (B : D) : 𝟙 (U.obj B) ⟶ unit.app (U.obj B) ≫ U.map (counit.app B)
  /-- Modification naturality of `Φ` on `g : B₁ ⟶ B₂`. -/
  phi_naturality {B₁ B₂ : D} (g : B₁ ⟶ B₂) :
    (ρ_ (U.map g)).inv ≫ U.map g ◁ phi B₂ ≫
        (α_ (U.map g) (unit.app (U.obj B₂)) (U.map (counit.app B₂))).inv ≫
        unit.naturality (U.map g) ▷ U.map (counit.app B₂) ≫
        (α_ (unit.app (U.obj B₁)) (U.map (F.map (U.map g))) (U.map (counit.app B₂))).hom ≫
        unit.app (U.obj B₁) ◁ ((U.mapComp (F.map (U.map g)) (counit.app B₂)).inv ≫
          U.map₂ (counit.naturality g) ≫ (U.mapComp (counit.app B₁) g).hom) =
      (λ_ (U.map g)).inv ≫ phi B₁ ▷ U.map g ≫
        (α_ (unit.app (U.obj B₁)) (U.map (counit.app B₁)) (U.map g)).hom := by cat_disch
  /-- First swallowtail identity (on `unit.app A`). -/
  swallowtail_unit (A : C) :
    (ρ_ (unit.app A)).inv ≫ unit.app A ◁ phi (F.obj A) ≫
        (α_ (unit.app A) (unit.app (U.obj (F.obj A))) (U.map (counit.app (F.obj A)))).inv ≫
        unit.naturality (unit.app A) ▷ U.map (counit.app (F.obj A)) ≫
        (α_ (unit.app A) (U.map (F.map (unit.app A))) (U.map (counit.app (F.obj A)))).hom ≫
        unit.app A ◁ ((U.mapComp (F.map (unit.app A)) (counit.app (F.obj A))).inv ≫
          U.map₂ (psi A) ≫ (U.mapId (F.obj A)).hom) ≫
        (ρ_ (unit.app A)).hom = 𝟙 (unit.app A) := by cat_disch
  /-- Second swallowtail identity (on `counit.app B`). -/
  swallowtail_counit (B : D) :
    (λ_ (counit.app B)).inv ≫
        ((F.mapId (U.obj B)).inv ≫ F.map₂ (phi B) ≫
          (F.mapComp (unit.app (U.obj B)) (U.map (counit.app B))).hom) ▷ counit.app B ≫
        (α_ (F.map (unit.app (U.obj B))) (F.map (U.map (counit.app B))) (counit.app B)).hom ≫
        F.map (unit.app (U.obj B)) ◁ counit.naturality (counit.app B) ≫
        (α_ (F.map (unit.app (U.obj B))) (counit.app (F.obj (U.obj B))) (counit.app B)).inv ≫
        psi (U.obj B) ▷ counit.app B ≫ (λ_ (counit.app B)).hom = 𝟙 (counit.app B) := by
    cat_disch

namespace ColaxAdjunction

variable {F : C ⥤ᵖ D} {U : D ⥤ᵖ C} (adj : ColaxAdjunction F U)

/-- Reducible component `A ⟶ U.obj (F.obj A)` of `adj.unit`. -/
abbrev unitApp (A : C) : A ⟶ U.obj (F.obj A) := adj.unit.app A

/-- Reducible component `F.obj (U.obj B) ⟶ B` of `adj.counit`. -/
abbrev counitApp (B : D) : F.obj (U.obj B) ⟶ B := adj.counit.app B

/-- Reducible naturality 2-cell `f ≫ η_{A₂} ⟶ η_{A₁} ≫ U(F(f))` of `adj.unit`. -/
abbrev unitNat {A₁ A₂ : C} (f : A₁ ⟶ A₂) :
    f ≫ adj.unitApp A₂ ⟶ adj.unitApp A₁ ≫ U.map (F.map f) :=
  adj.unit.naturality f

/-- Reducible naturality 2-cell `F(U(g)) ≫ ε_{B₂} ⟶ ε_{B₁} ≫ g` of `adj.counit`. -/
abbrev counitNat {B₁ B₂ : D} (g : B₁ ⟶ B₂) :
    F.map (U.map g) ≫ adj.counitApp B₂ ⟶ adj.counitApp B₁ ≫ g :=
  adj.counit.naturality g

/-- Reducible left triangulator component `F(η_A) ≫ ε_{FA} ⟶ 𝟙_{FA}`. -/
abbrev psiApp (A : C) : F.map (adj.unitApp A) ≫ adj.counitApp (F.obj A) ⟶ 𝟙 (F.obj A) :=
  adj.psi A

/-- Reducible right triangulator component `𝟙_{UB} ⟶ η_{UB} ≫ U(ε_B)`. -/
abbrev phiApp (B : D) : 𝟙 (U.obj B) ⟶ adj.unitApp (U.obj B) ≫ U.map (adj.counitApp B) :=
  adj.phi B

/-- Induced left adjoint functor `(A ⟶ U.obj B) ⥤ (F.obj A ⟶ B)` sending `g ↦ F.map g ≫ ε_B`. -/
@[expose] def homLeftFunctor (A : C) (B : D) : (A ⟶ U.obj B) ⥤ (F.obj A ⟶ B) where
  obj g := F.map g ≫ adj.counitApp B
  map α := F.map₂ α ▷ adj.counitApp B
  map_id g := by
    have hid : F.map₂ (𝟙 g) = 𝟙 (F.map g) := (F.mapFunctor A (U.obj B)).map_id g
    rw [hid, id_whiskerRight]
  map_comp α β := by
    have hcomp : F.map₂ (α ≫ β) = F.map₂ α ≫ F.map₂ β := (F.mapFunctor A (U.obj B)).map_comp α β
    rw [hcomp, comp_whiskerRight]

/-- Object action of `adj.homLeftFunctor A B`. -/
@[simp]
lemma homLeftFunctor_obj (A : C) (B : D) (g : A ⟶ U.obj B) :
    (adj.homLeftFunctor A B).obj g = F.map g ≫ adj.counitApp B := rfl

/-- Morphism action of `adj.homLeftFunctor A B`. -/
@[simp]
lemma homLeftFunctor_map (A : C) (B : D) {g₁ g₂ : A ⟶ U.obj B} (α : g₁ ⟶ g₂) :
    (adj.homLeftFunctor A B).map α = F.map₂ α ▷ adj.counitApp B := rfl

/-- Induced right adjoint functor `(F.obj A ⟶ B) ⥤ (A ⟶ U.obj B)` sending `h ↦ η_A ≫ U.map h`. -/
@[expose] def homRightFunctor (A : C) (B : D) : (F.obj A ⟶ B) ⥤ (A ⟶ U.obj B) where
  obj h := adj.unitApp A ≫ U.map h
  map β := adj.unitApp A ◁ U.map₂ β
  map_id h := by
    have hid : U.map₂ (𝟙 h) = 𝟙 (U.map h) := (U.mapFunctor (F.obj A) B).map_id h
    rw [hid, whiskerLeft_id]
  map_comp α β := by
    have hcomp : U.map₂ (α ≫ β) = U.map₂ α ≫ U.map₂ β := (U.mapFunctor (F.obj A) B).map_comp α β
    rw [hcomp, whiskerLeft_comp]

/-- Object action of `adj.homRightFunctor A B`. -/
@[simp]
lemma homRightFunctor_obj (A : C) (B : D) (h : F.obj A ⟶ B) :
    (adj.homRightFunctor A B).obj h = adj.unitApp A ≫ U.map h := rfl

/-- Morphism action of `adj.homRightFunctor A B`. -/
@[simp]
lemma homRightFunctor_map (A : C) (B : D) {h₁ h₂ : F.obj A ⟶ B} (β : h₁ ⟶ h₂) :
    (adj.homRightFunctor A B).map β = adj.unitApp A ◁ U.map₂ β := rfl

/-- Unit natural transformation `𝟭 (A ⟶ U.obj B) ⟶ homLeftFunctor A B ⋙ homRightFunctor A B`. -/
@[expose] def homUnit (A : C) (B : D) :
    𝟭 (A ⟶ U.obj B) ⟶ adj.homLeftFunctor A B ⋙ adj.homRightFunctor A B where
  app g :=
    (ρ_ g).inv ≫ g ◁ adj.phiApp B ≫
      (α_ g (adj.unitApp (U.obj B)) (U.map (adj.counitApp B))).inv ≫
      adj.unitNat g ▷ U.map (adj.counitApp B) ≫
      (α_ (adj.unitApp A) (U.map (F.map g)) (U.map (adj.counitApp B))).hom ≫
      adj.unitApp A ◁ (U.mapComp (F.map g) (adj.counitApp B)).inv
  naturality {g₁ g₂} α := by
    dsimp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
      homLeftFunctor, homRightFunctor]
    have hnat :
        α ▷ adj.unitApp (U.obj B) ≫ adj.unitNat g₂ =
          adj.unitNat g₁ ≫ adj.unitApp A ◁ U.map₂ (F.map₂ α) :=
      adj.unit.naturality_naturality α
    have hcomp := U.toOplax.mapComp_naturality_left (F.map₂ α) (adj.counitApp B)
    have hcomp' :
        U.map₂ (F.map₂ α) ▷ U.map (adj.counitApp B) ≫
            (U.mapComp (F.map g₂) (adj.counitApp B)).inv =
          (U.mapComp (F.map g₁) (adj.counitApp B)).inv ≫
            U.map₂ (F.map₂ α ▷ adj.counitApp B) := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact hcomp.symm
    calc
      _ = (ρ_ g₁).inv ≫ g₁ ◁ adj.phiApp B ≫
            (α_ g₁ (adj.unitApp (U.obj B)) (U.map (adj.counitApp B))).inv ≫
            (α ▷ adj.unitApp (U.obj B) ≫ adj.unitNat g₂) ▷ U.map (adj.counitApp B) ≫
            (α_ (adj.unitApp A) (U.map (F.map g₂)) (U.map (adj.counitApp B))).hom ≫
            adj.unitApp A ◁ (U.mapComp (F.map g₂) (adj.counitApp B)).inv := by
            rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
              associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc]
      _ = (ρ_ g₁).inv ≫ g₁ ◁ adj.phiApp B ≫
            (α_ g₁ (adj.unitApp (U.obj B)) (U.map (adj.counitApp B))).inv ≫
            adj.unitNat g₁ ▷ U.map (adj.counitApp B) ≫
            (α_ (adj.unitApp A) (U.map (F.map g₁)) (U.map (adj.counitApp B))).hom ≫
            adj.unitApp A ◁ (U.map₂ (F.map₂ α) ▷ U.map (adj.counitApp B) ≫
              (U.mapComp (F.map g₂) (adj.counitApp B)).inv) := by
            rw [hnat]
            simp only [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
              whiskerLeft_comp]
      _ = _ := by
            rw [hcomp', whiskerLeft_comp]
            simp only [Category.assoc]

/-- Component formula for `adj.homUnit A B` at a 1-morphism `g : A ⟶ U.obj B`. -/
@[simp]
lemma homUnit_app (A : C) (B : D) (g : A ⟶ U.obj B) :
    (adj.homUnit A B).app g =
      (ρ_ g).inv ≫ g ◁ adj.phiApp B ≫
        (α_ g (adj.unitApp (U.obj B)) (U.map (adj.counitApp B))).inv ≫
        adj.unitNat g ▷ U.map (adj.counitApp B) ≫
        (α_ (adj.unitApp A) (U.map (F.map g)) (U.map (adj.counitApp B))).hom ≫
        adj.unitApp A ◁ (U.mapComp (F.map g) (adj.counitApp B)).inv := rfl

/-- Counit natural transformation `homRightFunctor A B ⋙ homLeftFunctor A B ⟶ 𝟭 (F.obj A ⟶ B)`. -/
@[expose] def homCounit (A : C) (B : D) :
    adj.homRightFunctor A B ⋙ adj.homLeftFunctor A B ⟶ 𝟭 (F.obj A ⟶ B) where
  app h :=
    (F.mapComp (adj.unitApp A) (U.map h)).hom ▷ adj.counitApp B ≫
      (α_ (F.map (adj.unitApp A)) (F.map (U.map h)) (adj.counitApp B)).hom ≫
      F.map (adj.unitApp A) ◁ adj.counitNat h ≫
      (α_ (F.map (adj.unitApp A)) (adj.counitApp (F.obj A)) h).inv ≫
      adj.psiApp A ▷ h ≫ (λ_ h).hom
  naturality {h₁ h₂} β := by
    dsimp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
      homLeftFunctor, homRightFunctor]
    have hcomp :
        F.map₂ (adj.unitApp A ◁ U.map₂ β) ≫ (F.mapComp (adj.unitApp A) (U.map h₂)).hom =
          (F.mapComp (adj.unitApp A) (U.map h₁)).hom ≫
            F.map (adj.unitApp A) ◁ F.map₂ (U.map₂ β) :=
      F.toOplax.mapComp_naturality_right (adj.unitApp A) (U.map₂ β)
    have hnat :
        F.map₂ (U.map₂ β) ▷ adj.counitApp B ≫ adj.counitNat h₂ =
          adj.counitNat h₁ ≫ adj.counitApp (F.obj A) ◁ β :=
      adj.counit.naturality_naturality β
    calc
      _ = (F.map₂ (adj.unitApp A ◁ U.map₂ β) ≫
              (F.mapComp (adj.unitApp A) (U.map h₂)).hom) ▷ adj.counitApp B ≫
            (α_ (F.map (adj.unitApp A)) (F.map (U.map h₂)) (adj.counitApp B)).hom ≫
            F.map (adj.unitApp A) ◁ adj.counitNat h₂ ≫
            (α_ (F.map (adj.unitApp A)) (adj.counitApp (F.obj A)) h₂).inv ≫
            adj.psiApp A ▷ h₂ ≫ (λ_ h₂).hom := by
            simp only [comp_whiskerRight, Category.assoc]
      _ = (F.mapComp (adj.unitApp A) (U.map h₁)).hom ▷ adj.counitApp B ≫
            (α_ (F.map (adj.unitApp A)) (F.map (U.map h₁)) (adj.counitApp B)).hom ≫
            F.map (adj.unitApp A) ◁ (F.map₂ (U.map₂ β) ▷ adj.counitApp B ≫
              adj.counitNat h₂) ≫
            (α_ (F.map (adj.unitApp A)) (adj.counitApp (F.obj A)) h₂).inv ≫
            adj.psiApp A ▷ h₂ ≫ (λ_ h₂).hom := by
            rw [hcomp]
            simp only [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
              whiskerLeft_comp]
      _ = _ := by
            rw [hnat, whiskerLeft_comp]
            simp only [Category.assoc, associator_inv_naturality_right_assoc]
            rw [whisker_exchange_assoc, leftUnitor_naturality]

/-- Component formula for `adj.homCounit A B` at a 1-morphism `h : F.obj A ⟶ B`. -/
@[simp]
lemma homCounit_app (A : C) (B : D) (h : F.obj A ⟶ B) :
    (adj.homCounit A B).app h =
      (F.mapComp (adj.unitApp A) (U.map h)).hom ▷ adj.counitApp B ≫
        (α_ (F.map (adj.unitApp A)) (F.map (U.map h)) (adj.counitApp B)).hom ≫
        F.map (adj.unitApp A) ◁ adj.counitNat h ≫
        (α_ (F.map (adj.unitApp A)) (adj.counitApp (F.obj A)) h).inv ≫
        adj.psiApp A ▷ h ≫ (λ_ h).hom := rfl

/-- Left triangle identity for `adj.homLeftFunctor A B ⊣ adj.homRightFunctor A B`. -/
lemma homAdjunction_left_triangle (A : C) (B : D) (g : A ⟶ U.obj B) :
    (adj.homLeftFunctor A B).map ((adj.homUnit A B).app g) ≫
        (adj.homCounit A B).app ((adj.homLeftFunctor A B).obj g) =
      𝟙 ((adj.homLeftFunctor A B).obj g) := by
  dsimp [homLeftFunctor, homUnit, homCounit]
  -- Step 1: Distribute `F.map₂` over `(adj.homUnit A B).app g` and collect `mapComp` factors.
  set FPhi := (F.mapId (U.obj B)).inv ≫ F.map₂ (adj.phiApp B) ≫
    (F.mapComp (adj.unitApp (U.obj B)) (U.map (adj.counitApp B))).hom
  set FNat := (F.mapComp g (adj.unitApp (U.obj B))).inv ≫ F.map₂ (adj.unitNat g) ≫
    (F.mapComp (adj.unitApp A) (U.map (F.map g))).hom
  have hmap :
      F.map₂ ((ρ_ g).inv ≫ g ◁ adj.phiApp B ≫
          (α_ g (adj.unitApp (U.obj B)) (U.map (adj.counitApp B))).inv ≫
          adj.unitNat g ▷ U.map (adj.counitApp B) ≫
          (α_ (adj.unitApp A) (U.map (F.map g)) (U.map (adj.counitApp B))).hom ≫
          adj.unitApp A ◁ (U.mapComp (F.map g) (adj.counitApp B)).inv) ≫
        (F.mapComp (adj.unitApp A) (U.map (F.map g ≫ adj.counitApp B))).hom =
      (ρ_ (F.map g)).inv ≫ F.map g ◁ FPhi ≫
        (α_ (F.map g) (F.map (adj.unitApp (U.obj B))) (F.map (U.map (adj.counitApp B)))).inv ≫
        FNat ▷ F.map (U.map (adj.counitApp B)) ≫
        (α_ (F.map (adj.unitApp A)) (F.map (U.map (F.map g)))
          (F.map (U.map (adj.counitApp B)))).hom ≫
        F.map (adj.unitApp A) ◁
          ((F.mapComp (U.map (F.map g)) (U.map (adj.counitApp B))).inv ≫
            F.map₂ (U.mapComp (F.map g) (adj.counitApp B)).inv) := by
    simp only [FPhi, FNat, PrelaxFunctor.map₂_comp, F.map₂_rightUnitor_inv, F.map₂_whisker_left,
      F.map₂_associator_inv, F.map₂_whisker_right, F.map₂_associator, whiskerLeft_comp,
      comp_whiskerRight, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  -- Step 2: Expand `adj.counitNat (F.map g ≫ adj.counitApp B)` via `naturality_comp`.
  have hcounit_comp :
      ((F.mapComp (U.map (F.map g)) (U.map (adj.counitApp B))).inv ≫
          F.map₂ (U.mapComp (F.map g) (adj.counitApp B)).inv) ▷ adj.counitApp B ≫
        adj.counitNat (F.map g ≫ adj.counitApp B) =
      (α_ (F.map (U.map (F.map g))) (F.map (U.map (adj.counitApp B))) (adj.counitApp B)).hom ≫
        F.map (U.map (F.map g)) ◁ adj.counitNat (adj.counitApp B) ≫
        (α_ (F.map (U.map (F.map g))) (adj.counitApp (F.obj (U.obj B))) (adj.counitApp B)).inv ≫
        adj.counitNat (F.map g) ▷ adj.counitApp B ≫
        (α_ (adj.counitApp (F.obj A)) (F.map g) (adj.counitApp B)).hom := by
    have hc :
        adj.counitNat (F.map g ≫ adj.counitApp B) ≫
            adj.counitApp (F.obj A) ◁ 𝟙 (F.map g ≫ adj.counitApp B) =
          (F.map₂ (U.mapComp (F.map g) (adj.counitApp B)).hom ≫
              (F.mapComp (U.map (F.map g)) (U.map (adj.counitApp B))).hom) ▷ adj.counitApp B ≫
            (α_ (F.map (U.map (F.map g))) (F.map (U.map (adj.counitApp B)))
              (adj.counitApp B)).hom ≫
            F.map (U.map (F.map g)) ◁ adj.counitNat (adj.counitApp B) ≫
            (α_ (F.map (U.map (F.map g))) (adj.counitApp (F.obj (U.obj B)))
              (adj.counitApp B)).inv ≫
            adj.counitNat (F.map g) ▷ adj.counitApp B ≫
            (α_ (adj.counitApp (F.obj A)) (F.map g) (adj.counitApp B)).hom :=
      adj.counit.naturality_comp (F.map g) (adj.counitApp B)
    rw [whiskerLeft_id, Category.comp_id] at hc
    rw [hc, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc]
    rw [← comp_whiskerRight_assoc (F.map₂ (U.mapComp (F.map g) (adj.counitApp B)).inv),
      ← PrelaxFunctor.map₂_comp, Iso.inv_hom_id, PrelaxFunctor.map₂_id, id_whiskerRight,
      Category.id_comp, Bicategory.inv_hom_whiskerRight_assoc]
  -- Step 3: Apply modification naturality of `ψ` and the second swallowtail identity.
  have hpsi :
      F.map g ◁ adj.psiApp (U.obj B) ≫ (ρ_ (F.map g)).hom =
        (α_ (F.map g) (F.map (adj.unitApp (U.obj B))) (adj.counitApp (F.obj (U.obj B)))).inv ≫
          FNat ▷ adj.counitApp (F.obj (U.obj B)) ≫
          (α_ (F.map (adj.unitApp A)) (F.map (U.map (F.map g)))
            (adj.counitApp (F.obj (U.obj B)))).hom ≫
          F.map (adj.unitApp A) ◁ adj.counitNat (F.map g) ≫
          (α_ (F.map (adj.unitApp A)) (adj.counitApp (F.obj A)) (F.map g)).inv ≫
          adj.psiApp A ▷ F.map g ≫ (λ_ (F.map g)).hom :=
    adj.psi_naturality g
  have hsw :
      (λ_ (adj.counitApp B)).inv ≫ FPhi ▷ adj.counitApp B ≫
          (α_ (F.map (adj.unitApp (U.obj B))) (F.map (U.map (adj.counitApp B)))
            (adj.counitApp B)).hom ≫
          F.map (adj.unitApp (U.obj B)) ◁ adj.counitNat (adj.counitApp B) ≫
          (α_ (F.map (adj.unitApp (U.obj B))) (adj.counitApp (F.obj (U.obj B)))
            (adj.counitApp B)).inv ≫
          adj.psiApp (U.obj B) ▷ adj.counitApp B ≫ (λ_ (adj.counitApp B)).hom =
        𝟙 (adj.counitApp B) :=
    adj.swallowtail_counit B
  calc
    _ = ((F.map₂ ((ρ_ g).inv ≫ g ◁ adj.phiApp B ≫
            (α_ g (adj.unitApp (U.obj B)) (U.map (adj.counitApp B))).inv ≫
            adj.unitNat g ▷ U.map (adj.counitApp B) ≫
            (α_ (adj.unitApp A) (U.map (F.map g)) (U.map (adj.counitApp B))).hom ≫
            adj.unitApp A ◁ (U.mapComp (F.map g) (adj.counitApp B)).inv) ≫
          (F.mapComp (adj.unitApp A) (U.map (F.map g ≫ adj.counitApp B))).hom) ▷
          adj.counitApp B) ≫
        (α_ (F.map (adj.unitApp A)) (F.map (U.map (F.map g ≫ adj.counitApp B)))
          (adj.counitApp B)).hom ≫
        F.map (adj.unitApp A) ◁ adj.counitNat (F.map g ≫ adj.counitApp B) ≫
        (α_ (F.map (adj.unitApp A)) (adj.counitApp (F.obj A))
          (F.map g ≫ adj.counitApp B)).inv ≫
        adj.psiApp A ▷ (F.map g ≫ adj.counitApp B) ≫
        (λ_ (F.map g ≫ adj.counitApp B)).hom := by
        simp only [comp_whiskerRight, Category.assoc]
    _ = 𝟙 _ ⊗≫ F.map g ◁ FPhi ▷ adj.counitApp B ⊗≫
          FNat ▷ F.map (U.map (adj.counitApp B)) ▷ adj.counitApp B ⊗≫
          F.map (adj.unitApp A) ◁
            (((F.mapComp (U.map (F.map g)) (U.map (adj.counitApp B))).inv ≫
                F.map₂ (U.mapComp (F.map g) (adj.counitApp B)).inv) ▷ adj.counitApp B ≫
              adj.counitNat (F.map g ≫ adj.counitApp B)) ⊗≫
          adj.psiApp A ▷ (F.map g ≫ adj.counitApp B) ⊗≫ 𝟙 _ := by
        rw [hmap]
        simp only [comp_whiskerRight, Category.assoc]
        bicategory
    _ = 𝟙 _ ⊗≫ F.map g ◁ FPhi ▷ adj.counitApp B ⊗≫
          (FNat ▷ (F.map (U.map (adj.counitApp B)) ≫ adj.counitApp B) ≫
            (F.map (adj.unitApp A) ≫ F.map (U.map (F.map g))) ◁
              adj.counitNat (adj.counitApp B)) ⊗≫
          F.map (adj.unitApp A) ◁ adj.counitNat (F.map g) ▷ adj.counitApp B ⊗≫
          adj.psiApp A ▷ F.map g ▷ adj.counitApp B ⊗≫ 𝟙 _ := by
        rw [hcounit_comp]
        simp only [whiskerLeft_comp]
        bicategory
    _ = 𝟙 _ ⊗≫ F.map g ◁ FPhi ▷ adj.counitApp B ⊗≫
          F.map g ◁ F.map (adj.unitApp (U.obj B)) ◁ adj.counitNat (adj.counitApp B) ⊗≫
          ((α_ (F.map g) (F.map (adj.unitApp (U.obj B)))
              (adj.counitApp (F.obj (U.obj B)))).inv ≫
            FNat ▷ adj.counitApp (F.obj (U.obj B)) ≫
            (α_ (F.map (adj.unitApp A)) (F.map (U.map (F.map g)))
              (adj.counitApp (F.obj (U.obj B)))).hom ≫
            F.map (adj.unitApp A) ◁ adj.counitNat (F.map g) ≫
            (α_ (F.map (adj.unitApp A)) (adj.counitApp (F.obj A)) (F.map g)).inv ≫
            adj.psiApp A ▷ F.map g ≫ (λ_ (F.map g)).hom) ▷ adj.counitApp B ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        simp only [comp_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ F.map g ◁
          ((λ_ (adj.counitApp B)).inv ≫ FPhi ▷ adj.counitApp B ≫
            (α_ (F.map (adj.unitApp (U.obj B))) (F.map (U.map (adj.counitApp B)))
              (adj.counitApp B)).hom ≫
            F.map (adj.unitApp (U.obj B)) ◁ adj.counitNat (adj.counitApp B) ≫
            (α_ (F.map (adj.unitApp (U.obj B))) (adj.counitApp (F.obj (U.obj B)))
              (adj.counitApp B)).inv ≫
            adj.psiApp (U.obj B) ▷ adj.counitApp B ≫ (λ_ (adj.counitApp B)).hom) ⊗≫ 𝟙 _ := by
        rw [← hpsi]
        simp only [whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = 𝟙 (F.map g ≫ adj.counitApp B) := by
        rw [hsw, whiskerLeft_id]
        bicategory

/-- Right triangle identity for `adj.homLeftFunctor A B ⊣ adj.homRightFunctor A B`. -/
lemma homAdjunction_right_triangle (A : C) (B : D) (h : F.obj A ⟶ B) :
    (adj.homUnit A B).app ((adj.homRightFunctor A B).obj h) ≫
        (adj.homRightFunctor A B).map ((adj.homCounit A B).app h) =
      𝟙 ((adj.homRightFunctor A B).obj h) := by
  dsimp [homRightFunctor, homUnit, homCounit]
  -- Step 1: Distribute `U.map₂` over `(adj.homCounit A B).app h` and collect `mapComp` factors.
  set UPsi := (U.mapComp (F.map (adj.unitApp A)) (adj.counitApp (F.obj A))).inv ≫
    U.map₂ (adj.psiApp A) ≫ (U.mapId (F.obj A)).hom
  set UNat := (U.mapComp (F.map (U.map h)) (adj.counitApp B)).inv ≫
    U.map₂ (adj.counitNat h) ≫ (U.mapComp (adj.counitApp (F.obj A)) h).hom
  have hmap :
      (U.mapComp (F.map (adj.unitApp A ≫ U.map h)) (adj.counitApp B)).inv ≫
        U.map₂ ((F.mapComp (adj.unitApp A) (U.map h)).hom ▷ adj.counitApp B ≫
          (α_ (F.map (adj.unitApp A)) (F.map (U.map h)) (adj.counitApp B)).hom ≫
          F.map (adj.unitApp A) ◁ adj.counitNat h ≫
          (α_ (F.map (adj.unitApp A)) (adj.counitApp (F.obj A)) h).inv ≫
          adj.psiApp A ▷ h ≫ (λ_ h).hom) =
      (U.map₂ (F.mapComp (adj.unitApp A) (U.map h)).hom ≫
          (U.mapComp (F.map (adj.unitApp A)) (F.map (U.map h))).hom) ▷
          U.map (adj.counitApp B) ≫
        (α_ (U.map (F.map (adj.unitApp A))) (U.map (F.map (U.map h)))
          (U.map (adj.counitApp B))).hom ≫
        U.map (F.map (adj.unitApp A)) ◁ UNat ≫
        (α_ (U.map (F.map (adj.unitApp A))) (U.map (adj.counitApp (F.obj A))) (U.map h)).inv ≫
        UPsi ▷ U.map h ≫ (λ_ (U.map h)).hom := by
    simp only [UPsi, UNat, PrelaxFunctor.map₂_comp, U.map₂_whisker_right, U.map₂_associator,
      U.map₂_whisker_left, U.map₂_associator_inv, U.map₂_left_unitor, whiskerLeft_comp,
      comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc]
  -- Step 2: Expand `adj.unitNat (adj.unitApp A ≫ U.map h)` via `naturality_comp`.
  have hunit_comp :
      adj.unitNat (adj.unitApp A ≫ U.map h) ≫
        adj.unitApp A ◁ (U.map₂ (F.mapComp (adj.unitApp A) (U.map h)).hom ≫
          (U.mapComp (F.map (adj.unitApp A)) (F.map (U.map h))).hom) =
      (α_ (adj.unitApp A) (U.map h) (adj.unitApp (U.obj B))).hom ≫
        adj.unitApp A ◁ adj.unitNat (U.map h) ≫
        (α_ (adj.unitApp A) (adj.unitApp (U.obj (F.obj A)))
          (U.map (F.map (U.map h)))).inv ≫
        adj.unitNat (adj.unitApp A) ▷ U.map (F.map (U.map h)) ≫
        (α_ (adj.unitApp A) (U.map (F.map (adj.unitApp A)))
          (U.map (F.map (U.map h)))).hom := by
    have hu :
        adj.unitNat (adj.unitApp A ≫ U.map h) ≫
            adj.unitApp A ◁ (U.map₂ (F.mapComp (adj.unitApp A) (U.map h)).hom ≫
              (U.mapComp (F.map (adj.unitApp A)) (F.map (U.map h))).hom) =
          𝟙 (adj.unitApp A ≫ U.map h) ▷ adj.unitApp (U.obj B) ≫
            (α_ (adj.unitApp A) (U.map h) (adj.unitApp (U.obj B))).hom ≫
            adj.unitApp A ◁ adj.unitNat (U.map h) ≫
            (α_ (adj.unitApp A) (adj.unitApp (U.obj (F.obj A)))
              (U.map (F.map (U.map h)))).inv ≫
            adj.unitNat (adj.unitApp A) ▷ U.map (F.map (U.map h)) ≫
            (α_ (adj.unitApp A) (U.map (F.map (adj.unitApp A)))
              (U.map (F.map (U.map h)))).hom :=
      adj.unit.naturality_comp (adj.unitApp A) (U.map h)
    rw [id_whiskerRight, Category.id_comp] at hu
    exact hu
  -- Step 3: Apply modification naturality of `φ` and the first swallowtail identity.
  have hphi :
      (ρ_ (U.map h)).inv ≫ U.map h ◁ adj.phiApp B ≫
          (α_ (U.map h) (adj.unitApp (U.obj B)) (U.map (adj.counitApp B))).inv ≫
          adj.unitNat (U.map h) ▷ U.map (adj.counitApp B) ≫
          (α_ (adj.unitApp (U.obj (F.obj A))) (U.map (F.map (U.map h)))
            (U.map (adj.counitApp B))).hom ≫
          adj.unitApp (U.obj (F.obj A)) ◁ UNat =
        (λ_ (U.map h)).inv ≫ adj.phiApp (F.obj A) ▷ U.map h ≫
          (α_ (adj.unitApp (U.obj (F.obj A))) (U.map (adj.counitApp (F.obj A)))
            (U.map h)).hom :=
    adj.phi_naturality h
  have hsw :
      (ρ_ (adj.unitApp A)).inv ≫ adj.unitApp A ◁ adj.phiApp (F.obj A) ≫
          (α_ (adj.unitApp A) (adj.unitApp (U.obj (F.obj A)))
            (U.map (adj.counitApp (F.obj A)))).inv ≫
          adj.unitNat (adj.unitApp A) ▷ U.map (adj.counitApp (F.obj A)) ≫
          (α_ (adj.unitApp A) (U.map (F.map (adj.unitApp A)))
            (U.map (adj.counitApp (F.obj A)))).hom ≫
          adj.unitApp A ◁ UPsi ≫ (ρ_ (adj.unitApp A)).hom = 𝟙 (adj.unitApp A) :=
    adj.swallowtail_unit A
  calc
    _ = (ρ_ (adj.unitApp A ≫ U.map h)).inv ≫ (adj.unitApp A ≫ U.map h) ◁ adj.phiApp B ≫
          (α_ (adj.unitApp A ≫ U.map h) (adj.unitApp (U.obj B))
            (U.map (adj.counitApp B))).inv ≫
          adj.unitNat (adj.unitApp A ≫ U.map h) ▷ U.map (adj.counitApp B) ≫
          (α_ (adj.unitApp A) (U.map (F.map (adj.unitApp A ≫ U.map h)))
            (U.map (adj.counitApp B))).hom ≫
          adj.unitApp A ◁
            ((U.mapComp (F.map (adj.unitApp A ≫ U.map h)) (adj.counitApp B)).inv ≫
              U.map₂ ((F.mapComp (adj.unitApp A) (U.map h)).hom ▷ adj.counitApp B ≫
                (α_ (F.map (adj.unitApp A)) (F.map (U.map h)) (adj.counitApp B)).hom ≫
                F.map (adj.unitApp A) ◁ adj.counitNat h ≫
                (α_ (F.map (adj.unitApp A)) (adj.counitApp (F.obj A)) h).inv ≫
                adj.psiApp A ▷ h ≫ (λ_ h).hom)) := by
        simp only [whiskerLeft_comp, Category.assoc]
    _ = 𝟙 _ ⊗≫ (adj.unitApp A ≫ U.map h) ◁ adj.phiApp B ⊗≫
          (adj.unitNat (adj.unitApp A ≫ U.map h) ≫
            adj.unitApp A ◁ (U.map₂ (F.mapComp (adj.unitApp A) (U.map h)).hom ≫
              (U.mapComp (F.map (adj.unitApp A)) (F.map (U.map h))).hom)) ▷
            U.map (adj.counitApp B) ⊗≫
          adj.unitApp A ◁ U.map (F.map (adj.unitApp A)) ◁ UNat ⊗≫
          adj.unitApp A ◁ UPsi ▷ U.map h ⊗≫ 𝟙 _ := by
        rw [hmap]
        simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
        bicategory
    _ = 𝟙 _ ⊗≫ adj.unitApp A ◁ U.map h ◁ adj.phiApp B ⊗≫
          adj.unitApp A ◁ adj.unitNat (U.map h) ▷ U.map (adj.counitApp B) ⊗≫
          (adj.unitNat (adj.unitApp A) ▷
              (U.map (F.map (U.map h)) ≫ U.map (adj.counitApp B)) ≫
            (adj.unitApp A ≫ U.map (F.map (adj.unitApp A))) ◁ UNat) ⊗≫
          adj.unitApp A ◁ UPsi ▷ U.map h ⊗≫ 𝟙 _ := by
        rw [hunit_comp]
        simp only [comp_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ adj.unitApp A ◁
          ((ρ_ (U.map h)).inv ≫ U.map h ◁ adj.phiApp B ≫
            (α_ (U.map h) (adj.unitApp (U.obj B)) (U.map (adj.counitApp B))).inv ≫
            adj.unitNat (U.map h) ▷ U.map (adj.counitApp B) ≫
            (α_ (adj.unitApp (U.obj (F.obj A))) (U.map (F.map (U.map h)))
              (U.map (adj.counitApp B))).hom ≫
            adj.unitApp (U.obj (F.obj A)) ◁ UNat) ⊗≫
          adj.unitNat (adj.unitApp A) ▷
            (U.map (adj.counitApp (F.obj A)) ≫ U.map h) ⊗≫
          adj.unitApp A ◁ UPsi ▷ U.map h ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        simp only [whiskerLeft_comp]
        bicategory
    _ = 𝟙 _ ⊗≫ ((ρ_ (adj.unitApp A)).inv ≫ adj.unitApp A ◁ adj.phiApp (F.obj A) ≫
            (α_ (adj.unitApp A) (adj.unitApp (U.obj (F.obj A)))
              (U.map (adj.counitApp (F.obj A)))).inv ≫
            adj.unitNat (adj.unitApp A) ▷ U.map (adj.counitApp (F.obj A)) ≫
            (α_ (adj.unitApp A) (U.map (F.map (adj.unitApp A)))
              (U.map (adj.counitApp (F.obj A)))).hom ≫
            adj.unitApp A ◁ UPsi ≫ (ρ_ (adj.unitApp A)).hom) ▷ U.map h ⊗≫ 𝟙 _ := by
        rw [hphi]
        simp only [whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = 𝟙 (adj.unitApp A ≫ U.map h) := by
        rw [hsw, id_whiskerRight]
        bicategory

/-- Every colax adjunction `F ⊣_c U` induces a family of ordinary hom-category adjunctions
`homLeftFunctor A B ⊣ homRightFunctor A B` between `(A ⟶ U.obj B)` and `(F.obj A ⟶ B)`. -/
@[expose] def homAdjunction (A : C) (B : D) : adj.homLeftFunctor A B ⊣ adj.homRightFunctor A B :=
  Adjunction.mkOfUnitCounit
    { unit := adj.homUnit A B
      counit := adj.homCounit A B
      left_triangle := by
        ext g
        simpa using adj.homAdjunction_left_triangle A B g
      right_triangle := by
        ext h
        simpa using adj.homAdjunction_right_triangle A B h }

end ColaxAdjunction

end ColaxAdjunction

end Pseudofunctor

/-! ### Strict 2-Adjunctions -/

namespace StrictPseudofunctor

section TwoAdjunction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] [Bicategory.Strict C]
  {D : Type u₂} [Bicategory.{w₂, v₂} D] [Bicategory.Strict D]

/-- A *strict 2-adjunction* between strict 2-functors `F : StrictPseudofunctor C D` and
`U : StrictPseudofunctor D C` consists of strict 2-natural transformations `unit` and `counit`
satisfying the two triangle equations strictly on 1-morphisms. -/
structure TwoAdjunction (F : StrictPseudofunctor C D) (U : StrictPseudofunctor D C) where
  /-- Strict 2-natural unit transformation `Id_C ⇒ U ∘ F`. -/
  unit : TwoNatTrans (StrictPseudofunctor.id C) (F.comp U)
  /-- Strict 2-natural counit transformation `F ∘ U ⇒ Id_D`. -/
  counit : TwoNatTrans (U.comp F) (StrictPseudofunctor.id D)
  /-- Strict left triangle equation `F(η_A) ≫ ε_{FA} = 𝟙_{FA}`. -/
  left_triangle (A : C) : F.map (unit.app A) ≫ counit.app (F.obj A) = 𝟙 (F.obj A)
  /-- Strict right triangle equation `η_{UB} ≫ U(ε_B) = 𝟙_{UB}`. -/
  right_triangle (B : D) : unit.app (U.obj B) ≫ U.map (counit.app B) = 𝟙 (U.obj B)

namespace TwoAdjunction

/-- Canonical embedding of a strict 2-adjunction into a colax adjunction. -/
@[expose] def toColaxAdjunction {F : StrictPseudofunctor C D} {U : StrictPseudofunctor D C}
    (adj : TwoAdjunction F U) :
    Pseudofunctor.ColaxAdjunction F.toPseudofunctor U.toPseudofunctor where
  unit :=
    { app := fun A ↦ adj.unit.app A
      naturality := fun f ↦ eqToHom (adj.unit.naturality₁ f)
      naturality_naturality := fun η ↦ adj.unit.naturality₂ η
      naturality_id := fun A ↦ by
        let u : A ⟶ U.obj (F.obj A) := adj.unit.app A
        have hu : 𝟙 A ≫ u = u ≫ U.map (F.map (𝟙 A)) := adj.unit.naturality₁ (𝟙 A)
        change eqToHom hu ≫ u ◁ (U.map₂ (F.mapId A).hom ≫ (U.mapId (F.obj A)).hom) =
          𝟙 (𝟙 A) ▷ u ≫ (λ_ u).hom ≫ (ρ_ u).inv
        simp [StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, Strict.leftUnitor_eqToIso,
          Strict.rightUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom]
      naturality_comp := fun {A₁ A₂ A₃} f g ↦ by
        let u₁ : A₁ ⟶ U.obj (F.obj A₁) := adj.unit.app A₁
        let u₂ : A₂ ⟶ U.obj (F.obj A₂) := adj.unit.app A₂
        let u₃ : A₃ ⟶ U.obj (F.obj A₃) := adj.unit.app A₃
        have hfg : (f ≫ g) ≫ u₃ = u₁ ≫ U.map (F.map (f ≫ g)) := adj.unit.naturality₁ (f ≫ g)
        have hf : f ≫ u₂ = u₁ ≫ U.map (F.map f) := adj.unit.naturality₁ f
        have hg : g ≫ u₃ = u₂ ≫ U.map (F.map g) := adj.unit.naturality₁ g
        change eqToHom hfg ≫
              u₁ ◁ (U.map₂ (F.mapComp f g).hom ≫ (U.mapComp (F.map f) (F.map g)).hom) =
            𝟙 (f ≫ g) ▷ u₃ ≫
              (α_ f g u₃).hom ≫ f ◁ eqToHom hg ≫
              (α_ f u₂ (U.map (F.map g))).inv ≫
              eqToHom hf ▷ U.map (F.map g) ≫
              (α_ u₁ (U.map (F.map f)) (U.map (F.map g))).hom
        simp [StrictPseudofunctor.mapComp_eq_eqToIso, Strict.associator_eqToIso,
          PrelaxFunctor.map₂_eqToHom] }
  counit :=
    { app := fun B ↦ adj.counit.app B
      naturality := fun g ↦ eqToHom (adj.counit.naturality₁ g)
      naturality_naturality := fun η ↦ adj.counit.naturality₂ η
      naturality_id := fun B ↦ by
        let c : F.obj (U.obj B) ⟶ B := adj.counit.app B
        have hc : F.map (U.map (𝟙 B)) ≫ c = c ≫ 𝟙 B := adj.counit.naturality₁ (𝟙 B)
        change eqToHom hc ≫ c ◁ 𝟙 (𝟙 B) =
          (F.map₂ (U.mapId B).hom ≫ (F.mapId (U.obj B)).hom) ▷ c ≫
            (λ_ c).hom ≫ (ρ_ c).inv
        simp [StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, Strict.leftUnitor_eqToIso,
          Strict.rightUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom]
      naturality_comp := fun {B₁ B₂ B₃} f g ↦ by
        let c₁ : F.obj (U.obj B₁) ⟶ B₁ := adj.counit.app B₁
        let c₂ : F.obj (U.obj B₂) ⟶ B₂ := adj.counit.app B₂
        let c₃ : F.obj (U.obj B₃) ⟶ B₃ := adj.counit.app B₃
        have hfg : F.map (U.map (f ≫ g)) ≫ c₃ = c₁ ≫ (f ≫ g) := adj.counit.naturality₁ (f ≫ g)
        have hf : F.map (U.map f) ≫ c₂ = c₁ ≫ f := adj.counit.naturality₁ f
        have hg : F.map (U.map g) ≫ c₃ = c₂ ≫ g := adj.counit.naturality₁ g
        change eqToHom hfg ≫ c₁ ◁ 𝟙 (f ≫ g) =
            (F.map₂ (U.mapComp f g).hom ≫ (F.mapComp (U.map f) (U.map g)).hom) ▷ c₃ ≫
              (α_ (F.map (U.map f)) (F.map (U.map g)) c₃).hom ≫
              F.map (U.map f) ◁ eqToHom hg ≫
              (α_ (F.map (U.map f)) c₂ g).inv ≫
              eqToHom hf ▷ g ≫
              (α_ c₁ f g).hom
        simp [StrictPseudofunctor.mapComp_eq_eqToIso, Strict.associator_eqToIso,
          PrelaxFunctor.map₂_eqToHom] }
  psi A := eqToHom (adj.left_triangle A)
  psi_naturality {A₁ A₂} f := by
    let u₁ : A₁ ⟶ U.obj (F.obj A₁) := adj.unit.app A₁
    let u₂ : A₂ ⟶ U.obj (F.obj A₂) := adj.unit.app A₂
    let c₁ : F.obj (U.obj (F.obj A₁)) ⟶ F.obj A₁ := adj.counit.app (F.obj A₁)
    let c₂ : F.obj (U.obj (F.obj A₂)) ⟶ F.obj A₂ := adj.counit.app (F.obj A₂)
    have hu : f ≫ u₂ = u₁ ≫ U.map (F.map f) := adj.unit.naturality₁ f
    have hc : F.map (U.map (F.map f)) ≫ c₂ = c₁ ≫ F.map f := adj.counit.naturality₁ (F.map f)
    have hp₁ : F.map u₁ ≫ c₁ = 𝟙 (F.obj A₁) := adj.left_triangle A₁
    have hp₂ : F.map u₂ ≫ c₂ = 𝟙 (F.obj A₂) := adj.left_triangle A₂
    change F.map f ◁ eqToHom hp₂ ≫ (ρ_ (F.map f)).hom =
        (α_ (F.map f) (F.map u₂) c₂).inv ≫
          ((F.mapComp f u₂).inv ≫ F.map₂ (eqToHom hu) ≫
            (F.mapComp u₁ (U.map (F.map f))).hom) ▷ c₂ ≫
          (α_ (F.map u₁) (F.map (U.map (F.map f))) c₂).hom ≫
          F.map u₁ ◁ eqToHom hc ≫
          (α_ (F.map u₁) c₁ (F.map f)).inv ≫
          eqToHom hp₁ ▷ F.map f ≫ (λ_ (F.map f)).hom
    simp [StrictPseudofunctor.mapComp_eq_eqToIso, Strict.associator_eqToIso,
      Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom]
  phi B := eqToHom (adj.right_triangle B).symm
  phi_naturality {B₁ B₂} g := by
    let u₁ : U.obj B₁ ⟶ U.obj (F.obj (U.obj B₁)) := adj.unit.app (U.obj B₁)
    let u₂ : U.obj B₂ ⟶ U.obj (F.obj (U.obj B₂)) := adj.unit.app (U.obj B₂)
    let c₁ : F.obj (U.obj B₁) ⟶ B₁ := adj.counit.app B₁
    let c₂ : F.obj (U.obj B₂) ⟶ B₂ := adj.counit.app B₂
    have hu : U.map g ≫ u₂ = u₁ ≫ U.map (F.map (U.map g)) := adj.unit.naturality₁ (U.map g)
    have hc : F.map (U.map g) ≫ c₂ = c₁ ≫ g := adj.counit.naturality₁ g
    have hp₁ : 𝟙 (U.obj B₁) = u₁ ≫ U.map c₁ := (adj.right_triangle B₁).symm
    have hp₂ : 𝟙 (U.obj B₂) = u₂ ≫ U.map c₂ := (adj.right_triangle B₂).symm
    change (ρ_ (U.map g)).inv ≫ U.map g ◁ eqToHom hp₂ ≫
          (α_ (U.map g) u₂ (U.map c₂)).inv ≫
          eqToHom hu ▷ U.map c₂ ≫
          (α_ u₁ (U.map (F.map (U.map g))) (U.map c₂)).hom ≫
          u₁ ◁ ((U.mapComp (F.map (U.map g)) c₂).inv ≫ U.map₂ (eqToHom hc) ≫
            (U.mapComp c₁ g).hom) =
        (λ_ (U.map g)).inv ≫ eqToHom hp₁ ▷ U.map g ≫
          (α_ u₁ (U.map c₁) (U.map g)).hom
    simp [StrictPseudofunctor.mapComp_eq_eqToIso, Strict.associator_eqToIso,
      Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom]
  swallowtail_unit A := by
    let u : A ⟶ U.obj (F.obj A) := adj.unit.app A
    let uF : U.obj (F.obj A) ⟶ U.obj (F.obj (U.obj (F.obj A))) := adj.unit.app (U.obj (F.obj A))
    let cF : F.obj (U.obj (F.obj A)) ⟶ F.obj A := adj.counit.app (F.obj A)
    have hu : u ≫ uF = u ≫ U.map (F.map u) := adj.unit.naturality₁ u
    have hp : F.map u ≫ cF = 𝟙 (F.obj A) := adj.left_triangle A
    have hq : 𝟙 (U.obj (F.obj A)) = uF ≫ U.map cF := (adj.right_triangle (F.obj A)).symm
    change (ρ_ u).inv ≫ u ◁ eqToHom hq ≫ (α_ u uF (U.map cF)).inv ≫
          eqToHom hu ▷ U.map cF ≫
          (α_ u (U.map (F.map u)) (U.map cF)).hom ≫
          u ◁ ((U.mapComp (F.map u) cF).inv ≫ U.map₂ (eqToHom hp) ≫
            (U.mapId (F.obj A)).hom) ≫
          (ρ_ u).hom = 𝟙 u
    simp [StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, StrictPseudofunctor.mapComp_eq_eqToIso,
      Strict.associator_eqToIso, Strict.rightUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom]
  swallowtail_counit B := by
    let c : F.obj (U.obj B) ⟶ B := adj.counit.app B
    let uU : U.obj B ⟶ U.obj (F.obj (U.obj B)) := adj.unit.app (U.obj B)
    let cU : F.obj (U.obj (F.obj (U.obj B))) ⟶ F.obj (U.obj B) := adj.counit.app (F.obj (U.obj B))
    have hc : F.map (U.map c) ≫ c = cU ≫ c := adj.counit.naturality₁ c
    have hp : F.map uU ≫ cU = 𝟙 (F.obj (U.obj B)) := adj.left_triangle (U.obj B)
    have hq : 𝟙 (U.obj B) = uU ≫ U.map c := (adj.right_triangle B).symm
    change (λ_ c).inv ≫
          ((F.mapId (U.obj B)).inv ≫ F.map₂ (eqToHom hq) ≫
            (F.mapComp uU (U.map c)).hom) ▷ c ≫
          (α_ (F.map uU) (F.map (U.map c)) c).hom ≫
          F.map uU ◁ eqToHom hc ≫
          (α_ (F.map uU) cU c).inv ≫
          eqToHom hp ▷ c ≫ (λ_ c).hom = 𝟙 c
    simp [StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, StrictPseudofunctor.mapComp_eq_eqToIso,
      Strict.associator_eqToIso, Strict.leftUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom]

end TwoAdjunction

end TwoAdjunction

end StrictPseudofunctor

/-! ### Non-Degenerate Colax Adjunction Witness on `Cat.{0, 0}` -/

section CatWitness

/-- Terminal strict 2-functor `! : Cat.{0, 0} → LocallyDiscrete (Fin 1)`. -/
abbrev terminalCatFunctor : StrictPseudofunctor Cat.{0, 0} (LocallyDiscrete (Fin 1)) :=
  StrictPseudofunctor.mk'
    { obj := fun _ ↦ LocallyDiscrete.mk (0 : Fin 1)
      map := fun _ ↦ 𝟙 (LocallyDiscrete.mk (0 : Fin 1))
      map₂ := fun _ ↦ 𝟙 (𝟙 (LocallyDiscrete.mk (0 : Fin 1)))
      map₂_id := fun _ ↦ rfl
      map₂_comp := fun _ _ ↦ (Category.id_comp _).symm
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ (Strict.id_comp _).symm
      map₂_whisker_left := by intro _ _ _ _ _ _ _; simp
      map₂_whisker_right := by intro _ _ _ _ _ _ _; simp
      map₂_left_unitor := by intro _ _ _; simp [Strict.leftUnitor_eqToIso]
      map₂_right_unitor := by intro _ _ _; simp [Strict.rightUnitor_eqToIso]
      map₂_associator := by intro _ _ _ _ _ _ _; simp [Strict.associator_eqToIso] }

/-- Strict 2-functor `LocallyDiscrete (Fin 1) → Cat.{0, 0}` picking out the ordinal category
`Cat.of (Fin 2)`. -/
abbrev pointFin2Functor : StrictPseudofunctor (LocallyDiscrete (Fin 1)) Cat.{0, 0} :=
  StrictPseudofunctor.mk'
    { obj := fun _ ↦ Cat.of (Fin 2)
      map := fun _ ↦ 𝟙 (Cat.of (Fin 2))
      map₂ := fun _ ↦ 𝟙 (𝟙 (Cat.of (Fin 2)))
      map₂_id := fun _ ↦ rfl
      map₂_comp := fun _ _ ↦ (Category.id_comp _).symm
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ (Strict.id_comp _).symm
      map₂_whisker_left := by intro _ _ _ _ _ _ _; simp
      map₂_whisker_right := by intro _ _ _ _ _ _ _; simp
      map₂_left_unitor := by intro _ _ _; simp [Strict.leftUnitor_eqToIso]
      map₂_right_unitor := by intro _ _ _; simp [Strict.rightUnitor_eqToIso]
      map₂_associator := by intro _ _ _ _ _ _ _; simp [Strict.associator_eqToIso] }

/-- Constant-at-`1` functor `X ⟶ Cat.of (Fin 2)` picking out the terminal object `1 : Fin 2`. -/
abbrev termUnitApp (X : Cat.{0, 0}) : X ⟶ Cat.of (Fin 2) :=
  Cat.Hom.ofFunctor ((Functor.const X).obj (1 : Fin 2))

/-- Unique 1-morphism `LocallyDiscrete.mk 0 ⟶ b` in `LocallyDiscrete (Fin 1)`. -/
abbrev termCounitApp (b : LocallyDiscrete (Fin 1)) :
    LocallyDiscrete.mk (0 : Fin 1) ⟶ b :=
  (homOfLE (Nat.zero_le b.as)).toLoc

/-- Every hom-set in the ordinal category `Fin 2` has at most one morphism. -/
lemma fin2_hom_subsingleton' (x y : Fin 2) : Subsingleton (x ⟶ y) :=
  inferInstance

/-- Any two 1-morphisms in `LocallyDiscrete (Fin 1)` with common endpoints are equal. -/
lemma locFin1_hom_eq {a b : LocallyDiscrete (Fin 1)} (f g : a ⟶ b) : f = g :=
  Discrete.ext (Subsingleton.elim f.as g.as)

/-- Any two 2-morphisms in `LocallyDiscrete (Fin 1)` with common boundaries are equal. -/
lemma locFin1_hom₂_eq {a b : LocallyDiscrete (Fin 1)} {f g : a ⟶ b} (α β : f ⟶ g) : α = β :=
  Subsingleton.elim α β

/-- Concrete colax adjunction `terminalCatFunctor ⊣_c pointFin2Functor` corresponding to the
terminal object `1 : Fin 2`, whose right triangulator `Φ` has non-invertible component `0 ≤ 1`. -/
@[expose] def terminalPointColaxAdjunction :
    Pseudofunctor.ColaxAdjunction
      terminalCatFunctor.toPseudofunctor pointFin2Functor.toPseudofunctor where
  unit :=
    { app := termUnitApp
      naturality := fun _ ↦
        Cat.Hom₂.ofNatTrans
          { app := fun _ ↦ 𝟙 (1 : Fin 2)
            naturality := fun _ _ _ ↦ (fin2_hom_subsingleton' _ _).elim _ _ }
      naturality_naturality := fun _ ↦ by
        dsimp [Pseudofunctor.comp, pointFin2Functor, terminalCatFunctor]
        ext x
        exact (fin2_hom_subsingleton' _ _).elim _ _
      naturality_id := fun _ ↦ by
        dsimp [Pseudofunctor.comp, pointFin2Functor, terminalCatFunctor]
        ext x
        exact (fin2_hom_subsingleton' _ _).elim _ _
      naturality_comp := fun _ _ ↦ by
        dsimp [Pseudofunctor.comp, pointFin2Functor, terminalCatFunctor]
        ext x
        exact (fin2_hom_subsingleton' _ _).elim _ _ }
  counit :=
    { app := termCounitApp
      naturality := fun _ ↦ eqToHom (locFin1_hom_eq _ _)
      naturality_naturality := fun _ ↦ locFin1_hom₂_eq _ _
      naturality_id := fun _ ↦ locFin1_hom₂_eq _ _
      naturality_comp := fun _ _ ↦ locFin1_hom₂_eq _ _ }
  psi _ := eqToHom (locFin1_hom_eq _ _)
  psi_naturality _ := locFin1_hom₂_eq _ _
  phi _ :=
    Cat.Hom₂.ofNatTrans
      { app := fun (i : Fin 2) ↦ (homOfLE (Fin.le_last i) : i ⟶ (1 : Fin 2))
        naturality := fun _ _ _ ↦ (fin2_hom_subsingleton' _ _).elim _ _ }
  phi_naturality _ := by
    dsimp [Pseudofunctor.comp, pointFin2Functor, terminalCatFunctor]
    ext x
    exact (fin2_hom_subsingleton' _ _).elim _ _
  swallowtail_unit _ := by
    dsimp [Pseudofunctor.comp, pointFin2Functor, terminalCatFunctor]
    ext x
    exact (fin2_hom_subsingleton' _ _).elim _ _
  swallowtail_counit _ := locFin1_hom₂_eq _ _

/-- Associated to `Cat.{0, 0}`, there exists a colax adjunction whose right triangulator 2-cell is
not an isomorphism (witnessing that colax adjunctions strictly generalize biadjunctions and strict
2-adjunctions). -/
theorem exists_nontrivial_colaxAdjunction :
    ∃ (F : Cat.{0, 0} ⥤ᵖ LocallyDiscrete (Fin 1))
      (U : LocallyDiscrete (Fin 1) ⥤ᵖ Cat.{0, 0})
      (adj : Pseudofunctor.ColaxAdjunction F U)
      (b : LocallyDiscrete (Fin 1)), ¬ IsIso (adj.phi b) := by
  refine ⟨terminalCatFunctor.toPseudofunctor, pointFin2Functor.toPseudofunctor,
    terminalPointColaxAdjunction, LocallyDiscrete.mk (0 : Fin 1), ?_⟩
  rintro ⟨⟨inv₂, _, _⟩⟩
  have h10 : (1 : Fin 2) ⟶ (0 : Fin 2) := inv₂.toNatTrans.app (0 : Fin 2)
  exact Nat.not_succ_le_zero 0 (leOfHom h10)

end CatWitness

end CategoryTheory
