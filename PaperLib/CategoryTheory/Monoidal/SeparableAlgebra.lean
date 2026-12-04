module

public import PaperLib.CategoryTheory.Monoidal.FrobeniusMonoid
public import Mathlib.Algebra.DualNumber
public import Mathlib.CategoryTheory.Monoidal.Bimod
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic
public import TauCeti.CategoryTheory.Semisimple.Basic

import TauCeti.CategoryTheory.Semisimple.Split

/-!
# Separable Algebras in Monoidal Categories

This module develops the theory of separable internal monoid (algebra) objects in an arbitrary
monoidal category `C`, without braiding or symmetry assumptions:

- Separable splittings (`PaperLib.CategoryTheory.SeparableSplitting`), Casimir elements
  (`PaperLib.CategoryTheory.CasimirElement`), and the separability predicate
  (`PaperLib.CategoryTheory.IsSeparableMonObj`), together with separability of the monoidal unit
  (`PaperLib.CategoryTheory.SeparableSplitting.unit`,
  `PaperLib.CategoryTheory.instIsSeparableMonObjUnit`) and invariance under monoid isomorphisms
  (`PaperLib.CategoryTheory.SeparableSplitting.ofIso`,
  `PaperLib.CategoryTheory.IsSeparableMonObj.of_iso`,
  `PaperLib.CategoryTheory.isSeparableMonObj_iff_of_iso`).
- Equivalence between separable splittings, Casimir elements, and bimodule sections of
  multiplication (`PaperLib.CategoryTheory.separableSplittingEquivCasimir`,
  `PaperLib.CategoryTheory.IsSeparableMonObj.casimirElement`,
  `PaperLib.CategoryTheory.isSeparableMonObj_iff_nonempty_casimirElement`,
  `PaperLib.CategoryTheory.Bimod.freeUnit`, `PaperLib.CategoryTheory.Bimod.mulHom`,
  `PaperLib.CategoryTheory.SeparableSplitting.equivSplitEpiMulHom`,
  `PaperLib.CategoryTheory.isSeparableMonObj_iff_isSplitEpi_mulHom`).
- Categorical Maschke theory for left modules over a separable monoid object (`Mod C A`):
  natural split-monomorphism embedding into free modules
  (`PaperLib.CategoryTheory.CasimirElement.modSection`,
  `PaperLib.CategoryTheory.CasimirElement.modSection_freeModDesc_id`,
  `PaperLib.CategoryTheory.CasimirElement.modSection_counit_app`,
  `PaperLib.CategoryTheory.CasimirElement.instIsSplitMonoModSection`,
  `PaperLib.CategoryTheory.CasimirElement.modRetractFree`,
  `PaperLib.CategoryTheory.CasimirElement.unitToForgetFree`,
  `PaperLib.CategoryTheory.CasimirElement.unitToForgetFree_comp_counit`), Maschke lifting of split
  monomorphisms and epimorphisms (`PaperLib.CategoryTheory.Mod.instPreservesMonomorphismsForget`,
  `PaperLib.CategoryTheory.Mod.isSplitMono_of_forget`,
  `PaperLib.CategoryTheory.Mod.isSplitEpi_of_forget`,
  `PaperLib.CategoryTheory.Mod.splitMonoCategory`,
  `PaperLib.CategoryTheory.Mod.splitEpiCategory`), relative projectivity
  (`PaperLib.CategoryTheory.Mod.projective_of_forget`), and inheritance of finite semisimplicity
  (`PaperLib.CategoryTheory.Mod.isFiniteSemisimpleCategory`).
- Nontrivial positive and negative separation witnesses in `ModuleCat R` over any nontrivial
  commutative ring `R`: separability of `R × R`
  (`PaperLib.ModuleCat.monObjOfAlgebra_one_hom`, `PaperLib.ModuleCat.monObjOfAlgebra_mul_hom`,
  `PaperLib.CategoryTheory.prodCasimirElement`, `PaperLib.CategoryTheory.isSeparableMonObj_prod`,
  `PaperLib.CategoryTheory.exists_nontrivial_isSeparableMonObj`) and non-separability of
  `DualNumber R` (`PaperLib.CategoryTheory.not_isSeparableMonObj_dualNumber`,
  `PaperLib.CategoryTheory.exists_nontrivial_not_isSeparableMonObj`).

## Main declarations

- `PaperLib.CategoryTheory.SeparableSplitting`, `PaperLib.CategoryTheory.CasimirElement`,
  `PaperLib.CategoryTheory.IsSeparableMonObj`: separable splittings, Casimir elements, and
  separability of internal monoid objects.
- `PaperLib.CategoryTheory.separableSplittingEquivCasimir`,
  `PaperLib.CategoryTheory.isSeparableMonObj_iff_isSplitEpi_mulHom`: bijection with Casimir
  elements and characterization via split epimorphy of `PaperLib.CategoryTheory.Bimod.mulHom`.
- `PaperLib.CategoryTheory.CasimirElement.modSection`,
  `PaperLib.CategoryTheory.CasimirElement.unitToForgetFree`,
  `PaperLib.CategoryTheory.Mod.splitMonoCategory`,
  `PaperLib.CategoryTheory.Mod.splitEpiCategory`,
  `PaperLib.CategoryTheory.Mod.projective_of_forget`,
  `PaperLib.CategoryTheory.Mod.isFiniteSemisimpleCategory`: categorical Maschke theorem and finite
  semisimplicity of `Mod C A`.
- `PaperLib.CategoryTheory.isSeparableMonObj_prod`,
  `PaperLib.CategoryTheory.not_isSeparableMonObj_dualNumber`,
  `PaperLib.CategoryTheory.exists_nontrivial_isSeparableMonObj`,
  `PaperLib.CategoryTheory.exists_nontrivial_not_isSeparableMonObj`: positive and negative
  separation witnesses in `ModuleCat R`.
-/

public section

universe v u

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open MonoidalCategory MonObj
open scoped MonObj ModObj

section Definitions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A separable splitting of an internal monoid object $A$ in a monoidal category $C$ is a
right-inverse morphism $\sigma : A \to A \otimes A$ to multiplication $\mu_A$ that is left and
right $A$-linear from the regular bimodule $A$ to the free bimodule $A \otimes A$. -/
@[ext]
structure SeparableSplitting (A : C) [MonObj A] where
  /-- The underlying bimodule section $A \to A \otimes A$ of multiplication. -/
  section_ : A ⟶ A ⊗ A
  /-- Composing the section with multiplication yields the identity on $A$. -/
  section_mul : section_ ≫ μ[A] = 𝟙 A := by cat_disch
  /-- Left $A$-linearity of the section. -/
  mul_section_left : μ[A] ≫ section_ = A ◁ section_ ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by cat_disch
  /-- Right $A$-linearity of the section. -/
  mul_section_right : μ[A] ≫ section_ = section_ ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] := by cat_disch

attribute [reassoc (attr := simp)] SeparableSplitting.section_mul
attribute [reassoc] SeparableSplitting.mul_section_left SeparableSplitting.mul_section_right

/-- A Casimir (separability) element of an internal monoid object $A$ in a monoidal category $C$ is
a morphism $c : \mathbf{1}_C \to A \otimes A$ lifting the unit $\eta_A : \mathbf{1}_C \to A$ along
multiplication $\mu_A$ and commuting with the left and right multiplication actions of $A$. -/
@[ext]
structure CasimirElement (A : C) [MonObj A] where
  /-- The underlying separability morphism $\mathbf{1}_C \to A \otimes A$. -/
  casimir : 𝟙_ C ⟶ A ⊗ A
  /-- Composing the Casimir element with multiplication recovers the unit $\eta_A$. -/
  casimir_mul : casimir ≫ μ[A] = η[A] := by cat_disch
  /-- Centrality ($A$-invariance) of the Casimir element in $A \otimes A$. -/
  comm :
    (ρ_ A).inv ≫ A ◁ casimir ≫ (α_ A A A).inv ≫ μ[A] ▷ A =
      (λ_ A).inv ≫ casimir ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] := by cat_disch

attribute [reassoc (attr := simp)] CasimirElement.casimir_mul
attribute [reassoc] CasimirElement.comm

/-- An internal monoid object $A$ in a monoidal category $C$ is separable if its multiplication
admits a separable $A$-$A$-bimodule splitting. -/
class IsSeparableMonObj (A : C) [MonObj A] : Prop where
  /-- Existence of a separable splitting of multiplication on $A$. -/
  nonempty_splitting : Nonempty (SeparableSplitting A)

/-- Unfolding equivalence characterizing `IsSeparableMonObj A` by nonemptiness of
`SeparableSplitting A`. -/
@[grind =]
theorem isSeparableMonObj_iff {A : C} [MonObj A] :
    IsSeparableMonObj A ↔ Nonempty (SeparableSplitting A) :=
  ⟨fun h ↦ h.nonempty_splitting, fun h ↦ ⟨h⟩⟩

/-- Propositional equality characterizing `IsSeparableMonObj A`. -/
theorem isSeparableMonObj_def (A : C) [MonObj A] :
    IsSeparableMonObj A = Nonempty (SeparableSplitting A) :=
  propext isSeparableMonObj_iff

/-- An arbitrarily chosen separable splitting of a separable internal monoid object $A$. -/
@[expose]
noncomputable def IsSeparableMonObj.splitting (A : C) [MonObj A] [h : IsSeparableMonObj A] :
    SeparableSplitting A :=
  h.nonempty_splitting.some

/-- The canonical separable splitting of the monoidal unit $\mathbf{1}_C$ given by the inverse left
unitor. -/
@[expose, simps]
def SeparableSplitting.unit : SeparableSplitting (𝟙_ C) where
  section_ := (λ_ (𝟙_ C)).inv
  section_mul := by simp
  mul_section_left := by
    change (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv =
      𝟙_ C ◁ (λ_ (𝟙_ C)).inv ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).hom ▷ 𝟙_ C
    monoidal_coherence
  mul_section_right := by
    change (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv =
      (λ_ (𝟙_ C)).inv ▷ 𝟙_ C ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).hom
    monoidal_coherence

/-- The monoidal unit $\mathbf{1}_C$ is a separable internal monoid object. -/
instance instIsSeparableMonObjUnit : IsSeparableMonObj (𝟙_ C) :=
  ⟨⟨SeparableSplitting.unit⟩⟩

/-- Transport a separable splitting along an isomorphism of internal monoid objects. -/
@[expose, simps]
def SeparableSplitting.ofIso {A B : C} [MonObj A] [MonObj B] (s : SeparableSplitting A)
    (e : A ≅ B) [IsMonHom e.hom] : SeparableSplitting B where
  section_ := e.inv ≫ s.section_ ≫ (e.hom ⊗ₘ e.hom)
  section_mul := by
    rw [Category.assoc, Category.assoc, ← IsMonHom.mul_hom, s.section_mul_assoc, e.inv_hom_id]
  mul_section_left := by
    rw [IsMonHom.mul_hom_assoc, s.mul_section_left_assoc]
    have h1 : (e.inv ⊗ₘ e.inv) ≫ A ◁ s.section_ =
        B ◁ (e.inv ≫ s.section_) ≫ e.inv ▷ (A ⊗ A) := by
      rw [tensorHom_def', Category.assoc, ← whisker_exchange, ← whiskerLeft_comp_assoc]
    have hmul : μ[A] ▷ A ≫ (e.hom ⊗ₘ e.hom) =
        ((e.hom ⊗ₘ e.hom) ⊗ₘ e.hom) ≫ μ[B] ▷ B := by
      simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
        IsMonHom.mul_hom]
    rw [reassoc_of% h1, hmul, ← associator_inv_naturality_assoc, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, e.inv_hom_id, Category.id_comp, id_tensorHom,
      ← whiskerLeft_comp_assoc, Category.assoc]
  mul_section_right := by
    rw [IsMonHom.mul_hom_assoc, s.mul_section_right_assoc]
    have h1 : (e.inv ⊗ₘ e.inv) ≫ s.section_ ▷ A =
        (e.inv ≫ s.section_) ▷ B ≫ (A ⊗ A) ◁ e.inv := by
      rw [tensorHom_def, Category.assoc, whisker_exchange, ← comp_whiskerRight_assoc]
    have hmul : A ◁ μ[A] ≫ (e.hom ⊗ₘ e.hom) =
        (e.hom ⊗ₘ (e.hom ⊗ₘ e.hom)) ≫ B ◁ μ[B] := by
      simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
        IsMonHom.mul_hom]
    rw [reassoc_of% h1, hmul, ← associator_naturality_assoc, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, e.inv_hom_id, Category.id_comp, tensorHom_id,
      ← comp_whiskerRight_assoc, Category.assoc]

/-- Separability of internal monoid objects transfers along monoid object isomorphisms. -/
theorem IsSeparableMonObj.of_iso {A B : C} [MonObj A] [MonObj B] (e : A ≅ B) [IsMonHom e.hom]
    [h : IsSeparableMonObj A] : IsSeparableMonObj B :=
  ⟨h.nonempty_splitting.map fun s ↦ s.ofIso e⟩

/-- Isomorphic internal monoid objects are simultaneously separable or non-separable. -/
theorem isSeparableMonObj_iff_of_iso {A B : C} [MonObj A] [MonObj B] (e : A ≅ B)
    [IsMonHom e.hom] : IsSeparableMonObj A ↔ IsSeparableMonObj B :=
  have : IsMonHom e.symm.hom := inferInstanceAs (IsMonHom e.inv)
  ⟨fun ⟨⟨s⟩⟩ ↦ ⟨⟨s.ofIso e⟩⟩, fun ⟨⟨s⟩⟩ ↦ ⟨⟨s.ofIso e.symm⟩⟩⟩

end Definitions

section CasimirAndBimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

private lemma casimir_section_left_coherence {A : C} (x : 𝟙_ C ⟶ A ⊗ A) :
    (ρ_ (A ⊗ A)).inv ≫ (A ⊗ A) ◁ x ≫ (α_ (A ⊗ A) A A).inv ≫ (α_ A A A).hom ▷ A =
      A ◁ (ρ_ A).inv ≫ A ◁ (A ◁ x) ≫ A ◁ (α_ A A A).inv ≫ (α_ A (A ⊗ A) A).inv := by
  monoidal

private lemma casimir_section_right_coherence {A : C} (x : 𝟙_ C ⟶ A ⊗ A) :
    (λ_ (A ⊗ A)).inv ≫ x ▷ (A ⊗ A) ≫ (α_ A A (A ⊗ A)).hom ≫ A ◁ (α_ A A A).inv =
      (λ_ A).inv ▷ A ≫ (x ▷ A) ▷ A ≫ (α_ A A A).hom ▷ A ≫ (α_ A (A ⊗ A) A).hom := by
  monoidal

/-- Explicit equivalence between separable splittings $\sigma : A \to A \otimes A$ and Casimir
elements $c : \mathbf{1}_C \to A \otimes A$ of an internal monoid object $A$. -/
@[expose]
def separableSplittingEquivCasimir (A : C) [MonObj A] :
    SeparableSplitting A ≃ CasimirElement A where
  toFun s :=
    { casimir := η[A] ≫ s.section_
      casimir_mul := by rw [Category.assoc, s.section_mul, Category.comp_id]
      comm := by
        rw [whiskerLeft_comp_assoc, ← s.mul_section_left, MonObj.mul_one_assoc,
          Iso.inv_hom_id_assoc,
          comp_whiskerRight_assoc, ← s.mul_section_right, MonObj.one_mul_assoc,
          Iso.inv_hom_id_assoc] }
  invFun c :=
    { section_ := (ρ_ A).inv ≫ A ◁ c.casimir ≫ (α_ A A A).inv ≫ μ[A] ▷ A
      section_mul := by
        rw [Category.assoc, Category.assoc, Category.assoc, ← MonObj.mul_assoc_flip,
          ← whiskerLeft_comp_assoc, c.casimir_mul, MonObj.mul_one, Iso.inv_hom_id]
      mul_section_left := by
        rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
          associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.mul_assoc,
          comp_whiskerRight, comp_whiskerRight]
        simp only [whiskerLeft_comp, Category.assoc]
        rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight,
          reassoc_of% (casimir_section_left_coherence c.casimir), comp_whiskerRight]
      mul_section_right := by
        rw [c.comm]
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
          associator_naturality_right_assoc, ← whiskerLeft_comp, MonObj.mul_assoc_flip,
          whiskerLeft_comp, whiskerLeft_comp]
        simp only [comp_whiskerRight, Category.assoc]
        rw [associator_naturality_middle_assoc, ← whiskerLeft_comp,
          reassoc_of% (casimir_section_right_coherence c.casimir), whiskerLeft_comp] }
  left_inv s := by
    ext
    dsimp only
    rw [whiskerLeft_comp_assoc, ← s.mul_section_left, MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]
  right_inv c := by
    ext
    dsimp only
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.one_mul]
    monoidal

/-- The Casimir element attached to a separable splitting `s` has underlying morphism
`η[A] ≫ s.section_`. -/
@[simp]
theorem separableSplittingEquivCasimir_apply_casimir {A : C} [MonObj A] (s : SeparableSplitting A) :
    (separableSplittingEquivCasimir A s).casimir = η[A] ≫ s.section_ :=
  rfl

/-- The separable splitting attached to a Casimir element `c` has underlying section
`(ρ_ A).inv ≫ A ◁ c.casimir ≫ (α_ A A A).inv ≫ μ[A] ▷ A`. -/
@[simp]
theorem separableSplittingEquivCasimir_symm_apply_section {A : C} [MonObj A]
    (c : CasimirElement A) :
    ((separableSplittingEquivCasimir A).symm c).section_ =
      (ρ_ A).inv ≫ A ◁ c.casimir ≫ (α_ A A A).inv ≫ μ[A] ▷ A :=
  rfl

/-- An arbitrarily chosen Casimir element of a separable internal monoid object $A$. -/
@[expose]
noncomputable def IsSeparableMonObj.casimirElement (A : C) [MonObj A] [IsSeparableMonObj A] :
    CasimirElement A :=
  separableSplittingEquivCasimir A (IsSeparableMonObj.splitting A)

/-- An internal monoid object $A$ is separable if and only if it admits a Casimir element. -/
theorem isSeparableMonObj_iff_nonempty_casimirElement {A : C} [MonObj A] :
    IsSeparableMonObj A ↔ Nonempty (CasimirElement A) :=
  isSeparableMonObj_iff.trans (separableSplittingEquivCasimir A).nonempty_congr

/-- The free $A$-$A$-bimodule $A \otimes A$ on the monoidal unit, with outer left and right
multiplication actions. -/
@[expose, simps]
def Bimod.freeUnit (A : Mon C) : _root_.Bimod A A where
  X := A.X ⊗ A.X
  actLeft := (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X
  one_actLeft := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.one_mul]
    monoidal
  left_assoc := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.mul_assoc]
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_middle_assoc, pentagon_hom_inv_inv_inv_hom_assoc]
  actRight := (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X]
  actRight_one := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, MonObj.mul_one]
    monoidal
  right_assoc := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, MonObj.mul_assoc_flip]
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc,
      associator_naturality_middle_assoc]
    monoidal
  middle_assoc := by
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange]
    monoidal

/-- Multiplication $\mu_A : A \otimes A \to A$ as a morphism of $A$-$A$-bimodules from the free
bimodule $A \otimes A$ to the regular bimodule $A$. -/
@[expose, simps]
def Bimod.mulHom (A : Mon C) : Bimod.freeUnit A ⟶ _root_.Bimod.regular A where
  hom := μ[A.X]
  left_act_hom := by
    dsimp only [Bimod.freeUnit, _root_.Bimod.regular]
    rw [Category.assoc, ← MonObj.mul_assoc_flip]
  right_act_hom := by
    dsimp only [Bimod.freeUnit, _root_.Bimod.regular]
    rw [Category.assoc, ← MonObj.mul_assoc]

/-- Separable splittings of $A$ correspond bijectively to `Bimod`-sections (`SplitEpi` structures)
of the multiplication bimodule morphism `Bimod.mulHom A`. -/
@[expose, simps!]
def SeparableSplitting.equivSplitEpiMulHom (A : Mon C) :
    SeparableSplitting A.X ≃ SplitEpi (Bimod.mulHom A) where
  toFun s :=
    { section_ :=
        { hom := s.section_
          left_act_hom := by
            dsimp only [Bimod.freeUnit, _root_.Bimod.regular]
            exact s.mul_section_left
          right_act_hom := by
            dsimp only [Bimod.freeUnit, _root_.Bimod.regular]
            exact s.mul_section_right }
      id := by ext; exact s.section_mul }
  invFun se :=
    { section_ := se.section_.hom
      section_mul := congrArg _root_.Bimod.Hom.hom se.id
      mul_section_left := by
        have h := se.section_.left_act_hom
        dsimp only [Bimod.freeUnit, _root_.Bimod.regular] at h
        exact h
      mul_section_right := by
        have h := se.section_.right_act_hom
        dsimp only [Bimod.freeUnit, _root_.Bimod.regular] at h
        exact h }
  left_inv _ := rfl
  right_inv _ := rfl

/-- An internal monoid object `A` is separable if and only if its multiplication morphism
`Bimod.mulHom A : Bimod.freeUnit A ⟶ Bimod.regular A` is a split epimorphism in `Bimod A A`. -/
theorem isSeparableMonObj_iff_isSplitEpi_mulHom (A : Mon C) :
    IsSeparableMonObj A.X ↔ IsSplitEpi (Bimod.mulHom A) :=
  isSeparableMonObj_iff.trans <|
    (SeparableSplitting.equivSplitEpiMulHom A).nonempty_congr.trans
      ⟨fun h ↦ ⟨h⟩, fun h ↦ h.exists_splitEpi⟩

end CasimirAndBimod

section MaschkeCoherence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C}

private lemma modSection_lhs_coherence (x : 𝟙_ C ⟶ A ⊗ A) (X : C) :
    (λ_ (A ⊗ X)).inv ≫ x ▷ (A ⊗ X) ≫ (α_ A A (A ⊗ X)).hom ≫ A ◁ (α_ A A X).inv =
      (λ_ A).inv ▷ X ≫ (x ▷ A) ▷ X ≫ (α_ A A A).hom ▷ X ≫ (α_ A (A ⊗ A) X).hom := by
  monoidal

private lemma modSection_rhs_coherence (x : 𝟙_ C ⟶ A ⊗ A) (X : C) :
    A ◁ (λ_ X).inv ≫ A ◁ (x ▷ X) ≫ A ◁ (α_ A A X).hom ≫ (α_ A A (A ⊗ X)).inv =
      (ρ_ A).inv ▷ X ≫ (A ◁ x) ▷ X ≫ (α_ A A A).inv ▷ X ≫ (α_ (A ⊗ A) A X).hom := by
  monoidal

end MaschkeCoherence

section Maschke

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]

/-- Given a Casimir element `c` of `A` and a left `A`-module `M`, `c.modSection M` is the canonical
`A`-linear section `M ⟶ A ⊗ M` into the free `A`-module on the underlying object `M.X`. -/
@[expose]
def CasimirElement.modSection (c : CasimirElement A) (M : Mod C A) :
    M ⟶ (TauCeti.freeMod A).obj M.X :=
  Mod.Hom.mk' (A := A) ((λ_ M.X).inv ≫ c.casimir ▷ M.X ≫ (α_ A A M.X).hom ≫ A ◁ γ[A, M.X]) (by
    rw [selfLeftAction_actionHomRight, TauCeti.freeMod_smul]
    have hlhs :
        γ[A, M.X] ≫ (λ_ M.X).inv ≫ c.casimir ▷ M.X ≫ (α_ A A M.X).hom ≫ A ◁ γ[A, M.X] =
          ((λ_ A).inv ≫ c.casimir ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ▷ M.X ≫
            (α_ A A M.X).hom ≫ A ◁ γ[A, M.X] := by
      rw [leftUnitor_inv_naturality_assoc]
      change (λ_ (A ⊗ M.X)).inv ≫ 𝟙_ C ◁ γ[A, M.X] ≫ c.casimir ▷ M.X ≫
          (α_ A A M.X).hom ≫ A ◁ γ[A, M.X] = _
      rw [whisker_exchange_assoc, associator_naturality_right_assoc, ← whiskerLeft_comp,
        ModObj.mul_smul_self_flip, whiskerLeft_comp, whiskerLeft_comp,
        reassoc_of% (modSection_lhs_coherence c.casimir M.X), ← associator_naturality_middle_assoc]
      simp only [comp_whiskerRight, Category.assoc]
    have hrhs :
        A ◁ ((λ_ M.X).inv ≫ c.casimir ▷ M.X ≫ (α_ A A M.X).hom ≫ A ◁ γ[A, M.X]) ≫
            (α_ A A M.X).inv ≫ μ[A] ▷ M.X =
          ((ρ_ A).inv ≫ A ◁ c.casimir ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ▷ M.X ≫
            (α_ A A M.X).hom ≫ A ◁ γ[A, M.X] := by
      simp only [whiskerLeft_comp, Category.assoc]
      rw [associator_inv_naturality_right_assoc, whisker_exchange,
        reassoc_of% (modSection_rhs_coherence c.casimir M.X), ← associator_naturality_left_assoc]
      simp only [comp_whiskerRight, Category.assoc]
    rw [hlhs, hrhs, c.comm])

/-- The underlying morphism in `C` of `c.modSection M`. -/
@[simp]
theorem CasimirElement.modSection_hom (c : CasimirElement A) (M : Mod C A) :
    (c.modSection M).hom =
      (λ_ M.X).inv ≫ c.casimir ▷ M.X ≫ (α_ A A M.X).hom ≫ A ◁ γ[A, M.X] :=
  rfl

/-- Composing `c.modSection M` with the free-module extension of `𝟙 M.X` yields `𝟙 M`. -/
@[simp]
theorem CasimirElement.modSection_freeModDesc_id (c : CasimirElement A) (M : Mod C A) :
    c.modSection M ≫ TauCeti.freeModDesc A M (𝟙 M.X) = 𝟙 M := by
  ext
  rw [Mod.comp_hom', Mod.id_hom', TauCeti.freeModDesc_hom, c.modSection_hom, whiskerLeft_id,
    Category.id_comp, Category.assoc, Category.assoc, Category.assoc, ModObj.mul_smul_self_flip,
    Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, c.casimir_mul, ModObj.one_smul_self,
    Iso.inv_hom_id]

/-- `CasimirElement.modSection` is a right inverse (section) to the counit of the free-forgetful
adjunction on `Mod C A`. -/
@[reassoc]
theorem CasimirElement.modSection_counit_app (c : CasimirElement A) (M : Mod C A) :
    c.modSection M ≫ (TauCeti.freeModAdjunction A).counit.app M = 𝟙 M := by
  dsimp only [Functor.id_obj]
  rw [TauCeti.freeModAdjunction_counit_app, c.modSection_freeModDesc_id]

namespace CasimirElement

/-- The canonical section `c.modSection M : M ⟶ (TauCeti.freeMod A).obj M.X` is a split
monomorphism. -/
instance instIsSplitMonoModSection (c : CasimirElement A) (M : Mod C A) :
    IsSplitMono (c.modSection M) :=
  IsSplitMono.mk' ⟨(TauCeti.freeModAdjunction A).counit.app M, c.modSection_counit_app M⟩

end CasimirElement

/-- Every left `A`-module `M` is a retract of the free `A`-module `(TauCeti.freeMod A).obj M.X` via
a Casimir element `c` of `A`. -/
@[expose, simps]
def CasimirElement.modRetractFree (c : CasimirElement A) (M : Mod C A) :
    Retract M ((TauCeti.freeMod A).obj M.X) where
  i := c.modSection M
  r := (TauCeti.freeModAdjunction A).counit.app M
  retract := c.modSection_counit_app M

/-- Natural transformation `𝟭 (Mod C A) ⟶ Mod.forget A ⋙ TauCeti.freeMod A` assembling
`c.modSection` across all left `A`-modules. -/
@[expose, simps]
def CasimirElement.unitToForgetFree (c : CasimirElement A) :
    𝟭 (Mod C A) ⟶ Mod.forget A ⋙ TauCeti.freeMod A where
  app M := c.modSection M
  naturality {M N} g := by
    apply Mod.hom_ext
    change g.hom ≫ (c.modSection N).hom = (c.modSection M).hom ≫ A ◁ g.hom
    rw [c.modSection_hom, c.modSection_hom, leftUnitor_inv_naturality_assoc]
    change (λ_ M.X).inv ≫ 𝟙_ C ◁ g.hom ≫ c.casimir ▷ N.X ≫ (α_ A A N.X).hom ≫ A ◁ γ[A, N.X] = _
    have hsmul : A ◁ g.hom ≫ γ[A, N.X] = γ[A, M.X] ≫ g.hom :=
      (IsModHom.smul_hom (A := A) (f := g.hom)).symm
    rw [whisker_exchange_assoc, associator_naturality_right_assoc, ← whiskerLeft_comp, hsmul,
      whiskerLeft_comp]
    simp only [Category.assoc]

/-- Composing `c.unitToForgetFree` with the counit of `TauCeti.freeModAdjunction A` yields the
identity natural transformation on `𝟭 (Mod C A)`. -/
@[reassoc (attr := simp)]
theorem CasimirElement.unitToForgetFree_comp_counit (c : CasimirElement A) :
    c.unitToForgetFree ≫ (TauCeti.freeModAdjunction A).counit = 𝟙 (𝟭 (Mod C A)) := by
  ext M : 2
  apply Mod.hom_ext
  exact congrArg Mod.Hom.hom (c.modSection_counit_app M)

namespace Mod

/-- The forgetful functor `Mod.forget A : Mod C A ⥤ C` preserves monomorphisms, as right adjoint to
`TauCeti.freeMod A`. -/
scoped instance instPreservesMonomorphismsForget :
    (_root_.CategoryTheory.Mod.forget (D := C) A).PreservesMonomorphisms where
  preserves {M N} f _ := ⟨fun {Z} g₁ g₂ hg ↦ by
    dsimp +instances only [_root_.CategoryTheory.Mod.forget] at g₁ g₂ hg ⊢
    have hdesc : TauCeti.freeModDesc A M g₁ = TauCeti.freeModDesc A M g₂ := by
      rw [← cancel_mono f, TauCeti.freeModDesc_comp, TauCeti.freeModDesc_comp]
      exact congrArg (TauCeti.freeModDesc A N) hg
    have hι := congrArg (fun k ↦ TauCeti.freeModι A Z ≫ k.hom) hdesc
    simpa only [TauCeti.freeModι_desc] using hι⟩

/-- **Categorical Maschke theorem (monomorphisms).** Over a separable monoid object `A`, any
morphism of left `A`-modules whose underlying morphism in `C` is a split monomorphism is itself a
split monomorphism in `Mod C A`. -/
theorem isSplitMono_of_forget [IsSeparableMonObj A] {M N : _root_.CategoryTheory.Mod C A}
    (f : M ⟶ N) [IsSplitMono ((_root_.CategoryTheory.Mod.forget (D := C) A).map f)] :
    IsSplitMono f := by
  let c := IsSeparableMonObj.casimirElement A
  let r := retraction ((_root_.CategoryTheory.Mod.forget (D := C) A).map f)
  refine IsSplitMono.mk' ⟨c.unitToForgetFree.app N ≫ (TauCeti.freeMod A).map r ≫
    (TauCeti.freeModAdjunction A).counit.app M, ?_⟩
  have hnat := c.unitToForgetFree.naturality f
  have hcounit := congrArg (fun τ ↦ τ.app M) c.unitToForgetFree_comp_counit
  dsimp only [NatTrans.comp_app, NatTrans.id_app, Functor.id_obj, Functor.id_map,
    Functor.comp_obj, Functor.comp_map] at hnat hcounit ⊢
  rw [reassoc_of% hnat, ← (TauCeti.freeMod A).map_comp_assoc, IsSplitMono.id,
    (TauCeti.freeMod A).map_id, Category.id_comp, hcounit]

/-- **Categorical Maschke theorem (epimorphisms).** Over a separable monoid object `A`, any
morphism of left `A`-modules whose underlying morphism in `C` is a split epimorphism is itself a
split epimorphism in `Mod C A`. -/
theorem isSplitEpi_of_forget [IsSeparableMonObj A] {M N : _root_.CategoryTheory.Mod C A}
    (f : M ⟶ N) [IsSplitEpi ((_root_.CategoryTheory.Mod.forget (D := C) A).map f)] :
    IsSplitEpi f := by
  let c := IsSeparableMonObj.casimirElement A
  let s := section_ ((_root_.CategoryTheory.Mod.forget (D := C) A).map f)
  refine IsSplitEpi.mk' ⟨c.unitToForgetFree.app N ≫ (TauCeti.freeMod A).map s ≫
    (TauCeti.freeModAdjunction A).counit.app M, ?_⟩
  have hnat := (TauCeti.freeModAdjunction A).counit.naturality f
  have hcounit := congrArg (fun τ ↦ τ.app N) c.unitToForgetFree_comp_counit
  dsimp only [NatTrans.comp_app, NatTrans.id_app, Functor.id_obj, Functor.id_map,
    Functor.comp_obj, Functor.comp_map] at hnat hcounit ⊢
  rw [Category.assoc, Category.assoc, ← hnat, ← (TauCeti.freeMod A).map_comp_assoc,
    IsSplitEpi.id, (TauCeti.freeMod A).map_id, Category.id_comp, hcounit]

/-- If `C` is a `SplitMonoCategory` and `A` is separable, then `Mod C A` is a
`SplitMonoCategory`. -/
scoped instance splitMonoCategory [IsSeparableMonObj A] [SplitMonoCategory C] :
    SplitMonoCategory (_root_.CategoryTheory.Mod C A) where
  isSplitMono_of_mono f _ := by
    have : IsSplitMono ((_root_.CategoryTheory.Mod.forget (D := C) A).map f) :=
      isSplitMono_of_mono ((_root_.CategoryTheory.Mod.forget (D := C) A).map f)
    exact isSplitMono_of_forget f

/-- If `C` is a `SplitEpiCategory`, `A` is separable, and `Mod.forget A` preserves epimorphisms,
then `Mod C A` is a `SplitEpiCategory`. -/
scoped instance splitEpiCategory [IsSeparableMonObj A] [SplitEpiCategory C]
    [(_root_.CategoryTheory.Mod.forget (D := C) A).PreservesEpimorphisms] :
    SplitEpiCategory (_root_.CategoryTheory.Mod C A) where
  isSplitEpi_of_epi f _ := by
    have : IsSplitEpi ((_root_.CategoryTheory.Mod.forget (D := C) A).map f) :=
      isSplitEpi_of_epi ((_root_.CategoryTheory.Mod.forget (D := C) A).map f)
    exact isSplitEpi_of_forget f

/-- Over a separable monoid object `A`, if `Mod.forget A` preserves epimorphisms, any left
`A`-module `M` whose underlying object `M.X` is projective in `C` is projective in `Mod C A`. -/
theorem projective_of_forget [IsSeparableMonObj A]
    [(_root_.CategoryTheory.Mod.forget (D := C) A).PreservesEpimorphisms]
    (M : _root_.CategoryTheory.Mod C A) [hP : Projective M.X] :
    Projective M where
  factors f e _ := by
    let c := IsSeparableMonObj.casimirElement A
    have hFree : Projective ((TauCeti.freeMod A).obj M.X) :=
      (TauCeti.freeModAdjunction A).map_projective M.X hP
    obtain ⟨g, hg⟩ := hFree.factors (TauCeti.freeModDesc A M (𝟙 M.X) ≫ f) e
    refine ⟨c.modSection M ≫ g, ?_⟩
    rw [Category.assoc, hg, reassoc_of% (c.modSection_freeModDesc_id M)]

/-- If `C` is a finite semisimple abelian category and `A` is a separable monoid object whose
module category `Mod C A` is abelian with additive forgetful functor, then `Mod C A` is finite
semisimple. -/
scoped instance isFiniteSemisimpleCategory [Abelian C] [TauCeti.IsFiniteSemisimpleCategory C]
    [IsSeparableMonObj A] [Abelian (_root_.CategoryTheory.Mod C A)]
    [(_root_.CategoryTheory.Mod.forget (D := C) A).Additive] :
    TauCeti.IsFiniteSemisimpleCategory (_root_.CategoryTheory.Mod C A) :=
  let c := IsSeparableMonObj.casimirElement A
  have : ∀ M : _root_.CategoryTheory.Mod C A, IsSplitMono (c.unitToForgetFree.app M) := fun M ↦
    IsSplitMono.mk' ⟨(TauCeti.freeModAdjunction A).counit.app M,
      congrArg (fun τ ↦ τ.app M) c.unitToForgetFree_comp_counit⟩
  TauCeti.IsFiniteSemisimpleCategory.of_natTrans
    (_root_.CategoryTheory.Mod.forget (D := C) A) (TauCeti.freeMod A) c.unitToForgetFree

end Mod

end Maschke

end PaperLib.CategoryTheory

namespace PaperLib.ModuleCat

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory
open scoped TensorProduct MonObj

section MonObjOfAlgebraSimp

attribute [local instance] monObjOfAlgebra

/-- The underlying `R`-linear map of the monoid unit on `ModuleCat.of R A` induced by an
`R`-algebra structure is `Algebra.linearMap R A`. -/
@[simp]
theorem monObjOfAlgebra_one_hom {R : Type u} [CommRing R] {A : Type u} [Ring A]
    [Algebra R A] :
    (η[_root_.ModuleCat.of R A] : 𝟙_ (_root_.ModuleCat.{u} R) ⟶ _root_.ModuleCat.of R A).hom =
      Algebra.linearMap R A :=
  rfl

/-- The underlying `R`-linear map of the monoid multiplication on `ModuleCat.of R A` induced by an
`R`-algebra structure is `LinearMap.mul' R A`. -/
@[simp]
theorem monObjOfAlgebra_mul_hom {R : Type u} [CommRing R] {A : Type u} [Ring A]
    [Algebra R A] :
    (μ[_root_.ModuleCat.of R A] :
      _root_.ModuleCat.of R A ⊗ _root_.ModuleCat.of R A ⟶ _root_.ModuleCat.of R A).hom =
      LinearMap.mul' R A :=
  rfl

end MonObjOfAlgebraSimp

end PaperLib.ModuleCat

namespace PaperLib.CategoryTheory

section SeparationWitnesses

open _root_.CategoryTheory MonoidalCategory
open scoped TensorProduct MonObj

attribute [local instance] PaperLib.ModuleCat.monObjOfAlgebra

/-- Explicit Casimir element for the product `R`-algebra `R × R` in `ModuleCat R`, sending
`1 ↦ (1, 0) ⊗ₜ (1, 0) + (0, 1) ⊗ₜ (0, 1)`. -/
@[expose]
noncomputable def prodCasimirElement (R : Type u) [CommRing R] :
    CasimirElement (_root_.ModuleCat.of R (R × R)) where
  casimir := _root_.ModuleCat.ofHom <|
    LinearMap.toSpanSingleton R ((R × R) ⊗[R] (R × R))
      ((1, 0) ⊗ₜ[R] (1, 0) + (0, 1) ⊗ₜ[R] (0, 1))
  casimir_mul := by
    apply _root_.ModuleCat.hom_ext
    apply LinearMap.ext_ring
    simp only [_root_.ModuleCat.hom_comp, _root_.ModuleCat.hom_ofHom, LinearMap.comp_apply,
      LinearMap.toSpanSingleton_apply, one_smul, map_add,
      PaperLib.ModuleCat.monObjOfAlgebra_mul_hom, PaperLib.ModuleCat.monObjOfAlgebra_one_hom]
    change (((1, 0) : R × R) * (1, 0) + (0, 1) * (0, 1)) = (1, 1)
    ext <;> simp
  comm := by
    apply _root_.ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨a, b⟩
    change ((LinearMap.mul' R (R × R)).rTensor (R × R))
        ((TensorProduct.assoc R (R × R) (R × R) (R × R)).symm
          ((a, b) ⊗ₜ[R] ((1 : R) • (((1, 0) : R × R) ⊗ₜ[R] (1, 0) + (0, 1) ⊗ₜ[R] (0, 1))))) =
      ((LinearMap.mul' R (R × R)).lTensor (R × R))
        ((TensorProduct.assoc R (R × R) (R × R) (R × R))
          (((1 : R) • (((1, 0) : R × R) ⊗ₜ[R] (1, 0) + (0, 1) ⊗ₜ[R] (0, 1))) ⊗ₜ[R] (a, b)))
    simp only [one_smul, TensorProduct.tmul_add, TensorProduct.add_tmul, map_add,
      TensorProduct.assoc_symm_tmul, TensorProduct.assoc_tmul, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, LinearMap.mul'_apply]
    have ha : ((a, b) : R × R) * (1, 0) = a • ((1, 0) : R × R) := by ext <;> simp
    have hb : ((a, b) : R × R) * (0, 1) = b • ((0, 1) : R × R) := by ext <;> simp
    have ha' : ((1, 0) : R × R) * (a, b) = a • ((1, 0) : R × R) := by ext <;> simp
    have hb' : ((0, 1) : R × R) * (a, b) = b • ((0, 1) : R × R) := by ext <;> simp
    rw [ha, hb, ha', hb', TensorProduct.smul_tmul, TensorProduct.smul_tmul]

/-- The product `R`-algebra `R × R` is a separable internal monoid object in `ModuleCat R`. -/
theorem isSeparableMonObj_prod (R : Type u) [CommRing R] :
    IsSeparableMonObj (_root_.ModuleCat.of R (R × R)) :=
  isSeparableMonObj_iff_nonempty_casimirElement.mpr ⟨prodCasimirElement R⟩

/-- Over any nontrivial commutative ring `R`, there exists a nontrivial internal monoid object in
`ModuleCat R` that is separable. -/
theorem exists_nontrivial_isSeparableMonObj (R : Type u) [CommRing R] [Nontrivial R] :
    ∃ A : Mon (_root_.ModuleCat.{u} R), Nontrivial A.X ∧ IsSeparableMonObj A.X :=
  ⟨Mon.mk (_root_.ModuleCat.of R (R × R)), inferInstance, isSeparableMonObj_prod R⟩

/-- Over any nontrivial commutative ring `R`, the dual-number algebra `DualNumber R` is not a
separable internal monoid object in `ModuleCat R`. -/
theorem not_isSeparableMonObj_dualNumber (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsSeparableMonObj (_root_.ModuleCat.of R (DualNumber R)) := by
  rw [isSeparableMonObj_iff_nonempty_casimirElement]
  rintro ⟨c⟩
  let A : _root_.ModuleCat.{u} R := _root_.ModuleCat.of R (DualNumber R)
  let proj : DualNumber R ⊗[R] DualNumber R →ₗ[R] R :=
    TensorProduct.lift <| LinearMap.mk₂ R (fun u v : DualNumber R ↦ u.snd * v.fst)
      (fun u₁ u₂ v ↦ by simp [add_mul])
      (fun r u v ↦ by simp [mul_assoc])
      (fun u v₁ v₂ ↦ by simp [mul_add])
      (fun r u v ↦ by simp [mul_left_comm])
  let lhsMap : DualNumber R ⊗[R] DualNumber R →ₗ[R] R :=
    proj.comp <| (((α_ A A A).inv ≫ μ[A] ▷ A).hom).comp
      (TensorProduct.mk R (DualNumber R) (DualNumber R ⊗[R] DualNumber R) DualNumber.eps)
  let rhsMap : DualNumber R ⊗[R] DualNumber R →ₗ[R] R :=
    proj.comp <| (((α_ A A A).hom ≫ A ◁ μ[A]).hom).comp
      ((TensorProduct.mk R (DualNumber R ⊗[R] DualNumber R) (DualNumber R)).flip DualNumber.eps)
  have hlhs : lhsMap = (TrivSqZeroExt.fstHom R R R).toLinearMap.comp μ[A].hom := by
    apply TensorProduct.ext
    ext u v : 2
    change (DualNumber.eps * u).snd * v.fst = (u * v).fst
    simp
  have hrhs : rhsMap = 0 := by
    apply TensorProduct.ext
    ext u v : 2
    change u.snd * (v * DualNumber.eps).fst = 0
    simp
  let z : DualNumber R ⊗[R] DualNumber R := c.casimir (1 : R)
  have hcomm := congrArg (fun f : A ⟶ A ⊗ A ↦ proj (f DualNumber.eps)) c.comm
  have hL : proj (((ρ_ A).inv ≫ A ◁ c.casimir ≫ (α_ A A A).inv ≫ μ[A] ▷ A) DualNumber.eps) =
      lhsMap z := rfl
  have hR : proj (((λ_ A).inv ≫ c.casimir ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) DualNumber.eps) =
      rhsMap z := rfl
  rw [hL, hR, hlhs, hrhs, LinearMap.zero_apply] at hcomm
  have hz : (TrivSqZeroExt.fstHom R R R).toLinearMap (μ[A] z) = 1 := by
    change ((c.casimir ≫ μ[A]) (1 : R)).fst = 1
    rw [c.casimir_mul]
    rfl
  rw [LinearMap.comp_apply, hz] at hcomm
  exact one_ne_zero hcomm

/-- Over any nontrivial commutative ring `R`, there exists a nontrivial internal monoid object in
`ModuleCat R` that is not separable. -/
theorem exists_nontrivial_not_isSeparableMonObj (R : Type u) [CommRing R] [Nontrivial R] :
    ∃ A : Mon (_root_.ModuleCat.{u} R), Nontrivial A.X ∧ ¬ IsSeparableMonObj A.X :=
  ⟨Mon.mk (_root_.ModuleCat.of R (DualNumber R)), inferInstance,
    not_isSeparableMonObj_dualNumber R⟩

end SeparationWitnesses

end PaperLib.CategoryTheory
