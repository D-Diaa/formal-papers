module

public import PaperLib.AlgebraicTopology.LoopSpace.TwoFoldMonoidal

/-!
# Coinciding-Unit Aguiar--Mahajan 2-Monoidal Categories

This module formalizes Aguiar--Mahajan $2$-monoidal categories whose external and internal monoidal
units coincide on $\mathbb{1}_{\mathbf{C}}$, proves their bidirectional equivalence with
Balteanu--Fiedorowicz--Schwänzl--Vogt $2$-fold monoidal categories, and provides Cartesian
instantiations and nontrivial coherence counterexamples on `CategoryTheory.Category` and
`CategoryTheory.MonoidalCategory`.

## Main declarations
* `CategoryTheory.TwoMonoidalCategoryStruct`, `CategoryTheory.IsCoincidingUnitTwoMonoidal`,
  `CategoryTheory.isCoincidingUnitTwoMonoidal_iff`: unit comparison morphisms
  $\iota, \epsilon, \Delta, \mu$ on $\mathbb{1}_{\mathbf{C}}$ and the coinciding-unit
  Aguiar--Mahajan $2$-monoidal coherence mixin.
* `CategoryTheory.deltaUnitIso`, `CategoryTheory.deltaUnit_comp_circRightUnitor`,
  `CategoryTheory.circRightUnitor_comp_deltaUnit`,
  `CategoryTheory.IsCoincidingUnitTwoMonoidal.toIsTwoFoldMonoidal`,
  `CategoryTheory.TwoFoldMonoidalCategoryStruct.toTwoMonoidalCategoryStruct`,
  `CategoryTheory.IsTwoFoldMonoidal.toIsCoincidingUnitTwoMonoidal`,
  `CategoryTheory.isTwoFoldMonoidal_iff_isCoincidingUnitTwoMonoidal`: invertibility of $\Delta$ and
  bidirectional equivalence between $2$-fold monoidal and coinciding-unit $2$-monoidal categories.
* `CategoryTheory.typesTwoMonoidalCategoryStruct`,
  `CategoryTheory.isCoincidingUnitTwoMonoidal_types`,
  `CategoryTheory.exists_isCoincidingUnitTwoMonoidal`,
  `CategoryTheory.modTwoMulTwistedDeltaStruct`,
  `CategoryTheory.isTwoFoldMonoidal_modTwoMulTwistedDelta`,
  `CategoryTheory.not_isCoincidingUnitTwoMonoidal_modTwoMulTwistedDelta`,
  `CategoryTheory.exists_not_isCoincidingUnitTwoMonoidal`: Cartesian `Type u` instantiation and
  nontrivial unit-coproduct counterexample witness on `CategoryTheory.ModTwoMulCat`.
-/

public section

namespace CategoryTheory

open MonoidalCategory

universe v u

/-- Structural operations of an Aguiar--Mahajan $2$-monoidal category with coinciding units on
$\mathbb{1}_{\mathbf{C}}$, extending `CategoryTheory.TwoFoldMonoidalCategoryStruct` with unit
comparison endomorphisms $\iota, \epsilon : \mathbb{1}_{\mathbf{C}} \to \mathbb{1}_{\mathbf{C}}$,
unit coproduct $\Delta : \mathbb{1}_{\mathbf{C}} \to \mathbb{1}_{\mathbf{C}} \odot
\mathbb{1}_{\mathbf{C}}$, and unit product $\mu : \mathbb{1}_{\mathbf{C}} \otimes
\mathbb{1}_{\mathbf{C}} \to \mathbb{1}_{\mathbf{C}}$. -/
class TwoMonoidalCategoryStruct (C : Type u) [Category.{v} C] [MonoidalCategoryStruct.{v} C]
    extends TwoFoldMonoidalCategoryStruct.{v} C where
  /-- The unit comparison morphism $\iota : \mathbb{1}_{\mathbf{C}} \to \mathbb{1}_{\mathbf{C}}$. -/
  iotaUnit : 𝟙_ C ⟶ 𝟙_ C
  /-- The counit comparison morphism
  $\epsilon : \mathbb{1}_{\mathbf{C}} \to \mathbb{1}_{\mathbf{C}}$. -/
  epsUnit : 𝟙_ C ⟶ 𝟙_ C
  /-- The unit coproduct morphism
  $\Delta : \mathbb{1}_{\mathbf{C}} \to \mathbb{1}_{\mathbf{C}} \odot \mathbb{1}_{\mathbf{C}}$. -/
  deltaUnit : 𝟙_ C ⟶ 𝟙_ C ⊙ 𝟙_ C
  /-- The unit product morphism
  $\mu : \mathbb{1}_{\mathbf{C}} \otimes \mathbb{1}_{\mathbf{C}} \to \mathbb{1}_{\mathbf{C}}$. -/
  muUnit : 𝟙_ C ⊗ 𝟙_ C ⟶ 𝟙_ C

export TwoMonoidalCategoryStruct (iotaUnit epsUnit deltaUnit muUnit)

/-- Propositional mixin class for an Aguiar--Mahajan $2$-monoidal category with coinciding units on
$\mathbb{1}_{\mathbf{C}}$, $\iota = \epsilon = \mathrm{id}_{\mathbb{1}_{\mathbf{C}}}$,
$\mu = \lambda_{\mathbb{1}_{\mathbf{C}}} = \rho_{\mathbb{1}_{\mathbf{C}}}$, and unit coproduct
$\Delta$ inverse to $\lambda^\odot_{\mathbb{1}_{\mathbf{C}}}$. -/
class IsCoincidingUnitTwoMonoidal (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [TwoMonoidalCategoryStruct.{v} C] : Prop extends IsInternalMonoidal C where
  /-- Identity normalization $\iota = \mathrm{id}_{\mathbb{1}_{\mathbf{C}}}$. -/
  iotaUnit_eq : iotaUnit (C := C) = 𝟙 (𝟙_ C)
  /-- Identity normalization $\epsilon = \mathrm{id}_{\mathbb{1}_{\mathbf{C}}}$. -/
  epsUnit_eq : epsUnit (C := C) = 𝟙 (𝟙_ C)
  /-- Left counitality $\Delta \gg \lambda^\odot_{\mathbb{1}_{\mathbf{C}}} = \epsilon$. -/
  deltaUnit_comp_circLeftUnitor : deltaUnit (C := C) ≫ (λ⊙_ (𝟙_ C)).hom = epsUnit (C := C)
  /-- Inverse normalization
  $\lambda^\odot_{\mathbb{1}_{\mathbf{C}}} \gg \Delta = \epsilon \odot_{\mathrm{m}} \iota$. -/
  circLeftUnitor_comp_deltaUnit :
    (λ⊙_ (𝟙_ C)).hom ≫ deltaUnit (C := C) = epsUnit (C := C) ⊙ₘ iotaUnit (C := C)
  /-- Left unitor normalization $\mu = \lambda_{\mathbb{1}_{\mathbf{C}}}$. -/
  muUnit_eq_leftUnitor : muUnit (C := C) = (λ_ (𝟙_ C)).hom
  /-- Right unitor normalization $\mu = \rho_{\mathbb{1}_{\mathbf{C}}}$. -/
  muUnit_eq_rightUnitor : muUnit (C := C) = (ρ_ (𝟙_ C)).hom
  /-- Four-variable naturality of the middle-four interchange morphism. -/
  interchange_naturality :
    ∀ {A₁ A₂ B₁ B₂ D₁ D₂ E₁ E₂ : C} (fA : A₁ ⟶ A₂) (fB : B₁ ⟶ B₂) (fD : D₁ ⟶ D₂) (fE : E₁ ⟶ E₂),
      ((fA ⊙ₘ fB) ⊗ₘ (fD ⊙ₘ fE)) ≫ η_ A₂ B₂ D₂ E₂ = η_ A₁ B₁ D₁ E₁ ≫ ((fA ⊗ₘ fD) ⊙ₘ (fB ⊗ₘ fE))
  /-- Aguiar--Mahajan external associativity hexagon. -/
  aguiarMahajan_box_assoc :
    ∀ A₁ B₁ A₂ B₂ A₃ B₃ : C,
      (η_ A₁ B₁ A₂ B₂ ⊗ₘ (𝟙 A₃ ⊙ₘ 𝟙 B₃)) ≫ η_ (A₁ ⊗ A₂) (B₁ ⊗ B₂) A₃ B₃ ≫
          ((α_ A₁ A₂ A₃).hom ⊙ₘ (α_ B₁ B₂ B₃).hom) =
        (α_ (A₁ ⊙ B₁) (A₂ ⊙ B₂) (A₃ ⊙ B₃)).hom ≫ ((𝟙 A₁ ⊙ₘ 𝟙 B₁) ⊗ₘ η_ A₂ B₂ A₃ B₃) ≫
          η_ A₁ B₁ (A₂ ⊗ A₃) (B₂ ⊗ B₃)
  /-- Aguiar--Mahajan internal associativity hexagon. -/
  aguiarMahajan_circ_assoc :
    ∀ A₁ A₂ A₃ B₁ B₂ B₃ : C,
      ((α⊙_ A₁ A₂ A₃).hom ⊗ₘ (α⊙_ B₁ B₂ B₃).hom) ≫ η_ A₁ (A₂ ⊙ A₃) B₁ (B₂ ⊙ B₃) ≫
          ((𝟙 A₁ ⊗ₘ 𝟙 B₁) ⊙ₘ η_ A₂ A₃ B₂ B₃) =
        η_ (A₁ ⊙ A₂) A₃ (B₁ ⊙ B₂) B₃ ≫ (η_ A₁ A₂ B₁ B₂ ⊙ₘ (𝟙 A₃ ⊗ₘ 𝟙 B₃)) ≫
          (α⊙_ (A₁ ⊗ B₁) (A₂ ⊗ B₂) (A₃ ⊗ B₃)).hom
  /-- Aguiar--Mahajan external left unitality axiom via $\Delta$. -/
  aguiarMahajan_box_left_unit :
    ∀ A B : C,
      (deltaUnit (C := C) ⊗ₘ (𝟙 A ⊙ₘ 𝟙 B)) ≫ η_ (𝟙_ C) (𝟙_ C) A B ≫ ((λ_ A).hom ⊙ₘ (λ_ B).hom) =
        (λ_ (A ⊙ B)).hom
  /-- Aguiar--Mahajan external right unitality axiom via $\Delta$. -/
  aguiarMahajan_box_right_unit :
    ∀ A B : C,
      ((𝟙 A ⊙ₘ 𝟙 B) ⊗ₘ deltaUnit (C := C)) ≫ η_ A B (𝟙_ C) (𝟙_ C) ≫ ((ρ_ A).hom ⊙ₘ (ρ_ B).hom) =
        (ρ_ (A ⊙ B)).hom
  /-- Aguiar--Mahajan internal left unitality axiom via $\mu$. -/
  aguiarMahajan_circ_left_unit :
    ∀ A B : C,
      η_ (𝟙_ C) A (𝟙_ C) B ≫ (muUnit (C := C) ⊙ₘ (𝟙 A ⊗ₘ 𝟙 B)) ≫ (λ⊙_ (A ⊗ B)).hom =
        (λ⊙_ A).hom ⊗ₘ (λ⊙_ B).hom
  /-- Aguiar--Mahajan internal right unitality axiom via $\mu$. -/
  aguiarMahajan_circ_right_unit :
    ∀ A B : C,
      η_ A (𝟙_ C) B (𝟙_ C) ≫ ((𝟙 A ⊗ₘ 𝟙 B) ⊙ₘ muUnit (C := C)) ≫ (ρ⊙_ (A ⊗ B)).hom =
        (ρ⊙_ A).hom ⊗ₘ (ρ⊙_ B).hom

/-- Explicit conjunction characterization of `CategoryTheory.IsCoincidingUnitTwoMonoidal`. -/
theorem isCoincidingUnitTwoMonoidal_iff (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [TwoMonoidalCategoryStruct.{v} C] :
    IsCoincidingUnitTwoMonoidal C ↔
      IsInternalMonoidal C ∧
      (iotaUnit (C := C) = 𝟙 (𝟙_ C)) ∧
      (epsUnit (C := C) = 𝟙 (𝟙_ C)) ∧
      (deltaUnit (C := C) ≫ (λ⊙_ (𝟙_ C)).hom = epsUnit (C := C)) ∧
      ((λ⊙_ (𝟙_ C)).hom ≫ deltaUnit (C := C) = epsUnit (C := C) ⊙ₘ iotaUnit (C := C)) ∧
      (muUnit (C := C) = (λ_ (𝟙_ C)).hom) ∧
      (muUnit (C := C) = (ρ_ (𝟙_ C)).hom) ∧
      (∀ {A₁ A₂ B₁ B₂ D₁ D₂ E₁ E₂ : C} (fA : A₁ ⟶ A₂) (fB : B₁ ⟶ B₂) (fD : D₁ ⟶ D₂)
        (fE : E₁ ⟶ E₂),
        ((fA ⊙ₘ fB) ⊗ₘ (fD ⊙ₘ fE)) ≫ η_ A₂ B₂ D₂ E₂ =
          η_ A₁ B₁ D₁ E₁ ≫ ((fA ⊗ₘ fD) ⊙ₘ (fB ⊗ₘ fE))) ∧
      (∀ A₁ B₁ A₂ B₂ A₃ B₃ : C,
        (η_ A₁ B₁ A₂ B₂ ⊗ₘ (𝟙 A₃ ⊙ₘ 𝟙 B₃)) ≫ η_ (A₁ ⊗ A₂) (B₁ ⊗ B₂) A₃ B₃ ≫
            ((α_ A₁ A₂ A₃).hom ⊙ₘ (α_ B₁ B₂ B₃).hom) =
          (α_ (A₁ ⊙ B₁) (A₂ ⊙ B₂) (A₃ ⊙ B₃)).hom ≫ ((𝟙 A₁ ⊙ₘ 𝟙 B₁) ⊗ₘ η_ A₂ B₂ A₃ B₃) ≫
            η_ A₁ B₁ (A₂ ⊗ A₃) (B₂ ⊗ B₃)) ∧
      (∀ A₁ A₂ A₃ B₁ B₂ B₃ : C,
        ((α⊙_ A₁ A₂ A₃).hom ⊗ₘ (α⊙_ B₁ B₂ B₃).hom) ≫ η_ A₁ (A₂ ⊙ A₃) B₁ (B₂ ⊙ B₃) ≫
            ((𝟙 A₁ ⊗ₘ 𝟙 B₁) ⊙ₘ η_ A₂ A₃ B₂ B₃) =
          η_ (A₁ ⊙ A₂) A₃ (B₁ ⊙ B₂) B₃ ≫ (η_ A₁ A₂ B₁ B₂ ⊙ₘ (𝟙 A₃ ⊗ₘ 𝟙 B₃)) ≫
            (α⊙_ (A₁ ⊗ B₁) (A₂ ⊗ B₂) (A₃ ⊗ B₃)).hom) ∧
      (∀ A B : C,
        (deltaUnit (C := C) ⊗ₘ (𝟙 A ⊙ₘ 𝟙 B)) ≫ η_ (𝟙_ C) (𝟙_ C) A B ≫ ((λ_ A).hom ⊙ₘ (λ_ B).hom) =
          (λ_ (A ⊙ B)).hom) ∧
      (∀ A B : C,
        ((𝟙 A ⊙ₘ 𝟙 B) ⊗ₘ deltaUnit (C := C)) ≫ η_ A B (𝟙_ C) (𝟙_ C) ≫ ((ρ_ A).hom ⊙ₘ (ρ_ B).hom) =
          (ρ_ (A ⊙ B)).hom) ∧
      (∀ A B : C,
        η_ (𝟙_ C) A (𝟙_ C) B ≫ (muUnit (C := C) ⊙ₘ (𝟙 A ⊗ₘ 𝟙 B)) ≫ (λ⊙_ (A ⊗ B)).hom =
          (λ⊙_ A).hom ⊗ₘ (λ⊙_ B).hom) ∧
      (∀ A B : C,
        η_ A (𝟙_ C) B (𝟙_ C) ≫ ((𝟙 A ⊗ₘ 𝟙 B) ⊙ₘ muUnit (C := C)) ≫ (ρ⊙_ (A ⊗ B)).hom =
          (ρ⊙_ A).hom ⊗ₘ (ρ⊙_ B).hom) :=
  ⟨fun h ↦ ⟨h.toIsInternalMonoidal, h.iotaUnit_eq, h.epsUnit_eq, h.deltaUnit_comp_circLeftUnitor,
      h.circLeftUnitor_comp_deltaUnit, h.muUnit_eq_leftUnitor, h.muUnit_eq_rightUnitor,
      h.interchange_naturality, h.aguiarMahajan_box_assoc, h.aguiarMahajan_circ_assoc,
      h.aguiarMahajan_box_left_unit, h.aguiarMahajan_box_right_unit, h.aguiarMahajan_circ_left_unit,
      h.aguiarMahajan_circ_right_unit⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩ ↦
      { toIsInternalMonoidal := h₁, iotaUnit_eq := h₂, epsUnit_eq := h₃
        deltaUnit_comp_circLeftUnitor := h₄, circLeftUnitor_comp_deltaUnit := h₅
        muUnit_eq_leftUnitor := h₆, muUnit_eq_rightUnitor := h₇, interchange_naturality := h₈
        aguiarMahajan_box_assoc := h₉, aguiarMahajan_circ_assoc := h₁₀
        aguiarMahajan_box_left_unit := h₁₁, aguiarMahajan_box_right_unit := h₁₂
        aguiarMahajan_circ_left_unit := h₁₃, aguiarMahajan_circ_right_unit := h₁₄ }⟩

section CoincidingUnitToTwoFold

variable (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [TwoMonoidalCategoryStruct.{v} C]
  [IsCoincidingUnitTwoMonoidal C]

/-- In any coinciding-unit Aguiar--Mahajan $2$-monoidal category, $\Delta$ and
$\lambda^\odot_{\mathbb{1}_{\mathbf{C}}}$ are mutually inverse isomorphisms
$\mathbb{1}_{\mathbf{C}} \cong \mathbb{1}_{\mathbf{C}} \odot \mathbb{1}_{\mathbf{C}}$. -/
@[expose, simps]
def deltaUnitIso : 𝟙_ C ≅ 𝟙_ C ⊙ 𝟙_ C where
  hom := deltaUnit (C := C)
  inv := (λ⊙_ (𝟙_ C)).hom
  hom_inv_id :=
    (IsCoincidingUnitTwoMonoidal.deltaUnit_comp_circLeftUnitor (C := C)).trans
      (IsCoincidingUnitTwoMonoidal.epsUnit_eq (C := C))
  inv_hom_id :=
    (IsCoincidingUnitTwoMonoidal.circLeftUnitor_comp_deltaUnit (C := C)).trans
      ((congrArg₂ circHom (IsCoincidingUnitTwoMonoidal.epsUnit_eq (C := C))
        (IsCoincidingUnitTwoMonoidal.iotaUnit_eq (C := C))).trans
        (IsInternalMonoidal.id_circHom_id (𝟙_ C) (𝟙_ C)))

/-- Definitional unfolding of `CategoryTheory.deltaUnitIso`. -/
lemma deltaUnitIso_def :
    deltaUnitIso C =
      { hom := deltaUnit (C := C)
        inv := (λ⊙_ (𝟙_ C)).hom
        hom_inv_id :=
          (IsCoincidingUnitTwoMonoidal.deltaUnit_comp_circLeftUnitor (C := C)).trans
            (IsCoincidingUnitTwoMonoidal.epsUnit_eq (C := C))
        inv_hom_id :=
          (IsCoincidingUnitTwoMonoidal.circLeftUnitor_comp_deltaUnit (C := C)).trans
            ((congrArg₂ circHom (IsCoincidingUnitTwoMonoidal.epsUnit_eq (C := C))
              (IsCoincidingUnitTwoMonoidal.iotaUnit_eq (C := C))).trans
              (IsInternalMonoidal.id_circHom_id (𝟙_ C) (𝟙_ C))) } := rfl

/-- Right-unitor cancellation $\Delta \gg \rho^\odot_{\mathbb{1}_{\mathbf{C}}} =
\mathrm{id}_{\mathbb{1}_{\mathbf{C}}}$ in any coinciding-unit Aguiar--Mahajan $2$-monoidal
category. -/
theorem deltaUnit_comp_circRightUnitor : deltaUnit (C := C) ≫ (ρ⊙_ (𝟙_ C)).hom = 𝟙 (𝟙_ C) := by
  rw [← circLeftUnitor_tensorUnit_hom_eq_circRightUnitor C]
  exact (deltaUnitIso C).hom_inv_id

/-- Right-unitor cancellation $\rho^\odot_{\mathbb{1}_{\mathbf{C}}} \gg \Delta =
\mathrm{id}_{\mathbb{1}_{\mathbf{C}} \odot \mathbb{1}_{\mathbf{C}}}$ in any coinciding-unit
Aguiar--Mahajan $2$-monoidal category. -/
theorem circRightUnitor_comp_deltaUnit :
    (ρ⊙_ (𝟙_ C)).hom ≫ deltaUnit (C := C) = 𝟙 (𝟙_ C ⊙ 𝟙_ C) := by
  rw [← circLeftUnitor_tensorUnit_hom_eq_circRightUnitor C]
  exact (deltaUnitIso C).inv_hom_id

/-- Every coinciding-unit Aguiar--Mahajan $2$-monoidal category satisfies the
Balteanu--Fiedorowicz--Schwänzl--Vogt $2$-fold monoidal coherence axioms. -/
theorem IsCoincidingUnitTwoMonoidal.toIsTwoFoldMonoidal : IsTwoFoldMonoidal C := by
  have hleft : (λ⊙_ (𝟙_ C)).hom ≫ deltaUnit (C := C) = 𝟙 (𝟙_ C ⊙ 𝟙_ C) :=
    (deltaUnitIso C).inv_hom_id
  have hc : ∀ X Y : C, (𝟙 X ⊙ₘ 𝟙 Y) = 𝟙 (X ⊙ Y) := IsInternalMonoidal.id_circHom_id
  refine
    { toIsInternalMonoidal := inferInstance
      interchange_naturality := IsCoincidingUnitTwoMonoidal.interchange_naturality
      box_assoc_hexagon := fun A₁ B₁ A₂ B₂ A₃ B₃ ↦ ?_
      circ_assoc_hexagon := fun A₁ A₂ A₃ B₁ B₂ B₃ ↦ ?_
      box_left_unit := fun A B ↦ ?_
      box_right_unit := fun A B ↦ ?_
      circ_left_unit := fun A B ↦ ?_
      circ_right_unit := fun A B ↦ ?_ }
  · have h := IsCoincidingUnitTwoMonoidal.aguiarMahajan_box_assoc A₁ B₁ A₂ B₂ A₃ B₃
    rwa [hc A₃ B₃, hc A₁ B₁] at h
  · have h := IsCoincidingUnitTwoMonoidal.aguiarMahajan_circ_assoc A₁ A₂ A₃ B₁ B₂ B₃
    rwa [MonoidalCategory.id_tensorHom_id A₁ B₁, MonoidalCategory.id_tensorHom_id A₃ B₃] at h
  · have h := congrArg (((λ⊙_ (𝟙_ C)).hom ⊗ₘ 𝟙 (A ⊙ B)) ≫ ·)
      (IsCoincidingUnitTwoMonoidal.aguiarMahajan_box_left_unit A B).symm
    rwa [hc A B, ← Category.assoc, ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      hleft, Category.id_comp, MonoidalCategory.id_tensorHom_id, Category.id_comp] at h
  · have h := congrArg ((𝟙 (A ⊙ B) ⊗ₘ (ρ⊙_ (𝟙_ C)).hom) ≫ ·)
      (IsCoincidingUnitTwoMonoidal.aguiarMahajan_box_right_unit A B).symm
    rwa [hc A B, ← Category.assoc, ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.id_comp, circRightUnitor_comp_deltaUnit C, MonoidalCategory.id_tensorHom_id,
      Category.id_comp] at h
  · have h := (IsCoincidingUnitTwoMonoidal.aguiarMahajan_circ_left_unit A B).symm
    rwa [IsCoincidingUnitTwoMonoidal.muUnit_eq_leftUnitor (C := C),
      MonoidalCategory.id_tensorHom_id A B] at h
  · have h := (IsCoincidingUnitTwoMonoidal.aguiarMahajan_circ_right_unit A B).symm
    rwa [IsCoincidingUnitTwoMonoidal.muUnit_eq_rightUnitor (C := C),
      MonoidalCategory.id_tensorHom_id A B] at h

end CoincidingUnitToTwoFold

/-- Canonical promotion of a shared-unit $2$-fold monoidal structure on $\mathbf{C}$ to a
coinciding-unit Aguiar--Mahajan $2$-monoidal structure by setting
$\iota = \epsilon = \mathrm{id}_{\mathbb{1}_{\mathbf{C}}}$,
$\Delta = (\lambda^\odot_{\mathbb{1}_{\mathbf{C}}})^{-1}$, and
$\mu = \lambda_{\mathbb{1}_{\mathbf{C}}}$. -/
@[expose, instance_reducible]
def TwoFoldMonoidalCategoryStruct.toTwoMonoidalCategoryStruct (C : Type u) [Category.{v} C]
    [MonoidalCategoryStruct.{v} C] [inst : TwoFoldMonoidalCategoryStruct.{v} C] :
    TwoMonoidalCategoryStruct.{v} C :=
  { inst with
    iotaUnit := 𝟙 (𝟙_ C)
    epsUnit := 𝟙 (𝟙_ C)
    deltaUnit := (λ⊙_ (𝟙_ C)).inv
    muUnit := (λ_ (𝟙_ C)).hom }

/-- Unit comparison $\iota$ of `toTwoMonoidalCategoryStruct` is `𝟙 (𝟙_ C)`. -/
@[simp, grind =]
lemma TwoFoldMonoidalCategoryStruct.toTwoMonoidalCategoryStruct_iotaUnit (C : Type u)
    [Category.{v} C] [MonoidalCategoryStruct.{v} C] [TwoFoldMonoidalCategoryStruct.{v} C] :
    (TwoFoldMonoidalCategoryStruct.toTwoMonoidalCategoryStruct C).iotaUnit = 𝟙 (𝟙_ C) := rfl

/-- Counit comparison $\epsilon$ of `toTwoMonoidalCategoryStruct` is `𝟙 (𝟙_ C)`. -/
@[simp, grind =]
lemma TwoFoldMonoidalCategoryStruct.toTwoMonoidalCategoryStruct_epsUnit (C : Type u)
    [Category.{v} C] [MonoidalCategoryStruct.{v} C] [TwoFoldMonoidalCategoryStruct.{v} C] :
    (TwoFoldMonoidalCategoryStruct.toTwoMonoidalCategoryStruct C).epsUnit = 𝟙 (𝟙_ C) := rfl

/-- Unit coproduct $\Delta$ of `toTwoMonoidalCategoryStruct` is `(λ⊙_ (𝟙_ C)).inv`. -/
@[simp, grind =]
lemma TwoFoldMonoidalCategoryStruct.toTwoMonoidalCategoryStruct_deltaUnit (C : Type u)
    [Category.{v} C] [MonoidalCategoryStruct.{v} C] [TwoFoldMonoidalCategoryStruct.{v} C] :
    (TwoFoldMonoidalCategoryStruct.toTwoMonoidalCategoryStruct C).deltaUnit =
      (λ⊙_ (𝟙_ C)).inv := rfl

/-- Unit product $\mu$ of `toTwoMonoidalCategoryStruct` is `(λ_ (𝟙_ C)).hom`. -/
@[simp, grind =]
lemma TwoFoldMonoidalCategoryStruct.toTwoMonoidalCategoryStruct_muUnit (C : Type u)
    [Category.{v} C] [MonoidalCategoryStruct.{v} C] [TwoFoldMonoidalCategoryStruct.{v} C] :
    (TwoFoldMonoidalCategoryStruct.toTwoMonoidalCategoryStruct C).muUnit =
      (λ_ (𝟙_ C)).hom := rfl

/-- The underlying `TwoFoldMonoidalCategoryStruct` of `toTwoMonoidalCategoryStruct` is unchanged. -/
@[simp, grind =]
lemma TwoFoldMonoidalCategoryStruct.toTwoMonoidalCategoryStruct_toTwoFold (C : Type u)
    [Category.{v} C] [MonoidalCategoryStruct.{v} C] [inst : TwoFoldMonoidalCategoryStruct.{v} C] :
    (TwoFoldMonoidalCategoryStruct.toTwoMonoidalCategoryStruct C).toTwoFoldMonoidalCategoryStruct =
      inst := rfl

/-- Definitional unfolding of `TwoFoldMonoidalCategoryStruct.toTwoMonoidalCategoryStruct`. -/
lemma TwoFoldMonoidalCategoryStruct.toTwoMonoidalCategoryStruct_def (C : Type u) [Category.{v} C]
    [MonoidalCategoryStruct.{v} C] [inst : TwoFoldMonoidalCategoryStruct.{v} C] :
    TwoFoldMonoidalCategoryStruct.toTwoMonoidalCategoryStruct C =
      { inst with
        iotaUnit := 𝟙 (𝟙_ C)
        epsUnit := 𝟙 (𝟙_ C)
        deltaUnit := (λ⊙_ (𝟙_ C)).inv
        muUnit := (λ_ (𝟙_ C)).hom } := rfl

/-- Converse promotion: every Balteanu--Fiedorowicz--Schwänzl--Vogt $2$-fold monoidal category
canonically satisfies coinciding-unit Aguiar--Mahajan $2$-monoidal coherence. -/
theorem IsTwoFoldMonoidal.toIsCoincidingUnitTwoMonoidal (C : Type u) [Category.{v} C]
    [MonoidalCategory.{v} C] [TwoFoldMonoidalCategoryStruct.{v} C] [IsTwoFoldMonoidal C] :
    @IsCoincidingUnitTwoMonoidal C _ _
      (TwoFoldMonoidalCategoryStruct.toTwoMonoidalCategoryStruct C) := by
  let : TwoMonoidalCategoryStruct C :=
    TwoFoldMonoidalCategoryStruct.toTwoMonoidalCategoryStruct C
  have hc : ∀ X Y : C, (𝟙 X ⊙ₘ 𝟙 Y) = 𝟙 (X ⊙ Y) := IsInternalMonoidal.id_circHom_id
  refine
    { toIsInternalMonoidal := inferInstance
      iotaUnit_eq := rfl
      epsUnit_eq := rfl
      deltaUnit_comp_circLeftUnitor := (λ⊙_ (𝟙_ C)).inv_hom_id
      circLeftUnitor_comp_deltaUnit := (λ⊙_ (𝟙_ C)).hom_inv_id.trans (hc (𝟙_ C) (𝟙_ C)).symm
      muUnit_eq_leftUnitor := rfl
      muUnit_eq_rightUnitor :=
        congrArg Iso.hom (MonoidalCategory.leftUnitor_tensorUnit_eq_rightUnitor C)
      interchange_naturality := IsTwoFoldMonoidal.interchange_naturality
      aguiarMahajan_box_assoc := fun A₁ B₁ A₂ B₂ A₃ B₃ ↦ ?_
      aguiarMahajan_circ_assoc := fun A₁ A₂ A₃ B₁ B₂ B₃ ↦ ?_
      aguiarMahajan_box_left_unit := fun A B ↦ ?_
      aguiarMahajan_box_right_unit := fun A B ↦ ?_
      aguiarMahajan_circ_left_unit := fun A B ↦ ?_
      aguiarMahajan_circ_right_unit := fun A B ↦ ?_ }
  · rw [hc A₃ B₃, hc A₁ B₁]
    exact IsTwoFoldMonoidal.box_assoc_hexagon A₁ B₁ A₂ B₂ A₃ B₃
  · rw [MonoidalCategory.id_tensorHom_id A₁ B₁, MonoidalCategory.id_tensorHom_id A₃ B₃]
    exact IsTwoFoldMonoidal.circ_assoc_hexagon A₁ A₂ A₃ B₁ B₂ B₃
  · rw [hc A B]
    have h := congrArg (((λ⊙_ (𝟙_ C)).inv ⊗ₘ 𝟙 (A ⊙ B)) ≫ ·)
      (IsTwoFoldMonoidal.box_left_unit A B).symm
    rwa [← Category.assoc, ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      Iso.inv_hom_id, Category.id_comp, MonoidalCategory.id_tensorHom_id, Category.id_comp,
      Category.assoc] at h
  · rw [hc A B]
    have h := congrArg ((𝟙 (A ⊙ B) ⊗ₘ (λ⊙_ (𝟙_ C)).inv) ≫ ·)
      (IsTwoFoldMonoidal.box_right_unit A B).symm
    rwa [← Category.assoc, ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.id_comp, ← circLeftUnitor_tensorUnit_hom_eq_circRightUnitor C, Iso.inv_hom_id,
      MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.assoc] at h
  · change η_ (𝟙_ C) A (𝟙_ C) B ≫ ((λ_ (𝟙_ C)).hom ⊙ₘ (𝟙 A ⊗ₘ 𝟙 B)) ≫ (λ⊙_ (A ⊗ B)).hom = _
    rw [MonoidalCategory.id_tensorHom_id A B]
    exact (IsTwoFoldMonoidal.circ_left_unit A B).symm
  · change η_ A (𝟙_ C) B (𝟙_ C) ≫ ((𝟙 A ⊗ₘ 𝟙 B) ⊙ₘ (λ_ (𝟙_ C)).hom) ≫ (ρ⊙_ (A ⊗ B)).hom = _
    rw [MonoidalCategory.id_tensorHom_id A B,
      congrArg Iso.hom (MonoidalCategory.leftUnitor_tensorUnit_eq_rightUnitor C)]
    exact (IsTwoFoldMonoidal.circ_right_unit A B).symm

/-- Bidirectional equivalence between Balteanu--Fiedorowicz--Schwänzl--Vogt $2$-fold monoidal
categories and coinciding-unit Aguiar--Mahajan $2$-monoidal categories. -/
theorem isTwoFoldMonoidal_iff_isCoincidingUnitTwoMonoidal (C : Type u) [Category.{v} C]
    [MonoidalCategory.{v} C] [TwoFoldMonoidalCategoryStruct.{v} C] :
    IsTwoFoldMonoidal C ↔
      @IsCoincidingUnitTwoMonoidal C _ _
        (TwoFoldMonoidalCategoryStruct.toTwoMonoidalCategoryStruct C) :=
  ⟨fun h ↦ @IsTwoFoldMonoidal.toIsCoincidingUnitTwoMonoidal C _ _ _ h,
    fun h ↦ @IsCoincidingUnitTwoMonoidal.toIsTwoFoldMonoidal C _ _
      (TwoFoldMonoidalCategoryStruct.toTwoMonoidalCategoryStruct C) h⟩

/-- Coinciding-unit Aguiar--Mahajan $2$-monoidal structure on `Type u`. -/
@[expose, instance_reducible]
def typesTwoMonoidalCategoryStruct : TwoMonoidalCategoryStruct (Type u) :=
  @TwoFoldMonoidalCategoryStruct.toTwoMonoidalCategoryStruct (Type u) _ _
    typesTwoFoldMonoidalCategoryStruct.{u}

/-- Definitional unfolding of `CategoryTheory.typesTwoMonoidalCategoryStruct`. -/
lemma typesTwoMonoidalCategoryStruct_def :
    typesTwoMonoidalCategoryStruct.{u} =
      @TwoFoldMonoidalCategoryStruct.toTwoMonoidalCategoryStruct (Type u) _ _
        typesTwoFoldMonoidalCategoryStruct.{u} := rfl

/-- Unit comparison $\iota$ of `typesTwoMonoidalCategoryStruct` is `𝟙 (𝟙_ (Type u))`. -/
@[simp, grind =]
lemma typesTwoMonoidalCategoryStruct_iotaUnit :
    typesTwoMonoidalCategoryStruct.{u}.iotaUnit = 𝟙 (𝟙_ (Type u)) := rfl

/-- Counit comparison $\epsilon$ of `typesTwoMonoidalCategoryStruct` is `𝟙 (𝟙_ (Type u))`. -/
@[simp, grind =]
lemma typesTwoMonoidalCategoryStruct_epsUnit :
    typesTwoMonoidalCategoryStruct.{u}.epsUnit = 𝟙 (𝟙_ (Type u)) := rfl

/-- Unit coproduct $\Delta$ of `typesTwoMonoidalCategoryStruct` is `(λ_ (𝟙_ (Type u))).inv`. -/
@[simp, grind =]
lemma typesTwoMonoidalCategoryStruct_deltaUnit :
    typesTwoMonoidalCategoryStruct.{u}.deltaUnit = (λ_ (𝟙_ (Type u))).inv := rfl

/-- Unit product $\mu$ of `typesTwoMonoidalCategoryStruct` is `(λ_ (𝟙_ (Type u))).hom`. -/
@[simp, grind =]
lemma typesTwoMonoidalCategoryStruct_muUnit :
    typesTwoMonoidalCategoryStruct.{u}.muUnit = (λ_ (𝟙_ (Type u))).hom := rfl

/-- The underlying $2$-fold structure of `typesTwoMonoidalCategoryStruct` is
`typesTwoFoldMonoidalCategoryStruct`. -/
@[simp, grind =]
lemma typesTwoMonoidalCategoryStruct_toTwoFold :
    typesTwoMonoidalCategoryStruct.{u}.toTwoFoldMonoidalCategoryStruct =
      typesTwoFoldMonoidalCategoryStruct.{u} := rfl

/-- The Cartesian structure on `Type u` satisfies coinciding-unit Aguiar--Mahajan coherence. -/
theorem isCoincidingUnitTwoMonoidal_types :
    @IsCoincidingUnitTwoMonoidal (Type u) _ _ typesTwoMonoidalCategoryStruct.{u} :=
  @IsTwoFoldMonoidal.toIsCoincidingUnitTwoMonoidal (Type u) _ _
    typesTwoFoldMonoidalCategoryStruct.{u} isTwoFoldMonoidal_types.{u}

/-- Non-vacuity witness: there exists a nontrivial monoidal category admitting a coinciding-unit
Aguiar--Mahajan $2$-monoidal structure. -/
theorem exists_isCoincidingUnitTwoMonoidal :
    ∃ (C : Type (u + 1)) (cat : LargeCategory C) (mon : @MonoidalCategory C cat)
      (str : @TwoMonoidalCategoryStruct C cat mon.toMonoidalCategoryStruct),
      Nontrivial C ∧ @IsCoincidingUnitTwoMonoidal C cat mon str :=
  let ⟨x, y, hxy⟩ := ModTwoMulCat.nontrivial.{u}
  ⟨Type u, inferInstance, inferInstance, typesTwoMonoidalCategoryStruct.{u},
    ⟨⟨x.1, y.1, fun h ↦ hxy (Prod.ext h (Subsingleton.elim _ _))⟩⟩,
    isCoincidingUnitTwoMonoidal_types.{u}⟩

/-- Coinciding-unit Aguiar--Mahajan candidate structure on `CategoryTheory.ModTwoMulCat` whose
underlying $2$-fold monoidal structure is coherent, but whose unit coproduct $\Delta$ has second
coordinate $0$. -/
@[expose, instance_reducible]
def modTwoMulTwistedDeltaStruct : TwoMonoidalCategoryStruct ModTwoMulCat.{u} where
  circObj := MonoidalCategoryStruct.tensorObj
  circHom f g := f ⊗ₘ g
  circAssociator := MonoidalCategoryStruct.associator
  circLeftUnitor := MonoidalCategoryStruct.leftUnitor
  circRightUnitor := MonoidalCategoryStruct.rightUnitor
  interchange A B D E := (tensorμ A.1 B.1 D.1 E.1, ULift.up 1)
  iotaUnit := 𝟙 (𝟙_ ModTwoMulCat.{u})
  epsUnit := 𝟙 (𝟙_ ModTwoMulCat.{u})
  deltaUnit := ((λ_ (𝟙_ (Type u))).inv, ULift.up 0)
  muUnit := (λ_ (𝟙_ ModTwoMulCat.{u})).hom

/-- Unit comparison $\iota$ of `modTwoMulTwistedDeltaStruct` is `𝟙 (𝟙_ ModTwoMulCat)`. -/
@[simp, grind =]
lemma modTwoMulTwistedDeltaStruct_iotaUnit :
    modTwoMulTwistedDeltaStruct.{u}.iotaUnit = 𝟙 (𝟙_ ModTwoMulCat.{u}) := rfl

/-- Counit comparison $\epsilon$ of `modTwoMulTwistedDeltaStruct` is `𝟙 (𝟙_ ModTwoMulCat)`. -/
@[simp, grind =]
lemma modTwoMulTwistedDeltaStruct_epsUnit :
    modTwoMulTwistedDeltaStruct.{u}.epsUnit = 𝟙 (𝟙_ ModTwoMulCat.{u}) := rfl

/-- Unit coproduct $\Delta$ of `modTwoMulTwistedDeltaStruct` has second coordinate `0`. -/
@[simp, grind =]
lemma modTwoMulTwistedDeltaStruct_deltaUnit :
    modTwoMulTwistedDeltaStruct.{u}.deltaUnit = ((λ_ (𝟙_ (Type u))).inv, ULift.up 0) := rfl

/-- Unit product $\mu$ of `modTwoMulTwistedDeltaStruct` is `(λ_ (𝟙_ ModTwoMulCat)).hom`. -/
@[simp, grind =]
lemma modTwoMulTwistedDeltaStruct_muUnit :
    modTwoMulTwistedDeltaStruct.{u}.muUnit = (λ_ (𝟙_ ModTwoMulCat.{u})).hom := rfl

/-- Interchange morphism of `modTwoMulTwistedDeltaStruct` has second coordinate `1`. -/
@[simp, grind =]
lemma modTwoMulTwistedDeltaStruct_interchange (A B D E : ModTwoMulCat.{u}) :
    modTwoMulTwistedDeltaStruct.{u}.interchange A B D E = (tensorμ A.1 B.1 D.1 E.1, ULift.up 1) :=
  rfl

/-- Definitional unfolding of `CategoryTheory.modTwoMulTwistedDeltaStruct`. -/
lemma modTwoMulTwistedDeltaStruct_def :
    modTwoMulTwistedDeltaStruct.{u} =
      { circObj := MonoidalCategoryStruct.tensorObj
        circHom := fun f g ↦ f ⊗ₘ g
        circAssociator := MonoidalCategoryStruct.associator
        circLeftUnitor := MonoidalCategoryStruct.leftUnitor
        circRightUnitor := MonoidalCategoryStruct.rightUnitor
        interchange := fun A B D E ↦ (tensorμ A.1 B.1 D.1 E.1, ULift.up 1)
        iotaUnit := 𝟙 (𝟙_ ModTwoMulCat.{u})
        epsUnit := 𝟙 (𝟙_ ModTwoMulCat.{u})
        deltaUnit := ((λ_ (𝟙_ (Type u))).inv, ULift.up 0)
        muUnit := (λ_ (𝟙_ ModTwoMulCat.{u})).hom } := rfl

/-- The underlying $2$-fold monoidal structure of `CategoryTheory.modTwoMulTwistedDeltaStruct` is
coherent. -/
theorem isTwoFoldMonoidal_modTwoMulTwistedDelta :
    @IsTwoFoldMonoidal ModTwoMulCat.{u} _ _
      modTwoMulTwistedDeltaStruct.{u}.toTwoFoldMonoidalCategoryStruct := by
  let : TwoMonoidalCategoryStruct ModTwoMulCat.{u} := modTwoMulTwistedDeltaStruct.{u}
  let : TwoFoldMonoidalCategoryStruct (Type u) :=
    BraidedCategory.twoFoldMonoidalCategoryStruct (Type u)
  have : IsTwoFoldMonoidal (Type u) := BraidedCategory.isTwoFoldMonoidal (Type u)
  refine
    { toIsInternalMonoidal := MonoidalCategory.isInternalMonoidal_of_self ModTwoMulCat.{u}
        fun A B D E ↦ (tensorμ A.1 B.1 D.1 E.1, ULift.up 1)
      interchange_naturality := fun fA fB fD fE ↦ Prod.ext
        (tensorμ_natural fA.1 fB.1 fD.1 fE.1)
        (by
          let a : ULift.{u} (Fin 2) := fA.2
          let b : ULift.{u} (Fin 2) := fB.2
          let d : ULift.{u} (Fin 2) := fD.2
          let e : ULift.{u} (Fin 2) := fE.2
          exact (one_mul ((e * d) * (b * a))).trans
            ((mul_mul_mul_comm e d b a).trans (mul_one ((e * b) * (d * a))).symm))
      box_assoc_hexagon := fun A₁ B₁ A₂ B₂ A₃ B₃ ↦ Prod.ext
        (IsTwoFoldMonoidal.box_assoc_hexagon A₁.1 B₁.1 A₂.1 B₂.1 A₃.1 B₃.1) rfl
      circ_assoc_hexagon := fun A₁ A₂ A₃ B₁ B₂ B₃ ↦ Prod.ext
        (IsTwoFoldMonoidal.circ_assoc_hexagon A₁.1 A₂.1 A₃.1 B₁.1 B₂.1 B₃.1) rfl
      box_left_unit := fun A B ↦ Prod.ext (IsTwoFoldMonoidal.box_left_unit A.1 B.1) rfl
      box_right_unit := fun A B ↦ Prod.ext (IsTwoFoldMonoidal.box_right_unit A.1 B.1) rfl
      circ_left_unit := fun A B ↦ Prod.ext (IsTwoFoldMonoidal.circ_left_unit A.1 B.1) rfl
      circ_right_unit := fun A B ↦ Prod.ext (IsTwoFoldMonoidal.circ_right_unit A.1 B.1) rfl }

/-- `CategoryTheory.modTwoMulTwistedDeltaStruct` violates left counitality
$\Delta \gg \lambda^\odot_{\mathbb{1}_{\mathbf{C}}} = \epsilon$. -/
theorem not_isCoincidingUnitTwoMonoidal_modTwoMulTwistedDelta :
    ¬ @IsCoincidingUnitTwoMonoidal ModTwoMulCat.{u} _ _ modTwoMulTwistedDeltaStruct.{u} := by
  let : TwoMonoidalCategoryStruct ModTwoMulCat.{u} := modTwoMulTwistedDeltaStruct.{u}
  intro h
  have hcancel := congrArg (fun k ↦ ULift.down (_root_.Prod.snd k))
    ((IsCoincidingUnitTwoMonoidal.deltaUnit_comp_circLeftUnitor (C := ModTwoMulCat.{u})).trans
      (IsCoincidingUnitTwoMonoidal.epsUnit_eq (C := ModTwoMulCat.{u})))
  have hL : ULift.down (_root_.Prod.snd
      (deltaUnit (C := ModTwoMulCat.{u}) ≫ (λ⊙_ (𝟙_ ModTwoMulCat.{u})).hom)) = 0 := by
    change ((1 : Fin 2) * 0) = 0
    decide
  have hR : ULift.down (_root_.Prod.snd (𝟙 (𝟙_ ModTwoMulCat.{u}))) = 1 := rfl
  rw [hL, hR] at hcancel
  exact Fin.zero_ne_one hcancel

/-- Non-tautology witness: there exists a nontrivial category with a coherent underlying $2$-fold
monoidal structure whose unit comparison morphisms violate Aguiar--Mahajan coherence. -/
theorem exists_not_isCoincidingUnitTwoMonoidal :
    ∃ (C : Type (u + 1)) (cat : LargeCategory C) (mon : @MonoidalCategory C cat)
      (str : @TwoMonoidalCategoryStruct C cat mon.toMonoidalCategoryStruct),
      Nontrivial C ∧ @IsTwoFoldMonoidal C cat mon str.toTwoFoldMonoidalCategoryStruct ∧
        ¬ @IsCoincidingUnitTwoMonoidal C cat mon str :=
  ⟨ModTwoMulCat.{u}, inferInstance, inferInstance, modTwoMulTwistedDeltaStruct.{u},
    ModTwoMulCat.nontrivial.{u}, isTwoFoldMonoidal_modTwoMulTwistedDelta.{u},
    not_isCoincidingUnitTwoMonoidal_modTwoMulTwistedDelta.{u}⟩

end CategoryTheory
