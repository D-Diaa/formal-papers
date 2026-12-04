module

public import PaperLib.CategoryTheory.Monoidal.RelCat
public import TauCeti.CategoryTheory.Monoidal.Center.Induction.Basic
public import TauCeti.CategoryTheory.Monoidal.Center.Rigid

/-!
# Bridge between Drinfeld Center Induction Mates and Monoidal `RelCat`

This module develops two complementary bridges around Frobenius reciprocity and rigid adjoint
mates in monoidal categories, proven entirely under standard Lean axioms:

1. **Drinfeld center induction mates (`CategoryTheory.Center.inductionMate`, `inductionTerm`,
   `induction`)**: upgrades `Center.inductionMate k Y` to a `k`-linear equivalence
   `centerInductionMateEquiv : (Y ⊗ B ⟶ A) ≃ₗ[k] (Aᘁ ⊗ Y ⟶ Bᘁ)`, establishes the
   adjunction simplification identity `centerInductionMate_adjunction_simp` bridging it with
   `tensorLeftHomEquiv` and `tensorRightHomEquiv`, proves naturality in all three parameters
   (`Y`, `A`, `B`), unitor/evaluation/coevaluation compatibility, and provides a full linearity,
   dinaturality, and half-braiding component API for `Center.inductionTerm`,
   `Center.inductionSummand`, `Center.inductionObj`, and `Center.induction`.

2. **Monoidal `RelCat` calculus, canonical symmetric half-braiding, and relational Frobenius
   mates**: establishes the monoidal composition law `relCat_prodHom_monoidalComp` for
   `RelCat.prodHom`, bridges `RelCat.prodHom`, `RelCat.asType`, `RelCat.ofType`, `RelCat.topHom`,
   `RelCat.emptyHom`, and `RelCat.converseHom` (including the sharp `topHom ≫ topHom` nonempty vs.
   empty dichotomy), constructs the canonical symmetric half-braiding
   `relCat_symmetricHalfBraiding_canon` matching `(Center.ofBraided RelCat.{u}).obj X`, proves
   dagger-unitarity and exact self-duality in `Center RelCat.{u}` via
   `RelCat.selfExactPairing X`, builds the relational Frobenius mate `relCatFrobeniusMate` and its
   bijection `relCatFrobeniusMateEquiv` with full naturality and compatibility laws, and verifies
   non-vacuity on `ULift.{u} Bool`.

## Main declarations

* `centerInductionMate_adjunction_simp`, `centerInductionMateEquiv`: adjunction equivalence and
  simplification law characterizing `Center.inductionMate`.
* `centerInductionTerm_zero_left`, `centerInductionTerm_zero_right`,
  `centerInductionTerm_add_left`, `centerInductionTerm_add_right`,
  `centerInductionTerm_smul_left`, `centerInductionTerm_smul_right`,
  `centerInduction_β_component_simp`, `centerInduction_forget_obj`, `centerInduction_forget_map`:
  companion API for `Center.inductionTerm`, `Center.inductionSummand`, and `Center.induction`.
* `relCat_prodHom_monoidalComp`, `relCat_topHom_comp_topHom_of_nonempty`,
  `relCat_topHom_comp_topHom_of_isEmpty`: monoidal composition and sharp relational dichotomies.
* `relCat_symmetricHalfBraiding_canon`, `relCat_symmetricHalfBraiding_rightDual_eq`,
  `relCatFrobeniusMate`, `relCatFrobeniusMateEquiv`: canonical symmetric half-braiding,
  center self-duality, and relational Frobenius mate on `RelCat.{u}`.
-/

public section

universe w v u

namespace CategoryTheory.DrinfeldCenterComodInterop

open MonoidalCategory Limits

/-! ### 1. Adjunction equivalence and full API for `Center.inductionMate` -/

section InductionMateAPI

variable (k : Type w) [Field k]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]

/-- Upgrade `CategoryTheory.Center.inductionMate k Y` to a `k`-linear equivalence
`(Y ⊗ B ⟶ A) ≃ₗ[k] (Aᘁ ⊗ Y ⟶ Bᘁ)` by composing the right and inverse left Frobenius reciprocity
linear equivalences. -/
@[expose] noncomputable def centerInductionMateEquiv (Y : C) {A B : C} :
    (Y ⊗ B ⟶ A) ≃ₗ[k] (Aᘁ ⊗ Y ⟶ Bᘁ) :=
  (TauCeti.tensorRightHomLinearEquiv k Y B Bᘁ A).trans
    (TauCeti.tensorLeftHomLinearEquiv k Y A Aᘁ Bᘁ).symm

/-- Applying `centerInductionMateEquiv` coincides with `Center.inductionMate`. -/
@[simp]
theorem centerInductionMate_equiv_apply (Y : C) {A B : C} (g : Y ⊗ B ⟶ A) :
    centerInductionMateEquiv k Y g = Center.inductionMate k Y g := by
  rw [Center.inductionMate_apply]
  simp only [centerInductionMateEquiv, LinearEquiv.trans_apply,
    TauCeti.tensorRightHomLinearEquiv_apply, TauCeti.tensorLeftHomLinearEquiv_symm_apply,
    tensorRightHomEquiv, tensorLeftHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  monoidal

/-- The underlying linear map of `centerInductionMateEquiv` is `Center.inductionMate`. -/
theorem centerInductionMate_equiv_def (Y : C) {A B : C} :
    (centerInductionMateEquiv k Y (A := A) (B := B)).toLinearMap =
      Center.inductionMate k Y := by
  ext g
  exact centerInductionMate_equiv_apply k Y g

/-- The inverse of `centerInductionMateEquiv` composes `tensorLeftHomEquiv` with the inverse
of `tensorRightHomEquiv`. -/
theorem centerInductionMate_equiv_symm_apply (Y : C) {A B : C} (h : Aᘁ ⊗ Y ⟶ Bᘁ) :
    (centerInductionMateEquiv k Y).symm h =
      (tensorRightHomEquiv Y B Bᘁ A).symm (tensorLeftHomEquiv Y A Aᘁ Bᘁ h) := by
  simp only [centerInductionMateEquiv, LinearEquiv.trans_symm, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, TauCeti.tensorLeftHomLinearEquiv_apply,
    TauCeti.tensorRightHomLinearEquiv_symm_apply]

/-- Explicit monoidal string-diagram formula for `(centerInductionMateEquiv k Y).symm h`. -/
theorem centerInductionMate_symm_eq (Y : C) {A B : C} (h : Aᘁ ⊗ Y ⟶ Bᘁ) :
    (centerInductionMateEquiv k Y).symm h =
      𝟙 _ ⊗≫ η_ A Aᘁ ▷ Y ▷ B ⊗≫ A ◁ h ▷ B ⊗≫ A ◁ ε_ B Bᘁ ⊗≫ 𝟙 _ := by
  rw [centerInductionMate_equiv_symm_apply]
  simp only [tensorLeftHomEquiv, tensorRightHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  monoidal

/-- Round-trip identity: applying the inverse equivalence to `Center.inductionMate k Y g`
recovers `g`. -/
@[simp]
theorem centerInductionMate_equiv_symm_inductionMate (Y : C) {A B : C} (g : Y ⊗ B ⟶ A) :
    (centerInductionMateEquiv k Y).symm (Center.inductionMate k Y g) = g := by
  rw [← centerInductionMate_equiv_apply k Y g]
  exact (centerInductionMateEquiv k Y).symm_apply_apply g

/-- Round-trip identity: applying `Center.inductionMate k Y` to the inverse equivalence recovers
`h`. -/
@[simp]
theorem centerInductionMate_equiv_inductionMate_symm (Y : C) {A B : C} (h : Aᘁ ⊗ Y ⟶ Bᘁ) :
    Center.inductionMate k Y ((centerInductionMateEquiv k Y).symm h) = h := by
  rw [← centerInductionMate_equiv_apply k Y]
  exact (centerInductionMateEquiv k Y).apply_symm_apply h

/-- Adjunction simplification identity characterizing `Center.inductionMate k Y g`: applying left
Frobenius reciprocity to `Center.inductionMate k Y g` yields right Frobenius reciprocity applied to
`g`. -/
@[scoped simp]
theorem centerInductionMate_adjunction_simp (Y : C) {A B : C} (g : Y ⊗ B ⟶ A) :
    tensorLeftHomEquiv Y A Aᘁ Bᘁ (Center.inductionMate k Y g) =
      tensorRightHomEquiv Y B Bᘁ A g := by
  rw [← centerInductionMate_equiv_apply k Y g]
  simp only [centerInductionMateEquiv, LinearEquiv.trans_apply,
    TauCeti.tensorRightHomLinearEquiv_apply, TauCeti.tensorLeftHomLinearEquiv_symm_apply,
    Equiv.apply_symm_apply]

/-- Adjunction `homEquiv` form of `centerInductionMate_adjunction_simp`. -/
theorem centerInductionMate_adjunction_homEquiv (Y : C) {A B : C} (g : Y ⊗ B ⟶ A) :
    (tensorLeftAdjunction A Aᘁ).homEquiv Y Bᘁ (Center.inductionMate k Y g) =
      (tensorRightAdjunction B Bᘁ).homEquiv Y A g := by
  simp [tensorLeftAdjunction, tensorRightAdjunction]

/-- `k`-linear Frobenius reciprocity characterization of `Center.inductionMate`. -/
theorem centerInductionMate_adjunction_linear (Y : C) {A B : C} (g : Y ⊗ B ⟶ A) :
    TauCeti.tensorLeftHomLinearEquiv k Y A Aᘁ Bᘁ (Center.inductionMate k Y g) =
      TauCeti.tensorRightHomLinearEquiv k Y B Bᘁ A g := by
  simp only [TauCeti.tensorLeftHomLinearEquiv_apply, TauCeti.tensorRightHomLinearEquiv_apply,
    centerInductionMate_adjunction_simp]

/-- Direct expression of `Center.inductionMate k Y g` via `TauCeti.tensorLeftHomLinearEquiv`
and `TauCeti.tensorRightHomLinearEquiv`. -/
theorem centerInductionMate_eq_frobenius (Y : C) {A B : C} (g : Y ⊗ B ⟶ A) :
    Center.inductionMate k Y g =
      (TauCeti.tensorLeftHomLinearEquiv k Y A Aᘁ Bᘁ).symm
        (TauCeti.tensorRightHomLinearEquiv k Y B Bᘁ A g) := by
  rw [← centerInductionMate_equiv_apply k Y g]
  rfl

/-- `Center.inductionMate k Y` is injective. -/
theorem centerInductionMate_injective (Y : C) {A B : C} :
    Function.Injective (Center.inductionMate k Y (A := A) (B := B)) := by
  intro g₁ g₂ hg
  rw [← centerInductionMate_equiv_apply k Y g₁, ← centerInductionMate_equiv_apply k Y g₂] at hg
  exact (centerInductionMateEquiv k Y).injective hg

/-- `Center.inductionMate k Y` is surjective. -/
theorem centerInductionMate_surjective (Y : C) {A B : C} :
    Function.Surjective (Center.inductionMate k Y (A := A) (B := B)) := by
  intro h
  exact ⟨(centerInductionMateEquiv k Y).symm h,
    centerInductionMate_equiv_inductionMate_symm k Y h⟩

/-- `Center.inductionMate k Y` is bijective. -/
theorem centerInductionMate_bijective (Y : C) {A B : C} :
    Function.Bijective (Center.inductionMate k Y (A := A) (B := B)) :=
  ⟨centerInductionMate_injective k Y, centerInductionMate_surjective k Y⟩

/-- `Center.inductionMate` preserves zero morphisms. -/
@[scoped simp]
theorem centerInductionMate_zero (Y : C) {A B : C} :
    Center.inductionMate k Y (0 : Y ⊗ B ⟶ A) = 0 :=
  map_zero (Center.inductionMate k Y)

/-- `Center.inductionMate` is additive. -/
@[scoped simp]
theorem centerInductionMate_add (Y : C) {A B : C} (g₁ g₂ : Y ⊗ B ⟶ A) :
    Center.inductionMate k Y (g₁ + g₂) =
      Center.inductionMate k Y g₁ + Center.inductionMate k Y g₂ :=
  map_add (Center.inductionMate k Y) g₁ g₂

/-- `Center.inductionMate` is `k`-homogeneous. -/
theorem centerInductionMate_smul (Y : C) {A B : C} (c : k) (g : Y ⊗ B ⟶ A) :
    Center.inductionMate k Y (c • g) = c • Center.inductionMate k Y g :=
  map_smul (Center.inductionMate k Y) c g

/-- Evaluation compatibility characterizing `Center.inductionMate`. -/
theorem centerInductionMate_evaluation_compat (Y : C) {A B : C} (g : Y ⊗ B ⟶ A) :
    Center.inductionMate k Y g ▷ B ≫ ε_ B Bᘁ =
      (α_ (Aᘁ : C) Y B).hom ≫ (Aᘁ : C) ◁ g ≫ ε_ A Aᘁ :=
  Center.inductionMate_whiskerRight_evaluation k g

/-- Uniqueness characterization of `Center.inductionMate` via evaluation against `B`. -/
theorem centerInductionMate_eq_iff_evaluation (Y : C) {A B : C}
    (g : Y ⊗ B ⟶ A) (h : Aᘁ ⊗ Y ⟶ Bᘁ) :
    h = Center.inductionMate k Y g ↔
      h ▷ B ≫ ε_ B Bᘁ = (α_ (Aᘁ : C) Y B).hom ≫ (Aᘁ : C) ◁ g ≫ ε_ A Aᘁ := by
  constructor
  · rintro rfl
    exact centerInductionMate_evaluation_compat k Y g
  · intro hev
    apply ExactPairing.rightHom_ext (X := B)
    rw [hev, centerInductionMate_evaluation_compat]

/-- Naturality of `Center.inductionMate` in the middle variable `Y`. -/
theorem centerInductionMate_naturality_Y {Y Y' A B : C} (h : Y ⟶ Y') (g : Y' ⊗ B ⟶ A) :
    Center.inductionMate k Y (h ▷ B ≫ g) = (Aᘁ : C) ◁ h ≫ Center.inductionMate k Y' g :=
  (Center.whiskerLeft_comp_inductionMate k h g).symm

/-- Naturality of `Center.inductionMate` in the codomain variable `A`. -/
theorem centerInductionMate_naturality_A (Y : C) {A A' B : C} (g : Y ⊗ B ⟶ A) (f : A ⟶ A') :
    Center.inductionMate k Y (g ≫ f) = fᘁ ▷ Y ≫ Center.inductionMate k Y g := by
  symm
  rw [centerInductionMate_eq_iff_evaluation]
  calc
    (fᘁ ▷ Y ≫ Center.inductionMate k Y g) ▷ B ≫ ε_ B Bᘁ
      = fᘁ ▷ Y ▷ B ≫ Center.inductionMate k Y g ▷ B ≫ ε_ B Bᘁ := by
        rw [comp_whiskerRight, Category.assoc]
    _ = fᘁ ▷ Y ▷ B ≫ (α_ (Aᘁ : C) Y B).hom ≫ (Aᘁ : C) ◁ g ≫ ε_ A Aᘁ := by
        rw [centerInductionMate_evaluation_compat]
    _ = (α_ (A'ᘁ : C) Y B).hom ≫ ((A'ᘁ : C) ◁ g ≫ fᘁ ▷ A) ≫ ε_ A Aᘁ := by
        rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, Category.assoc]
    _ = (α_ (A'ᘁ : C) Y B).hom ≫ (A'ᘁ : C) ◁ g ≫ (A'ᘁ : C) ◁ f ≫ ε_ A' A'ᘁ := by
        simp only [Category.assoc, rightAdjointMate_comp_evaluation]
    _ = (α_ (A'ᘁ : C) Y B).hom ≫ (A'ᘁ : C) ◁ (g ≫ f) ≫ ε_ A' A'ᘁ := by
        rw [MonoidalCategory.whiskerLeft_comp_assoc]

/-- Naturality of `Center.inductionMate` in the right-tensor variable `B`. -/
theorem centerInductionMate_naturality_B (Y : C) {A B B' : C} (f : B' ⟶ B) (g : Y ⊗ B ⟶ A) :
    Center.inductionMate k Y (Y ◁ f ≫ g) = Center.inductionMate k Y g ≫ fᘁ := by
  symm
  rw [centerInductionMate_eq_iff_evaluation]
  calc
    (Center.inductionMate k Y g ≫ fᘁ) ▷ B' ≫ ε_ B' B'ᘁ
      = Center.inductionMate k Y g ▷ B' ≫ fᘁ ▷ B' ≫ ε_ B' B'ᘁ := by
        rw [comp_whiskerRight, Category.assoc]
    _ = Center.inductionMate k Y g ▷ B' ≫ (Bᘁ : C) ◁ f ≫ ε_ B Bᘁ := by
        rw [rightAdjointMate_comp_evaluation]
    _ = (Aᘁ ⊗ Y) ◁ f ≫ Center.inductionMate k Y g ▷ B ≫ ε_ B Bᘁ := by
        rw [whisker_exchange_assoc]
    _ = (Aᘁ ⊗ Y) ◁ f ≫ (α_ (Aᘁ : C) Y B).hom ≫ (Aᘁ : C) ◁ g ≫ ε_ A Aᘁ := by
        rw [centerInductionMate_evaluation_compat]
    _ = (α_ (Aᘁ : C) Y B').hom ≫ (Aᘁ : C) ◁ (Y ◁ f ≫ g) ≫ ε_ A Aᘁ := by
        rw [associator_naturality_right_assoc, MonoidalCategory.whiskerLeft_comp_assoc]

/-- Simultaneous naturality of `Center.inductionMate` in all three variables `Y`, `A`, `B`. -/
theorem centerInductionMate_naturality_all {Y Y' A A' B B' : C}
    (h : Y ⟶ Y') (kB : B' ⟶ B) (f : A ⟶ A') (g : Y' ⊗ B ⟶ A) :
    Center.inductionMate k Y ((h ⊗ₘ kB) ≫ g ≫ f) =
      (fᘁ ⊗ₘ h) ≫ Center.inductionMate k Y' g ≫ kBᘁ := by
  rw [tensorHom_def', Category.assoc,
    centerInductionMate_naturality_B k Y kB (h ▷ B ≫ g ≫ f),
    centerInductionMate_naturality_Y k h (g ≫ f),
    centerInductionMate_naturality_A k Y' g f, tensorHom_def,
    Category.assoc, Category.assoc, Category.assoc, ← whisker_exchange_assoc]

/-- At the monoidal unit `Y = 𝟙_ C`, the mate of the left unitor `(λ_ A).hom` is the right
unitor `(ρ_ (Aᘁ : C)).hom`. -/
theorem centerInductionMate_leftUnitor (A : C) :
    Center.inductionMate k (𝟙_ C) (λ_ A).hom = (ρ_ (Aᘁ : C)).hom := by
  rw [Center.inductionMate_apply]
  calc
    _ = 𝟙 _ ⊗≫ ((Aᘁ : C) ◁ η_ A Aᘁ ⊗≫ ε_ A Aᘁ ▷ Aᘁ) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- At `Y = 𝟙_ C`, `Center.inductionMate` sends `(λ_ B).hom ≫ f` to `(ρ_ Aᘁ).hom ≫ fᘁ`. -/
theorem centerInductionMate_leftUnitor_comp {A B : C} (f : B ⟶ A) :
    Center.inductionMate k (𝟙_ C) ((λ_ B).hom ≫ f) = (ρ_ (Aᘁ : C)).hom ≫ fᘁ := by
  rw [centerInductionMate_naturality_A, centerInductionMate_leftUnitor,
    rightUnitor_naturality]

/-- Coevaluation compatibility for `Center.inductionMate`. -/
theorem centerInductionMate_coevaluation_compat (Y : C) {A B : C} (g : Y ⊗ B ⟶ A) :
    (λ_ Y).inv ≫ η_ A Aᘁ ▷ Y ≫ (α_ A Aᘁ Y).hom ≫ A ◁ Center.inductionMate k Y g =
      (ρ_ Y).inv ≫ Y ◁ η_ B Bᘁ ≫ (α_ Y B Bᘁ).inv ≫ g ▷ Bᘁ := by
  simpa [tensorLeftHomEquiv, tensorRightHomEquiv] using
    centerInductionMate_adjunction_simp k Y g

/-- Multiplicativity of `Center.inductionMate` with respect to tensor composition. -/
theorem centerInductionMate_tensor {Y Z S T R : C} (g : Y ⊗ T ⟶ S) (g' : Z ⊗ R ⟶ T) :
    Center.inductionMate k (Y ⊗ Z) ((α_ Y Z R).hom ≫ Y ◁ g' ≫ g) =
      (α_ (Sᘁ : C) Y Z).inv ≫ Center.inductionMate k Y g ▷ Z ≫ Center.inductionMate k Z g' :=
  Center.inductionMate_tensor k g g'

end InductionMateAPI

/-! ### 2. Bilinearity, dinaturality, and fusion center API for `Center.inductionTerm` -/

section InductionTermAPI

variable (k : Type w) [Field k]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
variable (X : C)

/-- `Center.inductionTerm` vanishes on zero in its left morphism argument. -/
theorem centerInductionTerm_zero_left {A B Y Y' : C} (f : A ⟶ Y' ⊗ B) :
    Center.inductionTerm k X (0 : Y ⊗ B ⟶ A) f = 0 := by
  simp only [map_zero, LinearMap.zero_apply]

/-- `Center.inductionTerm` vanishes on zero in its right morphism argument. -/
@[scoped simp]
theorem centerInductionTerm_zero_right {A B Y Y' : C} (g : Y ⊗ B ⟶ A) :
    Center.inductionTerm k X g (0 : A ⟶ Y' ⊗ B) = 0 :=
  map_zero (Center.inductionTerm k X g)

/-- `Center.inductionTerm` is additive in its left morphism argument. -/
theorem centerInductionTerm_add_left {A B Y Y' : C}
    (g₁ g₂ : Y ⊗ B ⟶ A) (f : A ⟶ Y' ⊗ B) :
    Center.inductionTerm k X (g₁ + g₂) f =
      Center.inductionTerm k X g₁ f + Center.inductionTerm k X g₂ f := by
  simp only [map_add, LinearMap.add_apply]

/-- `Center.inductionTerm` is additive in its right morphism argument. -/
@[scoped simp]
theorem centerInductionTerm_add_right {A B Y Y' : C}
    (g : Y ⊗ B ⟶ A) (f₁ f₂ : A ⟶ Y' ⊗ B) :
    Center.inductionTerm k X g (f₁ + f₂) =
      Center.inductionTerm k X g f₁ + Center.inductionTerm k X g f₂ :=
  map_add (Center.inductionTerm k X g) f₁ f₂

/-- `Center.inductionTerm` is `k`-homogeneous in its left morphism argument. -/
theorem centerInductionTerm_smul_left {A B Y Y' : C}
    (c : k) (g : Y ⊗ B ⟶ A) (f : A ⟶ Y' ⊗ B) :
    Center.inductionTerm k X (c • g) f = c • Center.inductionTerm k X g f := by
  simp only [map_smul, LinearMap.smul_apply]

/-- `Center.inductionTerm` is `k`-homogeneous in its right morphism argument. -/
theorem centerInductionTerm_smul_right {A B Y Y' : C}
    (c : k) (g : Y ⊗ B ⟶ A) (f : A ⟶ Y' ⊗ B) :
    Center.inductionTerm k X g (c • f) = c • Center.inductionTerm k X g f :=
  map_smul (Center.inductionTerm k X g) c f

/-- Naturality of `Center.inductionTerm` in the incoming braided object `Y`. -/
theorem centerInductionTerm_naturality_Y_left {A B Y Y₁ Y' : C}
    (h : Y ⟶ Y₁) (g : Y₁ ⊗ B ⟶ A) (f : A ⟶ Y' ⊗ B) :
    (A ⊗ X ⊗ Aᘁ) ◁ h ≫ Center.inductionTerm k X g f =
      Center.inductionTerm k X (h ▷ B ≫ g) f :=
  Center.whiskerLeft_comp_inductionTerm k X h g f

/-- Naturality of `Center.inductionTerm` in the outgoing braided object `Y'`. -/
theorem centerInductionTerm_naturality_Y_right {A B Y Y' Y'' : C}
    (g : Y ⊗ B ⟶ A) (f : A ⟶ Y' ⊗ B) (h : Y' ⟶ Y'') :
    Center.inductionTerm k X g f ≫ h ▷ (B ⊗ X ⊗ Bᘁ) =
      Center.inductionTerm k X g (f ≫ h ▷ B) :=
  Center.inductionTerm_comp_whiskerRight k X g f h

/-- Naturality of `Center.inductionTerm` in the central object `X`. -/
theorem centerInductionTerm_naturality_X {X' A B Y Y' : C}
    (h : X ⟶ X') (g : Y ⊗ B ⟶ A) (f : A ⟶ Y' ⊗ B) :
    (A ◁ h ▷ Aᘁ) ▷ Y ≫ Center.inductionTerm k X' g f =
      Center.inductionTerm k X g f ≫ Y' ◁ B ◁ h ▷ Bᘁ :=
  Center.whiskerRight_comp_inductionTerm k X h g f

/-- Dinaturality of `Center.inductionTerm` in the source summand index `A`. -/
theorem centerInductionTerm_dinaturality_A {A A' B Y Y' : C}
    (u : A ⟶ A') (g : Y ⊗ B ⟶ A) (f : A' ⟶ Y' ⊗ B) :
    (u ▷ (X ⊗ A'ᘁ)) ▷ Y ≫ Center.inductionTerm k X (g ≫ u) f =
      (A ◁ X ◁ uᘁ) ▷ Y ≫ Center.inductionTerm k X g (u ≫ f) := by
  rw [Center.inductionTerm_apply, Center.inductionTerm_apply,
    centerInductionMate_naturality_A k Y g u]
  calc
    _ = 𝟙 _ ⊗≫ (u ≫ f) ▷ (X ⊗ (A'ᘁ : C) ⊗ Y) ⊗≫
          (Y' ⊗ B) ◁ (X ◁ (uᘁ ▷ Y ≫ Center.inductionMate k Y g)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((u ≫ f) ▷ (X ⊗ (A'ᘁ : C) ⊗ Y) ≫ (Y' ⊗ B) ◁ (X ◁ (uᘁ ▷ Y))) ⊗≫
          Y' ◁ B ◁ X ◁ Center.inductionMate k Y g ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ (X ◁ (uᘁ ▷ Y)) ≫ (u ≫ f) ▷ (X ⊗ (Aᘁ : C) ⊗ Y)) ⊗≫
          Y' ◁ B ◁ X ◁ Center.inductionMate k Y g ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      monoidal

/-- Dinaturality of `Center.inductionTerm` in the target summand index `B`. -/
theorem centerInductionTerm_dinaturality_B {A B B' Y Y' : C}
    (v : B' ⟶ B) (g : Y ⊗ B ⟶ A) (f : A ⟶ Y' ⊗ B') :
    Center.inductionTerm k X (Y ◁ v ≫ g) f ≫ Y' ◁ (v ▷ (X ⊗ B'ᘁ)) =
      Center.inductionTerm k X g (f ≫ Y' ◁ v) ≫ Y' ◁ B ◁ X ◁ vᘁ := by
  rw [Center.inductionTerm_apply, Center.inductionTerm_apply,
    centerInductionMate_naturality_B k Y v g]
  have hmid :
      B' ◁ X ◁ (Center.inductionMate k Y g ≫ vᘁ) ≫ v ▷ (X ⊗ (B'ᘁ : C)) =
        v ▷ (X ⊗ ((Aᘁ : C) ⊗ Y)) ≫ B ◁ X ◁ Center.inductionMate k Y g ≫
          B ◁ X ◁ (vᘁ : (Bᘁ : C) ⟶ B'ᘁ) := by
    rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have hex₁ : B' ◁ X ◁ (vᘁ : (Bᘁ : C) ⟶ B'ᘁ) ≫ v ▷ (X ⊗ (B'ᘁ : C)) =
        v ▷ (X ⊗ (Bᘁ : C)) ≫ B ◁ X ◁ (vᘁ : (Bᘁ : C) ⟶ B'ᘁ) :=
      whisker_exchange v (X ◁ (vᘁ : (Bᘁ : C) ⟶ B'ᘁ))
    have hex₂ : B' ◁ X ◁ Center.inductionMate k Y g ≫ v ▷ (X ⊗ (Bᘁ : C)) =
        v ▷ (X ⊗ ((Aᘁ : C) ⊗ Y)) ≫ B ◁ X ◁ Center.inductionMate k Y g :=
      whisker_exchange v (X ◁ Center.inductionMate k Y g)
    rw [hex₁, ← Category.assoc, hex₂, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ f ▷ (X ⊗ (Aᘁ : C) ⊗ Y) ⊗≫
          Y' ◁ (B' ◁ X ◁ (Center.inductionMate k Y g ≫ vᘁ) ≫ v ▷ (X ⊗ (B'ᘁ : C))) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (f ▷ (X ⊗ (Aᘁ : C) ⊗ Y) ≫ (Y' ◁ v) ▷ (X ⊗ (Aᘁ : C) ⊗ Y)) ⊗≫
          Y' ◁ B ◁ X ◁ Center.inductionMate k Y g ≫
            Y' ◁ B ◁ X ◁ (vᘁ : (Bᘁ : C) ⟶ B'ᘁ) := by
      rw [hmid]; monoidal
    _ = _ := by
      rw [← comp_whiskerRight]; monoidal

/-- At the monoidal unit, `Center.inductionTerm` of `(λ_ A).hom` and `(λ_ A).inv` collapses to
the unitor composite. -/
theorem centerInductionTerm_leftUnitor (A : C) :
    Center.inductionTerm k X (λ_ A).hom (λ_ A).inv = (ρ_ _).hom ≫ (λ_ _).inv :=
  Center.inductionTerm_leftUnitor k X A

/-- Tensor product decomposition of `Center.inductionTerm`. -/
theorem centerInductionTerm_tensor {Y Z S T R : C}
    (g : Y ⊗ T ⟶ S) (f : S ⟶ Y ⊗ T) (g' : Z ⊗ R ⟶ T) (f' : T ⟶ Z ⊗ R) :
    Center.inductionTerm k X ((α_ Y Z R).hom ≫ Y ◁ g' ≫ g)
        (f ≫ Y ◁ f' ≫ (α_ Y Z R).inv) =
      (α_ _ _ _).inv ≫ Center.inductionTerm k X g f ▷ Z ≫ (α_ _ _ _).hom ≫
        Y ◁ Center.inductionTerm k X g' f' ≫ (α_ _ _ _).inv :=
  Center.inductionTerm_tensor k X g f g' f'

end InductionTermAPI

section FusionSummandAPI

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [RightRigidCategory C]

/-- Definitional formula for `Center.inductionSummand`. -/
theorem centerInductionSummand_def (X : C) (S : TauCeti.SimpleClasses C) :
    Center.inductionSummand X S = S.repr ⊗ X ⊗ S.reprᘁ := rfl

end FusionSummandAPI

section FusionInductionAPI

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [TauCeti.IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [Fintype (TauCeti.SimpleClasses C)]

attribute [local instance] Abelian.hasFiniteBiproducts

omit [MonoidalPreadditive C] [TauCeti.IsFiniteSemisimpleCategory C] in
/-- Definitional formula for `Center.inductionObj`. -/
theorem centerInduction_obj_def (X : C) :
    Center.inductionObj X = ⨁ Center.inductionSummand X := rfl

variable [LeftRigidCategory C]

/-- The forward half-braiding morphism of `(Center.induction k C).obj X` at `Y` coincides with
`Center.inductionβHom k X Y`. -/
theorem centerInduction_β_hom_eq (X Y : C) :
    (((Center.induction k C).obj X).2.β Y).hom = Center.inductionβHom k X Y := by
  simp

/-- Component simplification law for the half-braiding of `(Center.induction k C).obj X`:
precomposing with `biproduct.ι (Center.inductionSummand X) S ▷ Y` and postcomposing with
`Y ◁ biproduct.π (Center.inductionSummand X) T` extracts `Center.inductionβComponent k X Y S T`. -/
theorem centerInduction_β_component_simp (X Y : C) (S T : TauCeti.SimpleClasses C) :
    biproduct.ι (Center.inductionSummand X) S ▷ Y ≫
        (((Center.induction k C).obj X).2.β Y).hom ≫
          Y ◁ biproduct.π (Center.inductionSummand X) T =
      Center.inductionβComponent k X Y S T := by
  simp

/-- Expansion of the `(S, T)` component of the half-braiding of `(Center.induction k C).obj X`
in terms of any basis `b` of `S.repr ⟶ Y ⊗ T.repr`. -/
theorem centerInduction_β_component_eq_sum (X Y : C) (S T : TauCeti.SimpleClasses C)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k (S.repr ⟶ Y ⊗ T.repr)) :
    biproduct.ι (Center.inductionSummand X) S ▷ Y ≫
        (((Center.induction k C).obj X).2.β Y).hom ≫
          Y ◁ biproduct.π (Center.inductionSummand X) T =
      ∑ i, Center.inductionTerm k X (b.homDual i) (b i) := by
  rw [centerInduction_β_component_simp, Center.inductionβComponent_eq k X Y S T b]

/-- Naturality of the forward half-braiding of `(Center.induction k C).obj X` in `Y`. -/
theorem centerInduction_β_naturality (X : C) {Y Y' : C} (f : Y ⟶ Y') :
    Center.inductionObj X ◁ f ≫ (((Center.induction k C).obj X).2.β Y').hom =
      (((Center.induction k C).obj X).2.β Y).hom ≫ f ▷ Center.inductionObj X := by
  simpa using Center.inductionβHom_naturality k X f

/-- Naturality of the inverse half-braiding of `(Center.induction k C).obj X` in `Y`. -/
theorem centerInduction_β_inv_naturality (X : C) {Y Y' : C} (f : Y ⟶ Y') :
    f ▷ Center.inductionObj X ≫ (((Center.induction k C).obj X).2.β Y').inv =
      (((Center.induction k C).obj X).2.β Y).inv ≫ Center.inductionObj X ◁ f :=
  ((Center.induction k C).obj X).2.naturality_inv f

/-- Unit law for the forward half-braiding of `(Center.induction k C).obj X`. -/
theorem centerInduction_β_tensorUnit (X : C) :
    (((Center.induction k C).obj X).2.β (𝟙_ C)).hom =
      (ρ_ (Center.inductionObj X)).hom ≫ (λ_ (Center.inductionObj X)).inv := by
  simpa using Center.inductionβHom_tensorUnit k X

/-- Unit law for the inverse half-braiding of `(Center.induction k C).obj X`. -/
theorem centerInduction_β_tensorUnit_inv (X : C) :
    (((Center.induction k C).obj X).2.β (𝟙_ C)).inv =
      (λ_ (Center.inductionObj X)).hom ≫ (ρ_ (Center.inductionObj X)).inv := by
  change ((Center.inductionHalfBraiding k X).β (𝟙_ C)).inv = _
  rw [← cancel_epi ((Center.inductionHalfBraiding k X).β (𝟙_ C)).hom, Iso.hom_inv_id,
    Center.inductionHalfBraiding_β_hom, Center.inductionβHom_tensorUnit]
  simp

/-- Monoidal tensor compatibility for the half-braiding of `(Center.induction k C).obj X`. -/
theorem centerInduction_β_tensor (X Y Z : C) :
    (((Center.induction k C).obj X).2.β (Y ⊗ Z)).hom =
      (α_ _ _ _).inv ≫ (((Center.induction k C).obj X).2.β Y).hom ▷ Z ≫
        (α_ _ _ _).hom ≫ Y ◁ (((Center.induction k C).obj X).2.β Z).hom ≫
          (α_ _ _ _).inv := by
  simpa using Center.inductionβHom_tensor k X Y Z

/-- Forgetful functor image of `(Center.induction k C).obj X` on objects. -/
theorem centerInduction_forget_obj (X : C) :
    (Center.forget C).obj ((Center.induction k C).obj X) = Center.inductionObj X := by
  simp

/-- Forgetful functor image of `(Center.induction k C).map h` on morphisms. -/
theorem centerInduction_forget_map {X X' : C} (h : X ⟶ X') :
    (Center.forget C).map ((Center.induction k C).map h) = Center.inductionMap h :=
  Center.induction_map_f k X h

/-- Commutation of `(Center.induction k C).map h` with the half-braiding. -/
theorem centerInduction_map_comm {X X' : C} (h : X ⟶ X') (Y : C) :
    Center.inductionMap h ▷ Y ≫ (((Center.induction k C).obj X').2.β Y).hom =
      (((Center.induction k C).obj X).2.β Y).hom ≫ Y ◁ Center.inductionMap h := by
  simpa using ((Center.induction k C).map h).comm Y

end FusionInductionAPI

/-! ### 3. Monoidal `prodHom` calculus and `topHom`/`emptyHom`/`converseHom` bridge on `RelCat` -/

section RelCatProdHomBridge

/-- `RelCat.asType` cancels `RelCat.ofType`. -/
theorem relCat_asType_ofType (α : Type u) :
    RelCat.asType (RelCat.ofType α) = α := rfl

/-- `RelCat.ofType` cancels `RelCat.asType`. -/
theorem relCat_ofType_asType (X : RelCat.{u}) :
    RelCat.ofType (RelCat.asType X) = X := rfl

/-- Pairwise membership characterization of `RelCat.prodHom f g`. -/
@[scoped simp]
theorem relCat_mem_prodHom_rel {X₁ Y₁ X₂ Y₂ : RelCat.{u}}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (p : RelCat.asType X₁ × RelCat.asType X₂)
    (q : RelCat.asType Y₁ × RelCat.asType Y₂) :
    ((p : RelCat.asType (RelCat.ofType (RelCat.asType X₁ × RelCat.asType X₂))),
        (q : RelCat.asType (RelCat.ofType (RelCat.asType Y₁ × RelCat.asType Y₂)))) ∈
        (RelCat.prodHom f g).rel ↔
      (p.1, q.1) ∈ f.rel ∧ (p.2, q.2) ∈ g.rel :=
  Iff.rfl

/-- `RelCat.prodHom` of identity relations is the identity relation on the product object. -/
theorem relCat_prodHom_id (X₁ X₂ : RelCat.{u}) :
    RelCat.prodHom (𝟙 X₁) (𝟙 X₂) =
      𝟙 (RelCat.ofType (RelCat.asType X₁ × RelCat.asType X₂)) :=
  RelCat.hom_ext fun _ _ ↦ Prod.ext_iff.symm

/-- Monoidal composition law for `RelCat.prodHom`. -/
theorem relCat_prodHom_monoidalComp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : RelCat.{u}}
    (f₁ : X₁ ⟶ Y₁) (g₁ : X₂ ⟶ Y₂) (f₂ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
    RelCat.prodHom f₁ g₁ ≫ RelCat.prodHom f₂ g₂ =
      RelCat.prodHom (f₁ ≫ f₂) (g₁ ≫ g₂) :=
  RelCat.hom_ext fun _ _ ↦
    ⟨fun ⟨r, ⟨hf₁, hg₁⟩, ⟨hf₂, hg₂⟩⟩ ↦ ⟨⟨r.1, hf₁, hf₂⟩, ⟨r.2, hg₁, hg₂⟩⟩,
      fun ⟨⟨y₁, hf₁, hf₂⟩, ⟨y₂, hg₁, hg₂⟩⟩ ↦ ⟨(y₁, y₂), ⟨hf₁, hg₁⟩, ⟨hf₂, hg₂⟩⟩⟩

/-- `RelCat.converseHom` distributes over `RelCat.prodHom`. -/
@[scoped simp]
theorem relCat_prodHom_converseHom {X₁ Y₁ X₂ Y₂ : RelCat.{u}}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    RelCat.converseHom (RelCat.prodHom f g) =
      RelCat.prodHom (RelCat.converseHom f) (RelCat.converseHom g) :=
  rfl

/-- `RelCat.prodHom` of two total relations is the total relation on the product objects. -/
@[scoped simp]
theorem relCat_prodHom_topHom (X₁ Y₁ X₂ Y₂ : RelCat.{u}) :
    RelCat.prodHom (RelCat.topHom X₁ Y₁) (RelCat.topHom X₂ Y₂) =
      RelCat.topHom (RelCat.ofType (RelCat.asType X₁ × RelCat.asType X₂))
        (RelCat.ofType (RelCat.asType Y₁ × RelCat.asType Y₂)) :=
  RelCat.hom_ext fun _ _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ ⟨trivial, trivial⟩⟩

/-- `RelCat.prodHom` with an empty left relation yields the empty relation. -/
@[scoped simp]
theorem relCat_prodHom_emptyHom_left (X₁ Y₁ : RelCat.{u}) {X₂ Y₂ : RelCat.{u}}
    (g : X₂ ⟶ Y₂) :
    RelCat.prodHom (RelCat.emptyHom X₁ Y₁) g =
      RelCat.emptyHom (RelCat.ofType (RelCat.asType X₁ × RelCat.asType X₂))
        (RelCat.ofType (RelCat.asType Y₁ × RelCat.asType Y₂)) :=
  RelCat.hom_ext fun _ _ ↦ ⟨fun ⟨h, _⟩ ↦ h.elim, False.elim⟩

/-- `RelCat.prodHom` with an empty right relation yields the empty relation. -/
@[scoped simp]
theorem relCat_prodHom_emptyHom_right {X₁ Y₁ : RelCat.{u}} (f : X₁ ⟶ Y₁)
    (X₂ Y₂ : RelCat.{u}) :
    RelCat.prodHom f (RelCat.emptyHom X₂ Y₂) =
      RelCat.emptyHom (RelCat.ofType (RelCat.asType X₁ × RelCat.asType X₂))
        (RelCat.ofType (RelCat.asType Y₁ × RelCat.asType Y₂)) :=
  RelCat.hom_ext fun _ _ ↦ ⟨fun ⟨_, h⟩ ↦ h.elim, False.elim⟩

/-- `RelCat.converseHom` preserves total relations. -/
@[scoped simp]
theorem relCat_converseHom_topHom (X Y : RelCat.{u}) :
    RelCat.converseHom (RelCat.topHom X Y) = RelCat.topHom Y X :=
  rfl

/-- Composition of total relations across a nonempty intermediate type is the total relation. -/
theorem relCat_topHom_comp_topHom_of_nonempty (X Y Z : RelCat.{u})
    [hY : Nonempty (RelCat.asType Y)] :
    RelCat.topHom X Y ≫ RelCat.topHom Y Z = RelCat.topHom X Z :=
  RelCat.hom_ext fun _ _ ↦
    ⟨fun _ ↦ trivial, fun _ ↦ hY.elim fun y ↦ ⟨y, trivial, trivial⟩⟩

/-- Composition of total relations across an empty intermediate type is the empty relation. -/
theorem relCat_topHom_comp_topHom_of_isEmpty (X Y Z : RelCat.{u})
    [hY : IsEmpty (RelCat.asType Y)] :
    RelCat.topHom X Y ≫ RelCat.topHom Y Z = RelCat.emptyHom X Z :=
  RelCat.hom_ext fun _ _ ↦ ⟨fun ⟨y, _, _⟩ ↦ hY.false y, False.elim⟩

/-- Sharp dichotomy characterizing when `topHom X Y ≫ topHom Y Z = topHom X Z`. -/
theorem relCat_topHom_comp_topHom_eq_topHom_iff (X Y Z : RelCat.{u}) :
    RelCat.topHom X Y ≫ RelCat.topHom Y Z = RelCat.topHom X Z ↔
      Nonempty (RelCat.asType Y) ∨ IsEmpty (RelCat.asType X) ∨ IsEmpty (RelCat.asType Z) := by
  constructor
  · intro h
    by_cases hY : Nonempty (RelCat.asType Y)
    · exact Or.inl hY
    · by_cases hX : IsEmpty (RelCat.asType X)
      · exact Or.inr (Or.inl hX)
      · by_cases hZ : IsEmpty (RelCat.asType Z)
        · exact Or.inr (Or.inr hZ)
        · exfalso
          obtain ⟨x⟩ := not_isEmpty_iff.mp hX
          obtain ⟨z⟩ := not_isEmpty_iff.mp hZ
          have hmem : (x, z) ∈ (RelCat.topHom X Y ≫ RelCat.topHom Y Z).rel := by
            rw [h]; trivial
          rcases hmem with ⟨y, _, _⟩
          exact hY ⟨y⟩
  · rintro (hY | hX | hZ)
    · exact relCat_topHom_comp_topHom_of_nonempty X Y Z
    · exact RelCat.hom_ext fun x _ ↦ False.elim (hX.false x)
    · exact RelCat.hom_ext fun _ z ↦ False.elim (hZ.false z)

section MonoidalBridge

open scoped CategoryTheory.RelCat

/-- `RelCat.prodHom` coincides with the monoidal tensor product of morphisms `⊗ₘ`. -/
theorem relCat_prodHom_eq_tensorHom {X₁ Y₁ X₂ Y₂ : RelCat.{u}}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    RelCat.prodHom f g = f ⊗ₘ g := rfl

/-- `RelCat.prodHom` of identities equals the identity on `X₁ ⊗ X₂`. -/
theorem relCat_prodHom_id_tensor (X₁ X₂ : RelCat.{u}) :
    RelCat.prodHom (𝟙 X₁) (𝟙 X₂) = 𝟙 (X₁ ⊗ X₂) :=
  relCat_prodHom_id X₁ X₂

end MonoidalBridge

end RelCatProdHomBridge

/-! ### 4. Canonical symmetric half-braiding, self-duality, and relational Frobenius mate -/

section RelCatCenterAndFrobenius

open scoped CategoryTheory.RelCat

/-- The canonical symmetric half-braiding on `X : RelCat.{u}`, matching `(Center.ofBraided
RelCat.{u}).obj X`. -/
@[expose, nolint defsWithUnderscore] noncomputable def relCat_symmetricHalfBraiding_canon
    (X : RelCat.{u}) :
    HalfBraiding X where
  β U := β_ X U

/-- Pairing `X` with `relCat_symmetricHalfBraiding_canon X` reproduces `(Center.ofBraided
RelCat.{u}).obj X`. -/
theorem relCat_symmetricHalfBraiding_canon_eq_ofBraided (X : RelCat.{u}) :
    (⟨X, relCat_symmetricHalfBraiding_canon X⟩ : Center RelCat.{u}) =
      (Center.ofBraided RelCat.{u}).obj X := rfl

/-- The `U`-component of `relCat_symmetricHalfBraiding_canon X` is the symmetric braiding
`β_ X U`. -/
theorem relCat_symmetricHalfBraiding_canon_β (X U : RelCat.{u}) :
    (relCat_symmetricHalfBraiding_canon X).β U = β_ X U := rfl

/-- Explicit relational membership of the forward component of `relCat_symmetricHalfBraiding_canon`.
-/
@[simp]
theorem relCat_symmetricHalfBraiding_canon_hom_rel (X U : RelCat.{u})
    (p : RelCat.asType (X ⊗ U)) (q : RelCat.asType (U ⊗ X)) :
    (p, q) ∈ ((relCat_symmetricHalfBraiding_canon X).β U).hom.rel ↔
      p.2 = q.1 ∧ p.1 = q.2 :=
  RelCat.mem_braiding_hom_rel X U p q

/-- Explicit relational membership of the inverse component of `relCat_symmetricHalfBraiding_canon`.
-/
@[simp]
theorem relCat_symmetricHalfBraiding_canon_inv_rel (X U : RelCat.{u})
    (p : RelCat.asType (U ⊗ X)) (q : RelCat.asType (X ⊗ U)) :
    (p, q) ∈ ((relCat_symmetricHalfBraiding_canon X).β U).inv.rel ↔
      p.2 = q.1 ∧ p.1 = q.2 :=
  RelCat.mem_braiding_inv_rel X U p q

/-- Symmetry involution of the canonical half-braiding on `RelCat.{u}`. -/
theorem relCat_symmetricHalfBraiding_canon_symm (X U : RelCat.{u}) :
    ((relCat_symmetricHalfBraiding_canon X).β U).hom ≫
        ((relCat_symmetricHalfBraiding_canon U).β X).hom = 𝟙 (X ⊗ U) :=
  SymmetricCategory.symmetry X U

/-- The inverse of `((relCat_symmetricHalfBraiding_canon X).β U).hom` coincides with the swapped
canonical half-braiding component `((relCat_symmetricHalfBraiding_canon U).β X).hom`. -/
theorem relCat_symmetricHalfBraiding_canon_symm_inv (X U : RelCat.{u}) :
    ((relCat_symmetricHalfBraiding_canon X).β U).inv =
      ((relCat_symmetricHalfBraiding_canon U).β X).hom :=
  RelCat.hom_ext fun _ _ ↦ Iff.rfl

/-- Dagger-unitarity of the canonical half-braiding: its relational converse equals its inverse.
-/
@[simp]
theorem relCat_symmetricHalfBraiding_canon_converseHom (X U : RelCat.{u}) :
    RelCat.converseHom ((relCat_symmetricHalfBraiding_canon X).β U).hom =
      ((relCat_symmetricHalfBraiding_canon X).β U).inv :=
  RelCat.hom_ext fun p q ↦ by
    simp only [RelCat.mem_converseHom_rel, relCat_symmetricHalfBraiding_canon_hom_rel,
      relCat_symmetricHalfBraiding_canon_inv_rel]
    exact and_comm.trans (and_congr eq_comm eq_comm)

/-- Helper: the forward component of the induced right-dual half-braiding equals `(β_ X U).hom`.
-/
private theorem relCat_rightDualβHom_eq (X U : RelCat.{u}) :
    let _ := RelCat.selfExactPairing X
    (relCat_symmetricHalfBraiding_canon X).rightDualβHom X U = (β_ X U).hom := by
  let _ := RelCat.selfExactPairing X
  apply (tensorRightHomEquiv (X ⊗ U) X X U).symm.injective
  simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
  rw [HalfBraiding.rightDualβHom_whiskerRight_evaluation]
  refine RelCat.hom_ext fun p q ↦ ?_
  simp only [relCat_symmetricHalfBraiding_canon_β, RelCat.selfExactPairing_evaluation,
    RelCat.Hom.rel_comp, RelCat.mem_rel_comp, RelCat.mem_associator_hom_rel,
    RelCat.mem_whiskerLeft_rel, RelCat.mem_braiding_inv_rel, RelCat.mem_associator_inv_rel,
    RelCat.mem_whiskerRight_rel, RelCat.mem_selfEvaluation_rel, RelCat.mem_leftUnitor_hom_rel,
    RelCat.mem_braiding_hom_rel, RelCat.mem_rightUnitor_hom_rel]
  constructor
  · rintro ⟨r₁, ⟨hr₁a, hr₁b, hr₁c⟩, r₂, ⟨hr₂a, hr₂b, hr₂c⟩,
      r₃, ⟨hr₃a, hr₃b, hr₃c⟩, r₄, ⟨hr₄a, hr₄b⟩, hq⟩
    have hx : p.1.1 = p.2 :=
      hr₁a.trans (hr₂a.trans (hr₃a.trans (hr₄a.trans
        (hr₃b.symm.trans (hr₂b.symm.trans hr₁c.symm)))))
    have hu : p.1.2 = q :=
      hr₁b.trans (hr₂c.trans (hr₃c.trans (hr₄b.trans hq)))
    exact ⟨((p.1.2, p.1.1), p.2), ⟨⟨rfl, rfl⟩, rfl⟩, (p.1.2, (p.1.1, p.2)), ⟨rfl, rfl, rfl⟩,
      (p.1.2, PUnit.unit), ⟨rfl, hx⟩, hu⟩
  · rintro ⟨r₁, ⟨⟨hr₁a, hr₁b⟩, hr₁c⟩, r₂, ⟨hr₂a, hr₂b, hr₂c⟩,
      r₃, ⟨hr₃a, hx⟩, hq⟩
    have hx' : p.1.1 = p.2 :=
      hr₁b.trans (hr₂b.trans (hx.trans (hr₂c.symm.trans hr₁c.symm)))
    have hu : p.1.2 = q :=
      hr₁a.trans (hr₂a.trans (hr₃a.trans hq))
    refine ⟨(p.1.1, (p.1.2, p.2)), ⟨rfl, rfl, rfl⟩, (p.1.1, (p.2, p.1.2)), ⟨rfl, ⟨rfl, rfl⟩⟩,
      ((p.1.1, p.2), p.1.2), ⟨rfl, rfl, rfl⟩, (PUnit.unit, p.1.2), ⟨hx', rfl⟩, hu⟩

/-- Self-duality of `relCat_symmetricHalfBraiding_canon` in `Center RelCat.{u}`: the half-braiding
induced on the right dual `X` via `RelCat.selfExactPairing X` and `HalfBraiding.rightDual` has
identical components to `relCat_symmetricHalfBraiding_canon X`. -/
theorem relCat_symmetricHalfBraiding_rightDual_eq (X U : RelCat.{u}) :
    let _ := RelCat.selfExactPairing X
    ((relCat_symmetricHalfBraiding_canon X).rightDual X).β U =
      (relCat_symmetricHalfBraiding_canon X).β U := by
  let _ := RelCat.selfExactPairing X
  ext1
  rw [HalfBraiding.rightDual_β, HalfBraiding.rightDualβ_hom,
    relCat_symmetricHalfBraiding_canon_β, relCat_rightDualβHom_eq]

/-- Full `HalfBraiding` self-duality in `RelCat.{u}`: `(relCat_symmetricHalfBraiding_canon
X).rightDual X` equals `relCat_symmetricHalfBraiding_canon X`. -/
theorem relCat_symmetricHalfBraiding_rightDual (X : RelCat.{u}) :
    let _ := RelCat.selfExactPairing X
    (relCat_symmetricHalfBraiding_canon X).rightDual X =
      relCat_symmetricHalfBraiding_canon X := by
  intro _
  have hβ : ∀ U, ((relCat_symmetricHalfBraiding_canon X).rightDual X).β U =
      (relCat_symmetricHalfBraiding_canon X).β U :=
    relCat_symmetricHalfBraiding_rightDual_eq X
  cases hL : (relCat_symmetricHalfBraiding_canon X).rightDual X
  cases hR : relCat_symmetricHalfBraiding_canon X
  congr
  funext U
  have := hβ U
  rw [hL, hR] at this
  exact this

/-- Every object in the image of `Center.ofBraided RelCat.{u}` is strictly equal to its right
dual in `Center RelCat.{u}`. -/
theorem relCat_ofBraided_rightDual (X : RelCat.{u}) :
    ((Center.ofBraided RelCat.{u}).obj X)ᘁ = (Center.ofBraided RelCat.{u}).obj X := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact relCat_symmetricHalfBraiding_rightDual X

/-- Relational Frobenius reciprocity equivalence `(Y ⊗ B ⟶ A) ≃ (A ⊗ Y ⟶ B)` in `RelCat.{u}`,
matching the rigid mate formula of `Center.inductionMate`. -/
@[expose] noncomputable def relCatFrobeniusMateEquiv
    (Y : RelCat.{u}) {A B : RelCat.{u}} :
    (Y ⊗ B ⟶ A) ≃ (A ⊗ Y ⟶ B) :=
  (@tensorRightHomEquiv RelCat.{u} _ _ Y B B A (RelCat.selfExactPairing B)).trans
    (@tensorLeftHomEquiv RelCat.{u} _ _ Y A A B (RelCat.selfExactPairing A)).symm

/-- Relational Frobenius mate `relCatFrobeniusMate Y g : A ⊗ Y ⟶ B` of `g : Y ⊗ B ⟶ A` in
`RelCat.{u}`. -/
@[expose] noncomputable def relCatFrobeniusMate
    (Y : RelCat.{u}) {A B : RelCat.{u}} (g : Y ⊗ B ⟶ A) : A ⊗ Y ⟶ B :=
  relCatFrobeniusMateEquiv Y g

/-- `relCatFrobeniusMateEquiv` acts as `relCatFrobeniusMate`. -/
@[simp]
theorem relCat_frobeniusMate_equiv_apply (Y : RelCat.{u}) {A B : RelCat.{u}}
    (g : Y ⊗ B ⟶ A) :
    relCatFrobeniusMateEquiv Y g = relCatFrobeniusMate Y g := rfl

/-- Explicit rigid-mate string-diagram formula for `relCatFrobeniusMate`. -/
theorem relCat_frobeniusMate_eq_rigidMate (Y : RelCat.{u}) {A B : RelCat.{u}}
    (g : Y ⊗ B ⟶ A) :
    relCatFrobeniusMate Y g =
      𝟙 _ ⊗≫ A ◁ Y ◁ η_ B Bᘁ ⊗≫ A ◁ g ▷ Bᘁ ⊗≫ ε_ A Aᘁ ▷ Bᘁ ⊗≫ 𝟙 _ := by
  change (@tensorLeftHomEquiv RelCat.{u} _ _ Y A A B (RelCat.selfExactPairing A)).symm
    (@tensorRightHomEquiv RelCat.{u} _ _ Y B B A (RelCat.selfExactPairing B) g) = _
  simp only [tensorLeftHomEquiv, tensorRightHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  monoidal

/-- Pair-indexed relational characterization of `relCatFrobeniusMate`. -/
@[simp]
theorem relCat_mem_frobeniusMate_rel_pair (Y : RelCat.{u}) {A B : RelCat.{u}}
    (g : Y ⊗ B ⟶ A) (p : RelCat.asType (A ⊗ Y)) (b : RelCat.asType B) :
    (p, b) ∈ (relCatFrobeniusMate Y g).rel ↔
      (((p.2, b) : RelCat.asType (Y ⊗ B)), p.1) ∈ g.rel := by
  change (p, b) ∈ ((@tensorLeftHomEquiv RelCat.{u} _ _ Y A A B
      (RelCat.selfExactPairing A)).symm
      (@tensorRightHomEquiv RelCat.{u} _ _ Y B B A (RelCat.selfExactPairing B) g)).rel ↔
    (((p.2, b) : RelCat.asType (Y ⊗ B)), p.1) ∈ g.rel
  simp only [tensorLeftHomEquiv, tensorRightHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
    RelCat.selfExactPairing_coevaluation, RelCat.selfExactPairing_evaluation,
    RelCat.Hom.rel_comp, RelCat.mem_rel_comp, RelCat.mem_whiskerLeft_rel,
    RelCat.mem_rightUnitor_inv_rel, RelCat.mem_selfCoevaluation_rel,
    RelCat.mem_associator_inv_rel, RelCat.mem_whiskerRight_rel,
    RelCat.mem_selfEvaluation_rel, RelCat.mem_leftUnitor_hom_rel]
  constructor
  · rintro ⟨⟨a₁, ⟨a₂, b₂⟩⟩, ⟨ha₁, ⟨y₁, u₁⟩, hy₁, ⟨y₂, ⟨b₁, b₁'⟩⟩, ⟨hy₂, hb₁⟩,
        ⟨⟨y₃, b₃⟩, b₃'⟩, ⟨hy₃, hb₃, hb₃'⟩, hg, hb₂⟩,
      ⟨⟨a₄, a₄'⟩, b₄⟩, ⟨ha₄, ha₄', hb₄⟩, ⟨u₄, b₅⟩, ⟨haeq, hb₅⟩, hbout⟩
    have ha : a₂ = p.1 := ha₄'.trans (haeq.symm.trans (ha₄.symm.trans ha₁.symm))
    have hy : y₃ = p.2 := hy₃.symm.trans (hy₂.symm.trans hy₁.symm)
    have hb' : b₃ = b := hb₃.symm.trans (hb₁.trans (hb₃'.trans
      (hb₂.trans (hb₄.trans (hb₅.trans hbout)))))
    have hpair : ((y₃, b₃) : RelCat.asType (Y ⊗ B)) = (p.2, b) := Prod.ext hy hb'
    rwa [← ha, ← hpair]
  · intro hg
    refine ⟨(p.1, (p.1, b)), ⟨rfl, (p.2, PUnit.unit), rfl, (p.2, (b, b)), ⟨rfl, rfl⟩,
      ((p.2, b), b), ⟨rfl, rfl, rfl⟩, hg, rfl⟩,
      ((p.1, p.1), b), ⟨rfl, rfl, rfl⟩, (PUnit.unit, b), ⟨rfl, rfl⟩, rfl⟩

/-- Exact relational characterization of `relCatFrobeniusMate`:
`((a, y), b) ∈ (relCatFrobeniusMate Y g).rel ↔ ((y, b), a) ∈ g.rel`. -/
theorem relCat_mem_frobeniusMate_rel (Y : RelCat.{u}) {A B : RelCat.{u}}
    (g : Y ⊗ B ⟶ A) (a : RelCat.asType A) (y : RelCat.asType Y) (b : RelCat.asType B) :
    (((a, y) : RelCat.asType (A ⊗ Y)), b) ∈ (relCatFrobeniusMate Y g).rel ↔
      (((y, b) : RelCat.asType (Y ⊗ B)), a) ∈ g.rel :=
  relCat_mem_frobeniusMate_rel_pair Y g (a, y) b

/-- Exact relational characterization of `(relCatFrobeniusMateEquiv Y).symm`. -/
theorem relCat_mem_frobeniusMate_symm_rel (Y : RelCat.{u}) {A B : RelCat.{u}}
    (h : A ⊗ Y ⟶ B) (y : RelCat.asType Y) (b : RelCat.asType B) (a : RelCat.asType A) :
    (((y, b) : RelCat.asType (Y ⊗ B)), a) ∈ ((relCatFrobeniusMateEquiv Y).symm h).rel ↔
      (((a, y) : RelCat.asType (A ⊗ Y)), b) ∈ h.rel := by
  have heq := (relCatFrobeniusMateEquiv Y).apply_symm_apply h
  have hmem : (((a, y) : RelCat.asType (A ⊗ Y)), b) ∈
      (relCatFrobeniusMate Y ((relCatFrobeniusMateEquiv Y).symm h)).rel ↔
      (((a, y) : RelCat.asType (A ⊗ Y)), b) ∈ h.rel := by
    rw [← relCat_frobeniusMate_equiv_apply, heq]
  exact (relCat_mem_frobeniusMate_rel Y ((relCatFrobeniusMateEquiv Y).symm h) a y b).symm.trans
    hmem

/-- Naturality of `relCatFrobeniusMate` in `Y`. -/
theorem relCat_frobeniusMate_naturality_Y {Y Y' A B : RelCat.{u}}
    (h : Y ⟶ Y') (g : Y' ⊗ B ⟶ A) :
    relCatFrobeniusMate Y (h ▷ B ≫ g) = A ◁ h ≫ relCatFrobeniusMate Y' g := by
  refine RelCat.hom_ext fun p b ↦ ?_
  rw [relCat_mem_frobeniusMate_rel_pair, RelCat.Hom.rel_comp, RelCat.Hom.rel_comp]
  constructor
  · rintro ⟨⟨y', b₁⟩, ⟨hr₁, hr₂⟩, hg⟩
    change b = b₁ at hr₂
    subst hr₂
    exact ⟨((p.1, y') : RelCat.asType (A ⊗ Y')), ⟨rfl, hr₁⟩,
      (relCat_mem_frobeniusMate_rel_pair Y' g (p.1, y') b).mpr hg⟩
  · rintro ⟨⟨a₁, y'⟩, ⟨ha₁, hr₁⟩, hg⟩
    change p.1 = a₁ at ha₁
    subst ha₁
    have hg' := (relCat_mem_frobeniusMate_rel_pair Y' g (p.1, y') b).mp hg
    exact ⟨((y', b) : RelCat.asType (Y' ⊗ B)), ⟨hr₁, rfl⟩, hg'⟩

/-- Naturality of `relCatFrobeniusMate` in `A`, via `RelCat.converseHom`. -/
theorem relCat_frobeniusMate_naturality_A (Y : RelCat.{u}) {A A' B : RelCat.{u}}
    (g : Y ⊗ B ⟶ A) (f : A ⟶ A') :
    relCatFrobeniusMate Y (g ≫ f) = RelCat.converseHom f ▷ Y ≫ relCatFrobeniusMate Y g := by
  refine RelCat.hom_ext fun p b ↦ ?_
  rw [relCat_mem_frobeniusMate_rel_pair, RelCat.Hom.rel_comp, RelCat.Hom.rel_comp]
  constructor
  · rintro ⟨a, hg, hf⟩
    exact ⟨((a, p.2) : RelCat.asType (A ⊗ Y)), ⟨hf, rfl⟩,
      (relCat_mem_frobeniusMate_rel_pair Y g (a, p.2) b).mpr hg⟩
  · rintro ⟨⟨a, y⟩, ⟨hf, hy⟩, hg⟩
    change p.2 = y at hy
    subst hy
    exact ⟨a, (relCat_mem_frobeniusMate_rel_pair Y g (a, p.2) b).mp hg, hf⟩

/-- Naturality of `relCatFrobeniusMate` in `B`, via `RelCat.converseHom`. -/
theorem relCat_frobeniusMate_naturality_B (Y : RelCat.{u}) {A B B' : RelCat.{u}}
    (f : B' ⟶ B) (g : Y ⊗ B ⟶ A) :
    relCatFrobeniusMate Y (Y ◁ f ≫ g) = relCatFrobeniusMate Y g ≫ RelCat.converseHom f := by
  refine RelCat.hom_ext fun p b' ↦ ?_
  rw [relCat_mem_frobeniusMate_rel_pair, RelCat.Hom.rel_comp, RelCat.Hom.rel_comp]
  constructor
  · rintro ⟨⟨y, b⟩, ⟨hy, hf⟩, hg⟩
    change p.2 = y at hy
    subst hy
    exact ⟨b, (relCat_mem_frobeniusMate_rel_pair Y g p b).mpr hg, hf⟩
  · rintro ⟨b, hg, hf⟩
    exact ⟨((p.2, b) : RelCat.asType (Y ⊗ B)), ⟨rfl, hf⟩,
      (relCat_mem_frobeniusMate_rel_pair Y g p b).mp hg⟩

/-- Relational characterization of `relCatFrobeniusMate` applied to `RelCat.prodHom f h`. -/
theorem relCat_frobeniusMate_prodHom_rel (Y : RelCat.{u}) {B A₁ A₂ : RelCat.{u}}
    (f : Y ⟶ A₁) (h : B ⟶ A₂)
    (a₁ : RelCat.asType A₁) (a₂ : RelCat.asType A₂)
    (y : RelCat.asType Y) (b : RelCat.asType B) :
    ((((a₁, a₂) : RelCat.asType (A₁ ⊗ A₂)), y), b) ∈
        (relCatFrobeniusMate Y (RelCat.prodHom f h : Y ⊗ B ⟶ A₁ ⊗ A₂)).rel ↔
      (y, a₁) ∈ f.rel ∧ (b, a₂) ∈ h.rel :=
  (relCat_mem_frobeniusMate_rel_pair Y (RelCat.prodHom f h : Y ⊗ B ⟶ A₁ ⊗ A₂)
    ((a₁, a₂), y) b).trans (relCat_mem_prodHom_rel f h (y, b) (a₁, a₂))

/-- Simultaneous `RelCat.prodHom` naturality of `relCatFrobeniusMate` in `(A, Y)`. -/
theorem relCat_frobeniusMate_naturality_prodHom {Y Y' A A' B : RelCat.{u}}
    (h : Y ⟶ Y') (f : A ⟶ A') (g : Y' ⊗ B ⟶ A) :
    RelCat.prodHom (RelCat.converseHom f) h ≫ relCatFrobeniusMate Y' g =
      relCatFrobeniusMate Y (RelCat.prodHom h (𝟙 B) ≫ g ≫ f) := by
  change (RelCat.converseHom f ⊗ₘ h) ≫ relCatFrobeniusMate Y' g =
    relCatFrobeniusMate Y ((h ▷ B) ≫ (g ≫ f))
  rw [relCat_frobeniusMate_naturality_Y, relCat_frobeniusMate_naturality_A,
    ← Category.assoc, whisker_exchange, ← tensorHom_def]

/-- `relCatFrobeniusMate` preserves total relations `RelCat.topHom`. -/
@[simp]
theorem relCat_frobeniusMate_topHom (Y A B : RelCat.{u}) :
    relCatFrobeniusMate Y (RelCat.topHom (Y ⊗ B) A) = RelCat.topHom (A ⊗ Y) B :=
  RelCat.hom_ext fun p b ↦ by
    rw [relCat_mem_frobeniusMate_rel_pair]
    exact ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩

/-- `relCatFrobeniusMate` preserves empty relations `RelCat.emptyHom`. -/
@[simp]
theorem relCat_frobeniusMate_emptyHom (Y A B : RelCat.{u}) :
    relCatFrobeniusMate Y (RelCat.emptyHom (Y ⊗ B) A) = RelCat.emptyHom (A ⊗ Y) B :=
  RelCat.hom_ext fun p b ↦ by
    rw [relCat_mem_frobeniusMate_rel_pair]
    exact ⟨False.elim, False.elim⟩

/-- Relational converse of `relCatFrobeniusMate Y g` equals the right Frobenius mate of
`(β_ B Y).hom ≫ g`. -/
theorem relCat_converseHom_frobeniusMate (Y : RelCat.{u}) {A B : RelCat.{u}}
    (g : Y ⊗ B ⟶ A) :
    RelCat.converseHom (relCatFrobeniusMate Y g) =
      @tensorRightHomEquiv RelCat.{u} _ _ B Y Y A (RelCat.selfExactPairing Y)
        ((β_ B Y).hom ≫ g) := by
  refine RelCat.hom_ext fun b p ↦ ?_
  rw [RelCat.mem_converseHom_rel, relCat_mem_frobeniusMate_rel_pair]
  simp only [tensorRightHomEquiv, Equiv.coe_fn_mk, RelCat.selfExactPairing_coevaluation,
    RelCat.Hom.rel_comp, RelCat.mem_rel_comp, RelCat.mem_rightUnitor_inv_rel,
    RelCat.mem_whiskerLeft_rel, RelCat.mem_selfCoevaluation_rel,
    RelCat.mem_associator_inv_rel, RelCat.mem_whiskerRight_rel, RelCat.mem_braiding_hom_rel]
  constructor
  · intro hg
    exact ⟨(b, PUnit.unit), rfl, (b, (p.2, p.2)), ⟨rfl, rfl⟩,
      ((b, p.2), p.2), ⟨rfl, rfl, rfl⟩, ⟨(p.2, b), ⟨rfl, rfl⟩, hg⟩, rfl⟩
  · rintro ⟨⟨b₁, u₁⟩, hb, ⟨b₂, ⟨y₁, y₂⟩⟩, ⟨hr₁, hy₁⟩, ⟨⟨b₃, y₃⟩, y₄⟩, ⟨hr₃a, hr₃b, hr₃c⟩,
      ⟨⟨y₆, b₆⟩, ⟨hs₁a, hs₁b⟩, hg⟩, hy₂⟩
    have hy : y₆ = p.2 := hs₁a.symm.trans (hr₃b.symm.trans (hy₁.trans (hr₃c.trans hy₂)))
    have hb' : b₆ = b := hs₁b.symm.trans (hr₃a.symm.trans (hr₁.symm.trans hb.symm))
    have hpair : ((y₆, b₆) : RelCat.asType (Y ⊗ B)) = (p.2, b) := Prod.ext hy hb'
    rwa [← hpair]

/-- Relational membership of `RelCat.converseHom (relCatFrobeniusMate Y g)`. -/
theorem relCat_mem_converseHom_frobeniusMate_rel (Y : RelCat.{u}) {A B : RelCat.{u}}
    (g : Y ⊗ B ⟶ A) (b : RelCat.asType B) (a : RelCat.asType A) (y : RelCat.asType Y) :
    (b, ((a, y) : RelCat.asType (A ⊗ Y))) ∈
        (RelCat.converseHom (relCatFrobeniusMate Y g)).rel ↔
      (((y, b) : RelCat.asType (Y ⊗ B)), a) ∈ g.rel :=
  relCat_mem_frobeniusMate_rel Y g a y b

/-- At `Y = 𝟙_ RelCat.{u}`, `relCatFrobeniusMate` turns `(λ_ B).hom ≫ f` into
`(ρ_ A).hom ≫ RelCat.converseHom f`. -/
theorem relCat_frobeniusMate_leftUnitor_comp {A B : RelCat.{u}} (f : B ⟶ A) :
    relCatFrobeniusMate (𝟙_ RelCat.{u}) ((λ_ B).hom ≫ f) =
      (ρ_ A).hom ≫ RelCat.converseHom f := by
  refine RelCat.hom_ext fun p b ↦ ?_
  rw [relCat_mem_frobeniusMate_rel_pair, RelCat.Hom.rel_comp, RelCat.Hom.rel_comp]
  constructor
  · rintro ⟨x, hx, hf⟩
    change b = x at hx
    subst hx
    exact ⟨p.1, rfl, hf⟩
  · rintro ⟨x, hx, hf⟩
    change p.1 = x at hx
    subst hx
    exact ⟨b, rfl, hf⟩

/-- Inverse relational Frobenius mate expressed via `RelCat.converseHom` and right Frobenius
reciprocity. -/
theorem relCat_frobeniusMate_symm_eq_converse_mate (Y : RelCat.{u}) {A B : RelCat.{u}}
    (h : A ⊗ Y ⟶ B) :
    (relCatFrobeniusMateEquiv Y).symm h =
      (β_ Y B).hom ≫ (@tensorRightHomEquiv RelCat.{u} _ _ B Y Y A
        (RelCat.selfExactPairing Y)).symm (RelCat.converseHom h) := by
  have heq := (relCatFrobeniusMateEquiv Y).apply_symm_apply h
  rw [relCat_frobeniusMate_equiv_apply] at heq
  conv_rhs => rw [← heq]
  rw [relCat_converseHom_frobeniusMate, Equiv.symm_apply_apply, ← Category.assoc,
    SymmetricCategory.symmetry, Category.id_comp]

/-- Cyclic 3-fold triality of `relCatFrobeniusMate`: iterating `relCatFrobeniusMate` three
times along `(Y, A, B)` recovers the original morphism `g`. -/
theorem relCat_frobeniusMate_triality (Y : RelCat.{u}) {A B : RelCat.{u}}
    (g : Y ⊗ B ⟶ A) :
    relCatFrobeniusMate B (relCatFrobeniusMate A (relCatFrobeniusMate Y g)) = g := by
  refine RelCat.hom_ext fun p a ↦ ?_
  have h1 := relCat_mem_frobeniusMate_rel_pair B
    (relCatFrobeniusMate A (relCatFrobeniusMate Y g)) p a
  have h2 := relCat_mem_frobeniusMate_rel_pair A (relCatFrobeniusMate Y g) (p.2, a) p.1
  have h3 := relCat_mem_frobeniusMate_rel_pair Y g (a, p.1) p.2
  exact h1.trans (h2.trans h3)

end RelCatCenterAndFrobenius

/-! ### 5. Concrete non-vacuity witnesses on `ULift.{u} Bool` -/

section NonVacuityWitnesses

open scoped CategoryTheory.RelCat

/-- Non-trivial swap witness for `relCat_symmetricHalfBraiding_canon` on `ULift.{u} Bool`:
the component at `U = RelCat.ofType (ULift.{u} Bool)` maps `(true, false)` to `(false, true)`
and is therefore distinct from the identity morphism. -/
theorem relCat_witness_symmetricHalfBraiding_bool_ne_id :
    ((relCat_symmetricHalfBraiding_canon (RelCat.ofType (ULift.{u} Bool))).β
        (RelCat.ofType (ULift.{u} Bool))).hom ≠
      𝟙 (RelCat.ofType (ULift.{u} Bool) ⊗ RelCat.ofType (ULift.{u} Bool)) := by
  intro h
  have hmem :
      (((ULift.up true, ULift.up false) : RelCat.asType
          (RelCat.ofType (ULift.{u} Bool) ⊗ RelCat.ofType (ULift.{u} Bool))),
        ((ULift.up false, ULift.up true) : RelCat.asType
          (RelCat.ofType (ULift.{u} Bool) ⊗ RelCat.ofType (ULift.{u} Bool)))) ∈
        ((relCat_symmetricHalfBraiding_canon (RelCat.ofType (ULift.{u} Bool))).β
          (RelCat.ofType (ULift.{u} Bool))).hom.rel :=
    (relCat_symmetricHalfBraiding_canon_hom_rel _ _ _ _).mpr ⟨rfl, rfl⟩
  rw [h] at hmem
  have heq : (ULift.up true : ULift.{u} Bool) = ULift.up false :=
    (Prod.mk.inj (hmem : (ULift.up true, ULift.up false) = (ULift.up false, ULift.up true))).1
  exact Bool.false_ne_true (congrArg ULift.down heq).symm

/-- Distinctness of `RelCat.topHom` and `𝟙` on `ULift.{u} Bool`. -/
theorem relCat_witness_topHom_ne_id_bool :
    RelCat.topHom (RelCat.ofType (ULift.{u} Bool)) (RelCat.ofType (ULift.{u} Bool)) ≠
      𝟙 (RelCat.ofType (ULift.{u} Bool)) := by
  intro h
  have hmem : (ULift.up true, ULift.up false) ∈
      (RelCat.topHom (RelCat.ofType (ULift.{u} Bool)) (RelCat.ofType (ULift.{u} Bool))).rel :=
    trivial
  rw [h] at hmem
  exact Bool.false_ne_true (congrArg ULift.down hmem).symm

/-- Distinctness of `𝟙` and `RelCat.emptyHom` on `ULift.{u} Bool`. -/
theorem relCat_witness_id_ne_emptyHom_bool :
    𝟙 (RelCat.ofType (ULift.{u} Bool)) ≠
      RelCat.emptyHom (RelCat.ofType (ULift.{u} Bool)) (RelCat.ofType (ULift.{u} Bool)) := by
  intro h
  have hmem : (ULift.up true, ULift.up true) ∈
      RelCat.Hom.rel (𝟙 (RelCat.ofType (ULift.{u} Bool))) := rfl
  rw [h] at hmem
  exact hmem

/-- Distinctness of `RelCat.topHom` and `RelCat.emptyHom` on `ULift.{u} Bool`. -/
theorem relCat_witness_topHom_ne_emptyHom_bool :
    RelCat.topHom (RelCat.ofType (ULift.{u} Bool)) (RelCat.ofType (ULift.{u} Bool)) ≠
      RelCat.emptyHom (RelCat.ofType (ULift.{u} Bool)) (RelCat.ofType (ULift.{u} Bool)) := by
  intro h
  have hmem : (ULift.up true, ULift.up true) ∈
      (RelCat.topHom (RelCat.ofType (ULift.{u} Bool)) (RelCat.ofType (ULift.{u} Bool))).rel :=
    trivial
  rw [h] at hmem
  exact hmem

/-- Non-trivial relational Frobenius mate witness on `ULift.{u} Bool`: taking `g` to be the
singleton relation `{((true, false), true)}`, its Frobenius mate relates `(true, true)` to
`false`, excludes `(true, true) ↦ true`, and is distinct from `g`, `emptyHom`, and `topHom`. -/
theorem relCat_witness_frobeniusMate_bool :
    let B := RelCat.ofType (ULift.{u} Bool)
    let g : B ⊗ B ⟶ B := RelCat.Hom.ofRel {((ULift.up true, ULift.up false), ULift.up true)}
    (((ULift.up true, ULift.up true), ULift.up false) ∈ (relCatFrobeniusMate B g).rel ∧
      ((ULift.up true, ULift.up true), ULift.up true) ∉ (relCatFrobeniusMate B g).rel) ∧
      relCatFrobeniusMate B g ≠ g ∧
      relCatFrobeniusMate B g ≠ RelCat.emptyHom (B ⊗ B) B ∧
      relCatFrobeniusMate B g ≠ RelCat.topHom (B ⊗ B) B := by
  intro B g
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact (relCat_mem_frobeniusMate_rel B g (ULift.up true) (ULift.up true)
      (ULift.up false)).mpr rfl
  · intro h
    have h' := (relCat_mem_frobeniusMate_rel B g (ULift.up true) (ULift.up true)
      (ULift.up true)).mp h
    have hdown := congrArg (fun p : (ULift.{u} Bool × ULift.{u} Bool) × ULift.{u} Bool ↦
      p.1.2.down) h'
    exact Bool.false_ne_true hdown.symm
  · intro heq
    have hmem : (((ULift.up true, ULift.up true) : RelCat.asType (B ⊗ B)), ULift.up false) ∈
        (relCatFrobeniusMate B g).rel :=
      (relCat_mem_frobeniusMate_rel B g (ULift.up true) (ULift.up true) (ULift.up false)).mpr rfl
    rw [heq] at hmem
    have hdown := congrArg (fun p : (ULift.{u} Bool × ULift.{u} Bool) × ULift.{u} Bool ↦
      p.2.down) hmem
    exact Bool.false_ne_true hdown
  · intro heq
    have hmem : (((ULift.up true, ULift.up true) : RelCat.asType (B ⊗ B)), ULift.up false) ∈
        (relCatFrobeniusMate B g).rel :=
      (relCat_mem_frobeniusMate_rel B g (ULift.up true) (ULift.up true) (ULift.up false)).mpr rfl
    rw [heq] at hmem
    exact hmem
  · intro heq
    have hmem : (((ULift.up true, ULift.up true) : RelCat.asType (B ⊗ B)), ULift.up true) ∈
        (RelCat.topHom (B ⊗ B) B).rel := trivial
    rw [← heq] at hmem
    have h' := (relCat_mem_frobeniusMate_rel B g (ULift.up true) (ULift.up true)
      (ULift.up true)).mp hmem
    have hdown := congrArg (fun p : (ULift.{u} Bool × ULift.{u} Bool) × ULift.{u} Bool ↦
      p.1.2.down) h'
    exact Bool.false_ne_true hdown.symm

/-- Non-trivial `ULift.{u} Bool` witness for `relCat_prodHom_monoidalComp`: composing
`RelCat.prodHom` of two asymmetric relations yields a non-empty, non-total composite matching
`RelCat.prodHom (f₁ ≫ f₂) (g₁ ≫ g₂)`. -/
theorem relCat_witness_prodHom_monoidalComp_bool :
    let B := RelCat.ofType (ULift.{u} Bool)
    let f₁ : B ⟶ B := RelCat.Hom.ofRel {(ULift.up false, ULift.up true)}
    let f₂ : B ⟶ B := RelCat.Hom.ofRel {(ULift.up true, ULift.up false)}
    let g₁ : B ⟶ B := RelCat.Hom.ofRel {(ULift.up true, ULift.up true),
      (ULift.up true, ULift.up false)}
    let g₂ : B ⟶ B := RelCat.Hom.ofRel {(ULift.up false, ULift.up true)}
    RelCat.prodHom f₁ g₁ ≫ RelCat.prodHom f₂ g₂ = RelCat.prodHom (f₁ ≫ f₂) (g₁ ≫ g₂) ∧
      ((ULift.up false, ULift.up true), (ULift.up false, ULift.up true)) ∈
        (RelCat.prodHom f₁ g₁ ≫ RelCat.prodHom f₂ g₂).rel ∧
      RelCat.prodHom f₁ g₁ ≫ RelCat.prodHom f₂ g₂ ≠ RelCat.emptyHom (B ⊗ B) (B ⊗ B) ∧
      RelCat.prodHom f₁ g₁ ≫ RelCat.prodHom f₂ g₂ ≠ RelCat.topHom (B ⊗ B) (B ⊗ B) := by
  intro B f₁ f₂ g₁ g₂
  have hcomp : ((ULift.up false, ULift.up true), (ULift.up false, ULift.up true)) ∈
      (RelCat.prodHom (f₁ ≫ f₂) (g₁ ≫ g₂)).rel :=
    (relCat_mem_prodHom_rel (f₁ ≫ f₂) (g₁ ≫ g₂) (ULift.up false, ULift.up true)
      (ULift.up false, ULift.up true)).mpr
      ⟨⟨ULift.up true, rfl, rfl⟩, ⟨ULift.up false, Or.inr rfl, rfl⟩⟩
  refine ⟨relCat_prodHom_monoidalComp f₁ g₁ f₂ g₂, ?_, ?_, ?_⟩
  · rw [relCat_prodHom_monoidalComp]; exact hcomp
  · intro heq
    have hmem := hcomp
    rw [← relCat_prodHom_monoidalComp, heq] at hmem
    exact hmem
  · intro heq
    have hmem : ((ULift.up true, ULift.up true), (ULift.up true, ULift.up true)) ∈
        (RelCat.topHom (B ⊗ B) (B ⊗ B)).rel := trivial
    rw [← heq, relCat_prodHom_monoidalComp] at hmem
    have hf := ((relCat_mem_prodHom_rel (f₁ ≫ f₂) (g₁ ≫ g₂) (ULift.up true, ULift.up true)
      (ULift.up true, ULift.up true)).mp hmem).1
    rcases hf with ⟨_, hf₁, _⟩
    have hdown := congrArg (fun p : ULift.{u} Bool × ULift.{u} Bool ↦ p.1.down) hf₁
    exact Bool.false_ne_true hdown.symm

end NonVacuityWitnesses

end CategoryTheory.DrinfeldCenterComodInterop
