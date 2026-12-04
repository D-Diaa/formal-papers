module

public import PaperLib.CategoryTheory.Monoidal.Traced
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Basic
public import Mathlib.CategoryTheory.Idempotents.Biproducts
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Field.Rat
import TauCeti.CategoryTheory.Monoidal.Scalar

/-!
# Spherical Quantum Dimensions, Idempotent Splittings, and Traced Monoidal Categories

This module bridges the pivotal/spherical trace calculus of `TauCeti` with the Joyal–Street–Verity
traced symmetric monoidal and Conway operator framework of `CategoryTheory.TracedSymmetricCategory`
and the idempotent-splitting / Karoubi envelope formalism of `CategoryTheory.Idempotents.Karoubi`.

## Main declarations

* **Pivotal and spherical cyclicity**: `pivotalTrace_cyclicity_comp`, `leftTrace_cyclicity_triple`,
  `rightTrace_cyclicity_triple`, `pivotalTrace_conj`, `pivotalTrace_rightAdjointMate_swap`,
  `sphericalTrace_cyclicity_comp`, `sphericalTrace_cyclicity_triple`, `sphericalTrace_conj`.
* **Compact closed, JSV trace, and Conway operator bridge**:
  `rightTrace_eq_compactClosedTrace`, `leftTrace_eq_compactClosedTrace`,
  `sphericalTrace_eq_compactClosedTrace`, `sphericalTrace_eq_tracedSymmetricTrace`,
  `quantumDim_eq_compactClosedTrace_id`, `quantumDim_eq_tracedSymmetricTrace_id`,
  `sphericalTrace_tensorObj_eq_trace_compactClosedTrace`,
  `sphericalTrace_tensorObj_eq_tracedSymmetricTrace`,
  `compactClosedTrace_whiskerLeft_eq_scalar`,
  `compactClosedTrace_tensorHom_eq_comp_sphericalTrace`,
  `compactClosedTrace_whiskerRight_eq_comp_quantumDim`,
  `conwayOperatorOfRightRigid`, `conwayOperator_unique_of_rigid`,
  `conwayFix_eq_compactClosedTrace`, `sphericalTrace_eq_ofConwayOperator_trace`.
* **Quantum dimension multiplicativity**: `quantumDim_tensor_mul_simp`,
  `quantumDim_tensor_comm`, `quantumDim_tensor_three`, `quantumDim_tensor_assoc`,
  `quantumDim_unit_eq_id`, `quantumDim_rightDual_eq`.
* **Idempotent splittings and Karoubi envelope**: `leftTrace_idempotent_eq_leftDim_of_split`,
  `rightTrace_idempotent_eq_rightDim_of_split`,
  `sphericalTrace_idempotent_eq_quantumDim_of_split`,
  `leftDim_idempotentSplit_add`, `rightDim_idempotentSplit_add`,
  `quantumDim_idempotentSplit_add`, `sphericalTrace_idempotentSplit_add`,
  `sphericalTrace_finite_orthogonalIdempotents_sum`,
  `quantumDim_finite_orthogonalIdempotents_sum`,
  `sphericalTrace_karoubi_hom_eq_of_split`,
  `sphericalTrace_karoubi_idempotent_eq_quantumDim_of_iso`,
  `quantumDim_karoubi_complement_add`, `quantumDim_karoubi_split_add`.
* **Functoriality and trace preservation**: `monoidalFunctor_preserves_quantumDim`,
  `monoidalFunctor_preserves_sphericalTrace`, `monoidalFunctor_preserves_leftDim_and_rightDim`,
  `braidedMonoidalFunctor_preserves_quantumDim`,
  `braidedMonoidalFunctor_preservesTrace_of_rightRigid`,
  `preservesTrace_preserves_quantumDim`.
* **Concrete non-vacuity witnesses**: `fgModuleCatRat_traced_quantumDim_split`,
  `fgModuleCatRat_traced_proj_eq_compactClosedTrace`,
  `discretePUnit_conway_unique_and_trace_bridge`.

## Axioms

All results in this module rely solely on standard Lean axioms.
-/

public section

universe v v₁ v₂ u u₁ u₂

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
  CategoryTheory.Idempotents

namespace CategoryTheory.SphericalTracedInterop

/-! ### 1. Pivotal and spherical trace cyclicity -/

section Cyclicity

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [TauCeti.PivotalCategory C]

/-- Cyclicity of both the left and right pivotal traces on compositions `f ≫ g`. -/
theorem pivotalTrace_cyclicity_comp {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    TauCeti.leftTrace (f ≫ g) = TauCeti.leftTrace (g ≫ f) ∧
      TauCeti.rightTrace (f ≫ g) = TauCeti.rightTrace (g ≫ f) :=
  ⟨TauCeti.leftTrace_comm f g, TauCeti.rightTrace_comm f g⟩

/-- Triple cyclicity of the left pivotal trace: `leftTrace (f ≫ g ≫ h) = leftTrace (h ≫ f ≫ g)`. -/
theorem leftTrace_cyclicity_triple {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ X) :
    TauCeti.leftTrace (f ≫ g ≫ h) = TauCeti.leftTrace (h ≫ f ≫ g) := by
  rw [← Category.assoc, TauCeti.leftTrace_comm (f ≫ g) h]

/-- Triple cyclicity of the right pivotal trace:
`rightTrace (f ≫ g ≫ h) = rightTrace (h ≫ f ≫ g)`. -/
theorem rightTrace_cyclicity_triple {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ X) :
    TauCeti.rightTrace (f ≫ g ≫ h) = TauCeti.rightTrace (h ≫ f ≫ g) := by
  rw [← Category.assoc, TauCeti.rightTrace_comm (f ≫ g) h]

/-- Conjugation invariance of both left and right pivotal traces under an isomorphism
`e : X ≅ Y`. -/
theorem pivotalTrace_conj {X Y : C} (e : X ≅ Y) (f : X ⟶ X) :
    TauCeti.leftTrace (e.inv ≫ f ≫ e.hom) = TauCeti.leftTrace f ∧
      TauCeti.rightTrace (e.inv ≫ f ≫ e.hom) = TauCeti.rightTrace f :=
  ⟨TauCeti.leftTrace_conj e f, TauCeti.rightTrace_conj e f⟩

/-- Taking the right adjoint mate `fᘁ` swaps the left and right pivotal traces. -/
theorem pivotalTrace_rightAdjointMate_swap {X : C} (f : X ⟶ X) :
    TauCeti.leftTrace (fᘁ) = TauCeti.rightTrace f ∧
      TauCeti.rightTrace (fᘁ) = TauCeti.leftTrace f :=
  ⟨TauCeti.leftTrace_rightAdjointMate f, TauCeti.rightTrace_rightAdjointMate f⟩

variable [TauCeti.SphericalCategory C]

/-- Cyclicity of the spherical trace on compositions `f ≫ g`. -/
theorem sphericalTrace_cyclicity_comp {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    TauCeti.trace (f ≫ g) = TauCeti.trace (g ≫ f) :=
  TauCeti.trace_comm f g

/-- Triple cyclicity of the spherical trace: `trace (f ≫ g ≫ h) = trace (h ≫ f ≫ g)`. -/
theorem sphericalTrace_cyclicity_triple {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ X) :
    TauCeti.trace (f ≫ g ≫ h) = TauCeti.trace (h ≫ f ≫ g) := by
  rw [← Category.assoc, TauCeti.trace_comm (f ≫ g) h]

/-- Conjugation invariance of the spherical trace under an isomorphism `e : X ≅ Y`. -/
theorem sphericalTrace_conj {X Y : C} (e : X ≅ Y) (f : X ⟶ X) :
    TauCeti.trace (e.inv ≫ f ≫ e.hom) = TauCeti.trace f :=
  TauCeti.trace_conj e f

end Cyclicity

/-! ### 2. Spherical trace, compact closed trace, JSV trace, and Conway operator bridge -/

private lemma compactClosedTrace_eq {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [RightRigidCategory C] (X : C) {A B : C} (f : A ⊗ X ⟶ B ⊗ X) :
    compactClosedTrace X f =
      (ρ_ A).inv ≫ A ◁ η_ X Xᘁ ≫ (α_ A X Xᘁ).inv ≫ f ▷ Xᘁ ≫ (α_ B X Xᘁ).hom ≫
        B ◁ (β_ X Xᘁ).hom ≫ B ◁ ε_ X Xᘁ ≫ (ρ_ B).hom :=
  rfl

section CompactClosedBridge

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [RigidCategory C]

private lemma compactClosedTrace_unit_whiskerLeft {X : C} (f : X ⟶ X) :
    compactClosedTrace X (𝟙_ C ◁ f) =
      η_ X Xᘁ ≫ f ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ := by
  rw [compactClosedTrace_eq]
  have h1 : (α_ (𝟙_ C) X Xᘁ).inv ≫ (𝟙_ C ◁ f) ▷ Xᘁ ≫ (α_ (𝟙_ C) X Xᘁ).hom =
      𝟙_ C ◁ (f ▷ Xᘁ) := by
    simp only [whisker_assoc, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id]
  have hρinv : (ρ_ (𝟙_ C)).inv = (λ_ (𝟙_ C)).inv := by monoidal
  have hρhom : (ρ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom := by monoidal
  rw [hρinv, hρhom, reassoc_of% h1, ← whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, leftUnitor_naturality,
    Iso.inv_hom_id_assoc]
  simp only [Category.assoc]

/-- In a symmetric rigid category with its canonical pivotal structure, the right pivotal trace
equals the compact closed trace of `𝟙_ C ◁ f`. -/
theorem rightTrace_eq_compactClosedTrace {X : C} (f : X ⟶ X) :
    TauCeti.rightTrace f = compactClosedTrace X (𝟙_ C ◁ f) := by
  rw [TauCeti.rightTrace_eq_braiding, compactClosedTrace_unit_whiskerLeft]

/-- In a symmetric rigid category with its canonical pivotal structure, the left pivotal trace
equals the compact closed trace of `𝟙_ C ◁ f`. -/
theorem leftTrace_eq_compactClosedTrace {X : C} (f : X ⟶ X) :
    TauCeti.leftTrace f = compactClosedTrace X (𝟙_ C ◁ f) := by
  rw [TauCeti.leftTrace_eq_rightTrace_of_symmetric, rightTrace_eq_compactClosedTrace]

/-- In a symmetric rigid category with its canonical spherical structure, the spherical trace of
an endomorphism `f : X ⟶ X` agrees with the compact closed JSV trace of `𝟙_ C ◁ f`. -/
theorem sphericalTrace_eq_compactClosedTrace {X : C} (f : X ⟶ X) :
    TauCeti.trace f = compactClosedTrace X (𝟙_ C ◁ f) := by
  rw [TauCeti.trace_eq_rightTrace, rightTrace_eq_compactClosedTrace]

/-- In a symmetric rigid category equipped with any `TracedSymmetricCategory` structure, the
spherical trace of `f : X ⟶ X` equals `TracedSymmetricCategory.trace X (𝟙_ C ◁ f)`. -/
theorem sphericalTrace_eq_tracedSymmetricTrace [t : TracedSymmetricCategory C] {X : C}
    (f : X ⟶ X) :
    TauCeti.trace f = TracedSymmetricCategory.trace X (𝟙_ C ◁ f) := by
  rw [sphericalTrace_eq_compactClosedTrace, tracedSymmetricCategory_eq_ofRightRigid t]
  rfl

/-- The quantum dimension of `X` equals the compact closed trace of `𝟙 (𝟙_ C ⊗ X)`. -/
theorem quantumDim_eq_compactClosedTrace_id (X : C) :
    TauCeti.quantumDim X = compactClosedTrace X (𝟙 (𝟙_ C ⊗ X)) := by
  rw [← TauCeti.trace_id, sphericalTrace_eq_compactClosedTrace, whiskerLeft_id]

/-- For any `TracedSymmetricCategory` structure on a symmetric rigid category, the quantum
dimension of `X` equals `TracedSymmetricCategory.trace X (𝟙 (𝟙_ C ⊗ X))`. -/
theorem quantumDim_eq_tracedSymmetricTrace_id [t : TracedSymmetricCategory C] (X : C) :
    TauCeti.quantumDim X = TracedSymmetricCategory.trace X (𝟙 (𝟙_ C ⊗ X)) := by
  rw [← TauCeti.trace_id, sphericalTrace_eq_tracedSymmetricTrace, whiskerLeft_id]

/-- Taking the spherical trace of an endomorphism `h : A ⊗ X ⟶ A ⊗ X` is equivalent to taking
its partial compact closed trace along `X` and then taking the spherical trace on `A`. -/
theorem sphericalTrace_tensorObj_eq_trace_compactClosedTrace {A X : C} (h : A ⊗ X ⟶ A ⊗ X) :
    TauCeti.trace h = TauCeti.trace (compactClosedTrace X h) := by
  rw [TauCeti.trace_eq_rightTrace, TauCeti.trace_eq_rightTrace, TauCeti.rightTrace_tensorObj]
  congr 1
  rw [compactClosedTrace_eq, TauCeti.pivotalExactPairing_evaluation_eq_braiding, whiskerLeft_comp]
  simp only [Category.assoc]

/-- For any `TracedSymmetricCategory` structure on a symmetric rigid category, the spherical
trace on `A ⊗ X` factors through partial tracing along `X`. -/
theorem sphericalTrace_tensorObj_eq_tracedSymmetricTrace [t : TracedSymmetricCategory C]
    {A X : C} (h : A ⊗ X ⟶ A ⊗ X) :
    TauCeti.trace h = TauCeti.trace (TracedSymmetricCategory.trace X h) := by
  rw [sphericalTrace_tensorObj_eq_trace_compactClosedTrace,
    tracedSymmetricCategory_eq_ofRightRigid t]
  rfl

/-- Tracing a left-whiskered endomorphism `B ◁ g` along `X` acts on `B` by right scalar
multiplication with `TauCeti.trace g`. -/
theorem compactClosedTrace_whiskerLeft_eq_scalar {B X : C} (g : X ⟶ X) :
    compactClosedTrace X (B ◁ g) = (ρ_ B).inv ≫ B ◁ TauCeti.trace g ≫ (ρ_ B).hom := by
  let _ : TracedSymmetricCategory C := TracedSymmetricCategory.ofRightRigid
  have hsup := TracedSymmetricCategory.superposing B (𝟙_ C ◁ g)
  have hinner : (ρ_ B).inv ▷ X ≫ (α_ B (𝟙_ C) X).hom ≫ B ◁ (𝟙_ C ◁ g) ≫
      (α_ B (𝟙_ C) X).inv ≫ (ρ_ B).hom ▷ X = B ◁ g := by
    have h1 : (ρ_ B).inv ▷ X ≫ (α_ B (𝟙_ C) X).hom = B ◁ (λ_ X).inv := by monoidal
    have h2 : (α_ B (𝟙_ C) X).inv ≫ (ρ_ B).hom ▷ X = B ◁ (λ_ X).hom := by monoidal
    rw [reassoc_of% h1, h2, ← whiskerLeft_comp, ← whiskerLeft_comp, leftUnitor_naturality,
      Iso.inv_hom_id_assoc]
  calc
    compactClosedTrace X (B ◁ g)
        = TracedSymmetricCategory.trace X ((ρ_ B).inv ▷ X ≫
            ((α_ B (𝟙_ C) X).hom ≫ B ◁ (𝟙_ C ◁ g) ≫ (α_ B (𝟙_ C) X).inv) ≫
            (ρ_ B).hom ▷ X) := by
          simp only [Category.assoc, hinner]
          rfl
    _ = (ρ_ B).inv ≫
          TracedSymmetricCategory.trace X
            ((α_ B (𝟙_ C) X).hom ≫ B ◁ (𝟙_ C ◁ g) ≫ (α_ B (𝟙_ C) X).inv) ≫ (ρ_ B).hom := by
          rw [TracedSymmetricCategory.tightening_left, TracedSymmetricCategory.tightening_right]
    _ = (ρ_ B).inv ≫ B ◁ compactClosedTrace X (𝟙_ C ◁ g) ≫ (ρ_ B).hom := by
          rw [hsup]
          rfl
    _ = (ρ_ B).inv ≫ B ◁ TauCeti.trace g ≫ (ρ_ B).hom := by
          rw [sphericalTrace_eq_compactClosedTrace]

/-- Tracing a tensor product `f ⊗ₘ g` along `X` equals composing `f` with right scalar
multiplication by `TauCeti.trace g`. -/
theorem compactClosedTrace_tensorHom_eq_comp_sphericalTrace {A B X : C}
    (f : A ⟶ B) (g : X ⟶ X) :
    compactClosedTrace X (f ⊗ₘ g) = f ≫ (ρ_ B).inv ≫ B ◁ TauCeti.trace g ≫ (ρ_ B).hom := by
  let _ : TracedSymmetricCategory C := TracedSymmetricCategory.ofRightRigid
  change TracedSymmetricCategory.trace X (f ⊗ₘ g) = _
  rw [tensorHom_def, TracedSymmetricCategory.tightening_left]
  exact congrArg (f ≫ ·) (compactClosedTrace_whiskerLeft_eq_scalar g)

/-- Tracing a right-whiskered morphism `f ▷ X` along `X` multiplies `f` by
`TauCeti.quantumDim X`. -/
theorem compactClosedTrace_whiskerRight_eq_comp_quantumDim {A B : C} (f : A ⟶ B) (X : C) :
    compactClosedTrace X (f ▷ X) =
      f ≫ (ρ_ B).inv ≫ B ◁ TauCeti.quantumDim X ≫ (ρ_ B).hom := by
  have h := compactClosedTrace_tensorHom_eq_comp_sphericalTrace f (𝟙 X)
  simpa only [tensorHom_id, TauCeti.trace_id] using h

end CompactClosedBridge

section ConwayBridge

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [SymmetricCategory C]

/-- Canonical Conway operator on a symmetric Cartesian right-rigid category, obtained from
`TracedSymmetricCategory.ofRightRigid` via Hasegawa's bijection. Not registered as a global
instance to avoid typeclass diamonds. -/
@[instance_reducible]
noncomputable def conwayOperatorOfRightRigid [RightRigidCategory C] : ConwayOperator C :=
  @ConwayOperator.ofTracedSymmetricCategory C _ _ _ TracedSymmetricCategory.ofRightRigid

/-- Any two Conway operators on a symmetric Cartesian right-rigid category coincide. -/
theorem conwayOperator_unique_of_rigid [RightRigidCategory C]
    (c₁ c₂ : ConwayOperator C) : c₁ = c₂ :=
  (conwayOperatorEquivTracedSymmetricCategory C).injective
    (tracedSymmetricCategory_unique_of_rightRigid _ _)

/-- In a symmetric Cartesian right-rigid category with a Conway operator, the parametrized fixed
point `c.fix X f` coincides with `compactClosedTrace X (lift f f)`. -/
theorem conwayFix_eq_compactClosedTrace [RightRigidCategory C] (c : ConwayOperator C)
    (X : C) {A : C} (f : A ⊗ X ⟶ X) :
    c.fix X f = compactClosedTrace X (CartesianMonoidalCategory.lift f f) := by
  have hc : c = conwayOperatorOfRightRigid :=
    conwayOperator_unique_of_rigid c conwayOperatorOfRightRigid
  subst hc
  rfl

/-- In a symmetric Cartesian rigid category with a Conway operator, the spherical trace of an
endomorphism `f : X ⟶ X` agrees with the trace induced by the Conway operator on `𝟙_ C ◁ f`. -/
theorem sphericalTrace_eq_ofConwayOperator_trace [RigidCategory C] (c : ConwayOperator C)
    {X : C} (f : X ⟶ X) :
    TauCeti.trace f =
      (@TracedSymmetricCategory.ofConwayOperator C _ _ _ c).trace X (𝟙_ C ◁ f) :=
  @sphericalTrace_eq_tracedSymmetricTrace C _ _ _ _
    (@TracedSymmetricCategory.ofConwayOperator C _ _ _ c) X f

end ConwayBridge

/-! ### 3. Quantum dimension multiplicativity and monoidal algebra -/

section QuantumDimAlgebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [TauCeti.PivotalCategory C] [TauCeti.SphericalCategory C]

/-- Multiplicativity of quantum dimension on tensor products:
`quantumDim (X ⊗ Y) = quantumDim X ≫ quantumDim Y`. -/
theorem quantumDim_tensor_mul_simp (X Y : C) :
    TauCeti.quantumDim (X ⊗ Y) = TauCeti.quantumDim X ≫ TauCeti.quantumDim Y :=
  TauCeti.quantumDim_tensor X Y

/-- Quantum dimension is symmetric on tensor products by Eckmann–Hilton commutativity of
`End (𝟙_ C)`: `quantumDim (X ⊗ Y) = quantumDim (Y ⊗ X)`. -/
theorem quantumDim_tensor_comm (X Y : C) :
    TauCeti.quantumDim (X ⊗ Y) = TauCeti.quantumDim (Y ⊗ X) := by
  rw [TauCeti.quantumDim_tensor, TauCeti.quantumDim_tensor, TauCeti.scalar_comm]

/-- Triple multiplicativity of quantum dimension on `(X ⊗ Y) ⊗ Z`. -/
theorem quantumDim_tensor_three (X Y Z : C) :
    TauCeti.quantumDim ((X ⊗ Y) ⊗ Z) =
      TauCeti.quantumDim X ≫ TauCeti.quantumDim Y ≫ TauCeti.quantumDim Z := by
  rw [TauCeti.quantumDim_tensor, TauCeti.quantumDim_tensor, Category.assoc]

/-- Associativity of quantum dimension on triple tensor products. -/
theorem quantumDim_tensor_assoc (X Y Z : C) :
    TauCeti.quantumDim ((X ⊗ Y) ⊗ Z) = TauCeti.quantumDim (X ⊗ (Y ⊗ Z)) :=
  TauCeti.quantumDim_congr (α_ X Y Z)

/-- The quantum dimension of the monoidal unit is the identity scalar. -/
theorem quantumDim_unit_eq_id : TauCeti.quantumDim (𝟙_ C) = 𝟙 (𝟙_ C) :=
  TauCeti.quantumDim_unit

/-- The quantum dimension of a right dual agrees with the quantum dimension of the object. -/
theorem quantumDim_rightDual_eq (X : C) : TauCeti.quantumDim Xᘁ = TauCeti.quantumDim X :=
  TauCeti.quantumDim_rightDual X

end QuantumDimAlgebra

/-! ### 4. Idempotent splittings and the Karoubi envelope -/

section IdempotentSplitting

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [TauCeti.PivotalCategory C]

/-- If an endomorphism `e : X ⟶ X` splits through `Y` via `i ≫ p = 𝟙 Y` and `p ≫ i = e`, then
its left pivotal trace equals `leftDim Y`. -/
theorem leftTrace_idempotent_eq_leftDim_of_split {X Y : C} {e : X ⟶ X}
    {i : Y ⟶ X} {p : X ⟶ Y} (hip : i ≫ p = 𝟙 Y) (hpi : p ≫ i = e) :
    TauCeti.leftTrace e = TauCeti.leftDim Y := by
  rw [← hpi, TauCeti.leftTrace_comm, hip, TauCeti.leftTrace_id]

/-- If an endomorphism `e : X ⟶ X` splits through `Y` via `i ≫ p = 𝟙 Y` and `p ≫ i = e`, then
its right pivotal trace equals `rightDim Y`. -/
theorem rightTrace_idempotent_eq_rightDim_of_split {X Y : C} {e : X ⟶ X}
    {i : Y ⟶ X} {p : X ⟶ Y} (hip : i ≫ p = 𝟙 Y) (hpi : p ≫ i = e) :
    TauCeti.rightTrace e = TauCeti.rightDim Y := by
  rw [← hpi, TauCeti.rightTrace_comm, hip, TauCeti.rightTrace_id]

/-- If an endomorphism `e : X ⟶ X` splits through `Y` via `i ≫ p = 𝟙 Y` and `p ≫ i = e` in a
spherical category, then its spherical trace equals `quantumDim Y`. -/
theorem sphericalTrace_idempotent_eq_quantumDim_of_split [TauCeti.SphericalCategory C]
    {X Y : C} {e : X ⟶ X} {i : Y ⟶ X} {p : X ⟶ Y} (hip : i ≫ p = 𝟙 Y) (hpi : p ≫ i = e) :
    TauCeti.trace e = TauCeti.quantumDim Y := by
  rw [TauCeti.trace_eq_leftTrace, leftTrace_idempotent_eq_leftDim_of_split hip hpi,
    TauCeti.quantumDim_eq_leftDim]

/-- For an isomorphism `α : (toKaroubi C).obj Y ≅ P` in the Karoubi envelope, the spherical trace
of any endomorphism `g : P ⟶ P` equals the spherical trace of `(α.hom ≫ g ≫ α.inv).f` on `Y`. -/
theorem sphericalTrace_karoubi_hom_eq_of_split [TauCeti.SphericalCategory C] {P : Karoubi C}
    {Y : C} (α : (toKaroubi C).obj Y ≅ P) (g : P ⟶ P) :
    TauCeti.trace g.f = TauCeti.trace ((α.hom ≫ g ≫ α.inv).f) := by
  have hpi : α.inv.f ≫ α.hom.f = P.p := by
    have h := congrArg Karoubi.Hom.f α.inv_hom_id
    simpa only [Karoubi.comp_f, Karoubi.id_f] using h
  calc
    TauCeti.trace g.f
        = TauCeti.trace (g.f ≫ P.p) := by rw [Karoubi.comp_p]
    _ = TauCeti.trace ((g.f ≫ α.inv.f) ≫ α.hom.f) := by rw [← hpi, Category.assoc]
    _ = TauCeti.trace (α.hom.f ≫ g.f ≫ α.inv.f) := TauCeti.trace_comm (g.f ≫ α.inv.f) α.hom.f
    _ = TauCeti.trace ((α.hom ≫ g ≫ α.inv).f) := by simp only [Karoubi.comp_f]

/-- If `P : Karoubi C` splits as `(toKaroubi C).obj Y ≅ P`, then `trace P.p = quantumDim Y`. -/
theorem sphericalTrace_karoubi_idempotent_eq_quantumDim_of_iso [TauCeti.SphericalCategory C]
    {P : Karoubi C} {Y : C} (α : (toKaroubi C).obj Y ≅ P) :
    TauCeti.trace P.p = TauCeti.quantumDim Y := by
  have h := sphericalTrace_karoubi_hom_eq_of_split α (𝟙 P)
  rw [← TauCeti.trace_id]
  simpa only [Karoubi.id_f, Category.id_comp, Iso.hom_inv_id, toKaroubi_obj_p] using h

section PreadditiveSplitting

variable [Preadditive C] [MonoidalPreadditive C]

/-- Additivity of `leftDim` across a complementary idempotent splitting of `𝟙 X`. -/
theorem leftDim_idempotentSplit_add {X Y Z : C} (e : X ⟶ X)
    (i : Y ⟶ X) (p : X ⟶ Y) (j : Z ⟶ X) (q : X ⟶ Z)
    (hip : i ≫ p = 𝟙 Y) (hpi : p ≫ i = e)
    (hjq : j ≫ q = 𝟙 Z) (hqj : q ≫ j = 𝟙 X - e) :
    TauCeti.leftDim X = TauCeti.leftDim Y + TauCeti.leftDim Z := by
  have hid : 𝟙 X = e + (𝟙 X - e) := (add_sub_cancel e (𝟙 X)).symm
  rw [← TauCeti.leftTrace_id, hid, TauCeti.leftTrace_add,
    leftTrace_idempotent_eq_leftDim_of_split hip hpi,
    leftTrace_idempotent_eq_leftDim_of_split hjq hqj]

/-- Additivity of `rightDim` across a complementary idempotent splitting of `𝟙 X`. -/
theorem rightDim_idempotentSplit_add {X Y Z : C} (e : X ⟶ X)
    (i : Y ⟶ X) (p : X ⟶ Y) (j : Z ⟶ X) (q : X ⟶ Z)
    (hip : i ≫ p = 𝟙 Y) (hpi : p ≫ i = e)
    (hjq : j ≫ q = 𝟙 Z) (hqj : q ≫ j = 𝟙 X - e) :
    TauCeti.rightDim X = TauCeti.rightDim Y + TauCeti.rightDim Z := by
  have hid : 𝟙 X = e + (𝟙 X - e) := (add_sub_cancel e (𝟙 X)).symm
  rw [← TauCeti.rightTrace_id, hid, TauCeti.rightTrace_add,
    rightTrace_idempotent_eq_rightDim_of_split hip hpi,
    rightTrace_idempotent_eq_rightDim_of_split hjq hqj]

variable [TauCeti.SphericalCategory C]

/-- Additivity of quantum dimension across a complementary idempotent splitting: if `e` splits
through `Y` and `𝟙 X - e` splits through `Z`, then
`quantumDim X = quantumDim Y + quantumDim Z`. -/
theorem quantumDim_idempotentSplit_add {X Y Z : C} (e : X ⟶ X)
    (i : Y ⟶ X) (p : X ⟶ Y) (j : Z ⟶ X) (q : X ⟶ Z)
    (hip : i ≫ p = 𝟙 Y) (hpi : p ≫ i = e)
    (hjq : j ≫ q = 𝟙 Z) (hqj : q ≫ j = 𝟙 X - e) :
    TauCeti.quantumDim X = TauCeti.quantumDim Y + TauCeti.quantumDim Z := by
  rw [TauCeti.quantumDim_eq_leftDim, TauCeti.quantumDim_eq_leftDim, TauCeti.quantumDim_eq_leftDim]
  exact leftDim_idempotentSplit_add e i p j q hip hpi hjq hqj

/-- Additivity of the spherical trace of an arbitrary endomorphism `f : X ⟶ X` across a
complementary idempotent splitting of `X`. -/
theorem sphericalTrace_idempotentSplit_add {X Y Z : C} (e : X ⟶ X)
    (i : Y ⟶ X) (p : X ⟶ Y) (j : Z ⟶ X) (q : X ⟶ Z)
    (hpi : p ≫ i = e) (hqj : q ≫ j = 𝟙 X - e) (f : X ⟶ X) :
    TauCeti.trace f = TauCeti.trace (i ≫ f ≫ p) + TauCeti.trace (j ≫ f ≫ q) := by
  have hf : f = (p ≫ i) ≫ f + (q ≫ j) ≫ f := by
    rw [hpi, hqj, ← Preadditive.add_comp, add_sub_cancel, Category.id_comp]
  conv_lhs => rw [hf]
  rw [TauCeti.trace_add, Category.assoc, Category.assoc,
    TauCeti.trace_comm p (i ≫ f), TauCeti.trace_comm q (j ≫ f),
    Category.assoc, Category.assoc]

/-- Additivity of the spherical trace over a finite decomposition of `𝟙 X` into split
idempotents. -/
theorem sphericalTrace_finite_orthogonalIdempotents_sum {ι : Type*} (s : Finset ι) {X : C}
    (Y : ι → C) (e : ι → (X ⟶ X)) (i : ∀ a, Y a ⟶ X) (p : ∀ a, X ⟶ Y a)
    (hpi : ∀ a ∈ s, p a ≫ i a = e a) (hsum : ∑ a ∈ s, e a = 𝟙 X) (f : X ⟶ X) :
    TauCeti.trace f = ∑ a ∈ s, TauCeti.trace (i a ≫ f ≫ p a) := by
  have hf : f = ∑ a ∈ s, e a ≫ f := by
    rw [← Preadditive.sum_comp, hsum, Category.id_comp]
  conv_lhs => rw [hf]
  rw [TauCeti.trace_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [← hpi a ha, Category.assoc, TauCeti.trace_comm (p a) (i a ≫ f), Category.assoc]

/-- Additivity of quantum dimension over a finite decomposition of `𝟙 X` into split idempotents. -/
theorem quantumDim_finite_orthogonalIdempotents_sum {ι : Type*} (s : Finset ι) {X : C}
    (Y : ι → C) (e : ι → (X ⟶ X)) (i : ∀ a, Y a ⟶ X) (p : ∀ a, X ⟶ Y a)
    (hip : ∀ a ∈ s, i a ≫ p a = 𝟙 (Y a)) (hpi : ∀ a ∈ s, p a ≫ i a = e a)
    (hsum : ∑ a ∈ s, e a = 𝟙 X) :
    TauCeti.quantumDim X = ∑ a ∈ s, TauCeti.quantumDim (Y a) := by
  rw [← TauCeti.trace_id,
    sphericalTrace_finite_orthogonalIdempotents_sum s Y e i p hpi hsum (𝟙 X)]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Category.id_comp, hip a ha, TauCeti.trace_id]

/-- In the Karoubi envelope of a preadditive spherical category, the traces of `P.p` and
`P.complement.p` sum to `quantumDim P.X`. -/
theorem quantumDim_karoubi_complement_add (P : Karoubi C) :
    TauCeti.trace P.p + TauCeti.trace P.complement.p = TauCeti.quantumDim P.X := by
  dsimp only [Karoubi.complement]
  rw [← TauCeti.trace_add, add_sub_cancel, TauCeti.trace_id]

/-- If both `P : Karoubi C` and `P.complement` split in `C` via `(toKaroubi C).obj Y ≅ P` and
`(toKaroubi C).obj Z ≅ P.complement`, then `quantumDim P.X = quantumDim Y + quantumDim Z`. -/
theorem quantumDim_karoubi_split_add {P : Karoubi C} {Y Z : C}
    (α : (toKaroubi C).obj Y ≅ P) (β : (toKaroubi C).obj Z ≅ P.complement) :
    TauCeti.quantumDim P.X = TauCeti.quantumDim Y + TauCeti.quantumDim Z := by
  rw [← quantumDim_karoubi_complement_add P,
    sphericalTrace_karoubi_idempotent_eq_quantumDim_of_iso α,
    sphericalTrace_karoubi_idempotent_eq_quantumDim_of_iso β]

end PreadditiveSplitting

end IdempotentSplitting

/-! ### 5. Monoidal functors preserving traces and quantum dimension -/

section Functoriality

section PivotalFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RigidCategory C]
  [TauCeti.PivotalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [RigidCategory D]
  [TauCeti.PivotalCategory D]

/-- A pivotal monoidal functor preserves both left and right pivotal dimensions up to the unit
coherence morphisms `ε F` and `η F`. -/
theorem monoidalFunctor_preserves_leftDim_and_rightDim (F : C ⥤ D) [F.Monoidal] [F.IsPivotal]
    (X : C) :
    TauCeti.leftDim (F.obj X) =
        Functor.LaxMonoidal.ε F ≫ F.map (TauCeti.leftDim X) ≫ Functor.OplaxMonoidal.η F ∧
      TauCeti.rightDim (F.obj X) =
        Functor.LaxMonoidal.ε F ≫ F.map (TauCeti.rightDim X) ≫ Functor.OplaxMonoidal.η F :=
  ⟨F.leftDim_map X, F.rightDim_map X⟩

variable [TauCeti.SphericalCategory C] [TauCeti.SphericalCategory D]

/-- A pivotal monoidal functor between spherical categories preserves the spherical trace up to
conjugation by `ε F` and `η F`. -/
theorem monoidalFunctor_preserves_sphericalTrace (F : C ⥤ D) [F.Monoidal] [F.IsPivotal]
    {X : C} (f : X ⟶ X) :
    TauCeti.trace (F.map f) =
      Functor.LaxMonoidal.ε F ≫ F.map (TauCeti.trace f) ≫ Functor.OplaxMonoidal.η F :=
  F.trace_map f

/-- A pivotal monoidal functor between spherical categories preserves quantum dimensions up to
conjugation by `ε F` and `η F`. -/
theorem monoidalFunctor_preserves_quantumDim (F : C ⥤ D) [F.Monoidal] [F.IsPivotal] (X : C) :
    TauCeti.quantumDim (F.obj X) =
      Functor.LaxMonoidal.ε F ≫ F.map (TauCeti.quantumDim X) ≫ Functor.OplaxMonoidal.η F :=
  F.quantumDim_map X

end PivotalFunctor

section BraidedTracedFunctor

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]

/-- Every braided strong monoidal functor between symmetric right-rigid categories automatically
preserves the unique traced symmetric monoidal structure. -/
theorem braidedMonoidalFunctor_preservesTrace_of_rightRigid
    [RightRigidCategory C] [tC : TracedSymmetricCategory C]
    [RightRigidCategory D] [tD : TracedSymmetricCategory D]
    (F : C ⥤ D) [F.Braided] : F.PreservesTrace := by
  have htC : tC = TracedSymmetricCategory.ofRightRigid :=
    tracedSymmetricCategory_eq_ofRightRigid tC
  have htD : tD = TracedSymmetricCategory.ofRightRigid :=
    tracedSymmetricCategory_eq_ofRightRigid tD
  subst htC
  subst htD
  let _ : TracedSymmetricCategory C := TracedSymmetricCategory.ofRightRigid
  let _ : TracedSymmetricCategory D := TracedSymmetricCategory.ofRightRigid
  refine ⟨fun X A B f ↦ ?_⟩
  change F.map (compactClosedTrace X f) =
    compactClosedTrace (F.obj X) (μ F A X ≫ F.map f ≫ δ F B X)
  let rX : F.obj Xᘁ ≅ (F.obj X)ᘁ := F.mapRightDualIso X
  have hcoev : η_ (F.obj X) (F.obj X)ᘁ =
      ε F ≫ F.map (η_ X Xᘁ) ≫ δ F X Xᘁ ≫ F.obj X ◁ rX.hom := by
    rw [← reassoc_of% (F.coevaluation_whiskerLeft_mapRightDualIso_inv X)]
    simp only [rX, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]
  have hev : rX.hom ▷ F.obj X ≫ ε_ (F.obj X) (F.obj X)ᘁ =
      μ F Xᘁ X ≫ F.map (ε_ X Xᘁ) ≫ η F :=
    F.mapRightDualIso_hom_whiskerRight_evaluation X
  rw [compactClosedTrace_eq, compactClosedTrace_eq]
  rw [hcoev]
  have hslide :
      F.obj A ◁ (F.obj X ◁ rX.hom) ≫ (α_ (F.obj A) (F.obj X) (F.obj X)ᘁ).inv ≫
          (μ F A X ≫ F.map f ≫ δ F B X) ▷ (F.obj X)ᘁ ≫ (α_ (F.obj B) (F.obj X) (F.obj X)ᘁ).hom ≫
          F.obj B ◁ (β_ (F.obj X) (F.obj X)ᘁ).hom ≫ F.obj B ◁ ε_ (F.obj X) (F.obj X)ᘁ =
        (α_ (F.obj A) (F.obj X) (F.obj Xᘁ)).inv ≫
          (μ F A X ≫ F.map f ≫ δ F B X) ▷ F.obj Xᘁ ≫ (α_ (F.obj B) (F.obj X) (F.obj Xᘁ)).hom ≫
          F.obj B ◁ (β_ (F.obj X) (F.obj Xᘁ)).hom ≫
          F.obj B ◁ (μ F Xᘁ X ≫ F.map (ε_ X Xᘁ) ≫ η F) := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
      braiding_naturality_right, whiskerLeft_comp_assoc, ← whiskerLeft_comp, hev]
  have hbraid : (β_ (F.obj X) (F.obj Xᘁ)).hom ≫ μ F Xᘁ X =
      μ F X Xᘁ ≫ F.map (β_ X Xᘁ).hom :=
    (Functor.Braided.braided X Xᘁ).symm
  have hmid :
      F.obj A ◁ (ε F ≫ F.map (η_ X Xᘁ) ≫ δ F X Xᘁ) ≫
          (α_ (F.obj A) (F.obj X) (F.obj Xᘁ)).inv ≫
          (μ F A X ≫ F.map f ≫ δ F B X) ▷ F.obj Xᘁ ≫
          (α_ (F.obj B) (F.obj X) (F.obj Xᘁ)).hom ≫
          F.obj B ◁ (β_ (F.obj X) (F.obj Xᘁ)).hom ≫
          F.obj B ◁ (μ F Xᘁ X ≫ F.map (ε_ X Xᘁ) ≫ η F) =
        F.obj A ◁ ε F ≫ μ F A (𝟙_ C) ≫
          F.map (A ◁ η_ X Xᘁ ≫ (α_ A X Xᘁ).inv ≫ f ▷ Xᘁ ≫ (α_ B X Xᘁ).hom ≫
            B ◁ (β_ X Xᘁ).hom ≫ B ◁ ε_ X Xᘁ) ≫
          δ F B (𝟙_ C) ≫ F.obj B ◁ η F := by
    have hL1 : F.obj A ◁ (ε F ≫ F.map (η_ X Xᘁ)) =
        F.obj A ◁ ε F ≫ μ F A (𝟙_ C) ≫ F.map (A ◁ η_ X Xᘁ) ≫ δ F A (X ⊗ Xᘁ) := by
      rw [← Functor.LaxMonoidal.μ_natural_right_assoc, Functor.Monoidal.μ_δ,
        Category.comp_id, whiskerLeft_comp]
    have hL2 : F.obj A ◁ δ F X Xᘁ ≫ (α_ (F.obj A) (F.obj X) (F.obj Xᘁ)).inv ≫
        μ F A X ▷ F.obj Xᘁ =
        μ F A (X ⊗ Xᘁ) ≫ F.map (α_ A X Xᘁ).inv ≫ δ F (A ⊗ X) Xᘁ := by
      have hassoc := Functor.LaxMonoidal.associativity F A X Xᘁ
      have h0 : μ F A (X ⊗ Xᘁ) ≫ F.map (α_ A X Xᘁ).inv =
          F.obj A ◁ δ F X Xᘁ ≫ (α_ (F.obj A) (F.obj X) (F.obj Xᘁ)).inv ≫
            μ F A X ▷ F.obj Xᘁ ≫ μ F (A ⊗ X) Xᘁ := by
        calc
          μ F A (X ⊗ Xᘁ) ≫ F.map (α_ A X Xᘁ).inv
              = (F.obj A ◁ δ F X Xᘁ ≫ F.obj A ◁ μ F X Xᘁ) ≫
                  μ F A (X ⊗ Xᘁ) ≫ F.map (α_ A X Xᘁ).inv := by
                rw [← whiskerLeft_comp, Functor.Monoidal.δ_μ, whiskerLeft_id, Category.id_comp]
          _ = F.obj A ◁ δ F X Xᘁ ≫ (α_ (F.obj A) (F.obj X) (F.obj Xᘁ)).inv ≫
                ((α_ (F.obj A) (F.obj X) (F.obj Xᘁ)).hom ≫ F.obj A ◁ μ F X Xᘁ ≫
                  μ F A (X ⊗ Xᘁ)) ≫ F.map (α_ A X Xᘁ).inv := by
                simp only [Category.assoc, Iso.inv_hom_id_assoc]
          _ = F.obj A ◁ δ F X Xᘁ ≫ (α_ (F.obj A) (F.obj X) (F.obj Xᘁ)).inv ≫
                μ F A X ▷ F.obj Xᘁ ≫ μ F (A ⊗ X) Xᘁ := by
                rw [← hassoc, Category.assoc, Category.assoc, ← F.map_comp, Iso.hom_inv_id,
                  F.map_id, Category.comp_id]
      rw [reassoc_of% h0, Functor.Monoidal.μ_δ, Category.comp_id]
    have hR1 : δ F B X ▷ F.obj Xᘁ ≫ (α_ (F.obj B) (F.obj X) (F.obj Xᘁ)).hom ≫
        F.obj B ◁ μ F X Xᘁ =
        μ F (B ⊗ X) Xᘁ ≫ F.map (α_ B X Xᘁ).hom ≫ δ F B (X ⊗ Xᘁ) := by
      have h := Functor.OplaxMonoidal.oplax_associativity F B X Xᘁ
      have h0 : F.map (α_ B X Xᘁ).hom ≫ δ F B (X ⊗ Xᘁ) =
          δ F (B ⊗ X) Xᘁ ≫ δ F B X ▷ F.obj Xᘁ ≫ (α_ (F.obj B) (F.obj X) (F.obj Xᘁ)).hom ≫
            F.obj B ◁ μ F X Xᘁ := by
        calc
          F.map (α_ B X Xᘁ).hom ≫ δ F B (X ⊗ Xᘁ)
              = F.map (α_ B X Xᘁ).hom ≫ δ F B (X ⊗ Xᘁ) ≫
                  F.obj B ◁ (δ F X Xᘁ ≫ μ F X Xᘁ) := by
                rw [Functor.Monoidal.δ_μ, whiskerLeft_id, Category.comp_id]
          _ = (F.map (α_ B X Xᘁ).hom ≫ δ F B (X ⊗ Xᘁ) ≫ F.obj B ◁ δ F X Xᘁ) ≫
                F.obj B ◁ μ F X Xᘁ := by
                simp only [whiskerLeft_comp, Category.assoc]
          _ = δ F (B ⊗ X) Xᘁ ≫ δ F B X ▷ F.obj Xᘁ ≫ (α_ (F.obj B) (F.obj X) (F.obj Xᘁ)).hom ≫
                F.obj B ◁ μ F X Xᘁ := by
                rw [← h]
                simp only [Category.assoc]
      rw [h0, Functor.Monoidal.μ_δ_assoc]
    have hB : F.obj B ◁ (F.map (β_ X Xᘁ).hom ≫ F.map (ε_ X Xᘁ)) =
        μ F B (X ⊗ Xᘁ) ≫ F.map (B ◁ (β_ X Xᘁ).hom) ≫ F.map (B ◁ ε_ X Xᘁ) ≫ δ F B (𝟙_ C) := by
      rw [← Functor.LaxMonoidal.μ_natural_right_assoc,
        ← Functor.LaxMonoidal.μ_natural_right_assoc, Functor.Monoidal.μ_δ,
        Category.comp_id, whiskerLeft_comp]
    have hfmap : δ F (A ⊗ X) Xᘁ ≫ F.map f ▷ F.obj Xᘁ ≫ μ F (B ⊗ X) Xᘁ =
        F.map (f ▷ Xᘁ) := by
      rw [Functor.LaxMonoidal.μ_natural_left, Functor.Monoidal.δ_μ_assoc]
    calc
      F.obj A ◁ (ε F ≫ F.map (η_ X Xᘁ) ≫ δ F X Xᘁ) ≫
          (α_ (F.obj A) (F.obj X) (F.obj Xᘁ)).inv ≫
          (μ F A X ≫ F.map f ≫ δ F B X) ▷ F.obj Xᘁ ≫
          (α_ (F.obj B) (F.obj X) (F.obj Xᘁ)).hom ≫
          F.obj B ◁ (β_ (F.obj X) (F.obj Xᘁ)).hom ≫
          F.obj B ◁ (μ F Xᘁ X ≫ F.map (ε_ X Xᘁ) ≫ η F)
        = F.obj A ◁ (ε F ≫ F.map (η_ X Xᘁ)) ≫
            (F.obj A ◁ δ F X Xᘁ ≫ (α_ (F.obj A) (F.obj X) (F.obj Xᘁ)).inv ≫
              μ F A X ▷ F.obj Xᘁ) ≫
            F.map f ▷ F.obj Xᘁ ≫
            (δ F B X ▷ F.obj Xᘁ ≫ (α_ (F.obj B) (F.obj X) (F.obj Xᘁ)).hom ≫
              F.obj B ◁ μ F X Xᘁ) ≫
            F.obj B ◁ (F.map (β_ X Xᘁ).hom ≫ F.map (ε_ X Xᘁ)) ≫ F.obj B ◁ η F := by
            simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
            rw [← whiskerLeft_comp_assoc (F.obj B) (β_ (F.obj X) (F.obj Xᘁ)).hom, hbraid]
            simp only [whiskerLeft_comp, Category.assoc]
      _ = F.obj A ◁ ε F ≫ μ F A (𝟙_ C) ≫ F.map (A ◁ η_ X Xᘁ) ≫
            F.map (α_ A X Xᘁ).inv ≫ F.map (f ▷ Xᘁ) ≫ F.map (α_ B X Xᘁ).hom ≫
            F.map (B ◁ (β_ X Xᘁ).hom) ≫ F.map (B ◁ ε_ X Xᘁ) ≫
            δ F B (𝟙_ C) ≫ F.obj B ◁ η F := by
            rw [hL1, hL2, hR1, hB]
            simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc, reassoc_of% hfmap]
      _ = _ := by
            simp only [F.map_comp, Category.assoc]
  rw [whiskerLeft_comp, whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
    Category.assoc, reassoc_of% hslide]
  have hmid' := reassoc_of% hmid
  rw [← whiskerLeft_comp_assoc (F.obj A), ← whiskerLeft_comp_assoc (F.obj A), Category.assoc, hmid']
  have hρA : (ρ_ (F.obj A)).inv ≫ F.obj A ◁ ε F ≫ μ F A (𝟙_ C) = F.map (ρ_ A).inv := by
    calc
      (ρ_ (F.obj A)).inv ≫ F.obj A ◁ ε F ≫ μ F A (𝟙_ C)
          = (ρ_ (F.obj A)).inv ≫ (F.obj A ◁ ε F ≫ μ F A (𝟙_ C) ≫ F.map (ρ_ A).hom) ≫
              F.map (ρ_ A).inv := by
            simp only [Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id]
      _ = (ρ_ (F.obj A)).inv ≫ (ρ_ (F.obj A)).hom ≫ F.map (ρ_ A).inv := by
            rw [← Functor.LaxMonoidal.right_unitality F A]
      _ = F.map (ρ_ A).inv := by rw [Iso.inv_hom_id_assoc]
  have hρB : δ F B (𝟙_ C) ≫ F.obj B ◁ η F ≫ (ρ_ (F.obj B)).hom = F.map (ρ_ B).hom := by
    calc
      δ F B (𝟙_ C) ≫ F.obj B ◁ η F ≫ (ρ_ (F.obj B)).hom
          = F.map (ρ_ B).hom ≫ (F.map (ρ_ B).inv ≫ δ F B (𝟙_ C) ≫ F.obj B ◁ η F) ≫
              (ρ_ (F.obj B)).hom := by
            simp only [← Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.id_comp]
      _ = F.map (ρ_ B).hom ≫ (ρ_ (F.obj B)).inv ≫ (ρ_ (F.obj B)).hom := by
            rw [← Functor.OplaxMonoidal.oplax_right_unitality F B]
      _ = F.map (ρ_ B).hom := by rw [Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% hρA, hρB, ← F.map_comp, ← F.map_comp]
  simp only [Category.assoc]

/-- A braided strong monoidal functor between symmetric rigid categories preserves quantum
dimensions up to conjugation by `ε F` and `η F`. -/
theorem braidedMonoidalFunctor_preserves_quantumDim
    [RigidCategory C] [RigidCategory D] (F : C ⥤ D) [F.Braided] (X : C) :
    TauCeti.quantumDim (F.obj X) =
      Functor.LaxMonoidal.ε F ≫ F.map (TauCeti.quantumDim X) ≫ Functor.OplaxMonoidal.η F :=
  monoidalFunctor_preserves_quantumDim F X

/-- Any trace-preserving braided strong monoidal functor between traced symmetric rigid categories
preserves quantum dimensions up to conjugation by `ε F` and `η F`. -/
theorem preservesTrace_preserves_quantumDim
    [RigidCategory C] [TracedSymmetricCategory C]
    [RigidCategory D] [TracedSymmetricCategory D]
    (F : C ⥤ D) [F.Braided] [F.PreservesTrace] (X : C) :
    TauCeti.quantumDim (F.obj X) =
      Functor.LaxMonoidal.ε F ≫ F.map (TauCeti.quantumDim X) ≫ Functor.OplaxMonoidal.η F := by
  rw [quantumDim_eq_tracedSymmetricTrace_id, quantumDim_eq_tracedSymmetricTrace_id,
    Functor.PreservesTrace.map_trace]
  rw [← TracedSymmetricCategory.tightening_right, ← TracedSymmetricCategory.tightening_left]
  congr 1
  simp only [F.map_id, Category.id_comp, Category.assoc]
  have h1 : Functor.LaxMonoidal.ε F ▷ F.obj X ≫ μ F (𝟙_ C) X ≫ δ F (𝟙_ C) X ≫
      Functor.OplaxMonoidal.η F ▷ F.obj X = 𝟙 (𝟙_ D ⊗ F.obj X) := by
    rw [Functor.Monoidal.μ_δ_assoc, ← comp_whiskerRight, Functor.Monoidal.ε_η, id_whiskerRight]
  exact h1.symm

end BraidedTracedFunctor

end Functoriality

/-! ### 6. Concrete non-vacuity witnesses -/

section Witnesses

private noncomputable def fgModuleCatRatCoordProj :
    FGModuleCat.of ℚ (Fin 2 → ℚ) ⟶ FGModuleCat.of ℚ (Fin 2 → ℚ) :=
  FGModuleCat.ofHom
    { toFun := fun v k ↦ if k = 0 then v 0 else 0
      map_add' := fun v w ↦ by funext k; by_cases hk : k = 0 <;> simp [hk]
      map_smul' := fun r v ↦ by funext k; by_cases hk : k = 0 <;> simp [hk] }

private noncomputable def fgModuleCatRatInl :
    FGModuleCat.of ℚ ℚ ⟶ FGModuleCat.of ℚ (Fin 2 → ℚ) :=
  FGModuleCat.ofHom
    { toFun := fun x k ↦ if k = 0 then x else 0
      map_add' := fun x y ↦ by funext k; by_cases hk : k = 0 <;> simp [hk]
      map_smul' := fun r x ↦ by funext k; by_cases hk : k = 0 <;> simp [hk] }

private noncomputable def fgModuleCatRatFst :
    FGModuleCat.of ℚ (Fin 2 → ℚ) ⟶ FGModuleCat.of ℚ ℚ :=
  FGModuleCat.ofHom
    { toFun := fun v ↦ v 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private noncomputable def fgModuleCatRatInr :
    FGModuleCat.of ℚ ℚ ⟶ FGModuleCat.of ℚ (Fin 2 → ℚ) :=
  FGModuleCat.ofHom
    { toFun := fun x k ↦ if k = 1 then x else 0
      map_add' := fun x y ↦ by funext k; by_cases hk : k = 1 <;> simp [hk]
      map_smul' := fun r x ↦ by funext k; by_cases hk : k = 1 <;> simp [hk] }

private noncomputable def fgModuleCatRatSnd :
    FGModuleCat.of ℚ (Fin 2 → ℚ) ⟶ FGModuleCat.of ℚ ℚ :=
  FGModuleCat.ofHom
    { toFun := fun v ↦ v 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma fgModuleCatRat_inl_fst :
    fgModuleCatRatInl ≫ fgModuleCatRatFst = 𝟙 (FGModuleCat.of ℚ ℚ) := by
  ext
  rfl

private lemma fgModuleCatRat_fst_inl :
    fgModuleCatRatFst ≫ fgModuleCatRatInl = fgModuleCatRatCoordProj := by
  apply FGModuleCat.hom_ext
  refine LinearMap.ext fun v ↦ funext fun k ↦ ?_
  rfl

private lemma fgModuleCatRat_inr_snd :
    fgModuleCatRatInr ≫ fgModuleCatRatSnd = 𝟙 (FGModuleCat.of ℚ ℚ) := by
  ext
  rfl

private lemma fgModuleCatRat_snd_inr :
    fgModuleCatRatSnd ≫ fgModuleCatRatInr =
      𝟙 (FGModuleCat.of ℚ (Fin 2 → ℚ)) - fgModuleCatRatCoordProj := by
  apply FGModuleCat.hom_ext
  refine LinearMap.ext fun v ↦ funext fun k ↦ ?_
  fin_cases k
  · change (0 : ℚ) = v 0 - v 0
    ring
  · change v 1 = v 1 - 0
    ring

private lemma fgModuleCatRat_proj_idem :
    fgModuleCatRatCoordProj ≫ fgModuleCatRatCoordProj = fgModuleCatRatCoordProj := by
  rw [← fgModuleCatRat_fst_inl, Category.assoc, reassoc_of% fgModuleCatRat_inl_fst]

private lemma fgModuleCatRat_quantumDim_one :
    let _ : RigidCategory (FGModuleCat ℚ) := BraidedCategory.rigidCategoryOfRightRigidCategory
    TauCeti.quantumDim (FGModuleCat.of ℚ ℚ) = 𝟙 (𝟙_ (FGModuleCat ℚ)) := by
  dsimp only
  let _ : RigidCategory (FGModuleCat ℚ) := BraidedCategory.rigidCategoryOfRightRigidCategory
  have hIso : FGModuleCat.of ℚ ℚ ≅ 𝟙_ (FGModuleCat ℚ) := Iso.refl _
  rw [TauCeti.quantumDim_congr hIso, TauCeti.quantumDim_unit]

/-- Concrete witness in `FGModuleCat ℚ`: splitting `ℚ²` via the coordinate-0 idempotent yields
`quantumDim ℚ² = quantumDim ℚ + quantumDim ℚ`, evaluates to `2` on `1 : ℚ`, and is nonzero. -/
theorem fgModuleCatRat_traced_quantumDim_split :
    let _ : RigidCategory (FGModuleCat ℚ) := BraidedCategory.rigidCategoryOfRightRigidCategory
    let V₂ : FGModuleCat ℚ := FGModuleCat.of ℚ (Fin 2 → ℚ)
    let V₁ : FGModuleCat ℚ := FGModuleCat.of ℚ ℚ
    TauCeti.quantumDim V₂ = TauCeti.quantumDim V₁ + TauCeti.quantumDim V₁ ∧
      (TauCeti.quantumDim V₂).hom (1 : ℚ) = (2 : ℚ) ∧
      TauCeti.quantumDim V₂ ≠ 0 := by
  dsimp only
  let _ : RigidCategory (FGModuleCat ℚ) := BraidedCategory.rigidCategoryOfRightRigidCategory
  have hadd : TauCeti.quantumDim (FGModuleCat.of ℚ (Fin 2 → ℚ)) =
      TauCeti.quantumDim (FGModuleCat.of ℚ ℚ) + TauCeti.quantumDim (FGModuleCat.of ℚ ℚ) :=
    quantumDim_idempotentSplit_add fgModuleCatRatCoordProj
      fgModuleCatRatInl fgModuleCatRatFst fgModuleCatRatInr fgModuleCatRatSnd
      fgModuleCatRat_inl_fst fgModuleCatRat_fst_inl
      fgModuleCatRat_inr_snd fgModuleCatRat_snd_inr
  have hval : (TauCeti.quantumDim (FGModuleCat.of ℚ (Fin 2 → ℚ))).hom (1 : ℚ) = (2 : ℚ) := by
    rw [hadd, fgModuleCatRat_quantumDim_one]
    change (1 : ℚ) + (1 : ℚ) = (2 : ℚ)
    norm_num
  have hne : TauCeti.quantumDim (FGModuleCat.of ℚ (Fin 2 → ℚ)) ≠ 0 := by
    intro hzero
    have h0 : (TauCeti.quantumDim (FGModuleCat.of ℚ (Fin 2 → ℚ))).hom (1 : ℚ) = 0 := by
      rw [hzero]
      rfl
    rw [hval] at h0
    norm_num at h0
  exact ⟨hadd, hval, hne⟩

/-- Concrete witness in `FGModuleCat ℚ`: the coordinate-0 projection `e` on `ℚ²` is an idempotent
whose spherical trace coincides with `compactClosedTrace` of `𝟙_ (FGModuleCat ℚ) ◁ e` and
evaluates to `1` on `1 : ℚ`. -/
theorem fgModuleCatRat_traced_proj_eq_compactClosedTrace :
    let _ : RigidCategory (FGModuleCat ℚ) := BraidedCategory.rigidCategoryOfRightRigidCategory
    let V₂ : FGModuleCat ℚ := FGModuleCat.of ℚ (Fin 2 → ℚ)
    ∃ e : V₂ ⟶ V₂, e ≫ e = e ∧
      TauCeti.trace e = compactClosedTrace V₂ (𝟙_ (FGModuleCat ℚ) ◁ e) ∧
      (TauCeti.trace e).hom (1 : ℚ) = (1 : ℚ) := by
  dsimp only
  let _ : RigidCategory (FGModuleCat ℚ) := BraidedCategory.rigidCategoryOfRightRigidCategory
  refine ⟨fgModuleCatRatCoordProj, fgModuleCatRat_proj_idem,
    sphericalTrace_eq_compactClosedTrace fgModuleCatRatCoordProj, ?_⟩
  rw [sphericalTrace_idempotent_eq_quantumDim_of_split fgModuleCatRat_inl_fst
    fgModuleCatRat_fst_inl, fgModuleCatRat_quantumDim_one]
  rfl

/-- Concrete witness on `Discrete PUnit`: the one-object discrete category admits Cartesian
monoidal, symmetric, and rigid structures for which the Conway operator is unique and the
spherical trace agrees with the Conway-induced trace. -/
theorem discretePUnit_conway_unique_and_trace_bridge :
    ∃ (instCart : CartesianMonoidalCategory (Discrete PUnit.{u + 1}))
      (instSymm : @SymmetricCategory (Discrete PUnit.{u + 1}) _ instCart.toMonoidalCategory)
      (instRigid : @RigidCategory (Discrete PUnit.{u + 1}) _ instCart.toMonoidalCategory),
      let _ : MonoidalCategory (Discrete PUnit.{u + 1}) := instCart.toMonoidalCategory
      let _ := instCart
      let _ := instSymm
      let _ := instRigid
      (∀ c₁ c₂ : ConwayOperator (Discrete PUnit.{u + 1}), c₁ = c₂) ∧
      (∀ (c : ConwayOperator (Discrete PUnit.{u + 1})) (X : Discrete PUnit.{u + 1}) (f : X ⟶ X),
        TauCeti.trace f =
          (@TracedSymmetricCategory.ofConwayOperator (Discrete PUnit.{u + 1}) _ _ _ c).trace X
            (𝟙_ (Discrete PUnit.{u + 1}) ◁ f)) := by
  let instCart : CartesianMonoidalCategory (Discrete PUnit.{u + 1}) :=
    { toMonoidalCategory := inferInstance
      isTerminalTensorUnit := Limits.IsTerminal.ofUniqueHom (fun _ ↦ Discrete.eqToHom rfl)
        (fun _ _ ↦ Subsingleton.elim _ _)
      fst := fun _ _ ↦ Discrete.eqToHom rfl
      snd := fun _ _ ↦ Discrete.eqToHom rfl
      tensorProductIsBinaryProduct := fun X Y ↦
        Limits.BinaryFan.IsLimit.mk _
          (fun _ _ ↦ Discrete.eqToHom rfl)
          (fun _ _ ↦ Subsingleton.elim _ _)
          (fun _ _ ↦ Subsingleton.elim _ _)
          (fun _ _ _ _ _ ↦ Subsingleton.elim _ _)
      fst_def := fun _ _ ↦ Subsingleton.elim _ _
      snd_def := fun _ _ ↦ Subsingleton.elim _ _ }
  let instSymm : SymmetricCategory (Discrete PUnit.{u + 1}) :=
    { braiding := fun _ _ ↦ Iso.refl _
      braiding_naturality_right := fun _ {_ _} _ ↦ Subsingleton.elim _ _
      braiding_naturality_left := fun {_ _} _ _ ↦ Subsingleton.elim _ _
      hexagon_forward := fun _ _ _ ↦ Subsingleton.elim _ _
      hexagon_reverse := fun _ _ _ ↦ Subsingleton.elim _ _
      symmetry := fun _ _ ↦ Subsingleton.elim _ _ }
  let instRightRigid : RightRigidCategory (Discrete PUnit.{u + 1}) :=
    { rightDual := fun _ ↦
        { rightDual := ⟨PUnit.unit⟩
          exact :=
            { coevaluation' := Discrete.eqToHom rfl
              evaluation' := Discrete.eqToHom rfl
              coevaluation_evaluation' := Subsingleton.elim _ _
              evaluation_coevaluation' := Subsingleton.elim _ _ } } }
  let instRigid : RigidCategory (Discrete PUnit.{u + 1}) :=
    BraidedCategory.rigidCategoryOfRightRigidCategory
  refine ⟨instCart, instSymm, instRigid, ?_, ?_⟩
  · intro c₁ c₂
    exact conwayOperator_unique_of_rigid c₁ c₂
  · intro c X f
    exact sphericalTrace_eq_ofConwayOperator_trace c f

end Witnesses

end CategoryTheory.SphericalTracedInterop
